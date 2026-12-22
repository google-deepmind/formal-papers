/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.DifferentialReconstruction
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import PaperLib.Dynamics.Attractor.LocalPerturbation
import PaperLib.Dynamics.Attractor.ParametricAvoidance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Genericity of Nondegenerate Equilibria with Cyclic Linearizations

This module proves openness and density of nondegenerate equilibria for smooth vector fields on
compact boundaryless manifolds in `Dynamics.smoothVectorFieldTopology`, finiteness of the
equilibrium set for nondegenerate vector fields, and density of smooth vector fields whose
equilibria are nondegenerate, finite, and admit cyclic linearizations. All results are proved
under standard Lean axioms.

## Main definitions

* `Dynamics.IsNondegenerateEquilibria`: every zero `p` of a smooth vector field `X` has bijective
  coordinate derivative `fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
  (extChartAt I p p)`.

## Main results

* `Dynamics.finite_equilibria_of_isNondegenerateEquilibria`: a smooth vector field with
  nondegenerate equilibria on a compact boundaryless manifold has finitely many zeros.
* `Dynamics.isOpen_isNondegenerateEquilibria`: the set of smooth vector fields with nondegenerate
  equilibria is open in `Dynamics.smoothVectorFieldTopology`.
* `Dynamics.dense_finite_cyclic_equilibria`: smooth vector fields with nondegenerate, finite
  equilibria admitting cyclic covectors are dense in `Dynamics.smoothVectorFieldTopology`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
* F. Takens, *Detecting strange attractors in turbulence*, Lecture Notes in Mathematics 898,
  Springer, 1981, pp. 366–381.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Dynamics

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth vector field `X` has nondegenerate equilibria if at every zero `p` of `X`, the
coordinate derivative of `X` in the extended chart at `p` is bijective. -/
def IsNondegenerateEquilibria (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∀ p : M, X p = 0 →
    Function.Bijective
      (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
        (extChartAt I p p))

/-- Definitional characterization of `IsNondegenerateEquilibria`. -/
theorem isNondegenerateEquilibria_def (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsNondegenerateEquilibria I X ↔
      ∀ p : M, X p = 0 →
        Function.Bijective
          (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
            (extChartAt I p p)) :=
  Iff.rfl

private abbrev coordVF (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (x : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : E → E :=
  VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm X

/-- Open domain of the canonical tangent-bundle trivialization at `x`. -/
private abbrev trivBaseOpen (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (x : M) : TopologicalSpace.Opens M :=
  ⟨(trivializationAt E (TangentSpace I) x).baseSet,
    (trivializationAt E (TangentSpace I) x).open_baseSet⟩

end Definitions

section LocalChartAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isOpen_bijective_clm :
    IsOpen {L : E →L[ℝ] E | Function.Bijective L} := by
  simpa only [ContinuousLinearMap.isUnit_iff_bijective] using (Units.isOpen (R := E →L[ℝ] E))

private theorem isOpen_forall_mem_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {Ω : Set (X × Y)} (hΩ : IsOpen Ω) :
    IsOpen {x : X | ∀ y ∈ K, (x, y) ∈ Ω} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, V, hU, _, hxU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hΩ
    (by rintro ⟨x', y'⟩ ⟨rfl, hy'⟩; exact hx y' hy')
  exact ⟨U, fun x' hx' y hy ↦ hUV ⟨hx', hKV hy⟩, hU, hxU rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem isOpen_extChartAt_image (x : M) {V : Set M}
    (hV : IsOpen V) (hVsub : V ⊆ (extChartAt I x).source) :
    IsOpen (extChartAt I x '' V) := by
  have hpre : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hV
  convert hpre using 1
  ext u
  constructor
  · rintro ⟨y, hyV, rfl⟩
    refine ⟨(extChartAt I x).map_source (hVsub hyV), ?_⟩
    change (extChartAt I x).symm (extChartAt I x y) ∈ V
    rwa [(extChartAt I x).left_inv (hVsub hyV)]
  · rintro ⟨hu, hyV⟩
    exact ⟨(extChartAt I x).symm u, hyV, (extChartAt I x).right_inv hu⟩

omit [FiniteDimensional ℝ E] in
private theorem coordVF_eq_mfderiv (x : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    coordVF I x X (extChartAt I x y) = mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (X y) :=
  VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (I := I) X hy
    (by simp [I.range_eq_univ])

omit [FiniteDimensional ℝ E] in
private theorem coordVF_eq_tangentCoordChange (x : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    coordVF I x X (extChartAt I x y) = tangentCoordChange I y x y (X y) := by
  have hy' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  rw [coordVF_eq_mfderiv x X hy, (hasMFDerivAt_extChartAt hy').mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hy']
  rfl

omit [FiniteDimensional ℝ E] in
private theorem coordVF_eq_zero_iff (x : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    coordVF I x X (extChartAt I x y) = 0 ↔ X y = 0 := by
  rw [coordVF_eq_tangentCoordChange x X hy]
  constructor
  · intro h
    have hcomp := tangentCoordChange_comp (I := I) (w := y) (x := x) (y := y) (z := y)
      ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩ (v := X y)
    have hself := tangentCoordChange_self (I := I) (x := y) (z := y)
      (mem_extChartAt_source y) (v := X y)
    rw [← hself, ← hcomp, h]
    exact map_zero _
  · intro h
    rw [h]
    exact map_zero _

omit [FiniteDimensional ℝ E] in
private theorem coordVF_add_apply (x : M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {u : E}
    (hu : u ∈ (extChartAt I x).target) :
    coordVF I x (X + Y) u = coordVF I x X u + coordVF I x Y u := by
  have hy : (extChartAt I x).symm u ∈ (extChartAt I x).source := (extChartAt I x).map_target hu
  have hinv : extChartAt I x ((extChartAt I x).symm u) = u := (extChartAt I x).right_inv hu
  rw [← hinv, coordVF_eq_mfderiv x (X + Y) hy, coordVF_eq_mfderiv x X hy,
    coordVF_eq_mfderiv x Y hy]
  exact map_add _ _ _

omit [FiniteDimensional ℝ E] in
private theorem coordVF_smul_apply (x : M) (c : ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {u : E}
    (hu : u ∈ (extChartAt I x).target) :
    coordVF I x (c • X) u = c • coordVF I x X u := by
  have hy : (extChartAt I x).symm u ∈ (extChartAt I x).source := (extChartAt I x).map_target hu
  have hinv : extChartAt I x ((extChartAt I x).symm u) = u := (extChartAt I x).right_inv hu
  rw [← hinv, coordVF_eq_mfderiv x (c • X) hy, coordVF_eq_mfderiv x X hy]
  exact map_smul _ _ _

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_coordVF (x : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContDiffOn ℝ ∞ (coordVF I x X) (extChartAt I x).target := by
  have hX : ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) Set.univ :=
    X.contMDiff.contMDiffOn
  have h := hX.contDiffOn_mpullback_extChartAt_symm (I := I) (x := x) (n := ∞) (by simp)
  have hint : interior (extChartAt I x).target = (extChartAt I x).target :=
    (isOpen_extChartAt_target x).interior_eq
  simpa only [Set.preimage_univ, Set.inter_univ, hint] using h

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_coordVF (x : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {u : E}
    (hu : u ∈ (extChartAt I x).target) :
    DifferentiableAt ℝ (coordVF I x X) u :=
  ((contDiffOn_coordVF x X).differentiableOn (by simp)).differentiableAt
    ((isOpen_extChartAt_target x).mem_nhds hu)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem bijective_tangentCoordChange {x₁ x₂ p : M}
    (h₁ : p ∈ (extChartAt I x₁).source) (h₂ : p ∈ (extChartAt I x₂).source) :
    Function.Bijective (tangentCoordChange I x₁ x₂ p) := by
  refine ⟨?_, ?_⟩
  · intro v w h
    have hv := (tangentCoordChange_comp (I := I) (w := x₁) (x := x₂) (y := x₁) (z := p)
      ⟨⟨h₁, h₂⟩, h₁⟩ (v := v)).trans (tangentCoordChange_self (I := I) h₁)
    have hw := (tangentCoordChange_comp (I := I) (w := x₁) (x := x₂) (y := x₁) (z := p)
      ⟨⟨h₁, h₂⟩, h₁⟩ (v := w)).trans (tangentCoordChange_self (I := I) h₁)
    rw [← hv, ← hw, h]
  · intro w
    refine ⟨tangentCoordChange I x₂ x₁ p w, ?_⟩
    exact (tangentCoordChange_comp (I := I) (w := x₂) (x := x₁) (y := x₂) (z := p)
      ⟨⟨h₂, h₁⟩, h₂⟩ (v := w)).trans (tangentCoordChange_self (I := I) h₂)

omit [FiniteDimensional ℝ E] in
private theorem bijective_fderiv_coordVF_iff
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hXp : X p = 0) :
    Function.Bijective (fderiv ℝ (coordVF I x X) (extChartAt I x p)) ↔
      Function.Bijective (fderiv ℝ (coordVF I p X) (extChartAt I p p)) := by
  have hmd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) p :=
    (X.contMDiff p).mdifferentiableAt (by simp)
  rw [TauCeti.fderiv_mpullback_extChartAt_symm_of_eq_zero (I := I) hmd hXp hp]
  have h1 := bijective_tangentCoordChange (I := I) (mem_extChartAt_source p) hp
  have h2 := bijective_tangentCoordChange (I := I) hp (mem_extChartAt_source p)
  change Function.Bijective
      (tangentCoordChange I p x p ∘
        (fderiv ℝ (coordVF I p X) (extChartAt I p p) ∘ tangentCoordChange I x p p)) ↔ _
  constructor
  · intro h
    exact (h2.of_comp_iff _).mp ((h1.of_comp_iff' _).mp h)
  · intro h
    exact h1.comp (h.comp h2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem trivBaseOpen_eq_chartAt_source (x : M) :
    (trivBaseOpen I x : Set M) = (chartAt H x).source :=
  tangentBundleCore_localTriv_baseSet (I := I) (M := M) (achart H x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem extChartAt_trivBaseOpen_target (x : M) :
    let x' : trivBaseOpen I x :=
      ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
    (extChartAt I x').target = (extChartAt I x).target := by
  intro x'
  ext u
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hu1, hu2⟩
    exact ⟨hu1.1, hu2⟩
  · rintro ⟨hu1, hu2⟩
    refine ⟨⟨hu1, ?_⟩, hu2⟩
    change (chartAt H x).symm (I.symm u) ∈ (trivBaseOpen I x : Set M)
    rw [trivBaseOpen_eq_chartAt_source]
    exact (chartAt H x).map_target hu1

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem extChartAt_trivBaseOpen_symm_val (x : M) {u : E}
    (hu : u ∈ (extChartAt I x).target) :
    let x' : trivBaseOpen I x :=
      ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
    ((extChartAt I x').symm u : M) = (extChartAt I x).symm u := by
  intro x'
  have hu' : u ∈ (extChartAt I x').target := by rwa [extChartAt_trivBaseOpen_target]
  have h1 : I.symm u ∈ (chartAt H x').target := hu'.2
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
    TopologicalSpace.Opens.chartAt_eq]
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply
    (e := chartAt H x) (U := trivBaseOpen I x) ⟨x'⟩
    (by simpa [TopologicalSpace.Opens.chartAt_eq] using h1)

omit [FiniteDimensional ℝ E] in
private theorem frameCoord_comp_symm_eq_coordVF (x : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    let x' : trivBaseOpen I x :=
      ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
    EqOn
      (((trivializationAt E (TangentSpace I) x).frameCoordinates
        (U := trivBaseOpen I x) Set.Subset.rfl X) ∘ (extChartAt I x').symm)
      (coordVF I x X)
      (extChartAt I x).target := by
  intro x' u hu
  have hval := extChartAt_trivBaseOpen_symm_val (I := I) x hu
  have hy : (extChartAt I x).symm u ∈ (extChartAt I x).source := (extChartAt I x).map_target hu
  have hinv : extChartAt I x ((extChartAt I x).symm u) = u := (extChartAt I x).right_inv hu
  rw [Function.comp_apply, Trivialization.frameCoordinates_apply, hval,
    TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
    ← coordVF_eq_tangentCoordChange x X hy, hinv]

/-- Joint continuity of the chart coordinate representation `(X, u) ↦ coordVF I x X u` in
`smoothVectorFieldTopology I M`. -/
private theorem continuous_coordVF_joint (x : M) :
    let _ := smoothVectorFieldTopology I M
    Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target ↦
      coordVF I x p.1 p.2.val) := by
  let _ := smoothVectorFieldTopology I M
  let x' : trivBaseOpen I x :=
    ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  have hT : (extChartAt I x').target = (extChartAt I x).target :=
    extChartAt_trivBaseOpen_target (I := I) x
  have hjet : Continuous (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦
      ContMDiffMap.chartIteratedFDeriv
        ((trivializationAt E (TangentSpace I) x).frameCoordinates
          (U := trivBaseOpen I x) Set.Subset.rfl X)
        x' 0 (by simp)) := by
    change @Continuous _ _ (smoothVectorFieldTopology I M) _ _
    rw [smoothVectorFieldTopology_def]
    exact ContMDiffSection.continuous_frameJet_apply (I := I) (n := ∞)
      (fun y : M ↦ trivializationAt E (TangentSpace I) y)
      (fun y : M ↦ trivBaseOpen I y) (fun _ ↦ Set.Subset.rfl) x x' 0 (by simp)
  let _ : LocallyCompactSpace (extChartAt I x').target :=
    (isOpen_extChartAt_target x').locallyCompactSpace
  let toT' : (extChartAt I x).target → (extChartAt I x').target :=
    fun u ↦ ⟨u.val, hT.symm ▸ u.property⟩
  have htoT' : Continuous toT' := continuous_subtypeVal.subtype_mk _
  have heval : Continuous (fun p :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target ↦
      (ContMDiffMap.chartIteratedFDeriv
        ((trivializationAt E (TangentSpace I) x).frameCoordinates
          (U := trivBaseOpen I x) Set.Subset.rfl p.1)
        x' 0 (by simp)) (toT' p.2) (0 : Fin 0 → E)) := by
    have h1 : Continuous (fun p :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target ↦
        (ContMDiffMap.chartIteratedFDeriv
          ((trivializationAt E (TangentSpace I) x).frameCoordinates
            (U := trivBaseOpen I x) Set.Subset.rfl p.1)
          x' 0 (by simp)) (toT' p.2)) :=
      continuous_eval.comp ((hjet.comp continuous_fst).prodMk (htoT'.comp continuous_snd))
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) E 0).continuous.comp h1
  refine heval.congr fun ⟨X, u⟩ ↦ ?_
  have h0 := ContMDiffMap.chartIteratedFDeriv_self_target_apply
    ((trivializationAt E (TangentSpace I) x).frameCoordinates
      (U := trivBaseOpen I x) Set.Subset.rfl X)
    x' 0 (by simp) (toT' u)
  rw [h0, iteratedFDerivWithin_zero_apply]
  exact frameCoord_comp_symm_eq_coordVF (I := I) x X u.property

/-- Joint continuity of the coordinate derivative `(X, u) ↦ fderiv ℝ (coordVF I x X) u` in
`smoothVectorFieldTopology I M`. -/
private theorem continuous_fderiv_coordVF_joint (x : M) :
    let _ := smoothVectorFieldTopology I M
    Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target ↦
      fderiv ℝ (coordVF I x p.1) p.2.val) := by
  let _ := smoothVectorFieldTopology I M
  let x' : trivBaseOpen I x :=
    ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  have hT : (extChartAt I x').target = (extChartAt I x).target :=
    extChartAt_trivBaseOpen_target (I := I) x
  have hjet : Continuous (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦
      ContMDiffMap.chartIteratedFDeriv
        ((trivializationAt E (TangentSpace I) x).frameCoordinates
          (U := trivBaseOpen I x) Set.Subset.rfl X)
        x' 1 (by simp)) := by
    change @Continuous _ _ (smoothVectorFieldTopology I M) _ _
    rw [smoothVectorFieldTopology_def]
    exact ContMDiffSection.continuous_frameJet_apply (I := I) (n := ∞)
      (fun y : M ↦ trivializationAt E (TangentSpace I) y)
      (fun y : M ↦ trivBaseOpen I y) (fun _ ↦ Set.Subset.rfl) x x' 1 (by simp)
  let _ : LocallyCompactSpace (extChartAt I x').target :=
    (isOpen_extChartAt_target x').locallyCompactSpace
  let toT' : (extChartAt I x).target → (extChartAt I x').target :=
    fun u ↦ ⟨u.val, hT.symm ▸ u.property⟩
  have htoT' : Continuous toT' := continuous_subtypeVal.subtype_mk _
  have heval : Continuous (fun p :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target ↦
      continuousMultilinearCurryFin1 ℝ E E
        ((ContMDiffMap.chartIteratedFDeriv
          ((trivializationAt E (TangentSpace I) x).frameCoordinates
            (U := trivBaseOpen I x) Set.Subset.rfl p.1)
          x' 1 (by simp)) (toT' p.2))) := by
    have h1 : Continuous (fun p :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target ↦
        (ContMDiffMap.chartIteratedFDeriv
          ((trivializationAt E (TangentSpace I) x).frameCoordinates
            (U := trivBaseOpen I x) Set.Subset.rfl p.1)
          x' 1 (by simp)) (toT' p.2)) :=
      continuous_eval.comp ((hjet.comp continuous_fst).prodMk (htoT'.comp continuous_snd))
    exact (continuousMultilinearCurryFin1 ℝ E E).continuous.comp h1
  refine heval.congr fun ⟨X, u⟩ ↦ ?_
  have h1 := ContMDiffMap.chartIteratedFDeriv_self_target_apply
    ((trivializationAt E (TangentSpace I) x).frameCoordinates
      (U := trivBaseOpen I x) Set.Subset.rfl X)
    x' 1 (by simp) (toT' u)
  rw [h1]
  have heq : (((trivializationAt E (TangentSpace I) x).frameCoordinates
      (U := trivBaseOpen I x) Set.Subset.rfl X) ∘ (extChartAt I x').symm) =ᶠ[𝓝 u.val]
      coordVF I x X := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds u.property] with v hv
    exact frameCoord_comp_symm_eq_coordVF (I := I) x X hv
  have hcd : ContDiffAt ℝ 1
      ((((trivializationAt E (TangentSpace I) x).frameCoordinates
        (U := trivBaseOpen I x) Set.Subset.rfl X) ∘ (extChartAt I x').symm)) u.val := by
    have hf := (contDiffOn_coordVF x X).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds u.property)
    exact (hf.congr_of_eventuallyEq heq).of_le (by simp)
  have hu' : u.val ∈ (extChartAt I x').target := hT.symm ▸ u.property
  have hwithin : iteratedFDerivWithin ℝ 1
      ((((trivializationAt E (TangentSpace I) x).frameCoordinates
        (U := trivBaseOpen I x) Set.Subset.rfl X) ∘ (extChartAt I x').symm))
      (extChartAt I x').target u.val =
      iteratedFDeriv ℝ 1
        ((((trivializationAt E (TangentSpace I) x).frameCoordinates
          (U := trivBaseOpen I x) Set.Subset.rfl X) ∘ (extChartAt I x').symm)) u.val :=
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_extChartAt_target x') hcd hu'
  change (continuousMultilinearCurryFin1 ℝ E E)
      (iteratedFDerivWithin ℝ 1 _ (extChartAt I x').target u.val) =
      fderiv ℝ (coordVF I x X) u.val
  rw [hwithin]
  ext v
  simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rw [heq.fderiv_eq]
  rfl

/-- Uniform local isolation around a nondegenerate equilibrium `p`: for vector fields `Y` in an
open neighborhood `N` of `X` with `Y p = 0`, the point `p` is the unique zero of `Y` in an open
neighborhood `B` of `p`. -/
private theorem exists_uniform_isolated_zero_nhds
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p : M}
    (hbij : Function.Bijective (fderiv ℝ (coordVF I p X) (extChartAt I p p))) :
    let _ := smoothVectorFieldTopology I M
    ∃ (B : Set M) (N : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      IsOpen B ∧ p ∈ B ∧ B ⊆ (extChartAt I p).source ∧
      IsOpen N ∧ X ∈ N ∧
      ∀ Y ∈ N, Y p = 0 → ∀ y ∈ B, Y y = 0 → y = p := by
  let _ := smoothVectorFieldTopology I M
  let u₀ : E := extChartAt I p p
  have hu₀ : u₀ ∈ (extChartAt I p).target := mem_extChartAt_target p
  let L₀ : E →L[ℝ] E := fderiv ℝ (coordVF I p X) u₀
  let e₀ : E ≃L[ℝ] E := (LinearEquiv.ofBijective L₀.toLinearMap hbij).toContinuousLinearEquiv
  let e₀inv : E →L[ℝ] E := e₀.symm.toContinuousLinearMap
  let c : ℝ := (‖e₀inv‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_bound : ∀ v : E, c * ‖v‖ ≤ ‖L₀ v‖ := by
    intro v
    have hinv : e₀inv (L₀ v) = v := e₀.symm_apply_apply v
    have h1 : ‖v‖ ≤ (‖e₀inv‖ + 1) * ‖L₀ v‖ := by
      calc ‖v‖ = ‖e₀inv (L₀ v)‖ := by rw [hinv]
        _ ≤ ‖e₀inv‖ * ‖L₀ v‖ := e₀inv.le_opNorm (L₀ v)
        _ ≤ (‖e₀inv‖ + 1) * ‖L₀ v‖ := by
          gcongr
          linarith
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1
  let Ω : Set (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I p).target) :=
    {q | ‖fderiv ℝ (coordVF I p q.1) q.2.val - L₀‖ < c / 2}
  have hΩ_open : IsOpen Ω := by
    have hcont : Continuous (fun q :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I p).target ↦
        ‖fderiv ℝ (coordVF I p q.1) q.2.val - L₀‖) :=
      ((continuous_fderiv_coordVF_joint p).sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have hΩ_mem : (X, ⟨u₀, hu₀⟩) ∈ Ω := by
    simp only [Ω, mem_ofPred_eq, sub_self, norm_zero, L₀]
    linarith
  obtain ⟨N, V, hN_open, hV_open, hXN, hu₀V, hNV⟩ :=
    isOpen_prod_iff.mp hΩ_open X ⟨u₀, hu₀⟩ hΩ_mem
  have hV_sub_open : IsOpen ((Subtype.val : (extChartAt I p).target → E) '' V) :=
    (isOpen_extChartAt_target p).isOpenMap_subtypeVal V hV_open
  have hu₀_img : u₀ ∈ (Subtype.val : (extChartAt I p).target → E) '' V := ⟨⟨u₀, hu₀⟩, hu₀V, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_sub_open u₀ hu₀_img
  have hr_target : ball u₀ r ⊆ (extChartAt I p).target := by
    intro u hu
    rcases hr_sub hu with ⟨⟨w, hw⟩, _, rfl⟩
    exact hw
  let B : Set M := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' ball u₀ r
  refine ⟨B, N, isOpen_extChartAt_preimage' (I := I) p isOpen_ball,
    ⟨mem_extChartAt_source p, mem_ball_self hr_pos⟩, inter_subset_left, hN_open, hXN, ?_⟩
  intro Y hYN hYp y hyB hYy
  let u : E := extChartAt I p y
  have hu_ball : u ∈ ball u₀ r := hyB.2
  let g : E → E := fun w ↦ coordVF I p Y w - L₀ (w - u₀)
  have hg_diff : ∀ w ∈ ball u₀ r, DifferentiableAt ℝ g w := fun w hw ↦
    (differentiableAt_coordVF p Y (hr_target hw)).sub
      (L₀.differentiableAt.comp w (differentiableAt_id.sub (differentiableAt_const u₀)))
  have hg_fderiv : ∀ w ∈ ball u₀ r, ‖fderiv ℝ g w‖ ≤ c / 2 := by
    intro w hw
    have hL : HasFDerivAt (fun z : E ↦ L₀ (z - u₀)) L₀ w := by
      have hsub : HasFDerivAt (fun z : E ↦ z - u₀) (ContinuousLinearMap.id ℝ E) w :=
        (hasFDerivAt_id w).sub_const u₀
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using L₀.hasFDerivAt.comp w hsub
    have hgw : fderiv ℝ g w = fderiv ℝ (coordVF I p Y) w - L₀ :=
      ((differentiableAt_coordVF p Y (hr_target hw)).hasFDerivAt.sub hL).fderiv
    rw [hgw]
    rcases hr_sub hw with ⟨⟨w', hw'⟩, hwV, hww'⟩
    have hmem : (Y, ⟨w', hw'⟩) ∈ Ω := hNV ⟨hYN, hwV⟩
    have hlt : ‖fderiv ℝ (coordVF I p Y) w - L₀‖ < c / 2 := by
      rw [← hww']
      exact hmem
    exact hlt.le
  have hmvt : ‖g u - g u₀‖ ≤ (c / 2) * ‖u - u₀‖ :=
    (convex_ball u₀ r).norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fderiv
      (mem_ball_self hr_pos) hu_ball
  have hgu₀ : g u₀ = 0 := by
    have h0 : coordVF I p Y u₀ = 0 := (coordVF_eq_zero_iff p Y (mem_extChartAt_source p)).mpr hYp
    simp [g, h0]
  have hgu : g u = -L₀ (u - u₀) := by
    have h0 : coordVF I p Y u = 0 := (coordVF_eq_zero_iff p Y hyB.1).mpr hYy
    simp [g, h0]
  rw [hgu, hgu₀, sub_zero, norm_neg] at hmvt
  have hle : c * ‖u - u₀‖ ≤ (c / 2) * ‖u - u₀‖ := (hc_bound (u - u₀)).trans hmvt
  have hnorm0 : ‖u - u₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u - u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  have hu_eq : u = u₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hleft := congrArg (extChartAt I p).symm hu_eq
  rwa [(extChartAt I p).left_inv hyB.1,
    (extChartAt I p).left_inv (mem_extChartAt_source p)] at hleft

/-- Openness of nondegeneracy on a compact subset of a single chart domain. -/
private theorem isOpen_nondegenerateOn_compact (x : M) {K : Set M}
    (hK : IsCompact K) (hKx : K ⊆ (extChartAt I x).source) :
    let _ := smoothVectorFieldTopology I M
    IsOpen {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ |
      ∀ p ∈ K, X p = 0 →
        Function.Bijective (fderiv ℝ (coordVF I x X) (extChartAt I x p))} := by
  let _ := smoothVectorFieldTopology I M
  let C : Set (extChartAt I x).target :=
    (Subtype.val : (extChartAt I x).target → E) ⁻¹' (extChartAt I x '' K)
  have hC_compact : IsCompact C := by
    have himg : IsCompact (extChartAt I x '' K) :=
      hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hKx)
    have hsub : extChartAt I x '' K ⊆ (extChartAt I x).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (extChartAt I x).map_source (hKx hp)
    exact (IsInducing.subtypeVal (t := (extChartAt I x).target)).isCompact_preimage'
      himg (by rwa [Subtype.range_coe])
  let Ω : Set (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target) :=
    {q | coordVF I x q.1 q.2.val ≠ 0} ∪
    {q | Function.Bijective (fderiv ℝ (coordVF I x q.1) q.2.val)}
  have hΩ_open : IsOpen Ω :=
    (isOpen_ne.preimage (continuous_coordVF_joint x)).union
      (isOpen_bijective_clm.preimage (continuous_fderiv_coordVF_joint x))
  have hopen := isOpen_forall_mem_of_isCompact hC_compact hΩ_open
  convert hopen using 1
  ext X
  simp only [mem_ofPred_eq, Ω, mem_union, C, mem_preimage, mem_image]
  constructor
  · intro hX u ⟨p, hpK, hpu⟩
    by_cases hXp : X p = 0
    · right
      rw [← hpu]
      exact hX p hpK hXp
    · left
      rw [← hpu]
      exact fun h0 ↦ hXp ((coordVF_eq_zero_iff x X (hKx hpK)).mp h0)
  · intro hX p hpK hXp
    have hu : extChartAt I x p ∈ (extChartAt I x).target :=
      (extChartAt I x).map_source (hKx hpK)
    rcases hX ⟨extChartAt I x p, hu⟩ ⟨p, hpK, rfl⟩ with hne | hbij
    · exfalso
      exact hne ((coordVF_eq_zero_iff x X (hKx hpK)).mpr hXp)
    · exact hbij

/-- Openness of being nowhere zero on a compact subset of a single chart domain. -/
private theorem isOpen_nonzeroOn_compact (x : M) {K : Set M}
    (hK : IsCompact K) (hKx : K ⊆ (extChartAt I x).source) :
    let _ := smoothVectorFieldTopology I M
    IsOpen {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | ∀ p ∈ K, X p ≠ 0} := by
  let _ := smoothVectorFieldTopology I M
  let C : Set (extChartAt I x).target :=
    (Subtype.val : (extChartAt I x).target → E) ⁻¹' (extChartAt I x '' K)
  have hC_compact : IsCompact C := by
    have himg : IsCompact (extChartAt I x '' K) :=
      hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hKx)
    have hsub : extChartAt I x '' K ⊆ (extChartAt I x).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (extChartAt I x).map_source (hKx hp)
    exact (IsInducing.subtypeVal (t := (extChartAt I x).target)).isCompact_preimage'
      himg (by rwa [Subtype.range_coe])
  let Ω : Set (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × (extChartAt I x).target) :=
    {q | coordVF I x q.1 q.2.val ≠ 0}
  have hΩ_open : IsOpen Ω :=
    isOpen_ne.preimage (continuous_coordVF_joint x)
  have hopen := isOpen_forall_mem_of_isCompact hC_compact hΩ_open
  convert hopen using 1
  ext X
  simp only [mem_ofPred_eq, Ω, C, mem_preimage, mem_image]
  constructor
  · intro hX u ⟨p, hpK, hpu⟩
    rw [← hpu]
    exact fun h0 ↦ hX p hpK ((coordVF_eq_zero_iff x X (hKx hpK)).mp h0)
  · intro hX p hpK hXp
    have hu : extChartAt I x p ∈ (extChartAt I x).target :=
      (extChartAt I x).map_source (hKx hpK)
    exact hX ⟨extChartAt I x p, hu⟩ ⟨p, hpK, rfl⟩
      ((coordVF_eq_zero_iff x X (hKx hpK)).mpr hXp)

omit [IsManifold I ∞ M] in
/-- Every point of `M` admits a compact neighborhood inside any open subset of its chart domain. -/
private theorem exists_compact_nhds_subset_chart (x : M) {V : Set M}
    (hV : IsOpen V) (hxV : x ∈ V) (hVsub : V ⊆ (extChartAt I x).source) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ x ∈ interior K := by
  have hopen : IsOpen (extChartAt I x '' V) := isOpen_extChartAt_image x hV hVsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (extChartAt I x x) ⟨x, hxV, rfl⟩
  have hcb_sub : closedBall (extChartAt I x x) (r / 2) ⊆ extChartAt I x '' V :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hcb_target : closedBall (extChartAt I x x) (r / 2) ⊆ (extChartAt I x).target := by
    intro u hu
    rcases hcb_sub hu with ⟨y, hyV, rfl⟩
    exact (extChartAt I x).map_source (hVsub hyV)
  let K : Set M := (extChartAt I x).symm '' closedBall (extChartAt I x x) (r / 2)
  refine ⟨K, (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono hcb_target), ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rcases hcb_sub hu with ⟨y, hyV, rfl⟩
    rwa [(extChartAt I x).left_inv (hVsub hyV)]
  · let W : Set M := (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' ball (extChartAt I x x) (r / 2)
    have hW_open : IsOpen W := isOpen_extChartAt_preimage' (I := I) x isOpen_ball
    have hW_sub : W ⊆ K := fun y hy ↦
      ⟨extChartAt I x y, ball_subset_closedBall hy.2, (extChartAt I x).left_inv hy.1⟩
    exact mem_interior.mpr ⟨W, hW_sub, hW_open,
      ⟨mem_extChartAt_source x, mem_ball_self (half_pos hr_pos)⟩⟩

end LocalChartAPI

section FinitenessAndOpenness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- A smooth vector field with nondegenerate equilibria on a compact boundaryless manifold has
finitely many zeros. -/
theorem finite_equilibria_of_isNondegenerateEquilibria
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsNondegenerateEquilibria I X) :
    {p : M | X p = 0}.Finite := by
  let Z : Set M := {p : M | X p = 0}
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    have hcont : ContinuousOn (fun y ↦ coordVF I x X (extChartAt I x y)) (extChartAt I x).source :=
      (contDiffOn_coordVF x X).continuousOn.comp (continuousOn_extChartAt x)
        (fun y hy ↦ (extChartAt I x).map_source hy)
    have hopen : IsOpen ((extChartAt I x).source ∩
        (fun y ↦ coordVF I x X (extChartAt I x y)) ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ne
    refine ⟨_, ?_, hopen, ⟨mem_extChartAt_source x, ?_⟩⟩
    · intro y hy hy0
      exact hy.2 ((coordVF_eq_zero_iff x X hy.1).mpr hy0)
    · exact fun h0 ↦ hx ((coordVF_eq_zero_iff x X (mem_extChartAt_source x)).mp h0)
  have hZ_compact : IsCompact Z := hZ_closed.isCompact
  have hisol : ∀ p ∈ Z, ∃ B : Set M, IsOpen B ∧ p ∈ B ∧ ∀ y ∈ B, y ∈ Z → y = p := by
    intro p hp
    obtain ⟨B, N, hB_open, hpB, _, _, hXN, huniq⟩ :=
      exists_uniform_isolated_zero_nhds X (hX p hp)
    exact ⟨B, hB_open, hpB, fun y hyB hyZ ↦ huniq X hXN hp y hyB hyZ⟩
  choose B hB_open hpB hB_uniq using hisol
  obtain ⟨t, ht_sub⟩ := hZ_compact.elim_nhds_subcover' B
    (fun p hp ↦ (hB_open p hp).mem_nhds (hpB p hp))
  refine (t.finite_toSet.image Subtype.val).subset fun y hy ↦ ?_
  obtain ⟨p, hp_mem, hyB⟩ := mem_iUnion₂.mp (ht_sub hy)
  have hyp : y = p.val := hB_uniq p.val p.property y hyB hy
  exact ⟨p, hp_mem, hyp.symm⟩

/-- The set of smooth vector fields with nondegenerate equilibria is open in
`smoothVectorFieldTopology`. -/
theorem isOpen_isNondegenerateEquilibria :
    let _ := smoothVectorFieldTopology I M
    IsOpen {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | IsNondegenerateEquilibria I X} := by
  let _ := smoothVectorFieldTopology I M
  have hcov : ∀ x : M, ∃ K : Set M, IsCompact K ∧ K ⊆ (extChartAt I x).source ∧ x ∈ interior K :=
    fun x ↦ exists_compact_nhds_subset_chart x (isOpen_extChartAt_source x)
      (mem_extChartAt_source x) Subset.rfl
  choose K hK_compact hK_sub hx_int using hcov
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ interior (K x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x, hx_int x⟩)
  have heq : {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | IsNondegenerateEquilibria I X} =
      ⋂ x ∈ t, {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ |
        ∀ p ∈ K x, X p = 0 →
          Function.Bijective (fderiv ℝ (coordVF I x X) (extChartAt I x p))} := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hX x _ p hpK hXp
      exact (bijective_fderiv_coordVF_iff X (hK_sub x hpK) hXp).mpr (hX p hXp)
    · intro hX p hXp
      obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht_cover (mem_univ p))
      have hpK : p ∈ K x := interior_subset hpx
      exact (bijective_fderiv_coordVF_iff X (hK_sub x hpK) hXp).mp (hX x hxt p hpK hXp)
  rw [heq]
  exact isOpen_biInter_finset fun x _ ↦ isOpen_nondegenerateOn_compact x (hK_compact x) (hK_sub x)

end FinitenessAndOpenness

section GenericDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- Smooth vector fields with nondegenerate equilibria are dense in `smoothVectorFieldTopology`. -/
private theorem dense_isNondegenerateEquilibria :
    let _ := smoothVectorFieldTopology I M
    Dense {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | IsNondegenerateEquilibria I X} := by
  classical
  let _ := smoothVectorFieldTopology I M
  let _ : IsTopologicalAddGroup Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    isTopologicalAddGroup_smoothVectorFieldTopology I M
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hlocal : ∀ x : M, ∃ (V K : Set M)
      (shiftVF : E →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IsCompact K ∧ K ⊆ V ∧ x ∈ interior K ∧
      Continuous shiftVF ∧
      (∀ v y, y ∈ V → mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (shiftVF v y) = v) := by
    intro x
    obtain ⟨V, shiftVF, hV_open, hxV, hV_sub, hshift_cont, _, hshift_eq⟩ :=
      exists_vectorField_chartShift (I := I) x (isOpen_extChartAt_source (I := I) x)
        (mem_extChartAt_source (I := I) x)
    have hV_src : V ⊆ (extChartAt I x).source := hV_sub.trans inter_subset_right
    obtain ⟨K, hK_compact, hKV, hx_int⟩ :=
      exists_compact_nhds_subset_chart x hV_open hxV hV_src
    exact ⟨V, K, shiftVF, hV_open, hxV, hV_src, hK_compact, hKV, hx_int, hshift_cont, hshift_eq⟩
  choose V K shiftVF hV_open _ hV_src hK_compact hKV hx_int hshift_cont hshift_eq using hlocal
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ interior (K x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x, hx_int x⟩)
  have hstep : ∀ s : Finset M, ∀ W : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      IsOpen W → W.Nonempty →
      ∃ X ∈ W, ∀ x ∈ s, ∀ p ∈ K x, X p = 0 →
        Function.Bijective (fderiv ℝ (coordVF I x X) (extChartAt I x p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W _ ⟨X, hXW⟩
      exact ⟨X, hXW, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    | @insert x s hxs ih =>
      intro W hW_open hW_ne
      obtain ⟨X₁, hX₁W, hX₁s⟩ := ih W hW_open hW_ne
      let W₁ : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
        W ∩ ⋂ y ∈ s, {Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ |
          ∀ p ∈ K y, Z p = 0 →
            Function.Bijective (fderiv ℝ (coordVF I y Z) (extChartAt I y p))}
      have hW₁_open : IsOpen W₁ :=
        hW_open.inter (isOpen_biInter_finset fun y _ ↦
          isOpen_nondegenerateOn_compact y (hK_compact y) ((hKV y).trans (hV_src y)))
      have hX₁W₁ : X₁ ∈ W₁ := ⟨hX₁W, mem_iInter₂.mpr hX₁s⟩
      let O : Set E := {v : E | X₁ + shiftVF x v ∈ W₁}
      have hO_open : IsOpen O :=
        hW₁_open.preimage (continuous_const.add (hshift_cont x))
      have hO_ne : O.Nonempty := ⟨0, by simpa [O] using hX₁W₁⟩
      let g : E → E := fun u ↦ -(coordVF I x X₁ u)
      let C : Set E := extChartAt I x '' K x
      have hg_diff : ∀ u ∈ C, DifferentiableAt ℝ g u := by
        rintro _ ⟨p, hpK, rfl⟩
        exact (differentiableAt_coordVF x X₁
          ((extChartAt I x).map_source (hV_src x (hKV x hpK)))).neg
      have hdense := TauCeti.dense_setOf_forall_surjective_fderiv (f := g) (s := C) hg_diff rfl
      obtain ⟨v, hvO, hv_reg⟩ := hdense.inter_open_nonempty O hO_open hO_ne
      refine ⟨X₁ + shiftVF x v, hvO.1, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hys
      · subst hyx
        intro p hpK hXp
        have hpV : p ∈ V y := hKV y hpK
        have hp_src : p ∈ (extChartAt I y).source := hV_src y hpV
        let u : E := extChartAt I y p
        have hV_img_open : IsOpen (extChartAt I y '' V y) :=
          isOpen_extChartAt_image y (hV_open y) (hV_src y)
        have hshift_eqOn : ∀ w ∈ extChartAt I y '' V y,
            coordVF I y (X₁ + shiftVF y v) w = -g w + v := by
          rintro _ ⟨q, hqV, rfl⟩
          have hq_src : q ∈ (extChartAt I y).source := hV_src y hqV
          rw [coordVF_add_apply y X₁ (shiftVF y v) ((extChartAt I y).map_source hq_src),
            coordVF_eq_mfderiv y (shiftVF y v) hq_src, hshift_eq y v q hqV]
          simp [g]
        have hgu : g u = v := by
          have h0 : coordVF I y (X₁ + shiftVF y v) u = 0 :=
            (coordVF_eq_zero_iff y (X₁ + shiftVF y v) hp_src).mpr hXp
          rw [hshift_eqOn u ⟨p, hpV, rfl⟩, add_comm, ← sub_eq_add_neg, sub_eq_zero] at h0
          exact h0.symm
        have hsurj_g : Function.Surjective (fderiv ℝ g u) := hv_reg u ⟨p, hpK, rfl⟩ hgu
        have hev : coordVF I y (X₁ + shiftVF y v) =ᶠ[𝓝 u] (fun w ↦ -g w + v) := by
          filter_upwards [hV_img_open.mem_nhds ⟨p, hpV, rfl⟩] with w hw
          exact hshift_eqOn w hw
        have hfderiv_eq : fderiv ℝ (coordVF I y (X₁ + shiftVF y v)) u = -(fderiv ℝ g u) := by
          rw [hev.fderiv_eq]
          exact (((hg_diff u ⟨p, hpK, rfl⟩).hasFDerivAt.neg).add_const v).fderiv
        rw [hfderiv_eq]
        have hsurj : Function.Surjective (-(fderiv ℝ g u)) := by
          intro w
          obtain ⟨z, hz⟩ := hsurj_g (-w)
          exact ⟨z, by simp [hz]⟩
        have hinj : Function.Injective (-(fderiv ℝ g u)) :=
          LinearMap.injective_iff_surjective.mpr hsurj
        exact ⟨hinj, hsurj⟩
      · exact mem_iInter₂.mp hvO.2 y hys
  rw [dense_iff_inter_open]
  intro W hW_open hW_ne
  obtain ⟨X, hXW, hX_cov⟩ := hstep t W hW_open hW_ne
  refine ⟨X, hXW, ?_⟩
  intro p hXp
  obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht_cover (mem_univ p))
  have hpK : p ∈ K x := interior_subset hpx
  exact (bijective_fderiv_coordVF_iff X ((hKV x).trans (hV_src x) hpK) hXp).mp
    (hX_cov x hxt p hpK hXp)

/-- Openness of being nowhere zero on any compact subset `K ⊆ M`. -/
private theorem isOpen_nonzeroOn_compact_global {K : Set M} (hK : IsCompact K) :
    let _ := smoothVectorFieldTopology I M
    IsOpen {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | ∀ p ∈ K, X p ≠ 0} := by
  let _ := smoothVectorFieldTopology I M
  have hcov : ∀ x : M, ∃ C : Set M, IsCompact C ∧ C ⊆ (extChartAt I x).source ∧ x ∈ interior C :=
    fun x ↦ exists_compact_nhds_subset_chart x (isOpen_extChartAt_source x)
      (mem_extChartAt_source x) Subset.rfl
  choose C hC_compact hC_sub hx_int using hcov
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ interior (C x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x, hx_int x⟩)
  have heq : {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | ∀ p ∈ K, X p ≠ 0} =
      ⋂ x ∈ t, {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | ∀ p ∈ K ∩ C x, X p ≠ 0} := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hX x _ p hp
      exact hX p hp.1
    · intro hX p hpK
      obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht_cover (mem_univ p))
      exact hX x hxt p ⟨hpK, interior_subset hpx⟩
  rw [heq]
  refine isOpen_biInter_finset fun x _ ↦ ?_
  have hKC : IsCompact (K ∩ C x) := hK.inter_right (hC_compact x).isClosed
  exact isOpen_nonzeroOn_compact x hKC (inter_subset_right.trans (hC_sub x))

/-- Given `X` with nondegenerate equilibria `Z`, there is an open neighborhood `W_Z` of `X` such
that any `Y ∈ W_Z` vanishing on `Z` has zero set equal to `Z`. -/
private theorem exists_nhds_eq_zeroSet_of_isNondegenerateEquilibria
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : IsNondegenerateEquilibria I X) (Z : Finset M)
    (hZ : ∀ p : M, p ∈ Z ↔ X p = 0) :
    let _ := smoothVectorFieldTopology I M
    ∃ W_Z : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, IsOpen W_Z ∧ X ∈ W_Z ∧
      ∀ Y ∈ W_Z, (∀ q ∈ Z, Y q = 0) → ∀ y : M, Y y = 0 → y ∈ Z := by
  let _ := smoothVectorFieldTopology I M
  have hisol : ∀ q : Z, ∃ (B : Set M) (N : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      IsOpen B ∧ q.val ∈ B ∧ IsOpen N ∧ X ∈ N ∧
      ∀ Y ∈ N, Y q.val = 0 → ∀ y ∈ B, Y y = 0 → y = q.val := by
    intro q
    have hXq : X q.val = 0 := (hZ q.val).mp q.property
    obtain ⟨B, N, hB_open, hqB, _, hN_open, hXN, huniq⟩ :=
      exists_uniform_isolated_zero_nhds X (hX q.val hXq)
    exact ⟨B, N, hB_open, hqB, hN_open, hXN, huniq⟩
  choose B N hB_open hqB hN_open hXN huniq using hisol
  let U_all : Set M := ⋃ q : Z, B q
  have hU_open : IsOpen U_all := isOpen_iUnion hB_open
  have hK_compact : IsCompact U_allᶜ := hU_open.isClosed_compl.isCompact
  let N_out : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    {Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | ∀ y ∈ U_allᶜ, Y y ≠ 0}
  have hN_out_open : IsOpen N_out := isOpen_nonzeroOn_compact_global hK_compact
  have hXN_out : X ∈ N_out := by
    intro y hy hXy
    have hyZ : y ∈ Z := (hZ y).mpr hXy
    exact hy (mem_iUnion.mpr ⟨⟨y, hyZ⟩, hqB ⟨y, hyZ⟩⟩)
  let W_Z : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := N_out ∩ ⋂ q : Z, N q
  refine ⟨W_Z, hN_out_open.inter (isOpen_iInter_of_finite hN_open),
    ⟨hXN_out, mem_iInter.mpr hXN⟩, ?_⟩
  intro Y ⟨hYN_out, hYN⟩ hYZ y hYy
  by_cases hyU : y ∈ U_all
  · obtain ⟨q, hyB⟩ := mem_iUnion.mp hyU
    have hyq : y = q.val := huniq q Y (mem_iInter.mp hYN q) (hYZ q.val q.property) y hyB hYy
    exact hyq ▸ q.property
  · exact (hYN_out y hyU hYy).elim

/-- Smooth vector fields with nondegenerate, finite equilibria admitting cyclic covectors are
dense in `smoothVectorFieldTopology`. -/
theorem dense_finite_cyclic_equilibria :
    let _ := smoothVectorFieldTopology I M
    Dense {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ |
      IsNondegenerateEquilibria I X ∧
      {p : M | X p = 0}.Finite ∧
      ∀ p : M, X p = 0 →
        ∃ α : E →L[ℝ] ℝ,
          Function.Injective (fun v : E ↦ fun m : Fin (Module.finrank ℝ E) ↦
            α (((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
              (extChartAt I p p)) ^ m.val) v))} := by
  classical
  let _ := smoothVectorFieldTopology I M
  let _ : IsTopologicalAddGroup Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    isTopologicalAddGroup_smoothVectorFieldTopology I M
  let _ : ContinuousSMul ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    continuousSMul_smoothVectorFieldTopology I M
  rw [dense_iff_inter_open]
  intro W hW_open hW_ne
  obtain ⟨X₁, hX₁W, hX₁_nondeg⟩ :=
    dense_isNondegenerateEquilibria.inter_open_nonempty W hW_open hW_ne
  let Z : Finset M := (finite_equilibria_of_isNondegenerateEquilibria hX₁_nondeg).toFinset
  have hZ₁ : ∀ p : M, p ∈ Z ↔ X₁ p = 0 := fun p ↦ by
    simp [Z]
  let W₁ : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    W ∩ {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ | IsNondegenerateEquilibria I X}
  have hW₁_open : IsOpen W₁ := hW_open.inter isOpen_isNondegenerateEquilibria
  have hX₁W₁ : X₁ ∈ W₁ := ⟨hX₁W, hX₁_nondeg⟩
  let IsCyclicAt (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (p : M) : Prop :=
    ∃ α : E →L[ℝ] ℝ,
      Function.Injective (fun v : E ↦ fun m : Fin (Module.finrank ℝ E) ↦
        α (((fderiv ℝ (coordVF I p X) (extChartAt I p p)) ^ m.val) v))
  have hind : ∀ S : Finset M, S ⊆ Z →
      ∃ X ∈ W₁, (∀ p : M, p ∈ Z ↔ X p = 0) ∧ ∀ p ∈ S, IsCyclicAt X p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨X₁, hX₁W₁, hZ₁, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | @insert p S hpS ih =>
      intro hSsub
      have hpZ : p ∈ Z := hSsub (Finset.mem_insert_self p S)
      have hSsub' : S ⊆ Z := (Finset.subset_insert p S).trans hSsub
      obtain ⟨X, hXW₁, hXZ, hXcyc⟩ := ih hSsub'
      obtain ⟨W_Z, hW_Z_open, hXW_Z, hW_Z_spec⟩ :=
        exists_nhds_eq_zeroSet_of_isNondegenerateEquilibria X hXW₁.2 Z hXZ
      let W' : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := W₁ ∩ W_Z
      have hW'_open : IsOpen W' := hW₁_open.inter hW_Z_open
      have hXW' : X ∈ W' := ⟨hXW₁, hXW_Z⟩
      -- Separate `p` from every `q ∈ Z.erase p` by disjoint open neighborhoods.
      have hsep : ∀ q : Z.erase p, ∃ (A B : Set M),
          IsOpen A ∧ IsOpen B ∧ p ∈ A ∧ q.val ∈ B ∧ Disjoint A B :=
        fun q ↦ t2_separation (Finset.ne_of_mem_erase q.property).symm
      choose A B hA_open hB_open hpA hqB hAB_disj using hsep
      let U_p : Set M := ⋂ q : Z.erase p, A q
      have hU_p_open : IsOpen U_p := isOpen_iInter_of_finite hA_open
      have hp_U_p : p ∈ U_p := mem_iInter.mpr hpA
      let A_p : E →L[ℝ] E := fderiv ℝ (coordVF I p X) (extChartAt I p p)
      obtain ⟨C_p, α_p, hC_p⟩ := exists_cyclic_nonresonant_add_smul_Ioo A_p 0
      obtain ⟨V_p, Y_p, hV_p_open, hpV_p, hV_p_sub, hY_p_out, hY_p_zero, hY_p_lin⟩ :=
        exists_vectorField_chartLinear (I := I) p hU_p_open hp_U_p C_p
      have hcont_line : Continuous (fun t : ℝ ↦ X + t • Y_p) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hopen_t : IsOpen {t : ℝ | X + t • Y_p ∈ W'} := hW'_open.preimage hcont_line
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen_t 0 (by simpa using hXW')
      obtain ⟨t, htIoo, _, _, ht_cyc⟩ := hC_p ε hε_pos
      have ht_mem : X + t • Y_p ∈ W' := by
        apply hε_ball
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos htIoo.1]
        exact htIoo.2
      let X' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := X + t • Y_p
      have hX'_zero_on_Z : ∀ q ∈ Z, X' q = 0 := by
        intro q hqZ
        have hXq : X q = 0 := (hXZ q).mp hqZ
        by_cases hqp : q = p
        · subst hqp
          change X q + t • Y_p q = 0
          rw [hXq, hY_p_zero, smul_zero, add_zero]
        · have hq_erase : q ∈ Z.erase p := Finset.mem_erase.mpr ⟨hqp, hqZ⟩
          have hq_notU : q ∉ U_p := fun hqU ↦
            (hAB_disj ⟨q, hq_erase⟩).le_bot ⟨mem_iInter.mp hqU ⟨q, hq_erase⟩, hqB ⟨q, hq_erase⟩⟩
          change X q + t • Y_p q = 0
          rw [hXq, hY_p_out q hq_notU, smul_zero, add_zero]
      have hX'Z : ∀ q : M, q ∈ Z ↔ X' q = 0 := fun q ↦
        ⟨hX'_zero_on_Z q, hW_Z_spec X' ht_mem.2 hX'_zero_on_Z q⟩
      refine ⟨X', ht_mem.1, hX'Z, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with hqp | hqS
      · -- At `p`, the chart derivative of `X'` is `A_p + t • C_p`.
        subst hqp
        have hV_p_src : V_p ⊆ (extChartAt I q).source := hV_p_sub.trans inter_subset_right
        have hV_p_img_open : IsOpen (extChartAt I q '' V_p) :=
          isOpen_extChartAt_image q hV_p_open hV_p_src
        have hev : coordVF I q X' =ᶠ[𝓝 (extChartAt I q q)]
            (fun u ↦ coordVF I q X u + t • C_p (u - extChartAt I q q)) := by
          filter_upwards [hV_p_img_open.mem_nhds ⟨q, hpV_p, rfl⟩] with u hu
          rcases hu with ⟨y, hyV, rfl⟩
          have hy_src : y ∈ (extChartAt I q).source := hV_p_src hyV
          have hy_tgt : extChartAt I q y ∈ (extChartAt I q).target :=
            (extChartAt I q).map_source hy_src
          rw [coordVF_add_apply q X (t • Y_p) hy_tgt, coordVF_smul_apply q t Y_p hy_tgt,
            coordVF_eq_mfderiv q Y_p hy_src, hY_p_lin y hyV]
        have hfderiv_p : fderiv ℝ (coordVF I q X') (extChartAt I q q) = A_p + t • C_p := by
          rw [hev.fderiv_eq]
          have h1 : HasFDerivAt (coordVF I q X) A_p (extChartAt I q q) :=
            (differentiableAt_coordVF q X (mem_extChartAt_target q)).hasFDerivAt
          have h2 : HasFDerivAt (fun u : E ↦ t • C_p (u - extChartAt I q q))
              (t • C_p) (extChartAt I q q) := by
            have hsub : HasFDerivAt (fun u : E ↦ u - extChartAt I q q)
                (ContinuousLinearMap.id ℝ E) (extChartAt I q q) :=
              (hasFDerivAt_id _).sub_const _
            simpa only [Function.comp_def, ContinuousLinearMap.comp_id, smul_apply] using
              (t • C_p).hasFDerivAt.comp (extChartAt I q q) hsub
          exact (h1.add h2).fderiv
        refine ⟨α_p, ?_⟩
        simpa only [hfderiv_p] using ht_cyc
      · -- At `q ∈ S`, `q ≠ p`, so `Y_p` vanishes on the open neighborhood `B q` of `q`.
        have hqp : q ≠ p := fun h ↦ hpS (h ▸ hqS)
        have hq_erase : q ∈ Z.erase p := Finset.mem_erase.mpr ⟨hqp, hSsub' hqS⟩
        let V_q : Set M := B ⟨q, hq_erase⟩ ∩ (extChartAt I q).source
        have hV_q_open : IsOpen V_q :=
          (hB_open ⟨q, hq_erase⟩).inter (isOpen_extChartAt_source q)
        have hqV_q : q ∈ V_q := ⟨hqB ⟨q, hq_erase⟩, mem_extChartAt_source q⟩
        have hV_q_img_open : IsOpen (extChartAt I q '' V_q) :=
          isOpen_extChartAt_image q hV_q_open inter_subset_right
        have hev : coordVF I q X' =ᶠ[𝓝 (extChartAt I q q)] coordVF I q X := by
          filter_upwards [hV_q_img_open.mem_nhds ⟨q, hqV_q, rfl⟩] with u hu
          rcases hu with ⟨y, hyV, rfl⟩
          have hy_tgt : extChartAt I q y ∈ (extChartAt I q).target :=
            (extChartAt I q).map_source hyV.2
          have hy_notU : y ∉ U_p := fun hyU ↦
            (hAB_disj ⟨q, hq_erase⟩).le_bot ⟨mem_iInter.mp hyU ⟨q, hq_erase⟩, hyV.1⟩
          have hY0 : coordVF I q Y_p (extChartAt I q y) = 0 :=
            (coordVF_eq_zero_iff q Y_p hyV.2).mpr (hY_p_out y hy_notU)
          rw [coordVF_add_apply q X (t • Y_p) hy_tgt, coordVF_smul_apply q t Y_p hy_tgt,
            hY0, smul_zero, add_zero]
        have hfderiv_q :
            fderiv ℝ (coordVF I q X') (extChartAt I q q) =
              fderiv ℝ (coordVF I q X) (extChartAt I q q) :=
          hev.fderiv_eq
        obtain ⟨α_q, hα_q⟩ := hXcyc q hqS
        exact ⟨α_q, by simpa only [hfderiv_q] using hα_q⟩
  obtain ⟨X_fin, hX_fin_W₁, hX_fin_Z, hX_fin_cyc⟩ := hind Z Finset.Subset.rfl
  refine ⟨X_fin, hX_fin_W₁.1, hX_fin_W₁.2,
    finite_equilibria_of_isNondegenerateEquilibria hX_fin_W₁.2, ?_⟩
  intro p hXp
  exact hX_fin_cyc p ((hX_fin_Z p).mpr hXp)

end GenericDensity

end Dynamics
