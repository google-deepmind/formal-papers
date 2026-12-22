/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.DifferentialReconstruction
public import TauCeti.Geometry.Diffeomorphism.Topology
import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Continuity and Openness of Differential and Delay Reconstruction Maps

This module establishes the continuity of Lie differentiation, iterated Lie derivatives,
differential reconstruction maps, and delay-coordinate reconstruction maps in the canonical
`C^∞` weak Whitney topologies, together with the openness of the corresponding smooth embedding
loci on compact boundaryless manifolds and supporting topological vector space and compact
separation lemmas, entirely under standard Lean axioms.

## Main definitions

* `Dynamics.differentialReconstructionMap`: the bundled `C^∞` differential reconstruction map
  `x ↦ (h(x), L_X h(x), …, L_X^{m - 1} h(x))` valued in `EuclideanSpace ℝ (Fin m)`.
* `Dynamics.delayTupleMap`: the bundled `C^∞` delay-coordinate reconstruction map
  `x ↦ (h(x), h(φ(x)), …, h(φ^{m - 1}(x)))` valued in `EuclideanSpace ℝ (Fin m)`.

## Main results

* `Dynamics.continuous_vectorFieldDerivation_manifoldWeakWhitney`: the bilinear pairing
  `(X, f) ↦ TauCeti.vectorFieldDerivation X f` is jointly continuous from
  `smoothVectorFieldTopology × ContMDiffMap.manifoldWeakWhitneyTopology` into
  `ContMDiffMap.manifoldWeakWhitneyTopology`.
* `Dynamics.continuous_iteratedSmoothLieDeriv_manifoldWeakWhitney`: for every `k : ℕ`,
  `(X, h) ↦ iteratedSmoothLieDeriv X h k` is jointly continuous.
* `Dynamics.continuous_differentialReconstructionMap`: for every `m : ℕ`,
  `(X, h) ↦ differentialReconstructionMap X h m` is jointly continuous.
* `Dynamics.continuous_delayTupleMap`: for every `m : ℕ`,
  `(φ, h) ↦ delayTupleMap φ h m` is jointly continuous from
  `Diffeomorph.weakWhitneyTopology × ContMDiffMap.manifoldWeakWhitneyTopology` into
  `ContMDiffMap.manifoldWeakWhitneyTopology`.
* `Dynamics.isOpen_differentialReconstruction_isSmoothEmbedding` and
  `Dynamics.isOpen_delayTuple_isSmoothEmbedding`: on a compact boundaryless manifold, the loci of
  pairs `(X, h)` and `(φ, h)` whose reconstruction maps are smooth embeddings are open.
* `Dynamics.continuous_add_manifoldWeakWhitney`, `Dynamics.continuous_smul_manifoldWeakWhitney`,
  `Dynamics.continuous_finsetLinearComb_manifoldWeakWhitney`, and
  `Dynamics.isOpen_setOf_forall_ne_on_compact`: topological vector space and compact-separation
  openness helpers for perturbation and density arguments.

## References

* F. Takens, *Detecting strange attractors in turbulence*, in Dynamical Systems and Turbulence,
  Warwick 1980, Lecture Notes in Math. 898, Springer, 1981, pp. 366–381.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
-/

public section

open Bundle Filter Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Dynamics

section BundledMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The bundled `C^∞` differential reconstruction map of order `m` associated to a smooth vector
field `X` and smooth scalar observable `h`, sending `x ∈ M` to
`(h(x), L_X h(x), …, L_X^{m - 1} h(x)) ∈ EuclideanSpace ℝ (Fin m)`. -/
noncomputable def differentialReconstructionMap
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯ :=
  ⟨differentialReconstruction X h m, contMDiff_differentialReconstruction X h m⟩

/-- Definitional characterization of the underlying function of `differentialReconstructionMap`. -/
theorem coe_differentialReconstructionMap
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    ⇑(differentialReconstructionMap X h m) = differentialReconstruction X h m := by
  rfl

/-- Pointwise evaluation of `differentialReconstructionMap`. -/
@[simp, grind =]
theorem differentialReconstructionMap_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) :
    differentialReconstructionMap X h m x =
      WithLp.toLp 2 (fun k : Fin m ↦ iteratedSmoothLieDeriv X h k.val x) := by
  rw [coe_differentialReconstructionMap, differentialReconstruction_apply]

end BundledMaps

section DelayTupleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The bundled `C^∞` delay-coordinate reconstruction map of order `m` associated to a smooth
self-diffeomorphism `φ` and smooth scalar observable `h`, sending `x ∈ M` to
`(h(x), h(φ(x)), …, h(φ^{m - 1}(x))) ∈ EuclideanSpace ℝ (Fin m)`. -/
noncomputable def delayTupleMap
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯ :=
  ⟨fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x)), by
    have hpi : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞
        (fun x : M ↦ fun k : Fin m ↦ h (φ^[k.val] x)) := by
      refine contMDiff_pi_module_iff.mpr fun k ↦ ?_
      have hpow : ContMDiff I I ∞ (φ^[k.val]) := by
        rw [← Diffeomorph.coe_pow φ k.val]
        exact (φ ^ k.val).contMDiff
      exact h.contMDiff.comp hpow
    have heq : ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        (fun x : M ↦ fun k : Fin m ↦ h (φ^[k.val] x)) =
        fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x)) := rfl
    rw [← heq]
    exact (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.contMDiff.comp hpi⟩

/-- Unapplied characterization of the underlying function of `delayTupleMap`. -/
theorem coe_delayTupleMap (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    ⇑(delayTupleMap φ h m) = fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x)) := by
  rfl

/-- Pointwise evaluation of `delayTupleMap`. -/
@[simp, grind =]
theorem delayTupleMap_apply (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) :
    delayTupleMap φ h m x = WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x)) := by
  rfl

end DelayTupleMap

section TopologicalVectorSpaceHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} [IsManifold I n M]

/-- Addition of vector-valued `C^n` manifold maps is jointly continuous in the weak Whitney
topology. -/
theorem continuous_add_manifoldWeakWhitney :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(𝕜, F)) (N := F) (n := n)
    Continuous (fun p : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × C^n⟮I, M; 𝓘(𝕜, F), F⟯ ↦ p.1 + p.2) := by
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(𝕜, F)) (N := F) (n := n)
  have _ : IsTopologicalAddGroup C^n⟮I, M; 𝓘(𝕜, F), F⟯ :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  exact continuous_add

/-- Scalar multiplication of vector-valued `C^n` manifold maps is jointly continuous in the weak
Whitney topology. -/
theorem continuous_smul_manifoldWeakWhitney :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(𝕜, F)) (N := F) (n := n)
    Continuous (fun p : 𝕜 × C^n⟮I, M; 𝓘(𝕜, F), F⟯ ↦ p.1 • p.2) := by
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(𝕜, F)) (N := F) (n := n)
  have _ : ContinuousSMul 𝕜 C^n⟮I, M; 𝓘(𝕜, F), F⟯ :=
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney
      (I := I) (M := M) (F := F) (n := n)).continuousSMul
  exact continuous_smul

private lemma continuous_finset_sum_aux {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite linear combinations `a ↦ h₀ + ∑ i, a i • ψ i` depend continuously on the scalar
coefficients `a : ι → 𝕜` in the weak Whitney topology. -/
theorem continuous_finsetLinearComb_manifoldWeakWhitney
    {ι : Type*} [Fintype ι]
    (h₀ : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (ψ : ι → C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(𝕜, F)) (N := F) (n := n)
    Continuous (fun a : ι → 𝕜 ↦ h₀ + ∑ i : ι, a i • ψ i) := by
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(𝕜, F)) (N := F) (n := n)
  have _ : IsTopologicalAddGroup C^n⟮I, M; 𝓘(𝕜, F), F⟯ :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  have _ : ContinuousSMul 𝕜 C^n⟮I, M; 𝓘(𝕜, F), F⟯ :=
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney
      (I := I) (M := M) (F := F) (n := n)).continuousSMul
  refine continuous_const.add (continuous_finset_sum_aux Finset.univ _ fun i _ ↦ ?_)
  exact (continuous_apply i).smul continuous_const

end TopologicalVectorSpaceHelpers

section CompactSeparation

/-- If a parameterized family `F : P → M → Y` into a Hausdorff space `Y` is jointly continuous in
`(p, x)`, then for any compact set `K ⊆ M × M`, the locus of parameters `p` separating every pair
`(x, y) ∈ K` is open. -/
theorem isOpen_setOf_forall_ne_on_compact_of_continuous
    {P M Y : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
    {F : P → M → Y} (hF : Continuous (fun q : P × M ↦ F q.1 q.2))
    {K : Set (M × M)} (hK : IsCompact K) :
    IsOpen {p : P | ∀ q ∈ K, F p q.1 ≠ F p q.2} := by
  rw [isOpen_iff_eventually]
  intro p₀ hp₀
  let evalPair : P × (M × M) → Y × Y := fun z ↦ (F z.1 z.2.1, F z.1 z.2.2)
  have heval : Continuous evalPair :=
    (hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hD_open : IsOpen (evalPair ⁻¹' (Set.diagonal Y)ᶜ) :=
    isClosed_diagonal.isOpen_compl.preimage heval
  have hsub : ({p₀} : Set P) ×ˢ K ⊆ evalPair ⁻¹' (Set.diagonal Y)ᶜ := by
    rintro ⟨p, x, y⟩ ⟨rfl, hxy⟩ heq
    exact hp₀ (x, y) hxy heq
  obtain ⟨U, V, hU_open, _, hp₀U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hD_open hsub
  exact Filter.eventually_of_mem (hU_open.mem_nhds (hp₀U (mem_singleton p₀))) fun p hp q hq ↦
    hUV (mk_mem_prod hp (hKV hq))

/-- For a continuous family `Φ : P → C^n⟮I, M; J, N⟯` into a Hausdorff manifold `N` (with the weak
Whitney topology) and a compact set `K ⊆ M × M`, the set of parameters `p` for which `Φ p`
separates all pairs in `K` is open. -/
theorem isOpen_setOf_forall_ne_on_compact
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
    {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
    {P : Type*} [TopologicalSpace P]
    {Φ : P → C^n⟮I, M; J, N⟯}
    (hΦ : @Continuous P C^n⟮I, M; J, N⟯ _
      (ContMDiffMap.manifoldWeakWhitneyTopology (I := I) (M := M) (J := J) (N := N) (n := n)) Φ)
    {K : Set (M × M)} (hK : IsCompact K) :
    IsOpen {p : P | ∀ q ∈ K, Φ p q.1 ≠ Φ p q.2} := by
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := J) (N := N) (n := n)
  have heval : Continuous (fun q : P × M ↦ Φ q.1 q.2) :=
    (ContMDiffMap.continuous_eval_manifoldWeakWhitney (I := I) (M := M) (J := J) (N := N)
      (n := n)).comp (hΦ.prodMap continuous_id)
  exact isOpen_setOf_forall_ne_on_compact_of_continuous heval hK

end CompactSeparation

section VectorFieldDerivationContinuity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma extChartAt_trivializationBase_target_eq (x : M) :
    let e := trivializationAt E (TangentSpace I) x
    let U : Opens M := ⟨e.baseSet, e.open_baseSet⟩
    let xU : U := ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
    (extChartAt I xU).target = (extChartAt I x).target := by
  intro e U xU
  rw [U.extChartAt_target_eq xU]
  ext z
  simp only [mem_inter_iff, mem_preimage, xU, and_iff_left_iff_imp]
  intro hz
  have hsrc : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target hz
  simpa only [U, e, Opens.coe_mk, TangentBundle.trivializationAt_baseSet] using hsrc

private lemma vectorFieldDerivation_comp_extChartAt_symm_eq
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; 𝕜⟯) (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) :
    let e := trivializationAt E (TangentSpace I) x
    let U : Opens M := ⟨e.baseSet, e.open_baseSet⟩
    let xU : U := ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
    (TauCeti.vectorFieldDerivation X f ∘ (extChartAt I x).symm) z =
      fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z
        ((e.frameCoordinates (U := U) Subset.rfl X ∘ (extChartAt I xU).symm) z) := by
  intro e U xU
  have hzU : z ∈ (extChartAt I xU).target := by
    rwa [extChartAt_trivializationBase_target_eq x]
  have hcoe : ((extChartAt I xU).symm z : M) = (extChartAt I x).symm z :=
    U.coe_extChartAt_symm_apply xU hzU
  set y : M := (extChartAt I x).symm z
  have hy_src : y ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target hz
  have hy_base : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hy_src
  have hy_chart : extChartAt I x y = z := (extChartAt I x).right_inv hz
  set v : E := (e ⟨y, X y⟩).2
  have hframe_eq :
      (e.frameCoordinates (U := U) Subset.rfl X ∘ (extChartAt I xU).symm) z = v := by
    rw [Function.comp_apply, Bundle.Trivialization.frameCoordinates_apply]
    generalize ((extChartAt I xU).symm z : M) = w at hcoe ⊢
    subst hcoe
    rfl
  rw [Function.comp_apply, ContMDiffSection.vectorFieldDerivation_apply_apply, hframe_eq]
  have hXy : X y = e.symmL 𝕜 y v := by
    rw [e.symmL_apply hy_base, e.symm_apply_apply_mk hy_base]
  have hsymmL : e.symmL 𝕜 y = mfderiv[range I] (extChartAt I x).symm z := by
    rw [← hy_chart]
    exact TangentBundle.symmL_trivializationAt hy_src
  have hf_mdiff : MDifferentiableAt I 𝓘(𝕜, 𝕜) f y :=
    (f.contMDiff.mdifferentiable (by simp)) y
  have hchart_mdiff : MDifferentiableWithinAt 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have huniq : UniqueMDiffWithinAt 𝓘(𝕜, E) (range I) z :=
    I.uniqueMDiffOn z (extChartAt_target_subset_range x hz)
  have hcomp :
      mfderivWithin 𝓘(𝕜, E) 𝓘(𝕜, 𝕜) (f ∘ (extChartAt I x).symm) (range I) z =
        (mfderiv I 𝓘(𝕜, 𝕜) f y).comp
          (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z) :=
    mfderiv_comp_mfderivWithin z hf_mdiff hchart_mdiff huniq
  have hmvf : mvfderiv I f y (X y) =
      fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) z v := by
    let vT : TangentSpace 𝓘(𝕜, E) z := v
    have hXy' : X y = (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z) vT := by
      rw [hXy, hsymmL]
      rfl
    change mfderiv I 𝓘(𝕜, 𝕜) f y (X y) = _
    rw [hXy', ← ContinuousLinearMap.comp_apply, ← hcomp, mfderivWithin_eq_fderivWithin]
    rfl
  rw [hmvf]
  have hnhds_eq : 𝓝[(extChartAt I x).target] z = 𝓝[range I] z :=
    le_antisymm (nhdsWithin_mono z (extChartAt_target_subset_range x))
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (extChartAt_target_mem_nhdsWithin_of_mem hz)))
  rw [fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp hnhds_eq.symm)]

private lemma norm_iteratedFDerivWithin_fderivWithin_eq
    {g : E → 𝕜} {s : Set E} (hs : UniqueDiffOn 𝕜 s) {z : E} (hz : z ∈ s) (i : ℕ) :
    ‖iteratedFDerivWithin 𝕜 i (fderivWithin 𝕜 g s) s z‖ =
      ‖iteratedFDerivWithin 𝕜 (i + 1) g s z‖ := by
  rw [iteratedFDerivWithin_succ_eq_comp_right hs hz, Function.comp_apply,
    LinearIsometryEquiv.norm_map]

private lemma chartDerivativeSeminorm_vectorFieldDerivation_le
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; 𝕜⟯) (x : M) (K : Compacts (extChartAt I x).target) (m : ℕ) :
    let e := trivializationAt E (TangentSpace I) x
    let U : Opens M := ⟨e.baseSet, e.open_baseSet⟩
    let xU : U := ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
    let hU : (U : Set M) ⊆ e.baseSet := Subset.rfl
    let K' : Compacts (extChartAt I xU).target :=
      K.map (Homeomorph.setCongr (extChartAt_trivializationBase_target_eq x).symm)
        (Homeomorph.setCongr (extChartAt_trivializationBase_target_eq x).symm).continuous
    ContMDiffMap.chartDerivativeSeminorm x K m (WithTop.coe_le_coe.mpr le_top)
        (TauCeti.vectorFieldDerivation X f) ≤
      (2 : ℝ) ^ m *
        ContMDiffMap.chartCkSeminorm x K (m + 1) (WithTop.coe_le_coe.mpr le_top) f *
        e.chartCkSeminorm hU xU K' m (WithTop.coe_le_coe.mpr le_top) X := by
  intro e U xU hU K'
  let s : Set E := (extChartAt I x).target
  have hs_eq : (extChartAt I xU).target = s := extChartAt_trivializationBase_target_eq x
  have hs_uniq : UniqueDiffOn 𝕜 s := uniqueDiffOn_extChartAt_target x
  let A : E → E →L[𝕜] 𝕜 := fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) s
  let g : E → E := e.frameCoordinates hU X ∘ (extChartAt I xU).symm
  have hf_cd : ContDiffOn 𝕜 ∞ (f ∘ (extChartAt I x).symm) s :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hm_le : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hm_succ_le : ((m : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω) := by
    have h : ((m + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hA_cd : ContDiffOn 𝕜 (m : ℕ∞ω) A s :=
    hf_cd.fderivWithin hs_uniq hm_succ_le
  have hg_cd : ContDiffOn 𝕜 (m : ℕ∞ω) g s := by
    have h1 : ContDiffOn 𝕜 ∞ g (extChartAt I xU).target :=
      ((e.frameCoordinates hU X).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm xU)).contDiffOn
    rw [hs_eq] at h1
    exact h1.of_le hm_le
  let pf : ℝ := ContMDiffMap.chartCkSeminorm x K (m + 1) (WithTop.coe_le_coe.mpr le_top) f
  let pX : ℝ := e.chartCkSeminorm hU xU K' m hm_le X
  have hpf_nonneg : 0 ≤ pf := apply_nonneg _ _
  have hpX_nonneg : 0 ≤ pX := apply_nonneg _ _
  have hpf_bound :=
    (ContMDiffMap.chartCkSeminorm_le_iff x K (m + 1)
      (WithTop.coe_le_coe.mpr le_top) f hpf_nonneg).mp le_rfl
  have hpX_bound :=
    (e.chartCkSeminorm_le_iff hU xU K' m hm_le X hpX_nonneg).mp le_rfl
  refine (ContMDiffMap.chartDerivativeSeminorm_le_iff x K m hm_le
    (TauCeti.vectorFieldDerivation X f)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) hpf_nonneg)
      hpX_nonneg)).mpr fun z hz ↦ ?_
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hcongr : EqOn (TauCeti.vectorFieldDerivation X f ∘ (extChartAt I x).symm)
      (fun u ↦ A u (g u)) s := fun u hu ↦
    vectorFieldDerivation_comp_extChartAt_symm_eq X f x hu
  rw [iteratedFDerivWithin_congr hcongr z.property]
  have hleib := norm_iteratedFDerivWithin_clm_apply hA_cd hg_cd hs_uniq z.property le_rfl
  refine hleib.trans ?_
  calc ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDerivWithin 𝕜 i A s z‖ *
          ‖iteratedFDerivWithin 𝕜 (m - i) g s z‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (pf * pX) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ m := Finset.mem_range_succ_iff.mp hi
        have hAi : ‖iteratedFDerivWithin 𝕜 i A s z‖ ≤ pf := by
          rw [norm_iteratedFDerivWithin_fderivWithin_eq hs_uniq z.property i]
          have h := hpf_bound (i + 1) (Nat.add_le_add_right hi_le 1) z hz
          rwa [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at h
        have hgi : ‖iteratedFDerivWithin 𝕜 (m - i) g s z‖ ≤ pX := by
          let z' : (extChartAt I xU).target := ⟨z.val, hs_eq.symm ▸ z.property⟩
          have hz' : z' ∈ K' := by
            refine ⟨z, hz, ?_⟩
            ext
            rfl
          have h := hpX_bound (m - i) (Nat.sub_le m i) z' hz'
          rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at h
          change ‖iteratedFDerivWithin 𝕜 (m - i) g (extChartAt I xU).target z.val‖ ≤ pX at h
          rwa [hs_eq] at h
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hAi hgi (norm_nonneg _) hpf_nonneg) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ m * pf * pX := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          mul_assoc]

/-- The bilinear Lie-derivative pairing `(X, f) ↦ TauCeti.vectorFieldDerivation X f` is jointly
continuous from `smoothVectorFieldTopology I M × ContMDiffMap.manifoldWeakWhitneyTopology` into
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem continuous_vectorFieldDerivation_manifoldWeakWhitney :
    let _ := smoothVectorFieldTopology I M
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(𝕜, 𝕜)) (N := 𝕜) (n := ∞)
    Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; 𝕜⟯ ↦
      TauCeti.vectorFieldDerivation p.1 p.2) := by
  let _ := smoothVectorFieldTopology I M
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(𝕜, 𝕜)) (N := 𝕜) (n := ∞)
  have _ : IsTopologicalAddGroup Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    isTopologicalAddGroup_smoothVectorFieldTopology I M
  have _ : IsTopologicalAddGroup C^∞⟮I, M; 𝕜⟯ :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  refine continuous_iff_continuousAt.mpr fun ⟨X₀, f₀⟩ ↦ ?_
  rw [ContinuousAt,
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := I) (M := M) (F := 𝕜)
      (n := ∞)).tendsto_nhds _ _]
  rintro ⟨x, ⟨m, hm⟩, K⟩ ε hε
  let e := trivializationAt E (TangentSpace I) x
  let U : Opens M := ⟨e.baseSet, e.open_baseSet⟩
  let xU : U := ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  let hU : (U : Set M) ⊆ e.baseSet := Subset.rfl
  let K' : Compacts (extChartAt I xU).target :=
    K.map (Homeomorph.setCongr (extChartAt_trivializationBase_target_eq x).symm)
      (Homeomorph.setCongr (extChartAt_trivializationBase_target_eq x).symm).continuous
  let pf : C^∞⟮I, M; 𝕜⟯ → ℝ :=
    ContMDiffMap.chartCkSeminorm x K (m + 1) (WithTop.coe_le_coe.mpr le_top)
  let pX : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ → ℝ :=
    e.chartCkSeminorm hU xU K' m hm
  have hpf_cont : Continuous pf :=
    ContMDiffMap.continuous_chartCkSeminorm x K (m + 1) (WithTop.coe_le_coe.mpr le_top)
  have hpX_cont : Continuous pX := by
    have h := ContMDiffSection.continuous_chartCkSeminorm
      (fun y : M ↦ trivializationAt E (TangentSpace I) y)
      (fun y : M ↦ ⟨(trivializationAt E (TangentSpace I) y).baseSet,
        (trivializationAt E (TangentSpace I) y).open_baseSet⟩)
      (fun _ ↦ Subset.rfl) x xU K' m hm
    convert h using 1
    exact smoothVectorFieldTopology_def I M
  let rhs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; 𝕜⟯ → ℝ :=
    fun p ↦
      (2 : ℝ) ^ m * pf (p.2 - f₀) * pX (p.1 - X₀) +
      (2 : ℝ) ^ m * pf f₀ * pX (p.1 - X₀) +
      (2 : ℝ) ^ m * pf (p.2 - f₀) * pX X₀
  have hrhs_cont : Continuous rhs := by
    have h1 : Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; 𝕜⟯ ↦
        pf (p.2 - f₀)) := hpf_cont.comp (continuous_snd.sub continuous_const)
    have h2 : Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; 𝕜⟯ ↦
        pX (p.1 - X₀)) := hpX_cont.comp (continuous_fst.sub continuous_const)
    exact ((continuous_const.mul h1).mul h2).add (continuous_const.mul h2) |>.add
      ((continuous_const.mul h1).mul continuous_const)
  have hrhs_zero : rhs (X₀, f₀) = 0 := by
    simp [rhs, pf, pX]
  have hev : ∀ᶠ p in 𝓝 (X₀, f₀), rhs p < ε :=
    hrhs_cont.continuousAt.tendsto.eventually (hrhs_zero ▸ Iio_mem_nhds hε)
  filter_upwards [hev] with p hp
  rw [ContMDiffMap.chartSeminormFamily_apply]
  have hdecomp :
      TauCeti.vectorFieldDerivation p.1 p.2 - TauCeti.vectorFieldDerivation X₀ f₀ =
        TauCeti.vectorFieldDerivation (p.1 - X₀) (p.2 - f₀) +
        TauCeti.vectorFieldDerivation (p.1 - X₀) f₀ +
        TauCeti.vectorFieldDerivation X₀ (p.2 - f₀) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hdecomp]
  have htri := map_add_le_add (ContMDiffMap.chartDerivativeSeminorm x K m hm)
    (TauCeti.vectorFieldDerivation (p.1 - X₀) (p.2 - f₀) +
      TauCeti.vectorFieldDerivation (p.1 - X₀) f₀)
    (TauCeti.vectorFieldDerivation X₀ (p.2 - f₀))
  have htri2 := map_add_le_add (ContMDiffMap.chartDerivativeSeminorm x K m hm)
    (TauCeti.vectorFieldDerivation (p.1 - X₀) (p.2 - f₀))
    (TauCeti.vectorFieldDerivation (p.1 - X₀) f₀)
  have hb1 := chartDerivativeSeminorm_vectorFieldDerivation_le (p.1 - X₀) (p.2 - f₀) x K m
  have hb2 := chartDerivativeSeminorm_vectorFieldDerivation_le (p.1 - X₀) f₀ x K m
  have hb3 := chartDerivativeSeminorm_vectorFieldDerivation_le X₀ (p.2 - f₀) x K m
  exact lt_of_le_of_lt (htri.trans (add_le_add (htri2.trans (add_le_add hb1 hb2)) hb3)) hp

/-- For every order `k : ℕ`, the `k`-th iterated smooth Lie derivative
`(X, h) ↦ iteratedSmoothLieDeriv X h k` is jointly continuous in the canonical weak Whitney
topologies. -/
theorem continuous_iteratedSmoothLieDeriv_manifoldWeakWhitney (k : ℕ) :
    let _ := smoothVectorFieldTopology I M
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(𝕜, 𝕜)) (N := 𝕜) (n := ∞)
    Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; 𝕜⟯ ↦
      iteratedSmoothLieDeriv p.1 p.2 k) := by
  let _ := smoothVectorFieldTopology I M
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(𝕜, 𝕜)) (N := 𝕜) (n := ∞)
  induction k with
  | zero =>
    simpa only [iteratedSmoothLieDeriv_zero] using continuous_snd
  | succ k ih =>
    simp_rw [iteratedSmoothLieDeriv_succ]
    exact (continuous_vectorFieldDerivation_manifoldWeakWhitney (I := I) (M := M)).comp
      (continuous_fst.prodMk ih)

end VectorFieldDerivationContinuity

section ReconstructionContinuityAndOpenness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open scoped TauCeti.ManifoldWeakWhitney in
private lemma continuous_toLp_of_coords {P : Type*} [TopologicalSpace P] {m : ℕ}
    (g : P → C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯)
    (f : Fin m → P → C^∞⟮I, M; ℝ⟯)
    (hg : ∀ p x k, (g p x).ofLp k = f k p x)
    (hf : ∀ k : Fin m, Continuous (f k)) :
    Continuous g := by
  let L : Fin m → ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := fun k ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (Pi.single k (1 : ℝ)))
  let A : Fin m → C^∞⟮I, M; 𝓘(ℝ, ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)),
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)⟯ := fun k ↦
    ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) (n := ∞) (L k)
  have heq : g = fun p : P ↦ ∑ k : Fin m, ContMDiffMap.clmApplyLinearMap (A k) (f k p) := by
    funext p
    ext x j
    rw [hg p x j]
    have hterm : ∀ k : Fin m,
        ((ContMDiffMap.clmApplyLinearMap (A k) (f k p)) x).ofLp j =
          if j = k then f k p x else 0 := by
      intro k
      rw [ContMDiffMap.clmApplyLinearMap_apply]
      change (f k p x • (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin m))).ofLp j = _
      simp
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, hterm,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [heq]
  refine continuous_finset_sum_aux Finset.univ _ fun k _ ↦ ?_
  exact (ContMDiffMap.continuous_clmApplyLinearMap (A k)).comp (hf k)

open scoped TauCeti.ManifoldWeakWhitney in
private lemma isOpen_preimage_isSmoothEmbedding_euclidean
    [CompactSpace M] [I.Boundaryless] {P : Type*} [TopologicalSpace P] {m : ℕ}
    {g : P → C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯}
    (hg : Continuous g) :
    IsOpen {p : P |
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (g p)} :=
  (ContMDiffMap.isOpen_setOf_isSmoothEmbedding (I := I)
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := M)
    (N := EuclideanSpace ℝ (Fin m)) (by simp)).preimage hg

/-- The differential reconstruction map `(X, h) ↦ differentialReconstructionMap X h m` is jointly
continuous in the canonical `C^∞` weak Whitney topologies. -/
theorem continuous_differentialReconstructionMap (m : ℕ) :
    let _ := smoothVectorFieldTopology I M
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (N := EuclideanSpace ℝ (Fin m)) (n := ∞)
    Continuous (fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ ↦
      differentialReconstructionMap p.1 p.2 m) := by
  let _ := smoothVectorFieldTopology I M
  open scoped TauCeti.ManifoldWeakWhitney in
  exact continuous_toLp_of_coords (I := I) (M := M)
    (g := fun p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ ↦
      differentialReconstructionMap p.1 p.2 m)
    (f := fun (k : Fin m) (p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯) ↦
      iteratedSmoothLieDeriv p.1 p.2 k.val)
    (fun p x k ↦ by rw [differentialReconstructionMap_apply, WithLp.ofLp_toLp])
    (fun k ↦ continuous_iteratedSmoothLieDeriv_manifoldWeakWhitney k.val)

open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney in
private lemma continuous_diffeomorph_pow_toContMDiffMap
    [CompactSpace M] [LocallyCompactSpace E] (k : ℕ) :
    Continuous (fun φ : M ≃ₘ^∞⟮I, I⟯ M ↦ (φ ^ k).toContMDiffMap) := by
  induction k with
  | zero =>
    have hconst : (fun φ : M ≃ₘ^∞⟮I, I⟯ M ↦ (φ ^ 0).toContMDiffMap) =
        fun _ ↦ ContMDiffMap.id := by
      funext φ
      ext x
      change (φ ^ 0) x = x
      simp [Diffeomorph.one_apply]
    rw [hconst]
    exact continuous_const
  | succ k ih =>
    have hstep : (fun φ : M ≃ₘ^∞⟮I, I⟯ M ↦ (φ ^ (k + 1)).toContMDiffMap) =
        fun φ ↦ (φ ^ k).toContMDiffMap.comp φ.toContMDiffMap := by
      funext φ
      ext x
      rw [pow_succ]
      simp [Diffeomorph.mul_apply]
    rw [hstep]
    exact (ContMDiffMap.continuous_comp_manifoldWeakWhitney
      (I := I) (M := M) (J := I) (N := M) (I' := I) (P := M) (n := ∞)).comp
      (ih.prodMk Diffeomorph.continuous_toContMDiffMap)

/-- The delay-coordinate reconstruction map `(φ, h) ↦ delayTupleMap φ h m` is jointly continuous
from `Diffeomorph.weakWhitneyTopology × ContMDiffMap.manifoldWeakWhitneyTopology` into
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem continuous_delayTupleMap [CompactSpace M] [LocallyCompactSpace E] (m : ℕ) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (N := EuclideanSpace ℝ (Fin m)) (n := ∞)
    Continuous (fun p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ ↦ delayTupleMap p.1 p.2 m) := by
  open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney in
  have hcoord : ∀ k : Fin m,
      Continuous (fun p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ ↦
        p.2.comp (p.1 ^ k.val).toContMDiffMap) := fun k ↦
    (ContMDiffMap.continuous_comp_manifoldWeakWhitney
      (I := I) (M := M) (J := I) (N := M) (I' := 𝓘(ℝ, ℝ)) (P := ℝ) (n := ∞)).comp
      (continuous_snd.prodMk
        ((continuous_diffeomorph_pow_toContMDiffMap (I := I) (M := M) k.val).comp continuous_fst))
  open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney in
  exact continuous_toLp_of_coords (I := I) (M := M)
    (g := fun p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ ↦ delayTupleMap p.1 p.2 m)
    (f := fun (k : Fin m) (p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯) ↦
      p.2.comp (p.1 ^ k.val).toContMDiffMap)
    (fun p x k ↦ by
      rw [delayTupleMap_apply, WithLp.ofLp_toLp, ContMDiffMap.comp_apply]
      change p.2 ((p.1^[k.val]) x) = p.2 ((p.1 ^ k.val) x)
      rw [Diffeomorph.coe_pow])
    hcoord

/-- **Openness of the differential reconstruction smooth embedding locus.**
On a compact boundaryless smooth manifold `M`, the set of pairs `(X, h)` whose `m`-dimensional
differential reconstruction map is a smooth embedding is open in the product of
`smoothVectorFieldTopology` and `ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem isOpen_differentialReconstruction_isSmoothEmbedding
    [CompactSpace M] [I.Boundaryless] (m : ℕ) :
    let _ := smoothVectorFieldTopology I M
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (differentialReconstruction p.1 p.2 m)} := by
  let _ := smoothVectorFieldTopology I M
  open scoped TauCeti.ManifoldWeakWhitney in
  exact isOpen_preimage_isSmoothEmbedding_euclidean (I := I) (M := M)
    (continuous_differentialReconstructionMap (I := I) (M := M) m)

/-- **Openness of the delay-coordinate smooth embedding locus.**
On a compact boundaryless smooth manifold `M` with locally compact model `E`, the set of pairs
`(φ, h)` whose `m`-dimensional delay-coordinate reconstruction map is a smooth embedding is open
in the product of `Diffeomorph.weakWhitneyTopology` and
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem isOpen_delayTuple_isSmoothEmbedding
    [CompactSpace M] [LocallyCompactSpace E] [I.Boundaryless] (m : ℕ) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ p.2 (p.1^[k.val] x)))} := by
  open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney in
  exact isOpen_preimage_isSmoothEmbedding_euclidean (I := I) (M := M)
    (continuous_delayTupleMap (I := I) (M := M) m)

end ReconstructionContinuityAndOpenness

end Dynamics
