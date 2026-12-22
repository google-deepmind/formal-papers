/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.DifferentialReconstruction
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Diffeomorphism.Topology
import PaperLib.Dynamics.Attractor.DelayEmbeddingDensity
import PaperLib.Dynamics.Attractor.DifferentialEmbeddingDensity
import PaperLib.Dynamics.Attractor.EquilibriumGenericity
import PaperLib.Dynamics.Attractor.PeriodicPointGenericity
import PaperLib.Dynamics.Attractor.ReconstructionContinuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Takens Delay and Differential Embedding Theorems

This module develops the discrete delay-coordinate reconstruction map for smooth diffeomorphisms on
smooth manifolds, proves zero-dimensional base cases and explicit one-dimensional circle embedding
and non-embedding sharpness theorems, proves Takens' differential and discrete delay embedding
theorems on compact Hausdorff boundaryless smooth manifolds, and derives existence corollaries for
differential, flow, forward-delay, and backward-delay smooth embeddings.

## Main definitions

* `Dynamics.delayReconstruction`: the `m`-dimensional discrete delay-coordinate map
  `x ↦ (h(x), h(φ(x)), …, h(φ^{m - 1}(x)))` valued in `EuclideanSpace ℝ (Fin m)`.

## Main results

* `Dynamics.contMDiff_delayReconstruction`: smoothness of `delayReconstruction`.
* `Dynamics.delayReconstruction_apply_of_parity`,
  `Dynamics.not_injective_delayReconstruction_of_evenParity`,
  `Dynamics.not_isSmoothEmbedding_delayReconstruction_of_evenParity`,
  `Dynamics.not_injective_delayReconstruction_const`,
  `Dynamics.not_isSmoothEmbedding_delayReconstruction_const`: equivariance under commuting
  symmetries and obstruction to injectivity/embedding for even-parity or constant observables.
* `Dynamics.takens_delay_embedding_zeroDim`: zero-dimensional discrete Takens embedding theorem.
* `Dynamics.not_injective_continuous_circle_to_euclidean_one`,
  `Dynamics.not_isSmoothEmbedding_differentialReconstruction_circle_one`,
  `Dynamics.not_isSmoothEmbedding_delayReconstruction_circle_one`: sharpness of the target
  dimension (`> 1` for the circle `Circle`).
* `Dynamics.exists_isSmoothEmbedding_delayReconstruction_circle`,
  `Dynamics.exists_not_isSmoothEmbedding_delayReconstruction_circle`: explicit 1-dimensional
  positive embedding witness into `ℝ^3` and non-embedding even-parity counterexample on `Circle`.
* `Dynamics.takens_differential_embedding` and `Dynamics.takens_delay_embedding`: Takens'
  differential and discrete delay embedding theorems (F. Takens, 1981, Theorems 3 and 1).
* `Dynamics.exists_differentialReconstruction_isSmoothEmbedding`,
  `Dynamics.exists_flow_iteratedDeriv_isSmoothEmbedding`,
  `Dynamics.exists_delayReconstruction_isSmoothEmbedding`,
  `Dynamics.exists_backward_delayReconstruction_isSmoothEmbedding`: existence results for smooth
  delay and flow-jet embeddings on compact boundaryless manifolds.

## References

* F. Takens, *Detecting strange attractors in turbulence*, in Dynamical Systems and Turbulence,
  Warwick 1980, Lecture Notes in Math. 898, Springer, 1981, pp. 366–381, Theorems 1 and 3.
* Yiting Duan, Yi Guo, Jack Yang, Ming Yin, *Causal Discovery in Symmetric Dynamic Systems with
  Convergent Cross Mapping*, arXiv:2505.04815 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

namespace Dynamics

section DelayReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `m`-dimensional discrete delay-coordinate reconstruction map associated to a smooth
diffeomorphism `φ` and a smooth scalar observable `h`, sending `x ∈ M` to
`(h(x), h(φ(x)), …, h(φ^{m - 1}(x))) ∈ EuclideanSpace ℝ (Fin m)`. -/
noncomputable def delayReconstruction
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x))

/-- Unapplied definitional characterization of `delayReconstruction`. -/
theorem delayReconstruction_def
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    delayReconstruction φ h m =
      fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x)) := by
  rfl

/-- Pointwise evaluation of `delayReconstruction`. -/
@[simp, grind =]
theorem delayReconstruction_apply
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) :
    delayReconstruction φ h m x =
      WithLp.toLp 2 (fun k : Fin m ↦ h (φ^[k.val] x)) := by
  rfl

/-- The `k`-th coordinate of the discrete delay reconstruction map is `h (φ^[k.val] x)`. -/
theorem delayReconstruction_ofLp
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) (k : Fin m) :
    (delayReconstruction φ h m x).ofLp k = h (φ^[k.val] x) := by
  rfl

private theorem contMDiff_iterate_diffeomorph (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) :
    ContMDiff I I ∞ (φ^[k]) := by
  induction k with
  | zero => exact contMDiff_id
  | succ k ih =>
    simpa only [Function.iterate_succ] using ih.comp φ.contMDiff

/-- The discrete delay reconstruction map is `C^∞` smooth. -/
theorem contMDiff_delayReconstruction
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (delayReconstruction φ h m) := by
  have hpi : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞
      (fun x : M ↦ fun k : Fin m ↦ h (φ^[k.val] x)) :=
    contMDiff_pi_module_iff.mpr fun k ↦ h.contMDiff.comp (contMDiff_iterate_diffeomorph φ k.val)
  have heq : ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
      (fun x : M ↦ fun k : Fin m ↦ h (φ^[k.val] x)) =
      delayReconstruction φ h m := by
    funext x
    rfl
  rw [← heq]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.contMDiff.comp hpi

private theorem iterate_commute_apply {α : Type*} {f g : α → α}
    (hcomm : ∀ x, g (f x) = f (g x)) (k : ℕ) (x : α) :
    f^[k] (g x) = g (f^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [← hcomm x, ih (f x)]

/-- Equivariance of the discrete delay reconstruction map under a map `g` commuting with `φ` and
acting on `h` with scalar parity `ε`. -/
theorem delayReconstruction_apply_of_parity
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (g : M → M) (ε : ℝ)
    (hcomm : ∀ x, g (φ x) = φ (g x))
    (hhg : ∀ x, h (g x) = ε * h x) (x : M) :
    delayReconstruction φ h m (g x) = ε • delayReconstruction φ h m x := by
  ext k
  simp only [delayReconstruction_apply, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
  rw [iterate_commute_apply hcomm k.val x, hhg (φ^[k.val] x)]

/-- A nontrivial symmetry map commuting with `φ` and leaving `h` invariant (`ε = 1`, even parity)
prevents the discrete delay reconstruction map from being injective in any embedding dimension
`m`. -/
theorem not_injective_delayReconstruction_of_evenParity
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (g : M → M)
    (hcomm : ∀ x, g (φ x) = φ (g x))
    (hhg : ∀ x, h (g x) = h x) (hfix : ∃ x, g x ≠ x) :
    ¬ Function.Injective (delayReconstruction φ h m) := by
  intro hinj
  obtain ⟨x, hx⟩ := hfix
  have hparity := delayReconstruction_apply_of_parity φ h m g 1 hcomm
    (fun y ↦ by rw [one_mul, hhg y]) x
  rw [one_smul] at hparity
  exact hx (hinj hparity)

/-- A nontrivial even-parity symmetry commuting with `φ` prevents the discrete delay reconstruction
map from being a smooth embedding in any dimension `m`. -/
theorem not_isSmoothEmbedding_delayReconstruction_of_evenParity
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (g : M → M)
    (hcomm : ∀ x, g (φ x) = φ (g x))
    (hhg : ∀ x, h (g x) = h x) (hfix : ∃ x, g x ≠ x) :
    ¬ Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (delayReconstruction φ h m) :=
  fun hemb ↦
    not_injective_delayReconstruction_of_evenParity φ h m g hcomm hhg hfix
      hemb.isEmbedding.injective

/-- On a nontrivial manifold, a constant smooth observable never produces an injective discrete
delay reconstruction map. -/
theorem not_injective_delayReconstruction_const [Nontrivial M]
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (hc : ∀ x y : M, h x = h y) :
    ¬ Function.Injective (delayReconstruction φ h m) := by
  intro hinj
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  apply hxy
  apply hinj
  ext k
  simp only [delayReconstruction_apply, WithLp.ofLp_toLp]
  exact hc (φ^[k.val] x) (φ^[k.val] y)

/-- On a nontrivial manifold, a constant smooth observable never produces a smooth embedding via
discrete delay reconstruction. -/
theorem not_isSmoothEmbedding_delayReconstruction_const [Nontrivial M]
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (hc : ∀ x y : M, h x = h y) :
    ¬ Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (delayReconstruction φ h m) :=
  fun hemb ↦
    not_injective_delayReconstruction_const φ h m hc hemb.isEmbedding.injective

end DelayReconstruction

section BaseCasesAndSharpness

section ZeroDimDelay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem discreteTopology_of_finrank_eq_zero' (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 0) : DiscreteTopology M := by
  have hE : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hH : Subsingleton H := I.injective.subsingleton
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hsrc : (chartAt H x).source = {x} := by
    ext y
    constructor
    · intro hy
      exact (chartAt H x).injOn hy (mem_chart_source H x) (Subsingleton.elim _ _)
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact mem_chart_source H x
  rw [← hsrc]
  exact (chartAt H x).open_source

private theorem continuous_add_smul_manifoldWeakWhitney'
    (h₀ u : C^∞⟮I, M; ℝ⟯) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    Continuous (fun t : ℝ ↦ h₀ + t • u) := by
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x m hm
  have hlin : (fun t : ℝ ↦ ContMDiffMap.chartIteratedFDeriv (h₀ + t • u) x m hm) =
      fun t : ℝ ↦
        ContMDiffMap.chartIteratedFDeriv h₀ x m hm +
          t • ContMDiffMap.chartIteratedFDeriv u x m hm := by
    funext t
    let L := ContMDiffMap.chartIteratedFDerivLinearMap (I := I) (F := ℝ) x m hm
    have hL (f : C^∞⟮I, M; ℝ⟯) : L f = ContMDiffMap.chartIteratedFDeriv f x m hm :=
      ContMDiffMap.chartIteratedFDerivLinearMap_apply x m hm f
    exact (hL (h₀ + t • u)).symm.trans
      ((map_add L h₀ (t • u)).trans
        (congrArg₂ (· + ·) (hL h₀) ((map_smul L t u).trans (congrArg (t • ·) (hL u)))))
  rw [hlin]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- **Zero-dimensional discrete Takens embedding theorem.** On a compact boundaryless
zero-dimensional smooth manifold (`Module.finrank ℝ E = 0`), the pairs `(φ, h)` for which the
discrete delay reconstruction map into `EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1))` is a smooth
embedding form an open and dense subset in the product of `Diffeomorph.weakWhitneyTopology` and
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem takens_delay_embedding_zeroDim
    [CompactSpace M] [I.Boundaryless] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 0) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} ∧
    Dense {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  have hE : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hdisc : DiscreteTopology M := discreteTopology_of_finrank_eq_zero' I hdim
  have hfin : Finite M := Set.finite_univ_iff.mp (isCompact_univ.finite_of_discrete)
  have hm1 : 2 * Module.finrank ℝ E + 1 = 1 := by simp [hdim]
  have hchar : ∀ p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯,
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)) ↔
        Function.Injective p.2 := by
    intro p
    have hinj_iff :
        Function.Injective (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)) ↔
          Function.Injective p.2 := by
      constructor
      · intro hf x y hxy
        apply hf
        ext k
        have hk0 : k.val = 0 := by omega
        simp [delayReconstruction_apply, hk0, hxy]
      · intro hh x y hxy
        have h0 : (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1) x).ofLp
            ⟨0, by omega⟩ =
            (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1) y).ofLp
            ⟨0, by omega⟩ := congrArg (fun v ↦ v.ofLp ⟨0, by omega⟩) hxy
        exact hh (by simpa [delayReconstruction_apply] using h0)
    constructor
    · intro hemb
      exact hinj_iff.mp hemb.isEmbedding.injective
    · intro hh
      have hsmooth := contMDiff_delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)
      have himm : Manifold.IsImmersion I
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
          (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)) :=
        hsmooth.isImmersion_of_injective_mfderiv (by simp) fun x ↦ by
          have _ : Subsingleton (TangentSpace I x) := hE
          exact Function.injective_of_subsingleton _
      exact ⟨himm, (hsmooth.continuous.isClosedEmbedding (hinj_iff.mpr hh)).isEmbedding⟩
  have hset :
      {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
        Manifold.IsSmoothEmbedding I
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
          (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} =
        (Set.univ : Set (M ≃ₘ^∞⟮I, I⟯ M)) ×ˢ
          {h : C^∞⟮I, M; ℝ⟯ | Function.Injective h} := by
    ext p
    simp [hchar]
  rw [hset]
  constructor
  · have hopen_inj : IsOpen {h : C^∞⟮I, M; ℝ⟯ | Function.Injective h} := by
      have heq : {h : C^∞⟮I, M; ℝ⟯ | Function.Injective h} =
          ⋂ (q : {q : M × M // q.1 ≠ q.2}), {h : C^∞⟮I, M; ℝ⟯ | h q.val.1 ≠ h q.val.2} := by
        ext h
        simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
        constructor
        · intro hh x y hne hfx
          exact hne (hh hfx)
        · intro hh x y hfx
          by_contra hne
          exact hh x y hne hfx
      rw [heq]
      refine isOpen_iInter_of_finite fun q ↦ ?_
      exact isOpen_ne_fun
        (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney q.val.1)
        (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney q.val.2)
    exact isOpen_univ.prod hopen_inj
  · refine dense_univ.prod ?_
    intro h₀
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
    have hu_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M ↦ ((e x).val : ℝ)) := fun x ↦
      contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_discrete {x} |>.mem_nhds rfl) fun y hy ↦ by
          rw [mem_singleton_iff.mp hy])
    let u : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ ((e x).val : ℝ), hu_smooth⟩
    have hu_inj : Function.Injective u := fun x y hxy ↦
      e.injective (Fin.ext (Nat.cast_injective hxy))
    let bad : Set ℝ :=
      (fun q : M × M ↦ (h₀ q.2 - h₀ q.1) / (u q.1 - u q.2)) '' Set.univ
    have hbad_fin : bad.Finite := Set.finite_univ.image _
    have htend_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun k : ℕ ↦ h₀ + ((k : ℝ) + 1)⁻¹ • u) atTop (𝓝 h₀) := by
      have hcont := continuous_add_smul_manifoldWeakWhitney' h₀ u
      have h0 := (hcont.tendsto 0).comp htend_t
      simpa only [Function.comp_def, zero_smul, add_zero] using h0
    have hev_notMem : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ ∉ bad := by
      have hinv_inj : Function.Injective (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
        intro a b hab
        have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_injective hab
        exact Nat.cast_injective (add_right_cancel h1)
      have hpre_fin : ((fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) ⁻¹' bad).Finite :=
        hbad_fin.preimage hinv_inj.injOn
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := hpre_fin.bddAbove
      refine ⟨N + 1, fun k hk hmem ↦ ?_⟩
      have hle : k ≤ N := hN hmem
      omega
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [hev_notMem] with k hk
    intro x y hxy
    by_contra hne
    have hune : u x - u y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hne (hu_inj heq)
    have hval : h₀ x + ((k : ℝ) + 1)⁻¹ * u x = h₀ y + ((k : ℝ) + 1)⁻¹ * u y := by
      simpa [ContMDiffMap.coe_add, ContMDiffMap.coe_smul] using hxy
    have hmul : ((k : ℝ) + 1)⁻¹ * (u x - u y) = h₀ y - h₀ x := by linarith
    have ht_eq : ((k : ℝ) + 1)⁻¹ = (h₀ y - h₀ x) / (u x - u y) := eq_div_of_mul_eq hune hmul
    exact hk ⟨(x, y), mem_univ _, ht_eq.symm⟩

end ZeroDimDelay

section CircleSharpness

/-- No continuous map from the unit circle `Circle` into `EuclideanSpace ℝ (Fin 1)` is injective
(one-dimensional Borsuk–Ulam obstruction). -/
theorem not_injective_continuous_circle_to_euclidean_one
    (f : Circle → EuclideanSpace ℝ (Fin 1)) (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  let g : ℝ → ℝ := fun θ ↦
    (f (Circle.exp (θ + Real.pi))).ofLp 0 - (f (Circle.exp θ)).ofLp 0
  have hcont_coord : Continuous (fun z : Circle ↦ (f z).ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp hf
  have hg_cont : Continuous g :=
    (hcont_coord.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const))).sub
      (hcont_coord.comp Circle.exp.continuous)
  have hpi_add : Circle.exp (Real.pi + Real.pi) = Circle.exp 0 := by
    have h1 : Real.pi + Real.pi = 0 + 2 * Real.pi := by ring
    rw [h1, Circle.exp_add_two_pi]
  have hg_pi : g Real.pi = -g 0 := by
    dsimp [g]
    rw [hpi_add, zero_add]
    ring
  have h0_mem : (0 : ℝ) ∈ g '' Set.Icc 0 Real.pi := by
    rcases le_total (g 0) 0 with hle | hge
    · apply intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn
      refine ⟨hle, ?_⟩
      linarith [hg_pi]
    · apply intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn
      refine ⟨?_, hge⟩
      linarith [hg_pi]
  obtain ⟨θ, _, hθ⟩ := h0_mem
  have hfeq : f (Circle.exp (θ + Real.pi)) = f (Circle.exp θ) := by
    ext i
    fin_cases i
    exact sub_eq_zero.mp hθ
  have hexp_eq : Circle.exp (θ + Real.pi) = Circle.exp θ := hinj hfeq
  rw [Circle.exp_add] at hexp_eq
  have hpi_one : Circle.exp Real.pi = 1 := by
    have h := congrArg (fun z : Circle ↦ (Circle.exp θ)⁻¹ * z) hexp_eq
    simpa [mul_assoc] using h
  exact Circle.exp_pi_ne_one hpi_one

/-- Target-dimension sharpness for differential reconstruction on `Circle`: no smooth vector
field `X` and smooth scalar observable `h` on `Circle` produce a smooth differential reconstruction
embedding into `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_isSmoothEmbedding_differentialReconstruction_circle_one
    (X : Cₛ^∞⟮𝓡 1; EuclideanSpace ℝ (Fin 1), (TangentSpace (𝓡 1) : Circle → Type _)⟯)
    (h : C^∞⟮𝓡 1, Circle; ℝ⟯) :
    ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (differentialReconstruction X h 1) :=
  fun hemb ↦
    not_injective_continuous_circle_to_euclidean_one
      (differentialReconstruction X h 1)
      hemb.isEmbedding.continuous
      hemb.isEmbedding.injective

/-- Target-dimension sharpness for discrete delay reconstruction on `Circle`: no smooth
diffeomorphism `φ` and smooth scalar observable `h` on `Circle` produce a smooth discrete delay
embedding into `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_isSmoothEmbedding_delayReconstruction_circle_one
    (φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (h : C^∞⟮𝓡 1, Circle; ℝ⟯) :
    ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (delayReconstruction φ h 1) :=
  fun hemb ↦
    not_injective_continuous_circle_to_euclidean_one
      (delayReconstruction φ h 1)
      hemb.isEmbedding.continuous
      hemb.isEmbedding.injective

private lemma circle_exp_pi_div_two_coe :
    ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_exp]
  exact_mod_cast Complex.exp_pi_div_two_mul_I

private noncomputable def quarterTurnCircle : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun z := Circle.exp (Real.pi / 2) * z
  invFun z := (Circle.exp (Real.pi / 2))⁻¹ * z
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun :=
    (contMDiff_mul_left (I := 𝓡 1) (n := ω) (a := Circle.exp (Real.pi / 2))).of_le
      (by simp)
  contMDiff_invFun :=
    (contMDiff_mul_left (I := 𝓡 1) (n := ω) (a := (Circle.exp (Real.pi / 2))⁻¹)).of_le
      (by simp)

private lemma quarterTurnCircle_apply (z : Circle) :
    quarterTurnCircle z = Circle.exp (Real.pi / 2) * z := rfl

private lemma quarterTurnCircle_coe (z : Circle) :
    ((quarterTurnCircle z : Circle) : ℂ) = Complex.I * (z : ℂ) := by
  rw [quarterTurnCircle_apply, Circle.coe_mul, circle_exp_pi_div_two_coe]

private noncomputable def circleReObs : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z : Circle ↦ (z : ℂ).re, by
    have _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    exact Complex.reCLM.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞))⟩

/-- Explicit one-dimensional positive base case on `Circle`: there exist a smooth diffeomorphism
`φ` (the quarter-turn rotation) and a smooth observable `h` (the real-part projection) whose
three-dimensional delay reconstruction map `Circle → EuclideanSpace ℝ (Fin 3)` is unconditionally a
smooth embedding. -/
theorem exists_isSmoothEmbedding_delayReconstruction_circle :
    ∃ (φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (h : C^∞⟮𝓡 1, Circle; ℝ⟯),
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (delayReconstruction φ h 3) := by
  refine ⟨quarterTurnCircle, circleReObs, ?_⟩
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 3 ↦
        match k with
        | ⟨0, _⟩ => Complex.reCLM
        | ⟨1, _⟩ => -Complex.imCLM
        | ⟨2, _⟩ => -Complex.reCLM)
  have hL0 (w : ℂ) : (L w).ofLp 0 = w.re := rfl
  have hL1 (w : ℂ) : (L w).ofLp 1 = -w.im := rfl
  have hL2 (w : ℂ) : (L w).ofLp 2 = -w.re := rfl
  have hfactor : delayReconstruction quarterTurnCircle circleReObs 3 =
      L ∘ (fun w : Circle ↦ (w : ℂ)) := by
    funext z
    ext k
    fin_cases k
    · change (delayReconstruction quarterTurnCircle circleReObs 3 z).ofLp 0 = (L (z : ℂ)).ofLp 0
      rw [delayReconstruction_ofLp, hL0]
      rfl
    · change (delayReconstruction quarterTurnCircle circleReObs 3 z).ofLp 1 = (L (z : ℂ)).ofLp 1
      rw [delayReconstruction_ofLp, hL1]
      change (quarterTurnCircle z : ℂ).re = -(z : ℂ).im
      rw [quarterTurnCircle_coe, Complex.I_mul]
    · change (delayReconstruction quarterTurnCircle circleReObs 3 z).ofLp 2 = (L (z : ℂ)).ofLp 2
      rw [delayReconstruction_ofLp, hL2]
      change (quarterTurnCircle (quarterTurnCircle z) : ℂ).re = -(z : ℂ).re
      rw [quarterTurnCircle_coe, quarterTurnCircle_coe, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
        Complex.neg_re]
  have hL_inj : Function.Injective L := by
    intro w₁ w₂ hw
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hw
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hw
    rw [hL0, hL0] at h0
    rw [hL1, hL1] at h1
    exact Complex.ext h0 (neg_injective h1)
  have hsmooth := contMDiff_delayReconstruction quarterTurnCircle circleReObs 3
  have hinj : Function.Injective (delayReconstruction quarterTurnCircle circleReObs 3) := by
    rw [hfactor]
    exact hL_inj.comp Circle.coe_injective
  have himm : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (delayReconstruction quarterTurnCircle circleReObs 3) := by
    refine hsmooth.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_
    have _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hcoe_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
    have hcoe_mdiff : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z :=
      hcoe_smooth.mdifferentiable (by simp) z
    have hcoe_mvf_inj : Function.Injective (mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z) :=
      injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z
    have hmvf : ∀ v : TangentSpace (𝓡 1) z,
        mvfderiv (𝓡 1) (delayReconstruction quarterTurnCircle circleReObs 3) z v =
          L (mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z v) := fun v ↦ by
      rw [hfactor]
      exact L.mvfderiv_comp_apply hcoe_mdiff v
    have hmvf_inj :
        Function.Injective
          (mvfderiv (𝓡 1) (delayReconstruction quarterTurnCircle circleReObs 3) z) := by
      intro v₁ v₂ hv
      rw [hmvf v₁, hmvf v₂] at hv
      exact hcoe_mvf_inj (hL_inj hv)
    intro v₁ v₂ hv
    apply hmvf_inj
    change NormedSpace.fromTangentSpace _ (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (delayReconstruction quarterTurnCircle circleReObs 3) z v₁) =
      NormedSpace.fromTangentSpace _ (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (delayReconstruction quarterTurnCircle circleReObs 3) z v₂)
    exact congrArg (NormedSpace.fromTangentSpace _) hv
  exact ⟨himm, (hsmooth.continuous.isClosedEmbedding hinj).isEmbedding⟩

private noncomputable def circleReSqObs : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z : Circle ↦ ((z : ℂ).re) ^ 2, by
    have _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    exact ((contDiff_id.pow 2).contMDiff.comp Complex.reCLM.contDiff.contMDiff).comp
      (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞))⟩

/-- Sharpness of genericity on `Circle`: there exist a smooth diffeomorphism `φ` and a smooth
observable `h` (here the quarter-turn rotation and the antipodal-even observable `z ↦ (Re z)^2`)
whose discrete delay reconstruction map fails to be a smooth embedding in every embedding
dimension `m : ℕ`. -/
theorem exists_not_isSmoothEmbedding_delayReconstruction_circle :
    ∃ (φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (h : C^∞⟮𝓡 1, Circle; ℝ⟯),
      ∀ m : ℕ, ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (delayReconstruction φ h m) := by
  refine ⟨quarterTurnCircle, circleReSqObs, fun m ↦ ?_⟩
  refine not_isSmoothEmbedding_delayReconstruction_of_evenParity
    quarterTurnCircle circleReSqObs m (fun z ↦ -z) ?_ ?_ ⟨1, Circle.neg_ne_self 1⟩
  · intro z
    change -(Circle.exp (Real.pi / 2) * z) = Circle.exp (Real.pi / 2) * (-z)
    exact (mul_neg _ _).symm
  · intro z
    change ((-z : Circle) : ℂ).re ^ 2 = (z : ℂ).re ^ 2
    rw [Circle.coe_neg, Complex.neg_re, neg_sq]

end CircleSharpness

end BaseCasesAndSharpness

section TakensTheorems

/-- **Takens' differential embedding theorem** (F. Takens, *Detecting strange attractors in
turbulence*, in Dynamical Systems and Turbulence, Warwick 1980, Lecture Notes in Math. 898,
Springer, 1981, pp. 366–381, Theorem 3): on a compact Hausdorff boundaryless finite-dimensional
real smooth manifold `M` of dimension `d = Module.finrank ℝ E`, the pairs `(X, h)` consisting of a
smooth vector field `X` and a smooth scalar observable `h` whose `(2d + 1)`-jet differential
reconstruction map `M → EuclideanSpace ℝ (Fin (2d + 1))` is a smooth embedding form an open and
dense subset of the product space endowed with `smoothVectorFieldTopology` and
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem takens_differential_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] :
    let _ := smoothVectorFieldTopology I M
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} ∧
    Dense {p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} := by
  let _ := smoothVectorFieldTopology I M
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  refine ⟨isOpen_differentialReconstruction_isSmoothEmbedding (I := I) (M := M)
    (2 * Module.finrank ℝ E + 1), ?_⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨⟨X₀, h₀⟩, hXh₀⟩
  obtain ⟨UX, Uh, hUX_open, hUh_open, hX₀UX, hh₀Uh, hsub⟩ :=
    isOpen_prod_iff.mp hU X₀ h₀ hXh₀
  obtain ⟨X, hXUX, _, hfin, hcyc⟩ :=
    (dense_finite_cyclic_equilibria (I := I) (M := M)).inter_open_nonempty UX hUX_open ⟨X₀, hX₀UX⟩
  obtain ⟨h, hhUh, hemb⟩ :=
    (dense_observable_differentialReconstruction_isSmoothEmbedding (I := I) (M := M) X hfin
      hcyc).inter_open_nonempty Uh hUh_open ⟨h₀, hh₀Uh⟩
  exact ⟨(X, h), hsub ⟨hXUX, hhUh⟩, hemb⟩

/-- **Takens' discrete delay embedding theorem** (F. Takens, *Detecting strange attractors in
turbulence*, in Dynamical Systems and Turbulence, Warwick 1980, Lecture Notes in Math. 898,
Springer, 1981, pp. 366–381, Theorem 1): on a compact Hausdorff boundaryless finite-dimensional
real smooth manifold `M` of dimension `d = Module.finrank ℝ E`, the pairs `(φ, h)` consisting of a
smooth diffeomorphism `φ` and a smooth scalar observable `h` whose `(2d + 1)`-dimensional discrete
delay reconstruction map `M → EuclideanSpace ℝ (Fin (2d + 1))` is a smooth embedding form an open
and dense subset of the product space endowed with `Diffeomorph.weakWhitneyTopology` and
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem takens_delay_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} ∧
    Dense {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  refine ⟨isOpen_delayTuple_isSmoothEmbedding (I := I) (M := M) (2 * Module.finrank ℝ E + 1), ?_⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨⟨φ₀, h₀⟩, hφh₀⟩
  obtain ⟨Uφ, Uh, hUφ_open, hUh_open, hφ₀Uφ, hh₀Uh, hsub⟩ :=
    isOpen_prod_iff.mp hU φ₀ h₀ hφh₀
  obtain ⟨φ, hφUφ, hφ_gen⟩ :=
    (dense_hasGenericPeriodicPoints (I := I) (M := M)
      (4 * Module.finrank ℝ E)).inter_open_nonempty Uφ hUφ_open ⟨φ₀, hφ₀Uφ⟩
  obtain ⟨h, hhUh, hemb⟩ :=
    (dense_observable_delayTuple_isSmoothEmbedding (I := I) (M := M) φ
      hφ_gen).inter_open_nonempty Uh hUh_open ⟨h₀, hh₀Uh⟩
  refine ⟨(φ, h), hsub ⟨hφUφ, hhUh⟩, ?_⟩
  simpa only [mem_ofPred_eq, coe_delayTupleMap, delayReconstruction_def] using hemb

end TakensTheorems

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- Existence of a smooth differential reconstruction embedding into `ℝ^{2d + 1}` on every compact
Hausdorff boundaryless smooth manifold. -/
theorem exists_differentialReconstruction_isSmoothEmbedding :
    ∃ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯),
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (differentialReconstruction X h (2 * Module.finrank ℝ E + 1)) := by
  let _ := smoothVectorFieldTopology I M
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  have _ : Nonempty (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯) :=
    ⟨(0, 0)⟩
  obtain ⟨⟨X, h⟩, hmem⟩ := (takens_differential_embedding (I := I) (M := M)).2.nonempty
  exact ⟨X, h, hmem⟩

/-- Existence of a complete smooth vector field `X` and smooth scalar observable `h` on a compact
Hausdorff boundaryless smooth manifold whose time-derivative flow jet at `t = 0` is a smooth
embedding into `ℝ^{2d + 1}`. -/
theorem exists_flow_iteratedDeriv_isSmoothEmbedding :
    ∃ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯),
      TauCeti.IsCompleteVectorField (I := I) X ∧
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (fun x ↦ WithLp.toLp 2 (fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
          iteratedDeriv k.val (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0)) := by
  obtain ⟨X, h, hemb⟩ := exists_differentialReconstruction_isSmoothEmbedding (I := I) (M := M)
  have hcomp : TauCeti.IsCompleteVectorField (I := I) X :=
    isCompleteVectorField_smooth_of_compactSpace X
  refine ⟨X, h, hcomp, ?_⟩
  have hfun : differentialReconstruction X h (2 * Module.finrank ℝ E + 1) =
      fun x ↦ WithLp.toLp 2 (fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
        iteratedDeriv k.val (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0) := by
    funext x
    ext k
    simpa only [WithLp.ofLp_toLp] using
      iteratedDeriv_comp_flowOf_zero_eq_differentialReconstruction X hcomp h
        (2 * Module.finrank ℝ E + 1) x k
  rwa [← hfun]

/-- Existence of a smooth discrete delay reconstruction embedding into `ℝ^{2d + 1}` on every
compact Hausdorff boundaryless smooth manifold. -/
theorem exists_delayReconstruction_isSmoothEmbedding :
    ∃ (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯),
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction φ h (2 * Module.finrank ℝ E + 1)) := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  have _ : Nonempty ((M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯) :=
    ⟨(Diffeomorph.refl I M ∞, 0)⟩
  obtain ⟨⟨φ, h⟩, hmem⟩ := (takens_delay_embedding (I := I) (M := M)).2.nonempty
  exact ⟨φ, h, hmem⟩

/-- Existence of a smooth diffeomorphism `φ` and smooth scalar observable `h` on a compact
Hausdorff boundaryless smooth manifold whose backward delay reconstruction map
`x ↦ (h(x), h(φ⁻¹(x)), …, h(φ^{-2d}(x)))` is a smooth embedding into `ℝ^{2d + 1}`. -/
theorem exists_backward_delayReconstruction_isSmoothEmbedding :
    ∃ (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯),
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayReconstruction φ.symm h (2 * Module.finrank ℝ E + 1)) := by
  obtain ⟨φ, h, hemb⟩ := exists_delayReconstruction_isSmoothEmbedding (I := I) (M := M)
  have hsymm : φ.symm.symm = φ := Diffeomorph.ext fun _ ↦ rfl
  exact ⟨φ.symm, h, by rwa [hsymm]⟩

end Corollaries

end Dynamics
