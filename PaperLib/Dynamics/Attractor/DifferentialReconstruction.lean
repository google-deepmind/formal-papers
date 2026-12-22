/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import TauCeti.Geometry.Manifold.VectorField.Derivation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differential Reconstruction and Equivariant Flow Derivatives on Smooth Manifolds

This module develops the differential reconstruction map associated to a smooth vector field `X`
and a smooth scalar observable `h` on a smooth manifold `M`, together with its flow-derivative
interpretation, canonical `C^∞` topology on smooth vector fields, equivariant parity symmetries,
and sharpness / zero-dimensional Takens embedding results, entirely under standard Lean axioms.

## Main definitions

* `Dynamics.iteratedSmoothLieDeriv`: the `k`-fold iterated Lie derivative `L_X^k h` of a smooth
  scalar function `h` along a smooth vector field `X`, defined as the `k`-th iterate of
  `TauCeti.vectorFieldDerivation X`.
* `Dynamics.differentialReconstruction`: the `m`-jet differential reconstruction map
  `x ↦ (h(x), L_X h(x), …, L_X^{m - 1} h(x))` valued in `EuclideanSpace ℝ (Fin m)`.
* `Dynamics.smoothVectorFieldTopology`: the canonical `C^∞` compact-open jet topology on smooth
  vector fields, built from `ContMDiffSection.frameTopology` on the canonical tangent bundle
  trivialization cover and proved independent of the covering frame.

## Main results

* `Dynamics.contMDiff_differentialReconstruction`: the differential reconstruction map is smooth.
* `Dynamics.hasDerivAt_iteratedSmoothLieDeriv_comp_flowOf`,
  `Dynamics.iteratedDeriv_comp_flowOf_eq_iteratedSmoothLieDeriv`,
  `Dynamics.iteratedDeriv_comp_flowOf_zero_eq_differentialReconstruction`: for a complete smooth
  vector field, the coordinates of the differential reconstruction map equal the time derivatives
  of `t ↦ h (flowOf X t x)` at `t = 0`.
* `Dynamics.smoothVectorFieldTopology_eq_frameTopology` and
  `Dynamics.t2Space_smoothVectorFieldTopology`: cover-independence and Hausdorff separation for
  the canonical smooth vector field topology.
* `Dynamics.iteratedSmoothLieDeriv_comp_diffeomorph`,
  `Dynamics.differentialReconstruction_apply_of_parity`, and
  `Dynamics.not_injective_differentialReconstruction_of_evenParity`: equivariance of iterated Lie
  derivatives and differential reconstruction under a symmetry diffeomorphism preserving `X` and
  acting on `h` with parity `ε`, and failure of injectivity under nontrivial even symmetry.
* `Dynamics.not_injective_differentialReconstruction_const`: constant observables never yield
  injective differential reconstructions on nontrivial manifolds.
* `Dynamics.takens_differential_embedding_zeroDim`: on a compact boundaryless zero-dimensional
  manifold, pairs `(X, h)` whose differential reconstruction in `ℝ^{2d + 1} = ℝ^1` is a smooth
  embedding form an open and dense subset in the product of `smoothVectorFieldTopology` and
  `ContMDiffMap.manifoldWeakWhitneyTopology`.

## References

* F. Takens, *Detecting strange attractors in turbulence*, in Dynamical Systems and Turbulence,
  Warwick 1980, Lecture Notes in Math. 898, Springer, 1981, pp. 366–381.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
* Yiting Duan, Yi Guo, Jack Yang, Ming Yin, *Causal Discovery in Symmetric Dynamic Systems with
  Convergent Cross Mapping*, arXiv:2505.04815 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

namespace Dynamics

section IteratedSmoothLieDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The `k`-th iterated Lie derivative `L_X^k h` of a smooth scalar observable `h` along a smooth
vector field `X`, defined as the `k`-fold iterate of `TauCeti.vectorFieldDerivation X`. -/
noncomputable def iteratedSmoothLieDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) : C^∞⟮I, M; 𝕜⟯ :=
  (TauCeti.vectorFieldDerivation X)^[k] h

/-- Definitional characterization of `iteratedSmoothLieDeriv`. -/
theorem iteratedSmoothLieDeriv_def
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X h k = (TauCeti.vectorFieldDerivation X)^[k] h := by
  rfl

/-- The zeroth iterated Lie derivative is the observable itself. -/
@[simp, grind =]
theorem iteratedSmoothLieDeriv_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯) :
    iteratedSmoothLieDeriv X h 0 = h := by
  rfl

/-- Stepping the iterated Lie derivative applies `TauCeti.vectorFieldDerivation X` once more. -/
@[simp, grind =]
theorem iteratedSmoothLieDeriv_succ
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X h (k + 1) =
      TauCeti.vectorFieldDerivation X (iteratedSmoothLieDeriv X h k) :=
  Function.iterate_succ_apply' (TauCeti.vectorFieldDerivation X) k h

/-- Stepping the iterated Lie derivative from the inside applies
`TauCeti.vectorFieldDerivation X` first. -/
theorem iteratedSmoothLieDeriv_succ'
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X h (k + 1) =
      iteratedSmoothLieDeriv X (TauCeti.vectorFieldDerivation X h) k :=
  Function.iterate_succ_apply (TauCeti.vectorFieldDerivation X) k h

/-- Pointwise evaluation of the `(k + 1)`-st iterated Lie derivative as a directional manifold
derivative along `X`. -/
theorem iteratedSmoothLieDeriv_succ_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) (x : M) :
    iteratedSmoothLieDeriv X h (k + 1) x =
      mvfderiv I (iteratedSmoothLieDeriv X h k) x (X x) := by
  rw [iteratedSmoothLieDeriv_succ, ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- Pointwise evaluation of the first Lie derivative along `X`. -/
theorem iteratedSmoothLieDeriv_one_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯) (x : M) :
    iteratedSmoothLieDeriv X h 1 x = mvfderiv I h x (X x) := by
  rw [iteratedSmoothLieDeriv_succ_apply, iteratedSmoothLieDeriv_zero]

/-- All iterated Lie derivatives of the zero observable vanish. -/
@[simp]
theorem iteratedSmoothLieDeriv_zero_obs
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X (0 : C^∞⟮I, M; 𝕜⟯) k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Iterated Lie derivatives of a constant smooth observable vanish for all orders `k ≥ 1`. -/
theorem iteratedSmoothLieDeriv_const_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (c : 𝕜) {k : ℕ} (hk : 1 ≤ k) :
    iteratedSmoothLieDeriv X (ContMDiffMap.const (I := I) (I' := 𝓘(𝕜, 𝕜)) (n := ∞) c) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    ext x
    rw [iteratedSmoothLieDeriv_one_apply]
    change mvfderiv I (fun _ : M ↦ c) x (X x) = 0
    simp [mvfderiv_const]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, iteratedSmoothLieDeriv_succ, ih, map_zero]

/-- Iterated Lie derivatives commute with addition of smooth observables. -/
theorem iteratedSmoothLieDeriv_add
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h₁ h₂ : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X (h₁ + h₂) k =
      iteratedSmoothLieDeriv X h₁ k + iteratedSmoothLieDeriv X h₂ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Iterated Lie derivatives commute with negation of smooth observables. -/
theorem iteratedSmoothLieDeriv_neg
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X (-h) k = -iteratedSmoothLieDeriv X h k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Iterated Lie derivatives commute with subtraction of smooth observables. -/
theorem iteratedSmoothLieDeriv_sub
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h₁ h₂ : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X (h₁ - h₂) k =
      iteratedSmoothLieDeriv X h₁ k - iteratedSmoothLieDeriv X h₂ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Iterated Lie derivatives commute with scalar multiplication. -/
theorem iteratedSmoothLieDeriv_smul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (c : 𝕜) (h : C^∞⟮I, M; 𝕜⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X (c • h) k = c • iteratedSmoothLieDeriv X h k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Equivariance of iterated Lie derivatives under a smooth diffeomorphism preserving the vector
field `X` and transforming the observable `h` with scalar parity `ε`. -/
theorem iteratedSmoothLieDeriv_comp_diffeomorph
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; 𝕜⟯)
    (g : M ≃ₘ^∞⟮I, I⟯ M) (ε : 𝕜)
    (hXg : ∀ x, mfderiv I I g x (X x) = X (g x))
    (hhg : ∀ x, h (g x) = ε * h x) (k : ℕ) (x : M) :
    iteratedSmoothLieDeriv X h k (g x) = ε * iteratedSmoothLieDeriv X h k x := by
  induction k generalizing x with
  | zero =>
    simpa using hhg x
  | succ k ih =>
    rw [iteratedSmoothLieDeriv_succ_apply, iteratedSmoothLieDeriv_succ_apply, ← hXg x]
    have hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) (iteratedSmoothLieDeriv X h k) (g x) :=
      ((iteratedSmoothLieDeriv X h k).contMDiff.mdifferentiable (by simp)) (g x)
    have hg : MDifferentiableAt I I g x :=
      (g.contMDiff.mdifferentiable (by simp)) x
    rw [← mvfderiv_comp_apply (I := I) (I' := I) x hf hg (X x)]
    have hcomp : (iteratedSmoothLieDeriv X h k : M → 𝕜) ∘ g =
        ε • (iteratedSmoothLieDeriv X h k : M → 𝕜) := by
      funext y
      exact ih y
    rw [hcomp, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]

end IteratedSmoothLieDeriv

section DifferentialReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The differential reconstruction (delay-jet) map of order `m` associated to a smooth vector
field `X` and smooth scalar observable `h`, sending `x ∈ M` to
`(h(x), L_X h(x), …, L_X^{m - 1} h(x)) ∈ EuclideanSpace ℝ (Fin m)`. -/
noncomputable def differentialReconstruction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k : Fin m ↦ iteratedSmoothLieDeriv X h k.val x)

/-- Unapplied definitional characterization of `differentialReconstruction`. -/
theorem differentialReconstruction_def
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    differentialReconstruction X h m =
      fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ iteratedSmoothLieDeriv X h k.val x) := by
  rfl

/-- Pointwise evaluation of `differentialReconstruction`. -/
@[simp, grind =]
theorem differentialReconstruction_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) :
    differentialReconstruction X h m x =
      WithLp.toLp 2 (fun k : Fin m ↦ iteratedSmoothLieDeriv X h k.val x) := by
  rfl

/-- The `k`-th coordinate of the differential reconstruction map is the `k`-th iterated Lie
derivative of `h` along `X`. -/
theorem differentialReconstruction_ofLp
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M)
    (k : Fin m) :
    (differentialReconstruction X h m x).ofLp k = iteratedSmoothLieDeriv X h k.val x := by
  rfl

/-- The differential reconstruction map is `C^∞` smooth. -/
theorem contMDiff_differentialReconstruction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (differentialReconstruction X h m) := by
  have hpi : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞
      (fun x : M ↦ fun k : Fin m ↦ iteratedSmoothLieDeriv X h k.val x) :=
    contMDiff_pi_module_iff.mpr fun k ↦ (iteratedSmoothLieDeriv X h k.val).contMDiff
  have heq : ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
      (fun x : M ↦ fun k : Fin m ↦ iteratedSmoothLieDeriv X h k.val x) =
      differentialReconstruction X h m := by
    funext x
    rfl
  rw [← heq]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.contMDiff.comp hpi

/-- Equivariance of the differential reconstruction map under a diffeomorphism preserving `X` and
acting on `h` with scalar parity `ε`. -/
theorem differentialReconstruction_apply_of_parity
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (g : M ≃ₘ^∞⟮I, I⟯ M) (ε : ℝ)
    (hXg : ∀ x, mfderiv I I g x (X x) = X (g x))
    (hhg : ∀ x, h (g x) = ε * h x) (x : M) :
    differentialReconstruction X h m (g x) = ε • differentialReconstruction X h m x := by
  ext k
  simp [iteratedSmoothLieDeriv_comp_diffeomorph X h g ε hXg hhg k.val x]

/-- A nontrivial symmetry diffeomorphism preserving `X` and leaving `h` invariant (`ε = 1`, even
parity) prevents the differential reconstruction map from being injective in any embedding
dimension `m`. -/
theorem not_injective_differentialReconstruction_of_evenParity
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (g : M ≃ₘ^∞⟮I, I⟯ M)
    (hXg : ∀ x, mfderiv I I g x (X x) = X (g x))
    (hhg : ∀ x, h (g x) = h x) (hfix : ∃ x, g x ≠ x) :
    ¬ Function.Injective (differentialReconstruction X h m) := by
  intro hinj
  obtain ⟨x, hx⟩ := hfix
  have hparity := differentialReconstruction_apply_of_parity X h m g 1 hXg
    (fun y ↦ by rw [one_mul, hhg y]) x
  rw [one_smul] at hparity
  exact hx (hinj hparity)

/-- A nontrivial even-parity symmetry prevents the differential reconstruction map from being a
smooth embedding in any dimension `m`. -/
theorem not_isSmoothEmbedding_differentialReconstruction_of_evenParity
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (g : M ≃ₘ^∞⟮I, I⟯ M)
    (hXg : ∀ x, mfderiv I I g x (X x) = X (g x))
    (hhg : ∀ x, h (g x) = h x) (hfix : ∃ x, g x ≠ x) :
    ¬ Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (differentialReconstruction X h m) :=
  fun hemb ↦
    not_injective_differentialReconstruction_of_evenParity X h m g hXg hhg hfix
      hemb.isEmbedding.injective

/-- On a nontrivial manifold, a constant smooth observable never produces an injective
differential reconstruction map. -/
theorem not_injective_differentialReconstruction_const [Nontrivial M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (hc : ∀ x y : M, h x = h y) :
    ¬ Function.Injective (differentialReconstruction X h m) := by
  intro hinj
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hconst : h = ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (h x) := by
    ext z
    exact hc z x
  apply hxy
  apply hinj
  ext k
  simp only [differentialReconstruction_apply, WithLp.ofLp_toLp]
  cases hk : k.val with
  | zero => exact hc x y
  | succ j =>
    rw [hconst, iteratedSmoothLieDeriv_const_zero X (h x) (Nat.succ_le_succ (Nat.zero_le j))]
    rfl

/-- On a nontrivial manifold, a constant smooth observable never produces a smooth embedding via
differential reconstruction. -/
theorem not_isSmoothEmbedding_differentialReconstruction_const [Nontrivial M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ)
    (hc : ∀ x y : M, h x = h y) :
    ¬ Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (differentialReconstruction X h m) :=
  fun hemb ↦
    not_injective_differentialReconstruction_const X h m hc hemb.isEmbedding.injective

end DifferentialReconstruction

section FlowDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- Along the maximal flow of a complete smooth vector field `X`, the time derivative of the
`k`-th iterated Lie derivative `L_X^k h` is the `(k + 1)`-st iterated Lie derivative
`L_X^{k + 1} h`. -/
theorem hasDerivAt_iteratedSmoothLieDeriv_comp_flowOf
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : TauCeti.IsCompleteVectorField (I := I) X)
    (h : C^∞⟮I, M; ℝ⟯) (k : ℕ) (x : M) (t : ℝ) :
    HasDerivAt
      (fun s ↦ iteratedSmoothLieDeriv X h k (TauCeti.flowOf (I := I) X s x))
      (iteratedSmoothLieDeriv X h (k + 1) (TauCeti.flowOf (I := I) X t x)) t := by
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have _ : IsManifold I 1 M := .of_le h1le
  have hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le h1le
  have hg : MDifferentiableAt I 𝓘(ℝ, ℝ) (iteratedSmoothLieDeriv X h k)
      (TauCeti.flowOf (I := I) X t x) :=
    ((iteratedSmoothLieDeriv X h k).contMDiff.mdifferentiable (by simp)) _
  simpa only [iteratedSmoothLieDeriv_succ_apply] using
    TauCeti.hasDerivAt_comp_flowOf hv (hX.mem_flowDomain t x) hg

/-- For a complete smooth vector field `X`, the `k`-th time derivative of `s ↦ h (flowOf X s x)`
equals the `k`-th iterated Lie derivative `L_X^k h` evaluated at `flowOf X t x`. -/
theorem iteratedDeriv_comp_flowOf_eq_iteratedSmoothLieDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : TauCeti.IsCompleteVectorField (I := I) X)
    (h : C^∞⟮I, M; ℝ⟯) (k : ℕ) (x : M) (t : ℝ) :
    iteratedDeriv k (fun s ↦ h (TauCeti.flowOf (I := I) X s x)) t =
      iteratedSmoothLieDeriv X h k (TauCeti.flowOf (I := I) X t x) := by
  induction k generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s ↦ h (TauCeti.flowOf (I := I) X s x)) =
        fun s ↦ iteratedSmoothLieDeriv X h k (TauCeti.flowOf (I := I) X s x) :=
      funext ih
    rw [hfun]
    exact (hasDerivAt_iteratedSmoothLieDeriv_comp_flowOf X hX h k x t).deriv

/-- Every smooth vector field on a compact Hausdorff boundaryless manifold is complete. -/
theorem isCompleteVectorField_smooth_of_compactSpace [CompactSpace M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TauCeti.IsCompleteVectorField (I := I) X := by
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have _ : IsManifold I 1 M := .of_le h1le
  exact TauCeti.isCompleteVectorField_of_compactSpace (X.contMDiff.of_le h1le)

/-- At time `t = 0`, the `k`-th coordinate of the differential reconstruction map equals the
`k`-th time derivative of `s ↦ h (flowOf X s x)` at `0`. -/
theorem iteratedDeriv_comp_flowOf_zero_eq_differentialReconstruction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : TauCeti.IsCompleteVectorField (I := I) X)
    (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) (k : Fin m) :
    (differentialReconstruction X h m x).ofLp k =
      iteratedDeriv k.val (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0 := by
  rw [iteratedDeriv_comp_flowOf_eq_iteratedSmoothLieDeriv X hX h k.val x 0,
    TauCeti.flowOf_zero, differentialReconstruction_ofLp]

end FlowDerivatives

section SmoothVectorFieldTopology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical `C^∞` compact-open jet topology on smooth vector fields over a manifold `M`,
constructed via `ContMDiffSection.frameTopology` on the canonical trivialization cover of the
tangent bundle. -/
@[instance_reducible]
noncomputable def smoothVectorFieldTopology :
    TopologicalSpace Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt E (TangentSpace I) x)
    (fun x : M ↦ ⟨(trivializationAt E (TangentSpace I) x).baseSet,
      (trivializationAt E (TangentSpace I) x).open_baseSet⟩)
    (fun _ ↦ Set.Subset.rfl)

/-- Definitional characterization of `smoothVectorFieldTopology`. -/
theorem smoothVectorFieldTopology_def :
    smoothVectorFieldTopology I M =
      ContMDiffSection.frameTopology (I := I) (n := ∞)
        (fun x : M ↦ trivializationAt E (TangentSpace I) x)
        (fun x : M ↦ ⟨(trivializationAt E (TangentSpace I) x).baseSet,
          (trivializationAt E (TangentSpace I) x).open_baseSet⟩)
        (fun _ ↦ Set.Subset.rfl) := by
  rfl

/-- Independence of the covering trivialization family: `smoothVectorFieldTopology I M` agrees
with `ContMDiffSection.frameTopology` for any trivializing open cover of `M`. -/
theorem smoothVectorFieldTopology_eq_frameTopology [LocallyCompactSpace E]
    {ι : Type*}
    (e : ι → Trivialization E (π E (TangentSpace I : M → Type _)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → TopologicalSpace.Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ U i) :
    smoothVectorFieldTopology I M =
      ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU :=
  ContMDiffSection.frameTopology_eq_of_covers (I := I) (n := ∞) _ _ _
    (fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩)
    e U hU hcover

/-- The canonical `C^∞` topology on smooth vector fields is Hausdorff. -/
theorem t2Space_smoothVectorFieldTopology :
    let _ := smoothVectorFieldTopology I M
    T2Space Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.t2Space_frameTopology (I := I) (n := ∞) _ _ _
    (fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩)

/-- Pointwise evaluation of smooth vector fields is continuous in `smoothVectorFieldTopology`. -/
theorem continuous_eval_smoothVectorFieldTopology (x : M) :
    let _ := smoothVectorFieldTopology I M
    Continuous (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ X x) :=
  ContMDiffSection.continuous_eval_const (I := I) (n := ∞) _ _ _
    (fun y ↦ ⟨y, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) y⟩) x

/-- Addition and negation of smooth vector fields are continuous in
`smoothVectorFieldTopology`. -/
theorem isTopologicalAddGroup_smoothVectorFieldTopology :
    let _ := smoothVectorFieldTopology I M
    IsTopologicalAddGroup Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := ∞) _ _ _

/-- Scalar multiplication of smooth vector fields is jointly continuous in
`smoothVectorFieldTopology`. -/
theorem continuousSMul_smoothVectorFieldTopology :
    let _ := smoothVectorFieldTopology I M
    ContinuousSMul 𝕜 Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.continuousSMul_frameTopology (I := I) (n := ∞) _ _ _

end SmoothVectorFieldTopology

section ZeroDimTakens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem discreteTopology_of_finrank_eq_zero (I : ModelWithCorners ℝ E H)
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

private theorem continuous_add_smul_manifoldWeakWhitney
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

/-- **Zero-dimensional differential Takens embedding theorem.** On a compact boundaryless
zero-dimensional smooth manifold (`Module.finrank ℝ E = 0`), the pairs `(X, h)` for which the
differential reconstruction map into `EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1))` is a smooth
embedding form an open and dense subset in the product of `smoothVectorFieldTopology` and
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem takens_differential_embedding_zeroDim
    [CompactSpace M] [I.Boundaryless] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 0) :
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
  have hE : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hdisc : DiscreteTopology M := discreteTopology_of_finrank_eq_zero I hdim
  have hfin : Finite M := Set.finite_univ_iff.mp (isCompact_univ.finite_of_discrete)
  have hm1 : 2 * Module.finrank ℝ E + 1 = 1 := by simp [hdim]
  -- Characterize smooth embeddings in dimension 0 as pairs with injective observable `p.2`.
  have hchar : ∀ p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯,
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)) ↔
        Function.Injective p.2 := by
    intro p
    have hinj_iff :
        Function.Injective (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)) ↔
          Function.Injective p.2 := by
      constructor
      · intro hf x y hxy
        apply hf
        ext k
        have hk0 : k.val = 0 := by omega
        simp [differentialReconstruction_apply, hk0, hxy]
      · intro hh x y hxy
        have h0 : (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1) x).ofLp
            ⟨0, by omega⟩ =
            (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1) y).ofLp
            ⟨0, by omega⟩ := congrArg (fun v ↦ v.ofLp ⟨0, by omega⟩) hxy
        exact hh (by simpa [differentialReconstruction_apply] using h0)
    constructor
    · intro hemb
      exact hinj_iff.mp hemb.isEmbedding.injective
    · intro hh
      have hsmooth := contMDiff_differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)
      have himm : Manifold.IsImmersion I
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
          (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1)) :=
        hsmooth.isImmersion_of_injective_mfderiv (by simp) fun x ↦ by
          have _ : Subsingleton (TangentSpace I x) := hE
          exact Function.injective_of_subsingleton _
      exact ⟨himm, (hsmooth.continuous.isClosedEmbedding (hinj_iff.mpr hh)).isEmbedding⟩
  have hset :
      {p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ |
        Manifold.IsSmoothEmbedding I
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
          (differentialReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} =
        (Set.univ : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) ×ˢ
          {h : C^∞⟮I, M; ℝ⟯ | Function.Injective h} := by
    ext p
    simp [hchar]
  rw [hset]
  constructor
  · -- Openness: finite intersection of open non-equality loci on `M × M`.
    have hopen_inj : IsOpen {h : C^∞⟮I, M; ℝ⟯ | Function.Injective h} := by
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
  · -- Density: perturb any smooth observable `h₀` by `t • u` for an injective observable `u`.
    refine dense_univ.prod ?_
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
      have hcont := continuous_add_smul_manifoldWeakWhitney h₀ u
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

end ZeroDimTakens

end Dynamics
