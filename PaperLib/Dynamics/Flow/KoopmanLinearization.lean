module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Dynamics.Flow.Conjugacy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Hom.ContinuousEval
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Koopman Linearization, Super-Linearizing Embeddings, and Invariant Subspaces

Foundations for global Koopman linearizing embeddings of smooth dynamical systems into
finite-dimensional linear ODE systems, super-linearizing embeddings on open subsets of Euclidean
space, and smooth Koopman eigenfunctions and Koopman-invariant observable subspaces:

1. **Smooth flows, equivariance, and conjugacy (`Dynamics.Flow.IsSmoothFlow`,
   `Dynamics.Flow.IsEquivariantFlow`, `Dynamics.Flow.IsSmoothConjugacy`)**: $C^\infty$ real flows
   on smooth manifolds without boundary, equivariant maps (semiconjugacies), and smooth conjugacies
   via `Diffeomorph`.
2. **Linear flows, linearizing and super-linearizing embeddings (`Dynamics.Flow.linearFlow`,
   `Dynamics.Flow.IsLinearizingEmbeddingIn`, `Dynamics.Flow.IsLinearizingEmbedding`,
   `Dynamics.Flow.IsSuperLinearizingEmbedding`,
   `Dynamics.Flow.IsGlobalSuperLinearizingEmbedding`)**:
   operator-exponential linear flows $\Phi_A^t = \exp(tA)$, coordinate-free and
   $\mathbb{R}^n$-valued linearizing embeddings, graph-form super-linearizing embeddings
   $f(x) = (x, p(x))$, and invariance of linearizability under smooth conjugacy.
3. **Smooth Koopman eigenfunctions and invariant subspaces
   (`Dynamics.Flow.IsKoopmanEigenfunction`, `Dynamics.Flow.IsKoopmanInvariantSubspace`,
   `Dynamics.Flow.linearizingPullbackSubspace`)**: exponential characterization of smooth Koopman
   eigenfunctions, finite-dimensional Koopman-invariant subspaces spanned by eigenfunctions or
   pulled back along linearizing embeddings, and state-coordinate containment for
   super-linearizations.

## Main declarations

- `Dynamics.Flow.IsSmoothFlow`, `Dynamics.Flow.IsEquivariantFlow`,
  `Dynamics.Flow.IsSmoothConjugacy`, `Diffeomorph.conjSmoothFlow`.
- `Dynamics.Flow.linearFlow`, `Dynamics.Flow.IsSmoothEmbedding`,
  `Dynamics.Flow.IsLinearizingEmbeddingIn`, `Dynamics.Flow.IsLinearizingEmbedding`,
  `Dynamics.Flow.IsSuperLinearizingEmbedding`, `Dynamics.Flow.IsGlobalSuperLinearizingEmbedding`.
- `Dynamics.Flow.IsKoopmanEigenfunction`,
  `Dynamics.Flow.isKoopmanEigenfunction_iff_hasDerivAt_zero`,
  `Dynamics.Flow.IsKoopmanInvariantSubspace`, `Dynamics.Flow.linearizingPullbackSubspace`.

## References

* Philip Arathoon, Matthew D. Kvalheim, *Koopman Embedding and Super-Linearization
  Counterexamples with Isolated Equilibria*, arXiv:2306.15126 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff

namespace Dynamics.Flow

private lemma isConst_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun z ↦ (hf z).differentiableAt) (fun z ↦ (hf z).deriv) x y

/-! ### 1. Smooth flows, equivariance, and smooth conjugacy -/

section SmoothFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A real flow `Φ : Flow ℝ M` is a smooth flow if the joint map `(t, x) ↦ Φ t x` is `C^∞`. -/
def IsSmoothFlow (Φ : _root_.Flow ℝ M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ Φ p.1 p.2)

lemma isSmoothFlow_def (Φ : _root_.Flow ℝ M) :
    IsSmoothFlow I Φ = ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) := rfl

lemma isSmoothFlow_iff (Φ : _root_.Flow ℝ M) :
    IsSmoothFlow I Φ ↔ ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) := Iff.rfl

/-- For a smooth flow `Φ`, each time-`t` map `x ↦ Φ t x` is `C^∞`. -/
theorem IsSmoothFlow.contMDiff_time {I : ModelWithCorners ℝ E H} {Φ : _root_.Flow ℝ M}
    (hΦ : IsSmoothFlow I Φ) (t : ℝ) :
    ContMDiff I I ∞ (fun x : M ↦ Φ t x) :=
  hΦ.comp (contMDiff_const.prodMk contMDiff_id)

/-- For a smooth flow `Φ`, each orbit `t ↦ Φ t x` is `C^∞`. -/
theorem IsSmoothFlow.contMDiff_orbit {I : ModelWithCorners ℝ E H} {Φ : _root_.Flow ℝ M}
    (hΦ : IsSmoothFlow I Φ) (x : M) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ Φ t x) :=
  hΦ.comp (contMDiff_id.prodMk contMDiff_const)

/-- Each time-`t` map of a smooth flow is a `C^∞` diffeomorphism of `M` with inverse `Φ (-t)`. -/
def IsSmoothFlow.diffeomorph {I : ModelWithCorners ℝ E H} {Φ : _root_.Flow ℝ M}
    (hΦ : IsSmoothFlow I Φ) (t : ℝ) : Diffeomorph I I M M ∞ where
  toEquiv :=
    { toFun := fun x ↦ Φ t x
      invFun := fun x ↦ Φ (-t) x
      left_inv := fun x ↦ by dsimp; rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
      right_inv := fun x ↦ by dsimp; rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply] }
  contMDiff_toFun := hΦ.contMDiff_time t
  contMDiff_invFun := hΦ.contMDiff_time (-t)

@[simp]
theorem IsSmoothFlow.diffeomorph_apply {I : ModelWithCorners ℝ E H} {Φ : _root_.Flow ℝ M}
    (hΦ : IsSmoothFlow I Φ) (t : ℝ) (x : M) :
    hΦ.diffeomorph t x = Φ t x := rfl

@[simp]
theorem IsSmoothFlow.diffeomorph_symm_apply {I : ModelWithCorners ℝ E H} {Φ : _root_.Flow ℝ M}
    (hΦ : IsSmoothFlow I Φ) (t : ℝ) (x : M) :
    (hΦ.diffeomorph t).symm x = Φ (-t) x := rfl

/-- On a real normed space `E`, any flow whose joint action `(t, x) ↦ Φ t x` is `ContDiff ℝ ∞`
is a smooth flow. -/
theorem isSmoothFlow_of_contDiff {Φ : _root_.Flow ℝ E}
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E ↦ Φ p.1 p.2)) :
    IsSmoothFlow 𝓘(ℝ, E) Φ := by
  rw [isSmoothFlow_iff, contMDiff_iff]
  refine ⟨hΦ.continuous, fun x y ↦ ?_⟩
  simpa [extChartAt] using hΦ.contDiffOn

end SmoothFlows

section Equivariance

variable {M₁ : Type*} [TopologicalSpace M₁] {M₂ : Type*} [TopologicalSpace M₂]
  {M₃ : Type*} [TopologicalSpace M₃]

/-- A map `f : M₁ → M₂` between flows `Φ₁` and `Φ₂` is equivariant if `Φ₂ t (f x) = f (Φ₁ t x)`
for all `t : ℝ` and `x : M₁`. -/
def IsEquivariantFlow (Φ₁ : _root_.Flow ℝ M₁) (Φ₂ : _root_.Flow ℝ M₂) (f : M₁ → M₂) : Prop :=
  ∀ (t : ℝ) (x : M₁), Φ₂ t (f x) = f (Φ₁ t x)

lemma isEquivariantFlow_def (Φ₁ : _root_.Flow ℝ M₁) (Φ₂ : _root_.Flow ℝ M₂) (f : M₁ → M₂) :
    IsEquivariantFlow Φ₁ Φ₂ f = (∀ (t : ℝ) (x : M₁), Φ₂ t (f x) = f (Φ₁ t x)) := rfl

lemma isEquivariantFlow_iff (Φ₁ : _root_.Flow ℝ M₁) (Φ₂ : _root_.Flow ℝ M₂) (f : M₁ → M₂) :
    IsEquivariantFlow Φ₁ Φ₂ f ↔ ∀ (t : ℝ) (x : M₁), Φ₂ t (f x) = f (Φ₁ t x) := Iff.rfl

theorem isEquivariantFlow_id (Φ : _root_.Flow ℝ M₁) : IsEquivariantFlow Φ Φ id :=
  fun _ _ ↦ rfl

theorem IsEquivariantFlow.comp {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {Φ₃ : _root_.Flow ℝ M₃} {g : M₂ → M₃} {f : M₁ → M₂}
    (hg : IsEquivariantFlow Φ₂ Φ₃ g) (hf : IsEquivariantFlow Φ₁ Φ₂ f) :
    IsEquivariantFlow Φ₁ Φ₃ (g ∘ f) :=
  fun t x ↦ by simp only [Function.comp_apply, hf t x, hg t (f x)]

/-- A continuous surjective equivariant map is a `_root_.Flow.IsSemiconjugacy`. -/
theorem IsEquivariantFlow.isSemiconjugacy {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {f : M₁ → M₂} (hf : IsEquivariantFlow Φ₁ Φ₂ f) (hcont : Continuous f)
    (hsurj : Function.Surjective f) :
    _root_.Flow.IsSemiconjugacy f Φ₁ Φ₂ :=
  ⟨hcont, hsurj, fun t x ↦ (hf t x).symm⟩

/-- Equivariant maps send equilibria of `Φ₁` to equilibria of `Φ₂`. -/
theorem IsEquivariantFlow.map_fixed {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {f : M₁ → M₂} (hf : IsEquivariantFlow Φ₁ Φ₂ f) {x : M₁} (hx : ∀ t : ℝ, Φ₁ t x = x)
    (t : ℝ) : Φ₂ t (f x) = f x := by
  rw [hf t x, hx t]

end Equivariance

section Conjugacy

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

/-- A `C^∞` diffeomorphism `h : Diffeomorph I₁ I₂ M₁ M₂ ∞` is a smooth conjugacy between
`Φ₁` and `Φ₂` if it is equivariant. -/
def IsSmoothConjugacy (Φ₁ : _root_.Flow ℝ M₁) (Φ₂ : _root_.Flow ℝ M₂)
    (h : Diffeomorph I₁ I₂ M₁ M₂ ∞) : Prop :=
  IsEquivariantFlow Φ₁ Φ₂ h

lemma isSmoothConjugacy_def (Φ₁ : _root_.Flow ℝ M₁) (Φ₂ : _root_.Flow ℝ M₂)
    (h : Diffeomorph I₁ I₂ M₁ M₂ ∞) :
    IsSmoothConjugacy Φ₁ Φ₂ h = IsEquivariantFlow Φ₁ Φ₂ h := rfl

lemma isSmoothConjugacy_iff (Φ₁ : _root_.Flow ℝ M₁) (Φ₂ : _root_.Flow ℝ M₂)
    (h : Diffeomorph I₁ I₂ M₁ M₂ ∞) :
    IsSmoothConjugacy Φ₁ Φ₂ h ↔ ∀ (t : ℝ) (x : M₁), Φ₂ t (h x) = h (Φ₁ t x) := Iff.rfl

theorem IsSmoothConjugacy.refl (Φ : _root_.Flow ℝ M₁) :
    IsSmoothConjugacy Φ Φ (Diffeomorph.refl I₁ M₁ ∞) :=
  fun _ _ ↦ rfl

theorem IsSmoothConjugacy.symm {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {h : Diffeomorph I₁ I₂ M₁ M₂ ∞} (hh : IsSmoothConjugacy Φ₁ Φ₂ h) :
    IsSmoothConjugacy Φ₂ Φ₁ h.symm := by
  intro t y
  apply h.injective
  have h1 : h (h.symm (Φ₂ t y)) = Φ₂ t y := h.apply_symm_apply _
  have h2 : h (Φ₁ t (h.symm y)) = Φ₂ t (h (h.symm y)) := (hh t (h.symm y)).symm
  have h3 : Φ₂ t (h (h.symm y)) = Φ₂ t y := congr_arg (Φ₂ t) (h.apply_symm_apply y)
  exact h2.trans (h3.trans h1.symm)

theorem IsSmoothConjugacy.trans {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {Φ₃ : _root_.Flow ℝ M₃} {h₁ : Diffeomorph I₁ I₂ M₁ M₂ ∞} {h₂ : Diffeomorph I₂ I₃ M₂ M₃ ∞}
    (hh₁ : IsSmoothConjugacy Φ₁ Φ₂ h₁) (hh₂ : IsSmoothConjugacy Φ₂ Φ₃ h₂) :
    IsSmoothConjugacy Φ₁ Φ₃ (h₁.trans h₂) :=
  fun t x ↦ by
    change Φ₃ t (h₂ (h₁ x)) = h₂ (h₁ (Φ₁ t x))
    have h1 : Φ₂ t (h₁ x) = h₁ (Φ₁ t x) := hh₁ t x
    have h2 : Φ₃ t (h₂ (h₁ x)) = h₂ (Φ₂ t (h₁ x)) := hh₂ t (h₁ x)
    rw [h2, h1]

/-- The transported flow `y ↦ h (Φ t (h.symm y))` along a `C^∞` diffeomorphism `h`. -/
noncomputable def _root_.Diffeomorph.conjSmoothFlow (h : Diffeomorph I₁ I₂ M₁ M₂ ∞)
    (Φ : _root_.Flow ℝ M₁) : _root_.Flow ℝ M₂ :=
  h.toHomeomorph.conjFlow Φ

@[simp]
theorem _root_.Diffeomorph.conjSmoothFlow_apply (h : Diffeomorph I₁ I₂ M₁ M₂ ∞)
    (Φ : _root_.Flow ℝ M₁) (t : ℝ) (y : M₂) :
    h.conjSmoothFlow Φ t y = h (Φ t (h.symm y)) :=
  Homeomorph.conjFlow_apply h.toHomeomorph Φ t y

theorem _root_.Diffeomorph.isSmoothFlow_conjSmoothFlow (h : Diffeomorph I₁ I₂ M₁ M₂ ∞)
    {Φ : _root_.Flow ℝ M₁} (hΦ : IsSmoothFlow I₁ Φ) :
    IsSmoothFlow I₂ (h.conjSmoothFlow Φ) := by
  have hfn : (fun p : ℝ × M₂ ↦ h.conjSmoothFlow Φ p.1 p.2) =
      fun p : ℝ × M₂ ↦ h (Φ p.1 (h.symm p.2)) := by
    ext p
    exact h.conjSmoothFlow_apply Φ p.1 p.2
  rw [isSmoothFlow_iff, hfn]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I₂) (𝓘(ℝ, ℝ).prod I₁) ∞
      (fun p : ℝ × M₂ ↦ (p.1, h.symm p.2)) :=
    contMDiff_fst.prodMk (h.symm.contMDiff.comp contMDiff_snd)
  exact h.contMDiff.comp (hΦ.comp h1)

theorem _root_.Diffeomorph.isSmoothConjugacy_conjSmoothFlow (h : Diffeomorph I₁ I₂ M₁ M₂ ∞)
    (Φ : _root_.Flow ℝ M₁) :
    IsSmoothConjugacy Φ (h.conjSmoothFlow Φ) h :=
  fun t x ↦ by simp

/-- A smooth conjugacy `h` induces a bijection between equilibria of `Φ₁` and `Φ₂`. -/
theorem IsSmoothConjugacy.fixed_iff {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {h : Diffeomorph I₁ I₂ M₁ M₂ ∞} (hh : IsSmoothConjugacy Φ₁ Φ₂ h) (x : M₁) :
    (∀ t : ℝ, Φ₂ t (h x) = h x) ↔ (∀ t : ℝ, Φ₁ t x = x) := by
  refine ⟨fun hx t ↦ h.injective ?_, fun hx t ↦ hh.map_fixed hx t⟩
  have h1 : Φ₂ t (h x) = h (Φ₁ t x) := hh t x
  exact h1.symm.trans (hx t)

end Conjugacy

/-! ### 2. Linear flows, linearizing embeddings, and super-linearizing embeddings -/

section LinearFlows

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The linear flow `Φ_A^t(w) = exp(t A) w` generated by a continuous linear endomorphism `A`. -/
noncomputable def linearFlow (A : W →L[ℝ] W) : _root_.Flow ℝ W :=
  A.flow

@[simp]
theorem linearFlow_apply (A : W →L[ℝ] W) (t : ℝ) (w : W) :
    linearFlow A t w = NormedSpace.exp (t • A) w :=
  A.flow_apply t w

/-- The linear flow generated by `A : W →L[ℝ] W` is a smooth flow. -/
theorem isSmoothFlow_linearFlow (A : W →L[ℝ] W) : IsSmoothFlow 𝓘(ℝ, W) (linearFlow A) := by
  have hexp_cd : ContDiff ℝ ∞ (NormedSpace.exp : (W →L[ℝ] W) → (W →L[ℝ] W)) :=
    contDiff_iff_contDiffAt.mpr fun B ↦ (NormedSpace.exp_analytic B).contDiffAt
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
    hexp_cd.comp (contDiff_id.smul contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × W ↦ NormedSpace.exp (p.1 • A) p.2) :=
    (h1.comp contDiff_fst).clm_apply contDiff_snd
  have heq : (fun p : ℝ × W ↦ linearFlow A p.1 p.2) =
      fun p : ℝ × W ↦ NormedSpace.exp (p.1 • A) p.2 := by
    ext p
    exact linearFlow_apply A p.1 p.2
  rw [isSmoothFlow_iff, heq, contMDiff_iff]
  refine ⟨h2.continuous, fun x y ↦ ?_⟩
  simpa [extChartAt] using h2.contDiffOn

/-- Along any linear flow trajectory `t ↦ exp(t A) w`, the derivative at `t` is `A (exp(t A) w)`. -/
theorem hasDerivAt_linearFlow (A : W →L[ℝ] W) (w : W) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linearFlow A s w) (A (linearFlow A t w)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) w)
      (A (NormedSpace.exp (t • A) w)) t := by
    simpa using (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t w)
  have hfn : (fun s : ℝ ↦ linearFlow A s w) = fun s : ℝ ↦ NormedSpace.exp (s • A) w := by
    ext s
    exact linearFlow_apply A s w
  rw [hfn, linearFlow_apply]
  exact h1

/-- Linear flows commute with their infinitesimal generator `A`. -/
theorem linearFlow_comm_generator (A : W →L[ℝ] W) (t : ℝ) (w : W) :
    A (linearFlow A t w) = linearFlow A t (A w) := by
  rw [linearFlow_apply, linearFlow_apply]
  have hcomm : Commute A (t • A) := (Commute.refl A).smul_right t
  have hexp : Commute A (NormedSpace.exp (t • A)) := hcomm.exp_right
  exact DFunLike.congr_fun hexp w

/-- Linear flows act linearly in the state variable. -/
theorem linearFlow_map_add (A : W →L[ℝ] W) (t : ℝ) (w₁ w₂ : W) :
    linearFlow A t (w₁ + w₂) = linearFlow A t w₁ + linearFlow A t w₂ := by
  rw [linearFlow_apply, linearFlow_apply, linearFlow_apply, map_add]

theorem linearFlow_map_sub (A : W →L[ℝ] W) (t : ℝ) (w₁ w₂ : W) :
    linearFlow A t (w₁ - w₂) = linearFlow A t w₁ - linearFlow A t w₂ := by
  rw [linearFlow_apply, linearFlow_apply, linearFlow_apply, map_sub]

theorem linearFlow_map_smul (A : W →L[ℝ] W) (t c : ℝ) (w : W) :
    linearFlow A t (c • w) = c • linearFlow A t w := by
  rw [linearFlow_apply, linearFlow_apply, map_smul]

/-- A continuous linear isomorphism conjugates linear flows. -/
theorem continuousLinearEquiv_isEquivariantFlow_linearFlow {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [CompleteSpace W'] (T : W ≃L[ℝ] W') (A : W →L[ℝ] W) :
    IsEquivariantFlow (linearFlow A)
      (linearFlow ((T.toContinuousLinearMap.comp A).comp T.symm.toContinuousLinearMap)) T := by
  intro t w
  let B : W' →L[ℝ] W' := (T.toContinuousLinearMap.comp A).comp T.symm.toContinuousLinearMap
  let γ : ℝ → W := fun s ↦ T.symm (linearFlow B s (T w))
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (A (γ s)) s := by
    intro s
    have h1 := T.symm.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_linearFlow B (T w) s)
    have hBeq : (T.symm : W' →L[ℝ] W) (B (linearFlow B s (T w))) = A (γ s) := by
      simp [γ, B]
    rw [hBeq] at h1
    exact h1
  let δ : ℝ → W := fun s ↦ NormedSpace.exp ((t - s) • A) (γ s)
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ 0 s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hleft : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      have h1 := HasDerivAt.scomp (g₁ := fun u ↦ NormedSpace.exp (u • A)) (h := fun u ↦ t - u) s
        (hasDerivAt_exp_smul_const A (t - s)) hsub
      convert h1 using 1
      · rfl
      · rw [neg_one_smul]
    have hfull := hleft.clm_apply (hγ_deriv s)
    convert hfull using 1
    simp only [neg_apply, mul_apply_eq_comp]
    abel
  have hδ0 : δ t = δ 0 := isConst_of_hasDerivAt_zero hδ_deriv t 0
  simp only [δ, sub_self, sub_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, γ, linearFlow_apply, ContinuousLinearEquiv.symm_apply_apply] at hδ0
  rw [linearFlow_apply, linearFlow_apply]
  change (NormedSpace.exp (t • B)) (T w) = T ((NormedSpace.exp (t • A)) w)
  exact T.symm_apply_eq.mp hδ0

end LinearFlows

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth embedding `f : M → N` is a `C^∞` map whose differential splits (is an immersion in the
sense of differentials) at every point and which is a topological embedding onto its image. -/
def IsSmoothEmbedding (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ (∀ x : M, IsDiffImmersionAt I J f x) ∧ Topology.IsEmbedding f

lemma isSmoothEmbedding_def (f : M → N) :
    IsSmoothEmbedding I J f =
      (ContMDiff I J ∞ f ∧ (∀ x : M, IsDiffImmersionAt I J f x) ∧ Topology.IsEmbedding f) := rfl

lemma isSmoothEmbedding_iff (f : M → N) :
    IsSmoothEmbedding I J f ↔
      ContMDiff I J ∞ f ∧ (∀ x : M, IsDiffImmersionAt I J f x) ∧ Topology.IsEmbedding f := Iff.rfl

variable {I J}

theorem isSmoothEmbedding_id : IsSmoothEmbedding I I (id : M → M) :=
  ⟨contMDiff_id, fun x ↦ IsDiffImmersionAt.of_mfderiv_isInvertible (by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I x), rfl⟩), Topology.IsEmbedding.id⟩

theorem IsSmoothEmbedding.comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    {g : N → P} {f : M → N} (hg : IsSmoothEmbedding J K g) (hf : IsSmoothEmbedding I J f) :
    IsSmoothEmbedding I K (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x ↦ (hg.2.1 (f x)).comp (hf.2.1 x), hg.2.2.comp hf.2.2⟩

theorem _root_.Diffeomorph.isSmoothEmbedding (h : Diffeomorph I J M N ∞) :
    IsSmoothEmbedding I J h :=
  ⟨h.contMDiff, fun x ↦ (h.isLocalDiffeomorph x).isDiffImmersionAt (by simp),
    h.toHomeomorph.isEmbedding⟩

/-- On finite-dimensional target normed spaces, injectivity of the Fréchet derivative together
with `ContDiff ℝ ∞` and `Topology.IsEmbedding` suffices for a smooth embedding. -/
theorem isSmoothEmbedding_of_contDiff {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {f : F₁ → F₂} (hdiff : ContDiff ℝ ∞ f) (hinj : ∀ x : F₁, Function.Injective (fderiv ℝ f x))
    (hemb : Topology.IsEmbedding f) :
    IsSmoothEmbedding 𝓘(ℝ, F₁) 𝓘(ℝ, F₂) f := by
  refine ⟨hdiff.contMDiff, fun x ↦ ?_, hemb⟩
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm.injective.comp
    ((hinj x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective)

/-- A smooth embedding `f : M → W` into a finite-dimensional real normed space `W` equipped with
a linear flow `linearFlow A` is a linearizing embedding of `(M, Φ)` in `(W, A)`. -/
def IsLinearizingEmbeddingIn (I : ModelWithCorners ℝ E H) (Φ : _root_.Flow ℝ M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →L[ℝ] W) (f : M → W) : Prop :=
  IsSmoothEmbedding I 𝓘(ℝ, W) f ∧ IsEquivariantFlow Φ (linearFlow A) f

lemma isLinearizingEmbeddingIn_def (I : ModelWithCorners ℝ E H) (Φ : _root_.Flow ℝ M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →L[ℝ] W) (f : M → W) :
    IsLinearizingEmbeddingIn I Φ A f =
      (IsSmoothEmbedding I 𝓘(ℝ, W) f ∧ IsEquivariantFlow Φ (linearFlow A) f) := rfl

lemma isLinearizingEmbeddingIn_iff (I : ModelWithCorners ℝ E H) (Φ : _root_.Flow ℝ M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →L[ℝ] W) (f : M → W) :
    IsLinearizingEmbeddingIn I Φ A f ↔
      IsSmoothEmbedding I 𝓘(ℝ, W) f ∧ IsEquivariantFlow Φ (linearFlow A) f := Iff.rfl

/-- A smooth embedding `f : M → (Fin n → ℝ)` is a linearizing embedding of `(M, Φ)` if there is
a linear generator `A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` making `f` equivariant. -/
def IsLinearizingEmbedding (I : ModelWithCorners ℝ E H) (Φ : _root_.Flow ℝ M)
    {n : ℕ} (f : M → (Fin n → ℝ)) : Prop :=
  ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), IsLinearizingEmbeddingIn I Φ A f

lemma isLinearizingEmbedding_iff (I : ModelWithCorners ℝ E H) (Φ : _root_.Flow ℝ M)
    {n : ℕ} (f : M → (Fin n → ℝ)) :
    IsLinearizingEmbedding I Φ f ↔
      ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), IsLinearizingEmbeddingIn I Φ A f := Iff.rfl

/-- Any linearizing embedding into a finite-dimensional real normed space `W` induces a linearizing
embedding into `Fin (Module.finrank ℝ W) → ℝ` via a linear equivalence. -/
theorem IsLinearizingEmbeddingIn.exists_fin {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {Φ : _root_.Flow ℝ M} {A : W →L[ℝ] W}
    {f : M → W} (hf : IsLinearizingEmbeddingIn I Φ A f) :
    ∃ (n : ℕ) (T : W ≃L[ℝ] (Fin n → ℝ)), IsLinearizingEmbedding I Φ (T ∘ f) := by
  let b := Module.finBasis ℝ W
  let T : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  refine ⟨Module.finrank ℝ W, T, ?_⟩
  let B : (Fin (Module.finrank ℝ W) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    (T.toContinuousLinearMap.comp A).comp T.symm.toContinuousLinearMap
  refine ⟨B, T.toDiffeomorph.isSmoothEmbedding.comp hf.1, ?_⟩
  exact (continuousLinearEquiv_isEquivariantFlow_linearFlow T A).comp hf.2

/-- Linearizability is invariant under smooth conjugacy. -/
theorem IsSmoothConjugacy.isLinearizingEmbeddingIn_comp
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {h : Diffeomorph I₁ I₂ M₁ M₂ ∞} (hh : IsSmoothConjugacy Φ₁ Φ₂ h)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : W →L[ℝ] W} {g : M₂ → W} (hg : IsLinearizingEmbeddingIn I₂ Φ₂ A g) :
    IsLinearizingEmbeddingIn I₁ Φ₁ A (g ∘ h) :=
  ⟨hg.1.comp h.isSmoothEmbedding, hg.2.comp hh⟩

theorem IsSmoothConjugacy.isLinearizingEmbedding_comp
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {Φ₁ : _root_.Flow ℝ M₁} {Φ₂ : _root_.Flow ℝ M₂}
    {h : Diffeomorph I₁ I₂ M₁ M₂ ∞} (hh : IsSmoothConjugacy Φ₁ Φ₂ h)
    {n : ℕ} {g : M₂ → (Fin n → ℝ)} (hg : IsLinearizingEmbedding I₂ Φ₂ g) :
    IsLinearizingEmbedding I₁ Φ₁ (g ∘ h) := by
  obtain ⟨A, hA⟩ := hg
  exact ⟨A, hh.isLinearizingEmbeddingIn_comp hA⟩

end Embeddings

section SuperLinearizing

private noncomputable def finAppendCLM (k m : ℕ) :
    (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin (k + m) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ Fin.append q.1 q.2
      map_add' := fun q₁ q₂ ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp
      map_smul' := fun c q ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp }

@[simp]
private lemma finAppendCLM_apply (k m : ℕ) (x : Fin k → ℝ) (y : Fin m → ℝ) :
    finAppendCLM k m (x, y) = Fin.append x y := rfl

private lemma isDiffImmersionAt_opens_subtypeVal {k : ℕ}
    (U : TopologicalSpace.Opens (Fin k → ℝ)) (x : U) :
    IsDiffImmersionAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ)
      (Subtype.val : U → (Fin k → ℝ)) x :=
  (TauCeti.isLocalDiffeomorph_subtype_val (U := U) (n := ∞) x).isDiffImmersionAt (by simp)

/-- Any graph map `x ↦ Fin.append x.1 (p x)` on an open subset `U` of `Fin k → ℝ` with `C^∞`
vertical component `p : U → (Fin m → ℝ)` is automatically a smooth embedding. -/
theorem isSmoothEmbedding_finAppend_opens {k m : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    {p : U → (Fin m → ℝ)} (hp : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ p) :
    IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + m) → ℝ)
      (fun x : U ↦ Fin.append x.val (p x)) := by
  have hf_eq : (fun x : U ↦ Fin.append x.val (p x)) =
      fun x : U ↦ finAppendCLM k m (x.val, p x) := rfl
  have hcontMDiff : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + m) → ℝ) ∞
      (fun x : U ↦ Fin.append x.val (p x)) := by
    rw [hf_eq]
    have hprod : ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, Fin m → ℝ)) ∞
        (fun x : U ↦ (x.val, p x)) := contMDiff_subtypeVal.prodMk hp
    have hlin : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, Fin m → ℝ)) 𝓘(ℝ, Fin (k + m) → ℝ) ∞
        (finAppendCLM k m) := by
      rw [contMDiff_iff]
      refine ⟨(finAppendCLM k m).continuous, fun x y ↦ ?_⟩
      simpa [extChartAt] using (finAppendCLM k m).contDiff.contDiffOn
    exact hlin.comp hprod
  let projL : (Fin (k + m) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd m i)
  have hcomp_eq : projL ∘ (fun y : U ↦ Fin.append y.val (p y)) = Subtype.val := by
    ext y i
    simp [projL, Fin.append_left]
  have himm : ∀ x : U, IsDiffImmersionAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + m) → ℝ)
      (fun y : U ↦ Fin.append y.val (p y)) x := by
    intro x
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by decide
    have hmdiff_f : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + m) → ℝ)
        (fun y : U ↦ Fin.append y.val (p y)) x :=
      (hcontMDiff.contMDiffAt (x := x)).mdifferentiableAt hne
    have hmdiff_p : MDifferentiableAt 𝓘(ℝ, Fin (k + m) → ℝ) 𝓘(ℝ, Fin k → ℝ)
        projL (Fin.append x.val (p x)) :=
      (projL.contDiff.contMDiff.contMDiffAt (x := Fin.append x.val (p x))).mdifferentiableAt hne
    have hsub_imm : IsDiffImmersionAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ)
        (Subtype.val : U → (Fin k → ℝ)) x :=
      isDiffImmersionAt_opens_subtypeVal U x
    rw [← hcomp_eq] at hsub_imm
    exact hsub_imm.of_comp hmdiff_f hmdiff_p
  have hemb : Topology.IsEmbedding (fun x : U ↦ Fin.append x.val (p x)) := by
    refine Topology.IsEmbedding.of_comp hcontMDiff.continuous projL.continuous ?_
    rw [hcomp_eq]
    exact U.is_open'.isOpenEmbedding_subtypeVal.isEmbedding
  exact ⟨hcontMDiff, himm, hemb⟩

/-- A map `f : U → (Fin (k + m) → ℝ)` on an open subset `U` of `Fin k → ℝ` is a
super-linearizing embedding of `(U, Φ)` if it is a linearizing embedding of graph form
`f x = Fin.append x.1 (p x)` for some `C^∞` map `p : U → (Fin m → ℝ)`. -/
def IsSuperLinearizingEmbedding {k m : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (Φ : _root_.Flow ℝ U) (f : U → (Fin (k + m) → ℝ)) : Prop :=
  IsLinearizingEmbedding 𝓘(ℝ, Fin k → ℝ) Φ f ∧
    ∃ p : U → (Fin m → ℝ), ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ p ∧
      ∀ x : U, f x = Fin.append x.val (p x)

lemma isSuperLinearizingEmbedding_iff {k m : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (Φ : _root_.Flow ℝ U) (f : U → (Fin (k + m) → ℝ)) :
    IsSuperLinearizingEmbedding U Φ f ↔
      IsLinearizingEmbedding 𝓘(ℝ, Fin k → ℝ) Φ f ∧
        ∃ p : U → (Fin m → ℝ), ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ p ∧
          ∀ x : U, f x = Fin.append x.val (p x) := Iff.rfl

/-- To construct a super-linearizing embedding on an open subset `U` of `Fin k → ℝ`, it suffices
to give `A` and a `C^∞` map `p : U → (Fin m → ℝ)` such that `x ↦ Fin.append x.1 (p x)` is
equivariant into `linearFlow A`. -/
theorem isSuperLinearizingEmbedding_of_equivariant {k m : ℕ}
    (U : TopologicalSpace.Opens (Fin k → ℝ)) {Φ : _root_.Flow ℝ U}
    {A : (Fin (k + m) → ℝ) →L[ℝ] (Fin (k + m) → ℝ)} {p : U → (Fin m → ℝ)}
    (hp : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ p)
    (heq : IsEquivariantFlow Φ (linearFlow A) (fun x : U ↦ Fin.append x.val (p x))) :
    IsSuperLinearizingEmbedding U Φ (fun x : U ↦ Fin.append x.val (p x)) :=
  ⟨⟨A, isSmoothEmbedding_finAppend_opens U hp, heq⟩, p, hp, fun _ ↦ rfl⟩

/-- A map `f : (Fin k → ℝ) → (Fin (k + m) → ℝ)` on all of `ℝ^k` is a global super-linearizing
embedding of `(ℝ^k, Φ)` if it is a linearizing embedding of graph form `f x = Fin.append x (p x)`
for some `ContDiff ℝ ∞` map `p : (Fin k → ℝ) → (Fin m → ℝ)`. -/
def IsGlobalSuperLinearizingEmbedding {k m : ℕ} (Φ : _root_.Flow ℝ (Fin k → ℝ))
    (f : (Fin k → ℝ) → (Fin (k + m) → ℝ)) : Prop :=
  IsLinearizingEmbedding 𝓘(ℝ, Fin k → ℝ) Φ f ∧
    ∃ p : (Fin k → ℝ) → (Fin m → ℝ), ContDiff ℝ ∞ p ∧ ∀ x : Fin k → ℝ, f x = Fin.append x (p x)

lemma isGlobalSuperLinearizingEmbedding_iff {k m : ℕ} (Φ : _root_.Flow ℝ (Fin k → ℝ))
    (f : (Fin k → ℝ) → (Fin (k + m) → ℝ)) :
    IsGlobalSuperLinearizingEmbedding Φ f ↔
      IsLinearizingEmbedding 𝓘(ℝ, Fin k → ℝ) Φ f ∧
        ∃ p : (Fin k → ℝ) → (Fin m → ℝ), ContDiff ℝ ∞ p ∧
          ∀ x : Fin k → ℝ, f x = Fin.append x (p x) := Iff.rfl

/-- Any graph map `x ↦ Fin.append x (p x)` on `Fin k → ℝ` with `ContDiff ℝ ∞ p` is a smooth
embedding into `Fin (k + m) → ℝ`. -/
theorem isSmoothEmbedding_finAppend {k m : ℕ} {p : (Fin k → ℝ) → (Fin m → ℝ)}
    (hp : ContDiff ℝ ∞ p) :
    IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + m) → ℝ)
      (fun x : Fin k → ℝ ↦ Fin.append x (p x)) := by
  have hdiff : ContDiff ℝ ∞ (fun x : Fin k → ℝ ↦ Fin.append x (p x)) :=
    (finAppendCLM k m).contDiff.comp (contDiff_id.prodMk hp)
  let projL : (Fin (k + m) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd m i)
  have hleft : Function.LeftInverse projL (fun x : Fin k → ℝ ↦ Fin.append x (p x)) := by
    intro x
    ext i
    simp [projL, Fin.append_left]
  refine isSmoothEmbedding_of_contDiff hdiff (fun x ↦ ?_)
    (Topology.IsEmbedding.of_leftInverse hleft projL.continuous hdiff.continuous)
  have hcomp : projL.comp (fderiv ℝ (fun y ↦ Fin.append y (p y)) x) =
      ContinuousLinearMap.id ℝ _ := by
    have hdiffAt : DifferentiableAt ℝ (fun y ↦ Fin.append y (p y)) x :=
      (hdiff.contDiffAt (x := x)).differentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h1 : HasFDerivAt (fun y ↦ projL (Fin.append y (p y)))
        (projL.comp (fderiv ℝ (fun y ↦ Fin.append y (p y)) x)) x :=
      projL.hasFDerivAt.comp x hdiffAt.hasFDerivAt
    have h2 : (fun y ↦ projL (Fin.append y (p y))) = id := funext hleft
    rw [h2] at h1
    exact h1.unique (hasFDerivAt_id x)
  exact Function.HasLeftInverse.injective ⟨projL, fun v ↦
    DFunLike.congr_fun hcomp v⟩

theorem isGlobalSuperLinearizingEmbedding_of_equivariant {k m : ℕ}
    {Φ : _root_.Flow ℝ (Fin k → ℝ)} {A : (Fin (k + m) → ℝ) →L[ℝ] (Fin (k + m) → ℝ)}
    {p : (Fin k → ℝ) → (Fin m → ℝ)} (hp : ContDiff ℝ ∞ p)
    (heq : IsEquivariantFlow Φ (linearFlow A) (fun x : Fin k → ℝ ↦ Fin.append x (p x))) :
    IsGlobalSuperLinearizingEmbedding Φ (fun x : Fin k → ℝ ↦ Fin.append x (p x)) :=
  ⟨⟨A, isSmoothEmbedding_finAppend hp, heq⟩, p, hp, fun _ ↦ rfl⟩

/-- Every global super-linearizing embedding on `Fin k → ℝ` restricts to a super-linearizing
embedding on `⊤ : TopologicalSpace.Opens (Fin k → ℝ)`. -/
theorem IsGlobalSuperLinearizingEmbedding.toOpensTop {k m : ℕ}
    {Φ : _root_.Flow ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → (Fin (k + m) → ℝ)}
    (hf : IsGlobalSuperLinearizingEmbedding Φ f) :
    IsSuperLinearizingEmbedding (⊤ : TopologicalSpace.Opens (Fin k → ℝ))
      ((Homeomorph.Set.univ (Fin k → ℝ)).symm.conjFlow Φ) (fun x ↦ f x.val) := by
  obtain ⟨⟨A, hemb, heq⟩, p, hp, hform⟩ := hf
  have hopen : IsOpen (⊤ : TopologicalSpace.Opens (Fin k → ℝ)).carrier := isOpen_univ
  have hsub : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ)
      (Subtype.val : (⊤ : TopologicalSpace.Opens (Fin k → ℝ)) → (Fin k → ℝ)) :=
    ⟨contMDiff_subtypeVal,
      fun x ↦ isDiffImmersionAt_opens_subtypeVal (⊤ : TopologicalSpace.Opens (Fin k → ℝ)) x,
      hopen.isOpenEmbedding_subtypeVal.isEmbedding⟩
  refine ⟨⟨A, hemb.comp hsub, fun t x ↦ ?_⟩, fun x ↦ p x.val,
    hp.contMDiff.comp contMDiff_subtypeVal, fun x ↦ hform x.val⟩
  have hconj : ((Homeomorph.Set.univ (Fin k → ℝ)).symm.conjFlow Φ) t x =
      (Homeomorph.Set.univ (Fin k → ℝ)).symm (Φ t x.val) :=
    Homeomorph.conjFlow_apply (Homeomorph.Set.univ (Fin k → ℝ)).symm Φ t x
  rw [hconj]
  exact heq t x.val

end SuperLinearizing

/-! ### 3. Smooth Koopman eigenfunctions and Koopman-invariant subspaces -/

section KoopmanEigenfunctions

variable {M : Type*} [TopologicalSpace M]

/-- A real-valued observable `ψ : M → ℝ` is a Koopman eigenfunction of `Φ` with eigenvalue `lam`
if `ψ (Φ t x) = Real.exp (lam * t) * ψ x` for all `t : ℝ` and `x : M`. -/
def IsKoopmanEigenfunction (Φ : _root_.Flow ℝ M) (lam : ℝ) (ψ : M → ℝ) : Prop :=
  ∀ (t : ℝ) (x : M), ψ (Φ t x) = Real.exp (lam * t) * ψ x

lemma isKoopmanEigenfunction_def (Φ : _root_.Flow ℝ M) (lam : ℝ) (ψ : M → ℝ) :
    IsKoopmanEigenfunction Φ lam ψ =
      (∀ (t : ℝ) (x : M), ψ (Φ t x) = Real.exp (lam * t) * ψ x) := rfl

lemma isKoopmanEigenfunction_iff (Φ : _root_.Flow ℝ M) (lam : ℝ) (ψ : M → ℝ) :
    IsKoopmanEigenfunction Φ lam ψ ↔
      ∀ (t : ℝ) (x : M), ψ (Φ t x) = Real.exp (lam * t) * ψ x := Iff.rfl

/-- Differential characterization of Koopman eigenfunctions: `ψ (Φ t x) = exp(lam * t) ψ x` for all
`t, x` iff `d/dt|_{t=0} ψ(Φ t x) = lam * ψ x` for all `x`. -/
theorem isKoopmanEigenfunction_iff_hasDerivAt_zero (Φ : _root_.Flow ℝ M) (lam : ℝ) (ψ : M → ℝ) :
    IsKoopmanEigenfunction Φ lam ψ ↔
      ∀ x : M, HasDerivAt (fun s : ℝ ↦ ψ (Φ s x)) (lam * ψ x) 0 := by
  constructor
  · intro heig x
    have hfun : (fun s : ℝ ↦ ψ (Φ s x)) = fun s : ℝ ↦ Real.exp (lam * s) * ψ x :=
      funext fun s ↦ heig s x
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) (lam * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul lam
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s))
        (Real.exp (lam * 0) * (lam * 1)) 0 :=
      (Real.hasDerivAt_exp (lam * 0)).comp 0 hlin
    have hmul := hexp.mul_const (ψ x)
    convert hmul using 1
    simp [mul_comm]
  · intro h0 t x
    have hderiv_t : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ψ (Φ u x)) (lam * ψ (Φ s x)) s := by
      intro s
      have hshift : (fun u : ℝ ↦ ψ (Φ u x)) = fun u : ℝ ↦ ψ (Φ (u - s) (Φ s x)) := by
        ext u
        rw [← Φ.map_add, sub_add_cancel]
      rw [hshift]
      have hsub : HasDerivAt (fun u : ℝ ↦ u - s) 1 s := (hasDerivAt_id s).sub_const s
      have h0' : HasDerivAt (fun v : ℝ ↦ ψ (Φ v (Φ s x))) (lam * ψ (Φ s x)) (s - s) := by
        rw [sub_self]
        exact h0 (Φ s x)
      have hcomp := HasDerivAt.scomp (g₁ := fun v : ℝ ↦ ψ (Φ v (Φ s x)))
        (h := fun u : ℝ ↦ u - s) s h0' hsub
      convert hcomp using 1
      · rfl
      · simp
    let γ : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * ψ (Φ s x)
    have hγ : ∀ s : ℝ, HasDerivAt γ 0 s := by
      intro s
      have hlin : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam * 1) s :=
        (hasDerivAt_id s).const_mul (-lam)
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
          (Real.exp (-lam * s) * (-lam * 1)) s :=
        (Real.hasDerivAt_exp (-lam * s)).comp s hlin
      have hm := he.mul (hderiv_t s)
      convert hm using 1
      ring
    have hconst : γ t = γ 0 :=
      isConst_of_hasDerivAt_zero hγ t 0
    have hγ0 : γ 0 = ψ x := by
      simp [γ, Φ.map_zero_apply]
    have hγt : Real.exp (-lam * t) * ψ (Φ t x) = ψ x := hconst.trans hγ0
    calc ψ (Φ t x) = Real.exp (lam * t) * (Real.exp (-lam * t) * ψ (Φ t x)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hzero : lam * t + -lam * t = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
      _ = Real.exp (lam * t) * ψ x := by rw [hγt]

/-- A real linear subspace `F` of observables `M → ℝ` is Koopman-invariant if `x ↦ ψ (Φ t x)` lies
in `F` whenever `ψ ∈ F` and `t : ℝ`. -/
def IsKoopmanInvariantSubspace (Φ : _root_.Flow ℝ M) (F : Submodule ℝ (M → ℝ)) : Prop :=
  ∀ (t : ℝ) (ψ : M → ℝ), ψ ∈ F → (fun x : M ↦ ψ (Φ t x)) ∈ F

lemma isKoopmanInvariantSubspace_def (Φ : _root_.Flow ℝ M) (F : Submodule ℝ (M → ℝ)) :
    IsKoopmanInvariantSubspace Φ F =
      (∀ (t : ℝ) (ψ : M → ℝ), ψ ∈ F → (fun x : M ↦ ψ (Φ t x)) ∈ F) := rfl

lemma isKoopmanInvariantSubspace_iff (Φ : _root_.Flow ℝ M) (F : Submodule ℝ (M → ℝ)) :
    IsKoopmanInvariantSubspace Φ F ↔
      ∀ (t : ℝ) (ψ : M → ℝ), ψ ∈ F → (fun x : M ↦ ψ (Φ t x)) ∈ F := Iff.rfl

/-- The span of any finite family of Koopman eigenfunctions is finite-dimensional and
Koopman-invariant. -/
theorem span_koopmanEigenfunction_invariant {n : ℕ} (Φ : _root_.Flow ℝ M)
    (lam : Fin n → ℝ) (ψ : Fin n → M → ℝ)
    (heig : ∀ i : Fin n, IsKoopmanEigenfunction Φ (lam i) (ψ i)) :
    Module.Finite ℝ (Submodule.span ℝ (Set.range ψ)) ∧
      IsKoopmanInvariantSubspace Φ (Submodule.span ℝ (Set.range ψ)) := by
  refine ⟨FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ), fun t f hf ↦ ?_⟩
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    have hfun : (fun x : M ↦ ψ i (Φ t x)) = Real.exp (lam i * t) • ψ i :=
      funext fun x ↦ heig i t x
    rw [hfun]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | zero =>
    exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    exact Submodule.smul_mem _ c ih

/-- Given a linearizing embedding (or any equivariant map) `f : M → W` into `(W, linearFlow A)`,
the pullback subspace `{x ↦ α (f x) | α : W →L[ℝ] ℝ}` of observables on `M` is finite-dimensional
and Koopman-invariant. -/
noncomputable def linearizingPullbackSubspace {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : M → W) : Submodule ℝ (M → ℝ) :=
  LinearMap.range
    ({ toFun := fun α : W →L[ℝ] ℝ ↦ fun x : M ↦ α (f x)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (W →L[ℝ] ℝ) →ₗ[ℝ] (M → ℝ))

omit [TopologicalSpace M] in
theorem mem_linearizingPullbackSubspace_iff {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : M → W) (g : M → ℝ) :
    g ∈ linearizingPullbackSubspace f ↔ ∃ α : W →L[ℝ] ℝ, ∀ x : M, α (f x) = g x := by
  rw [linearizingPullbackSubspace, LinearMap.mem_range]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun x ↦ congr_fun hα x⟩, fun ⟨α, hα⟩ ↦ ⟨α, funext hα⟩⟩

omit [TopologicalSpace M] in
theorem finiteDimensional_linearizingPullbackSubspace {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (f : M → W) :
    Module.Finite ℝ (linearizingPullbackSubspace f) :=
  LinearMap.finiteDimensional_range _

theorem isKoopmanInvariantSubspace_linearizingPullbackSubspace {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Φ : _root_.Flow ℝ M} {A : W →L[ℝ] W} {f : M → W}
    (heq : IsEquivariantFlow Φ (linearFlow A) f) :
    IsKoopmanInvariantSubspace Φ (linearizingPullbackSubspace f) := by
  intro t g hg
  rw [mem_linearizingPullbackSubspace_iff] at hg ⊢
  obtain ⟨α, hα⟩ := hg
  refine ⟨α.comp (NormedSpace.exp (t • A)), fun x ↦ ?_⟩
  have h1 : α (linearFlow A t (f x)) = α (f (Φ t x)) := congr_arg α (heq t x)
  rw [linearFlow_apply] at h1
  exact h1.trans (hα (Φ t x))

/-- For a super-linearizing embedding `f(x) = (x, p(x))` on `U ⊆ ℝ^k`, the Koopman-invariant
pullback subspace contains every state coordinate function `x ↦ x.1 i`. -/
theorem coord_mem_linearizingPullbackSubspace_of_superLinearizing {k m : ℕ}
    {U : TopologicalSpace.Opens (Fin k → ℝ)} {Φ : _root_.Flow ℝ U}
    {f : U → (Fin (k + m) → ℝ)} (hf : IsSuperLinearizingEmbedding U Φ f) (i : Fin k) :
    (fun x : U ↦ x.val i) ∈ linearizingPullbackSubspace f := by
  rw [mem_linearizingPullbackSubspace_iff]
  obtain ⟨_, p, _, hform⟩ := hf
  refine ⟨ContinuousLinearMap.proj (Fin.castAdd m i), fun x ↦ ?_⟩
  simp [hform x, Fin.append_left]

end KoopmanEigenfunctions

end Dynamics.Flow
