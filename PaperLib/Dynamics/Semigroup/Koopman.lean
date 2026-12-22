module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Koopman Composition Operators, Infinitesimal Generators, and $L^2$ Pullback Bounds

Continuous- and discrete-time Koopman composition operators associated with semiflows and
measurable maps:
1. **Semiflows and bridges**: `IsSemiflow`, iteration `Φ (n * t) = (Φ t)^[n]`, bridges from
   `Flow`, `IsContinuousSemigroup`, and `TauCeti.Semigroups.StronglyContinuousSemigroup`, and
   nontrivial positive/negative witnesses.
2. **Koopman composition operators**: `koopmanOp`, `discreteKoopmanOp`, linear maps
   `koopmanLinearMap` / `discreteKoopmanLinearMap`, and algebra endomorphisms `koopmanAlgHom` /
   `discreteKoopmanAlgHom`.
3. **Infinitesimal generators, eigenfunctions, and exponential evolution**:
   `HasContinuousKoopmanOrbit`, `HasKoopmanGenerator`, `IsKoopmanGenEigenfunction`, Banach-space
   `iff` exponential characterization `forall_eq_exp_smul_iff`, `[RCLike 𝕜]` modal evolution with
   finite modal superposition, bridge to `MeasureTheory.IsKoopmanEigenfunction` and
   `MeasureTheory.koopmanPointSpectrum`, and matrix exponential evolution with discrete iteration.
4. **Bounded $L^2(\mu)$ Koopman pullback**: `HasBoundedKoopmanPullback` (via `eLpNorm`, immune to
   Bochner integral totalized-zero defaults), exact pushforward-domination equivalence
   `hasBoundedKoopmanPullback_iff_map_le`, upgrade to arbitrary normed codomains, Bochner integral
   inequality under `MemLp`, `MeasurePreserving` bridge ($C = 1$), composition/iteration closure,
   quantitative invariance-residual stability, and concrete `Fin 2` witnesses.

## Main declarations

- `Dynamics.Semigroup.IsSemiflow`, `Dynamics.Semigroup.IsSemiflow.iterate_eq`, `Flow.isSemiflow`,
  `Flow.isSemiflow_nnreal`, `Dynamics.Semigroup.IsContinuousSemigroup.isSemiflow`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isSemiflow_realOperator`.
- `Dynamics.Semigroup.koopmanOp`, `Dynamics.Semigroup.discreteKoopmanOp`,
  `Dynamics.Semigroup.koopmanLinearMap`, `Dynamics.Semigroup.discreteKoopmanLinearMap`,
  `Dynamics.Semigroup.koopmanAlgHom`, `Dynamics.Semigroup.discreteKoopmanAlgHom`.
- `Dynamics.Semigroup.HasContinuousKoopmanOrbit`, `Dynamics.Semigroup.HasKoopmanGenerator`,
  `Dynamics.Semigroup.IsKoopmanGenEigenfunction`,
  `Dynamics.Semigroup.IsSemiflow.forall_eq_exp_smul_iff`,
  `Dynamics.Semigroup.IsSemiflow.apply_eq_exp_smul_of_isKoopmanGenEigenfunction`,
  `Dynamics.Semigroup.IsSemiflow.isKoopmanEigenfunction_of_isKoopmanGenEigenfunction`,
  `Dynamics.Semigroup.IsSemiflow.forall_eq_exp_matrix_mulVec_iff`,
  `Dynamics.Semigroup.IsSemiflow.eq_exp_matrix_pow_mulVec_of_hasKoopmanGenerator`.
- `Dynamics.Semigroup.HasBoundedKoopmanPullback`,
  `Dynamics.Semigroup.hasBoundedKoopmanPullback_iff_map_le`,
  `MeasureTheory.MeasurePreserving.hasBoundedKoopmanPullback`,
  `Dynamics.Semigroup.HasBoundedKoopmanPullback.eLpNorm_comp_le`,
  `Dynamics.Semigroup.HasBoundedKoopmanPullback.integral_norm_sq_comp_le`,
  `Dynamics.Semigroup.HasBoundedKoopmanPullback.eLpNorm_koopman_residual_le`.

## References

* William T. Redman, *On Koopman Mode Decomposition and Tensor Component Analysis*,
  arXiv:2101.00555 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### 1. Semiflows and bridges -/

section Semiflows
variable {X : Type*}

/-- A family $\Phi : \mathbb{R} \to X \to X$ is a (one-parameter) semiflow if $\Phi_0(x) = x$ and
$\Phi_{s + t}(x) = \Phi_s(\Phi_t(x))$ for all $s, t \ge 0$ and $x \in X$. -/
def IsSemiflow (Φ : ℝ → X → X) : Prop :=
  (∀ x : X, Φ 0 x = x) ∧ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x : X, Φ (s + t) x = Φ s (Φ t x)

lemma isSemiflow_def (Φ : ℝ → X → X) : IsSemiflow Φ =
    ((∀ x : X, Φ 0 x = x) ∧ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x : X, Φ (s + t) x = Φ s (Φ t x)) := rfl

@[simp, grind =] lemma isSemiflow_iff {Φ : ℝ → X → X} : IsSemiflow Φ ↔
    (∀ x : X, Φ 0 x = x) ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x : X, Φ (s + t) x = Φ s (Φ t x) := Iff.rfl

variable {Φ : ℝ → X → X}
/-- At time $t = 0$, a semiflow acts as the identity. -/
lemma IsSemiflow.map_zero (hΦ : IsSemiflow Φ) (x : X) : Φ 0 x = x := hΦ.1 x

/-- Semigroup cocycle law $\Phi_{s + t}(x) = \Phi_s(\Phi_t(x))$ for $s, t \ge 0$. -/
lemma IsSemiflow.map_add (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    Φ (s + t) x = Φ s (Φ t x) := hΦ.2 hs ht x

/-- Maps of a one-parameter semiflow at nonnegative times commute. -/
lemma IsSemiflow.map_comm (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    Φ s (Φ t x) = Φ t (Φ s x) := by rw [← hΦ.map_add hs ht, add_comm, hΦ.map_add ht hs]

/-- Discrete-time iteration of a semiflow: $\Phi_{n t}(x) = \Phi_t^{[n]}(x)$ for $n \in \mathbb{N}$
and $t \ge 0$. -/
theorem IsSemiflow.iterate_eq (hΦ : IsSemiflow Φ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Φ ((n : ℝ) * t) x = (Φ t)^[n] x := by
  induction n with
  | zero => simp [hΦ.map_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm,
      hΦ.map_add ht (mul_nonneg (Nat.cast_nonneg n) ht), ih, Function.iterate_succ_apply']

/-- The stationary identity family `fun _ x ↦ x` is a semiflow on any type. -/
theorem isSemiflow_id : IsSemiflow (fun (_ : ℝ) (x : X) ↦ x) := ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Non-tautology witness: on any nontrivial type, a constant map fails $\Phi_0 = \mathrm{id}$. -/
theorem exists_not_isSemiflow_map_zero [Nontrivial X] : ∃ Φ : ℝ → X → X, ¬ IsSemiflow Φ := by
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact ⟨fun _ _ ↦ y, fun h ↦ hxy (h.map_zero x).symm⟩
end Semiflows

section SemiflowBridges
open scoped NNReal

/-- Every continuous real-time flow `ϕ : Flow ℝ X` is a semiflow. -/
theorem _root_.Flow.isSemiflow {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X) : IsSemiflow ϕ :=
  ⟨ϕ.map_zero', fun _ _ _ _ x ↦ ϕ.map_add _ _ x⟩

/-- Every continuous nonnegative-time semiflow `ϕ : Flow ℝ≥0 X` extended by `Real.toNNReal` is a
semiflow. -/
theorem _root_.Flow.isSemiflow_nnreal {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ≥0 X) :
    IsSemiflow (fun t x ↦ ϕ (Real.toNNReal t) x) :=
  ⟨fun x ↦ by simp, fun _ _ hs ht x ↦ by dsimp only; rw [Real.toNNReal_add hs ht, ϕ.map_add]⟩

/-- Every continuous dynamical semigroup on a topological space is a semiflow. -/
theorem IsContinuousSemigroup.isSemiflow {H : Type*} [TopologicalSpace H] {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) : IsSemiflow S :=
  ⟨hS.map_zero, fun _ _ hs ht x ↦ hS.map_add hs ht x⟩

/-- A family of maps on a topological space is a continuous dynamical semigroup if and only if it is
a semiflow whose time-$t$ maps are continuous for all $t \ge 0$. -/
theorem isContinuousSemigroup_iff_isSemiflow_and_continuous {H : Type*} [TopologicalSpace H]
    {S : ℝ → H → H} :
    IsContinuousSemigroup S ↔ IsSemiflow S ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → Continuous (S t) := by
  simp only [isContinuousSemigroup_iff, isSemiflow_iff, and_assoc]

/-- Every strongly continuous linear $C_0$-semigroup on a real normed space induces a semiflow. -/
theorem _root_.TauCeti.Semigroups.StronglyContinuousSemigroup.isSemiflow_realOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) :
    IsSemiflow (fun t x ↦ S.realOperator t x) :=
  IsContinuousSemigroup.isSemiflow
    (StronglyContinuousSemigroup.isContinuousSemigroup_realOperator S)

/-- The linear exponential contraction flow $S_\gamma(t)(x) = e^{-\gamma t} x$ is a semiflow. -/
theorem isSemiflow_expContractionFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) : IsSemiflow (expContractionFlow (E := E) γ) :=
  IsContinuousSemigroup.isSemiflow (isContinuousSemigroup_expContractionFlow γ)

/-- Non-tautology witness: on any nontrivial real normed space $E$, there exists a family satisfying
$\Phi_0 = \mathrm{id}$ that fails the cocycle law $\Phi_{s + t} = \Phi_s \circ \Phi_t$. -/
theorem exists_not_isSemiflow_cocycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ Φ : ℝ → E → E, (∀ x : E, Φ 0 x = x) ∧ ¬ IsSemiflow Φ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t x ↦ x + (t ^ 2) • v, fun x ↦ by simp, fun h ↦ hv ?_⟩
  have h11 : ((1 + 1 : ℝ) ^ 2) • v = (1 ^ 2 : ℝ) • v + (1 ^ 2 : ℝ) • v := by
    simpa only [zero_add] using h.map_add zero_le_one zero_le_one (0 : E)
  have h4 : (4 : ℝ) • v = (2 : ℝ) • v := by
    have hL : (1 + 1 : ℝ) ^ 2 = 4 := by norm_num
    have hR : (1 ^ 2 : ℝ) • v + (1 ^ 2 : ℝ) • v = (2 : ℝ) • v := by rw [← add_smul]; norm_num
    rwa [hL, hR] at h11
  have h2 : (2 : ℝ) • v = 0 := by
    calc (2 : ℝ) • v = (4 : ℝ) • v - (2 : ℝ) • v := by rw [← sub_smul]; norm_num
      _ = 0 := sub_eq_zero.mpr h4
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
end SemiflowBridges

/-! ### 2. Continuous- and discrete-time Koopman composition operators -/

section KoopmanOperators
variable {X F : Type*}

/-- Continuous-time Koopman composition operator $(K_\Phi^t g)(x) = g(\Phi_t(x))$. -/
def koopmanOp (Φ : ℝ → X → X) (t : ℝ) (g : X → F) : X → F := fun x ↦ g (Φ t x)

lemma koopmanOp_def (Φ : ℝ → X → X) (t : ℝ) (g : X → F) : koopmanOp Φ t g = fun x ↦ g (Φ t x) := rfl

@[simp, grind =] lemma koopmanOp_apply (Φ : ℝ → X → X) (t : ℝ) (g : X → F) (x : X) :
    koopmanOp Φ t g x = g (Φ t x) := rfl

/-- Discrete-time Koopman composition operator $(U_T g)(x) = g(T(x))$. -/
def discreteKoopmanOp (T : X → X) (g : X → F) : X → F := g ∘ T

lemma discreteKoopmanOp_def (T : X → X) (g : X → F) : discreteKoopmanOp T g = g ∘ T := rfl

@[simp, grind =] lemma discreteKoopmanOp_apply (T : X → X) (g : X → F) (x : X) :
    discreteKoopmanOp T g x = g (T x) := rfl

lemma koopmanOp_eq_discreteKoopmanOp (Φ : ℝ → X → X) (t : ℝ) (g : X → F) :
    koopmanOp Φ t g = discreteKoopmanOp (Φ t) g := rfl

@[simp] lemma discreteKoopmanOp_id (g : X → F) : discreteKoopmanOp id g = g := rfl

/-- Contravariant functoriality: $U_{S \circ T}(g) = U_T(U_S(g))$. -/
lemma discreteKoopmanOp_comp (S T : X → X) (g : X → F) :
    discreteKoopmanOp (S ∘ T) g = discreteKoopmanOp T (discreteKoopmanOp S g) := rfl

/-- Iteration of the discrete-time Koopman operator matches iteration of the underlying map. -/
theorem discreteKoopmanOp_iterate (T : X → X) (n : ℕ) (g : X → F) :
    (discreteKoopmanOp T)^[n] g = discreteKoopmanOp (T^[n]) g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]; ext x
    exact congrArg g (Function.iterate_succ_apply' T n x).symm

section SemiflowKoopman
variable {Φ : ℝ → X → X}
/-- For a semiflow $\Phi$, the time-$0$ Koopman operator acts as the identity. -/
lemma IsSemiflow.koopmanOp_zero (hΦ : IsSemiflow Φ) (g : X → F) : koopmanOp Φ 0 g = g := by
  ext x; exact congrArg g (hΦ.map_zero x)

/-- For a semiflow $\Phi$, `koopmanOp Φ 0 = id`. -/
lemma IsSemiflow.koopmanOp_zero_eq_id (hΦ : IsSemiflow Φ) :
    koopmanOp (F := F) Φ 0 = id := funext hΦ.koopmanOp_zero

/-- For a semiflow $\Phi$, $K_\Phi^{s + t}(g) = K_\Phi^t(K_\Phi^s(g))$ for $s, t \ge 0$. -/
theorem IsSemiflow.koopmanOp_add (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (g : X → F) : koopmanOp Φ (s + t) g = koopmanOp Φ t (koopmanOp Φ s g) := by
  ext x; exact congrArg g (hΦ.map_add hs ht x)

/-- For a semiflow $\Phi$, Koopman operators at nonnegative times commute. -/
theorem IsSemiflow.koopmanOp_comm (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (g : X → F) : koopmanOp Φ s (koopmanOp Φ t g) = koopmanOp Φ t (koopmanOp Φ s g) := by
  ext x; exact congrArg g (hΦ.map_comm ht hs x)

/-- For a semiflow $\Phi$, $K_\Phi^{n t}(g) = (U_{\Phi_t})^{[n]}(g)$ for $n \in \mathbb{N}$ and
$t \ge 0$. -/
theorem IsSemiflow.koopmanOp_nsmul (hΦ : IsSemiflow Φ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (g : X → F) :
    koopmanOp Φ ((n : ℝ) * t) g = (discreteKoopmanOp (Φ t))^[n] g := by
  rw [discreteKoopmanOp_iterate]; ext x; exact congrArg g (hΦ.iterate_eq n ht x)
end SemiflowKoopman

@[simp] lemma koopmanOp_zero_fun [Zero F] (Φ : ℝ → X → X) (t : ℝ) :
    koopmanOp Φ t (0 : X → F) = 0 := rfl

@[simp] lemma koopmanOp_add_fun [Add F] (Φ : ℝ → X → X) (t : ℝ) (f g : X → F) :
    koopmanOp Φ t (f + g) = koopmanOp Φ t f + koopmanOp Φ t g := rfl

@[simp] lemma koopmanOp_smul_fun {R : Type*} [SMul R F] (Φ : ℝ → X → X) (t : ℝ) (c : R)
    (g : X → F) : koopmanOp Φ t (c • g) = c • koopmanOp Φ t g := rfl

@[simp] lemma koopmanOp_one [One F] (Φ : ℝ → X → X) (t : ℝ) : koopmanOp Φ t (1 : X → F) = 1 := rfl

@[simp] lemma koopmanOp_mul [Mul F] (Φ : ℝ → X → X) (t : ℝ) (f g : X → F) :
    koopmanOp Φ t (f * g) = koopmanOp Φ t f * koopmanOp Φ t g := rfl

@[simp] lemma discreteKoopmanOp_one [One F] (T : X → X) : discreteKoopmanOp T (1 : X → F) = 1 := rfl

@[simp] lemma discreteKoopmanOp_mul [Mul F] (T : X → X) (f g : X → F) :
    discreteKoopmanOp T (f * g) = discreteKoopmanOp T f * discreteKoopmanOp T g := rfl

section BundledLinear
variable (𝕜 : Type*) [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]

/-- Discrete-time Koopman operator bundled as a `𝕜`-linear endomorphism on $X \to F$. -/
def discreteKoopmanLinearMap (T : X → X) : (X → F) →ₗ[𝕜] (X → F) where
  toFun := discreteKoopmanOp T; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma discreteKoopmanLinearMap_def (T : X → X) (g : X → F) :
    discreteKoopmanLinearMap 𝕜 T g = discreteKoopmanOp T g := rfl

@[simp, grind =] lemma discreteKoopmanLinearMap_apply (T : X → X) (g : X → F) (x : X) :
    discreteKoopmanLinearMap 𝕜 T g x = g (T x) := rfl

/-- Continuous-time Koopman operator at time $t$ bundled as a `𝕜`-linear endomorphism on
$X \to F$. -/
def koopmanLinearMap (Φ : ℝ → X → X) (t : ℝ) : (X → F) →ₗ[𝕜] (X → F) where
  toFun := koopmanOp Φ t; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma koopmanLinearMap_def (Φ : ℝ → X → X) (t : ℝ) (g : X → F) :
    koopmanLinearMap 𝕜 Φ t g = koopmanOp Φ t g := rfl

@[simp, grind =] lemma koopmanLinearMap_apply (Φ : ℝ → X → X) (t : ℝ) (g : X → F) (x : X) :
    koopmanLinearMap 𝕜 Φ t g x = g (Φ t x) := rfl

/-- For a semiflow $\Phi$, `koopmanLinearMap 𝕜 Φ 0` is the identity linear map. -/
lemma IsSemiflow.koopmanLinearMap_zero {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) :
    koopmanLinearMap 𝕜 (F := F) Φ 0 = LinearMap.id := by ext g x; exact congrArg g (hΦ.map_zero x)

/-- For a semiflow $\Phi$, $K_\Phi^{s + t} = K_\Phi^t \circ K_\Phi^s$ as `𝕜`-linear maps. -/
theorem IsSemiflow.koopmanLinearMap_add {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : koopmanLinearMap 𝕜 (F := F) Φ (s + t) =
      (koopmanLinearMap 𝕜 Φ t).comp (koopmanLinearMap 𝕜 Φ s) := by
  ext g x; exact congrArg g (hΦ.map_add hs ht x)
end BundledLinear

section BundledAlg
variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Discrete-time Koopman operator bundled as an `R`-algebra endomorphism on $X \to A$. -/
def discreteKoopmanAlgHom (T : X → X) : (X → A) →ₐ[R] (X → A) where
  toFun := discreteKoopmanOp T
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

lemma discreteKoopmanAlgHom_def (T : X → X) (g : X → A) :
    discreteKoopmanAlgHom R A T g = discreteKoopmanOp T g := rfl

@[simp, grind =] lemma discreteKoopmanAlgHom_apply (T : X → X) (g : X → A) (x : X) :
    discreteKoopmanAlgHom R A T g x = g (T x) := rfl

/-- Continuous-time Koopman operator bundled as an `R`-algebra endomorphism on $X \to A$. -/
def koopmanAlgHom (Φ : ℝ → X → X) (t : ℝ) : (X → A) →ₐ[R] (X → A) where
  toFun := koopmanOp Φ t
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

lemma koopmanAlgHom_def (Φ : ℝ → X → X) (t : ℝ) (g : X → A) :
    koopmanAlgHom R A Φ t g = koopmanOp Φ t g := rfl

@[simp, grind =] lemma koopmanAlgHom_apply (Φ : ℝ → X → X) (t : ℝ) (g : X → A) (x : X) :
    koopmanAlgHom R A Φ t g x = g (Φ t x) := rfl
end BundledAlg
end KoopmanOperators

/-! ### 3. Infinitesimal Koopman generator, eigenfunctions, and exponential evolution -/

section KoopmanGenerator
open Set NormedSpace

/-- An observable $g : X \to F$ has continuous forward Koopman orbits along $\Phi$ if
$t \mapsto g(\Phi_t(x))$ is continuous on $[0, \infty)$ for every $x \in X$. -/
def HasContinuousKoopmanOrbit {X F : Type*} [TopologicalSpace F] (Φ : ℝ → X → X) (g : X → F) :
    Prop := ∀ x : X, ContinuousOn (fun t : ℝ ↦ g (Φ t x)) (Ici (0 : ℝ))

lemma hasContinuousKoopmanOrbit_def {X F : Type*} [TopologicalSpace F] (Φ : ℝ → X → X)
    (g : X → F) : HasContinuousKoopmanOrbit Φ g =
      ∀ x : X, ContinuousOn (fun t : ℝ ↦ g (Φ t x)) (Ici (0 : ℝ)) := rfl

@[simp, grind =] lemma hasContinuousKoopmanOrbit_iff {X F : Type*} [TopologicalSpace F]
    {Φ : ℝ → X → X} {g : X → F} : HasContinuousKoopmanOrbit Φ g ↔
      ∀ x : X, ContinuousOn (fun t : ℝ ↦ g (Φ t x)) (Ici (0 : ℝ)) := Iff.rfl

/-- An observable $g : X \to F$ has infinitesimal Koopman generator image $L : X \to F$ under
$\Phi$ if for every $x \in X$, the right derivative of $t \mapsto g(\Phi_t(x))$ at $t = 0$ exists
and equals $L(x)$. -/
def HasKoopmanGenerator {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : ℝ → X → X) (g L : X → F) : Prop :=
  ∀ x : X, HasDerivWithinAt (fun t : ℝ ↦ g (Φ t x)) (L x) (Ici (0 : ℝ)) 0

lemma hasKoopmanGenerator_def {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : ℝ → X → X) (g L : X → F) : HasKoopmanGenerator Φ g L =
      ∀ x : X, HasDerivWithinAt (fun t : ℝ ↦ g (Φ t x)) (L x) (Ici (0 : ℝ)) 0 := rfl

@[simp, grind =] lemma hasKoopmanGenerator_iff {X F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : ℝ → X → X} {g L : X → F} : HasKoopmanGenerator Φ g L ↔
      ∀ x : X, HasDerivWithinAt (fun t : ℝ ↦ g (Φ t x)) (L x) (Ici (0 : ℝ)) 0 := Iff.rfl

section GeneratorAlgebra
variable {X F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℝ → X → X} {f g L L₁ L₂ : X → F}

/-- Constant observables have zero infinitesimal Koopman generator. -/
theorem hasKoopmanGenerator_const (Φ : ℝ → X → X) (c : F) : HasKoopmanGenerator Φ (fun _ ↦ c) 0 :=
  fun _ ↦ hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) c

/-- Additivity of the infinitesimal Koopman generator. -/
theorem HasKoopmanGenerator.add (hf : HasKoopmanGenerator Φ f L₁)
    (hg : HasKoopmanGenerator Φ g L₂) :
    HasKoopmanGenerator Φ (f + g) (L₁ + L₂) := fun x ↦ (hf x).add (hg x)

/-- Negation rule for the infinitesimal Koopman generator. -/
theorem HasKoopmanGenerator.neg (hg : HasKoopmanGenerator Φ g L) :
    HasKoopmanGenerator Φ (-g) (-L) := fun x ↦ (hg x).neg

/-- Subtraction rule for the infinitesimal Koopman generator. -/
theorem HasKoopmanGenerator.sub (hf : HasKoopmanGenerator Φ f L₁)
    (hg : HasKoopmanGenerator Φ g L₂) :
    HasKoopmanGenerator Φ (f - g) (L₁ - L₂) := fun x ↦ (hf x).sub (hg x)

/-- Scalar homogeneity of the infinitesimal Koopman generator. -/
theorem HasKoopmanGenerator.smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (hg : HasKoopmanGenerator Φ g L) :
    HasKoopmanGenerator Φ (c • g) (c • L) := fun x ↦ (hg x).const_smul c

/-- Composing an observable with a continuous linear map commutes with the generator. -/
theorem HasKoopmanGenerator.comp_clm (B : F →L[ℝ] G) (hg : HasKoopmanGenerator Φ g L) :
    HasKoopmanGenerator Φ (fun x ↦ B (g x)) (fun x ↦ B (L x)) :=
  fun x ↦ B.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hg x)

/-- Uniqueness of the infinitesimal Koopman generator image on $[0, \infty)$. -/
theorem HasKoopmanGenerator.unique (h₁ : HasKoopmanGenerator Φ g L₁)
    (h₂ : HasKoopmanGenerator Φ g L₂) : L₁ = L₂ := by
  ext x; exact ((h₁ x).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    ((h₂ x).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))

/-- Leibniz product rule for the infinitesimal Koopman generator on normed $\mathbb{R}$-algebras
along a semiflow $\Phi$. -/
theorem HasKoopmanGenerator.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (hΦ : IsSemiflow Φ)
    {f g L₁ L₂ : X → A} (hf : HasKoopmanGenerator Φ f L₁) (hg : HasKoopmanGenerator Φ g L₂) :
    HasKoopmanGenerator Φ (f * g) (L₁ * g + f * L₂) := by
  intro x; have h := (hf x).mul (hg x); rw [hΦ.map_zero] at h; exact h

/-- Right-derivative shift along forward orbits of a semiflow: if $g$ has generator $L$, then at
every $t \ge 0$, $s \mapsto g(\Phi_s(x))$ has right derivative $L(\Phi_t(x))$ at $t$. -/
theorem IsSemiflow.hasDerivWithinAt_of_hasKoopmanGenerator (hΦ : IsSemiflow Φ)
    (hg : HasKoopmanGenerator Φ g L) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ g (Φ s x)) (L (Φ t x)) (Ici t) t := by
  have hshift : HasDerivWithinAt (fun s : ℝ ↦ s - t) 1 (Ici t) t :=
    (hasDerivWithinAt_id t (Ici t)).sub_const t
  have hmaps : MapsTo (fun s : ℝ ↦ s - t) (Ici t) (Ici (0 : ℝ)) := fun _ hs ↦ sub_nonneg.mpr hs
  have hg' : HasDerivWithinAt (fun u : ℝ ↦ g (Φ u (Φ t x))) (L (Φ t x)) (Ici (0 : ℝ))
      ((fun s : ℝ ↦ s - t) t) := by simpa only [sub_self] using hg (Φ t x)
  have hcomp := HasDerivWithinAt.scomp (h := fun s : ℝ ↦ s - t) t hg' hshift hmaps
  rw [one_smul] at hcomp
  refine hcomp.congr (fun s hs ↦ ?_) ?_
  · change g (Φ s x) = g (Φ (s - t) (Φ t x))
    rw [← hΦ.map_add (sub_nonneg.mpr hs) ht, sub_add_cancel]
  · change g (Φ t x) = g (Φ (t - t) (Φ t x)); rw [sub_self, hΦ.map_zero]
end GeneratorAlgebra

section BanachExponential
variable {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Φ : ℝ → X → X} {g : X → F} {A : F →L[ℝ] F}

/-- **Banach-space exponential Koopman evolution.** If $\Phi$ is a semiflow, $g : X \to F$ has
continuous forward orbits, and $g$ has linear generator $A \circ g$ for $A : F \to_L F$, then
$g(\Phi_t(x)) = \exp(t A)(g(x))$ for all $t \ge 0$ and $x \in X$. -/
theorem IsSemiflow.eq_exp_smul_of_hasKoopmanGenerator (hΦ : IsSemiflow Φ)
    (hcont : HasContinuousKoopmanOrbit Φ g) (hgen : HasKoopmanGenerator Φ g (fun x ↦ A (g x)))
    {t : ℝ} (ht : 0 ≤ t) (x : X) : g (Φ t x) = exp (t • A) (g x) := by
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := A)
    (z := fun s ↦ g (Φ s x)) (hcont x)
    (fun s hs ↦ hΦ.hasDerivWithinAt_of_hasKoopmanGenerator hgen x hs) ht
  simpa only [hΦ.map_zero] using heq

/-- Converse: exponential operator evolution implies continuous forward Koopman orbits. -/
theorem hasContinuousKoopmanOrbit_of_eq_exp_smul
    (h : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, g (Φ t x) = exp (t • A) (g x)) :
    HasContinuousKoopmanOrbit Φ g := fun x ↦
  (((differentiable_exp_smul_const ℝ A).continuous.clm_apply
    continuous_const).continuousOn).congr fun _ ht ↦ h ht x

/-- Converse: exponential operator evolution implies infinitesimal Koopman generator $A \circ g$. -/
theorem hasKoopmanGenerator_of_eq_exp_smul
    (h : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, g (Φ t x) = exp (t • A) (g x)) :
    HasKoopmanGenerator Φ g (fun x ↦ A (g x)) := by
  intro x
  have h1 : HasDerivAt (fun u : ℝ ↦ exp (u • A)) A 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hD : HasDerivWithinAt (fun u : ℝ ↦ exp (u • A) (g x)) (A (g x)) (Ici (0 : ℝ)) 0 := by
    have hclm := (h1.clm_apply (hasDerivAt_const (0 : ℝ) (g x))).hasDerivWithinAt
      (s := Ici (0 : ℝ))
    rwa [ContinuousLinearMap.map_zero, add_zero] at hclm
  exact hD.congr (fun _ ht ↦ h ht x) (h le_rfl x)

/-- Exact equivalence between exponential operator evolution and continuous orbits with bounded
linear infinitesimal Koopman generator along a semiflow. -/
theorem IsSemiflow.forall_eq_exp_smul_iff (hΦ : IsSemiflow Φ) :
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, g (Φ t x) = exp (t • A) (g x)) ↔
      HasContinuousKoopmanOrbit Φ g ∧ HasKoopmanGenerator Φ g (fun x ↦ A (g x)) :=
  ⟨fun h ↦ ⟨hasContinuousKoopmanOrbit_of_eq_exp_smul h, hasKoopmanGenerator_of_eq_exp_smul h⟩,
    fun ⟨hcont, hgen⟩ _ ht x ↦ hΦ.eq_exp_smul_of_hasKoopmanGenerator hcont hgen ht x⟩

/-- Discrete-time iteration bridge in a Banach space:
$g(\Phi_{m \Delta t}(x)) = (\exp(\Delta t A))^m g(x)$ for $m \in \mathbb{N}$ and
$\Delta t \ge 0$. -/
theorem IsSemiflow.eq_exp_smul_pow_of_hasKoopmanGenerator (hΦ : IsSemiflow Φ)
    (hcont : HasContinuousKoopmanOrbit Φ g) (hgen : HasKoopmanGenerator Φ g (fun x ↦ A (g x)))
    (m : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (x : X) :
    g (Φ ((m : ℝ) * Δt) x) = ((exp (Δt • A)) ^ m) (g x) := by
  rw [hΦ.eq_exp_smul_of_hasKoopmanGenerator hcont hgen (mul_nonneg (Nat.cast_nonneg m) hΔt) x]
  suffices hpow : exp (((m : ℝ) * Δt) • A) = (exp (Δt • A)) ^ m by rw [hpow]
  induction m with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ContinuousLinearMap.exp_add_smul, ih, pow_succ,
      ContinuousLinearMap.mul_def]
end BanachExponential

section Eigenfunctions
variable {X : Type*} {Φ : ℝ → X → X}

/-- A scalar-valued observable $g : X \to \mathbb{K}$ ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$)
is a Koopman generator eigenfunction of $\Phi$ with eigenvalue $c \in \mathbb{K}$ if its
infinitesimal generator image is $c \cdot g$. -/
def IsKoopmanGenEigenfunction {𝕜 : Type*} [RCLike 𝕜] (Φ : ℝ → X → X) (g : X → 𝕜) (c : 𝕜) : Prop :=
  HasKoopmanGenerator Φ g (c • g)

lemma isKoopmanGenEigenfunction_def {𝕜 : Type*} [RCLike 𝕜] (Φ : ℝ → X → X) (g : X → 𝕜) (c : 𝕜) :
    IsKoopmanGenEigenfunction Φ g c = HasKoopmanGenerator Φ g (c • g) := rfl

lemma isKoopmanGenEigenfunction_iff {𝕜 : Type*} [RCLike 𝕜] {g : X → 𝕜} {c : 𝕜} :
    IsKoopmanGenEigenfunction Φ g c ↔ HasKoopmanGenerator Φ g (c • g) := Iff.rfl

@[simp, grind =] lemma isKoopmanGenEigenfunction_iff_forall {𝕜 : Type*} [RCLike 𝕜] {g : X → 𝕜}
    {c : 𝕜} : IsKoopmanGenEigenfunction Φ g c ↔
      ∀ x : X, HasDerivWithinAt (fun t : ℝ ↦ g (Φ t x)) (c * g x) (Ici (0 : ℝ)) 0 := Iff.rfl

/-- The pointwise product of Koopman generator eigenfunctions with eigenvalues $c_1, c_2$ is a
generator eigenfunction with eigenvalue $c_1 + c_2$. -/
theorem IsSemiflow.isKoopmanGenEigenfunction_mul {𝕜 : Type*} [RCLike 𝕜] (hΦ : IsSemiflow Φ)
    {f g : X → 𝕜} {c₁ c₂ : 𝕜} (hf : IsKoopmanGenEigenfunction Φ f c₁)
    (hg : IsKoopmanGenEigenfunction Φ g c₂) : IsKoopmanGenEigenfunction Φ (f * g) (c₁ + c₂) := by
  have hmul := HasKoopmanGenerator.mul hΦ hf hg
  have heq : c₁ • f * g + f * c₂ • g = (c₁ + c₂) • (f * g) := by
    ext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [heq] at hmul

private def mulLeftRealCLM {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) : 𝕜 →L[ℝ] 𝕜 where
  toLinearMap :=
    { toFun := fun z ↦ c * z
      map_add' := mul_add c
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, Algebra.commutes]; ring }
  cont := continuous_const.mul continuous_id

private lemma exp_smul_mulLeftRealCLM {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (t : ℝ) (z : 𝕜) :
    exp (t • mulLeftRealCLM c) z = exp (t • c) * z := by
  let φ : 𝕜 →ₐ[ℝ] (𝕜 →L[ℝ] 𝕜) :=
    { toFun := mulLeftRealCLM
      map_one' := by ext y; exact one_mul y
      map_mul' := fun a b ↦ by ext y; exact mul_assoc a b y
      map_zero' := by ext y; exact zero_mul y
      map_add' := fun a b ↦ by ext y; exact add_mul a b y
      commutes' := fun r ↦ by
        ext y; change (algebraMap ℝ 𝕜 r) * y = (algebraMap ℝ (𝕜 →L[ℝ] 𝕜) r) y
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] }
  have hφ_cont : Continuous φ :=
    IsBoundedLinearMap.continuous (f := fun a : 𝕜 ↦ mulLeftRealCLM a)
      { map_add := fun a b ↦ map_add φ a b, map_smul := fun r a ↦ map_smul φ r a
        bound := ⟨1, zero_lt_one, fun a ↦ by
          rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun y ↦ by
            change ‖a * y‖ ≤ ‖a‖ * ‖y‖; rw [norm_mul]⟩ }
  have hexp : φ (exp (t • c)) = exp (φ (t • c)) := map_exp φ hφ_cont (t • c)
  rw [map_smul φ t c] at hexp; exact DFunLike.congr_fun hexp.symm z

/-- **Exponential modal evolution over `[RCLike 𝕜]`.** Every Koopman generator eigenfunction $g$ of
a semiflow $\Phi$ with eigenvalue $c \in \mathbb{K}$ and continuous forward orbits satisfies
$g(\Phi_t(x)) = \exp(t \cdot c) g(x)$ for all $t \ge 0$. -/
theorem IsSemiflow.apply_eq_exp_smul_of_isKoopmanGenEigenfunction {𝕜 : Type*} [RCLike 𝕜]
    (hΦ : IsSemiflow Φ) {g : X → 𝕜} {c : 𝕜} (hcont : HasContinuousKoopmanOrbit Φ g)
    (hgen : IsKoopmanGenEigenfunction Φ g c) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    g (Φ t x) = exp (t • c) * g x := by
  have hA : HasKoopmanGenerator Φ g (fun y ↦ mulLeftRealCLM c (g y)) := hgen
  rw [hΦ.eq_exp_smul_of_hasKoopmanGenerator hcont hA ht x, exp_smul_mulLeftRealCLM]

/-- Real-valued exponential modal evolution: $g(\Phi_t(x)) = e^{c t} g(x)$ for $t \ge 0$. -/
theorem IsSemiflow.apply_eq_realExp_of_isKoopmanGenEigenfunction (hΦ : IsSemiflow Φ)
    {g : X → ℝ} {c : ℝ} (hcont : HasContinuousKoopmanOrbit Φ g)
    (hgen : IsKoopmanGenEigenfunction Φ g c) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    g (Φ t x) = Real.exp (c * t) * g x := by
  rw [hΦ.apply_eq_exp_smul_of_isKoopmanGenEigenfunction hcont hgen ht x,
    Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm t c]

/-- Complex-valued exponential modal evolution: $g(\Phi_t(x)) = e^{c t} g(x)$ for $t \ge 0$. -/
theorem IsSemiflow.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hΦ : IsSemiflow Φ)
    {g : X → ℂ} {c : ℂ} (hcont : HasContinuousKoopmanOrbit Φ g)
    (hgen : IsKoopmanGenEigenfunction Φ g c) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    g (Φ t x) = Complex.exp (c * (t : ℂ)) * g x := by
  rw [hΦ.apply_eq_exp_smul_of_isKoopmanGenEigenfunction hcont hgen ht x,
    Complex.exp_eq_exp_ℂ, Complex.real_smul, mul_comm (t : ℂ) c]

/-- Finite modal superposition: any finite linear combination of Koopman generator eigenfunctions
with continuous forward orbits evolves by multiplying each mode by $\exp(t \cdot c_i)$. -/
theorem IsSemiflow.modal_superposition_eq_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (hΦ : IsSemiflow Φ) (w : ι → 𝕜) (g : ι → X → 𝕜) (c : ι → 𝕜)
    (hcont : ∀ i, HasContinuousKoopmanOrbit Φ (g i))
    (hgen : ∀ i, IsKoopmanGenEigenfunction Φ (g i) (c i)) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    (∑ i : ι, w i * g i (Φ t x)) = ∑ i : ι, w i * (exp (t • c i) * g i x) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [hΦ.apply_eq_exp_smul_of_isKoopmanGenEigenfunction (hcont i) (hgen i) ht x]

/-- **Bridge to ergodic-theoretic Koopman eigenfunctions.** A complex-valued continuous-time
generator eigenfunction $g$ of a semiflow $\Phi$ with continuous forward orbits, almost-everywhere
strong measurability, and $g \ne 0$ almost everywhere is a measurable Koopman eigenfunction of
$\Phi_t$ with eigenvalue $\exp(c t) \in \mathbb{C}$. -/
theorem IsSemiflow.isKoopmanEigenfunction_of_isKoopmanGenEigenfunction
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} (hΦ : IsSemiflow Φ) {g : X → ℂ} {c : ℂ}
    (hcont : HasContinuousKoopmanOrbit Φ g) (hgen : IsKoopmanGenEigenfunction Φ g c)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ) (hg_ne : ¬ (g =ᵐ[μ] 0))
    {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.IsKoopmanEigenfunction (Φ t) μ (Complex.exp (c * (t : ℂ))) g :=
  MeasureTheory.isKoopmanEigenfunction_iff.mpr ⟨hg_meas, hg_ne, Filter.Eventually.of_forall
    fun x ↦ hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction hcont hgen ht x⟩

/-- Corollary: for a nontrivial measurable continuous-time Koopman generator eigenfunction with
eigenvalue $c \in \mathbb{C}$, $\exp(c t)$ lies in `MeasureTheory.koopmanPointSpectrum (Φ t) μ`. -/
theorem IsSemiflow.complexExp_mem_koopmanPointSpectrum
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} (hΦ : IsSemiflow Φ) {g : X → ℂ} {c : ℂ}
    (hcont : HasContinuousKoopmanOrbit Φ g) (hgen : IsKoopmanGenEigenfunction Φ g c)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ) (hg_ne : ¬ (g =ᵐ[μ] 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp (c * (t : ℂ)) ∈ MeasureTheory.koopmanPointSpectrum (Φ t) μ :=
  (hΦ.isKoopmanEigenfunction_of_isKoopmanGenEigenfunction hcont hgen hg_meas hg_ne
    ht).mem_koopmanPointSpectrum
end Eigenfunctions

section MatrixExponential
variable {X n : Type*} [Fintype n] [DecidableEq n] {Φ : ℝ → X → X} {g : X → (n → ℝ)}
  {A : Matrix n n ℝ}

/-- Identification of the operator exponential of `(Matrix.mulVecLin A).toContinuousLinearMap`
with the matrix exponential `(NormedSpace.exp (t • A)).mulVec`. -/
theorem exp_smul_mulVecLin_eq_exp_mulVec (A : Matrix n n ℝ) (t : ℝ) (v : n → ℝ) :
    (exp (t • (Matrix.mulVecLin A).toContinuousLinearMap)) v = (exp (t • A)).mulVec v := by
  let φ : Matrix n n ℝ →ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_one' := by ext w i; simp
      map_mul' := fun M N ↦ by ext w i; simp [Matrix.mulVec_mulVec]
      map_zero' := by ext w i; simp
      map_add' := fun M N ↦ by ext w i; simp
      commutes' := fun r ↦ by ext w i; simp [Algebra.algebraMap_eq_smul_one] }
  let ψ : ((n → ℝ) →L[ℝ] (n → ℝ)) →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun L ↦ LinearMap.toMatrix' L.toLinearMap
      map_add' := fun L₁ L₂ ↦ map_add LinearMap.toMatrix' L₁.toLinearMap L₂.toLinearMap
      map_smul' := fun r L ↦ map_smul LinearMap.toMatrix' r L.toLinearMap }
  have hψφ : ∀ M : Matrix n n ℝ, ψ (φ M) = M := Matrix.toLin'.symm_apply_apply
  have hφψ : ∀ L : (n → ℝ) →L[ℝ] (n → ℝ), φ (ψ L) = L := fun L ↦ by
    ext w i; change ((LinearMap.toMatrix' L.toLinearMap).mulVec w) i = L w i
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; rfl
  have hsumL : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (φ (t • A)) ^ k)
      (exp (φ (t • A))) := exp_series_hasSum_exp' (𝕂 := ℝ) (φ (t • A))
  have hsumM : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • A) ^ k)
      (ψ (exp (φ (t • A)))) := by
    refine (hsumL.map ψ.toAddMonoidHom ψ.continuous_of_finiteDimensional).congr_fun fun k ↦ ?_
    symm; change ψ (((k.factorial : ℝ)⁻¹) • (φ (t • A)) ^ k) = ((k.factorial : ℝ)⁻¹) • (t • A) ^ k
    rw [map_smul, ← map_pow φ, hψφ]
  have hexp_eq : φ (exp (t • A)) = exp (t • (Matrix.mulVecLin A).toContinuousLinearMap) := by
    rw [congrFun (exp_eq_tsum ℝ) (t • A), hsumM.tsum_eq, hφψ, map_smul φ t A]; rfl
  exact DFunLike.congr_fun hexp_eq.symm v

/-- **Finite-dimensional invariant subspace exponential evolution.** If $\Phi$ is a semiflow,
$g : X \to (n \to \mathbb{R})$ has continuous forward orbits, and $g$ has matrix generator
$x \mapsto A g(x)$, then $g(\Phi_t(x)) = \exp(t A) g(x)$ for all $t \ge 0$ and $x \in X$. -/
theorem IsSemiflow.eq_exp_matrix_mulVec_of_hasKoopmanGenerator (hΦ : IsSemiflow Φ)
    (hcont : HasContinuousKoopmanOrbit Φ g)
    (hgen : HasKoopmanGenerator Φ g (fun x ↦ A.mulVec (g x))) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    g (Φ t x) = (exp (t • A)).mulVec (g x) := by
  have hA : HasKoopmanGenerator Φ g (fun y ↦ (Matrix.mulVecLin A).toContinuousLinearMap (g y)) :=
    hgen
  rw [hΦ.eq_exp_smul_of_hasKoopmanGenerator hcont hA ht x, exp_smul_mulVecLin_eq_exp_mulVec]

/-- Converse: matrix exponential evolution implies infinitesimal generator $x \mapsto A g(x)$. -/
theorem hasKoopmanGenerator_of_eq_exp_matrix_mulVec
    (h : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, g (Φ t x) = (exp (t • A)).mulVec (g x)) :
    HasKoopmanGenerator Φ g (fun x ↦ A.mulVec (g x)) :=
  hasKoopmanGenerator_of_eq_exp_smul (A := (Matrix.mulVecLin A).toContinuousLinearMap)
    fun _ ht x ↦ by rw [h ht x, exp_smul_mulVecLin_eq_exp_mulVec]

/-- Exact equivalence between matrix exponential evolution and continuous orbits with matrix
infinitesimal Koopman generator along a semiflow. -/
theorem IsSemiflow.forall_eq_exp_matrix_mulVec_iff (hΦ : IsSemiflow Φ) :
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, g (Φ t x) = (exp (t • A)).mulVec (g x)) ↔
      HasContinuousKoopmanOrbit Φ g ∧ HasKoopmanGenerator Φ g (fun x ↦ A.mulVec (g x)) :=
  ⟨fun h ↦ ⟨hasContinuousKoopmanOrbit_of_eq_exp_smul
      (A := (Matrix.mulVecLin A).toContinuousLinearMap) fun _ ht x ↦ by
        rw [h ht x, exp_smul_mulVecLin_eq_exp_mulVec],
      hasKoopmanGenerator_of_eq_exp_matrix_mulVec h⟩,
    fun ⟨hcont, hgen⟩ _ ht x ↦ hΦ.eq_exp_matrix_mulVec_of_hasKoopmanGenerator hcont hgen ht x⟩

/-- Discrete-time iteration bridge for matrix-generated Koopman invariant subspaces:
$g(\Phi_{m \Delta t}(x)) = (\exp(\Delta t A))^m g(x)$ for $m \in \mathbb{N}$ and
$\Delta t \ge 0$. -/
theorem IsSemiflow.eq_exp_matrix_pow_mulVec_of_hasKoopmanGenerator (hΦ : IsSemiflow Φ)
    (hcont : HasContinuousKoopmanOrbit Φ g)
    (hgen : HasKoopmanGenerator Φ g (fun x ↦ A.mulVec (g x)))
    (m : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (x : X) :
    g (Φ ((m : ℝ) * Δt) x) = ((exp (Δt • A)) ^ m).mulVec (g x) := by
  rw [hΦ.eq_exp_matrix_mulVec_of_hasKoopmanGenerator hcont hgen
      (mul_nonneg (Nat.cast_nonneg m) hΔt) x,
    mul_smul, Nat.cast_smul_eq_nsmul ℝ m (Δt • A), Matrix.exp_nsmul]
end MatrixExponential
end KoopmanGenerator

/-! ### 4. Bounded $L^2(\mu)$ Koopman pullback and residual stability -/

section PullbackBounds
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A measurable map $T : X \to X$ has a bounded $L^2(\mu)$ Koopman pullback with constant $C \ge 0$
if $\|f \circ T\|_{L^2(\mu)} \le C \|f\|_{L^2(\mu)}$ in $[0, \infty]$ for every observable
$f : X \to \mathbb{R}$. Formulated via `eLpNorm` to avoid Bochner integral junk values. -/
def HasBoundedKoopmanPullback (μ : Measure X) (T : X → X) (C : ℝ) : Prop :=
  0 ≤ C ∧ Measurable T ∧ ∀ f : X → ℝ, eLpNorm (f ∘ T) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ

lemma hasBoundedKoopmanPullback_def (μ : Measure X) (T : X → X) (C : ℝ) :
    HasBoundedKoopmanPullback μ T C = (0 ≤ C ∧ Measurable T ∧
      ∀ f : X → ℝ, eLpNorm (f ∘ T) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ) := rfl

variable {μ : Measure X} {T : X → X} {C : ℝ}
@[simp, grind =] lemma hasBoundedKoopmanPullback_iff : HasBoundedKoopmanPullback μ T C ↔
    0 ≤ C ∧ Measurable T ∧ ∀ f : X → ℝ, eLpNorm (f ∘ T) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ :=
  Iff.rfl

lemma HasBoundedKoopmanPullback.nonneg (h : HasBoundedKoopmanPullback μ T C) : 0 ≤ C := h.1

lemma HasBoundedKoopmanPullback.measurable (h : HasBoundedKoopmanPullback μ T C) : Measurable T :=
  h.2.1

/-- Monotonicity of `HasBoundedKoopmanPullback` in the constant $C$. -/
lemma HasBoundedKoopmanPullback.mono {C' : ℝ} (h : HasBoundedKoopmanPullback μ T C)
    (hCC' : C ≤ C') : HasBoundedKoopmanPullback μ T C' :=
  ⟨h.nonneg.trans hCC', h.measurable, fun f ↦ (h.2.2 f).trans (by gcongr)⟩

private lemma ofReal_sq_rpow_half (hC : 0 ≤ C) :
    (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal C := by
  have htwo : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [htwo, sq, ENNReal.ofReal_mul hC, ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma eLpNorm_comp_le_of_map_le {E : Type*} [NormedAddCommGroup E] (hC : 0 ≤ C)
    (hT : Measurable T) (hmap : μ.map T ≤ ENNReal.ofReal (C ^ 2) • μ) (f : X → E) :
    eLpNorm (f ∘ T) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have htop : (μ.map T) univ ≤ (ENNReal.ofReal ((0 : ℝ) ^ 2) • μ) univ := hmap univ
      rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ] at htop; simpa using htop
    subst hμ0; simp
  · by_cases hf : AEStronglyMeasurable f μ
    · have hf_map : AEStronglyMeasurable f (μ.map T) :=
        (hf.smul_measure (ENNReal.ofReal (C ^ 2))).mono_measure hmap
      rw [← eLpNorm_map_measure hf_map hT.aemeasurable]
      calc eLpNorm f 2 (μ.map T)
          ≤ (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm f 2 μ :=
            eLpNorm_le_of_measure_le_smul hmap
        _ = ENNReal.ofReal C * eLpNorm f 2 μ := by rw [smul_eq_mul, ofReal_sq_rpow_half hC_pos.le]
    · rw [eLpNorm_of_not_aestronglyMeasurable hf,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
      exact le_top

/-- **Sufficient pushforward domination criterion.** If $C \ge 0$, $T$ is measurable, and
$\mu \circ T^{-1} \le C^2 \mu$, then $T$ has bounded $L^2(\mu)$ Koopman pullback with constant
$C$. -/
theorem hasBoundedKoopmanPullback_of_map_le (hC : 0 ≤ C) (hT : Measurable T)
    (hmap : μ.map T ≤ ENNReal.ofReal (C ^ 2) • μ) : HasBoundedKoopmanPullback μ T C :=
  ⟨hC, hT, eLpNorm_comp_le_of_map_le hC hT hmap⟩

/-- **Necessary pushforward domination condition.** If $T$ has bounded $L^2(\mu)$ Koopman pullback
with constant $C$, then $\mu \circ T^{-1} \le C^2 \mu$. -/
theorem HasBoundedKoopmanPullback.map_le (h : HasBoundedKoopmanPullback μ T C) :
    μ.map T ≤ ENNReal.ofReal (C ^ 2) • μ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply h.measurable hs, smul_apply, smul_eq_mul]
  let f : X → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hcomp : f ∘ T = (T ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : T x ∈ s <;> simp [f, hx]
  have hle := h.2.2 f
  rw [hcomp, eLpNorm_indicator_const (h.measurable hs).nullMeasurableSet (by norm_num)
      ENNReal.ofNat_ne_top,
    eLpNorm_indicator_const hs.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top] at hle
  rw [show ‖(1 : ℝ)‖ₑ = 1 by simp, one_mul, one_mul,
    show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hle
  have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have hsq : ENNReal.ofReal C ^ (2 : ℝ) = ENNReal.ofReal (C ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq, sq,
      ENNReal.ofReal_mul h.nonneg]
  rwa [hsq] at hpow

/-- **Exact characterization of bounded $L^2(\mu)$ Koopman pullback.** A map $T$ has bounded
$L^2(\mu)$ Koopman pullback with constant $C$ if and only if $C \ge 0$, $T$ is measurable, and
$\mu \circ T^{-1} \le C^2 \mu$. -/
theorem hasBoundedKoopmanPullback_iff_map_le :
    HasBoundedKoopmanPullback μ T C ↔
      0 ≤ C ∧ Measurable T ∧ μ.map T ≤ ENNReal.ofReal (C ^ 2) • μ :=
  ⟨fun h ↦ ⟨h.nonneg, h.measurable, h.map_le⟩,
    fun ⟨hC, hT, hmap⟩ ↦ hasBoundedKoopmanPullback_of_map_le hC hT hmap⟩

/-- Every measure-preserving map $T$ has bounded $L^2(\mu)$ Koopman pullback with constant $1$. -/
theorem _root_.MeasureTheory.MeasurePreserving.hasBoundedKoopmanPullback
    (hT : MeasurePreserving T μ μ) : HasBoundedKoopmanPullback μ T 1 :=
  hasBoundedKoopmanPullback_of_map_le zero_le_one hT.measurable (by rw [hT.map_eq]; simp)

/-- Every map with bounded $L^2(\mu)$ Koopman pullback is quasi-measure-preserving. -/
theorem HasBoundedKoopmanPullback.quasiMeasurePreserving (h : HasBoundedKoopmanPullback μ T C) :
    QuasiMeasurePreserving T μ μ :=
  ⟨h.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
    le_antisymm ((h.map_le s).trans (by simp [hμs])) zero_le⟩

/-- General normed-space $L^2(\mu)$ pullback inequality: boundedness on scalar observables upgrades
automatically to arbitrary normed codomains $E$, without measurability hypotheses. -/
theorem HasBoundedKoopmanPullback.eLpNorm_comp_le {E : Type*} [NormedAddCommGroup E]
    (h : HasBoundedKoopmanPullback μ T C) (f : X → E) :
    eLpNorm (f ∘ T) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ :=
  eLpNorm_comp_le_of_map_le h.nonneg h.measurable h.map_le f

/-- Pullback under a bounded Koopman operator preserves membership in $\mathcal{L}^2(\mu; E)$. -/
theorem HasBoundedKoopmanPullback.memLp_comp {E : Type*} [NormedAddCommGroup E]
    (h : HasBoundedKoopmanPullback μ T C) {f : X → E} (hf : MemLp f 2 μ) : MemLp (f ∘ T) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
    (h.eLpNorm_comp_le f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Bochner integral form of the $L^2(\mu)$ Koopman pullback inequality for $f \in \mathcal{L}^2$,
guarded by `MemLp f 2 μ` against Bochner totalized-zero defaults. -/
theorem HasBoundedKoopmanPullback.integral_norm_sq_comp_le {E : Type*} [NormedAddCommGroup E]
    (h : HasBoundedKoopmanPullback μ T C) {f : X → E} (hf : MemLp f 2 μ) :
    ∫ x, ‖f (T x)‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hcomp : MemLp (f ∘ T) 2 μ := h.memLp_comp hf
  have hle_real : (eLpNorm (f ∘ T) 2 μ).toReal ≤ C * (eLpNorm f 2 μ).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
      (h.eLpNorm_comp_le f)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h.nonneg] at h1
  have hsq_le := pow_le_pow_left₀ ENNReal.toReal_nonneg hle_real 2
  have heq : ∀ {g : X → E}, MemLp g 2 μ → ((eLpNorm g 2 μ).toReal) ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    intro g hg
    have hl := lpNorm_eq_integral_norm_rpow_toReal (μ := μ) (f := g) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable
    rw [← toReal_eLpNorm, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hl
    have hint_nonneg : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) 2
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hint_nonneg]; norm_num
  rw [heq hcomp, mul_pow, heq hf] at hsq_le; exact hsq_le

/-- Composition closure of bounded $L^2(\mu)$ Koopman pullback. -/
theorem HasBoundedKoopmanPullback.comp {T₁ T₂ : X → X} {C₁ C₂ : ℝ}
    (h₁ : HasBoundedKoopmanPullback μ T₁ C₁) (h₂ : HasBoundedKoopmanPullback μ T₂ C₂) :
    HasBoundedKoopmanPullback μ (T₁ ∘ T₂) (C₁ * C₂) := by
  refine hasBoundedKoopmanPullback_of_map_le (mul_nonneg h₁.nonneg h₂.nonneg)
    (h₁.measurable.comp h₂.measurable) (Measure.le_iff.mpr fun s hs ↦ ?_)
  rw [Measure.map_apply (h₁.measurable.comp h₂.measurable) hs, smul_apply, smul_eq_mul]
  have hstep₂ := h₂.map_le (T₁ ⁻¹' s)
  rw [Measure.map_apply h₂.measurable (h₁.measurable hs), smul_apply, smul_eq_mul] at hstep₂
  have hstep₁ := h₁.map_le s
  rw [Measure.map_apply h₁.measurable hs, smul_apply, smul_eq_mul] at hstep₁
  calc μ ((T₁ ∘ T₂) ⁻¹' s) = μ (T₂ ⁻¹' (T₁ ⁻¹' s)) := rfl
    _ ≤ ENNReal.ofReal (C₂ ^ 2) * μ (T₁ ⁻¹' s) := hstep₂
    _ ≤ ENNReal.ofReal (C₂ ^ 2) * (ENNReal.ofReal (C₁ ^ 2) * μ s) := mul_le_mul_right hstep₁ _
    _ = ENNReal.ofReal ((C₁ * C₂) ^ 2) * μ s := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C₂), mul_pow, mul_comm (C₂ ^ 2)]

/-- Iteration closure of bounded $L^2(\mu)$ Koopman pullback. -/
theorem HasBoundedKoopmanPullback.iterate (h : HasBoundedKoopmanPullback μ T C) (n : ℕ) :
    HasBoundedKoopmanPullback μ (T^[n]) (C ^ n) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, pow_zero]
    exact (MeasurePreserving.id μ).hasBoundedKoopmanPullback
  | succ n ih => rw [Function.iterate_succ', pow_succ']; exact h.comp ih

/-- Pullback stability of differences in `eLpNorm` for arbitrary normed-space observables. -/
theorem HasBoundedKoopmanPullback.eLpNorm_sub_comp_le {E : Type*} [NormedAddCommGroup E]
    (h : HasBoundedKoopmanPullback μ T C) (g φ : X → E) :
    eLpNorm (fun x ↦ g (T x) - φ (T x)) 2 μ ≤ ENNReal.ofReal C * eLpNorm (g - φ) 2 μ := by
  have hfun : (fun x ↦ g (T x) - φ (T x)) = (g - φ) ∘ T := rfl
  rw [hfun]; exact h.eLpNorm_comp_le (g - φ)

/-- **Quantitative $L^2(\mu)$ Koopman invariance-residual stability.** Under a bounded $L^2(\mu)$
Koopman pullback $T$ with constant $C$ and any bounded linear operator $K : E \to_L E$,
$\|g \circ T - K \circ g\|_{L^2(\mu)} \le (C + \|K\|) \|g - \varphi\|_{L^2(\mu)} +
\|\varphi \circ T - K \circ \varphi\|_{L^2(\mu)}$. -/
theorem HasBoundedKoopmanPullback.eLpNorm_koopman_residual_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : HasBoundedKoopmanPullback μ T C) (K : E →L[ℝ] E) (g φ : X → E) :
    eLpNorm (fun x ↦ g (T x) - K (g x)) 2 μ ≤
      (ENNReal.ofReal C + ENNReal.ofReal ‖K‖) * eLpNorm (g - φ) 2 μ +
        eLpNorm (fun x ↦ φ (T x) - K (φ x)) 2 μ := by
  let u₁ : X → E := (g - φ) ∘ T
  let u₂ : X → E := fun x ↦ -K ((g - φ) x)
  let u₃ : X → E := fun x ↦ φ (T x) - K (φ x)
  have hdecomp : (fun x ↦ g (T x) - K (g x)) = (u₁ + u₂) + u₃ := by
    ext x; simp only [u₁, u₂, u₃, Pi.add_apply, Function.comp_apply, Pi.sub_apply, map_sub]; abel
  have hbound₁ : eLpNorm u₁ 2 μ ≤ ENNReal.ofReal C * eLpNorm (g - φ) 2 μ :=
    h.eLpNorm_comp_le (g - φ)
  have hbound₂ : eLpNorm u₂ 2 μ ≤ ENNReal.ofReal ‖K‖ * eLpNorm (g - φ) 2 μ := by
    by_cases hdiff : AEStronglyMeasurable (g - φ) μ
    · have hu₂ : AEStronglyMeasurable u₂ μ := K.continuous.neg.comp_aestronglyMeasurable hdiff
      have hmono : eLpNorm u₂ 2 μ ≤ eLpNorm (‖K‖ • (g - φ)) 2 μ := by
        refine eLpNorm_mono_eNorm hu₂ fun x ↦ ?_
        change ‖-K ((g - φ) x)‖ₑ ≤ ‖‖K‖ • (g - φ) x‖ₑ
        rw [eNorm_neg, eNorm_smul, eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, nnNorm_norm,
          ← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.mpr (K.le_opNNNorm ((g - φ) x))
      exact hmono.trans_eq (by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg K)])
    · by_cases hK : ‖K‖ = 0
      · have hu₂ : u₂ = 0 := by ext x; simp [u₂, norm_eq_zero.mp hK]
        rw [hu₂, eLpNorm_zero]; exact zero_le
      · rw [eLpNorm_of_not_aestronglyMeasurable hdiff, ENNReal.mul_top
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (norm_nonneg K) (Ne.symm hK))).ne']
        exact le_top
  have htri₁ : eLpNorm ((u₁ + u₂) + u₃) 2 μ ≤ eLpNorm (u₁ + u₂) 2 μ + eLpNorm u₃ 2 μ :=
    eLpNorm_add_le (by norm_num)
  have htri₂ : eLpNorm (u₁ + u₂) 2 μ ≤ eLpNorm u₁ 2 μ + eLpNorm u₂ 2 μ :=
    eLpNorm_add_le (by norm_num)
  rw [hdecomp]
  calc eLpNorm ((u₁ + u₂) + u₃) 2 μ ≤ eLpNorm (u₁ + u₂) 2 μ + eLpNorm u₃ 2 μ := htri₁
    _ ≤ (eLpNorm u₁ 2 μ + eLpNorm u₂ 2 μ) + eLpNorm u₃ 2 μ := by gcongr
    _ ≤ (ENNReal.ofReal C * eLpNorm (g - φ) 2 μ + ENNReal.ofReal ‖K‖ * eLpNorm (g - φ) 2 μ) +
        eLpNorm u₃ 2 μ := by gcongr
    _ = (ENNReal.ofReal C + ENNReal.ofReal ‖K‖) * eLpNorm (g - φ) 2 μ + eLpNorm u₃ 2 μ := by
        rw [add_mul]
end PullbackBounds

/-! ### 5. Concrete witnesses and sharpness counterexamples -/

section Witnesses
open MeasureTheory Set
open scoped ENNReal

/-- Positive generator eigenfunction witness: `id : ℝ → ℝ` is a Koopman generator eigenfunction of
`expContractionFlow γ` with eigenvalue `-γ`. -/
theorem isKoopmanGenEigenfunction_expContractionFlow_id (γ : ℝ) :
    IsKoopmanGenEigenfunction (expContractionFlow (E := ℝ) γ) id (-γ) := by
  intro x
  have hmul : HasDerivAt (fun t : ℝ ↦ -γ * t) (-γ) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-γ)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-γ * t)) (-γ) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using hmul.exp
  simpa only [expContractionFlow_apply, id_eq, smul_eq_mul, Pi.smul_apply] using
    (hexp.mul_const x).hasDerivWithinAt (s := Ici (0 : ℝ))

/-- Non-tautology witness: `id : ℝ → ℝ` is not a Koopman generator eigenfunction of
`expContractionFlow 1` with eigenvalue `0`. -/
theorem not_isKoopmanGenEigenfunction_expContractionFlow_id_zero :
    ¬ IsKoopmanGenEigenfunction (expContractionFlow (E := ℝ) 1) id (0 : ℝ) := fun h0 ↦ by
  have h1 := congrFun ((isKoopmanGenEigenfunction_expContractionFlow_id 1).unique h0) (1 : ℝ)
  simp at h1

private lemma preimage_const_zero_singleton :
    (fun _ : Fin 2 ↦ (0 : Fin 2)) ⁻¹' {(0 : Fin 2)} = univ := by ext i; simp

/-- Positive dissipative non-measure-preserving witness on `Fin 2`: with
$\mu = \delta_0 + \delta_1$ and $T(i) = 0$, $T$ has bounded $L^2(\mu)$ Koopman pullback with
constant $\sqrt{2}$. -/
theorem hasBoundedKoopmanPullback_finTwo_dissipative :
    HasBoundedKoopmanPullback
      (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))
      (Real.sqrt 2) := by
  refine hasBoundedKoopmanPullback_of_map_le (Real.sqrt_nonneg 2) measurable_const ?_
  rw [Real.sq_sqrt (by norm_num), show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply measurable_const hs, smul_apply, smul_eq_mul]
  by_cases h0 : (0 : Fin 2) ∈ s
  · have hpre : (fun _ : Fin 2 ↦ (0 : Fin 2)) ⁻¹' s = univ := by ext i; simp [h0]
    rw [hpre]
    simp only [add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ hs,
      mem_univ, indicator_of_mem, Pi.one_apply, h0]
    calc (1 : ℝ≥0∞) + 1 = 2 * 1 := by ring
      _ ≤ 2 * (1 + s.indicator 1 (1 : Fin 2)) := by gcongr; exact le_self_add
  · have hpre : (fun _ : Fin 2 ↦ (0 : Fin 2)) ⁻¹' s = ∅ := by ext i; simp [h0]
    simp [hpre]

/-- The dissipative contraction $T(i) = 0$ on `Fin 2` with $\mu = \delta_0 + \delta_1$ is not
measure-preserving. -/
theorem not_measurePreserving_finTwo_dissipative :
    ¬ MeasurePreserving (fun _ : Fin 2 ↦ (0 : Fin 2))
        (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2))
        (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2)) := fun hmp ↦ by
  have h := congrArg (fun m : Measure (Fin 2) ↦ m {(0 : Fin 2)}) hmp.map_eq
  rw [Measure.map_apply hmp.measurable (measurableSet_singleton _),
    preimage_const_zero_singleton] at h
  simp at h

/-- Sharpness of the constant $\sqrt{2}$ for the dissipative witness on `Fin 2`. -/
theorem sqrt_two_le_of_hasBoundedKoopmanPullback_finTwo_dissipative {C : ℝ}
    (h : HasBoundedKoopmanPullback (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2))
      (fun _ : Fin 2 ↦ (0 : Fin 2)) C) : Real.sqrt 2 ≤ C := by
  have hle := h.map_le {(0 : Fin 2)}
  rw [Measure.map_apply h.measurable (measurableSet_singleton _), preimage_const_zero_singleton,
    smul_apply, smul_eq_mul] at hle
  simp only [add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ (measurableSet_singleton _), mem_univ, indicator_of_mem, Pi.one_apply,
    mem_singleton_iff, show (1 : Fin 2) ≠ (0 : Fin 2) by decide, not_false_eq_true,
    indicator_of_notMem, add_zero, mul_one] at hle
  have h2 : (2 : ℝ) ≤ C ^ 2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp <| by
    simpa [one_add_one_eq_two] using hle
  calc Real.sqrt 2 ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h2
    _ = C := Real.sqrt_sq h.nonneg

/-- Negative witness: with $\mu = \delta_1$ on `Fin 2` and $T(i) = 0$, the pushforward mass lies on
$\{0\}$ where $\mu(\{0\}) = 0$, so $T$ has no finite $L^2(\mu)$ Koopman pullback bound. -/
theorem not_hasBoundedKoopmanPullback_finTwo_dirac (C : ℝ) :
    ¬ HasBoundedKoopmanPullback (Measure.dirac (1 : Fin 2))
      (fun _ : Fin 2 ↦ (0 : Fin 2)) C := fun h ↦ by
  have hle := h.map_le {(0 : Fin 2)}
  rw [Measure.map_apply h.measurable (measurableSet_singleton _), preimage_const_zero_singleton,
    smul_apply, smul_eq_mul] at hle
  simp [show (1 : Fin 2) ≠ (0 : Fin 2) by decide] at hle
end Witnesses

end Dynamics.Semigroup
