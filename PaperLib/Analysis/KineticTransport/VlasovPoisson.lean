/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.NewtonianField

import PaperLib.Analysis.ODE.SecondOrderLiouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Vlasov–Poisson Solutions, Characteristic Flows, Liouville Theorem, and Conservation Laws

Textbook-general formulation, characteristic flow well-posedness, Liouville measure preservation,
conservation laws, field / gradient estimates, and vacuum global well-posedness for the repulsive
electrostatic Vlasov–Poisson system on $\mathbb{R}_t \times \mathbb{R}_x^d \times \mathbb{R}_v^d$,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Macroscopic density, self-consistent field, characteristics, and classical solutions**:
   `PaperLib.Analysis.KineticTransport.vlasovMacroscopicDensity`,
   `PaperLib.Analysis.KineticTransport.vlasovSelfField`,
   `PaperLib.Analysis.KineticTransport.IsVlasovCharacteristicOn`,
   `PaperLib.Analysis.KineticTransport.vlasovTransportEval`,
   `PaperLib.Analysis.KineticTransport.vlasovTransportEvalWithin`,
   `PaperLib.Analysis.KineticTransport.lifespanInterval`,
   `PaperLib.Analysis.KineticTransport.IsLocallyRegularFieldOn`,
   `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn`,
   `PaperLib.Analysis.KineticTransport.IsGlobalClassicalVlasovPoisson`,
   `PaperLib.Analysis.KineticTransport.HasWeightedW1InftyDecay`, and
   `PaperLib.Analysis.KineticTransport.IsNonFocusingVlasovData`.
2. **Characteristic ODE flow and $d$-dimensional Liouville theorem**:
   construction of `vlasovCharFlow` via `PaperLib.Analysis.ODE.secondOrderFlow` from
   `IsLocallyRegularFieldOn`, semigroup cocycle laws, and Liouville measure preservation
   (`measurePreserving_vlasovCharFlowEquiv`).
3. **Field regularity, conservation laws, and field / gradient bounds**:
   Riesz–Scheffé $L^1$ continuity, joint continuity and local Lipschitz regularity of
   `vlasovSelfField`, pointwise nonnegativity, $L^\infty$ preservation, $L^1$ conservation,
   Gauss–Poisson divergence, compact-time $L^\infty$ field bounds, and logarithmic $W^{1,\infty}$
   field-gradient bounds from density-gradient bounds.
4. **Vacuum global existence and uniqueness**:
   global existence and uniqueness of the vacuum solution $f \equiv 0$ for $f_0 \equiv 0$, plus a
   non-degenerate positive $L^1$ witness for `IsNonFocusingVlasovData`.

## Main declarations

* `PaperLib.Analysis.KineticTransport.vlasovMacroscopicDensity`,
  `PaperLib.Analysis.KineticTransport.vlasovSelfField`,
  `PaperLib.Analysis.KineticTransport.IsVlasovCharacteristicOn`,
  `PaperLib.Analysis.KineticTransport.vlasovTransportEval`,
  `PaperLib.Analysis.KineticTransport.vlasovTransportEvalWithin`,
  `PaperLib.Analysis.KineticTransport.lifespanInterval`,
  `PaperLib.Analysis.KineticTransport.IsLocallyRegularFieldOn`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn`,
  `PaperLib.Analysis.KineticTransport.IsGlobalClassicalVlasovPoisson`,
  `PaperLib.Analysis.KineticTransport.HasWeightedW1InftyDecay`,
  `PaperLib.Analysis.KineticTransport.IsNonFocusingVlasovData`
* `PaperLib.Analysis.KineticTransport.vlasovCharFlow`,
  `PaperLib.Analysis.KineticTransport.isVlasovCharacteristicOn_vlasovCharFlow`,
  `PaperLib.Analysis.KineticTransport.measurePreserving_vlasovCharFlowEquiv`
* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.nonneg`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.abs_le_initial_sup`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.integral_uncurry_eq`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn` mass/field bounds,
  `PaperLib.Analysis.KineticTransport.exists_unique_global_vlasovPoisson_zero`

## References

* R. T. Glassey, *The Cauchy Problem in Kinetic Theory*, SIAM, 1996,
  `doi:10.1137/1.9781611971477`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* E. Horst, *On the classical solutions of the initial value problem for the unmodified non-linear
  Vlasov equation I: general theory*, Math. Methods Appl. Sci. **3** (1981), 229–248,
  `doi:10.1002/mma.1670030117`.
* P.-L. Lions and B. Perthame, *Propagation of moments and regularity for the 3-dimensional
  Vlasov–Poisson system*, Invent. Math. (1991), `doi:10.1007/bf01232273`.
* K. Pfaffelmoser, *Global classical solutions of the Vlasov–Poisson system in three dimensions
  for general initial data*, J. Differential Equations (1992), `doi:10.1016/0022-0396(92)90033-j`.
* G. Loeper, *Uniqueness of the solution to the Vlasov–Poisson system with bounded density*,
  J. Math. Pures Appl. (2006), `doi:10.1016/j.matpur.2006.01.005`.
* Stephen Pankavich, *Scattering and Asymptotic Behavior of Solutions to the Vlasov-Poisson
  System in High Dimension*, arXiv:2201.09464 (2022) (CC BY 4.0).
-/

public section

open Filter Function _root_.KineticTransport MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace PaperLib.Analysis.KineticTransport

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Classical Vlasov–Poisson solutions, regular fields, and weighted data classes -/

section Definitions

/-- Macroscopic spatial density $\rho(t, x) = \int_{\mathbb{R}^d} f(t, x, v)\,dv$. -/
@[expose] noncomputable def vlasovMacroscopicDensity (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) : ℝ := ∫ v : Ed(d), f t x v

lemma vlasovMacroscopicDensity_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovMacroscopicDensity d f = fun t x ↦ ∫ v : Ed(d), f t x v := rfl
@[simp, grind =] lemma vlasovMacroscopicDensity_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) : vlasovMacroscopicDensity d f t x = ∫ v : Ed(d), f t x v := rfl
@[grind =] lemma vlasovMacroscopicDensity_zero (d : ℕ) (t : ℝ) (x : Ed(d)) :
    vlasovMacroscopicDensity d (0 : ℝ → Ed(d) → Ed(d) → ℝ) t x = 0 := by
  simp [vlasovMacroscopicDensity_apply]

/-- Self-consistent repulsive Newtonian electric field $E(t, x) = E_d[\rho(t)](x)$. -/
@[expose] noncomputable def vlasovSelfField (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ)
    (x : Ed(d)) : Ed(d) := newtonianField d (vlasovMacroscopicDensity d f t) x

lemma vlasovSelfField_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovSelfField d f = fun t x ↦ newtonianField d (vlasovMacroscopicDensity d f t) x := rfl
@[simp, grind =] lemma vlasovSelfField_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ)
    (x : Ed(d)) :
    vlasovSelfField d f t x = newtonianField d (vlasovMacroscopicDensity d f t) x := rfl
@[grind =] lemma vlasovSelfField_zero (d : ℕ) (t : ℝ) (x : Ed(d)) :
    vlasovSelfField d (0 : ℝ → Ed(d) → Ed(d) → ℝ) t x = 0 := by
  rw [vlasovSelfField_apply, show vlasovMacroscopicDensity d (0 : ℝ → Ed(d) → Ed(d) → ℝ) t =
    fun _ ↦ 0 from funext (vlasovMacroscopicDensity_zero d t), newtonianField_zero]

/-- Characteristic trajectory pair $(X, V)$ on $I \subseteq \mathbb{R}$ anchored at
$(\tau, x, v)$. -/
structure IsVlasovCharacteristicOn (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (I : Set ℝ) (τ : ℝ)
    (x v : Ed(d)) (X V : ℝ → Ed(d)) : Prop where
  init_x : X τ = x
  init_v : V τ = v
  hasDerivWithinAt_x : ∀ t ∈ I, HasDerivWithinAt X (V t) I t
  hasDerivWithinAt_v : ∀ t ∈ I, HasDerivWithinAt V (E t (X t)) I t

@[grind =] lemma isVlasovCharacteristicOn_iff {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    {τ : ℝ} {x v : Ed(d)} {X V : ℝ → Ed(d)} :
    IsVlasovCharacteristicOn d E I τ x v X V ↔ X τ = x ∧ V τ = v ∧
      (∀ t ∈ I, HasDerivWithinAt X (V t) I t) ∧ (∀ t ∈ I, HasDerivWithinAt V (E t (X t)) I t) :=
  ⟨fun h ↦ ⟨h.init_x, h.init_v, h.hasDerivWithinAt_x, h.hasDerivWithinAt_v⟩, fun h ↦ ⟨h.1, h.2.1,
      h.2.2.1, h.2.2.2⟩⟩

/-- Pointwise Vlasov transport operator $\partial_t f + D_x f(\cdot)(v) + D_v f(\cdot)(E(t, x))$
using the two-sided time derivative. -/
@[expose] noncomputable def vlasovTransportEval (d : ℕ) (E : ℝ → Ed(d) → Ed(d))
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x v : Ed(d)) : ℝ :=
  deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v +
    fderiv ℝ (fun u ↦ f t x u) v (E t x)

lemma vlasovTransportEval_def (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovTransportEval d E f = fun t x v ↦ deriv (fun s ↦ f s x v) t +
      fderiv ℝ (fun y ↦ f t y v) x v + fderiv ℝ (fun u ↦ f t x u) v (E t x) := rfl
@[simp, grind =] lemma vlasovTransportEval_apply (d : ℕ) (E : ℝ → Ed(d) → Ed(d))
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x v : Ed(d)) :
    vlasovTransportEval d E f t x v = deriv (fun s ↦ f s x v) t +
      fderiv ℝ (fun y ↦ f t y v) x v + fderiv ℝ (fun u ↦ f t x u) v (E t x) := rfl
@[grind =] lemma vlasovTransportEval_zero (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (t : ℝ) (x v : Ed(d)) :
    vlasovTransportEval d E (0 : ℝ → Ed(d) → Ed(d) → ℝ) t x v = 0 := by
  simp [vlasovTransportEval_apply]

/-- Pointwise Vlasov transport operator within a time set $I \subseteq \mathbb{R}$,
$\partial_t|_I f + D_x f(\cdot)(v) + D_v f(\cdot)(E(t, x))$. -/
@[expose] noncomputable def vlasovTransportEvalWithin (d : ℕ) (E : ℝ → Ed(d) → Ed(d))
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (I : Set ℝ) (t : ℝ) (x v : Ed(d)) : ℝ :=
  derivWithin (fun s ↦ f s x v) I t + fderiv ℝ (fun y ↦ f t y v) x v +
    fderiv ℝ (fun u ↦ f t x u) v (E t x)

lemma vlasovTransportEvalWithin_def (d : ℕ) (E : ℝ → Ed(d) → Ed(d))
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (I : Set ℝ) :
    vlasovTransportEvalWithin d E f I = fun t x v ↦ derivWithin (fun s ↦ f s x v) I t +
      fderiv ℝ (fun y ↦ f t y v) x v + fderiv ℝ (fun u ↦ f t x u) v (E t x) := rfl
@[simp, grind =] lemma vlasovTransportEvalWithin_apply (d : ℕ) (E : ℝ → Ed(d) → Ed(d))
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (I : Set ℝ) (t : ℝ) (x v : Ed(d)) :
    vlasovTransportEvalWithin d E f I t x v = derivWithin (fun s ↦ f s x v) I t +
      fderiv ℝ (fun y ↦ f t y v) x v + fderiv ℝ (fun u ↦ f t x u) v (E t x) := rfl
@[grind =] lemma vlasovTransportEvalWithin_zero (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (I : Set ℝ)
    (t : ℝ) (x v : Ed(d)) :
    vlasovTransportEvalWithin d E (0 : ℝ → Ed(d) → Ed(d) → ℝ) I t x v = 0 := by
  simp [vlasovTransportEvalWithin_apply]

lemma vlasovTransportEvalWithin_eq_vlasovTransportEval {d : ℕ} {E : ℝ → Ed(d) → Ed(d)}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ} {t : ℝ} {x v : Ed(d)}
    (hd : DifferentiableAt ℝ (fun s ↦ f s x v) t) (hU : UniqueDiffWithinAt ℝ I t) :
    vlasovTransportEvalWithin d E f I t x v = vlasovTransportEval d E f t x v := by
  simp only [vlasovTransportEvalWithin_apply, vlasovTransportEval_apply, hd.derivWithin hU]

/-- Half-open forward lifespan interval $I(T) = [0, T)$ for $T < \infty$ and $[0, \infty)$ for
$T = \infty$. -/
@[expose] noncomputable def lifespanInterval (T : ℝ≥0∞) : Set ℝ :=
  if T = ⊤ then Ici 0 else Ico 0 T.toReal

lemma lifespanInterval_def (T : ℝ≥0∞) :
    lifespanInterval T = if T = ⊤ then Ici 0 else Ico 0 T.toReal := rfl
@[simp, grind =] lemma lifespanInterval_top : lifespanInterval ⊤ = Ici 0 := by
  simp [lifespanInterval_def]
lemma lifespanInterval_of_ne_top {T : ℝ≥0∞} (hT : T ≠ ⊤) :
    lifespanInterval T = Ico 0 T.toReal := by simp [lifespanInterval_def, hT]

lemma zero_mem_lifespanInterval {T : ℝ≥0∞} (hT : 0 < T) : (0 : ℝ) ∈ lifespanInterval T := by
  by_cases htop : T = ⊤
  · simp [htop]
  · rw [lifespanInterval_of_ne_top htop, mem_Ico]
    exact ⟨le_rfl, ENNReal.toReal_pos hT.ne' htop⟩

lemma convex_lifespanInterval (T : ℝ≥0∞) : Convex ℝ (lifespanInterval T) := by
  by_cases htop : T = ⊤
  · rw [htop, lifespanInterval_top]; exact convex_Ici 0
  · rw [lifespanInterval_of_ne_top htop]; exact convex_Ico 0 T.toReal

lemma subset_Ici_zero_lifespanInterval (T : ℝ≥0∞) : lifespanInterval T ⊆ Ici 0 := by
  by_cases htop : T = ⊤
  · rw [htop, lifespanInterval_top]
  · rw [lifespanInterval_of_ne_top htop]; exact Ico_subset_Ici_self

/-- Local-in-time field regularity on $I \subseteq \mathbb{R}$: $E$ is jointly continuous on
$I \times \mathbb{R}^d$, and on every compact $K \subseteq I$ it is uniformly bounded and
uniformly spatially Lipschitz. -/
structure IsLocallyRegularFieldOn (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (I : Set ℝ) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × Ed(d) ↦ E p.1 p.2) (I ×ˢ univ)
  exists_bounds_on_compact : ∀ K ⊆ I, IsCompact K →
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
      (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖)

/-- Classical $C^1$ solution of the repulsive Vlasov–Poisson system on a convex interval
$I \subseteq \mathbb{R}$ containing $0$, allowing heavy velocity tails without auxiliary velocity
moment bounds.
Characteristic flows and Liouville measure preservation are proved separately rather than
assumed in this predicate. -/
structure IsClassicalVlasovPoissonOn (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (I : Set ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ I
  convex : Convex ℝ I
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ)
  init_nonneg : ∀ x v : Ed(d), 0 ≤ f 0 x v
  exists_init_sup : ∃ M_inf : ℝ, ∀ x v : Ed(d), |f 0 x v| ≤ M_inf
  tendsto_cocompact :
    ∀ {t : ℝ}, t ∈ I → ∀ v : Ed(d), Tendsto (fun x ↦ f t x v) (cocompact Ed(d)) (𝓝 0)
  integrable_uncurry : ∀ {t : ℝ}, t ∈ I → Integrable (uncurry (f t)) volume
  integrable_vel : ∀ {t : ℝ}, t ∈ I → ∀ x : Ed(d), Integrable (f t x) volume
  continuousOn_l1Norm : ContinuousOn (fun t ↦ ∫ q : Ed(d) × Ed(d), |f t q.1 q.2|) I
  contDiff_density : ∀ {t : ℝ}, t ∈ I → ContDiff ℝ 1 (vlasovMacroscopicDensity d f t)
  continuousOn_density : ∀ x : Ed(d), ContinuousOn (fun t ↦ vlasovMacroscopicDensity d f t x) I
  exists_density_bounds : ∀ {K : Set ℝ}, K ⊆ I → IsCompact K →
    ∃ M_ρ L_ρ : ℝ,
      (∀ s ∈ K, ∀ x : Ed(d), |vlasovMacroscopicDensity d f s x| ≤ M_ρ) ∧
      (∀ s ∈ K, ∀ x : Ed(d), ‖fderiv ℝ (vlasovMacroscopicDensity d f s) x‖ ≤ L_ρ)
  vlasov_eq_within : ∀ {t : ℝ}, t ∈ I → ∀ x v : Ed(d),
    I.Nontrivial → vlasovTransportEvalWithin d (vlasovSelfField d f) f I t x v = 0

@[grind =] lemma isClassicalVlasovPoissonOn_iff {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {I : Set ℝ} :
    IsClassicalVlasovPoissonOn d f I ↔
      0 ∈ I ∧ Convex ℝ I ∧
      ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ) ∧
      (∀ x v, 0 ≤ f 0 x v) ∧ (∃ M_inf : ℝ, ∀ x v, |f 0 x v| ≤ M_inf) ∧
      (∀ t ∈ I, ∀ v, Tendsto (fun x ↦ f t x v) (cocompact Ed(d)) (𝓝 0)) ∧
      (∀ t ∈ I, Integrable (uncurry (f t)) volume) ∧
      (∀ t ∈ I, ∀ x, Integrable (f t x) volume) ∧
      ContinuousOn (fun t ↦ ∫ q : Ed(d) × Ed(d), |f t q.1 q.2|) I ∧
      (∀ t ∈ I, ContDiff ℝ 1 (vlasovMacroscopicDensity d f t)) ∧
      (∀ x, ContinuousOn (fun t ↦ vlasovMacroscopicDensity d f t x) I) ∧
      (∀ K ⊆ I, IsCompact K → ∃ M_ρ L_ρ : ℝ,
        (∀ s ∈ K, ∀ x, |vlasovMacroscopicDensity d f s x| ≤ M_ρ) ∧
        (∀ s ∈ K, ∀ x, ‖fderiv ℝ (vlasovMacroscopicDensity d f s) x‖ ≤ L_ρ)) ∧
      (∀ t ∈ I, ∀ x v,
        I.Nontrivial → vlasovTransportEvalWithin d (vlasovSelfField d f) f I t x v = 0) :=
  ⟨fun h ↦ ⟨h.zero_mem, h.convex, h.contDiffOn, h.init_nonneg, h.exists_init_sup, fun _ ht ↦
      h.tendsto_cocompact ht, fun _ ht ↦ h.integrable_uncurry ht, fun _ ht ↦ h.integrable_vel ht,
    h.continuousOn_l1Norm, fun _ ht ↦ h.contDiff_density ht, h.continuousOn_density, fun _ hK ↦
        h.exists_density_bounds hK, fun _ ht ↦ h.vlasov_eq_within ht⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun ht ↦ h.2.2.2.2.2.1 _ ht,
    fun ht ↦ h.2.2.2.2.2.2.1 _ ht, fun ht ↦ h.2.2.2.2.2.2.2.1 _ ht,
    h.2.2.2.2.2.2.2.2.1, fun ht ↦ h.2.2.2.2.2.2.2.2.2.1 _ ht,
    h.2.2.2.2.2.2.2.2.2.2.1, fun hK ↦ h.2.2.2.2.2.2.2.2.2.2.2.1 _ hK,
    fun ht ↦ h.2.2.2.2.2.2.2.2.2.2.2.2 _ ht⟩⟩

/-- Global forward-in-time classical $C^1$ solution of Vlasov–Poisson on $[0, \infty)$. -/
@[expose] def IsGlobalClassicalVlasovPoisson (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) : Prop :=
  IsClassicalVlasovPoissonOn d f (Ici 0)

lemma isGlobalClassicalVlasovPoisson_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    IsGlobalClassicalVlasovPoisson d f = IsClassicalVlasovPoissonOn d f (Ici 0) := rfl
@[grind =] lemma isGlobalClassicalVlasovPoisson_iff {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} :
    IsGlobalClassicalVlasovPoisson d f ↔ IsClassicalVlasovPoissonOn d f (Ici 0) := Iff.rfl

/-- General Japanese-bracket weighted $W^{1,\infty}$ initial-data class with weight
$\langle a x - b v\rangle^p = (1 + \|a x - b v\|^2)^{p/2}$. -/
structure HasWeightedW1InftyDecay (d : ℕ) (a b p : ℝ) (f₀ : Ed(d) → Ed(d) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (uncurry f₀)
  nonneg : ∀ x v : Ed(d), 0 ≤ f₀ x v
  integrable : Integrable (uncurry f₀) volume
  exists_weighted_bounds : ∃ C₀ C_x C_v : ℝ,
    (∀ x v : Ed(d), (1 + ‖a • x - b • v‖ ^ 2) ^ (p / 2) * |f₀ x v| ≤ C₀) ∧
    (∀ x v : Ed(d), (1 + ‖a • x - b • v‖ ^ 2) ^ (p / 2) *
      ‖fderiv ℝ (fun y ↦ f₀ y v) x‖ ≤ C_x) ∧
    (∀ x v : Ed(d), (1 + ‖a • x - b • v‖ ^ 2) ^ (p / 2) *
      ‖fderiv ℝ (fun u ↦ f₀ x u) v‖ ≤ C_v)

@[grind =] lemma hasWeightedW1InftyDecay_iff {d : ℕ} {a b p : ℝ} {f₀ : Ed(d) → Ed(d) → ℝ} :
    HasWeightedW1InftyDecay d a b p f₀ ↔
      ContDiff ℝ 1 (uncurry f₀) ∧ (∀ x v, 0 ≤ f₀ x v) ∧ Integrable (uncurry f₀) volume ∧
      ∃ C₀ C_x C_v : ℝ,
        (∀ x v, (1 + ‖a • x - b • v‖ ^ 2) ^ (p / 2) * |f₀ x v| ≤ C₀) ∧
        (∀ x v, (1 + ‖a • x - b • v‖ ^ 2) ^ (p / 2) * ‖fderiv ℝ (fun y ↦ f₀ y v) x‖ ≤ C_x) ∧
        (∀ x v, (1 + ‖a • x - b • v‖ ^ 2) ^ (p / 2) * ‖fderiv ℝ (fun u ↦ f₀ x u) v‖ ≤ C_v) :=
  ⟨fun h ↦ ⟨h.contDiff, h.nonneg, h.integrable, h.exists_weighted_bounds⟩, fun h ↦ ⟨h.1, h.2.1,
      h.2.2.1, h.2.2.2⟩⟩

/-- Non-focusing Japanese-bracket weighted $W^{1,\infty}$ initial-data class requiring $b > 0$
and super-critical velocity decay $p > d$. -/
@[expose] def IsNonFocusingVlasovData (d : ℕ) (a b p : ℝ)
    (f₀ : Ed(d) → Ed(d) → ℝ) : Prop :=
  0 < b ∧ (d : ℝ) < p ∧ HasWeightedW1InftyDecay d a b p f₀

@[grind =] lemma isNonFocusingVlasovData_iff {d : ℕ} {a b p : ℝ}
    {f₀ : Ed(d) → Ed(d) → ℝ} :
    IsNonFocusingVlasovData d a b p f₀ ↔
      0 < b ∧ (d : ℝ) < p ∧ HasWeightedW1InftyDecay d a b p f₀ := Iff.rfl

end Definitions

/-! ### 2. Convex neighborhoods, characteristic ODE flows, and Liouville's theorem -/

section CharacteristicsAndLiouville

/-- Every point $t$ of a convex set $I \subseteq \mathbb{R}$ admits a compact convex relative
neighborhood $K_0 \in \mathcal{N}_I(t)$ inside $I$. -/
theorem exists_compact_convex_nhdsWithin {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ} (ht : t ∈ I) :
    ∃ K₀ ⊆ I, t ∈ K₀ ∧ IsCompact K₀ ∧ Convex ℝ K₀ ∧ K₀ ∈ 𝓝[I] t := by
  by_cases ha : ∃ a ∈ I, a < t <;> by_cases hb : ∃ b ∈ I, t < b
  · obtain ⟨a, haI, hat⟩ := ha; obtain ⟨b, hbI, htb⟩ := hb
    exact ⟨Icc a b, hI.ordConnected.out haI hbI, ⟨hat.le, htb.le⟩, isCompact_Icc, convex_Icc a b,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
  · obtain ⟨a, haI, hat⟩ := ha
    exact ⟨Icc a t, hI.ordConnected.out haI ht, right_mem_Icc.mpr hat.le, isCompact_Icc,
      convex_Icc a t, mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat,
        fun s hs ↦ ⟨hs.1.le, not_lt.mp fun hlt ↦ hb ⟨s, hs.2, hlt⟩⟩⟩⟩
  · obtain ⟨b, hbI, htb⟩ := hb
    exact ⟨Icc t b, hI.ordConnected.out ht hbI, left_mem_Icc.mpr htb.le, isCompact_Icc,
      convex_Icc t b, mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb,
        fun s hs ↦ ⟨not_lt.mp fun hlt ↦ ha ⟨s, hs.2, hlt⟩, hs.1.le⟩⟩⟩
  · exact ⟨{t}, singleton_subset_iff.mpr ht, mem_singleton t, isCompact_singleton,
      convex_singleton t, mem_nhdsWithin.mpr ⟨univ, isOpen_univ, trivial, fun s hs ↦
        mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hb ⟨s, hs.2, hlt⟩)
          (not_lt.mp fun hlt ↦ ha ⟨s, hs.2, hlt⟩))⟩⟩

private theorem exists_compact_convex_Icc_superset {I K₀ : Set ℝ} {τ : ℝ} (hτ : τ ∈ I)
    (hI : Convex ℝ I) (hK₀I : K₀ ⊆ I) (hK₀ : IsCompact K₀) :
    ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ I ∧ τ ∈ Icc a b ∧ K₀ ⊆ Icc a b := by
  rcases K₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨τ, τ, le_rfl, by simpa using hτ, ⟨le_rfl, le_rfl⟩, empty_subset _⟩
  · obtain ⟨a₀, haK, hmin⟩ := hK₀.exists_isMinOn hne continuousOn_id
    obtain ⟨b₀, hbK, hmax⟩ := hK₀.exists_isMaxOn hne continuousOn_id
    set lo := min τ a₀; set hi := max τ b₀
    have hloI : lo ∈ I := by
      dsimp only [lo]; rcases min_choice τ a₀ with h | h <;> rw [h]
      · exact hτ
      · exact hK₀I haK
    have hhiI : hi ∈ I := by
      dsimp only [hi]; rcases max_choice τ b₀ with h | h <;> rw [h]
      · exact hτ
      · exact hK₀I hbK
    exact ⟨lo, hi, (min_le_left τ a₀).trans (le_max_left τ b₀),
      hI.ordConnected.out hloI hhiI, ⟨min_le_left τ a₀, le_max_left τ b₀⟩,
      fun s hs ↦ ⟨(min_le_right τ a₀).trans (hmin hs), (hmax hs).trans (le_max_right τ b₀)⟩⟩

/-- Every compact $K_0 \subseteq I$ inside a convex set $I \subseteq \mathbb{R}$ with $0 \in I$ is
contained in a compact convex interval $K \subseteq I$ containing $0$. -/
theorem exists_compact_convex_superset_zero {I K₀ : Set ℝ} (h0 : 0 ∈ I) (hI : Convex ℝ I)
    (hK₀I : K₀ ⊆ I) (hK₀ : IsCompact K₀) :
    ∃ K ⊆ I, 0 ∈ K ∧ K₀ ⊆ K ∧ IsCompact K ∧ Convex ℝ K := by
  obtain ⟨a, b, _, hIccI, h0ab, hK₀ab⟩ := exists_compact_convex_Icc_superset h0 hI hK₀I hK₀
  exact ⟨Icc a b, hIccI, h0ab, hK₀ab, isCompact_Icc, convex_Icc a b⟩

/-- Dominated differentiation under the integral sign within $I \subseteq \mathbb{R}$ on a convex
relative neighborhood $K \in \mathcal{N}_I(t)$. -/
theorem hasDerivWithinAt_integral_of_dominated_nhdsWithin {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F F' : ℝ → α → ℝ} {bound : α → ℝ} {I K : Set ℝ} {t : ℝ} (htK : t ∈ K)
    (hK_conv : Convex ℝ K) (hK_nhds : K ∈ 𝓝[I] t) (hF_meas : ∀ s ∈ K, AEStronglyMeasurable (F s) μ)
    (hF_int : Integrable (F t) μ) (h_bound : ∀ s ∈ K, ∀ a, ‖F' s a‖ ≤ bound a)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ s ∈ K, ∀ a, HasDerivWithinAt (fun r ↦ F r a) (F' s a) K s) :
    HasDerivWithinAt (fun s ↦ ∫ a, F s a ∂μ) (∫ a, F' t a ∂μ) I t := by
  have hlip : ∀ s ∈ K, ∀ a, ‖F s a - F t a‖ ≤ bound a * ‖s - t‖ := fun s hs a ↦
    hK_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr ↦ h_diff r hr a)
      (fun r hr ↦ h_bound r hr a) htK hs
  let U : Set ℝ := K ∩ ball t 1
  have hU_punct : U ∩ (I \ {t}) ∈ 𝓝[I \ {t}] t := Filter.inter_mem (nhdsWithin_mono t sdiff_subset
    (Filter.inter_mem hK_nhds (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t one_pos))))
    self_mem_nhdsWithin
  have hF_int_U : ∀ s ∈ U, Integrable (F s) μ := fun s hs ↦
    integrable_of_norm_sub_le (hF_meas s hs.1) hF_int bound_int <| ae_of_all _ fun a ↦ by
      rw [norm_sub_rev]; exact (hlip s hs.1 a).trans (mul_le_of_le_one_right
        ((norm_nonneg _).trans (h_bound t htK a)) (mem_ball.mp hs.2).le)
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_congr' (by
    filter_upwards [hU_punct] with s hs
    simp only [slope_def_module, ← integral_sub (hF_int_U s hs.1) hF_int, integral_smul] :
    slope (fun s ↦ ∫ a, F s a ∂μ) t =ᶠ[𝓝[I \ {t}] t] fun s ↦ ∫ a, slope (F · a) t s ∂μ)]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ bound_int (ae_of_all _
    fun a ↦ hasDerivWithinAt_iff_tendsto_slope.mp ((h_diff t htK a).mono_of_mem_nhdsWithin hK_nhds))
  · filter_upwards [hU_punct] with s hs
    exact ((hF_meas s hs.1.1).sub (hF_meas t htK)).const_smul (s - t)⁻¹
  · filter_upwards [hU_punct] with s hs; refine ae_of_all _ fun a ↦ ?_
    have hne : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.2.2)
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← Real.norm_eq_abs (s - t)]
    exact (mul_le_mul_of_nonneg_left (hlip s hs.1.1 a) (inv_nonneg.mpr (norm_nonneg _))).trans_eq
      (by rw [← mul_assoc, mul_comm _ (bound a), mul_assoc, inv_mul_cancel₀ hne, mul_one])

private lemma partial_derivs_of_joint_hasFDerivWithinAt {d : ℕ} {h : ℝ → Ed(d) → Ed(d) → ℝ}
    {I : Set ℝ} {t : ℝ} {x v : Ed(d)} (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t)
    {L : ℝ × Ed(d) × Ed(d) →L[ℝ] ℝ}
    (hh : HasFDerivWithinAt (fun p : ℝ × Ed(d) × Ed(d) ↦ h p.1 p.2.1 p.2.2) L (I ×ˢ univ)
      (t, x, v)) :
    derivWithin (fun s ↦ h s x v) I t = L (1, 0, 0) ∧
      (∀ w, fderiv ℝ (fun y ↦ h t y v) x w = L (0, w, 0)) ∧
      (∀ w, fderiv ℝ (fun u ↦ h t x u) v w = L (0, 0, w)) := by
  refine ⟨?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hm : MapsTo (fun s : ℝ ↦ (s, x, v)) I (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) :=
      fun s hs ↦ ⟨hs, mem_univ _⟩
    have hc := hh.comp t ((hasFDerivWithinAt_id (𝕜 := ℝ) t I).prodMk
      (hasFDerivWithinAt_const (𝕜 := ℝ) (x, v) t I)) hm
    change HasFDerivWithinAt (fun s ↦ h s x v) _ I t at hc
    rw [hc.hasDerivWithinAt.derivWithin hU]; simp; rfl
  · have hm : MapsTo (fun y : Ed(d) ↦ (t, y, v)) univ (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) :=
      fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hc := hh.comp x (((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)).hasFDerivWithinAt) hm
    rw [hasFDerivWithinAt_univ] at hc
    change HasFDerivAt (fun y ↦ h t y v) _ x at hc; rw [hc.fderiv]; simp
  · have hm : MapsTo (fun u : Ed(d) ↦ (t, x, u)) univ (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) :=
      fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hc := hh.comp v (((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)).hasFDerivWithinAt) hm
    rw [hasFDerivWithinAt_univ] at hc
    change HasFDerivAt (fun u ↦ h t x u) _ v at hc; rw [hc.fderiv]; simp

/-- Chain rule along a Vlasov characteristic trajectory on $I$ using within-domain differentiability
on $I \times \mathbb{R}^{2d}$. -/
theorem hasDerivWithinAt_along_vlasovCharacteristic {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    {τ s : ℝ} {x v : Ed(d)} {X V : ℝ → Ed(d)} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hchar : IsVlasovCharacteristicOn d E I τ x v X V) (hs : s ∈ I) (hU : UniqueDiffWithinAt ℝ I s)
    (hf : DifferentiableWithinAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ)
      (s, X s, V s)) :
    HasDerivWithinAt (fun r ↦ f r (X r) (V r))
      (vlasovTransportEvalWithin d E f I s (X s) (V s)) I s := by
  set L := fderivWithin ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ) (s, X s, V s)
  have hF : HasFDerivWithinAt (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) L (I ×ˢ univ)
      (s, X s, V s) := hf.hasFDerivWithinAt
  obtain ⟨hdt, hdx, hdv⟩ := partial_derivs_of_joint_hasFDerivWithinAt hs hU hF
  have hm : MapsTo (fun r : ℝ ↦ (r, X r, V r)) I (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) :=
    fun r hr ↦ ⟨hr, mem_univ _⟩
  have hcomp := (hF.comp s ((hasDerivWithinAt_id s I).hasFDerivWithinAt.prodMk
    ((hchar.hasDerivWithinAt_x s hs).hasFDerivWithinAt.prodMk
      (hchar.hasDerivWithinAt_v s hs).hasFDerivWithinAt)) hm).hasDerivWithinAt
  change HasDerivWithinAt (fun r ↦ f r (X r) (V r)) _ I s at hcomp
  refine hcomp.congr_deriv ?_
  rw [vlasovTransportEvalWithin_apply, hdt, hdx, hdv]
  change (L.comp _) 1 = L (1, 0, 0) + L (0, V s, 0) + L (0, 0, E s (X s))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [show ((1 : ℝ), V s, E s (X s)) = (1, 0, 0) + (0, V s, 0) + (0, 0, E s (X s)) by
    ext <;> simp, map_add, map_add]

private lemma convex_uniqueDiffOn {I : Set ℝ} (hI : Convex ℝ I) (hInt : I.Nontrivial) :
    UniqueDiffOn ℝ I := fun t ht ↦ by
  obtain ⟨a, ha, b, hb, hab⟩ := hInt
  rcases hab.lt_or_gt with hlt | hlt
  · exact uniqueDiffWithinAt_convex hI ⟨(a + b) / 2, mem_interior.mpr
      ⟨Ioo a b, fun z hz ↦ hI.ordConnected.out ha hb ⟨hz.1.le, hz.2.le⟩, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩⟩ (subset_closure ht)
  · exact uniqueDiffWithinAt_convex hI ⟨(b + a) / 2, mem_interior.mpr
      ⟨Ioo b a, fun z hz ↦ hI.ordConnected.out hb ha ⟨hz.1.le, hz.2.le⟩, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩⟩ (subset_closure ht)

/-- Constancy of a solution to `vlasovTransportEvalWithin = 0` along characteristics on convex
$I$. -/
theorem eq_along_vlasovCharacteristic {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I) {τ s₁ s₂ : ℝ} {x v : Ed(d)} {X V : ℝ → Ed(d)}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} (hchar : IsVlasovCharacteristicOn d E I τ x v X V)
    (hf : ∀ s ∈ I, DifferentiableWithinAt ℝ
      (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ) (s, X s, V s))
    (hvp : ∀ s ∈ I, I.Nontrivial → vlasovTransportEvalWithin d E f I s (X s) (V s) = 0)
    (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ (X s₁) (V s₁) = f s₂ (X s₂) (V s₂) := by
  by_cases hInt : I.Nontrivial
  · have hU := convex_uniqueDiffOn hI hInt
    have hlip := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ f r (X r) (V r)) (C := 0)
      (fun s hs ↦ (hasDerivWithinAt_along_vlasovCharacteristic hchar hs (hU s hs)
        (hf s hs)).congr_deriv (hvp s hs hInt))
      (fun _ _ ↦ by simp) hs₂ hs₁
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
    exact hlip
  · have hsq : s₁ = s₂ := by
      by_contra hne
      exact hInt ⟨s₁, hs₁, s₂, hs₂, hne⟩
    rw [hsq]

/-! #### Characteristic ODE vector field, global-on-`I` flow, and $d$-dimensional Liouville -/

/-- Phase-space Vlasov characteristic vector field `(x, v) ↦ (v, E t x)` on `Ed(d) × Ed(d)`. -/
@[expose] noncomputable def vlasovCharField (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (t : ℝ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) := (p.2, E t p.1)

lemma vlasovCharField_def (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (t : ℝ) (p : Ed(d) × Ed(d)) :
    vlasovCharField d E t p = (p.2, E t p.1) := rfl

/-- Characteristic phase-space flow `t ↦ (X(t), V(t))` solving `X' = V`, `V' = E t X` with
`(X(τ), V(τ)) = p₀`, constructed via `PaperLib.Analysis.ODE.secondOrderFlow`. -/
noncomputable def vlasovCharFlow (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ)
    (p₀ : Ed(d) × Ed(d)) (t : ℝ) : Ed(d) × Ed(d) :=
  PaperLib.Analysis.ODE.secondOrderFlow d E τ p₀ t

/-- Spatial component of `vlasovCharFlow`. -/
noncomputable def vlasovCharX (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ)
    (x v : Ed(d)) (t : ℝ) : Ed(d) := (vlasovCharFlow d E τ (x, v) t).1

/-- Velocity component of `vlasovCharFlow`. -/
noncomputable def vlasovCharV (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ)
    (x v : Ed(d)) (t : ℝ) : Ed(d) := (vlasovCharFlow d E τ (x, v) t).2

@[simp, grind =] lemma vlasovCharFlow_init (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ)
    (p₀ : Ed(d) × Ed(d)) : vlasovCharFlow d E τ p₀ τ = p₀ :=
  PaperLib.Analysis.ODE.secondOrderFlow_init d E τ p₀

@[simp] lemma vlasovCharX_self (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ) (x v : Ed(d)) :
    vlasovCharX d E τ x v τ = x := by simp [vlasovCharX]

@[simp] lemma vlasovCharV_self (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ) (x v : Ed(d)) :
    vlasovCharV d E τ x v τ = v := by simp [vlasovCharV]

/-- `vlasovCharFlow` satisfies the Vlasov characteristic ODE on any convex `I` for any
`IsLocallyRegularFieldOn d E I`. -/
theorem isVlasovCharacteristicOn_vlasovCharFlow {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I) (hE : IsLocallyRegularFieldOn d E I) {τ : ℝ} (hτ : τ ∈ I) (x v : Ed(d)) :
    IsVlasovCharacteristicOn d E I τ x v (vlasovCharX d E τ x v) (vlasovCharV d E τ x v) :=
  ⟨vlasovCharX_self d E τ x v, vlasovCharV_self d E τ x v,
    fun t ht ↦ (ContinuousLinearMap.fst ℝ Ed(d) Ed(d)).hasFDerivAt.comp_hasDerivWithinAt t
      (PaperLib.Analysis.ODE.hasDerivWithinAt_secondOrderFlow hI hE.continuousOn
        hE.exists_bounds_on_compact hτ ht (x, v)),
    fun t ht ↦ (ContinuousLinearMap.snd ℝ Ed(d) Ed(d)).hasFDerivAt.comp_hasDerivWithinAt t
      (PaperLib.Analysis.ODE.hasDerivWithinAt_secondOrderFlow hI hE.continuousOn
        hE.exists_bounds_on_compact hτ ht (x, v))⟩

/-- Uniqueness of Vlasov characteristics on convex `I` for any `IsLocallyRegularFieldOn d E I`. -/
theorem eq_vlasovCharFlow_of_isVlasovCharacteristicOn {d : ℕ} {E : ℝ → Ed(d) → Ed(d)}
    {I : Set ℝ} (hI : Convex ℝ I) (hE : IsLocallyRegularFieldOn d E I) {τ t : ℝ} (hτ : τ ∈ I)
    (ht : t ∈ I) {x v : Ed(d)} {X V : ℝ → Ed(d)}
    (hchar : IsVlasovCharacteristicOn d E I τ x v X V) :
    (X t, V t) = vlasovCharFlow d E τ (x, v) t :=
  PaperLib.Analysis.ODE.eq_secondOrderFlow_of_hasDerivWithinAt hI hE.continuousOn
    hE.exists_bounds_on_compact hτ ht (by ext <;> simp [hchar.init_x, hchar.init_v])
    (fun s hs ↦ (hchar.hasDerivWithinAt_x s hs).prodMk (hchar.hasDerivWithinAt_v s hs))

/-- Semigroup cocycle law for `vlasovCharFlow` on convex `I`. -/
theorem vlasovCharFlow_comp {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ} (hI : Convex ℝ I)
    (hE : IsLocallyRegularFieldOn d E I) {τ t s : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) (hs : s ∈ I)
    (p₀ : Ed(d) × Ed(d)) :
    vlasovCharFlow d E t (vlasovCharFlow d E τ p₀ t) s = vlasovCharFlow d E τ p₀ s :=
  PaperLib.Analysis.ODE.secondOrderFlow_comp hI hE.continuousOn hE.exists_bounds_on_compact
    hτ ht hs p₀

lemma vlasovCharX_comp {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ} (hI : Convex ℝ I)
    (hE : IsLocallyRegularFieldOn d E I) {τ t s : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) (hs : s ∈ I)
    (x v : Ed(d)) :
    vlasovCharX d E t (vlasovCharX d E τ x v t) (vlasovCharV d E τ x v t) s =
      vlasovCharX d E τ x v s := by
  simpa only [vlasovCharX, vlasovCharV, Prod.mk.eta] using
    congrArg Prod.fst (vlasovCharFlow_comp hI hE hτ ht hs (x, v))

lemma vlasovCharV_comp {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ} (hI : Convex ℝ I)
    (hE : IsLocallyRegularFieldOn d E I) {τ t s : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) (hs : s ∈ I)
    (x v : Ed(d)) :
    vlasovCharV d E t (vlasovCharX d E τ x v t) (vlasovCharV d E τ x v t) s =
      vlasovCharV d E τ x v s := by
  simpa only [vlasovCharX, vlasovCharV, Prod.mk.eta] using
    congrArg Prod.snd (vlasovCharFlow_comp hI hE hτ ht hs (x, v))

theorem continuous_vlasovCharFlow_initState {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I) (hE : IsLocallyRegularFieldOn d E I) {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) :
    Continuous (fun p : Ed(d) × Ed(d) ↦ vlasovCharFlow d E τ p t) :=
  PaperLib.Analysis.ODE.continuous_secondOrderFlow_initState hI hE.continuousOn
    hE.exists_bounds_on_compact hτ ht

/-- Measurable phase-space equivalence induced by the characteristic flow of a locally regular
field `E` from `τ` to `t`. -/
noncomputable def vlasovCharFlowEquiv {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I) (hE : IsLocallyRegularFieldOn d E I) {τ t : ℝ} (hτ : τ ∈ I)
    (ht : t ∈ I) : (Ed(d) × Ed(d)) ≃ᵐ (Ed(d) × Ed(d)) :=
  PaperLib.Analysis.ODE.secondOrderFlowEquiv hI hE.continuousOn hE.exists_bounds_on_compact hτ ht

@[simp] lemma vlasovCharFlowEquiv_apply {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I) (hE : IsLocallyRegularFieldOn d E I) {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I)
    (p : Ed(d) × Ed(d)) :
    vlasovCharFlowEquiv hI hE hτ ht p = vlasovCharFlow d E τ p t := by
  unfold vlasovCharFlowEquiv vlasovCharFlow
  exact PaperLib.Analysis.ODE.secondOrderFlowEquiv_apply hI hE.continuousOn
    hE.exists_bounds_on_compact hτ ht p

/-- **Liouville's Theorem on $\mathbb{R}^{2d}$**: for any locally
regular electric field `E` on a convex set `I ⊆ ℝ` and any `τ, t ∈ I`, the phase-space
characteristic flow `vlasovCharFlowEquiv hI hE hτ ht` preserves Lebesgue volume on
`Ed(d) × Ed(d)`. -/
theorem measurePreserving_vlasovCharFlowEquiv {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I) (hE : IsLocallyRegularFieldOn d E I) {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) :
    MeasurePreserving (vlasovCharFlowEquiv hI hE hτ ht) volume volume :=
  PaperLib.Analysis.ODE.measurePreserving_secondOrderFlowEquiv hI hE.continuousOn
    hE.exists_bounds_on_compact hτ ht

end CharacteristicsAndLiouville

/-! ### 3. Field regularity, conservation laws, and field / gradient bounds -/

section ConservationAndFieldBounds

namespace IsClassicalVlasovPoissonOn

variable {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ}

lemma differentiableWithinAt (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I)
    (x v : Ed(d)) :
    DifferentiableWithinAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ)
      (t, x, v) :=
  (h.contDiffOn.differentiableOn one_ne_zero) (t, x, v) ⟨ht, mem_univ _⟩

lemma integrable_init (h : IsClassicalVlasovPoissonOn d f I) :
    Integrable (uncurry (f 0)) volume := h.integrable_uncurry h.zero_mem

/-- Spatial integrability of `vlasovMacroscopicDensity d f t` for $t \in I$ via Fubini. -/
theorem integrable_density (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    Integrable (vlasovMacroscopicDensity d f t) volume := by
  have hp := h.integrable_uncurry ht; rw [Measure.volume_eq_prod] at hp
  simpa only [vlasovMacroscopicDensity_def, uncurry] using hp.integral_prod_left

private lemma integral_abs_density_le (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ}
    (ht : t ∈ I) :
    (∫ x : Ed(d), |vlasovMacroscopicDensity d f t x|) ≤ ∫ q : Ed(d) × Ed(d), |f t q.1 q.2| := by
  have hp := (h.integrable_uncurry ht).norm; rw [Measure.volume_eq_prod] at hp
  have h1 : ∀ x : Ed(d), |vlasovMacroscopicDensity d f t x| ≤ ∫ v : Ed(d), |f t x v| := fun x ↦ by
    rw [vlasovMacroscopicDensity_apply, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun v ↦ Real.norm_eq_abs _))
  have hρ_int : Integrable (fun x : Ed(d) ↦ |vlasovMacroscopicDensity d f t x|) volume :=
    (h.integrable_density ht).norm.congr (ae_of_all _ fun x ↦ Real.norm_eq_abs _)
  have hint_x : Integrable (fun x : Ed(d) ↦ ∫ v : Ed(d), |f t x v|) volume := by
    simpa only [uncurry, Real.norm_eq_abs] using hp.integral_prod_left
  refine (integral_mono hρ_int hint_x h1).trans_eq ?_
  rw [Measure.volume_eq_prod, ← integral_prod (fun q : Ed(d) × Ed(d) ↦ |f t q.1 q.2|)
    (by simpa only [Real.norm_eq_abs, uncurry] using hp)]

/-- Joint phase-space $C^1$ regularity of each fixed-time slice `f t` for $t \in I$. -/
theorem contDiff_slice (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (uncurry (f t)) := by
  rw [← contDiffOn_univ]
  exact h.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, trivial⟩

/-- Continuity of `(x, v) ↦ f t x v` at any $t \in I$. -/
theorem continuous_slice (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    Continuous (uncurry (f t)) := (h.contDiff_slice ht).continuous

/-- Restriction of `IsClassicalVlasovPoissonOn` to convex $J \subseteq I$ with $0 \in J$. -/
theorem mono (h : IsClassicalVlasovPoissonOn d f I) {J : Set ℝ} (hJI : J ⊆ I) (h0 : 0 ∈ J)
    (hJ : Convex ℝ J) : IsClassicalVlasovPoissonOn d f J := by
  refine ⟨h0, hJ, h.contDiffOn.mono (prod_mono_left hJI), h.init_nonneg, h.exists_init_sup,
    fun {_} ht ↦ h.tendsto_cocompact (hJI ht), fun {_} ht ↦ h.integrable_uncurry (hJI ht),
    fun {_} ht ↦ h.integrable_vel (hJI ht), h.continuousOn_l1Norm.mono hJI,
    fun {_} ht ↦ h.contDiff_density (hJI ht), fun x ↦ (h.continuousOn_density x).mono hJI,
    fun {_} hKJ ↦ h.exists_density_bounds (hKJ.trans hJI), fun {t} ht x v hJnt ↦ ?_⟩
  have hInt : I.Nontrivial := hJnt.mono hJI
  have hU_J : UniqueDiffWithinAt ℝ J t := convex_uniqueDiffOn hJ hJnt t ht
  have hU_I : UniqueDiffWithinAt ℝ I t := convex_uniqueDiffOn h.convex hInt t (hJI ht)
  have hF := (h.differentiableWithinAt (hJI ht) x v).hasFDerivWithinAt
  have hm_J : MapsTo (fun s : ℝ ↦ (s, x, v)) J (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) :=
    fun s hs ↦ ⟨hJI hs, mem_univ _⟩
  have hm_I : MapsTo (fun s : ℝ ↦ (s, x, v)) I (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hd_J : HasDerivWithinAt (fun s ↦ f s x v)
      (fderivWithin ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ)
        (t, x, v) (1, 0, 0)) J t := by
    have hc := (hF.comp t ((hasFDerivWithinAt_id (𝕜 := ℝ) t J).prodMk
      (hasFDerivWithinAt_const (𝕜 := ℝ) (x, v) t J)) hm_J).hasDerivWithinAt
    exact hc.congr_deriv (by simp; rfl)
  have hd_I : HasDerivWithinAt (fun s ↦ f s x v)
      (fderivWithin ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ)
        (t, x, v) (1, 0, 0)) I t := by
    have hc := (hF.comp t ((hasFDerivWithinAt_id (𝕜 := ℝ) t I).prodMk
      (hasFDerivWithinAt_const (𝕜 := ℝ) (x, v) t I)) hm_I).hasDerivWithinAt
    exact hc.congr_deriv (by simp; rfl)
  rw [vlasovTransportEvalWithin_apply, hd_J.derivWithin hU_J, ← hd_I.derivWithin hU_I]
  exact h.vlasov_eq_within (hJI ht) x v hInt

private lemma integral_abs_density_sub_le (h : IsClassicalVlasovPoissonOn d f I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    (∫ x : Ed(d), |vlasovMacroscopicDensity d f s x - vlasovMacroscopicDensity d f t x|) ≤
      ∫ q : Ed(d) × Ed(d), |f s q.1 q.2 - f t q.1 q.2| := by
  have hp := ((h.integrable_uncurry hs).sub (h.integrable_uncurry ht)).norm
  rw [Measure.volume_eq_prod] at hp
  have h1 : ∀ x : Ed(d),
      |vlasovMacroscopicDensity d f s x - vlasovMacroscopicDensity d f t x| ≤
        ∫ v : Ed(d), |f s x v - f t x v| := fun x ↦ by
    rw [vlasovMacroscopicDensity_apply, vlasovMacroscopicDensity_apply,
      ← integral_sub (h.integrable_vel hs x) (h.integrable_vel ht x), ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun v ↦ Real.norm_eq_abs _))
  have hρ_int : Integrable (fun x : Ed(d) ↦
      |vlasovMacroscopicDensity d f s x - vlasovMacroscopicDensity d f t x|) volume :=
    ((h.integrable_density hs).sub (h.integrable_density ht)).norm.congr
      (ae_of_all _ fun x ↦ Real.norm_eq_abs _)
  have hint_x : Integrable (fun x : Ed(d) ↦ ∫ v : Ed(d), |f s x v - f t x v|) volume := by
    simpa only [uncurry, Pi.sub_apply, Real.norm_eq_abs] using hp.integral_prod_left
  refine (integral_mono hρ_int hint_x h1).trans_eq ?_
  rw [Measure.volume_eq_prod, ← integral_prod (fun q : Ed(d) × Ed(d) ↦ |f s q.1 q.2 - f t q.1 q.2|)
    (by simpa only [Real.norm_eq_abs, uncurry, Pi.sub_apply] using hp)]

private lemma tendsto_l1_sub_zero (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun s ↦ ∫ q : Ed(d) × Ed(d), |f s q.1 q.2 - f t q.1 q.2|) (𝓝[I] t) (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  have hseq : ∀ n : ℕ, ∃ s ∈ I, dist s t < ((n : ℝ) + 1)⁻¹ ∧
      ε ≤ ∫ q : Ed(d) × Ed(d), |f s q.1 q.2 - f t q.1 q.2| := fun n ↦ by
    obtain ⟨s, hs, hdist, hge⟩ := hex ((n : ℝ) + 1)⁻¹ (by positivity)
    have hnn : 0 ≤ ∫ q : Ed(d) × Ed(d), |f s q.1 q.2 - f t q.1 q.2| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hge
    exact ⟨s, hs, hdist, hge⟩
  choose u huI hu_dist hu_ge using hseq
  have hu_lim : Tendsto u atTop (𝓝 t) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun n hn ↦ (hu_dist n).trans_le (by
      calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        _ = 1 / ((N : ℝ) + 1) := (one_div ((N : ℝ) + 1)).symm
        _ ≤ δ := hN.le)⟩
  have hu : Tendsto u atTop (𝓝[I] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall huI⟩
  have hnorm_lim : Tendsto (fun n ↦ ∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2|) atTop
      (𝓝 (∫ q : Ed(d) × Ed(d), |f t q.1 q.2|)) := (h.continuousOn_l1Norm t ht).tendsto.comp hu
  let G : ℕ → Ed(d) × Ed(d) → ℝ≥0∞ := fun n q ↦
    ENNReal.ofReal (|f (u n) q.1 q.2| + |f t q.1 q.2| - |f (u n) q.1 q.2 - f t q.1 q.2|)
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦
    (((h.continuous_slice (huI n)).abs.add (h.continuous_slice ht).abs).sub
      ((h.continuous_slice (huI n)).sub (h.continuous_slice ht)).abs).measurable.ennreal_ofReal
  have hfatou := lintegral_liminf_le (μ := volume) (u := atTop) hG_meas
  have hpt : ∀ q : Ed(d) × Ed(d),
      liminf (fun n ↦ G n q) atTop = ENNReal.ofReal (2 * |f t q.1 q.2|) := fun q ↦ by
    have hu_prod : Tendsto (fun n ↦ (u n, q)) atTop (𝓝[I ×ˢ univ] (t, q)) := by
      rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
      exact ⟨hu_lim.prodMk tendsto_const_nhds,
        Eventually.of_forall fun n ↦ ⟨huI n, mem_univ _⟩⟩
    have h2 : Tendsto (fun n ↦ f (u n) q.1 q.2) atTop (𝓝 (f t q.1 q.2)) :=
      (h.contDiffOn.continuousOn (t, q) ⟨ht, mem_univ _⟩).tendsto.comp hu_prod
    have hlim : Tendsto (fun n ↦ G n q) atTop (𝓝 (ENNReal.ofReal (2 * |f t q.1 q.2|))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by
        simpa only [sub_self, abs_zero, sub_zero, two_mul] using
          (h2.abs.add (tendsto_const_nhds (x := |f t q.1 q.2|))).sub
            (h2.sub (tendsto_const_nhds (x := f t q.1 q.2))).abs)
    exact hlim.liminf_eq
  have hint_t : Integrable (fun q : Ed(d) × Ed(d) ↦ |f t q.1 q.2|) volume :=
    (h.integrable_uncurry ht).abs
  have hLHS : (∫⁻ q : Ed(d) × Ed(d), ENNReal.ofReal (2 * |f t q.1 q.2|)) =
      ENNReal.ofReal (2 * ∫ q : Ed(d) × Ed(d), |f t q.1 q.2|) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_t.const_mul 2)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
  have hRHS : ∀ n, (∫⁻ q, G n q) = ENNReal.ofReal
      ((∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2|) + (∫ q : Ed(d) × Ed(d), |f t q.1 q.2|) -
        ∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2 - f t q.1 q.2|) := fun n ↦ by
    have hint1 : Integrable (fun q : Ed(d) × Ed(d) ↦ |f (u n) q.1 q.2|) volume :=
      (h.integrable_uncurry (huI n)).abs
    have hint2 : Integrable (fun q : Ed(d) × Ed(d) ↦ |f (u n) q.1 q.2 - f t q.1 q.2|) volume :=
      ((h.integrable_uncurry (huI n)).sub (h.integrable_uncurry ht)).abs
    have hadd_eq : ∫ q : Ed(d) × Ed(d), (|f (u n) q.1 q.2| + |f t q.1 q.2|) -
        |f (u n) q.1 q.2 - f t q.1 q.2| =
        (∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2|) + (∫ q : Ed(d) × Ed(d), |f t q.1 q.2|) -
          ∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2 - f t q.1 q.2| := by
      have hsub := integral_sub (hint1.add hint_t) hint2
      have hadd := integral_add hint1 hint_t
      simpa only [Pi.add_apply] using hsub.trans (congrArg (· - _) hadd)
    rw [← hadd_eq]
    exact (ofReal_integral_eq_lintegral_ofReal ((hint1.add hint_t).sub hint2) (ae_of_all _
      fun q ↦ sub_nonneg.mpr (by
        simpa only [Pi.add_apply, Real.norm_eq_abs] using abs_sub _ _))).symm
  simp_rw [hpt, hLHS, hRHS] at hfatou
  set A : ℝ := 2 * ∫ q : Ed(d) × Ed(d), |f t q.1 q.2|
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm_lim (ε / 2) (half_pos hε)
  have hlim_le : liminf (fun n ↦ ENNReal.ofReal
      ((∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2|) + (∫ q : Ed(d) × Ed(d), |f t q.1 q.2|) -
        ∫ q : Ed(d) × Ed(d), |f (u n) q.1 q.2 - f t q.1 q.2|)) atTop ≤
      ENNReal.ofReal (A - ε / 2) :=
    liminf_le_of_frequently_le' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ENNReal.ofReal_le_ofReal (by
      have hdn := abs_lt.mp (by simpa only [Real.dist_eq] using hN₀ n hn)
      have hge := hu_ge n
      dsimp only [A]; linarith)⟩).frequently
  have hintN : Integrable (fun q : Ed(d) × Ed(d) ↦ |f (u N₀) q.1 q.2|) volume :=
    (h.integrable_uncurry (huI N₀)).abs
  have htri₀ : ∫ q : Ed(d) × Ed(d), |f (u N₀) q.1 q.2 - f t q.1 q.2| ≤
      (∫ q : Ed(d) × Ed(d), |f (u N₀) q.1 q.2|) + ∫ q : Ed(d) × Ed(d), |f t q.1 q.2| := by
    calc ∫ q : Ed(d) × Ed(d), |f (u N₀) q.1 q.2 - f t q.1 q.2|
        ≤ ∫ q : Ed(d) × Ed(d), (|f (u N₀) q.1 q.2| + |f t q.1 q.2|) :=
          integral_mono ((h.integrable_uncurry (huI N₀)).sub (h.integrable_uncurry ht)).abs
            (hintN.add hint_t) fun q ↦ by
              simpa only [Pi.add_apply, Real.norm_eq_abs] using abs_sub _ _
      _ = (∫ q : Ed(d) × Ed(d), |f (u N₀) q.1 q.2|) + ∫ q : Ed(d) × Ed(d), |f t q.1 q.2| :=
          integral_add hintN hint_t
  have hdn₀ := abs_lt.mp (by simpa only [Real.dist_eq] using hN₀ N₀ le_rfl)
  have hge₀ := hu_ge N₀
  have hA_sub_nn : 0 ≤ A - ε / 2 := by dsimp only [A]; linarith
  have hle_real := (ENNReal.ofReal_le_ofReal_iff hA_sub_nn).mp (hfatou.trans hlim_le)
  linarith

private lemma unitBall_pos (d : ℕ) [NeZero d] : 0 < volume.real (ball (0 : Ed(d)) 1) := by
  rw [Measure.real_def, EuclideanSpace.volume_ball]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg : 0 < Real.Gamma (((Fintype.card (Fin d) : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma integrable_smul_newtonianForceKernel_oneD {ρ : Ed(0 + 1) → ℝ}
    (hρ : Integrable ρ volume) (x : Ed(0 + 1)) :
    Integrable (fun z ↦ ρ z • newtonianForceKernel (0 + 1) (x - z)) volume := by
  let c₁ : ℝ := (((0 + 1 : ℕ) : ℝ) * volume.real (ball (0 : Ed(0 + 1)) 1))⁻¹
  have hc₁ : 0 ≤ c₁ := inv_nonneg.mpr (mul_nonneg (by positivity) measureReal_nonneg)
  refine (hρ.abs.const_mul c₁).mono'
    ((hρ.aestronglyMeasurable.smul ((measurable_newtonianForceKernel 1).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)) (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases eq_or_ne (x - z) 0 with h0 | hne
  · rw [h0, newtonianForceKernel_zero, norm_zero]; exact hc₁
  · rw [norm_newtonianForceKernel_of_ne_zero hne,
      show (1 : ℝ) - ((0 + 1 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]

private lemma lipschitz_newtonianField_oneD {ρ : Ed(0 + 1) → ℝ} (hρ_int : Integrable ρ volume)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ z, |ρ z| ≤ M) (x y : Ed(0 + 1)) :
    ‖newtonianField (0 + 1) ρ x - newtonianField (0 + 1) ρ y‖ ≤ M * ‖x - y‖ := by
  let e₀ : Ed(0 + 1) := EuclideanSpace.single 0 (1 : ℝ)
  have heq : ∀ w : Ed(0 + 1), w = w 0 • e₀ := fun w ↦ by ext i; fin_cases i; simp [e₀]
  have hnorm : ∀ w : Ed(0 + 1), ‖w‖ = |w 0| := fun w ↦ by
    conv_lhs => rw [heq w]
    simp [e₀, norm_smul, Real.norm_eq_abs]
  let c₁ : ℝ := (((0 + 1 : ℕ) : ℝ) * volume.real (ball (0 : Ed(0 + 1)) 1))⁻¹
  have hc₁ : 0 ≤ c₁ := inv_nonneg.mpr (mul_nonneg (by positivity) measureReal_nonneg)
  have hK_bd : ∀ w : Ed(0 + 1), ‖newtonianForceKernel (0 + 1) w‖ ≤ c₁ := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hne
    · simp [hc₁]
    · rw [norm_newtonianForceKernel_of_ne_zero hne,
        show (1 : ℝ) - ((0 + 1 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
  have hK_sign : ∀ w : Ed(0 + 1),
      (0 < w 0 → newtonianForceKernel (0 + 1) w = c₁ • e₀) ∧
      (w 0 < 0 → newtonianForceKernel (0 + 1) w = (-c₁) • e₀) := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hw0 : (w 0)⁻¹ • w = e₀ := by
        calc (w 0)⁻¹ • w = (w 0)⁻¹ • (w 0 • e₀) := by nth_rw 2 [heq w]
          _ = e₀ := by rw [smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
      rw [newtonianForceKernel_def, hnorm w, abs_of_pos hw,
        show (-((0 + 1 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one, hw0]
    · have hnw : ‖w‖ = -w 0 := by rw [hnorm w, abs_of_neg hw]
      have hw0 : (-w 0)⁻¹ • w = (-1 : ℝ) • e₀ := by
        calc (-w 0)⁻¹ • w = (-w 0)⁻¹ • (w 0 • e₀) := by nth_rw 2 [heq w]
          _ = (-1 : ℝ) • e₀ := by rw [smul_smul, show (-w 0)⁻¹ * w 0 = -1 by field_simp [hw.ne]]
      rw [newtonianForceKernel_def, hnw, show (-((0 + 1 : ℕ) : ℝ)) = -1 by norm_num,
        Real.rpow_neg_one, hw0, smul_smul, mul_neg_one]
  let m : Ed(0 + 1) := (1 / 2 : ℝ) • (x + y)
  let r : ℝ := ‖x - y‖ / 2
  let S : Set (Ed(0 + 1)) := closedBall m r
  have hout : ∀ z ∉ S,
      newtonianForceKernel (0 + 1) (x - z) = newtonianForceKernel (0 + 1) (y - z) :=
    fun z hz ↦ by
      have hz' : r < ‖z - m‖ := by simpa only [S, mem_closedBall, dist_eq_norm, not_le] using hz
      have hzm : |z 0 - (x 0 + y 0) / 2| = ‖z - m‖ := by
        rw [hnorm (z - m)]; simp only [m, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul, one_div]; ring_nf
      have hr : |x 0 - y 0| / 2 = r := by
        dsimp only [r]; rw [hnorm (x - y)]; simp only [PiLp.sub_apply]
      rw [← hzm, ← hr] at hz'
      by_cases hge : (x 0 + y 0) / 2 ≤ z 0
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hz'
        have hx0 : x 0 - z 0 < 0 := by linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
        have hy0 : y 0 - z 0 < 0 := by linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
        rw [(hK_sign (x - z)).2 hx0, (hK_sign (y - z)).2 hy0]
      · rw [abs_of_neg (sub_neg.mpr (not_le.mp hge))] at hz'
        have hx0 : 0 < x 0 - z 0 := by linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
        have hy0 : 0 < y 0 - z 0 := by linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
        rw [(hK_sign (x - z)).1 hx0, (hK_sign (y - z)).1 hy0]
  have hdiff_eq : newtonianField (0 + 1) ρ x - newtonianField (0 + 1) ρ y =
      ∫ z in S, ρ z • (newtonianForceKernel (0 + 1) (x - z) -
        newtonianForceKernel (0 + 1) (y - z)) := by
    rw [newtonianField_def, newtonianField_def,
      ← integral_sub (integrable_smul_newtonianForceKernel_oneD hρ_int x)
        (integrable_smul_newtonianForceKernel_oneD hρ_int y)]
    simp_rw [← smul_sub]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
    rw [hout z hz, sub_self, smul_zero]
  rw [hdiff_eq]
  have hbd : ∀ z ∈ S, ‖ρ z • (newtonianForceKernel (0 + 1) (x - z) -
      newtonianForceKernel (0 + 1) (y - z))‖ ≤ 2 * c₁ * M := fun z _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ρ z| * ‖newtonianForceKernel (0 + 1) (x - z) - newtonianForceKernel (0 + 1) (y - z)‖
        ≤ M * (c₁ + c₁) := mul_le_mul (hM z)
            ((norm_sub_le _ _).trans (add_le_add (hK_bd _) (hK_bd _))) (norm_nonneg _) hM_nn
      _ = 2 * c₁ * M := by ring
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall m r).measure_lt_top
    hbd).trans_eq ?_
  have hvol : volume.real S = r * volume.real (ball (0 : Ed(0 + 1)) 1) := by
    rw [Measure.real_def, Measure.real_def, EuclideanSpace.volume_closedBall,
      EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.zero_add, pow_one, ENNReal.ofReal_one, ENNReal.toReal_mul,
      one_mul]
    rw [ENNReal.toReal_ofReal (by dsimp only [r]; positivity)]
  have hvol_pos : volume.real (ball (0 : Ed(0 + 1)) 1) ≠ 0 := (unitBall_pos (0 + 1)).ne'
  rw [hvol]; dsimp only [c₁, r]; field_simp [hvol_pos]; ring

/-- Joint space-time continuity of `vlasovSelfField d f` on `I ×ˢ univ` for all `d : ℕ`. -/
theorem continuousOn_vlasovSelfField (h : IsClassicalVlasovPoissonOn d f I) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovSelfField d f p.1 p.2) (I ×ˢ univ) := by
  rcases d with _ | _ | d'
  · exact continuousOn_const.congr fun p _ ↦ Subsingleton.elim (vlasovSelfField 0 f p.1 p.2) 0
  · refine Metric.continuousOn_iff.mpr fun ⟨t, x⟩ ⟨ht, _⟩ ε hε ↦ ?_
    let c₁ : ℝ := (((0 + 1 : ℕ) : ℝ) * volume.real (ball (0 : Ed(0 + 1)) 1))⁻¹
    have hc₁_pos : 0 < c₁ := inv_pos.mpr (mul_pos (by positivity) (unitBall_pos (0 + 1)))
    obtain ⟨M_ρ, _, hM_ρ, _⟩ :=
      h.exists_density_bounds (singleton_subset_iff.mpr ht) isCompact_singleton
    set M := max M_ρ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h.tendsto_l1_sub_zero ht)
      (ε / (2 * c₁)) (by positivity)
    set δ₂ : ℝ := ε / (2 * (M + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (by positivity), fun ⟨s, y⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq] at hdist
    have hst : dist s t < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hxy : ‖y - x‖ < δ₂ := by
      simpa only [dist_eq_norm] using
        (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have htime : ‖vlasovSelfField (0 + 1) f s y - vlasovSelfField (0 + 1) f t y‖ < ε / 2 := by
      rw [vlasovSelfField_apply, vlasovSelfField_apply, newtonianField_def, newtonianField_def,
        ← integral_sub (integrable_smul_newtonianForceKernel_oneD (h.integrable_density hs) y)
          (integrable_smul_newtonianForceKernel_oneD (h.integrable_density ht) y)]
      simp_rw [← sub_smul]
      have hK_bd : ∀ w : Ed(0 + 1), ‖newtonianForceKernel (0 + 1) w‖ ≤ c₁ := fun w ↦ by
        rcases eq_or_ne w 0 with rfl | hne
        · simp [hc₁_pos.le]
        · rw [norm_newtonianForceKernel_of_ne_zero hne,
            show (1 : ℝ) - ((0 + 1 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
      have hbd : ‖∫ z, (vlasovMacroscopicDensity (0 + 1) f s z -
            vlasovMacroscopicDensity (0 + 1) f t z) • newtonianForceKernel (0 + 1) (y - z)‖ ≤
          c₁ * ∫ q : Ed(0 + 1) × Ed(0 + 1), |f s q.1 q.2 - f t q.1 q.2| := by
        calc _ ≤ ∫ z, c₁ * |vlasovMacroscopicDensity (0 + 1) f s z -
              vlasovMacroscopicDensity (0 + 1) f t z| :=
              norm_integral_le_of_norm_le (((h.integrable_density hs).sub
                (h.integrable_density ht)).abs.const_mul c₁) (ae_of_all _ fun z ↦ by
                  rw [norm_smul, Real.norm_eq_abs, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hK_bd _) (abs_nonneg _))
          _ = c₁ * ∫ z, |vlasovMacroscopicDensity (0 + 1) f s z -
                vlasovMacroscopicDensity (0 + 1) f t z| := integral_const_mul _ _
          _ ≤ c₁ * ∫ q : Ed(0 + 1) × Ed(0 + 1), |f s q.1 q.2 - f t q.1 q.2| :=
              mul_le_mul_of_nonneg_left (h.integral_abs_density_sub_le hs ht) hc₁_pos.le
      have hdl := hδ₁ hs hst
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdl
      exact hbd.trans_lt (by
        calc c₁ * ∫ q : Ed(0 + 1) × Ed(0 + 1), |f s q.1 q.2 - f t q.1 q.2| <
              c₁ * (ε / (2 * c₁)) :=
              mul_lt_mul_of_pos_left hdl hc₁_pos
          _ = ε / 2 := by field_simp [hc₁_pos.ne'])
    have hspace : ‖vlasovSelfField (0 + 1) f t y - vlasovSelfField (0 + 1) f t x‖ < ε / 2 :=
      (lipschitz_newtonianField_oneD (h.integrable_density ht) hM_nn
        (fun z ↦ (hM_ρ t (mem_singleton t) z).trans (le_max_left _ _)) y x).trans_lt (by
        calc M * ‖y - x‖ ≤ (M + 1) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (M + 1) * δ₂ := mul_lt_mul_of_pos_left hxy (by positivity)
          _ = ε / 2 := by dsimp only [δ₂]; field_simp [(by positivity : M + 1 ≠ 0)])
    calc dist (vlasovSelfField (0 + 1) f s y) (vlasovSelfField (0 + 1) f t x)
        = ‖vlasovSelfField (0 + 1) f s y - vlasovSelfField (0 + 1) f t x‖ := dist_eq_norm _ _
      _ ≤ ‖vlasovSelfField (0 + 1) f s y - vlasovSelfField (0 + 1) f t y‖ +
          ‖vlasovSelfField (0 + 1) f t y - vlasovSelfField (0 + 1) f t x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add htime hspace
      _ = ε := add_halves ε
  · have hd : 2 ≤ d' + 2 := by omega
    refine Metric.continuousOn_iff.mpr fun ⟨t, x⟩ ⟨ht, _⟩ ε hε ↦ ?_
    obtain ⟨K₀, hK₀I, _, hK₀_comp, _, hK₀_nhds⟩ := exists_compact_convex_nhdsWithin h.convex ht
    obtain ⟨M_ρ, L_ρ, hM_ρ, hL_ρ⟩ := h.exists_density_bounds hK₀I hK₀_comp
    set M := max M_ρ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let C_d : ℝ := 1 + (((d' + 2 : ℕ) : ℝ) * volume.real (ball (0 : Ed(d' + 2)) 1))⁻¹
    have hCd_pos : 0 < C_d := add_pos zero_lt_one
      (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (unitBall_pos (d' + 2))))
    let K_inf : ℝ := C_d * (2 * M) ^ ((((d' + 2 : ℕ) : ℝ) - 1) / (d' + 2 : ℕ)) + 1
    have hKinf_pos : 0 < K_inf := by positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hK₀_nhds
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h.tendsto_l1_sub_zero ht)
      ((ε / (2 * K_inf)) ^ (d' + 2)) (by positivity)
    have ht_cont : ContinuousAt (vlasovSelfField (d' + 2) f t) x :=
      (differentiable_newtonianField hd ((h.contDiff_density ht).differentiable one_ne_zero)
        (h.integrable_density ht) (hM_ρ t (mem_of_mem_nhdsWithin ht hK₀_nhds))
        (hL_ρ t (mem_of_mem_nhdsWithin ht hK₀_nhds)) x).continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp ht_cont (ε / 2) (half_pos hε)
    refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos),
      fun ⟨s, y⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq] at hdist
    have hst0 : dist s t < δ₀ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hst1 : dist s t < δ₁ := (le_max_left _ _).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hxy : dist y x < δ₂ := (le_max_right _ _).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hsK : s ∈ K₀ := hδ₀ ⟨hst0, hs⟩
    have htK : t ∈ K₀ := mem_of_mem_nhdsWithin ht hK₀_nhds
    have htime : ‖vlasovSelfField (d' + 2) f s y - vlasovSelfField (d' + 2) f t y‖ < ε / 2 := by
      let ρd : Ed(d' + 2) → ℝ := fun z ↦
        vlasovMacroscopicDensity (d' + 2) f s z - vlasovMacroscopicDensity (d' + 2) f t z
      have hρd_int : Integrable ρd volume := (h.integrable_density hs).sub (h.integrable_density ht)
      have heq_nf : vlasovSelfField (d' + 2) f s y - vlasovSelfField (d' + 2) f t y =
          newtonianField (d' + 2) ρd y := by
        rw [vlasovSelfField_apply, vlasovSelfField_apply, newtonianField_def, newtonianField_def,
          ← integral_sub (integrable_smul_newtonianForceKernel hd (h.integrable_density hs)
            (hM_ρ s hsK) y)
            (integrable_smul_newtonianForceKernel hd (h.integrable_density ht) (hM_ρ t htK) y)]
        simp_rw [← sub_smul]; rfl
      have hρd_inf_bd : ∀ z, |ρd z| ≤ 2 * M := fun z ↦ by
        calc |ρd z| ≤ |vlasovMacroscopicDensity (d' + 2) f s z| +
              |vlasovMacroscopicDensity (d' + 2) f t z| := abs_sub _ _
          _ ≤ M + M := add_le_add ((hM_ρ s hsK z).trans (le_max_left _ _))
              ((hM_ρ t htK z).trans (le_max_left _ _))
          _ = 2 * M := (two_mul M).symm
      have hinf : MemLp ρd ⊤ volume :=
        memLp_top_of_bound hρd_int.aestronglyMeasurable (2 * M)
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hρd_inf_bd z)
      have hL1 : (eLpNorm ρd 1 volume).toReal ≤
          ∫ q : Ed(d' + 2) × Ed(d' + 2), |f s q.1 q.2 - f t q.1 q.2| := by
        rw [eLpNorm_one_eq_lintegral_eNorm hρd_int.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hρd_int,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (integral_congr_ae (ae_of_all _ fun z ↦ Real.norm_eq_abs _)).le.trans
          (h.integral_abs_density_sub_le hs ht)
      have hLinf : (eLpNorm ρd ⊤ volume).toReal ≤ 2 * M := by
        rw [eLpNorm_exponent_top hρd_int.aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hρd_inf_bd z))).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hd1 : (0 : ℝ) ≤ ((d' + 2 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d' + 2 : ℕ) := Nat.ofNat_le_cast.mpr hd; linarith
      have hnb := (norm_newtonianField_le_L1_mul_Linfty hd (memLp_one_iff_integrable.mpr hρd_int)
        hinf y).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hL1 (by positivity)) hCd_pos.le)
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hLinf (div_nonneg hd1 (Nat.cast_nonneg _)))
          (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
      have hdl := hδ₁ hs hst1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdl
      have hrpow_lt : (∫ q : Ed(d' + 2) × Ed(d' + 2), |f s q.1 q.2 - f t q.1 q.2|) ^
          ((1 : ℝ) / (d' + 2 : ℕ)) < ε / (2 * K_inf) := by
        have hd2_pos : (0 : ℝ) < ((d' + 2 : ℕ) : ℝ) := by positivity
        have hlt := Real.rpow_lt_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hdl
          (div_pos one_pos hd2_pos)
        rwa [← Real.rpow_natCast (ε / (2 * K_inf)) (d' + 2),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hd2_pos.ne',
          Real.rpow_one] at hlt
      rw [heq_nf]
      calc ‖newtonianField (d' + 2) ρd y‖
          ≤ (C_d * (2 * M) ^ ((((d' + 2 : ℕ) : ℝ) - 1) / (d' + 2 : ℕ))) *
              (∫ q : Ed(d' + 2) × Ed(d' + 2), |f s q.1 q.2 - f t q.1 q.2|) ^
                ((1 : ℝ) / (d' + 2 : ℕ)) := by
            dsimp only [C_d] at hnb ⊢; linarith
        _ ≤ K_inf * (∫ q : Ed(d' + 2) × Ed(d' + 2), |f s q.1 q.2 - f t q.1 q.2|) ^
              ((1 : ℝ) / (d' + 2 : ℕ)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_inf]; linarith)
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
        _ < K_inf * (ε / (2 * K_inf)) := mul_lt_mul_of_pos_left hrpow_lt hKinf_pos
        _ = ε / 2 := by field_simp [hKinf_pos.ne']
    have hspace : ‖vlasovSelfField (d' + 2) f t y - vlasovSelfField (d' + 2) f t x‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hδ₂ hxy
    calc dist (vlasovSelfField (d' + 2) f s y) (vlasovSelfField (d' + 2) f t x)
        = ‖vlasovSelfField (d' + 2) f s y - vlasovSelfField (d' + 2) f t x‖ := dist_eq_norm _ _
      _ ≤ ‖vlasovSelfField (d' + 2) f s y - vlasovSelfField (d' + 2) f t y‖ +
          ‖vlasovSelfField (d' + 2) f t y - vlasovSelfField (d' + 2) f t x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add htime hspace
      _ = ε := add_halves ε

private lemma exists_l1_norm_bound_on_compact (h : IsClassicalVlasovPoissonOn d f I)
    {K : Set ℝ} (hKI : K ⊆ I) (hK : IsCompact K) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ s ∈ K, ∫ q : Ed(d) × Ed(d), |f s q.1 q.2| ≤ M₁ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨0, le_rfl, fun _ hs ↦ hs.elim⟩
  · obtain ⟨M₁, hM₁⟩ := (hK.image_of_continuousOn (h.continuousOn_l1Norm.mono hKI)).bddAbove
    have hs₀_nn : 0 ≤ ∫ q : Ed(d) × Ed(d), |f s₀ q.1 q.2| := integral_nonneg fun _ ↦ abs_nonneg _
    exact ⟨M₁, hs₀_nn.trans (hM₁ (mem_image_of_mem _ hs₀)), fun s hs ↦ hM₁ (mem_image_of_mem _ hs)⟩

/-- Compact-time uniform spatial $L^\infty$ bound on `vlasovSelfField d f` over $K \subseteq I$. -/
theorem exists_norm_vlasovSelfField_le_on_compact (h : IsClassicalVlasovPoissonOn d f I)
    {K : Set ℝ} (hKI : K ⊆ I) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ K, ∀ x : Ed(d), ‖vlasovSelfField d f s x‖ ≤ B := by
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := h.exists_l1_norm_bound_on_compact hKI hK
  rcases d with _ | _ | d'
  · exact ⟨0, le_rfl, fun s _ x ↦ by rw [Subsingleton.elim (vlasovSelfField 0 f s x) 0, norm_zero]⟩
  · let c₁ : ℝ := (((0 + 1 : ℕ) : ℝ) * volume.real (ball (0 : Ed(0 + 1)) 1))⁻¹
    have hc₁ : 0 ≤ c₁ := inv_nonneg.mpr (mul_nonneg (by positivity) measureReal_nonneg)
    refine ⟨c₁ * M₁, mul_nonneg hc₁ hM₁_nn, fun s hs x ↦ ?_⟩
    have hsI := hKI hs
    rw [vlasovSelfField_apply, newtonianField_def]
    calc ‖∫ y, vlasovMacroscopicDensity (0 + 1) f s y • newtonianForceKernel (0 + 1) (x - y)‖
        ≤ ∫ y, c₁ * |vlasovMacroscopicDensity (0 + 1) f s y| :=
          norm_integral_le_of_norm_le ((h.integrable_density hsI).abs.const_mul c₁)
            (ae_of_all _ fun y ↦ by
              rw [norm_smul, Real.norm_eq_abs, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rcases eq_or_ne (x - y) 0 with h0 | hne
              · rw [h0, newtonianForceKernel_zero, norm_zero]; exact hc₁
              · rw [norm_newtonianForceKernel_of_ne_zero hne,
                  show (1 : ℝ) - ((0 + 1 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one])
      _ = c₁ * ∫ y, |vlasovMacroscopicDensity (0 + 1) f s y| := integral_const_mul _ _
      _ ≤ c₁ * M₁ :=
          mul_le_mul_of_nonneg_left ((h.integral_abs_density_le hsI).trans (hM₁ s hs)) hc₁
  · have hd : 2 ≤ d' + 2 := by omega
    obtain ⟨M_ρ, _, hM_ρ, _⟩ := h.exists_density_bounds hKI hK
    set M : ℝ := max M_ρ 0; have hM0 : 0 ≤ M := le_max_right M_ρ 0
    let C_d : ℝ := 1 + (((d' + 2 : ℕ) : ℝ) * volume.real (ball (0 : Ed(d' + 2)) 1))⁻¹
    have hCd : 0 ≤ C_d := add_nonneg zero_le_one
      (inv_nonneg.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (unitBall_pos (d' + 2))).le)
    refine ⟨C_d * M₁ ^ ((1 : ℝ) / (d' + 2 : ℕ)) * M ^ ((((d' + 2 : ℕ) : ℝ) - 1) / (d' + 2 : ℕ)),
      mul_nonneg (mul_nonneg hCd (Real.rpow_nonneg hM₁_nn _)) (Real.rpow_nonneg hM0 _),
      fun s hs x ↦ ?_⟩
    have hsI := hKI hs; have hρ_int := h.integrable_density hsI
    have hinf : MemLp (vlasovMacroscopicDensity (d' + 2) f s) ⊤ volume :=
      memLp_top_of_bound hρ_int.aestronglyMeasurable M
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact (hM_ρ s hs y).trans (le_max_left _ _))
    have hL1 : (eLpNorm (vlasovMacroscopicDensity (d' + 2) f s) 1 volume).toReal ≤ M₁ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hρ_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_eq_abs _)).le.trans
        ((h.integral_abs_density_le hsI).trans (hM₁ s hs))
    have hLinf : (eLpNorm (vlasovMacroscopicDensity (d' + 2) f s) ⊤ volume).toReal ≤ M := by
      rw [eLpNorm_exponent_top hρ_int.aestronglyMeasurable]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
        (ae_of_all _ fun y ↦ ?_))).trans_eq (ENNReal.toReal_ofReal hM0)
      rw [Real.norm_eq_abs]; exact (hM_ρ s hs y).trans (le_max_left M_ρ 0)
    have hd1 : (0 : ℝ) ≤ ((d' + 2 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d' + 2 : ℕ) := Nat.ofNat_le_cast.mpr hd; linarith
    refine (norm_newtonianField_le_L1_mul_Linfty hd (memLp_one_iff_integrable.mpr hρ_int)
      hinf x).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hL1 (by positivity)) hCd)
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hLinf (div_nonneg hd1 (Nat.cast_nonneg _)))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))

/-- Spatial differentiability of `vlasovSelfField d f t` for $d \ge 2$ and $t \in I$. -/
theorem differentiable_vlasovSelfField (h : IsClassicalVlasovPoissonOn d f I) (hd : 2 ≤ d)
    {t : ℝ} (ht : t ∈ I) : Differentiable ℝ (vlasovSelfField d f t) := by
  obtain ⟨_, _, hM, hL⟩ :=
    h.exists_density_bounds (singleton_subset_iff.mpr ht) isCompact_singleton
  exact differentiable_newtonianField hd ((h.contDiff_density ht).differentiable one_ne_zero)
    (h.integrable_density ht) (hM t (mem_singleton t)) (hL t (mem_singleton t))

/-- Compact-time uniform spatial Lipschitz bound on `vlasovSelfField d f` over $K \subseteq I$. -/
theorem exists_lipschitz_vlasovSelfField_on_compact (h : IsClassicalVlasovPoissonOn d f I)
    {K : Set ℝ} (hKI : K ⊆ I) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ K, ∀ x y : Ed(d),
      ‖vlasovSelfField d f s x - vlasovSelfField d f s y‖ ≤ L * ‖x - y‖ := by
  rcases d with _ | _ | d'
  · exact ⟨0, le_rfl, fun s _ x y ↦ by
      rw [Subsingleton.elim (vlasovSelfField 0 f s x) 0,
        Subsingleton.elim (vlasovSelfField 0 f s y) 0]; simp⟩
  · obtain ⟨M_ρ, _, hM_ρ, _⟩ := h.exists_density_bounds hKI hK
    set M := max M_ρ 0
    refine ⟨M, le_max_right _ _, fun s hs x y ↦ lipschitz_newtonianField_oneD
      (h.integrable_density (hKI hs)) (le_max_right _ _)
      (fun z ↦ (hM_ρ s hs z).trans (le_max_left _ _)) x y⟩
  · have hd : 2 ≤ d' + 2 := by omega
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := h.exists_l1_norm_bound_on_compact hKI hK
    obtain ⟨M_ρ, L_ρ, hM_ρ, hL_ρ⟩ := h.exists_density_bounds hKI hK
    set M : ℝ := max (max M_ρ L_ρ) 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨C_log, hC_log_pos, hlog⟩ := norm_fderiv_newtonianField_le_log hd
    let B_E : ℝ := C_log * (1 + M₁ + max 0 (Real.log (M / M ^ (((d' + 2 : ℕ) + 1 : ℝ) /
      (d' + 2 : ℕ))))) * M
    have hB_nn : 0 ≤ B_E := mul_nonneg (mul_nonneg hC_log_pos.le
      (add_nonneg (add_nonneg zero_le_one hM₁_nn) (le_max_left 0 _))) hM_pos.le
    refine ⟨B_E, hB_nn, fun s hs x y ↦ ?_⟩
    have hsI := hKI hs
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ h.differentiable_vlasovSelfField hd hsI z)
      (fun z _ ↦ hlog hM₁_nn hM_pos hM_pos ((h.contDiff_density hsI).differentiable one_ne_zero)
        (h.integrable_density hsI) ((h.integral_abs_density_le hsI).trans (hM₁ s hs))
        (fun w ↦ (hM_ρ s hs w).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (fun w ↦ (hL_ρ s hs w).trans ((le_max_right _ _).trans (le_max_left _ _))) z)
      (mem_univ y) (mem_univ x)

/-- The self-consistent field `vlasovSelfField d f` of any classical Vlasov–Poisson solution is
locally regular (`IsLocallyRegularFieldOn`) on `I`. -/
theorem isLocallyRegularFieldOn (h : IsClassicalVlasovPoissonOn d f I) :
    IsLocallyRegularFieldOn d (vlasovSelfField d f) I where
  continuousOn := h.continuousOn_vlasovSelfField
  exists_bounds_on_compact K hKI hK := by
    obtain ⟨B, hB, hBbd⟩ := h.exists_norm_vlasovSelfField_le_on_compact hKI hK
    obtain ⟨L, hL, hLbd⟩ := h.exists_lipschitz_vlasovSelfField_on_compact hKI hK
    exact ⟨B, L, hB, hL, hBbd, hLbd⟩

/-- Spatial characteristic trajectory $\mathcal{X}(\tau, x, v)(s)$ associated to `h`, constructed
via `PaperLib.Analysis.ODE.secondOrderFlow`. -/
noncomputable def charX (_h : IsClassicalVlasovPoissonOn d f I) :
    ℝ → Ed(d) → Ed(d) → ℝ → Ed(d) :=
  vlasovCharX d (vlasovSelfField d f)

/-- Velocity characteristic trajectory $\mathcal{V}(\tau, x, v)(s)$ associated to `h`, constructed
via `PaperLib.Analysis.ODE.secondOrderFlow`. -/
noncomputable def charV (_h : IsClassicalVlasovPoissonOn d f I) :
    ℝ → Ed(d) → Ed(d) → ℝ → Ed(d) :=
  vlasovCharV d (vlasovSelfField d f)

/-- Characteristic ODE satisfaction for `(h.charX τ x v, h.charV τ x v)` on $I$. -/
theorem isVlasovCharacteristicOn_char (h : IsClassicalVlasovPoissonOn d f I) {τ : ℝ} (hτ : τ ∈ I)
    (x v : Ed(d)) :
    IsVlasovCharacteristicOn d (vlasovSelfField d f) I τ x v (h.charX τ x v) (h.charV τ x v) :=
  isVlasovCharacteristicOn_vlasovCharFlow h.convex h.isLocallyRegularFieldOn hτ x v

@[simp] lemma charX_self (h : IsClassicalVlasovPoissonOn d f I) {τ : ℝ} (_hτ : τ ∈ I)
    (x v : Ed(d)) : h.charX τ x v τ = x := vlasovCharX_self d _ τ x v

@[simp] lemma charV_self (h : IsClassicalVlasovPoissonOn d f I) {τ : ℝ} (_hτ : τ ∈ I)
    (x v : Ed(d)) : h.charV τ x v τ = v := vlasovCharV_self d _ τ x v

lemma charX_comp (h : IsClassicalVlasovPoissonOn d f I) {τ t s : ℝ} (hτ : τ ∈ I) (ht : t ∈ I)
    (hs : s ∈ I) (x v : Ed(d)) :
    h.charX t (h.charX τ x v t) (h.charV τ x v t) s = h.charX τ x v s :=
  vlasovCharX_comp h.convex h.isLocallyRegularFieldOn hτ ht hs x v

lemma charV_comp (h : IsClassicalVlasovPoissonOn d f I) {τ t s : ℝ} (hτ : τ ∈ I) (ht : t ∈ I)
    (hs : s ∈ I) (x v : Ed(d)) :
    h.charV t (h.charX τ x v t) (h.charV τ x v t) s = h.charV τ x v s :=
  vlasovCharV_comp h.convex h.isLocallyRegularFieldOn hτ ht hs x v

/-- Measurable phase-space equivalence induced by the characteristic flow from $\tau$ to $t$. -/
noncomputable def charFlowEquiv (h : IsClassicalVlasovPoissonOn d f I) {τ t : ℝ}
    (hτ : τ ∈ I) (ht : t ∈ I) : (Ed(d) × Ed(d)) ≃ᵐ (Ed(d) × Ed(d)) :=
  vlasovCharFlowEquiv h.convex h.isLocallyRegularFieldOn hτ ht

@[simp] lemma charFlowEquiv_apply (h : IsClassicalVlasovPoissonOn d f I) {τ t : ℝ} (hτ : τ ∈ I)
    (ht : t ∈ I) (p : Ed(d) × Ed(d)) :
    h.charFlowEquiv hτ ht p = (h.charX τ p.1 p.2 t, h.charV τ p.1 p.2 t) := by
  unfold charFlowEquiv charX charV vlasovCharX vlasovCharV
  rw [vlasovCharFlowEquiv_apply]

/-- Measure preservation of `charFlowEquiv` on phase space (Liouville's theorem). -/
theorem measurePreserving_charFlowEquiv (h : IsClassicalVlasovPoissonOn d f I) {τ t : ℝ}
    (hτ : τ ∈ I) (ht : t ∈ I) : MeasurePreserving (h.charFlowEquiv hτ ht) volume volume :=
  measurePreserving_vlasovCharFlowEquiv h.convex h.isLocallyRegularFieldOn hτ ht

/-- Constancy of $f$ along characteristics between any $s_1, s_2 \in I$. -/
theorem eq_along_charFlow (h : IsClassicalVlasovPoissonOn d f I) {τ s₁ s₂ : ℝ} (hτ : τ ∈ I)
    (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) (x v : Ed(d)) :
    f s₁ (h.charX τ x v s₁) (h.charV τ x v s₁) = f s₂ (h.charX τ x v s₂) (h.charV τ x v s₂) :=
  eq_along_vlasovCharacteristic h.convex (h.isVlasovCharacteristicOn_char hτ x v)
    (fun _ hs ↦ h.differentiableWithinAt hs _ _) (fun _ hs ↦ h.vlasov_eq_within hs _ _) hs₁ hs₂

/-- Characteristic pullback identity $f(t, x, v) = f(\tau, \mathcal{X}(t, x, v)(\tau),
\mathcal{V}(t, x, v)(\tau))$. -/
theorem eq_at_charFlow (h : IsClassicalVlasovPoissonOn d f I) {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I)
    (x v : Ed(d)) : f t x v = f τ (h.charX t x v τ) (h.charV t x v τ) := by
  simpa only [h.charX_self ht, h.charV_self ht] using h.eq_along_charFlow ht ht hτ x v

/-- Pointwise nonnegativity $f(t, x, v) \ge 0$ propagated along characteristics on $I$. -/
theorem nonneg (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) (x v : Ed(d)) :
    0 ≤ f t x v := by rw [h.eq_at_charFlow h.zero_mem ht]; exact h.init_nonneg _ _

/-- Preservation of any initial $L^\infty$ bound $|f_0(x, v)| \le M_\infty$ for all $t \in I$. -/
theorem abs_le_initial_sup (h : IsClassicalVlasovPoissonOn d f I) {M_inf : ℝ}
    (hM : ∀ x v : Ed(d), |f 0 x v| ≤ M_inf) {t : ℝ} (ht : t ∈ I) (x v : Ed(d)) :
    |f t x v| ≤ M_inf := by rw [h.eq_at_charFlow h.zero_mem ht]; exact hM _ _

/-- Nonnegativity of `vlasovMacroscopicDensity d f t` for $t \in I$. -/
theorem density_nonneg (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    0 ≤ vlasovMacroscopicDensity d f t x := by
  rw [vlasovMacroscopicDensity_apply]; exact integral_nonneg fun v ↦ h.nonneg ht x v

/-- Conservation of total phase-space integral $\iint f(t) = \iint f(0)$ for $t \in I$. -/
theorem integral_uncurry_eq (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    (∫ q : Ed(d) × Ed(d), f t q.1 q.2) = ∫ q : Ed(d) × Ed(d), f 0 q.1 q.2 := by
  rw [show (fun q : Ed(d) × Ed(d) ↦ f t q.1 q.2) =
      (fun q : Ed(d) × Ed(d) ↦ f 0 q.1 q.2) ∘ h.charFlowEquiv ht h.zero_mem by
    ext ⟨x, v⟩
    simp only [Function.comp_apply, charFlowEquiv_apply]
    exact h.eq_at_charFlow h.zero_mem ht x v]
  exact (h.measurePreserving_charFlowEquiv ht h.zero_mem).integral_comp
    (h.charFlowEquiv ht h.zero_mem).measurableEmbedding (fun q ↦ f 0 q.1 q.2)

/-- Conservation of spatial density mass $\int_{\mathbb{R}^d} \rho(t, x)\,dx = \iint f_0$. -/
theorem integral_vlasovMacroscopicDensity_eq (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ}
    (ht : t ∈ I) :
    (∫ x : Ed(d), vlasovMacroscopicDensity d f t x) = ∫ q : Ed(d) × Ed(d), f 0 q.1 q.2 := by
  have hp := h.integrable_uncurry ht; rw [Measure.volume_eq_prod] at hp
  rw [← h.integral_uncurry_eq ht, Measure.volume_eq_prod,
    show (fun q : Ed(d) × Ed(d) ↦ f t q.1 q.2) = uncurry (f t) from rfl, integral_prod _ hp]; rfl

/-- Gauss–Poisson law $\nabla_x \cdot E(t, x) = \rho(t, x)$ for $d \ge 2$ and $t \in I$. -/
theorem div_vlasovSelfField_eq_density (h : IsClassicalVlasovPoissonOn d f I) (hd : 2 ≤ d)
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    ∑ i : Fin d, inner ℝ (fderiv ℝ (vlasovSelfField d f t) x (EuclideanSpace.single i 1))
      (EuclideanSpace.single i 1) = vlasovMacroscopicDensity d f t x := by
  obtain ⟨_, _, hM, hL⟩ :=
    h.exists_density_bounds (singleton_subset_iff.mpr ht) isCompact_singleton
  exact sum_inner_fderiv_newtonianField_eq hd
    ((h.contDiff_density ht).differentiable one_ne_zero)
    (h.integrable_density ht) (hM t (mem_singleton t)) (hL t (mem_singleton t)) x

/-- Borel measurability of `vlasovSelfField d f t` for $t \in I$. -/
theorem measurable_vlasovSelfField (h : IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    Measurable (vlasovSelfField d f t) := by
  rcases d with _ | d'
  · exact measurable_of_subsingleton_codomain _
  · rw [vlasovSelfField_def]
    exact (StronglyMeasurable.integral_prod_right'
      (((h.contDiff_density ht).continuous.measurable.comp measurable_snd).smul
        ((measurable_newtonianForceKernel (d' + 1)).comp
          (measurable_fst.sub measurable_snd))).stronglyMeasurable).measurable

/-- Uniform bounds on $|\rho(t, x)|$ and $\|\nabla_x \rho(t, x)\|$ over $J \subseteq I$ ($d \ge 2$)
imply uniform bounds on $\|E(t, x)\|$ and $\|D_x E(t, x)\|$ via $L^1$ conservation and the
Glassey/Beale–Kato–Majda logarithmic estimate. -/
theorem exists_field_and_fderiv_bound_of_density_bound (h : IsClassicalVlasovPoissonOn d f I)
    (hd : 2 ≤ d) {J : Set ℝ} (hJI : J ⊆ I) {B : ℝ}
    (hρ : ∀ t ∈ J, ∀ x : Ed(d), |vlasovMacroscopicDensity d f t x| ≤ B)
    (hgradρ : ∀ t ∈ J, ∀ x : Ed(d), ‖fderiv ℝ (vlasovMacroscopicDensity d f t) x‖ ≤ B) :
    ∃ B_E : ℝ, 0 ≤ B_E ∧ ∀ t ∈ J,
      (∀ x : Ed(d), ‖vlasovSelfField d f t x‖ ≤ B_E) ∧
      (∀ x : Ed(d), ‖fderiv ℝ (vlasovSelfField d f t) x‖ ≤ B_E) := by
  set M₀ : ℝ := ∫ q : Ed(d) × Ed(d), f 0 q.1 q.2
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun q ↦ h.init_nonneg q.1 q.2
  set M : ℝ := max B 1; have hM1 : 1 ≤ M := le_max_right B 1; have hM0 : 0 < M := by positivity
  let C_E : ℝ := (1 + ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1))⁻¹) *
    M₀ ^ ((1 : ℝ) / d) * M ^ (((d : ℝ) - 1) / d)
  obtain ⟨C_log, hC_log_pos, hlog_bound⟩ := norm_fderiv_newtonianField_le_log hd
  let B_grad : ℝ := C_log * (1 + M₀ + max 0 (Real.log (M / M ^ (((d : ℝ) + 1) / d)))) * M
  have hB_grad_nn : 0 ≤ B_grad :=
    mul_nonneg (mul_nonneg hC_log_pos.le (add_nonneg (add_nonneg zero_le_one hM₀_nn)
      (le_max_left 0 _))) hM0.le
  refine ⟨max C_E B_grad, le_max_of_le_right hB_grad_nn, fun t htJ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have htI := hJI htJ; have hρ_int := h.integrable_density htI
    have hinf : MemLp (vlasovMacroscopicDensity d f t) ⊤ volume :=
      memLp_top_of_bound hρ_int.aestronglyMeasurable M
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact (hρ t htJ y).trans (le_max_left B 1))
    have hL1 : (eLpNorm (vlasovMacroscopicDensity d f t) 1 volume).toReal = M₀ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hρ_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (integral_congr_ae (ae_of_all _ fun y ↦
        Real.norm_of_nonneg (h.density_nonneg htI y))).trans
        (h.integral_vlasovMacroscopicDensity_eq htI)
    have hLinf : (eLpNorm (vlasovMacroscopicDensity d f t) ⊤ volume).toReal ≤ M := by
      rw [eLpNorm_exponent_top hρ_int.aestronglyMeasurable]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
        (ae_of_all _ fun y ↦ ?_))).trans_eq (ENNReal.toReal_ofReal hM0.le)
      rw [Real.norm_eq_abs]; exact (hρ t htJ y).trans (le_max_left B 1)
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
    exact ((norm_newtonianField_le_L1_mul_Linfty hd (memLp_one_iff_integrable.mpr hρ_int)
      hinf x).trans (by
        rw [hL1]; exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hLinf (div_nonneg hd1 (Nat.cast_nonneg _)))
          (by positivity))).trans (le_max_left _ _)
  · have htI := hJI htJ; have hρ_int := h.integrable_density htI
    have hL1_abs : ∫ y : Ed(d), |vlasovMacroscopicDensity d f t y| = M₀ :=
      (integral_congr_ae (ae_of_all _ fun y ↦ abs_of_nonneg (h.density_nonneg htI y))).trans
        (h.integral_vlasovMacroscopicDensity_eq htI)
    exact (hlog_bound hM₀_nn hM0 hM0 ((h.contDiff_density htI).differentiable one_ne_zero)
      hρ_int hL1_abs.le (fun y ↦ (hρ t htJ y).trans (le_max_left B 1))
      (fun y ↦ (hgradρ t htJ y).trans (le_max_left B 1)) x).trans (le_max_right _ _)

end IsClassicalVlasovPoissonOn

end ConservationAndFieldBounds

/-! ### 4. Vacuum well-posedness and non-degenerate witness -/

section VacuumWellPosedness

/-- Vacuum distribution $f \equiv 0$ satisfies `IsClassicalVlasovPoissonOn` on any convex $I$
containing $0$. -/
theorem isClassicalVlasovPoissonOn_zero (d : ℕ) {I : Set ℝ} (h0 : 0 ∈ I) (hI : Convex ℝ I) :
    IsClassicalVlasovPoissonOn d 0 I := by
  have hρ0 : ∀ s : ℝ, vlasovMacroscopicDensity d (0 : ℝ → Ed(d) → Ed(d) → ℝ) s = 0 :=
    fun s ↦ funext (vlasovMacroscopicDensity_zero d s)
  refine ⟨h0, hI, contDiffOn_const, fun _ _ ↦ le_rfl, ⟨0, fun _ _ ↦ by simp⟩,
    fun {_} _ _ ↦ tendsto_const_nhds, fun {_} _ ↦ integrable_zero _ _ _,
    fun {_} _ _ ↦ integrable_zero _ _ _, by simp [continuousOn_const],
    fun {s} _ ↦ by rw [hρ0 s]; exact contDiff_const,
    fun _ ↦ by simp [continuousOn_const],
    fun {_} _ _ ↦ ⟨0, 0, fun _ _ _ ↦ by simp, fun s _ _ ↦ by rw [hρ0 s]; simp⟩,
    fun {t} _ x v _ ↦ vlasovTransportEvalWithin_zero d _ I t x v⟩

/-- Vacuum distribution $f \equiv 0$ is a global classical Vlasov–Poisson solution. -/
theorem isGlobalClassicalVlasovPoisson_zero (d : ℕ) : IsGlobalClassicalVlasovPoisson d 0 :=
  isClassicalVlasovPoissonOn_zero d (mem_Ici.mpr le_rfl) (convex_Ici 0)

/-- Any classical Vlasov–Poisson solution on $I$ with zero initial data vanishes on $I$. -/
theorem eq_zero_of_isClassicalVlasovPoissonOn_init_zero {d : ℕ} {g : ℝ → Ed(d) → Ed(d) → ℝ}
    {I : Set ℝ} (hg : IsClassicalVlasovPoissonOn d g I) (hg0 : ∀ x v, g 0 x v = 0)
    {t : ℝ} (ht : t ∈ I) (x v : Ed(d)) : g t x v = 0 := by
  rw [hg.eq_at_charFlow hg.zero_mem ht, hg0]

/-- **Vacuum global existence and uniqueness (under standard Lean axioms)**: for $f_0 \equiv 0$,
there exists a global classical Vlasov–Poisson solution $f$, and any classical solution $g$ on
$I$ with $g(0) = 0$ agrees with $f$ throughout $I$. -/
theorem exists_unique_global_vlasovPoisson_zero (d : ℕ) :
    IsNonFocusingVlasovData d 0 1 ((d : ℝ) + 1) 0 ∧
    ∃ f : ℝ → Ed(d) → Ed(d) → ℝ, (∀ x v, f 0 x v = 0) ∧ IsGlobalClassicalVlasovPoisson d f ∧
      ∀ (g : ℝ → Ed(d) → Ed(d) → ℝ) (I : Set ℝ), IsClassicalVlasovPoissonOn d g I →
        (∀ x v, g 0 x v = 0) → ∀ t ∈ I, ∀ x v, g t x v = f t x v :=
  ⟨⟨one_pos, lt_add_one (d : ℝ), ⟨contDiff_const, fun _ _ ↦ le_rfl, integrable_zero _ _ _,
    0, 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩,
   0, fun _ _ ↦ rfl, isGlobalClassicalVlasovPoisson_zero d,
   fun _ _ hg hg0 _ ht x v ↦ eq_zero_of_isClassicalVlasovPoissonOn_init_zero hg hg0 ht x v⟩

/- Non-degenerate positive smooth $L^1$ witness for `IsNonFocusingVlasovData 3 0 1 4`. -/
example :
    let f₀ : Ed(3) → Ed(3) → ℝ := fun x v ↦
      (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ))
    (∀ x v, 0 < f₀ x v) ∧ IsNonFocusingVlasovData 3 0 1 4 f₀ := by
  intro f₀
  let φ : Ed(3) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(2 : ℝ))
  have hφ_pos : ∀ w, 0 < φ w := fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hφ_le1 : ∀ w, φ w ≤ 1 := fun w ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖w‖]) (by norm_num)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun w ↦ by positivity
  have hφ_int : Integrable φ volume := by
    have h4 : (finrank ℝ Ed(3) : ℝ) < (4 : ℝ) := by norm_num [finrank_euclideanSpace_fin]
    simpa only [φ, show -(2 : ℝ) = -(4 : ℝ) / 2 by norm_num] using
      integrable_rpow_neg_one_add_norm_sq (E := Ed(3)) (μ := volume) h4
  have hφ_fderiv : ∀ w, ‖fderiv ℝ φ w‖ ≤ 4 * (1 + ‖w‖ ^ 2) ^ (-(2 : ℝ)) := fun w ↦ by
    have hns : HasFDerivAt (fun y : Ed(3) ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add 1 |>.congr_fderiv (by
        ext u; simp [innerSL_apply_apply])
    have hr := Real.hasDerivAt_rpow_const (x := 1 + ‖w‖ ^ 2) (p := -(2 : ℝ))
      (Or.inl (by positivity))
    let c₂ : ℝ := -(2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ))
    have hfd : HasFDerivAt φ (c₂ • ((2 : ℝ) • innerSL ℝ w)) w := by
      have hc := hr.hasFDerivAt.comp w hns
      refine hc.congr_fderiv ?_; ext u
      dsimp only [c₂]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]
      rw [show -(2 : ℝ) - 1 = -(3 : ℝ) by norm_num]; ring
    rw [hfd.fderiv, smul_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    dsimp only [c₂]
    have h1w : (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ)) * ‖w‖ ≤ (1 + ‖w‖ ^ 2) ^ (-(2 : ℝ)) := by
      have hpow : (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ)) * (1 + ‖w‖ ^ 2) = (1 + ‖w‖ ^ 2) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add_one (by positivity)]; norm_num
      have hw_le : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
      exact (mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg (by positivity) _)).trans_eq hpow
    have hcabs : |-(2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ)) * (2 : ℝ)| =
        4 * (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ)) := by
      rw [show -(2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ)) * (2 : ℝ) =
          -(4 * (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ))) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [hcabs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1w (by positivity)
  have hcancel : ∀ w : Ed(3), (1 + ‖w‖ ^ 2) ^ ((4 : ℝ) / 2) * (1 + ‖w‖ ^ 2) ^ (-(2 : ℝ)) = 1 :=
    fun w ↦ by rw [show (4 : ℝ) / 2 = 2 by norm_num, ← Real.rpow_add (by positivity)]; simp
  refine ⟨fun x v ↦ mul_pos (hφ_pos x) (hφ_pos v), ⟨one_pos, by norm_num,
    ⟨(hφ_cd.comp contDiff_fst |>.mul (hφ_cd.comp contDiff_snd)).of_le (by simp),
      fun x v ↦ (mul_pos (hφ_pos x) (hφ_pos v)).le,
      by rw [Measure.volume_eq_prod]; exact hφ_int.mul_prod hφ_int,
      1, 4, 4, fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_⟩⟩⟩
  · rw [show (0 : ℝ) • x - (1 : ℝ) • v = -v by simp, norm_neg,
      abs_of_pos (mul_pos (hφ_pos x) (hφ_pos v))]
    calc (1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * (φ x * φ v)
        = φ x * ((1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * φ v) := by ring
      _ ≤ 1 * 1 := mul_le_mul (hφ_le1 x) (hcancel v).le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · rw [show (0 : ℝ) • x - (1 : ℝ) • v = -v by simp, norm_neg]
    have hf : fderiv ℝ (fun y ↦ f₀ y v) x = φ v • fderiv ℝ φ x := by
      have hfx := (hφ_cd.differentiable (by simp) x).hasFDerivAt.mul_const (φ v)
      rw [hfx.fderiv]
    rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos (hφ_pos v)]
    calc (1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * (φ v * ‖fderiv ℝ φ x‖)
        = ((1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * φ v) * ‖fderiv ℝ φ x‖ := by ring
      _ ≤ 1 * (4 * φ x) := mul_le_mul (hcancel v).le (hφ_fderiv x) (norm_nonneg _) zero_le_one
      _ ≤ 4 * 1 := by linarith [hφ_le1 x]
      _ = 4 := mul_one 4
  · rw [show (0 : ℝ) • x - (1 : ℝ) • v = -v by simp, norm_neg]
    have hf : fderiv ℝ (fun u ↦ f₀ x u) v = φ x • fderiv ℝ φ v := by
      have hfv := (hφ_cd.differentiable (by simp) v).hasFDerivAt.const_mul (φ x)
      rw [hfv.fderiv]
    rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos (hφ_pos x)]
    calc (1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * (φ x * ‖fderiv ℝ φ v‖)
        = φ x * ((1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * ‖fderiv ℝ φ v‖) := by ring
      _ ≤ 1 * ((1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * (4 * φ v)) :=
          mul_le_mul (hφ_le1 x) (mul_le_mul_of_nonneg_left (hφ_fderiv v) (by positivity))
            (by positivity) zero_le_one
      _ = 4 * ((1 + ‖v‖ ^ 2) ^ ((4 : ℝ) / 2) * φ v) := by ring
      _ = 4 := by rw [hcancel v, mul_one]

end VacuumWellPosedness

end PaperLib.Analysis.KineticTransport
