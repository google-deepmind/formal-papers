module

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Analysis.ODE.Bendixson

/-!
# Generalized Liénard Systems, Origin Linearization Dichotomy, and Burton–Graef Limit Cycles

Reusable phase-plane theory for generalized second-order Liénard equations
$\ddot{x} + F(x, \dot{x}) \dot{x} + G(x) = 0$, their first-order planar vector fields, the origin
linearization dichotomy between a conservative harmonic center ($k = 0$) and an unstable focus or
node ($k > 0$), the six-condition Burton–Graef limit-cycle criterion, and the Van der Pol
oscillator, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.IsLienardSecondOrderSolOn`, `PaperLib.Dynamics.IsLienardSecondOrderSol`:
  second-order Liénard trajectory predicates on a time subset `S ⊆ ℝ` and globally on `ℝ`.
* `PaperLib.Dynamics.lienardField`, `PaperLib.Dynamics.shiftedLienardField`,
  `PaperLib.Dynamics.lienardEnergy`: planar Liénard vector fields and mechanical energy.
* `PaperLib.Dynamics.lienardLinearMatrix`, `PaperLib.Dynamics.lienardLinearCLM`,
  `PaperLib.Dynamics.harmonicCenterOrbit`: companion linearization matrix/CLM and closed-form
  harmonic center orbits.
* `PaperLib.Dynamics.IsBurtonGraefLienard`, `PaperLib.Dynamics.vanDerPolDamping`,
  `PaperLib.Dynamics.vanDerPolField`: six-condition Burton–Graef predicate and Van der Pol
  oscillator damping and vector field.

## Main results

* **Generalized Liénard equations & planar phase-plane equivalence**:
  `PaperLib.Dynamics.isLienardSecondOrderSolOn_univ_iff`,
  `PaperLib.Dynamics.lienardField_zero_iff`, `PaperLib.Dynamics.shiftedLienardField_zero`,
  `PaperLib.Dynamics.isIntegralCurveOn_lienardField_iff`,
  `PaperLib.Dynamics.isIntegralCurve_lienardField_iff`,
  `PaperLib.Dynamics.isIntegralCurveOn_prod_lienardField_iff`,
  `PaperLib.Dynamics.isIntegralCurve_prod_lienardField_iff`,
  `PaperLib.Dynamics.isLienardSecondOrderSolOn_iff_exists_isIntegralCurveOn`,
  `PaperLib.Dynamics.isLienardSecondOrderSol_iff_exists_isIntegralCurve`,
  `PaperLib.Dynamics.IsLienardSecondOrderSolOn.of_isIntegralCurveOn`,
  `PaperLib.Dynamics.IsLienardSecondOrderSol.of_isIntegralCurve`,
  `PaperLib.Dynamics.hasDerivWithinAt_lienardEnergy`,
  `PaperLib.Dynamics.hasDerivAt_lienardEnergy`.
* **Origin linearization & center vs. unstable dichotomy**:
  `PaperLib.Dynamics.trace_lienardLinearMatrix`, `PaperLib.Dynamics.det_lienardLinearMatrix`,
  `PaperLib.Dynamics.prodMatrixCLM_lienardLinearMatrix`,
  `PaperLib.Dynamics.hasFDerivAt_shiftedLienardField_zero`,
  `PaperLib.Dynamics.sum_sq_eq_of_hasDerivWithinAt_shiftedLienardField_zero`,
  `PaperLib.Dynamics.sum_sq_eq_of_hasDerivAt_shiftedLienardField_zero`,
  `PaperLib.Dynamics.harmonicCenterOrbit_zero`,
  `PaperLib.Dynamics.periodic_harmonicCenterOrbit`,
  `PaperLib.Dynamics.isIntegralCurve_harmonicCenterOrbit`,
  `PaperLib.Dynamics.eq_harmonicCenterOrbit_of_hasDerivAt`,
  `PaperLib.Dynamics.sum_sq_harmonicCenterOrbit`,
  `PaperLib.Dynamics.isLyapunovStable_shiftedLienardField_zero`,
  `PaperLib.Dynamics.not_isLocallyAsymptoticallyStable_shiftedLienardField_zero`,
  `PaperLib.Dynamics.charpoly_lienardLinearMatrix_zero_eval_eq_zero_iff`,
  `PaperLib.Dynamics.re_eq_zero_of_charpoly_lienardLinearMatrix_zero`,
  `PaperLib.Dynamics.shiftedLienard_damping_zero_neg_iff`,
  `PaperLib.Dynamics.shiftedLienard_damping_zero_neg`,
  `PaperLib.Dynamics.forall_re_pos_charpoly_lienardLinearMatrix`,
  `PaperLib.Dynamics.forall_re_neg_charpoly_lienardLinearMatrix`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStable_shiftedLienardField_of_neg`,
  `PaperLib.Dynamics.not_isLyapunovStable_of_hasFDerivAt_lienardLinearCLM`,
  `PaperLib.Dynamics.not_isLyapunovStable_lienardLinearCLM`,
  `PaperLib.Dynamics.not_isLyapunovStable_shiftedLienardField_of_contDiffAt`.
* **Burton–Graef limit-cycle conditions & Van der Pol oscillator**:
  `PaperLib.Dynamics.IsBurtonGraefLienard.damping_zero_neg`,
  `PaperLib.Dynamics.intervalIntegrable_burtonGraef_damping`,
  `PaperLib.Dynamics.vanDerPolField_eq_shiftedLienardField`,
  `PaperLib.Dynamics.hasFDerivAt_vanDerPolField_zero`,
  `PaperLib.Dynamics.isBurtonGraefLienard_vanDerPol_iff`,
  `PaperLib.Dynamics.isBurtonGraefLienard_rayleighVanDerPol_iff`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStable_vanDerPolField_of_neg`,
  `PaperLib.Dynamics.isLyapunovStable_vanDerPolField_zero`,
  `PaperLib.Dynamics.not_isLyapunovStable_vanDerPolField_of_pos`.

## References

* N. Levinson and O. K. Smith, *A general equation for relaxation oscillations*,
  Duke Math. J. (1942), `doi:10.1215/s0012-7094-42-00928-1`.
* J. R. Graef, *On the generalized Liénard equation with negative damping*,
  J. Differential Equations (1972), `doi:10.1016/0022-0396(72)90004-6`.
* Z. F. Zhang, *Proof of the uniqueness theorem of limit cycles of generalized Liénard equations*,
  Appl. Anal. (1986), `doi:10.1080/00036818608839631`.
* L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001,
  `doi:10.1007/978-1-4613-0003-8`.
* F. Dumortier, J. Llibre, and J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Springer, 2006, `doi:10.1007/978-3-540-32902-2`.
* Y.-Q. Ye and C. Lo, *Theory of Limit Cycles*, American Mathematical Society, 2009,
  `doi:10.1090/mmono/066`.
* Souma Mazumdar, Premashis Kumar, Gautam Gangopadhyay, *Limit Cycle Analysis of 3-D Nonlinear
  systems*, arXiv:2106.06456 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

namespace PaperLib.Dynamics

/-! ### 1. Generalized Scalar & Planar Liénard Equations -/

section LienardSystem

/-- A scalar trajectory `x : ℝ → ℝ` solves the generalized second-order Liénard equation
$\ddot{x} + F(x, \dot{x}) \dot{x} + G(x) = 0$ within a time set `S ⊆ ℝ` if it admits a velocity
profile `v : ℝ → ℝ` with `x' = v` and `v' = -F(x, v) v - G(x)` within `S` at every `t ∈ S`. -/
@[expose]
def IsLienardSecondOrderSolOn (S : Set ℝ) (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (v t) S t) ∧
    ∀ t ∈ S, HasDerivWithinAt v (-F (x t, v t) * v t - G (x t)) S t

theorem isLienardSecondOrderSolOn_def (S : Set ℝ) (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ → ℝ) :
    IsLienardSecondOrderSolOn S F G x =
      (∃ v : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (v t) S t) ∧
        ∀ t ∈ S, HasDerivWithinAt v (-F (x t, v t) * v t - G (x t)) S t) := rfl

@[grind =]
theorem isLienardSecondOrderSolOn_iff {S : Set ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x : ℝ → ℝ} :
    IsLienardSecondOrderSolOn S F G x ↔
      ∃ v : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (v t) S t) ∧
        ∀ t ∈ S, HasDerivWithinAt v (-F (x t, v t) * v t - G (x t)) S t := Iff.rfl

/-- A scalar trajectory `x : ℝ → ℝ` is a global solution of the generalized second-order Liénard
equation $\ddot{x} + F(x, \dot{x}) \dot{x} + G(x) = 0$ on `ℝ` if it admits `v : ℝ → ℝ` with
`HasDerivAt x (v t) t` and `HasDerivAt v (-F (x t, v t) * v t - G (x t)) t` for all `t : ℝ`. -/
@[expose]
def IsLienardSecondOrderSol (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) ∧
    ∀ t, HasDerivAt v (-F (x t, v t) * v t - G (x t)) t

theorem isLienardSecondOrderSol_def (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ → ℝ) :
    IsLienardSecondOrderSol F G x =
      (∃ v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) ∧
        ∀ t, HasDerivAt v (-F (x t, v t) * v t - G (x t)) t) := rfl

@[grind =]
theorem isLienardSecondOrderSol_iff {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x : ℝ → ℝ} :
    IsLienardSecondOrderSol F G x ↔
      ∃ v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) ∧
        ∀ t, HasDerivAt v (-F (x t, v t) * v t - G (x t)) t := Iff.rfl

/-- Solving the second-order Liénard equation within `Set.univ` is equivalent to solving it
globally on `ℝ`. -/
theorem isLienardSecondOrderSolOn_univ_iff {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x : ℝ → ℝ} :
    IsLienardSecondOrderSolOn univ F G x ↔ IsLienardSecondOrderSol F G x := by
  simp only [isLienardSecondOrderSolOn_iff, isLienardSecondOrderSol_iff, mem_univ, forall_const,
    hasDerivWithinAt_univ]

/-- Restriction of a global second-order Liénard solution to any subset `S ⊆ ℝ`. -/
theorem IsLienardSecondOrderSol.on {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsLienardSecondOrderSol F G x) (S : Set ℝ) :
    IsLienardSecondOrderSolOn S F G x := by
  rcases hx with ⟨v, hxv, hv⟩
  exact ⟨v, fun t _ ↦ (hxv t).hasDerivWithinAt, fun t _ ↦ (hv t).hasDerivWithinAt⟩

/-- Monotonicity of `IsLienardSecondOrderSolOn` under restriction to a smaller time domain. -/
theorem IsLienardSecondOrderSolOn.mono {S₁ S₂ : Set ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsLienardSecondOrderSolOn S₂ F G x) (hsub : S₁ ⊆ S₂) :
    IsLienardSecondOrderSolOn S₁ F G x := by
  rcases hx with ⟨v, hxv, hv⟩
  exact ⟨v, fun t ht ↦ (hxv t (hsub ht)).mono hsub, fun t ht ↦ (hv t (hsub ht)).mono hsub⟩

/-- The planar phase-plane Liénard vector field `(x, y) ↦ (y, -F(x, y) y - G(x))` on `ℝ × ℝ`. -/
@[expose]
def lienardField (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -F p * p.2 - G p.1)

theorem lienardField_def (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) :
    lienardField F G = fun p ↦ (p.2, -F p * p.2 - G p.1) := rfl

@[simp, grind =]
theorem lienardField_apply (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (p : ℝ × ℝ) :
    lienardField F G p = (p.2, -F p * p.2 - G p.1) := rfl

theorem lienardField_fst (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (p : ℝ × ℝ) :
    (lienardField F G p).1 = p.2 := rfl

theorem lienardField_snd (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (p : ℝ × ℝ) :
    (lienardField F G p).2 = -F p * p.2 - G p.1 := rfl

/-- The origin `(0, 0)` is an equilibrium of `lienardField F G` if and only if `G 0 = 0`. -/
theorem lienardField_zero_iff {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} :
    lienardField F G (0, 0) = (0, 0) ↔ G 0 = 0 := by
  simp [Prod.ext_iff]

/-- Shifted planar Liénard vector field with linear restoring force `G = id` and damping
`p ↦ F p - k`, corresponding to $\dot{x} = y$, $\dot{y} = k y - x - F(x, y) y$. -/
@[expose]
def shiftedLienardField (k : ℝ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  lienardField (fun p ↦ F p - k) id

theorem shiftedLienardField_def (k : ℝ) (F : ℝ × ℝ → ℝ) :
    shiftedLienardField k F = lienardField (fun p ↦ F p - k) id := rfl

@[simp, grind =]
theorem shiftedLienardField_apply (k : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    shiftedLienardField k F p = (p.2, k * p.2 - p.1 - F p * p.2) := by
  rw [shiftedLienardField_def, lienardField_apply]
  ext <;> [rfl; (dsimp; ring)]

theorem shiftedLienardField_fst (k : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (shiftedLienardField k F p).1 = p.2 := rfl

theorem shiftedLienardField_snd (k : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (shiftedLienardField k F p).2 = k * p.2 - p.1 - F p * p.2 := by
  rw [shiftedLienardField_apply]

/-- For every shift parameter `k` and nonlinear damping `F`, the origin `(0, 0)` is an equilibrium
of `shiftedLienardField k F`. -/
theorem shiftedLienardField_zero (k : ℝ) (F : ℝ × ℝ → ℝ) :
    shiftedLienardField k F (0, 0) = (0, 0) := by
  simp

/-- Coordinatewise characterization of an integral curve `u : ℝ → ℝ × ℝ` of the autonomous planar
vector field `lienardField F G` on a time domain `S ⊆ ℝ`. -/
theorem isIntegralCurveOn_lienardField_iff {S : Set ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    {u : ℝ → ℝ × ℝ} :
    IsIntegralCurveOn u (fun _ ↦ lienardField F G) S ↔
      (∀ t ∈ S, HasDerivWithinAt (fun s ↦ (u s).1) (u t).2 S t) ∧
      ∀ t ∈ S, HasDerivWithinAt (fun s ↦ (u s).2) (-F (u t) * (u t).2 - G (u t).1) S t :=
  ⟨fun hu ↦ ⟨fun t ht ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hu t ht),
    fun t ht ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)⟩,
   fun ⟨h1, h2⟩ t ht ↦ (h1 t ht).prodMk (h2 t ht)⟩

/-- Coordinatewise characterization of a global integral curve `u : ℝ → ℝ × ℝ` of the autonomous
planar vector field `lienardField F G`. -/
theorem isIntegralCurve_lienardField_iff {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {u : ℝ → ℝ × ℝ} :
    IsIntegralCurve u (fun _ ↦ lienardField F G) ↔
      (∀ t, HasDerivAt (fun s ↦ (u s).1) (u t).2 t) ∧
      ∀ t, HasDerivAt (fun s ↦ (u s).2) (-F (u t) * (u t).2 - G (u t).1) t :=
  ⟨fun hu ↦ ⟨fun t ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t),
    fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)⟩,
   fun ⟨h1, h2⟩ t ↦ (h1 t).prodMk (h2 t)⟩

/-- A pair trajectory `t ↦ (x t, v t)` is an integral curve of `lienardField F G` on `S` if and
only if `x' = v` and `v' = -F(x, v) v - G(x)` within `S`. -/
theorem isIntegralCurveOn_prod_lienardField_iff {S : Set ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    {x v : ℝ → ℝ} :
    IsIntegralCurveOn (fun t ↦ (x t, v t)) (fun _ ↦ lienardField F G) S ↔
      (∀ t ∈ S, HasDerivWithinAt x (v t) S t) ∧
      ∀ t ∈ S, HasDerivWithinAt v (-F (x t, v t) * v t - G (x t)) S t :=
  isIntegralCurveOn_lienardField_iff

/-- A pair trajectory `t ↦ (x t, v t)` is a global integral curve of `lienardField F G` if and only
if `x' = v` and `v' = -F(x, v) v - G(x)` everywhere on `ℝ`. -/
theorem isIntegralCurve_prod_lienardField_iff {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x v : ℝ → ℝ} :
    IsIntegralCurve (fun t ↦ (x t, v t)) (fun _ ↦ lienardField F G) ↔
      (∀ t, HasDerivAt x (v t) t) ∧
      ∀ t, HasDerivAt v (-F (x t, v t) * v t - G (x t)) t :=
  isIntegralCurve_lienardField_iff

/-- **First-order phase-plane equivalence on `S`**: `x` solves the second-order Liénard equation
within `S` if and only if `(x, v)` is an integral curve of `lienardField F G` on `S` for some
velocity profile `v : ℝ → ℝ`. -/
theorem isLienardSecondOrderSolOn_iff_exists_isIntegralCurveOn {S : Set ℝ} {F : ℝ × ℝ → ℝ}
    {G : ℝ → ℝ} {x : ℝ → ℝ} :
    IsLienardSecondOrderSolOn S F G x ↔
      ∃ v : ℝ → ℝ, IsIntegralCurveOn (fun t ↦ (x t, v t)) (fun _ ↦ lienardField F G) S :=
  exists_congr fun _ ↦ isIntegralCurveOn_prod_lienardField_iff.symm

/-- **Global first-order phase-plane equivalence**: `x` solves the second-order Liénard equation on
`ℝ` if and only if `(x, v)` is a global integral curve of `lienardField F G` for some velocity
profile `v : ℝ → ℝ`. -/
theorem isLienardSecondOrderSol_iff_exists_isIntegralCurve {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    {x : ℝ → ℝ} :
    IsLienardSecondOrderSol F G x ↔
      ∃ v : ℝ → ℝ, IsIntegralCurve (fun t ↦ (x t, v t)) (fun _ ↦ lienardField F G) :=
  exists_congr fun _ ↦ isIntegralCurve_prod_lienardField_iff.symm

/-- First-coordinate projection of an integral curve of `lienardField F G` on `S` solves the
second-order Liénard equation on `S`. -/
theorem IsLienardSecondOrderSolOn.of_isIntegralCurveOn {S : Set ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    {u : ℝ → ℝ × ℝ} (hu : IsIntegralCurveOn u (fun _ ↦ lienardField F G) S) :
    IsLienardSecondOrderSolOn S F G (fun t ↦ (u t).1) :=
  ⟨fun t ↦ (u t).2, (isIntegralCurveOn_lienardField_iff.mp hu).1,
    (isIntegralCurveOn_lienardField_iff.mp hu).2⟩

/-- First-coordinate projection of a global integral curve of `lienardField F G` solves the
second-order Liénard equation on `ℝ`. -/
theorem IsLienardSecondOrderSol.of_isIntegralCurve {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsIntegralCurve u (fun _ ↦ lienardField F G)) :
    IsLienardSecondOrderSol F G (fun t ↦ (u t).1) :=
  ⟨fun t ↦ (u t).2, (isIntegralCurve_lienardField_iff.mp hu).1,
    (isIntegralCurve_lienardField_iff.mp hu).2⟩

/-- Mechanical energy `(1 / 2) * y ^ 2 + ∫ s in 0..x, G s` of a planar Liénard system with
restoring force `G : ℝ → ℝ`. -/
@[expose]
noncomputable def lienardEnergy (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.2 ^ 2 + ∫ s in (0 : ℝ)..p.1, G s

theorem lienardEnergy_def (G : ℝ → ℝ) (p : ℝ × ℝ) :
    lienardEnergy G p = (1 / 2 : ℝ) * p.2 ^ 2 + ∫ s in (0 : ℝ)..p.1, G s := rfl

@[simp, grind =]
theorem lienardEnergy_apply (G : ℝ → ℝ) (p : ℝ × ℝ) :
    lienardEnergy G p = (1 / 2 : ℝ) * p.2 ^ 2 + ∫ s in (0 : ℝ)..p.1, G s := rfl

/-- **Mechanical energy identity for `lienardField` within a set**: when `G : ℝ → ℝ` is continuous
and a planar curve `u : ℝ → ℝ × ℝ` has derivative `lienardField F G (u t)` within `s` at `t`, the
mechanical energy `r ↦ lienardEnergy G (u r)` has derivative `-F (u t) * (u t).2 ^ 2` within `s` at
`t`. -/
theorem hasDerivWithinAt_lienardEnergy {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {u : ℝ → ℝ × ℝ}
    {s : Set ℝ} {t : ℝ}
    (hG : Continuous G) (hu : HasDerivWithinAt u (lienardField F G (u t)) s t) :
    HasDerivWithinAt (fun r ↦ lienardEnergy G (u r)) (-F (u t) * (u t).2 ^ 2) s t := by
  have hx : HasDerivWithinAt (fun r ↦ (u r).1) (u t).2 s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hy : HasDerivWithinAt (fun r ↦ (u r).2) (-F (u t) * (u t).2 - G (u t).1) s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hkin : HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * (u r).2 ^ 2)
      ((u t).2 * (-F (u t) * (u t).2 - G (u t).1)) s t := by
    have hsq : HasDerivWithinAt (fun r ↦ (u r).2 ^ 2)
        (2 * (u t).2 * (-F (u t) * (u t).2 - G (u t).1)) s t := by
      simpa only [sq] using (hy.fun_mul hy).congr_deriv (by ring)
    exact (hsq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hU' : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, G r) (G (u t).1) (u t).1 :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 (u t).1)
      (hG.stronglyMeasurableAtFilter volume (𝓝 (u t).1)) hG.continuousAt
  have hpot : HasDerivWithinAt (fun r ↦ ∫ x in (0 : ℝ)..(u r).1, G x)
      (G (u t).1 * (u t).2) s t := by
    simpa only [Function.comp_def] using hU'.comp_hasDerivWithinAt t hx
  exact (hkin.add hpot).congr_deriv (by ring)

/-- **Mechanical energy identity for `lienardField`**: when `G : ℝ → ℝ` is continuous and a planar
curve `u : ℝ → ℝ × ℝ` has derivative `lienardField F G (u t)` at `t`, the mechanical energy
`r ↦ lienardEnergy G (u r)` has derivative `-F (u t) * (u t).2 ^ 2` at `t`. -/
theorem hasDerivAt_lienardEnergy {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hG : Continuous G) (hu : HasDerivAt u (lienardField F G (u t)) t) :
    HasDerivAt (fun r ↦ lienardEnergy G (u r)) (-F (u t) * (u t).2 ^ 2) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢
  exact hasDerivWithinAt_lienardEnergy hG hu

end LienardSystem

/-! ### 2. Origin Linearization and Center vs. Unstable Dichotomy -/

section OriginLinearization

/-- Companion Jacobian matrix `[[0, 1], [-1, k]]` at the origin for `shiftedLienardField k F`
when `F (0, 0) = 0`. -/
@[expose]
def lienardLinearMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => k

theorem lienardLinearMatrix_def (k : ℝ) :
    lienardLinearMatrix k =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -1
        | 1, 1 => k := rfl

@[simp, grind =] theorem lienardLinearMatrix_zero_zero (k : ℝ) : lienardLinearMatrix k 0 0 = 0 :=
  rfl

@[simp, grind =] theorem lienardLinearMatrix_zero_one (k : ℝ) : lienardLinearMatrix k 0 1 = 1 :=
  rfl

@[simp, grind =] theorem lienardLinearMatrix_one_zero (k : ℝ) : lienardLinearMatrix k 1 0 = -1 :=
  rfl

@[simp, grind =] theorem lienardLinearMatrix_one_one (k : ℝ) : lienardLinearMatrix k 1 1 = k :=
  rfl

/-- The trace of `lienardLinearMatrix k` equals the origin damping shift `k`. -/
@[simp, grind =]
theorem trace_lienardLinearMatrix (k : ℝ) : (lienardLinearMatrix k).trace = k := by
  rw [Matrix.trace_fin_two]; simp

/-- The determinant of `lienardLinearMatrix k` is identically `1`. -/
@[simp, grind =]
theorem det_lienardLinearMatrix (k : ℝ) : (lienardLinearMatrix k).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Continuous linear map `(u, v) ↦ (v, -u + k v)` representing the linearization of
`shiftedLienardField k F` at `(0, 0)`. -/
@[expose]
def lienardLinearCLM (k : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ) + k • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem lienardLinearCLM_def (k : ℝ) :
    lienardLinearCLM k =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ) + k • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =]
theorem lienardLinearCLM_apply (k : ℝ) (p : ℝ × ℝ) :
    lienardLinearCLM k p = (p.2, -p.1 + k * p.2) := rfl

/-- Identification of `lienardLinearCLM k` with `ODE.prodMatrixCLM (lienardLinearMatrix k)`. -/
theorem prodMatrixCLM_lienardLinearMatrix (k : ℝ) :
    ODE.prodMatrixCLM (lienardLinearMatrix k) = lienardLinearCLM k :=
  ContinuousLinearMap.ext fun p ↦ by simp

/-- **Origin linearization of `shiftedLienardField`**: if `F (0, 0) = 0` and `F` is continuous at
`(0, 0)`, then `shiftedLienardField k F` has Fréchet derivative `lienardLinearCLM k` at `(0, 0)`. -/
theorem hasFDerivAt_shiftedLienardField_zero {k : ℝ} {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hFc : ContinuousAt F (0, 0)) :
    HasFDerivAt (shiftedLienardField k F) (lienardLinearCLM k) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.tendsto_nhds.mp hFc c hc] with p hp
  have hFp : |F p| ≤ c := by simpa only [Real.dist_eq, hF0, sub_zero] using hp.le
  have hdiff : shiftedLienardField k F p - shiftedLienardField k F (0, 0) -
      lienardLinearCLM k (p - (0, 0)) = (0, -F p * p.2) := by
    ext <;> [simp; (simp; ring)]
  rw [hdiff, Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _),
    abs_mul, abs_neg, Prod.mk_zero_zero, sub_zero]
  exact mul_le_mul hFp (le_max_right |p.1| |p.2|) (abs_nonneg p.2) (by linarith)

private lemma hasDerivAt_center_sum_sq {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u (shiftedLienardField 0 (fun _ ↦ 0) (u t)) t) :
    HasDerivAt (fun s ↦ (u s).1 ^ 2 + (u s).2 ^ 2) 0 t := by
  have h1 : HasDerivAt (fun s ↦ (u s).1) (u t).2 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have h2 : HasDerivAt (fun s ↦ (u s).2) (-(u t).1) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', shiftedLienardField_apply,
      zero_mul, zero_sub, sub_zero] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hsq1 : HasDerivAt (fun s ↦ (u s).1 ^ 2) (2 * (u t).1 * (u t).2) t := by
    simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
  have hsq2 : HasDerivAt (fun s ↦ (u s).2 ^ 2) (2 * (u t).2 * (-(u t).1)) t := by
    simpa only [sq] using (h2.fun_mul h2).congr_deriv (by ring)
  exact (hsq1.fun_add hsq2).congr_deriv (by ring)

/-- **Interval energy conservation in the center limit (`k = 0, F = 0`)**: along any curve `u`
solving `u' = shiftedLienardField 0 0 u` within `[0, T]`, `u₁(t)^2 + u₂(t)^2` is constant on
`[0, T]`. -/
theorem sum_sq_eq_of_hasDerivWithinAt_shiftedLienardField_zero {T : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (shiftedLienardField 0 (fun _ ↦ 0) (u t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (u t).1 ^ 2 + (u t).2 ^ 2 = (u 0).1 ^ 2 + (u 0).2 ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · let E : ℝ → ℝ := fun s ↦ (u s).1 ^ 2 + (u s).2 ^ 2
    have hu_cont : ContinuousOn u (Icc 0 t) :=
      (show ContinuousOn u (Icc 0 T) from fun s hs ↦ (hu s hs).continuousWithinAt).mono
        (Icc_subset_Icc_right ht.2)
    have hE_cont : ContinuousOn E (Icc 0 t) :=
      ((continuous_fst.comp_continuousOn hu_cont).pow 2).add
        ((continuous_snd.comp_continuousOn hu_cont).pow 2)
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) ht_pos hE_cont fun s hs ↦
      hasDerivAt_center_sum_sq ((hu s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    rw [sub_zero, eq_div_iff ht_pos.ne', zero_mul] at hslope
    linarith

/-- **Global energy conservation in the center limit (`k = 0, F = 0`)**: along any global solution
`u : ℝ → ℝ × ℝ` of `u' = shiftedLienardField 0 0 u`, `(u t).1 ^ 2 + (u t).2 ^ 2` equals
`(u 0).1 ^ 2 + (u 0).2 ^ 2` for all `t : ℝ`. -/
theorem sum_sq_eq_of_hasDerivAt_shiftedLienardField_zero {u : ℝ → ℝ × ℝ}
    (hu : ∀ t, HasDerivAt u (shiftedLienardField 0 (fun _ ↦ 0) (u t)) t) (t : ℝ) :
    (u t).1 ^ 2 + (u t).2 ^ 2 = (u 0).1 ^ 2 + (u 0).2 ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ (u s).1 ^ 2 + (u s).2 ^ 2
  have hEd : ∀ s, HasDerivAt E 0 s := fun s ↦ hasDerivAt_center_sum_sq (hu s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hEd s).differentiableAt) (fun s ↦ (hEd s).deriv) t 0

/-- Closed-form harmonic center orbit starting at `p₀ : ℝ × ℝ` for the conservative Liénard center
`shiftedLienardField 0 (fun _ ↦ 0)`. -/
@[expose]
noncomputable def harmonicCenterOrbit (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p₀.1 * Real.cos t + p₀.2 * Real.sin t, -p₀.1 * Real.sin t + p₀.2 * Real.cos t)

theorem harmonicCenterOrbit_def (p₀ : ℝ × ℝ) (t : ℝ) :
    harmonicCenterOrbit p₀ t =
      (p₀.1 * Real.cos t + p₀.2 * Real.sin t, -p₀.1 * Real.sin t + p₀.2 * Real.cos t) := rfl

@[simp, grind =]
theorem harmonicCenterOrbit_apply (p₀ : ℝ × ℝ) (t : ℝ) :
    harmonicCenterOrbit p₀ t =
      (p₀.1 * Real.cos t + p₀.2 * Real.sin t, -p₀.1 * Real.sin t + p₀.2 * Real.cos t) := rfl

/-- `harmonicCenterOrbit p₀` passes through `p₀` at `t = 0`. -/
theorem harmonicCenterOrbit_zero (p₀ : ℝ × ℝ) : harmonicCenterOrbit p₀ 0 = p₀ := by
  ext <;> simp

/-- `harmonicCenterOrbit p₀` is `2 * Real.pi`-periodic for every initial state `p₀ : ℝ × ℝ`. -/
theorem periodic_harmonicCenterOrbit (p₀ : ℝ × ℝ) :
    Function.Periodic (harmonicCenterOrbit p₀) (2 * Real.pi) := fun t ↦ by
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `harmonicCenterOrbit p₀` is a global integral curve of `shiftedLienardField 0 (fun _ ↦ 0)`. -/
theorem isIntegralCurve_harmonicCenterOrbit (p₀ : ℝ × ℝ) :
    IsIntegralCurve (harmonicCenterOrbit p₀) (fun _ ↦ shiftedLienardField 0 (fun _ ↦ 0)) := by
  intro t
  have h1 : HasDerivAt (fun s ↦ p₀.1 * Real.cos s + p₀.2 * Real.sin s)
      (-p₀.1 * Real.sin t + p₀.2 * Real.cos t) t :=
    (((Real.hasDerivAt_cos t).const_mul p₀.1).add
      ((Real.hasDerivAt_sin t).const_mul p₀.2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ -p₀.1 * Real.sin s + p₀.2 * Real.cos s)
      (shiftedLienardField 0 (fun _ ↦ 0) (harmonicCenterOrbit p₀ t)).2 t :=
    (((Real.hasDerivAt_sin t).const_mul (-p₀.1)).add
      ((Real.hasDerivAt_cos t).const_mul p₀.2)).congr_deriv
      (by simp only [shiftedLienardField_apply, harmonicCenterOrbit_apply]; ring)
  exact h1.prodMk h2

/-- **Uniqueness of harmonic center trajectories (`k = 0, F = 0`)**: every global solution
`u : ℝ → ℝ × ℝ` of `u' = shiftedLienardField 0 (fun _ ↦ 0) u` coincides with
`harmonicCenterOrbit (u 0)`. -/
theorem eq_harmonicCenterOrbit_of_hasDerivAt {u : ℝ → ℝ × ℝ}
    (hu : ∀ t, HasDerivAt u (shiftedLienardField 0 (fun _ ↦ 0) (u t)) t) (t : ℝ) :
    u t = harmonicCenterOrbit (u 0) t := by
  let α : ℝ → ℝ := fun s ↦ (u s).1 * Real.cos s - (u s).2 * Real.sin s
  let β : ℝ → ℝ := fun s ↦ (u s).1 * Real.sin s + (u s).2 * Real.cos s
  have hαd : ∀ s, HasDerivAt α 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ (u r).1) (u s).2 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    have h2 : HasDerivAt (fun r ↦ (u r).2) (-(u s).1) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', shiftedLienardField_apply,
        zero_mul, zero_sub, sub_zero] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    exact ((h1.mul (Real.hasDerivAt_cos s)).sub
      (h2.mul (Real.hasDerivAt_sin s))).congr_deriv (by ring)
  have hβd : ∀ s, HasDerivAt β 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ (u r).1) (u s).2 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    have h2 : HasDerivAt (fun r ↦ (u r).2) (-(u s).1) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', shiftedLienardField_apply,
        zero_mul, zero_sub, sub_zero] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    exact ((h1.mul (Real.hasDerivAt_sin s)).add
      (h2.mul (Real.hasDerivAt_cos s))).congr_deriv (by ring)
  have hα : (u t).1 * Real.cos t - (u t).2 * Real.sin t = (u 0).1 := by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hαd s).differentiableAt)
      (fun s ↦ (hαd s).deriv) t 0
    simpa [α] using hc
  have hβ : (u t).1 * Real.sin t + (u t).2 * Real.cos t = (u 0).2 := by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hβd s).differentiableAt)
      (fun s ↦ (hβd s).deriv) t 0
    simpa [β] using hc
  ext
  · rw [harmonicCenterOrbit_apply]
    linear_combination Real.cos t * hα + Real.sin t * hβ - (u t).1 * Real.cos_sq_add_sin_sq t
  · rw [harmonicCenterOrbit_apply]
    linear_combination -Real.sin t * hα + Real.cos t * hβ - (u t).2 * Real.cos_sq_add_sin_sq t

/-- Squared Euclidean radius conservation along `harmonicCenterOrbit p₀`. -/
theorem sum_sq_harmonicCenterOrbit (p₀ : ℝ × ℝ) (t : ℝ) :
    (harmonicCenterOrbit p₀ t).1 ^ 2 + (harmonicCenterOrbit p₀ t).2 ^ 2 = p₀.1 ^ 2 + p₀.2 ^ 2 := by
  simpa only [harmonicCenterOrbit_zero] using
    sum_sq_eq_of_hasDerivAt_shiftedLienardField_zero (isIntegralCurve_harmonicCenterOrbit p₀) t

private lemma prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma sum_sq_le_two_mul_prod_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
  have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2, norm_nonneg p]

/-- **Lyapunov stability of the conservative Liénard center (`k = 0, F = 0`)**: the origin `(0, 0)`
is Lyapunov stable for `shiftedLienardField 0 (fun _ ↦ 0)`. -/
theorem isLyapunovStable_shiftedLienardField_zero :
    ODE.IsLyapunovStable (shiftedLienardField 0 (fun _ ↦ 0)) (0, 0) := by
  rw [ODE.isLyapunovStable_iff]
  refine ⟨shiftedLienardField_zero 0 (fun _ ↦ 0), fun ε hε ↦ ⟨ε / 2, half_pos hε, ?_⟩⟩
  intro T _ x hx hinit t ht
  have hx_sol := (ODE.isLocalForwardODESol_iff.mp hx).2.2.2
  have hcons := sum_sq_eq_of_hasDerivWithinAt_shiftedLienardField_zero hx_sol ht
  have h0_norm : ‖x 0‖ < ε / 2 := by rwa [Prod.mk_zero_zero, sub_zero] at hinit
  have hsq_lt : ‖x t‖ ^ 2 < ε ^ 2 := calc
    ‖x t‖ ^ 2 ≤ (x t).1 ^ 2 + (x t).2 ^ 2 := prod_norm_sq_le_sum_sq (x t)
    _ = (x 0).1 ^ 2 + (x 0).2 ^ 2 := hcons
    _ ≤ 2 * ‖x 0‖ ^ 2 := sum_sq_le_two_mul_prod_norm_sq (x 0)
    _ < 2 * (ε / 2) ^ 2 := by nlinarith [norm_nonneg (x 0)]
    _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  have hxt_lt : ‖x t‖ < ε := by nlinarith [norm_nonneg (x t)]
  rwa [Prod.mk_zero_zero, sub_zero]

/-- The conservative center `shiftedLienardField 0 (fun _ ↦ 0)` is not locally asymptotically
stable at `(0, 0)`, since every nonzero `harmonicCenterOrbit` maintains positive constant radius. -/
theorem not_isLocallyAsymptoticallyStable_shiftedLienardField_zero :
    ¬ ODE.IsLocallyAsymptoticallyStable (shiftedLienardField 0 (fun _ ↦ 0)) (0, 0) := by
  intro hlas
  obtain ⟨δ, hδ, hattr⟩ := (ODE.isLocallyAsymptoticallyStable_iff.mp hlas).2
  let p₀ : ℝ × ℝ := (δ / 2, 0)
  have hsol : ODE.IsGlobalForwardODESol (shiftedLienardField 0 (fun _ ↦ 0)) univ
      (harmonicCenterOrbit p₀ 0) (harmonicCenterOrbit p₀) :=
    ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (isIntegralCurve_harmonicCenterOrbit p₀ t).hasDerivWithinAt⟩
  have hp₀_norm : ‖harmonicCenterOrbit p₀ 0 - (0, 0)‖ < δ := by
    rw [harmonicCenterOrbit_zero, Prod.mk_zero_zero, sub_zero]
    change max |δ / 2| |(0 : ℝ)| < δ
    rw [abs_of_pos (half_pos hδ), abs_zero, max_eq_left (half_pos hδ).le]
    exact half_lt_self hδ
  have htend := hattr (harmonicCenterOrbit p₀) hsol hp₀_norm
  have hsq_lim : Tendsto (fun t ↦ (harmonicCenterOrbit p₀ t).1 ^ 2 +
      (harmonicCenterOrbit p₀ t).2 ^ 2) atTop (𝓝 0) := by
    simpa using (((continuous_fst.tendsto (0, 0)).comp htend).pow 2).add
      (((continuous_snd.tendsto (0, 0)).comp htend).pow 2)
  have hconst : (fun t ↦ (harmonicCenterOrbit p₀ t).1 ^ 2 + (harmonicCenterOrbit p₀ t).2 ^ 2) =
      fun _ ↦ (δ / 2) ^ 2 := by
    funext t; rw [sum_sq_harmonicCenterOrbit]; simp [p₀]
  rw [hconst] at hsq_lim
  have heq : (δ / 2) ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hsq_lim
  linarith [sq_pos_of_pos (half_pos hδ)]

/-- The complex eigenvalues of `lienardLinearMatrix 0` are precisely `±Complex.I`. -/
theorem charpoly_lienardLinearMatrix_zero_eval_eq_zero_iff {μ : ℂ} :
    ((lienardLinearMatrix 0).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = Complex.I ∨ μ = -Complex.I := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [lienardLinearMatrix_zero_zero, lienardLinearMatrix_zero_one,
    lienardLinearMatrix_one_zero, lienardLinearMatrix_one_one, add_zero, Complex.ofReal_zero,
    zero_mul, sub_zero, mul_neg, mul_one, sub_neg_eq_add, zero_add, Complex.ofReal_one]
  rw [show μ ^ 2 + 1 = (μ - Complex.I) * (μ + Complex.I) by
    ring_nf; rw [Complex.I_sq]; ring, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Every complex eigenvalue of `lienardLinearMatrix 0` has zero real part. -/
theorem re_eq_zero_of_charpoly_lienardLinearMatrix_zero {μ : ℂ}
    (hμ : ((lienardLinearMatrix 0).map Complex.ofReal).charpoly.eval μ = 0) :
    μ.re = 0 := by
  rcases charpoly_lienardLinearMatrix_zero_eval_eq_zero_iff.mp hμ with rfl | rfl <;> simp

/-- When `F (0, 0) = 0`, the shifted damping `p ↦ F p - k` is strictly negative at the origin if
and only if `0 < k`. -/
theorem shiftedLienard_damping_zero_neg_iff {k : ℝ} {F : ℝ × ℝ → ℝ} (hF0 : F (0, 0) = 0) :
    (fun p ↦ F p - k) (0, 0) < 0 ↔ 0 < k := by
  simp [hF0]

/-- When `F (0, 0) = 0` and `0 < k`, the shifted damping `p ↦ F p - k` satisfies the negative
origin-damping condition `(fun p ↦ F p - k) (0, 0) < 0`. -/
theorem shiftedLienard_damping_zero_neg {k : ℝ} {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hk : 0 < k) :
    (fun p ↦ F p - k) (0, 0) < 0 :=
  (shiftedLienard_damping_zero_neg_iff hF0).mpr hk

/-- **Unstable eigenvalue criterion for `lienardLinearMatrix k`**: every complex root of the
characteristic polynomial of `(lienardLinearMatrix k).map Complex.ofReal` has strictly positive
real part if and only if `0 < k`. -/
theorem forall_re_pos_charpoly_lienardLinearMatrix {k : ℝ} :
    (∀ μ : ℂ, ((lienardLinearMatrix k).map Complex.ofReal).charpoly.eval μ = 0 → 0 < μ.re) ↔
      0 < k := by
  rw [ODE.forall_re_pos_of_charpoly_finTwo_iff, trace_lienardLinearMatrix, det_lienardLinearMatrix]
  simp

/-- **Hurwitz eigenvalue criterion for `lienardLinearMatrix k`**: every complex root of the
characteristic polynomial of `(lienardLinearMatrix k).map Complex.ofReal` has strictly negative
real part if and only if `k < 0`. -/
theorem forall_re_neg_charpoly_lienardLinearMatrix {k : ℝ} :
    (∀ μ : ℂ, ((lienardLinearMatrix k).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ↔
      k < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, trace_lienardLinearMatrix, det_lienardLinearMatrix]
  simp

/-- **Asymptotic stability for positive origin damping (`k < 0`)**: if `k < 0`, `F (0, 0) = 0`, and
`F` is continuous at `(0, 0)`, then `(0, 0)` is locally asymptotically stable for
`shiftedLienardField k F`. -/
theorem isLocallyAsymptoticallyStable_shiftedLienardField_of_neg {k : ℝ} {F : ℝ × ℝ → ℝ}
    (hk : k < 0) (hF0 : F (0, 0) = 0) (hFc : ContinuousAt F (0, 0)) :
    ODE.IsLocallyAsymptoticallyStable (shiftedLienardField k F) (0, 0) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (shiftedLienardField_zero k F)
    (prodMatrixCLM_lienardLinearMatrix k ▸ hasFDerivAt_shiftedLienardField_zero hF0 hFc)
    (by simpa using hk) (by simp)

private def lienardChetaevQuad (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 + k ^ 2) * p.1 ^ 2 - 2 * k * p.1 * p.2 + 2 * p.2 ^ 2

private def lienardChetaevGrad (k : ℝ) (p q : ℝ × ℝ) : ℝ :=
  (2 * (2 + k ^ 2) * p.1 - 2 * k * p.2) * q.1 + (-2 * k * p.1 + 4 * p.2) * q.2

private lemma lienardChetaevQuad_le (k : ℝ) (p : ℝ × ℝ) :
    lienardChetaevQuad k p ≤ (3 + 2 * k ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  dsimp [lienardChetaevQuad]
  nlinarith [sq_nonneg (k * p.1 + p.2), sq_nonneg p.1, sq_nonneg (k * p.2)]

private lemma hasDerivAt_lienardChetaevQuad (k : ℝ) {y : ℝ → ℝ × ℝ} {q : ℝ × ℝ} {t : ℝ}
    (hy : HasDerivAt y q t) :
    HasDerivAt (fun s ↦ lienardChetaevQuad k (y s)) (lienardChetaevGrad k (y t) q) t := by
  have h1 : HasDerivAt (fun s ↦ (y s).1) q.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hy
  have h2 : HasDerivAt (fun s ↦ (y s).2) q.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hy
  have hp1 : HasDerivAt (fun s ↦ (2 + k ^ 2) * (y s).1 ^ 2)
      ((2 + k ^ 2) * (2 * (y t).1 * q.1)) t := by
    have h := ((h1.fun_mul h1).const_mul (2 + k ^ 2)).congr_deriv
      (show (2 + k ^ 2) * (q.1 * (y t).1 + (y t).1 * q.1) =
        (2 + k ^ 2) * (2 * (y t).1 * q.1) by ring)
    simpa only [sq] using h
  have hp12 : HasDerivAt (fun s ↦ 2 * k * (y s).1 * (y s).2)
      (2 * k * (q.1 * (y t).2 + (y t).1 * q.2)) t := by
    simpa only [mul_assoc] using (h1.fun_mul h2).const_mul (2 * k)
  have hp2 : HasDerivAt (fun s ↦ 2 * (y s).2 ^ 2) (4 * (y t).2 * q.2) t := by
    have h := ((h2.fun_mul h2).const_mul 2).congr_deriv
      (show 2 * (q.2 * (y t).2 + (y t).2 * q.2) = 4 * (y t).2 * q.2 by ring)
    simpa only [sq] using h
  exact ((hp1.fun_sub hp12).fun_add hp2).congr_deriv (by dsimp [lienardChetaevGrad]; ring)

private lemma abs_lienardChetaevGrad_le {k : ℝ} (hk : 0 < k) (p r : ℝ × ℝ) :
    |lienardChetaevGrad k p r| ≤ (8 + 2 * k ^ 2 + 4 * k) * ‖p‖ * ‖r‖ := by
  have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
  have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  have hr1 : |r.1| ≤ ‖r‖ := le_max_left _ _
  have hr2 : |r.2| ≤ ‖r‖ := le_max_right _ _
  have hc1 : |2 * (2 + k ^ 2) * p.1 - 2 * k * p.2| ≤ (4 + 2 * k ^ 2 + 2 * k) * ‖p‖ := by
    have htri := abs_sub (2 * (2 + k ^ 2) * p.1) (2 * k * p.2)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (2 + k ^ 2)), abs_mul,
      abs_of_pos (by positivity : 0 < 2 * k)] at htri
    nlinarith [sq_nonneg k]
  have hc2 : |-2 * k * p.1 + 4 * p.2| ≤ (4 + 2 * k) * ‖p‖ := by
    rw [show -2 * k * p.1 + 4 * p.2 = -(2 * k * p.1) + 4 * p.2 by ring]
    have htri := abs_add_le (-(2 * k * p.1)) (4 * p.2)
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * k), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    nlinarith
  have hm1 : |(2 * (2 + k ^ 2) * p.1 - 2 * k * p.2) * r.1| ≤
      (4 + 2 * k ^ 2 + 2 * k) * ‖p‖ * ‖r‖ := by
    rw [abs_mul]
    exact mul_le_mul hc1 hr1 (abs_nonneg r.1) (by positivity)
  have hm2 : |(-2 * k * p.1 + 4 * p.2) * r.2| ≤ (4 + 2 * k) * ‖p‖ * ‖r‖ := by
    rw [abs_mul]
    exact mul_le_mul hc2 hr2 (abs_nonneg r.2) (by positivity)
  dsimp [lienardChetaevGrad]
  linarith [abs_add_le ((2 * (2 + k ^ 2) * p.1 - 2 * k * p.2) * r.1)
    ((-2 * k * p.1 + 4 * p.2) * r.2)]

/-- **Instability of planar equilibria with linearization `lienardLinearCLM k` (`0 < k`)**:
if `f : ℝ × ℝ → ℝ × ℝ` has equilibrium `f (0, 0) = 0`, is locally Lipschitz near `(0, 0)`, and has
Fréchet derivative `lienardLinearCLM k` at `(0, 0)` with `0 < k`, then `(0, 0)` is not Lyapunov
stable for `f`. -/
theorem not_isLyapunovStable_of_hasFDerivAt_lienardLinearCLM {k : ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    (hf0 : f (0, 0) = 0) (hlip : ∃ U ∈ 𝓝 (0, 0), ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f (lienardLinearCLM k) (0, 0)) (hk : 0 < k) :
    ¬ ODE.IsLyapunovStable f (0, 0) := by
  intro hstab
  let B : ℝ := 8 + 2 * k ^ 2 + 4 * k
  have hB : 0 < B := by positivity
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hk hB))
  obtain ⟨U, hU, K, hK⟩ := hlip
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  have hs_norm : ‖((s, 0) : ℝ × ℝ)‖ = s := by
    change max |s| |(0 : ℝ)| = s; rw [abs_of_pos hs, abs_zero, max_eq_left hs.le]
  obtain ⟨y, hy_sol, hy_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall (0 : ℝ × ℝ) ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall_zero_iff, hs_norm]; exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y₀ hy₀ t ht ↦ by
      have hlt := hδ_stab T hT y₀ (by rw [hy₀.apply_zero]; exact hy₀.mono_domain (subset_univ _))
        (by rw [hy₀.apply_zero, Prod.mk_zero_zero, sub_zero, hs_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall_zero_iff]; rw [Prod.mk_zero_zero, sub_zero] at hlt; exact hlt.le)
  have hgrad_lb : ∀ p : ℝ × ℝ, ‖p‖ < ρ →
      k * (p.1 ^ 2 + p.2 ^ 2) ≤ lienardChetaevGrad k p (f p) := fun p hp ↦ by
    let r : ℝ × ℝ := f p - lienardLinearCLM k p
    have hf0' : f (0 : ℝ × ℝ) = 0 := by rwa [← Prod.mk_zero_zero]
    have hr : ‖r‖ ≤ (k / B) * ‖p‖ := by
      simpa only [r, Prod.mk_zero_zero, hf0', sub_zero] using
        hρ_ball (y := p) (by rwa [Prod.mk_zero_zero, dist_zero_right])
    have hrem : -k * (p.1 ^ 2 + p.2 ^ 2) ≤ lienardChetaevGrad k p r := by
      have habs := (abs_le.mp (abs_lienardChetaevGrad_le hk p r)).1
      have hmul : B * ‖p‖ * ‖r‖ ≤ k * ‖p‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hr (mul_nonneg hB.le (norm_nonneg p))).trans_eq
          (by field_simp [hB.ne'])
      nlinarith [prod_norm_sq_le_sum_sq p]
    have hsplit : lienardChetaevGrad k p (f p) =
        2 * k * (p.1 ^ 2 + p.2 ^ 2) + lienardChetaevGrad k p r := by
      rw [show f p = lienardLinearCLM k p + r by simp [r]]
      simp only [lienardChetaevGrad, lienardLinearCLM_apply, Prod.fst_add, Prod.snd_add]; ring
    linarith
  let φ : ℝ → ℝ := fun t ↦ lienardChetaevQuad k (y t)
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun t ht ↦ ((ODE.isGlobalForwardODESol_iff.mp hy_sol).2.2 t ht).continuousWithinAt
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    ((((continuous_fst.comp_continuousOn hy_cont).pow 2).const_mul _).sub
      (((continuous_fst.comp_continuousOn hy_cont).const_mul (2 * k)).mul
        (continuous_snd.comp_continuousOn hy_cont))).add
      (((continuous_snd.comp_continuousOn hy_cont).pow 2).const_mul 2)
  have hφ_deriv : ∀ t > 0, HasDerivAt φ (lienardChetaevGrad k (y t) (f (y t))) t := fun t ht ↦
    hasDerivAt_lienardChetaevQuad k
      (((ODE.isGlobalForwardODESol_iff.mp hy_sol).2.2 t ht.le).hasDerivAt (Ici_mem_nhds ht))
  have hy_ρ : ∀ t ≥ 0, ‖y t‖ < ρ := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hy_ball t ht)).trans_lt hε_ρ
  have hφ_ge_zero : ∀ t > 0, φ 0 ≤ φ t := fun t ht ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun u ↦ lienardChetaevGrad k (y u) (f (y u))) ht (hφ_cont.mono Icc_subset_Ici_self)
      fun u hu ↦ hφ_deriv u hu.1
    have hnn : 0 ≤ lienardChetaevGrad k (y ξ) (f (y ξ)) :=
      (mul_nonneg hk.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        (hgrad_lb (y ξ) (hy_ρ ξ hξ.1.le))
    rw [sub_zero, eq_div_iff ht.ne'] at hslope
    nlinarith
  have hφ0 : φ 0 = (2 + k ^ 2) * s ^ 2 := by
    dsimp [φ, lienardChetaevQuad]; rw [(ODE.isGlobalForwardODESol_iff.mp hy_sol).1]; ring
  have hφ0_pos : 0 < φ 0 := by rw [hφ0]; positivity
  have hC : 0 < 3 + 2 * k ^ 2 := by positivity
  let α : ℝ := k * φ 0 / (3 + 2 * k ^ 2)
  have hα : 0 < α := div_pos (mul_pos hk hφ0_pos) hC
  let T : ℝ := (2 * (3 + 2 * k ^ 2) * ε ^ 2 + 1) / α
  have hT : 0 < T := by positivity
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun u ↦ lienardChetaevGrad k (y u) (f (y u))) hT (hφ_cont.mono Icc_subset_Ici_self)
    fun u hu ↦ hφ_deriv u hu.1
  have hgrad_ξ : α ≤ lienardChetaevGrad k (y ξ) (f (y ξ)) := by
    have hsq_ξ : φ 0 / (3 + 2 * k ^ 2) ≤ (y ξ).1 ^ 2 + (y ξ).2 ^ 2 :=
      (div_le_iff₀ hC).mpr ((hφ_ge_zero ξ hξ.1).trans
        ((lienardChetaevQuad_le k (y ξ)).trans_eq (mul_comm _ _)))
    exact (show α = k * (φ 0 / (3 + 2 * k ^ 2)) by dsimp [α]; ring) ▸
      (mul_le_mul_of_nonneg_left hsq_ξ hk.le).trans (hgrad_lb (y ξ) (hy_ρ ξ hξ.1.le))
  have hφT_gt : 2 * (3 + 2 * k ^ 2) * ε ^ 2 < φ T := by
    have heq : φ T - φ 0 = lienardChetaevGrad k (y ξ) (f (y ξ)) * T := by
      rw [hslope, sub_zero, div_mul_cancel₀ _ hT.ne']
    have hαT : α * T = 2 * (3 + 2 * k ^ 2) * ε ^ 2 + 1 := mul_div_cancel₀ _ hα.ne'
    nlinarith [mul_le_mul_of_nonneg_right hgrad_ξ hT.le]
  have hφT_le : φ T ≤ 2 * (3 + 2 * k ^ 2) * ε ^ 2 := by
    have hnormT : ‖y T‖ ≤ ε := mem_closedBall_zero_iff.mp (hy_ball T hT.le)
    have hsqT : (y T).1 ^ 2 + (y T).2 ^ 2 ≤ 2 * ε ^ 2 :=
      (sum_sq_le_two_mul_prod_norm_sq (y T)).trans (by nlinarith [norm_nonneg (y T)])
    exact (lienardChetaevQuad_le k (y T)).trans
      ((mul_le_mul_of_nonneg_left hsqT hC.le).trans_eq (by ring))
  linarith

/-- **Linearized instability of `lienardLinearCLM k` for `0 < k`**: the origin `(0, 0)` is not
Lyapunov stable for `lienardLinearCLM k` whenever `0 < k`. -/
theorem not_isLyapunovStable_lienardLinearCLM {k : ℝ} (hk : 0 < k) :
    ¬ ODE.IsLyapunovStable (lienardLinearCLM k) (0, 0) :=
  not_isLyapunovStable_of_hasFDerivAt_lienardLinearCLM (map_zero _)
    ⟨univ, univ_mem, ‖lienardLinearCLM k‖₊, (lienardLinearCLM k).lipschitzWith.lipschitzOnWith⟩
    (lienardLinearCLM k).hasFDerivAt hk

/-- **Nonlinear origin instability of `shiftedLienardField k F` for `0 < k`**: if `0 < k`,
`F (0, 0) = 0`, and `F` is `C¹` at `(0, 0)`, then `(0, 0)` is not Lyapunov stable for
`shiftedLienardField k F`. -/
theorem not_isLyapunovStable_shiftedLienardField_of_contDiffAt {k : ℝ} {F : ℝ × ℝ → ℝ}
    (hk : 0 < k) (hF0 : F (0, 0) = 0) (hF : ContDiffAt ℝ 1 F (0, 0)) :
    ¬ ODE.IsLyapunovStable (shiftedLienardField k F) (0, 0) := by
  have hc1 : ContDiffAt ℝ 1 (shiftedLienardField k F) (0, 0) := by
    rw [show shiftedLienardField k F = fun p : ℝ × ℝ ↦ (p.2, k * p.2 - p.1 - F p * p.2) from
      funext (shiftedLienardField_apply k F)]
    exact contDiff_snd.contDiffAt.prodMk
      (((contDiff_const.mul contDiff_snd).sub contDiff_fst).contDiffAt.sub
        (hF.mul contDiff_snd.contDiffAt))
  obtain ⟨K, U, hU, hK⟩ := hc1.exists_lipschitzOnWith
  exact not_isLyapunovStable_of_hasFDerivAt_lienardLinearCLM
    (shiftedLienardField_zero k F) ⟨U, hU, K, hK⟩
    (hasFDerivAt_shiftedLienardField_zero hF0 hF.continuousAt) hk

end OriginLinearization

/-! ### 3. Burton–Graef Limit-Cycle Conditions and the Van der Pol Oscillator -/

section BurtonGraefAndVanDerPol

/-- **Burton–Graef six-condition limit-cycle predicate** for the generalized Liénard equation
$\ddot{x} + F(x, \dot{x}) \dot{x} + G(x) = 0$:
1. restoring sign condition $x G(x) > 0$ for all $|x| > 0$;
2. divergent positive potential $\int_0^{+\infty} G(x)\,dx = +\infty$;
3. divergent negative potential $\int_0^{-\infty} G(x)\,dx = +\infty$;
4. strict negative damping at the origin $F(0, 0) < 0$;
5. uniform outer nonnegativity $F(x, y) \ge 0$ for $|x| \ge x_0 > 0$;
6. uniform inner lower bound $F(x, y) \ge -M$ on $|x| \le x_0$ ($M > 0$) and large outer damping
   integral $\int_{x_0}^{x_1} F(x, \varphi(x))\,dx \ge 10 M x_0$ along every positive decreasing
   test profile $\varphi$ on $[x_0, \infty)$. -/
@[expose]
def IsBurtonGraefLienard (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, |x| > 0 → x * G x > 0) ∧
  Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, G x) Filter.atTop Filter.atTop ∧
  Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, G x) Filter.atBot Filter.atTop ∧
  F (0, 0) < 0 ∧
  ∃ x₀ > 0, (∀ x y : ℝ, |x| ≥ x₀ → F (x, y) ≥ 0) ∧
    ∃ M > 0, (∀ x y : ℝ, |x| ≤ x₀ → F (x, y) ≥ -M) ∧
      ∀ φ : ℝ → ℝ, (∀ x ≥ x₀, 0 < φ x) → AntitoneOn φ (Set.Ici x₀) →
        ∃ x₁ > x₀, ∫ x in x₀..x₁, F (x, φ x) ≥ 10 * M * x₀

theorem isBurtonGraefLienard_def (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) :
    IsBurtonGraefLienard F G =
      ((∀ x : ℝ, |x| > 0 → x * G x > 0) ∧
      Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, G x) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, G x) Filter.atBot Filter.atTop ∧
      F (0, 0) < 0 ∧
      ∃ x₀ > 0, (∀ x y : ℝ, |x| ≥ x₀ → F (x, y) ≥ 0) ∧
        ∃ M > 0, (∀ x y : ℝ, |x| ≤ x₀ → F (x, y) ≥ -M) ∧
          ∀ φ : ℝ → ℝ, (∀ x ≥ x₀, 0 < φ x) → AntitoneOn φ (Set.Ici x₀) →
            ∃ x₁ > x₀, ∫ x in x₀..x₁, F (x, φ x) ≥ 10 * M * x₀) := rfl

@[grind =]
theorem isBurtonGraefLienard_iff {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} :
    IsBurtonGraefLienard F G ↔
      (∀ x : ℝ, |x| > 0 → x * G x > 0) ∧
      Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, G x) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, G x) Filter.atBot Filter.atTop ∧
      F (0, 0) < 0 ∧
      ∃ x₀ > 0, (∀ x y : ℝ, |x| ≥ x₀ → F (x, y) ≥ 0) ∧
        ∃ M > 0, (∀ x y : ℝ, |x| ≤ x₀ → F (x, y) ≥ -M) ∧
          ∀ φ : ℝ → ℝ, (∀ x ≥ x₀, 0 < φ x) → AntitoneOn φ (Set.Ici x₀) →
            ∃ x₁ > x₀, ∫ x in x₀..x₁, F (x, φ x) ≥ 10 * M * x₀ := Iff.rfl

/-- Every Burton–Graef Liénard system satisfies strict negative damping `F (0, 0) < 0` at the
origin. -/
theorem IsBurtonGraefLienard.damping_zero_neg {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (h : IsBurtonGraefLienard F G) : F (0, 0) < 0 :=
  h.2.2.2.1

/-- **Guarded interval integrability for Burton–Graef test profiles**: when `F : ℝ × ℝ → ℝ` is
continuous and `φ : ℝ → ℝ` is positive and antitone on `[x₀, ∞)`, `x ↦ F (x, φ x)` is genuinely
`IntervalIntegrable` on `x₀..x₁` for every `x₁ ≥ x₀`. -/
theorem intervalIntegrable_burtonGraef_damping {F : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {x₀ x₁ : ℝ}
    (hF : Continuous F) (hx : x₀ ≤ x₁) (hφ_pos : ∀ x ≥ x₀, 0 < φ x)
    (hφ_anti : AntitoneOn φ (Ici x₀)) :
    IntervalIntegrable (fun x ↦ F (x, φ x)) volume x₀ x₁ := by
  have hφ_int : IntervalIntegrable φ volume x₀ x₁ :=
    (hφ_anti.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hφ_int ⊢
  have hmeas : AEStronglyMeasurable (fun x ↦ F (x, φ x)) (volume.restrict (Ioc x₀ x₁)) :=
    hF.comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.prodMk hφ_int.aestronglyMeasurable)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := φ x₀)))
    |>.exists_bound_of_continuousOn hF.continuousOn
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun x hx_mem ↦ hC (x, φ x) ⟨⟨hx_mem.1.le, hx_mem.2⟩,
    (hφ_pos x hx_mem.1.le).le, hφ_anti self_mem_Ici hx_mem.1.le hx_mem.1.le⟩

/-- Nonlinear damping coefficient `μ * (x ^ 2 - 1)` of the Van der Pol oscillator. -/
@[expose]
def vanDerPolDamping (μ : ℝ) (p : ℝ × ℝ) : ℝ :=
  μ * (p.1 ^ 2 - 1)

theorem vanDerPolDamping_def (μ : ℝ) :
    vanDerPolDamping μ = fun p ↦ μ * (p.1 ^ 2 - 1) := rfl

@[simp, grind =]
theorem vanDerPolDamping_apply (μ : ℝ) (p : ℝ × ℝ) :
    vanDerPolDamping μ p = μ * (p.1 ^ 2 - 1) := rfl

/-- Planar Van der Pol vector field `(x, y) ↦ (y, -μ (x^2 - 1) y - x)`. -/
@[expose]
def vanDerPolField (μ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  lienardField (vanDerPolDamping μ) id

theorem vanDerPolField_def (μ : ℝ) :
    vanDerPolField μ = lienardField (vanDerPolDamping μ) id := rfl

@[simp, grind =]
theorem vanDerPolField_apply (μ : ℝ) (p : ℝ × ℝ) :
    vanDerPolField μ p = (p.2, -μ * (p.1 ^ 2 - 1) * p.2 - p.1) := by
  rw [vanDerPolField_def, lienardField_apply, vanDerPolDamping_apply]
  ext <;> [rfl; (dsimp; ring)]

/-- Identification of `vanDerPolField μ` with `shiftedLienardField μ (fun p ↦ μ * p.1 ^ 2)`. -/
theorem vanDerPolField_eq_shiftedLienardField (μ : ℝ) :
    vanDerPolField μ = shiftedLienardField μ (fun p ↦ μ * p.1 ^ 2) := by
  funext p; ext <;> [simp; (simp; ring)]

/-- Linearization of `vanDerPolField μ` at the origin `(0, 0)`. -/
theorem hasFDerivAt_vanDerPolField_zero (μ : ℝ) :
    HasFDerivAt (vanDerPolField μ) (lienardLinearCLM μ) (0, 0) := by
  rw [vanDerPolField_eq_shiftedLienardField]
  exact hasFDerivAt_shiftedLienardField_zero (by simp) (by fun_prop)

private lemma intervalIntegral_id_zero (b : ℝ) :
    (∫ x in (0 : ℝ)..b, (id x : ℝ)) = b ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (id x) x := fun x _ ↦
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by rw [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 b)]
  ring

private lemma intervalIntegral_vanDerPol_one_four (μ : ℝ) :
    (∫ x in (1 : ℝ)..4, μ * (x ^ 2 - 1)) = 18 * μ := by
  have hd : ∀ x ∈ uIcc (1 : ℝ) 4,
      HasDerivAt (fun u : ℝ ↦ μ * (u ^ 3 / 3 - u)) (μ * (x ^ 2 - 1)) x := fun x _ ↦ by
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    exact ((h3.sub (hasDerivAt_id x)).const_mul μ).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ μ * (x ^ 2 - 1)) volume 1 4 :=
    (continuous_const.mul ((continuous_pow 2).sub continuous_const)).intervalIntegrable 1 4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- **Rayleigh–Van der Pol Burton–Graef characterization**: for any nonnegative velocity-damping
weight `0 ≤ ν`, the damping `F(x, y) = μ (x^2 + ν y^2 - 1)` with linear restoring force `G = id`
satisfies `IsBurtonGraefLienard` if and only if `0 < μ`. -/
theorem isBurtonGraefLienard_rayleighVanDerPol_iff {μ ν : ℝ} (hν : 0 ≤ ν) :
    IsBurtonGraefLienard (fun p ↦ μ * (p.1 ^ 2 + ν * p.2 ^ 2 - 1)) id ↔ 0 < μ := by
  constructor
  · intro h
    have h0 := h.damping_zero_neg
    dsimp at h0
    linarith
  · intro hμ
    rw [isBurtonGraefLienard_iff]
    have htop : Tendsto (fun b : ℝ ↦ b ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    refine ⟨fun x hx ↦ mul_self_pos.mpr (abs_pos.mp hx),
      by simpa only [intervalIntegral_id_zero] using htop,
      by simpa only [intervalIntegral_id_zero] using
        (htop.comp tendsto_neg_atBot_atTop).congr fun b ↦ by dsimp; ring,
      by dsimp; linarith,
      1, zero_lt_one, fun x y hx ↦ ?_, μ, hμ, fun x y _ ↦ ?_, fun φ hφ_pos hφ_anti ↦ ⟨4,
        by norm_num, ?_⟩⟩
    · have hx2 : 1 ≤ x ^ 2 := by
        have hsq := sq_le_sq.mpr (by rwa [abs_one] : |(1 : ℝ)| ≤ |x|)
        linarith
      exact mul_nonneg hμ.le (by nlinarith [sq_nonneg y])
    · nlinarith [sq_nonneg x, mul_nonneg hν (sq_nonneg y)]
    · have hint_rhs : IntervalIntegrable
          (fun x ↦ μ * (x ^ 2 + ν * (φ x) ^ 2 - 1)) volume 1 4 :=
        intervalIntegrable_burtonGraef_damping
          (F := fun p : ℝ × ℝ ↦ μ * (p.1 ^ 2 + ν * p.2 ^ 2 - 1)) (by fun_prop)
          (by norm_num) hφ_pos hφ_anti
      have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ μ * (x ^ 2 - 1)) volume 1 4 :=
        (continuous_const.mul ((continuous_pow 2).sub continuous_const)).intervalIntegrable 1 4
      have hmono : (∫ x in (1 : ℝ)..4, μ * (x ^ 2 - 1)) ≤
          ∫ x in (1 : ℝ)..4, μ * (x ^ 2 + ν * (φ x) ^ 2 - 1) :=
        intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs fun x _ ↦ by
          nlinarith [mul_nonneg hμ.le (mul_nonneg hν (sq_nonneg (φ x)))]
      rw [intervalIntegral_vanDerPol_one_four] at hmono
      linarith

/-- **Van der Pol Burton–Graef characterization**: the Van der Pol system `(vanDerPolDamping μ, id)`
satisfies all six Burton–Graef limit-cycle conditions if and only if `0 < μ`. -/
theorem isBurtonGraefLienard_vanDerPol_iff {μ : ℝ} :
    IsBurtonGraefLienard (vanDerPolDamping μ) id ↔ 0 < μ := by
  simpa only [vanDerPolDamping_def, zero_mul, add_zero] using
    isBurtonGraefLienard_rayleighVanDerPol_iff (μ := μ) (ν := 0) le_rfl

/-- For `μ < 0`, the origin `(0, 0)` is locally asymptotically stable for `vanDerPolField μ`. -/
theorem isLocallyAsymptoticallyStable_vanDerPolField_of_neg {μ : ℝ} (hμ : μ < 0) :
    ODE.IsLocallyAsymptoticallyStable (vanDerPolField μ) (0, 0) := by
  rw [vanDerPolField_eq_shiftedLienardField]
  exact isLocallyAsymptoticallyStable_shiftedLienardField_of_neg hμ (by simp) (by fun_prop)

/-- At `μ = 0`, `vanDerPolField 0` reduces to the conservative harmonic center and `(0, 0)` is
Lyapunov stable. -/
theorem isLyapunovStable_vanDerPolField_zero :
    ODE.IsLyapunovStable (vanDerPolField 0) (0, 0) := by
  rw [vanDerPolField_eq_shiftedLienardField]
  simpa only [zero_mul] using isLyapunovStable_shiftedLienardField_zero

/-- For `0 < μ` (the Burton–Graef limit-cycle regime), the origin `(0, 0)` is not Lyapunov stable
for `vanDerPolField μ`. -/
theorem not_isLyapunovStable_vanDerPolField_of_pos {μ : ℝ} (hμ : 0 < μ) :
    ¬ ODE.IsLyapunovStable (vanDerPolField μ) (0, 0) := by
  rw [vanDerPolField_eq_shiftedLienardField]
  exact not_isLyapunovStable_shiftedLienardField_of_contDiffAt hμ (by simp)
    (contDiff_const.mul (contDiff_fst.pow 2)).contDiffAt

end BurtonGraefAndVanDerPol

end PaperLib.Dynamics

end
