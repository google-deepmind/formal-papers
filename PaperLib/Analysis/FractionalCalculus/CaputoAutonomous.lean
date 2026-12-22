module

public import PaperLib.Analysis.FractionalCalculus.MatignonStability

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Autonomous Caputo Fractional Differential Systems, Stability, and Lyapunov Inequalities

Develops autonomous Caputo fractional differential systems of order $q \in (0, 1)$ anchored at
$t = 0$ on real normed, Banach, and Hilbert spaces:

1. **Trajectory and stability predicates**: `ODE.IsCaputoLocalSol`, `ODE.IsCaputoGlobalSol`,
   `ODE.IsCaputoLyapunovStable`, and `ODE.IsCaputoLocallyAsymptoticallyStable`, with basic
   regularity projections, constant-equilibrium trajectories, continuous linear conjugation
   invariance (`≃L[ℝ]`), translation to the origin, and coordinatewise Euclidean forms.
2. **Caputo–Volterra equivalence and Lipschitz uniqueness**:
   `MeasureTheory.riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv`,
   `ODE.IsCaputoLocalSol.eq_add_riemannLiouvilleIntegral`,
   `ODE.IsCaputoGlobalSol.eq_add_riemannLiouvilleIntegral`,
   `ODE.eqOn_Icc_of_isCaputoLocalSol_of_lipschitzOn`, and
   `ODE.eqOn_Ici_of_isCaputoGlobalSol_of_locallyLipschitz` via the weakly singular fractional
   Gronwall inequality.
3. **Quadratic Caputo Lyapunov inequality and energy stability**:
   `MeasureTheory.caputoDeriv_norm_sq_le_of_differentiableAt`,
   `MeasureTheory.caputoDeriv_sq_le_of_differentiableAt`,
   `ODE.IsCaputoLocalSol.norm_sq_le_of_inner_nonpos`,
   `ODE.IsCaputoLocalSol.norm_sq_le_of_inner_le`,
   `ODE.isCaputoLyapunovStable_of_inner_nonpos`,
   `ODE.weightedEuclideanEquiv`, `ODE.IsCaputoLocalSol.weighted_sq_le_of_nonpos`,
   `ODE.IsCaputoLocalSol.weighted_sq_le_mul_mittagLeffler`, and
   `ODE.isCaputoLyapunovStable_of_weighted_sq_lyapunov`.

## Main declarations

- `ODE.IsCaputoLocalSol`, `ODE.IsCaputoGlobalSol`: local on $[0, T]$ and global on $[0, \infty)$
  strong solutions of ${}^C D_{0^+}^q y(t) = f(y(t))$.
- `ODE.IsCaputoLyapunovStable`, `ODE.IsCaputoLocallyAsymptoticallyStable`: Lyapunov and local
  asymptotic stability definitions and invariance under `≃L[ℝ]` and translation.
- `ODE.eqOn_Icc_of_isCaputoLocalSol_of_lipschitzOn`,
  `ODE.eqOn_Ici_of_isCaputoGlobalSol_of_locallyLipschitz`: uniqueness under Lipschitz bounds.
- `MeasureTheory.riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv`,
  `MeasureTheory.caputoDeriv_norm_sq_le_of_differentiableAt`,
  `MeasureTheory.caputoDeriv_sq_le_of_differentiableAt`: integrability of
  $I_{a^+}^q ({}^C D_{a^+}^q u)$ and quadratic Caputo differentiation inequality
  ${}^C D_{a^+}^q (\lVert u \rVert^2)(t) \le 2 \langle u(t), {}^C D_{a^+}^q u(t) \rangle$.
- `ODE.isCaputoLyapunovStable_of_inner_nonpos`, `ODE.weightedEuclideanEquiv`,
  `ODE.isCaputoLyapunovStable_of_weighted_sq_lyapunov`: Euclidean and coordinate-weighted
  quadratic Lyapunov stability and Mittag-Leffler growth bounds.

## References

* Gheorghe Ivan, *A general method for stability controllability in the theory of
  fractional-order differential systems*, arXiv:2210.12751 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### 1. Solution and Stability Definitions for Autonomous Caputo Systems -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory `y : ℝ → E` is a local strong Caputo solution of order `q` for `f : E → E` on
`[0, T]` if `0 ≤ T`, `y` is continuous on `[0, T]`, differentiable on `(0, T)` with Bochner
integrable derivative on `(0, T)`, `(1 - q)`-Riemann–Liouville integrable derivative at every
`t ∈ (0, T)`, and satisfies `caputoDeriv q 0 y t = f (y t)` on `(0, T)`. -/
def IsCaputoLocalSol (q : ℝ) (f : E → E) (T : ℝ) (y : ℝ → E) : Prop :=
  0 ≤ T ∧
    ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t) ∧
    IntegrableOn (deriv y) (Ioo 0 T) ∧
    (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t) ∧
    ∀ t ∈ Ioo 0 T, caputoDeriv q 0 y t = f (y t)

/-- Definitional unfolding of `ODE.IsCaputoLocalSol`. -/
lemma isCaputoLocalSol_def (q : ℝ) (f : E → E) (T : ℝ) (y : ℝ → E) :
    IsCaputoLocalSol q f T y = (0 ≤ T ∧ ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t) ∧ IntegrableOn (deriv y) (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t) ∧
      ∀ t ∈ Ioo 0 T, caputoDeriv q 0 y t = f (y t)) := by rfl

/-- Characterization of `ODE.IsCaputoLocalSol`. -/
@[simp, grind =] theorem isCaputoLocalSol_iff {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E} :
    IsCaputoLocalSol q f T y ↔ 0 ≤ T ∧ ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t) ∧ IntegrableOn (deriv y) (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t) ∧
      ∀ t ∈ Ioo 0 T, caputoDeriv q 0 y t = f (y t) := by rfl

/-- A trajectory `y : ℝ → E` is a global strong Caputo solution of order `q` for `f : E → E` on
`[0, ∞)` if `y` is continuous on `[0, ∞)`, differentiable on `(0, ∞)` with locally integrable
derivative, `(1 - q)`-Riemann–Liouville integrable derivative at every `t > 0`, and satisfies
`caputoDeriv q 0 y t = f (y t)` for all `t > 0`. -/
def IsCaputoGlobalSol (q : ℝ) (f : E → E) (y : ℝ → E) : Prop :=
  ContinuousOn y (Ici 0) ∧
    (∀ t > 0, DifferentiableAt ℝ y t) ∧
    (∀ T > 0, IntegrableOn (deriv y) (Ioo 0 T)) ∧
    (∀ t > 0, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t) ∧
    ∀ t > 0, caputoDeriv q 0 y t = f (y t)

/-- Definitional unfolding of `ODE.IsCaputoGlobalSol`. -/
lemma isCaputoGlobalSol_def (q : ℝ) (f : E → E) (y : ℝ → E) :
    IsCaputoGlobalSol q f y = (ContinuousOn y (Ici 0) ∧ (∀ t > 0, DifferentiableAt ℝ y t) ∧
      (∀ T > 0, IntegrableOn (deriv y) (Ioo 0 T)) ∧
      (∀ t > 0, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t) ∧
      ∀ t > 0, caputoDeriv q 0 y t = f (y t)) := by rfl

/-- Characterization of `ODE.IsCaputoGlobalSol`. -/
@[simp, grind =] theorem isCaputoGlobalSol_iff {q : ℝ} {f : E → E} {y : ℝ → E} :
    IsCaputoGlobalSol q f y ↔ ContinuousOn y (Ici 0) ∧ (∀ t > 0, DifferentiableAt ℝ y t) ∧
      (∀ T > 0, IntegrableOn (deriv y) (Ioo 0 T)) ∧
      (∀ t > 0, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t) ∧
      ∀ t > 0, caputoDeriv q 0 y t = f (y t) := by rfl

/-- For a continuous linear operator `L`, `IsCaputoGlobalSol q L y` coincides with
`ODE.IsCaputoLinearSol q 0 L y`. -/
theorem isCaputoGlobalSol_linear_iff {q : ℝ} {L : E →L[ℝ] E} {y : ℝ → E} :
    IsCaputoGlobalSol q L y ↔ IsCaputoLinearSol q 0 L y := by rfl

/-- An equilibrium `xₑ : E` (`f xₑ = 0`) is **Lyapunov stable** for the Caputo system of order
`q` governed by `f` if for every `ε > 0` there is `δ > 0` such that every local solution on
`[0, T]` (`T ≥ 0`) starting within `δ` of `xₑ` remains within `ε` of `xₑ` on `[0, T]`. -/
def IsCaputoLyapunovStable (q : ℝ) (f : E → E) (xₑ : E) : Prop :=
  f xₑ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → E,
    IsCaputoLocalSol q f T y → ‖y 0 - xₑ‖ < δ → ∀ t ∈ Icc 0 T, ‖y t - xₑ‖ < ε

/-- Definitional unfolding of `ODE.IsCaputoLyapunovStable`. -/
lemma isCaputoLyapunovStable_def (q : ℝ) (f : E → E) (xₑ : E) :
    IsCaputoLyapunovStable q f xₑ = (f xₑ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → E,
      IsCaputoLocalSol q f T y → ‖y 0 - xₑ‖ < δ → ∀ t ∈ Icc 0 T, ‖y t - xₑ‖ < ε) := by rfl

/-- Characterization of `ODE.IsCaputoLyapunovStable`. -/
@[simp, grind =] theorem isCaputoLyapunovStable_iff {q : ℝ} {f : E → E} {xₑ : E} :
    IsCaputoLyapunovStable q f xₑ ↔ f xₑ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → E,
      IsCaputoLocalSol q f T y → ‖y 0 - xₑ‖ < δ → ∀ t ∈ Icc 0 T, ‖y t - xₑ‖ < ε := by rfl

/-- An equilibrium `xₑ : E` is **locally asymptotically stable** for the Caputo system of order
`q` governed by `f` if it is Lyapunov stable and every global solution starting sufficiently close
to `xₑ` converges to `xₑ` as `t → +∞`. -/
def IsCaputoLocallyAsymptoticallyStable (q : ℝ) (f : E → E) (xₑ : E) : Prop :=
  IsCaputoLyapunovStable q f xₑ ∧ ∃ δ > 0, ∀ y : ℝ → E,
    IsCaputoGlobalSol q f y → ‖y 0 - xₑ‖ < δ → Tendsto y atTop (𝓝 xₑ)

/-- Definitional unfolding of `ODE.IsCaputoLocallyAsymptoticallyStable`. -/
lemma isCaputoLocallyAsymptoticallyStable_def (q : ℝ) (f : E → E) (xₑ : E) :
    IsCaputoLocallyAsymptoticallyStable q f xₑ = (IsCaputoLyapunovStable q f xₑ ∧
      ∃ δ > 0, ∀ y : ℝ → E, IsCaputoGlobalSol q f y → ‖y 0 - xₑ‖ < δ →
        Tendsto y atTop (𝓝 xₑ)) := by rfl

/-- Characterization of `ODE.IsCaputoLocallyAsymptoticallyStable`. -/
@[simp, grind =] theorem isCaputoLocallyAsymptoticallyStable_iff
    {q : ℝ} {f : E → E} {xₑ : E} :
    IsCaputoLocallyAsymptoticallyStable q f xₑ ↔ IsCaputoLyapunovStable q f xₑ ∧
      ∃ δ > 0, ∀ y : ℝ → E, IsCaputoGlobalSol q f y → ‖y 0 - xₑ‖ < δ →
        Tendsto y atTop (𝓝 xₑ) := by rfl

/-- Nonnegativity of the terminal time `T` for a local Caputo solution. -/
theorem IsCaputoLocalSol.nonneg {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) : 0 ≤ T := hy.1

/-- Continuity of a local Caputo solution on `[0, T]`. -/
theorem IsCaputoLocalSol.continuousOn {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) : ContinuousOn y (Icc 0 T) := hy.2.1

/-- Pointwise differentiability of a local Caputo solution on `(0, T)`. -/
theorem IsCaputoLocalSol.differentiableAt {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) {t : ℝ} (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ y t :=
  hy.2.2.1 t ht

/-- Bochner integrability of `deriv y` on `(0, T)` for a local Caputo solution. -/
theorem IsCaputoLocalSol.integrableOn_deriv {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) : IntegrableOn (deriv y) (Ioo 0 T) := hy.2.2.2.1

/-- Riemann–Liouville integrability of `deriv y` at `t ∈ (0, T)`. -/
theorem IsCaputoLocalSol.riemannLiouvilleIntegrable {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t := hy.2.2.2.2.1 t ht

/-- Pointwise Caputo differential equation along a local solution on `(0, T)`. -/
theorem IsCaputoLocalSol.caputoDeriv_eq {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    caputoDeriv q 0 y t = f (y t) := hy.2.2.2.2.2 t ht

/-- Restricting a local Caputo solution to a shorter subinterval `[0, T']`. -/
theorem IsCaputoLocalSol.restrict_Icc {q : ℝ} {f : E → E} {T T' : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsCaputoLocalSol q f T' y :=
  ⟨h0, hy.continuousOn.mono (Icc_subset_Icc_right hT'),
    fun _ ht ↦ hy.differentiableAt ⟨ht.1, ht.2.trans_le hT'⟩,
    hy.integrableOn_deriv.mono_set (Ioo_subset_Ioo_right hT'),
    fun _ ht ↦ hy.riemannLiouvilleIntegrable ⟨ht.1, ht.2.trans_le hT'⟩,
    fun _ ht ↦ hy.caputoDeriv_eq ⟨ht.1, ht.2.trans_le hT'⟩⟩

/-- Congruence on `[0, T]` for `ODE.IsCaputoLocalSol`. -/
theorem IsCaputoLocalSol.congr {q : ℝ} {f : E → E} {T : ℝ} {y z : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) (hyz : EqOn z y (Icc 0 T)) :
    IsCaputoLocalSol q f T z := by
  have hev : ∀ t ∈ Ioo 0 T, z =ᶠ[𝓝 t] y := fun t ht ↦
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2,
      fun _ hs ↦ hyz (Ioo_subset_Icc_self hs)⟩
  have hdeq : ∀ t ∈ Ioo 0 T, deriv z t = deriv y t := fun t ht ↦ (hev t ht).deriv_eq
  refine ⟨hy.1, hy.continuousOn.congr hyz,
    fun t ht ↦ (hy.differentiableAt ht).congr_of_eventuallyEq (hev t ht),
    hy.integrableOn_deriv.congr_fun (fun t ht ↦ (hdeq t ht).symm) measurableSet_Ioo,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrl := hy.riemannLiouvilleIntegrable ht
    rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact hrl.congr_fun (fun s hs ↦ by simp [hdeq s ⟨hs.1, hs.2.trans ht.2⟩]) measurableSet_Ioo
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (fun s hs ↦ hdeq s ⟨hs.1, hs.2.trans ht.2⟩),
      ← caputoDeriv_def, hy.caputoDeriv_eq ht, hyz (Ioo_subset_Icc_self ht)]

/-- Trivial local Caputo solution on `[0, 0]`. -/
theorem isCaputoLocalSol_zero (q : ℝ) (f : E → E) (y : ℝ → E) : IsCaputoLocalSol q f 0 y :=
  ⟨le_rfl, Set.Subsingleton.continuousOn (fun _ ha _ hb ↦ by linarith [ha.1, ha.2, hb.1, hb.2]) y,
    fun _ ht ↦ False.elim (by linarith [ht.1, ht.2]), by simp,
    fun _ ht ↦ False.elim (by linarith [ht.1, ht.2]),
    fun _ ht ↦ False.elim (by linarith [ht.1, ht.2])⟩

/-- Constant trajectory at an equilibrium `f xₑ = 0` is a local Caputo solution. -/
theorem isCaputoLocalSol_const {q : ℝ} {f : E → E} {xₑ : E} (hx : f xₑ = 0)
    {T : ℝ} (hT : 0 ≤ T) : IsCaputoLocalSol q f T (fun _ ↦ xₑ) :=
  ⟨hT, continuousOn_const, fun _ _ ↦ differentiableAt_const xₑ, by simp,
    fun _ _ ↦ by rw [riemannLiouvilleIntegrable_iff]; simp,
    fun _ _ ↦ by rw [caputoDeriv_const, hx]⟩

/-- Continuity of a global Caputo solution on `[0, ∞)`. -/
theorem IsCaputoGlobalSol.continuousOn {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) : ContinuousOn y (Ici 0) := hy.1

/-- Pointwise differentiability of a global Caputo solution on `(0, ∞)`. -/
theorem IsCaputoGlobalSol.differentiableAt {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ y t := hy.2.1 t ht

/-- Local Bochner integrability of `deriv y` on `(0, T)` for a global Caputo solution. -/
theorem IsCaputoGlobalSol.integrableOn_deriv {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) {T : ℝ} (hT : 0 < T) : IntegrableOn (deriv y) (Ioo 0 T) :=
  hy.2.2.1 T hT

/-- Riemann–Liouville integrability of `deriv y` at `t > 0` for a global Caputo solution. -/
theorem IsCaputoGlobalSol.riemannLiouvilleIntegrable {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) {t : ℝ} (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t := hy.2.2.2.1 t ht

/-- Pointwise Caputo differential equation along a global solution on `(0, ∞)`. -/
theorem IsCaputoGlobalSol.caputoDeriv_eq {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) {t : ℝ} (ht : 0 < t) : caputoDeriv q 0 y t = f (y t) :=
  hy.2.2.2.2 t ht

/-- Restricting a global Caputo solution to `[0, T]` (`T ≥ 0`). -/
theorem IsCaputoGlobalSol.restrict_Icc {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) {T : ℝ} (hT : 0 ≤ T) : IsCaputoLocalSol q f T y := by
  rcases eq_or_lt_of_le hT with rfl | hpos
  · exact isCaputoLocalSol_zero q f y
  · exact ⟨hT, hy.continuousOn.mono Icc_subset_Ici_self, fun _ ht ↦ hy.differentiableAt ht.1,
      hy.integrableOn_deriv hpos, fun _ ht ↦ hy.riemannLiouvilleIntegrable ht.1,
      fun _ ht ↦ hy.caputoDeriv_eq ht.1⟩

/-- Congruence on `[0, ∞)` for `ODE.IsCaputoGlobalSol`. -/
theorem IsCaputoGlobalSol.congr {q : ℝ} {f : E → E} {y z : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) (hyz : EqOn z y (Ici 0)) : IsCaputoGlobalSol q f z := by
  have hev : ∀ t > 0, z =ᶠ[𝓝 t] y := fun t ht ↦
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, Ioi_mem_nhds ht,
      fun _ hs ↦ hyz (Ioi_subset_Ici_self hs)⟩
  have hdeq : ∀ t > 0, deriv z t = deriv y t := fun t ht ↦ (hev t ht).deriv_eq
  refine ⟨hy.continuousOn.congr hyz,
    fun t ht ↦ (hy.differentiableAt ht).congr_of_eventuallyEq (hev t ht),
    fun T hT ↦ (hy.integrableOn_deriv hT).congr_fun (fun t ht ↦ (hdeq t ht.1).symm)
      measurableSet_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrl := hy.riemannLiouvilleIntegrable ht
    rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact hrl.congr_fun (fun s hs ↦ by simp [hdeq s hs.1]) measurableSet_Ioo
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (fun s hs ↦ hdeq s hs.1),
      ← caputoDeriv_def, hy.caputoDeriv_eq ht, hyz (mem_Ici.mpr ht.le)]

/-- Constant trajectory at an equilibrium `f xₑ = 0` is a global Caputo solution. -/
theorem isCaputoGlobalSol_const {q : ℝ} {f : E → E} {xₑ : E} (hx : f xₑ = 0) :
    IsCaputoGlobalSol q f (fun _ ↦ xₑ) :=
  ⟨continuousOn_const, fun _ _ ↦ differentiableAt_const xₑ, fun _ _ ↦ by simp,
    fun _ _ ↦ by rw [riemannLiouvilleIntegrable_iff]; simp,
    fun _ _ ↦ by rw [caputoDeriv_const, hx]⟩

/-- Every Lyapunov stable point `xₑ` is an equilibrium satisfying `f xₑ = 0`. -/
theorem IsCaputoLyapunovStable.apply_eq_zero {q : ℝ} {f : E → E} {xₑ : E}
    (h : IsCaputoLyapunovStable q f xₑ) : f xₑ = 0 := h.1

/-- Lyapunov stability controls every global Caputo solution uniformly on `[0, ∞)`. -/
theorem IsCaputoLyapunovStable.norm_lt_of_global {q : ℝ} {f : E → E} {xₑ : E}
    (h : IsCaputoLyapunovStable q f xₑ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ → E, IsCaputoGlobalSol q f y → ‖y 0 - xₑ‖ < δ →
      ∀ t ≥ 0, ‖y t - xₑ‖ < ε :=
  let ⟨δ, hδ, hstab⟩ := h.2 ε hε
  ⟨δ, hδ, fun y hy h0 t ht ↦ hstab t ht y (hy.restrict_Icc ht) h0 t ⟨ht, le_rfl⟩⟩

/-- Every locally asymptotically stable equilibrium is Lyapunov stable. -/
theorem IsCaputoLocallyAsymptoticallyStable.isCaputoLyapunovStable {q : ℝ} {f : E → E} {xₑ : E}
    (h : IsCaputoLocallyAsymptoticallyStable q f xₑ) : IsCaputoLyapunovStable q f xₑ := h.1

/-- Every locally asymptotically stable point `xₑ` is an equilibrium satisfying `f xₑ = 0`. -/
theorem IsCaputoLocallyAsymptoticallyStable.apply_eq_zero {q : ℝ} {f : E → E} {xₑ : E}
    (h : IsCaputoLocallyAsymptoticallyStable q f xₑ) : f xₑ = 0 := h.1.1

end BasicDefs

/-! ### 2. Continuous Linear Conjugation and Translation Invariance -/

section ConjugationAndTranslation

private lemma norm_cle_sub_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {u v : E} {r : ℝ}
    (h : ‖u - v‖ < r / (‖(e : E →L[ℝ] F)‖ + 1)) : ‖e u - e v‖ < r := by
  have he : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
  calc ‖e u - e v‖ = ‖(e : E →L[ℝ] F) (u - v)‖ := by rw [← map_sub]; rfl
    _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖u - v‖ :=
        ((e : E →L[ℝ] F).le_opNorm _).trans (by nlinarith [norm_nonneg (u - v)])
    _ < (‖(e : E →L[ℝ] F)‖ + 1) * (r / (‖(e : E →L[ℝ] F)‖ + 1)) := by gcongr
    _ = r := mul_div_cancel₀ r he.ne'

private lemma isCaputoLocalSol_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {T : ℝ} {y : ℝ → E}
    (hy : IsCaputoLocalSol q f T y) :
    IsCaputoLocalSol q (fun z ↦ e (f (e.symm z))) T (fun t ↦ e (y t)) := by
  have hd_eq : ∀ s ∈ Ioo 0 T, deriv (fun t ↦ e (y t)) s = e (deriv y s) := fun s hs ↦
    ((e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivAt s (hy.differentiableAt hs).hasDerivAt).deriv
  refine ⟨hy.1, e.continuous.comp_continuousOn hy.continuousOn,
    fun t ht ↦ ((e : E →L[ℝ] F).differentiableAt.comp t (hy.differentiableAt ht)),
    MeasureTheory.IntegrableOn.congr_fun ((e : E →L[ℝ] F).integrable_comp hy.integrableOn_deriv)
      (fun s hs ↦ (hd_eq s hs).symm) measurableSet_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrl := (e : E →L[ℝ] F).riemannLiouvilleIntegrable_comp (hy.riemannLiouvilleIntegrable ht)
    rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact hrl.congr_fun (fun s hs ↦ by simp [hd_eq s ⟨hs.1, hs.2.trans ht.2⟩]) measurableSet_Ioo
  · have hcomp := (e : E →L[ℝ] F).comp_caputoDeriv
      (fun s hs ↦ hy.differentiableAt ⟨hs.1, hs.2.trans ht.2⟩) (hy.riemannLiouvilleIntegrable ht)
    change (e : E →L[ℝ] F) (caputoDeriv q 0 y t) = caputoDeriv q 0 (fun t ↦ e (y t)) t at hcomp
    rw [← hcomp, hy.caputoDeriv_eq ht]; simp [e.symm_apply_apply]

/-- Continuous linear equivalence preserves `ODE.IsCaputoLocalSol`. -/
theorem isCaputoLocalSol_conj_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {T : ℝ} {z : ℝ → F} :
    IsCaputoLocalSol q (fun w ↦ e (f (e.symm w))) T z ↔
      IsCaputoLocalSol q f T (fun t ↦ e.symm (z t)) := by
  refine ⟨fun hz ↦ ?_, fun hy ↦ ?_⟩
  · simpa [e.symm_apply_apply] using isCaputoLocalSol_conj e.symm hz
  · simpa [e.apply_symm_apply] using isCaputoLocalSol_conj e hy

private lemma isCaputoGlobalSol_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {y : ℝ → E}
    (hy : IsCaputoGlobalSol q f y) :
    IsCaputoGlobalSol q (fun z ↦ e (f (e.symm z))) (fun t ↦ e (y t)) := by
  have hd_eq : ∀ s > 0, deriv (fun t ↦ e (y t)) s = e (deriv y s) := fun s hs ↦
    ((e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivAt s (hy.differentiableAt hs).hasDerivAt).deriv
  refine ⟨e.continuous.comp_continuousOn hy.continuousOn,
    fun t ht ↦ ((e : E →L[ℝ] F).differentiableAt.comp t (hy.differentiableAt ht)),
    fun T hT ↦ MeasureTheory.IntegrableOn.congr_fun
      ((e : E →L[ℝ] F).integrable_comp (hy.integrableOn_deriv hT))
      (fun s hs ↦ (hd_eq s hs.1).symm) measurableSet_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrl := (e : E →L[ℝ] F).riemannLiouvilleIntegrable_comp (hy.riemannLiouvilleIntegrable ht)
    rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact hrl.congr_fun (fun s hs ↦ by simp [hd_eq s hs.1]) measurableSet_Ioo
  · have hcomp := (e : E →L[ℝ] F).comp_caputoDeriv (fun s hs ↦ hy.differentiableAt hs.1)
      (hy.riemannLiouvilleIntegrable ht)
    change (e : E →L[ℝ] F) (caputoDeriv q 0 y t) = caputoDeriv q 0 (fun t ↦ e (y t)) t at hcomp
    rw [← hcomp, hy.caputoDeriv_eq ht]; simp [e.symm_apply_apply]

/-- Continuous linear equivalence preserves `ODE.IsCaputoGlobalSol`. -/
theorem isCaputoGlobalSol_conj_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {z : ℝ → F} :
    IsCaputoGlobalSol q (fun w ↦ e (f (e.symm w))) z ↔
      IsCaputoGlobalSol q f (fun t ↦ e.symm (z t)) := by
  refine ⟨fun hz ↦ ?_, fun hy ↦ ?_⟩
  · simpa [e.symm_apply_apply] using isCaputoGlobalSol_conj e.symm hz
  · simpa [e.apply_symm_apply] using isCaputoGlobalSol_conj e hy

private lemma isCaputoLyapunovStable_conj_of {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {xₑ : E}
    (hf : IsCaputoLyapunovStable q f xₑ) :
    IsCaputoLyapunovStable q (fun z ↦ e (f (e.symm z))) (e xₑ) := by
  refine ⟨by simp [hf.1], fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := hf.2 (ε / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity),
    fun T hT z hz h0 t ht ↦ ?_⟩
  have hy : IsCaputoLocalSol q f T (fun s ↦ e.symm (z s)) :=
    (isCaputoLocalSol_conj_iff e).mp hz
  have hy0 : ‖e.symm (z 0) - xₑ‖ < δ := by
    simpa [e.symm_apply_apply] using norm_cle_sub_lt e.symm h0
  simpa [e.apply_symm_apply] using norm_cle_sub_lt e (hstab T hT _ hy hy0 t ht)

/-- Continuous linear equivalence preserves `ODE.IsCaputoLyapunovStable`. -/
theorem isCaputoLyapunovStable_conj_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {xₑ : E} :
    IsCaputoLyapunovStable q (fun z ↦ e (f (e.symm z))) (e xₑ) ↔
      IsCaputoLyapunovStable q f xₑ :=
  ⟨fun h ↦ by
    simpa [ContinuousLinearEquiv.symm_symm, e.symm_apply_apply] using
      isCaputoLyapunovStable_conj_of e.symm h,
    fun h ↦ isCaputoLyapunovStable_conj_of e h⟩

private lemma isCaputoLAS_conj_of {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {xₑ : E}
    (hf : IsCaputoLocallyAsymptoticallyStable q f xₑ) :
    IsCaputoLocallyAsymptoticallyStable q (fun z ↦ e (f (e.symm z))) (e xₑ) := by
  refine ⟨isCaputoLyapunovStable_conj_of e hf.1, ?_⟩
  obtain ⟨δ, hδ, hattr⟩ := hf.2
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity), fun z hz h0 ↦ ?_⟩
  have hy : IsCaputoGlobalSol q f (fun s ↦ e.symm (z s)) :=
    (isCaputoGlobalSol_conj_iff e).mp hz
  have hy0 : ‖e.symm (z 0) - xₑ‖ < δ := by
    simpa [e.symm_apply_apply] using norm_cle_sub_lt e.symm h0
  have htend := e.continuous.continuousAt.tendsto.comp (hattr _ hy hy0)
  simpa [Function.comp_def, e.apply_symm_apply] using htend

/-- Continuous linear equivalence preserves `ODE.IsCaputoLocallyAsymptoticallyStable`. -/
theorem isCaputoLocallyAsymptoticallyStable_conj_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E ≃L[ℝ] F) {q : ℝ} {f : E → E} {xₑ : E} :
    IsCaputoLocallyAsymptoticallyStable q (fun z ↦ e (f (e.symm z))) (e xₑ) ↔
      IsCaputoLocallyAsymptoticallyStable q f xₑ :=
  ⟨fun h ↦ by
    simpa [ContinuousLinearEquiv.symm_symm, e.symm_apply_apply] using
      isCaputoLAS_conj_of e.symm h,
    fun h ↦ isCaputoLAS_conj_of e h⟩

section Translation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma deriv_sub_const_fn (y : ℝ → E) (c : E) :
    deriv (fun t ↦ y t - c) = deriv y := by
  ext t; exact deriv_sub_const c

/-- Translation equivalence for `ODE.IsCaputoLocalSol`. -/
theorem isCaputoLocalSol_sub_const_iff {q : ℝ} {f : E → E} {xₑ : E} {T : ℝ} {y : ℝ → E} :
    IsCaputoLocalSol q (fun z ↦ f (xₑ + z)) T (fun t ↦ y t - xₑ) ↔
      IsCaputoLocalSol q f T y := by
  have heq : ∀ z : ℝ → E, deriv (fun t ↦ z t - xₑ) = deriv z := fun z ↦ deriv_sub_const_fn z xₑ
  constructor
  · intro h
    refine ⟨h.1, (h.continuousOn.add continuousOn_const).congr
        (fun t _ ↦ (sub_add_cancel (y t) xₑ).symm),
      fun t ht ↦ ((h.differentiableAt ht).add_const xₑ).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (sub_add_cancel (y r) xₑ).symm),
      h.integrableOn_deriv.congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hrl := h.riemannLiouvilleIntegrable ht
      rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
      exact hrl.congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo
    · have hc := h.caputoDeriv_eq ht
      rw [caputoDeriv_def, heq, ← caputoDeriv_def, add_sub_cancel] at hc; exact hc
  · intro h
    refine ⟨h.1, h.continuousOn.sub continuousOn_const,
      fun t ht ↦ (h.differentiableAt ht).sub_const xₑ,
      h.integrableOn_deriv.congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hrl := h.riemannLiouvilleIntegrable ht
      rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
      exact hrl.congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo
    · rw [caputoDeriv_def, heq, ← caputoDeriv_def, h.caputoDeriv_eq ht]
      dsimp only; rw [add_sub_cancel]

/-- Translation equivalence for `ODE.IsCaputoGlobalSol`. -/
theorem isCaputoGlobalSol_sub_const_iff {q : ℝ} {f : E → E} {xₑ : E} {y : ℝ → E} :
    IsCaputoGlobalSol q (fun z ↦ f (xₑ + z)) (fun t ↦ y t - xₑ) ↔
      IsCaputoGlobalSol q f y := by
  have heq : ∀ z : ℝ → E, deriv (fun t ↦ z t - xₑ) = deriv z := fun z ↦ deriv_sub_const_fn z xₑ
  constructor
  · intro h
    refine ⟨(h.continuousOn.add continuousOn_const).congr
        (fun t _ ↦ (sub_add_cancel (y t) xₑ).symm),
      fun t ht ↦ ((h.differentiableAt ht).add_const xₑ).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (sub_add_cancel (y r) xₑ).symm),
      fun T hT ↦ (h.integrableOn_deriv hT).congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hrl := h.riemannLiouvilleIntegrable ht
      rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
      exact hrl.congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo
    · have hc := h.caputoDeriv_eq ht
      rw [caputoDeriv_def, heq, ← caputoDeriv_def, add_sub_cancel] at hc; exact hc
  · intro h
    refine ⟨h.continuousOn.sub continuousOn_const,
      fun t ht ↦ (h.differentiableAt ht).sub_const xₑ,
      fun T hT ↦ (h.integrableOn_deriv hT).congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hrl := h.riemannLiouvilleIntegrable ht
      rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
      exact hrl.congr_fun (fun s _ ↦ by simp [heq]) measurableSet_Ioo
    · rw [caputoDeriv_def, heq, ← caputoDeriv_def, h.caputoDeriv_eq ht]
      dsimp only; rw [add_sub_cancel]

/-- Translation equivalence for `ODE.IsCaputoLyapunovStable`. -/
theorem isCaputoLyapunovStable_sub_const_iff {q : ℝ} {f : E → E} {xₑ : E} :
    IsCaputoLyapunovStable q (fun z ↦ f (xₑ + z)) 0 ↔ IsCaputoLyapunovStable q f xₑ := by
  simp only [isCaputoLyapunovStable_iff, add_zero, sub_zero]
  refine ⟨fun ⟨hf0, h⟩ ↦ ⟨hf0, fun ε hε ↦ ?_⟩, fun ⟨hf0, h⟩ ↦ ⟨hf0, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun T hT y hy h0 t ht ↦ ?_⟩
    exact hstab T hT (fun s ↦ y s - xₑ) (isCaputoLocalSol_sub_const_iff.mpr hy) h0 t ht
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun T hT z hz h0 t ht ↦ ?_⟩
    have hy : IsCaputoLocalSol q f T (fun s ↦ z s + xₑ) :=
      (isCaputoLocalSol_sub_const_iff (xₑ := xₑ) (y := fun s ↦ z s + xₑ)).mp
        (hz.congr fun _ _ ↦ add_sub_cancel_right _ _)
    have h0' : ‖(z 0 + xₑ) - xₑ‖ < δ := by simpa [add_sub_cancel_right] using h0
    simpa [add_sub_cancel_right] using hstab T hT (fun s ↦ z s + xₑ) hy h0' t ht

/-- Translation equivalence for `ODE.IsCaputoLocallyAsymptoticallyStable`. -/
theorem isCaputoLocallyAsymptoticallyStable_sub_const_iff {q : ℝ} {f : E → E} {xₑ : E} :
    IsCaputoLocallyAsymptoticallyStable q (fun z ↦ f (xₑ + z)) 0 ↔
      IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  simp only [isCaputoLocallyAsymptoticallyStable_iff, isCaputoLyapunovStable_sub_const_iff]
  refine ⟨fun ⟨hs, δ, hδ, hattr⟩ ↦ ⟨hs, δ, hδ, fun y hy h0 ↦ ?_⟩,
      fun ⟨hs, δ, hδ, hattr⟩ ↦ ⟨hs, δ, hδ, fun z hz h0 ↦ ?_⟩⟩
  · simpa [sub_eq_zero] using (hattr (fun s ↦ y s - xₑ)
      (isCaputoGlobalSol_sub_const_iff.mpr hy) (by simpa using h0)).add_const xₑ
  · have hy : IsCaputoGlobalSol q f (fun s ↦ z s + xₑ) :=
      (isCaputoGlobalSol_sub_const_iff (xₑ := xₑ) (y := fun s ↦ z s + xₑ)).mp
        (hz.congr fun _ _ ↦ add_sub_cancel_right _ _)
    have h0' : ‖(z 0 + xₑ) - xₑ‖ < δ := by simpa [add_sub_cancel_right] using h0
    simpa [add_sub_cancel_right] using (hattr (fun s ↦ z s + xₑ) hy h0').sub_const xₑ

end Translation

section Coordinatewise

private lemma integrableOn_pi_iff_auto {ι : Type*} [Fintype ι] {s : Set ℝ} {g : ℝ → ι → ℝ} :
    IntegrableOn g s ↔ ∀ i, IntegrableOn (fun t ↦ g t i) s := by
  refine ⟨fun hg i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integrable_comp hg,
    fun h ↦ ?_⟩
  classical
  exact IntegrableOn.congr_fun_ae (integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integrable_comp (h i))
      (Eventually.of_forall fun _ ↦ funext fun _ ↦ by simp [Pi.single_apply])

private lemma isCaputoLocalSol_pi_iff_coord {ι : Type*} [Fintype ι] {q : ℝ}
    {f : (ι → ℝ) → (ι → ℝ)} {T : ℝ} {y : ℝ → ι → ℝ} :
    IsCaputoLocalSol q f T y ↔
      0 ≤ T ∧ (∀ i, ContinuousOn (fun t ↦ y t i) (Icc 0 T)) ∧
        (∀ i, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun t ↦ y t i) t) ∧
        (∀ i, IntegrableOn (deriv fun t ↦ y t i) (Ioo 0 T)) ∧
        (∀ i, ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - q) 0 (deriv fun t ↦ y t i) t) ∧
        ∀ i, ∀ t ∈ Ioo 0 T, caputoDeriv q 0 (fun s ↦ y s i) t = f (y t) i := by
  rw [isCaputoLocalSol_iff]
  have hd_eq : (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t) →
      ∀ i, ∀ s ∈ Ioo 0 T, deriv (fun τ ↦ y τ i) s = deriv y s i := fun hdiff i s hs ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (hdiff s hs).hasDerivAt).deriv
  refine ⟨fun ⟨hT, hc, hdiff, hint, hrl, heq⟩ ↦ ?_,
      fun ⟨hT, hc, hdiff, hint, hrl, heq⟩ ↦ ?_⟩
  · refine ⟨hT, continuousOn_pi.mp hc, fun i t ht ↦ differentiableAt_pi.mp (hdiff t ht) i,
      fun i ↦ (integrableOn_pi_iff_auto.mp hint i).congr_fun
        (fun s hs ↦ (hd_eq hdiff i s hs).symm) measurableSet_Ioo,
      fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        i).riemannLiouvilleIntegrable_comp (hrl t ht)
      rw [riemannLiouvilleIntegrable_iff] at hi ⊢
      exact hi.congr_fun (fun s hs ↦ by
        simp [hd_eq hdiff i s ⟨hs.1, hs.2.trans ht.2⟩]) measurableSet_Ioo
    · simpa [heq t ht] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        i).comp_caputoDeriv (α := q) (a := 0) (x := t)
        (fun s hs ↦ hdiff s ⟨hs.1, hs.2.trans ht.2⟩) (hrl t ht)).symm
  · have hdiff' : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t := fun t ht ↦
      differentiableAt_pi.mpr fun i ↦ hdiff i t ht
    have hrl' : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t := fun t ht ↦ by
      rw [riemannLiouvilleIntegrable_iff, integrableOn_pi_iff_auto]; intro i
      have hi := hrl i t ht; rw [riemannLiouvilleIntegrable_iff] at hi
      exact hi.congr_fun (fun s hs ↦ by
        simp [hd_eq hdiff' i s ⟨hs.1, hs.2.trans ht.2⟩]) measurableSet_Ioo
    refine ⟨hT, continuousOn_pi.mpr hc, hdiff', integrableOn_pi_iff_auto.mpr fun i ↦
      (hint i).congr_fun (fun s hs ↦ hd_eq hdiff' i s hs) measurableSet_Ioo,
      hrl', fun t ht ↦ funext fun i ↦ ?_⟩
    simpa [ContinuousLinearMap.proj_apply] using ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι ↦ ℝ) i).comp_caputoDeriv (α := q) (a := 0) (x := t)
      (fun s hs ↦ hdiff' s ⟨hs.1, hs.2.trans ht.2⟩) (hrl' t ht)).trans (heq i t ht)

private lemma isCaputoGlobalSol_pi_iff_coord {ι : Type*} [Fintype ι] {q : ℝ}
    {f : (ι → ℝ) → (ι → ℝ)} {y : ℝ → ι → ℝ} :
    IsCaputoGlobalSol q f y ↔
      (∀ i, ContinuousOn (fun t ↦ y t i) (Ici 0)) ∧
        (∀ i, ∀ t > 0, DifferentiableAt ℝ (fun t ↦ y t i) t) ∧
        (∀ i, ∀ T > 0, IntegrableOn (deriv fun t ↦ y t i) (Ioo 0 T)) ∧
        (∀ i, ∀ t > 0, RiemannLiouvilleIntegrable (1 - q) 0 (deriv fun t ↦ y t i) t) ∧
        ∀ i, ∀ t > 0, caputoDeriv q 0 (fun s ↦ y s i) t = f (y t) i := by
  rw [isCaputoGlobalSol_iff]
  have hd_eq : (∀ t > 0, DifferentiableAt ℝ y t) →
      ∀ i, ∀ s > 0, deriv (fun τ ↦ y τ i) s = deriv y s i := fun hdiff i s hs ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (hdiff s hs).hasDerivAt).deriv
  refine ⟨fun ⟨hc, hdiff, hint, hrl, heq⟩ ↦ ?_, fun ⟨hc, hdiff, hint, hrl, heq⟩ ↦ ?_⟩
  · refine ⟨continuousOn_pi.mp hc, fun i t ht ↦ differentiableAt_pi.mp (hdiff t ht) i,
      fun i T hT ↦ (integrableOn_pi_iff_auto.mp (hint T hT) i).congr_fun
        (fun s hs ↦ (hd_eq hdiff i s hs.1).symm) measurableSet_Ioo,
      fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        i).riemannLiouvilleIntegrable_comp (hrl t ht)
      rw [riemannLiouvilleIntegrable_iff] at hi ⊢
      exact hi.congr_fun (fun s hs ↦ by simp [hd_eq hdiff i s hs.1]) measurableSet_Ioo
    · simpa [heq t ht] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        i).comp_caputoDeriv (α := q) (a := 0) (x := t)
        (fun s hs ↦ hdiff s hs.1) (hrl t ht)).symm
  · have hdiff' : ∀ t > 0, DifferentiableAt ℝ y t := fun t ht ↦
      differentiableAt_pi.mpr fun i ↦ hdiff i t ht
    have hrl' : ∀ t > 0, RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t := fun t ht ↦ by
      rw [riemannLiouvilleIntegrable_iff, integrableOn_pi_iff_auto]; intro i
      have hi := hrl i t ht; rw [riemannLiouvilleIntegrable_iff] at hi
      exact hi.congr_fun (fun s hs ↦ by simp [hd_eq hdiff' i s hs.1]) measurableSet_Ioo
    refine ⟨continuousOn_pi.mpr hc, hdiff', fun T hT ↦ integrableOn_pi_iff_auto.mpr fun i ↦
      (hint i T hT).congr_fun (fun s hs ↦ hd_eq hdiff' i s hs.1) measurableSet_Ioo,
      hrl', fun t ht ↦ funext fun i ↦ ?_⟩
    simpa [ContinuousLinearMap.proj_apply] using ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι ↦ ℝ) i).comp_caputoDeriv (α := q) (a := 0) (x := t)
      (fun s hs ↦ hdiff' s hs.1) (hrl' t ht)).trans (heq i t ht)

/-- Coordinatewise characterization of `ODE.IsCaputoLocalSol` on `EuclideanSpace ℝ ι`. -/
theorem isCaputoLocalSol_euclidean_iff_coord {ι : Type*} [Fintype ι] {q : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ} {y : ℝ → EuclideanSpace ℝ ι} :
    IsCaputoLocalSol q f T y ↔
      0 ≤ T ∧ (∀ i, ContinuousOn (fun t ↦ y t i) (Icc 0 T)) ∧
        (∀ i, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun t ↦ y t i) t) ∧
        (∀ i, IntegrableOn (deriv fun t ↦ y t i) (Ioo 0 T)) ∧
        (∀ i, ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - q) 0 (deriv fun t ↦ y t i) t) ∧
        ∀ i, ∀ t ∈ Ioo 0 T, caputoDeriv q 0 (fun s ↦ y s i) t = f (y t) i := by
  have h := isCaputoLocalSol_conj_iff (EuclideanSpace.equiv ι ℝ) (q := q)
    (f := f) (T := T) (z := fun t i ↦ y t i)
  have heq : (fun t ↦ (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ y t i)) = y := funext fun _ ↦ rfl
  rw [heq] at h
  rw [← h, isCaputoLocalSol_pi_iff_coord]
  rfl

/-- Coordinatewise characterization of `ODE.IsCaputoGlobalSol` on `EuclideanSpace ℝ ι`. -/
theorem isCaputoGlobalSol_euclidean_iff_coord {ι : Type*} [Fintype ι] {q : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {y : ℝ → EuclideanSpace ℝ ι} :
    IsCaputoGlobalSol q f y ↔
      (∀ i, ContinuousOn (fun t ↦ y t i) (Ici 0)) ∧
        (∀ i, ∀ t > 0, DifferentiableAt ℝ (fun t ↦ y t i) t) ∧
        (∀ i, ∀ T > 0, IntegrableOn (deriv fun t ↦ y t i) (Ioo 0 T)) ∧
        (∀ i, ∀ t > 0, RiemannLiouvilleIntegrable (1 - q) 0 (deriv fun t ↦ y t i) t) ∧
        ∀ i, ∀ t > 0, caputoDeriv q 0 (fun s ↦ y s i) t = f (y t) i := by
  have h := isCaputoGlobalSol_conj_iff (EuclideanSpace.equiv ι ℝ) (q := q)
    (f := f) (z := fun t i ↦ y t i)
  have heq : (fun t ↦ (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ y t i)) = y := funext fun _ ↦ rfl
  rw [heq] at h
  rw [← h, isCaputoGlobalSol_pi_iff_coord]
  rfl

end Coordinatewise

end ConjugationAndTranslation

/-! ### 3. Caputo–Volterra Equivalence and Lipschitz Uniqueness -/

section VolterraUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Caputo–Volterra integral equation** for local Caputo solutions ($0 < q < 1$):
$y(t) = y(0) + I_{0^+}^q (f \circ y)(t)$ for every $t \in [0, T]$. -/
theorem IsCaputoLocalSol.eq_add_riemannLiouvilleIntegral {q : ℝ} {f : E → E} {T t : ℝ}
    {y : ℝ → E} (hq0 : 0 < q) (hq1 : q < 1) (hy : IsCaputoLocalSol q f T y) (ht : t ∈ Icc 0 T) :
    y t = y 0 + riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t := by
  have hinv := riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hq0 hq1 ht.1
    (hy.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hy.differentiableAt ⟨hs.1, hs.2.trans_le ht.2⟩)
    (hy.integrableOn_deriv.mono_set (Ioo_subset_Ioo_right ht.2))
  exact eq_add_of_sub_eq' (hinv.symm.trans (riemannLiouvilleIntegral_congr fun s hs ↦
    hy.caputoDeriv_eq ⟨hs.1, hs.2.trans_le ht.2⟩))

/-- **Caputo–Volterra integral equation** for global Caputo solutions ($0 < q < 1$):
$y(t) = y(0) + I_{0^+}^q (f \circ y)(t)$ for every $t \ge 0$. -/
theorem IsCaputoGlobalSol.eq_add_riemannLiouvilleIntegral {q : ℝ} {f : E → E} {t : ℝ}
    {y : ℝ → E} (hq0 : 0 < q) (hq1 : q < 1) (hy : IsCaputoGlobalSol q f y) (ht : 0 ≤ t) :
    y t = y 0 + riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t :=
  (hy.restrict_Icc ht).eq_add_riemannLiouvilleIntegral hq0 hq1 ⟨ht, le_rfl⟩

/-- **Uniqueness of local Caputo solutions** on `[0, T]` when `f` is Lipschitz on a set `D`
containing both trajectories (`0 < q < 1`). -/
theorem eqOn_Icc_of_isCaputoLocalSol_of_lipschitzOn {q : ℝ} {f : E → E} {D : Set E} {K : NNReal}
    {T : ℝ} {y₁ y₂ : ℝ → E} (hq0 : 0 < q) (hq1 : q < 1) (hf : LipschitzOnWith K f D)
    (hy₁ : IsCaputoLocalSol q f T y₁) (hy₂ : IsCaputoLocalSol q f T y₂)
    (hD₁ : ∀ t ∈ Icc 0 T, y₁ t ∈ D) (hD₂ : ∀ t ∈ Icc 0 T, y₂ t ∈ D) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Icc 0 T) := by
  intro t ht
  let u : ℝ → ℝ := fun s ↦ ‖y₁ s - y₂ s‖
  have hu_cont : ContinuousOn u (Icc 0 T) := (hy₁.continuousOn.sub hy₂.continuousOn).norm
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hstep : ∀ r ∈ Ioc 0 T,
      u r ≤ 0 + ((K : ℝ) / Real.Gamma q) * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hvol₁ := hy₁.eq_add_riemannLiouvilleIntegral hq0 hq1 ⟨hr0, hr.2⟩
    have hvol₂ := hy₂.eq_add_riemannLiouvilleIntegral hq0 hq1 ⟨hr0, hr.2⟩
    have hsub : y₁ r - y₂ r =
        riemannLiouvilleIntegral q 0 (fun s ↦ f (y₁ s)) r -
          riemannLiouvilleIntegral q 0 (fun s ↦ f (y₂ s)) r := by
      rw [hvol₁, hvol₂, h0, add_sub_add_left_eq_sub]
    have hrl_n : IntegrableOn (fun s ↦ ((r - s) ^ (q - 1) / Real.Gamma q) * u s) (Ioo 0 r) := by
      have h := (hu_cont.mono (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hq0
      rw [riemannLiouvilleIntegrable_iff] at h
      exact h.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo
    have hi₁ : IntegrableOn (fun s ↦ ((r - s) ^ (q - 1) / Real.Gamma q) • f (y₁ s))
        (Ioo 0 r) :=
      ((hf.continuousOn.comp hy₁.continuousOn fun _ hx ↦ hD₁ _ hx).mono
        (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hq0
    have hi₂ : IntegrableOn (fun s ↦ ((r - s) ^ (q - 1) / Real.Gamma q) • f (y₂ s))
        (Ioo 0 r) :=
      ((hf.continuousOn.comp hy₂.continuousOn fun _ hx ↦ hD₂ _ hx).mono
        (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hq0
    have hle : ‖y₁ r - y₂ r‖ ≤
        ∫ s in Ioo 0 r, ((K : ℝ) / Real.Gamma q) * ((r - s) ^ (q - 1) * u s) := by
      rw [hsub, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_sub hi₁ hi₂]
      refine norm_integral_le_of_norm_le
        (IntegrableOn.congr_fun (hrl_n.const_mul (K : ℝ)) (fun _ _ ↦ by ring) measurableSet_Ioo)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG]
      have hlip := hf.norm_sub_le (hD₁ s hsc) (hD₂ s hsc)
      exact (mul_le_mul_of_nonneg_left hlip (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        hG.le)).trans_eq (by ring)
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr0] at hle
    change u r ≤ 0 + ((K : ℝ) / Real.Gamma q) * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s
    linarith
  have hgron := fractional_gronwall_Icc_of_intervalIntegrable (a := fun _ ↦ (0 : ℝ)) (u := u)
    (g := fun _ ↦ (K : ℝ) / Real.Gamma q) hq0 (fun _ _ ↦ le_rfl) (fun _ _ ↦ norm_nonneg _)
    intervalIntegrable_const (hu_cont.intervalIntegrable_of_Icc hy₁.nonneg)
    (fun _ _ ↦ div_nonneg K.coe_nonneg hG.le) monotoneOn_const
    (by simp [u, h0]) hstep ht (fun _ _ ↦ by simp)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [u] using hgron))

/-- **Uniqueness of global Caputo solutions** on `[0, ∞)` for locally Lipschitz `f`. -/
theorem eqOn_Ici_of_isCaputoGlobalSol_of_locallyLipschitz {q : ℝ} {f : E → E} {y₁ y₂ : ℝ → E}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : LocallyLipschitz f)
    (hy₁ : IsCaputoGlobalSol q f y₁) (hy₂ : IsCaputoGlobalSol q f y₂) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Ici 0) := by
  intro t ht
  let hy₁' := hy₁.restrict_Icc ht
  let hy₂' := hy₂.restrict_Icc ht
  have hK_cpt : IsCompact (y₁ '' Icc 0 t ∪ y₂ '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hy₁'.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy₂'.continuousOn)
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_cpt
  exact eqOn_Icc_of_isCaputoLocalSol_of_lipschitzOn hq0 hq1 hK hy₁' hy₂'
    (fun s hs ↦ Or.inl (mem_image_of_mem y₁ hs))
    (fun s hs ↦ Or.inr (mem_image_of_mem y₂ hs)) h0 ⟨ht, le_rfl⟩

end VolterraUniqueness

end ODE

/-! ### 4. Quadratic Caputo Lyapunov Inequality and Energy Stability -/

namespace MeasureTheory

open Filter Set
open scoped Real Topology

/-- **Quadratic Caputo Lyapunov inequality** on any real Hilbert space `H`: for $0 < q < 1$ and
$a < t$, if $u$ is continuous on $[a, t]$, differentiable on $(a, t]$, and `deriv u` is
$(1 - q)$-Riemann–Liouville integrable at $t$, then
${}^C D_{a^+}^q (\lVert u \rVert^2)(t) \le
2 \langle u(t), {}^C D_{a^+}^q u(t) \rangle_{\mathbb{R}}$. -/
theorem caputoDeriv_norm_sq_le_of_differentiableAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q a t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hat : a < t) {u : ℝ → H} (hu_cont : ContinuousOn u (Icc a t))
    (hu_diff_ioo : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s) (hu_diff_t : DifferentiableAt ℝ u t)
    (hu_rl : RiemannLiouvilleIntegrable (1 - q) a (deriv u) t) :
    caputoDeriv q a (fun s ↦ ‖u s‖ ^ 2) t ≤ 2 * inner ℝ (u t) (caputoDeriv q a u t) := by
  have hG : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (sub_pos.mpr hq1)
  have hu_rl_int : IntegrableOn (fun s ↦ (t - s) ^ (-q) • deriv u s) (Ioo a t) := by
    rw [riemannLiouvilleIntegrable_iff] at hu_rl
    refine IntegrableOn.congr_fun (hu_rl.smul (Real.Gamma (1 - q))) (fun s _ ↦ ?_)
      measurableSet_Ioo
    change Real.Gamma (1 - q) • (((t - s) ^ (1 - q - 1) / Real.Gamma (1 - q)) • deriv u s) = _
    rw [smul_smul, show 1 - q - 1 = -q by ring, mul_div_cancel₀ _ hG.ne']
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM t ⟨hat.le, le_rfl⟩)
  let φ : ℝ → ℝ := fun s ↦ ‖u t - u s‖ ^ 2
  let φ' : ℝ → ℝ := fun s ↦ -2 * inner ℝ (u t - u s) (deriv u s)
  have hφ_cont : ContinuousOn φ (Icc a t) := (continuousOn_const.sub hu_cont).norm.pow 2
  have hφ_deriv : ∀ s ∈ Ioo a t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hd := ((hasDerivAt_const s (u t)).sub (hu_diff_ioo s hs).hasDerivAt).norm_sq
    refine hd.congr_deriv ?_
    dsimp only [φ', Pi.sub_apply]
    rw [zero_sub, inner_neg_right]; ring
  have h_ibp : ∀ ε ∈ Ioo (0 : ℝ) (t - a),
      ∫ s in Ioo a (t - ε), (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)) =
        (t - a) ^ (-q) * φ a + (q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s) -
          ε ^ (-q) * φ (t - ε) := by
    intro ε hε
    have hatε : a < t - ε := by linarith [hε.2]
    let g : ℝ → ℝ := fun s ↦ (t - s) ^ (-q) * φ s
    let g' : ℝ → ℝ := fun s ↦
      q * (t - s) ^ (-1 - q) * φ s + (t - s) ^ (-q) * φ' s
    have hg_cont : ContinuousOn g (Icc a (t - ε)) :=
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
        Or.inl (by change t - s ≠ 0; linarith [hs.2, hε.1])).mul
        (hφ_cont.mono (Icc_subset_Icc_right (sub_le_self t hε.1.le)))
    have hg_deriv : ∀ s ∈ Ioo a (t - ε), HasDerivAt g (g' s) s := fun s hs ↦ by
      have hts : 0 < t - s := by linarith [hs.2, hε.1]
      have hd_sub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hd_pow : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (-q)) (q * (t - s) ^ (-1 - q)) s :=
        ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hts.ne')).comp s hd_sub).congr_deriv
          (by rw [show -q - 1 = -1 - q by ring]; ring)
      exact hd_pow.mul (hφ_deriv s ⟨hs.1, lt_trans hs.2 (sub_lt_self t hε.1)⟩)
    have h1_int : IntegrableOn (fun s ↦ q * (t - s) ^ (-1 - q) * φ s) (Ioo a (t - ε)) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      refine (continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun s hs ↦
          Or.inl (by change t - s ≠ 0; linarith [hs.2, hε.1]))).mul
        (hφ_cont.mono (Icc_subset_Icc_right (sub_le_self t hε.1.le)))
    have h2_int : IntegrableOn (fun s ↦ (t - s) ^ (-q) * φ' s) (Ioo a (t - ε)) := by
      have hdom : IntegrableOn (fun s ↦ (2 * (‖u t‖ + M)) * ‖(t - s) ^ (-q) • deriv u s‖)
          (Ioo a (t - ε)) :=
        (hu_rl_int.mono_set (Ioo_subset_Ioo_right (sub_le_self t hε.1.le))).norm.const_mul _
      have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-q) * φ' s)
          (volume.restrict (Ioo a (t - ε))) := by
        have hm1 : ContinuousOn (fun s ↦ (-2 : ℝ) • (u t - u s)) (Ioo a (t - ε)) :=
          continuousOn_const.smul ((continuousOn_const (c := u t)).sub
            (hu_cont.mono (Ioo_subset_Icc_self.trans
              (Icc_subset_Icc_right (sub_le_self t hε.1.le)))))
        have hm2 : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-q) • deriv u s)
            (volume.restrict (Ioo a (t - ε))) :=
          (hu_rl_int.mono_set (Ioo_subset_Ioo_right (sub_le_self t hε.1.le))).1
        refine (continuous_inner.comp_aestronglyMeasurable
          ((hm1.aestronglyMeasurable measurableSet_Ioo).prodMk hm2)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [φ']
        rw [inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]; ring
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hbd : ‖u t - u s‖ ≤ ‖u t‖ + M := by
        have := norm_sub_le (u t) (u s)
        have := hM s ⟨hs.1.le, (hs.2.trans (sub_lt_self t hε.1)).le⟩
        linarith
      have hrew :
          (t - s) ^ (-q) * φ' s = -(2 * inner ℝ (u t - u s) ((t - s) ^ (-q) • deriv u s)) := by
        dsimp only [φ']; rw [inner_smul_right]; ring
      rw [hrew, norm_neg, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    have hint_g' : IntervalIntegrable g' volume a (t - ε) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hatε.le).mpr (h1_int.add h2_int)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hatε.le hg_cont
      (fun s hs ↦ hg_deriv s hs) hint_g'
    rw [intervalIntegral.integral_of_le hatε.le, integral_Ioc_eq_integral_Ioo,
      integral_add h1_int h2_int] at hftc
    have h1' : (∫ s in Ioo a (t - ε), q * (t - s) ^ (-1 - q) * φ s) =
        q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have h2' : (∫ s in Ioo a (t - ε), (t - s) ^ (-q) * φ' s) =
        -∫ s in Ioo a (t - ε), (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [φ']; ring
    have hgb : g (t - ε) = ε ^ (-q) * φ (t - ε) := by dsimp [g]; rw [sub_sub_cancel]
    have hga : g a = (t - a) ^ (-q) * φ a := rfl
    rw [h1', h2', hgb, hga] at hftc
    calc ∫ s in Ioo a (t - ε), (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s))
        = (q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s) -
            ((q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s) +
              -∫ s in Ioo a (t - ε), (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s))) := by
          ring
      _ = (q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s) -
            (ε ^ (-q) * φ (t - ε) - (t - a) ^ (-q) * φ a) := by rw [hftc]
      _ = (t - a) ^ (-q) * φ a + (q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s) -
            ε ^ (-q) * φ (t - ε) := by ring
  have hdom_full : IntegrableOn (fun s ↦ (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)))
      (Ioo a t) := by
    have hmeas_full : AEStronglyMeasurable
        (fun s ↦ (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)))
        (volume.restrict (Ioo a t)) := by
      have hm1 : ContinuousOn (fun s ↦ (2 : ℝ) • (u t - u s)) (Ioo a t) :=
        continuousOn_const.smul ((continuousOn_const (c := u t)).sub
          (hu_cont.mono Ioo_subset_Icc_self))
      refine (continuous_inner.comp_aestronglyMeasurable
        ((hm1.aestronglyMeasurable measurableSet_Ioo).prodMk hu_rl_int.1)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      rw [inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]; ring
    refine (hu_rl_int.norm.const_mul (2 * (‖u t‖ + M))).mono' hmeas_full ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hbd : ‖u t - u s‖ ≤ ‖u t‖ + M := by
      have := norm_sub_le (u t) (u s)
      have := hM s (Ioo_subset_Icc_self hs)
      linarith
    have hrew : (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)) =
        2 * inner ℝ (u t - u s) ((t - s) ^ (-q) • deriv u s) := by
      rw [inner_smul_right]; ring
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
  have hge_neg : ∀ ε ∈ Ioo (0 : ℝ) (t - a),
      -(ε ^ (-q) * φ (t - ε)) ≤
        ∫ s in Ioo a (t - ε), (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)) := by
    intro ε hε
    rw [h_ibp ε hε]
    have hta_nn : 0 ≤ (t - a) ^ (-q) * φ a :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hat).le _) (sq_nonneg _)
    have hint_nn : 0 ≤ q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s :=
      mul_nonneg hq0.le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hs.2, hε.1]) _) (sq_nonneg _))
    calc -(ε ^ (-q) * φ (t - ε)) = 0 - ε ^ (-q) * φ (t - ε) := by ring
      _ ≤ (t - a) ^ (-q) * φ a + (q * ∫ s in Ioo a (t - ε), (t - s) ^ (-1 - q) * φ s) -
            ε ^ (-q) * φ (t - ε) := sub_le_sub_right (add_nonneg hta_nn hint_nn) _
  have htend_lhs : Tendsto (fun ε : ℝ ↦
        ∫ s in Ioo a (t - ε), (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)))
      (𝓝[>] 0)
      (𝓝 (∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)))) := by
    let F := fun s ↦ (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s))
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ s in Ioo a t, (Ioo a (t - ε)).indicator F s)
        (𝓝[>] 0) (𝓝 (∫ s in Ioo a t, F s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖F s‖)
        (Eventually.of_forall fun ε ↦ hdom_full.1.indicator measurableSet_Ioo)
        (Eventually.of_forall fun ε ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self _ _)
        hdom_full.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with ε hε
      have hmem : s ∈ Ioo a (t - ε) := ⟨hs.1, by linarith [hε.2]⟩
      exact (indicator_of_mem hmem F).symm
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hat)] with ε hε
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [hε.1]))]
  have htend_rhs : Tendsto (fun ε : ℝ ↦ -(ε ^ (-q) * φ (t - ε))) (𝓝[>] 0) (𝓝 0) := by
    have hderiv_t := hu_diff_t.hasDerivAt
    have hlim_ratio : Tendsto (fun ε : ℝ ↦ ‖u t - u (t - ε)‖ / ε) (𝓝[>] 0) (𝓝 ‖deriv u t‖) := by
      have hneg : Tendsto (fun ε : ℝ ↦ (-ε)⁻¹ • (u (t + (-ε)) - u t)) (𝓝[>] 0) (𝓝 (deriv u t)) := by
        have hcomp : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans (by simp),
            eventually_nhdsWithin_of_forall fun ε hε ↦ neg_ne_zero.mpr (mem_Ioi.mp hε).ne'⟩
        exact (hderiv_t.tendsto_slope_zero).comp hcomp
      refine hneg.norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_pos hε,
        show t + -ε = t - ε by ring, norm_sub_rev, div_eq_inv_mul]
    have hbd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖u t - u (t - ε)‖ ≤ (‖deriv u t‖ + 1) * ε := by
      filter_upwards [hlim_ratio (Iio_mem_nhds (by linarith : ‖deriv u t‖ < ‖deriv u t‖ + 1)),
        self_mem_nhdsWithin] with ε hε hε0
      exact (div_le_iff₀ hε0).mp hε.le
    have hup : Tendsto (fun ε : ℝ ↦ (‖deriv u t‖ + 1) ^ 2 * ε ^ (2 - q)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 - q)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 - q))) :=
        ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 - q)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow (by linarith : 2 - q ≠ 0)] at h0
      simpa using h0.const_mul ((‖deriv u t‖ + 1) ^ 2)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
    filter_upwards [hbd_ev, self_mem_nhdsWithin] with ε hε hε0
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε0 _),
      abs_of_nonneg (sq_nonneg _)]
    calc ε ^ (-q) * φ (t - ε) ≤ ε ^ (-q) * ((‖deriv u t‖ + 1) * ε) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε 2)
            (Real.rpow_pos_of_pos hε0 _).le
      _ = (‖deriv u t‖ + 1) ^ 2 * (ε ^ (-q) * ε ^ (2 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ε 2, Nat.cast_ofNat]; ring
      _ = (‖deriv u t‖ + 1) ^ 2 * ε ^ (2 - q) := by
          rw [← Real.rpow_add hε0]; congr 2; ring
  have hge0 : 0 ≤ ∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)) :=
    le_of_tendsto_of_tendsto htend_rhs htend_lhs (by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hat)] with ε hε using hge_neg ε hε)
  have h1_int : IntegrableOn (fun s ↦ (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s)))
      (Ioo a t) := by
    have hm : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s)))
        (volume.restrict (Ioo a t)) :=
      (continuous_inner.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const (b := (2 : ℝ) • u t)).prodMk hu_rl_int.1)).congr
        (Eventually.of_forall fun s ↦ by
          dsimp only; rw [inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]; ring)
    refine (hu_rl_int.norm.const_mul (2 * ‖u t‖)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    calc ‖(t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s))‖
        = |2 * inner ℝ (u t) ((t - s) ^ (-q) • deriv u s)| := by
          rw [inner_smul_right, Real.norm_eq_abs]; ring_nf
      _ ≤ 2 * (‖u t‖ * ‖(t - s) ^ (-q) • deriv u s‖) := by
          rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
            zero_le_two
      _ = (2 * ‖u t‖) * ‖(t - s) ^ (-q) • deriv u s‖ := by ring
  have h2_int : IntegrableOn (fun s ↦ (t - s) ^ (-q) * (2 * inner ℝ (u s) (deriv u s)))
      (Ioo a t) := by
    refine (h1_int.sub hdom_full).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    change (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s)) -
      (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s)) = _
    rw [inner_sub_left]; ring
  have hsplit : (∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t - u s) (deriv u s))) =
      (∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s))) -
        ∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u s) (deriv u s)) := by
    rw [← integral_sub h1_int h2_int]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [inner_sub_left]; ring
  have hcap_u : 2 * inner ℝ (u t) (caputoDeriv q a u t) =
      (Real.Gamma (1 - q))⁻¹ *
        ∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s)) := by
    have hrl_q : IntegrableOn (fun s ↦ ((t - s) ^ (1 - q - 1) / Real.Gamma (1 - q)) • deriv u s)
        (Ioo a t) := by
      rw [riemannLiouvilleIntegrable_iff] at hu_rl; exact hu_rl
    have hcomm := ((innerSL ℝ (u t)).integral_comp_comm hrl_q).symm
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    change 2 * (innerSL ℝ (u t)) (∫ s in Ioo a t,
        ((t - s) ^ (1 - q - 1) / Real.Gamma (1 - q)) • deriv u s) = _
    rw [hcomm, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    change 2 * inner ℝ (u t) (((t - s) ^ (1 - q - 1) / Real.Gamma (1 - q)) • deriv u s) = _
    rw [inner_smul_right, show 1 - q - 1 = -q by ring, div_eq_inv_mul]; ring
  have hcap_sq : caputoDeriv q a (fun s ↦ ‖u s‖ ^ 2) t =
      (Real.Gamma (1 - q))⁻¹ *
        ∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u s) (deriv u s)) := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hdn : deriv (fun x ↦ ‖u x‖ ^ 2) s = 2 * inner ℝ (u s) (deriv u s) :=
      ((hu_diff_ioo s hs).hasDerivAt.norm_sq).deriv
    rw [hdn, smul_eq_mul, show 1 - q - 1 = -q by ring, div_eq_inv_mul]; ring
  rw [hcap_u, hcap_sq]
  have hdiv : 0 ≤ (Real.Gamma (1 - q))⁻¹ *
      ((∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s))) -
        ∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u s) (deriv u s))) :=
    mul_nonneg (inv_nonneg.mpr hG.le) (hsplit ▸ hge0)
  linarith [mul_sub (Real.Gamma (1 - q))⁻¹
    (∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u t) (deriv u s)))
    (∫ s in Ioo a t, (t - s) ^ (-q) * (2 * inner ℝ (u s) (deriv u s)))]

/-- Scalar specialization of `MeasureTheory.caputoDeriv_norm_sq_le_of_differentiableAt`:
${}^C D_{a^+}^q (u^2)(t) \le 2 u(t) ({}^C D_{a^+}^q u)(t)$. -/
theorem caputoDeriv_sq_le_of_differentiableAt {q a t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hat : a < t) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a t))
    (hu_diff_ioo : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s) (hu_diff_t : DifferentiableAt ℝ u t)
    (hu_rl : RiemannLiouvilleIntegrable (1 - q) a (deriv u) t) :
    caputoDeriv q a (fun s ↦ u s ^ 2) t ≤ 2 * u t * caputoDeriv q a u t := by
  have h := caputoDeriv_norm_sq_le_of_differentiableAt hq0 hq1 hat hu_cont hu_diff_ioo
    hu_diff_t hu_rl
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at h
  linarith

/-- If $0 < \mu < 1$, $a \le x$, and `deriv f` is Bochner integrable on $(a, x)$, then
`caputoDeriv μ a f` is $\mu$-Riemann–Liouville integrable at $x$. -/
theorem riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ a x : ℝ} {f : ℝ → E} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hax : a ≤ x)
    (hint : IntegrableOn (deriv f) (Ioo a x)) :
    RiemannLiouvilleIntegrable μ a (caputoDeriv μ a f) x := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · exact riemannLiouvilleIntegrable_of_le le_rfl _
  rw [riemannLiouvilleIntegrable_iff]
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ0
  have hG1μ : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos h1μ
  let μm : Measure ℝ := volume.restrict (Ioo a x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let k₁ : ℝ → ℝ := fun v ↦ v ^ (μ - 1) / Real.Gamma μ
  let k₂ : ℝ → ℝ := fun v ↦ v ^ (1 - μ - 1) / Real.Gamma (1 - μ)
  let G : ℝ × ℝ → E := fun p ↦ (k₁ (x - p.1) * k₂ (p.1 - p.2)) • deriv f p.2
  let K : ℝ × ℝ → E := S.indicator G
  have hk₁ : Measurable k₁ := ((measurable_id.pow_const _).div_const _)
  have hk₂ : Measurable k₂ := ((measurable_id.pow_const _).div_const _)
  have hK_meas : AEStronglyMeasurable K (μm.prod μm) :=
    (((hk₁.comp (measurable_const.sub measurable_fst)).mul
      (hk₂.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.smul
        hint.1.comp_snd).indicator hS
  have hbeta_int : ∀ s ∈ Ioo a x, IntegrableOn (fun t ↦ k₁ (x - t) * k₂ (t - s)) (Ioo s x) := by
    intro s hs
    have hbeta := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := s) (q := x) (α := 1 - μ - 1) (β := μ - 1) (by linarith) (by linarith)
    have hint_pow : IntegrableOn (fun t ↦ (x - t) ^ (μ - 1) * (t - s) ^ (1 - μ - 1)) (Ioo s x) := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp (hbeta.congr fun t ht ↦ ?_)
      rw [uIoc_of_le hs.2.le] at ht
      rw [abs_of_pos (sub_pos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
    refine (hint_pow.const_mul (Real.Gamma μ * Real.Gamma (1 - μ))⁻¹).congr
      (Eventually.of_forall fun t ↦ by dsimp only [k₁, k₂]; ring)
  have hbeta_eval : ∀ s ∈ Ioo a x, ∫ t in Ioo s x, k₁ (x - t) * k₂ (t - s) = 1 := by
    intro s hs
    have hpull : (∫ t in Ioo s x, k₁ (x - t) * k₂ (t - s)) = (Real.Gamma (1 - μ))⁻¹ *
        riemannLiouvilleIntegral μ s (fun t ↦ (t - s) ^ (1 - μ - 1)) x := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [k₁, k₂]; rw [smul_eq_mul]; ring
    rw [hpull, riemannLiouvilleIntegral_sub_rpow hμ0 (by linarith : -1 < 1 - μ - 1) hs.2,
      show 1 - μ - 1 + 1 = 1 - μ by ring, show μ + (1 - μ - 1) + 1 = 1 by ring,
      show μ + (1 - μ - 1) = 0 by ring, Real.rpow_zero, Real.Gamma_one, div_one, mul_one,
      inv_mul_cancel₀ hG1μ.ne']
  have hslice_norm : ∀ s ∈ Ioo a x, ∫ t in Ioo a x, ‖K (t, s)‖ = ‖deriv f s‖ := by
    intro s hs
    have hcongr : (∫ t in Ioo a x, ‖K (t, s)‖) =
        ∫ t in Ioo a x,
          (Ioo s x).indicator (fun t ↦ (k₁ (x - t) * k₂ (t - s)) * ‖deriv f s‖) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      by_cases hst : s < t
      · have hmem : t ∈ Ioo s x := ⟨hst, ht.2⟩
        have hnn1 : 0 ≤ k₁ (x - t) :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hGμ.le
        have hnn2 : 0 ≤ k₂ (t - s) :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr hst).le _) hG1μ.le
        simp [K, S, G, hst, hmem, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn1,
          abs_of_nonneg hnn2]
      · simp [K, S, hst]
    rw [hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
      integral_mul_const, hbeta_eval s hs, one_mul]
  have hK_int : Integrable K (μm.prod μm) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s x ⊆ Ioo a x := Ioo_subset_Ioo_left hs.1.le
      have hint_ind : Integrable
          ((Ioo s x).indicator fun t ↦ (k₁ (x - t) * k₂ (t - s)) • deriv f s) μm := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact ((hbeta_int s hs).smul_const (deriv f s))
      refine hint_ind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · simp [K, S, G, hst, ht.2]
      · simp [K, S, G, hst]
    · refine hint.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hslice_norm s hs).symm
  refine hK_int.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : Ioo a t ⊆ Ioo a x := Ioo_subset_Ioo_right ht.2.le
  have hcongr : (∫ s in Ioo a x, K (t, s)) = ∫ s in Ioo a x,
      (Ioo a t).indicator (fun s ↦ k₁ (x - t) • (k₂ (t - s) • deriv f s)) s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    by_cases hst : s < t
    · simp [K, S, G, hst, hs.1, smul_smul]
    · simp [K, S, hst]
  rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    integral_smul]
  rfl

end MeasureTheory

namespace ODE

open Filter MeasureTheory Set
open scoped Real Topology

private lemma integrableOn_deriv_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℝ} {y : ℝ → H} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ y s) (hy_int : IntegrableOn (deriv y) (Ioo 0 T)) :
    IntegrableOn (deriv fun r ↦ ‖y r‖ ^ 2) (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hd_eq : ∀ s ∈ Ioo 0 T, deriv (fun r ↦ ‖y r‖ ^ 2) s = 2 * inner ℝ (y s) (deriv y s) :=
    fun s hs ↦ ((hy_diff s hs).hasDerivAt.norm_sq).deriv
  have hm : AEStronglyMeasurable (deriv fun r ↦ ‖y r‖ ^ 2) (volume.restrict (Ioo 0 T)) := by
    have hm1 : ContinuousOn (fun s ↦ (2 : ℝ) • y s) (Ioo 0 T) :=
      continuousOn_const.smul (hy_cont.mono Ioo_subset_Icc_self)
    refine (continuous_inner.comp_aestronglyMeasurable
      ((hm1.aestronglyMeasurable measurableSet_Ioo).prodMk hy_int.1)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]; exact (hd_eq s hs).symm
  refine (hy_int.norm.const_mul (2 * M)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [hd_eq s hs, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
  gcongr
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _))

/-- Energy non-increase for a local Caputo solution satisfying `⟪y s, f (y s)⟫_ℝ ≤ 0` on
`[0, T]`. -/
theorem IsCaputoLocalSol.norm_sq_le_of_inner_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q : ℝ} {f : H → H} {T : ℝ} {y : ℝ → H}
    (hq0 : 0 < q) (hq1 : q < 1) (hy : IsCaputoLocalSol q f T y)
    (hnonpos : ∀ s ∈ Ioo 0 T, inner ℝ (y s) (f (y s)) ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ ^ 2 ≤ ‖y 0‖ ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  have hy_sub : IsCaputoLocalSol q f t y := hy.restrict_Icc ht.1 ht.2
  have hint_sq : IntegrableOn (deriv fun r ↦ ‖y r‖ ^ 2) (Ioo 0 t) :=
    integrableOn_deriv_norm_sq hy_sub.continuousOn
      (fun s hs ↦ hy_sub.differentiableAt hs) hy_sub.integrableOn_deriv
  have hinv := riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hq0 hq1 ht0.le
    (hy_sub.continuousOn.norm.pow 2)
    (fun s hs ↦ ((hy_sub.differentiableAt hs).hasDerivAt.norm_sq).differentiableAt) hint_sq
  change riemannLiouvilleIntegral q 0 (caputoDeriv q 0 fun r ↦ ‖y r‖ ^ 2) t =
    ‖y t‖ ^ 2 - ‖y 0‖ ^ 2 at hinv
  have hcap_le : ∀ s ∈ Ioo 0 t, caputoDeriv q 0 (fun r ↦ ‖y r‖ ^ 2) s ≤ 0 := fun s hs ↦ by
    have hle := caputoDeriv_norm_sq_le_of_differentiableAt hq0 hq1 hs.1
      (hy_sub.continuousOn.mono (Icc_subset_Icc_right hs.2.le))
      (fun r hr ↦ hy_sub.differentiableAt ⟨hr.1, hr.2.trans hs.2⟩)
      (hy_sub.differentiableAt hs) (hy_sub.riemannLiouvilleIntegrable hs)
    rw [hy_sub.caputoDeriv_eq hs] at hle
    exact hle.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (hnonpos s ⟨hs.1, hs.2.trans_le ht.2⟩))
  have hrl_nonpos : riemannLiouvilleIntegral q 0 (caputoDeriv q 0 fun r ↦ ‖y r‖ ^ 2) t ≤ 0 := by
    have hnn := riemannLiouvilleIntegral_nonneg (a := 0) (x := t)
      (f := -caputoDeriv q 0 fun r ↦ ‖y r‖ ^ 2) hq0 fun s hs ↦ neg_nonneg.mpr (hcap_le s hs)
    rw [riemannLiouvilleIntegral_neg] at hnn
    linarith
  linarith [hinv]

/-- Quadratic fractional Gronwall bound for a local Caputo solution satisfying
$\langle y(s), f(y(s)) \rangle_{\mathbb{R}} \le c \lVert y(s) \rVert^2 + b$ ($c, b \ge 0$). -/
theorem IsCaputoLocalSol.norm_sq_le_of_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q c b : ℝ} {f : H → H} {T : ℝ} {y : ℝ → H}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 ≤ c) (hb : 0 ≤ b) (hy : IsCaputoLocalSol q f T y)
    (hle : ∀ s ∈ Ioo 0 T, inner ℝ (y s) (f (y s)) ≤ c * ‖y s‖ ^ 2 + b)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ ^ 2 ≤ (‖y 0‖ ^ 2 + 2 * b * t ^ q / Real.Gamma (q + 1)) *
      Real.mittagLefflerOne q (2 * c * t ^ q) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [Real.zero_rpow hq0.ne']
  have hy_sub : IsCaputoLocalSol q f t y := hy.restrict_Icc ht.1 ht.2
  let u : ℝ → ℝ := fun r ↦ ‖y r‖ ^ 2
  have hu_cont : ContinuousOn u (Icc 0 t) := hy_sub.continuousOn.norm.pow 2
  have hint_sq : IntegrableOn (deriv u) (Ioo 0 t) :=
    integrableOn_deriv_norm_sq hy_sub.continuousOn
      (fun s hs ↦ hy_sub.differentiableAt hs) hy_sub.integrableOn_deriv
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hG1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c₀ : ℝ := u 0 + 2 * b * t ^ q / Real.Gamma (q + 1)
  have hstep : ∀ r ∈ Ioc 0 t,
      u r ≤ c₀ * r ^ ((1 : ℝ) - 1) +
        (2 * c / Real.Gamma q) * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s := by
    intro r hr
    have hy_r : IsCaputoLocalSol q f r y := hy_sub.restrict_Icc hr.1.le hr.2
    have hinv := riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hq0 hq1 hr.1.le
      (hu_cont.mono (Icc_subset_Icc_right hr.2))
      (fun s hs ↦ ((hy_r.differentiableAt hs).hasDerivAt.norm_sq).differentiableAt)
      (hint_sq.mono_set (Ioo_subset_Ioo_right hr.2))
    change riemannLiouvilleIntegral q 0 (caputoDeriv q 0 u) r = u r - u 0 at hinv
    have hrl_cap : RiemannLiouvilleIntegrable q 0 (caputoDeriv q 0 u) r :=
      riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv hq0 hq1 hr.1.le
        (hint_sq.mono_set (Ioo_subset_Ioo_right hr.2))
    have hrl_rhs : RiemannLiouvilleIntegrable q 0 (fun s ↦ 2 * c * u s + 2 * b) r :=
      ((continuousOn_const.mul (hu_cont.mono (Icc_subset_Icc_right hr.2))).add
        continuousOn_const).riemannLiouvilleIntegrable hq0
    have hcap_le : ∀ s ∈ Ioo 0 r, caputoDeriv q 0 u s ≤ 2 * c * u s + 2 * b := fun s hs ↦ by
      have hcd := caputoDeriv_norm_sq_le_of_differentiableAt hq0 hq1 hs.1
        (hy_r.continuousOn.mono (Icc_subset_Icc_right hs.2.le))
        (fun τ hτ ↦ hy_r.differentiableAt ⟨hτ.1, hτ.2.trans hs.2⟩)
        (hy_r.differentiableAt hs) (hy_r.riemannLiouvilleIntegrable hs)
      rw [hy_r.caputoDeriv_eq hs] at hcd
      exact hcd.trans (by linarith [hle s ⟨hs.1, (hs.2.trans_le hr.2).trans_le ht.2⟩])
    have hmono := riemannLiouvilleIntegral_mono_on hq0 hrl_cap hrl_rhs hcap_le
    rw [hinv] at hmono
    have hrl_u : RiemannLiouvilleIntegrable q 0 u r :=
      (hu_cont.mono (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hq0
    have hrl_b : RiemannLiouvilleIntegrable q 0 (fun _ ↦ 2 * b) r :=
      ContinuousOn.riemannLiouvilleIntegrable hq0 continuousOn_const
    have hadd : riemannLiouvilleIntegral q 0 (fun s ↦ 2 * c * u s + 2 * b) r =
        (2 * c) * riemannLiouvilleIntegral q 0 u r +
          (r ^ q / Real.Gamma (q + 1)) * (2 * b) := by
      change riemannLiouvilleIntegral q 0 ((2 * c) • u + fun _ ↦ 2 * b) r = _
      rw [riemannLiouvilleIntegral_add (hrl_u.smul (2 * c)) hrl_b,
        riemannLiouvilleIntegral_const_smul, smul_eq_mul,
        riemannLiouvilleIntegral_const hq0 hr.1.le (2 * b), sub_zero, smul_eq_mul]
    have hrl_int : riemannLiouvilleIntegral q 0 u r =
        (Real.Gamma q)⁻¹ * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s := by
      rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hr.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]; ring
    have hrpow : r ^ q ≤ t ^ q := Real.rpow_le_rpow hr.1.le hr.2 hq0.le
    have hbd_b : r ^ q / Real.Gamma (q + 1) * (2 * b) ≤ 2 * b * t ^ q / Real.Gamma (q + 1) := by
      have h1 : r ^ q * (2 * b) / Real.Gamma (q + 1) ≤ t ^ q * (2 * b) / Real.Gamma (q + 1) := by
        gcongr
      calc r ^ q / Real.Gamma (q + 1) * (2 * b) = r ^ q * (2 * b) / Real.Gamma (q + 1) := by ring
        _ ≤ t ^ q * (2 * b) / Real.Gamma (q + 1) := h1
        _ = 2 * b * t ^ q / Real.Gamma (q + 1) := by ring
    rw [hadd, hrl_int] at hmono
    have hsub1 : r ^ ((1 : ℝ) - 1) = 1 := by simp
    rw [hsub1, mul_one]
    dsimp only [c₀]
    calc u r = u 0 + (u r - u 0) := by ring
      _ ≤ u 0 + ((2 * c) * ((Real.Gamma q)⁻¹ * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s) +
            r ^ q / Real.Gamma (q + 1) * (2 * b)) := by linarith
      _ ≤ (u 0 + 2 * b * t ^ q / Real.Gamma (q + 1)) +
            (2 * c / Real.Gamma q) * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s := by
          have : (2 * c) * ((Real.Gamma q)⁻¹ * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s) =
              (2 * c / Real.Gamma q) * ∫ s in (0 : ℝ)..r, (r - s) ^ (q - 1) * u s := by ring
          linarith
  have hgron := fractional_gronwall_rpow_mittagLeffler (β := q) (γ := 1) (b := t)
    (c := c₀) (w := 2 * c / Real.Gamma q) (u := u) (g := fun _ ↦ 2 * c / Real.Gamma q)
    hq0 zero_lt_one (by dsimp only [c₀]; positivity)
    (fun _ _ ↦ sq_nonneg _) (hu_cont.intervalIntegrable_of_Icc ht0.le)
    (fun _ _ ↦ by positivity) monotoneOn_const hstep ⟨ht0, le_rfl⟩ le_rfl
  rw [Real.Gamma_one, mul_one, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one,
    show (2 * c / Real.Gamma q) * Real.Gamma q * t ^ q = 2 * c * t ^ q by
      field_simp [hG.ne']] at hgron
  simpa [u, c₀, Real.mittagLefflerOne_def] using hgron

/-- Local inner-product dissipativity on a ball implies `ODE.IsCaputoLyapunovStable`. -/
theorem isCaputoLyapunovStable_of_inner_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q r : ℝ} {f : H → H} {xₑ : H}
    (hq0 : 0 < q) (hq1 : q < 1) (hxₑ : f xₑ = 0) (hr : 0 < r)
    (hdiss : ∀ x, ‖x - xₑ‖ < r → inner ℝ (x - xₑ) (f x) ≤ 0) :
    IsCaputoLyapunovStable q f xₑ := by
  rw [← isCaputoLyapunovStable_sub_const_iff]
  refine ⟨by simp [hxₑ], fun ε hε ↦ ?_⟩
  let ρ : ℝ := min (ε / 2) (r / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
  refine ⟨ρ, hρ_pos, fun T hT y hy h0 t ht ↦ ?_⟩
  let S : Set ℝ := Icc 0 T ∩ (fun s ↦ ‖y s‖) ⁻¹' Ici ρ
  by_cases hS : S.Nonempty
  · exfalso
    have hS_closed : IsClosed S :=
      hy.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS hS_bdd
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with h0eq | hpos
      · exfalso
        have hlt : ‖y 0‖ < ρ := by simpa using h0
        have hge : ρ ≤ ‖y 0‖ := h0eq ▸ ht₁_mem.2
        linarith
      · exact hpos
    have hball : ∀ s ∈ Ioo 0 t₁, ‖y s‖ < r := fun s hs ↦ by
      have hs_not : s ∉ S := fun hsm ↦ by linarith [csInf_le hS_bdd hsm, hs.2]
      have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩
      have hlt : ‖y s‖ < ρ := not_le.mp fun hle ↦ hs_not ⟨hs_icc, hle⟩
      exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    have hsq := (hy.restrict_Icc ht₁_mem.1.1 ht₁_mem.1.2).norm_sq_le_of_inner_nonpos hq0 hq1
      (fun s hs ↦ by
        have h := hdiss (xₑ + y s) (by simpa using hball s hs)
        simpa using h)
      ⟨ht₁_mem.1.1, le_rfl⟩
    have h0' : ‖y 0‖ < ρ := by simpa using h0
    have hge : ρ ≤ ‖y t₁‖ := ht₁_mem.2
    have hsq1 : ρ ^ 2 ≤ ‖y t₁‖ ^ 2 := by nlinarith
    have hsq2 : ‖y 0‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (y 0)]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hnot : t ∉ S := by simp [hS]
    have hlt : ‖y t‖ < ρ := not_le.mp fun hle ↦ hnot ⟨ht, hle⟩
    simpa using hlt.trans_le ((min_le_left _ _).trans (by linarith))

/-- Coordinatewise positive-weight scaling equivalence on `EuclideanSpace ℝ ι`, with weights
`w i > 0` mapping `x i ↦ √(w i) * x i`. -/
noncomputable def weightedEuclideanEquiv {ι : Type*} (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι where
  toFun x := (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ Real.sqrt (w i) * x i)
  invFun y := (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ (Real.sqrt (w i))⁻¹ * y i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by
    ext i
    have hsq : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    simp [inv_mul_cancel_left₀ hsq]
  right_inv y := by
    ext i
    have hsq : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    simp [mul_inv_cancel_left₀ hsq]
  continuous_toFun := (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_const.mul
      ((continuous_apply i).comp (EuclideanSpace.equiv ι ℝ).continuous))
  continuous_invFun := (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_const.mul
      ((continuous_apply i).comp (EuclideanSpace.equiv ι ℝ).continuous))

@[simp] theorem weightedEuclideanEquiv_apply {ι : Type*} (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ ι) (i : ι) :
    weightedEuclideanEquiv w hw x i = Real.sqrt (w i) * x i := by rfl

@[simp] theorem weightedEuclideanEquiv_symm_apply {ι : Type*} (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ ι) (i : ι) :
    (weightedEuclideanEquiv w hw).symm x i = (Real.sqrt (w i))⁻¹ * x i := by rfl

/-- Weighted squared norm identity under `weightedEuclideanEquiv`. -/
theorem weightedEuclideanEquiv_norm_sq {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ ι) :
    ‖weightedEuclideanEquiv w hw x‖ ^ 2 = ∑ i, w i * x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedEuclideanEquiv_apply, mul_pow, Real.sq_sqrt (hw i).le]

/-- Weighted inner product identity under `weightedEuclideanEquiv`. -/
theorem weightedEuclideanEquiv_inner {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (weightedEuclideanEquiv w hw x) (weightedEuclideanEquiv w hw y) =
      ∑ i, w i * (x i * y i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, weightedEuclideanEquiv_apply]
  calc Real.sqrt (w i) * y i * (Real.sqrt (w i) * x i) =
        Real.sqrt (w i) ^ 2 * (x i * y i) := by ring
    _ = w i * (x i * y i) := by rw [Real.sq_sqrt (hw i).le]

/-- Coordinate-weighted quadratic Lyapunov monotonicity along local Caputo solutions on
`EuclideanSpace ℝ ι`. -/
theorem IsCaputoLocalSol.weighted_sq_le_of_nonpos {ι : Type*} [Fintype ι] {q : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ ι} (hq0 : 0 < q) (hq1 : q < 1)
    (hy : IsCaputoLocalSol q f T y)
    (hnonpos : ∀ s ∈ Ioo 0 T, ∑ i, w i * y s i * f (y s) i ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, w i * y t i ^ 2 ≤ ∑ i, w i * y 0 i ^ 2 := by
  let e := weightedEuclideanEquiv w hw
  have hz : IsCaputoLocalSol q (fun u ↦ e (f (e.symm u))) T (fun s ↦ e (y s)) :=
    (isCaputoLocalSol_conj_iff e).mpr (by simpa [e.symm_apply_apply] using hy)
  have hle := hz.norm_sq_le_of_inner_nonpos hq0 hq1 (fun s hs ↦ by
    rw [e.symm_apply_apply, weightedEuclideanEquiv_inner]
    simpa [mul_assoc] using hnonpos s hs) ht
  simpa [e, weightedEuclideanEquiv_norm_sq] using hle

/-- Coordinate-weighted quadratic fractional Gronwall bound along local Caputo solutions on
`EuclideanSpace ℝ ι`. -/
theorem IsCaputoLocalSol.weighted_sq_le_mul_mittagLeffler {ι : Type*} [Fintype ι] {q c b : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) (hb : 0 ≤ b)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ} {y : ℝ → EuclideanSpace ℝ ι}
    (hq0 : 0 < q) (hq1 : q < 1) (hy : IsCaputoLocalSol q f T y)
    (hle : ∀ s ∈ Ioo 0 T, ∑ i, w i * y s i * f (y s) i ≤ c * (∑ i, w i * y s i ^ 2) + b)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, w i * y t i ^ 2 ≤ (∑ i, w i * y 0 i ^ 2 + 2 * b * t ^ q / Real.Gamma (q + 1)) *
      Real.mittagLefflerOne q (2 * c * t ^ q) := by
  let e := weightedEuclideanEquiv w hw
  have hz : IsCaputoLocalSol q (fun u ↦ e (f (e.symm u))) T (fun s ↦ e (y s)) :=
    (isCaputoLocalSol_conj_iff e).mpr (by simpa [e.symm_apply_apply] using hy)
  have hgr := hz.norm_sq_le_of_inner_le hq0 hq1 hc hb (fun s hs ↦ by
    rw [e.symm_apply_apply, weightedEuclideanEquiv_inner, weightedEuclideanEquiv_norm_sq]
    simpa [mul_assoc] using hle s hs) ht
  simpa [e, weightedEuclideanEquiv_norm_sq] using hgr

/-- Coordinate-weighted quadratic Lyapunov stability on a ball around `xₑ` in
`EuclideanSpace ℝ ι`. -/
theorem isCaputoLyapunovStable_of_weighted_sq_lyapunov {ι : Type*} [Fintype ι] {q r : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {xₑ : EuclideanSpace ℝ ι} (hq0 : 0 < q) (hq1 : q < 1) (hxₑ : f xₑ = 0) (hr : 0 < r)
    (hdiss : ∀ x, ‖x - xₑ‖ < r → ∑ i, w i * (x i - xₑ i) * f x i ≤ 0) :
    IsCaputoLyapunovStable q f xₑ := by
  let e := weightedEuclideanEquiv w hw
  let C : ℝ := ‖(e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ + 1
  have hC : 0 < C := by positivity
  rw [← isCaputoLyapunovStable_conj_iff e]
  refine isCaputoLyapunovStable_of_inner_nonpos hq0 hq1 (by simp [hxₑ]) (div_pos hr hC)
    fun z hz ↦ ?_
  have hdist : ‖e.symm z - xₑ‖ < r := by
    calc ‖e.symm z - xₑ‖ = ‖(e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (z - e xₑ)‖ := by
          rw [map_sub, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
      _ ≤ ‖(e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ * ‖z - e xₑ‖ :=
          (e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).le_opNorm (z - e xₑ)
      _ ≤ C * ‖z - e xₑ‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one) (norm_nonneg _)
      _ < C * (r / C) := by gcongr
      _ = r := mul_div_cancel₀ r hC.ne'
  have hsub : z - e xₑ = e (e.symm z - xₑ) := by rw [map_sub, e.apply_symm_apply]
  rw [hsub, weightedEuclideanEquiv_inner]
  simpa [mul_assoc] using hdiss (e.symm z) hdist

end ODE
