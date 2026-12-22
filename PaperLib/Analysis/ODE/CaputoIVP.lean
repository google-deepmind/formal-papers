module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Caputo Fractional Differential Equations: Volterra Equivalence, Uniqueness, and Global Solvability

Develops the foundational analytical theory of scalar Caputo fractional initial value problems of
order $\alpha > 0$,
$$({}^C D_{0^+}^\alpha x)(t) = f(x(t)), \qquad x(0) = x_0,$$
formulated on $[0, T)$ and $[0, \infty)$ via the equivalent Volterra integral equation
$x(t) = x_0 + (I_{0^+}^\alpha (f \circ x))(t)$.

## Main declarations

- `ODE.SolvesCaputoIVPOn`, `ODE.solvesCaputoIVPOn_def`, `ODE.solvesCaputoIVPOn_iff`,
  `ODE.SolvesCaputoIVPOn.continuousOn`, `ODE.SolvesCaputoIVPOn.apply_zero`,
  `ODE.SolvesCaputoIVPOn.eq_at`, `ODE.SolvesCaputoIVPOn.mono_right`,
  `ODE.SolvesCaputoIVPOn.congr`, `ODE.SolvesCaputoIVPOn.congr_of_pos`,
  `ODE.SolvesCaputoIVP`, `ODE.solvesCaputoIVP_def`, `ODE.solvesCaputoIVP_iff`,
  `ODE.SolvesCaputoIVP.continuousOn`, `ODE.SolvesCaputoIVP.continuousOn_Icc`,
  `ODE.SolvesCaputoIVP.apply_zero`, `ODE.SolvesCaputoIVP.eq_at`,
  `ODE.SolvesCaputoIVP.congr`, `ODE.SolvesCaputoIVP.solvesCaputoIVPOn`,
  `ODE.solvesCaputoIVP_of_forall_pos_solvesCaputoIVPOn`,
  `ODE.solvesCaputoIVP_iff_forall_solvesCaputoIVPOn`, `ODE.solvesCaputoIVP_const_of_eq_zero`:
  Volterra–Caputo IVP predicates on $[0, T)$ and $[0, \infty)$ and stationary equilibria.
- `ODE.solvesCaputoIVPOn_of_caputoDeriv`, `ODE.solvesCaputoIVP_of_caputoDeriv`,
  `ODE.riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn_of_continuousOn`,
  `ODE.riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn`,
  `ODE.caputoDeriv_eq_of_solvesCaputoIVPOn_of_continuousOn`,
  `ODE.caputoDeriv_eq_of_solvesCaputoIVPOn`: classical $C^1$ Caputo and Riemann–Liouville
  differential–integral bridges for $0 < \alpha < 1$.
- `ODE.SolvesCaputoIVPOn.eqOn_Ico_of_lipschitz`,
  `ODE.SolvesCaputoIVPOn.eqOn_Ico_of_locallyLipschitz`,
  `ODE.SolvesCaputoIVPOn.eqOn_Ico_of_contDiff`,
  `ODE.SolvesCaputoIVP.eqOn_Ici_of_lipschitzOn`,
  `ODE.SolvesCaputoIVP.eqOn_Ici_of_lipschitz`,
  `ODE.SolvesCaputoIVP.eqOn_Ici_of_locallyLipschitz`,
  `ODE.SolvesCaputoIVP.eqOn_Ici_of_contDiff`: uniqueness via the weakly singular fractional
  Grönwall inequality.
- `ODE.clampIcc`, `ODE.clampIcc_def`, `ODE.clampIcc_apply`, `ODE.clampIcc_mem_Icc`,
  `ODE.clampIcc_of_mem`, `ODE.continuous_clampIcc`, `ODE.abs_clampIcc_sub_clampIcc_le`,
  `ODE.abs_comp_clampIcc_sub_le`, `ODE.abs_comp_clampIcc_sub_le_max`: interval clamping and
  Lipschitz extension API.
- `ODE.inv_gamma_mul_integral_rpow_mul_exp_le`, `ODE.riemannLiouvilleIntegral_exp_le`,
  `ODE.exists_tendsto_picardIterates_Icc`, `ODE.existsUnique_solvesCaputoIVPOn_Icc`,
  `ODE.existsUnique_solvesCaputoIVPOn`, `ODE.exists_solvesCaputoIVP_of_lipschitz`,
  `ODE.existsUnique_solvesCaputoIVP_of_lipschitz`, `ODE.caputoIVPSolution`,
  `ODE.solvesCaputoIVP_caputoIVPSolution`, `ODE.eqOn_caputoIVPSolution_of_solvesCaputoIVP`:
  Bielecki weighted contraction, Picard iteration convergence, and global well-posedness for
  globally Lipschitz drifts.
- `ODE.solvesCaputoIVP_comp_clampIcc`, `ODE.solvesCaputoIVPOn_clampIcc_of_mem_Icc`,
  `ODE.solvesCaputoIVP_clampIcc_of_mem_Icc`,
  `ODE.eqOn_Ico_caputoIVPSolution_clampIcc_of_mem_Icc`,
  `ODE.eqOn_Ici_caputoIVPSolution_clampIcc_of_mem_Icc`: clamped locally-Lipschitz global
  extensions and agreement with unclamped solutions.
- `ODE.solvesCaputoIVP_rpow_div_gamma_add_one`, `ODE.caputoIVPSolution_const_one`,
  `ODE.not_solvesCaputoIVP_const_zero_one`: domain-authentic positive and negative witnesses.

## References

* Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia, *A comparative study of three
  mathematical approaches applied to the reversal of AMR*, arXiv:2411.05235 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Volterra–Caputo IVP Definitions and Basic API -/

section Definitions

/-- A curve `x : ℝ → ℝ` solves the Caputo fractional initial value problem of order `α` with
drift `f` and initial value `x₀` on `[0, T)` in Volterra integral form if `x` is continuous on
`Set.Ico 0 T`, satisfies `x 0 = x₀`, and satisfies `x t = x₀ + I_{0^+}^α (f ∘ x)(t)` for all
`t ∈ Set.Ico 0 T`. -/
def SolvesCaputoIVPOn (α : ℝ) (f : ℝ → ℝ) (x₀ T : ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ico 0 T) ∧ x 0 = x₀ ∧
    ∀ t ∈ Ico 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t

/-- Definitional unfolding of `ODE.SolvesCaputoIVPOn`. -/
lemma solvesCaputoIVPOn_def (α : ℝ) (f : ℝ → ℝ) (x₀ T : ℝ) (x : ℝ → ℝ) :
    SolvesCaputoIVPOn α f x₀ T x =
      (ContinuousOn x (Ico 0 T) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ico 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t) := rfl

/-- Characterization of `ODE.SolvesCaputoIVPOn`. -/
@[simp, grind =]
theorem solvesCaputoIVPOn_iff {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x : ℝ → ℝ} :
    SolvesCaputoIVPOn α f x₀ T x ↔
      ContinuousOn x (Ico 0 T) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ico 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t := Iff.rfl

/-- A local Volterra–Caputo solution on `[0, T)` is continuous on `Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.continuousOn {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVPOn α f x₀ T x) : ContinuousOn x (Ico 0 T) := hx.1

/-- A local Volterra–Caputo solution satisfies the initial condition `x 0 = x₀`. -/
theorem SolvesCaputoIVPOn.apply_zero {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVPOn α f x₀ T x) : x 0 = x₀ := hx.2.1

/-- Evaluation of a local Volterra–Caputo solution at any `t ∈ Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.eq_at {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVPOn α f x₀ T x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t := hx.2.2 t ht

/-- Restricting the time horizon of a Volterra–Caputo solution from `[0, T)` to `[0, S)` for
`S ≤ T`. -/
theorem SolvesCaputoIVPOn.mono_right {α : ℝ} {f : ℝ → ℝ} {x₀ T S : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVPOn α f x₀ T x) (hST : S ≤ T) :
    SolvesCaputoIVPOn α f x₀ S x :=
  ⟨hx.continuousOn.mono (Ico_subset_Ico_right hST), hx.apply_zero,
    fun _ ht ↦ hx.eq_at (Ico_subset_Ico_right hST ht)⟩

/-- Congruence of `ODE.SolvesCaputoIVPOn` for curves matching at `0` and on `Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.congr {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x y : ℝ → ℝ}
    (hx : SolvesCaputoIVPOn α f x₀ T x) (hy0 : y 0 = x₀) (hxy : EqOn x y (Ico 0 T)) :
    SolvesCaputoIVPOn α f x₀ T y := by
  refine ⟨hx.continuousOn.congr (fun t ht ↦ (hxy ht).symm), hy0, fun t ht ↦ ?_⟩
  rw [← hxy ht, hx.eq_at ht]
  congr 1
  exact riemannLiouvilleIntegral_congr fun s hs ↦ by
    dsimp [Function.comp_def]
    rw [hxy ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- Congruence of `ODE.SolvesCaputoIVPOn` on a nonempty horizon `0 < T`. -/
theorem SolvesCaputoIVPOn.congr_of_pos {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x y : ℝ → ℝ}
    (hT : 0 < T) (hx : SolvesCaputoIVPOn α f x₀ T x) (hxy : EqOn x y (Ico 0 T)) :
    SolvesCaputoIVPOn α f x₀ T y :=
  hx.congr ((hxy ⟨le_rfl, hT⟩).symm.trans hx.apply_zero) hxy

/-- A curve `x : ℝ → ℝ` is a global Volterra–Caputo solution of order `α` with drift `f` and
initial value `x₀` on `[0, ∞)` if `x` is continuous on `Set.Ici 0`, `x 0 = x₀`, and
`x t = x₀ + I_{0^+}^α (f ∘ x)(t)` for all `t ∈ Set.Ici 0`. -/
def SolvesCaputoIVP (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
    ∀ t ∈ Ici 0, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t

/-- Definitional unfolding of `ODE.SolvesCaputoIVP`. -/
lemma solvesCaputoIVP_def (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) :
    SolvesCaputoIVP α f x₀ x =
      (ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ici 0, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t) := rfl

/-- Characterization of `ODE.SolvesCaputoIVP`. -/
@[simp, grind =]
theorem solvesCaputoIVP_iff {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ} :
    SolvesCaputoIVP α f x₀ x ↔
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ici 0, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t := Iff.rfl

/-- A global Volterra–Caputo solution on `[0, ∞)` is continuous on `Set.Ici 0`. -/
theorem SolvesCaputoIVP.continuousOn {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVP α f x₀ x) : ContinuousOn x (Ici 0) := hx.1

/-- A global Volterra–Caputo solution on `[0, ∞)` is continuous on every `[0, T]`. -/
theorem SolvesCaputoIVP.continuousOn_Icc {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVP α f x₀ x) (T : ℝ) : ContinuousOn x (Icc 0 T) :=
  hx.continuousOn.mono Icc_subset_Ici_self

/-- A global Volterra–Caputo solution satisfies `x 0 = x₀`. -/
theorem SolvesCaputoIVP.apply_zero {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVP α f x₀ x) : x 0 = x₀ := hx.2.1

/-- Evaluation of a global Volterra–Caputo solution at any `t ≥ 0`. -/
theorem SolvesCaputoIVP.eq_at {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVP α f x₀ x) {t : ℝ} (ht : t ∈ Ici 0) :
    x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t := hx.2.2 t ht

/-- Congruence of `ODE.SolvesCaputoIVP` on `Set.Ici 0`. -/
theorem SolvesCaputoIVP.congr {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x y : ℝ → ℝ}
    (hx : SolvesCaputoIVP α f x₀ x) (hxy : EqOn x y (Ici 0)) :
    SolvesCaputoIVP α f x₀ y := by
  refine ⟨hx.continuousOn.congr (fun t ht ↦ (hxy ht).symm),
    (hxy le_rfl).symm.trans hx.apply_zero, fun t ht ↦ ?_⟩
  rw [← hxy ht, hx.eq_at ht]
  congr 1
  exact riemannLiouvilleIntegral_congr fun s hs ↦ by
    dsimp [Function.comp_def]
    rw [hxy hs.1.le]

/-- Restriction of a global Volterra–Caputo solution to any finite horizon `[0, T)`. -/
theorem SolvesCaputoIVP.solvesCaputoIVPOn {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : SolvesCaputoIVP α f x₀ x) (T : ℝ) :
    SolvesCaputoIVPOn α f x₀ T x :=
  ⟨hx.continuousOn.mono Ico_subset_Ici_self, hx.apply_zero, fun _ ht ↦ hx.eq_at ht.1⟩

/-- A curve is a global Volterra–Caputo solution from finite-horizon solutions on every
positive horizon `T > 0`. -/
theorem solvesCaputoIVP_of_forall_pos_solvesCaputoIVPOn {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : ∀ T : ℝ, 0 < T → SolvesCaputoIVPOn α f x₀ T x) :
    SolvesCaputoIVP α f x₀ x := by
  refine ⟨fun t ht ↦ ?_, (hx 1 zero_lt_one).apply_zero, fun t ht ↦ ?_⟩
  · have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hnhds : Ico 0 (t + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one t),
        fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    exact ((hx (t + 1) (by linarith)).continuousOn t ⟨ht0, lt_add_one t⟩).mono_of_mem_nhdsWithin
      hnhds
  · have ht0 : 0 ≤ t := mem_Ici.mp ht
    exact (hx (t + 1) (by linarith)).eq_at ⟨ht0, lt_add_one t⟩

/-- A curve solves the Volterra–Caputo IVP globally on `[0, ∞)` if and only if it solves it on
`[0, T)` for every `T : ℝ`. -/
theorem solvesCaputoIVP_iff_forall_solvesCaputoIVPOn {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ} :
    SolvesCaputoIVP α f x₀ x ↔ ∀ T : ℝ, SolvesCaputoIVPOn α f x₀ T x :=
  ⟨fun hx T ↦ hx.solvesCaputoIVPOn T,
    fun hx ↦ solvesCaputoIVP_of_forall_pos_solvesCaputoIVPOn fun T _ ↦ hx T⟩

/-- Stationary equilibrium solution: if `f x₀ = 0`, then the constant curve `fun _ ↦ x₀`
solves `SolvesCaputoIVP α f x₀` for every order `α`. -/
theorem solvesCaputoIVP_const_of_eq_zero {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} (hf : f x₀ = 0) :
    SolvesCaputoIVP α f x₀ (fun _ ↦ x₀) := by
  refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩
  have hcomp : (f ∘ fun _ : ℝ ↦ x₀) = 0 := by ext s; simp [hf]
  rw [hcomp, riemannLiouvilleIntegral_zero, add_zero]

end Definitions

/-! ### 2. Classical Caputo and Riemann–Liouville Derivative Bridges -/

section DifferentialBridges

/-- Every `C¹([0, T))` classical solution of the Caputo differential equation
`caputoDeriv α 0 x t = f (x t)` on `(0, T)` with `x 0 = x₀` and `0 < α < 1` solves the
Volterra–Caputo integral IVP `SolvesCaputoIVPOn α f x₀ T x`. -/
theorem solvesCaputoIVPOn_of_caputoDeriv {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx_c1 : ContDiffOn ℝ 1 x (Ico 0 T)) (hx0 : x 0 = x₀)
    (hcap : ∀ t ∈ Ioo 0 T, caputoDeriv α 0 x t = f (x t)) :
    SolvesCaputoIVPOn α f x₀ T x := by
  refine ⟨hx_c1.continuousOn, hx0, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hx0]
  · have hcc : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hinv := riemannLiouvilleIntegral_caputoDeriv hα0 hα1 (hx_c1.mono hcc) ⟨ht_pos.le, le_rfl⟩
    have hcongr : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 x) t =
        riemannLiouvilleIntegral α 0 (f ∘ x) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hcap s ⟨hs.1, hs.2.trans ht.2⟩
    rw [← hcongr, hinv, hx0, add_sub_cancel]

/-- Global `C¹([0, ∞))` classical Caputo solutions for `0 < α < 1` solve `SolvesCaputoIVP`. -/
theorem solvesCaputoIVP_of_caputoDeriv {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx_c1 : ContDiffOn ℝ 1 x (Ici 0)) (hx0 : x 0 = x₀)
    (hcap : ∀ t ∈ Ioi 0, caputoDeriv α 0 x t = f (x t)) :
    SolvesCaputoIVP α f x₀ x :=
  solvesCaputoIVP_of_forall_pos_solvesCaputoIVPOn fun _ _ ↦
    solvesCaputoIVPOn_of_caputoDeriv hα0 hα1 (hx_c1.mono Ico_subset_Ici_self) hx0
      fun t ht ↦ hcap t ht.1

/-- For `0 < α < 1`, if `x` solves `SolvesCaputoIVPOn α f x₀ T` and `f ∘ x` is continuous on
`[0, T)`, then `riemannLiouvilleDeriv α 0 (fun s ↦ x s - x₀) t = f (x t)` for every
`t ∈ (0, T)`. -/
theorem riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn_of_continuousOn {α : ℝ} {f : ℝ → ℝ}
    {x₀ T : ℝ} {x : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : SolvesCaputoIVPOn α f x₀ T x)
    (hfx : ContinuousOn (f ∘ x) (Ico 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    riemannLiouvilleDeriv α 0 (fun s ↦ x s - x₀) t = f (x t) := by
  have htb : t < (t + T) / 2 := by linarith [ht.2]
  have hbT : (t + T) / 2 < T := by linarith [ht.2]
  have hcc : Icc 0 ((t + T) / 2) ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbT⟩
  have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 (f ∘ x)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans hy.2⟩
    rw [hx.eq_at hs_mem, add_sub_cancel_left]
  rw [riemannLiouvilleDeriv_def, hev.deriv_eq, ← riemannLiouvilleDeriv_def]
  exact riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 (hfx.mono hcc) ⟨ht.1, htb⟩

/-- For `0 < α < 1` and continuous `f`, any Volterra–Caputo solution `x` on `[0, T)` satisfies
`riemannLiouvilleDeriv α 0 (fun s ↦ x s - x₀) t = f (x t)` for every `t ∈ (0, T)`. -/
theorem riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ}
    {x : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : SolvesCaputoIVPOn α f x₀ T x)
    (hf : Continuous f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    riemannLiouvilleDeriv α 0 (fun s ↦ x s - x₀) t = f (x t) :=
  riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn_of_continuousOn hα0 hα1 hx
    (hf.comp_continuousOn hx.continuousOn) ht

/-- If a Volterra–Caputo solution `x` on `[0, T)` with `0 < α < 1` and continuous `f ∘ x`
is additionally `C¹` on `[0, b]` for some `b < T`, then `caputoDeriv α 0 x t = f (x t)` for all
`t ∈ (0, b)`. -/
theorem caputoDeriv_eq_of_solvesCaputoIVPOn_of_continuousOn {α : ℝ} {f : ℝ → ℝ} {x₀ T b : ℝ}
    {x : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : SolvesCaputoIVPOn α f x₀ T x)
    (hfx : ContinuousOn (f ∘ x) (Ico 0 T)) (hbT : b < T) (hxc1 : ContDiffOn ℝ 1 x (Icc 0 b))
    {t : ℝ} (ht : t ∈ Ioo 0 b) :
    caputoDeriv α 0 x t = f (x t) := by
  have hdefect := riemannLiouvilleDeriv_eq_caputoDeriv_add hα1
    (hxc1.sub (contDiffOn_const (c := x₀))) ht
  have hsub0 : x 0 - x₀ = 0 := sub_eq_zero.mpr hx.apply_zero
  rw [hsub0, smul_zero, add_zero] at hdefect
  have hcap_eq : caputoDeriv α 0 (fun s ↦ x s - x₀) t = caputoDeriv α 0 x t := by
    rw [caputoDeriv_def, caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv_sub_const x₀
  rw [hcap_eq] at hdefect
  rw [← hdefect]
  exact riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn_of_continuousOn hα0 hα1 hx hfx
    ⟨ht.1, ht.2.trans hbT⟩

/-- If a Volterra–Caputo solution `x` on `[0, T)` with `0 < α < 1` and continuous drift `f` is
`C¹` on `[0, b]` (`b < T`), then `caputoDeriv α 0 x t = f (x t)` for all `t ∈ (0, b)`. -/
theorem caputoDeriv_eq_of_solvesCaputoIVPOn {α : ℝ} {f : ℝ → ℝ} {x₀ T b : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : SolvesCaputoIVPOn α f x₀ T x) (hf : Continuous f)
    (hbT : b < T) (hxc1 : ContDiffOn ℝ 1 x (Icc 0 b)) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    caputoDeriv α 0 x t = f (x t) :=
  caputoDeriv_eq_of_solvesCaputoIVPOn_of_continuousOn hα0 hα1 hx
    (hf.comp_continuousOn hx.continuousOn) hbT hxc1 ht

end DifferentialBridges

/-! ### 3. Weakly Singular Grönwall Uniqueness -/

section GronwallUniqueness

private lemma aestronglyMeasurable_comp_of_solvesCaputoIVPOn {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ}
    {x : ℝ → ℝ} (hα : 0 < α) (hx : SolvesCaputoIVPOn α f x₀ T x) :
    AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 T)) := by
  classical
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _
  · let S : Set ℝ :=
      {t ∈ Ioo 0 T | ¬ AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 t))}
    have hnot_rl : ∀ t ∈ Ioo 0 T, ¬ AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 t)) →
        ¬ RiemannLiouvilleIntegrable α 0 (f ∘ x) t := by
      intro t _ hnot hrl
      apply hnot
      have hm : AEStronglyMeasurable
          (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (f ∘ x) s)
          (volume.restrict (Ioo 0 t)) := by
        simpa [smul_eq_mul] using hrl.aestronglyMeasurable
      have hinv_m : Measurable fun s : ℝ ↦ Real.Gamma α * (t - s) ^ (1 - α) :=
        measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
      refine (hinv_m.aestronglyMeasurable.mul hm).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hrpow : (t - s) ^ (1 - α) * (t - s) ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hts, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
      calc Real.Gamma α * (t - s) ^ (1 - α) *
            (((t - s) ^ (α - 1) / Real.Gamma α) * (f ∘ x) s)
          = (Real.Gamma α / Real.Gamma α) * ((t - s) ^ (1 - α) * (t - s) ^ (α - 1)) *
              (f ∘ x) s := by ring
        _ = (f ∘ x) s := by rw [div_self hG.ne', hrpow, one_mul, one_mul]
    have h_ae_up_to : ∀ u : ℝ, 0 ≤ u →
        (∀ s ∈ Ioo 0 u, AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 s))) →
        AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 u)) := by
      intro u hu hsub
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [Ioo_self, Measure.restrict_empty]
        exact aestronglyMeasurable_zero_measure _
      · let b : ℕ → ℝ := fun n ↦ u - u / ((n : ℝ) + 2)
        have hb_mem : ∀ n : ℕ, b n ∈ Ioo 0 u := fun n ↦ by
          have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv_lt : u / ((n : ℝ) + 2) < u := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self u (div_pos hu_pos (by positivity))⟩
        have hind_meas : ∀ n : ℕ, AEStronglyMeasurable
            ((Ioo 0 (b n)).indicator (f ∘ x)) (volume.restrict (Ioo 0 u)) := fun n ↦
          ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
            (hsub (b n) (hb_mem n))).mono_measure Measure.restrict_le_self
        refine aestronglyMeasurable_of_tendsto_ae atTop hind_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        obtain ⟨N, hN⟩ := exists_nat_gt (u / (u - s))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hpos : 0 < u - s := sub_pos.mpr hs.2
        have h1 : u < (n : ℝ) * (u - s) := by
          have hlt : u / (u - s) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
          exact (div_lt_iff₀ hpos).mp hlt
        have h2 : u / ((n : ℝ) + 2) < u - s := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hmem : s ∈ Ioo 0 (b n) := ⟨hs.1, by dsimp only [b]; linarith⟩
        rw [indicator_of_mem hmem]
    by_cases hS : S.Nonempty
    · exfalso
      let t₁ : ℝ := sInf S
      have hS_ne : S.Nonempty := hS
      obtain ⟨t_w, ht_w⟩ := hS_ne
      have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1.le⟩
      have ht₁_nn : 0 ≤ t₁ := le_csInf hS fun s hs ↦ hs.1.1.le
      have ht₁_lt : t₁ < T := (csInf_le hS_bdd ht_w).trans_lt ht_w.1.2
      have hx_eq_x₀ : ∀ t ∈ Ioo t₁ T, x t = x₀ := by
        intro t ht
        obtain ⟨t', ht'S, ht't⟩ := (csInf_lt_iff hS_bdd hS).mp ht.1
        have hnot_t : ¬ AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 t)) := fun hm ↦
          ht'S.2 (hm.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht't.le) le_rfl))
        have hnot_rl_t : ¬ RiemannLiouvilleIntegrable α 0 (f ∘ x) t :=
          hnot_rl t ⟨ht₁_nn.trans_lt ht.1, ht.2⟩ hnot_t
        have hzero : riemannLiouvilleIntegral α 0 (f ∘ x) t = 0 := by
          rw [riemannLiouvilleIntegral_def]
          exact integral_undef (by rwa [riemannLiouvilleIntegrable_iff] at hnot_rl_t)
        rw [hx.eq_at ⟨(ht₁_nn.trans_lt ht.1).le, ht.2⟩, hzero, add_zero]
      let t₂ : ℝ := (t₁ + T) / 2
      have ht₁t₂ : t₁ < t₂ := by dsimp [t₂]; linarith
      have ht₂T : t₂ < T := by dsimp [t₂]; linarith
      obtain ⟨t', ht'S, ht't₂⟩ := (csInf_lt_iff hS_bdd hS).mp ht₁t₂
      have hm_not : ¬ AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 t₂)) := fun hm ↦
        ht'S.2 (hm.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht't₂.le) le_rfl))
      have hm_left : AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 t₁)) :=
        h_ae_up_to t₁ ht₁_nn fun s hs ↦ by
          by_contra hnot
          have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans ht₁_lt⟩, hnot⟩
          linarith [csInf_le hS_bdd hsS, hs.2]
      have hm_right : AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo t₁ t₂)) := by
        have hconst : AEStronglyMeasurable (fun _ : ℝ ↦ f x₀)
            (volume.restrict (Ioo t₁ t₂)) := aestronglyMeasurable_const
        refine hconst.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp [Function.comp_def]
        rw [hx_eq_x₀ s ⟨hs.1, hs.2.trans ht₂T⟩]
      have hind1 : AEStronglyMeasurable ((Ioo 0 t₁).indicator (f ∘ x)) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hm_left
      have hind2 : AEStronglyMeasurable ((Ioo t₁ t₂).indicator (f ∘ x)) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hm_right
      have hsum_m : AEStronglyMeasurable
          ((Ioo 0 t₁).indicator (f ∘ x) + (Ioo t₁ t₂).indicator (f ∘ x))
          (volume.restrict (Ioo 0 t₂)) :=
        (hind1.add hind2).mono_measure Measure.restrict_le_self
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₁ := by rw [ae_iff]; simp
      refine hm_not (hsum_m.congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s hs hsne
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · have h1 : s ∈ Ioo 0 t₁ := ⟨hs.1, hlt⟩
        have h2 : s ∉ Ioo t₁ t₂ := fun h ↦ hlt.not_ge h.1.le
        simp [indicator_of_mem h1, indicator_of_notMem h2]
      · have h1 : s ∉ Ioo 0 t₁ := fun h ↦ hgt.not_ge h.2.le
        have h2 : s ∈ Ioo t₁ t₂ := ⟨hgt, hs.2⟩
        simp [indicator_of_notMem h1, indicator_of_mem h2]
    · refine h_ae_up_to T hT.le fun s hs ↦ ?_
      by_contra hnot
      exact hS ⟨s, ⟨hs, hnot⟩⟩

private lemma riemannLiouvilleIntegrable_iff_of_lipschitz {α L T : ℝ} {f x y : ℝ → ℝ}
    (hα : 0 < α) (hx_meas : AEStronglyMeasurable (f ∘ x) (volume.restrict (Ioo 0 T)))
    (hy_meas : AEStronglyMeasurable (f ∘ y) (volume.restrict (Ioo 0 T)))
    (hx_cont : ContinuousOn x (Ico 0 T)) (hy_cont : ContinuousOn y (Ico 0 T))
    (hlip : ∀ s ∈ Ico 0 T, |f (x s) - f (y s)| ≤ L * |x s - y s|)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    RiemannLiouvilleIntegrable α 0 (f ∘ x) t ↔ RiemannLiouvilleIntegrable α 0 (f ∘ y) t := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hker : ∀ (g : ℝ → ℝ), AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) →
      AEStronglyMeasurable (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • g s)
        (volume.restrict (Ioo 0 t)) := fun g hg ↦
    (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul hg
  have hdiff_cont : ContinuousOn (fun s ↦ |x s - y s|) (Icc 0 t) :=
    ((hx_cont.sub hy_cont).abs).mono (fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hdiff_int : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
      (max L 0 * |x s - y s|)) (Ioo 0 t) := by
    simpa [smul_eq_mul] using
      (ContinuousOn.riemannLiouvilleIntegrable hα (continuousOn_const.mul hdiff_cont))
  have hstep_rl : ∀ (u v : ℝ → ℝ),
      AEStronglyMeasurable (f ∘ v) (volume.restrict (Ioo 0 T)) →
      (∀ s ∈ Ico 0 T, |f (v s) - f (u s)| ≤ max L 0 * |v s - u s|) →
      (∀ s, |v s - u s| = |x s - y s|) →
      RiemannLiouvilleIntegrable α 0 (f ∘ u) t →
      RiemannLiouvilleIntegrable α 0 (f ∘ v) t := by
    intro u v hv_meas hlip_uv hdiff_eq hu_int
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hv_t := hv_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (hu_int.norm.add hdiff_int).mono' (hker (f ∘ v) hv_t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hk_nn : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg hts.le _) hG.le
    have hs_mem : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have htri : |f (v s)| ≤ |f (u s)| + max L 0 * |v s - u s| := by
      have := abs_sub_le (f (v s)) (f (u s)) 0
      simp only [sub_zero] at this
      linarith [hlip_uv s hs_mem]
    change |((t - s) ^ (α - 1) / Real.Gamma α) * (f ∘ v) s| ≤
      |((t - s) ^ (α - 1) / Real.Gamma α) * (f ∘ u) s| +
        ((t - s) ^ (α - 1) / Real.Gamma α) * (max L 0 * |x s - y s|)
    rw [abs_mul, abs_mul, abs_of_nonneg hk_nn]
    calc ((t - s) ^ (α - 1) / Real.Gamma α) * |f (v s)|
        ≤ ((t - s) ^ (α - 1) / Real.Gamma α) * (|f (u s)| + max L 0 * |v s - u s|) :=
          mul_le_mul_of_nonneg_left htri hk_nn
      _ = ((t - s) ^ (α - 1) / Real.Gamma α) * |f (u s)| +
            ((t - s) ^ (α - 1) / Real.Gamma α) * (max L 0 * |v s - u s|) := by ring
      _ = ((t - s) ^ (α - 1) / Real.Gamma α) * |f (u s)| +
            ((t - s) ^ (α - 1) / Real.Gamma α) * (max L 0 * |x s - y s|) := by
          rw [hdiff_eq s]
  refine ⟨fun hx_rl ↦ ?_, fun hy_rl ↦ ?_⟩
  · have hxy_max : ∀ s ∈ Ico 0 T, |f (y s) - f (x s)| ≤ max L 0 * |y s - x s| := fun s hs ↦ by
      rw [abs_sub_comm (f (y s)), abs_sub_comm (y s)]
      exact (hlip s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    exact hstep_rl x y hy_meas hxy_max (fun s ↦ abs_sub_comm _ _) hx_rl
  · have hyx_max : ∀ s ∈ Ico 0 T, |f (x s) - f (y s)| ≤ max L 0 * |x s - y s| := fun s hs ↦
      (hlip s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    exact hstep_rl y x hx_meas hyx_max (fun _ ↦ rfl) hy_rl

/-- **Weakly singular Grönwall uniqueness on `[0, T)`**: if `0 < α`, `x` and `y` both solve
`SolvesCaputoIVPOn α f x₀ T`, and `f` satisfies a Lipschitz estimate along the pair `(x, y)` on
`Set.Ico 0 T`, then `EqOn x y (Ico 0 T)`. -/
theorem SolvesCaputoIVPOn.eqOn_Ico_of_lipschitz {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hx : SolvesCaputoIVPOn α f x₀ T x) (hy : SolvesCaputoIVPOn α f x₀ T y)
    (hlip : ∃ L : ℝ, ∀ t ∈ Ico 0 T, |f (x t) - f (y t)| ≤ L * |x t - y t|) :
    EqOn x y (Ico 0 T) := by
  classical
  rcases le_or_gt T 0 with hT | hT
  · rw [Ico_eq_empty_of_le hT]; intro _ ht; exact ht.elim
  · obtain ⟨L, hL⟩ := hlip
    let L' : ℝ := max L 0
    have hL'_nn : 0 ≤ L' := le_max_right _ _
    have hL' : ∀ t ∈ Ico 0 T, |f (x t) - f (y t)| ≤ L' * |x t - y t| := fun t ht ↦
      (hL t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hx_meas := aestronglyMeasurable_comp_of_solvesCaputoIVPOn hα hx
    have hy_meas := aestronglyMeasurable_comp_of_solvesCaputoIVPOn hα hy
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    let u : ℝ → ℝ := fun t ↦ |x t - y t|
    have hu_cont : ContinuousOn u (Ico 0 T) := (hx.continuousOn.sub hy.continuousOn).abs
    have hu_loc : LocallyIntegrableOn u (Ico 0 T) volume :=
      hu_cont.locallyIntegrableOn measurableSet_Ico
    have hstep_pt : ∀ t ∈ Ico 0 T,
        u t ≤ 0 + (L' / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * u s := by
      intro t ht
      rw [zero_add]
      have hint_nn : 0 ≤ (L' / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * u s := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine mul_nonneg (div_nonneg hL'_nn hG.le) (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (abs_nonneg _))
      by_cases hrl : RiemannLiouvilleIntegrable α 0 (f ∘ x) t
      · have hrl_y : RiemannLiouvilleIntegrable α 0 (f ∘ y) t :=
          (riemannLiouvilleIntegrable_iff_of_lipschitz hα hx_meas hy_meas hx.continuousOn
            hy.continuousOn hL' ht).mp hrl
        have hdiff_eq : x t - y t = riemannLiouvilleIntegral α 0 (f ∘ x - f ∘ y) t := by
          rw [hx.eq_at ht, hy.eq_at ht, add_sub_add_left_eq_sub,
            riemannLiouvilleIntegral_sub hrl hrl_y]
        have hdom_cont : ContinuousOn (fun s ↦ L' * u s) (Icc 0 t) :=
          continuousOn_const.mul (hu_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
        have hdom_int : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (L' * u s))
            (Ioo 0 t) := by
          simpa [smul_eq_mul] using ContinuousOn.riemannLiouvilleIntegrable hα hdom_cont
        have hle_int : |riemannLiouvilleIntegral α 0 (f ∘ x - f ∘ y) t| ≤
            ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (L' * u s) := by
          rw [← Real.norm_eq_abs, riemannLiouvilleIntegral_def]
          refine norm_integral_le_of_norm_le hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 < t - s := sub_pos.mpr hs.2
          have hk_nn : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
            div_nonneg (Real.rpow_nonneg hts.le _) hG.le
          simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn, Pi.sub_apply,
            Function.comp_def]
          exact mul_le_mul_of_nonneg_left (hL' s ⟨hs.1.le, hs.2.trans ht.2⟩) hk_nn
        have hrhs_eq : ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (L' * u s) =
            (L' / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * u s := by
          rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
        calc u t = |riemannLiouvilleIntegral α 0 (f ∘ x - f ∘ y) t| := congrArg abs hdiff_eq
          _ ≤ ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (L' * u s) := hle_int
          _ = (L' / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * u s := hrhs_eq
      · have hrl_y : ¬ RiemannLiouvilleIntegrable α 0 (f ∘ y) t := by
          rwa [← riemannLiouvilleIntegrable_iff_of_lipschitz hα hx_meas hy_meas hx.continuousOn
            hy.continuousOn hL' ht]
        have hx_z : riemannLiouvilleIntegral α 0 (f ∘ x) t = 0 := by
          rw [riemannLiouvilleIntegral_def]
          exact integral_undef (by rwa [riemannLiouvilleIntegrable_iff] at hrl)
        have hy_z : riemannLiouvilleIntegral α 0 (f ∘ y) t = 0 := by
          rw [riemannLiouvilleIntegral_def]
          exact integral_undef (by rwa [riemannLiouvilleIntegrable_iff] at hrl_y)
        have hxt : x t = x₀ := by rw [hx.eq_at ht, hx_z, add_zero]
        have hyt : y t = x₀ := by rw [hy.eq_at ht, hy_z, add_zero]
        simpa [u, hxt, hyt] using hint_nn
    have hae := ae_fractional_gronwall_Ico (a := fun _ : ℝ ↦ (0 : ℝ)) hα
      (continuousOn_const.locallyIntegrableOn measurableSet_Ico) hu_loc
      (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (fun _ _ ↦ div_nonneg hL'_nn hG.le) monotoneOn_const
      (ae_restrict_of_forall_mem measurableSet_Ico hstep_pt)
    have hae_zero : ∀ᵐ t ∂volume.restrict (Ico 0 T), u t = 0 := by
      filter_upwards [hae] with t ht
      have h0 : u t ≤ 0 := by simpa using ht
      exact le_antisymm h0 (abs_nonneg _)
    intro t ht
    by_contra hne
    have hu_pos : 0 < u t := abs_sub_pos.mpr hne
    have hnhds : {s : ℝ | u t / 2 < u s} ∈ 𝓝[Ico 0 T] t :=
      (hu_cont t ht).tendsto (Ioi_mem_nhds (by linarith))
    obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp hnhds
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t htU
    let b : ℝ := min (t + δ) T
    have htb : t < b := lt_min (by linarith) ht.2
    have hsub_ico : Ioo t b ⊆ Ico 0 T := fun s hs ↦
      ⟨ht.1.trans hs.1.le, hs.2.trans_le (min_le_right _ _)⟩
    have hsub_zero : Ioo t b ⊆ {s ∈ Ico 0 T | u s ≠ 0} := fun s hs ↦ by
      refine ⟨hsub_ico hs, fun h0 ↦ ?_⟩
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2, min_le_left (t + δ) T]
      have hus : u t / 2 < u s := hU_sub ⟨hball hdist, hsub_ico hs⟩
      linarith
    have hnull : volume {s | s ∈ Ico 0 T ∧ u s ≠ 0} = 0 := by
      simpa only [ae_iff, not_imp] using (ae_restrict_iff' measurableSet_Ico).mp hae_zero
    have hvol0 : volume (Ioo t b) = 0 := measure_mono_null hsub_zero hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith

/-- **Locally Lipschitz uniqueness on `[0, T)`**: if `0 < α` and `f` is Lipschitz on every compact
symmetric interval `[-M, M]`, then any two `SolvesCaputoIVPOn α f x₀ T` solutions coincide on
`Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.eqOn_Ico_of_locallyLipschitz {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ}
    {x y : ℝ → ℝ} (hα : 0 < α) (hx : SolvesCaputoIVPOn α f x₀ T x)
    (hy : SolvesCaputoIVPOn α f x₀ T y)
    (hf_loc : ∀ M : ℝ, 0 < M → ∃ L : ℝ, ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M,
      |f u - f v| ≤ L * |u - v|) :
    EqOn x y (Ico 0 T) := by
  intro t ht
  let S : ℝ := (t + T) / 2
  have htS : t < S := by dsimp [S]; linarith [ht.2]
  have hST : S < T := by dsimp [S]; linarith [ht.2]
  have hcc : Icc 0 S ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hST⟩
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuousOn.mono hcc)
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.continuousOn.mono hcc)
  let M : ℝ := max (max Cx Cy) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L, hL⟩ := hf_loc M hM_pos
  have hlip : ∀ s ∈ Ico 0 S, |f (x s) - f (y s)| ≤ L * |x s - y s| := fun s hs ↦ by
    have hs_cc : s ∈ Icc 0 S := Ico_subset_Icc_self hs
    have hxs : x s ∈ Icc (-M) M := abs_le.mp <|
      (hCx s hs_cc).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hys : y s ∈ Icc (-M) M := abs_le.mp <|
      (hCy s hs_cc).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hL (x s) hxs (y s) hys
  exact (hx.mono_right hST.le).eqOn_Ico_of_lipschitz hα (hy.mono_right hST.le) ⟨L, hlip⟩
    ⟨ht.1, htS⟩

/-- **Smooth uniqueness on `[0, T)`**: if `0 < α` and `f` is `C¹` on `ℝ`, then any two
`SolvesCaputoIVPOn α f x₀ T` solutions coincide on `Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.eqOn_Ico_of_contDiff {α : ℝ} {f : ℝ → ℝ} {x₀ T : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hx : SolvesCaputoIVPOn α f x₀ T x) (hy : SolvesCaputoIVPOn α f x₀ T y)
    (hf : ContDiff ℝ 1 f) :
    EqOn x y (Ico 0 T) := by
  refine hx.eqOn_Ico_of_locallyLipschitz hα hy fun M _ ↦ ?_
  have hd_cont : Continuous (deriv f) := (hf.continuous_deriv le_rfl)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd_cont.continuousOn : ContinuousOn (deriv f) (Icc (-M) M))
  refine ⟨max C 0, fun u hu v hv ↦ ?_⟩
  have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun z _ ↦ hf.differentiable one_ne_zero z)
    (fun z hz ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hC z hz).trans (le_max_left _ _)) (convex_Icc (-M) M)
  have hdist := hlip.dist_le_mul u hu v hv
  simpa [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)] using hdist

/-- **Global uniqueness along trajectories on `[0, ∞)`**: if `0 < α`, `x` and `y` solve
`SolvesCaputoIVP α f x₀`, and `∃ L, ∀ t ∈ Ici 0, |f (x t) - f (y t)| ≤ L * |x t - y t|`,
then `EqOn x y (Ici 0)`. -/
theorem SolvesCaputoIVP.eqOn_Ici_of_lipschitzOn {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hx : SolvesCaputoIVP α f x₀ x) (hy : SolvesCaputoIVP α f x₀ y)
    (hlip : ∃ L : ℝ, ∀ t ∈ Ici 0, |f (x t) - f (y t)| ≤ L * |x t - y t|) :
    EqOn x y (Ici 0) := by
  obtain ⟨L, hL⟩ := hlip
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  exact (hx.solvesCaputoIVPOn (t + 1)).eqOn_Ico_of_lipschitz hα (hy.solvesCaputoIVPOn (t + 1))
    ⟨L, fun s hs ↦ hL s hs.1⟩ ⟨ht0, by linarith⟩

/-- **Global Lipschitz uniqueness on `[0, ∞)`**: if `0 < α` and `f` is globally Lipschitz on `ℝ`,
then any two `SolvesCaputoIVP α f x₀` solutions coincide on `Set.Ici 0`. -/
theorem SolvesCaputoIVP.eqOn_Ici_of_lipschitz {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hx : SolvesCaputoIVP α f x₀ x) (hy : SolvesCaputoIVP α f x₀ y)
    (hlip : ∃ L : ℝ, ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) :
    EqOn x y (Ici 0) :=
  let ⟨L, hL⟩ := hlip
  hx.eqOn_Ici_of_lipschitzOn hα hy ⟨L, fun _ _ ↦ hL _ _⟩

/-- **Locally Lipschitz uniqueness on `[0, ∞)`**: if `0 < α` and `f` is Lipschitz on every
compact symmetric interval `[-M, M]`, then any two `SolvesCaputoIVP α f x₀` solutions coincide
on `Set.Ici 0`. -/
theorem SolvesCaputoIVP.eqOn_Ici_of_locallyLipschitz {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hx : SolvesCaputoIVP α f x₀ x) (hy : SolvesCaputoIVP α f x₀ y)
    (hf_loc : ∀ M : ℝ, 0 < M → ∃ L : ℝ, ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M,
      |f u - f v| ≤ L * |u - v|) :
    EqOn x y (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  exact (hx.solvesCaputoIVPOn (t + 1)).eqOn_Ico_of_locallyLipschitz hα
    (hy.solvesCaputoIVPOn (t + 1)) hf_loc ⟨ht0, by linarith⟩

/-- **Smooth uniqueness on `[0, ∞)`**: if `0 < α` and `f` is `C¹` on `ℝ`, then any two
`SolvesCaputoIVP α f x₀` solutions coincide on `Set.Ici 0`. -/
theorem SolvesCaputoIVP.eqOn_Ici_of_contDiff {α : ℝ} {f : ℝ → ℝ} {x₀ : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hx : SolvesCaputoIVP α f x₀ x) (hy : SolvesCaputoIVP α f x₀ y)
    (hf : ContDiff ℝ 1 f) :
    EqOn x y (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  exact (hx.solvesCaputoIVPOn (t + 1)).eqOn_Ico_of_contDiff hα (hy.solvesCaputoIVPOn (t + 1)) hf
    ⟨ht0, by linarith⟩

end GronwallUniqueness

/-! ### 4. Clamping and Bielecki Contraction Global Existence -/

section Clamping

/-- Clamp a real number `r` to the interval `[a, b]` via `max a (min b r)`. -/
def clampIcc (a b r : ℝ) : ℝ := max a (min b r)

/-- Definitional unfolding of `ODE.clampIcc`. -/
lemma clampIcc_def (a b r : ℝ) : clampIcc a b r = max a (min b r) := rfl

/-- Evaluation formula for `ODE.clampIcc`. -/
@[simp, grind =]
theorem clampIcc_apply (a b r : ℝ) : clampIcc a b r = max a (min b r) := rfl

/-- When `a ≤ b`, `clampIcc a b r` lies in `Set.Icc a b` for every `r : ℝ`. -/
theorem clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (r : ℝ) : clampIcc a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- `clampIcc a b r` fixes every point `r ∈ Set.Icc a b`. -/
theorem clampIcc_of_mem {a b r : ℝ} (hr : r ∈ Icc a b) : clampIcc a b r = r := by
  rw [clampIcc_apply, min_eq_right hr.2, max_eq_right hr.1]

/-- `clampIcc a b` is continuous on `ℝ`. -/
theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- `clampIcc a b` is `1`-Lipschitz on `ℝ`. -/
theorem abs_clampIcc_sub_clampIcc_le (a b r s : ℝ) :
    |clampIcc a b r - clampIcc a b s| ≤ |r - s| := by
  have hmin : ∀ x y : ℝ, |min b x - min b y| ≤ |x - y| := fun x y ↦ by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · rcases le_total b y with hby | hyb
      · rw [min_eq_left hby]; linarith [min_le_left b x, abs_nonneg (x - y)]
      · rw [min_eq_right hyb]; linarith [min_le_right b x, le_abs_self (x - y)]
    · rcases le_total b x with hbx | hxb
      · rw [min_eq_left hbx]; linarith [min_le_left b y, abs_nonneg (x - y)]
      · rw [min_eq_right hxb]; linarith [min_le_right b y, neg_le_abs (x - y)]
  have hmax : ∀ x y : ℝ, |max a x - max a y| ≤ |x - y| := fun x y ↦ by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · rcases le_total a x with hax | hxa
      · rw [max_eq_right hax]; linarith [le_max_right a y, le_abs_self (x - y)]
      · rw [max_eq_left hxa]; linarith [le_max_left a y, abs_nonneg (x - y)]
    · rcases le_total a y with hay | hya
      · rw [max_eq_right hay]; linarith [le_max_right a x, neg_le_abs (x - y)]
      · rw [max_eq_left hya]; linarith [le_max_left a x, abs_nonneg (x - y)]
  exact (hmax _ _).trans (hmin _ _)

/-- If `a ≤ b` and `f` is `L`-Lipschitz on `[a, b]` (`0 ≤ L`), then `f ∘ clampIcc a b` is
globally `L`-Lipschitz on `ℝ`. -/
theorem abs_comp_clampIcc_sub_le {a b L : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) (u v : ℝ) :
    |(f ∘ clampIcc a b) u - (f ∘ clampIcc a b) v| ≤ L * |u - v| :=
  (hf _ (clampIcc_mem_Icc hab u) _ (clampIcc_mem_Icc hab v)).trans
    (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_clampIcc_le a b u v) hL)

/-- For arbitrary `L : ℝ`, if `a ≤ b` and `f` satisfies `|f u - f v| ≤ L * |u - v|` on `[a, b]`,
then `f ∘ clampIcc a b` is globally `(max L 0)`-Lipschitz on `ℝ`. -/
theorem abs_comp_clampIcc_sub_le_max {a b L : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) (u v : ℝ) :
    |(f ∘ clampIcc a b) u - (f ∘ clampIcc a b) v| ≤ max L 0 * |u - v| :=
  abs_comp_clampIcc_sub_le hab (le_max_right L 0)
    (fun x hx y hy ↦ (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 0)
      (abs_nonneg _))) u v

end Clamping

section BieleckiExistence

/-- **Gamma exponential convolution bound**: for `α > 0`, `lam > 0`, and `t ≥ 0`,
`(Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s) ≤`
`lam ^ (-α) * Real.exp (lam * t)`. -/
theorem inv_gamma_mul_integral_rpow_mul_exp_le {α lam t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s) ≤
      lam ^ (-α) * Real.exp (lam * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [lt_self_iff_false, not_false_eq_true, Ioo_eq_empty, Measure.restrict_empty,
      zero_sub, integral_zero_measure, mul_zero, Real.exp_zero, mul_one]
    positivity
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hrew : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s) =
        Real.exp (lam * t) * lam ^ (1 - α) *
          ∫ s in Ioo 0 t, (lam * t - lam * s) ^ (α - 1) * Real.exp (-(lam * t - lam * s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hlam_ts : 0 ≤ lam * (t - s) := mul_nonneg hlam.le hts.le
      have hrpow : lam ^ (1 - α) * (lam * t - lam * s) ^ (α - 1) = (t - s) ^ (α - 1) := by
        rw [show lam * t - lam * s = lam * (t - s) by ring, Real.mul_rpow hlam.le hts.le,
          ← mul_assoc, ← Real.rpow_add hlam, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero,
          one_mul]
      have hexp : Real.exp (lam * t) * Real.exp (-(lam * t - lam * s)) = Real.exp (lam * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (t - s) ^ (α - 1) * Real.exp (lam * s)
          = (lam ^ (1 - α) * (lam * t - lam * s) ^ (α - 1)) *
              (Real.exp (lam * t) * Real.exp (-(lam * t - lam * s))) := by rw [hrpow, hexp]
        _ = Real.exp (lam * t) * lam ^ (1 - α) *
              ((lam * t - lam * s) ^ (α - 1) * Real.exp (-(lam * t - lam * s))) := by ring
    have hsub : lam * ∫ s in Ioo 0 t,
          (lam * t - lam * s) ^ (α - 1) * Real.exp (-(lam * t - lam * s)) =
        ∫ u in Ioo 0 (lam * t), Real.exp (-u) * u ^ (α - 1) := by
      have hcomp := intervalIntegral.integral_comp_sub_mul
        (f := fun u ↦ u ^ (α - 1) * Real.exp (-u)) (d := lam * t) (c := lam) hlam.ne'
        (a := 0) (b := t)
      rw [sub_self, mul_zero, sub_zero,
        intervalIntegral.integral_of_le (mul_pos hlam ht_pos).le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        smul_eq_mul] at hcomp
      have hmul : lam * ∫ s in Ioo 0 t,
            (lam * t - lam * s) ^ (α - 1) * Real.exp (-(lam * t - lam * s)) =
          ∫ u in Ioo 0 (lam * t), u ^ (α - 1) * Real.exp (-u) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
      rw [hmul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ mul_comm _ _
    have hsub' : ∫ s in Ioo 0 t,
          (lam * t - lam * s) ^ (α - 1) * Real.exp (-(lam * t - lam * s)) =
        lam⁻¹ * ∫ u in Ioo 0 (lam * t), Real.exp (-u) * u ^ (α - 1) := by
      rw [← hsub, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    have hgamma_le : ∫ u in Ioo 0 (lam * t), Real.exp (-u) * u ^ (α - 1) ≤ Real.Gamma α := by
      rw [Real.Gamma_eq_integral hα]
      refine setIntegral_mono_set (Real.GammaIntegral_convergent hα) ?_
        (Eventually.of_forall Ioo_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hu _).le
    have hlam_pow : lam ^ (1 - α) * lam⁻¹ = lam ^ (-α) := by
      rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
      congr 1; ring
    calc (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s)
        = (Real.Gamma α)⁻¹ * (Real.exp (lam * t) * lam ^ (-α) *
            ∫ u in Ioo 0 (lam * t), Real.exp (-u) * u ^ (α - 1)) := by
          rw [hrew, hsub']
          calc (Real.Gamma α)⁻¹ * (Real.exp (lam * t) * lam ^ (1 - α) *
                  (lam⁻¹ * ∫ u in Ioo 0 (lam * t), Real.exp (-u) * u ^ (α - 1)))
              = (Real.Gamma α)⁻¹ * (Real.exp (lam * t) * (lam ^ (1 - α) * lam⁻¹) *
                  ∫ u in Ioo 0 (lam * t), Real.exp (-u) * u ^ (α - 1)) := by ring
            _ = _ := by rw [hlam_pow]
      _ ≤ (Real.Gamma α)⁻¹ * (Real.exp (lam * t) * lam ^ (-α) * Real.Gamma α) := by
          have h1 : 0 ≤ Real.exp (lam * t) * lam ^ (-α) := by positivity
          have h2 : 0 ≤ (Real.Gamma α)⁻¹ := inv_nonneg.mpr hG.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgamma_le h1) h2
      _ = ((Real.Gamma α)⁻¹ * Real.Gamma α) * (lam ^ (-α) * Real.exp (lam * t)) := by ring
      _ = lam ^ (-α) * Real.exp (lam * t) := by rw [inv_mul_cancel₀ hG.ne', one_mul]

/-- Bound for the Riemann–Liouville integral of `s ↦ Real.exp (lam * s)` when `α > 0`, `lam > 0`,
and `t ≥ 0`. -/
theorem riemannLiouvilleIntegral_exp_le {α lam t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (lam * s)) t ≤
      lam ^ (-α) * Real.exp (lam * t) := by
  have hrew : riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (lam * s)) t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s) := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hrew]
  exact inv_gamma_mul_integral_rpow_mul_exp_le hα hlam ht

private lemma continuous_of_lipschitz {L : ℝ} {f : ℝ → ℝ}
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let K : ℝ := max L 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / K, div_pos hε hK, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |f y - f x| ≤ L * |y - x| := hf y x
    _ ≤ K * |y - x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private noncomputable def iccCurve {T : ℝ} (hT : 0 ≤ T) (u : C(Icc 0 T, ℝ)) (t : ℝ) : ℝ :=
  u ⟨clampIcc 0 T t, clampIcc_mem_Icc hT t⟩

private lemma continuous_iccCurve {T : ℝ} (hT : 0 ≤ T) (u : C(Icc 0 T, ℝ)) :
    Continuous (iccCurve hT u) :=
  u.continuous.comp (Continuous.subtype_mk (continuous_clampIcc 0 T) _)

private lemma iccCurve_of_mem {T : ℝ} (hT : 0 ≤ T) (u : C(Icc 0 T, ℝ)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : iccCurve hT u t = u ⟨t, ht⟩ := by
  dsimp [iccCurve]
  congr 1
  ext
  exact clampIcc_of_mem ht

private noncomputable def volterraPicardOp {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (x₀ : ℝ) (u : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) where
  toFun t := x₀ + riemannLiouvilleIntegral α 0 (f ∘ iccCurve hT u) t.val
  continuous_toFun := by
    have hcomp : ContinuousOn (f ∘ iccCurve hT u) (Icc 0 T) :=
      (hf_cont.comp (continuous_iccCurve hT u)).continuousOn
    exact (continuousOn_const.add
      (continuousOn_riemannLiouvilleIntegral hα hT hcomp)).comp_continuous
        continuous_subtypeVal Subtype.prop

@[simp]
private lemma volterraPicardOp_apply {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (x₀ : ℝ) (u : C(Icc 0 T, ℝ)) (t : Icc 0 T) :
    volterraPicardOp hα hT hf_cont x₀ u t =
      x₀ + riemannLiouvilleIntegral α 0 (f ∘ iccCurve hT u) t.val := rfl

private noncomputable def bieleckiScale {T : ℝ} (lam : ℝ) (u : C(Icc 0 T, ℝ)) :
    C(Icc 0 T, ℝ) where
  toFun t := Real.exp (lam * t.val) * u t
  continuous_toFun :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).mul u.continuous)

@[simp]
private lemma bieleckiScale_apply {T : ℝ} (lam : ℝ) (u : C(Icc 0 T, ℝ)) (t : Icc 0 T) :
    bieleckiScale lam u t = Real.exp (lam * t.val) * u t := rfl

private noncomputable def bieleckiUnscale {T : ℝ} (lam : ℝ) (u : C(Icc 0 T, ℝ)) :
    C(Icc 0 T, ℝ) where
  toFun t := Real.exp (-(lam * t.val)) * u t
  continuous_toFun := ((Real.continuous_exp.comp
    (continuous_const.mul continuous_subtypeVal).neg).mul u.continuous)

@[simp]
private lemma bieleckiUnscale_apply {T : ℝ} (lam : ℝ) (u : C(Icc 0 T, ℝ)) (t : Icc 0 T) :
    bieleckiUnscale lam u t = Real.exp (-(lam * t.val)) * u t := rfl

private lemma bieleckiScale_unscale {T : ℝ} (lam : ℝ) (u : C(Icc 0 T, ℝ)) :
    bieleckiScale lam (bieleckiUnscale lam u) = u := by
  ext t
  simp only [bieleckiScale_apply, bieleckiUnscale_apply]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private noncomputable def bieleckiOp {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (x₀ lam : ℝ) (u : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) :=
  bieleckiUnscale lam (volterraPicardOp hα hT hf_cont x₀ (bieleckiScale lam u))

@[simp]
private lemma bieleckiOp_apply {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (x₀ lam : ℝ) (u : C(Icc 0 T, ℝ)) (t : Icc 0 T) :
    bieleckiOp hα hT hf_cont x₀ lam u t =
      Real.exp (-(lam * t.val)) *
        (x₀ + riemannLiouvilleIntegral α 0 (f ∘ iccCurve hT (bieleckiScale lam u)) t.val) := rfl

private lemma bieleckiScale_iterate_bieleckiOp {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (x₀ lam : ℝ) (u : C(Icc 0 T, ℝ)) (n : ℕ) :
    bieleckiScale lam ((bieleckiOp hα hT hf_cont x₀ lam)^[n] (bieleckiUnscale lam u)) =
      (volterraPicardOp hα hT hf_cont x₀)^[n] u := by
  induction n with
  | zero => exact bieleckiScale_unscale lam u
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bieleckiOp,
      bieleckiScale_unscale, ih]

private lemma contractingWith_bieleckiOp {α L T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (bieleckiOp hα hT (continuous_of_lipschitz hf) x₀
      ((2 * (max L 0 + 1)) ^ (1 / α))) := by
  let L' : ℝ := max L 0
  let lam : ℝ := (2 * (L' + 1)) ^ (1 / α)
  have hL'_nn : 0 ≤ L' := le_max_right _ _
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by linarith) _
  have hlam_neg_pow : lam ^ (-α) = (2 * (L' + 1))⁻¹ := by
    dsimp only [lam]
    rw [← Real.rpow_mul (by linarith), show 1 / α * -α = -1 by field_simp [hα.ne'],
      Real.rpow_neg_one]
  have hcontract_const : L' * lam ^ (-α) ≤ 1 / 2 := by
    rw [hlam_neg_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) two_pos]
    linarith
  have hf_cont : Continuous f := continuous_of_lipschitz hf
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t
  have hcomp_cont : ∀ w : C(Icc 0 T, ℝ),
      ContinuousOn (f ∘ iccCurve hT (bieleckiScale lam w)) (Icc 0 t.val) := fun w ↦
    (hf_cont.comp (continuous_iccCurve hT _)).continuousOn
  have hrl_u : RiemannLiouvilleIntegrable α 0 (f ∘ iccCurve hT (bieleckiScale lam u)) t.val :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hcomp_cont u)
  have hrl_v : RiemannLiouvilleIntegrable α 0 (f ∘ iccCurve hT (bieleckiScale lam v)) t.val :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hcomp_cont v)
  have hdiff_eq :
      bieleckiOp hα hT hf_cont x₀ lam u t - bieleckiOp hα hT hf_cont x₀ lam v t =
        Real.exp (-(lam * t.val)) *
          riemannLiouvilleIntegral α 0
            (f ∘ iccCurve hT (bieleckiScale lam u) -
              f ∘ iccCurve hT (bieleckiScale lam v)) t.val := by
    simp only [bieleckiOp_apply]
    rw [← mul_sub, add_sub_add_left_eq_sub, riemannLiouvilleIntegral_sub hrl_u hrl_v]
  have hdom_cont : ContinuousOn (fun s ↦ L' * dist u v * Real.exp (lam * s)) (Icc 0 t.val) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hdom_int : IntegrableOn
      (fun s ↦ ((t.val - s) ^ (α - 1) / Real.Gamma α) * (L' * dist u v * Real.exp (lam * s)))
      (Ioo 0 t.val) := by
    simpa [smul_eq_mul] using ContinuousOn.riemannLiouvilleIntegrable hα hdom_cont
  have hle_int : |riemannLiouvilleIntegral α 0
        (f ∘ iccCurve hT (bieleckiScale lam u) -
          f ∘ iccCurve hT (bieleckiScale lam v)) t.val| ≤
      ∫ s in Ioo 0 t.val,
        ((t.val - s) ^ (α - 1) / Real.Gamma α) * (L' * dist u v * Real.exp (lam * s)) := by
    rw [← Real.norm_eq_abs, riemannLiouvilleIntegral_def]
    refine norm_integral_le_of_norm_le hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t.val - s := sub_pos.mpr hs.2
    have hk_nn : 0 ≤ (t.val - s) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg hts.le _) hG.le
    have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
    have hpt_le : |(f ∘ iccCurve hT (bieleckiScale lam u) -
          f ∘ iccCurve hT (bieleckiScale lam v)) s| ≤
        L' * dist u v * Real.exp (lam * s) := by
      simp only [Pi.sub_apply, Function.comp_def, iccCurve_of_mem hT _ hs_cc, bieleckiScale_apply]
      calc |f (Real.exp (lam * s) * u ⟨s, hs_cc⟩) -
              f (Real.exp (lam * s) * v ⟨s, hs_cc⟩)|
          ≤ L * |Real.exp (lam * s) * u ⟨s, hs_cc⟩ -
                Real.exp (lam * s) * v ⟨s, hs_cc⟩| := hf _ _
        _ ≤ L' * |Real.exp (lam * s) * u ⟨s, hs_cc⟩ -
                Real.exp (lam * s) * v ⟨s, hs_cc⟩| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ = L' * (Real.exp (lam * s) * |u ⟨s, hs_cc⟩ - v ⟨s, hs_cc⟩|) := by
            rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ L' * (Real.exp (lam * s) * dist u v) := by
            gcongr
            exact u.dist_apply_le_dist ⟨s, hs_cc⟩
        _ = L' * dist u v * Real.exp (lam * s) := by ring
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
    exact mul_le_mul_of_nonneg_left hpt_le hk_nn
  have hint_eq : ∫ s in Ioo 0 t.val,
        ((t.val - s) ^ (α - 1) / Real.Gamma α) * (L' * dist u v * Real.exp (lam * s)) =
      (L' * dist u v) *
        ((Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t.val, (t.val - s) ^ (α - 1) * Real.exp (lam * s)) := by
    have hcongr : (fun s : ℝ ↦
          ((t.val - s) ^ (α - 1) / Real.Gamma α) * (L' * dist u v * Real.exp (lam * s))) =
        fun s : ℝ ↦ (L' * dist u v * (Real.Gamma α)⁻¹) *
          ((t.val - s) ^ (α - 1) * Real.exp (lam * s)) := by
      ext s; simp only [div_eq_mul_inv]; ring
    rw [hcongr, integral_const_mul]
    ring
  have hconv_le := inv_gamma_mul_integral_rpow_mul_exp_le hα hlam_pos t.property.1
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(lam * t.val)) *
        |riemannLiouvilleIntegral α 0
          (f ∘ iccCurve hT (bieleckiScale lam u) -
            f ∘ iccCurve hT (bieleckiScale lam v)) t.val|
      ≤ Real.exp (-(lam * t.val)) *
          ((L' * dist u v) * (lam ^ (-α) * Real.exp (lam * t.val))) := by
        gcongr
        exact hle_int.trans (hint_eq.symm ▸ mul_le_mul_of_nonneg_left hconv_le (by positivity))
    _ = (L' * lam ^ (-α)) * dist u v := by
        calc Real.exp (-(lam * t.val)) * ((L' * dist u v) * (lam ^ (-α) * Real.exp (lam * t.val)))
            = (L' * lam ^ (-α)) * dist u v * (Real.exp (-(lam * t.val)) * Real.exp
                (lam * t.val)) := by
              ring
          _ = (L' * lam ^ (-α)) * dist u v := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (1 / 2 : ℝ) * dist u v := mul_le_mul_of_nonneg_right hcontract_const dist_nonneg

/-- **Uniform convergence of Picard iterates on `[0, T]`**: for `α > 0`, `T ≥ 0`, and globally
Lipschitz `f : ℝ → ℝ`, there exists a solution `x` on `[0, T]` toward which the Picard iterates
`(y ↦ (t ↦ x₀ + I_{0^+}^α (f ∘ y)(t)))^[n] y₀` converge uniformly on `[0, T]` for every
continuous initial curve `y₀` on `[0, T]`. -/
theorem exists_tendsto_picardIterates_Icc {α L T : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t) ∧
      let P : (ℝ → ℝ) → (ℝ → ℝ) := fun y t ↦ x₀ + riemannLiouvilleIntegral α 0 (f ∘ y) t
      ∀ y₀ : ℝ → ℝ, ContinuousOn y₀ (Icc 0 T) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |P^[n] y₀ t - x t| < ε := by
  let lam : ℝ := (2 * (max L 0 + 1)) ^ (1 / α)
  have hf_cont : Continuous f := continuous_of_lipschitz hf
  have hC := contractingWith_bieleckiOp hα hT hf x₀
  let u_star : C(Icc 0 T, ℝ) := hC.fixedPoint _
  have hu_fix : bieleckiOp hα hT hf_cont x₀ lam u_star = u_star :=
    hC.fixedPoint_isFixedPt
  let x_star_map : C(Icc 0 T, ℝ) := bieleckiScale lam u_star
  let x : ℝ → ℝ := iccCurve hT x_star_map
  have hx_cont : ContinuousOn x (Icc 0 T) := (continuous_iccCurve hT x_star_map).continuousOn
  have hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t := by
    intro t ht
    have hpt := congrArg (fun w : C(Icc 0 T, ℝ) ↦ Real.exp (lam * t) * w ⟨t, ht⟩) hu_fix
    simp only [bieleckiOp_apply] at hpt
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hpt
    have hxt : x t = Real.exp (lam * t) * u_star ⟨t, ht⟩ := by
      dsimp [x, x_star_map]
      rw [iccCurve_of_mem hT _ ht, bieleckiScale_apply]
    rw [hxt, ← hpt]
  have hx0 : x 0 = x₀ := by
    have := hx_eq 0 ⟨le_rfl, hT⟩
    simpa using this
  refine ⟨x, hx_cont, hx0, hx_eq, ?_⟩
  intro P y₀ hy₀ ε hε
  let y₀_map : C(Icc 0 T, ℝ) :=
    ⟨fun t ↦ y₀ t.val, hy₀.comp_continuous continuous_subtypeVal Subtype.prop⟩
  have hiter_eq : ∀ n : ℕ, ∀ t (ht : t ∈ Icc 0 T),
      P^[n] y₀ t = (volterraPicardOp hα hT hf_cont x₀)^[n] y₀_map ⟨t, ht⟩ := by
    intro n
    induction n with
    | zero => intro t ht; rfl
    | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', volterraPicardOp_apply]
      dsimp [P]
      congr 1
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h1 : (f ∘ P^[n] y₀) s = f (P^[n] y₀ s) := rfl
        have h2 : (f ∘ iccCurve hT ((volterraPicardOp hα hT hf_cont x₀)^[n] y₀_map)) s =
            f (iccCurve hT ((volterraPicardOp hα hT hf_cont x₀)^[n] y₀_map) s) := rfl
        rw [h1, h2, ih s hs_cc, iccCurve_of_mem hT _ hs_cc]
  have htend := hC.tendsto_iterate_fixedPoint (bieleckiUnscale lam y₀_map)
  have hM : 0 < Real.exp (|lam| * T) := Real.exp_pos _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / Real.exp (|lam| * T)) (div_pos hε hM)
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  dsimp [x, x_star_map]
  rw [hiter_eq n t ht, ← bieleckiScale_iterate_bieleckiOp hα hT hf_cont x₀ lam y₀_map n,
    iccCurve_of_mem hT _ ht, bieleckiScale_apply, bieleckiScale_apply,
    ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (lam * t) ≤ Real.exp (|lam| * T) := Real.exp_le_exp.mpr <|
    (le_abs_self (lam * t)).trans <| by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
  have hdist_pt : |((bieleckiOp hα hT hf_cont x₀ lam)^[n] (bieleckiUnscale lam y₀_map)) ⟨t, ht⟩ -
      u_star ⟨t, ht⟩| < ε / Real.exp (|lam| * T) :=
    (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans_lt (hN n hn)
  calc Real.exp (lam * t) *
        |((bieleckiOp hα hT hf_cont x₀ lam)^[n] (bieleckiUnscale lam y₀_map)) ⟨t, ht⟩ -
          u_star ⟨t, ht⟩|
      < Real.exp (|lam| * T) * (ε / Real.exp (|lam| * T)) := by
        calc Real.exp (lam * t) * _
            ≤ Real.exp (|lam| * T) * _ :=
              mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          _ < Real.exp (|lam| * T) * (ε / Real.exp (|lam| * T)) :=
              mul_lt_mul_of_pos_left hdist_pt hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- **Existence and uniqueness on compact intervals `[0, T]`** for globally Lipschitz drifts
and order `α > 0`. -/
theorem existsUnique_solvesCaputoIVPOn_Icc {α L T : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t) ∧
      ∀ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Icc 0 T, y t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ y) t) →
        EqOn y x (Icc 0 T) := by
  obtain ⟨x, hx_cont, hx0, hx_eq, _⟩ := exists_tendsto_picardIterates_Icc hα hT hf x₀
  refine ⟨x, hx_cont, hx0, hx_eq, fun y hy_cont hy0 hy_eq t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact hy0.trans hx0.symm
    · have hy_ico : SolvesCaputoIVPOn α f x₀ t y :=
        ⟨hy_cont.mono Ico_subset_Icc_self, hy0, fun s hs ↦ hy_eq s (Ico_subset_Icc_self hs)⟩
      have hx_ico : SolvesCaputoIVPOn α f x₀ t x :=
        ⟨hx_cont.mono Ico_subset_Icc_self, hx0, fun s hs ↦ hx_eq s (Ico_subset_Icc_self hs)⟩
      have heq_ico := hy_ico.eqOn_Ico_of_lipschitz hα hx_ico ⟨L, fun s _ ↦ hf _ _⟩
      rw [hy_eq t ⟨hT_pos.le, le_rfl⟩, hx_eq t ⟨hT_pos.le, le_rfl⟩]
      congr 1
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        dsimp [Function.comp_def]
        rw [heq_ico ⟨hs.1.le, hs.2⟩]
  · have hy_ico : SolvesCaputoIVPOn α f x₀ T y :=
      ⟨hy_cont.mono Ico_subset_Icc_self, hy0, fun s hs ↦ hy_eq s (Ico_subset_Icc_self hs)⟩
    have hx_ico : SolvesCaputoIVPOn α f x₀ T x :=
      ⟨hx_cont.mono Ico_subset_Icc_self, hx0, fun s hs ↦ hx_eq s (Ico_subset_Icc_self hs)⟩
    exact hy_ico.eqOn_Ico_of_lipschitz hα hx_ico ⟨L, fun s _ ↦ hf _ _⟩ ⟨ht.1, htT⟩

/-- **Existence and uniqueness on `[0, T)`** for globally Lipschitz drifts and order `α > 0`. -/
theorem existsUnique_solvesCaputoIVPOn {α L T : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, SolvesCaputoIVPOn α f x₀ T x ∧
      ∀ y : ℝ → ℝ, SolvesCaputoIVPOn α f x₀ T y → EqOn y x (Ico 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨fun _ ↦ x₀, ⟨by rw [Ico_eq_empty_of_le hT]; exact continuousOn_empty (fun _ ↦ x₀),
      rfl, fun _ ht ↦ (Ico_eq_empty_of_le hT ▸ ht).elim⟩,
      fun y _ _ ht ↦ (Ico_eq_empty_of_le hT ▸ ht).elim⟩
  · obtain ⟨x, hx_cont, hx0, hx_eq, _⟩ :=
      existsUnique_solvesCaputoIVPOn_Icc hα hT.le hf x₀
    have hx_ico : SolvesCaputoIVPOn α f x₀ T x :=
      ⟨hx_cont.mono Ico_subset_Icc_self, hx0, fun t ht ↦ hx_eq t (Ico_subset_Icc_self ht)⟩
    exact ⟨x, hx_ico, fun y hy ↦ hy.eqOn_Ico_of_lipschitz hα hx_ico ⟨L, fun _ _ ↦ hf _ _⟩⟩

/-- **Global existence for globally Lipschitz drifts**: for `α > 0` and globally `L`-Lipschitz
`f : ℝ → ℝ`, there exists a global Volterra–Caputo solution `x` on `[0, ∞)`. -/
theorem exists_solvesCaputoIVP_of_lipschitz {α L : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, SolvesCaputoIVP α f x₀ x := by
  classical
  have hex : ∀ N : ℕ, ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 (N : ℝ)) ∧ x 0 = x₀ ∧
      ∀ t ∈ Icc 0 (N : ℝ), x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t := fun N ↦ by
    obtain ⟨x, hx_cont, hx0, hx_eq, _⟩ :=
      existsUnique_solvesCaputoIVPOn_Icc hα (Nat.cast_nonneg N) hf x₀
    exact ⟨x, hx_cont, hx0, hx_eq⟩
  choose xN hxN_cont hxN_zero hxN_eq using hex
  have hagree : ∀ {M N : ℕ}, M ≤ N → EqOn (xN M) (xN N) (Icc 0 (M : ℝ)) := by
    intro M N hMN t ht
    obtain ⟨_, _, _, _, huniq⟩ :=
      existsUnique_solvesCaputoIVPOn_Icc hα (Nat.cast_nonneg M) hf x₀
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    have h1 := huniq (xN M) (hxN_cont M) (hxN_zero M) (hxN_eq M) ht
    have h2 := huniq (xN N) ((hxN_cont N).mono (Icc_subset_Icc_right hMN_r)) (hxN_zero N)
      (fun s hs ↦ hxN_eq N s (Icc_subset_Icc_right hMN_r hs)) ht
    exact h1.trans h2.symm
  let x : ℝ → ℝ := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hlt_ceil : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  have hx_eqN : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc 0 (N : ℝ) → x t = xN N t := fun N t ht ↦ by
    let M : ℕ := ⌈max t 0⌉₊ + 1
    have htM : t ∈ Icc 0 (M : ℝ) :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    rcases le_total M N with hMN | hNM
    · exact hagree hMN htM
    · exact (hagree hNM ht).symm
  refine ⟨x, ?_, ?_, ?_⟩
  · refine fun t ht ↦ ?_
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    let N : ℕ := ⌈t⌉₊ + 1
    have htlt : t < (N : ℝ) := hlt_ceil t
    have hnhds : Icc 0 (N : ℝ) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (N : ℝ), isOpen_Iio, mem_Iio.mpr htlt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact ((hxN_cont N t ⟨ht0, htlt.le⟩).congr (fun s hs ↦ hx_eqN N hs)
      (hx_eqN N ⟨ht0, htlt.le⟩)).mono_of_mem_nhdsWithin hnhds
  · rw [hx_eqN 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, hxN_zero 0]
  · intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    let N : ℕ := ⌈t⌉₊ + 1
    have htlt : t < (N : ℝ) := hlt_ceil t
    rw [hx_eqN N ⟨ht0, htlt.le⟩, hxN_eq N t ⟨ht0, htlt.le⟩]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      dsimp [Function.comp_def]
      rw [hx_eqN N ⟨hs.1.le, hs.2.le.trans htlt.le⟩]

/-- **Global existence and uniqueness** for globally Lipschitz drifts and order `α > 0`. -/
theorem existsUnique_solvesCaputoIVP_of_lipschitz {α L : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, SolvesCaputoIVP α f x₀ x ∧
      ∀ y : ℝ → ℝ, SolvesCaputoIVP α f x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx⟩ := exists_solvesCaputoIVP_of_lipschitz hα hf x₀
  exact ⟨x, hx, fun y hy ↦ hy.eqOn_Ici_of_lipschitz hα hx ⟨L, hf⟩⟩

/-- Canonical global solution of the Caputo fractional IVP of order `α` with drift `f` and
initial condition `x₀`. When `α > 0` and `f` is globally Lipschitz, it solves
`SolvesCaputoIVP α f x₀`. -/
noncomputable def caputoIVPSolution (α : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : 0 < α ∧ ∃ L : ℝ, ∀ u v : ℝ, |f u - f v| ≤ L * |u - v| then
    Classical.choose (exists_solvesCaputoIVP_of_lipschitz h.1 h.2.choose_spec x₀)
  else fun _ ↦ x₀

/-- For `α > 0` and globally `L`-Lipschitz `f`, `ODE.caputoIVPSolution α f x₀` solves
`SolvesCaputoIVP α f x₀`. -/
theorem solvesCaputoIVP_caputoIVPSolution {α L : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    SolvesCaputoIVP α f x₀ (caputoIVPSolution α f x₀) := by
  classical
  have h : 0 < α ∧ ∃ L' : ℝ, ∀ u v : ℝ, |f u - f v| ≤ L' * |u - v| := ⟨hα, L, hf⟩
  simp only [caputoIVPSolution, h]
  exact Classical.choose_spec (exists_solvesCaputoIVP_of_lipschitz h.1 h.2.choose_spec x₀)

/-- Every global Volterra–Caputo solution for `α > 0` and globally `L`-Lipschitz `f` coincides on
`Set.Ici 0` with `ODE.caputoIVPSolution α f x₀`. -/
theorem eqOn_caputoIVPSolution_of_solvesCaputoIVP {α L : ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    {x : ℝ → ℝ} (hα : 0 < α) (hf : ∀ u v : ℝ, |f u - f v| ≤ L * |u - v|)
    (hx : SolvesCaputoIVP α f x₀ x) :
    EqOn x (caputoIVPSolution α f x₀) (Ici 0) :=
  hx.eqOn_Ici_of_lipschitz hα (solvesCaputoIVP_caputoIVPSolution hα hf x₀) ⟨L, hf⟩

end BieleckiExistence

/-! ### 5. Clamped Locally-Lipschitz Global Extensions -/

section ClampedExistence

/-- If `α > 0`, `a ≤ b`, and `f` is `L`-Lipschitz on `[a, b]`, then the clamped solution
`ODE.caputoIVPSolution α (f ∘ clampIcc a b) x₀` solves `SolvesCaputoIVP α (f ∘ clampIcc a b) x₀`
globally on `[0, ∞)`. -/
theorem solvesCaputoIVP_comp_clampIcc {α a b L : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hab : a ≤ b)
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ) :
    SolvesCaputoIVP α (f ∘ clampIcc a b) x₀
      (caputoIVPSolution α (f ∘ clampIcc a b) x₀) :=
  solvesCaputoIVP_caputoIVPSolution hα (abs_comp_clampIcc_sub_le_max hab hf) x₀

/-- If the clamped solution `x := caputoIVPSolution α (f ∘ clampIcc a b) x₀` takes values in
`[a, b]` on `[0, T)`, then it solves the unclamped problem `SolvesCaputoIVPOn α f x₀ T x`. -/
theorem solvesCaputoIVPOn_clampIcc_of_mem_Icc {α a b L T : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ)
    (hmem : ∀ t ∈ Ico 0 T, caputoIVPSolution α (f ∘ clampIcc a b) x₀ t ∈ Icc a b) :
    SolvesCaputoIVPOn α f x₀ T (caputoIVPSolution α (f ∘ clampIcc a b) x₀) := by
  have hsol := (solvesCaputoIVP_comp_clampIcc hα hab hf x₀).solvesCaputoIVPOn T
  refine ⟨hsol.continuousOn, hsol.apply_zero, fun t ht ↦ ?_⟩
  rw [hsol.eq_at ht]
  congr 1
  exact riemannLiouvilleIntegral_congr fun s hs ↦ by
    dsimp only [Function.comp_def]
    exact congrArg f (clampIcc_of_mem (hmem s ⟨hs.1.le, hs.2.trans ht.2⟩))

/-- If the clamped solution `x := caputoIVPSolution α (f ∘ clampIcc a b) x₀` remains in `[a, b]`
for all `t ≥ 0`, then it solves the unclamped global problem `SolvesCaputoIVP α f x₀ x`. -/
theorem solvesCaputoIVP_clampIcc_of_mem_Icc {α a b L : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) (x₀ : ℝ)
    (hmem : ∀ t ∈ Ici 0, caputoIVPSolution α (f ∘ clampIcc a b) x₀ t ∈ Icc a b) :
    SolvesCaputoIVP α f x₀ (caputoIVPSolution α (f ∘ clampIcc a b) x₀) :=
  solvesCaputoIVP_of_forall_pos_solvesCaputoIVPOn fun _ _ ↦
    solvesCaputoIVPOn_clampIcc_of_mem_Icc hα hab hf x₀ fun t ht ↦ hmem t ht.1

/-- Any unclamped `SolvesCaputoIVPOn α f x₀ T` solution `y` whose values stay in `[a, b]` on
`[0, T)` agrees on `[0, T)` with the clamped solution `caputoIVPSolution α (f ∘ clampIcc a b) x₀`.
-/
theorem eqOn_Ico_caputoIVPSolution_clampIcc_of_mem_Icc {α a b L T : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) {x₀ : ℝ}
    {y : ℝ → ℝ} (hy : SolvesCaputoIVPOn α f x₀ T y) (hmem : ∀ t ∈ Ico 0 T, y t ∈ Icc a b) :
    EqOn y (caputoIVPSolution α (f ∘ clampIcc a b) x₀) (Ico 0 T) := by
  have hy_clamp : SolvesCaputoIVPOn α (f ∘ clampIcc a b) x₀ T y := by
    refine ⟨hy.continuousOn, hy.apply_zero, fun t ht ↦ ?_⟩
    rw [hy.eq_at ht]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      dsimp only [Function.comp_def]
      exact (congrArg f (clampIcc_of_mem (hmem s ⟨hs.1.le, hs.2.trans ht.2⟩))).symm
  have hsol := (solvesCaputoIVP_comp_clampIcc hα hab hf x₀).solvesCaputoIVPOn T
  exact hy_clamp.eqOn_Ico_of_lipschitz hα hsol
    ⟨max L 0, fun _ _ ↦ abs_comp_clampIcc_sub_le_max hab hf _ _⟩

/-- Any unclamped `SolvesCaputoIVP α f x₀` solution `y` whose values stay in `[a, b]` on `[0, ∞)`
agrees on `[0, ∞)` with the clamped solution `caputoIVPSolution α (f ∘ clampIcc a b) x₀`. -/
theorem eqOn_Ici_caputoIVPSolution_clampIcc_of_mem_Icc {α a b L : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) {x₀ : ℝ}
    {y : ℝ → ℝ} (hy : SolvesCaputoIVP α f x₀ y) (hmem : ∀ t ∈ Ici 0, y t ∈ Icc a b) :
    EqOn y (caputoIVPSolution α (f ∘ clampIcc a b) x₀) (Ici 0) := fun t ht ↦
  eqOn_Ico_caputoIVPSolution_clampIcc_of_mem_Icc hα hab hf (hy.solvesCaputoIVPOn (t + 1))
    (fun s hs ↦ hmem s hs.1) ⟨mem_Ici.mp ht, by linarith⟩

end ClampedExistence

/-! ### 6. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: for `α > 0`, `x(t) = t ^ α / Real.Gamma (α + 1)` solves the constant-forcing
Caputo IVP `SolvesCaputoIVP α (fun _ ↦ 1) 0 x`. -/
theorem solvesCaputoIVP_rpow_div_gamma_add_one {α : ℝ} (hα : 0 < α) :
    SolvesCaputoIVP α (fun _ ↦ 1) 0 (fun t ↦ t ^ α / Real.Gamma (α + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).div_const _
  · simp [Real.zero_rpow hα.ne']
  · intro t ht
    have hcomp : ((fun _ : ℝ ↦ (1 : ℝ)) ∘ fun s ↦ s ^ α / Real.Gamma (α + 1)) = fun _ ↦ 1 := rfl
    rw [hcomp, riemannLiouvilleIntegral_const hα (mem_Ici.mp ht) (1 : ℝ)]
    simp [smul_eq_mul]

/-- Exact evaluation of `ODE.caputoIVPSolution α (fun _ ↦ 1) 0` on `[0, ∞)` for `α > 0`. -/
theorem caputoIVPSolution_const_one {α t : ℝ} (hα : 0 < α) (ht : t ∈ Ici 0) :
    caputoIVPSolution α (fun _ ↦ 1) 0 t = t ^ α / Real.Gamma (α + 1) := by
  have hEq := eqOn_caputoIVPSolution_of_solvesCaputoIVP (L := 0) hα
    (fun _ _ ↦ by simp) (solvesCaputoIVP_rpow_div_gamma_add_one hα)
  exact (hEq ht).symm

/-- Negative witness: for `α > 0`, the constant zero function fails `SolvesCaputoIVP α (fun _ ↦ 1)
0 0`. -/
theorem not_solvesCaputoIVP_const_zero_one {α : ℝ} (hα : 0 < α) :
    ¬ SolvesCaputoIVP α (fun _ ↦ 1) 0 (0 : ℝ → ℝ) := by
  intro h
  have h1 := h.eq_at (t := 1) zero_le_one
  have hcomp : ((fun _ : ℝ ↦ (1 : ℝ)) ∘ (0 : ℝ → ℝ)) = fun _ ↦ 1 := rfl
  rw [hcomp, riemannLiouvilleIntegral_const hα zero_le_one (1 : ℝ)] at h1
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  simp [smul_eq_mul] at h1
  linarith [inv_pos.mpr hG]

end Witnesses

end ODE
