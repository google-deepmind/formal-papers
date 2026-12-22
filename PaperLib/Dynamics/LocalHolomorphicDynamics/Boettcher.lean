module

public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.Inverse

/-!
# Superattracting Fixed Points and Böttcher Coordinates

Near a fixed point $z_0 \in \mathbb{C}$ of a holomorphic germ $f \colon \mathbb{C} \to \mathbb{C}$
with vanishing multiplier $f'(z_0) = 0$ and finite analytic local degree $d \ge 2$, the nonlinear
dynamics of $f$ is biholomorphically conjugate to the pure power map $w \mapsto w^d$ near $0$ via a
Böttcher coordinate $\varphi$ satisfying $\varphi(z_0) = 0$, $\varphi'(z_0) \ne 0$, and
$\varphi(f(z)) = \varphi(z)^d$. This module develops superattracting local degree, Böttcher
coordinates, iterate multiplication and biholomorphic conjugacy invariance, Böttcher's existence
theorem on an invariant attracting disc via holomorphic logarithmic series, local univalent inverse
coordinates inside the attracting basin, germ uniqueness up to $(d - 1)$-th roots of unity, and
concrete complex witnesses.

## Main declarations

- `Dynamics.HasSuperattractingDegree`, `Dynamics.IsBoettcherCoord`: superattracting local degree
  $d \ge 2$ at $z_0$ and Böttcher coordinates solving $\varphi \circ f = \varphi^d$ near $z_0$.
- `Dynamics.hasSuperattractingDegree_iff_exists_eventuallyEq_pow_mul`: cofactor characterization
  $f(z) - z_0 = (z - z_0)^d g(z)$ with $g$ analytic at $z_0$ and $g(z_0) \ne 0$.
- `Dynamics.HasSuperattractingDegree.isSuperattractingFixedPt`,
  `Dynamics.HasSuperattractingDegree.iterate`,
  `Dynamics.HasSuperattractingDegree.of_eventuallyEq_comp`,
  `Dynamics.IsBoettcherCoord.hasSuperattractingDegree`: multiplier vanishing, iterate degree
  multiplication $d^n$, biholomorphic invariance, and recovery of superattracting degree from a
  Böttcher coordinate.
- `Dynamics.exists_pow_sub_one_eq_of_ne_zero`,
  `Dynamics.HasSuperattractingDegree.exists_boettcher_ball`,
  `Dynamics.HasSuperattractingDegree.exists_boettcher_ball_of_eq_one`,
  `Dynamics.HasSuperattractingDegree.exists_isBoettcherCoord`,
  `Dynamics.IsBoettcherCoord.exists_inverse_ball`: existence of Böttcher coordinates on an
  invariant disc inside `Dynamics.attractingBasin` and univalent local inverse coordinates on
  $B(0, r_0)$ ($0 < r_0 < 1$).
- `Dynamics.IsBoettcherCoord.deriv_div_pow_eq_one_and_eventuallyEq`,
  `Dynamics.IsBoettcherCoord.eventuallyEq_iff_deriv_eq`: uniqueness of Böttcher germs up to
  multiplication by $(d - 1)$-th roots of unity, together with concrete witnesses on $\mathbb{C}$.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology

namespace Dynamics

/-! ### Superattracting local degree, Böttcher coordinates, and boundary guards -/
section DefsAndGuards

/-- A map $f \colon \mathbb{C} \to \mathbb{C}$ has superattracting local degree $d$ at $z_0$ if $f$
is analytic at $z_0$, fixes $z_0$, satisfies $2 \le d$, and $z \mapsto f(z) - z_0$ has analytic
order of vanishing $d$ at $z_0$. -/
def HasSuperattractingDegree (f : ℂ → ℂ) (z₀ : ℂ) (d : ℕ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ IsFixedPt f z₀ ∧ 2 ≤ d ∧ analyticOrderAt (fun z ↦ f z - z₀) z₀ = d

/-- Definitional equality expanding `Dynamics.HasSuperattractingDegree f z₀ d`. -/
theorem hasSuperattractingDegree_def (f : ℂ → ℂ) (z₀ : ℂ) (d : ℕ) :
    HasSuperattractingDegree f z₀ d =
      (AnalyticAt ℂ f z₀ ∧ IsFixedPt f z₀ ∧ 2 ≤ d ∧
        analyticOrderAt (fun z ↦ f z - z₀) z₀ = d) := rfl

/-- Simp characterization of `Dynamics.HasSuperattractingDegree f z₀ d`. -/
@[simp, grind =] theorem hasSuperattractingDegree_iff {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} :
    HasSuperattractingDegree f z₀ d ↔
      AnalyticAt ℂ f z₀ ∧ IsFixedPt f z₀ ∧ 2 ≤ d ∧
        analyticOrderAt (fun z ↦ f z - z₀) z₀ = d := Iff.rfl

namespace HasSuperattractingDegree

/-- A map with superattracting local degree $d$ at $z_0$ is analytic at $z_0$. -/
theorem analyticAt {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) :
    AnalyticAt ℂ f z₀ := h.1

/-- A map with superattracting local degree $d$ at $z_0$ is complex-differentiable at $z_0$. -/
theorem differentiableAt {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) :
    DifferentiableAt ℂ f z₀ := h.analyticAt.differentiableAt

/-- A map with superattracting local degree $d$ at $z_0$ is continuous at $z_0$. -/
theorem continuousAt {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) :
    ContinuousAt f z₀ := h.analyticAt.continuousAt

/-- A map with superattracting local degree $d$ at $z_0$ fixes $z_0$. -/
theorem isFixedPt {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) :
    IsFixedPt f z₀ := h.2.1

/-- A superattracting local degree satisfies $2 \le d$. -/
theorem two_le {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) : 2 ≤ d :=
  h.2.2.1

/-- A superattracting local degree satisfies $1 < d$. -/
theorem one_lt {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) : 1 < d :=
  h.two_le

/-- A superattracting local degree is positive ($0 < d$). -/
theorem pos {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) : 0 < d :=
  zero_lt_two.trans_le h.two_le

/-- A superattracting local degree is nonzero ($d \ne 0$). -/
theorem ne_zero {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) : d ≠ 0 :=
  h.pos.ne'

/-- At a fixed point of superattracting local degree $d$, $z \mapsto f(z) - z_0$ has analytic
order $d$ at $z_0$. -/
theorem analyticOrderAt_eq {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) :
    analyticOrderAt (fun z ↦ f z - z₀) z₀ = d := h.2.2.2

/-- The superattracting local degree of $f$ at $z_0$ is unique whenever it exists. -/
theorem unique {f : ℂ → ℂ} {z₀ : ℂ} {d₁ d₂ : ℕ}
    (h₁ : HasSuperattractingDegree f z₀ d₁) (h₂ : HasSuperattractingDegree f z₀ d₂) :
    d₁ = d₂ :=
  Nat.cast_inj.mp (h₁.analyticOrderAt_eq.symm.trans h₂.analyticOrderAt_eq)

/-- A germ with finite superattracting local degree $d$ at $z_0$ is not locally constant near
$z_0$. -/
theorem not_eventuallyEq_const {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : HasSuperattractingDegree f z₀ d) :
    ¬ (f =ᶠ[𝓝 z₀] fun _ ↦ z₀) := fun hconst ↦
  ENat.natCast_ne_top d (h.analyticOrderAt_eq.symm.trans
    (analyticOrderAt_eq_top.mpr (hconst.mono fun _ hz ↦ sub_eq_zero.mpr hz)))

/-- Germ congruence for `Dynamics.HasSuperattractingDegree` under $f_1 =^{\mathrm{ev}}_{z_0} f_2$.
-/
theorem congr {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : HasSuperattractingDegree f₁ z₀ d) (heq : f₁ =ᶠ[𝓝 z₀] f₂) :
    HasSuperattractingDegree f₂ z₀ d :=
  ⟨h.analyticAt.congr heq, heq.symm.eq_of_nhds.trans h.isFixedPt.eq, h.two_le,
    (analyticOrderAt_congr (heq.symm.mono fun _ hz ↦ congrArg (· - z₀) hz)).trans
      h.analyticOrderAt_eq⟩

end HasSuperattractingDegree

/-- Two germs agreeing on a neighborhood of $z_0$ have the same superattracting local degree at
$z_0$. -/
theorem hasSuperattractingDegree_congr {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (heq : f₁ =ᶠ[𝓝 z₀] f₂) :
    HasSuperattractingDegree f₁ z₀ d ↔ HasSuperattractingDegree f₂ z₀ d :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Cofactor characterization of superattracting local degree: $f$ has superattracting local degree
$d$ at $z_0$ if and only if $2 \le d$ and $f(z) - z_0 = (z - z_0)^d g(z)$ near $z_0$ for some $g$
analytic at $z_0$ with $g(z_0) \ne 0$. -/
theorem hasSuperattractingDegree_iff_exists_eventuallyEq_pow_mul {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} :
    HasSuperattractingDegree f z₀ d ↔
      2 ≤ d ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (fun z ↦ f z - z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ d * g z := by
  constructor
  · intro h
    obtain ⟨g, hg, hg0, hfg⟩ :=
      (h.analyticAt.fun_sub analyticAt_const).analyticOrderAt_eq_natCast.mp h.analyticOrderAt_eq
    exact ⟨h.two_le, g, hg, hg0, hfg.mono fun _ hz ↦ by simpa [smul_eq_mul] using hz⟩
  · rintro ⟨hd, g, hg, hg0, hfg⟩
    have hpow_an : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ d * g z) z₀ :=
      ((analyticAt_id.fun_sub analyticAt_const).fun_pow d).fun_mul hg
    have hf_eq : (fun z ↦ (z - z₀) ^ d * g z + z₀) =ᶠ[𝓝 z₀] f :=
      hfg.symm.mono fun z (hz : (z - z₀) ^ d * g z = f z - z₀) ↦ by linear_combination hz
    have hf_an : AnalyticAt ℂ f z₀ := (hpow_an.fun_add analyticAt_const).congr hf_eq
    have hfix : IsFixedPt f z₀ := by
      have h0 : f z₀ - z₀ = (z₀ - z₀) ^ d * g z₀ := hfg.self_of_nhds
      rw [sub_self, zero_pow (by omega), zero_mul] at h0
      exact sub_eq_zero.mp h0
    have hord : analyticOrderAt (fun z ↦ f z - z₀) z₀ = d :=
      (hf_an.fun_sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
        ⟨g, hg, hg0, hfg.mono fun _ hz ↦ by simpa [smul_eq_mul] using hz⟩
    exact ⟨hf_an, hfix, hd, hord⟩

/-- Extraction of the nonvanishing analytic cofactor $g$ in $f(z) - z_0 = (z - z_0)^d g(z)$. -/
theorem HasSuperattractingDegree.exists_eventuallyEq_pow_mul {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : HasSuperattractingDegree f z₀ d) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      (fun z ↦ f z - z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ d * g z :=
  (hasSuperattractingDegree_iff_exists_eventuallyEq_pow_mul.mp h).2

/-- A map $\varphi \colon \mathbb{C} \to \mathbb{C}$ is a Böttcher coordinate of degree $d$ for $f$
at $z_0$ if $2 \le d$, $\varphi$ is analytic at $z_0$, $\varphi(z_0) = 0$, $\varphi'(z_0) \ne 0$,
and $\varphi(f(z)) = \varphi(z)^d$ on a neighborhood of $z_0$. -/
def IsBoettcherCoord (f φ : ℂ → ℂ) (z₀ : ℂ) (d : ℕ) : Prop :=
  2 ≤ d ∧ AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ ≠ 0 ∧ (φ ∘ f) =ᶠ[𝓝 z₀] fun z ↦ φ z ^ d

/-- Definitional equality expanding `Dynamics.IsBoettcherCoord f φ z₀ d`. -/
theorem isBoettcherCoord_def (f φ : ℂ → ℂ) (z₀ : ℂ) (d : ℕ) :
    IsBoettcherCoord f φ z₀ d =
      (2 ≤ d ∧ AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ ≠ 0 ∧
        (φ ∘ f) =ᶠ[𝓝 z₀] fun z ↦ φ z ^ d) := rfl

/-- Simp characterization of `Dynamics.IsBoettcherCoord f φ z₀ d`. -/
@[simp, grind =] theorem isBoettcherCoord_iff {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} :
    IsBoettcherCoord f φ z₀ d ↔
      2 ≤ d ∧ AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ ≠ 0 ∧
        (φ ∘ f) =ᶠ[𝓝 z₀] fun z ↦ φ z ^ d := Iff.rfl

namespace IsBoettcherCoord

/-- The degree of a Böttcher coordinate satisfies $2 \le d$. -/
theorem two_le {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) : 2 ≤ d := h.1

/-- The degree of a Böttcher coordinate satisfies $1 < d$. -/
theorem one_lt {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) : 1 < d := h.two_le

/-- The degree of a Böttcher coordinate is positive ($0 < d$). -/
theorem pos {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) : 0 < d :=
  zero_lt_two.trans_le h.two_le

/-- The degree of a Böttcher coordinate is nonzero ($d \ne 0$). -/
theorem ne_zero {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) : d ≠ 0 :=
  h.pos.ne'

/-- A Böttcher coordinate at $z_0$ is analytic at $z_0$. -/
theorem analyticAt {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) :
    AnalyticAt ℂ φ z₀ := h.2.1

/-- A Böttcher coordinate at $z_0$ is complex-differentiable at $z_0$. -/
theorem differentiableAt {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) :
    DifferentiableAt ℂ φ z₀ := h.analyticAt.differentiableAt

/-- A Böttcher coordinate at $z_0$ is continuous at $z_0$. -/
theorem continuousAt {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) :
    ContinuousAt φ z₀ := h.analyticAt.continuousAt

/-- A Böttcher coordinate at $z_0$ vanishes at $z_0$. -/
theorem map_eq_zero {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) : φ z₀ = 0 :=
  h.2.2.1

/-- A Böttcher coordinate at $z_0$ has nonzero derivative at $z_0$. -/
theorem deriv_ne_zero {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) :
    deriv φ z₀ ≠ 0 := h.2.2.2.1

/-- A Böttcher coordinate satisfies the functional equation $\varphi(f(z)) = \varphi(z)^d$
near $z_0$. -/
theorem comp_eventuallyEq {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) :
    (φ ∘ f) =ᶠ[𝓝 z₀] fun z ↦ φ z ^ d := h.2.2.2.2

/-- A Böttcher coordinate does not vanish identically on any neighborhood of $z_0$. -/
theorem not_eventuallyEq_zero {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ} (h : IsBoettcherCoord f φ z₀ d) :
    ¬ (φ =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ)) := fun hzero ↦
  h.deriv_ne_zero (hzero.deriv_eq.trans (deriv_const z₀ (0 : ℂ)))

/-- Germ congruence in $f$ for `Dynamics.IsBoettcherCoord`. -/
theorem congr_left {f₁ f₂ φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : IsBoettcherCoord f₁ φ z₀ d) (hf : f₁ =ᶠ[𝓝 z₀] f₂) :
    IsBoettcherCoord f₂ φ z₀ d := by
  refine ⟨h.two_le, h.analyticAt, h.map_eq_zero, h.deriv_ne_zero, ?_⟩
  filter_upwards [h.comp_eventuallyEq, hf] with z hz hfz
  simpa [Function.comp_apply, ← hfz] using hz

/-- Germ congruence in $\varphi$ for `Dynamics.IsBoettcherCoord` at a continuous fixed point. -/
theorem congr_right {f φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : IsBoettcherCoord f φ₁ z₀ d) (hφ : φ₁ =ᶠ[𝓝 z₀] φ₂)
    (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀) :
    IsBoettcherCoord f φ₂ z₀ d := by
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  refine ⟨h.two_le, h.analyticAt.congr hφ, hφ.symm.eq_of_nhds.trans h.map_eq_zero,
    fun hd ↦ h.deriv_ne_zero (hφ.deriv_eq.trans hd), ?_⟩
  filter_upwards [h.comp_eventuallyEq, hφ, hft.eventually hφ] with z hz h₁ h₂
  simp only [Function.comp_apply] at hz ⊢
  rw [← h₂, hz, h₁]

/-- Germ congruence in both $f$ and $\varphi$ for `Dynamics.IsBoettcherCoord` at a continuous fixed
point $z_0$. -/
theorem congr {f₁ f₂ φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hf : f₁ =ᶠ[𝓝 z₀] f₂) (hφ : φ₁ =ᶠ[𝓝 z₀] φ₂)
    (hf₁ : ContinuousAt f₁ z₀) (hfix₁ : IsFixedPt f₁ z₀) :
    IsBoettcherCoord f₁ φ₁ z₀ d ↔ IsBoettcherCoord f₂ φ₂ z₀ d := by
  have hf₂ : ContinuousAt f₂ z₀ := hf₁.congr hf
  have hfix₂ : IsFixedPt f₂ z₀ := hf.symm.eq_of_nhds.trans hfix₁.eq
  exact ⟨fun h ↦ (h.congr_right hφ hf₁ hfix₁).congr_left hf,
    fun h ↦ (h.congr_right hφ.symm hf₂ hfix₂).congr_left hf.symm⟩

end IsBoettcherCoord

/-- Degree $0$ is excluded from `Dynamics.HasSuperattractingDegree`. -/
theorem not_hasSuperattractingDegree_zero (f : ℂ → ℂ) (z₀ : ℂ) :
    ¬ HasSuperattractingDegree f z₀ 0 := by simp

/-- Degree $1$ (invertible local germs) is excluded from `Dynamics.HasSuperattractingDegree`. -/
theorem not_hasSuperattractingDegree_one (f : ℂ → ℂ) (z₀ : ℂ) :
    ¬ HasSuperattractingDegree f z₀ 1 := by simp

/-- Degree $0$ is excluded from `Dynamics.IsBoettcherCoord`. -/
theorem not_isBoettcherCoord_zero (f φ : ℂ → ℂ) (z₀ : ℂ) : ¬ IsBoettcherCoord f φ z₀ 0 := by simp

/-- Degree $1$ is excluded from `Dynamics.IsBoettcherCoord`. -/
theorem not_isBoettcherCoord_one (f φ : ℂ → ℂ) (z₀ : ℂ) : ¬ IsBoettcherCoord f φ z₀ 1 := by simp

/-- Higher-multiplicity powers $\varphi^k$ ($k \ge 2$) of a differentiable germ $\varphi$ vanishing
at $z_0$ cannot be Böttcher coordinates because their first derivative at $z_0$ vanishes. -/
theorem not_isBoettcherCoord_pow_of_two_le (f : ℂ → ℂ) {φ : ℂ → ℂ} {z₀ : ℂ} (d : ℕ)
    (hφ : DifferentiableAt ℂ φ z₀) (hφ0 : φ z₀ = 0) {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsBoettcherCoord f (fun z ↦ φ z ^ k) z₀ d := by
  intro h
  have hd : HasDerivAt (fun z ↦ φ z ^ k) ((k : ℂ) * φ z₀ ^ (k - 1) * deriv φ z₀) z₀ :=
    hφ.hasDerivAt.pow k
  rw [hφ0, zero_pow (by omega : k - 1 ≠ 0), mul_zero, zero_mul] at hd
  exact h.deriv_ne_zero hd.deriv

end DefsAndGuards

/-! ### Iterate multiplication and biholomorphic invariance of superattracting degree -/
section Invariance

/-- Every germ of superattracting local degree $d \ge 2$ at $z_0$ has vanishing derivative
$f'(z_0) = 0$. -/
theorem HasSuperattractingDegree.deriv_eq_zero {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : HasSuperattractingDegree f z₀ d) :
    deriv f z₀ = 0 := by
  have hord : analyticOrderAt (deriv f) z₀ + 1 = d := by
    have hderiv := h.analyticAt.analyticOrderAt_deriv_add_one
    rwa [h.isFixedPt.eq, h.analyticOrderAt_eq] at hderiv
  refine apply_eq_zero_of_analyticOrderAt_ne_zero fun h0 ↦ ?_
  rw [h0, zero_add] at hord
  have hd1 : d = 1 := by simpa using hord.symm
  linarith [h.two_le]

/-- Every fixed point of superattracting local degree $d \ge 2$ is a superattracting fixed point in
the sense of `Dynamics.IsSuperattractingFixedPt`. -/
theorem HasSuperattractingDegree.isSuperattractingFixedPt {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : HasSuperattractingDegree f z₀ d) :
    IsSuperattractingFixedPt f z₀ :=
  isSuperattractingFixedPt_iff.mpr ⟨h.isFixedPt, h.differentiableAt, h.deriv_eq_zero⟩

/-- If $f$ has superattracting local degree $d$ at $z_0$, then for every integer $n \ge 1$ the
iterate $f^{[n]}$ has superattracting local degree $d^n$ at $z_0$. -/
theorem HasSuperattractingDegree.iterate {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h : HasSuperattractingDegree f z₀ d) {n : ℕ} (hn : 1 ≤ n) :
    HasSuperattractingDegree (f^[n]) z₀ (d ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hprev := ih (Nat.succ_le_succ (Nat.zero_le k))
    have han_next : AnalyticAt ℂ (f^[k + 1 + 1]) z₀ := by
      rw [Function.iterate_succ']
      exact h.analyticAt.comp_of_eq hprev.analyticAt hprev.isFixedPt.eq
    have htwo_le : 2 ≤ d ^ (k + 1 + 1) :=
      (h.two_le.trans (by simpa using Nat.pow_le_pow_right h.pos (by omega : 1 ≤ k + 1 + 1)))
    have hsub_an : AnalyticAt ℂ (fun w ↦ f w - z₀) (f^[k + 1] z₀) :=
      hprev.isFixedPt.eq.symm ▸ (h.analyticAt.fun_sub analyticAt_const)
    have hord : analyticOrderAt (fun z ↦ f^[k + 1 + 1] z - z₀) z₀ = (d ^ (k + 1 + 1) : ℕ) := by
      rw [Function.iterate_succ' f (k + 1)]
      change analyticOrderAt ((fun w ↦ f w - z₀) ∘ f^[k + 1]) z₀ = (d ^ (k + 1 + 1) : ℕ)
      rw [hsub_an.analyticOrderAt_comp hprev.analyticAt, hprev.isFixedPt.eq,
        h.analyticOrderAt_eq, hprev.analyticOrderAt_eq, ← Nat.cast_mul, ← pow_succ']
    exact ⟨han_next, h.isFixedPt.iterate (k + 1 + 1), htwo_le, hord⟩

/-- Local analytic semiconjugacy $\eta \circ f =^{\mathrm{ev}}_{z_0} h \circ \eta$ with
$\eta'(z_0) \ne 0$ preserves `Dynamics.HasSuperattractingDegree`. -/
theorem HasSuperattractingDegree.of_eventuallyEq_comp {f η h : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hf : HasSuperattractingDegree f z₀ d) (hη : AnalyticAt ℂ η z₀) (hη' : deriv η z₀ ≠ 0)
    (hh : AnalyticAt ℂ h (η z₀)) (hconj : (η ∘ f) =ᶠ[𝓝 z₀] (h ∘ η)) :
    HasSuperattractingDegree h (η z₀) d := by
  have hfix_h : IsFixedPt h (η z₀) := by
    have heval : η (f z₀) = h (η z₀) := hconj.self_of_nhds
    rwa [hf.isFixedPt.eq, eq_comm] at heval
  have hsub_ev : ((fun w ↦ h w - η z₀) ∘ η) =ᶠ[𝓝 z₀] ((fun w ↦ η w - η z₀) ∘ f) :=
    hconj.symm.mono fun z (hz : h (η z) = η (f z)) ↦ by simp [Function.comp_apply, hz]
  have hη_sub_an : AnalyticAt ℂ (fun w ↦ η w - η z₀) (f z₀) :=
    hf.isFixedPt.eq.symm ▸ (hη.fun_sub analyticAt_const)
  have hord : analyticOrderAt (fun w ↦ h w - η z₀) (η z₀) = d := by
    rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := fun w ↦ h w - η z₀) hη hη',
      analyticOrderAt_congr hsub_ev, hη_sub_an.analyticOrderAt_comp hf.analyticAt,
      hf.isFixedPt.eq, hη.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hη',
      hf.analyticOrderAt_eq, one_mul]
  exact ⟨hh, hfix_h, hf.two_le, hord⟩

/-- Iterated Böttcher equation: if $\varphi$ is a Böttcher coordinate of degree $d$ for $f$ at a
continuous fixed point $z_0$, then $\varphi(f^{[n]}(z)) = \varphi(z)^{d^n}$ near $z_0$ for every
$n \in \mathbb{N}$. -/
theorem IsBoettcherCoord.comp_iterate_eventuallyEq {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hφ : IsBoettcherCoord f φ z₀ d) (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀) (n : ℕ) :
    (φ ∘ f^[n]) =ᶠ[𝓝 z₀] fun z ↦ φ z ^ (d ^ n) := by
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  induction n with
  | zero => filter_upwards with z; simp
  | succ n ih =>
    filter_upwards [hft.eventually ih, hφ.comp_eventuallyEq] with z hz₁ hz₂
    simp only [Function.comp_apply] at hz₁ hz₂ ⊢
    rw [Function.iterate_succ_apply, hz₁, hz₂, ← pow_mul, pow_succ']

/-- If $f$ is analytic at a fixed point $z_0$ and admits a Böttcher coordinate of degree $d$ at
$z_0$, then $f$ has superattracting local degree $d$ at $z_0$. -/
theorem IsBoettcherCoord.hasSuperattractingDegree {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hφ : IsBoettcherCoord f φ z₀ d) (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) :
    HasSuperattractingDegree f z₀ d := by
  have hord_φ : analyticOrderAt φ z₀ = 1 :=
    hφ.analyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hφ.map_eq_zero hφ.deriv_ne_zero
  have hφ_fz₀ : AnalyticAt ℂ φ (f z₀) := hfix.eq.symm ▸ hφ.analyticAt
  have hcomp₁ : analyticOrderAt (φ ∘ f) z₀ = analyticOrderAt (fun z ↦ f z - z₀) z₀ := by
    rw [hφ_fz₀.analyticOrderAt_comp hf, hfix.eq, hord_φ, one_mul]
  have hcomp₂ : analyticOrderAt (φ ∘ f) z₀ = d := by
    have hpow_eq : (φ ∘ f) =ᶠ[𝓝 z₀] (φ ^ d) := hφ.comp_eventuallyEq
    rw [analyticOrderAt_congr hpow_eq, analyticOrderAt_pow hφ.analyticAt d, hord_φ, nsmul_one]
  exact ⟨hf, hfix, hφ.two_le, hcomp₁.symm.trans hcomp₂⟩

end Invariance

/-! ### Böttcher's theorem: existence, invariant basin, and local univalent inverse -/
section Existence

/-- Every nonzero complex number $a \ne 0$ admits a nonzero $(d - 1)$-th root for $d \ge 2$. -/
theorem exists_pow_sub_one_eq_of_ne_zero {a : ℂ} (ha : a ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℂ, c ≠ 0 ∧ c ^ (d - 1) = a := by
  refine ⟨Complex.exp (Complex.log a / (d - 1 : ℕ)), Complex.exp_ne_zero _, ?_⟩
  have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hd1, Complex.exp_log ha]

private lemma exists_contracting_slitPlane_ball {f g : ℂ → ℂ} {z₀ c : ℂ} {d : ℕ}
    (hf : HasSuperattractingDegree f z₀ d) (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0)
    (hfg : (fun z ↦ f z - z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ d * g z)
    (hc : c ^ (d - 1) = g z₀) (hc_ne : c ≠ 0) :
    ∃ r > 0, AnalyticOnNhd ℂ f (Metric.ball z₀ r) ∧
      AnalyticOnNhd ℂ (fun z ↦ (g z₀)⁻¹ * g z) (Metric.ball z₀ r) ∧
      MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) ∧
      Metric.ball z₀ r ⊆ attractingBasin f z₀ ∧
      (∀ z ∈ Metric.ball z₀ r,
        c * (f z - z₀) = (c * (z - z₀)) ^ d * ((g z₀)⁻¹ * g z) ∧
        (g z₀)⁻¹ * g z ∈ Complex.slitPlane ∧
        ‖Complex.log ((g z₀)⁻¹ * g z)‖ ≤ 1) := by
  have hd_two : 2 ≤ d := hf.two_le
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hc_pow : c ^ d = c * g z₀ := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ', hc]
  let h : ℂ → ℂ := fun z ↦ (g z₀)⁻¹ * g z
  let u : ℂ → ℂ := fun z ↦ c * (z - z₀)
  have hh_an : AnalyticAt ℂ h z₀ := analyticAt_const.fun_mul hg
  have hh0 : h z₀ = 1 := inv_mul_cancel₀ hg0
  have hh0_slit : h z₀ ∈ Complex.slitPlane := by
    rw [hh0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  have hlog0 : Complex.log (h z₀) = 0 := by rw [hh0, Complex.log_one]
  have hu_ev : ∀ᶠ z in 𝓝 z₀, u (f z) = u z ^ d * h z := by
    filter_upwards [hfg] with z (hz : f z - z₀ = (z - z₀) ^ d * g z)
    have hg_inv : g z = g z₀ * h z := (mul_inv_cancel_left₀ hg0 (g z)).symm
    simp only [u, hz, mul_pow]
    calc
      c * ((z - z₀) ^ d * g z) = c * ((z - z₀) ^ d * (g z₀ * h z)) := by rw [← hg_inv]
      _ = (c * g z₀) * (z - z₀) ^ d * h z := by ring
      _ = c ^ d * (z - z₀) ^ d * h z := by rw [hc_pow]
  have hh_near_one : ∀ᶠ z in 𝓝 z₀, ‖h z - 1‖ < (1 / 2 : ℝ) := by
    have hcont : ContinuousAt (fun z ↦ ‖h z - 1‖) z₀ :=
      (hh_an.continuousAt.sub_const (1 : ℂ)).norm
    have ht : Tendsto (fun z ↦ ‖h z - 1‖) (𝓝 z₀) (𝓝 0) := by simpa [hh0] using hcont.tendsto
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hlog_le_one : ∀ᶠ z in 𝓝 z₀, ‖Complex.log (h z)‖ ≤ 1 := by
    have ht : Tendsto (fun z ↦ ‖Complex.log (h z)‖) (𝓝 z₀) (𝓝 0) := by
      simpa [hlog0] using ((hh_an.continuousAt.clog hh0_slit).norm).tendsto
    exact (ht.eventually (Iio_mem_nhds one_pos)).mono fun _ hz ↦ hz.le
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (hf.analyticAt.eventually_analyticAt.and
      (hh_an.eventually_analyticAt.and (hu_ev.and (hh_near_one.and hlog_le_one))))
  let r : ℝ := min δ (1 / (3 * ‖c‖))
  have hr : 0 < r := lt_min hδ (div_pos one_pos (by positivity))
  have hcr : ‖c‖ * r ≤ 1 / 3 := by
    have hle : r ≤ 1 / (3 * ‖c‖) := min_le_right δ (1 / (3 * ‖c‖))
    linarith [(le_div_iff₀ (by positivity : 0 < 3 * ‖c‖)).mp hle]
  let B : Set ℂ := Metric.ball z₀ r
  have hB : ∀ z ∈ B, AnalyticAt ℂ f z ∧ AnalyticAt ℂ h z ∧
      u (f z) = u z ^ d * h z ∧ ‖h z - 1‖ < (1 / 2 : ℝ) ∧ ‖Complex.log (h z)‖ ≤ 1 :=
    fun z hz ↦ hδ_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hh_slit_B : ∀ z ∈ B, h z ∈ Complex.slitPlane := fun z hz ↦ by
    have hlt := (Complex.abs_re_le_norm (h z - 1)).trans_lt (hB z hz).2.2.2.1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hlt
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hstep_norm : ∀ z ∈ B, ‖f z - z₀‖ ≤ (1 / 2 : ℝ) * ‖z - z₀‖ := fun z hz ↦ by
    have hzr : ‖z - z₀‖ < r := by simpa [B, dist_eq_norm] using hz
    have huz_le : ‖u z‖ ≤ (1 / 3 : ℝ) := by
      simp only [u, norm_mul]; nlinarith [norm_nonneg (z - z₀)]
    have hpow_le : ‖u z‖ ^ d ≤ (1 / 3 : ℝ) * ‖u z‖ := by
      have hpow1 : ‖u z‖ ^ (d - 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      rw [show d = (d - 2) + 1 + 1 by omega, pow_succ, pow_succ]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hpow1 huz_le (norm_nonneg _) zero_le_one)
        (norm_nonneg _)).trans_eq (by ring)
    have hh_norm : ‖h z‖ ≤ (3 / 2 : ℝ) := by
      have htri : ‖h z‖ ≤ ‖h z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (h z - 1) (1 : ℂ)
      rw [norm_one] at htri; linarith [(hB z hz).2.2.2.1]
    have hmul_le : ‖c‖ * ‖f z - z₀‖ ≤ ‖c‖ * ((1 / 2 : ℝ) * ‖z - z₀‖) := by
      calc
        ‖c‖ * ‖f z - z₀‖ = ‖u z‖ ^ d * ‖h z‖ := by
            simpa [u, norm_mul, norm_pow] using congrArg norm (hB z hz).2.2.1
        _ ≤ ((1 / 3 : ℝ) * ‖u z‖) * (3 / 2 : ℝ) := by gcongr
        _ = ‖c‖ * ((1 / 2 : ℝ) * ‖z - z₀‖) := by simp only [u, norm_mul]; ring
    exact le_of_mul_le_mul_left hmul_le hc_norm_pos
  have hmaps : MapsTo f B B := fun z hz ↦ by
    have hzr : ‖z - z₀‖ < r := by simpa [B, dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hstep_norm z hz).trans_lt (by linarith [norm_nonneg (z - z₀)])
  have hiter_norm : ∀ z ∈ B, ∀ n : ℕ, ‖f^[n] z - z₀‖ ≤ (1 / 2 : ℝ) ^ n * ‖z - z₀‖ := fun z hz n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep_norm _ (hmaps.iterate n hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hbasin : B ⊆ attractingBasin f z₀ := fun z hz ↦ by
    rw [mem_attractingBasin_iff, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (hiter_norm z hz) ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖z - z₀‖
  exact ⟨r, hr, fun z hz ↦ (hB z hz).1, fun z hz ↦ (hB z hz).2.1, hmaps, hbasin,
    fun z hz ↦ ⟨(hB z hz).2.2.1, hh_slit_B z hz, (hB z hz).2.2.2.2⟩⟩

/-- **Böttcher's existence theorem on an invariant attracting disc**: if $f$ has superattracting
local degree $d \ge 2$ at $z_0$ with cofactor $g$ ($f(z) - z_0 = (z - z_0)^d g(z)$ near $z_0$,
$g$ analytic at $z_0$, $g(z_0) \ne 0$) and $c^{d - 1} = g(z_0)$, then there exist $r > 0$ and
$\varphi \colon \mathbb{C} \to \mathbb{C}$ such that $f$ and $\varphi$ are analytic on
$B(z_0, r)$, $f(B(z_0, r)) \subseteq B(z_0, r) \subseteq \mathcal{A}(f, z_0)$, $\varphi(z_0) = 0$,
$\varphi'(z_0) = c$, $\varphi(f(z)) = \varphi(z)^d$ on $B(z_0, r)$, and $\varphi$ is a Böttcher
coordinate of degree $d$ for $f$ at $z_0$. -/
theorem HasSuperattractingDegree.exists_boettcher_ball {f g : ℂ → ℂ} {z₀ c : ℂ} {d : ℕ}
    (hf : HasSuperattractingDegree f z₀ d) (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0)
    (hfg : (fun z ↦ f z - z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ d * g z)
    (hc : c ^ (d - 1) = g z₀) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ f (Metric.ball z₀ r) ∧
      AnalyticOnNhd ℂ φ (Metric.ball z₀ r) ∧ MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) ∧
      Metric.ball z₀ r ⊆ attractingBasin f z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ = c ∧
      (∀ z ∈ Metric.ball z₀ r, φ (f z) = φ z ^ d) ∧ IsBoettcherCoord f φ z₀ d := by
  have hd_sub : d - 1 ≠ 0 := by have := hf.two_le; omega
  have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_pow hd_sub] at hc; exact hg0 hc.symm
  obtain ⟨r, hr, hf_an, hh_an_B, hmaps, hbasin, hB_props⟩ :=
    exists_contracting_slitPlane_ball hf hg hg0 hfg hc hc_ne
  let B : Set ℂ := Metric.ball z₀ r
  let h : ℂ → ℂ := fun z ↦ (g z₀)⁻¹ * g z
  let u : ℂ → ℂ := fun z ↦ c * (z - z₀)
  let term : ℕ → ℂ → ℂ := fun n z ↦ ((d : ℂ) ^ (n + 1))⁻¹ * Complex.log (h (f^[n] z))
  let S : ℂ → ℂ := fun z ↦ ∑' n : ℕ, term n z
  have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hf.pos
  let maj : ℕ → ℝ := fun n ↦ (d : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ n
  have hmaj_sum : Summable maj :=
    (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hf.one_lt))).mul_left _
  have hterm_le : ∀ n : ℕ, ∀ z ∈ B, ‖term n z‖ ≤ maj n := fun n z hz ↦ by
    have hlog_n : ‖Complex.log (h (f^[n] z))‖ ≤ 1 := (hB_props _ (hmaps.iterate n hz)).2.2
    simp only [term, maj, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, pow_succ', inv_pow]
    exact (mul_le_mul_of_nonneg_left hlog_n (by positivity)).trans_eq (by rw [mul_one, mul_inv])
  have hsum_loc : SummableLocallyUniformlyOn term B :=
    ⟨S, (tendstoUniformlyOn_tsum hmaj_sum hterm_le).tendstoLocallyUniformlyOn⟩
  have hterm_diff : ∀ n : ℕ, ∀ z ∈ B, DifferentiableAt ℂ (term n) z := fun n z hz ↦ by
    have hfn_diff := hf_an.differentiableOn.iterate hmaps n
    have hcomp_diff := hh_an_B.differentiableOn.comp hfn_diff (hmaps.iterate n)
    have hlog_diff : DifferentiableOn ℂ (term n) B :=
      (hcomp_diff.clog fun w hw ↦ (hB_props _ (hmaps.iterate n hw)).2.1).const_mul _
    exact hlog_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hS_an : AnalyticOnNhd ℂ S B :=
    (hsum_loc.differentiableOn isOpen_ball hterm_diff).analyticOnNhd isOpen_ball
  have hS_zero : S z₀ = 0 := by
    have hlog0 : Complex.log (h z₀) = 0 := by simp [h, inv_mul_cancel₀ hg0]
    have h0 : ∀ n : ℕ, term n z₀ = 0 := fun n ↦ by simp [term, (hf.isFixedPt.iterate n).eq, hlog0]
    simp [S, h0]
  have hS_feq : ∀ z ∈ B, Complex.log (h z) + S (f z) = (d : ℂ) * S z := fun z hz ↦ by
    have hsum_z : Summable (fun n ↦ term n z) := hmaj_sum.of_norm_bounded fun n ↦ hterm_le n z hz
    have hstep_term : ∀ n : ℕ, term (n + 1) z = (d : ℂ)⁻¹ * term n (f z) := fun n ↦ by
      simp only [term, Function.iterate_succ_apply]
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, pow_add, pow_one, mul_inv, mul_assoc]
    have hsplit : S z = (d : ℂ)⁻¹ * Complex.log (h z) + (d : ℂ)⁻¹ * S (f z) := by
      change (∑' n : ℕ, term n z) = _
      rw [hsum_z.tsum_eq_zero_add, show term 0 z = (d : ℂ)⁻¹ * Complex.log (h z) by simp [term]]
      congr 1; simp_rw [hstep_term]; exact tsum_mul_left
    have hd_ne_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
    rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd_ne_c, one_mul, one_mul]
  let φ : ℂ → ℂ := fun z ↦ u z * Complex.exp (S z)
  have hφ_an : AnalyticOnNhd ℂ φ B := fun z hz ↦
    (analyticAt_const.fun_mul (analyticAt_id.fun_sub analyticAt_const)).fun_mul (hS_an z hz).cexp'
  have hφ_z₀ : φ z₀ = 0 := by simp [φ, u]
  have hφ_deriv : deriv φ z₀ = c := by
    have hu_d : HasDerivAt u c z₀ := by simpa using ((hasDerivAt_id z₀).sub_const z₀).const_mul c
    have hexp_d := (hS_an z₀ (Metric.mem_ball_self hr)).cexp'.differentiableAt.hasDerivAt
    have hprod := hu_d.mul hexp_d
    have hval : c * Complex.exp (S z₀) + u z₀ * deriv (fun z ↦ Complex.exp (S z)) z₀ = c := by
      simp [u, hS_zero]
    rw [hval] at hprod
    exact hprod.deriv
  have hφ_conj : ∀ z ∈ B, φ (f z) = φ z ^ d := fun z hz ↦ by
    have hhz_ne : h z ≠ 0 := Complex.slitPlane_ne_zero (hB_props z hz).2.1
    have hu_z : u (f z) = u z ^ d * h z := (hB_props z hz).1
    calc
      φ (f z) = u z ^ d * (h z * Complex.exp (S (f z))) := by simp only [φ, hu_z, mul_assoc]
      _ = u z ^ d * (Complex.exp (Complex.log (h z)) * Complex.exp (S (f z))) := by
          rw [Complex.exp_log hhz_ne]
      _ = u z ^ d * Complex.exp ((d : ℂ) * S z) := by rw [← Complex.exp_add, hS_feq z hz]
      _ = φ z ^ d := by rw [Complex.exp_natCast_mul]; simp [φ, mul_pow]
  have hφ_boettcher : IsBoettcherCoord f φ z₀ d :=
    ⟨hf.two_le, hφ_an z₀ (Metric.mem_ball_self hr), hφ_z₀, hφ_deriv ▸ hc_ne,
      Eventually.mono (Metric.ball_mem_nhds z₀ hr) hφ_conj⟩
  exact ⟨r, φ, hr, hf_an, hφ_an, hmaps, hbasin, hφ_z₀, hφ_deriv, hφ_conj, hφ_boettcher⟩

/-- Normalized Böttcher coordinate on an invariant attracting disc when the leading cofactor equals
$1$ at $z_0$: taking $c = 1$ yields $\varphi'(z_0) = 1$. -/
theorem HasSuperattractingDegree.exists_boettcher_ball_of_eq_one {f g : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hf : HasSuperattractingDegree f z₀ d) (hg : AnalyticAt ℂ g z₀) (hg1 : g z₀ = 1)
    (hfg : (fun z ↦ f z - z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ d * g z) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ f (Metric.ball z₀ r) ∧
      AnalyticOnNhd ℂ φ (Metric.ball z₀ r) ∧ MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) ∧
      Metric.ball z₀ r ⊆ attractingBasin f z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ = 1 ∧
      (∀ z ∈ Metric.ball z₀ r, φ (f z) = φ z ^ d) ∧ IsBoettcherCoord f φ z₀ d :=
  hf.exists_boettcher_ball hg (hg1 ▸ one_ne_zero) hfg (by rw [one_pow, hg1])

/-- Every germ of superattracting local degree $d \ge 2$ at $z_0$ admits a Böttcher coordinate of
degree $d$ at $z_0$. -/
theorem HasSuperattractingDegree.exists_isBoettcherCoord {f : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hf : HasSuperattractingDegree f z₀ d) :
    ∃ φ : ℂ → ℂ, IsBoettcherCoord f φ z₀ d := by
  obtain ⟨g, hg, hg0, hfg⟩ := hf.exists_eventuallyEq_pow_mul
  obtain ⟨c, _, hc⟩ := exists_pow_sub_one_eq_of_ne_zero hg0 hf.two_le
  obtain ⟨_, φ, _, _, _, _, _, _, _, _, hφ⟩ := hf.exists_boettcher_ball hg hg0 hfg hc
  exact ⟨φ, hφ⟩

/-- When the leading cofactor satisfies $g(z_0) = 1$, $f$ admits a normalized Böttcher coordinate
$\varphi$ of degree $d$ at $z_0$ with $\varphi'(z_0) = 1$. -/
theorem HasSuperattractingDegree.exists_isBoettcherCoord_deriv_eq_one {f g : ℂ → ℂ} {z₀ : ℂ}
    {d : ℕ} (hf : HasSuperattractingDegree f z₀ d) (hg : AnalyticAt ℂ g z₀) (hg1 : g z₀ = 1)
    (hfg : (fun z ↦ f z - z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ d * g z) :
    ∃ φ : ℂ → ℂ, IsBoettcherCoord f φ z₀ d ∧ deriv φ z₀ = 1 := by
  obtain ⟨_, φ, _, _, _, _, _, _, hderiv, _, hφ⟩ :=
    hf.exists_boettcher_ball_of_eq_one hg hg1 hfg
  exact ⟨φ, hφ, hderiv⟩

private lemma exists_openPartialHomeomorph_of_isBoettcherCoord {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hφ : IsBoettcherCoord f φ z₀ d) (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀)
    {s : Set ℂ} (hs : s ∈ 𝓝 z₀) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ,
      ⇑Θ = φ ∧ z₀ ∈ Θ.source ∧ Θ.source ⊆ s ∧ (0 : ℂ) ∈ Θ.target ∧
      AnalyticOnNhd ℂ φ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target ∧
      Θ.symm 0 = z₀ ∧ deriv Θ.symm 0 = (deriv φ z₀)⁻¹ ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        Θ.symm w ∈ Θ.source ∧ f (Θ.symm w) ∈ Θ.source ∧ f (Θ.symm w) = Θ.symm (w ^ d) := by
  obtain ⟨Θ, hΘ_coe, hz₀_src, hsrc_sub, hφ_src, hψ_tgt⟩ :=
    hφ.analyticAt.exists_openPartialHomeomorph
      (hφ.analyticAt.hasStrictDerivAt.hasStrictFDerivAt_equiv hφ.deriv_ne_zero).hasFDerivAt.fderiv
      hs
  have hΘ0 : Θ z₀ = 0 := by rw [hΘ_coe, hφ.map_eq_zero]
  have h0_tgt : (0 : ℂ) ∈ Θ.target := hΘ0 ▸ Θ.map_source hz₀_src
  have hψ0 : Θ.symm 0 = z₀ := by rw [← hΘ0, Θ.left_inv hz₀_src]
  have hψ_an0 : AnalyticAt ℂ Θ.symm 0 := hψ_tgt 0 h0_tgt
  have hright_ev : (φ ∘ Θ.symm) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with w hw
    simpa [Function.comp_apply, hΘ_coe] using Θ.right_inv hw
  have hψ_deriv : deriv Θ.symm 0 = (deriv φ z₀)⁻¹ := by
    have hφ_at : HasDerivAt φ (deriv φ z₀) (Θ.symm 0) := hψ0.symm ▸ hφ.differentiableAt.hasDerivAt
    have hcomp := hφ_at.comp (0 : ℂ) hψ_an0.differentiableAt.hasDerivAt
    exact eq_inv_of_mul_eq_one_right
      (hcomp.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hright_ev))
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  have hV : {z | z ∈ Θ.source ∧ f z ∈ Θ.source ∧ φ (f z) = φ z ^ d} ∈ 𝓝 z₀ := by
    filter_upwards [Θ.open_source.mem_nhds hz₀_src,
      hft.eventually (Θ.open_source.mem_nhds hz₀_src), hφ.comp_eventuallyEq] with z hz₁ hz₂ hz₃
    exact ⟨hz₁, hz₂, hz₃⟩
  have hψ_tends : Tendsto Θ.symm (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    simpa [hψ0] using hψ_an0.continuousAt.tendsto
  refine ⟨Θ, hΘ_coe, hz₀_src, hsrc_sub, h0_tgt, hφ_src, hψ_tgt, hψ0, hψ_deriv, ?_⟩
  filter_upwards [Θ.open_target.mem_nhds h0_tgt, hψ_tends.eventually hV] with w hw ⟨hw_s, hfw_s, hc⟩
  refine ⟨hw_s, hfw_s, ?_⟩
  have hleft : Θ.symm (φ (f (Θ.symm w))) = f (Θ.symm w) := by
    simpa [hΘ_coe] using Θ.left_inv hfw_s
  have hright : φ (Θ.symm w) = w := by simpa [hΘ_coe] using Θ.right_inv hw
  rw [← hleft, hc, hright]

/-- **Local univalent inverse of a Böttcher coordinate**: if $f$ has superattracting local degree
$d$ at $z_0$ and $\varphi$ is a Böttcher coordinate of degree $d$ for $f$ at $z_0$, then there
exist $r_0 \in (0, 1)$ and a map $\psi \colon \mathbb{C} \to \mathbb{C}$ analytic and injective on
$B(0, r_0)$ such that $\psi(0) = z_0$, $\psi'(0) = \varphi'(z_0)^{-1}$,
$\psi(B(0, r_0)) \subseteq \mathcal{A}(f, z_0)$, and $f(\psi(w)) = \psi(w^d)$ and
$f^{[n]}(\psi(w)) = \psi(w^{d^n})$ for all $w \in B(0, r_0)$ and $n \in \mathbb{N}$. -/
theorem IsBoettcherCoord.exists_inverse_ball {f φ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (hf : HasSuperattractingDegree f z₀ d) (hφ : IsBoettcherCoord f φ z₀ d) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), 0 < r₀ ∧ r₀ < 1 ∧ AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) ∧
      InjOn ψ (Metric.ball 0 r₀) ∧ ψ 0 = z₀ ∧ deriv ψ 0 = (deriv φ z₀)⁻¹ ∧
      ψ '' Metric.ball 0 r₀ ⊆ attractingBasin f z₀ ∧
      ∀ w ∈ Metric.ball 0 r₀,
        f (ψ w) = ψ (w ^ d) ∧ ∀ n : ℕ, f^[n] (ψ w) = ψ (w ^ (d ^ n)) := by
  have hlt_half : ‖deriv f z₀‖ < (1 / 2 : ℝ) := by rw [hf.deriv_eq_zero, norm_zero]; norm_num
  obtain ⟨r_bas, hr_bas, _, _, _, hbas_sub⟩ :=
    hf.isSuperattractingFixedPt.isAttractingFixedPt.exists_ball_mapsTo_and_norm_iterate_le
      hlt_half (by norm_num)
  obtain ⟨Θ, _, _, hsrc_sub, h0_tgt, _, hψ_tgt, hψ0, hψ_deriv, hconj_ev⟩ :=
    exists_openPartialHomeomorph_of_isBoettcherCoord hφ hf.continuousAt hf.isFixedPt
      (Metric.ball_mem_nhds z₀ hr_bas)
  have hnhds : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Θ.target ∧ f (Θ.symm w) = Θ.symm (w ^ d) := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt, hconj_ev] with w hw hcw
    exact ⟨hw, hcw.2.2⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let r₀ : ℝ := min δ (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hδ (by norm_num)
  have hr₀_lt_one : r₀ < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hball_δ : Metric.ball (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) δ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_tgt : Metric.ball (0 : ℂ) r₀ ⊆ Θ.target := fun w hw ↦ (hδ_sub (hball_δ hw)).1
  have hstep : ∀ w ∈ Metric.ball (0 : ℂ) r₀, f (Θ.symm w) = Θ.symm (w ^ d) :=
    fun w hw ↦ (hδ_sub (hball_δ hw)).2
  have hpow_mem : ∀ w ∈ Metric.ball (0 : ℂ) r₀, ∀ k : ℕ, 1 ≤ k →
      w ^ k ∈ Metric.ball (0 : ℂ) r₀ := fun w hw k hk ↦ by
    have hwr : ‖w‖ < r₀ := by simpa using hw
    have hpow_le : ‖w‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) (hwr.le.trans hr₀_lt_one.le)
    rw [Metric.mem_ball, dist_zero_right, norm_pow, show k = (k - 1) + 1 by omega, pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg w) hpow_le).trans_lt hwr
  have himg_bas : Θ.symm '' Metric.ball (0 : ℂ) r₀ ⊆ attractingBasin f z₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hbas_sub (hsrc_sub (Θ.map_target (hball_tgt hw)))
  refine ⟨r₀, Θ.symm, hr₀_pos, hr₀_lt_one, hψ_tgt.mono hball_tgt, Θ.symm.injOn.mono hball_tgt,
    hψ0, hψ_deriv, himg_bas, fun w hw ↦ ⟨hstep w hw, fun n ↦ ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      hstep _ (hpow_mem w hw (d ^ n) (Nat.one_le_pow n d hf.pos)), ← pow_mul, pow_succ]

end Existence

/-! ### Uniqueness of Böttcher coordinates up to roots of unity and concrete witnesses -/
section UniquenessAndWitnesses

private lemma analyticOrderAt_fun_pow_zero (d : ℕ) :
    analyticOrderAt (fun z : ℂ ↦ z ^ d) 0 = d :=
  (analyticAt_id.fun_pow d).analyticOrderAt_eq_natCast.mpr
    ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, .of_forall fun z ↦ by simp⟩

private lemma eventuallyEq_zero_of_boettcher_aux {u : ℂ → ℂ} {d : ℕ} (hd : 2 ≤ d)
    (hu_an : AnalyticAt ℂ u 0) (hu0 : u 0 = 0)
    (hu_conj : (fun w ↦ u (w ^ d)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ (1 + u w) ^ d - 1) :
    ∀ᶠ w in 𝓝 (0 : ℂ), u w = 0 := by
  by_contra hnot
  have hd_ne : d ≠ 0 := by omega
  have hne_top : analyticOrderAt u 0 ≠ ⊤ := mt analyticOrderAt_eq_top.mp hnot
  have hne_zero : analyticOrderAt u 0 ≠ 0 := hu_an.analyticOrderAt_ne_zero.mpr hu0
  let k : ℕ := analyticOrderNatAt u 0
  have hk_cast : (k : ℕ∞) = analyticOrderAt u 0 := Nat.cast_analyticOrderNatAt hne_top
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    exact hne_zero (by rw [← hk_cast, show k = 0 by omega, Nat.cast_zero])
  let pd : ℂ → ℂ := fun w ↦ w ^ d
  have hlhs_ord : analyticOrderAt (fun w : ℂ ↦ u (w ^ d)) 0 = (k * d : ℕ) := by
    have hpd0 : pd 0 = 0 := zero_pow hd_ne
    have hu_pd0 : AnalyticAt ℂ u (pd 0) := hpd0.symm ▸ hu_an
    change analyticOrderAt (u ∘ pd) 0 = (k * d : ℕ)
    rw [hu_pd0.analyticOrderAt_comp (analyticAt_id.fun_pow d), hpd0]
    simp only [pd, sub_zero, analyticOrderAt_fun_pow_zero, ← hk_cast, Nat.cast_mul]
  let P : ℂ → ℂ := fun z ↦ (1 + z) ^ d - 1
  have hP_an : AnalyticAt ℂ P 0 :=
    ((analyticAt_const.fun_add analyticAt_id).fun_pow d).fun_sub analyticAt_const
  have hP_deriv : deriv P 0 ≠ 0 := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hasDerivAt_id (0 : ℂ))
    have hdp : HasDerivAt P (d : ℂ) 0 := by simpa [P] using (hd1.pow d).sub_const (1 : ℂ)
    rw [hdp.deriv]
    exact Nat.cast_ne_zero.mpr hd_ne
  have hP_ord : analyticOrderAt P 0 = 1 :=
    hP_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [P]) hP_deriv
  have hrhs_ord : analyticOrderAt (fun w : ℂ ↦ (1 + u w) ^ d - 1) 0 = (k : ℕ) := by
    have hP_u0 : AnalyticAt ℂ P (u 0) := hu0.symm ▸ hP_an
    change analyticOrderAt (P ∘ u) 0 = (k : ℕ)
    rw [hP_u0.analyticOrderAt_comp hu_an, hu0, hP_ord, one_mul]
    simpa using hk_cast.symm
  have heq_ord : k * d = k :=
    Nat.cast_inj.mp (hlhs_ord.symm.trans ((analyticOrderAt_congr hu_conj).trans hrhs_ord))
  nlinarith

/-- **Uniqueness of Böttcher coordinates up to $(d - 1)$-th roots of unity**: if $f$ is analytic at
a fixed point $z_0$ and $\varphi_1, \varphi_2$ are Böttcher coordinates of degree $d \ge 2$ for $f$
at $z_0$, then $\zeta := \varphi_2'(z_0) / \varphi_1'(z_0)$ satisfies $\zeta^{d - 1} = 1$ and
$\varphi_2(z) = \zeta \varphi_1(z)$ on a neighborhood of $z_0$. -/
theorem IsBoettcherCoord.deriv_div_pow_eq_one_and_eventuallyEq {f φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h₁ : IsBoettcherCoord f φ₁ z₀ d) (h₂ : IsBoettcherCoord f φ₂ z₀ d)
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) :
    (deriv φ₂ z₀ / deriv φ₁ z₀) ^ (d - 1) = 1 ∧
      φ₂ =ᶠ[𝓝 z₀] fun z ↦ (deriv φ₂ z₀ / deriv φ₁ z₀) * φ₁ z := by
  have hd_two : 2 ≤ d := h₁.two_le
  obtain ⟨Θ, hΘ_coe, hz₀_src, _, h0_tgt, _, hψ_tgt, hψ0, hψ_deriv, hψ_conj⟩ :=
    exists_openPartialHomeomorph_of_isBoettcherCoord h₁ hf.continuousAt hfix univ_mem
  let ζ : ℂ := deriv φ₂ z₀ / deriv φ₁ z₀
  have hζ_ne : ζ ≠ 0 := div_ne_zero h₂.deriv_ne_zero h₁.deriv_ne_zero
  let H : ℂ → ℂ := φ₂ ∘ Θ.symm
  have hψ_an0 : AnalyticAt ℂ Θ.symm 0 := hψ_tgt 0 h0_tgt
  have hH_an : AnalyticAt ℂ H 0 := h₂.analyticAt.comp_of_eq hψ_an0 hψ0
  have hH0 : H 0 = 0 := by simp [H, hψ0, h₂.map_eq_zero]
  have hH_deriv : deriv H 0 = ζ := by
    have hφ₂_at : HasDerivAt φ₂ (deriv φ₂ z₀) (Θ.symm 0) :=
      hψ0.symm ▸ h₂.differentiableAt.hasDerivAt
    have hψ_at : HasDerivAt Θ.symm (deriv φ₁ z₀)⁻¹ 0 :=
      hψ_deriv ▸ hψ_an0.differentiableAt.hasDerivAt
    simpa [ζ, div_eq_mul_inv] using (hφ₂_at.comp (0 : ℂ) hψ_at).deriv
  have hψ_tends : Tendsto Θ.symm (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    simpa [hψ0] using hψ_an0.continuousAt.tendsto
  have hH_conj : ∀ᶠ w in 𝓝 (0 : ℂ), H (w ^ d) = H w ^ d := by
    filter_upwards [hψ_conj, hψ_tends.eventually h₂.comp_eventuallyEq] with w hw₁ hw₂
    simp only [H, Function.comp_apply] at hw₂ ⊢
    rw [← hw₁.2.2, hw₂]
  let q : ℂ → ℂ := dslope H 0
  have hq_an : AnalyticAt ℂ q 0 := hH_an.dslope 0
  have hq0 : q 0 = ζ := by rw [show q 0 = deriv H 0 from dslope_same H 0, hH_deriv]
  have hH_mul : ∀ w : ℂ, w * q w = H w := fun w ↦ by simpa [q, hH0] using sub_smul_dslope H 0 w
  have hq_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), q (w ^ d) = q w ^ d := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hH_conj] with w hw hne
    exact mul_left_cancel₀ (pow_ne_zero d hne) (by rw [hH_mul (w ^ d), hw, ← hH_mul w, mul_pow])
  have hq_lhs_an : AnalyticAt ℂ (fun w ↦ q (w ^ d)) 0 :=
    hq_an.comp_of_eq (analyticAt_id.fun_pow d) (zero_pow h₁.ne_zero)
  have hq_ev : ∀ᶠ w in 𝓝 (0 : ℂ), q (w ^ d) = q w ^ d :=
    (hq_lhs_an.frequently_eq_iff_eventually_eq (hq_an.fun_pow d)).mp hq_punct.frequently
  have hζ_pow_d : ζ = ζ ^ d := by simpa [zero_pow h₁.ne_zero, hq0] using hq_ev.self_of_nhds
  have hζ_root : ζ ^ (d - 1) = 1 := by
    have hpow := hζ_pow_d
    rw [show d = (d - 1) + 1 by omega, pow_succ] at hpow
    exact mul_right_cancel₀ hζ_ne (by linear_combination -hpow)
  let u : ℂ → ℂ := fun w ↦ ζ⁻¹ * q w - 1
  have hu_an : AnalyticAt ℂ u 0 := (analyticAt_const.fun_mul hq_an).fun_sub analyticAt_const
  have hu0 : u 0 = 0 := by simp [u, hq0, inv_mul_cancel₀ hζ_ne]
  have hq_u : ∀ w : ℂ, q w = ζ * (1 + u w) := fun w ↦ by
    simp only [u]
    rw [show 1 + (ζ⁻¹ * q w - 1) = ζ⁻¹ * q w by ring, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
  have hu_conj : (fun w ↦ u (w ^ d)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ (1 + u w) ^ d - 1 := by
    filter_upwards [hq_ev] with w hw
    rw [hq_u (w ^ d), hq_u w, mul_pow, ← hζ_pow_d] at hw
    linear_combination mul_left_cancel₀ hζ_ne hw
  have hH_lin : ∀ᶠ w in 𝓝 (0 : ℂ), H w = ζ * w := by
    filter_upwards [eventuallyEq_zero_of_boettcher_aux hd_two hu_an hu0 hu_conj] with w hw
    rw [← hH_mul w, hq_u w, hw, add_zero, mul_one, mul_comm]
  have hφ₁_tends : Tendsto φ₁ (𝓝 z₀) (𝓝 (0 : ℂ)) := by
    simpa [h₁.map_eq_zero] using h₁.continuousAt.tendsto
  refine ⟨hζ_root, ?_⟩
  filter_upwards [Θ.open_source.mem_nhds hz₀_src, hφ₁_tends.eventually hH_lin] with z hz₁ hz₂
  have hleft : Θ.symm (φ₁ z) = z := by simpa [hΘ_coe] using Θ.left_inv hz₁
  simpa [H, Function.comp_apply, hleft] using hz₂

/-- Two Böttcher coordinates $\varphi_1, \varphi_2$ of degree $d$ for $f$ at a fixed point $z_0$
where $f$ is analytic define the same germ at $z_0$ if and only if
$\varphi_1'(z_0) = \varphi_2'(z_0)$. -/
theorem IsBoettcherCoord.eventuallyEq_iff_deriv_eq {f φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ} {d : ℕ}
    (h₁ : IsBoettcherCoord f φ₁ z₀ d) (h₂ : IsBoettcherCoord f φ₂ z₀ d)
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) :
    φ₁ =ᶠ[𝓝 z₀] φ₂ ↔ deriv φ₁ z₀ = deriv φ₂ z₀ := by
  refine ⟨fun heq ↦ heq.deriv_eq, fun hderiv ↦ ?_⟩
  have hrel := (h₁.deriv_div_pow_eq_one_and_eventuallyEq h₂ hf hfix).2
  have hdiv : deriv φ₂ z₀ / deriv φ₁ z₀ = 1 := by rw [← hderiv, div_self h₁.deriv_ne_zero]
  filter_upwards [hrel] with z hz
  rw [hz, hdiv, one_mul]

/-- Multiplying a Böttcher coordinate of degree $d$ by any $(d - 1)$-th root of unity $\zeta$ yields
another Böttcher coordinate of degree $d$. -/
theorem IsBoettcherCoord.const_mul_of_pow_sub_one_eq_one {f φ : ℂ → ℂ} {z₀ ζ : ℂ} {d : ℕ}
    (hφ : IsBoettcherCoord f φ z₀ d) (hζ : ζ ^ (d - 1) = 1) :
    IsBoettcherCoord f (fun z ↦ ζ * φ z) z₀ d := by
  have hd_two : 2 ≤ d := hφ.two_le
  have hζ_ne : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  have hζ_pow : ζ ^ d = ζ := by rw [show d = (d - 1) + 1 by omega, pow_succ, hζ, one_mul]
  have hderiv : deriv (fun z ↦ ζ * φ z) z₀ = ζ * deriv φ z₀ :=
    (hφ.differentiableAt.hasDerivAt.const_mul ζ).deriv
  refine ⟨hφ.two_le, analyticAt_const.fun_mul hφ.analyticAt, by simp [hφ.map_eq_zero],
    hderiv ▸ mul_ne_zero hζ_ne hφ.deriv_ne_zero, ?_⟩
  filter_upwards [hφ.comp_eventuallyEq] with z hz
  simp only [Function.comp_apply] at hz ⊢
  rw [hz, mul_pow, hζ_pow]

/-- For every integer $d \ge 2$, the pure power map $z \mapsto z^d$ has superattracting local
degree $d$ at $0 \in \mathbb{C}$. -/
theorem hasSuperattractingDegree_pow_zero {d : ℕ} (hd : 2 ≤ d) :
    HasSuperattractingDegree (fun z : ℂ ↦ z ^ d) 0 d :=
  ⟨analyticAt_id.fun_pow d, zero_pow (by omega), hd, by simpa using analyticOrderAt_fun_pow_zero d⟩

/-- For every integer $d \ge 2$, the identity map is a Böttcher coordinate of degree $d$ for
$z \mapsto z^d$ at $0 \in \mathbb{C}$. -/
theorem isBoettcherCoord_id_pow_zero {d : ℕ} (hd : 2 ≤ d) :
    IsBoettcherCoord (fun z : ℂ ↦ z ^ d) id 0 d :=
  ⟨hd, analyticAt_id, rfl, by simp, EventuallyEq.rfl⟩

/-- The polynomial germ $z \mapsto z^2 + z^3$ has superattracting local degree $2$ at
$0 \in \mathbb{C}$. -/
theorem hasSuperattractingDegree_sq_add_cube_zero :
    HasSuperattractingDegree (fun z : ℂ ↦ z ^ 2 + z ^ 3) 0 2 :=
  hasSuperattractingDegree_iff_exists_eventuallyEq_pow_mul.mpr
    ⟨le_rfl, fun z ↦ 1 + z, analyticAt_const.fun_add analyticAt_id, by simp,
      .of_forall fun z ↦ by ring⟩

/-- No Böttcher coordinate $\varphi$ of degree $2$ for $z \mapsto z^2 + z^3$ at $0$ can agree with
the identity map on a neighborhood of $0$. -/
theorem not_eventuallyEq_id_of_isBoettcherCoord_sq_add_cube {φ : ℂ → ℂ}
    (hφ : IsBoettcherCoord (fun z : ℂ ↦ z ^ 2 + z ^ 3) φ 0 2) :
    ¬ (φ =ᶠ[𝓝 (0 : ℂ)] id) := by
  intro hid
  let q : ℂ → ℂ := fun z ↦ z ^ 2 + z ^ 3
  have hqt : Tendsto q (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [q] using
      (show ContinuousAt q 0 from (continuousAt_id.pow 2).add (continuousAt_id.pow 3)).tendsto
  have hcube_zero : ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 3 = 0 := by
    filter_upwards [hφ.comp_eventuallyEq, hid, hqt.eventually hid] with z hz₁ hz₂ hz₃
    simp only [Function.comp_apply, id_eq] at hz₁ hz₂ hz₃
    change φ (q z) = φ z ^ 2 at hz₁
    rw [hz₃, hz₂] at hz₁
    change z ^ 2 + z ^ 3 = z ^ 2 at hz₁
    linear_combination hz₁
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcube_zero
  have hw_mem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (by positivity)) (hball hw_mem)

/-- Non-triviality witness: $z \mapsto z^2 + z^3$ admits a normalized Böttcher coordinate $\varphi$
of degree $2$ at $0$ satisfying $\varphi'(0) = 1$ and $\varphi \ne^{\mathrm{ev}}_0 \mathrm{id}$. -/
theorem exists_isBoettcherCoord_sq_add_cube_deriv_eq_one_and_not_eventuallyEq_id :
    ∃ φ : ℂ → ℂ,
      IsBoettcherCoord (fun z : ℂ ↦ z ^ 2 + z ^ 3) φ 0 2 ∧
        deriv φ 0 = 1 ∧ ¬ (φ =ᶠ[𝓝 (0 : ℂ)] id) := by
  obtain ⟨φ, hφ, hderiv⟩ :=
    hasSuperattractingDegree_sq_add_cube_zero.exists_isBoettcherCoord_deriv_eq_one
      (g := fun z ↦ 1 + z) (analyticAt_const.fun_add analyticAt_id) (by simp)
      (.of_forall fun z ↦ by ring)
  exact ⟨φ, hφ, hderiv, not_eventuallyEq_id_of_isBoettcherCoord_sq_add_cube hφ⟩

/-- Negative witness: the identity map is not a Böttcher coordinate of degree $2$ for
$z \mapsto z^2 + z^3$ at $0 \in \mathbb{C}$. -/
theorem not_isBoettcherCoord_id_sq_add_cube :
    ¬ IsBoettcherCoord (fun z : ℂ ↦ z ^ 2 + z ^ 3) id 0 2 := fun h ↦
  not_eventuallyEq_id_of_isBoettcherCoord_sq_add_cube h EventuallyEq.rfl

/-- Geometrically attracting negative witness: $z \mapsto z / 2$ does not have superattracting local
degree $d$ at $0 \in \mathbb{C}$ for any $d \in \mathbb{N}$. -/
theorem not_hasSuperattractingDegree_div_two_zero (d : ℕ) :
    ¬ HasSuperattractingDegree (fun z : ℂ ↦ z / 2) 0 d := by
  intro h
  have hd : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
  have hzero : (1 / 2 : ℂ) = 0 := hd.deriv.symm.trans h.deriv_eq_zero
  norm_num at hzero

/-- Geometrically attracting negative witness for Böttcher coordinates: $z \mapsto z / 2$ admits no
Böttcher coordinate of any degree $d \in \mathbb{N}$ at $0 \in \mathbb{C}$. -/
theorem not_exists_isBoettcherCoord_div_two_zero (d : ℕ) :
    ¬ ∃ φ : ℂ → ℂ, IsBoettcherCoord (fun z : ℂ ↦ z / 2) φ 0 d := by
  rintro ⟨φ, hφ⟩
  have hf_an : AnalyticAt ℂ (fun z : ℂ ↦ z / 2) 0 :=
    analyticAt_id.fun_div analyticAt_const two_ne_zero
  exact not_hasSuperattractingDegree_div_two_zero d
    (hφ.hasSuperattractingDegree hf_an (by simp [IsFixedPt]))

end UniquenessAndWitnesses
end Dynamics
end
