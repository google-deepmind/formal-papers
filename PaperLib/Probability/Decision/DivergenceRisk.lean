/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.InformationTheory.FDivergence.Basic
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import PaperLib.Data.EReal.Lattice
import PaperLib.Data.EReal.Scaling
import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# $f$-Divergence Induced Coherent Risk Measures

This module develops the primal variational theory of $f$-divergence induced coherent risk
measures $\rho_{\phi,\delta}$ on general probability spaces $(\Omega, P)$ for extended-real convex
generators $\phi : \mathbb{R} \to \overline{\mathbb{R}}$ supported on $[0, \infty)$ with
$\phi(1) = 0$.

## Main declarations

* `ProbabilityTheory.divConjugate`, `ProbabilityTheory.divConjugateExcess`: Fenchel conjugate
  $\psi(y) = \sup_{z \in \mathbb{R}} (z y - \phi(z))$ on $\mathbb{R}$ and nonnegative excess
  $\psi(y) - y$ in $\mathbb{R}_{\ge 0}^\infty$.
* `ProbabilityTheory.fDivExtension`: proper extended-real extension of a convex generator
  $f : (0, \infty) \to \mathbb{R}$ via its right-hand boundary limit at $0$ and $+\infty$ on
  $(-\infty, 0)$.
* `ProbabilityTheory.fDivRiskObj`, `ProbabilityTheory.fDivRisk`: primal objective
  $t (\delta + \mu + \mathbb{E}_P[\psi(X / t - \mu)])$ and $f$-divergence induced risk measure
  $\rho_{\phi,\delta}(X) = \inf_{t > 0,\, \mu \in \mathbb{R}} \mathrm{obj}(t, \mu)$ in `EReal`.
* `ProbabilityTheory.bcfFDivRisk`, `ProbabilityTheory.isCoherentRiskMeasure_bcfFDivRisk`:
  real-valued restriction on bounded continuous losses `Ω →ᵇ ℝ` and proof of all four coherence
  axioms (monotonicity, cash-translation equivariance, positive homogeneity, subadditivity).
* `ProbabilityTheory.fDivRisk_add_linear_eq`, `ProbabilityTheory.fDivRisk_mono_delta`,
  `ProbabilityTheory.fDivRisk_le_div_mul_of_nonneg`: invariance under linear shifts
  $\phi(x) + C(x - 1)$, monotonicity in $\delta$, and $\delta$-scaling bound.
* `ProbabilityTheory.integral_mul_le_fDivRisk`,
  `ProbabilityTheory.integral_le_fDivRisk_of_fDiv_le`,
  `ProbabilityTheory.fDivRisk_eq_dual_of_fenchelEq`,
  `ProbabilityTheory.fDivRisk_eq_dual_of_mem_subdifferential`: weak duality against
  Radon--Nikodym densities and `InformationTheory.fDiv` balls, and primal--dual optimality.
* `ProbabilityTheory.rvExpectedShortfall_le_fDivRisk`: Expected Shortfall ($\mathrm{CVaR}_\alpha$)
  domination when $\phi(0)\alpha + \phi((1-\alpha)^{-1})(1-\alpha) \le \delta$.

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Divergence conjugates, nonnegative excess, and generator extensions -/

section Conjugate

/-- Fenchel conjugate $\psi(y) = \sup_{z \in \mathbb{R}} (z y - \phi(z))$ of an extended-real
divergence generator $\phi : \mathbb{R} \to \overline{\mathbb{R}}$. -/
noncomputable def divConjugate (φ : ℝ → EReal) (y : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ y

/-- Definitional equality for `ProbabilityTheory.divConjugate`. -/
lemma divConjugate_def (φ : ℝ → EReal) :
    divConjugate φ = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ := by rfl

/-- Variational supremum evaluation of `ProbabilityTheory.divConjugate`. -/
theorem divConjugate_apply (φ : ℝ → EReal) (y : ℝ) :
    divConjugate φ y = ⨆ z : ℝ, ((z * y : ℝ) : EReal) - φ z := by
  exact TauCeti.fenchelConjugate_apply (LinearMap.mul ℝ ℝ) φ y

/-- Upper-bound equivalence for `ProbabilityTheory.divConjugate`. -/
theorem divConjugate_le_iff {φ : ℝ → EReal} {y : ℝ} {a : EReal} :
    divConjugate φ y ≤ a ↔ ∀ z : ℝ, ((z * y : ℝ) : EReal) - φ z ≤ a := by
  exact TauCeti.fenchelConjugate_le_iff (LinearMap.mul ℝ ℝ)

/-- Lower bound on `ProbabilityTheory.divConjugate` from any test point `z : ℝ`. -/
theorem sub_le_divConjugate (φ : ℝ → EReal) (z y : ℝ) :
    ((z * y : ℝ) : EReal) - φ z ≤ divConjugate φ y := by
  exact TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) φ z y

/-- If `φ` takes a value strictly below `⊤` at some `z₀`, `divConjugate φ y` is never `⊥`. -/
theorem divConjugate_ne_bot {φ : ℝ → EReal} {z₀ : ℝ} (hz₀ : φ z₀ ≠ ⊤) (y : ℝ) :
    divConjugate φ y ≠ ⊥ := by
  exact TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) hz₀ y

private lemma coe_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hx,
    Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr hc)⟩

/-- **Fenchel--Young inequality** for `ProbabilityTheory.divConjugate`. -/
theorem mul_le_add_divConjugate {φ : ℝ → EReal} {z y : ℝ} (hz : φ z ≠ ⊥)
    (hy : divConjugate φ y ≠ ⊥) : ((z * y : ℝ) : EReal) ≤ φ z + divConjugate φ y := by
  exact TauCeti.le_add_fenchelConjugate (LinearMap.mul ℝ ℝ) hz hy

/-- When `φ 1 = 0`, `divConjugate φ` dominates the identity: `(y : EReal) ≤ divConjugate φ y`. -/
theorem id_le_divConjugate {φ : ℝ → EReal} (h1 : φ 1 = 0) (y : ℝ) :
    (y : EReal) ≤ divConjugate φ y := by simpa [h1] using sub_le_divConjugate φ 1 y

/-- When `φ` is `⊤` on negative reals, `divConjugate φ` is monotone nondecreasing on `ℝ`. -/
theorem monotone_divConjugate {φ : ℝ → EReal} (hneg : ∀ z < 0, φ z = ⊤) :
    Monotone (divConjugate φ) := fun _ y₂ hy ↦ divConjugate_le_iff.mpr fun z ↦
  (lt_or_ge z 0).elim (fun hz ↦ by simp [hneg z hz]) fun hz ↦
    (EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hy hz)) le_rfl).trans
      (sub_le_divConjugate φ z y₂)

/-- `divConjugate φ` has a convex real epigraph in `ℝ × ℝ`. -/
theorem convex_epigraph_divConjugate (φ : ℝ → EReal) :
    Convex ℝ {p : ℝ × ℝ | divConjugate φ p.1 ≤ (p.2 : EReal)} := by
  exact TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) φ

/-- `divConjugate φ` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_divConjugate (φ : ℝ → EReal) :
    LowerSemicontinuous (divConjugate φ) := by
  exact TauCeti.lowerSemicontinuous_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun _ ↦ continuous_const.mul continuous_id) φ

/-- Adding a linear term `C * (z - 1)` to `φ` shifts `divConjugate` via `ψ(y - C) + C`. -/
theorem divConjugate_add_linear (φ : ℝ → EReal) (C y : ℝ) :
    divConjugate (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) y =
      divConjugate φ (y - C) + (C : EReal) := by
  have h1 : divConjugate (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) y ≤
      divConjugate φ (y - C) + (C : EReal) := by
    rw [divConjugate_le_iff]
    intro z
    have hsub := sub_le_divConjugate φ z (y - C)
    induction hfz : φ z with
    | bot =>
      rw [divConjugate_def, TauCeti.fenchelConjugate_eq_top_of_eq_bot (LinearMap.mul ℝ ℝ) hfz
        (y - C), EReal.top_add_coe]
      exact le_top
    | top =>
      rw [EReal.top_add_coe, EReal.sub_top]
      exact bot_le
    | coe r =>
      have hsub' : ((z * (y - C) - r : ℝ) : EReal) ≤ divConjugate φ (y - C) := by
        simpa only [hfz, EReal.coe_sub] using hsub
      have heq : z * y - (r + C * (z - 1)) = (z * (y - C) - r) + C := by ring
      rw [← EReal.coe_add, ← EReal.coe_sub, heq, EReal.coe_add]
      exact add_le_add_left hsub' (C : EReal)
  have h2 : divConjugate φ (y - C) + (C : EReal) ≤
      divConjugate (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) y := by
    rw [← EReal.add_le_add_iff_coe_right (-C), add_assoc, ← EReal.coe_add,
      add_neg_cancel, EReal.coe_zero, add_zero, divConjugate_le_iff]
    intro z
    have hsub := sub_le_divConjugate (fun w ↦ φ w + ((C * (w - 1) : ℝ) : EReal)) z y
    induction hfz : φ z with
    | bot =>
      have hbot : (fun w ↦ φ w + ((C * (w - 1) : ℝ) : EReal)) z = ⊥ := by
        simp [hfz]
      have htop : divConjugate (fun w ↦ φ w + ((C * (w - 1) : ℝ) : EReal)) y = ⊤ := by
        rw [divConjugate_def]
        exact TauCeti.fenchelConjugate_eq_top_of_eq_bot (LinearMap.mul ℝ ℝ) hbot y
      rw [htop, EReal.top_add_coe]
      exact le_top
    | top =>
      simp only [EReal.sub_top, bot_le]
    | coe r =>
      have hsub' : ((z * y - (r + C * (z - 1)) : ℝ) : EReal) ≤
          divConjugate (fun w ↦ φ w + ((C * (w - 1) : ℝ) : EReal)) y := by
        simpa only [hfz, EReal.coe_add, EReal.coe_sub] using hsub
      have heq : z * (y - C) - r = (z * y - (r + C * (z - 1))) + (-C) := by ring
      rw [← EReal.coe_sub, heq, EReal.coe_add]
      exact add_le_add_left hsub' ((-C : ℝ) : EReal)
  exact le_antisymm h1 h2

/-- Convexity inequality for `divConjugate φ`. -/
theorem divConjugate_convex_le {φ : ℝ → EReal} {y₁ y₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hbot₁ : divConjugate φ y₁ ≠ ⊥) (hbot₂ : divConjugate φ y₂ ≠ ⊥) :
    divConjugate φ (a * y₁ + b * y₂) ≤
      (a : EReal) * divConjugate φ y₁ + (b : EReal) * divConjugate φ y₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  induction h1 : divConjugate φ y₁ with
  | bot => exact absurd h1 hbot₁
  | top =>
    rw [EReal.coe_mul_top_of_pos ha_pos, EReal.top_add_of_ne_bot]
    · exact le_top
    · exact coe_mul_ne_bot hb_pos.le hbot₂
  | coe r₁ =>
    induction h2 : divConjugate φ y₂ with
    | bot => exact absurd h2 hbot₂
    | top =>
      rw [EReal.coe_mul_top_of_pos hb_pos, EReal.add_top_of_ne_bot]
      · exact le_top
      · exact coe_mul_ne_bot ha_pos.le (EReal.coe_ne_bot r₁)
    | coe r₂ =>
      have hconv := (convex_epigraph_divConjugate φ)
        (show (y₁, r₁) ∈ {p : ℝ × ℝ | divConjugate φ p.1 ≤ (p.2 : EReal)} from h1.le)
        (show (y₂, r₂) ∈ {p : ℝ × ℝ | divConjugate φ p.1 ≤ (p.2 : EReal)} from h2.le)
        ha hb hab
      simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        EReal.coe_add, EReal.coe_mul] using hconv

/-- Nonnegative excess `(divConjugate φ y - (y : EReal)).toENNReal` of the divergence conjugate
above the identity line `y`. -/
noncomputable def divConjugateExcess (φ : ℝ → EReal) (y : ℝ) : ℝ≥0∞ :=
  (divConjugate φ y - (y : EReal)).toENNReal

/-- Definitional equality for `ProbabilityTheory.divConjugateExcess`. -/
lemma divConjugateExcess_def (φ : ℝ → EReal) (y : ℝ) :
    divConjugateExcess φ y = (divConjugate φ y - (y : EReal)).toENNReal := by rfl

/-- When `divConjugate φ y = (r : EReal)`, `divConjugateExcess φ y = ENNReal.ofReal (r - y)`. -/
theorem divConjugateExcess_eq_ofReal {φ : ℝ → EReal} {y r : ℝ}
    (h : divConjugate φ y = (r : EReal)) :
    divConjugateExcess φ y = ENNReal.ofReal (r - y) := by
  rw [divConjugateExcess_def, h, ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- When `divConjugate φ y = ⊤`, `divConjugateExcess φ y = ⊤`. -/
@[simp, grind =]
theorem divConjugateExcess_eq_top {φ : ℝ → EReal} {y : ℝ} (h : divConjugate φ y = ⊤) :
    divConjugateExcess φ y = ⊤ := by
  rw [divConjugateExcess_def, h, EReal.top_sub_coe, EReal.toENNReal_top]

/-- Reconstruction of `divConjugate φ y` from `divConjugateExcess φ y` whenever
`(y : EReal) ≤ divConjugate φ y`. -/
theorem coe_divConjugateExcess_add_eq {φ : ℝ → EReal} {y : ℝ}
    (hy : (y : EReal) ≤ divConjugate φ y) :
    ((divConjugateExcess φ y : ℝ≥0∞) : EReal) + (y : EReal) = divConjugate φ y := by
  have hnn : 0 ≤ divConjugate φ y - (y : EReal) :=
    (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top y)) (Or.inr (EReal.coe_ne_bot y))).mpr hy
  rw [divConjugateExcess_def, EReal.coe_toENNReal hnn, EReal.sub_add_cancel]

/-- Measurability of `divConjugateExcess φ` (inherited from lower semicontinuity of
`divConjugate φ`). -/
@[fun_prop]
theorem measurable_divConjugateExcess (φ : ℝ → EReal) :
    Measurable (divConjugateExcess φ) := by
  rw [show divConjugateExcess φ = fun y ↦ (divConjugate φ y - (y : EReal)).toENNReal from
    funext fun _ ↦ divConjugateExcess_def _ _]
  exact ((lowerSemicontinuous_divConjugate φ).measurable.sub
    measurable_coe_real_ereal).ereal_toENNReal

/-- Fenchel subgradient at `1` forces `divConjugateExcess φ a = 0`. -/
theorem divConjugateExcess_eq_zero_of_subgrad {φ : ℝ → EReal} (h1 : φ 1 = 0) {a : ℝ}
    (ha : ∀ z : ℝ, ((a * (z - 1) : ℝ) : EReal) ≤ φ z) :
    divConjugateExcess φ a = 0 := by
  have hle : divConjugate φ a ≤ (a : EReal) := by
    rw [divConjugate_le_iff]
    intro z
    induction hfz : φ z with
    | bot =>
      exfalso
      have h := ha z
      rw [hfz] at h
      exact EReal.coe_ne_bot _ (le_antisymm h bot_le)
    | top => simp
    | coe r =>
      have hr : a * (z - 1) ≤ r := EReal.coe_le_coe_iff.mp (hfz ▸ ha z)
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have heq : divConjugate φ a = (a : EReal) := le_antisymm hle (id_le_divConjugate h1 a)
  rw [divConjugateExcess_eq_ofReal heq, sub_self, ENNReal.ofReal_zero]

/-- Convexity of `divConjugateExcess φ` in `ℝ≥0∞` when `φ 1 = 0`. -/
theorem divConjugateExcess_convex_le {φ : ℝ → EReal} (h1 : φ 1 = 0) {y₁ y₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    divConjugateExcess φ (a * y₁ + b * y₂) ≤
      ENNReal.ofReal a * divConjugateExcess φ y₁ + ENNReal.ofReal b * divConjugateExcess φ y₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hbot₁ : divConjugate φ y₁ ≠ ⊥ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y₁
  have hbot₂ : divConjugate φ y₂ ≠ ⊥ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y₂
  induction h1val : divConjugate φ y₁ with
  | bot => exact absurd h1val hbot₁
  | top =>
    rw [divConjugateExcess_eq_top h1val, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne',
      top_add]
    exact le_top
  | coe r₁ =>
    induction h2val : divConjugate φ y₂ with
    | bot => exact absurd h2val hbot₂
    | top =>
      rw [divConjugateExcess_eq_top h2val, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne',
        add_top]
      exact le_top
    | coe r₂ =>
      have hconv := divConjugate_convex_le ha_pos.le hb_pos.le hab hbot₁ hbot₂
      rw [h1val, h2val, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconv
      have h_sub : divConjugate φ (a * y₁ + b * y₂) - ((a * y₁ + b * y₂ : ℝ) : EReal) ≤
          ((a * (r₁ - y₁) + b * (r₂ - y₂) : ℝ) : EReal) := by
        have h' := EReal.sub_le_sub hconv (le_refl ((a * y₁ + b * y₂ : ℝ) : EReal))
        rw [← EReal.coe_sub, show a * r₁ + b * r₂ - (a * y₁ + b * y₂) =
          a * (r₁ - y₁) + b * (r₂ - y₂) by ring] at h'
        exact h'
      have hy₁_nn : 0 ≤ r₁ - y₁ :=
        sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (h1val ▸ id_le_divConjugate h1 y₁))
      have hy₂_nn : 0 ≤ r₂ - y₂ :=
        sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (h2val ▸ id_le_divConjugate h1 y₂))
      have h_enn := (EReal.toENNReal_le_toENNReal h_sub).trans_eq (by
        rw [EReal.real_coe_toENNReal, ENNReal.ofReal_add (mul_nonneg ha_pos.le hy₁_nn)
          (mul_nonneg hb_pos.le hy₂_nn), ENNReal.ofReal_mul ha_pos.le,
          ENNReal.ofReal_mul hb_pos.le, ← divConjugateExcess_eq_ofReal h1val,
          ← divConjugateExcess_eq_ofReal h2val])
      simpa only [divConjugateExcess_def] using h_enn

/-- By Fenchel--Moreau biconjugation, if `φ` is convex, lower semicontinuous, never `⊥`, and
`φ 1 = 0`, then `⨅ y : ℝ, divConjugateExcess φ y = 0`. -/
theorem iInf_divConjugateExcess_eq_zero {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) :
    ⨅ y : ℝ, divConjugateExcess φ y = 0 := by
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      have hmul : ℓ x = x * ℓ 1 := by
        simpa only [smul_eq_mul, mul_one] using ℓ.map_smul x (1 : ℝ)
      exact hmul.symm⟩
  have hbiconj := congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot) 1
  rw [TauCeti.fenchelConjugate_apply, h1] at hbiconj
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt_sup : ((-(ε : ℝ) : ℝ) : EReal) <
      ⨆ y : ℝ, (((LinearMap.mul ℝ ℝ).flip y (1 : ℝ) : ℝ) : EReal) - divConjugate φ y := by
    simp only [divConjugate_def]
    rw [hbiconj]
    exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (NNReal.coe_pos.mpr hε))
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp hlt_sup
  simp only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul] at hy
  have hbot_y : divConjugate φ y ≠ ⊥ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  have htop_y : divConjugate φ y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.sub_top] at hy
    exact not_lt_of_ge bot_le hy
  obtain ⟨r, hr⟩ : ∃ r : ℝ, divConjugate φ y = (r : EReal) :=
    ⟨(divConjugate φ y).toReal, (EReal.coe_toReal htop_y hbot_y).symm⟩
  rw [hr, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
  refine (iInf_le _ y).trans ?_
  rw [divConjugateExcess_eq_ofReal hr, zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Existence of a finite conjugate point `divConjugate φ y₀ ≠ ⊤` for proper lower semicontinuous
convex `φ` with `φ 1 = 0`. -/
theorem exists_divConjugate_ne_top {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) :
    ∃ y₀ : ℝ, divConjugate φ y₀ ≠ ⊤ := by
  have hzero := iInf_divConjugateExcess_eq_zero hconv hlsc hbot h1
  have hlt : ⨅ y : ℝ, divConjugateExcess φ y < ⊤ := by
    rw [hzero, ← ENNReal.ofReal_zero]; exact ENNReal.ofReal_lt_top
  obtain ⟨y₀, hy₀⟩ := iInf_lt_iff.mp hlt
  exact ⟨y₀, fun htop ↦ by simp [htop] at hy₀⟩

/-- Canonical extended-real extension of a real divergence generator `f : (0, ∞) → ℝ` via `⊤` on
`(-∞, 0)` and its right-hand boundary limit `InformationTheory.fDivAtZero f` at `0`. -/
noncomputable def fDivExtension (f : ℝ → ℝ) (z : ℝ) : EReal :=
  if 0 < z then (f z : EReal) else if z = 0 then fDivAtZero f else ⊤

/-- Definitional equality for `ProbabilityTheory.fDivExtension`. -/
lemma fDivExtension_def (f : ℝ → ℝ) (z : ℝ) :
    fDivExtension f z = if 0 < z then (f z : EReal) else if z = 0 then fDivAtZero f else ⊤ := by
  rfl

/-- Evaluation of `fDivExtension f` at positive points `0 < z`. -/
@[simp, grind =]
theorem fDivExtension_of_pos (f : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    fDivExtension f z = (f z : EReal) := by rw [fDivExtension_def]; simp [hz]

/-- Evaluation of `fDivExtension f` at `z = 0`. -/
@[simp, grind =]
theorem fDivExtension_zero (f : ℝ → ℝ) :
    fDivExtension f 0 = fDivAtZero f := by rw [fDivExtension_def]; simp

/-- Evaluation of `fDivExtension f` at negative points `z < 0`. -/
@[simp, grind =]
theorem fDivExtension_of_neg (f : ℝ → ℝ) {z : ℝ} (hz : z < 0) :
    fDivExtension f z = ⊤ := by rw [fDivExtension_def]; simp [hz.not_gt, hz.ne]

/-- Normalization `fDivExtension f 1 = 0` when `f 1 = 0`. -/
theorem fDivExtension_one {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    fDivExtension f 1 = 0 := by rw [fDivExtension_of_pos f zero_lt_one, hf1, EReal.coe_zero]

/-- For `f` convex on `(0, ∞)`, `fDivExtension f` never takes the value `⊥`. -/
theorem fDivExtension_ne_bot {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (z : ℝ) :
    fDivExtension f z ≠ ⊥ := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [fDivExtension_of_neg f hz]; exact top_ne_bot
  · rw [fDivExtension_zero f]; exact fDivAtZero_ne_bot hf
  · rw [fDivExtension_of_pos f hz]; exact EReal.coe_ne_bot _

/-- Supporting line inequality for `fDivAtZero` at `0`: when `a * (t - 1) ≤ f t` for all `t > 0`,
`(-a : EReal) ≤ fDivAtZero f`. -/
theorem neg_coe_le_fDivAtZero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) : ((-a : ℝ) : EReal) ≤ fDivAtZero f := by
  have ht_lin : Tendsto (fun t : ℝ ↦ ((a * (t - 1) : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((-a : ℝ) : EReal)) := by
    have hc : Continuous (fun t : ℝ ↦ a * (t - 1)) := by fun_prop
    exact (continuous_coe_real_ereal.tendsto _).comp
      (by simpa [mul_sub] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto_of_tendsto ht_lin (tendsto_fDivAtZero hf)
    (eventually_nhdsWithin_of_forall fun t ht ↦ EReal.coe_le_coe_iff.mpr (ha t ht))

/-- Bridge relating `InformationTheory.fDivShifted` at a subgradient `a` at `1` to
`fDivExtension f r - a * (r - 1)` for all `r ≥ 0`. -/
theorem fDivShifted_eq_toENNReal_fDivExtension_sub {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    {r : ℝ} (hr : 0 ≤ r) :
    fDivShifted f a r = (fDivExtension f r - ((a * (r - 1) : ℝ) : EReal)).toENNReal := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [fDivExtension_zero, show a * ((0 : ℝ) - 1) = -a by ring]
    have hbot := fDivAtZero_ne_bot hf
    induction h0 : fDivAtZero f with
    | bot => exact absurd h0 hbot
    | top =>
      rw [EReal.top_sub_coe, EReal.toENNReal_top, fDivShifted_of_nonpos f a le_rfl]
      by_contra hne_top
      set M := (⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f s - a * (s - 1))).toReal + |a| + 1
      have htf := tendsto_fDivAtZero hf
      rw [h0] at htf
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (M : EReal) < (f t : EReal) :=
        htf.eventually (Ioi_mem_nhds (EReal.coe_lt_top M))
      obtain ⟨s, hs_gt, hs_mem⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
      have hM_lt_f : M < f s := EReal.coe_lt_coe_iff.mp hs_gt
      have hle_sup : ENNReal.ofReal (f s - a * (s - 1)) ≤
          ⨆ u : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f u - a * (u - 1)) :=
        le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f u - a * (u - 1))) ⟨s, hs_mem⟩
      have hle_real := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_sup
      have hlin : a * (s - 1) ≤ |a| := by
        have hs_abs : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
        calc a * (s - 1) ≤ |a * (s - 1)| := le_abs_self _
          _ = |a| * |s - 1| := abs_mul _ _
          _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hs_abs (abs_nonneg a)
          _ = |a| := mul_one _
      dsimp only [M] at hM_lt_f
      linarith
    | coe L =>
      have htend_sh : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) :=
        (continuousOn_fDivShifted hf hf1 ha 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
          (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      have htf : Tendsto f (𝓝[>] 0) (𝓝 L) := by
        have htf' := tendsto_fDivAtZero hf
        rw [h0] at htf'
        exact EReal.tendsto_coe.mp htf'
      have hc_lin : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (-a)) := by
        have hc : Continuous (fun t : ℝ ↦ a * (t - 1)) := by fun_prop
        simpa [mul_sub] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have htend_enn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (L + a))) := by
        have hsub := htf.sub hc_lin
        rw [sub_neg_eq_add] at hsub
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
      have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1)) :=
        eventually_nhdsWithin_of_forall fun t ht ↦ fDivShifted_of_pos f a ht
      rw [← EReal.coe_sub, sub_neg_eq_add, EReal.real_coe_toENNReal]
      exact tendsto_nhds_unique (htend_sh.congr' hev) htend_enn
  · rw [fDivShifted_of_pos f a hr_pos, fDivExtension_of_pos f hr_pos, ← EReal.coe_sub,
      EReal.real_coe_toENNReal]

end Conjugate

/-! ### Primal $f$-divergence induced risk measure -/

section PrimalRisk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Primal variational objective at scale `t > 0` and threshold `μ : ℝ` for the $f$-divergence
induced risk measure:
`∫ X dP + t * δ + t * ∫⁻ (ψ(X/t - μ) - (X/t - μ)) dP` (`⊤` when `¬ Integrable X P`). -/
noncomputable def fDivRiskObj (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (X : Ω → ℝ)
    (t μ : ℝ) : EReal :=
  @ite EReal (Integrable X P) (Classical.propDecidable _)
    (((∫ ω, X ω ∂P + t * δ : ℝ) : EReal) +
      ((ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ (X ω / t - μ) ∂P : ℝ≥0∞) : EReal))
    ⊤

/-- Definitional equality for `ProbabilityTheory.fDivRiskObj`. -/
lemma fDivRiskObj_def (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (X : Ω → ℝ) (t μ : ℝ) :
    fDivRiskObj P φ δ X t μ =
      @ite EReal (Integrable X P) (Classical.propDecidable _)
        (((∫ ω, X ω ∂P + t * δ : ℝ) : EReal) +
          ((ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ (X ω / t - μ) ∂P : ℝ≥0∞) : EReal))
        ⊤ := by rfl

/-- When `Integrable X P`, `fDivRiskObj P φ δ X t μ` unfolds directly to the variational sum. -/
theorem fDivRiskObj_of_integrable {P : Measure Ω} (φ : ℝ → EReal) (δ : ℝ) {X : Ω → ℝ}
    (hX : Integrable X P) (t μ : ℝ) :
    fDivRiskObj P φ δ X t μ = ((∫ ω, X ω ∂P + t * δ : ℝ) : EReal) +
      ((ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ (X ω / t - μ) ∂P : ℝ≥0∞) : EReal) := by
  classical
  rw [fDivRiskObj_def, ite_eq_left_iff]; exact fun h ↦ absurd hX h

/-- When `¬ Integrable X P`, `fDivRiskObj P φ δ X t μ = ⊤`. -/
theorem fDivRiskObj_of_not_integrable {P : Measure Ω} (φ : ℝ → EReal) (δ : ℝ) {X : Ω → ℝ}
    (hX : ¬ Integrable X P) (t μ : ℝ) : fDivRiskObj P φ δ X t μ = ⊤ := by
  classical
  rw [fDivRiskObj_def, ite_eq_right_iff]; exact fun h ↦ absurd h hX

/-- Primal $f$-divergence induced risk measure
$\rho_{\phi,\delta}(X) = \inf_{t > 0,\, \mu} t(\delta + \mu + \mathbb{E}_P[\psi(X/t - \mu)])$
valued in `EReal` (`⊤` when `¬ Integrable X P`). -/
noncomputable def fDivRisk (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (X : Ω → ℝ) : EReal :=
  ⨅ (t : {t : ℝ // 0 < t}) (μ : ℝ), fDivRiskObj P φ δ X t.val μ

/-- Definitional equality for `ProbabilityTheory.fDivRisk`. -/
lemma fDivRisk_def (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (X : Ω → ℝ) :
    fDivRisk P φ δ X = ⨅ (t : {t : ℝ // 0 < t}) (μ : ℝ), fDivRiskObj P φ δ X t.val μ := by rfl

/-- When `¬ Integrable X P`, `fDivRisk P φ δ X = ⊤`. -/
theorem fDivRisk_of_not_integrable {P : Measure Ω} (φ : ℝ → EReal) (δ : ℝ) {X : Ω → ℝ}
    (hX : ¬ Integrable X P) : fDivRisk P φ δ X = ⊤ := by
  rw [fDivRisk_def]; simp [fDivRiskObj_of_not_integrable φ δ hX]

/-- Upper bound on `fDivRisk` from any primal test pair `(t, μ)` with `0 < t`. -/
theorem fDivRisk_le_obj (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (X : Ω → ℝ)
    {t : ℝ} (ht : 0 < t) (μ : ℝ) : fDivRisk P φ δ X ≤ fDivRiskObj P φ δ X t μ :=
  (iInf_le _ (⟨t, ht⟩ : {t : ℝ // 0 < t})).trans (iInf_le _ μ)

/-- `fDivRiskObj` never takes the value `⊥`. -/
theorem fDivRiskObj_ne_bot (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (X : Ω → ℝ) (t μ : ℝ) :
    fDivRiskObj P φ δ X t μ ≠ ⊥ := by
  by_cases hX : Integrable X P
  · rw [fDivRiskObj_of_integrable φ δ hX]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩
  · rw [fDivRiskObj_of_not_integrable φ δ hX]; exact top_ne_bot

/-- `fDivRisk` is invariant under `P`-almost-everywhere equality. -/
theorem fDivRisk_congr_ae {P : Measure Ω} (φ : ℝ → EReal) (δ : ℝ) {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) : fDivRisk P φ δ X = fDivRisk P φ δ Y := by
  by_cases hX : Integrable X P
  · have hY : Integrable Y P := hX.congr hXY
    refine iInf_congr fun t ↦ iInf_congr fun μ ↦ ?_
    rw [fDivRiskObj_of_integrable φ δ hX, fDivRiskObj_of_integrable φ δ hY,
      integral_congr_ae hXY, lintegral_congr_ae (hXY.mono fun ω hω ↦ by rw [hω])]
  · have hY : ¬ Integrable Y P := fun h ↦ hX (h.congr hXY.symm)
    rw [fDivRisk_of_not_integrable φ δ hX, fDivRisk_of_not_integrable φ δ hY]

/-- **Expectation lower bound**: $\mathbb{E}_P[X] \le \rho_{\phi,\delta}(X)$ for integrable $X$ and
$\delta \ge 0$. -/
theorem integral_le_fDivRisk (P : Measure Ω) (φ : ℝ → EReal) {δ : ℝ} (hδ : 0 ≤ δ)
    {X : Ω → ℝ} (hX : Integrable X P) : ((∫ ω, X ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ X := by
  refine le_iInf fun t ↦ le_iInf fun μ ↦ ?_
  rw [fDivRiskObj_of_integrable φ δ hX]
  exact (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (mul_nonneg t.property.le hδ))).trans
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- `fDivRisk` never takes the value `⊥` when `0 ≤ δ` (for any `X : Ω → ℝ`). -/
theorem fDivRisk_ne_bot (P : Measure Ω) (φ : ℝ → EReal) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Ω → ℝ) : fDivRisk P φ δ X ≠ ⊥ := by
  by_cases hX : Integrable X P
  · exact (lt_of_lt_of_le (EReal.bot_lt_coe _) (integral_le_fDivRisk P φ hδ hX)).ne'
  · rw [fDivRisk_of_not_integrable φ δ hX]; exact top_ne_bot

/-- When `divConjugate φ (X ω / t - μ)` is finite a.e. and integrable against `P`, `fDivRiskObj`
equals the classical real formula `t * (δ + μ + ∫ ω, (divConjugate φ (X ω / t - μ)).toReal ∂P)`. -/
theorem fDivRiskObj_eq_mul_add_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (h1 : φ 1 = 0) (δ : ℝ) {X : Ω → ℝ} (hX : Integrable X P)
    {t : ℝ} (ht : 0 < t) (μ : ℝ)
    (hfin : ∀ᵐ ω ∂P, divConjugate φ (X ω / t - μ) ≠ ⊤)
    (hint : Integrable (fun ω ↦ (divConjugate φ (X ω / t - μ)).toReal) P) :
    fDivRiskObj P φ δ X t μ =
      ((t * (δ + μ + ∫ ω, (divConjugate φ (X ω / t - μ)).toReal ∂P) : ℝ) : EReal) := by
  have hsub_int : Integrable (fun ω ↦ (divConjugate φ (X ω / t - μ)).toReal - (X ω / t - μ)) P :=
    hint.sub ((hX.div_const t).sub (integrable_const μ))
  have hae_nn : ∀ᵐ ω ∂P, 0 ≤ (divConjugate φ (X ω / t - μ)).toReal - (X ω / t - μ) := by
    filter_upwards [hfin] with ω hω
    have hbot := divConjugate_ne_bot (φ := φ) (by simp [h1] : φ 1 ≠ ⊤) (X ω / t - μ)
    have hle := id_le_divConjugate h1 (X ω / t - μ)
    rw [← EReal.coe_toReal hω hbot, EReal.coe_le_coe_iff] at hle
    exact sub_nonneg.mpr hle
  have hae_eq : (fun ω ↦ divConjugateExcess φ (X ω / t - μ)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((divConjugate φ (X ω / t - μ)).toReal - (X ω / t - μ)) := by
    filter_upwards [hfin] with ω hω
    have hbot := divConjugate_ne_bot (φ := φ) (by simp [h1] : φ 1 ≠ ⊤) (X ω / t - μ)
    exact divConjugateExcess_eq_ofReal (EReal.coe_toReal hω hbot).symm
  rw [fDivRiskObj_of_integrable φ δ hX, lintegral_congr_ae hae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hsub_int hae_nn, ← ENNReal.ofReal_mul ht.le,
    EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg ht.le (integral_nonneg_of_ae hae_nn)), ← EReal.coe_add,
    EReal.coe_eq_coe_iff]
  have hdiff_int : ∫ ω, ((divConjugate φ (X ω / t - μ)).toReal - (X ω / t - μ)) ∂P =
      (∫ ω, (divConjugate φ (X ω / t - μ)).toReal ∂P) -
        ((∫ ω, X ω ∂P) / t - μ) := by
    have h1' : ∫ ω, ((divConjugate φ (X ω / t - μ)).toReal - (X ω / t - μ)) ∂P =
        (∫ ω, (divConjugate φ (X ω / t - μ)).toReal ∂P) - ∫ ω, (X ω / t - μ) ∂P :=
      integral_sub hint ((hX.div_const t).sub (integrable_const μ))
    have h2' : ∫ ω, (X ω / t - μ) ∂P = (∫ ω, X ω ∂P) / t - μ := by
      rw [integral_sub (hX.div_const t) (integrable_const μ), integral_div, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    rw [h1', h2']
  rw [hdiff_int]
  field_simp [ht.ne']; ring

private lemma divConjugateExcess_add_linear (φ : ℝ → EReal) (C y : ℝ) :
    divConjugateExcess (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) y =
      divConjugateExcess φ (y - C) := by
  rw [divConjugateExcess_def, divConjugateExcess_def, divConjugate_add_linear]
  have heq : (divConjugate φ (y - C) + (C : EReal)) - (y : EReal) =
      divConjugate φ (y - C) - ((y - C : ℝ) : EReal) := by
    induction divConjugate φ (y - C) with
    | bot => simp
    | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_sub_coe]
    | coe r => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring
  rw [heq]

/-- **Linear-shift invariance of generator**: replacing $\phi(z)$ by $\phi(z) + C(z - 1)$
preserves `fDivRisk` identically. -/
theorem fDivRisk_add_linear_eq (P : Measure Ω) (φ : ℝ → EReal) (C δ : ℝ) (X : Ω → ℝ) :
    fDivRisk P (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) δ X = fDivRisk P φ δ X := by
  by_cases hX : Integrable X P
  · have hobj (t μ : ℝ) :
        fDivRiskObj P (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) δ X t μ =
          fDivRiskObj P φ δ X t (μ + C) := by
      have hl : (fun ω ↦ divConjugateExcess (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal))
          (X ω / t - μ)) = fun ω ↦ divConjugateExcess φ (X ω / t - (μ + C)) := by
        ext ω; rw [divConjugateExcess_add_linear]; congr 1; ring
      rw [fDivRiskObj_of_integrable _ δ hX, fDivRiskObj_of_integrable φ δ hX, hl]
    refine iInf_congr fun t ↦ le_antisymm ?_ ?_
    · refine le_iInf fun μ ↦ (iInf_le _ (μ - C)).trans_eq ?_
      rw [hobj t.val (μ - C), sub_add_cancel]
    · exact le_iInf fun μ ↦ (iInf_le _ (μ + C)).trans_eq (hobj t.val μ).symm
  · rw [fDivRisk_of_not_integrable _ δ hX, fDivRisk_of_not_integrable φ δ hX]

/-- **Almost-everywhere monotonicity of `fDivRisk`** for integrable losses when `∀ z < 0, φ z = ⊤`
and `φ 1 = 0`. -/
theorem fDivRisk_mono_ae {P : Measure Ω} {φ : ℝ → EReal} (hneg : ∀ z < 0, φ z = ⊤)
    (h1 : φ 1 = 0) (δ : ℝ) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X ≤ᵐ[P] Y) : fDivRisk P φ δ X ≤ fDivRisk P φ δ Y := by
  refine le_iInf fun t ↦ le_iInf fun μ ↦ (iInf₂_le t μ).trans ?_
  set t' := t.val
  have ht : 0 < t' := t.property
  rw [fDivRiskObj_of_integrable φ δ hX, fDivRiskObj_of_integrable φ δ hY]
  by_cases htop : ∫⁻ ω, divConjugateExcess φ (Y ω / t' - μ) ∂P = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne', EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hY_meas : AEMeasurable (fun ω ↦ divConjugateExcess φ (Y ω / t' - μ)) P :=
    (measurable_divConjugateExcess φ).comp_aemeasurable ((hY.aemeasurable.div_const t').sub_const μ)
  have hX_meas : AEMeasurable (fun ω ↦ divConjugateExcess φ (X ω / t' - μ)) P :=
    (measurable_divConjugateExcess φ).comp_aemeasurable ((hX.aemeasurable.div_const t').sub_const μ)
  have hY_lt_top : ∀ᵐ ω ∂P, divConjugateExcess φ (Y ω / t' - μ) < ⊤ := ae_lt_top' hY_meas htop
  have hY_int : Integrable (fun ω ↦ (divConjugateExcess φ (Y ω / t' - μ)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hY_meas htop
  have h_pt : ∀ᵐ ω ∂P, divConjugateExcess φ (X ω / t' - μ) < ⊤ ∧
      (divConjugateExcess φ (X ω / t' - μ)).toReal + X ω / t' ≤
        (divConjugateExcess φ (Y ω / t' - μ)).toReal + Y ω / t' := by
    filter_upwards [hXY, hY_lt_top] with ω hω_le hω_top
    have h_conj_le : divConjugate φ (X ω / t' - μ) ≤ divConjugate φ (Y ω / t' - μ) :=
      monotone_divConjugate hneg (sub_le_sub_right (div_le_div_of_nonneg_right hω_le ht.le) μ)
    have hY_conj_top : divConjugate φ (Y ω / t' - μ) ≠ ⊤ := fun h ↦ by
      rw [divConjugateExcess_eq_top h] at hω_top; exact (lt_irrefl _) hω_top
    have hX_conj_top : divConjugate φ (X ω / t' - μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hY_conj_top h_conj_le
    have hX_conj_bot : divConjugate φ (X ω / t' - μ) ≠ ⊥ :=
      divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) (X ω / t' - μ)
    have hX_ex_top : divConjugateExcess φ (X ω / t' - μ) < ⊤ := by
      rw [divConjugateExcess_eq_ofReal (EReal.coe_toReal hX_conj_top hX_conj_bot).symm]
      exact ENNReal.ofReal_lt_top
    refine ⟨hX_ex_top, ?_⟩
    have hrecX := coe_divConjugateExcess_add_eq (id_le_divConjugate h1 (X ω / t' - μ))
    have hrecY := coe_divConjugateExcess_add_eq (id_le_divConjugate h1 (Y ω / t' - μ))
    rw [← hrecX, ← hrecY, ← EReal.coe_ennreal_toReal hX_ex_top.ne,
      ← EReal.coe_ennreal_toReal hω_top.ne, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h_conj_le
    linarith
  have hX_ex_int : Integrable (fun ω ↦ (divConjugateExcess φ (X ω / t' - μ)).toReal) P := by
    refine (hY_int.add ((hY.sub hX).div_const t')).mono'
      hX_meas.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [h_pt] with ω hω
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hsub : (Y ω - X ω) / t' = Y ω / t' - X ω / t' := by ring
    linarith [hω.2, hsub]
  have hint_le : ∫ ω, ((divConjugateExcess φ (X ω / t' - μ)).toReal + X ω / t') ∂P ≤
      ∫ ω, ((divConjugateExcess φ (Y ω / t' - μ)).toReal + Y ω / t') ∂P :=
    integral_mono_ae (hX_ex_int.add (hX.div_const t'))
      (hY_int.add (hY.div_const t')) (h_pt.mono fun _ hω ↦ hω.2)
  rw [integral_add hX_ex_int (hX.div_const t'), integral_add hY_int (hY.div_const t'),
    integral_div, integral_div] at hint_le
  have hm := mul_le_mul_of_nonneg_left hint_le ht.le
  rw [mul_add, mul_add, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne'] at hm
  have hX_lint : ∫⁻ ω, divConjugateExcess φ (X ω / t' - μ) ∂P =
      ENNReal.ofReal (∫ ω, (divConjugateExcess φ (X ω / t' - μ)).toReal ∂P) :=
    (lintegral_congr_ae (h_pt.mono fun _ hω ↦ (ENNReal.ofReal_toReal hω.1.ne).symm)).trans
      (ofReal_integral_eq_lintegral_ofReal hX_ex_int
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  have hY_lint : ∫⁻ ω, divConjugateExcess φ (Y ω / t' - μ) ∂P =
      ENNReal.ofReal (∫ ω, (divConjugateExcess φ (Y ω / t' - μ)).toReal ∂P) :=
    (lintegral_congr_ae (hY_lt_top.mono fun _ hω ↦ (ENNReal.ofReal_toReal hω.ne).symm)).trans
      (ofReal_integral_eq_lintegral_ofReal hY_int
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  rw [hX_lint, hY_lint, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul ht.le,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg ht.le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)),
    max_eq_left (mul_nonneg ht.le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Pointwise monotonicity of `fDivRisk` on integrable losses. -/
theorem fDivRisk_mono {P : Measure Ω} {φ : ℝ → EReal} (hneg : ∀ z < 0, φ z = ⊤)
    (h1 : φ 1 = 0) (δ : ℝ) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X ≤ Y) : fDivRisk P φ δ X ≤ fDivRisk P φ δ Y :=
  fDivRisk_mono_ae hneg h1 δ hX hY (ae_of_all _ hXY)

/-- **Cash-translation equivariance** of `fDivRisk` on `Integrable X P` for
`[IsProbabilityMeasure P]`: $\rho_{\phi,\delta}(X + c) = \rho_{\phi,\delta}(X) + c$. -/
theorem fDivRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P] (φ : ℝ → EReal) (δ : ℝ)
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    fDivRisk P φ δ (fun ω ↦ X ω + c) = fDivRisk P φ δ X + (c : EReal) := by
  have hXc : Integrable (fun ω ↦ X ω + c) P := hX.add (integrable_const c)
  have hobj (t μ : ℝ) :
      fDivRiskObj P φ δ (fun ω ↦ X ω + c) t μ =
        fDivRiskObj P φ δ X t (μ - c / t) + (c : EReal) := by
    have hint_c : ∫ ω, (X ω + c) ∂P = ∫ ω, X ω ∂P + c := by
      rw [integral_add hX (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [fDivRiskObj_of_integrable φ δ hXc, fDivRiskObj_of_integrable φ δ hX, hint_c,
      show ((∫ ω, X ω ∂P + c + t * δ : ℝ) : EReal) =
        ((∫ ω, X ω ∂P + t * δ : ℝ) : EReal) + (c : EReal) from by
        rw [← EReal.coe_add]; congr 1; ring]
    have hcongr : (fun ω ↦ divConjugateExcess φ ((X ω + c) / t - μ)) =
        fun ω ↦ divConjugateExcess φ (X ω / t - (μ - c / t)) := by
      ext ω; congr 1; ring
    rw [hcongr, add_assoc, add_comm (c : EReal), ← add_assoc]
  rw [fDivRisk_def, fDivRisk_def, EReal.iInf_add_coe]
  refine iInf_congr fun t ↦ ?_
  rw [EReal.iInf_add_coe]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ ↦ (iInf_le _ (μ + c / t.val)).trans_eq ?_
    rw [hobj t.val (μ + c / t.val), add_sub_cancel_right]
  · exact le_iInf fun μ ↦ (iInf_le _ (μ - c / t.val)).trans_eq (hobj t.val μ).symm

/-- On a probability space, for proper convex lower semicontinuous `φ` with `φ 1 = 0` and `0 ≤ δ`,
`fDivRisk P φ δ 0 = 0`. -/
theorem fDivRisk_zero {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) : fDivRisk P φ δ 0 = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← not_lt]
    intro hlt
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ((ε : ℝ) : EReal) < fDivRisk P φ δ 0 := by
      induction hf : fDivRisk P φ δ 0 with
      | bot => exact absurd (hf ▸ hlt) (not_lt_of_gt EReal.bot_lt_zero)
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
      | coe r =>
        rw [hf, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
        exact ⟨r / 2, half_pos hlt, EReal.coe_lt_coe_iff.mpr (half_lt_self hlt)⟩
    have hlt1 : ⨅ y : ℝ, divConjugateExcess φ y < ENNReal.ofReal 1 := by
      rw [iInf_divConjugateExcess_eq_zero hconv hlsc hbot h1]
      exact ENNReal.ofReal_pos.mpr zero_lt_one
    obtain ⟨y₀, hy₀⟩ := iInf_lt_iff.mp hlt1
    have hy₀_top : divConjugateExcess φ y₀ ≠ ⊤ := hy₀.trans_le le_top |>.ne
    set t := ε / (2 * (δ + (divConjugateExcess φ y₀).toReal + 1))
    have ht_pos : 0 < t := by positivity
    have hobj_val : fDivRiskObj P φ δ 0 t (-y₀) =
        ((t * (δ + (divConjugateExcess φ y₀).toReal) : ℝ) : EReal) := by
      rw [fDivRiskObj_of_integrable φ δ (integrable_zero Ω ℝ P)]
      simp only [Pi.zero_apply, integral_zero, zero_add]
      have hl : ∫⁻ _ : Ω, divConjugateExcess φ ((0 : ℝ) / t - -y₀) ∂P =
          divConjugateExcess φ y₀ := by
        simp [lintegral_const, measure_univ]
      rw [hl, ← ENNReal.ofReal_toReal hy₀_top, ← ENNReal.ofReal_mul ht_pos.le,
        EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg ht_pos.le ENNReal.toReal_nonneg),
        ← EReal.coe_add, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1; ring
    have hden : 0 < δ + (divConjugateExcess φ y₀).toReal + 1 := by positivity
    have hmul_lt : t * (δ + (divConjugateExcess φ y₀).toReal) < ε := by
      calc t * (δ + (divConjugateExcess φ y₀).toReal)
          ≤ t * (δ + (divConjugateExcess φ y₀).toReal + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_pos.le
        _ = ε / 2 := by dsimp only [t]; field_simp [hden.ne']
        _ < ε := half_lt_self hε_pos
    exact not_lt_of_gt hmul_lt (EReal.coe_lt_coe_iff.mp
      (hε_lt.trans_le ((fDivRisk_le_obj P φ δ 0 ht_pos (-y₀)).trans_eq hobj_val)))
  · simpa using integral_le_fDivRisk P φ hδ (integrable_zero Ω ℝ P)

/-- Deterministic constant evaluation: `fDivRisk P φ δ (fun _ ↦ c) = (c : EReal)` under the
same standard conditions as `fDivRisk_zero`. -/
theorem fDivRisk_const {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) : fDivRisk P φ δ (fun _ ↦ c) = (c : EReal) := by
  have h := fDivRisk_add_const (P := P) φ δ (integrable_zero Ω ℝ P) c
  rw [fDivRisk_zero hconv hlsc hbot h1 hδ, zero_add] at h
  simpa using h

private lemma coe_mul_coe_ennreal {c : ℝ} (hc : 0 ≤ c) (x : ℝ≥0∞) :
    (c : EReal) * (x : EReal) = ((ENNReal.ofReal c * x : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]

/-- **Strict positive homogeneity** of `fDivRisk`: for integrable `X` and `0 < c`,
`fDivRisk P φ δ (fun ω ↦ c * X ω) = (c : EReal) * fDivRisk P φ δ X`. -/
theorem fDivRisk_const_mul_of_pos (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ)
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 < c) :
    fDivRisk P φ δ (fun ω ↦ c * X ω) = (c : EReal) * fDivRisk P φ δ X := by
  have hobj (t μ : ℝ) :
      fDivRiskObj P φ δ (fun ω ↦ c * X ω) (c * t) μ = (c : EReal) * fDivRiskObj P φ δ X t μ := by
    rw [fDivRiskObj_of_integrable φ δ (hX.const_mul c), fDivRiskObj_of_integrable φ δ hX,
      integral_const_mul, add_comm ((∫ ω, X ω ∂P + t * δ : ℝ) : EReal),
      EReal.coe_mul_add_coe_of_pos hc, add_comm ((c : EReal) * _), coe_mul_coe_ennreal hc.le]
    have hl : (fun ω ↦ divConjugateExcess φ (c * X ω / (c * t) - μ)) =
        fun ω ↦ divConjugateExcess φ (X ω / t - μ) := by
      ext ω; congr 1; field_simp [hc.ne']
    rw [hl, show c * (∫ ω, X ω ∂P + t * δ) = c * ∫ ω, X ω ∂P + c * t * δ by ring,
      ← mul_assoc, ← ENNReal.ofReal_mul hc.le]
  rw [fDivRisk_def, fDivRisk_def, EReal.coe_mul_iInf_of_pos hc]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ ?_
    rw [EReal.coe_mul_iInf_of_pos hc]
    exact le_iInf fun μ ↦ (iInf_le _ ⟨c * t.val, mul_pos hc t.property⟩).trans
      ((iInf_le _ μ).trans_eq (hobj t.val μ))
  · refine le_iInf fun t ↦ le_iInf fun μ ↦ (iInf_le _ ⟨t.val / c, div_pos t.property hc⟩).trans ?_
    rw [EReal.coe_mul_iInf_of_pos hc]
    exact (iInf_le _ μ).trans_eq
      (by have heq := (hobj (t.val / c) μ).symm; rwa [mul_div_cancel₀ _ hc.ne'] at heq)

/-- **Nonnegative positive homogeneity** of `fDivRisk` (including `c = 0`) for integrable `X`. -/
theorem fDivRisk_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    fDivRisk P φ δ (fun ω ↦ c * X ω) = (c : EReal) * fDivRisk P φ δ X := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_mul, EReal.coe_zero]; exact fDivRisk_zero hconv hlsc hbot h1 hδ
  · exact fDivRisk_const_mul_of_pos P φ δ hX hc_pos

/-- **Subadditivity of `fDivRisk`**:
$\rho_{\phi,\delta}(X + Y) \le \rho_{\phi,\delta}(X) + \rho_{\phi,\delta}(Y)$
on any measure space for integrable losses `X, Y` when `φ 1 = 0` and `0 ≤ δ`. -/
theorem fDivRisk_add_le {P : Measure Ω} {φ : ℝ → EReal} (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    fDivRisk P φ δ (X + Y) ≤ fDivRisk P φ δ X + fDivRisk P φ δ Y := by
  have hobj : ∀ (t₁ t₂ : {t : ℝ // 0 < t}) (μ₁ μ₂ : ℝ),
      fDivRisk P φ δ (X + Y) ≤ fDivRiskObj P φ δ X t₁.val μ₁ + fDivRiskObj P φ δ Y t₂.val μ₂ := by
    intro t₁ t₂ μ₁ μ₂
    set t := t₁.val + t₂.val
    have ht : 0 < t := add_pos t₁.property t₂.property
    set a := t₁.val / t
    set b := t₂.val / t
    have ha : 0 ≤ a := div_nonneg t₁.property.le ht.le
    have hb : 0 ≤ b := div_nonneg t₂.property.le ht.le
    have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self ht.ne']
    set μ := a * μ₁ + b * μ₂
    refine (fDivRisk_le_obj P φ δ (X + Y) ht μ).trans ?_
    have hcomb (ω : Ω) : (X + Y) ω / t - μ = a * (X ω / t₁.val - μ₁) + b * (Y ω / t₂.val - μ₂) := by
      dsimp only [a, b, μ, t, Pi.add_apply]; field_simp [ht.ne', t₁.property.ne',
          t₂.property.ne']; ring
    have hpt (ω : Ω) : divConjugateExcess φ ((X + Y) ω / t - μ) ≤
        ENNReal.ofReal a * divConjugateExcess φ (X ω / t₁.val - μ₁) +
          ENNReal.ofReal b * divConjugateExcess φ (Y ω / t₂.val - μ₂) := by
      rw [hcomb]; exact divConjugateExcess_convex_le h1 ha hb hab
    have hm2 : AEMeasurable (fun ω ↦ divConjugateExcess φ (X ω / t₁.val - μ₁)) P :=
      (measurable_divConjugateExcess φ).comp_aemeasurable
        ((hX.aemeasurable.div_const t₁.val).sub_const μ₁)
    have hm3 : AEMeasurable (fun ω ↦ divConjugateExcess φ (Y ω / t₂.val - μ₂)) P :=
      (measurable_divConjugateExcess φ).comp_aemeasurable
        ((hY.aemeasurable.div_const t₂.val).sub_const μ₂)
    have h_l_mono : ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ ((X + Y) ω / t - μ) ∂P ≤
        ENNReal.ofReal t₁.val * ∫⁻ ω, divConjugateExcess φ (X ω / t₁.val - μ₁) ∂P +
          ENNReal.ofReal t₂.val * ∫⁻ ω, divConjugateExcess φ (Y ω / t₂.val - μ₂) ∂P := by
      calc ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ ((X + Y) ω / t - μ) ∂P
          ≤ ENNReal.ofReal t * ∫⁻ ω, (ENNReal.ofReal a * divConjugateExcess φ (X ω / t₁.val - μ₁) +
              ENNReal.ofReal b * divConjugateExcess φ (Y ω / t₂.val - μ₂)) ∂P :=
            mul_le_mul_right (lintegral_mono hpt) _
        _ = ENNReal.ofReal t * (ENNReal.ofReal a * ∫⁻ ω, divConjugateExcess φ (X ω / t₁.val -
            μ₁) ∂P +
              ENNReal.ofReal b * ∫⁻ ω, divConjugateExcess φ (Y ω / t₂.val - μ₂) ∂P) := by
            rw [lintegral_add_left' (hm2.const_mul _), lintegral_const_mul'' _ hm2,
              lintegral_const_mul'' _ hm3]
        _ = ENNReal.ofReal t₁.val * ∫⁻ ω, divConjugateExcess φ (X ω / t₁.val - μ₁) ∂P +
              ENNReal.ofReal t₂.val * ∫⁻ ω, divConjugateExcess φ (Y ω / t₂.val - μ₂) ∂P := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ht.le,
              ← ENNReal.ofReal_mul ht.le, show t * a = t₁.val by dsimp [a]; field_simp [ht.ne'],
              show t * b = t₂.val by dsimp [b]; field_simp [ht.ne']]
    have hint_xy : ∫ ω, (X + Y) ω ∂P = ∫ ω, X ω ∂P + ∫ ω, Y ω ∂P := integral_add hX hY
    rw [fDivRiskObj_of_integrable φ δ (hX.add hY), fDivRiskObj_of_integrable φ δ hX,
      fDivRiskObj_of_integrable φ δ hY, hint_xy]
    have hreal : ((∫ ω, X ω ∂P + ∫ ω, Y ω ∂P + t * δ : ℝ) : EReal) =
        ((∫ ω, X ω ∂P + t₁.val * δ : ℝ) : EReal) + ((∫ ω, Y ω ∂P + t₂.val * δ : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; dsimp only [t]; ring
    have henn : ((ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ ((X + Y) ω / t - μ) ∂P : ℝ≥0∞) :
          EReal) ≤
        ((ENNReal.ofReal t₁.val * ∫⁻ ω, divConjugateExcess φ (X ω / t₁.val -
            μ₁) ∂P : ℝ≥0∞) : EReal) +
          ((ENNReal.ofReal t₂.val *
            ∫⁻ ω, divConjugateExcess φ (Y ω / t₂.val - μ₂) ∂P : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_ennreal_add]; exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_l_mono
    rw [hreal]
    exact (add_le_add le_rfl henn).trans_eq (by ac_rfl)
  have hbot_X : fDivRisk P φ δ X ≠ ⊥ := fDivRisk_ne_bot P φ hδ X
  have hbot_Y : fDivRisk P φ δ Y ≠ ⊥ := fDivRisk_ne_bot P φ hδ Y
  rcases eq_or_ne (fDivRisk P φ δ X) ⊤ with hXtop | hXtop
  · rw [hXtop, EReal.top_add_of_ne_bot hbot_Y]; exact le_top
  rcases eq_or_ne (fDivRisk P φ δ Y) ⊤ with hYtop | hYtop
  · rw [hYtop, EReal.add_top_of_ne_bot hbot_X]; exact le_top
  set rX := (fDivRisk P φ δ X).toReal
  have hrX : fDivRisk P φ δ X = (rX : EReal) := (EReal.coe_toReal hXtop hbot_X).symm
  set rY := (fDivRisk P φ δ Y).toReal
  have hrY : fDivRisk P φ δ Y = (rY : EReal) := (EReal.coe_toReal hYtop hbot_Y).symm
  rw [hrX, hrY]
  by_contra hnot
  push Not at hnot
  obtain ⟨s, hs_gt, hs_lt⟩ :
      ∃ s : ℝ, rX + rY < s ∧ (s : EReal) < fDivRisk P φ δ (X + Y) := by
    induction hf : fDivRisk P φ δ (X + Y) with
    | bot => exact absurd (hf ▸ hnot) (not_lt_of_ge bot_le)
    | top => exact ⟨rX + rY + 1, lt_add_one _, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hf, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hnot
      exact ⟨(rX + rY + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  set ε := s - (rX + rY)
  have hε : 0 < ε := sub_pos.mpr hs_gt
  have hrX_lt : fDivRisk P φ δ X < ((rX + ε / 2 : ℝ) : EReal) := by
    rw [hrX, EReal.coe_lt_coe_iff]; linarith
  have hrY_lt : fDivRisk P φ δ Y < ((rY + ε / 2 : ℝ) : EReal) := by
    rw [hrY, EReal.coe_lt_coe_iff]; linarith
  rw [fDivRisk_def] at hrX_lt hrY_lt
  obtain ⟨t₁, ht₁⟩ := iInf_lt_iff.mp hrX_lt
  obtain ⟨μ₁, hμ₁⟩ := iInf_lt_iff.mp ht₁
  obtain ⟨t₂, ht₂⟩ := iInf_lt_iff.mp hrY_lt
  obtain ⟨μ₂, hμ₂⟩ := iInf_lt_iff.mp ht₂
  have hlt_sum : fDivRisk P φ δ (X + Y) < (s : EReal) := by
    refine (hobj t₁ t₂ μ₁ μ₂).trans_lt ?_
    calc fDivRiskObj P φ δ X t₁.val μ₁ + fDivRiskObj P φ δ Y t₂.val μ₂
        < ((rX + ε / 2 : ℝ) : EReal) + ((rY + ε / 2 : ℝ) : EReal) := EReal.add_lt_add hμ₁ hμ₂
      _ = (s : EReal) := by rw [← EReal.coe_add]; congr 1; dsimp [ε]; ring
  exact (lt_irrefl _) (hs_lt.trans hlt_sum)

end PrimalRisk

/-! ### Bounded continuous losses and coherence -/

section BoundedContinuousCoherence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper finiteness bound for `fDivRisk P φ δ X` when `X` is integrable and `P`-almost everywhere
bounded above, `∀ z < 0, φ z = ⊤`, `φ 1 = 0`, and `divConjugate φ y₀ ≠ ⊤` at some `y₀ : ℝ`. -/
theorem fDivRisk_lt_top_of_bddAbove {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {y₀ : ℝ} (hy₀ : divConjugate φ y₀ ≠ ⊤)
    (δ : ℝ) {X : Ω → ℝ} (hX : Integrable X P) {M : ℝ} (hXM : ∀ᵐ ω ∂P, X ω ≤ M) :
    fDivRisk P φ δ X < ⊤ := by
  have hbot₀ : divConjugate φ y₀ ≠ ⊥ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y₀
  set r₀ := (divConjugate φ y₀).toReal
  have hr₀ : divConjugate φ y₀ = (r₀ : EReal) := (EReal.coe_toReal hy₀ hbot₀).symm
  set μ := M - y₀
  refine (fDivRisk_le_obj P φ δ X zero_lt_one μ).trans_lt ?_
  rw [fDivRiskObj_of_integrable φ δ hX]
  refine EReal.add_lt_top (EReal.coe_lt_top _).ne ?_
  rw [ne_eq, EReal.coe_ennreal_eq_top_iff]
  refine (ENNReal.mul_lt_top_iff.mpr (Or.inl ⟨ENNReal.ofReal_lt_top, ?_⟩)).ne
  have h_pt : ∀ᵐ ω ∂P, divConjugateExcess φ (X ω / 1 - μ) ≤ ENNReal.ofReal (r₀ - (X ω - μ)) := by
    filter_upwards [hXM] with ω hω
    rw [divConjugateExcess_def, div_one]
    have hconj_le := monotone_divConjugate hneg (by dsimp only [μ]; linarith : X ω - μ ≤ y₀)
    rw [hr₀] at hconj_le
    have hsub := EReal.sub_le_sub hconj_le (le_refl ((X ω - μ : ℝ) : EReal))
    rw [← EReal.coe_sub] at hsub
    exact (EReal.toENNReal_le_toENNReal hsub).trans_eq (by rw [EReal.real_coe_toENNReal])
  have hint_ub : Integrable (fun ω ↦ r₀ - (X ω - μ)) P :=
    (integrable_const r₀).sub (hX.sub (integrable_const μ))
  have hnn_ub : ∀ᵐ ω ∂P, 0 ≤ r₀ - (X ω - μ) := by
    filter_upwards [hXM] with ω hω
    have hle := (id_le_divConjugate h1 (X ω - μ)).trans
      ((monotone_divConjugate hneg (by dsimp only [μ]; linarith : X ω - μ ≤ y₀)).trans_eq hr₀)
    linarith [EReal.coe_le_coe_iff.mp hle]
  calc ∫⁻ ω, divConjugateExcess φ (X ω / 1 - μ) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (r₀ - (X ω - μ)) ∂P := lintegral_mono_ae h_pt
    _ = ENNReal.ofReal (∫ ω, (r₀ - (X ω - μ)) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint_ub hnn_ub).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- When `fDivRisk P φ δ X` is finite (not `⊥` and not `⊤`), it equals
`((fDivRisk P φ δ X).toReal : EReal)`. -/
theorem coe_toReal_fDivRisk {P : Measure Ω} {φ : ℝ → EReal} {δ : ℝ} (hδ : 0 ≤ δ) (X : Ω → ℝ)
    (htop : fDivRisk P φ δ X < ⊤) :
    ((fDivRisk P φ δ X).toReal : EReal) = fDivRisk P φ δ X :=
  EReal.coe_toReal htop.ne (fDivRisk_ne_bot P φ hδ X)

/-- Real-valued $f$-divergence induced risk measure on bounded continuous losses `Ω →ᵇ ℝ`. -/
noncomputable def bcfFDivRisk [TopologicalSpace Ω] (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ)
    (f : Ω →ᵇ ℝ) : ℝ :=
  (fDivRisk P φ δ f).toReal

/-- Definitional equality for `ProbabilityTheory.bcfFDivRisk`. -/
lemma bcfFDivRisk_def [TopologicalSpace Ω] (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) :
    bcfFDivRisk P φ δ = fun f : Ω →ᵇ ℝ ↦ (fDivRisk P φ δ f).toReal := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.bcfFDivRisk`. -/
@[simp, grind =]
lemma bcfFDivRisk_apply [TopologicalSpace Ω] (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ)
    (f : Ω →ᵇ ℝ) : bcfFDivRisk P φ δ f = (fDivRisk P φ δ f).toReal := by rfl

/-- Generator linear-shift invariance for `ProbabilityTheory.bcfFDivRisk`. -/
theorem bcfFDivRisk_add_linear_eq [TopologicalSpace Ω] (P : Measure Ω) (φ : ℝ → EReal)
    (C δ : ℝ) (f : Ω →ᵇ ℝ) :
    bcfFDivRisk P (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) δ f = bcfFDivRisk P φ δ f := by
  simp only [bcfFDivRisk_apply, fDivRisk_add_linear_eq]

/-- **Artzner--Delbaen--Eber--Heath Coherence Theorem for `f`-Divergence Induced Risk Measures**:
for any proper, convex, lower semicontinuous divergence generator `φ : ℝ → EReal` with
`∀ z < 0, φ z = ⊤` and `φ 1 = 0` and any radius `δ ≥ 0`, `bcfFDivRisk P φ δ` is a coherent risk
measure on `Ω →ᵇ ℝ` relative to the constant unit `BoundedContinuousFunction.const Ω (1 : ℝ)`. -/
theorem isCoherentRiskMeasure_bcfFDivRisk [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCoherentRiskMeasure (BoundedContinuousFunction.const Ω (1 : ℝ)) (bcfFDivRisk P φ δ) := by
  obtain ⟨y₀, hy₀⟩ := exists_divConjugate_ne_top hconv hlsc hbot h1
  have hint_bcf : ∀ f : Ω →ᵇ ℝ, Integrable (f : Ω → ℝ) P := fun f ↦
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ω)
  have hfin_bcf : ∀ f : Ω →ᵇ ℝ, fDivRisk P φ δ f ≠ ⊤ ∧ fDivRisk P φ δ f ≠ ⊥ := fun f ↦
    ⟨(fDivRisk_lt_top_of_bddAbove hneg h1 hy₀ δ (hint_bcf f) (ae_of_all _ fun ω ↦
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ω))).ne,
     fDivRisk_ne_bot P φ hδ f⟩
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · exact EReal.toReal_le_toReal (fDivRisk_mono hneg h1 δ (hint_bcf f) (hint_bcf g) hfg)
      (hfin_bcf f).2 (hfin_bcf g).1
  · have hcoe : (⇑(f + c • BoundedContinuousFunction.const Ω (1 : ℝ))) = fun ω ↦ f ω + c := by
      ext ω; simp
    rw [bcfFDivRisk_apply, bcfFDivRisk_apply, hcoe, fDivRisk_add_const φ δ (hint_bcf f) c,
      EReal.toReal_add (hfin_bcf f).1 (hfin_bcf f).2 (EReal.coe_ne_top c) (EReal.coe_ne_bot c),
      EReal.toReal_coe]
  · have hcoe : (⇑(c • f : Ω →ᵇ ℝ)) = fun ω ↦ c * f ω := by ext ω; simp
    rw [bcfFDivRisk_apply, bcfFDivRisk_apply, hcoe,
      fDivRisk_const_mul_of_nonneg hconv hlsc hbot h1 hδ (hint_bcf f) hc, EReal.toReal_mul,
      EReal.toReal_coe]
  · have hcoe : (⇑(f + g : Ω →ᵇ ℝ)) = (f : Ω → ℝ) + (g : Ω → ℝ) := rfl
    rw [bcfFDivRisk_apply, bcfFDivRisk_apply, bcfFDivRisk_apply, hcoe]
    have hadd := fDivRisk_add_le h1 hδ (hint_bcf f) (hint_bcf g)
    have hadd_top : fDivRisk P φ δ f + fDivRisk P φ δ g ≠ ⊤ :=
      EReal.add_ne_top (hfin_bcf f).1 (hfin_bcf g).1
    exact (EReal.toReal_le_toReal hadd (hfin_bcf (f + g)).2 hadd_top).trans_eq
      (EReal.toReal_add (hfin_bcf f).1 (hfin_bcf f).2 (hfin_bcf g).1 (hfin_bcf g).2)

end BoundedContinuousCoherence

/-! ### Monotonicity and scaling in the confidence radius $\delta$ -/

section DeltaProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Monotonicity in `δ`**: $\rho_{\phi,\delta_1}(X) \le \rho_{\phi,\delta_2}(X)$ whenever
$\delta_1 \le \delta_2$. -/
theorem fDivRisk_mono_delta (P : Measure Ω) (φ : ℝ → EReal) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (X : Ω → ℝ) : fDivRisk P φ δ₁ X ≤ fDivRisk P φ δ₂ X := by
  by_cases hX : Integrable X P
  · refine le_iInf fun t ↦ le_iInf fun μ ↦ (iInf₂_le t μ).trans ?_
    rw [fDivRiskObj_of_integrable φ δ₁ hX, fDivRiskObj_of_integrable φ δ₂ hX]
    exact add_le_add (EReal.coe_le_coe_iff.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_left hδ t.property.le) _)) le_rfl
  · rw [fDivRisk_of_not_integrable φ δ₁ hX, fDivRisk_of_not_integrable φ δ₂ hX]

/-- **Radius-scaling upper bound for nonnegative integrable losses**: if $0 < \delta_1$ and
$\delta_1 \le \delta_2$, $X \in L^1(P)$, and $0 \le X$ almost everywhere, then
$\rho_{\phi,\delta_2}(X) \le \frac{\delta_2}{\delta_1}\rho_{\phi,\delta_1}(X)$. -/
theorem fDivRisk_le_div_mul_of_nonneg (P : Measure Ω) (φ : ℝ → EReal)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) {X : Ω → ℝ} (hX_int : Integrable X P)
    (hX : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    fDivRisk P φ δ₂ X ≤ ((δ₂ / δ₁ : ℝ) : EReal) * fDivRisk P φ δ₁ X := by
  have hk_pos : 0 < δ₂ / δ₁ := div_pos (hδ₁.trans_le hδ) hδ₁
  have hk_ge : 1 ≤ δ₂ / δ₁ := (one_le_div hδ₁).mpr hδ
  have hint_nn : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg_of_ae hX
  rw [fDivRisk_def, fDivRisk_def, EReal.coe_mul_iInf_of_pos hk_pos]
  refine iInf_mono fun t ↦ ?_
  rw [EReal.coe_mul_iInf_of_pos hk_pos]
  refine iInf_mono fun μ ↦ ?_
  rw [fDivRiskObj_of_integrable φ δ₂ hX_int, fDivRiskObj_of_integrable φ δ₁ hX_int,
    add_comm ((∫ ω, X ω ∂P + t.val * δ₁ : ℝ) : EReal), EReal.coe_mul_add_coe_of_pos hk_pos,
    add_comm (((δ₂ / δ₁ : ℝ) : EReal) * _), coe_mul_coe_ennreal hk_pos.le,
    ← mul_assoc, ← ENNReal.ofReal_mul hk_pos.le]
  refine add_le_add (EReal.coe_le_coe_iff.mpr ?_) ?_
  · rw [mul_add, show (δ₂ / δ₁) * (t.val * δ₁) = t.val * δ₂ by field_simp [hδ₁.ne']]
    exact add_le_add_left (le_mul_of_one_le_left hint_nn hk_ge) _
  · have ht_le : ENNReal.ofReal t.val ≤ ENNReal.ofReal (δ₂ / δ₁ * t.val) :=
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left t.property.le hk_ge)
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (by gcongr)

end DeltaProperties

/-! ### Weak duality, `InformationTheory.fDiv` balls, and characterizing equations -/

section WeakDualityAndCharacterizingEq

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Weak duality against Radon--Nikodym density variables**: if `∫ Z dP = 1`, `φ(Z) < ⊤` a.e.,
`φ(Z).toReal` is integrable with `∫ φ(Z).toReal dP ≤ δ`, and `X, Z, X * Z` are integrable, then
`∫ X * Z dP ≤ fDivRisk P φ δ X`. -/
theorem integral_mul_le_fDivRisk {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (h1 : φ 1 = 0) (hbot : ∀ z, φ z ≠ ⊥) (δ : ℝ) {X Z : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable Z P) (hXZ : Integrable (fun ω ↦ X ω * Z ω) P)
    (hZ_one : ∫ ω, Z ω ∂P = 1) (hφZ_top : ∀ᵐ ω ∂P, φ (Z ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (Z ω)).toReal) P)
    (hφZ_le : ∫ ω, (φ (Z ω)).toReal ∂P ≤ δ) :
    ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ X := by
  refine le_iInf fun t ↦ le_iInf fun μ ↦ ?_
  set t' := t.val
  have ht : 0 < t' := t.property
  rw [fDivRiskObj_of_integrable φ δ hX]
  by_cases htop : ∫⁻ ω, divConjugateExcess φ (X ω / t' - μ) ∂P = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne', EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hmeas : AEMeasurable (fun ω ↦ divConjugateExcess φ (X ω / t' - μ)) P :=
    (measurable_divConjugateExcess φ).comp_aemeasurable
      ((hX.aemeasurable.div_const t').sub_const μ)
  have hlt_top : ∀ᵐ ω ∂P, divConjugateExcess φ (X ω / t' - μ) < ⊤ := ae_lt_top' hmeas htop
  have hex_int : Integrable (fun ω ↦ (divConjugateExcess φ (X ω / t' - μ)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hmeas htop
  have hpt : ∀ᵐ ω ∂P, X ω * Z ω ≤ t' * (φ (Z ω)).toReal +
      t' * (divConjugateExcess φ (X ω / t' - μ)).toReal + X ω + -(t' * μ) * (1 - Z ω) := by
    filter_upwards [hφZ_top, hlt_top] with ω hω_φ hω_ex
    have hbot_ψ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) (X ω / t' - μ)
    have hfy := mul_le_add_divConjugate (hbot (Z ω)) hbot_ψ
    have hrec := coe_divConjugateExcess_add_eq (id_le_divConjugate h1 (X ω / t' - μ))
    rw [← EReal.coe_toReal hω_φ (hbot (Z ω)), ← hrec, ← EReal.coe_ennreal_toReal hω_ex.ne,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
    have hfy' := mul_le_mul_of_nonneg_left hfy ht.le
    have hcancel : t' * (Z ω * (X ω / t' - μ)) = X ω * Z ω - t' * μ * Z ω := by
      field_simp [ht.ne']
    have htx : t' * (X ω / t' - μ) = X ω - t' * μ := by rw [mul_sub, mul_div_cancel₀ _ ht.ne']
    have hcancel2 : t' * ((divConjugateExcess φ (X ω / t' - μ)).toReal + (X ω / t' - μ)) =
        t' * (divConjugateExcess φ (X ω / t' - μ)).toReal + X ω - t' * μ := by
      rw [mul_add, htx]; ring
    have hlin : t' * ((φ (Z ω)).toReal + ((divConjugateExcess φ (X ω / t' - μ)).toReal +
        (X ω / t' - μ))) = t' * (φ (Z ω)).toReal +
          (t' * ((divConjugateExcess φ (X ω / t' - μ)).toReal + (X ω / t' - μ))) := by ring
    rw [hcancel, hlin, hcancel2] at hfy'
    linarith
  have hcancel_int : ∫ ω, (1 - Z ω) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) hZ, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hZ_one, sub_self]
  have hi_φ : Integrable (fun ω ↦ t' * (φ (Z ω)).toReal) P := hφZ_int.const_mul t'
  have hi_ex : Integrable (fun ω ↦ t' * (divConjugateExcess φ (X ω / t' - μ)).toReal) P :=
    hex_int.const_mul t'
  have hi_12 : Integrable (fun ω ↦ t' * (φ (Z ω)).toReal +
      t' * (divConjugateExcess φ (X ω / t' - μ)).toReal) P := hi_φ.add hi_ex
  have hi_123 : Integrable (fun ω ↦ t' * (φ (Z ω)).toReal +
      t' * (divConjugateExcess φ (X ω / t' - μ)).toReal + X ω) P := hi_12.add hX
  have hi_4 : Integrable (fun ω ↦ -(t' * μ) * (1 - Z ω)) P :=
    ((integrable_const 1).sub hZ).const_mul (-(t' * μ))
  have hint : ∫ ω, X ω * Z ω ∂P ≤ ∫ ω, (t' * (φ (Z ω)).toReal +
      t' * (divConjugateExcess φ (X ω / t' - μ)).toReal + X ω + -(t' * μ) * (1 - Z ω)) ∂P :=
    integral_mono_ae hXZ (hi_123.add hi_4) hpt
  rw [integral_add hi_123 hi_4, integral_const_mul, hcancel_int, mul_zero, add_zero,
    integral_add hi_12 hX, integral_add hi_φ hi_ex, integral_const_mul, integral_const_mul] at hint
  have h_lint : ∫⁻ ω, divConjugateExcess φ (X ω / t' - μ) ∂P =
      ENNReal.ofReal (∫ ω, (divConjugateExcess φ (X ω / t' - μ)).toReal ∂P) :=
    (lintegral_congr_ae (hlt_top.mono fun _ hω ↦ (ENNReal.ofReal_toReal hω.ne).symm)).trans
      (ofReal_integral_eq_lintegral_ofReal hex_int
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  rw [h_lint, ← ENNReal.ofReal_mul ht.le, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg ht.le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left hφZ_le ht.le]

/-- **Weak duality over `InformationTheory.fDiv` balls**: if `f : (0, ∞) → ℝ` is convex with
`f 1 = 0` and `fDiv f Q P ≤ ENNReal.ofReal δ` (with `δ ≥ 0`), then for any loss `X` integrable
with respect to both `P` and `Q`, `∫ X dQ ≤ fDivRisk P (fDivExtension f) δ X`. -/
theorem integral_le_fDivRisk_of_fDiv_le {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfDiv : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ)
    {X : Ω → ℝ} (hX_P : Integrable X P) (hX_Q : Integrable X Q) :
    ((∫ ω, X ω ∂Q : ℝ) : EReal) ≤ fDivRisk P (fDivExtension f) δ X := by
  have hQP : Q ≪ P := by
    by_contra hnot
    rw [InformationTheory.fDiv_of_not_ac f hnot] at hfDiv
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hfDiv)
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  set φ₀ : ℝ → EReal := fun z ↦ fDivExtension f z + (((-a) * (z - 1) : ℝ) : EReal)
  have hφ₀_eq (z : ℝ) : φ₀ z = fDivExtension f z - ((a * (z - 1) : ℝ) : EReal) := by
    simp only [φ₀, sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
  have hφ₀_1 : φ₀ 1 = 0 := by
    dsimp only [φ₀]; rw [fDivExtension_one hf1, sub_self, mul_zero, EReal.coe_zero, add_zero]
  have hφ₀_bot : ∀ z, φ₀ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.mpr ⟨fDivExtension_ne_bot hf z, EReal.coe_ne_bot _⟩
  have hφ₀_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ φ₀ r := by
    rw [hφ₀_eq, EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))]
    rcases hr.eq_or_lt with rfl | hr_pos
    · rw [fDivExtension_zero]; simpa using neg_coe_le_fDivAtZero hf ha
    · rw [fDivExtension_of_pos f hr_pos, EReal.coe_le_coe_iff]; exact ha r hr_pos
  have hφ₀_enn {r : ℝ} (hr : 0 ≤ r) : (φ₀ r).toENNReal = fDivShifted f a r := by
    rw [hφ₀_eq, fDivShifted_eq_toENNReal_fDivExtension_sub hf hf1 ha hr]
  set Z : Ω → ℝ := fun ω ↦ (Q.rnDeriv P ω).toReal
  have hZ_int : Integrable Z P := Measure.integrable_toReal_rnDeriv
  have hZ_one : ∫ ω, Z ω ∂P = 1 := by
    simpa only [Z, smul_eq_mul, mul_one, integral_const, probReal_univ] using
      integral_rnDeriv_smul hQP (f := fun _ : Ω ↦ (1 : ℝ))
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P := by
    simpa only [Z, smul_eq_mul, mul_comm] using (integrable_rnDeriv_smul_iff hQP).mpr hX_Q
  have hXZ_eq : ∫ ω, X ω * Z ω ∂P = ∫ ω, X ω ∂Q := by
    simpa only [Z, smul_eq_mul, mul_comm] using integral_rnDeriv_smul hQP (f := X)
  have hfDiv_eq : InformationTheory.fDiv f Q P = ∫⁻ ω, (φ₀ (Z ω)).toENNReal ∂P := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hQP]
    exact lintegral_congr fun ω ↦ (hφ₀_enn ENNReal.toReal_nonneg).symm
  have hl_ne_top : ∫⁻ ω, (φ₀ (Z ω)).toENNReal ∂P ≠ ⊤ :=
    (hfDiv_eq ▸ hfDiv).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hmeas_φZ : AEMeasurable (fun ω ↦ (φ₀ (Z ω)).toENNReal) P := by
    rw [show (fun ω ↦ (φ₀ (Z ω)).toENNReal) = fun ω ↦ fDivShifted f a (Z ω) from
      funext fun _ ↦ hφ₀_enn ENNReal.toReal_nonneg]
    exact (measurable_fDivShifted hf a).comp_aemeasurable hZ_int.aemeasurable
  have hφZ_top : ∀ᵐ ω ∂P, φ₀ (Z ω) ≠ ⊤ := by
    filter_upwards [ae_lt_top' hmeas_φZ hl_ne_top] with ω hω htop
    rw [htop, EReal.toENNReal_top] at hω; exact (lt_irrefl _) hω
  have hφZ_toReal_int : Integrable (fun ω ↦ (φ₀ (Z ω)).toReal) P := by
    rw [show (fun ω ↦ (φ₀ (Z ω)).toReal) = fun ω ↦ ((φ₀ (Z ω)).toENNReal).toReal from
      funext fun _ ↦ (EReal.toReal_toENNReal (hφ₀_nn ENNReal.toReal_nonneg)).symm]
    exact integrable_toReal_of_lintegral_ne_top hmeas_φZ hl_ne_top
  have hφZ_le : ∫ ω, (φ₀ (Z ω)).toReal ∂P ≤ δ := by
    have heq_ae : (fun ω ↦ ENNReal.ofReal (φ₀ (Z ω)).toReal) =ᵐ[P] fun ω ↦ (φ₀ (Z ω)).toENNReal :=
      hφZ_top.mono fun _ htop ↦ (EReal.toENNReal_of_ne_top htop).symm
    have hof : ENNReal.ofReal (∫ ω, (φ₀ (Z ω)).toReal ∂P) = ∫⁻ ω, (φ₀ (Z ω)).toENNReal ∂P :=
      (ofReal_integral_eq_lintegral_ofReal hφZ_toReal_int
        (ae_of_all _ fun _ ↦ EReal.toReal_nonneg (hφ₀_nn ENNReal.toReal_nonneg))).trans
          (lintegral_congr_ae heq_ae)
    rw [← hfDiv_eq] at hof
    rw [← ENNReal.ofReal_le_ofReal_iff hδ, hof]; exact hfDiv
  calc ((∫ ω, X ω ∂Q : ℝ) : EReal)
      = ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) := by rw [hXZ_eq]
    _ ≤ fDivRisk P φ₀ δ X :=
      integral_mul_le_fDivRisk hφ₀_1 hφ₀_bot δ hX_P hZ_int hXZ_int hZ_one hφZ_top
        hφZ_toReal_int hφZ_le
    _ = fDivRisk P (fDivExtension f) δ X :=
      fDivRisk_add_linear_eq P (fDivExtension f) (-a) δ X

/-- **Characterizing primal--dual optimality (Fenchel-equality form)**: if `(t, μ, Z)` satisfies
unit expectation, `∫ φ(Z).toReal dP = δ`, and Fenchel equality
`Z * (X/t - μ) = φ(Z) + divConjugate φ (X/t - μ)` `P`-a.e., then `Z` attains the dual maximum and
`(t, μ)` attains the primal infimum `fDivRisk P φ δ X`. -/
theorem fDivRisk_eq_dual_of_fenchelEq {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (h1 : φ 1 = 0) (hbot : ∀ z, φ z ≠ ⊥) {δ : ℝ} {X Z : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable Z P) (hXZ : Integrable (fun ω ↦ X ω * Z ω) P)
    (hZ_one : ∫ ω, Z ω ∂P = 1) (hφZ_top : ∀ᵐ ω ∂P, φ (Z ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (Z ω)).toReal) P)
    (hφZ_eq : ∫ ω, (φ (Z ω)).toReal ∂P = δ)
    {t : ℝ} (ht : 0 < t) (μ : ℝ)
    (hψ_top : ∀ᵐ ω ∂P, divConjugate φ (X ω / t - μ) ≠ ⊤)
    (hfeq : ∀ᵐ ω ∂P, ((Z ω * (X ω / t - μ) : ℝ) : EReal) =
      φ (Z ω) + divConjugate φ (X ω / t - μ)) :
    fDivRisk P φ δ X = ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ∧
      fDivRisk P φ δ X = fDivRiskObj P φ δ X t μ := by
  have hψ_toReal : ∀ᵐ ω ∂P, (divConjugate φ (X ω / t - μ)).toReal =
      t⁻¹ * (X ω * Z ω) - μ * Z ω - (φ (Z ω)).toReal := by
    filter_upwards [hφZ_top, hψ_top, hfeq] with ω hω_φ hω_ψ hω_eq
    have hbot_ψ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) (X ω / t - μ)
    rw [← EReal.coe_toReal hω_φ (hbot (Z ω)), ← EReal.coe_toReal hω_ψ hbot_ψ,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at hω_eq
    have heq' : Z ω * (X ω / t - μ) = t⁻¹ * (X ω * Z ω) - μ * Z ω := by field_simp [ht.ne']
    linarith
  have hi_1 : Integrable (fun ω ↦ t⁻¹ * (X ω * Z ω)) P := hXZ.const_mul t⁻¹
  have hi_2 : Integrable (fun ω ↦ μ * Z ω) P := hZ.const_mul μ
  have hi_12 : Integrable (fun ω ↦ t⁻¹ * (X ω * Z ω) - μ * Z ω) P := hi_1.sub hi_2
  have hψ_int : Integrable (fun ω ↦ (divConjugate φ (X ω / t - μ)).toReal) P :=
    (hi_12.sub hφZ_int).congr (hψ_toReal.mono fun _ h ↦ h.symm)
  have hobj_eq : fDivRiskObj P φ δ X t μ = ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) := by
    rw [fDivRiskObj_eq_mul_add_integral h1 δ hX ht μ hψ_top hψ_int, EReal.coe_eq_coe_iff,
      integral_congr_ae hψ_toReal, integral_sub hi_12 hφZ_int, integral_sub hi_1 hi_2,
      integral_const_mul, integral_const_mul, hZ_one, hφZ_eq, mul_one]
    field_simp [ht.ne']; ring
  have hle_risk : ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ X :=
    integral_mul_le_fDivRisk h1 hbot δ hX hZ hXZ hZ_one hφZ_top hφZ_int hφZ_eq.le
  have hrisk_le : fDivRisk P φ δ X ≤ fDivRiskObj P φ δ X t μ :=
    fDivRisk_le_obj P φ δ X ht μ
  exact ⟨le_antisymm (hrisk_le.trans_eq hobj_eq) hle_risk,
    le_antisymm hrisk_le (hobj_eq.symm ▸ hle_risk)⟩

/-- **Characterizing optimality via conjugate subgradients**: when `φ` is convex, lower
semicontinuous, never `⊥` with `φ 1 = 0`, and `Z ω ∈ ∂ψ(X ω / t - μ)` `P`-a.e. together with
`∫ φ(Z).toReal dP = δ`, primal--dual optimality holds. -/
theorem fDivRisk_eq_dual_of_mem_subdifferential {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} {X Z : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable Z P) (hXZ : Integrable (fun ω ↦ X ω * Z ω) P)
    (hZ_one : ∫ ω, Z ω ∂P = 1) (hφZ_top : ∀ᵐ ω ∂P, φ (Z ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (Z ω)).toReal) P)
    (hφZ_eq : ∫ ω, (φ (Z ω)).toReal ∂P = δ)
    {t : ℝ} (ht : 0 < t) (μ : ℝ)
    (hsub : ∀ᵐ ω ∂P, Z ω ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (divConjugate φ) (X ω / t - μ)) :
    fDivRisk P φ δ X = ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ∧
      fDivRisk P φ δ X = fDivRiskObj P φ δ X t μ := by
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      have hmul : ℓ x = x * ℓ 1 := by simpa only [smul_eq_mul, mul_one] using ℓ.map_smul x (1 : ℝ)
      exact hmul.symm⟩
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot
  have hψ_top : ∀ᵐ ω ∂P, divConjugate φ (X ω / t - μ) ≠ ⊤ :=
    hsub.mono fun _ hω ↦ TauCeti.ne_top_of_mem_subdifferential (LinearMap.mul ℝ ℝ) hω
  have hfeq : ∀ᵐ ω ∂P, ((Z ω * (X ω / t - μ) : ℝ) : EReal) =
      φ (Z ω) + divConjugate φ (X ω / t - μ) := by
    filter_upwards [hsub] with ω hω
    have heq := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (B := LinearMap.mul ℝ ℝ) (f := divConjugate φ)).mp hω
    have hflip : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (divConjugate φ) (Z ω) = φ (Z ω) := by
      have hmul_flip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
        LinearMap.ext₂ fun _ _ ↦ mul_comm _ _
      rw [← hmul_flip]
      exact congrFun (by simpa only [divConjugate_def] using hbiconj) (Z ω)
    rw [hflip, add_comm] at heq
    have hm : (((LinearMap.mul ℝ ℝ) (X ω / t - μ) (Z ω) : ℝ) : EReal) =
        ((Z ω * (X ω / t - μ) : ℝ) : EReal) :=
      congrArg (fun r : ℝ ↦ (r : EReal)) (mul_comm _ _)
    exact (heq.trans hm).symm
  exact fDivRisk_eq_dual_of_fenchelEq h1 hbot hX hZ hXZ hZ_one hφZ_top hφZ_int hφZ_eq ht μ
    hψ_top hfeq

end WeakDualityAndCharacterizingEq

/-! ### Expected Shortfall ($\mathrm{CVaR}_\alpha$) domination -/

section CVaRDomination

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Spectral CVaR domination bound**: if `α ∈ (0, 1)` and
`α * φ 0 + (1 - α) * φ (1 - α)⁻¹ ≤ δ`, then for every integrable loss `X` on `(Ω, P)`,
`rvExpectedShortfall P α X ≤ fDivRisk P φ δ X`. -/
theorem rvExpectedShortfall_le_fDivRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (h1 : φ 1 = 0) (hbot : ∀ z, φ z ≠ ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {δ : ℝ}
    (hcond : (α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≤ (δ : EReal))
    {X : Ω → ℝ} (hX : Integrable X P) :
    ((rvExpectedShortfall P α X : ℝ) : EReal) ≤ fDivRisk P φ δ X := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hφ0_top : φ 0 ≠ ⊤ := fun h0 ↦ by
    have h2 : ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≠ ⊥ := coe_mul_ne_bot h1α_pos.le (hbot _)
    rw [h0, EReal.coe_mul_top_of_pos hα.1, EReal.top_add_of_ne_bot h2] at hcond
    exact EReal.coe_ne_top δ (top_le_iff.mp hcond)
  have hφ1_top : φ (1 - α)⁻¹ ≠ ⊤ := fun h1top ↦ by
    have h0' : (α : EReal) * φ 0 ≠ ⊥ := coe_mul_ne_bot hα.1.le (hbot 0)
    rw [h1top, EReal.coe_mul_top_of_pos h1α_pos, EReal.add_top_of_ne_bot h0'] at hcond
    exact EReal.coe_ne_top δ (top_le_iff.mp hcond)
  set a₀ := (φ 0).toReal
  set a₁ := (φ (1 - α)⁻¹).toReal
  have ha₀ : φ 0 = (a₀ : EReal) := (EReal.coe_toReal hφ0_top (hbot 0)).symm
  have ha₁ : φ (1 - α)⁻¹ = (a₁ : EReal) := (EReal.coe_toReal hφ1_top (hbot _)).symm
  rw [ha₀, ha₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcond
  set c := (1 - α) * (a₁ - a₀)
  have hpt_conj (y r : ℝ) (hr : divConjugate φ y = (r : EReal)) :
      c + (1 - α)⁻¹ * max (y - c) 0 ≤ δ + r := by
    have h0 := sub_le_divConjugate φ 0 y
    have h1_sub := sub_le_divConjugate φ (1 - α)⁻¹ y
    rw [ha₀, hr, zero_mul, EReal.coe_zero, zero_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h0
    rw [ha₁, hr, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1_sub
    rcases le_or_gt y c with hyc | hcy
    · rw [max_eq_right (sub_nonpos.mpr hyc), mul_zero, add_zero]; dsimp only [c]; linarith
    · rw [max_eq_left (sub_pos.mpr hcy).le]
      have hid : c + (1 - α)⁻¹ * (y - c) = (1 - α)⁻¹ * y - a₁ + (α * a₀ + (1 - α) * a₁) := by
        dsimp only [c]; field_simp [h1α_pos.ne']; ring
      linarith
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hId : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hcall_int (u : ℝ) : Integrable (fun ω ↦ max (X ω - u) 0) P := by
    have h0 : Integrable (fun y : ℝ ↦ max (y - u) 0) (P.map X) := by
      simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hId u
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hX.aemeasurable).mp h0
  rw [fDivRisk_def]
  refine le_iInf fun t ↦ le_iInf fun μ ↦ ?_
  set t' := t.val
  have ht : 0 < t' := t.property
  rw [fDivRiskObj_of_integrable φ δ hX]
  by_cases htop : ∫⁻ ω, divConjugateExcess φ (X ω / t' - μ) ∂P = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne', EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hmeas : AEMeasurable (fun ω ↦ divConjugateExcess φ (X ω / t' - μ)) P :=
    (measurable_divConjugateExcess φ).comp_aemeasurable
      ((hX.aemeasurable.div_const t').sub_const μ)
  have hlt_top : ∀ᵐ ω ∂P, divConjugateExcess φ (X ω / t' - μ) < ⊤ := ae_lt_top' hmeas htop
  have hex_int : Integrable (fun ω ↦ (divConjugateExcess φ (X ω / t' - μ)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hmeas htop
  set u := t' * (μ + c)
  have hES_le : rvExpectedShortfall P α X ≤ u + (1 - α)⁻¹ * ∫ ω, max (X ω - u) 0 ∂P := by
    rw [rvExpectedShortfall_apply]
    refine (expectedShortfall_le_rockafellarUryasevObj hId hα u).trans_eq ?_
    rw [rockafellarUryasevObj_apply, integral_map hX.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have h_ae : ∀ᵐ ω ∂P, u + (1 - α)⁻¹ * max (X ω - u) 0 ≤
      X ω + t' * δ + t' * (divConjugateExcess φ (X ω / t' - μ)).toReal := by
    filter_upwards [hlt_top] with ω hω
    have hconj_top : divConjugate φ (X ω / t' - μ) ≠ ⊤ := fun h ↦ by
      rw [divConjugateExcess_eq_top h] at hω; exact (lt_irrefl _) hω
    have hconj_bot : divConjugate φ (X ω / t' - μ) ≠ ⊥ :=
      divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) (X ω / t' - μ)
    set r := (divConjugate φ (X ω / t' - μ)).toReal
    have hr : divConjugate φ (X ω / t' - μ) = (r : EReal) :=
      (EReal.coe_toReal hconj_top hconj_bot).symm
    have h1' := mul_le_mul_of_nonneg_left (hpt_conj (X ω / t' - μ) r hr) ht.le
    have hmax : t' * max (X ω / t' - μ - c) 0 = max (X ω - u) 0 := by
      rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
      congr 1; dsimp only [u]; field_simp [ht.ne']; ring
    have hex_eq : (divConjugateExcess φ (X ω / t' - μ)).toReal = r - (X ω / t' - μ) := by
      rw [divConjugateExcess_eq_ofReal hr, ENNReal.toReal_ofReal (sub_nonneg.mpr
        (EReal.coe_le_coe_iff.mp (hr ▸ id_le_divConjugate h1 _)))]
    rw [hex_eq]
    have hleft : u + (1 - α)⁻¹ * max (X ω - u) 0 =
        t' * μ + t' * (c + (1 - α)⁻¹ * max (X ω / t' - μ - c) 0) := by
      rw [← hmax]; dsimp only [u]; ring
    have hright : X ω + t' * δ + t' * (r - (X ω / t' - μ)) = t' * μ + t' * (δ + r) := by
      field_simp [ht.ne']; ring
    linarith [h1', hleft, hright]
  have hi_l2 : Integrable (fun ω ↦ (1 - α)⁻¹ * max (X ω - u) 0) P :=
    (hcall_int u).const_mul (1 - α)⁻¹
  have hi_r12 : Integrable (fun ω ↦ X ω + t' * δ) P := hX.add (integrable_const (t' * δ))
  have hi_r3 : Integrable (fun ω ↦ t' * (divConjugateExcess φ (X ω / t' - μ)).toReal) P :=
    hex_int.const_mul t'
  have hint_le : ∫ ω, (u + (1 - α)⁻¹ * max (X ω - u) 0) ∂P ≤
      ∫ ω, (X ω + t' * δ + t' * (divConjugateExcess φ (X ω / t' - μ)).toReal) ∂P :=
    integral_mono_ae ((integrable_const u).add hi_l2) (hi_r12.add hi_r3) h_ae
  rw [integral_add (integrable_const u) hi_l2, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_add hi_r12 hi_r3, integral_add hX (integrable_const (t' * δ)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
  have h_lint : ∫⁻ ω, divConjugateExcess φ (X ω / t' - μ) ∂P =
      ENNReal.ofReal (∫ ω, (divConjugateExcess φ (X ω / t' - μ)).toReal ∂P) := by
    refine (lintegral_congr_ae (hlt_top.mono fun ω hω ↦ (ENNReal.ofReal_toReal hω.ne).symm)).trans
      ?_
    exact (ofReal_integral_eq_lintegral_ofReal hex_int
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).symm
  rw [h_lint, ← ENNReal.ofReal_mul ht.le, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg ht.le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hES_le.trans hint_le

end CVaRDomination

end ProbabilityTheory
