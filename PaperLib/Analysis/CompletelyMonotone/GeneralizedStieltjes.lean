/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Generalized Stieltjes Functions, Slit-Plane Extensions, and Scaling

This module develops the theory of generalized Stieltjes functions $\mathcal{S}_\lambda$ of order
$\lambda > 0$ on $(0, \infty)$, defined by representations
\[
  f(t) = c + \int_{[0, \infty)} \frac{\mathrm{d}\mu(x)}{(t + x)^\lambda} \qquad (t > 0),
\]
where $c \ge 0$ and $\mu$ is a Borel measure on $[0, \infty)$ satisfying the sharp weighted
integrability condition $\int_{[0, \infty)} (1 + x)^{-\lambda} \, \mathrm{d}\mu(x) < \infty$.
We establish equivalence of $\mathcal{S}_1$ with the classical Stieltjes class $\mathcal{S}$,
construct the holomorphic extension to the slit plane $\mathbb{C} \setminus (-\infty, 0]$, prove
complete monotonicity on $(0, \infty)$ and differentiation into $\mathcal{S}_{\lambda + 1}$, prove
the order-raising inclusion $\mathcal{S}_\lambda \subseteq \mathcal{S}_{\lambda + 1}$ (in
particular $\mathcal{S} \subseteq \mathcal{S}_2$), show that derivatives of complete Bernstein
functions belong to $\mathcal{S}_2$, establish positive scaling invariance across $\mathcal{S}$,
$\mathcal{CBF}$, and $\mathcal{BF}$, and separate $\mathcal{S}_2$ strictly from $\mathcal{S}$ via
$t \mapsto (t + 1)^{-2}$.

## Main declarations

* `CompletelyMonotone.genStieltjesWeight`, `CompletelyMonotone.RepresentsGenStieltjes`,
  `CompletelyMonotone.IsGenStieltjesFunction`: the weight $x \mapsto ((1 + x)^\lambda)^{-1}$, the
  representation predicate, and the class $\mathcal{S}_\lambda$.
* `CompletelyMonotone.measurable_genStieltjesWeight`,
  `CompletelyMonotone.genStieltjesWeight_one_eq_stieltjesWeight`,
  `CompletelyMonotone.integrable_genStieltjesKernel_of_integrable_weight`,
  `CompletelyMonotone.isGenStieltjesFunction_const`,
  `CompletelyMonotone.isGenStieltjesFunction_inv_add_rpow`,
  `CompletelyMonotone.isGenStieltjesFunction_one_iff_isStieltjesFunction`: weight calculus, basic
  examples, and equivalence $\mathcal{S}_1 = \mathcal{S}$.
* `CompletelyMonotone.genStieltjesExtension`,
  `CompletelyMonotone.hasDerivAt_genStieltjesExtension`,
  `CompletelyMonotone.analyticOnNhd_genStieltjesExtension`,
  `CompletelyMonotone.genStieltjesExtension_ofReal`,
  `CompletelyMonotone.IsGenStieltjesFunction.exists_analyticOnNhd_slitPlane`,
  `CompletelyMonotone.IsGenStieltjesFunction.isCompletelyMonotoneOnIoi`,
  `CompletelyMonotone.IsGenStieltjesFunction.deriv_neg_div_isGenStieltjesFunction`: holomorphic
  slit-plane extension, complete monotonicity on $(0, \infty)$, and differentiation into
  $\mathcal{S}_{\lambda + 1}$.
* `CompletelyMonotone.IsGenStieltjesFunction.add_one`,
  `TauCeti.IsStieltjesFunction.isGenStieltjesFunction_two`,
  `TauCeti.IsCompleteBernsteinFunction.deriv_isGenStieltjesFunction_two`: order-raising inclusions
  $\mathcal{S}_\lambda \subseteq \mathcal{S}_{\lambda + 1}$ and $\mathcal{S} \subseteq
  \mathcal{S}_2$, and $f' \in \mathcal{S}_2$ for $f \in \mathcal{CBF}$.
* `TauCeti.IsStieltjesFunction.comp_const_mul`,
  `TauCeti.IsCompleteBernsteinFunction.comp_const_mul`,
  `TauCeti.IsBernsteinFunction.comp_const_mul`: scaling invariance of Stieltjes, complete
  Bernstein, and Bernstein functions.
* `CompletelyMonotone.isGenStieltjesFunction_two_inv_add_one_sq`,
  `CompletelyMonotone.not_isStieltjesFunction_inv_add_one_sq`,
  `CompletelyMonotone.exists_isGenStieltjesFunction_two_and_not_isStieltjesFunction`: strictness
  of $\mathcal{S} \subsetneq \mathcal{S}_2$.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal
open TauCeti

namespace CompletelyMonotone

/-! ### Generalized Stieltjes weight and kernel integrability -/

/-- The weight $x \mapsto ((1 + x)^\lambda)^{-1}$ controlling a generalized Stieltjes representing
measure of order $\lambda$. -/
@[expose] def genStieltjesWeight (lam : ℝ) (x : ℝ≥0) : ℝ := ((1 + (x : ℝ)) ^ lam)⁻¹

/-- Definitional unfolding of `genStieltjesWeight`. -/
theorem genStieltjesWeight_def (lam : ℝ) :
    genStieltjesWeight lam = fun x : ℝ≥0 ↦ ((1 + (x : ℝ)) ^ lam)⁻¹ := by rfl

@[simp, grind =]
theorem genStieltjesWeight_apply (lam : ℝ) (x : ℝ≥0) :
    genStieltjesWeight lam x = ((1 + (x : ℝ)) ^ lam)⁻¹ := by rfl

/-- The generalized Stieltjes weight is Borel-measurable on `ℝ≥0`. -/
@[fun_prop]
theorem measurable_genStieltjesWeight (lam : ℝ) : Measurable (genStieltjesWeight lam) := by
  rw [genStieltjesWeight_def]
  fun_prop

/-- At order $\lambda = 1$, the generalized Stieltjes weight coincides with `stieltjesWeight`. -/
theorem genStieltjesWeight_one_eq_stieltjesWeight : genStieltjesWeight 1 = stieltjesWeight := by
  ext x
  simp

/-- The generalized Stieltjes weight is strictly positive everywhere on `ℝ≥0`. -/
theorem genStieltjesWeight_pos (lam : ℝ) (x : ℝ≥0) : 0 < genStieltjesWeight lam x := by
  rw [genStieltjesWeight_apply]
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) lam)

/-- The generalized Stieltjes weight is antitone in the order $\lambda$ because $1 + x \ge 1$. -/
theorem genStieltjesWeight_anti {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (x : ℝ≥0) :
    genStieltjesWeight lam₂ x ≤ genStieltjesWeight lam₁ x := by
  rw [genStieltjesWeight_apply, genStieltjesWeight_apply]
  refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) lam₁) ?_
  exact Real.rpow_le_rpow_of_exponent_le (by simp) h

/-- Integrability of `genStieltjesWeight` is preserved when increasing the order $\lambda$. -/
theorem integrable_genStieltjesWeight_of_le {lam₁ lam₂ : ℝ} {μ : Measure ℝ≥0} (h : lam₁ ≤ lam₂)
    (hμ : Integrable (genStieltjesWeight lam₁) μ) : Integrable (genStieltjesWeight lam₂) μ := by
  refine hμ.mono' (measurable_genStieltjesWeight lam₂).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (genStieltjesWeight_pos lam₂ x).le]
  exact genStieltjesWeight_anti h x

private lemma inv_add_rpow_le_mul_genStieltjesWeight (lam : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ≥0) :
    ((t + (x : ℝ)) ^ lam)⁻¹ ≤
      max (((min 1 t) ^ lam)⁻¹) (((max 1 t) ^ lam)⁻¹) * genStieltjesWeight lam x := by
  have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
  have h1x : 0 < 1 + (x : ℝ) := by positivity
  have hm : 0 < min 1 t := lt_min one_pos ht
  have hM : 0 < max 1 t := lt_of_lt_of_le one_pos (le_max_left 1 t)
  have hlo : min 1 t * (1 + (x : ℝ)) ≤ t + (x : ℝ) := by
    nlinarith [min_le_left 1 t, min_le_right 1 t, mul_le_mul_of_nonneg_right (min_le_left 1 t) hx]
  have hhi : t + (x : ℝ) ≤ max 1 t * (1 + (x : ℝ)) := by
    nlinarith [le_max_left 1 t, le_max_right 1 t, mul_le_mul_of_nonneg_right (le_max_left 1 t) hx]
  rw [genStieltjesWeight_apply]
  rcases le_or_gt 0 lam with hlam | hlam
  · have hrpow : (min 1 t) ^ lam * (1 + (x : ℝ)) ^ lam ≤ (t + (x : ℝ)) ^ lam := by
      rw [← Real.mul_rpow hm.le h1x.le]
      exact Real.rpow_le_rpow (by positivity) hlo hlam
    have hinv : ((t + (x : ℝ)) ^ lam)⁻¹ ≤ ((min 1 t) ^ lam)⁻¹ * ((1 + (x : ℝ)) ^ lam)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hrpow
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hneg : 0 ≤ -lam := by linarith
    have hrpow : (t + (x : ℝ)) ^ (-lam) ≤ (max 1 t) ^ (-lam) * (1 + (x : ℝ)) ^ (-lam) := by
      rw [← Real.mul_rpow hM.le h1x.le]
      exact Real.rpow_le_rpow (by positivity) hhi hneg
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hM.le, Real.rpow_neg h1x.le] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Whenever `genStieltjesWeight lam` is $\mu$-integrable, the generalized Stieltjes kernel
$x \mapsto ((t + x)^\lambda)^{-1}$ is $\mu$-integrable at every parameter $t > 0$. -/
theorem integrable_genStieltjesKernel_of_integrable_weight {lam : ℝ} {μ : Measure ℝ≥0}
    (hμ : Integrable (genStieltjesWeight lam) μ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 ↦ ((t + (x : ℝ)) ^ lam)⁻¹) μ := by
  have hmeas : Measurable (fun x : ℝ≥0 ↦ ((t + (x : ℝ)) ^ lam)⁻¹) := by fun_prop
  refine (hμ.const_mul (max (((min 1 t) ^ lam)⁻¹) (((max 1 t) ^ lam)⁻¹))).mono'
    hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) lam))]
  exact inv_add_rpow_le_mul_genStieltjesWeight lam ht x

/-! ### Generalized Stieltjes representations and the class $\mathcal{S}_\lambda$ -/

/-- A Borel measure $\mu$ on `ℝ≥0` and a constant $c \ge 0$ represent $f \colon \mathbb{R} \to
\mathbb{R}$ as a generalized Stieltjes function of order $\lambda$ if $\lambda > 0$,
`genStieltjesWeight lam` is $\mu$-integrable, and
$f(t) = c + \int ((t + x)^\lambda)^{-1} \, \mathrm{d}\mu(x)$ for all $t > 0$. -/
def RepresentsGenStieltjes (lam : ℝ) (μ : Measure ℝ≥0) (c : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  0 < lam ∧ Integrable (genStieltjesWeight lam) μ ∧
    ∀ t : ℝ, 0 < t → f t = (c : ℝ) + ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ

/-- Definitional unfolding of `RepresentsGenStieltjes`. -/
theorem representsGenStieltjes_def (lam : ℝ) (μ : Measure ℝ≥0) (c : ℝ≥0) (f : ℝ → ℝ) :
    RepresentsGenStieltjes lam μ c f ↔
      0 < lam ∧ Integrable (genStieltjesWeight lam) μ ∧
        ∀ t : ℝ, 0 < t → f t = (c : ℝ) + ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ := by rfl

@[simp, grind =]
theorem representsGenStieltjes_iff {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0} {f : ℝ → ℝ} :
    RepresentsGenStieltjes lam μ c f ↔
      0 < lam ∧ Integrable (genStieltjesWeight lam) μ ∧
        ∀ t : ℝ, 0 < t → f t = (c : ℝ) + ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ := by rfl

namespace RepresentsGenStieltjes

variable {lam : ℝ} {μ ν : Measure ℝ≥0} {c c₁ c₂ : ℝ≥0} {f g : ℝ → ℝ}

/-- The order $\lambda$ of a generalized Stieltjes representation is strictly positive. -/
theorem lam_pos (h : RepresentsGenStieltjes lam μ c f) : 0 < lam := h.1

/-- The generalized Stieltjes weight is integrable against a representing measure. -/
theorem integrable_weight (h : RepresentsGenStieltjes lam μ c f) :
    Integrable (genStieltjesWeight lam) μ := h.2.1

/-- Pointwise evaluation of a generalized Stieltjes representation on $(0, \infty)$. -/
theorem eq_const_add_integral (h : RepresentsGenStieltjes lam μ c f) {t : ℝ} (ht : 0 < t) :
    f t = (c : ℝ) + ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ := h.2.2 t ht

/-- A represented generalized Stieltjes function is nonnegative on $(0, \infty)$. -/
theorem nonneg (h : RepresentsGenStieltjes lam μ c f) {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  rw [h.eq_const_add_integral ht]
  exact add_nonneg c.coe_nonneg
    (integral_nonneg fun x ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) lam))

/-- A generalized Stieltjes representation depends only on values of $f$ on $(0, \infty)$. -/
theorem congr (h : RepresentsGenStieltjes lam μ c f) (hfg : EqOn g f (Ioi 0)) :
    RepresentsGenStieltjes lam μ c g :=
  ⟨h.lam_pos, h.integrable_weight, fun _ ht ↦ (hfg ht).trans (h.eq_const_add_integral ht)⟩

/-- Pointwise sums of generalized Stieltjes representations of the same order $\lambda$. -/
theorem add (hf : RepresentsGenStieltjes lam μ c₁ f) (hg : RepresentsGenStieltjes lam ν c₂ g) :
    RepresentsGenStieltjes lam (μ + ν) (c₁ + c₂) (f + g) := by
  refine ⟨hf.lam_pos, hf.integrable_weight.add_measure hg.integrable_weight, fun t ht ↦ ?_⟩
  have h1 := integrable_genStieltjesKernel_of_integrable_weight hf.integrable_weight ht
  have h2 := integrable_genStieltjesKernel_of_integrable_weight hg.integrable_weight ht
  rw [Pi.add_apply, hf.eq_const_add_integral ht, hg.eq_const_add_integral ht,
    integral_add_measure h1 h2]
  push_cast; ring

/-- Nonnegative scalar multiples of generalized Stieltjes representations. -/
theorem smul (h : RepresentsGenStieltjes lam μ c f) {r : ℝ} (hr : 0 ≤ r) :
    RepresentsGenStieltjes lam (ENNReal.ofReal r • μ) (r.toNNReal * c) (r • f) := by
  refine ⟨h.lam_pos, h.integrable_weight.smul_measure ENNReal.ofReal_ne_top, fun t ht ↦ ?_⟩
  rw [Pi.smul_apply, h.eq_const_add_integral ht, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal hr, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal r hr]
  ring

/-- Positive argument scaling $t \mapsto f(d t)$ ($d > 0$) of a generalized Stieltjes
representation of order $\lambda$. -/
theorem comp_const_mul (h : RepresentsGenStieltjes lam μ c f) {d : ℝ} (hd : 0 < d) :
    RepresentsGenStieltjes lam
      (ENNReal.ofReal ((d ^ lam)⁻¹) • μ.map (fun x : ℝ≥0 ↦ d.toNNReal⁻¹ * x))
      c (fun t ↦ f (d * t)) := by
  have hd_coe : (d.toNNReal : ℝ) = d := Real.coe_toNNReal d hd.le
  have hmap_meas : Measurable (fun x : ℝ≥0 ↦ d.toNNReal⁻¹ * x) := by fun_prop
  have hweight_eq : ∀ x : ℝ≥0,
      genStieltjesWeight lam (d.toNNReal⁻¹ * x) = d ^ lam * ((d + (x : ℝ)) ^ lam)⁻¹ := by
    intro x
    have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
    have hdx : 1 + ((d.toNNReal⁻¹ * x : ℝ≥0) : ℝ) = d⁻¹ * (d + (x : ℝ)) := by
      push_cast; rw [hd_coe]; field_simp [hd.ne']
    rw [genStieltjesWeight_apply, hdx, Real.mul_rpow (inv_nonneg.mpr hd.le) (by positivity),
      Real.inv_rpow hd.le, mul_inv, inv_inv]
  have hint_map :
      Integrable (genStieltjesWeight lam) (μ.map (fun x : ℝ≥0 ↦ d.toNNReal⁻¹ * x)) := by
    rw [integrable_map_measure (measurable_genStieltjesWeight lam).aestronglyMeasurable
      hmap_meas.aemeasurable]
    refine ((integrable_genStieltjesKernel_of_integrable_weight
      h.integrable_weight hd).const_mul (d ^ lam)).congr (.of_forall fun x ↦ ?_)
    exact (hweight_eq x).symm
  refine ⟨h.lam_pos, hint_map.smul_measure ENNReal.ofReal_ne_top, fun t ht ↦ ?_⟩
  have hdt : 0 < d * t := mul_pos hd ht
  have hk_meas : Measurable (fun x : ℝ≥0 ↦ ((t + (x : ℝ)) ^ lam)⁻¹) := by fun_prop
  dsimp only
  rw [h.eq_const_add_integral hdt, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.rpow_pos_of_pos hd lam).le),
    integral_map hmap_meas.aemeasurable hk_meas.aestronglyMeasurable, smul_eq_mul,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
  have hsplit : d * t + (x : ℝ) = d * (t + ((d.toNNReal⁻¹ * x : ℝ≥0) : ℝ)) := by
    push_cast; rw [hd_coe]; field_simp [hd.ne']
  rw [hsplit, Real.mul_rpow hd.le (by positivity), mul_inv]

end RepresentsGenStieltjes

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ belongs to the generalized Stieltjes class
$\mathcal{S}_\lambda$ of order $\lambda$ if it admits a `RepresentsGenStieltjes lam`
representation on $(0, \infty)$. -/
def IsGenStieltjesFunction (lam : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ≥0, ∃ μ : Measure ℝ≥0, RepresentsGenStieltjes lam μ c f

/-- Definitional unfolding of `IsGenStieltjesFunction`. -/
theorem isGenStieltjesFunction_def (lam : ℝ) (f : ℝ → ℝ) :
    IsGenStieltjesFunction lam f ↔
      ∃ c : ℝ≥0, ∃ μ : Measure ℝ≥0, RepresentsGenStieltjes lam μ c f := by rfl

@[simp, grind =]
theorem isGenStieltjesFunction_iff {lam : ℝ} {f : ℝ → ℝ} :
    IsGenStieltjesFunction lam f ↔
      ∃ c : ℝ≥0, ∃ μ : Measure ℝ≥0, RepresentsGenStieltjes lam μ c f := by rfl

namespace IsGenStieltjesFunction

variable {lam : ℝ} {f g : ℝ → ℝ}

/-- Every generalized Stieltjes function of order $\lambda$ has $\lambda > 0$. -/
theorem lam_pos (hf : IsGenStieltjesFunction lam f) : 0 < lam := by
  obtain ⟨_, _, h⟩ := hf
  exact h.lam_pos

/-- Membership in $\mathcal{S}_\lambda$ depends only on values on $(0, \infty)$. -/
theorem congr (hf : IsGenStieltjesFunction lam f) (hfg : EqOn g f (Ioi 0)) :
    IsGenStieltjesFunction lam g := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨c, μ, h.congr hfg⟩

/-- Generalized Stieltjes functions of order $\lambda$ are closed under addition. -/
theorem add (hf : IsGenStieltjesFunction lam f) (hg : IsGenStieltjesFunction lam g) :
    IsGenStieltjesFunction lam (f + g) := by
  obtain ⟨c₁, μ, h₁⟩ := hf
  obtain ⟨c₂, ν, h₂⟩ := hg
  exact ⟨c₁ + c₂, μ + ν, h₁.add h₂⟩

/-- Generalized Stieltjes functions of order $\lambda$ are closed under nonnegative scalar
multiplication. -/
theorem smul (hf : IsGenStieltjesFunction lam f) {r : ℝ} (hr : 0 ≤ r) :
    IsGenStieltjesFunction lam (r • f) := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨r.toNNReal * c, ENNReal.ofReal r • μ, h.smul hr⟩

/-- Generalized Stieltjes functions are nonnegative on $(0, \infty)$. -/
@[grind =>]
theorem nonneg (hf : IsGenStieltjesFunction lam f) {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  obtain ⟨_, _, h⟩ := hf
  exact h.nonneg ht

/-- Generalized Stieltjes functions of order $\lambda$ are closed under positive scaling
$t \mapsto f(d t)$ ($d > 0$). -/
theorem comp_const_mul (hf : IsGenStieltjesFunction lam f) {d : ℝ} (hd : 0 < d) :
    IsGenStieltjesFunction lam (fun t ↦ f (d * t)) := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨c, _, h.comp_const_mul hd⟩

end IsGenStieltjesFunction

/-- Every nonnegative constant belongs to $\mathcal{S}_\lambda$ for every $\lambda > 0$. -/
theorem isGenStieltjesFunction_const {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    IsGenStieltjesFunction lam (fun _ ↦ c) := by
  refine ⟨c.toNNReal, 0, hlam, integrable_zero_measure, fun _ _ ↦ ?_⟩
  simp [Real.coe_toNNReal c hc]

/-- For $\lambda > 0$ and $x \ge 0$, the shifted power kernel $t \mapsto ((t + x)^\lambda)^{-1}$
belongs to $\mathcal{S}_\lambda$, represented by the Dirac mass at $x$. -/
theorem isGenStieltjesFunction_inv_add_rpow {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    IsGenStieltjesFunction lam (fun t ↦ ((t + x) ^ lam)⁻¹) := by
  refine ⟨0, Measure.dirac x.toNNReal, hlam, integrable_dirac (by simp), fun _ _ ↦ ?_⟩
  simp [Real.coe_toNNReal x hx]

/-- At order $\lambda = 1$, generalized Stieltjes functions coincide with classical Stieltjes
functions ($\mathcal{S}_1 = \mathcal{S}$): an atom at $0$ in $\mathcal{S}_1$ corresponds to the
singular $a / t$ coefficient in $\mathcal{S}$. -/
theorem isGenStieltjesFunction_one_iff_isStieltjesFunction {f : ℝ → ℝ} :
    IsGenStieltjesFunction 1 f ↔ IsStieltjesFunction f := by
  constructor
  · rintro ⟨c, ν, _, hν_int, hν_eq⟩
    have hst : Integrable stieltjesWeight ν := by
      rwa [← genStieltjesWeight_one_eq_stieltjesWeight]
    have hzero_lt_top : ν {0} < (⊤ : ℝ≥0∞) := by
      have hsub : ({(0 : ℝ≥0)} : Set ℝ≥0) ⊆ {x | (1 : ℝ) ≤ stieltjesWeight x} := by
        rintro x rfl
        simp [stieltjesWeight_apply]
      exact (measure_mono hsub).trans_lt (hst.measure_ge_lt_top one_pos)
    let a : ℝ≥0 := (ν {0}).toNNReal
    let μ : Measure ℝ≥0 := ν.restrict {(0 : ℝ≥0)}ᶜ
    have hμ0 : μ {0} = 0 := by simp [μ]
    have hν_decomp : ν = (a : ℝ≥0∞) • Measure.dirac 0 + μ := by
      have h0 : ν.restrict {(0 : ℝ≥0)} = (a : ℝ≥0∞) • Measure.dirac 0 := by
        ext s hs
        rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
          ENNReal.coe_toNNReal hzero_lt_top.ne]
        by_cases hmem : (0 : ℝ≥0) ∈ s <;> simp [hmem]
      simpa [h0, μ] using (Measure.restrict_add_restrict_compl (μ := ν)
        (measurableSet_singleton (0 : ℝ≥0))).symm
    rw [isStieltjesFunction_iff]
    refine ⟨a, c, μ, representsStieltjes_iff.mpr ⟨hμ0, hst.restrict, fun t ht ↦ ?_⟩⟩
    have hdirac_int : Integrable stieltjesWeight ((a : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    rw [hν_eq t ht, hν_decomp]
    simp only [Real.rpow_one]
    rw [integral_add_measure (integrable_inv_add hdirac_int ht)
      (integrable_inv_add hst.restrict ht), integral_smul_measure, integral_dirac]
    simp only [ENNReal.coe_toReal, NNReal.coe_zero, add_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  · rw [isStieltjesFunction_iff]
    rintro ⟨a, b, μ, hμ⟩
    have hμ_iff := representsStieltjes_iff.mp hμ
    let ν : Measure ℝ≥0 := (a : ℝ≥0∞) • Measure.dirac 0 + μ
    have hdirac_int : Integrable stieltjesWeight ((a : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hν_int : Integrable (genStieltjesWeight 1) ν := by
      rw [genStieltjesWeight_one_eq_stieltjesWeight]
      exact hdirac_int.add_measure hμ_iff.2.1
    refine ⟨b, ν, one_pos, hν_int, fun t ht ↦ ?_⟩
    rw [hμ_iff.2.2 t ht]
    simp only [Real.rpow_one]
    rw [integral_add_measure (integrable_inv_add hdirac_int ht)
      (integrable_inv_add hμ_iff.2.1 ht), integral_smul_measure, integral_dirac]
    simp only [ENNReal.coe_toReal, NNReal.coe_zero, add_zero, smul_eq_mul, div_eq_mul_inv]
    ring

/-! ### Holomorphic slit-plane extension, complete monotonicity, and derivatives -/

/-- The canonical complex extension of generalized Stieltjes representing data to the slit plane
$\mathbb{C} \setminus (-\infty, 0]$:
$z \mapsto c + \int_{[0, \infty)} (z + x)^{-\lambda} \, \mathrm{d}\mu(x)$. -/
@[expose] def genStieltjesExtension (lam : ℝ) (μ : Measure ℝ≥0) (c : ℝ≥0) (z : ℂ) : ℂ :=
  (c : ℂ) + ∫ x : ℝ≥0, (z + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ)) ∂μ

/-- Definitional unfolding of `genStieltjesExtension`. -/
theorem genStieltjesExtension_def (lam : ℝ) (μ : Measure ℝ≥0) (c : ℝ≥0) :
    genStieltjesExtension lam μ c =
      fun z : ℂ ↦ (c : ℂ) + ∫ x : ℝ≥0, (z + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ)) ∂μ := by rfl

@[simp, grind =]
theorem genStieltjesExtension_apply (lam : ℝ) (μ : Measure ℝ≥0) (c : ℝ≥0) (z : ℂ) :
    genStieltjesExtension lam μ c z =
      (c : ℂ) + ∫ x : ℝ≥0, (z + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ)) ∂μ := by rfl

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (s : ℝ) :
    ‖w ^ (s : ℂ)‖ = ‖w‖ ^ s := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma ball_subset_slitPlane_of_lower_bound {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ w ∈ Metric.ball z r, ∀ x : ℝ≥0, r * (1 + (x : ℝ)) ≤ ‖w + ((x : ℝ) : ℂ)‖) :
    Metric.ball z r ⊆ Complex.slitPlane := by
  intro w hw
  by_contra hns
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hns
  have hw_eq : w + (((-w.re).toNNReal : ℝ) : ℂ) = 0 := by
    apply Complex.ext <;> simp [Real.coe_toNNReal (-w.re) (by linarith [hns.1]), hns.2]
  have hle := hball w hw (-w.re).toNNReal
  rw [hw_eq, norm_zero] at hle
  linarith [show 0 < r * (1 + ((-w.re).toNNReal : ℝ)) by positivity]

private lemma norm_add_cpow_le_genStieltjesWeight (lam : ℝ) {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ Metric.ball z r)
    (hlo : ∀ x : ℝ≥0, r * (1 + (x : ℝ)) ≤ ‖w + ((x : ℝ) : ℂ)‖) (x : ℝ≥0) :
    ‖(w + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ))‖ ≤
      max ((r ^ lam)⁻¹) (((max 1 (‖z‖ + r)) ^ lam)⁻¹) * genStieltjesWeight lam x := by
  have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
  have h1x : 0 < 1 + (x : ℝ) := by positivity
  have hwx_pos : 0 < ‖w + ((x : ℝ) : ℂ)‖ := lt_of_lt_of_le (by positivity) (hlo x)
  have hwx_ne : w + ((x : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp hwx_pos
  have hM_pos : 0 < max 1 (‖z‖ + r) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hw_norm : ‖w‖ ≤ ‖z‖ + r := by
    have hd : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + r := by linarith
  have hhi : ‖w + ((x : ℝ) : ℂ)‖ ≤ max 1 (‖z‖ + r) * (1 + (x : ℝ)) := by
    calc ‖w + ((x : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖w‖ + (x : ℝ) := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
      _ ≤ (‖z‖ + r) + (x : ℝ) := by linarith
      _ ≤ max 1 (‖z‖ + r) * (1 + (x : ℝ)) := by
          nlinarith [le_max_left 1 (‖z‖ + r), le_max_right 1 (‖z‖ + r),
            mul_le_mul_of_nonneg_right (le_max_left 1 (‖z‖ + r)) hx]
  have hnorm : ‖(w + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ))‖ = (‖w + ((x : ℝ) : ℂ)‖ ^ lam)⁻¹ := by
    rw [← Complex.ofReal_neg, norm_cpow_ofReal_of_ne_zero hwx_ne (-lam),
      Real.rpow_neg hwx_pos.le]
  rw [hnorm, genStieltjesWeight_apply]
  rcases le_or_gt 0 lam with hlam | hlam
  · have hrpow : r ^ lam * (1 + (x : ℝ)) ^ lam ≤ ‖w + ((x : ℝ) : ℂ)‖ ^ lam := by
      rw [← Real.mul_rpow hr.le h1x.le]
      exact Real.rpow_le_rpow (by positivity) (hlo x) hlam
    have hinv : (‖w + ((x : ℝ) : ℂ)‖ ^ lam)⁻¹ ≤ (r ^ lam)⁻¹ * ((1 + (x : ℝ)) ^ lam)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hrpow
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hneg : 0 ≤ -lam := by linarith
    have hrpow : ‖w + ((x : ℝ) : ℂ)‖ ^ (-lam) ≤
        (max 1 (‖z‖ + r)) ^ (-lam) * (1 + (x : ℝ)) ^ (-lam) := by
      rw [← Real.mul_rpow hM_pos.le h1x.le]
      exact Real.rpow_le_rpow hwx_pos.le hhi hneg
    rw [Real.rpow_neg hwx_pos.le, Real.rpow_neg hM_pos.le, Real.rpow_neg h1x.le] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The complex generalized Stieltjes kernel $x \mapsto (z + x)^{-\lambda}$ is $\mu$-integrable at
every point $z$ of the slit plane when `genStieltjesWeight lam` is $\mu$-integrable. -/
theorem integrable_genStieltjesComplexKernel {lam : ℝ} {μ : Measure ℝ≥0}
    (hμ : Integrable (genStieltjesWeight lam) μ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Integrable (fun x : ℝ≥0 ↦ (z + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ))) μ := by
  obtain ⟨r, hr, hball⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  have hz_ball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hmeas : Measurable (fun x : ℝ≥0 ↦ (z + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ))) := by fun_prop
  refine (hμ.const_mul (max ((r ^ lam)⁻¹) (((max 1 (‖z‖ + r)) ^ lam)⁻¹))).mono'
    hmeas.aestronglyMeasurable (.of_forall fun x ↦
      norm_add_cpow_le_genStieltjesWeight lam hr hz_ball (hball z hz_ball) x)

/-- `genStieltjesExtension lam μ c` is complex differentiable at every point $z$ of the slit plane,
with derivative $-\lambda \int_{[0, \infty)} (z + x)^{-\lambda - 1} \, \mathrm{d}\mu(x)$. -/
theorem hasDerivAt_genStieltjesExtension {lam : ℝ} {μ : Measure ℝ≥0} (c : ℝ≥0)
    (hμ : Integrable (genStieltjesWeight lam) μ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (genStieltjesExtension lam μ c)
      (-(lam : ℂ) * ∫ x : ℝ≥0, (z + ((x : ℝ) : ℂ)) ^ (-(lam + 1 : ℝ) : ℂ) ∂μ) z := by
  obtain ⟨r, hr, hball⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  have hsub := ball_subset_slitPlane_of_lower_bound hr hball
  have hμ1 : Integrable (genStieltjesWeight (lam + 1)) μ :=
    integrable_genStieltjesWeight_of_le (by linarith) hμ
  let C : ℝ := |lam| * max ((r ^ (lam + 1))⁻¹) (((max 1 (‖z‖ + r)) ^ (lam + 1))⁻¹)
  have hmeasF : ∀ w ∈ Metric.ball z r,
      AEStronglyMeasurable (fun x : ℝ≥0 ↦ (w + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ))) μ := fun w hw ↦
    (integrable_genStieltjesComplexKernel hμ (hsub hw)).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun x : ℝ≥0 ↦ -(lam : ℂ) * (z + ((x : ℝ) : ℂ)) ^ (-(lam + 1 : ℝ) : ℂ)) μ :=
    ((integrable_genStieltjesComplexKernel hμ1 hz).const_mul (-(lam : ℂ))).aestronglyMeasurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ≥0) ↦ (w + ((x : ℝ) : ℂ)) ^ (-(lam : ℂ)))
    (F' := fun (w : ℂ) (x : ℝ≥0) ↦ -(lam : ℂ) * (w + ((x : ℝ) : ℂ)) ^ (-(lam + 1 : ℝ) : ℂ))
    (bound := fun x : ℝ≥0 ↦ C * genStieltjesWeight (lam + 1) x) (μ := μ)
    (Metric.ball_mem_nhds z hr) (eventually_of_mem (Metric.ball_mem_nhds z hr) hmeasF)
    (integrable_genStieltjesComplexKernel hμ hz) hmeasF'
    (.of_forall fun x w hw ↦ ?_) (hμ1.const_mul C) (.of_forall fun x w hw ↦ ?_)).2
  · rw [← integral_const_mul]
    simpa [genStieltjesExtension_def] using key.const_add (c : ℂ)
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hb := norm_add_cpow_le_genStieltjesWeight (lam + 1) hr hw (hball w hw) x
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hb (abs_nonneg lam)
  · have hmem : w + ((x : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [add_comm]
      exact ofReal_add_mem_slitPlane (hsub hw) x.coe_nonneg
    have hlin : HasDerivAt (fun v : ℂ ↦ v + ((x : ℝ) : ℂ)) 1 w := by
      simpa using (hasDerivAt_id w).add_const ((x : ℝ) : ℂ)
    have hexp : (-(lam : ℂ)) - 1 = (-(lam + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    refine (hlin.cpow_const hmem).congr_deriv ?_
    rw [hexp]
    ring

/-- The complex generalized Stieltjes extension is holomorphic on `Complex.slitPlane`. -/
theorem analyticOnNhd_genStieltjesExtension {lam : ℝ} {μ : Measure ℝ≥0} (c : ℝ≥0)
    (hμ : Integrable (genStieltjesWeight lam) μ) :
    AnalyticOnNhd ℂ (genStieltjesExtension lam μ c) Complex.slitPlane := by
  have hdiff : DifferentiableOn ℂ (genStieltjesExtension lam μ c) Complex.slitPlane :=
    fun _ hz ↦ (hasDerivAt_genStieltjesExtension c hμ hz).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_slitPlane

/-- On $(0, \infty)$, `genStieltjesExtension` restricts to the real generalized Stieltjes
transform. -/
theorem genStieltjesExtension_ofReal (lam : ℝ) (μ : Measure ℝ≥0) (c : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    genStieltjesExtension lam μ c t =
      (((c : ℝ) + ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ : ℝ) : ℂ) := by
  rw [genStieltjesExtension_apply]
  push_cast [← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have htx : 0 ≤ t + (x : ℝ) := (add_pos_of_pos_of_nonneg ht x.coe_nonneg).le
  rw [← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_cpow htx, Real.rpow_neg htx,
    Complex.ofReal_inv]

/-- If $(\mu, c)$ represents $f$ at order $\lambda$, then `genStieltjesExtension lam μ c` agrees
with $f$ at every real $t > 0$. -/
theorem RepresentsGenStieltjes.genStieltjesExtension_ofReal {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0}
    {f : ℝ → ℝ} (h : RepresentsGenStieltjes lam μ c f) {t : ℝ} (ht : 0 < t) :
    genStieltjesExtension lam μ c t = f t := by
  rw [CompletelyMonotone.genStieltjesExtension_ofReal lam μ c ht, h.eq_const_add_integral ht]

/-- Every generalized Stieltjes function extends holomorphically to the slit plane
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem IsGenStieltjesFunction.exists_analyticOnNhd_slitPlane {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction lam f) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Complex.slitPlane ∧ ∀ t : ℝ, 0 < t → F t = f t := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨genStieltjesExtension lam μ c, analyticOnNhd_genStieltjesExtension c h.integrable_weight,
    fun _ ht ↦ h.genStieltjesExtension_ofReal ht⟩

/-- Differentiating a represented generalized Stieltjes function of order $\lambda$ at $t > 0$. -/
theorem RepresentsGenStieltjes.hasDerivAt {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0} {f : ℝ → ℝ}
    (h : RepresentsGenStieltjes lam μ c f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (-lam * ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ (lam + 1))⁻¹ ∂μ) t := by
  have hz : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
  have hC := (hasDerivAt_genStieltjesExtension c h.integrable_weight hz).comp_ofReal
  have hreal : (∫ x : ℝ≥0, ((t : ℂ) + ((x : ℝ) : ℂ)) ^ (-(lam + 1 : ℝ) : ℂ) ∂μ) =
      ((∫ x : ℝ≥0, ((t + (x : ℝ)) ^ (lam + 1))⁻¹ ∂μ : ℝ) : ℂ) := by
    have h0 := CompletelyMonotone.genStieltjesExtension_ofReal (lam + 1) μ 0 ht
    rw [genStieltjesExtension_apply] at h0
    simpa [← Complex.ofReal_neg] using h0
  have hval : (-(lam : ℂ) * ∫ x : ℝ≥0, ((t : ℂ) + ((x : ℝ) : ℂ)) ^ (-(lam + 1 : ℝ) : ℂ) ∂μ) =
      (((-lam * ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ (lam + 1))⁻¹ ∂μ : ℝ)) : ℂ) := by
    rw [hreal]; push_cast; ring
  rw [hval] at hC
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
  refine (hR.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [Complex.reCLM_apply]
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    dsimp only [Function.comp_apply]
    rw [h.genStieltjesExtension_ofReal hu, Complex.reCLM_apply, Complex.ofReal_re]

/-- If $(\mu, c)$ represents $f$ at order $\lambda$, then $(\mu, 0)$ represents $-f' / \lambda$ at
order $\lambda + 1$. -/
theorem RepresentsGenStieltjes.deriv_neg_div {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0} {f : ℝ → ℝ}
    (h : RepresentsGenStieltjes lam μ c f) :
    RepresentsGenStieltjes (lam + 1) μ 0 (fun t ↦ -deriv f t / lam) := by
  refine ⟨by linarith [h.lam_pos], integrable_genStieltjesWeight_of_le (by linarith)
    h.integrable_weight, fun t ht ↦ ?_⟩
  dsimp only
  rw [(h.hasDerivAt ht).deriv, NNReal.coe_zero, zero_add]
  field_simp [h.lam_pos.ne']

/-- If $(\mu, c)$ represents $f$ at order $\lambda$, then $(\lambda \mu, 0)$ represents $-f'$ at
order $\lambda + 1$. -/
theorem RepresentsGenStieltjes.neg_deriv {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0} {f : ℝ → ℝ}
    (h : RepresentsGenStieltjes lam μ c f) :
    RepresentsGenStieltjes (lam + 1) (ENNReal.ofReal lam • μ) 0 (fun t ↦ -deriv f t) := by
  have hsmul := h.deriv_neg_div.smul h.lam_pos.le
  rw [mul_zero] at hsmul
  refine hsmul.congr fun t _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [h.lam_pos.ne']

/-- If $f \in \mathcal{S}_\lambda$, then $t \mapsto -f'(t) / \lambda$ belongs to
$\mathcal{S}_{\lambda + 1}$. -/
theorem IsGenStieltjesFunction.deriv_neg_div_isGenStieltjesFunction {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction lam f) :
    IsGenStieltjesFunction (lam + 1) (fun t ↦ -deriv f t / lam) := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨0, μ, h.deriv_neg_div⟩

/-- If $f \in \mathcal{S}_\lambda$, then $-f' \in \mathcal{S}_{\lambda + 1}$. -/
theorem IsGenStieltjesFunction.neg_deriv_isGenStieltjesFunction {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction lam f) :
    IsGenStieltjesFunction (lam + 1) (fun t ↦ -deriv f t) := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨0, _, h.neg_deriv⟩

private lemma contDiffOn_of_representsGenStieltjes {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0}
    {f : ℝ → ℝ} (h : RepresentsGenStieltjes lam μ c f) : ContDiffOn ℝ ∞ f (Ioi 0) := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing lam μ c f with
  | zero =>
      exact contDiffOn_zero.mpr fun t ht ↦
        (h.hasDerivAt ht).continuousAt.continuousWithinAt
  | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht ↦ (h.hasDerivAt ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (ih h.neg_deriv).neg.congr fun t _ ↦ (neg_neg (deriv f t)).symm

/-- Every generalized Stieltjes function of order $\lambda > 0$ is completely monotone on
$(0, \infty)$. -/
theorem IsGenStieltjesFunction.isCompletelyMonotoneOnIoi {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction lam f) : IsCompletelyMonotoneOnIoi f := by
  obtain ⟨c₀, μ₀, h₀⟩ := hf
  refine ⟨contDiffOn_of_representsGenStieltjes h₀, ?_⟩
  have key : ∀ (n : ℕ) {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0} {g : ℝ → ℝ},
      RepresentsGenStieltjes lam μ c g →
        ∀ t : ℝ, 0 < t → 0 ≤ (-1) ^ n * iteratedDeriv n g t := by
    intro n
    induction n with
    | zero =>
        intro lam μ c g hg t ht
        simpa [iteratedDeriv_zero] using hg.nonneg ht
    | succ n ih =>
        intro lam μ c g hg t ht
        have h_ih := ih hg.neg_deriv t ht
        have heq : deriv g =ᶠ[𝓝 t] fun u ↦ -(-deriv g u) :=
          Eventually.of_forall fun u ↦ (neg_neg _).symm
        rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n, iteratedDeriv_fun_neg, pow_succ]
        linarith
  exact fun n t ht ↦ key n h₀ t ht

/-! ### Order-raising inclusions $\mathcal{S}_\lambda \subseteq \mathcal{S}_{\lambda + 1}$ and
$\mathcal{S} \subseteq \mathcal{S}_2$, and derivatives of $\mathcal{CBF}$ -/

private lemma sigmaFinite_of_integrable_genStieltjesWeight {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ≥0} (hμ : Integrable (genStieltjesWeight lam) μ) : SigmaFinite μ := by
  refine ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : Iic (n : ℝ≥0) ⊆ {x : ℝ≥0 | genStieltjesWeight lam n ≤ genStieltjesWeight lam x} :=
      fun x hx ↦ by
        simp only [mem_ofPred, genStieltjesWeight_apply]
        have hnx : (x : ℝ) ≤ ((n : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hx
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) lam)
          (Real.rpow_le_rpow (by positivity) (by linarith) hlam.le)
    exact (measure_mono hsub).trans_lt (hμ.measure_ge_lt_top (genStieltjesWeight_pos lam n))
  · ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x

private lemma sigmaFinite_nnvolume : SigmaFinite nnvolume := by
  refine ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · simp
  · ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x

private lemma lintegral_Ici_nnvolume_genStieltjes {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (x : ℝ≥0) :
    (∫⁻ s : ℝ≥0 in Ici x, ENNReal.ofReal (lam * ((t + (s : ℝ)) ^ (lam + 1))⁻¹) ∂nnvolume) =
      ENNReal.ofReal (((t + (x : ℝ)) ^ lam)⁻¹) := by
  let g : ℝ → ℝ≥0∞ := Set.indicator (Ici (x : ℝ))
    fun y ↦ ENNReal.ofReal (lam * ((t + y) ^ (lam + 1))⁻¹)
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable fun y : ℝ ↦
      ENNReal.ofReal (lam * ((t + y) ^ (lam + 1))⁻¹)).indicator measurableSet_Ici
  have hchg : (∫⁻ s : ℝ≥0 in Ici x,
        ENNReal.ofReal (lam * ((t + (s : ℝ)) ^ (lam + 1))⁻¹) ∂nnvolume) =
      ∫⁻ y : ℝ in Ioi (x : ℝ), ENNReal.ofReal (lam * ((t + y) ^ (lam + 1))⁻¹) := by
    rw [← lintegral_indicator measurableSet_Ici]
    have hind_eq : (Set.indicator (Ici x) fun s : ℝ≥0 ↦
        ENNReal.ofReal (lam * ((t + (s : ℝ)) ^ (lam + 1))⁻¹)) = fun s : ℝ≥0 ↦ g (s : ℝ) := by
      ext s
      by_cases hxs : x ≤ s
      · have hxs' : (x : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hxs
        simp [g, hxs, hxs']
      · have hxs' : ¬ ((x : ℝ) ≤ (s : ℝ)) := by exact_mod_cast hxs
        simp [g, hxs, hxs']
    rw [hind_eq, ← lintegral_map hg_meas NNReal.continuous_coe.measurable, map_coe_nnvolume,
      lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (Ici_subset_Ici.mpr x.coe_nonneg),
      ← restrict_Ioi_eq_restrict_Ici]
  rw [hchg]
  have hderiv : ∀ y ∈ Ici (x : ℝ),
      HasDerivAt (fun u : ℝ ↦ -((t + u) ^ (-lam))) (lam * ((t + y) ^ (lam + 1))⁻¹) y := by
    intro y hy
    have hty : 0 < t + y := add_pos_of_pos_of_nonneg ht (x.coe_nonneg.trans hy)
    have hlin : HasDerivAt (fun u : ℝ ↦ t + u) 1 y := by simpa using (hasDerivAt_id y).const_add t
    have hp := (Real.hasDerivAt_rpow_const (p := -lam) (Or.inl hty.ne')).comp y hlin
    refine hp.neg.congr_deriv ?_
    rw [show -lam - 1 = -(lam + 1) by ring, Real.rpow_neg hty.le]; ring
  have htend : Tendsto (fun u : ℝ ↦ -((t + u) ^ (-lam))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hlam).comp
      (tendsto_atTop_add_const_left atTop t tendsto_id)).neg
  have hint_on : IntegrableOn (fun y : ℝ ↦ lam * ((t + y) ^ (lam + 1))⁻¹) (Ioi (x : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun y hy ↦ mul_nonneg hlam.le (inv_nonneg.mpr (Real.rpow_nonneg
        (add_pos_of_pos_of_nonneg ht (x.coe_nonneg.trans hy.le)).le _))) htend
  have hval : ∫ y : ℝ in Ioi (x : ℝ), lam * ((t + y) ^ (lam + 1))⁻¹ =
      ((t + (x : ℝ)) ^ lam)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend,
      Real.rpow_neg (add_pos_of_pos_of_nonneg ht x.coe_nonneg).le]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      mul_nonneg hlam.le (inv_nonneg.mpr (Real.rpow_nonneg
        (add_pos_of_pos_of_nonneg ht (x.coe_nonneg.trans hy.le)).le _))), hval]

/-- **Order-raising representation ($\mathcal{S}_\lambda \subseteq \mathcal{S}_{\lambda + 1}$).**
If $(\mu, c)$ represents $f$ at order $\lambda > 0$, then the measure with half-line Lebesgue
density $s \mapsto \lambda \, \mu([0, s])$ represents $f$ at order $\lambda + 1$ with the same
constant $c$. -/
theorem RepresentsGenStieltjes.add_one {lam : ℝ} {μ : Measure ℝ≥0} {c : ℝ≥0} {f : ℝ → ℝ}
    (h : RepresentsGenStieltjes lam μ c f) :
    RepresentsGenStieltjes (lam + 1)
      (nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal lam * μ (Iic s))) c f := by
  have _ : SigmaFinite μ := sigmaFinite_of_integrable_genStieltjesWeight h.lam_pos
    h.integrable_weight
  have _ : SigmaFinite nnvolume := sigmaFinite_nnvolume
  let dens : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal lam * μ (Iic s)
  have hdens_meas : Measurable dens :=
    measurable_const.mul (Monotone.measurable fun _ _ hle ↦ measure_mono (Iic_subset_Iic.mpr hle))
  let μ' : Measure ℝ≥0 := nnvolume.withDensity dens
  have hswap : ∀ t : ℝ, 0 < t →
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (((t + (s : ℝ)) ^ (lam + 1))⁻¹) ∂μ') =
        ∫⁻ x : ℝ≥0, ENNReal.ofReal (((t + (x : ℝ)) ^ lam)⁻¹) ∂μ := by
    intro t ht
    let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun x s ↦
      Set.indicator {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}
        (fun p ↦ ENNReal.ofReal (lam * ((t + (p.2 : ℝ)) ^ (lam + 1))⁻¹)) (x, s)
    have hK_meas : Measurable (Function.uncurry K) := by
      refine Measurable.indicator ?_ (measurableSet_le measurable_fst measurable_snd)
      fun_prop
    have hlhs : (∫⁻ s : ℝ≥0, ∫⁻ x : ℝ≥0, K x s ∂μ ∂nnvolume) =
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (((t + (s : ℝ)) ^ (lam + 1))⁻¹) ∂μ' := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable
        (by fun_prop : Measurable fun s : ℝ≥0 ↦
          ENNReal.ofReal (((t + (s : ℝ)) ^ (lam + 1))⁻¹)).aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      have h_ind : (fun x : ℝ≥0 ↦ K x s) =
          Set.indicator (Iic s) (fun _ ↦
            ENNReal.ofReal (lam * ((t + (s : ℝ)) ^ (lam + 1))⁻¹)) := by
        ext x
        by_cases hxs : x ≤ s <;> simp [K, hxs]
      rw [h_ind, lintegral_indicator measurableSet_Iic, lintegral_const,
        Measure.restrict_apply_univ, ENNReal.ofReal_mul h.lam_pos.le]
      dsimp [dens]; ring
    have hrhs : (∫⁻ x : ℝ≥0, ∫⁻ s : ℝ≥0, K x s ∂nnvolume ∂μ) =
        ∫⁻ x : ℝ≥0, ENNReal.ofReal (((t + (x : ℝ)) ^ lam)⁻¹) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      have h_ind : (fun s : ℝ≥0 ↦ K x s) =
          Set.indicator (Ici x) (fun s ↦
            ENNReal.ofReal (lam * ((t + (s : ℝ)) ^ (lam + 1))⁻¹)) := by
        ext s
        by_cases hxs : x ≤ s <;> simp [K, hxs]
      rw [h_ind, lintegral_indicator measurableSet_Ici]
      exact lintegral_Ici_nnvolume_genStieltjes h.lam_pos ht x
    rw [← hlhs, ← hrhs, lintegral_lintegral_swap hK_meas.aemeasurable]
  have hμ'_int : Integrable (genStieltjesWeight (lam + 1)) μ' := by
    refine ⟨(measurable_genStieltjesWeight (lam + 1)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun s ↦ (genStieltjesWeight_pos _ s).le)]
    simpa only [genStieltjesWeight_apply] using
      (hswap 1 one_pos).trans_lt
        ((hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦
          (genStieltjesWeight_pos lam x).le)).mp h.integrable_weight.2)
  refine ⟨by linarith [h.lam_pos], hμ'_int, fun t ht ↦ ?_⟩
  rw [h.eq_const_add_integral ht]
  congr 1
  have h1 := integrable_genStieltjesKernel_of_integrable_weight h.integrable_weight ht
  have h2 := integrable_genStieltjesKernel_of_integrable_weight hμ'_int ht
  have hof : ENNReal.ofReal (∫ s : ℝ≥0, ((t + (s : ℝ)) ^ (lam + 1))⁻¹ ∂μ') =
      ENNReal.ofReal (∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)),
      ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)),
      hswap t ht]
  have hnn1 : 0 ≤ ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ :=
    integral_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  have hnn2 : 0 ≤ ∫ s : ℝ≥0, ((t + (s : ℝ)) ^ (lam + 1))⁻¹ ∂μ' :=
    integral_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  exact ((ENNReal.ofReal_eq_ofReal_iff hnn2 hnn1).mp hof).symm

/-- Order-raising inclusion $\mathcal{S}_\lambda \subseteq \mathcal{S}_{\lambda + 1}$ for every
$\lambda > 0$. -/
theorem IsGenStieltjesFunction.add_one {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction lam f) : IsGenStieltjesFunction (lam + 1) f := by
  obtain ⟨c, μ, h⟩ := hf
  exact ⟨c, _, h.add_one⟩

/-- Every Stieltjes function is a generalized Stieltjes function of order $2$
($\mathcal{S} \subseteq \mathcal{S}_2$). -/
theorem _root_.TauCeti.IsStieltjesFunction.isGenStieltjesFunction_two {f : ℝ → ℝ}
    (hf : IsStieltjesFunction f) : IsGenStieltjesFunction 2 f := by
  have h12 : (1 : ℝ) + 1 = 2 := by norm_num
  exact h12 ▸ (isGenStieltjesFunction_one_iff_isStieltjesFunction.mpr hf).add_one

/-- The derivative of every complete Bernstein function is a generalized Stieltjes function of
order $2$. -/
theorem _root_.TauCeti.IsCompleteBernsteinFunction.deriv_isGenStieltjesFunction_two {f : ℝ → ℝ}
    (hf : IsCompleteBernsteinFunction f) : IsGenStieltjesFunction 2 (deriv f) := by
  obtain ⟨a, b, μ, hμ⟩ := isCompleteBernsteinFunction_iff.mp hf
  obtain ⟨_, hμ_int, hμ_eq⟩ := representsCompleteBernstein_iff.mp hμ
  let ν : Measure ℝ≥0 := μ.withDensity (fun x : ℝ≥0 ↦ (x : ℝ≥0∞))
  have hmeas_coe : Measurable (fun x : ℝ≥0 ↦ x) := measurable_id
  have hν_int : Integrable (genStieltjesWeight 2) ν := by
    rw [integrable_withDensity_iff_integrable_smul hmeas_coe]
    have hmeas_w : Measurable (fun x : ℝ≥0 ↦ (x • genStieltjesWeight 2 x : ℝ)) := by fun_prop
    refine hμ_int.mono' hmeas_w.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
    have h1x : 0 < 1 + (x : ℝ) := by positivity
    simp only [NNReal.smul_def, smul_eq_mul, genStieltjesWeight_apply, stieltjesWeight_apply,
      Real.rpow_two]
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (sq_pos_of_pos h1x) h1x]
    nlinarith
  refine ⟨b, ν, two_pos, hν_int, fun t ht ↦ ?_⟩
  have heq_nhds : f =ᶠ[𝓝 t] stieltjesBernsteinTransform μ a b :=
    eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ hμ_eq (mem_Ioi.mp hu).le
  rw [heq_nhds.deriv_eq, deriv_stieltjesBernsteinTransform hμ_int ht]
  congr 1
  rw [integral_withDensity_eq_integral_smul hmeas_coe]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.rpow_two, div_eq_mul_inv]

/-! ### Positive scaling invariance for $\mathcal{S}$, $\mathcal{CBF}$, and $\mathcal{BF}$ -/

/-- Stieltjes functions are closed under positive scaling $t \mapsto f(c t)$ ($c > 0$). -/
theorem _root_.TauCeti.IsStieltjesFunction.comp_const_mul {f : ℝ → ℝ} (hf : IsStieltjesFunction f)
    {c : ℝ} (hc : 0 < c) : IsStieltjesFunction (fun t ↦ f (c * t)) :=
  isGenStieltjesFunction_one_iff_isStieltjesFunction.mp
    ((isGenStieltjesFunction_one_iff_isStieltjesFunction.mpr hf).comp_const_mul hc)

/-- Complete Bernstein functions are closed under nonnegative scaling $t \mapsto f(c t)$
($c \ge 0$). -/
theorem _root_.TauCeti.IsCompleteBernsteinFunction.comp_const_mul {f : ℝ → ℝ}
    (hf : IsCompleteBernsteinFunction f) {c : ℝ} (hc : 0 ≤ c) :
    IsCompleteBernsteinFunction (fun t ↦ f (c * t)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · refine (isCompleteBernsteinFunction_const
      (hf.isBernsteinFunction.nonneg le_rfl)).congr fun t _ ↦ ?_
    simp
  · have hdiv : IsStieltjesFunction (fun t ↦ f (c * t) / t) := by
      refine ((hf.isStieltjesFunction_div.comp_const_mul hc_pos).smul hc).congr fun t ht ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_pos.ne', (mem_Ioi.mp ht).ne']
    obtain ⟨g, hg, hgf⟩ :=
      isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp hdiv
    have hgf_Ioi : EqOn g (fun t ↦ f (c * t)) (Ioi 0) := fun t ht ↦
      (hgf ht).trans (mul_div_cancel₀ _ (mem_Ioi.mp ht).ne')
    have hg0 : g 0 = f (c * 0) := by
      have hgt : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        ((hg.isBernsteinFunction.continuousOn.continuousWithinAt
          (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      have hfcont : ContinuousOn (fun t : ℝ ↦ f (c * t)) (Ici 0) :=
        hf.isBernsteinFunction.continuousOn.comp (by fun_prop)
          fun t ht ↦ mem_Ici.mpr (mul_nonneg hc (mem_Ici.mp ht))
      have hft : Tendsto (fun t : ℝ ↦ f (c * t)) (𝓝[>] (0 : ℝ)) (𝓝 (f (c * 0))) :=
        ((hfcont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      exact tendsto_nhds_unique' (nhdsGT_neBot (0 : ℝ))
        (hgt.congr' (hgf_Ioi.eventuallyEq_of_mem self_mem_nhdsWithin)) hft
    refine hg.congr fun t ht ↦ ?_
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · exact hg0.symm
    · exact (hgf_Ioi ht_pos).symm

/-- Bernstein functions are closed under nonnegative scaling $t \mapsto f(c t)$ ($c \ge 0$). -/
theorem _root_.TauCeti.IsBernsteinFunction.comp_const_mul {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    {c : ℝ} (hc : 0 ≤ c) : IsBernsteinFunction (fun t ↦ f (c * t)) :=
  (hf.comp (isBernsteinFunction_id.smul hc)).congr fun _ _ ↦ rfl

/-! ### Witnesses separating $\mathcal{S}_2$ from $\mathcal{S}$ -/

/-- The function $t \mapsto (t + 1)^{-2}$ belongs to $\mathcal{S}_2$. -/
theorem isGenStieltjesFunction_two_inv_add_one_sq :
    IsGenStieltjesFunction 2 (fun t : ℝ ↦ (t + 1)⁻¹ ^ 2) := by
  refine (isGenStieltjesFunction_inv_add_rpow two_pos zero_le_one).congr fun t _ ↦ ?_
  dsimp only
  rw [Real.rpow_two, inv_pow]

/-- The function $t \mapsto (t + 1)^{-2}$ is not a Stieltjes function: its unique holomorphic
slit-plane extension $z \mapsto (z + 1)^{-2}$ has strictly positive imaginary part at
$z = -2 + \frac{1}{10} \mathrm{i}$ in the open upper half-plane. -/
theorem not_isStieltjesFunction_inv_add_one_sq :
    ¬ IsStieltjesFunction (fun t : ℝ ↦ (t + 1)⁻¹ ^ 2) := by
  intro hf
  obtain ⟨F, hF, hFf, him⟩ := hf.exists_analyticOnNhd_slitPlane
  let G : ℂ → ℂ := fun z ↦ (z + 1)⁻¹ ^ 2
  have hG : AnalyticOnNhd ℂ G Complex.slitPlane := by
    intro z hz
    have hz1 : z + 1 ≠ 0 := by
      have hmem : z + 1 ∈ Complex.slitPlane := by
        simpa [add_comm] using ofReal_add_mem_slitPlane hz zero_le_one
      exact Complex.slitPlane_ne_zero hmem
    exact ((analyticAt_id.add analyticAt_const).inv hz1).pow 2
  have hFG : EqOn F G Complex.slitPlane := by
    refine hF.eqOn_slitPlane_of_ofReal_pos_eq hG fun t ht ↦ ?_
    rw [hFf t ht]; dsimp [G]; push_cast; rfl
  let z₀ : ℂ := (-2 : ℂ) + (1 / 10 : ℂ) * Complex.I
  have hz₀_im : z₀.im = 1 / 10 := by simp [z₀]
  have hz₀_slit : z₀ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hz₀_im]; norm_num))
  have hle := him z₀ hz₀_slit
  rw [hFG hz₀_slit, hz₀_im] at hle
  have hw : z₀ + 1 = (-1 : ℂ) + (1 / 10 : ℂ) * Complex.I := by dsimp [z₀]; ring
  have hG_im : 0 < (G z₀).im := by
    dsimp [G]; rw [inv_pow, hw]
    have hsq : ((-1 : ℂ) + (1 / 10 : ℂ) * Complex.I) ^ 2 =
        (99 / 100 : ℂ) - (1 / 5 : ℂ) * Complex.I := by
      calc ((-1 : ℂ) + (1 / 10 : ℂ) * Complex.I) ^ 2
          = 1 - (1 / 5 : ℂ) * Complex.I + (1 / 100 : ℂ) * Complex.I ^ 2 := by ring
        _ = (99 / 100 : ℂ) - (1 / 5 : ℂ) * Complex.I := by rw [Complex.I_sq]; ring
    rw [hsq, Complex.inv_im]
    have hnsq : 0 < Complex.normSq ((99 / 100 : ℂ) - (1 / 5 : ℂ) * Complex.I) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im]
      norm_num
    have him_neg : (((99 / 100 : ℂ) - (1 / 5 : ℂ) * Complex.I)).im = -1 / 5 := by simp; norm_num
    rw [him_neg]; positivity
  linarith

/-- Strict inclusion $\mathcal{S} \subsetneq \mathcal{S}_2$: there exists a generalized Stieltjes
function of order $2$ that is not a Stieltjes function. -/
theorem exists_isGenStieltjesFunction_two_and_not_isStieltjesFunction :
    ∃ f : ℝ → ℝ, IsGenStieltjesFunction 2 f ∧ ¬ IsStieltjesFunction f :=
  ⟨_, isGenStieltjesFunction_two_inv_add_one_sq, not_isStieltjesFunction_inv_add_one_sq⟩

end CompletelyMonotone

end

end
