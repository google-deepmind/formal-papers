module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Karamata Regular Variation, Uniform Convergence, and Potter Bounds

This module develops Karamata's theory of slowly and regularly varying functions at $+\infty$ and
$0^+$, algebraic closure and inversion duality, Karamata's Uniform Convergence Theorem on compact
subintervals of $(0, \infty)$ for Borel measurable functions, and two-variable Potter bounds with
polynomial dominance corollaries.

## Main declarations

- `Asymptotics.IsSlowlyVarying`, `Asymptotics.IsRegularlyVarying`,
  `Asymptotics.IsSlowlyVaryingAtZero`, `Asymptotics.IsRegularlyVaryingAtZero`,
  `Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul`,
  `Asymptotics.IsRegularlyVarying.index_unique`: slow and regular variation at $+\infty$ and
  $0^+$, canonical decomposition, inversion duality, index uniqueness, and algebraic closure.
- `Asymptotics.IsSlowlyVarying.tendstoUniformlyOn_div`,
  `Asymptotics.IsRegularlyVarying.tendstoUniformlyOn_div`: Karamata's Uniform Convergence Theorem
  on compact intervals $[a, b] \subset (0, \infty)$ for Borel measurable functions.
- `Asymptotics.HasPotterBound`, `Asymptotics.IsSlowlyVarying.exists_potter_bound`,
  `Asymptotics.IsSlowlyVarying.hasPotterBound`, `Asymptotics.IsRegularlyVarying.hasPotterBound`,
  `Asymptotics.not_hasPotterBound_exp`, `Asymptotics.abs_sub_le_nat_add_of_unit_bound`,
  `Asymptotics.max_rpow_eq_of_le_one`, `Asymptotics.max_rpow_eq_of_one_le`,
  `Asymptotics.IsSlowlyVarying.tendsto_rpow_mul_atTop`,
  `Asymptotics.IsSlowlyVarying.tendsto_rpow_neg_mul_nhds_zero`: Potter bounds and polynomial
  dominance.

## References

* M. R. Formica, E. Ostrovsky, L. Sirota, *Exponential confidence region based on the projection
  density estimate. Recursivity of these estimations*, arXiv:2110.01983 (2021) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Slow and Regular Variation at $+\infty$ and $0^+$ -/

/-- A function $L : \mathbb{R} \to \mathbb{R}$ is slowly varying at $+\infty$ if $L(x) > 0$
eventually as $x \to +\infty$ and $\lim_{x \to +\infty} L(c x) / L(x) = 1$ for every $c > 0$. -/
def IsSlowlyVarying (L : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < L x) ∧ ∀ c > 0, Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1)

/-- Characterization of `IsSlowlyVarying L` by eventual positivity and ratio limits at $+\infty$. -/
@[simp, grind =]
lemma isSlowlyVarying_iff {L : ℝ → ℝ} :
    IsSlowlyVarying L ↔
      (∀ᶠ x in atTop, 0 < L x) ∧ ∀ c > 0, Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1) := Iff.rfl

/-- Definitional unfolding of `IsSlowlyVarying L`. -/
lemma isSlowlyVarying_def (L : ℝ → ℝ) :
    IsSlowlyVarying L =
      ((∀ᶠ x in atTop, 0 < L x) ∧ ∀ c > 0, Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1)) := rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is regularly varying of index $\rho \in \mathbb{R}$
at $+\infty$ if $f(x) > 0$ eventually as $x \to +\infty$ and
$\lim_{x \to +\infty} f(c x) / f(x) = c^\rho$ for every $c > 0$. -/
def IsRegularlyVarying (f : ℝ → ℝ) (ρ : ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < f x) ∧ ∀ c > 0, Tendsto (fun x ↦ f (c * x) / f x) atTop (𝓝 (c ^ ρ))

/-- Characterization of `IsRegularlyVarying f ρ` by eventual positivity and ratio limits at
$+\infty$. -/
@[simp, grind =]
lemma isRegularlyVarying_iff {f : ℝ → ℝ} {ρ : ℝ} :
    IsRegularlyVarying f ρ ↔
      (∀ᶠ x in atTop, 0 < f x) ∧ ∀ c > 0, Tendsto (fun x ↦ f (c * x) / f x) atTop (𝓝 (c ^ ρ)) :=
  Iff.rfl

/-- Definitional unfolding of `IsRegularlyVarying f ρ`. -/
lemma isRegularlyVarying_def (f : ℝ → ℝ) (ρ : ℝ) :
    IsRegularlyVarying f ρ = ((∀ᶠ x in atTop, 0 < f x) ∧
      ∀ c > 0, Tendsto (fun x ↦ f (c * x) / f x) atTop (𝓝 (c ^ ρ))) := rfl

/-- Regular variation of index $0$ at $+\infty$ coincides with slow variation at $+\infty$. -/
lemma isRegularlyVarying_zero_iff {L : ℝ → ℝ} : IsRegularlyVarying L 0 ↔ IsSlowlyVarying L := by
  simp [isRegularlyVarying_iff, isSlowlyVarying_iff]

/-- A function $\ell : \mathbb{R} \to \mathbb{R}$ is slowly varying at $0^+$ if $\ell(u) > 0$
eventually as $u \to 0^+$ and $\lim_{u \to 0^+} \ell(c u) / \ell(u) = 1$ for every $c > 0$. -/
def IsSlowlyVaryingAtZero (ℓ : ℝ → ℝ) : Prop :=
  (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < ℓ u) ∧
    ∀ c > 0, Tendsto (fun u ↦ ℓ (c * u) / ℓ u) (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- Characterization of `IsSlowlyVaryingAtZero ℓ` by eventual positivity and ratio limits at
$0^+$. -/
@[simp, grind =]
lemma isSlowlyVaryingAtZero_iff {ℓ : ℝ → ℝ} :
    IsSlowlyVaryingAtZero ℓ ↔ (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < ℓ u) ∧
      ∀ c > 0, Tendsto (fun u ↦ ℓ (c * u) / ℓ u) (𝓝[>] (0 : ℝ)) (𝓝 1) := Iff.rfl

/-- Definitional unfolding of `IsSlowlyVaryingAtZero ℓ`. -/
lemma isSlowlyVaryingAtZero_def (ℓ : ℝ → ℝ) :
    IsSlowlyVaryingAtZero ℓ = ((∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < ℓ u) ∧
      ∀ c > 0, Tendsto (fun u ↦ ℓ (c * u) / ℓ u) (𝓝[>] (0 : ℝ)) (𝓝 1)) := rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is regularly varying of index $\rho \in \mathbb{R}$
at $0^+$ if $f(u) > 0$ eventually as $u \to 0^+$ and
$\lim_{u \to 0^+} f(c u) / f(u) = c^\rho$ for every $c > 0$. -/
def IsRegularlyVaryingAtZero (f : ℝ → ℝ) (ρ : ℝ) : Prop :=
  (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u) ∧
    ∀ c > 0, Tendsto (fun u ↦ f (c * u) / f u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ ρ))

/-- Characterization of `IsRegularlyVaryingAtZero f ρ` by eventual positivity and ratio limits at
$0^+$. -/
@[simp, grind =]
lemma isRegularlyVaryingAtZero_iff {f : ℝ → ℝ} {ρ : ℝ} :
    IsRegularlyVaryingAtZero f ρ ↔ (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u) ∧
      ∀ c > 0, Tendsto (fun u ↦ f (c * u) / f u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ ρ)) := Iff.rfl

/-- Definitional unfolding of `IsRegularlyVaryingAtZero f ρ`. -/
lemma isRegularlyVaryingAtZero_def (f : ℝ → ℝ) (ρ : ℝ) :
    IsRegularlyVaryingAtZero f ρ = ((∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u) ∧
      ∀ c > 0, Tendsto (fun u ↦ f (c * u) / f u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ ρ))) := rfl

/-- Regular variation of index $0$ at $0^+$ coincides with slow variation at $0^+$. -/
lemma isRegularlyVaryingAtZero_zero_iff {ℓ : ℝ → ℝ} :
    IsRegularlyVaryingAtZero ℓ 0 ↔ IsSlowlyVaryingAtZero ℓ := by
  simp [isRegularlyVaryingAtZero_iff, isSlowlyVaryingAtZero_iff]

/-- A slowly varying function at $+\infty$ is eventually strictly positive. -/
lemma IsSlowlyVarying.eventually_pos {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    ∀ᶠ x in atTop, 0 < L x := hL.1

/-- A slowly varying function at $+\infty$ is eventually nonzero. -/
lemma IsSlowlyVarying.eventually_ne_zero {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    ∀ᶠ x in atTop, L x ≠ 0 := hL.1.mono fun _ hx ↦ hx.ne'

/-- Ratio limit $L(c x) / L(x) \to 1$ as $x \to +\infty$ for a slowly varying function $L$ and
$c > 0$. -/
lemma IsSlowlyVarying.tendsto_div {L : ℝ → ℝ} (hL : IsSlowlyVarying L) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1) := hL.2 c hc

/-- Right-multiplied ratio limit $L(x c) / L(x) \to 1$ as $x \to +\infty$ for a slowly varying
function $L$ and $c > 0$. -/
lemma IsSlowlyVarying.tendsto_div_mul_right {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun x ↦ L (x * c) / L x) atTop (𝓝 1) := by
  simpa only [mul_comm] using hL.tendsto_div hc

/-- Every slowly varying function at $+\infty$ is regularly varying of index $0$. -/
lemma IsSlowlyVarying.isRegularlyVarying {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    IsRegularlyVarying L 0 := isRegularlyVarying_zero_iff.mpr hL

/-- A regularly varying function at $+\infty$ is eventually strictly positive. -/
lemma IsRegularlyVarying.eventually_pos {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ) :
    ∀ᶠ x in atTop, 0 < f x := hf.1

/-- A regularly varying function at $+\infty$ is eventually nonzero. -/
lemma IsRegularlyVarying.eventually_ne_zero {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ) :
    ∀ᶠ x in atTop, f x ≠ 0 := hf.1.mono fun _ hx ↦ hx.ne'

/-- Ratio limit $f(c x) / f(x) \to c^\rho$ as $x \to +\infty$ for a regularly varying function $f$
of index $\rho$ and $c > 0$. -/
lemma IsRegularlyVarying.tendsto_div {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun x ↦ f (c * x) / f x) atTop (𝓝 (c ^ ρ)) := hf.2 c hc

/-- Right-multiplied ratio limit $f(x c) / f(x) \to c^\rho$ as $x \to +\infty$ for a regularly
varying function $f$ of index $\rho$ and $c > 0$. -/
lemma IsRegularlyVarying.tendsto_div_mul_right {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun x ↦ f (x * c) / f x) atTop (𝓝 (c ^ ρ)) := by
  simpa only [mul_comm] using hf.tendsto_div hc

/-- A slowly varying function at $0^+$ is eventually strictly positive. -/
lemma IsSlowlyVaryingAtZero.eventually_pos {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < ℓ u := hℓ.1

/-- A slowly varying function at $0^+$ is eventually nonzero. -/
lemma IsSlowlyVaryingAtZero.eventually_ne_zero {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ℓ u ≠ 0 := hℓ.1.mono fun _ hu ↦ hu.ne'

/-- Ratio limit $\ell(c u) / \ell(u) \to 1$ as $u \to 0^+$ for a slowly varying function $\ell$ at
$0^+$ and $c > 0$. -/
lemma IsSlowlyVaryingAtZero.tendsto_div {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun u ↦ ℓ (c * u) / ℓ u) (𝓝[>] (0 : ℝ)) (𝓝 1) := hℓ.2 c hc

/-- A regularly varying function at $0^+$ is eventually strictly positive. -/
lemma IsRegularlyVaryingAtZero.eventually_pos {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u := hf.1

/-- A regularly varying function at $0^+$ is eventually nonzero. -/
lemma IsRegularlyVaryingAtZero.eventually_ne_zero {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u ≠ 0 :=
  hf.1.mono fun _ hu ↦ hu.ne'

/-- Ratio limit $f(c u) / f(u) \to c^\rho$ as $u \to 0^+$ for a regularly varying function $f$ at
$0^+$ of index $\rho$ and $c > 0$. -/
lemma IsRegularlyVaryingAtZero.tendsto_div {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u ↦ f (c * u) / f u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ ρ)) := hf.2 c hc

/-- Regular variation at $+\infty$ is invariant under eventual equality along `atTop`. -/
theorem IsRegularlyVarying.congr {f₁ f₂ : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f₁ ρ) (heq : f₁ =ᶠ[atTop] f₂) : IsRegularlyVarying f₂ ρ := by
  refine ⟨hf.1.mp (heq.mono fun _ h hpos ↦ h ▸ hpos), fun c hc ↦ ?_⟩
  have hmul : ∀ᶠ x in atTop, f₁ (c * x) = f₂ (c * x) :=
    (tendsto_id.const_mul_atTop hc).eventually heq
  exact (hf.tendsto_div hc).congr' (hmul.mp (heq.mono fun _ h₂ h₁ ↦ by dsimp only; rw [h₁, h₂]))

/-- Slow variation at $+\infty$ is invariant under eventual equality along `atTop`. -/
theorem IsSlowlyVarying.congr {L₁ L₂ : ℝ → ℝ}
    (hL : IsSlowlyVarying L₁) (heq : L₁ =ᶠ[atTop] L₂) : IsSlowlyVarying L₂ :=
  isRegularlyVarying_zero_iff.mp ((isRegularlyVarying_zero_iff.mpr hL).congr heq)

/-- Regular variation at $0^+$ is invariant under eventual equality along `𝓝[>] 0`. -/
theorem IsRegularlyVaryingAtZero.congr {f₁ f₂ : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f₁ ρ) (heq : f₁ =ᶠ[𝓝[>] (0 : ℝ)] f₂) :
    IsRegularlyVaryingAtZero f₂ ρ := by
  refine ⟨hf.1.mp (heq.mono fun _ h hpos ↦ h ▸ hpos), fun c hc ↦ ?_⟩
  have hmul : Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_mul c).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun u hu ↦ mul_pos hc hu⟩
  exact (hf.tendsto_div hc).congr'
    ((hmul.eventually heq).mp (heq.mono fun _ h₂ h₁ ↦ by rw [h₁, h₂]))

/-- Slow variation at $0^+$ is invariant under eventual equality along `𝓝[>] 0`. -/
theorem IsSlowlyVaryingAtZero.congr {ℓ₁ ℓ₂ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ₁) (heq : ℓ₁ =ᶠ[𝓝[>] (0 : ℝ)] ℓ₂) : IsSlowlyVaryingAtZero ℓ₂ :=
  isRegularlyVaryingAtZero_zero_iff.mp ((isRegularlyVaryingAtZero_zero_iff.mpr hℓ).congr heq)

/-- Inversion duality: $f$ is regularly varying of index $\rho$ at $+\infty$ if and only if
$u \mapsto f(u^{-1})$ is regularly varying of index $-\rho$ at $0^+$. -/
theorem isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv {f : ℝ → ℝ} {ρ : ℝ} :
    IsRegularlyVarying f ρ ↔ IsRegularlyVaryingAtZero (fun u ↦ f u⁻¹) (-ρ) := by
  refine ⟨fun hf ↦ ⟨tendsto_inv_nhdsGT_zero.eventually hf.1, fun c hc ↦ ?_⟩,
    fun hf ↦ ⟨(tendsto_inv_atTop_nhdsGT_zero.eventually hf.1).mono fun x hx ↦ by simpa using hx,
      fun c hc ↦ ?_⟩⟩
  · have hlim := (hf.tendsto_div (inv_pos.mpr hc)).comp tendsto_inv_nhdsGT_zero
    rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le] at hlim
    exact hlim.congr fun u ↦ by
      dsimp only [Function.comp_apply]; rw [mul_inv_rev, mul_comm u⁻¹ c⁻¹]
  · have hlim := (hf.tendsto_div (inv_pos.mpr hc)).comp tendsto_inv_atTop_nhdsGT_zero
    rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv] at hlim
    exact hlim.congr fun x ↦ by
      dsimp only [Function.comp_apply]; rw [← mul_inv_rev, inv_inv, inv_inv, mul_comm x c]

/-- Inversion duality for slow variation: $L$ is slowly varying at $+\infty$ if and only if
$u \mapsto L(u^{-1})$ is slowly varying at $0^+$. -/
theorem isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv {L : ℝ → ℝ} :
    IsSlowlyVarying L ↔ IsSlowlyVaryingAtZero (fun u ↦ L u⁻¹) := by
  rw [← isRegularlyVarying_zero_iff, isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv, neg_zero,
    isRegularlyVaryingAtZero_zero_iff]

/-- Symmetric inversion duality at $0^+$. -/
theorem isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv {f : ℝ → ℝ} {ρ : ℝ} :
    IsRegularlyVaryingAtZero f ρ ↔ IsRegularlyVarying (fun x ↦ f x⁻¹) (-ρ) := by
  rw [isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv, neg_neg]
  exact ⟨fun h ↦ h.congr (Eventually.of_forall fun u ↦ by simp),
    fun h ↦ h.congr (Eventually.of_forall fun u ↦ by simp)⟩

/-- Symmetric inversion duality for slow variation at $0^+$. -/
theorem isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv {ℓ : ℝ → ℝ} :
    IsSlowlyVaryingAtZero ℓ ↔ IsSlowlyVarying (fun x ↦ ℓ x⁻¹) := by
  rw [← isRegularlyVaryingAtZero_zero_iff, isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv,
    neg_zero, isRegularlyVarying_zero_iff]

/-- Canonical decomposition: $f$ is regularly varying of index $\rho$ at $+\infty$ if and only if
$x \mapsto x^{-\rho} f(x)$ is slowly varying at $+\infty$. -/
theorem isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul {f : ℝ → ℝ} {ρ : ℝ} :
    IsRegularlyVarying f ρ ↔ IsSlowlyVarying (fun x ↦ x ^ (-ρ) * f x) := by
  refine ⟨fun hf ↦ ⟨?_, fun c hc ↦ ?_⟩, fun hL ↦ ⟨?_, fun c hc ↦ ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hf.1] with x hx hfx
    exact mul_pos (Real.rpow_pos_of_pos hx _) hfx
  · have hlim := (tendsto_const_nhds (x := c ^ (-ρ))).mul (hf.tendsto_div hc)
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.mul_rpow hc.le hx.le]; field_simp [(Real.rpow_pos_of_pos hx (-ρ)).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.1] with x hx hLx
    exact pos_of_mul_pos_right hLx (Real.rpow_nonneg hx.le _)
  · have hlim := (tendsto_const_nhds (x := c ^ ρ)).mul (hL.tendsto_div hc)
    rw [mul_one] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.mul_rpow hc.le hx.le]
    have hcr : c ^ ρ * c ^ (-ρ) = 1 := by rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    calc c ^ ρ * (c ^ (-ρ) * x ^ (-ρ) * f (c * x) / (x ^ (-ρ) * f x))
        = (c ^ ρ * c ^ (-ρ)) * (x ^ (-ρ) / x ^ (-ρ)) * (f (c * x) / f x) := by ring
      _ = f (c * x) / f x := by
        rw [hcr, div_self (Real.rpow_pos_of_pos hx _).ne', one_mul, one_mul]

/-- Multiplying a slowly varying function $L$ by $x^\rho$ produces a regularly varying function of
index $\rho$. -/
theorem IsSlowlyVarying.rpow_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (ρ : ℝ) :
    IsRegularlyVarying (fun x ↦ x ^ ρ * L x) ρ := by
  rw [isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul]
  refine hL.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only; rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Uniqueness of the index of regular variation. -/
theorem IsRegularlyVarying.index_unique {f : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hf₁ : IsRegularlyVarying f ρ₁) (hf₂ : IsRegularlyVarying f ρ₂) : ρ₁ = ρ₂ := by
  have hlog := congr_arg Real.log (tendsto_nhds_unique (hf₁.tendsto_div two_pos)
    (hf₂.tendsto_div two_pos))
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at hlog
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hlog

/-- Regular variation is preserved under asymptotic equivalence `~[atTop]`. -/
theorem IsRegularlyVarying.of_isEquivalent {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hfg : g ~[atTop] f) : IsRegularlyVarying g ρ := by
  have hlim1 : Tendsto (fun x ↦ g x / f x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hf.eventually_ne_zero).mp hfg
  have hg_pos : ∀ᶠ x in atTop, 0 < g x := by
    filter_upwards [hf.1, hlim1.eventually (lt_mem_nhds zero_lt_one)] with x hfx hdiv
    exact (div_pos_iff_of_pos_right hfx).mp hdiv
  refine ⟨hg_pos, fun c hc ↦ ?_⟩
  have hlim_c : Tendsto (fun x ↦ g (c * x) / f (c * x)) atTop (𝓝 1) :=
    hlim1.comp (tendsto_id.const_mul_atTop hc)
  have hprod := (hlim_c.mul (hf.tendsto_div hc)).mul (hlim1.inv₀ one_ne_zero)
  rw [one_mul, inv_one, mul_one] at hprod
  have hfc_ne : ∀ᶠ x in atTop, f (c * x) ≠ 0 :=
    (tendsto_id.const_mul_atTop hc).eventually hf.eventually_ne_zero
  refine hprod.congr' ?_
  filter_upwards [hf.eventually_ne_zero, hfc_ne, hg_pos] with x hfx hfcx hgx
  field_simp [hfx, hfcx, hgx.ne']

/-- Slow variation is preserved under asymptotic equivalence `~[atTop]`. -/
theorem IsSlowlyVarying.of_isEquivalent {L₁ L₂ : ℝ → ℝ}
    (hL : IsSlowlyVarying L₁) (heq : L₂ ~[atTop] L₁) : IsSlowlyVarying L₂ :=
  isRegularlyVarying_zero_iff.mp (hL.isRegularlyVarying.of_isEquivalent heq)

/-- Any function converging to a finite strictly positive limit at $+\infty$ is slowly varying. -/
theorem IsSlowlyVarying.of_tendsto_nhds {L : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hL : Tendsto L atTop (𝓝 a)) : IsSlowlyVarying L :=
  (show IsSlowlyVarying (fun _ ↦ a) from
      ⟨Eventually.of_forall fun _ ↦ ha, fun _ _ ↦ by simp [ha.ne']⟩)
    |>.of_isEquivalent ((isEquivalent_const_iff_tendsto ha.ne').mpr hL)

/-- Every positive constant $c > 0$ is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_const {c : ℝ} (hc : 0 < c) : IsSlowlyVarying (fun _ ↦ c) :=
  IsSlowlyVarying.of_tendsto_nhds hc tendsto_const_nhds

/-- Every positive constant $c > 0$ is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_const {c : ℝ} (hc : 0 < c) : IsSlowlyVaryingAtZero (fun _ ↦ c) :=
  isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp (isSlowlyVarying_const hc)

/-- The natural logarithm $x \mapsto \log x$ is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_log : IsSlowlyVarying Real.log := by
  refine ⟨(eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ Real.log_pos hx, fun c hc ↦ ?_⟩
  have hlim : Tendsto (fun x : ℝ ↦ 1 + Real.log c / Real.log x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  rw [add_zero] at hlim
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.log_mul hc.ne' (zero_lt_one.trans hx).ne', add_div, div_self (Real.log_pos hx).ne',
    add_comm]

/-- For every $\rho \in \mathbb{R}$, $x \mapsto x^\rho$ is regularly varying of index $\rho$. -/
theorem isRegularlyVarying_rpow (ρ : ℝ) : IsRegularlyVarying (fun x : ℝ ↦ x ^ ρ) ρ := by
  simpa only [mul_one] using (isSlowlyVarying_const zero_lt_one).rpow_mul ρ

/-- Product closure for regularly varying functions. -/
theorem IsRegularlyVarying.mul {f g : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hf : IsRegularlyVarying f ρ₁) (hg : IsRegularlyVarying g ρ₂) :
    IsRegularlyVarying (fun x ↦ f x * g x) (ρ₁ + ρ₂) := by
  refine ⟨hf.1.and hg.1 |>.mono fun _ ⟨h₁, h₂⟩ ↦ mul_pos h₁ h₂, fun c hc ↦ ?_⟩
  have hlim := (hf.tendsto_div hc).mul (hg.tendsto_div hc)
  rw [← Real.rpow_add hc] at hlim
  exact hlim.congr fun x ↦ (mul_div_mul_comm _ _ _ _).symm

/-- Product closure for slowly varying functions. -/
theorem IsSlowlyVarying.mul {L₁ L₂ : ℝ → ℝ}
    (h₁ : IsSlowlyVarying L₁) (h₂ : IsSlowlyVarying L₂) :
    IsSlowlyVarying (fun x ↦ L₁ x * L₂ x) := by
  rw [← isRegularlyVarying_zero_iff, ← add_zero (0 : ℝ)]
  exact h₁.isRegularlyVarying.mul h₂.isRegularlyVarying

/-- Positive scalar multiple of a slowly varying function. -/
theorem IsSlowlyVarying.const_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L) {a : ℝ} (ha : 0 < a) :
    IsSlowlyVarying (fun x ↦ a * L x) := (isSlowlyVarying_const ha).mul hL

/-- Reciprocal closure for regularly varying functions. -/
theorem IsRegularlyVarying.inv {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ) :
    IsRegularlyVarying (fun x ↦ (f x)⁻¹) (-ρ) := by
  refine ⟨hf.1.mono fun _ hx ↦ inv_pos.mpr hx, fun c hc ↦ ?_⟩
  have hlim := (hf.tendsto_div hc).inv₀ (Real.rpow_pos_of_pos hc ρ).ne'
  rw [← Real.rpow_neg hc.le] at hlim
  exact hlim.congr fun x ↦ by dsimp only; rw [inv_div, inv_div_inv]

/-- Reciprocal closure for slowly varying functions. -/
theorem IsSlowlyVarying.inv {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    IsSlowlyVarying (fun x ↦ (L x)⁻¹) := by
  rw [← isRegularlyVarying_zero_iff, ← neg_zero]; exact hL.isRegularlyVarying.inv

/-- The reciprocal logarithm $x \mapsto (\log x)^{-1}$ is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_inv_log : IsSlowlyVarying (fun x ↦ (Real.log x)⁻¹) :=
  isSlowlyVarying_log.inv

/-- Quotient closure for regularly varying functions. -/
theorem IsRegularlyVarying.div {f g : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hf : IsRegularlyVarying f ρ₁) (hg : IsRegularlyVarying g ρ₂) :
    IsRegularlyVarying (fun x ↦ f x / g x) (ρ₁ - ρ₂) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul hg.inv

/-- Quotient closure for slowly varying functions. -/
theorem IsSlowlyVarying.div {L₁ L₂ : ℝ → ℝ}
    (h₁ : IsSlowlyVarying L₁) (h₂ : IsSlowlyVarying L₂) :
    IsSlowlyVarying (fun x ↦ L₁ x / L₂ x) := by
  simpa only [div_eq_mul_inv] using h₁.mul h₂.inv

/-- Real power closure for regularly varying functions. -/
theorem IsRegularlyVarying.rpow_const {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (α : ℝ) :
    IsRegularlyVarying (fun x ↦ (f x) ^ α) (α * ρ) := by
  refine ⟨hf.1.mono fun _ hx ↦ Real.rpow_pos_of_pos hx α, fun c hc ↦ ?_⟩
  have hlim := (hf.tendsto_div hc).rpow_const (p := α) (Or.inl (Real.rpow_pos_of_pos hc ρ).ne')
  rw [← Real.rpow_mul hc.le, mul_comm ρ α] at hlim
  refine hlim.congr' ?_
  filter_upwards [hf.1, (tendsto_id.const_mul_atTop hc).eventually hf.1] with x hfx hfcx
  exact Real.div_rpow hfcx.le hfx.le α

/-- Real power closure for slowly varying functions. -/
theorem IsSlowlyVarying.rpow_const {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (α : ℝ) :
    IsSlowlyVarying (fun x ↦ (L x) ^ α) := by
  rw [← isRegularlyVarying_zero_iff, ← mul_zero α]; exact hL.isRegularlyVarying.rpow_const α

/-- Sum closure for regularly varying functions of the same index $\rho$. -/
theorem IsRegularlyVarying.add {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hg : IsRegularlyVarying g ρ) :
    IsRegularlyVarying (fun x ↦ f x + g x) ρ := by
  refine ⟨hf.1.and hg.1 |>.mono fun _ ⟨h₁, h₂⟩ ↦ add_pos h₁ h₂, fun c hc ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    hf.1.and <| hg.1.and <| ((hf.tendsto_div hc).eventually (Metric.ball_mem_nhds _ hε)).and
      ((hg.tendsto_div hc).eventually (Metric.ball_mem_nhds _ hε))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hfx, hgx, hdf, hdg⟩ := hX x hx
  rw [Real.dist_eq] at hdf hdg
  have hsum : 0 < f x + g x := add_pos hfx hgx
  have h1 := (div_lt_iff₀ hfx).mp (by rwa [div_sub' hfx.ne', abs_div, abs_of_pos hfx] at hdf)
  have h2 := (div_lt_iff₀ hgx).mp (by rwa [div_sub' hgx.ne', abs_div, abs_of_pos hgx] at hdg)
  dsimp only
  rw [Real.dist_eq, div_sub' hsum.ne', abs_div, abs_of_pos hsum, div_lt_iff₀ hsum,
    show f (c * x) + g (c * x) - (f x + g x) * c ^ ρ =
      (f (c * x) - f x * c ^ ρ) + (g (c * x) - g x * c ^ ρ) by ring]
  linarith [abs_add_le (f (c * x) - f x * c ^ ρ) (g (c * x) - g x * c ^ ρ)]

/-- Sum closure for slowly varying functions. -/
theorem IsSlowlyVarying.add {L₁ L₂ : ℝ → ℝ}
    (h₁ : IsSlowlyVarying L₁) (h₂ : IsSlowlyVarying L₂) :
    IsSlowlyVarying (fun x ↦ L₁ x + L₂ x) :=
  isRegularlyVarying_zero_iff.mp (h₁.isRegularlyVarying.add h₂.isRegularlyVarying)

/-- The exponential function is not regularly varying of any index $\rho \in \mathbb{R}$. -/
theorem not_isRegularlyVarying_exp (ρ : ℝ) : ¬ IsRegularlyVarying Real.exp ρ := fun h ↦ by
  have h2 := h.tendsto_div two_pos
  have heq : (fun x : ℝ ↦ Real.exp (2 * x) / Real.exp x) = Real.exp := by
    ext x; rw [← Real.exp_sub]; congr 1; ring
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_exp_atTop _ (heq ▸ h2)

/-- The exponential function is not slowly varying at $+\infty$. -/
theorem not_isSlowlyVarying_exp : ¬ IsSlowlyVarying Real.exp :=
  fun h ↦ not_isRegularlyVarying_exp 0 h.isRegularlyVarying

/-- Non-vacuity witness for `IsSlowlyVarying`. -/
theorem exists_isSlowlyVarying : ∃ L : ℝ → ℝ, IsSlowlyVarying L := ⟨Real.log, isSlowlyVarying_log⟩

/-- Non-tautology witness for `IsSlowlyVarying`. -/
theorem exists_not_isSlowlyVarying : ∃ L : ℝ → ℝ, ¬ IsSlowlyVarying L :=
  ⟨Real.exp, not_isSlowlyVarying_exp⟩

/-- Non-vacuity witness for `IsRegularlyVarying`. -/
theorem exists_isRegularlyVarying (ρ : ℝ) : ∃ f : ℝ → ℝ, IsRegularlyVarying f ρ :=
  ⟨fun x ↦ x ^ ρ, isRegularlyVarying_rpow ρ⟩

/-- Non-tautology witness for `IsRegularlyVarying`. -/
theorem exists_not_isRegularlyVarying (ρ : ℝ) : ∃ f : ℝ → ℝ, ¬ IsRegularlyVarying f ρ :=
  ⟨Real.exp, not_isRegularlyVarying_exp ρ⟩

/-- Non-vacuity witness for `IsSlowlyVaryingAtZero`. -/
theorem exists_isSlowlyVaryingAtZero : ∃ ℓ : ℝ → ℝ, IsSlowlyVaryingAtZero ℓ :=
  ⟨fun u ↦ Real.log u⁻¹, isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp isSlowlyVarying_log⟩

/-- Non-tautology witness for `IsSlowlyVaryingAtZero`. -/
theorem exists_not_isSlowlyVaryingAtZero : ∃ ℓ : ℝ → ℝ, ¬ IsSlowlyVaryingAtZero ℓ :=
  ⟨fun u ↦ Real.exp u⁻¹, fun h ↦ not_isSlowlyVarying_exp <|
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp h).congr
      (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Non-vacuity witness for `IsRegularlyVaryingAtZero`. -/
theorem exists_isRegularlyVaryingAtZero (ρ : ℝ) : ∃ f : ℝ → ℝ, IsRegularlyVaryingAtZero f ρ :=
  ⟨fun u ↦ (u⁻¹) ^ (-ρ), by
    simpa only [neg_neg] using
      isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv.mp (isRegularlyVarying_rpow (-ρ))⟩

/-- Non-tautology witness for `IsRegularlyVaryingAtZero`. -/
theorem exists_not_isRegularlyVaryingAtZero (ρ : ℝ) :
    ∃ f : ℝ → ℝ, ¬ IsRegularlyVaryingAtZero f ρ :=
  ⟨fun u ↦ Real.exp u⁻¹, fun h ↦ not_isRegularlyVarying_exp (-ρ) <|
    (isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp h).congr
      (Eventually.of_forall fun _ ↦ by simp)⟩

/-! ### 2. Karamata's Uniform Convergence Theorem and Potter Bounds -/

private lemma tendstoUniformlyOn_sub_of_measurable {g : ℝ → ℝ} (hg : Measurable g)
    (hlim : ∀ s : ℝ, Tendsto (fun u ↦ g (u + s) - g u) atTop (𝓝 0)) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ g (u + s) - g u) (fun _ ↦ 0) atTop (Icc (-B) B) := by
  by_contra h_not
  rw [Metric.tendstoUniformlyOn_iff] at h_not; push Not at h_not
  obtain ⟨ε, hε, h_bad⟩ := h_not
  have h_seq : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (-B) B ∧
      ε ≤ |g (p.1 + p.2) - g p.1| := fun n ↦ by
    obtain ⟨u, hu, s, hs, hd⟩ := Filter.frequently_atTop.mp h_bad n
    exact ⟨(u, s), hu, hs, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
  choose p hp_ge hp_mem hp_dist using h_seq
  let u : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℝ := fun n ↦ (p n).2
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono hp_ge tendsto_natCast_atTop_atTop
  have hus_top : Tendsto (fun n ↦ u n + s n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [u, s]; linarith [(hp_mem n).1])
      (hu_top.atTop_add (tendsto_const_nhds (x := -B)))
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨t₁, _, _, ht₁_le, ht₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (fun n ↦
      ((hg.comp (measurable_const.add measurable_id)).sub measurable_const).stronglyMeasurable)
    stronglyMeasurable_const (s := Icc (-B) (B + 1)) measurableSet_Icc measure_Icc_lt_top.ne
    (Eventually.of_forall fun y _ ↦ (hlim y).comp hu_top) hδ
  obtain ⟨t₂, _, _, ht₂_le, ht₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (fun n ↦
      ((hg.comp (measurable_const.add measurable_id)).sub measurable_const).stronglyMeasurable)
    stronglyMeasurable_const (s := Icc (0 : ℝ) 1) measurableSet_Icc measure_Icc_lt_top.ne
    (Eventually.of_forall fun z _ ↦ (hlim z).comp hus_top) hδ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht₁_unif (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht₂_unif (ε / 2) (half_pos hε))
  let n : ℕ := max N₁ N₂
  let F : Set ℝ := Icc (0 : ℝ) 1 \ t₂
  let K : Set ℝ := (fun z ↦ s n + z) '' F
  have hF_vol : ENNReal.ofReal (2 / 3) ≤ volume F := by
    have h_union : ENNReal.ofReal 1 ≤ volume F + volume t₂ :=
      (by simp [Real.volume_Icc] : volume (Icc (0 : ℝ) 1) = ENNReal.ofReal 1).symm.trans_le
        ((measure_mono fun x hx ↦ (em (x ∈ t₂)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩).trans
          (measure_union_le F t₂))
    have h23 : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (h23.trans_le (h_union.trans (add_le_add_right ht₂_le (volume F))))
  have hK_vol : volume K = volume F := by simp only [K, Set.image_add_left, measure_preimage_add]
  have hK_sub : K ⊆ Icc (-B) (B + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by linarith [(hp_mem n).1, hz.1.1], by linarith [(hp_mem n).2, hz.1.2]⟩
  have hKE : (K ∩ (Icc (-B) (B + 1) \ t₁)).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hK_t₁ : K ⊆ t₁ := fun y hyK ↦ by
      by_contra hyt₁; exact h_empty.subset ⟨hyK, hK_sub hyK, hyt₁⟩
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      (hF_vol.trans (hK_vol.symm.trans_le ((measure_mono hK_t₁).trans ht₁_le)))
    norm_num at h_real
  obtain ⟨_, ⟨z, hzF, rfl⟩, hyE⟩ := hKE
  have h1 : |g (u n + (s n + z)) - g (u n)| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hN₁ n (le_max_left _ _) (s n + z) hyE
  have h2 : |g (u n + s n + z) - g (u n + s n)| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hN₂ n (le_max_right _ _) z hzF
  have h_eq : g (u n + s n) - g (u n) =
      (g (u n + (s n + z)) - g (u n)) - (g (u n + s n + z) - g (u n + s n)) := by
    rw [add_assoc]; ring
  exact lt_irrefl ε ((hp_dist n).trans_lt (h_eq ▸ (abs_sub _ _).trans_lt (by linarith)))

/-- Logarithmic uniform convergence on $[-B, B]$ for Borel measurable slowly varying $L$. -/
theorem IsSlowlyVarying.tendstoUniformlyOn_log_exp_sub {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ Real.log (L (Real.exp (u + s))) - Real.log (L (Real.exp u)))
      (fun _ ↦ 0) atTop (Icc (-B) B) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  refine tendstoUniformlyOn_sub_of_measurable
    (Real.measurable_log.comp (hmeas.comp Real.measurable_exp)) (fun s ↦ ?_) B
  have h_log := (Real.continuousAt_log one_ne_zero).tendsto.comp (hL.tendsto_div (Real.exp_pos s))
  rw [Function.comp_def, Real.log_one] at h_log
  refine (h_log.comp Real.tendsto_exp_atTop).congr' ?_
  have h_pos_s : ∀ᶠ x in atTop, 0 < L (Real.exp s * x) :=
    (tendsto_id.const_mul_atTop (Real.exp_pos s)).eventually hL.1
  filter_upwards [Real.tendsto_exp_atTop.eventually hL.1,
    Real.tendsto_exp_atTop.eventually h_pos_s] with u hu hus
  dsimp only [Function.comp_apply, g]
  rw [add_comm u s, Real.exp_add, Real.log_div hus.ne' hu.ne']

/-- Karamata's Uniform Convergence Theorem: for Borel measurable slowly varying $L$ and $a > 0$,
$L(c x) / L(x) \to 1$ uniformly for $c \in [a, b]$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.tendstoUniformlyOn_div {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x c ↦ L (c * x) / L x) (fun _ ↦ 1) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · let B : ℝ := max |Real.log a| |Real.log b|
    have h_unif_g := hL.tendstoUniformlyOn_log_exp_sub hmeas B
    rw [Metric.tendstoUniformlyOn_iff] at h_unif_g ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_exp⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt (x := 0)) ε hε
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (h_unif_g δ hδ_pos)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.1
    refine eventually_atTop.mpr ⟨max (max 1 (Real.exp U₀)) (max T₀ (T₀ / a)), fun x hx c hc ↦ ?_⟩
    have hx_pos : 0 < x :=
      zero_lt_one.trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans hx)
    have hc_pos : 0 < c := ha.trans_le hc.1
    have hLx : 0 < L x := hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    have hLcx : 0 < L (c * x) := hT₀ (c * x)
      (((div_le_iff₀ ha).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hx)).trans
        (by nlinarith [hc.1]))
    have hlog_x : U₀ ≤ Real.log x := by
      rw [← Real.log_exp U₀]
      exact Real.log_le_log (Real.exp_pos U₀)
        (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
    have hlog_c : Real.log c ∈ Icc (-B) B :=
      ⟨by linarith [Real.log_le_log ha hc.1, neg_abs_le (Real.log a),
            le_max_left |Real.log a| |Real.log b|],
       by linarith [Real.log_le_log hc_pos hc.2, le_abs_self (Real.log b),
            le_max_right |Real.log a| |Real.log b|]⟩
    have h_step := hU₀ (Real.log x) hlog_x (Real.log c) hlog_c
    rw [dist_comm] at h_step
    have h_exp_step := hδ_exp h_step
    rw [Real.exp_zero, dist_comm, Real.exp_sub, add_comm (Real.log x) (Real.log c), Real.exp_add,
      Real.exp_log hx_pos, Real.exp_log hc_pos, Real.exp_log hLcx, Real.exp_log hLx] at h_exp_step
    exact h_exp_step
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

/-- Right-multiplication form of Karamata's Uniform Convergence Theorem for $L(x c) / L(x)$. -/
theorem IsSlowlyVarying.tendstoUniformlyOn_div_mul_right {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x c ↦ L (x * c) / L x) (fun _ ↦ 1) atTop (Icc a b) := by
  simpa only [mul_comm] using hL.tendstoUniformlyOn_div hmeas ha

/-- Uniform Convergence Theorem for Borel measurable regularly varying functions on $[a, b]$
($a > 0$). -/
theorem IsRegularlyVarying.tendstoUniformlyOn_div {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x c ↦ f (c * x) / f x) (fun c ↦ c ^ ρ) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · let L : ℝ → ℝ := fun x ↦ x ^ (-ρ) * f x
    have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
    have hL_unif := hL.tendstoUniformlyOn_div ((measurable_id.pow_const (-ρ)).mul hmeas) ha (b := b)
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun c (hc : c ∈ Icc a b) ↦
        Or.inl (ha.trans_le hc.1).ne')).bddAbove
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    rw [Metric.tendstoUniformlyOn_iff] at hL_unif ⊢
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL_unif (ε / M') (div_pos hε hM'_pos)]
      with x hx0 hLx c hc
    have hc_pos : 0 < c := ha.trans_le hc.1
    have hcp_pos : 0 < c ^ ρ := Real.rpow_pos_of_pos hc_pos ρ
    have h_ident : f (c * x) / f x = c ^ ρ * (L (c * x) / L x) := by
      dsimp only [L]; rw [Real.mul_rpow hc_pos.le hx0.le]
      have hcr : c ^ ρ * c ^ (-ρ) = 1 := by
        rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
      calc f (c * x) / f x
          = (c ^ ρ * c ^ (-ρ)) * (x ^ (-ρ) / x ^ (-ρ)) * (f (c * x) / f x) := by
            rw [hcr, div_self (Real.rpow_pos_of_pos hx0 _).ne', one_mul, one_mul]
        _ = c ^ ρ * (c ^ (-ρ) * x ^ (-ρ) * f (c * x) / (x ^ (-ρ) * f x)) := by ring
    rw [h_ident, Real.dist_eq,
      show c ^ ρ - c ^ ρ * (L (c * x) / L x) = c ^ ρ * (1 - L (c * x) / L x) by ring,
      abs_mul, abs_of_pos hcp_pos, abs_sub_comm]
    have hstep : |L (c * x) / L x - 1| < ε / M' := by
      simpa [Real.dist_eq, abs_sub_comm] using hLx c hc
    calc c ^ ρ * |L (c * x) / L x - 1|
        ≤ M' * |L (c * x) / L x - 1| :=
          mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hc)).trans (le_max_left M 1))
            (abs_nonneg _)
      _ < M' * (ε / M') := mul_lt_mul_of_pos_left hstep hM'_pos
      _ = ε := mul_div_cancel₀ ε hM'_pos.ne'
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

/-- Two-variable Potter bound of index $\rho \in \mathbb{R}$. -/
def HasPotterBound (f : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A > 0, ∃ T > 0, (∀ x ≥ T, 0 < f x) ∧
    ∀ x ≥ T, ∀ y ≥ T, f y / f x ≤ A * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ))

/-- Characterization of `HasPotterBound f ρ` by the two-variable Potter inequality. -/
@[simp, grind =]
lemma hasPotterBound_iff {f : ℝ → ℝ} {ρ : ℝ} :
    HasPotterBound f ρ ↔
      ∀ δ : ℝ, 0 < δ → ∃ A > 0, ∃ T > 0, (∀ x ≥ T, 0 < f x) ∧
        ∀ x ≥ T, ∀ y ≥ T, f y / f x ≤ A * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ)) :=
  Iff.rfl

/-- Definitional unfolding of `HasPotterBound f ρ`. -/
lemma hasPotterBound_def (f : ℝ → ℝ) (ρ : ℝ) :
    HasPotterBound f ρ = (∀ δ : ℝ, 0 < δ → ∃ A > 0, ∃ T > 0, (∀ x ≥ T, 0 < f x) ∧
      ∀ x ≥ T, ∀ y ≥ T, f y / f x ≤ A * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ))) := rfl

/-- Subadditive growth bound on $[u_0, \infty)$ from unit-step and fractional-step bounds. -/
lemma abs_sub_le_nat_add_of_unit_bound {g : ℝ → ℝ} {u₀ B₁ B₂ : ℝ}
    (h_unit1 : ∀ w ≥ u₀, |g (w + 1) - g w| ≤ B₁)
    (h_unit_r : ∀ w ≥ u₀, ∀ r ∈ Icc (0 : ℝ) 1, |g (w + r) - g w| ≤ B₂)
    {u v : ℝ} (hu : u₀ ≤ u) (huv : u ≤ v) :
    |g v - g u| ≤ ⌊v - u⌋₊ * B₁ + B₂ := by
  have h_nat : ∀ k : ℕ, |g (u + k) - g u| ≤ k * B₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := h_unit1 (u + k) (le_add_of_le_of_nonneg hu (Nat.cast_nonneg k))
      have heq : g (u + (k + 1 : ℕ)) - g u =
          (g (u + k) - g u) + (g ((u + k) + 1) - g (u + k)) := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]; ring
      rw [heq, Nat.cast_add, Nat.cast_one, add_one_mul]
      exact (abs_add_le _ _).trans (add_le_add ih h1)
  let k : ℕ := ⌊v - u⌋₊
  let r : ℝ := (v - u) - k
  have hk_le : (k : ℝ) ≤ v - u := Nat.floor_le (sub_nonneg.mpr huv)
  have h_rem := h_unit_r (u + k) (le_add_of_le_of_nonneg hu (Nat.cast_nonneg k)) r
    ⟨sub_nonneg.mpr hk_le, by dsimp only [r, k]; linarith [Nat.lt_floor_add_one (v - u)]⟩
  have heq : g v - g u = (g (u + k) - g u) + (g ((u + k) + r) - g (u + k)) := by
    have hv : (u + k) + r = v := by dsimp only [r]; ring
    rw [hv]; ring
  exact heq ▸ (abs_add_le _ _).trans (add_le_add (h_nat k) h_rem)

/-- Sharp arbitrary-$A > 1$ two-variable Potter bound for Borel measurable slowly varying $L$. -/
theorem IsSlowlyVarying.exists_potter_bound {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {A : ℝ} (hA : 1 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < L x) ∧
      ∀ x ≥ T, ∀ y ≥ T, L y / L x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_log_exp_sub hmeas 1)
    (min δ (Real.log A)) (lt_min hδ (Real.log_pos hA)))
  have h_unit : ∀ w ≥ U₁, ∀ s ∈ Icc (0 : ℝ) 1, |g (w + s) - g w| ≤ min δ (Real.log A) := by
    intro w hw s hs
    have hd := hU₁ w hw s ⟨by linarith [hs.1], hs.2⟩
    rw [Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
  have h_pair : ∀ u ≥ U₁, ∀ v ≥ u, |g v - g u| ≤ δ * (v - u) + Real.log A := fun u hu v huv ↦ by
    have hstep := abs_sub_le_nat_add_of_unit_bound
      (fun w hw ↦ (h_unit w hw 1 ⟨zero_le_one, le_rfl⟩).trans (min_le_left _ _))
      (fun w hw r hr ↦ (h_unit w hw r hr).trans (min_le_right _ _)) hu huv
    have hk_le : (⌊v - u⌋₊ : ℝ) ≤ v - u := Nat.floor_le (sub_nonneg.mpr huv)
    nlinarith
  have h_symm : ∀ u ≥ U₁, ∀ v ≥ U₁, |g v - g u| ≤ δ * |v - u| + Real.log A := fun u hu v hv ↦ by
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact h_pair u hu v huv
    · rw [abs_sub_comm, abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h_pair v hv u hvu
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.1
  let T : ℝ := max 1 (max T₀ (Real.exp U₁))
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hpos_T : ∀ x ≥ T, 0 < L x :=
    fun x hx ↦ hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  refine ⟨T, hT_pos, hpos_T, fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hy_pos : 0 < y := hT_pos.trans_le hy
  have hlog_x : U₁ ≤ Real.log x := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁) (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hlog_y : U₁ ≤ Real.log y := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁) (((le_max_right _ _).trans (le_max_right _ _)).trans hy)
  have h_bound := (le_abs_self _).trans (h_symm (Real.log x) hlog_x (Real.log y) hlog_y)
  dsimp only [g] at h_bound
  rw [Real.exp_log hx_pos, Real.exp_log hy_pos, ← Real.log_div hy_pos.ne' hx_pos.ne'] at h_bound
  have hyx_pos : 0 < y / x := div_pos hy_pos hx_pos
  have h_max : Real.exp (δ * |Real.log (y / x)|) ≤ max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
    rcases le_total 0 (Real.log (y / x)) with hlog | hlog
    · rw [abs_of_nonneg hlog, mul_comm, ← Real.rpow_def_of_pos hyx_pos]; exact le_max_left _ _
    · rw [abs_of_nonpos hlog, mul_neg, ← neg_mul, mul_comm (-δ), ← Real.rpow_def_of_pos hyx_pos]
      exact le_max_right _ _
  calc L y / L x
      = Real.exp (Real.log (L y) - Real.log (L x)) := by
        rw [Real.exp_sub, Real.exp_log (hpos_T y hy), Real.exp_log (hpos_T x hx)]
    _ ≤ Real.exp (δ * |Real.log (y / x)| + Real.log A) := Real.exp_le_exp.mpr h_bound
    _ = A * Real.exp (δ * |Real.log (y / x)|) := by
        rw [Real.exp_add, Real.exp_log (zero_lt_one.trans hA), mul_comm]
    _ ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) :=
        mul_le_mul_of_nonneg_left h_max (zero_lt_one.trans hA).le

/-- Every Borel measurable slowly varying function satisfies `HasPotterBound L 0`. -/
theorem IsSlowlyVarying.hasPotterBound {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : HasPotterBound L 0 := fun δ hδ ↦ by
  obtain ⟨T, hT, hpos, hbound⟩ := hL.exists_potter_bound hmeas one_lt_two hδ
  exact ⟨2, two_pos, T, hT, hpos, fun x hx y hy ↦ by
    simpa only [Real.rpow_zero, mul_one] using hbound x hx y hy⟩

/-- Every Borel measurable regularly varying function of index $\rho$ satisfies
`HasPotterBound f ρ`. -/
theorem IsRegularlyVarying.hasPotterBound {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ)
    (hmeas : Measurable f) : HasPotterBound f ρ := fun δ hδ ↦ by
  let L : ℝ → ℝ := fun x ↦ x ^ (-ρ) * f x
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
  obtain ⟨T, hT, hpos_L, hbound⟩ :=
    hL.exists_potter_bound ((measurable_id.pow_const (-ρ)).mul hmeas) one_lt_two hδ
  refine ⟨2, two_pos, T, hT,
    fun x hx ↦ pos_of_mul_pos_right (hpos_L x hx) (Real.rpow_nonneg (hT.trans_le hx).le _),
    fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := hT.trans_le hx
  have hy_pos : 0 < y := hT.trans_le hy
  have h_ident : f y / f x = (y / x) ^ ρ * (L y / L x) := by
    dsimp only [L]; rw [Real.div_rpow hy_pos.le hx_pos.le]
    have hxc : x ^ (-ρ) * x ^ ρ = 1 := by
      rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
    have hyc : y ^ ρ * y ^ (-ρ) = 1 := by
      rw [← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero]
    calc f y / f x = (y ^ ρ * y ^ (-ρ)) / (x ^ (-ρ) * x ^ ρ) * (f y / f x) := by
          rw [hyc, hxc, div_one, one_mul]
      _ = (y ^ ρ / x ^ ρ) * (y ^ (-ρ) * f y / (x ^ (-ρ) * f x)) := by ring
  rw [h_ident]
  calc (y / x) ^ ρ * (L y / L x)
      ≤ (y / x) ^ ρ * (2 * max ((y / x) ^ δ) ((y / x) ^ (-δ))) :=
        mul_le_mul_of_nonneg_left (hbound x hx y hy) (Real.rpow_nonneg (div_pos hy_pos hx_pos).le ρ)
    _ = 2 * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by ring

/-- Non-vacuity witness for `HasPotterBound`. -/
theorem exists_hasPotterBound (ρ : ℝ) : ∃ f : ℝ → ℝ, HasPotterBound f ρ :=
  ⟨fun x ↦ x ^ ρ, (isRegularlyVarying_rpow ρ).hasPotterBound (measurable_id.pow_const ρ)⟩

/-- The exponential function $\mathrm{e}^x$ satisfies no Potter bound of any index $\rho \in
\mathbb{R}$. -/
theorem not_hasPotterBound_exp (ρ : ℝ) : ¬ HasPotterBound Real.exp ρ := by
  intro h
  obtain ⟨A, hA, T, hT, _, hbound⟩ := h 1 zero_lt_one
  have hc : 0 < T ^ (ρ + 1) / (A * Real.exp T) :=
    div_pos (Real.rpow_pos_of_pos hT _) (mul_pos hA (Real.exp_pos T))
  have hlim : Tendsto (fun y : ℝ ↦ Real.exp (y - T) / (A * (y / T) ^ (ρ + 1))) atTop atTop := by
    refine ((tendsto_exp_div_rpow_atTop (ρ + 1)).const_mul_atTop hc).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.exp_sub, Real.div_rpow hy.le hT.le]
    field_simp [hA.ne', (Real.exp_pos T).ne', (Real.rpow_pos_of_pos hT (ρ + 1)).ne',
      (Real.rpow_pos_of_pos hy (ρ + 1)).ne']
  obtain ⟨y, hyT, hy_gt⟩ := ((eventually_ge_atTop T).and (hlim.eventually_gt_atTop 1)).exists
  have hy_pos : 0 < y := hT.trans_le hyT
  have hpot := hbound T le_rfl y hyT
  have h1 : 1 ≤ y / T := (one_le_div hT).mpr hyT
  rw [Real.rpow_one, Real.rpow_neg_one, max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1),
    ← Real.exp_sub, mul_assoc, ← Real.rpow_add_one (div_pos hy_pos hT).ne'] at hpot
  linarith [(div_le_one (mul_pos hA (Real.rpow_pos_of_pos (div_pos hy_pos hT) _))).mpr hpot]

/-- Non-tautology witness for `HasPotterBound`. -/
theorem exists_not_hasPotterBound (ρ : ℝ) : ∃ f : ℝ → ℝ, ¬ HasPotterBound f ρ :=
  ⟨Real.exp, not_hasPotterBound_exp ρ⟩

/-- On $(0, 1]$, $\max(u^\delta, u^{-\delta}) = u^{-\delta}$ for $\delta > 0$. -/
lemma max_rpow_eq_of_le_one {u δ : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hδ : 0 < δ) :
    max (u ^ δ) (u ^ (-δ)) = u ^ (-δ) := by
  have h1 : u ^ δ ≤ 1 := Real.rpow_le_one hu0.le hu1 hδ.le
  have h2 : 1 ≤ u ^ (-δ) := by
    rw [Real.rpow_neg hu0.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos hu0 δ)).mpr h1
  exact max_eq_right (h1.trans h2)

/-- On $[1, \infty)$, $\max(u^\delta, u^{-\delta}) = u^\delta$ for $\delta > 0$. -/
lemma max_rpow_eq_of_one_le {u δ : ℝ} (hu1 : 1 ≤ u) (hδ : 0 < δ) :
    max (u ^ δ) (u ^ (-δ)) = u ^ δ := by
  have hneg : u ^ (-δ) ≤ 1 := by
    rw [Real.rpow_neg (zero_lt_one.trans_le hu1).le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 hδ.le)
  exact max_eq_left (hneg.trans (Real.one_le_rpow hu1 hδ.le))

/-- Polynomial dominance at $+\infty$: for measurable slowly varying $L$ and $\varepsilon > 0$,
$\lim_{x \to +\infty} x^\varepsilon L(x) = +\infty$. -/
theorem IsSlowlyVarying.tendsto_rpow_mul_atTop {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ ε * L x) atTop atTop := by
  obtain ⟨T, hT_pos, hpos, hpot⟩ := hL.exists_potter_bound hmeas one_lt_two (half_pos hε)
  let c : ℝ := L T * T ^ (ε / 2) / 2
  have hc_pos : 0 < c :=
    div_pos (mul_pos (hpos T le_rfl) (Real.rpow_pos_of_pos hT_pos _)) two_pos
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (half_pos hε)).const_mul_atTop hc_pos)
  filter_upwards [eventually_ge_atTop T] with x hx
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hLx_pos : 0 < L x := hpos x hx
  have h_up := hpot x hx T le_rfl
  have hTx_pos : 0 < T / x := div_pos hT_pos hx_pos
  rw [max_rpow_eq_of_le_one hTx_pos ((div_le_one hx_pos).mpr hx) (half_pos hε),
    Real.rpow_neg hTx_pos.le, ← Real.inv_rpow hTx_pos.le, inv_div,
    Real.div_rpow hx_pos.le hT_pos.le] at h_up
  have h_low : L T * T ^ (ε / 2) / (2 * x ^ (ε / 2)) ≤ L x := by
    rw [div_le_iff₀ (mul_pos two_pos (Real.rpow_pos_of_pos hx_pos _))]
    have hTε_pos : 0 < T ^ (ε / 2) := Real.rpow_pos_of_pos hT_pos (ε / 2)
    have h_mul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLx_pos).mp h_up) hTε_pos.le
    have h_cancel : 2 * (x ^ (ε / 2) / T ^ (ε / 2)) * L x * T ^ (ε / 2) =
        L x * (2 * x ^ (ε / 2)) := by field_simp [hTε_pos.ne']
    linarith
  calc c * x ^ (ε / 2)
      = x ^ ε * (L T * T ^ (ε / 2) / (2 * x ^ (ε / 2))) := by
        dsimp only [c]
        rw [show x ^ ε = x ^ (ε / 2) * x ^ (ε / 2) by rw [← Real.rpow_add hx_pos, add_halves]]
        field_simp [(Real.rpow_pos_of_pos hx_pos (ε / 2)).ne']
    _ ≤ x ^ ε * L x := mul_le_mul_of_nonneg_left h_low (Real.rpow_nonneg hx_pos.le ε)

/-- Polynomial decay at $+\infty$: for Borel measurable slowly varying $L$ and $\varepsilon > 0$,
$\lim_{x \to +\infty} x^{-\varepsilon} L(x) = 0$. -/
theorem IsSlowlyVarying.tendsto_rpow_neg_mul_nhds_zero {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ (-ε) * L x) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (hL.inv.tendsto_rpow_mul_atTop hmeas.inv hε)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with x hx _
  dsimp only [Function.comp_apply]
  rw [mul_inv, inv_inv, ← Real.rpow_neg hx.le]

end Asymptotics
