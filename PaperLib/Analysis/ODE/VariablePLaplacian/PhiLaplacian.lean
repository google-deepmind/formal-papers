/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scalar $p$-Laplacian Homeomorphism and Carathéodory Nemytskii Operators

This module develops two reusable analytic building blocks for variable-exponent $p(t)$-Laplacian
ordinary differential equations:

1. **Scalar $p$-Laplacian homeomorphism $\phi_p$**: for $p > 1$, the odd strictly increasing
   homeomorphism $\phi_p(x) = |x|^{p-2} x$ on $\mathbb{R}$, its conjugate exponent
   $p' = p / (p - 1)$, inversion identities $\phi_{p'}(\phi_p(x)) = x$, joint continuity on
   $(1, \infty) \times \mathbb{R}$, composition continuity for variable exponents $p(t) > 1$,
   and quantitative growth bounds for variable exponents bounded below by $p_{\min} > 1$.
2. **Carathéodory functions on $[0, T] \times \mathbb{R}^2$ and Nemytskii continuity**: the
   Carathéodory regularity predicate `PaperLib.ODE.IsCaratheodoryOn` (a.e. continuity in $(x, y)$,
   a.e. strong measurability in $t$, and locally uniform $L^1([0, T])$ domination on bounded
   squares), closure properties, composition measurability and integrability for continuous curves,
   and $L^1([0, T])$ Nemytskii continuity under uniform convergence (for both sequences and
   countably generated filters), together with positive and negative non-vacuity witnesses.

## Main declarations

* `PaperLib.ODE.phiPower`, `PaperLib.ODE.phiPower_def`, `PaperLib.ODE.phiPower_apply`,
  `PaperLib.ODE.phiPower_zero`, `PaperLib.ODE.phiPower_neg`, `PaperLib.ODE.phiPower_nonneg_iff`,
  `PaperLib.ODE.phiPower_pos_iff`, `PaperLib.ODE.phiPower_eq_zero_iff`,
  `PaperLib.ODE.abs_phiPower`, `PaperLib.ODE.phiPower_mul_self`,
  `PaperLib.ODE.phiPower_of_nonneg`, `PaperLib.ODE.phiPower_of_nonpos`,
  `PaperLib.ODE.strictMono_phiPower`, `PaperLib.ODE.phiPower_two`.
* `PaperLib.ODE.conjExp`, `PaperLib.ODE.conjExp_def`, `PaperLib.ODE.one_lt_conjExp`,
  `PaperLib.ODE.conjExp_sub_one`, `PaperLib.ODE.conjExp_conjExp`,
  `PaperLib.ODE.phiPower_conjExp_phiPower`, `PaperLib.ODE.phiPower_phiPower_conjExp`.
* `PaperLib.ODE.continuousOn_phiPower`, `PaperLib.ODE.continuous_phiPower`,
  `PaperLib.ODE.continuousOn_phiPower_comp`, `PaperLib.ODE.continuousOn_phiPower_conjExp_comp`,
  `PaperLib.ODE.phiPowerHomeomorph`, `PaperLib.ODE.phiPowerHomeomorph_apply`,
  `PaperLib.ODE.phiPowerHomeomorph_symm_apply`.
* `PaperLib.ODE.abs_le_rpow_of_abs_phiPower_le`, `PaperLib.ODE.rpow_le_abs_phiPower_of_le`,
  `PaperLib.ODE.rpow_pMin_le_rpow_of_one_le`.
* `PaperLib.ODE.IsCaratheodoryOn`, `PaperLib.ODE.isCaratheodoryOn_def`,
  `PaperLib.ODE.isCaratheodoryOn_iff`, `PaperLib.ODE.isCaratheodoryOn_of_continuousOn`,
  `PaperLib.ODE.IsCaratheodoryOn.const_mul`, `PaperLib.ODE.IsCaratheodoryOn.add`,
  `PaperLib.ODE.isCaratheodoryOn_integrable_add_continuous`.
* `PaperLib.ODE.IsCaratheodoryOn.aestronglyMeasurable_comp`,
  `PaperLib.ODE.IsCaratheodoryOn.integrableOn_comp`,
  `PaperLib.ODE.IsCaratheodoryOn.intervalIntegrable_comp`,
  `PaperLib.ODE.IsCaratheodoryOn.tendsto_integral_abs_sub`,
  `PaperLib.ODE.IsCaratheodoryOn.tendsto_integral_abs_sub_filter`,
  `PaperLib.ODE.IsCaratheodoryOn.tendsto_integral_abs_sub_of_bound`.
* `PaperLib.ODE.phiPower_three_two`, `PaperLib.ODE.not_strictMono_phiPower_one`,
  `PaperLib.ODE.isCaratheodoryOn_const_mul_add`, `PaperLib.ODE.not_isCaratheodoryOn_inv_t`.

## References

* Petru Jebelean, Jean Mawhin, Calin Serban, *Periodic solutions for p(t)-Lienard equations with
  a singular nonlinearity of attractive type*, arXiv:2506.04927 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.ODE

/-! ### Part 1: Scalar $p$-Laplacian homeomorphism $\phi_p$ -/

section PhiPower

/-- The scalar $p$-Laplacian map $\phi_p(x) = |x|^{p - 2} x$ on $\mathbb{R}$. -/
@[expose] noncomputable def phiPower (p x : ℝ) : ℝ := |x| ^ (p - 2) * x

/-- Definitional unfolding of `PaperLib.ODE.phiPower`. -/
theorem phiPower_def (p x : ℝ) : phiPower p x = |x| ^ (p - 2) * x := rfl

@[grind =]
theorem phiPower_apply (p x : ℝ) : phiPower p x = |x| ^ (p - 2) * x := rfl

@[simp]
theorem phiPower_zero (p : ℝ) : phiPower p 0 = 0 := by
  simp [phiPower]

/-- Oddness of $\phi_p$: $\phi_p(-x) = -\phi_p(x)$. -/
theorem phiPower_neg (p x : ℝ) : phiPower p (-x) = -phiPower p x := by
  simp [phiPower, abs_neg]

/-- Evaluation of $\phi_p$ at $p = 2$: $\phi_2(x) = x$. -/
theorem phiPower_two (x : ℝ) : phiPower 2 x = x := by
  simp [phiPower]

/-- For $p > 1$, $|\phi_p(x)| = |x|^{p - 1}$. -/
theorem abs_phiPower {p x : ℝ} (hp : 1 < p) : |phiPower p x| = |x| ^ (p - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · have habs : 0 < |x| := abs_pos.mpr hx
    calc |phiPower p x| = |(|x| ^ (p - 2))| * |x| := abs_mul _ _
      _ = |x| ^ (p - 2) * |x| := by rw [abs_of_nonneg (Real.rpow_nonneg habs.le _)]
      _ = |x| ^ ((p - 2) + 1) := (Real.rpow_add_one habs.ne' (p - 2)).symm
      _ = |x| ^ (p - 1) := by ring_nf

/-- For $p > 1$, $\phi_p(x) = 0$ if and only if $x = 0$. -/
theorem phiPower_eq_zero_iff {p x : ℝ} (hp : 1 < p) : phiPower p x = 0 ↔ x = 0 := by
  rw [← abs_eq_zero, abs_phiPower hp]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · exact ⟨fun h ↦ absurd h (Real.rpow_pos_of_pos (abs_pos.mpr hx) (p - 1)).ne',
      fun h ↦ absurd h hx⟩

/-- For $p > 1$, $\phi_p(x) > 0$ if and only if $x > 0$. -/
theorem phiPower_pos_iff {p x : ℝ} (hp : 1 < p) : 0 < phiPower p x ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < |x| ^ (p - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) (p - 2)
    have hneg : phiPower p x < 0 := mul_neg_of_pos_of_neg hpos hx
    exact ⟨fun h ↦ absurd h (not_lt.mpr hneg.le), fun h ↦ absurd h (not_lt.mpr hx.le)⟩
  · simp
  · have hpos : 0 < |x| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') (p - 1)
    have heq : phiPower p x = |x| ^ (p - 1) := by
      have hnn : 0 ≤ phiPower p x :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hx.le
      rw [← abs_of_nonneg hnn, abs_phiPower hp]
    rw [heq]
    exact ⟨fun _ ↦ hx, fun _ ↦ hpos⟩

/-- For $p > 1$, $\phi_p(x) \ge 0$ if and only if $x \ge 0$. -/
theorem phiPower_nonneg_iff {p x : ℝ} (hp : 1 < p) : 0 ≤ phiPower p x ↔ 0 ≤ x := by
  simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), phiPower_pos_iff hp,
    phiPower_eq_zero_iff hp]

/-- For $p > 1$, $\phi_p(x) \cdot x = |x|^p$. -/
theorem phiPower_mul_self {p x : ℝ} (hp : 1 < p) : phiPower p x * x = |x| ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have habs : 0 < |x| := abs_pos.mpr hx
    have hsq : x * x = |x| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs, sq]
    calc phiPower p x * x = |x| ^ (p - 2) * (x * x) := by simp [phiPower, mul_assoc]
      _ = |x| ^ (p - 2) * |x| ^ (2 : ℝ) := by rw [hsq]
      _ = |x| ^ ((p - 2) + 2) := (Real.rpow_add habs (p - 2) 2).symm
      _ = |x| ^ p := by ring_nf

/-- For $p > 1$ and $x \ge 0$, $\phi_p(x) = x^{p - 1}$. -/
theorem phiPower_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    phiPower p x = x ^ (p - 1) := by
  rw [← abs_of_nonneg ((phiPower_nonneg_iff hp).mpr hx), abs_phiPower hp, abs_of_nonneg hx]

/-- For $p > 1$ and $x \le 0$, $\phi_p(x) = -(-x)^{p - 1}$. -/
theorem phiPower_of_nonpos {p x : ℝ} (hp : 1 < p) (hx : x ≤ 0) :
    phiPower p x = -((-x) ^ (p - 1)) := by
  have hneg : 0 ≤ -x := neg_nonneg.mpr hx
  have h := phiPower_of_nonneg hp hneg
  rw [phiPower_neg] at h
  linarith

/-- For $p > 1$, $\phi_p$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_phiPower {p : ℝ} (hp : 1 < p) : StrictMono (phiPower p) := by
  intro x y hxy
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases le_total 0 x with hx | hx
  · rw [phiPower_of_nonneg hp hx, phiPower_of_nonneg hp (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hp1
  · rcases le_total 0 y with hy | hy
    · rcases eq_or_lt_of_le hx with rfl | hx_lt
      · rw [phiPower_zero]
        exact (phiPower_pos_iff hp).mpr hxy
      · have h1 : phiPower p x < 0 := by
          have : 0 < phiPower p (-x) := (phiPower_pos_iff hp).mpr (neg_pos.mpr hx_lt)
          rw [phiPower_neg] at this
          linarith
        exact h1.trans_le ((phiPower_nonneg_iff hp).mpr hy)
    · rw [phiPower_of_nonpos hp hx, phiPower_of_nonpos hp hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg hxy) hp1

/-- The Hölder conjugate exponent $p' = p / (p - 1)$. -/
@[expose] noncomputable def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- Definitional unfolding of `PaperLib.ODE.conjExp`. -/
theorem conjExp_def (p : ℝ) : conjExp p = p / (p - 1) := rfl

/-- If $p > 1$, then its conjugate exponent satisfies $p' > 1$. -/
theorem one_lt_conjExp {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  rw [conjExp_def, one_lt_div (sub_pos.mpr hp)]
  linarith

/-- If $p > 1$, then $p' - 1 = (p - 1)^{-1}$. -/
theorem conjExp_sub_one {p : ℝ} (hp : 1 < p) : conjExp p - 1 = (p - 1)⁻¹ := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [conjExp_def]
  field_simp [hp1]
  ring

/-- The conjugate exponent operation is an involution on $(1, \infty)$: $(p')' = p$. -/
theorem conjExp_conjExp {p : ℝ} (hp : 1 < p) : conjExp (conjExp p) = p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [conjExp_def, conjExp_sub_one hp, conjExp_def, div_inv_eq_mul, div_mul_cancel₀ _ hp1]

/-- Left inverse identity: $\phi_{p'}(\phi_p(x)) = x$ for $p > 1$. -/
theorem phiPower_conjExp_phiPower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    phiPower (conjExp p) (phiPower p x) = x := by
  have hq : 1 < conjExp p := one_lt_conjExp hp
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rcases le_total 0 x with hx | hx
  · rw [phiPower_of_nonneg hq ((phiPower_nonneg_iff hp).mpr hx), phiPower_of_nonneg hp hx,
      conjExp_sub_one hp, Real.rpow_rpow_inv hx hp1]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hpx : phiPower p x ≤ 0 := by
      have : 0 ≤ phiPower p (-x) := (phiPower_nonneg_iff hp).mpr hnx
      rw [phiPower_neg] at this
      linarith
    rw [phiPower_of_nonpos hq hpx, ← phiPower_neg, phiPower_of_nonneg hp hnx,
      conjExp_sub_one hp, Real.rpow_rpow_inv hnx hp1, neg_neg]

/-- Right inverse identity: $\phi_p(\phi_{p'}(y)) = y$ for $p > 1$. -/
theorem phiPower_phiPower_conjExp {p : ℝ} (hp : 1 < p) (y : ℝ) :
    phiPower p (phiPower (conjExp p) y) = y := by
  have h := phiPower_conjExp_phiPower (one_lt_conjExp hp) y
  rwa [conjExp_conjExp hp] at h

/-- Joint continuity of $(p, x) \mapsto \phi_p(x)$ on $(1, \infty) \times \mathbb{R}$. -/
theorem continuousOn_phiPower :
    ContinuousOn (fun q : ℝ × ℝ ↦ phiPower q.1 q.2) (Ioi 1 ×ˢ univ) := by
  intro ⟨p, x⟩ ⟨hp, _⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases ne_or_eq x 0 with hx | rfl
  · have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ |q.2| ^ (q.1 - 2) * q.2) (p, x) := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ |q.2| ^ (q.1 - 2)) (p, x) :=
        ContinuousAt.comp (g := fun r : ℝ × ℝ ↦ r.1 ^ r.2)
          (f := fun q : ℝ × ℝ ↦ (|q.2|, q.1 - 2))
          (Real.continuousAt_rpow (|x|, p - 2) (.inl (abs_ne_zero.mpr hx)))
          ((continuous_abs.comp continuous_snd).continuousAt.prodMk
            (continuous_fst.sub continuous_const).continuousAt)
      exact h1.mul continuous_snd.continuousAt
    exact hcont.continuousWithinAt
  · rw [ContinuousWithinAt, phiPower_zero]
    have hpow : Tendsto (fun q : ℝ × ℝ ↦ |q.2| ^ (q.1 - 1)) (𝓝[Ioi 1 ×ˢ univ] (p, 0)) (𝓝 0) := by
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ |q.2| ^ (q.1 - 1)) (p, 0) :=
        ContinuousAt.comp (g := fun r : ℝ × ℝ ↦ r.1 ^ r.2)
          (f := fun q : ℝ × ℝ ↦ (|q.2|, q.1 - 1))
          (Real.continuousAt_rpow (|(0 : ℝ)|, p - 1) (.inr hp1))
          ((continuous_abs.comp continuous_snd).continuousAt.prodMk
            (continuous_fst.sub continuous_const).continuousAt)
      have hval : |(0 : ℝ)| ^ (p - 1) = 0 := by simp [Real.zero_rpow hp1.ne']
      exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.norm_eq_abs, abs_phiPower hq.1]

/-- For fixed $p > 1$, $\phi_p : \mathbb{R} \to \mathbb{R}$ is continuous. -/
theorem continuous_phiPower {p : ℝ} (hp : 1 < p) : Continuous (phiPower p) := by
  have h : ContinuousOn (fun x : ℝ ↦ phiPower p x) univ :=
    continuousOn_phiPower.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨hp, trivial⟩)
  exact continuousOn_univ.mp h

/-- Continuity of $t \mapsto \phi_{p(t)}(x(t))$ on $s$ when $p, x$ are continuous on $s$ and
$p(t) > 1$ on $s$. -/
theorem continuousOn_phiPower_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {p x : α → ℝ} (hp_cont : ContinuousOn p s) (hp : ∀ t ∈ s, 1 < p t)
    (hx_cont : ContinuousOn x s) :
    ContinuousOn (fun t ↦ phiPower (p t) (x t)) s :=
  continuousOn_phiPower.comp (hp_cont.prodMk hx_cont) (fun t ht ↦ ⟨hp t ht, trivial⟩)

/-- Continuity of $t \mapsto \phi_{p(t)'}(y(t))$ on $s$ when $p, y$ are continuous on $s$ and
$p(t) > 1$ on $s$. -/
theorem continuousOn_phiPower_conjExp_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {p y : α → ℝ} (hp_cont : ContinuousOn p s) (hp : ∀ t ∈ s, 1 < p t)
    (hy_cont : ContinuousOn y s) :
    ContinuousOn (fun t ↦ phiPower (conjExp (p t)) (y t)) s := by
  have hq_cont : ContinuousOn (fun t ↦ conjExp (p t)) s :=
    hp_cont.div (hp_cont.sub continuousOn_const) (fun t ht ↦ (sub_pos.mpr (hp t ht)).ne')
  exact continuousOn_phiPower_comp hq_cont (fun t ht ↦ one_lt_conjExp (hp t ht)) hy_cont

/-- For $p > 1$, $\phi_p$ as a homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$ with inverse
$\phi_{p'}$. -/
@[expose] noncomputable def phiPowerHomeomorph {p : ℝ} (hp : 1 < p) : ℝ ≃ₜ ℝ where
  toFun := phiPower p
  invFun := phiPower (conjExp p)
  left_inv := phiPower_conjExp_phiPower hp
  right_inv := phiPower_phiPower_conjExp hp
  continuous_toFun := continuous_phiPower hp
  continuous_invFun := continuous_phiPower (one_lt_conjExp hp)

@[simp]
theorem phiPowerHomeomorph_apply {p : ℝ} (hp : 1 < p) (x : ℝ) :
    phiPowerHomeomorph hp x = phiPower p x := rfl

@[simp]
theorem phiPowerHomeomorph_symm_apply {p : ℝ} (hp : 1 < p) (y : ℝ) :
    (phiPowerHomeomorph hp).symm y = phiPower (conjExp p) y := rfl

/-- Quantitative inversion bound for variable exponents: if $1 < p_{\min} \le p$,
$|\phi_p(x)| \le R$, and $1 \le R$, then $|x| \le R^{(p_{\min} - 1)^{-1}}$. -/
theorem abs_le_rpow_of_abs_phiPower_le {pMin p x R : ℝ} (hpMin : 1 < pMin) (hle : pMin ≤ p)
    (hphi : |phiPower p x| ≤ R) (hR : 1 ≤ R) :
    |x| ≤ R ^ (pMin - 1)⁻¹ := by
  have hp : 1 < p := hpMin.trans_le hle
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpMin1 : 0 < pMin - 1 := sub_pos.mpr hpMin
  have hpow : |x| ^ (p - 1) ≤ R := by rwa [← abs_phiPower hp]
  have hinv_le : (p - 1)⁻¹ ≤ (pMin - 1)⁻¹ :=
    inv_anti₀ hpMin1 (sub_le_sub_right hle 1)
  calc |x| = (|x| ^ (p - 1)) ^ (p - 1)⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg x) hp1.ne').symm
    _ ≤ R ^ (p - 1)⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) _) hpow (inv_nonneg.mpr hp1.le)
    _ ≤ R ^ (pMin - 1)⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le hR hinv_le

/-- Lower coercivity bound for variable exponents: if $1 < p_{\min} \le p$ and $1 \le |x|$, then
$|x|^{p_{\min} - 1} \le |\phi_p(x)|$. -/
theorem rpow_le_abs_phiPower_of_le {pMin p x : ℝ} (hpMin : 1 < pMin) (hle : pMin ≤ p)
    (hx : 1 ≤ |x|) :
    |x| ^ (pMin - 1) ≤ |phiPower p x| := by
  rw [abs_phiPower (hpMin.trans_le hle)]
  exact Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_right hle 1)

/-- Monotonicity of $|x|^p$ in the exponent when $1 \le |x|$: if $0 < p_{\min} \le p$ and
$1 \le |x|$, then $|x|^{p_{\min}} \le |x|^p$. -/
theorem rpow_pMin_le_rpow_of_one_le {pMin p x : ℝ} (hpMin : 0 < pMin) (hle : pMin ≤ p)
    (hx : 1 ≤ |x|) :
    |x| ^ pMin ≤ |x| ^ p := by
  have hx_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have h1 : 1 ≤ |x| ^ (p - pMin) := Real.one_le_rpow hx (sub_nonneg.mpr hle)
  have h2 : 0 ≤ |x| ^ pMin := Real.rpow_nonneg hx_pos.le pMin
  have hne : pMin + (p - pMin) ≠ 0 := by linarith
  calc |x| ^ pMin ≤ |x| ^ pMin * |x| ^ (p - pMin) := le_mul_of_one_le_right h2 h1
    _ = |x| ^ (pMin + (p - pMin)) := (Real.rpow_add' hx_pos.le hne).symm
    _ = |x| ^ p := by ring_nf

end PhiPower

/-! ### Part 2: Carathéodory functions on $[0, T] \times \mathbb{R}^2$ & Nemytskii continuity -/

section CaratheodoryOn

/-- A function $\ell : \mathbb{R} \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is a
**Carathéodory function** on $[0, T] \times \mathbb{R}^2$ if:
1. for a.e. $t \in [0, T]$, $(x, y) \mapsto \ell(t, x, y)$ is continuous on $\mathbb{R}^2$;
2. for every $x, y \in \mathbb{R}$, $t \mapsto \ell(t, x, y)$ is a.e. strongly measurable on
   $[0, T]$;
3. for every $\rho > 0$, there exists $\alpha \in L^1([0, T])$ such that for a.e. $t \in [0, T]$
   and all $|x|, |y| \le \rho$, $|\ell(t, x, y)| \le \alpha(t)$. -/
@[expose] def IsCaratheodoryOn (T : ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun z : ℝ × ℝ ↦ ℓ t z.1 z.2)) ∧
  (∀ x y : ℝ, AEStronglyMeasurable (fun t ↦ ℓ t x y) (volume.restrict (Icc 0 T))) ∧
  (∀ ρ : ℝ, 0 < ρ → ∃ α : ℝ → ℝ, IntegrableOn α (Icc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → |ℓ t x y| ≤ α t)

/-- Definitional unfolding of `PaperLib.ODE.IsCaratheodoryOn`. -/
theorem isCaratheodoryOn_def (T : ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ) :
    IsCaratheodoryOn T ℓ =
      ((∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun z : ℝ × ℝ ↦ ℓ t z.1 z.2)) ∧
      (∀ x y : ℝ, AEStronglyMeasurable (fun t ↦ ℓ t x y) (volume.restrict (Icc 0 T))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ α : ℝ → ℝ, IntegrableOn α (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → |ℓ t x y| ≤ α t)) := rfl

@[grind =]
theorem isCaratheodoryOn_iff (T : ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ) :
    IsCaratheodoryOn T ℓ ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun z : ℝ × ℝ ↦ ℓ t z.1 z.2)) ∧
      (∀ x y : ℝ, AEStronglyMeasurable (fun t ↦ ℓ t x y) (volume.restrict (Icc 0 T))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ α : ℝ → ℝ, IntegrableOn α (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → |ℓ t x y| ≤ α t) := Iff.rfl

/-- Every jointly continuous function on $[0, T] \times \mathbb{R}^2$ is Carathéodory on
$[0, T]$. -/
theorem isCaratheodoryOn_of_continuousOn {T : ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)) :
    IsCaratheodoryOn T ℓ := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact continuousOn_univ.mp (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨ht, trivial⟩))
  · intro x y
    have h1 : ContinuousOn (fun t ↦ ℓ t x y) (Icc 0 T) :=
      hcont.comp (f := fun t : ℝ ↦ (t, (x, y)))
        (continuous_id.prodMk continuous_const).continuousOn (fun _ ht ↦ ⟨ht, trivial⟩)
    exact h1.aestronglyMeasurable measurableSet_Icc
  · intro ρ _
    let K : Set (ℝ × ℝ × ℝ) := Icc 0 T ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)
    have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK_sub : K ⊆ Icc 0 T ×ˢ univ := fun _ hq ↦ ⟨hq.1, trivial⟩
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hcont.mono hK_sub)
    refine ⟨fun _ ↦ max M 0, integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y hx hy
    have hmem : (t, (x, y)) ∈ K := ⟨ht, ⟨abs_le.mp hx, abs_le.mp hy⟩⟩
    exact (Real.norm_eq_abs _ ▸ hM (t, (x, y)) hmem).trans (le_max_left M 0)

/-- Scaling a Carathéodory function by a real constant preserves
`PaperLib.ODE.IsCaratheodoryOn`. -/
theorem IsCaratheodoryOn.const_mul {T : ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) (c : ℝ) :
    IsCaratheodoryOn T (fun t x y ↦ c * ℓ t x y) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hℓ.1] with t ht
    exact continuous_const.mul ht
  · intro x y
    exact (hℓ.2.1 x y).const_mul c
  · intro ρ hρ
    obtain ⟨α, hα_int, hα_ae⟩ := hℓ.2.2 ρ hρ
    refine ⟨fun t ↦ |c| * α t, hα_int.const_mul |c|, ?_⟩
    filter_upwards [hα_ae] with t ht x y hx hy
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ht x y hx hy) (abs_nonneg c)

/-- The sum of two Carathéodory functions on $[0, T]$ is Carathéodory on $[0, T]$. -/
theorem IsCaratheodoryOn.add {T : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : IsCaratheodoryOn T ℓ₁) (h₂ : IsCaratheodoryOn T ℓ₂) :
    IsCaratheodoryOn T (fun t x y ↦ ℓ₁ t x y + ℓ₂ t x y) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h₁.1, h₂.1] with t ht₁ ht₂
    exact ht₁.add ht₂
  · intro x y
    exact (h₁.2.1 x y).add (h₂.2.1 x y)
  · intro ρ hρ
    obtain ⟨α₁, hα₁_int, hα₁_ae⟩ := h₁.2.2 ρ hρ
    obtain ⟨α₂, hα₂_int, hα₂_ae⟩ := h₂.2.2 ρ hρ
    refine ⟨fun t ↦ α₁ t + α₂ t, hα₁_int.add hα₂_int, ?_⟩
    filter_upwards [hα₁_ae, hα₂_ae] with t ht₁ ht₂ x y hx hy
    exact (abs_add_le _ _).trans (add_le_add (ht₁ x y hx hy) (ht₂ x y hx hy))

/-- Adding an $L^1([0, T])$ forcing term $e(t)$ and a continuous autonomous function $F(x, y)$
yields a Carathéodory function on $[0, T]$. -/
theorem isCaratheodoryOn_integrable_add_continuous {T : ℝ} {e : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (he : IntegrableOn e (Icc 0 T)) (hF : Continuous (Function.uncurry F)) :
    IsCaratheodoryOn T (fun t x y ↦ e t + F x y) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Eventually.of_forall fun t ↦ continuous_const.add hF
  · intro x y
    exact he.aestronglyMeasurable.add aestronglyMeasurable_const
  · intro ρ _
    have hK : IsCompact (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨fun t ↦ |e t| + max M 0,
      he.norm.add (integrableOn_const (hs := measure_Icc_lt_top.ne)), ?_⟩
    filter_upwards with t x y hx hy
    have hmem : (x, y) ∈ Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := ⟨abs_le.mp hx, abs_le.mp hy⟩
    have hFx : |F x y| ≤ max M 0 :=
      (Real.norm_eq_abs _ ▸ hM (x, y) hmem).trans (le_max_left M 0)
    exact (abs_add_le _ _).trans (add_le_add le_rfl hFx)

/-- **Carathéodory composition measurability.** If $\ell$ is Carathéodory on $[0, T]$ and
$u, v$ are continuous on $[0, T]$, then $t \mapsto \ell(t, u(t), v(t))$ is a.e. strongly
measurable on $[0, T]$. -/
theorem IsCaratheodoryOn.aestronglyMeasurable_comp {T : ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ ℓ t (u t) (v t)) (volume.restrict (Icc 0 T)) := by
  rcases le_or_gt T 0 with hT | hT
  · rcases hT.eq_or_lt with rfl | hTlt
    · simp [Icc_self]
    · simp [Icc_eq_empty_of_lt hTlt]
  · let g (n i : ℕ) : ℝ := (i : ℝ) / ((n : ℝ) + 1) * T
    let idx (n : ℕ) (t : ℝ) : ℕ := min n ⌊((n : ℝ) + 1) * t / T⌋₊
    let p (n : ℕ) (t : ℝ) : ℝ := g n (idx n t)
    have hp_mem (n : ℕ) (t : ℝ) : p n t ∈ Icc 0 T := by
      have h1 : (idx n t : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast (min_le_left n _).trans (Nat.le_succ n))
      have h0 : 0 ≤ (idx n t : ℝ) / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp only [p, g]; nlinarith, by dsimp only [p, g]; nlinarith⟩
    have hp_dist (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖p n t - t‖ ≤ T / ((n : ℝ) + 1) := by
      set w : ℝ := ((n : ℝ) + 1) * t / T
      have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (by positivity) ht.1) hT.le
      have hw1 : w ≤ (n : ℝ) + 1 := (div_le_iff₀ hT).mpr (by nlinarith [ht.2])
      have hbnd : (idx n t : ℝ) ≤ w ∧ w - (idx n t : ℝ) ≤ 1 := by
        by_cases hfl : ⌊w⌋₊ ≤ n
        · rw [show idx n t = ⌊w⌋₊ from min_eq_right hfl]
          exact ⟨Nat.floor_le hw0, by linarith [Nat.lt_floor_add_one w]⟩
        · have hfl' : n + 1 ≤ ⌊w⌋₊ := Nat.succ_le_of_lt (not_le.mp hfl)
          rw [show idx n t = n from min_eq_left (Nat.le_of_succ_le hfl')]
          have h1 : (n : ℝ) + 1 ≤ w := by
            have : ((n + 1 : ℕ) : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hfl'
            push_cast at this
            exact this.trans (Nat.floor_le hw0)
          exact ⟨by linarith, by linarith⟩
      have hdiff : t - p n t = (w - (idx n t : ℝ)) * (T / ((n : ℝ) + 1)) := by
        have hpos1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [p, g, w]
        field_simp [hT.ne', hpos1]
      have hnn : 0 ≤ t - p n t := by
        rw [hdiff]
        exact mul_nonneg (sub_nonneg.mpr hbnd.1) (by positivity)
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hnn, hdiff]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hbnd.2 (by positivity)
    have hmeas_step (n : ℕ) :
        AEStronglyMeasurable (fun t ↦ ℓ t (u (p n t)) (v (p n t)))
          (volume.restrict (Icc 0 T)) := by
      have hidx_m : Measurable (idx n) := measurable_const.min (Nat.measurable_floor.comp
        ((measurable_id.const_mul ((n : ℝ) + 1)).div_const T))
      have hsum : (fun t ↦ ℓ t (u (p n t)) (v (p n t))) = fun t ↦
          ∑ i ∈ Finset.range (n + 1),
            {s | idx n s = i}.indicator (fun s ↦ ℓ s (u (g n i)) (v (g n i))) t := by
        ext t
        refine Eq.symm ((Finset.sum_eq_single (idx n t)
          (fun i _ hi ↦ by simp [Set.indicator_of_notMem, Ne.symm hi])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))
            hnot)).trans (by simp [p]))
      rw [hsum]
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hℓ.2.1 (u (g n i)) (v (g n i))).indicator (hidx_m (measurableSet_singleton i))
    have htend_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        Tendsto (fun n ↦ ℓ t (u (p n t)) (v (p n t))) atTop (𝓝 (ℓ t (u t) (v t))) := by
      filter_upwards [hℓ.1, ae_restrict_mem measurableSet_Icc] with t hcont_t ht
      have hp_tend : Tendsto (fun n ↦ p n t) atTop (𝓝 t) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ hp_dist n ht) (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      have hp_within : Tendsto (fun n ↦ p n t) atTop (𝓝[Icc 0 T] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hp_tend (Eventually.of_forall fun n ↦ hp_mem n t)
      have huv_tend : Tendsto (fun n ↦ (u (p n t), v (p n t))) atTop (𝓝 (u t, v t)) :=
        ((hu t ht).tendsto.comp hp_within).prodMk_nhds ((hv t ht).tendsto.comp hp_within)
      exact (hcont_t.tendsto (u t, v t)).comp huv_tend
    exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_step htend_ae

/-- **Carathéodory composition integrability.** If $\ell$ is Carathéodory on $[0, T]$ and
$u, v$ are continuous on $[0, T]$, then $t \mapsto \ell(t, u(t), v(t))$ is integrable on
$[0, T]$. -/
theorem IsCaratheodoryOn.integrableOn_comp {T : ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    IntegrableOn (fun t ↦ ℓ t (u t) (v t)) (Icc 0 T) := by
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  set ρ : ℝ := max (max Mu Mv) 0 + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨α, hα_int, hα_ae⟩ := hℓ.2.2 ρ hρ
  refine hα_int.mono' (hℓ.aestronglyMeasurable_comp hu hv) ?_
  filter_upwards [hα_ae, ae_restrict_mem measurableSet_Icc] with t ht hmem
  have hu_le : |u t| ≤ ρ := by
    have h1 : |u t| ≤ Mu := Real.norm_eq_abs (u t) ▸ hMu t hmem
    exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (by linarith)))
  have hv_le : |v t| ≤ ρ := by
    have h1 : |v t| ≤ Mv := Real.norm_eq_abs (v t) ▸ hMv t hmem
    exact h1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (by linarith)))
  simpa only [Real.norm_eq_abs] using ht (u t) (v t) hu_le hv_le

/-- **Carathéodory interval integrability.** For $0 \le T$, if $\ell$ is Carathéodory on $[0, T]$
and $u, v$ are continuous on $[0, T]$, then $t \mapsto \ell(t, u(t), v(t))$ is interval integrable
on $[0, T]$. -/
theorem IsCaratheodoryOn.intervalIntegrable_comp {T : ℝ} (hT : 0 ≤ T) {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ℓ t (u t) (v t)) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hℓ.integrableOn_comp hu hv)

/-- **Filter Nemytskii continuity in $L^1([0, T])$.** Let $0 \le T$, let $\ell$ be Carathéodory
on $[0, T]$, and let $l$ be a countably generated filter on $\iota$. If continuous functions
$u_i, v_i$ on $[0, T]$ converge uniformly on $[0, T]$ along $l$ to continuous functions $u, v$,
then $\int_0^T |\ell(t, u_i(t), v_i(t)) - \ell(t, u(t), v(t))|\,dt \to 0$ along $l$. -/
theorem IsCaratheodoryOn.tendsto_integral_abs_sub_filter {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {T : ℝ} (hT : 0 ≤ T) {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) {uSeq vSeq : ι → ℝ → ℝ} {u v : ℝ → ℝ}
    (huSeq : ∀ᶠ i in l, ContinuousOn (uSeq i) (Icc 0 T))
    (hvSeq : ∀ᶠ i in l, ContinuousOn (vSeq i) (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hlim_u : TendstoUniformlyOn uSeq u l (Icc 0 T))
    (hlim_v : TendstoUniformlyOn vSeq v l (Icc 0 T)) :
    Tendsto (fun i ↦ ∫ t in (0 : ℝ)..T, |ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|)
      l (𝓝 0) := by
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  set ρ : ℝ := max (max Mu Mv) 0 + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨α, hα_int, hα_ae⟩ := hℓ.2.2 ρ hρ
  have hbound_int : IntervalIntegrable (fun t ↦ 2 * α t) volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hα_int).const_mul 2
  have hmeas_uv : AEStronglyMeasurable (fun t ↦ ℓ t (u t) (v t)) (volume.restrict (Icc 0 T)) :=
    hℓ.aestronglyMeasurable_comp hu hv
  have hmeas_sub : ∀ᶠ i in l,
      AEStronglyMeasurable (fun t ↦ |ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|)
        (volume.restrict (uIoc 0 T)) := by
    filter_upwards [huSeq, hvSeq] with i hui hvi
    have hm : AEStronglyMeasurable
        (fun t ↦ |ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|)
        (volume.restrict (Icc 0 T)) :=
      ((hℓ.aestronglyMeasurable_comp hui hvi).sub hmeas_uv).norm
    exact hm.mono_measure (Measure.restrict_mono (by rw [uIoc_of_le hT]; exact Ioc_subset_Icc_self)
      le_rfl)
  have hu_close : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, |uSeq i t - u t| < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim_u 1 zero_lt_one] with i hi t ht
    simpa only [Real.dist_eq, abs_sub_comm] using hi t ht
  have hv_close : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, |vSeq i t - v t| < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim_v 1 zero_lt_one] with i hi t ht
    simpa only [Real.dist_eq, abs_sub_comm] using hi t ht
  have h_bound : ∀ᶠ i in l, ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      ‖|ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|‖ ≤ 2 * α t := by
    filter_upwards [hu_close, hv_close] with i hui hvi
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hα_ae] with t ht ht_ioc
    have hmem : t ∈ Icc 0 T := by
      rw [uIoc_of_le hT] at ht_ioc
      exact Ioc_subset_Icc_self ht_ioc
    have hu_le : |u t| ≤ ρ := by
      have h1 : |u t| ≤ Mu := Real.norm_eq_abs (u t) ▸ hMu t hmem
      exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (by linarith)))
    have hv_le : |v t| ≤ ρ := by
      have h1 : |v t| ≤ Mv := Real.norm_eq_abs (v t) ▸ hMv t hmem
      exact h1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (by linarith)))
    have hui_le : |uSeq i t| ≤ ρ := by
      have h1 : |u t| ≤ Mu := Real.norm_eq_abs (u t) ▸ hMu t hmem
      have h2 := abs_sub_abs_le_abs_sub (uSeq i t) (u t)
      have h3 := (hui t hmem).le
      have h4 : Mu ≤ max (max Mu Mv) 0 := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have hvi_le : |vSeq i t| ≤ ρ := by
      have h1 : |v t| ≤ Mv := Real.norm_eq_abs (v t) ▸ hMv t hmem
      have h2 := abs_sub_abs_le_abs_sub (vSeq i t) (v t)
      have h3 := (hvi t hmem).le
      have h4 : Mv ≤ max (max Mu Mv) 0 := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    rw [Real.norm_eq_abs, abs_abs]
    calc |ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|
        ≤ |ℓ t (uSeq i t) (vSeq i t)| + |ℓ t (u t) (v t)| := abs_sub _ _
      _ ≤ α t + α t := add_le_add (ht hmem _ _ hui_le hvi_le) (ht hmem _ _ hu_le hv_le)
      _ = 2 * α t := (two_mul _).symm
  have h_lim : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      Tendsto (fun i ↦ |ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|) l (𝓝 (0 : ℝ)) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hℓ.1] with t ht ht_ioc
    have hmem : t ∈ Icc 0 T := by
      rw [uIoc_of_le hT] at ht_ioc
      exact Ioc_subset_Icc_self ht_ioc
    have hpair : Tendsto (fun i ↦ (uSeq i t, vSeq i t)) l (𝓝 (u t, v t)) :=
      (hlim_u.tendsto_at hmem).prodMk_nhds (hlim_v.tendsto_at hmem)
    have hℓ_tend : Tendsto (fun i ↦ ℓ t (uSeq i t) (vSeq i t)) l (𝓝 (ℓ t (u t) (v t))) :=
      ((ht hmem).tendsto (u t, v t)).comp hpair
    simpa only [sub_self, abs_zero] using (hℓ_tend.sub_const (ℓ t (u t) (v t))).abs
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ 2 * α t) hmeas_sub h_bound hbound_int h_lim
  simpa only [intervalIntegral.integral_zero] using hdct

/-- **Sequential Nemytskii continuity in $L^1([0, T])$.** For $0 \le T$, if $\ell$ is
Carathéodory on $[0, T]$ and continuous sequences $u_n, v_n$ on $[0, T]$ converge uniformly on
$[0, T]$ to continuous $u, v$, then
$\int_0^T |\ell(t, u_n(t), v_n(t)) - \ell(t, u(t), v(t))|\,dt \to 0$. -/
theorem IsCaratheodoryOn.tendsto_integral_abs_sub {T : ℝ} (hT : 0 ≤ T) {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) {uSeq vSeq : ℕ → ℝ → ℝ} {u v : ℝ → ℝ}
    (huSeq : ∀ n, ContinuousOn (uSeq n) (Icc 0 T))
    (hvSeq : ∀ n, ContinuousOn (vSeq n) (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hlim_u : TendstoUniformlyOn uSeq u atTop (Icc 0 T))
    (hlim_v : TendstoUniformlyOn vSeq v atTop (Icc 0 T)) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, |ℓ t (uSeq n t) (vSeq n t) - ℓ t (u t) (v t)|)
      atTop (𝓝 0) :=
  hℓ.tendsto_integral_abs_sub_filter hT (Eventually.of_forall huSeq) (Eventually.of_forall hvSeq)
    hu hv hlim_u hlim_v

/-- **Quantitative uniform-bound Nemytskii continuity in $L^1([0, T])$.** For $0 \le T$ and a
countably generated filter $l$, if continuous families $u_i, v_i$ satisfy
$|u_i(t) - u(t)| \le \varepsilon_i$ and $|v_i(t) - v(t)| \le \varepsilon_i$ on $[0, T]$ with
$\varepsilon_i \to 0$, then
$\int_0^T |\ell(t, u_i(t), v_i(t)) - \ell(t, u(t), v(t))|\,dt \to 0$. -/
theorem IsCaratheodoryOn.tendsto_integral_abs_sub_of_bound {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {T : ℝ} (hT : 0 ≤ T) {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) {uSeq vSeq : ι → ℝ → ℝ} {u v : ℝ → ℝ} {ε : ι → ℝ}
    (huSeq : ∀ᶠ i in l, ContinuousOn (uSeq i) (Icc 0 T))
    (hvSeq : ∀ᶠ i in l, ContinuousOn (vSeq i) (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hbu : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, |uSeq i t - u t| ≤ ε i)
    (hbv : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, |vSeq i t - v t| ≤ ε i)
    (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ t in (0 : ℝ)..T, |ℓ t (uSeq i t) (vSeq i t) - ℓ t (u t) (v t)|)
      l (𝓝 0) := by
  have hlim_u : TendstoUniformlyOn uSeq u l (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hbu, hε.eventually (gt_mem_nhds hδ)] with i hi hεi t ht
    rw [Real.dist_eq, abs_sub_comm]
    exact (hi t ht).trans_lt hεi
  have hlim_v : TendstoUniformlyOn vSeq v l (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hbv, hε.eventually (gt_mem_nhds hδ)] with i hi hεi t ht
    rw [Real.dist_eq, abs_sub_comm]
    exact (hi t ht).trans_lt hεi
  exact hℓ.tendsto_integral_abs_sub_filter hT huSeq hvSeq hu hv hlim_u hlim_v

end CaratheodoryOn

/-! ### Part 3: Positive and negative non-vacuity witnesses -/

section Witnesses

/-- Positive witness for `PaperLib.ODE.phiPower`: at $p = 3$ and $x = -2$,
$\phi_3(-2) = -4$. -/
theorem phiPower_three_two : phiPower 3 (-2) = -4 := by
  rw [phiPower_of_nonpos (by norm_num : (1 : ℝ) < 3) (by norm_num : (-2 : ℝ) ≤ 0)]
  norm_num

/-- Negative witness for `PaperLib.ODE.phiPower`: at the boundary exponent $p = 1$, $\phi_1$ is
constant equal to $1$ on $(0, \infty)$ and therefore not strictly monotone on $\mathbb{R}$. -/
theorem not_strictMono_phiPower_one : ¬ StrictMono (phiPower 1) := by
  intro hmono
  have hlt : phiPower 1 1 < phiPower 1 2 := hmono (by norm_num : (1 : ℝ) < 2)
  have h1 : phiPower 1 1 = 1 := by simp [phiPower]
  have h2 : phiPower 1 2 = 1 := by
    have : |(2 : ℝ)| = 2 := by norm_num
    simp only [phiPower, this]
    norm_num [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  linarith

/-- Positive witness for `PaperLib.ODE.IsCaratheodoryOn`: the affine function
$(t, x, y) \mapsto 2 x + y$ is Carathéodory on $[0, 1]$. -/
theorem isCaratheodoryOn_const_mul_add :
    IsCaratheodoryOn 1 (fun _ x y ↦ 2 * x + y) := by
  refine isCaratheodoryOn_of_continuousOn ?_
  exact ((continuous_const.mul (continuous_fst.comp continuous_snd)).add
    (continuous_snd.comp continuous_snd)).continuousOn

/-- Negative witness for `PaperLib.ODE.IsCaratheodoryOn`: the non-integrable forcing function
$(t, x, y) \mapsto t^{-1}$ fails `PaperLib.ODE.IsCaratheodoryOn` on $[0, 1]$. -/
theorem not_isCaratheodoryOn_inv_t :
    ¬ IsCaratheodoryOn 1 (fun t _ _ ↦ t⁻¹) := by
  intro h
  obtain ⟨α, hα_int, hα_ae⟩ := h.2.2 1 zero_lt_one
  have hle : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |t⁻¹| ≤ α t := by
    filter_upwards [hα_ae] with t ht
    exact ht 0 0 (by simp) (by simp)
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Icc 0 1) := by
    refine hα_int.mono' (h.2.1 0 0) ?_
    filter_upwards [hle] with t ht
    simpa only [Real.norm_eq_abs] using ht
  have hint_interval : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hint_inv
  have hiff := intervalIntegrable_inv_iff.mp hint_interval
  rcases hiff with h01 | hnotmem
  · norm_num at h01
  · exact hnotmem left_mem_uIcc

end Witnesses

end PaperLib.ODE
