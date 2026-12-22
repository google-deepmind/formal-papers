module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Semi-Antitone Functions, Luzin's Condition $(N)$, and the Banach–Zaretskii Theorem

This module develops real-variable semi-monotonicity and Banach–Zaretskii absolute continuity on
compact intervals of $\mathbb{R}$: $C$-semi-antitone functions (`IsSemiAntitoneOn`), one-sided
limits (`leftLim` and `rightLim`), additive and $\varepsilon$-squeeze continuity criteria, dense
and almost-everywhere equality upgrades on $[t_1, t_2)$, Luzin's condition $(N)$
(`HasLuzinNPropertyOn`), the one-dimensional area inequality under condition $(N)$, the
Banach–Zaretskii characterization (`absolutelyContinuousOnInterval_iff_hasLuzinNPropertyOn`),
fundamental-theorem-of-calculus and absolute-continuity criteria off countable sets, and
Cantor–Lebesgue counterexamples (`cantorBinarySurjection` and `TauCeti.cantorFunction`).

## Main declarations

- `IsSemiAntitoneOn`, `IsSemiAntitoneOn.boundedVariationOn_Icc`,
  `IsSemiAntitoneOn.boundedVariationOn_uIcc`: $C$-semi-antitone functions and bounded variation.
- `HasLuzinNPropertyOn`, `BoundedVariationOn.hasLuzinNPropertyOn_uIcc_iff_not_differentiableAt`,
  `AbsolutelyContinuousOnInterval.hasLuzinNPropertyOn`: Luzin's condition $(N)$ on subsets of
  $\mathbb{R}$ and its bounded-variation singular-set criterion.
- `volume_image_le_lintegral_abs_deriv_of_hasLuzinNPropertyOn`,
  `BoundedVariationOn.volume_image_le_lintegral_abs_deriv`: one-dimensional area inequalities.
- `absolutelyContinuousOnInterval_of_boundedVariationOn_of_hasLuzinNPropertyOn`,
  `absolutelyContinuousOnInterval_iff_hasLuzinNPropertyOn`: Banach–Zaretskii theorem.
- `sub_eq_intervalIntegral_of_boundedVariationOn_of_hasDerivAt_off_countable`,
  `absolutelyContinuousOnInterval_of_boundedVariationOn_of_hasDerivAt_off_countable`,
  `sub_eq_intervalIntegral_of_isSemiAntitoneOn_of_hasDerivAt_off_countable`,
  `absolutelyContinuousOnInterval_of_isSemiAntitoneOn_of_hasDerivAt_off_countable`: FTC and
  absolute continuity off countable sets.
- `cantorBinarySurjection`, `not_hasLuzinNPropertyOn_cantorBinarySurjection_Icc`,
  `not_hasLuzinNPropertyOn_cantorFunction_Icc`: Cantor counterexamples to Luzin's condition $(N)$.
-/

@[expose] public section

export TauCeti (volume_cantorSet)

section SemiAntitoneAndOneSidedLimits

open Set Filter Topology Function MeasureTheory

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $C$-semi-antitone on $s \subseteq \mathbb{R}$ if
$t \mapsto f(t) - C t$ is antitone on $s$. -/
def IsSemiAntitoneOn (f : ℝ → ℝ) (C : ℝ) (s : Set ℝ) : Prop :=
  AntitoneOn (fun t ↦ f t - C * t) s

/-- Definitional equality characterizing `IsSemiAntitoneOn` via `AntitoneOn`. -/
theorem isSemiAntitoneOn_def (f : ℝ → ℝ) (C : ℝ) (s : Set ℝ) :
    IsSemiAntitoneOn f C s = AntitoneOn (fun t ↦ f t - C * t) s := rfl

/-- Equivalence characterizing `IsSemiAntitoneOn` via `AntitoneOn`. -/
@[simp, grind =]
theorem isSemiAntitoneOn_iff (f : ℝ → ℝ) (C : ℝ) (s : Set ℝ) :
    IsSemiAntitoneOn f C s ↔ AntitoneOn (fun t ↦ f t - C * t) s := Iff.rfl

/-- Characterization of $C$-semi-antitonicity via $f(t_2) \le f(t_1) + C(t_2 - t_1)$ for
$t_1 \le t_2$ in $s$. -/
theorem isSemiAntitoneOn_iff_le_add_mul {f : ℝ → ℝ} {C : ℝ} {s : Set ℝ} :
    IsSemiAntitoneOn f C s ↔
      ∀ ⦃t₁ : ℝ⦄, t₁ ∈ s → ∀ ⦃t₂ : ℝ⦄, t₂ ∈ s → t₁ ≤ t₂ → f t₂ ≤ f t₁ + C * (t₂ - t₁) :=
  ⟨fun hf _ ht₁ _ ht₂ hle ↦ by linarith [hf ht₁ ht₂ hle],
    fun hf _ ht₁ _ ht₂ hle ↦ by linarith [hf ht₁ ht₂ hle]⟩

/-- Upper increment bound $f(t_2) \le f(t_1) + C(t_2 - t_1)$ for $t_1 \le t_2$ in $s$. -/
theorem IsSemiAntitoneOn.apply_le_of_le {f : ℝ → ℝ} {C : ℝ} {s : Set ℝ}
    (hf : IsSemiAntitoneOn f C s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hle : t₁ ≤ t₂) :
    f t₂ ≤ f t₁ + C * (t₂ - t₁) :=
  isSemiAntitoneOn_iff_le_add_mul.mp hf ht₁ ht₂ hle

/-- Difference bound $f(t_2) - f(t_1) \le C(t_2 - t_1)$ for $t_1 \le t_2$ in $s$. -/
theorem IsSemiAntitoneOn.sub_le_mul_sub {f : ℝ → ℝ} {C : ℝ} {s : Set ℝ}
    (hf : IsSemiAntitoneOn f C s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hle : t₁ ≤ t₂) :
    f t₂ - f t₁ ≤ C * (t₂ - t₁) := by linarith [hf.apply_le_of_le ht₁ ht₂ hle]

/-- $0$-semi-antitonicity on $s$ coincides with antitonicity on $s$. -/
theorem isSemiAntitoneOn_zero_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsSemiAntitoneOn f 0 s ↔ AntitoneOn f s := by simp

/-- Congruence of `IsSemiAntitoneOn` under pointwise equality on $s$. -/
theorem IsSemiAntitoneOn.congr {f g : ℝ → ℝ} {C : ℝ} {s : Set ℝ}
    (hf : IsSemiAntitoneOn f C s) (hfg : EqOn f g s) : IsSemiAntitoneOn g C s := by
  rw [isSemiAntitoneOn_iff_le_add_mul]; intro t₁ ht₁ t₂ ht₂ hle
  rw [← hfg ht₁, ← hfg ht₂]; exact hf.apply_le_of_le ht₁ ht₂ hle

/-- Equivalence of `IsSemiAntitoneOn` for functions agreeing on $s$. -/
theorem isSemiAntitoneOn_congr {f g : ℝ → ℝ} {C : ℝ} {s : Set ℝ} (hfg : EqOn f g s) :
    IsSemiAntitoneOn f C s ↔ IsSemiAntitoneOn g C s :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Restriction of a $C$-semi-antitone function to a subset $t \subseteq s$. -/
theorem IsSemiAntitoneOn.mono {f : ℝ → ℝ} {C : ℝ} {s t : Set ℝ}
    (hf : IsSemiAntitoneOn f C s) (hts : t ⊆ s) : IsSemiAntitoneOn f C t :=
  AntitoneOn.mono hf hts

/-- Monotonicity of `IsSemiAntitoneOn` in the slope constant $C_1 \le C_2$. -/
theorem IsSemiAntitoneOn.mono_const {f : ℝ → ℝ} {C₁ C₂ : ℝ} {s : Set ℝ}
    (hf : IsSemiAntitoneOn f C₁ s) (hC : C₁ ≤ C₂) : IsSemiAntitoneOn f C₂ s := by
  rw [isSemiAntitoneOn_iff_le_add_mul]; intro t₁ ht₁ t₂ ht₂ hle
  linarith [hf.apply_le_of_le ht₁ ht₂ hle, mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hle)]

/-- Closure of semi-antitone functions under pointwise addition. -/
theorem IsSemiAntitoneOn.add {f₁ f₂ : ℝ → ℝ} {C₁ C₂ : ℝ} {s : Set ℝ}
    (hf₁ : IsSemiAntitoneOn f₁ C₁ s) (hf₂ : IsSemiAntitoneOn f₂ C₂ s) :
    IsSemiAntitoneOn (fun t ↦ f₁ t + f₂ t) (C₁ + C₂) s := by
  rw [isSemiAntitoneOn_iff_le_add_mul]; intro t₁ ht₁ t₂ ht₂ hle
  linarith [hf₁.apply_le_of_le ht₁ ht₂ hle, hf₂.apply_le_of_le ht₁ ht₂ hle,
    add_mul C₁ C₂ (t₂ - t₁)]

/-- Closure of semi-antitone functions under multiplication by a nonnegative scalar $c \ge 0$. -/
theorem IsSemiAntitoneOn.const_mul {f : ℝ → ℝ} {C c : ℝ} {s : Set ℝ}
    (hf : IsSemiAntitoneOn f C s) (hc : 0 ≤ c) :
    IsSemiAntitoneOn (fun t ↦ c * f t) (c * C) s := by
  rw [isSemiAntitoneOn_iff_le_add_mul]; intro t₁ ht₁ t₂ ht₂ hle
  linarith [mul_le_mul_of_nonneg_left (hf.apply_le_of_le ht₁ ht₂ hle) hc, mul_assoc c C (t₂ - t₁)]

/-- Every constant function $t \mapsto c$ is $C$-semi-antitone on $s$ whenever $C \ge 0$. -/
theorem isSemiAntitoneOn_const (c : ℝ) {C : ℝ} {s : Set ℝ} (hC : 0 ≤ C) :
    IsSemiAntitoneOn (fun _ ↦ c) C s :=
  (isSemiAntitoneOn_zero_iff.mpr fun _ _ _ _ _ ↦ le_rfl).mono_const hC

/-- The linear map $t \mapsto C t$ is $C$-semi-antitone on any set $s \subseteq \mathbb{R}$. -/
theorem isSemiAntitoneOn_mul_id (C : ℝ) (s : Set ℝ) :
    IsSemiAntitoneOn (fun t ↦ C * t) C s := by intro _ _ _ _ _; simp

/-- The quadratic function $t \mapsto -t^2$ is $1$-semi-antitone on $[0, 1]$. -/
theorem isSemiAntitoneOn_neg_sq_Icc : IsSemiAntitoneOn (fun t : ℝ ↦ -t ^ 2) 1 (Icc 0 1) := by
  intro a ha b _ hab; dsimp; linarith [pow_le_pow_left₀ ha.1 hab 2]

/-- Positive non-vacuity witness for `IsSemiAntitoneOn` on $[0, 1]$. -/
theorem exists_isSemiAntitoneOn_Icc : ∃ f : ℝ → ℝ, IsSemiAntitoneOn f 1 (Icc 0 1) :=
  ⟨fun t ↦ -t ^ 2, isSemiAntitoneOn_neg_sq_Icc⟩

/-- The quadratic function $t \mapsto t^2 + 2t$ is not $1$-semi-antitone on $[0, 1]$. -/
theorem not_isSemiAntitoneOn_sq_add_two_mul_Icc :
    ¬ IsSemiAntitoneOn (fun t : ℝ ↦ t ^ 2 + 2 * t) 1 (Icc 0 1) := by
  intro h
  have hle := h.sub_le_mul_sub (t₁ := 0) (t₂ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one
  norm_num at hle

/-- Negative non-tautology witness for `IsSemiAntitoneOn` on $[0, 1]$. -/
theorem exists_not_isSemiAntitoneOn_Icc : ∃ f : ℝ → ℝ, ¬ IsSemiAntitoneOn f 1 (Icc 0 1) :=
  ⟨fun t ↦ t ^ 2 + 2 * t, not_isSemiAntitoneOn_sq_add_two_mul_Icc⟩

/-- Left-hand limit convergence as $t \uparrow t_0$ for $f$ $C$-semi-antitone on $[a, t_0]$
($a < t_0$). -/
theorem IsSemiAntitoneOn.tendsto_nhdsLT {f : ℝ → ℝ} {C a t₀ : ℝ} (hat₀ : a < t₀)
    (hf : IsSemiAntitoneOn f C (Icc a t₀)) :
    Tendsto f (𝓝[<] t₀) (𝓝 (leftLim f t₀)) := by
  let g : ℝ → ℝ := fun t ↦ f t - C * t
  have hbdd : BddBelow (g '' Ioo a t₀) :=
    ⟨g t₀, by rintro _ ⟨t, ht, rfl⟩; exact hf ⟨ht.1.le, ht.2.le⟩ ⟨hat₀.le, le_rfl⟩ ht.2.le⟩
  have htend_g := (hf.mono Ioo_subset_Icc_self).tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.mpr hat₀) hbdd
  have htend_lin : Tendsto (fun t ↦ C * t) (𝓝[<] t₀) (𝓝 (C * t₀)) :=
    ((continuous_const.mul continuous_id).tendsto t₀).mono_left nhdsWithin_le_nhds
  have htend_f : Tendsto f (𝓝[<] t₀) (𝓝 (sInf (g '' Ioo a t₀) + C * t₀)) := by
    simpa [g, sub_add_cancel] using htend_g.add htend_lin
  rwa [leftLim_eq_of_tendsto htend_f]

/-- Ordering $f(t_0) \le f(t_0^-)$ for $f$ $C$-semi-antitone on $[a, t_0]$ ($a < t_0$). -/
theorem IsSemiAntitoneOn.le_leftLim {f : ℝ → ℝ} {C a t₀ : ℝ} (hat₀ : a < t₀)
    (hf : IsSemiAntitoneOn f C (Icc a t₀)) : f t₀ ≤ leftLim f t₀ := by
  have : (𝓝[Ioo a t₀] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat₀.ne]; exact right_mem_Icc.mpr hat₀.le
  have htL : Tendsto (fun t ↦ C * (t - t₀)) (𝓝[Ioo a t₀] t₀) (𝓝 (C * (t₀ - t₀))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto t₀).mono_left
      nhdsWithin_le_nhds
  have htF : Tendsto (fun t ↦ f t - C * (t - t₀)) (𝓝[Ioo a t₀] t₀) (𝓝 (leftLim f t₀)) := by
    simpa using ((hf.tendsto_nhdsLT hat₀).mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)).sub htL
  refine ge_of_tendsto htF ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  linarith [hf ⟨ht.1.le, ht.2.le⟩ ⟨hat₀.le, le_rfl⟩ ht.2.le]

/-- Right-hand limit convergence as $t \downarrow t_0$ for $f$ $C$-semi-antitone on $[t_0, b]$
($t_0 < b$). -/
theorem IsSemiAntitoneOn.tendsto_nhdsGT {f : ℝ → ℝ} {C t₀ b : ℝ} (ht₀b : t₀ < b)
    (hf : IsSemiAntitoneOn f C (Icc t₀ b)) :
    Tendsto f (𝓝[>] t₀) (𝓝 (rightLim f t₀)) := by
  let g : ℝ → ℝ := fun t ↦ f t - C * t
  have hbdd : BddAbove (g '' Ioo t₀ b) :=
    ⟨g t₀, by rintro _ ⟨t, ht, rfl⟩; exact hf ⟨le_rfl, ht₀b.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le⟩
  have htend_g := (hf.mono Ioo_subset_Icc_self).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.mpr ht₀b) hbdd
  have htend_lin : Tendsto (fun t ↦ C * t) (𝓝[>] t₀) (𝓝 (C * t₀)) :=
    ((continuous_const.mul continuous_id).tendsto t₀).mono_left nhdsWithin_le_nhds
  have htend_f : Tendsto f (𝓝[>] t₀) (𝓝 (sSup (g '' Ioo t₀ b) + C * t₀)) := by
    simpa [g, sub_add_cancel] using htend_g.add htend_lin
  rwa [rightLim_eq_of_tendsto htend_f]

/-- Ordering $f(t_0^+) \le f(t_0)$ for $f$ $C$-semi-antitone on $[t_0, b]$ ($t_0 < b$). -/
theorem IsSemiAntitoneOn.rightLim_le {f : ℝ → ℝ} {C t₀ b : ℝ} (ht₀b : t₀ < b)
    (hf : IsSemiAntitoneOn f C (Icc t₀ b)) : rightLim f t₀ ≤ f t₀ := by
  have : (𝓝[Ioo t₀ b] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₀b.ne]; exact left_mem_Icc.mpr ht₀b.le
  have htL : Tendsto (fun t ↦ C * (t - t₀)) (𝓝[Ioo t₀ b] t₀) (𝓝 (C * (t₀ - t₀))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto t₀).mono_left
      nhdsWithin_le_nhds
  have htF : Tendsto (fun t ↦ f t - C * (t - t₀)) (𝓝[Ioo t₀ b] t₀) (𝓝 (rightLim f t₀)) := by
    simpa using ((hf.tendsto_nhdsGT ht₀b).mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)).sub htL
  refine le_of_tendsto htF ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  linarith [hf ⟨le_rfl, ht₀b.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le]

/-- Left-hand limit convergence on $[a, \infty)$ at $t_0 > a$. -/
theorem IsSemiAntitoneOn.tendsto_nhdsLT_of_Ici {f : ℝ → ℝ} {C a t₀ : ℝ} (hat₀ : a < t₀)
    (hf : IsSemiAntitoneOn f C (Ici a)) : Tendsto f (𝓝[<] t₀) (𝓝 (leftLim f t₀)) :=
  (hf.mono Icc_subset_Ici_self).tendsto_nhdsLT hat₀

/-- Ordering $f(t_0) \le f(t_0^-)$ on $[a, \infty)$ at $t_0 > a$. -/
theorem IsSemiAntitoneOn.le_leftLim_of_Ici {f : ℝ → ℝ} {C a t₀ : ℝ} (hat₀ : a < t₀)
    (hf : IsSemiAntitoneOn f C (Ici a)) : f t₀ ≤ leftLim f t₀ :=
  (hf.mono Icc_subset_Ici_self).le_leftLim hat₀

/-- Right-hand limit convergence on $[a, \infty)$ at $t_0 \ge a$. -/
theorem IsSemiAntitoneOn.tendsto_nhdsGT_of_Ici {f : ℝ → ℝ} {C a t₀ : ℝ} (hat₀ : a ≤ t₀)
    (hf : IsSemiAntitoneOn f C (Ici a)) : Tendsto f (𝓝[>] t₀) (𝓝 (rightLim f t₀)) :=
  (hf.mono ((Icc_subset_Ici_iff (by linarith : t₀ ≤ t₀ + 1)).mpr hat₀)).tendsto_nhdsGT
    (lt_add_one t₀)

/-- Ordering $f(t_0^+) \le f(t_0)$ on $[a, \infty)$ at $t_0 \ge a$. -/
theorem IsSemiAntitoneOn.rightLim_le_of_Ici {f : ℝ → ℝ} {C a t₀ : ℝ} (hat₀ : a ≤ t₀)
    (hf : IsSemiAntitoneOn f C (Ici a)) : rightLim f t₀ ≤ f t₀ :=
  (hf.mono ((Icc_subset_Ici_iff (by linarith : t₀ ≤ t₀ + 1)).mpr hat₀)).rightLim_le (lt_add_one t₀)

/-- Right-continuity at $a$ within $[a, \infty)$ holds iff $f(a^+) = f(a)$. -/
theorem IsSemiAntitoneOn.continuousWithinAt_Ici_iff_rightLim_eq {f : ℝ → ℝ} {C a : ℝ}
    (hf : IsSemiAntitoneOn f C (Ici a)) :
    ContinuousWithinAt f (Ici a) a ↔ rightLim f a = f a := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
  have htend := hf.tendsto_nhdsGT_of_Ici le_rfl
  exact ⟨fun h ↦ tendsto_nhds_unique htend h, fun h ↦ h ▸ htend⟩

/-- Two-sided continuity at $t_0 > a$ holds iff $f(t_0^-) = f(t_0)$ and $f(t_0^+) = f(t_0)$. -/
theorem IsSemiAntitoneOn.continuousAt_iff_leftLim_eq_and_rightLim_eq {f : ℝ → ℝ} {C a t₀ : ℝ}
    (hat₀ : a < t₀) (hf : IsSemiAntitoneOn f C (Ici a)) :
    ContinuousAt f t₀ ↔ leftLim f t₀ = f t₀ ∧ rightLim f t₀ = f t₀ := by
  rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic,
    ← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, ContinuousWithinAt]
  have hL := hf.tendsto_nhdsLT_of_Ici hat₀
  have hR := hf.tendsto_nhdsGT_of_Ici hat₀.le
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨tendsto_nhds_unique hL h1, tendsto_nhds_unique hR h2⟩,
    fun ⟨heqL, heqR⟩ ↦ ⟨heqL ▸ hL, heqR ▸ hR⟩⟩

/-- Every $C$-semi-antitone function on $[a, b]$ has bounded variation on $[a, b]$. -/
theorem IsSemiAntitoneOn.boundedVariationOn_Icc {f : ℝ → ℝ} {C a b : ℝ}
    (hf : IsSemiAntitoneOn f C (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hmono : MonotoneOn (fun t ↦ C * t - f t) (Icc a b) :=
      fun _ hx _ hy hxy ↦ by linarith [hf hx hy hxy]
    have hbv_g : BoundedVariationOn (fun t ↦ C * t - f t) (Icc a b) :=
      inter_self (Icc a b) ▸ hmono.locallyBoundedVariationOn a b ha hb
    have hbv_lin : BoundedVariationOn (fun t : ℝ ↦ C * t) (Icc a b) := by
      rcases le_or_gt 0 C with hC | hC
      · have hm : MonotoneOn (fun t : ℝ ↦ C * t) (Icc a b) :=
          fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hC
        exact inter_self (Icc a b) ▸ hm.locallyBoundedVariationOn a b ha hb
      · have hm : MonotoneOn (fun t : ℝ ↦ -C * t) (Icc a b) :=
          fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hC.le)
        have hbv_neg : BoundedVariationOn (fun t : ℝ ↦ -C * t) (Icc a b) :=
          inter_self (Icc a b) ▸ hm.locallyBoundedVariationOn a b ha hb
        have hbv_zero : BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) := by
          simpa [inter_self] using
            (monotoneOn_const (c := (0 : ℝ))).locallyBoundedVariationOn a b ha hb
        exact (hbv_zero.sub hbv_neg).congr fun t _ ↦ by dsimp; ring
    exact (hbv_lin.sub hbv_g).congr fun t _ ↦ by dsimp; ring
  · exact BoundedVariationOn.of_subsingleton (Icc_eq_empty hab.not_ge ▸ subsingleton_empty)

/-- Every $C$-semi-antitone function on $[\min(a, b), \max(a, b)]$ has bounded variation. -/
theorem IsSemiAntitoneOn.boundedVariationOn_uIcc {f : ℝ → ℝ} {C a b : ℝ}
    (hf : IsSemiAntitoneOn f C (uIcc a b)) : BoundedVariationOn f (uIcc a b) :=
  hf.boundedVariationOn_Icc

/-- Additive continuity squeeze at $t_0 > a$ (left summand): if $f_1, f_2$ are semi-antitone on
$[a, \infty)$ and $f_1 + f_2$ is continuous at $t_0$, then $f_1$ is continuous at $t_0$. -/
theorem continuousAt_left_of_add_continuousAt_of_isSemiAntitoneOn
    {f₁ f₂ : ℝ → ℝ} {C₁ C₂ a t₀ : ℝ} (hat₀ : a < t₀)
    (hf₁ : IsSemiAntitoneOn f₁ C₁ (Ici a)) (hf₂ : IsSemiAntitoneOn f₂ C₂ (Ici a))
    (hsum : ContinuousAt (fun t ↦ f₁ t + f₂ t) t₀) : ContinuousAt f₁ t₀ := by
  rw [hf₁.continuousAt_iff_leftLim_eq_and_rightLim_eq hat₀]
  have heq_sumL : f₁ t₀ + f₂ t₀ = leftLim f₁ t₀ + leftLim f₂ t₀ :=
    tendsto_nhds_unique (hsum.tendsto.mono_left nhdsWithin_le_nhds)
      ((hf₁.tendsto_nhdsLT_of_Ici hat₀).add (hf₂.tendsto_nhdsLT_of_Ici hat₀))
  have heq_sumR : rightLim f₁ t₀ + rightLim f₂ t₀ = f₁ t₀ + f₂ t₀ :=
    tendsto_nhds_unique ((hf₁.tendsto_nhdsGT_of_Ici hat₀.le).add
      (hf₂.tendsto_nhdsGT_of_Ici hat₀.le)) (hsum.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨by linarith [hf₁.le_leftLim_of_Ici hat₀, hf₂.le_leftLim_of_Ici hat₀],
    by linarith [hf₁.rightLim_le_of_Ici hat₀.le, hf₂.rightLim_le_of_Ici hat₀.le]⟩

/-- Additive continuity squeeze at $t_0 > a$ (right summand). -/
theorem continuousAt_right_of_add_continuousAt_of_isSemiAntitoneOn
    {f₁ f₂ : ℝ → ℝ} {C₁ C₂ a t₀ : ℝ} (hat₀ : a < t₀)
    (hf₁ : IsSemiAntitoneOn f₁ C₁ (Ici a)) (hf₂ : IsSemiAntitoneOn f₂ C₂ (Ici a))
    (hsum : ContinuousAt (fun t ↦ f₁ t + f₂ t) t₀) : ContinuousAt f₂ t₀ :=
  continuousAt_left_of_add_continuousAt_of_isSemiAntitoneOn hat₀ hf₂ hf₁
    (by simpa [add_comm] using hsum)

/-- Right-continuity squeeze at $a$ within $[a, \infty)$ (left summand). -/
theorem continuousWithinAt_Ici_left_of_add_of_isSemiAntitoneOn {f₁ f₂ : ℝ → ℝ} {C₁ C₂ a : ℝ}
    (hf₁ : IsSemiAntitoneOn f₁ C₁ (Ici a)) (hf₂ : IsSemiAntitoneOn f₂ C₂ (Ici a))
    (hsum : ContinuousWithinAt (fun t ↦ f₁ t + f₂ t) (Ici a) a) :
    ContinuousWithinAt f₁ (Ici a) a := by
  rw [hf₁.continuousWithinAt_Ici_iff_rightLim_eq]
  have heq_sumR : rightLim f₁ a + rightLim f₂ a = f₁ a + f₂ a :=
    tendsto_nhds_unique ((hf₁.tendsto_nhdsGT_of_Ici le_rfl).add
      (hf₂.tendsto_nhdsGT_of_Ici le_rfl)) (continuousWithinAt_Ioi_iff_Ici.mpr hsum)
  linarith [hf₁.rightLim_le_of_Ici le_rfl, hf₂.rightLim_le_of_Ici le_rfl]

/-- Right-continuity squeeze at $a$ within $[a, \infty)$ (right summand). -/
theorem continuousWithinAt_Ici_right_of_add_of_isSemiAntitoneOn {f₁ f₂ : ℝ → ℝ} {C₁ C₂ a : ℝ}
    (hf₁ : IsSemiAntitoneOn f₁ C₁ (Ici a)) (hf₂ : IsSemiAntitoneOn f₂ C₂ (Ici a))
    (hsum : ContinuousWithinAt (fun t ↦ f₁ t + f₂ t) (Ici a) a) :
    ContinuousWithinAt f₂ (Ici a) a :=
  continuousWithinAt_Ici_left_of_add_of_isSemiAntitoneOn hf₂ hf₁ (by simpa [add_comm] using hsum)

/-- Quantitative left-limit $\varepsilon$-squeeze at $t_0 > a$: if
$f(t_0^-) \le f(t_0) + K \varepsilon$ for all $\varepsilon > 0$, then $f(t_0^-) = f(t_0)$. -/
theorem IsSemiAntitoneOn.leftLim_eq_of_forall_pos_le_add_mul
    {f : ℝ → ℝ} {C K a t₀ : ℝ} (hat₀ : a < t₀) (hf : IsSemiAntitoneOn f C (Ici a))
    (hL : ∀ ε > 0, leftLim f t₀ ≤ f t₀ + K * ε) : leftLim f t₀ = f t₀ := by
  refine le_antisymm ?_ (hf.le_leftLim_of_Ici hat₀)
  by_contra! hlt
  have hpos : 0 < leftLim f t₀ - f t₀ := sub_pos.mpr hlt
  rcases le_or_gt K 0 with hK | hK
  · linarith [hL 1 zero_lt_one]
  · have h1 := hL ((leftLim f t₀ - f t₀) / (2 * K)) (div_pos hpos (by positivity))
    have hmul : K * ((leftLim f t₀ - f t₀) / (2 * K)) = (leftLim f t₀ - f t₀) / 2 := by field_simp
    linarith

/-- Quantitative right-limit $\varepsilon$-squeeze at $t_0 \ge a$: if
$f(t_0) - K \varepsilon \le f(t_0^+)$ for all $\varepsilon > 0$, then $f(t_0^+) = f(t_0)$. -/
theorem IsSemiAntitoneOn.rightLim_eq_of_forall_pos_sub_mul_le
    {f : ℝ → ℝ} {C K a t₀ : ℝ} (hat₀ : a ≤ t₀) (hf : IsSemiAntitoneOn f C (Ici a))
    (hR : ∀ ε > 0, f t₀ - K * ε ≤ rightLim f t₀) : rightLim f t₀ = f t₀ := by
  refine le_antisymm (hf.rightLim_le_of_Ici hat₀) ?_
  by_contra! hlt
  have hpos : 0 < f t₀ - rightLim f t₀ := sub_pos.mpr hlt
  rcases le_or_gt K 0 with hK | hK
  · linarith [hR 1 zero_lt_one]
  · have h1 := hR ((f t₀ - rightLim f t₀) / (2 * K)) (div_pos hpos (by positivity))
    have hmul : K * ((f t₀ - rightLim f t₀) / (2 * K)) = (f t₀ - rightLim f t₀) / 2 := by field_simp
    linarith

/-- Two-sided quantitative $\varepsilon$-squeeze continuity criterion at $t_0 > a$. -/
theorem continuousAt_of_isSemiAntitoneOn_of_eps_bounds
    {f : ℝ → ℝ} {C K₁ K₂ a t₀ : ℝ} (hat₀ : a < t₀) (hf : IsSemiAntitoneOn f C (Ici a))
    (hL : ∀ ε > 0, leftLim f t₀ ≤ f t₀ + K₁ * ε) (hR : ∀ ε > 0, f t₀ - K₂ * ε ≤ rightLim f t₀) :
    ContinuousAt f t₀ :=
  (hf.continuousAt_iff_leftLim_eq_and_rightLim_eq hat₀).mpr
    ⟨hf.leftLim_eq_of_forall_pos_le_add_mul hat₀ hL,
      hf.rightLim_eq_of_forall_pos_sub_mul_le hat₀.le hR⟩

/-- Dense-subset equality upgrade on $[t_1, t_2)$: if $f$ is $C$-semi-antitone on $[t_1, t_2)$,
$g$ is continuous on $[t_1, t_2)$, and $f = g$ on a dense subset $S \subseteq [t_1, t_2)$
containing $t_1$, then $f = g$ everywhere on $[t_1, t_2)$. -/
theorem eq_on_Ico_of_isSemiAntitoneOn_of_eq_on_dense {f g : ℝ → ℝ} {C t₁ t₂ : ℝ} {S : Set ℝ}
    (hS_sub : S ⊆ Ico t₁ t₂) (hS_dense : Ico t₁ t₂ ⊆ closure S) (ht₁_mem : t₁ ∈ S)
    (hsemi : IsSemiAntitoneOn f C (Ico t₁ t₂))
    (hg_cont : ContinuousOn g (Ico t₁ t₂)) (hfg : ∀ s ∈ S, f s = g s)
    {t : ℝ} (ht : t ∈ Ico t₁ t₂) : f t = g t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · exact hfg t₁ ht₁_mem
  · have ht_Ioo : t ∈ Ioo t₁ t₂ := ⟨ht_gt, ht.2⟩
    have hge : g t ≤ f t := by
      have : (𝓝[S ∩ Ioo t t₂] t).NeBot := by
        rw [nhdsWithin_neBot]; intro U hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        have htb : t < min (t + ε) t₂ := lt_min (by linarith) ht.2
        have hm_Ioo : (t + min (t + ε) t₂) / 2 ∈ Ioo t (min (t + ε) t₂) :=
          ⟨by linarith, by linarith⟩
        have hm_Ico : (t + min (t + ε) t₂) / 2 ∈ Ico t₁ t₂ :=
          ⟨ht.1.trans hm_Ioo.1.le, hm_Ioo.2.trans_le (min_le_right _ _)⟩
        obtain ⟨s, hs_Ioo, hsS⟩ :=
          mem_closure_iff.mp (hS_dense hm_Ico) (Ioo t (min (t + ε) t₂)) isOpen_Ioo hm_Ioo
        refine ⟨s, hball ?_, hsS, hs_Ioo.1, hs_Ioo.2.trans_le (min_le_right _ _)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2.trans_le (min_le_left _ _)]⟩
      have hg_tend : Tendsto g (𝓝[S ∩ Ioo t t₂] t) (𝓝 (g t)) :=
        (hg_cont t ht).mono fun s hs ↦ hS_sub hs.1
      have hlin_tend : Tendsto (fun s ↦ C * (s - t)) (𝓝[S ∩ Ioo t t₂] t) (𝓝 (C * (t - t))) :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto t).mono_left
          nhdsWithin_le_nhds
      have hdiff_tend : Tendsto (fun s ↦ g s - C * (s - t)) (𝓝[S ∩ Ioo t t₂] t) (𝓝 (g t)) := by
        simpa using hg_tend.sub hlin_tend
      refine le_of_tendsto hdiff_tend ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      linarith [hsemi.sub_le_mul_sub ht (hS_sub hs.1) hs.2.1.le, hfg s hs.1]
    have hle : f t ≤ g t := by
      have : (𝓝[S ∩ Ioo t₁ t] t).NeBot := by
        rw [nhdsWithin_neBot]; intro U hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        have hat : max (t - ε) t₁ < t := max_lt (by linarith) ht_Ioo.1
        have hm_Ioo : (max (t - ε) t₁ + t) / 2 ∈ Ioo (max (t - ε) t₁) t :=
          ⟨by linarith, by linarith⟩
        have hm_Ico : (max (t - ε) t₁ + t) / 2 ∈ Ico t₁ t₂ :=
          ⟨(le_max_right _ _).trans hm_Ioo.1.le, hm_Ioo.2.trans ht_Ioo.2⟩
        obtain ⟨s, hs_Ioo, hsS⟩ :=
          mem_closure_iff.mp (hS_dense hm_Ico) (Ioo (max (t - ε) t₁) t) isOpen_Ioo hm_Ioo
        refine ⟨s, hball ?_, hsS, (le_max_right _ _).trans_lt hs_Ioo.1, hs_Ioo.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_left _ _).trans_lt hs_Ioo.1], by linarith [hs_Ioo.2]⟩
      have hg_tend : Tendsto g (𝓝[S ∩ Ioo t₁ t] t) (𝓝 (g t)) :=
        (hg_cont t ht).mono fun s hs ↦ hS_sub hs.1
      have hlin_tend : Tendsto (fun s ↦ C * (t - s)) (𝓝[S ∩ Ioo t₁ t] t) (𝓝 (C * (t - t))) :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto t).mono_left
          nhdsWithin_le_nhds
      have hsum_tend : Tendsto (fun s ↦ g s + C * (t - s)) (𝓝[S ∩ Ioo t₁ t] t) (𝓝 (g t)) := by
        simpa using hg_tend.add hlin_tend
      refine ge_of_tendsto hsum_tend ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      linarith [hsemi.sub_le_mul_sub (hS_sub hs.1) ht hs.2.2.le, hfg s hs.1]
    exact le_antisymm hle hge

/-- Almost-everywhere equality upgrade on $[t_1, t_2)$: if $f$ is $C$-semi-antitone on
$[t_1, t_2)$, $g$ is continuous on $[t_1, t_2)$, $f(t_1) = g(t_1)$, and $f = g$ Lebesgue-almost
everywhere on $[t_1, t_2)$, then $f = g$ everywhere on $[t_1, t_2)$. -/
theorem eq_on_Ico_of_isSemiAntitoneOn_of_ae_imp {f g : ℝ → ℝ} {C t₁ t₂ : ℝ}
    (hsemi : IsSemiAntitoneOn f C (Ico t₁ t₂)) (hg_cont : ContinuousOn g (Ico t₁ t₂))
    (hft₁ : f t₁ = g t₁) (hae : ∀ᵐ s : ℝ ∂volume, s ∈ Ico t₁ t₂ → f s = g s)
    {t : ℝ} (ht : t ∈ Ico t₁ t₂) : f t = g t := by
  let S : Set ℝ := {t₁} ∪ {u : ℝ | u ∈ Ico t₁ t₂ ∧ f u = g u}
  have hS_sub : S ⊆ Ico t₁ t₂ := by
    rintro u (h1 | hu_mem)
    · rw [mem_singleton_iff.mp h1]; exact ⟨le_rfl, ht.1.trans_lt ht.2⟩
    · exact hu_mem.1
  have hS_dense : Ico t₁ t₂ ⊆ closure S := by
    intro x hx; rw [mem_closure_iff]; intro U hU hxU
    rcases Metric.mem_nhds_iff.mp (hU.mem_nhds hxU) with ⟨ε, hε, hball⟩
    have hxb : x < min (x + ε) t₂ := lt_min (lt_add_of_pos_right x hε) hx.2
    by_contra hempty
    have hsub : Ioo x (min (x + ε) t₂) ⊆ {u : ℝ | ¬ (u ∈ Ico t₁ t₂ → f u = g u)} := by
      intro s hs hPs
      have hs_ball : s ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        exact sub_lt_iff_lt_add'.mpr (lt_of_lt_of_le hs.2 (min_le_left (x + ε) t₂))
      have hs_Ico : s ∈ Ico t₁ t₂ :=
        ⟨hx.1.trans hs.1.le, lt_of_lt_of_le hs.2 (min_le_right (x + ε) t₂)⟩
      exact hempty ⟨s, hball hs_ball, Or.inr ⟨hs_Ico, hPs hs_Ico⟩⟩
    have hvol0 : (volume : Measure ℝ) (Ioo x (min (x + ε) t₂)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    exact not_lt_of_ge hvol0 (sub_pos.mpr hxb)
  refine eq_on_Ico_of_isSemiAntitoneOn_of_eq_on_dense hS_sub hS_dense
    (Or.inl (mem_singleton t₁)) hsemi hg_cont ?_ ht
  rintro s (hs1 | ⟨_, hfg⟩)
  · rwa [mem_singleton_iff.mp hs1]
  · exact hfg

end SemiAntitoneAndOneSidedLimits

section LuzinNAndBanachZaretskii

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies Luzin's condition $(N)$ on
$s \subseteq \mathbb{R}$ if every Lebesgue-null subset $N \subseteq s$ has Lebesgue-null image
$f(N)$. -/
def HasLuzinNPropertyOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ⦃N : Set ℝ⦄, N ⊆ s → volume N = 0 → volume (f '' N) = 0

/-- Definitional equality characterizing `HasLuzinNPropertyOn`. -/
theorem hasLuzinNPropertyOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    HasLuzinNPropertyOn f s = ∀ ⦃N : Set ℝ⦄, N ⊆ s → volume N = 0 → volume (f '' N) = 0 := rfl

/-- Equivalence characterizing `HasLuzinNPropertyOn` via Lebesgue-null images. -/
@[simp, grind =]
theorem hasLuzinNPropertyOn_iff (f : ℝ → ℝ) (s : Set ℝ) :
    HasLuzinNPropertyOn f s ↔ ∀ ⦃N : Set ℝ⦄, N ⊆ s → volume N = 0 → volume (f '' N) = 0 := Iff.rfl

/-- Subset monotonicity of Luzin's condition $(N)$. -/
theorem HasLuzinNPropertyOn.mono {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : HasLuzinNPropertyOn f s) (hts : t ⊆ s) : HasLuzinNPropertyOn f t :=
  fun _ hNt hN0 ↦ hf (hNt.trans hts) hN0

/-- Congruence of `HasLuzinNPropertyOn` under pointwise equality on $s$. -/
theorem HasLuzinNPropertyOn.congr {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : HasLuzinNPropertyOn f s) (hfg : EqOn f g s) : HasLuzinNPropertyOn g s := by
  intro N hNs hN0; rw [← image_congr (hfg.mono hNs)]; exact hf hNs hN0

/-- Equivalence of `HasLuzinNPropertyOn` for functions agreeing on $s$. -/
theorem hasLuzinNPropertyOn_congr {f g : ℝ → ℝ} {s : Set ℝ} (hfg : EqOn f g s) :
    HasLuzinNPropertyOn f s ↔ HasLuzinNPropertyOn g s :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Closure of Luzin's condition $(N)$ under binary unions of domains. -/
theorem HasLuzinNPropertyOn.union {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : HasLuzinNPropertyOn f s) (ht : HasLuzinNPropertyOn f t) :
    HasLuzinNPropertyOn f (s ∪ t) := by
  intro N hNst hN0
  have hsub : f '' N ⊆ f '' (N ∩ s) ∪ f '' (N ∩ t) := by
    rw [← image_union, ← inter_union_distrib_left]
    exact image_mono (subset_inter subset_rfl hNst)
  exact measure_mono_null hsub (measure_union_null
    (hs inter_subset_right (measure_mono_null inter_subset_left hN0))
    (ht inter_subset_right (measure_mono_null inter_subset_left hN0)))

/-- Union characterization of Luzin's condition $(N)$ on $s \cup t$. -/
theorem hasLuzinNPropertyOn_union_iff {f : ℝ → ℝ} {s t : Set ℝ} :
    HasLuzinNPropertyOn f (s ∪ t) ↔ HasLuzinNPropertyOn f s ∧ HasLuzinNPropertyOn f t :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨hs, ht⟩ ↦ hs.union ht⟩

/-- Closure of Luzin's condition $(N)$ under composition when $f(s) \subseteq t$. -/
theorem HasLuzinNPropertyOn.comp {f g : ℝ → ℝ} {s t : Set ℝ}
    (hg : HasLuzinNPropertyOn g t) (hf : HasLuzinNPropertyOn f s) (hm : MapsTo f s t) :
    HasLuzinNPropertyOn (g ∘ f) s := by
  intro N hNs hN0; rw [image_comp]
  exact hg ((image_mono hNs).trans hm.image_subset) (hf hNs hN0)

/-- Every constant function $x \mapsto c$ satisfies Luzin's condition $(N)$ on any subset $s$. -/
theorem hasLuzinNPropertyOn_const (c : ℝ) (s : Set ℝ) : HasLuzinNPropertyOn (fun _ ↦ c) s :=
  fun _ _ _ ↦ measure_mono_null (by rintro _ ⟨_, _, rfl⟩; rfl) (measure_singleton c)

/-- Every Lipschitz function $f : \mathbb{R} \to \mathbb{R}$ on $s$ satisfies Luzin's condition
$(N)$ on $s$. -/
theorem LipschitzOnWith.hasLuzinNPropertyOn {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) : HasLuzinNPropertyOn f s := by
  intro N hNs hN0; have hle := (hf.mono hNs).hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, hN0, mul_zero, nonpos_iff_eq_zero] at hle; exact hle

/-- Every function $f : \mathbb{R} \to \mathbb{R}$ differentiable on $s$ satisfies Luzin's
condition $(N)$ on $s$. -/
theorem DifferentiableOn.hasLuzinNPropertyOn {f : ℝ → ℝ} {s : Set ℝ}
    (hf : DifferentiableOn ℝ f s) : HasLuzinNPropertyOn f s :=
  fun _ hNs hN0 ↦
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hf.mono hNs) hN0

/-- If $f$ is differentiable on $s \setminus E$ and $\mathrm{volume}(f(s \cap E)) = 0$, then $f$
satisfies Luzin's condition $(N)$ on $s$. -/
theorem hasLuzinNPropertyOn_of_differentiableOn_diff_of_image_null
    {f : ℝ → ℝ} {s E : Set ℝ} (hf : DifferentiableOn ℝ f (s \ E))
    (hE : volume (f '' (s ∩ E)) = 0) : HasLuzinNPropertyOn f s := by
  intro N hNs hN0
  have hsub : f '' N ⊆ f '' (N \ E) ∪ f '' (N ∩ E) := by rw [← image_union, sdiff_union_inter]
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hf.mono (sdiff_subset_sdiff_left hNs)) (measure_mono_null sdiff_subset hN0)
  · exact measure_mono_null (image_mono (inter_subset_inter_left E hNs)) hE

/-- If $E \subseteq \mathbb{R}$ is countable and $f$ is differentiable on $s \setminus E$, then
$f$ satisfies Luzin's condition $(N)$ on $s$. -/
theorem hasLuzinNPropertyOn_of_differentiableOn_off_countable
    {f : ℝ → ℝ} {s E : Set ℝ} (hE : E.Countable) (hf : DifferentiableOn ℝ f (s \ E)) :
    HasLuzinNPropertyOn f s :=
  hasLuzinNPropertyOn_of_differentiableOn_diff_of_image_null hf
    (((hE.mono inter_subset_right).image f).measure_zero volume)

/-- If the image under $f$ of the non-differentiability locus in $s$ is Lebesgue-null, then $f$
satisfies Luzin's condition $(N)$ on $s$. -/
theorem hasLuzinNPropertyOn_of_image_not_differentiableAt_null {f : ℝ → ℝ} {s : Set ℝ}
    (hD : volume (f '' {x : ℝ | x ∈ s ∧ ¬ DifferentiableAt ℝ f x}) = 0) :
    HasLuzinNPropertyOn f s := by
  refine hasLuzinNPropertyOn_of_differentiableOn_diff_of_image_null
    (E := {x : ℝ | x ∈ s ∧ ¬ DifferentiableAt ℝ f x}) (fun x hx ↦ ?_)
    (measure_mono_null (image_mono inter_subset_right) hD)
  exact (not_not.mp fun hnd ↦ hx.2 ⟨hx.1, hnd⟩).differentiableWithinAt

/-- For $f$ of bounded variation on $[\min(a, b), \max(a, b)]$, Luzin's condition $(N)$ holds if
and only if the image of the non-differentiability locus has Lebesgue measure zero. -/
theorem BoundedVariationOn.hasLuzinNPropertyOn_uIcc_iff_not_differentiableAt
    {f : ℝ → ℝ} {a b : ℝ} (hf : BoundedVariationOn f (uIcc a b)) :
    HasLuzinNPropertyOn f (uIcc a b) ↔
      volume (f '' {x : ℝ | x ∈ uIcc a b ∧ ¬ DifferentiableAt ℝ f x}) = 0 := by
  refine ⟨fun hL ↦ hL (fun _ hx ↦ hx.1) ?_, hasLuzinNPropertyOn_of_image_not_differentiableAt_null⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hf.ae_differentiableAt_of_mem_uIcc] with x hx hmem using hmem.2 (hx hmem.1)

/-- Every function $f : \mathbb{R} \to \mathbb{R}$ absolutely continuous on
$[\min(a, b), \max(a, b)]$ satisfies Luzin's condition $(N)$ on $[\min(a, b), \max(a, b)]$. -/
theorem AbsolutelyContinuousOnInterval.hasLuzinNPropertyOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) : HasLuzinNPropertyOn f (uIcc a b) := by
  intro N hNs hN0
  let g : ℝ → ℝ := (uIcc a b).indicator (fun t ↦ |deriv f t|)
  have hg_int_on : IntegrableOn (fun t ↦ |deriv f t|) (uIcc a b) volume := by
    rw [uIcc, ← intervalIntegrable_iff_integrableOn_Icc_of_le (min_le_max (a := a) (b := b))]
    exact (AbsolutelyContinuousOnInterval.mono hf (by simp [uIcc])).intervalIntegrable_deriv.abs
  have hg : Integrable g volume := hg_int_on.integrable_indicator measurableSet_uIcc
  have hgnn : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
  have hG_sub : ∀ x y : ℝ, (∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t) =
      ∫ t in x..y, g t := fun x y ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (a := 0) (b := x)) (hg.intervalIntegrable (a := x) (b := y)),
      add_sub_cancel_left]
  let G : StieltjesFunction ℝ :=
    { toFun := fun x ↦ ∫ t in (0 : ℝ)..x, g t
      mono' := fun x y hxy ↦ by
        have hpos : 0 ≤ ∫ t in x..y, g t := intervalIntegral.integral_nonneg hxy fun t _ ↦ hgnn t
        dsimp; linarith [hG_sub x y]
      right_continuous' := fun x ↦ (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg.intervalIntegrable) 0).continuousWithinAt }
  have hfg : ∀ ⦃x y : ℝ⦄, x ∈ uIcc a b → y ∈ uIcc a b → x ≤ y → dist (f x) (f y) ≤ G y - G x := by
    intro x y hx hy hxy; have hxy_sub : uIcc x y ⊆ uIcc a b := uIcc_subset_uIcc hx hy
    have hG_apply : ∀ z : ℝ, G z = ∫ t in (0 : ℝ)..z, g t := fun _ ↦ rfl
    rw [hG_apply, hG_apply, Real.dist_eq, abs_sub_comm,
      ← (AbsolutelyContinuousOnInterval.mono hf hxy_sub).integral_deriv_eq_sub, hG_sub]
    calc |∫ t in x..y, deriv f t| ≤ ∫ t in x..y, |deriv f t| :=
          intervalIntegral.abs_integral_le_integral_abs hxy
      _ = ∫ t in x..y, g t := intervalIntegral.integral_congr fun t ht ↦
            (indicator_of_mem (hxy_sub ht) (fun t ↦ |deriv f t|)).symm
  have hlen : ∀ t : Set ℝ, volume (f '' (t ∩ uIcc a b)) ≤ G.length t := fun t ↦ by
    rw [G.length_eq]
    refine le_iInf fun c ↦ le_iInf fun d ↦ le_iInf fun hcd ↦ ?_
    have hbot : botSet (R := ℝ) = ∅ := by ext x; simp [botSet, not_isBot]
    rw [hbot, sdiff_empty] at hcd
    refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le ?_)
    rintro _ ⟨x, ⟨hxt, hxs⟩, rfl⟩ _ ⟨y, ⟨hyt, hys⟩, rfl⟩
    have hx : x ∈ Ioc c d := hcd hxt; have hy : y ∈ Ioc c d := hcd hyt
    rcases le_total x y with hxy | hyx
    · exact (hfg hxs hys hxy).trans (sub_le_sub (G.mono hy.2) (G.mono hx.1.le))
    · exact (dist_comm _ _).trans_le
        ((hfg hys hxs hyx).trans (sub_le_sub (G.mono hx.2) (G.mono hy.1.le)))
  have houter : volume (f '' N) ≤ G.outer N := by
    rw [StieltjesFunction.outer, OuterMeasure.ofFunction_apply]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have hsub : f '' N ⊆ ⋃ i, f '' (t i ∩ uIcc a b) := by
      rintro _ ⟨x, hxN, rfl⟩; obtain ⟨i, hxi⟩ := mem_iUnion.mp (ht hxN)
      exact mem_iUnion.mpr ⟨i, x, ⟨hxi, hNs hxN⟩, rfl⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    gcongr with i
    exact hlen (t i)
  let μG : Measure ℝ := G.outer.toMeasure
    ((BorelSpace.measurable_eq (α := ℝ)).symm ▸ G.borel_le_measurable)
  have : IsLocallyFiniteMeasure μG := ⟨fun x ↦ ⟨Ioc (x - 1) (x + 1),
    Ioc_mem_nhds (by linarith) (by linarith), by
      rw [toMeasure_apply _ _ measurableSet_Ioc, G.outer_Ioc]
      exact ENNReal.ofReal_lt_top⟩⟩
  have hmeas : volume (f '' N) ≤ μG N := by
    rw [← μG.toOuterMeasure_apply, toMeasure_toOuterMeasure, G.outer_trim]
    exact houter
  have hG_eq : μG = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    refine Measure.ext_of_Ioc _ _ fun c d hcd ↦ ?_
    rw [toMeasure_apply _ _ measurableSet_Ioc, G.outer_Ioc,
      withDensity_apply _ measurableSet_Ioc]
    rw [show G d = ∫ t in (0 : ℝ)..d, g t from rfl, show G c = ∫ t in (0 : ℝ)..c, g t from rfl,
      hG_sub, intervalIntegral.integral_of_le hcd.le,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg.integrableOn (Eventually.of_forall hgnn)]
  rw [hG_eq, withDensity_absolutelyContinuous volume _ hN0, nonpos_iff_eq_zero] at hmeas
  exact hmeas

/-- One-dimensional area inequality under Luzin's condition $(N)$: for Borel-measurable
$E \subseteq s$ on which $f$ is differentiable almost everywhere,
$\mathrm{volume}(f(E)) \le \int_E^{\mathrm{L}} |f'(x)|\,\mathrm{d}x$. -/
theorem volume_image_le_lintegral_abs_deriv_of_hasLuzinNPropertyOn {f : ℝ → ℝ} {s E : Set ℝ}
    (hEs : E ⊆ s) (hE : MeasurableSet E)
    (hdiff : ∀ᵐ x ∂volume, x ∈ E → DifferentiableAt ℝ f x)
    (hluzin : HasLuzinNPropertyOn f s) :
    volume (f '' E) ≤ ∫⁻ x in E, ENNReal.ofReal |deriv f x| ∂volume := by
  have hN0 : volume {x : ℝ | x ∈ E ∧ ¬ DifferentiableAt ℝ f x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hdiff] with x hx hmem using hmem.2 (hx hmem.1)
  obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null hN0
  let S : Set ℝ := E ∩ M
  let D : Set ℝ := E \ S
  have hS0 : volume S = 0 := measure_mono_null inter_subset_right hM0
  have hD_meas : MeasurableSet D := hE.diff (hE.inter hM_meas)
  have hE_eq : E = D ∪ S := (sdiff_union_of_subset inter_subset_left).symm
  have hfS0 : volume (f '' S) = 0 := hluzin (inter_subset_left.trans hEs) hS0
  have hfD : volume (f '' D) ≤ ∫⁻ x in D, ENNReal.ofReal |deriv f x| ∂volume := by
    have hjac := addHaar_image_le_lintegral_abs_det_fderiv (f := f)
      (f' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv f x)) volume hD_meas
      fun x hx ↦ (not_not.mp fun hnd ↦ hx.2 ⟨hx.1, hNM ⟨hx.1, hnd⟩⟩).hasDerivAt
        |>.hasDerivWithinAt.hasFDerivWithinAt
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using hjac
  calc volume (f '' E) = volume (f '' D ∪ f '' S) := by rw [← image_union, ← hE_eq]
    _ ≤ volume (f '' D) + volume (f '' S) := measure_union_le _ _
    _ = volume (f '' D) := by rw [hfS0, add_zero]
    _ ≤ ∫⁻ x in D, ENNReal.ofReal |deriv f x| ∂volume := hfD
    _ ≤ ∫⁻ x in E, ENNReal.ofReal |deriv f x| ∂volume := lintegral_mono_set sdiff_subset

/-- Area inequality $\mathrm{volume}(f(E)) \le \int_E^{\mathrm{L}} |f'(x)|\,\mathrm{d}x$ for $f$ of
bounded variation satisfying Luzin's condition $(N)$ on $[\min(a, b), \max(a, b)]$. -/
theorem BoundedVariationOn.volume_image_le_lintegral_abs_deriv {f : ℝ → ℝ} {a b : ℝ} {E : Set ℝ}
    (hbv : BoundedVariationOn f (uIcc a b)) (hluzin : HasLuzinNPropertyOn f (uIcc a b))
    (hE_sub : E ⊆ uIcc a b) (hE : MeasurableSet E) :
    volume (f '' E) ≤ ∫⁻ x in E, ENNReal.ofReal |deriv f x| ∂volume := by
  refine volume_image_le_lintegral_abs_deriv_of_hasLuzinNPropertyOn hE_sub hE ?_ hluzin
  filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc] with x hx hxE using hx (hE_sub hxE)

/-- **Banach–Zaretskii sufficiency**: if $f : \mathbb{R} \to \mathbb{R}$ is continuous, has bounded
variation, and satisfies Luzin's condition $(N)$ on $[\min(a, b), \max(a, b)]$, then $f$ is
absolutely continuous on $[\min(a, b), \max(a, b)]$. -/
theorem absolutelyContinuousOnInterval_of_boundedVariationOn_of_hasLuzinNPropertyOn
    {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (uIcc a b))
    (hbv : BoundedVariationOn f (uIcc a b)) (hluzin : HasLuzinNPropertyOn f (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint : IntervalIntegrable (fun x ↦ |deriv f x|) volume a b :=
    hbv.intervalIntegrable_deriv.abs
  let G : ℝ → ℝ := fun t ↦ ∫ x in a..t, |deriv f x|
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hle_of_le : ∀ ⦃c d : ℝ⦄, c ∈ uIcc a b → d ∈ uIcc a b → c ≤ d →
      dist (f c) (f d) ≤ dist (G c) (G d) := by
    intro c d hc hd hcd
    have hsub : Icc c d ⊆ uIcc a b := uIcc_of_le hcd ▸ uIcc_subset_uIcc hc hd
    have hivt : uIcc (f c) (f d) ⊆ f '' Icc c d :=
      uIcc_of_le hcd ▸ intermediate_value_uIcc (hcont.mono (uIcc_subset_uIcc hc hd))
    have hint_cd : IntegrableOn (fun x ↦ |deriv f x|) (Icc c d) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mp
        (hint.mono_set (uIcc_subset_uIcc hc hd))
    have hvol_le : ENNReal.ofReal (dist (f c) (f d)) ≤
        ENNReal.ofReal (∫ x in Icc c d, |deriv f x|) :=
      calc ENNReal.ofReal (dist (f c) (f d)) = volume (uIcc (f c) (f d)) := by
              rw [uIcc, Real.volume_Icc, dist_comm, Real.dist_eq, max_sub_min_eq_abs]
        _ ≤ volume (f '' Icc c d) := measure_mono hivt
        _ ≤ ∫⁻ x in Icc c d, ENNReal.ofReal |deriv f x| ∂volume :=
            hbv.volume_image_le_lintegral_abs_deriv hluzin hsub measurableSet_Icc
        _ = ENNReal.ofReal (∫ x in Icc c d, |deriv f x|) :=
            (ofReal_integral_eq_lintegral_ofReal hint_cd
              (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
    have hG_diff : G d - G c = ∫ x in c..d, |deriv f x| := by
      dsimp [G]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hc))
        (hint.mono_set (uIcc_subset_uIcc hc hd)), add_sub_cancel_left]
    have hdist_G : dist (G c) (G d) = ∫ x in Icc c d, |deriv f x| := by
      rw [dist_comm, Real.dist_eq, hG_diff,
        abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ ↦ abs_nonneg _),
        intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
    rwa [← hdist_G, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hvol_le
  have hdist_le : ∀ ⦃c d : ℝ⦄, c ∈ uIcc a b → d ∈ uIcc a b →
      dist (f c) (f d) ≤ dist (G c) (G d) := fun c d hc hd ↦ by
    rcases le_total c d with hcd | hdc
    · exact hle_of_le hc hd hcd
    · rw [dist_comm (f c), dist_comm (G c)]; exact hle_of_le hd hc hdc
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hG_ac
  filter_upwards [inf_le_right (b := 𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b))
    (mem_principal_self _)] with E hE
  exact Finset.sum_le_sum fun i hi ↦ hdist_le (hE.1 i hi).1 (hE.1 i hi).2

/-- **Banach–Zaretskii theorem**: $f : \mathbb{R} \to \mathbb{R}$ is absolutely continuous on
$[\min(a, b), \max(a, b)]$ if and only if $f$ is continuous, has bounded variation, and satisfies
Luzin's condition $(N)$ on $[\min(a, b), \max(a, b)]$. -/
theorem absolutelyContinuousOnInterval_iff_hasLuzinNPropertyOn {f : ℝ → ℝ} {a b : ℝ} :
    AbsolutelyContinuousOnInterval f a b ↔
      ContinuousOn f (uIcc a b) ∧ BoundedVariationOn f (uIcc a b) ∧
        HasLuzinNPropertyOn f (uIcc a b) :=
  ⟨fun hf ↦ ⟨hf.continuousOn, hf.boundedVariationOn, hf.hasLuzinNPropertyOn⟩,
    fun ⟨hcont, hbv, hluzin⟩ ↦
      absolutelyContinuousOnInterval_of_boundedVariationOn_of_hasLuzinNPropertyOn
        hcont hbv hluzin⟩

private lemma sub_eq_intervalIntegral_of_hasDerivAt_off_countable_subinterval
    {f f' : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} (hs : s.Countable) (hcont : ContinuousOn f (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ uIcc a b)
    (ht₂ : t₂ ∈ uIcc a b) : f t₂ - f t₁ = ∫ x in t₁..t₂, f' x := by
  have hsub : uIcc t₁ t₂ ⊆ uIcc a b := uIcc_subset_uIcc ht₁ ht₂
  have hsub_oo : Ioo (min t₁ t₂) (max t₁ t₂) ⊆ Ioo (min a b) (max a b) := fun x hx ↦
    ⟨lt_of_le_of_lt (le_min ht₁.1 ht₂.1) hx.1, lt_of_lt_of_le hx.2 (max_le ht₁.2 ht₂.2)⟩
  exact (integral_eq_of_hasDerivAt_off_countable f f' hs (hcont.mono hsub)
    (fun x hx ↦ hderiv x ⟨hsub_oo hx.1, hx.2⟩) (hint.mono_set hsub)).symm

/-- Automatic interval integrability of $f'$ for $f$ of bounded variation on
$[\min(a, b), \max(a, b)]$ with derivative $f'$ outside a countable set $s$. -/
theorem intervalIntegrable_of_boundedVariationOn_of_hasDerivAt_off_countable
    {f f' : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hbv : BoundedVariationOn f (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x) :
    IntervalIntegrable f' volume a b := by
  have hE : (s ∪ {min a b, max a b}).Countable := hs.union ((countable_singleton _).insert _)
  have hae : ∀ᵐ x ∂volume, x ∉ s ∪ {min a b, max a b} :=
    compl_mem_ae_iff.mpr (hE.measure_zero volume)
  refine hbv.intervalIntegrable_deriv.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hae] with x hxnot hx_uIoc
  rw [uIoc, mem_Ioc] at hx_uIoc
  exact (hderiv x ⟨⟨hx_uIoc.1, lt_of_le_of_ne hx_uIoc.2 fun heq ↦ hxnot (Or.inr (Or.inr heq))⟩,
    fun hxs ↦ hxnot (Or.inl hxs)⟩).deriv

/-- Fundamental theorem of calculus off a countable set $s$ for continuous $f$ of bounded variation
on $[\min(a, b), \max(a, b)]$. -/
theorem sub_eq_intervalIntegral_of_boundedVariationOn_of_hasDerivAt_off_countable
    {f f' : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hcont : ContinuousOn f (uIcc a b)) (hbv : BoundedVariationOn f (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ uIcc a b) (ht₂ : t₂ ∈ uIcc a b) :
    f t₂ - f t₁ = ∫ x in t₁..t₂, f' x :=
  sub_eq_intervalIntegral_of_hasDerivAt_off_countable_subinterval hs hcont hderiv
    (intervalIntegrable_of_boundedVariationOn_of_hasDerivAt_off_countable hs hbv hderiv) ht₁ ht₂

/-- Absolute continuity of continuous bounded-variation functions differentiable outside a
countable set $s$. -/
theorem absolutelyContinuousOnInterval_of_boundedVariationOn_of_hasDerivAt_off_countable
    {f f' : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hcont : ContinuousOn f (uIcc a b)) (hbv : BoundedVariationOn f (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x) :
    AbsolutelyContinuousOnInterval f a b :=
  hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hs hderiv
    (intervalIntegrable_of_boundedVariationOn_of_hasDerivAt_off_countable hs hbv hderiv)

/-- Automatic interval integrability of $f'$ for $C$-semi-antitone $f$ on $[\min(a, b), \max(a, b)]$
with derivative $f'$ outside a countable set $s$. -/
theorem intervalIntegrable_of_isSemiAntitoneOn_of_hasDerivAt_off_countable
    {f f' : ℝ → ℝ} {C a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hf : IsSemiAntitoneOn f C (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x) :
    IntervalIntegrable f' volume a b :=
  intervalIntegrable_of_boundedVariationOn_of_hasDerivAt_off_countable hs
    hf.boundedVariationOn_uIcc hderiv

/-- Fundamental theorem of calculus off a countable set $s$ for continuous $C$-semi-antitone $f$ on
$[\min(a, b), \max(a, b)]$. -/
theorem sub_eq_intervalIntegral_of_isSemiAntitoneOn_of_hasDerivAt_off_countable
    {f f' : ℝ → ℝ} {C a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hcont : ContinuousOn f (uIcc a b)) (hf : IsSemiAntitoneOn f C (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ uIcc a b) (ht₂ : t₂ ∈ uIcc a b) :
    f t₂ - f t₁ = ∫ x in t₁..t₂, f' x :=
  sub_eq_intervalIntegral_of_boundedVariationOn_of_hasDerivAt_off_countable hs hcont
    hf.boundedVariationOn_uIcc hderiv ht₁ ht₂

/-- Absolute continuity of continuous $C$-semi-antitone functions differentiable outside a
countable set $s$. -/
theorem absolutelyContinuousOnInterval_of_isSemiAntitoneOn_of_hasDerivAt_off_countable
    {f f' : ℝ → ℝ} {C a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hcont : ContinuousOn f (uIcc a b)) (hf : IsSemiAntitoneOn f C (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x) :
    AbsolutelyContinuousOnInterval f a b :=
  absolutelyContinuousOnInterval_of_boundedVariationOn_of_hasDerivAt_off_countable hs hcont
    hf.boundedVariationOn_uIcc hderiv

/-- The quadratic function $x \mapsto x^2$ satisfies Luzin's condition $(N)$ on $[0, 1]$. -/
theorem hasLuzinNPropertyOn_sq_Icc : HasLuzinNPropertyOn (fun x : ℝ ↦ x ^ 2) (Icc 0 1) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy ↦ ?_).hasLuzinNPropertyOn
  have hsq : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
  rw [Real.dist_eq, Real.dist_eq, hsq, abs_mul,
    abs_of_nonneg (by linarith [hx.1, hy.1] : 0 ≤ x + y)]
  exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2] : x + y ≤ (2 : ℝ)) (abs_nonneg _)

/-- Positive non-vacuity witness for `HasLuzinNPropertyOn` on $[0, 1]$. -/
theorem exists_hasLuzinNPropertyOn_Icc : ∃ f : ℝ → ℝ, HasLuzinNPropertyOn f (Icc 0 1) :=
  ⟨fun x ↦ x ^ 2, hasLuzinNPropertyOn_sq_Icc⟩

/-- The Cantor–Lebesgue binary surjection $\mathbb{R} \to \mathbb{R}$, sending each $x$ in the
ternary Cantor set to the real number in $[0, 1]$ with the corresponding binary expansion and
taking the value $0$ outside the ternary Cantor set. -/
noncomputable def cantorBinarySurjection (x : ℝ) : ℝ :=
  have : Decidable (x ∈ cantorSet) := Classical.propDecidable _
  if hx : x ∈ cantorSet then (Real.fromBinary (cantorSetEquivNatToBool ⟨x, hx⟩) : ℝ) else 0

/-- Definitional piecewise formula for `cantorBinarySurjection`. -/
theorem cantorBinarySurjection_def (x : ℝ) :
    cantorBinarySurjection x =
      have : Decidable (x ∈ cantorSet) := Classical.propDecidable _
      if hx : x ∈ cantorSet then (Real.fromBinary (cantorSetEquivNatToBool ⟨x, hx⟩) : ℝ) else 0 :=
  rfl

/-- On `cantorSet`, `cantorBinarySurjection` evaluates the binary code of a Cantor point. -/
@[simp, grind =]
theorem cantorBinarySurjection_of_mem {x : ℝ} (hx : x ∈ cantorSet) :
    cantorBinarySurjection x = Real.fromBinary (cantorSetEquivNatToBool ⟨x, hx⟩) := by
  simp [cantorBinarySurjection, hx]

/-- Outside `cantorSet`, `cantorBinarySurjection` takes the value $0$. -/
@[simp, grind =]
theorem cantorBinarySurjection_of_notMem {x : ℝ} (hx : x ∉ cantorSet) :
    cantorBinarySurjection x = 0 := by
  simp [cantorBinarySurjection, hx]

/-- Every value of `cantorBinarySurjection` lies in $[0, 1]$. -/
theorem cantorBinarySurjection_mem_Icc (x : ℝ) :
    cantorBinarySurjection x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ cantorSet
  · rw [cantorBinarySurjection_of_mem hx]; exact (Real.fromBinary _).property
  · rw [cantorBinarySurjection_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩

/-- `cantorBinarySurjection` maps the ternary Cantor set surjectively onto $[0, 1]$. -/
theorem surjOn_cantorBinarySurjection_cantorSet :
    SurjOn cantorBinarySurjection cantorSet (Icc 0 1) := by
  intro y hy
  obtain ⟨b, hb⟩ := Real.fromBinary_surjective ⟨y, hy⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := cantorSetEquivNatToBool.surjective b
  exact ⟨x, hx, (cantorBinarySurjection_of_mem hx).trans (congr_arg Subtype.val hb)⟩

/-- `cantorBinarySurjection` fails Luzin's condition $(N)$ on $[0, 1]$. -/
theorem not_hasLuzinNPropertyOn_cantorBinarySurjection_Icc :
    ¬ HasLuzinNPropertyOn cantorBinarySurjection (Icc 0 1) := by
  intro hL
  have h0 : volume (cantorBinarySurjection '' cantorSet) = 0 :=
    hL cantorSet_subset_unitInterval TauCeti.volume_cantorSet
  have h1 : (1 : ℝ≥0∞) ≤ volume (cantorBinarySurjection '' cantorSet) := by
    simpa using measure_mono (μ := volume) surjOn_cantorBinarySurjection_cantorSet
  simp [h0] at h1

/-- `TauCeti.cantorFunction` is continuous and of bounded variation on $[0, 1]$ yet fails Luzin's
condition $(N)$ on $[0, 1]$, witnessing sharpness of condition $(N)$ in Banach–Zaretskii. -/
theorem not_hasLuzinNPropertyOn_cantorFunction_Icc :
    ¬ HasLuzinNPropertyOn TauCeti.cantorFunction (Icc 0 1) := by
  intro hL
  have h0 : volume (TauCeti.cantorFunction '' cantorSet) = 0 :=
    hL cantorSet_subset_unitInterval TauCeti.volume_cantorSet
  rw [TauCeti.image_cantorFunction_cantorSet, Real.volume_Icc] at h0
  norm_num at h0

/-- Negative non-tautology witness: there exists $f : \mathbb{R} \to \mathbb{R}$ failing Luzin's
condition $(N)$ on $[0, 1]$. -/
theorem exists_not_hasLuzinNPropertyOn_Icc : ∃ f : ℝ → ℝ, ¬ HasLuzinNPropertyOn f (Icc 0 1) :=
  ⟨cantorBinarySurjection, not_hasLuzinNPropertyOn_cantorBinarySurjection_Icc⟩

end LuzinNAndBanachZaretskii
