module

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Quasi-Riemann Hypothesis for the Riemann Zeta Function

This module formalizes the canonical open-conjecture predicate for the Quasi-Riemann Hypothesis
`QuasiRiemannHypothesis β` (asserting that every nontrivial zero of the Riemann zeta function
$\zeta(s)$ in the open critical strip $0 < \mathrm{Re}(s) < 1$ satisfies
$\mathrm{Re}(s) \le \beta$), together with its functional-equation strip symmetry,
right-half-plane nonvanishing equivalence, monotonicity and relations with `RiemannHypothesis` and
`GeneralizedRiemannHypothesis`, and unconditional base-case and sharpness witnesses.

The Quasi-Riemann Hypothesis is stated purely as a `Prop` predicate following Mathlib's
`RiemannHypothesis` pattern; every theorem in this file is proved unconditionally in Lean with
standard axioms.

## Main declarations

- `QuasiRiemannHypothesis`, `quasiRiemannHypothesis_def`, `quasiRiemannHypothesis_iff`,
  `QuasiRiemannHypothesis.re_le`: canonical open-conjecture predicate, unfolding API, and
  critical-strip eliminator.
- `quasiRiemannHypothesis_iff_strip`, `QuasiRiemannHypothesis.mem_Icc_of_zero`:
  functional-equation symmetry localizing all critical-strip zeros to
  $\mathrm{Re}(s) \in [1 - \beta, \beta]$.
- `quasiRiemannHypothesis_iff_ne_zero_of_lt_re`,
  `QuasiRiemannHypothesis.riemannZeta_ne_zero_of_lt_re`,
  `QuasiRiemannHypothesis.riemannZeta_ne_zero_of_re_lt`:
  equivalence with right-half-plane nonvanishing on $\mathrm{Re}(s) > \beta$ (for $\beta \ge 0$)
  and two-sided nonvanishing eliminators away from $s = 1$.
- `QuasiRiemannHypothesis.mono`, `quasiRiemannHypothesis_half_iff`,
  `RiemannHypothesis.quasiRiemannHypothesis`, `GeneralizedRiemannHypothesis.quasiRiemannHypothesis`:
  monotonicity in $\beta$, exact equivalence at $\beta = 1 / 2$ with `RiemannHypothesis`, and
  implications from `RiemannHypothesis` and `GeneralizedRiemannHypothesis` for $\beta \ge 1 / 2$.
- `quasiRiemannHypothesis_of_one_le`, `quasiRiemannHypothesis_one`,
  `not_quasiRiemannHypothesis_of_lt_half`, `not_quasiRiemannHypothesis_zero`,
  `not_quasiRiemannHypothesis_quarter`:
  unconditional validity for $\beta \ge 1$ and unconditional refutation for all $\beta < 1 / 2$
  via Hardy's critical-line zeros (`riemannZetaCriticalLineZero`).

## References

* Shai Haran, *Meditations on the Farey Fractal*, arXiv:2105.14537 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Complex

/-! ### 1. Canonical Definition and Unfolding API -/

/-- The **Quasi-Riemann Hypothesis** at abscissa $\beta \in \mathbb{R}$: every zero of the Riemann
zeta function $\zeta(s)$ in the open critical strip $0 < \mathrm{Re}(s) < 1$ satisfies
$\mathrm{Re}(s) \le \beta$. -/
@[expose]
def QuasiRiemannHypothesis (β : ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re ≤ β

/-- Definitional equality for `QuasiRiemannHypothesis`. -/
lemma quasiRiemannHypothesis_def (β : ℝ) :
    QuasiRiemannHypothesis β =
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re ≤ β :=
  rfl

/-- Unfolding characterization of `QuasiRiemannHypothesis`. -/
theorem quasiRiemannHypothesis_iff (β : ℝ) :
    QuasiRiemannHypothesis β ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re ≤ β :=
  Iff.rfl

/-- Eliminator for `QuasiRiemannHypothesis`: every critical-strip zero of $\zeta(s)$ has real part
at most $\beta$. -/
theorem QuasiRiemannHypothesis.re_le {β : ℝ} (h : QuasiRiemannHypothesis β) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hζ : riemannZeta s = 0) : s.re ≤ β :=
  h s hs₀ hs₁ hζ

/-! ### 2. Strip Symmetry and Right-Half-Plane Nonvanishing Equivalences -/

private lemma riemannZeta_ne_zero_of_one_le_re_of_ne_one {s : ℂ} (hs : 1 ≤ s.re) (hs₁ : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  DirichletCharacter.LFunction_modOne_eq (χ := 1) ▸
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1) (.inr hs₁) hs

/-- By the functional equation for $\zeta(s)$, `QuasiRiemannHypothesis β` is equivalent to every
critical-strip zero satisfying $1 - \beta \le \mathrm{Re}(s) \le \beta$. -/
theorem quasiRiemannHypothesis_iff_strip (β : ℝ) :
    QuasiRiemannHypothesis β ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → 1 - β ≤ s.re ∧ s.re ≤ β := by
  refine ⟨fun h s hs₀ hs₁ hζ ↦ ?_, fun h s hs₀ hs₁ hζ ↦ (h s hs₀ hs₁ hζ).2⟩
  refine ⟨?_, h.re_le hs₀ hs₁ hζ⟩
  have h1s₀ : 0 < (1 - s).re := by simp [hs₁]
  have h1s₁ : (1 - s).re < 1 := by simp [hs₀]
  have h1sζ : riemannZeta (1 - s) = 0 := (riemannZeta_one_sub_eq_zero_iff hs₀ hs₁).mpr hζ
  have hle : (1 - s).re ≤ β := h.re_le h1s₀ h1s₁ h1sζ
  simp only [sub_re, one_re] at hle
  linarith

/-- Under `QuasiRiemannHypothesis β`, every zero of $\zeta(s)$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ satisfies $\mathrm{Re}(s) \in [1 - \beta, \beta]$. -/
theorem QuasiRiemannHypothesis.mem_Icc_of_zero {β : ℝ} (h : QuasiRiemannHypothesis β) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hζ : riemannZeta s = 0) :
    s.re ∈ Set.Icc (1 - β) β :=
  (quasiRiemannHypothesis_iff_strip β).mp h s hs₀ hs₁ hζ

/-- Under `QuasiRiemannHypothesis β`, $\zeta(s) \neq 0$ whenever $0 < \mathrm{Re}(s)$,
$\beta < \mathrm{Re}(s)$, and $s \neq 1$. -/
theorem QuasiRiemannHypothesis.riemannZeta_ne_zero_of_lt_re {β : ℝ} (h : QuasiRiemannHypothesis β)
    {s : ℂ} (hs₀ : 0 < s.re) (hβ : β < s.re) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 := by
  by_cases h1 : s.re < 1
  · exact fun hζ ↦ not_le_of_gt hβ (h.re_le hs₀ h1 hζ)
  · exact riemannZeta_ne_zero_of_one_le_re_of_ne_one (not_lt.mp h1) hs₁

/-- Under `QuasiRiemannHypothesis β`, $\zeta(s) \neq 0$ whenever $0 < \mathrm{Re}(s) < 1 - \beta$
and $s \neq 1$. -/
theorem QuasiRiemannHypothesis.riemannZeta_ne_zero_of_re_lt {β : ℝ} (h : QuasiRiemannHypothesis β)
    {s : ℂ} (hs₀ : 0 < s.re) (hs : s.re < 1 - β) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 := by
  by_cases h1 : s.re < 1
  · exact fun hζ ↦ not_le_of_gt hs (h.mem_Icc_of_zero hs₀ h1 hζ).1
  · exact riemannZeta_ne_zero_of_one_le_re_of_ne_one (not_lt.mp h1) hs₁

/-- For $\beta \ge 0$, `QuasiRiemannHypothesis β` is equivalent to nonvanishing of $\zeta(s)$ on
the open half-plane $\mathrm{Re}(s) > \beta$ away from $s = 1$. -/
theorem quasiRiemannHypothesis_iff_ne_zero_of_lt_re {β : ℝ} (hβ : 0 ≤ β) :
    QuasiRiemannHypothesis β ↔ ∀ s : ℂ, β < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  refine ⟨fun h s hβs hs₁ ↦ h.riemannZeta_ne_zero_of_lt_re (hβ.trans_lt hβs) hβs hs₁,
    fun h s _ hs₁ hζ ↦ ?_⟩
  by_contra hle
  have hs_ne : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
  exact h s (not_le.mp hle) hs_ne hζ

/-! ### 3. Monotonicity and Relations with RH and GRH -/

/-- Monotonicity of `QuasiRiemannHypothesis` in the abscissa $\beta$: if $\beta_1 \le \beta_2$,
then `QuasiRiemannHypothesis β₁` implies `QuasiRiemannHypothesis β₂`. -/
theorem QuasiRiemannHypothesis.mono {β₁ β₂ : ℝ} (h : QuasiRiemannHypothesis β₁) (hle : β₁ ≤ β₂) :
    QuasiRiemannHypothesis β₂ :=
  fun _ hs₀ hs₁ hζ ↦ (h.re_le hs₀ hs₁ hζ).trans hle

/-- At $\beta = 1 / 2$, `QuasiRiemannHypothesis (1 / 2)` is equivalent to Mathlib's
`RiemannHypothesis`. -/
theorem quasiRiemannHypothesis_half_iff :
    QuasiRiemannHypothesis (1 / 2) ↔ RiemannHypothesis := by
  rw [quasiRiemannHypothesis_iff_strip, riemannHypothesis_iff_strip]
  refine ⟨fun h s hs₀ hs₁ hζ ↦ ?_, fun h s hs₀ hs₁ hζ ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := h s hs₀ hs₁ hζ
    linarith
  · have hre := h s hs₀ hs₁ hζ
    constructor <;> linarith

/-- The classical `RiemannHypothesis` implies `QuasiRiemannHypothesis β` for every
$\beta \ge 1 / 2$. -/
theorem RiemannHypothesis.quasiRiemannHypothesis {β : ℝ} (hRH : RiemannHypothesis)
    (hβ : 1 / 2 ≤ β) : QuasiRiemannHypothesis β :=
  (quasiRiemannHypothesis_half_iff.mpr hRH).mono hβ

/-- The `GeneralizedRiemannHypothesis` implies `QuasiRiemannHypothesis β` for every
$\beta \ge 1 / 2$. -/
theorem GeneralizedRiemannHypothesis.quasiRiemannHypothesis {β : ℝ}
    (hGRH : GeneralizedRiemannHypothesis) (hβ : 1 / 2 ≤ β) : QuasiRiemannHypothesis β :=
  hGRH.riemannHypothesis.quasiRiemannHypothesis hβ

/-! ### 4. Unconditional Base Cases and Sharpness Witnesses -/

/-- Unconditional base case: `QuasiRiemannHypothesis β` holds for every $\beta \ge 1$. -/
theorem quasiRiemannHypothesis_of_one_le {β : ℝ} (hβ : 1 ≤ β) : QuasiRiemannHypothesis β :=
  fun _ _ hs₁ _ ↦ hs₁.le.trans hβ

/-- Unconditional base case at $\beta = 1$: `QuasiRiemannHypothesis 1` holds. -/
@[simp]
theorem quasiRiemannHypothesis_one : QuasiRiemannHypothesis 1 :=
  quasiRiemannHypothesis_of_one_le le_rfl

/-- Unconditional sharpness via Hardy's theorem: `QuasiRiemannHypothesis β` is false for every
$\beta < 1 / 2$, witnessed by the first critical-line zero `riemannZetaCriticalLineZero 0`. -/
theorem not_quasiRiemannHypothesis_of_lt_half {β : ℝ} (hβ : β < 1 / 2) :
    ¬ QuasiRiemannHypothesis β := by
  intro h
  have hre : (riemannZetaCriticalLineZero 0).re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  have hle := h.re_le (by linarith) (by linarith) (riemannZeta_criticalLineZero_eq_zero 0)
  linarith

/-- Concrete negative witness at $\beta = 0$: `QuasiRiemannHypothesis 0` is false. -/
theorem not_quasiRiemannHypothesis_zero : ¬ QuasiRiemannHypothesis 0 :=
  not_quasiRiemannHypothesis_of_lt_half (by norm_num)

/-- Concrete negative witness at $\beta = 1 / 4$: `QuasiRiemannHypothesis (1 / 4)` is false. -/
theorem not_quasiRiemannHypothesis_quarter : ¬ QuasiRiemannHypothesis (1 / 4) :=
  not_quasiRiemannHypothesis_of_lt_half (by norm_num)
