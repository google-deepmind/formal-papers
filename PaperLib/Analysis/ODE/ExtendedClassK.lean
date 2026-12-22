module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PiecewiseSmooth

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Extended Class $\mathcal{K}_\infty$ Functions and Barrier Comparison Principles

Reusable comparison-function infrastructure on all of $\mathbb{R}$ extending
`PaperLib.Analysis.ODE.ControlBarrier`:

1. **Extended class $\mathcal{K}_\infty$ (`ODE.IsExtendedClassKInf`)**: continuous, strictly
   increasing functions $\alpha : \mathbb{R} \to \mathbb{R}$ vanishing at `0` with
   $\lim_{r \to +\infty} \alpha(r) = +\infty$ and $\lim_{r \to -\infty} \alpha(r) = -\infty$,
   with `_def`/`_iff` APIs, sign properties, restriction to `ODE.IsClassKInf`, algebraic closure
   laws, and canonical witnesses.
2. **Khalil–Glotfelter barrier comparison**: right-derivative nonnegativity
   (`ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf`, valid without any Lipschitz
   hypothesis on `α`), and strict positivity preservation under linear upper growth on `[0, M]`
   (`ODE.pos_of_hasDerivWithinAt_ge_neg_mul`, `ODE.pos_of_hasDerivWithinAt_ge_neg_linearBound`).

## Main declarations

- `ODE.IsExtendedClassKInf`, `ODE.isExtendedClassKInf_def`, `ODE.isExtendedClassKInf_iff`
- `ODE.IsExtendedClassKInf.isClassKInf`, `ODE.IsExtendedClassKInf.comp`,
  `ODE.IsExtendedClassKInf.const_mul`, `ODE.IsExtendedClassKInf.add`,
  `ODE.IsExtendedClassKInf.max`, `ODE.IsExtendedClassKInf.add_max_neg_sub`
- `ODE.isExtendedClassKInf_id`, `ODE.isExtendedClassKInf_mul_left`, `ODE.isExtendedClassKInf_cube`
- `ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf_Ico`,
  `ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf`,
  `ODE.pos_of_hasDerivWithinAt_ge_neg_mul`,
  `ODE.pos_of_hasDerivWithinAt_ge_neg_linearBound`
- `ODE.not_isExtendedClassKInf_div_one_add`, `ODE.not_isExtendedClassKInf_sq`

## References

* Kwang Hak Kim, Mamadou Diagne, Miroslav Krstić, *Constant-Sum High-Order Barrier Functions for
  Safety Between Parallel Boundaries*, arXiv:2505.15932 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set

namespace ODE

/-! ## 1. Extended Class $\mathcal{K}_\infty$ Functions -/

section ExtendedClassKDefs

/-- Extended class $\mathcal{K}_\infty$: continuous on `ℝ`, vanishing at `0`, strictly monotone on
`ℝ`, diverging to `+∞` at `+∞` and `-∞` at `-∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot

/-- Definitional unfolding of `ODE.IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α =
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot) :=
  rfl

@[simp, grind =] theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔
      Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot :=
  Iff.rfl

namespace IsExtendedClassKInf
variable {α β : ℝ → ℝ}

theorem continuous (h : IsExtendedClassKInf α) : Continuous α := h.1

theorem map_zero (h : IsExtendedClassKInf α) : α 0 = 0 := h.2.1

theorem strictMono (h : IsExtendedClassKInf α) : StrictMono α := h.2.2.1

theorem monotone (h : IsExtendedClassKInf α) : Monotone α := h.strictMono.monotone

theorem tendsto_atTop (h : IsExtendedClassKInf α) : Tendsto α atTop atTop := h.2.2.2.1

theorem tendsto_atBot (h : IsExtendedClassKInf α) : Tendsto α atBot atBot := h.2.2.2.2

theorem pos_of_pos (h : IsExtendedClassKInf α) {r : ℝ} (hr : 0 < r) : 0 < α r :=
  h.map_zero ▸ h.strictMono hr

theorem neg_of_neg (h : IsExtendedClassKInf α) {r : ℝ} (hr : r < 0) : α r < 0 :=
  h.map_zero ▸ h.strictMono hr

theorem nonneg_of_nonneg (h : IsExtendedClassKInf α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r :=
  h.map_zero ▸ h.monotone hr

theorem nonpos_of_nonpos (h : IsExtendedClassKInf α) {r : ℝ} (hr : r ≤ 0) : α r ≤ 0 :=
  h.map_zero ▸ h.monotone hr

/-- Restricting an extended class $\mathcal{K}_\infty$ function gives `ODE.IsClassKInf`. -/
theorem isClassKInf (h : IsExtendedClassKInf α) : IsClassKInf α :=
  ⟨⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩, h.tendsto_atTop⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under composition. -/
theorem comp (h₁ : IsExtendedClassKInf α) (h₂ : IsExtendedClassKInf β) :
    IsExtendedClassKInf (α ∘ β) :=
  ⟨h₁.continuous.comp h₂.continuous, by simp [h₂.map_zero, h₁.map_zero],
    h₁.strictMono.comp h₂.strictMono, h₁.tendsto_atTop.comp h₂.tendsto_atTop,
    h₁.tendsto_atBot.comp h₂.tendsto_atBot⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsExtendedClassKInf α) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * α r) :=
  ⟨continuous_const.mul h.continuous, by simp [h.map_zero], h.strictMono.const_mul hc,
    Tendsto.const_mul_atTop hc h.tendsto_atTop, Tendsto.const_mul_atBot hc h.tendsto_atBot⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under pointwise addition. -/
theorem add (h₁ : IsExtendedClassKInf α) (h₂ : IsExtendedClassKInf β) :
    IsExtendedClassKInf (fun r ↦ α r + β r) := by
  refine ⟨h₁.continuous.add h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    h₁.strictMono.add h₂.strictMono, ?_, ?_⟩
  · refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b,
      h₂.tendsto_atTop.eventually_ge_atTop 0] with r hr1 hr2
    linarith
  · refine Filter.tendsto_atBot.mpr fun b ↦ ?_
    filter_upwards [h₁.tendsto_atBot.eventually_le_atBot b,
      h₂.tendsto_atBot.eventually_le_atBot 0] with r hr1 hr2
    linarith

/-- Extended class $\mathcal{K}_\infty$ is closed under pointwise maximum. -/
theorem max (h₁ : IsExtendedClassKInf α) (h₂ : IsExtendedClassKInf β) :
    IsExtendedClassKInf (fun r ↦ Max.max (α r) (β r)) :=
  ⟨h₁.continuous.max h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    fun _ _ hab ↦ max_lt_max (h₁.strictMono hab) (h₂.strictMono hab),
    Filter.tendsto_atTop.mpr fun b ↦ (h₁.tendsto_atTop.eventually_ge_atTop b).mono fun _ h ↦
      h.trans (le_max_left _ _),
    Filter.tendsto_atBot.mpr fun b ↦
      ((h₁.tendsto_atBot.eventually_le_atBot b).and
        (h₂.tendsto_atBot.eventually_le_atBot b)).mono fun _ h ↦ max_le h.1 h.2⟩

/-- Symmetric boundary-crossing extension `r ↦ α r + max 0 (-β (b - r))` for `0 < b`. -/
theorem add_max_neg_sub (h₁ : IsExtendedClassKInf α) (h₂ : IsExtendedClassKInf β) {b : ℝ}
    (hb : 0 < b) :
    IsExtendedClassKInf (fun r ↦ α r + Max.max 0 (-β (b - r))) := by
  let g : ℝ → ℝ := fun r ↦ Max.max 0 (-β (b - r))
  have hg_cont : Continuous g :=
    continuous_const.max (h₂.continuous.comp (continuous_const.sub continuous_id)).neg
  have hg_mono : Monotone g := fun r₁ r₂ hr ↦
    max_le_max le_rfl (neg_le_neg (h₂.monotone (sub_le_sub_left hr b)))
  refine ⟨h₁.continuous.add hg_cont, by simp [h₁.map_zero, (h₂.pos_of_pos hb).le],
    h₁.strictMono.add_monotone hg_mono, ?_, ?_⟩
  · refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop M] with r hr
    exact hr.trans (le_add_of_nonneg_right (le_max_left _ _))
  · have hev : ∀ᶠ r in atBot, α r = α r + g r := by
      filter_upwards [eventually_le_atBot b] with r hr
      have hnn : 0 ≤ b - r := sub_nonneg.mpr hr
      have hmax : g r = 0 := max_eq_left (neg_nonpos.mpr (h₂.nonneg_of_nonneg hnn))
      rw [hmax, add_zero]
    exact h₁.tendsto_atBot.congr' hev

end IsExtendedClassKInf

/-- The identity function belongs to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_id : IsExtendedClassKInf (id : ℝ → ℝ) :=
  ⟨continuous_id, rfl, strictMono_id, tendsto_id, tendsto_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_mul_left {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * r) :=
  isExtendedClassKInf_id.const_mul hc

/-- The cubic map `r ↦ r ^ 3` belongs to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_cube : IsExtendedClassKInf (fun r : ℝ ↦ r ^ 3) := by
  refine ⟨continuous_pow 3, by norm_num, Odd.strictMono_pow (by decide : Odd 3),
    tendsto_pow_atTop (by norm_num), ?_⟩
  refine Filter.tendsto_atBot.mpr fun b ↦ ?_
  filter_upwards [eventually_le_atBot (min b (-1))] with r hr
  have hr1 : r ≤ -1 := hr.trans (min_le_right _ _)
  have hrb : r ≤ b := hr.trans (min_le_left _ _)
  have hr_sq : 1 ≤ r ^ 2 := by nlinarith
  nlinarith

end ExtendedClassKDefs

/-! ## 2. Khalil–Glotfelter Comparison and Positivity Preservation -/

section Comparison

/-- **Scalar barrier comparison on `[t₀, T)`**: if `y` is continuous on `[t₀, T)` with `0 ≤ y t₀`,
right-differentiable on `[t₀, T)`, and `y' s ≥ -α (y s)` for an extended class $\mathcal{K}_\infty$
function `α`, then `0 ≤ y t` on `[t₀, T)`. Valid without any Lipschitz hypothesis on `α`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf_Ico
    {y y' α : ℝ → ℝ} {t₀ T : ℝ}
    (hα : IsExtendedClassKInf α)
    (hy : ContinuousOn y (Ico t₀ T)) (hy₀ : 0 ≤ y t₀)
    (hyd : ∀ s ∈ Ico t₀ T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico t₀ T, -α (y s) ≤ y' s) :
    ∀ t ∈ Ico t₀ T, 0 ≤ y t :=
  nonneg_of_hasDerivWithinAt_nonneg_when_neg hy hy₀ hyd fun s hs hneg ↦
    (le_of_lt (neg_pos.mpr (hα.neg_of_neg hneg))).trans (hineq s hs)

/-- **Khalil–Glotfelter comparison lemma (Lemma 4.4 / Lemma 2)**: if `y` is continuous on
`[t₀, ∞)` with `0 ≤ y t₀`, right-differentiable on `[t₀, ∞)`, and `y' s ≥ -α (y s)` for an
extended class $\mathcal{K}_\infty$ function `α`, then `0 ≤ y t` for all `t ≥ t₀`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
    {y y' α : ℝ → ℝ} {t₀ : ℝ}
    (hα : IsExtendedClassKInf α)
    (hy : ContinuousOn y (Ici t₀)) (hy₀ : 0 ≤ y t₀)
    (hyd : ∀ s ∈ Ici t₀, HasDerivWithinAt y (y' s) (Ici s) s)
    (hineq : ∀ s ∈ Ici t₀, -α (y s) ≤ y' s) :
    ∀ t, t₀ ≤ t → 0 ≤ y t := fun t ht ↦
  nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf_Ico hα
    (hy.mono Ico_subset_Ici_self) hy₀ (fun s hs ↦ hyd s hs.1) (fun s hs ↦ hineq s hs.1)
    t ⟨ht, lt_add_one t⟩

/-- **Linear lower comparison on `[t₀, T]`**: if `y` is continuous on `[t₀, T]` with `0 < y t₀`
and `y' s ≥ -L * y s` on `[t₀, T)`, then `y t ≥ y t₀ * exp (-L * (t - t₀)) > 0`. -/
theorem pos_of_hasDerivWithinAt_ge_neg_mul
    {y y' : ℝ → ℝ} {t₀ T L : ℝ}
    (hy : ContinuousOn y (Icc t₀ T)) (hy₀ : 0 < y t₀)
    (hyd : ∀ s ∈ Ico t₀ T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico t₀ T, -L * y s ≤ y' s) :
    ∀ t ∈ Icc t₀ T, y t₀ * Real.exp (-L * (t - t₀)) ≤ y t ∧ 0 < y t := by
  intro t ht
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -y s)
    (V' := fun s ↦ -y' s) (lam := L) hy.neg (fun s hs ↦ (hyd s hs).neg)
    (fun s hs ↦ by linarith [hineq s hs]) ht
  have hexp : y t₀ * Real.exp (-L * (t - t₀)) ≤ y t := by
    rw [← neg_mul] at hle
    linarith
  exact ⟨hexp, lt_of_lt_of_le (mul_pos hy₀ (Real.exp_pos _)) hexp⟩

/-- **Strict positivity under linear upper growth of `α` on `[0, M]`**: if `0 < y t₀`,
`0 ≤ y s ≤ M` and `y' s ≥ -α (y s)` on `[t₀, T)` with `α r ≤ L * r` on `[0, M]`, then `0 < y t`
for all `t ∈ [t₀, T]`. -/
theorem pos_of_hasDerivWithinAt_ge_neg_linearBound
    {y y' α : ℝ → ℝ} {t₀ T M L : ℝ}
    (hy : ContinuousOn y (Icc t₀ T)) (hy₀ : 0 < y t₀)
    (hyd : ∀ s ∈ Ico t₀ T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy_mem : ∀ s ∈ Ico t₀ T, y s ∈ Icc 0 M)
    (hα_lin : ∀ r ∈ Icc 0 M, α r ≤ L * r)
    (hineq : ∀ s ∈ Ico t₀ T, -α (y s) ≤ y' s) :
    ∀ t ∈ Icc t₀ T, 0 < y t := fun t ht ↦
  (pos_of_hasDerivWithinAt_ge_neg_mul (L := L) hy hy₀ hyd
    (fun s hs ↦ by linarith [hα_lin (y s) (hy_mem s hs), hineq s hs]) t ht).2

end Comparison

/-! ## 3. Active and Sharpness Witnesses -/

section Witnesses

/-- Negative witness: `r ↦ r / (1 + |r|)` fails `ODE.IsExtendedClassKInf` because it is bounded. -/
theorem not_isExtendedClassKInf_div_one_add :
    ¬ IsExtendedClassKInf (fun r : ℝ ↦ r / (1 + |r|)) := fun h ↦ by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h.tendsto_atTop.eventually_ge_atTop (2 : ℝ))
  let x : ℝ := max R 0
  have hx0 : 0 ≤ x := le_max_right R 0
  have hlt : x / (1 + |x|) < 1 := by
    rw [abs_of_nonneg hx0, div_lt_one (by linarith)]
    linarith
  linarith [hR x (le_max_left R 0)]

/-- Negative witness: `r ↦ r ^ 2` fails `ODE.IsExtendedClassKInf` since it is not strictly
monotone on `ℝ`. -/
theorem not_isExtendedClassKInf_sq : ¬ IsExtendedClassKInf (fun r : ℝ ↦ r ^ 2) := fun h ↦ by
  have hlt : ((-1 : ℝ) ^ 2) < (0 : ℝ) ^ 2 := h.strictMono (by norm_num)
  norm_num at hlt

end Witnesses

end ODE
