module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pythagorean and Quadratic Cauchy Functional Equations

Theory of Cauchy's additive functional equation on `[0, ∞)` and the associated Pythagorean /
quadratic Cauchy functional equations on `ℝ` and `NNReal`:
1. Non-negative additive maps on `[0, ∞)` and `NNReal` are linear
   (`Real.eq_mul_one_of_nonneg_add_on_nonneg`, `Real.exists_nonneg_mul_eq_of_add_on_nonneg`,
   `NNReal.exists_mul_eq_of_add`).
2. Non-negative solutions of `g √(r₁ ^ 2 + r₂ ^ 2) = g r₁ + g r₂` on `[0, ∞)` are quadratic
   (`Real.eq_mul_sq_of_pythagorean_add`, `Real.exists_nonneg_mul_sq_of_pythagorean_add`).
3. Continuity on `[0, ∞)` together with dense Pythagorean splits `g s = g t + g √(s ^ 2 - t ^ 2)`
   on `A ⊆ [0, s]` forces `g r = c * r ^ 2` (`Real.eq_mul_sq_of_dense_pythagorean_add`,
   `Real.exists_nonneg_mul_sq_of_dense_pythagorean_add`,
   `NNReal.exists_mul_sq_of_dense_pythagorean_add`).
4. `Real.equalSplitOscillation ε` is continuous and satisfies `g s = 2 * g (s / √2)` on `[0, ∞)`
   without being quadratic for `ε > 0`.

## Main declarations

- `Real.eq_mul_one_of_nonneg_add_on_nonneg`, `Real.exists_nonneg_mul_eq_of_add_on_nonneg`,
  `NNReal.exists_mul_eq_of_add`: linearity of non-negative additive maps on `[0, ∞)` and `NNReal`.
- `Real.eq_mul_sq_of_pythagorean_add`, `Real.exists_nonneg_mul_sq_of_pythagorean_add`:
  quadratic rigidity for non-negative solutions of the Pythagorean functional equation.
- `Real.eq_mul_sq_of_dense_pythagorean_add`, `Real.exists_nonneg_mul_sq_of_dense_pythagorean_add`,
  `NNReal.exists_mul_sq_of_dense_pythagorean_add`: dense-split Pythagorean rigidity under
  continuity.
- `Real.equalSplitOscillation`, `Real.equalSplitOscillation_def`,
  `Real.equalSplitOscillation_nonpos`, `Real.equalSplitOscillation_pos_arg`,
  `Real.equalSplitOscillation_zero`, `Real.equalSplitOscillation_one`,
  `Real.equalSplitOscillation_nonneg`, `Real.equalSplitOscillation_pos`,
  `Real.continuous_equalSplitOscillation`, `Real.equalSplitOscillation_self_eq_two_mul`,
  `Real.not_exists_mul_sq_equalSplitOscillation`: continuous log-periodic equal-split witness.

## References

* Marko Lela, *The Born Rule as the Unique Refinement-Stable Induced Weight on Robust Record
  Sectors*, arXiv:2603.24619 (2026) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology

namespace Real

/-! ### Cauchy's Additive Functional Equation on `[0, ∞)` -/

private noncomputable def oddConeExtension (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then f t else -f (-t)

private lemma oddConeExtension_nonneg {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    oddConeExtension f t = f t := by
  simp [oddConeExtension, ht]

private lemma oddConeExtension_neg {f : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    oddConeExtension f t = -f (-t) := by
  simp [oddConeExtension, not_le.mpr ht]

private lemma apply_zero_eq_zero_of_add_on_nonneg {f : ℝ → ℝ}
    (hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v) : f 0 = 0 := by
  have h := hf_add 0 0 le_rfl le_rfl
  rw [add_zero] at h
  exact left_eq_add.mp h

private lemma oddConeExtension_sub {f : ℝ → ℝ}
    (hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    oddConeExtension f (a - b) = f a - f b := by
  rcases lt_or_ge a b with hlt | hba
  · have hba0 : 0 ≤ b - a := sub_nonneg.mpr hlt.le
    rw [oddConeExtension_neg (sub_neg.mpr hlt), neg_sub]
    have h := hf_add (b - a) a hba0 ha
    rw [sub_add_cancel] at h; linarith
  · have hab0 : 0 ≤ a - b := sub_nonneg.mpr hba
    rw [oddConeExtension_nonneg hab0]
    have h := hf_add (a - b) b hab0 hb
    rw [sub_add_cancel] at h; linarith

private noncomputable def oddConeExtensionHom (f : ℝ → ℝ)
    (hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v) : ℝ →+ ℝ where
  toFun := oddConeExtension f
  map_zero' := by
    rw [oddConeExtension_nonneg le_rfl, apply_zero_eq_zero_of_add_on_nonneg hf_add]
  map_add' x y := by
    have hf0 := apply_zero_eq_zero_of_add_on_nonneg hf_add
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [oddConeExtension_nonneg (add_nonneg hx hy), oddConeExtension_nonneg hx,
        oddConeExtension_nonneg hy, hf_add x y hx hy]
    · rw [oddConeExtension_nonneg hx]
      rcases eq_or_lt_of_le hy with rfl | hy_lt
      · rw [add_zero, oddConeExtension_nonneg hx, oddConeExtension_nonneg le_rfl, hf0, add_zero]
      · rw [oddConeExtension_neg hy_lt, ← sub_neg_eq_add,
          oddConeExtension_sub hf_add hx (neg_nonneg.mpr hy), sub_eq_add_neg]
    · rw [oddConeExtension_nonneg hy]
      rcases eq_or_lt_of_le hx with rfl | hx_lt
      · rw [zero_add, oddConeExtension_nonneg hy, oddConeExtension_nonneg le_rfl, hf0, zero_add]
      · rw [oddConeExtension_neg hx_lt, add_comm, ← sub_neg_eq_add,
          oddConeExtension_sub hf_add hy (neg_nonneg.mpr hx)]
        ring
    · rcases eq_or_lt_of_le hx with rfl | hx_lt
      · rw [zero_add, oddConeExtension_nonneg le_rfl, hf0, zero_add]
      · rw [oddConeExtension_neg (add_lt_of_lt_of_nonpos hx_lt hy), oddConeExtension_neg hx_lt]
        rcases eq_or_lt_of_le hy with rfl | hy_lt
        · rw [add_zero, oddConeExtension_nonneg le_rfl, hf0, add_zero]
        · rw [oddConeExtension_neg hy_lt, neg_add,
            hf_add (-x) (-y) (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]
          ring

/-- Every non-negative function `f : ℝ → ℝ` that is additive on `[0, ∞)` satisfies
`f x = f 1 * x` for all `x ≥ 0`. -/
public theorem eq_mul_one_of_nonneg_add_on_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ f u)
    (hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v)
    {x : ℝ} (hx : 0 ≤ x) : f x = f 1 * x := by
  let F := oddConeExtensionHom f hf_add
  have hF_mono : Monotone F := by
    intro a b hab
    have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
    have hnonneg : 0 ≤ F (b - a) := by
      change 0 ≤ oddConeExtension f (b - a)
      rw [oddConeExtension_nonneg hsub]
      exact hf_nonneg (b - a) hsub
    rw [map_sub] at hnonneg
    linarith
  have hlin := Real.eq_mul_one_of_monotone hF_mono x
  have hFx : F x = f x := oddConeExtension_nonneg hx
  have hF1 : F 1 = f 1 := oddConeExtension_nonneg zero_le_one
  rwa [hFx, hF1] at hlin

/-- Every non-negative function `f : ℝ → ℝ` that is additive on `[0, ∞)` has the form
`f x = c * x` on `[0, ∞)` for some `c ≥ 0`. -/
public theorem exists_nonneg_mul_eq_of_add_on_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ f u)
    (hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 0 ≤ x → f x = c * x :=
  ⟨f 1, hf_nonneg 1 zero_le_one,
    fun _ hx ↦ eq_mul_one_of_nonneg_add_on_nonneg hf_nonneg hf_add hx⟩

/-! ### Pythagorean Cauchy Functional Equation on `[0, ∞)` -/

/-- Every non-negative function `g : ℝ → ℝ` satisfying `g √(r₁ ^ 2 + r₂ ^ 2) = g r₁ + g r₂`
for all `r₁, r₂ ≥ 0` satisfies `g r = g 1 * r ^ 2` for all `r ≥ 0`. -/
public theorem eq_mul_sq_of_pythagorean_add {g : ℝ → ℝ}
    (hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hg_pyth : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → g √(r₁ ^ 2 + r₂ ^ 2) = g r₁ + g r₂)
    {r : ℝ} (hr : 0 ≤ r) : g r = g 1 * r ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ g √x
  have hf_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ f u :=
    fun u _ ↦ hg_nonneg √u (Real.sqrt_nonneg u)
  have hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v := by
    intro u v hu hv
    dsimp [f]
    have h := hg_pyth √u √v (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
    rwa [Real.sq_sqrt hu, Real.sq_sqrt hv] at h
  have hlin := eq_mul_one_of_nonneg_add_on_nonneg hf_nonneg hf_add (sq_nonneg r)
  dsimp [f] at hlin
  rwa [Real.sqrt_sq hr, Real.sqrt_one] at hlin

/-- Every non-negative function `g : ℝ → ℝ` satisfying `g √(r₁ ^ 2 + r₂ ^ 2) = g r₁ + g r₂`
for all `r₁, r₂ ≥ 0` has the form `g r = c * r ^ 2` on `[0, ∞)` for some `c ≥ 0`. -/
public theorem exists_nonneg_mul_sq_of_pythagorean_add {g : ℝ → ℝ}
    (hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hg_pyth : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → g √(r₁ ^ 2 + r₂ ^ 2) = g r₁ + g r₂) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 0 ≤ r → g r = c * r ^ 2 :=
  ⟨g 1, hg_nonneg 1 zero_le_one,
    fun _ hr ↦ eq_mul_sq_of_pythagorean_add hg_nonneg hg_pyth hr⟩

/-! ### Dense Pythagorean Cauchy Functional Equation under Continuity -/

/-- If `g : ℝ → ℝ` is non-negative and continuous on `[0, ∞)` and for every `s ≥ 0` the
Pythagorean split identity `g s = g t + g √(s ^ 2 - t ^ 2)` holds on a dense subset `A ⊆ [0, s]`,
then `g r = g 1 * r ^ 2` for all `r ≥ 0`. -/
public theorem eq_mul_sq_of_dense_pythagorean_add {g : ℝ → ℝ}
    (hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set ℝ, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g √(s ^ 2 - t ^ 2))
    {r : ℝ} (hr : 0 ≤ r) : g r = g 1 * r ^ 2 := by
  refine eq_mul_sq_of_pythagorean_add hg_nonneg (fun r₁ r₂ hr₁ hr₂ ↦ ?_) hr
  set s : ℝ := √(r₁ ^ 2 + r₂ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr₁_le_s : r₁ ≤ s := by
    calc r₁ = √(r₁ ^ 2) := (Real.sqrt_sq hr₁).symm
      _ ≤ √(r₁ ^ 2 + r₂ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg r₂))
  obtain ⟨A, hA_sub, hA_dense, hA_eq⟩ := hg_dense s hs
  let φ : ℝ → ℝ := fun t ↦ g t + g √(s ^ 2 - t ^ 2)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    hg_cont.add (hg_cont.comp (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
      (fun t _ ↦ Real.sqrt_nonneg _))
  have hr₁_Ici : r₁ ∈ Set.Ici (0 : ℝ) := hr₁
  have hA_Ici : A ⊆ Set.Ici 0 := hA_sub.trans Set.Icc_subset_Ici_self
  have h_tend_phi : Tendsto φ (𝓝[A] r₁) (𝓝 (φ r₁)) :=
    (hφ_cont r₁ hr₁_Ici).tendsto.mono_left (nhdsWithin_mono r₁ hA_Ici)
  have h_tend_const : Tendsto φ (𝓝[A] r₁) (𝓝 (g s)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall hA_eq)
  have hne : (𝓝[A] r₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hA_dense ⟨hr₁, hr₁_le_s⟩)
  have hφ_eq : φ r₁ = g s := tendsto_nhds_unique h_tend_phi h_tend_const
  have hsqrt_sub : √(s ^ 2 - r₁ ^ 2) = r₂ := by
    have hs_sq : s ^ 2 = r₁ ^ 2 + r₂ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg r₁) (sq_nonneg r₂))
    rw [hs_sq, add_sub_cancel_left, Real.sqrt_sq hr₂]
  dsimp [φ] at hφ_eq
  rw [hsqrt_sub] at hφ_eq
  exact hφ_eq.symm

/-- If `g : ℝ → ℝ` is non-negative and continuous on `[0, ∞)` and for every `s ≥ 0` the
Pythagorean split identity `g s = g t + g √(s ^ 2 - t ^ 2)` holds on a dense subset `A ⊆ [0, s]`,
then there exists `c ≥ 0` such that `g r = c * r ^ 2` for all `r ≥ 0`. -/
public theorem exists_nonneg_mul_sq_of_dense_pythagorean_add {g : ℝ → ℝ}
    (hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set ℝ, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g √(s ^ 2 - t ^ 2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 0 ≤ r → g r = c * r ^ 2 :=
  ⟨g 1, hg_nonneg 1 zero_le_one,
    fun _ hr ↦ eq_mul_sq_of_dense_pythagorean_add hg_nonneg hg_cont hg_dense hr⟩

/-! ### Equal-Split Log-Periodic Oscillation Counterexample -/

/-- Continuous log-periodic oscillation testing whether equal-split Pythagorean scaling
`g s = 2 * g (s / √2)` forces `g` to be quadratic. -/
@[expose]
public noncomputable def equalSplitOscillation (ε s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s ^ 2 * (1 + ε * Real.sin (4 * Real.pi * Real.logb 2 s))

/-- Definitional equation for `Real.equalSplitOscillation`. -/
public theorem equalSplitOscillation_def (ε s : ℝ) :
    equalSplitOscillation ε s =
      if s ≤ 0 then 0 else s ^ 2 * (1 + ε * Real.sin (4 * Real.pi * Real.logb 2 s)) :=
  rfl

/-- `Real.equalSplitOscillation` vanishes on `(-∞, 0]`. -/
public theorem equalSplitOscillation_nonpos (ε : ℝ) {s : ℝ} (hs : s ≤ 0) :
    equalSplitOscillation ε s = 0 := by
  rw [equalSplitOscillation_def]; split_ifs; rfl

/-- Explicit formula for `Real.equalSplitOscillation` on `(0, ∞)`. -/
public theorem equalSplitOscillation_pos_arg (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    equalSplitOscillation ε s =
      s ^ 2 * (1 + ε * Real.sin (4 * Real.pi * Real.logb 2 s)) := by
  rw [equalSplitOscillation_def]
  split_ifs with h
  · linarith
  · rfl

/-- Value of `Real.equalSplitOscillation` at `0`. -/
@[simp]
public theorem equalSplitOscillation_zero (ε : ℝ) : equalSplitOscillation ε 0 = 0 :=
  equalSplitOscillation_nonpos ε le_rfl

/-- Value of `Real.equalSplitOscillation` at `1`. -/
@[simp]
public theorem equalSplitOscillation_one (ε : ℝ) : equalSplitOscillation ε 1 = 1 := by
  rw [equalSplitOscillation_pos_arg ε zero_lt_one]; simp

/-- When `0 ≤ ε ≤ 1`, `Real.equalSplitOscillation ε` is everywhere non-negative. -/
public theorem equalSplitOscillation_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : ℝ) :
    0 ≤ equalSplitOscillation ε s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [equalSplitOscillation_nonpos ε hs]
  · rw [equalSplitOscillation_pos_arg ε hs]
    have hsin : -1 ≤ Real.sin (4 * Real.pi * Real.logb 2 s) := Real.neg_one_le_sin _
    exact mul_nonneg (sq_nonneg s) (by nlinarith)

/-- When `0 ≤ ε < 1`, `Real.equalSplitOscillation ε` is strictly positive on `(0, ∞)`. -/
public theorem equalSplitOscillation_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {s : ℝ} (hs : 0 < s) :
    0 < equalSplitOscillation ε s := by
  rw [equalSplitOscillation_pos_arg ε hs]
  have hsin : -1 ≤ Real.sin (4 * Real.pi * Real.logb 2 s) := Real.neg_one_le_sin _
  exact mul_pos (sq_pos_of_pos hs) (by nlinarith)

/-- `Real.equalSplitOscillation ε` is continuous on all of `ℝ` for every `ε : ℝ`. -/
public theorem continuous_equalSplitOscillation (ε : ℝ) :
    Continuous (equalSplitOscillation ε) := by
  let g : ℝ → ℝ := fun s ↦
    if s = 0 then 0 else s ^ 2 * (1 + ε * Real.sin (4 * Real.pi * Real.logb 2 s))
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rcases eq_or_ne s₀ 0 with rfl | hs₀
    · rw [ContinuousAt, hg0]
      have hbound : ∀ s : ℝ, ‖g s‖ ≤ (1 + |ε|) * s ^ 2 := by
        intro s
        rw [Real.norm_eq_abs]
        dsimp [g]
        split_ifs with hs
        · subst hs; simp
        · rw [abs_mul, abs_sq, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
          have hsin : |Real.sin (4 * Real.pi * Real.logb 2 s)| ≤ 1 := Real.abs_sin_le_one _
          calc |1 + ε * Real.sin (4 * Real.pi * Real.logb 2 s)|
              ≤ 1 + |ε| * |Real.sin (4 * Real.pi * Real.logb 2 s)| := by
                simpa [abs_mul] using abs_add_le 1 (ε * Real.sin (4 * Real.pi * Real.logb 2 s))
            _ ≤ 1 + |ε| := by nlinarith [abs_nonneg ε]
      have htend : Tendsto (fun s : ℝ ↦ (1 + |ε|) * s ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 1 + |ε|)).mul (continuousAt_pow (0 : ℝ) 2).tendsto
      exact squeeze_zero_norm hbound htend
    · have hlog : ContinuousAt (fun s : ℝ ↦ Real.logb 2 s) s₀ := by
        simpa only [← Real.log_div_log] using (Real.continuousAt_log hs₀).div_const (Real.log 2)
      have hcont_expr : ContinuousAt
          (fun s : ℝ ↦ s ^ 2 * (1 + ε * Real.sin (4 * Real.pi * Real.logb 2 s))) s₀ :=
        (continuousAt_pow s₀ 2).mul (continuousAt_const.add
          (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
            ((continuousAt_const (y := 4 * Real.pi)).mul hlog))))
      refine hcont_expr.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hs₀] with s hs
      dsimp [g]
      split_ifs with h
      · exact False.elim (hs h)
      · rfl
  apply continuousOn_univ.mp
  rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact continuousOn_const.congr (fun s hs ↦ equalSplitOscillation_nonpos ε hs)
  · refine hg_cont.continuousOn.congr (fun s hs ↦ ?_)
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [equalSplitOscillation_zero, hg0]
    · rw [equalSplitOscillation_pos_arg ε hs_pos]
      dsimp [g]
      split_ifs with h
      · linarith
      · rfl

/-- `Real.equalSplitOscillation ε` satisfies the equal-split Pythagorean functional equation
`g s = 2 * g (s / √2)` for every `s ≥ 0`. -/
public theorem equalSplitOscillation_self_eq_two_mul (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    equalSplitOscillation ε s = 2 * equalSplitOscillation ε (s / √2) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
    have hs_div : 0 < s / √2 := div_pos hs_pos hsqrt2
    rw [equalSplitOscillation_pos_arg ε hs_pos, equalSplitOscillation_pos_arg ε hs_div]
    have hlogb : Real.logb 2 (s / √2) = Real.logb 2 s - 1 / 2 := by
      rw [Real.logb_div hs_pos.ne' hsqrt2.ne', Real.sqrt_eq_rpow,
        Real.logb_rpow two_pos (by norm_num)]
    have hsin : Real.sin (4 * Real.pi * Real.logb 2 (s / √2)) =
        Real.sin (4 * Real.pi * Real.logb 2 s) := by
      rw [hlogb, show 4 * Real.pi * (Real.logb 2 s - 1 / 2) =
        4 * Real.pi * Real.logb 2 s - 2 * Real.pi by ring]
      exact Real.sin_sub_two_pi _
    rw [hsin, ← mul_assoc, div_pow, Real.sq_sqrt two_pos.le]
    ring

/-- For any `ε > 0`, `Real.equalSplitOscillation ε` is not a quadratic monomial `c * s ^ 2` on
`[0, ∞)`. -/
public theorem not_exists_mul_sq_equalSplitOscillation {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s → equalSplitOscillation ε s = c * s ^ 2 := by
  rintro ⟨c, hc⟩
  have hc1 : c = 1 := by simpa using (hc 1 zero_le_one).symm
  subst hc1
  let s : ℝ := (2 : ℝ) ^ (1 / 8 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos two_pos (1 / 8 : ℝ)
  have hcs := hc s hs.le
  rw [equalSplitOscillation_pos_arg ε hs] at hcs
  have hlogb : Real.logb 2 s = 1 / 8 := Real.logb_rpow two_pos (by norm_num)
  have hsin : Real.sin (4 * Real.pi * Real.logb 2 s) = 1 := by
    rw [hlogb, show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring]
    exact Real.sin_pi_div_two
  rw [hsin] at hcs
  have hpos : 0 < ε * s ^ 2 := mul_pos hε (sq_pos_of_pos hs)
  nlinarith

end Real

namespace NNReal

/-! ### `NNReal` Cauchy and Dense Pythagorean Rigidity -/

/-- Every additive map `f : NNReal → NNReal` has the form `f x = c * x` for some `c : NNReal`. -/
public theorem exists_mul_eq_of_add {f : NNReal → NNReal}
    (hf_add : ∀ u v : NNReal, f (u + v) = f u + f v) :
    ∃ c : NNReal, ∀ x : NNReal, f x = c * x := by
  let F : ℝ → ℝ := fun u ↦ (f u.toNNReal : ℝ)
  have hF_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ F u := fun u _ ↦ NNReal.coe_nonneg _
  have hF_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → F (u + v) = F u + F v := by
    intro u v hu hv
    change (f (u + v).toNNReal : ℝ) = (f u.toNNReal : ℝ) + (f v.toNNReal : ℝ)
    rw [Real.toNNReal_add hu hv, hf_add, NNReal.coe_add]
  obtain ⟨c, hc, hFc⟩ := Real.exists_nonneg_mul_eq_of_add_on_nonneg hF_nonneg hF_add
  refine ⟨(⟨c, hc⟩ : NNReal), fun x ↦ ?_⟩
  apply NNReal.coe_injective
  have hx : (f (x : ℝ).toNNReal : ℝ) = c * (x : ℝ) := hFc (x : ℝ) x.coe_nonneg
  rw [Real.toNNReal_coe] at hx
  exact hx

/-- If `g : NNReal → NNReal` is continuous and for every `s : NNReal` the Pythagorean split
identity `g s = g t + g ⟨√((s : ℝ) ^ 2 - (t : ℝ) ^ 2), _⟩` holds on a dense subset
`A ⊆ Set.Icc 0 s`, then there exists `c : NNReal` such that `g r = c * r ^ 2` for all
`r : NNReal`. -/
public theorem exists_mul_sq_of_dense_pythagorean_add {g : NNReal → NNReal}
    (hg_cont : Continuous g)
    (hg_dense : ∀ s : NNReal, ∃ A : Set NNReal, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g ⟨√((s : ℝ) ^ 2 - (t : ℝ) ^ 2), Real.sqrt_nonneg _⟩) :
    ∃ c : NNReal, ∀ r : NNReal, g r = c * r ^ 2 := by
  let G : ℝ → ℝ := fun r ↦ (g r.toNNReal : ℝ)
  have hG_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ G r := fun r _ ↦ NNReal.coe_nonneg _
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    (NNReal.continuous_coe.comp (hg_cont.comp continuous_real_toNNReal)).continuousOn
  have hG_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set ℝ, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, G s = G t + G √(s ^ 2 - t ^ 2) := by
    intro s hs
    let s₀ : NNReal := ⟨s, hs⟩
    obtain ⟨A₀, hA₀_sub, hA₀_cl, hA₀_eq⟩ := hg_dense s₀
    refine ⟨((↑) : NNReal → ℝ) '' A₀, ?_, ?_, ?_⟩
    · rintro t ⟨t₀, ht₀, rfl⟩
      exact ⟨t₀.coe_nonneg, (hA₀_sub ht₀).2⟩
    · intro t ht
      exact image_closure_subset_closure_image NNReal.continuous_coe
        ⟨(⟨t, ht.1⟩ : NNReal), hA₀_cl ⟨zero_le, ht.2⟩, rfl⟩
    · rintro t ⟨t₀, ht₀, rfl⟩
      have hsqrt_eq : (√(s ^ 2 - (t₀ : ℝ) ^ 2)).toNNReal =
          ⟨√((s₀ : ℝ) ^ 2 - (t₀ : ℝ) ^ 2), Real.sqrt_nonneg _⟩ := by
        ext; exact Real.coe_toNNReal _ (Real.sqrt_nonneg _)
      change (g s.toNNReal : ℝ) =
        (g (t₀ : ℝ).toNNReal : ℝ) + (g (√(s ^ 2 - (t₀ : ℝ) ^ 2)).toNNReal : ℝ)
      rw [Real.toNNReal_of_nonneg hs, Real.toNNReal_coe, hsqrt_eq]
      exact congrArg ((↑) : NNReal → ℝ) (hA₀_eq t₀ ht₀)
  obtain ⟨c, hc, hGc⟩ :=
    Real.exists_nonneg_mul_sq_of_dense_pythagorean_add hG_nonneg hG_cont hG_dense
  refine ⟨(⟨c, hc⟩ : NNReal), fun r ↦ ?_⟩
  apply NNReal.coe_injective
  have hr : (g (r : ℝ).toNNReal : ℝ) = c * (r : ℝ) ^ 2 := hGc (r : ℝ) r.coe_nonneg
  rw [Real.toNNReal_coe] at hr
  exact hr

end NNReal
