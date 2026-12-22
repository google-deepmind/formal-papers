module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two-Increasingness Criteria, Grid Additivity, and Continuity Extensions

This module develops general criteria for bivariate two-increasingness (`rectVolOn ≥ 0`) on
rectangles and on `[0, 1]²`: finite grid additivity (telescoping sums over sub-rectangles),
uniform grid refinement, continuity extension from interior subsquares `[ε, 1 - ε]²` to
`[0, 1]²`, the Durante–Jaworski smooth partial-derivative and mixed-derivative criteria, and a
slope-comparison lemma for crossing boxes along unit-slope edges.

## Main declarations

* `ProbabilityTheory.rectVolOn`, `ProbabilityTheory.rectVolOn_eq_rectVol`,
  `ProbabilityTheory.isCopula_iff_rectVolOn`: planar rectangle difference on arbitrary domains
  and its bridge to `ProbabilityTheory.Copula.rectVol` and `ProbabilityTheory.IsCopula`.
* `ProbabilityTheory.rectVolOn_add_left`, `ProbabilityTheory.rectVolOn_add_right`,
  `ProbabilityTheory.rectVolOn_sum_grid`,
  `ProbabilityTheory.rectVolOn_nonneg_of_uniform_grid`: horizontal/vertical rectangle splitting,
  finite grid telescoping, and uniform-mesh nonnegativity reduction.
* `ProbabilityTheory.rectVolOn_nonneg_of_interior_eps`: continuous extension of two-increasingness
  from `[ε, 1 - ε]²` (`0 < ε < 1/2`) to `[0, 1]²`.
* `ProbabilityTheory.rectVolOn_nonneg_of_deriv_mono`,
  `ProbabilityTheory.rectVolOn_nonneg_of_mixedDeriv_nonneg`,
  `ProbabilityTheory.rectVolOn_nonneg_of_deriv_le_one`: smooth partial-derivative monotonicity,
  nonnegative mixed-derivative, and top-edge slope-`1` criteria for two-increasingness.

## References

* Enrique Miralles-Dolz, Ander Gray, Edoardo Patelli, Scott Ferson, Vladik Kreinovich, et al.,
  *Correlation-Based And-Operations Can Be Copulas: A Proof*, arXiv:2301.05507 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### 1. Rectangle Volume and Grid Additivity -/

/-- The planar rectangle difference `C(a₂, b₂) - C(a₂, b₁) - C(a₁, b₂) + C(a₁, b₁)` of a
real-valued function `C : α → β → ℝ` over `[a₁, a₂] × [b₁, b₂]`. -/
def rectVolOn {α β : Type*} (C : α → β → ℝ) (a₁ a₂ : α) (b₁ b₂ : β) : ℝ :=
  C a₂ b₂ - C a₂ b₁ - C a₁ b₂ + C a₁ b₁

/-- Definitional unfolding of `ProbabilityTheory.rectVolOn`. -/
theorem rectVolOn_def {α β : Type*} (C : α → β → ℝ) (a₁ a₂ : α) (b₁ b₂ : β) :
    rectVolOn C a₁ a₂ b₁ b₂ = C a₂ b₂ - C a₂ b₁ - C a₁ b₂ + C a₁ b₁ := (rfl)

/-- A degenerate rectangle with equal horizontal endpoints has zero `rectVolOn`. -/
@[simp] theorem rectVolOn_self_left {α β : Type*} (C : α → β → ℝ) (a : α) (b₁ b₂ : β) :
    rectVolOn C a a b₁ b₂ = 0 := by
  rw [rectVolOn_def]; ring

/-- A degenerate rectangle with equal vertical endpoints has zero `rectVolOn`. -/
@[simp] theorem rectVolOn_self_right {α β : Type*} (C : α → β → ℝ) (a₁ a₂ : α) (b : β) :
    rectVolOn C a₁ a₂ b b = 0 := by
  rw [rectVolOn_def]; ring

/-- Transposing coordinates preserves `rectVolOn`. -/
theorem rectVolOn_swap {α β : Type*} (C : α → β → ℝ) (a₁ a₂ : α) (b₁ b₂ : β) :
    rectVolOn (fun y x ↦ C x y) b₁ b₂ a₁ a₂ = rectVolOn C a₁ a₂ b₁ b₂ := by
  simp only [rectVolOn_def]; ring

/-- On a bundled `Copula`, `rectVolOn` agrees with `Copula.rectVol`. -/
theorem rectVolOn_eq_rectVol (C : Copula) (u₁ u₂ v₁ v₂ : unitInterval) :
    rectVolOn C u₁ u₂ v₁ v₂ = C.rectVol u₁ u₂ v₁ v₂ :=
  (C.rectVol_def u₁ u₂ v₁ v₂).symm

/-- Characterization of `ProbabilityTheory.IsCopula` in terms of `rectVolOn`. -/
theorem isCopula_iff_rectVolOn {C : unitInterval → unitInterval → ℝ} :
    IsCopula C ↔ (∀ u, C u 0 = 0) ∧ (∀ v, C 0 v = 0) ∧ (∀ u, C u 1 = u) ∧ (∀ v, C 1 v = v) ∧
      (∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ rectVolOn C u₁ u₂ v₁ v₂) :=
  isCopula_iff

/-- Horizontal splitting additivity of `rectVolOn`. -/
theorem rectVolOn_add_left {α β : Type*} (C : α → β → ℝ) (a₁ am a₂ : α) (b₁ b₂ : β) :
    rectVolOn C a₁ am b₁ b₂ + rectVolOn C am a₂ b₁ b₂ = rectVolOn C a₁ a₂ b₁ b₂ := by
  simp only [rectVolOn_def]; ring

/-- Vertical splitting additivity of `rectVolOn`. -/
theorem rectVolOn_add_right {α β : Type*} (C : α → β → ℝ) (a₁ a₂ : α) (b₁ bm b₂ : β) :
    rectVolOn C a₁ a₂ b₁ bm + rectVolOn C a₁ a₂ bm b₂ = rectVolOn C a₁ a₂ b₁ b₂ := by
  simp only [rectVolOn_def]; ring

/-- Telescoping additivity of `rectVolOn` along a finite horizontal partition. -/
theorem rectVolOn_sum_left {α β : Type*} (C : α → β → ℝ) {m : ℕ} (xs : Fin (m + 1) → α)
    (b₁ b₂ : β) :
    ∑ i : Fin m, rectVolOn C (xs i.castSucc) (xs i.succ) b₁ b₂ =
      rectVolOn C (xs 0) (xs (Fin.last m)) b₁ b₂ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ xs i.castSucc)
    change (∑ i : Fin k, rectVolOn C (xs i.castSucc.castSucc) (xs i.succ.castSucc) b₁ b₂) +
        rectVolOn C (xs (Fin.last k).castSucc) (xs (Fin.last k).succ) b₁ b₂ =
      rectVolOn C (xs 0) (xs (Fin.last (k + 1))) b₁ b₂
    rw [hprev, Fin.succ_last]
    exact rectVolOn_add_left C _ _ _ b₁ b₂

/-- Telescoping additivity of `rectVolOn` along a finite vertical partition. -/
theorem rectVolOn_sum_right {α β : Type*} (C : α → β → ℝ) (a₁ a₂ : α) {n : ℕ}
    (ys : Fin (n + 1) → β) :
    ∑ j : Fin n, rectVolOn C a₁ a₂ (ys j.castSucc) (ys j.succ) =
      rectVolOn C a₁ a₂ (ys 0) (ys (Fin.last n)) := by
  simpa only [rectVolOn_swap] using rectVolOn_sum_left (fun y x ↦ C x y) ys a₁ a₂

/-- Grid additivity of `rectVolOn` over a finite Cartesian product of sub-intervals. -/
theorem rectVolOn_sum_grid {α β : Type*} (C : α → β → ℝ) {m n : ℕ} (xs : Fin (m + 1) → α)
    (ys : Fin (n + 1) → β) :
    ∑ i : Fin m, ∑ j : Fin n, rectVolOn C (xs i.castSucc) (xs i.succ) (ys j.castSucc) (ys j.succ) =
      rectVolOn C (xs 0) (xs (Fin.last m)) (ys 0) (ys (Fin.last n)) := by
  simp_rw [rectVolOn_sum_right]
  exact rectVolOn_sum_left C xs (ys 0) (ys (Fin.last n))

/-! ### 2. Uniform-Grid Reduction and Continuous Extension from `[ε, 1 - ε]²` -/

/-- If `rectVolOn C` is nonnegative on every sub-rectangle of `[a₀, b₀] × [c₀, d₀]` of width
and height strictly less than `δ > 0`, then `rectVolOn C` is nonnegative on all sub-rectangles of
`[a₀, b₀] × [c₀, d₀]`. -/
theorem rectVolOn_nonneg_of_uniform_grid {C : ℝ → ℝ → ℝ} {a₀ b₀ c₀ d₀ δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄,
      a₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b₀ → x₂ - x₁ < δ →
      c₀ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ d₀ → y₂ - y₁ < δ →
      0 ≤ rectVolOn C x₁ x₂ y₁ y₂)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₀ : a₀ ≤ a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ ≤ b₀)
    (hc₀ : c₀ ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ d₀) :
    0 ≤ rectVolOn C a₁ a₂ b₁ b₂ := by
  obtain ⟨m, hm_pos, hm⟩ : ∃ m : ℕ, 0 < m ∧ (a₂ - a₁) / m < δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((a₂ - a₁) / δ)
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have hm1 : (a₂ - a₁) / δ < (m : ℝ) + 1 := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
    rw [div_lt_iff₀ hδ] at hm1
    rw [div_lt_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨n, hn_pos, hn⟩ : ∃ n : ℕ, 0 < n ∧ (b₂ - b₁) / n < δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b₂ - b₁) / δ)
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    have hn1 : (b₂ - b₁) / δ < (n : ℝ) + 1 := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    rw [div_lt_iff₀ hδ] at hn1
    rw [div_lt_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    linarith
  let xs : Fin (m + 1) → ℝ := fun i ↦ a₁ + (i : ℝ) / m * (a₂ - a₁)
  let ys : Fin (n + 1) → ℝ := fun j ↦ b₁ + (j : ℝ) / n * (b₂ - b₁)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hxs0 : xs 0 = a₁ := by simp [xs]
  have hxsl : xs (Fin.last m) = a₂ := by simp [xs, div_self hm0]
  have hys0 : ys 0 = b₁ := by simp [ys]
  have hysl : ys (Fin.last n) = b₂ := by simp [ys, div_self hn0]
  rw [← hxs0, ← hxsl, ← hys0, ← hysl, ← rectVolOn_sum_grid]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hi_le : xs i.castSucc ≤ xs i.succ := by
    dsimp [xs]
    have hle : (i : ℝ) / m ≤ ((i : ℝ) + 1) / m := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr ha)
    simpa [Fin.val_castSucc, Fin.val_succ] using add_le_add_right this a₁
  have hj_le : ys j.castSucc ≤ ys j.succ := by
    dsimp [ys]
    have hle : (j : ℝ) / n ≤ ((j : ℝ) + 1) / n := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hb)
    simpa [Fin.val_castSucc, Fin.val_succ] using add_le_add_right this b₁
  have hi_diff : xs i.succ - xs i.castSucc < δ := by
    have heq : xs i.succ - xs i.castSucc = (a₂ - a₁) / m := by
      dsimp [xs]; simp only [Nat.cast_add, Nat.cast_one]; ring
    rwa [heq]
  have hj_diff : ys j.succ - ys j.castSucc < δ := by
    have heq : ys j.succ - ys j.castSucc = (b₂ - b₁) / n := by
      dsimp [ys]; simp only [Nat.cast_add, Nat.cast_one]; ring
    rwa [heq]
  have hxs_mem : ∀ k : Fin (m + 1), a₀ ≤ xs k ∧ xs k ≤ b₀ := fun k ↦ by
    dsimp [xs]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hk1 : (k : ℝ) / m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast k.is_le)
    have h1 : 0 ≤ (k : ℝ) / m * (a₂ - a₁) := mul_nonneg hk0 (sub_nonneg.mpr ha)
    have h2 : (k : ℝ) / m * (a₂ - a₁) ≤ a₂ - a₁ :=
      mul_le_of_le_one_left (sub_nonneg.mpr ha) hk1
    exact ⟨by linarith, by linarith⟩
  have hys_mem : ∀ k : Fin (n + 1), c₀ ≤ ys k ∧ ys k ≤ d₀ := fun k ↦ by
    dsimp [ys]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hk1 : (k : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast k.is_le)
    have h1 : 0 ≤ (k : ℝ) / n * (b₂ - b₁) := mul_nonneg hk0 (sub_nonneg.mpr hb)
    have h2 : (k : ℝ) / n * (b₂ - b₁) ≤ b₂ - b₁ :=
      mul_le_of_le_one_left (sub_nonneg.mpr hb) hk1
    exact ⟨by linarith, by linarith⟩
  exact hsmall (hxs_mem i.castSucc).1 hi_le (hxs_mem i.succ).2 hi_diff
    (hys_mem j.castSucc).1 hj_le (hys_mem j.succ).2 hj_diff

/-- If `C` is jointly continuous on `[0, 1]²` and `rectVolOn C ≥ 0` on every interior subsquare
`[ε, 1 - ε]²` for `0 < ε < 1 / 2`, then `rectVolOn C ≥ 0` on all of `[0, 1]²`. -/
theorem rectVolOn_nonneg_of_interior_eps {C : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry C) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hint : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄,
      ε ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 1 - ε → ε ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 1 - ε →
      0 ≤ rectVolOn C a₁ a₂ b₁ b₂)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) (hb : b₁ ≤ b₂) (hb₂ : b₂ ∈ Icc (0 : ℝ) 1) :
    0 ≤ rectVolOn C a₁ a₂ b₁ b₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · simp
  let a₁' : ℝ → ℝ := fun ε ↦ max a₁ ε
  let a₂' : ℝ → ℝ := fun ε ↦ min a₂ (1 - ε)
  let b₁' : ℝ → ℝ := fun ε ↦ max b₁ ε
  let b₂' : ℝ → ℝ := fun ε ↦ min b₂ (1 - ε)
  have hbound : 0 < min (1 / 2) (min ((a₂ - a₁) / 2) ((b₂ - b₁) / 2)) := by
    refine lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ rectVolOn C (a₁' ε) (a₂' ε) (b₁' ε) (b₂' ε) := by
    filter_upwards [Ioo_mem_nhdsGT hbound] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεhalf : ε < 1 / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεa : ε < (a₂ - a₁) / 2 :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hεb : ε < (b₂ - b₁) / 2 :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    refine hint ε hε0 hεhalf (le_max_right _ _) ?_ (min_le_right _ _)
      (le_max_right _ _) ?_ (min_le_right _ _)
    · simp only [a₁', a₂', max_le_iff, le_min_iff]
      exact ⟨⟨ha_lt.le, by linarith [ha₁.1, ha₂.2]⟩,
        ⟨by linarith [ha₁.1, ha₂.2], by linarith⟩⟩
    · simp only [b₁', b₂', max_le_iff, le_min_iff]
      exact ⟨⟨hb_lt.le, by linarith [hb₁.1, hb₂.2]⟩,
        ⟨by linarith [hb₁.1, hb₂.2], by linarith⟩⟩
  have ht_pt : ∀ (p q : ℝ → ℝ) {x y : ℝ},
      Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 y) →
      x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (p ε, q ε) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      Tendsto (fun ε ↦ C (p ε) (q ε)) (𝓝[>] (0 : ℝ)) (𝓝 (C x y)) := by
    intro p q x y hp hq hx hy hpq
    have hcomp : Tendsto (Function.uncurry C ∘ fun ε ↦ (p ε, q ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (Function.uncurry C (x, y))) :=
      (hcont.continuousWithinAt (Set.mk_mem_prod hx hy)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hp.prodMk_nhds hq) hpq)
    simpa [Function.comp_def, Function.uncurry] using hcomp
  have ha₁_t : Tendsto a₁' (𝓝[>] (0 : ℝ)) (𝓝 a₁) := by
    have : Tendsto (fun ε : ℝ ↦ max a₁ ε) (𝓝 0) (𝓝 (max a₁ 0)) :=
      tendsto_const_nhds.max tendsto_id
    rw [max_eq_left ha₁.1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ha₂_t : Tendsto a₂' (𝓝[>] (0 : ℝ)) (𝓝 a₂) := by
    have : Tendsto (fun ε : ℝ ↦ min a₂ (1 - ε)) (𝓝 0) (𝓝 (min a₂ (1 - 0))) :=
      tendsto_const_nhds.min (tendsto_const_nhds.sub tendsto_id)
    simpa [min_eq_left ha₂.2] using this.mono_left nhdsWithin_le_nhds
  have hb₁_t : Tendsto b₁' (𝓝[>] (0 : ℝ)) (𝓝 b₁) := by
    have : Tendsto (fun ε : ℝ ↦ max b₁ ε) (𝓝 0) (𝓝 (max b₁ 0)) :=
      tendsto_const_nhds.max tendsto_id
    rw [max_eq_left hb₁.1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hb₂_t : Tendsto b₂' (𝓝[>] (0 : ℝ)) (𝓝 b₂) := by
    have : Tendsto (fun ε : ℝ ↦ min b₂ (1 - ε)) (𝓝 0) (𝓝 (min b₂ (1 - 0))) :=
      tendsto_const_nhds.min (tendsto_const_nhds.sub tendsto_id)
    simpa [min_eq_left hb₂.2] using this.mono_left nhdsWithin_le_nhds
  have hmem_a₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a₁' ε ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨le_max_of_le_left ha₁.1, max_le ha₁.2 hε.2.le⟩
  have hmem_a₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a₂' ε ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨le_min ha₂.1 (by linarith [hε.2]), min_le_of_left_le ha₂.2⟩
  have hmem_b₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b₁' ε ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨le_max_of_le_left hb₁.1, max_le hb₁.2 hε.2.le⟩
  have hmem_b₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b₂' ε ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨le_min hb₂.1 (by linarith [hε.2]), min_le_of_left_le hb₂.2⟩
  have hpair {p q : ℝ → ℝ} (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε ∈ Icc (0 : ℝ) 1)
      (hq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q ε ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (p ε, q ε) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    filter_upwards [hp, hq] with ε hpε hqε
    exact ⟨hpε, hqε⟩
  have hvol_t : Tendsto (fun ε ↦ rectVolOn C (a₁' ε) (a₂' ε) (b₁' ε) (b₂' ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (rectVolOn C a₁ a₂ b₁ b₂)) := by
    simp only [rectVolOn_def]
    exact (((ht_pt a₂' b₂' ha₂_t hb₂_t ha₂ hb₂ (hpair hmem_a₂ hmem_b₂)).sub
      (ht_pt a₂' b₁' ha₂_t hb₁_t ha₂ hb₁ (hpair hmem_a₂ hmem_b₁))).sub
      (ht_pt a₁' b₂' ha₁_t hb₂_t ha₁ hb₂ (hpair hmem_a₁ hmem_b₂))).add
      (ht_pt a₁' b₁' ha₁_t hb₁_t ha₁ hb₁ (hpair hmem_a₁ hmem_b₁))
  exact ge_of_tendsto hvol_t hev

/-! ### 3. Derivative Criteria for Two-Increasingness -/

/-- Partial-derivative monotonicity criterion for two-increasingness: if `C(·, b₁)` and `C(·, b₂)`
are continuous on `[a₁, a₂]` and satisfy `∂_a C(a, b₁) ≤ ∂_a C(a, b₂)` on `(a₁, a₂)`, then
`0 ≤ rectVolOn C a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_nonneg_of_deriv_mono {C : ℝ → ℝ → ℝ} {d₁ d₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂)
    (hc₁ : ContinuousOn (fun a ↦ C a b₁) (Icc a₁ a₂))
    (hc₂ : ContinuousOn (fun a ↦ C a b₂) (Icc a₁ a₂))
    (hd₁ : ∀ a ∈ Ioo a₁ a₂, HasDerivAt (fun x ↦ C x b₁) (d₁ a) a)
    (hd₂ : ∀ a ∈ Ioo a₁ a₂, HasDerivAt (fun x ↦ C x b₂) (d₂ a) a)
    (hle : ∀ a ∈ Ioo a₁ a₂, d₁ a ≤ d₂ a) :
    0 ≤ rectVolOn C a₁ a₂ b₁ b₂ := by
  let f : ℝ → ℝ := fun a ↦ C a b₂ - C a b₁
  have hf_cont : ContinuousOn f (Icc a₁ a₂) := hc₂.sub hc₁
  have hf_deriv : ∀ a ∈ interior (Icc a₁ a₂),
      HasDerivWithinAt f (d₂ a - d₁ a) (interior (Icc a₁ a₂)) a := by
    intro a ha_int
    rw [interior_Icc] at ha_int
    exact ((hd₂ a ha_int).sub (hd₁ a ha_int)).hasDerivWithinAt
  have hf_nonneg : ∀ a ∈ interior (Icc a₁ a₂), 0 ≤ d₂ a - d₁ a := by
    intro a ha_int
    rw [interior_Icc] at ha_int
    exact sub_nonneg.mpr (hle a ha_int)
  have hmono : MonotoneOn f (Icc a₁ a₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a₁ a₂) hf_cont hf_deriv hf_nonneg
  have hfa := hmono (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  rw [rectVolOn_def]
  dsimp [f] at hfa
  linarith

/-- Smooth mixed-derivative criterion (Durante–Jaworski) for two-increasingness: if `∂_a C`
exists and is continuous in `b` on `[b₁, b₂]`, with nonnegative mixed derivative
`∂_b (∂_a C) ≥ 0` on `(a₁, a₂) × (b₁, b₂)`, then `0 ≤ rectVolOn C a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_nonneg_of_mixedDeriv_nonneg {C dC d₂C : ℝ → ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hc : ∀ b ∈ Icc b₁ b₂, ContinuousOn (fun a ↦ C a b) (Icc a₁ a₂))
    (hd : ∀ b ∈ Icc b₁ b₂, ∀ a ∈ Ioo a₁ a₂, HasDerivAt (fun x ↦ C x b) (dC a b) a)
    (hdc : ∀ a ∈ Ioo a₁ a₂, ContinuousOn (dC a) (Icc b₁ b₂))
    (hd₂ : ∀ a ∈ Ioo a₁ a₂, ∀ b ∈ Ioo b₁ b₂, HasDerivAt (dC a) (d₂C a b) b)
    (hnonneg : ∀ a ∈ Ioo a₁ a₂, ∀ b ∈ Ioo b₁ b₂, 0 ≤ d₂C a b) :
    0 ≤ rectVolOn C a₁ a₂ b₁ b₂ := by
  refine rectVolOn_nonneg_of_deriv_mono ha (hc b₁ (left_mem_Icc.mpr hb))
    (hc b₂ (right_mem_Icc.mpr hb)) (hd b₁ (left_mem_Icc.mpr hb)) (hd b₂ (right_mem_Icc.mpr hb))
    fun a ha_oo ↦ ?_
  have hmono : MonotoneOn (dC a) (Icc b₁ b₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b₁ b₂) (hdc a ha_oo)
      (fun b hb_int ↦ by
        rw [interior_Icc] at hb_int
        exact (hd₂ a ha_oo b hb_int).hasDerivWithinAt)
      (fun b hb_int ↦ by
        rw [interior_Icc] at hb_int
        exact hnonneg a ha_oo b hb_int)
  exact hmono (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb

/-- Top-edge slope comparison criterion for two-increasingness: if the upper horizontal increment
satisfies `a₂ - a₁ ≤ C a₂ b₂ - C a₁ b₂`, and `a ↦ C a b₁` is continuous on `[a₁, a₂]` with
derivative `≤ 1` on `(a₁, a₂)`, then `0 ≤ rectVolOn C a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_nonneg_of_deriv_le_one {C : ℝ → ℝ → ℝ} {dC : ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂)
    (htop : a₂ - a₁ ≤ C a₂ b₂ - C a₁ b₂)
    (hc : ContinuousOn (fun a ↦ C a b₁) (Icc a₁ a₂))
    (hd : ∀ a ∈ Ioo a₁ a₂, HasDerivAt (fun x ↦ C x b₁) (dC a) a)
    (hle : ∀ a ∈ Ioo a₁ a₂, dC a ≤ 1) :
    0 ≤ rectVolOn C a₁ a₂ b₁ b₂ := by
  let f : ℝ → ℝ := fun a ↦ a - C a b₁
  have hf_cont : ContinuousOn f (Icc a₁ a₂) := continuousOn_id.sub hc
  have hf_deriv : ∀ a ∈ interior (Icc a₁ a₂),
      HasDerivWithinAt f (1 - dC a) (interior (Icc a₁ a₂)) a := by
    intro a ha_int
    rw [interior_Icc] at ha_int
    exact ((hasDerivAt_id a).sub (hd a ha_int)).hasDerivWithinAt
  have hf_nonneg : ∀ a ∈ interior (Icc a₁ a₂), 0 ≤ 1 - dC a := by
    intro a ha_int
    rw [interior_Icc] at ha_int
    exact sub_nonneg.mpr (hle a ha_int)
  have hmono : MonotoneOn f (Icc a₁ a₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a₁ a₂) hf_cont hf_deriv hf_nonneg
  have hfa := hmono (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  rw [rectVolOn_def]
  dsimp [f] at hfa
  linarith

end ProbabilityTheory
