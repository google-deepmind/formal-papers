/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality

/-!
# Directional Differentiability and Directional Stationarity

This module develops directional differentiability, pointwise envelope calculus for right-sided
directional derivatives, extended-real directional derivatives, and unconstrained and constrained
directional stationarity on real seminormed vector spaces (Rockafellar and Wets 2009;
Li, So, and Ma 2020):

1. **Directional differentiability and envelope calculus**:
   `VariationalAnalysis.IsDirDifferentiableAt`, `VariationalAnalysis.IsDirDifferentiable`, and
   `HasRightDirDerivAt` rules for constants, sums, negations, differences, scalar multiples,
   `min`, `max`, and `abs`.
2. **Extended-real directional derivatives and directional stationarity**:
   `VariationalAnalysis.HasRightDirDerivAtEReal`, `VariationalAnalysis.IsDirStationary`, and
   `VariationalAnalysis.IsDirStationaryOn`.
3. **Indicator-sum characterization and first-order optimality**:
   equivalence on convex sets `C` between `IsDirStationaryOn g C x` and nonnegativity of the
   extended-real right directional derivative of `g + charIndicator C` in every ambient direction
   (`isDirStationaryOn_iff_charIndicator_nonneg`), together with the necessary optimality
   conditions `IsLocalMin.isDirStationary` and `IsLocalMinOn.isDirStationaryOn`.
4. **Nonsmooth witnesses on `ℝ`**:
   `isDirStationary_abs_zero` and `not_isDirStationary_neg_abs_one_and_isDirStationaryOn_Icc`.

## Main declarations

- `VariationalAnalysis.IsDirDifferentiableAt`, `VariationalAnalysis.IsDirDifferentiable`.
- `VariationalAnalysis.HasRightDirDerivAt.min`, `VariationalAnalysis.HasRightDirDerivAt.max`,
  `VariationalAnalysis.HasRightDirDerivAt.abs`.
- `VariationalAnalysis.HasRightDirDerivAtEReal`, `VariationalAnalysis.IsDirStationary`,
  `VariationalAnalysis.IsDirStationaryOn`.
- `VariationalAnalysis.isDirStationaryOn_iff_charIndicator_nonneg`,
  `VariationalAnalysis.IsLocalMin.isDirStationary`,
  `VariationalAnalysis.IsLocalMinOn.isDirStationaryOn`.
- `VariationalAnalysis.isDirStationary_abs_zero`,
  `VariationalAnalysis.not_isDirStationary_neg_abs_one_and_isDirStationaryOn_Icc`.

## References

* Yixuan He, Gesine Reinert, David Wipf, Mihai Cucuringu, *Robust Angular Synchronization via
  Directed Graph Neural Networks*, arXiv:2310.05842 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

section DirectionalDifferentiability

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `f : E → ℝ` is directionally differentiable at `x` if its right-sided
directional derivative exists as a finite real number in every direction `v : E`. -/
def IsDirDifferentiableAt (f : E → ℝ) (x : E) : Prop :=
  ∀ v : E, ∃ d : ℝ, HasRightDirDerivAt f x v d

/-- Definitional unfolding of `VariationalAnalysis.IsDirDifferentiableAt`. -/
theorem isDirDifferentiableAt_def (f : E → ℝ) (x : E) :
    IsDirDifferentiableAt f x ↔ ∀ v : E, ∃ d : ℝ, HasRightDirDerivAt f x v d := by rfl

/-- Simplification equivalence for `VariationalAnalysis.IsDirDifferentiableAt`. -/
@[simp, grind =]
theorem isDirDifferentiableAt_iff {f : E → ℝ} {x : E} :
    IsDirDifferentiableAt f x ↔ ∀ v : E, ∃ d : ℝ, HasRightDirDerivAt f x v d := by rfl

/-- Global directional differentiability of `f : E → ℝ` at every point of `E`. -/
def IsDirDifferentiable (f : E → ℝ) : Prop :=
  ∀ x : E, IsDirDifferentiableAt f x

/-- Definitional unfolding of `VariationalAnalysis.IsDirDifferentiable`. -/
theorem isDirDifferentiable_def (f : E → ℝ) :
    IsDirDifferentiable f ↔ ∀ x : E, IsDirDifferentiableAt f x := by rfl

/-- Simplification equivalence for `VariationalAnalysis.IsDirDifferentiable`. -/
@[simp, grind =]
theorem isDirDifferentiable_iff {f : E → ℝ} :
    IsDirDifferentiable f ↔ ∀ x : E, IsDirDifferentiableAt f x := by rfl

/-- Constant functions have right-sided directional derivative `0` in every direction. -/
theorem HasRightDirDerivAt.const (c : ℝ) (x v : E) :
    HasRightDirDerivAt (fun _ : E ↦ c) x v 0 := by
  simp [hasRightDirDerivAt_iff]

/-- Sum rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.add {f₁ f₂ : E → ℝ} {x v : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDerivAt f₁ x v d₁) (h₂ : HasRightDirDerivAt f₂ x v d₂) :
    HasRightDirDerivAt (fun y ↦ f₁ y + f₂ y) x v (d₁ + d₂) := by
  rw [hasRightDirDerivAt_iff] at h₁ h₂ ⊢
  convert h₁.add h₂ using 1
  ext t
  ring

/-- Negation rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.neg {f : E → ℝ} {x v : E} {d : ℝ}
    (h : HasRightDirDerivAt f x v d) :
    HasRightDirDerivAt (fun y ↦ -f y) x v (-d) := by
  rw [hasRightDirDerivAt_iff] at h ⊢
  convert h.neg using 1
  ext t
  ring

/-- Difference rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.sub {f₁ f₂ : E → ℝ} {x v : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDerivAt f₁ x v d₁) (h₂ : HasRightDirDerivAt f₂ x v d₂) :
    HasRightDirDerivAt (fun y ↦ f₁ y - f₂ y) x v (d₁ - d₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.const_mul {f : E → ℝ} {x v : E} {d : ℝ} (c : ℝ)
    (h : HasRightDirDerivAt f x v d) :
    HasRightDirDerivAt (fun y ↦ c * f y) x v (c * d) := by
  rw [hasRightDirDerivAt_iff] at h ⊢
  convert h.const_mul c using 1
  ext t
  ring

private lemma tendsto_zero_add_smul_of_rightDirDeriv {f : E → ℝ} {x v : E} {d : ℝ}
    (h : HasRightDirDerivAt f x v d) :
    Tendsto (fun t : ℝ ↦ f (x + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [hasRightDirDerivAt_iff] at h
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun t : ℝ ↦ t * ((f (x + t • v) - f x) / t) + f x)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 * d + f x)) := (ht.mul h).add_const (f x)
  rw [zero_mul, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  rw [mul_div_cancel₀ _ ht0.ne', sub_add_cancel]

/-- Pointwise minimum rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.min {f₁ f₂ : E → ℝ} {x v : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDerivAt f₁ x v d₁) (h₂ : HasRightDirDerivAt f₂ x v d₂) :
    HasRightDirDerivAt (fun y ↦ Min.min (f₁ y) (f₂ y)) x v
      (if f₁ x < f₂ x then d₁ else if f₂ x < f₁ x then d₂ else Min.min d₁ d₂) := by
  have hc₁ := tendsto_zero_add_smul_of_rightDirDeriv h₁
  have hc₂ := tendsto_zero_add_smul_of_rightDirDeriv h₂
  rw [hasRightDirDerivAt_iff] at h₁ h₂ ⊢
  by_cases hlt : f₁ x < f₂ x
  · simp only [hlt, ↓reduceIte]
    have hev0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < f₂ (x + t • v) - f₁ (x + t • v) :=
      (tendsto_order.mp (hc₂.sub hc₁)).1 0 (sub_pos.mpr hlt)
    refine h₁.congr' ?_
    filter_upwards [hev0] with t ht
    have ht' : f₁ (x + t • v) ≤ f₂ (x + t • v) := (sub_pos.mp ht).le
    rw [min_eq_left hlt.le, min_eq_left ht']
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : f₂ x < f₁ x
    · simp only [hgt, ↓reduceIte]
      have hev0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < f₁ (x + t • v) - f₂ (x + t • v) :=
        (tendsto_order.mp (hc₁.sub hc₂)).1 0 (sub_pos.mpr hgt)
      refine h₂.congr' ?_
      filter_upwards [hev0] with t ht
      have ht' : f₂ (x + t • v) ≤ f₁ (x + t • v) := (sub_pos.mp ht).le
      rw [min_eq_right hgt.le, min_eq_right ht']
    · simp only [hgt, ↓reduceIte]
      have heq : f₁ x = f₂ x := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      refine (Filter.Tendsto.min h₁ h₂).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [heq, min_self]
      have hsub : Min.min (f₁ (x + t • v)) (f₂ (x + t • v)) - f₂ x =
          Min.min (f₁ (x + t • v) - f₂ x) (f₂ (x + t • v) - f₂ x) := by
        rcases le_total (f₁ (x + t • v)) (f₂ (x + t • v)) with hle | hle
        · rw [min_eq_left hle, min_eq_left (sub_le_sub_right hle _)]
        · rw [min_eq_right hle, min_eq_right (sub_le_sub_right hle _)]
      rw [hsub]
      rcases le_total (f₁ (x + t • v) - f₂ x) (f₂ (x + t • v) - f₂ x) with hle | hle
      · rw [min_eq_left (div_le_div_of_nonneg_right hle ht.le), min_eq_left hle]
      · rw [min_eq_right (div_le_div_of_nonneg_right hle ht.le), min_eq_right hle]

/-- Pointwise maximum rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.max {f₁ f₂ : E → ℝ} {x v : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDerivAt f₁ x v d₁) (h₂ : HasRightDirDerivAt f₂ x v d₂) :
    HasRightDirDerivAt (fun y ↦ Max.max (f₁ y) (f₂ y)) x v
      (if f₂ x < f₁ x then d₁ else if f₁ x < f₂ x then d₂ else Max.max d₁ d₂) := by
  have hmin := (h₁.neg.min h₂.neg).neg
  convert hmin using 1
  · ext y
    rcases le_total (f₁ y) (f₂ y) with hle | hle
    · rw [max_eq_right hle, min_eq_right (neg_le_neg hle), neg_neg]
    · rw [max_eq_left hle, min_eq_left (neg_le_neg hle), neg_neg]
  · by_cases hgt : f₂ x < f₁ x
    · have hneg : -f₁ x < -f₂ x := neg_lt_neg hgt
      simp only [hgt, hneg, ↓reduceIte, neg_neg]
    · by_cases hlt : f₁ x < f₂ x
      · have hnot : ¬ -f₁ x < -f₂ x := not_lt.mpr (neg_le_neg (not_lt.mp hgt))
        have hneg : -f₂ x < -f₁ x := neg_lt_neg hlt
        simp only [hgt, hlt, hnot, hneg, ↓reduceIte, neg_neg]
      · have hnot₁ : ¬ -f₁ x < -f₂ x := not_lt.mpr (neg_le_neg (not_lt.mp hgt))
        have hnot₂ : ¬ -f₂ x < -f₁ x := not_lt.mpr (neg_le_neg (not_lt.mp hlt))
        simp only [hgt, hlt, hnot₁, hnot₂, ↓reduceIte]
        rcases le_total d₁ d₂ with hle | hle
        · rw [max_eq_right hle, min_eq_right (neg_le_neg hle), neg_neg]
        · rw [max_eq_left hle, min_eq_left (neg_le_neg hle), neg_neg]

/-- Absolute-value rule for right-sided directional derivatives. -/
theorem HasRightDirDerivAt.abs {f : E → ℝ} {x v : E} {d : ℝ}
    (h : HasRightDirDerivAt f x v d) :
    HasRightDirDerivAt (fun y ↦ |f y|) x v
      (if 0 < f x then d else if f x < 0 then -d else |d|) := by
  have hmax := h.max h.neg
  convert hmax using 1
  · ext y
    exact abs_eq_max_neg
  · by_cases hpos : 0 < f x
    · have hlt : -f x < f x := by linarith
      simp only [hpos, hlt, ↓reduceIte]
    · by_cases hneg : f x < 0
      · have hnot : ¬ -f x < f x := by linarith
        have hlt : f x < -f x := by linarith
        simp only [hpos, hneg, hnot, hlt, ↓reduceIte]
      · have hz : f x = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        simp [hz, abs_eq_max_neg]

end DirectionalDifferentiability

/-! ### Extended-Real Directional Derivatives and Directional Stationarity -/

section DirectionalStationarity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real right-sided directional derivative of `F : E → EReal` at `x` in direction `v`:
`((t⁻¹ : ℝ) : EReal) * (F (x + t • v) - F x) → d` as `t → 0⁺`. -/
def HasRightDirDerivAtEReal (F : E → EReal) (x v : E) (d : EReal) : Prop :=
  Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (F (x + t • v) - F x)) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Definitional unfolding of `VariationalAnalysis.HasRightDirDerivAtEReal`. -/
theorem hasRightDirDerivAtEReal_def (F : E → EReal) (x v : E) (d : EReal) :
    HasRightDirDerivAtEReal F x v d ↔
      Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (F (x + t • v) - F x)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  rfl

/-- Simplification equivalence for `VariationalAnalysis.HasRightDirDerivAtEReal`. -/
@[simp, grind =]
theorem hasRightDirDerivAtEReal_iff {F : E → EReal} {x v : E} {d : EReal} :
    HasRightDirDerivAtEReal F x v d ↔
      Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (F (x + t • v) - F x)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  rfl

/-- Uniqueness of the extended-real right-sided directional derivative. -/
theorem HasRightDirDerivAtEReal.unique {F : E → EReal} {x v : E} {d₁ d₂ : EReal}
    (h₁ : HasRightDirDerivAtEReal F x v d₁) (h₂ : HasRightDirDerivAtEReal F x v d₂) :
    d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Unconstrained directional stationarity of `g : E → ℝ` at `x`: in every direction `v : E`,
`g` possesses a nonnegative right-sided directional derivative. -/
def IsDirStationary (g : E → ℝ) (x : E) : Prop :=
  ∀ v : E, ∃ d : ℝ, HasRightDirDerivAt g x v d ∧ 0 ≤ d

/-- Definitional unfolding of `VariationalAnalysis.IsDirStationary`. -/
theorem isDirStationary_def (g : E → ℝ) (x : E) :
    IsDirStationary g x ↔ ∀ v : E, ∃ d : ℝ, HasRightDirDerivAt g x v d ∧ 0 ≤ d := by rfl

/-- Simplification equivalence for `VariationalAnalysis.IsDirStationary`. -/
@[simp, grind =]
theorem isDirStationary_iff {g : E → ℝ} {x : E} :
    IsDirStationary g x ↔ ∀ v : E, ∃ d : ℝ, HasRightDirDerivAt g x v d ∧ 0 ≤ d := by rfl

/-- Constrained directional stationarity of `g : E → ℝ` on `C : Set E` at `x`: `x ∈ C` and along
every radial feasible direction `v ∈ feasibleDirCone C x`, `g` possesses a nonnegative right-sided
directional derivative. -/
def IsDirStationaryOn (g : E → ℝ) (C : Set E) (x : E) : Prop :=
  x ∈ C ∧ ∀ v ∈ feasibleDirCone C x, ∃ d : ℝ, HasRightDirDerivAt g x v d ∧ 0 ≤ d

/-- Definitional unfolding of `VariationalAnalysis.IsDirStationaryOn`. -/
theorem isDirStationaryOn_def (g : E → ℝ) (C : Set E) (x : E) :
    IsDirStationaryOn g C x ↔
      x ∈ C ∧ ∀ v ∈ feasibleDirCone C x, ∃ d : ℝ, HasRightDirDerivAt g x v d ∧ 0 ≤ d := by rfl

/-- Simplification equivalence for `VariationalAnalysis.IsDirStationaryOn`. -/
@[simp, grind =]
theorem isDirStationaryOn_iff {g : E → ℝ} {C : Set E} {x : E} :
    IsDirStationaryOn g C x ↔
      x ∈ C ∧ ∀ v ∈ feasibleDirCone C x, ∃ d : ℝ, HasRightDirDerivAt g x v d ∧ 0 ≤ d := by rfl

/-- Directional stationarity on `Set.univ` coincides with unconstrained directional stationarity. -/
theorem isDirStationaryOn_univ_iff {g : E → ℝ} {x : E} :
    IsDirStationaryOn g Set.univ x ↔ IsDirStationary g x := by
  rw [isDirStationaryOn_iff, isDirStationary_iff]
  refine ⟨fun ⟨_, h⟩ v ↦ h v (mem_feasibleDirCone_iff.mpr ⟨1, zero_lt_one, trivial⟩),
    fun h ↦ ⟨trivial, fun v _ ↦ h v⟩⟩

private lemma convex_ray_mem {C : Set E} (hC : Convex ℝ C) {x v : E} {α t : ℝ}
    (hx : x ∈ C) (hxα : x + α • v ∈ C) (hα : 0 < α) (ht0 : 0 < t) (htα : t < α) :
    x + t • v ∈ C := by
  have hcomb := hC hx hxα (a := 1 - t / α) (b := t / α)
    (sub_nonneg.mpr ((div_le_one hα).mpr htα.le)) (div_nonneg ht0.le hα.le) (sub_add_cancel 1 _)
  have heq : (1 - t / α) • x + (t / α) • (x + α • v) = x + t • v := by
    rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hα.ne']
    abel
  rwa [heq] at hcomb

/-- On a convex set `C`, for `x ∈ C` and `v ∈ feasibleDirCone C x`, the extended-real objective
`g + charIndicator C` has right directional derivative `(d : EReal)` whenever `g` has right
directional derivative `d` at `x` in direction `v`. -/
theorem hasRightDirDerivAtEReal_add_charIndicator_of_mem {g : E → ℝ} {C : Set E}
    (hC : Convex ℝ C) {x v : E} (hx : x ∈ C) (hv : v ∈ feasibleDirCone C x) {d : ℝ}
    (hg : HasRightDirDerivAt g x v d) :
    HasRightDirDerivAtEReal (fun y ↦ (g y : EReal) + charIndicator C y) x v (d : EReal) := by
  obtain ⟨α, hα, hxα⟩ := mem_feasibleDirCone_iff.mp hv
  rw [hasRightDirDerivAtEReal_iff]
  have hcoe : Tendsto (fun t : ℝ ↦ (((g (x + t • v) - g x) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
    (continuous_coe_real_ereal.tendsto d).comp hg
  refine hcoe.congr' ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < α :=
    eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.mono (Iio_mem_nhds hα) fun t ht ht0 ↦ ⟨ht0, ht⟩)
  filter_upwards [hev] with t ⟨ht0, htα⟩
  have hmem : x + t • v ∈ C := convex_ray_mem hC hx hxα hα ht0 htα
  rw [charIndicator_of_mem hx, charIndicator_of_mem hmem, add_zero, add_zero, ← EReal.coe_sub,
    ← EReal.coe_mul, inv_mul_eq_div]

/-- At `x ∈ C` along any direction `v ∉ feasibleDirCone C x`, `g + charIndicator C` has
extended-real right directional derivative `⊤`. -/
theorem hasRightDirDerivAtEReal_add_charIndicator_of_notMem (g : E → ℝ) {C : Set E}
    {x v : E} (hx : x ∈ C) (hv : v ∉ feasibleDirCone C x) :
    HasRightDirDerivAtEReal (fun y ↦ (g y : EReal) + charIndicator C y) x v ⊤ := by
  rw [hasRightDirDerivAtEReal_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have hnot : x + t • v ∉ C := fun hmem ↦ hv (mem_feasibleDirCone_iff.mpr ⟨t, ht0, hmem⟩)
  have hinv_pos : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht0
  rw [charIndicator_of_mem hx, charIndicator_of_notMem hnot, add_zero, EReal.coe_add_top,
    EReal.top_sub_coe, EReal.coe_mul_top_of_pos hinv_pos]

/-- Equivalence on a convex set `C` between `IsDirStationaryOn g C x` and `(g + δ_C)'(x; v) ≥ 0`
in every direction `v : E`, for `g` directionally differentiable at `x ∈ C`. -/
theorem isDirStationaryOn_iff_charIndicator_nonneg {g : E → ℝ} {C : Set E} (hC : Convex ℝ C)
    {x : E} (hx : x ∈ C) (hg : IsDirDifferentiableAt g x) :
    IsDirStationaryOn g C x ↔
      ∀ v : E, ∃ d : EReal,
        HasRightDirDerivAtEReal (fun y ↦ (g y : EReal) + charIndicator C y) x v d ∧ 0 ≤ d := by
  constructor
  · intro ⟨_, hstat⟩ v
    by_cases hv : v ∈ feasibleDirCone C x
    · obtain ⟨d, hd, hd0⟩ := hstat v hv
      exact ⟨(d : EReal), hasRightDirDerivAtEReal_add_charIndicator_of_mem hC hx hv hd,
        EReal.coe_nonneg.mpr hd0⟩
    · exact ⟨⊤, hasRightDirDerivAtEReal_add_charIndicator_of_notMem g hx hv, le_top⟩
  · intro h
    refine ⟨hx, fun v hv ↦ ?_⟩
    obtain ⟨d, hd⟩ := hg v
    obtain ⟨d', hd', hd'0⟩ := h v
    have heq := (hasRightDirDerivAtEReal_add_charIndicator_of_mem hC hx hv hd).unique hd'
    rw [← heq, EReal.coe_nonneg] at hd'0
    exact ⟨d, hd, hd'0⟩

/-- If `x ∈ C` is a local minimizer of `g` on a convex set `C` and `g` has right directional
derivative `d` at `x` along `v ∈ feasibleDirCone C x`, then `0 ≤ d`. -/
theorem rightDirDeriv_nonneg_of_isLocalMinOn {g : E → ℝ} {C : Set E} (hC : Convex ℝ C)
    {x v : E} (hx : x ∈ C) (hmin : IsLocalMinOn g C x) (hv : v ∈ feasibleDirCone C x) {d : ℝ}
    (hd : HasRightDirDerivAt g x v d) : 0 ≤ d := by
  obtain ⟨α, hα, hxα⟩ := mem_feasibleDirCone_iff.mp hv
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using hcont.tendsto 0
  have hmin_nhds : ∀ᶠ y in 𝓝 x, y ∈ C → g x ≤ g y := eventually_nhdsWithin_iff.mp hmin
  have hev_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ C → g x ≤ g (x + t • v) :=
    hc0.eventually hmin_nhds
  have hev_α : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < α :=
    eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.mono (Iio_mem_nhds hα) fun t ht ht0 ↦ ⟨ht0, ht⟩)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (g (x + t • v) - g x) / t := by
    filter_upwards [hev_nhds.filter_mono nhdsWithin_le_nhds, hev_α] with t hloc ⟨ht0, htα⟩
    exact div_nonneg (sub_nonneg.mpr (hloc (convex_ray_mem hC hx hxα hα ht0 htα))) ht0.le
  exact ge_of_tendsto hd hev

/-- If `x` is an unconstrained local minimizer of `g` and `g` has right directional derivative `d`
at `x` in direction `v`, then `0 ≤ d`. -/
theorem rightDirDeriv_nonneg_of_isLocalMin {g : E → ℝ} {x v : E} (hmin : IsLocalMin g x) {d : ℝ}
    (hd : HasRightDirDerivAt g x v d) : 0 ≤ d := by
  have hmin_on : IsLocalMinOn g Set.univ x := by
    rw [IsLocalMinOn, nhdsWithin_univ]
    exact hmin
  exact rightDirDeriv_nonneg_of_isLocalMinOn convex_univ (Set.mem_univ x) hmin_on
    (mem_feasibleDirCone_iff.mpr ⟨1, zero_lt_one, trivial⟩) hd

/-- Unconstrained first-order necessary optimality: every local minimum of a directionally
differentiable function is an unconstrained directional stationary point. -/
theorem IsLocalMin.isDirStationary {g : E → ℝ} {x : E} (hmin : IsLocalMin g x)
    (hg : IsDirDifferentiableAt g x) : IsDirStationary g x := fun v ↦ by
  obtain ⟨d, hd⟩ := hg v
  exact ⟨d, hd, rightDirDeriv_nonneg_of_isLocalMin hmin hd⟩

/-- Constrained first-order necessary optimality: on a convex set `C`, every local minimum `x ∈ C`
of a function directionally differentiable along `feasibleDirCone C x` is a directional stationary
point on `C`. -/
theorem IsLocalMinOn.isDirStationaryOn {g : E → ℝ} {C : Set E} (hC : Convex ℝ C) {x : E}
    (hx : x ∈ C) (hmin : IsLocalMinOn g C x)
    (hg : ∀ v ∈ feasibleDirCone C x, ∃ d : ℝ, HasRightDirDerivAt g x v d) :
    IsDirStationaryOn g C x :=
  ⟨hx, fun v hv ↦ by
    obtain ⟨d, hd⟩ := hg v hv
    exact ⟨d, hd, rightDirDeriv_nonneg_of_isLocalMinOn hC hx hmin hv hd⟩⟩

end DirectionalStationarity

/-! ### Nonsmooth Stationarity and Non-Stationarity Witnesses on `ℝ` -/

section Witnesses

private lemma hasRightDirDerivAt_id_real (x v : ℝ) :
    HasRightDirDerivAt (fun y : ℝ ↦ y) x v v := by
  rw [hasRightDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [ht.ne']

/-- The nonsmooth absolute-value function `x ↦ |x|` on `ℝ` is globally directionally
differentiable and has an unconstrained directional stationary point at `0`. -/
theorem isDirStationary_abs_zero :
    IsDirDifferentiable (fun x : ℝ ↦ |x|) ∧ IsDirStationary (fun x : ℝ ↦ |x|) 0 := by
  have hdiff : IsDirDifferentiable (fun x : ℝ ↦ |x|) := fun x v ↦
    ⟨_, (hasRightDirDerivAt_id_real x v).abs⟩
  have hmin : IsLocalMin (fun x : ℝ ↦ |x|) 0 :=
    Filter.Eventually.of_forall fun y ↦ by simp
  exact ⟨hdiff, IsLocalMin.isDirStationary hmin (hdiff 0)⟩

/-- For `h(x) = -|x|` on `ℝ`, `h` is globally directionally differentiable, `0` fails both
unconstrained directional stationarity and constrained directional stationarity on `[-1, 1]`,
while the boundary minimizer `1` is a constrained directional stationary point on `[-1, 1]`. -/
theorem not_isDirStationary_neg_abs_one_and_isDirStationaryOn_Icc :
    IsDirDifferentiable (fun x : ℝ ↦ -|x|) ∧
      ¬ IsDirStationary (fun x : ℝ ↦ -|x|) 0 ∧
      ¬ IsDirStationaryOn (fun x : ℝ ↦ -|x|) (Set.Icc (-1 : ℝ) 1) 0 ∧
      IsDirStationaryOn (fun x : ℝ ↦ -|x|) (Set.Icc (-1 : ℝ) 1) 1 := by
  have hdiff : IsDirDifferentiable (fun x : ℝ ↦ -|x|) := fun x v ↦
    ⟨_, ((hasRightDirDerivAt_id_real x v).abs).neg⟩
  have hd0 : HasRightDirDerivAt (fun x : ℝ ↦ -|x|) 0 1 (-1) := by
    simpa using ((hasRightDirDerivAt_id_real 0 1).abs).neg
  have hnot_un : ¬ IsDirStationary (fun x : ℝ ↦ -|x|) 0 := by
    intro h
    obtain ⟨d, hd, hd_nonneg⟩ := h 1
    have heq := hd0.unique hd
    linarith
  have hnot_on : ¬ IsDirStationaryOn (fun x : ℝ ↦ -|x|) (Set.Icc (-1 : ℝ) 1) 0 := by
    intro ⟨_, h⟩
    have hfeas : (1 : ℝ) ∈ feasibleDirCone (Set.Icc (-1 : ℝ) 1) 0 :=
      mem_feasibleDirCone_iff.mpr ⟨1, zero_lt_one, by norm_num⟩
    obtain ⟨d, hd, hd_nonneg⟩ := h 1 hfeas
    have heq := hd0.unique hd
    linarith
  have hmin1 : IsLocalMinOn (fun x : ℝ ↦ -|x|) (Set.Icc (-1 : ℝ) 1) 1 := by
    refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
    have habs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
    simpa using habs
  have hon1 : IsDirStationaryOn (fun x : ℝ ↦ -|x|) (Set.Icc (-1 : ℝ) 1) 1 :=
    IsLocalMinOn.isDirStationaryOn (convex_Icc (-1 : ℝ) 1) (by norm_num) hmin1
      (fun v _ ↦ hdiff 1 v)
  exact ⟨hdiff, hnot_un, hnot_on, hon1⟩

end Witnesses

end VariationalAnalysis
