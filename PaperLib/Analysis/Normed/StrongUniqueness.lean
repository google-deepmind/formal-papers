module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.NormedSpace.Polyhedral

import PaperLib.Analysis.PolyhedralBanach.UnitBall

/-!
# Strongly Unique Best Approximation

This module develops quantitative strong uniqueness of best approximations in seminormed, normed,
inner-product, and finite-dimensional polyhedral spaces.

A point `y₀ ∈ s` is a **strongly unique best approximation of order `α` with constant `r`** to
`x` from `s` (`NormedSpace.IsStronglyUniqueBestApproxWith α r s x y₀`) if `1 ≤ α`, `0 < r`, and
`‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α` for every `y ∈ s`. In particular, order `1` is
classical linear strong uniqueness, and order `2` is Smarzewski's quadratic strong uniqueness
satisfied automatically by orthogonal projections in inner product spaces (`r = 1`).

## Main declarations

* `NormedSpace.IsStronglyUniqueBestApproxWith`, `NormedSpace.IsStronglyUniqueBestApprox`,
  `isStronglyUniqueBestApproxWith_{def,iff,one_iff,two_iff}`,
  `isStronglyUniqueBestApprox_{def,iff,one_iff,two_iff}`.
* `NormedSpace.IsStronglyUniqueBestApproxWith.{mem_metricProjSet,eq_of_norm_sub_le}`,
  `NormedSpace.IsStronglyUniqueBestApproxWith.{metricProjSet_eq_singleton,eq_chebyshevProj}`.
* `NormedSpace.IsStronglyUniqueBestApproxWith.{mono_exponent,mono_exponent_same_const}`,
  `NormedSpace.IsStronglyUniqueBestApprox.mono_exponent`,
  `NormedSpace.isStronglyUniqueBestApprox_two_of_norm_add_sq`,
  `Submodule.isStronglyUniqueBestApprox_two_starProjection`.
* `Submodule.isStronglyUniqueBestApprox{With,}_sub_iff`,
  `LinearIsometryEquiv.isStronglyUniqueBestApprox{With,}_image_iff`,
  `Submodule.isStronglyUniqueBestApprox{With,}_map_linearIsometryEquiv_iff`.
* `Submodule.exists_pos_forall_norm_sub_ge_add_mul_norm`,
  `Submodule.isStronglyUniqueBestApprox_one_of_local`,
  `Submodule.isStronglyUniqueBestApprox_two_of_local`,
  `Submodule.isStronglyUniqueBestApprox_two_of_local_norm_sq`.
* `Submodule.isStronglyUniqueBestApprox_two_of_convex_combination_total`,
  `Submodule.isStronglyUniqueBestApprox_two_of_mem_of_convex_combination_total`.
* `Submodule.isStronglyUniqueBestApprox_one_of_isPolyhedral`,
  `Submodule.isStronglyUniqueBestApprox_one_of_isPolyhedral_of_metricProjSet_eq_singleton`.
* `NormedSpace.isStronglyUniqueBestApprox_two_euclideanFstAxisSubmodule`,
  `NormedSpace.not_isStronglyUniqueBestApprox_lt_two_euclideanFstAxisSubmodule`,
  `NormedSpace.isStronglyUniqueBestApproxWith_prod_real_one`,
  `NormedSpace.not_isStronglyUniqueBestApproxWith_prod_real_three_same_const`.

## References

* Tomasz Kobos, Grzegorz Lewicki, *$2$-strong uniqueness of a best approximation and of minimal
  projections in complex polytope norms and their duals*, arXiv:2504.03542 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set

namespace NormedSpace

/-! ### Core predicates, metric projection API, and exponent monotonicity -/

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A point `y₀ ∈ s` is a **strongly unique best approximation of order `α` with constant `r`**
to `x` from `s` if `1 ≤ α`, `0 < r`, and `‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α` for
all `y ∈ s`. -/
def IsStronglyUniqueBestApproxWith (α r : ℝ) (s : Set E) (x y₀ : E) : Prop :=
  1 ≤ α ∧ 0 < r ∧ y₀ ∈ s ∧ ∀ y ∈ s, ‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α

/-- Definitional characterization of `NormedSpace.IsStronglyUniqueBestApproxWith`. -/
theorem isStronglyUniqueBestApproxWith_def (α r : ℝ) (s : Set E) (x y₀ : E) :
    IsStronglyUniqueBestApproxWith α r s x y₀ ↔
      1 ≤ α ∧ 0 < r ∧ y₀ ∈ s ∧ ∀ y ∈ s, ‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α :=
  Iff.rfl

@[simp, grind =]
theorem isStronglyUniqueBestApproxWith_iff {α r : ℝ} {s : Set E} {x y₀ : E} :
    IsStronglyUniqueBestApproxWith α r s x y₀ ↔
      1 ≤ α ∧ 0 < r ∧ y₀ ∈ s ∧ ∀ y ∈ s, ‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α :=
  Iff.rfl

/-- A point `y₀ ∈ s` is a **strongly unique best approximation of order `α`** to `x` from `s` if
there exists `r > 0` witnessing `IsStronglyUniqueBestApproxWith α r s x y₀`. -/
def IsStronglyUniqueBestApprox (α : ℝ) (s : Set E) (x y₀ : E) : Prop :=
  ∃ r : ℝ, IsStronglyUniqueBestApproxWith α r s x y₀

/-- Definitional characterization of `NormedSpace.IsStronglyUniqueBestApprox`. -/
theorem isStronglyUniqueBestApprox_def (α : ℝ) (s : Set E) (x y₀ : E) :
    IsStronglyUniqueBestApprox α s x y₀ ↔
      ∃ r : ℝ, IsStronglyUniqueBestApproxWith α r s x y₀ :=
  Iff.rfl

@[simp, grind =]
theorem isStronglyUniqueBestApprox_iff {α : ℝ} {s : Set E} {x y₀ : E} :
    IsStronglyUniqueBestApprox α s x y₀ ↔
      1 ≤ α ∧ y₀ ∈ s ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s, ‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α :=
  ⟨fun ⟨r, hα, hr, hy₀, h⟩ ↦ ⟨hα, hy₀, r, hr, h⟩,
   fun ⟨hα, hy₀, r, hr, h⟩ ↦ ⟨r, hα, hr, hy₀, h⟩⟩

/-- Order-`1` specialization of `IsStronglyUniqueBestApproxWith`. -/
theorem isStronglyUniqueBestApproxWith_one_iff {r : ℝ} {s : Set E} {x y₀ : E} :
    IsStronglyUniqueBestApproxWith 1 r s x y₀ ↔
      0 < r ∧ y₀ ∈ s ∧ ∀ y ∈ s, ‖x - y₀‖ + r * ‖y - y₀‖ ≤ ‖x - y‖ := by
  simp only [isStronglyUniqueBestApproxWith_iff, le_rfl, true_and, Real.rpow_one]

/-- Order-`1` specialization of `IsStronglyUniqueBestApprox`. -/
theorem isStronglyUniqueBestApprox_one_iff {s : Set E} {x y₀ : E} :
    IsStronglyUniqueBestApprox 1 s x y₀ ↔
      y₀ ∈ s ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s, ‖x - y₀‖ + r * ‖y - y₀‖ ≤ ‖x - y‖ := by
  simp only [isStronglyUniqueBestApprox_iff, le_rfl, true_and, Real.rpow_one]

/-- Order-`2` specialization of `IsStronglyUniqueBestApproxWith`. -/
theorem isStronglyUniqueBestApproxWith_two_iff {r : ℝ} {s : Set E} {x y₀ : E} :
    IsStronglyUniqueBestApproxWith 2 r s x y₀ ↔
      0 < r ∧ y₀ ∈ s ∧ ∀ y ∈ s, ‖x - y₀‖ ^ 2 + r * ‖y - y₀‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  simp only [isStronglyUniqueBestApproxWith_iff, one_le_two, true_and, Real.rpow_two]

/-- Order-`2` specialization of `IsStronglyUniqueBestApprox`. -/
theorem isStronglyUniqueBestApprox_two_iff {s : Set E} {x y₀ : E} :
    IsStronglyUniqueBestApprox 2 s x y₀ ↔
      y₀ ∈ s ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s, ‖x - y₀‖ ^ 2 + r * ‖y - y₀‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  simp only [isStronglyUniqueBestApprox_iff, one_le_two, true_and, Real.rpow_two]

theorem IsStronglyUniqueBestApproxWith.one_le {α r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) : 1 ≤ α := h.1

theorem IsStronglyUniqueBestApproxWith.pos {α r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) : 0 < r := h.2.1

theorem IsStronglyUniqueBestApproxWith.mem {α r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) : y₀ ∈ s := h.2.2.1

theorem IsStronglyUniqueBestApproxWith.le_of_mem {α r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) {y : E} (hy : y ∈ s) :
    ‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α ≤ ‖x - y‖ ^ α := h.2.2.2 y hy

theorem IsStronglyUniqueBestApproxWith.isStronglyUniqueBestApprox {α r : ℝ} {s : Set E}
    {x y₀ : E} (h : IsStronglyUniqueBestApproxWith α r s x y₀) :
    IsStronglyUniqueBestApprox α s x y₀ := ⟨r, h⟩

theorem IsStronglyUniqueBestApprox.one_le {α : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) : 1 ≤ α := h.choose_spec.one_le

theorem IsStronglyUniqueBestApprox.mem {α : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) : y₀ ∈ s := h.choose_spec.mem

/-- Decreasing the strong-uniqueness constant preserves `IsStronglyUniqueBestApproxWith`. -/
theorem IsStronglyUniqueBestApproxWith.mono_const {α r r' : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) (hr' : 0 < r') (hrr' : r' ≤ r) :
    IsStronglyUniqueBestApproxWith α r' s x y₀ := by
  refine ⟨h.one_le, hr', h.mem, fun y hy ↦ ?_⟩
  have hpow : 0 ≤ ‖y - y₀‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  calc
    ‖x - y₀‖ ^ α + r' * ‖y - y₀‖ ^ α ≤ ‖x - y₀‖ ^ α + r * ‖y - y₀‖ ^ α := by gcongr
    _ ≤ ‖x - y‖ ^ α := h.le_of_mem hy

/-- Any strongly unique best approximation belongs to `metricProjSet s x`. -/
theorem IsStronglyUniqueBestApproxWith.mem_metricProjSet {α r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) : y₀ ∈ metricProjSet s x := by
  refine (mem_metricProjSet_iff_forall_norm_sub_le ⟨y₀, h.mem⟩).mpr ⟨h.mem, fun y hy ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one h.one_le
  have hterm : 0 ≤ r * ‖y - y₀‖ ^ α :=
    mul_nonneg h.pos.le (Real.rpow_nonneg (norm_nonneg _) α)
  have hpow : ‖x - y₀‖ ^ α ≤ ‖x - y‖ ^ α := le_trans (le_add_of_nonneg_right hterm) (h.le_of_mem hy)
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hα_pos).mp hpow

/-- Any strongly unique best approximation belongs to `metricProjSet s x`. -/
theorem IsStronglyUniqueBestApprox.mem_metricProjSet {α : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) : y₀ ∈ metricProjSet s x :=
  let ⟨_, hr⟩ := h
  hr.mem_metricProjSet

private lemma rpow_add_rpow_le_add_rpow {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 ≤ p) :
    u ^ p + v ^ p ≤ (u + v) ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hp_pos.ne']
  · have hunit_le : ∀ w : ℝ, 0 ≤ w → w ≤ u + v → (w / (u + v)) ^ p ≤ w / (u + v) :=
      fun w hw hwle ↦ by
        rcases eq_or_lt_of_le hw with rfl | hw_pos
        · simp [hp_pos.ne']
        · have hdiv_pos : 0 < w / (u + v) := div_pos hw_pos huv_pos
          have hdiv_le : w / (u + v) ≤ 1 := (div_le_one huv_pos).mpr hwle
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hp
    have hsum :
        (u / (u + v)) ^ p + (v / (u + v)) ^ p ≤ u / (u + v) + v / (u + v) :=
      add_le_add (hunit_le u hu (le_add_of_nonneg_right hv))
        (hunit_le v hv (le_add_of_nonneg_left hu))
    rw [Real.div_rpow hu huv_pos.le, Real.div_rpow hv huv_pos.le, ← add_div, ← add_div,
      div_self huv_pos.ne', div_le_one (Real.rpow_pos_of_pos huv_pos p)] at hsum
    exact hsum

/-- **Exponent monotonicity**: increasing the order `α ≤ α'` preserves strong uniqueness with the
sharp updated constant `r ^ (α' / α)`. -/
theorem IsStronglyUniqueBestApproxWith.mono_exponent {α α' r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) (hα : α ≤ α') :
    IsStronglyUniqueBestApproxWith α' (r ^ (α' / α)) s x y₀ := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one h.one_le
  have hp : 1 ≤ α' / α := (one_le_div hα_pos).mpr hα
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα_pos hα
  refine ⟨h.one_le.trans hα, Real.rpow_pos_of_pos h.pos _, h.mem, fun y hy ↦ ?_⟩
  have hmul_exp : α * (α' / α) = α' := mul_div_cancel₀ α' hα_pos.ne'
  have h1 : ‖x - y₀‖ ^ α' = (‖x - y₀‖ ^ α) ^ (α' / α) := by
    rw [← Real.rpow_mul (norm_nonneg _), hmul_exp]
  have h2 : r ^ (α' / α) * ‖y - y₀‖ ^ α' = (r * ‖y - y₀‖ ^ α) ^ (α' / α) := by
    rw [Real.mul_rpow h.pos.le (Real.rpow_nonneg (norm_nonneg _) α),
      ← Real.rpow_mul (norm_nonneg (y - y₀)), hmul_exp]
  have h3 : ‖x - y‖ ^ α' = (‖x - y‖ ^ α) ^ (α' / α) := by
    rw [← Real.rpow_mul (norm_nonneg _), hmul_exp]
  rw [h1, h2, h3]
  exact (rpow_add_rpow_le_add_rpow (Real.rpow_nonneg (norm_nonneg _) α)
    (mul_nonneg h.pos.le (Real.rpow_nonneg (norm_nonneg _) α)) hp).trans
    (Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (norm_nonneg _) α)
      (mul_nonneg h.pos.le (Real.rpow_nonneg (norm_nonneg _) α))) (h.le_of_mem hy) (by positivity))

/-- When `1 ≤ r`, exponent monotonicity holds without shrinking the strong-uniqueness constant. -/
theorem IsStronglyUniqueBestApproxWith.mono_exponent_same_const {α α' r : ℝ} {s : Set E}
    {x y₀ : E} (h : IsStronglyUniqueBestApproxWith α r s x y₀) (hα : α ≤ α') (hr : 1 ≤ r) :
    IsStronglyUniqueBestApproxWith α' r s x y₀ := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one h.one_le
  have hp : 1 ≤ α' / α := (one_le_div hα_pos).mpr hα
  have hr_le : r ≤ r ^ (α' / α) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hp
  exact (h.mono_exponent hα).mono_const h.pos hr_le

/-- Strong uniqueness is monotone upward in the order `α`. -/
theorem IsStronglyUniqueBestApprox.mono_exponent {α α' : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) (hα : α ≤ α') :
    IsStronglyUniqueBestApprox α' s x y₀ :=
  let ⟨_, hr⟩ := h
  ⟨_, hr.mono_exponent hα⟩

end SeminormedAddCommGroup

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Any point of `s` achieving at most the distance of a strongly unique best approximation `y₀`
must equal `y₀`. -/
theorem IsStronglyUniqueBestApproxWith.eq_of_norm_sub_le {α r : ℝ} {s : Set E} {x y₀ y : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) (hy : y ∈ s) (hle : ‖x - y‖ ≤ ‖x - y₀‖) :
    y = y₀ := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one h.one_le
  have hpow : ‖x - y‖ ^ α ≤ ‖x - y₀‖ ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) hle hα_pos.le
  have hineq := h.le_of_mem hy
  have hle0 : r * ‖y - y₀‖ ^ α ≤ 0 := by linarith
  have hge0 : 0 ≤ r * ‖y - y₀‖ ^ α :=
    mul_nonneg h.pos.le (Real.rpow_nonneg (norm_nonneg _) α)
  have hmul0 : r * ‖y - y₀‖ ^ α = 0 := le_antisymm hle0 hge0
  have hrpow0 : ‖y - y₀‖ ^ α = 0 := (mul_eq_zero.mp hmul0).resolve_left h.pos.ne'
  have hnorm0 : ‖y - y₀‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hα_pos.ne').mp hrpow0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Any point of `s` achieving at most the distance of a strongly unique best approximation `y₀`
must equal `y₀`. -/
theorem IsStronglyUniqueBestApprox.eq_of_norm_sub_le {α : ℝ} {s : Set E} {x y₀ y : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) (hy : y ∈ s) (hle : ‖x - y‖ ≤ ‖x - y₀‖) :
    y = y₀ :=
  let ⟨_, hr⟩ := h
  hr.eq_of_norm_sub_le hy hle

/-- A strongly unique best approximation is the sole element of `metricProjSet s x`. -/
theorem IsStronglyUniqueBestApproxWith.metricProjSet_eq_singleton {α r : ℝ} {s : Set E}
    {x y₀ : E} (h : IsStronglyUniqueBestApproxWith α r s x y₀) :
    metricProjSet s x = {y₀} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h.mem_metricProjSet⟩
  have hy_mem : y ∈ s := metricProjSet_subset s x hy
  have hle : ‖x - y‖ ≤ ‖x - y₀‖ :=
    ((mem_metricProjSet_iff_forall_norm_sub_le ⟨y₀, h.mem⟩).mp hy).2 y₀ h.mem
  exact h.eq_of_norm_sub_le hy_mem hle

/-- A strongly unique best approximation is the sole element of `metricProjSet s x`. -/
theorem IsStronglyUniqueBestApprox.metricProjSet_eq_singleton {α : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) :
    metricProjSet s x = {y₀} :=
  let ⟨_, hr⟩ := h
  hr.metricProjSet_eq_singleton

/-- On a Chebyshev set `s`, any strongly unique best approximation coincides with
`chebyshevProj hs x`. -/
theorem IsStronglyUniqueBestApproxWith.eq_chebyshevProj {α r : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApproxWith α r s x y₀) (hs : IsChebyshev s) :
    y₀ = chebyshevProj hs x :=
  (eq_chebyshevProj_iff hs).mpr h.mem_metricProjSet

/-- On a Chebyshev set `s`, any strongly unique best approximation coincides with
`chebyshevProj hs x`. -/
theorem IsStronglyUniqueBestApprox.eq_chebyshevProj {α : ℝ} {s : Set E} {x y₀ : E}
    (h : IsStronglyUniqueBestApprox α s x y₀) (hs : IsChebyshev s) :
    y₀ = chebyshevProj hs x :=
  (eq_chebyshevProj_iff hs).mpr h.mem_metricProjSet

end NormedAddCommGroup

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In an inner product space, any `y₀ ∈ s` satisfying the variational inequality
`RCLike.re ⟪x - y₀, y - y₀⟫_𝕜 ≤ 0` for all `y ∈ s` is a strongly unique best approximation of
order `2` with constant `1`. -/
theorem isStronglyUniqueBestApproxWith_two_of_re_inner_nonpos {s : Set E} {x y₀ : E}
    (hy₀ : y₀ ∈ s) (horth : ∀ y ∈ s, RCLike.re (inner 𝕜 (x - y₀) (y - y₀)) ≤ 0) :
    IsStronglyUniqueBestApproxWith 2 1 s x y₀ := by
  rw [isStronglyUniqueBestApproxWith_two_iff]
  refine ⟨zero_lt_one, hy₀, fun y hy ↦ ?_⟩
  have hsub : x - y = (x - y₀) - (y - y₀) := by abel
  have hsq : ‖x - y‖ ^ 2 =
      ‖x - y₀‖ ^ 2 - 2 * RCLike.re (inner 𝕜 (x - y₀) (y - y₀)) + ‖y - y₀‖ ^ 2 := by
    rw [hsub]
    exact norm_sub_sq (𝕜 := 𝕜) (x - y₀) (y - y₀)
  linarith [horth y hy]

/-- **Pythagorean `2`-strong uniqueness in inner product spaces**: if `y₀ ∈ s` satisfies
`RCLike.re ⟪x - y₀, y - y₀⟫_𝕜 ≤ 0` for all `y ∈ s` (in particular, if `⟪x - y₀, y - y₀⟫_𝕜 = 0`),
then `y₀` is a strongly unique best approximation of order `2` with constant `1`. -/
theorem isStronglyUniqueBestApprox_two_of_norm_add_sq {s : Set E} {x y₀ : E}
    (hy₀ : y₀ ∈ s) (horth : ∀ y ∈ s, RCLike.re (inner 𝕜 (x - y₀) (y - y₀)) ≤ 0) :
    IsStronglyUniqueBestApprox 2 s x y₀ :=
  (isStronglyUniqueBestApproxWith_two_of_re_inner_nonpos hy₀ horth).isStronglyUniqueBestApprox

end InnerProductSpace

end NormedSpace

namespace Submodule

/-! ### Shift invariance, orthogonal projections, and linear-isometry transport -/

section Shift

variable {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Translating by an element `y₀ ∈ M` reduces strong uniqueness for `(x, y₀)` in `M` to
`(x - y₀, 0)` in `M`. -/
theorem isStronglyUniqueBestApproxWith_sub_iff (M : Submodule 𝕜 E) (α r : ℝ) (x : E) {y₀ : E}
    (hy₀ : y₀ ∈ M) :
    NormedSpace.IsStronglyUniqueBestApproxWith α r (M : Set E) (x - y₀) 0 ↔
      NormedSpace.IsStronglyUniqueBestApproxWith α r (M : Set E) x y₀ := by
  simp only [NormedSpace.isStronglyUniqueBestApproxWith_iff, SetLike.mem_coe, M.zero_mem,
    true_and, hy₀, sub_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · have hy' : y - y₀ ∈ M := M.sub_mem hy hy₀
    simpa [sub_sub_sub_cancel_right] using h (y - y₀) hy'
  · have hz' : z + y₀ ∈ M := M.add_mem hz hy₀
    simpa [show x - (z + y₀) = (x - y₀) - z by abel] using h (z + y₀) hz'

/-- Translating by an element `y₀ ∈ M` reduces strong uniqueness for `(x, y₀)` in `M` to
`(x - y₀, 0)` in `M`. -/
theorem isStronglyUniqueBestApprox_sub_iff (M : Submodule 𝕜 E) (α : ℝ) (x : E) {y₀ : E}
    (hy₀ : y₀ ∈ M) :
    NormedSpace.IsStronglyUniqueBestApprox α (M : Set E) (x - y₀) 0 ↔
      NormedSpace.IsStronglyUniqueBestApprox α (M : Set E) x y₀ :=
  exists_congr fun r ↦ M.isStronglyUniqueBestApproxWith_sub_iff α r x hy₀

end Shift

section InnerProductStarProjection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On an orthogonally complemented subspace `M`, `M.starProjection x` is a strongly unique best
approximation of order `2` with constant `1`. -/
theorem isStronglyUniqueBestApproxWith_two_starProjection (M : Submodule 𝕜 E)
    [M.HasOrthogonalProjection] (x : E) :
    NormedSpace.IsStronglyUniqueBestApproxWith 2 1 (M : Set E) x (M.starProjection x) := by
  refine NormedSpace.isStronglyUniqueBestApproxWith_two_of_re_inner_nonpos
    (𝕜 := 𝕜) (M.starProjection_apply_mem x) fun y hy ↦ ?_
  have hmem : y - M.starProjection x ∈ M := M.sub_mem hy (M.starProjection_apply_mem x)
  have h0 : inner 𝕜 (x - M.starProjection x) (y - M.starProjection x) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hmem (M.sub_starProjection_mem_orthogonal x)
  simp [h0]

/-- On an orthogonally complemented subspace `M`, `M.starProjection x` is a strongly unique best
approximation of order `2`. -/
theorem isStronglyUniqueBestApprox_two_starProjection (M : Submodule 𝕜 E)
    [M.HasOrthogonalProjection] (x : E) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (M : Set E) x (M.starProjection x) :=
  (M.isStronglyUniqueBestApproxWith_two_starProjection x).isStronglyUniqueBestApprox

end InnerProductStarProjection

end Submodule

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]

/-- Linear isometric equivalences preserve and reflect strongly unique best approximations with
explicit constant. -/
theorem isStronglyUniqueBestApproxWith_image_iff (e : E ≃ₗᵢ[𝕜] F) (α r : ℝ) (s : Set E)
    (x y₀ : E) :
    NormedSpace.IsStronglyUniqueBestApproxWith α r (e '' s) (e x) (e y₀) ↔
      NormedSpace.IsStronglyUniqueBestApproxWith α r s x y₀ := by
  simp only [NormedSpace.isStronglyUniqueBestApproxWith_iff, e.injective.mem_set_image,
    Set.forall_mem_image, ← e.map_sub, e.norm_map]

/-- Linear isometric equivalences preserve and reflect strongly unique best approximations. -/
theorem isStronglyUniqueBestApprox_image_iff (e : E ≃ₗᵢ[𝕜] F) (α : ℝ) (s : Set E) (x y₀ : E) :
    NormedSpace.IsStronglyUniqueBestApprox α (e '' s) (e x) (e y₀) ↔
      NormedSpace.IsStronglyUniqueBestApprox α s x y₀ :=
  exists_congr fun r ↦ e.isStronglyUniqueBestApproxWith_image_iff α r s x y₀

end LinearIsometryEquiv

namespace Submodule

section Transport

variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]

/-- Mapping a submodule along a linear isometric equivalence preserves and reflects strongly unique
best approximations with explicit constant. -/
theorem isStronglyUniqueBestApproxWith_map_linearIsometryEquiv_iff (M : Submodule 𝕜 E)
    (e : E ≃ₗᵢ[𝕜] F) (α r : ℝ) (x y₀ : E) :
    NormedSpace.IsStronglyUniqueBestApproxWith α r (M.map e.toLinearMap : Set F) (e x) (e y₀) ↔
      NormedSpace.IsStronglyUniqueBestApproxWith α r (M : Set E) x y₀ := by
  rw [Submodule.map_coe]
  exact e.isStronglyUniqueBestApproxWith_image_iff α r (M : Set E) x y₀

/-- Mapping a submodule along a linear isometric equivalence preserves and reflects strongly unique
best approximations. -/
theorem isStronglyUniqueBestApprox_map_linearIsometryEquiv_iff (M : Submodule 𝕜 E)
    (e : E ≃ₗᵢ[𝕜] F) (α : ℝ) (x y₀ : E) :
    NormedSpace.IsStronglyUniqueBestApprox α (M.map e.toLinearMap : Set F) (e x) (e y₀) ↔
      NormedSpace.IsStronglyUniqueBestApprox α (M : Set E) x y₀ :=
  exists_congr fun r ↦ M.isStronglyUniqueBestApproxWith_map_linearIsometryEquiv_iff e α r x y₀

end Transport

/-! ### Kobos--Lewicki finite-dimensional localization -/

section KobosLewicki

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Kobos--Lewicki exterior-annulus bound**: if `0` is the unique best approximation to `x` from a
finite-dimensional subspace `M`, then for every radius `d > 0` there exists `r > 0` such that
`‖x‖ + r * ‖y‖ ≤ ‖x - y‖` for all `y ∈ M` with `d ≤ ‖y‖`. -/
theorem exists_pos_forall_norm_sub_ge_add_mul_norm (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {x : E} (huniq : NormedSpace.metricProjSet (M : Set E) x = {0}) {d : ℝ} (hd : 0 < d) :
    ∃ r > 0, ∀ y ∈ M, d ≤ ‖y‖ → ‖x‖ + r * ‖y‖ ≤ ‖x - y‖ := by
  have : ProperSpace M := FiniteDimensional.proper 𝕜 M
  have h0_mem : (0 : E) ∈ NormedSpace.metricProjSet (M : Set E) x := by
    rw [huniq]
    exact Set.mem_singleton 0
  have hmin0 : ∀ y ∈ M, ‖x‖ ≤ ‖x - y‖ := by
    intro y hy
    simpa only [sub_zero] using
      ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩).mp h0_mem).2 y hy
  have hfar : ∀ y : E, 4 * ‖x‖ ≤ ‖y‖ → ‖x‖ + (1 / 2 : ℝ) * ‖y‖ ≤ ‖x - y‖ := fun y hy ↦ by
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
    linarith
  let A : Set M := {y : M | d ≤ ‖(y : E)‖ ∧ ‖(y : E)‖ ≤ 4 * ‖x‖}
  by_cases hAne : A.Nonempty
  · have hA_eq : A = {y : M | d ≤ ‖y‖} ∩ Metric.closedBall (0 : M) (4 * ‖x‖) := by
      ext y
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      rfl
    have hA_compact : IsCompact A := by
      rw [hA_eq]
      exact (isCompact_closedBall (0 : M) (4 * ‖x‖)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall)
        Set.inter_subset_right
    let φ : M → ℝ := fun y ↦ (‖x - (y : E)‖ - ‖x‖) / ‖(y : E)‖
    have hφ_cont : ContinuousOn φ A := by
      refine ContinuousOn.div ?_ ?_ fun y hy ↦ (lt_of_lt_of_le hd hy.1).ne'
      · exact ((continuous_const.sub continuous_subtypeVal).norm.sub continuous_const).continuousOn
      · exact continuous_subtypeVal.norm.continuousOn
    obtain ⟨v₀, hv₀A, hv₀_min⟩ := hA_compact.exists_isMinOn hAne hφ_cont
    have hv₀_pos : 0 < ‖(v₀ : E)‖ := lt_of_lt_of_le hd hv₀A.1
    have hv₀_ne : (v₀ : E) ≠ 0 := norm_pos_iff.mp hv₀_pos
    have hstrict : ‖x‖ < ‖x - (v₀ : E)‖ := by
      refine lt_of_le_of_ne (hmin0 v₀ v₀.property) fun heq ↦ hv₀_ne ?_
      have hv₀_proj : (v₀ : E) ∈ NormedSpace.metricProjSet (M : Set E) x :=
        (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩).mpr
          ⟨v₀.property, fun z hz ↦ heq ▸ hmin0 z hz⟩
      rw [huniq] at hv₀_proj
      exact hv₀_proj
    have hr₀_pos : 0 < φ v₀ := div_pos (sub_pos.mpr hstrict) hv₀_pos
    refine ⟨min (1 / 2) (φ v₀), lt_min (by norm_num) hr₀_pos, fun y hy hyd ↦ ?_⟩
    by_cases hbig : 4 * ‖x‖ ≤ ‖y‖
    · have hle : min (1 / 2) (φ v₀) ≤ 1 / 2 := min_le_left _ _
      calc
        ‖x‖ + min (1 / 2) (φ v₀) * ‖y‖ ≤ ‖x‖ + (1 / 2 : ℝ) * ‖y‖ := by gcongr
        _ ≤ ‖x - y‖ := hfar y hbig
    · push Not at hbig
      have hyA : (⟨y, hy⟩ : M) ∈ A := ⟨hyd, hbig.le⟩
      have hmin_le : min (1 / 2) (φ v₀) ≤ φ ⟨y, hy⟩ := (min_le_right _ _).trans (hv₀_min hyA)
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hd hyd
      have hmul := (le_div_iff₀ hy_pos).mp hmin_le
      linarith
  · refine ⟨1 / 2, by norm_num, fun y hy hyd ↦ hfar y ?_⟩
    by_contra hlt
    push Not at hlt
    exact hAne ⟨⟨y, hy⟩, hyd, hlt.le⟩

/-- **Kobos--Lewicki order-`1` localization**: if `0` is the unique best approximation to `x` from a
finite-dimensional subspace `M` and the order-`1` strong uniqueness inequality holds on a
neighborhood `‖y‖ ≤ d`, then `0` is a strongly unique best approximation of order `1` on `M`. -/
theorem isStronglyUniqueBestApprox_one_of_local (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {x : E} (huniq : NormedSpace.metricProjSet (M : Set E) x = {0})
    {d r₁ : ℝ} (hd : 0 < d) (hr₁ : 0 < r₁)
    (hloc : ∀ y ∈ M, ‖y‖ ≤ d → ‖x‖ + r₁ * ‖y‖ ≤ ‖x - y‖) :
    NormedSpace.IsStronglyUniqueBestApprox 1 (M : Set E) x 0 := by
  obtain ⟨r₂, hr₂, hext⟩ := M.exists_pos_forall_norm_sub_ge_add_mul_norm huniq hd
  rw [NormedSpace.isStronglyUniqueBestApprox_one_iff]
  refine ⟨M.zero_mem, min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  rw [sub_zero, sub_zero]
  by_cases hle : ‖y‖ ≤ d
  · calc
      ‖x‖ + min r₁ r₂ * ‖y‖ ≤ ‖x‖ + r₁ * ‖y‖ := by gcongr; exact min_le_left _ _
      _ ≤ ‖x - y‖ := hloc y hy hle
  · push Not at hle
    calc
      ‖x‖ + min r₁ r₂ * ‖y‖ ≤ ‖x‖ + r₂ * ‖y‖ := by gcongr; exact min_le_right _ _
      _ ≤ ‖x - y‖ := hext y hy hle.le

/-- **Kobos--Lewicki order-`2` localization**: if `0` is the unique best approximation to `x` from a
finite-dimensional subspace `M` and the order-`2` strong uniqueness inequality holds on a
neighborhood `‖y‖ ≤ d`, then `0` is a strongly unique best approximation of order `2` on `M`. -/
theorem isStronglyUniqueBestApprox_two_of_local (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    {x : E} (huniq : NormedSpace.metricProjSet (M : Set E) x = {0})
    {d r₁ : ℝ} (hd : 0 < d) (hr₁ : 0 < r₁)
    (hloc : ∀ y ∈ M, ‖y‖ ≤ d → ‖x‖ ^ 2 + r₁ * ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (M : Set E) x 0 := by
  obtain ⟨r₂, hr₂, hext⟩ := M.exists_pos_forall_norm_sub_ge_add_mul_norm huniq hd
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
  refine ⟨M.zero_mem, min r₁ (r₂ ^ 2), lt_min hr₁ (sq_pos_of_pos hr₂), fun y hy ↦ ?_⟩
  rw [sub_zero, sub_zero]
  by_cases hle : ‖y‖ ≤ d
  · calc
      ‖x‖ ^ 2 + min r₁ (r₂ ^ 2) * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + r₁ * ‖y‖ ^ 2 := by
        gcongr; exact min_le_left _ _
      _ ≤ ‖x - y‖ ^ 2 := hloc y hy hle
  · push Not at hle
    have hlin := hext y hy hle.le
    have hsq : (‖x‖ + r₂ * ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hcross : 0 ≤ 2 * ‖x‖ * r₂ * ‖y‖ := by positivity
    calc
      ‖x‖ ^ 2 + min r₁ (r₂ ^ 2) * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + r₂ ^ 2 * ‖y‖ ^ 2 := by
        gcongr; exact min_le_right _ _
      _ ≤ (‖x‖ + r₂ * ‖y‖) ^ 2 := by nlinarith
      _ ≤ ‖x - y‖ ^ 2 := hsq

/-- **Kobos--Lewicki quadratic local-to-global upgrade**: if `0` is the unique best approximation to
`x` from a finite-dimensional subspace `M` and `‖x‖ + c * ‖y‖ ^ 2 ≤ ‖x - y‖` holds on `‖y‖ ≤ d`,
then `0` is a strongly unique best approximation of order `2` on `M`. -/
theorem isStronglyUniqueBestApprox_two_of_local_norm_sq (M : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 M] {x : E} (huniq : NormedSpace.metricProjSet (M : Set E) x = {0})
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hloc : ∀ y ∈ M, ‖y‖ ≤ d → ‖x‖ + c * ‖y‖ ^ 2 ≤ ‖x - y‖) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (M : Set E) x 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
    exact ⟨M.zero_mem, 1, zero_lt_one, fun y _ ↦ by simp⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine M.isStronglyUniqueBestApprox_two_of_local huniq hd (by positivity : 0 < 2 * ‖x‖ * c)
      fun y hy hyd ↦ ?_
    have hsq : (‖x‖ + c * ‖y‖ ^ 2) ^ 2 ≤ ‖x - y‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hloc y hy hyd) 2
    have hquad : ‖x‖ ^ 2 + (2 * ‖x‖ * c) * ‖y‖ ^ 2 ≤ (‖x‖ + c * ‖y‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (c * ‖y‖ ^ 2)]
    exact hquad.trans hsq

end KobosLewicki

/-! ### Smarzewski's quadratic strong uniqueness criterion -/

section Smarzewski

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_ofReal_sub_sq (r : ℝ) (w : 𝕜) :
    ‖(r : 𝕜) - w‖ ^ 2 = r ^ 2 - 2 * r * RCLike.re w + ‖w‖ ^ 2 := by
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, map_sub, map_sub, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_sub]
  ring

/-- **Smarzewski's criterion**: let `M` be a finite-dimensional subspace over `𝕜` (`ℝ` or `ℂ`), and
let `g = ∑ i, α i • f i` be a strict convex combination of functionals `f i` with `‖f i‖ ≤ 1`
that norm-attains on `x` (`g x = ‖x‖`), annihilates `M`, and separates points of `M` jointly
(`(∀ i, f i y = 0) → y = 0`). Then `0` is a strongly unique best approximation to `x` from `M` of
order `2`. -/
theorem isStronglyUniqueBestApprox_two_of_convex_combination_total (M : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 M] {ι : Type*} [Fintype ι] (f : ι → StrongDual 𝕜 E) (α : ι → ℝ)
    (hfn : ∀ i, ‖f i‖ ≤ 1) (hα_pos : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = 1) {x : E}
    (hx : (∑ i, (α i : 𝕜) • f i) x = (‖x‖ : 𝕜))
    (hM : ∀ y ∈ M, (∑ i, (α i : 𝕜) • f i) y = 0)
    (htot : ∀ y ∈ M, (∀ i, f i y = 0) → y = 0) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (M : Set E) x 0 := by
  have hre_le : ∀ i : ι, RCLike.re (f i x) ≤ ‖x‖ := fun i ↦
    (RCLike.re_le_norm (f i x)).trans <|
      (f i |>.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hfn i))
  have hsum_diff : ∑ i : ι, α i * (‖x‖ - RCLike.re (f i x)) = 0 := by
    have hgx_re : ∑ i : ι, α i * RCLike.re (f i x) = ‖x‖ := by
      have hre := congrArg RCLike.re hx
      simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, map_sum,
        RCLike.re_ofReal_mul, RCLike.ofReal_re] using hre
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum, one_mul, hgx_re,
      sub_self]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ α i * (‖x‖ - RCLike.re (f i x)) :=
    fun i _ ↦ mul_nonneg (hα_pos i).le (sub_nonneg.mpr (hre_le i))
  have hfi_x : ∀ i : ι, f i x = (‖x‖ : 𝕜) := fun i ↦ by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_diff i (Finset.mem_univ i)
    have hre_eq : RCLike.re (f i x) = ‖x‖ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hα_pos i).ne') |>.symm
    have hnorm_sq : ‖f i x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((f i |>.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hfn i))) 2
    rw [RCLike.norm_sq_eq_def, hre_eq] at hnorm_sq
    have him0 : RCLike.im (f i x) = 0 := by nlinarith [sq_nonneg (RCLike.im (f i x))]
    rw [← RCLike.re_add_im (f i x), hre_eq, him0, RCLike.ofReal_zero, zero_mul, add_zero]
  have hquad_bound : ∀ y ∈ M, ‖x‖ ^ 2 + ∑ i : ι, α i * ‖f i y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    intro y hy
    have hterm (i : ι) :
        ‖x‖ ^ 2 - 2 * ‖x‖ * RCLike.re (f i y) + ‖f i y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [← norm_ofReal_sub_sq ‖x‖ (f i y), ← hfi_x i, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((f i |>.le_opNorm (x - y)).trans (mul_le_of_le_one_left (norm_nonneg _) (hfn i))) 2
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hterm i) (hα_pos i).le
    have hgy_re : ∑ i : ι, α i * RCLike.re (f i y) = 0 := by
      have hre := congrArg RCLike.re (hM y hy)
      simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, map_sum,
        RCLike.re_ofReal_mul, map_zero] using hre
    have hleft :
        ∑ i : ι, α i * (‖x‖ ^ 2 - 2 * ‖x‖ * RCLike.re (f i y) + ‖f i y‖ ^ 2) =
          ‖x‖ ^ 2 + ∑ i : ι, α i * ‖f i y‖ ^ 2 := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hα_sum, one_mul]
      have hmid : ∑ i : ι, α i * (2 * ‖x‖ * RCLike.re (f i y)) = 0 := by
        calc
          ∑ i : ι, α i * (2 * ‖x‖ * RCLike.re (f i y)) =
              2 * ‖x‖ * ∑ i : ι, α i * RCLike.re (f i y) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := by rw [hgy_re, mul_zero]
      linarith
    have hright : ∑ i : ι, α i * ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [← Finset.sum_mul, hα_sum, one_mul]
    linarith
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · refine ⟨M.zero_mem, 1, zero_lt_one, fun y hy ↦ ?_⟩
    have hy0 : y = 0 := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : M) 0)
    simp [hy0]
  · have : ProperSpace M := FiniteDimensional.proper 𝕜 M
    let q : M → ℝ := fun y ↦ ∑ i : ι, α i * ‖f i (y : E)‖ ^ 2
    have hq_cont : Continuous q := by fun_prop
    obtain ⟨m₀, hm₀_ne⟩ := exists_ne (0 : M)
    have hm₀_pos : 0 < ‖m₀‖ := norm_pos_iff.mpr hm₀_ne
    let u₀ : M := ((‖m₀‖⁻¹ : ℝ) : 𝕜) • m₀
    have hu₀_sph : u₀ ∈ Metric.sphere (0 : M) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hm₀_pos), inv_mul_cancel₀ hm₀_pos.ne']
    obtain ⟨v₀, hv₀_sph, hv₀_min⟩ :=
      (isCompact_sphere (0 : M) 1).exists_isMinOn ⟨u₀, hu₀_sph⟩ hq_cont.continuousOn
    have hv₀_ne : (v₀ : E) ≠ 0 := fun h0 ↦ by
      have h1 : ‖(v₀ : E)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv₀_sph
      rw [h0, norm_zero] at h1; norm_num at h1
    have hr_pos : 0 < q v₀ := by
      have hex : ∃ i : ι, f i (v₀ : E) ≠ 0 := by
        by_contra hall; push Not at hall; exact hv₀_ne (htot v₀ v₀.property hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (mul_pos (hα_pos i₀) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀)))
        (Finset.single_le_sum (f := fun i ↦ α i * ‖f i (v₀ : E)‖ ^ 2)
          (fun i _ ↦ mul_nonneg (hα_pos i).le (sq_nonneg _)) (Finset.mem_univ i₀))
    refine ⟨M.zero_mem, q v₀, hr_pos, fun y hy ↦ ?_⟩
    rw [sub_zero, sub_zero]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : M := ((‖y‖⁻¹ : ℝ) : 𝕜) • ⟨y, hy⟩
      have hu_sph : u ∈ Metric.sphere (0 : M) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hy_pos)]
        change ‖y‖⁻¹ * ‖y‖ = 1
        exact inv_mul_cancel₀ hy_pos.ne'
      have hle_qu : q v₀ ≤ ‖y‖⁻¹ ^ 2 * ∑ i : ι, α i * ‖f i y‖ ^ 2 := by
        refine (hv₀_min hu_sph).trans_eq ?_
        simp only [q, u, SetLike.val_smul, map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hy_pos), mul_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hscaled : q v₀ * ‖y‖ ^ 2 ≤ ∑ i : ι, α i * ‖f i y‖ ^ 2 := by
        convert mul_le_mul_of_nonneg_right hle_qu (sq_nonneg ‖y‖) using 1
        field_simp [hy_pos.ne']
      linarith [hquad_bound y hy]

/-- Shifted version of Smarzewski's criterion for an arbitrary point `y₀ ∈ M`. -/
theorem isStronglyUniqueBestApprox_two_of_mem_of_convex_combination_total (M : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 M] {ι : Type*} [Fintype ι] (f : ι → StrongDual 𝕜 E) (α : ι → ℝ)
    (hfn : ∀ i, ‖f i‖ ≤ 1) (hα_pos : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = 1) {x y₀ : E}
    (hy₀ : y₀ ∈ M) (hx : (∑ i, (α i : 𝕜) • f i) (x - y₀) = (‖x - y₀‖ : 𝕜))
    (hM : ∀ y ∈ M, (∑ i, (α i : 𝕜) • f i) y = 0)
    (htot : ∀ y ∈ M, (∀ i, f i y = 0) → y = 0) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (M : Set E) x y₀ :=
  (M.isStronglyUniqueBestApprox_sub_iff 2 x hy₀).mp
    (M.isStronglyUniqueBestApprox_two_of_convex_combination_total f α hfn hα_pos hα_sum hx hM htot)

end Smarzewski

/-! ### Sudolski--Wójcik theorem for finite-dimensional polyhedral Banach spaces -/

section SudolskiWojcik

/-- **Sudolski--Wójcik theorem**: in a finite-dimensional polyhedral real Banach space `E`, if `0`
is the unique best approximation to `x` from a subspace `M`, then `0` is a strongly unique best
approximation of order `1`. -/
theorem isStronglyUniqueBestApprox_one_of_isPolyhedral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : NormedSpace.IsPolyhedral E)
    (M : Submodule ℝ E) {x : E} (huniq : NormedSpace.metricProjSet (M : Set E) x = {0}) :
    NormedSpace.IsStronglyUniqueBestApprox 1 (M : Set E) x 0 := by
  rw [NormedSpace.isStronglyUniqueBestApprox_one_iff]
  by_cases hx0 : x = 0
  · refine ⟨M.zero_mem, 1, zero_lt_one, fun y _ ↦ ?_⟩
    simp [hx0]
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · refine ⟨M.zero_mem, 1, zero_lt_one, fun y hy ↦ ?_⟩
    have hy0 : y = 0 := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : M) 0)
    simp [hy0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hfin : ((Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ).Finite :=
    NormedSpace.isPolyhedral_iff.mp hE.dual
  let S : Finset (StrongDual ℝ E) := hfin.toFinset
  have hS_hull :
      convexHull ℝ (S : Set (StrongDual ℝ E)) = Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    rw [Set.Finite.coe_toFinset]
    exact hE.dual.convexHull_extremePoints_closedBall
  have hS_norm_le : ∀ f ∈ S, ‖f‖ ≤ 1 := fun f hf ↦
    mem_closedBall_zero_iff.mp (extremePoints_subset (hfin.mem_toFinset.mp hf))
  have hS_apply_le : ∀ f ∈ S, ∀ z : E, f z ≤ ‖z‖ := fun f hf z ↦
    (Real.le_norm_self (f z)).trans <|
      (f.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) (hS_norm_le f hf))
  have hS_att : ∀ z : E, ∃ f ∈ S, f z = ‖z‖ := fun z ↦ by
    obtain ⟨g, hg_le, hgz⟩ := exists_dual_vector'' ℝ z
    have hg_hull : g ∈ convexHull ℝ (S : Set (StrongDual ℝ E)) :=
      hS_hull ▸ mem_closedBall_zero_iff.mpr hg_le
    by_contra hnone
    push Not at hnone
    have hlt : ∀ f ∈ S, f z < ‖z‖ := fun f hf ↦
      lt_of_le_of_ne (hS_apply_le f hf z) (hnone f hf)
    let C : Set (StrongDual ℝ E) := {l : StrongDual ℝ E | l z < ‖z‖}
    have hC_conv : Convex ℝ C :=
      (convex_Iio ‖z‖).linear_preimage ((ContinuousLinearMap.apply ℝ ℝ z).toLinearMap)
    have hg_lt : g z < ‖z‖ := convexHull_min (fun f hf ↦ hlt f hf) hC_conv hg_hull
    change g z = ‖z‖ at hgz
    linarith
  let S₀ : Finset (StrongDual ℝ E) := S.filter (fun f ↦ f x = ‖x‖)
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨f, hfS, hfx⟩ := hS_att x
    exact ⟨f, Finset.mem_filter.mpr ⟨hfS, hfx⟩⟩
  let S₁ : Finset (StrongDual ℝ E) := S.filter (fun f ↦ f x < ‖x‖)
  have h0_mem : (0 : E) ∈ NormedSpace.metricProjSet (M : Set E) x := by
    rw [huniq]; exact Set.mem_singleton 0
  have hmin0 : ∀ y ∈ M, ‖x‖ ≤ ‖x - y‖ := fun y hy ↦ by
    simpa only [sub_zero] using
      ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩).mp h0_mem).2 y hy
  have hneg_exists : ∀ v ∈ Metric.sphere (0 : M) 1, ∃ f ∈ S₀, 0 < -f (v : E) := by
    intro v hv_sph
    have hv_norm : ‖(v : E)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv_sph
    by_contra hnone; push Not at hnone
    have hnonneg : ∀ f ∈ S₀, 0 ≤ f (v : E) := fun f hf ↦ by linarith [hnone f hf]
    obtain ⟨t, ht_pos, ht_le⟩ : ∃ t : ℝ, 0 < t ∧ ∀ f ∈ S₁, t ≤ ‖x‖ - f x := by
      by_cases hS₁_ne : S₁.Nonempty
      · exact ⟨S₁.inf' hS₁_ne (fun f ↦ ‖x‖ - f x),
          (Finset.lt_inf'_iff hS₁_ne).mpr fun f hf ↦ sub_pos.mpr (Finset.mem_filter.mp hf).2,
          fun f hf ↦ Finset.inf'_le (fun f ↦ ‖x‖ - f x) hf⟩
      · exact ⟨1, zero_lt_one, fun f hf ↦ False.elim (hS₁_ne ⟨f, hf⟩)⟩
    have hall_le : ∀ f ∈ S, f (x - t • (v : E)) ≤ ‖x‖ := fun f hf ↦ by
      rw [map_sub, map_smul, smul_eq_mul]
      by_cases hf0 : f ∈ S₀
      · have hfx : f x = ‖x‖ := (Finset.mem_filter.mp hf0).2; nlinarith [hnonneg f hf0]
      · have hf1 : f ∈ S₁ := Finset.mem_filter.mpr ⟨hf, lt_of_le_of_ne (hS_apply_le f hf x)
          fun heq ↦ hf0 (Finset.mem_filter.mpr ⟨hf, heq⟩)⟩
        have hfv : -f (v : E) ≤ 1 := by
          simpa [map_neg, norm_neg, hv_norm] using hS_apply_le f hf (-(v : E))
        nlinarith [ht_le f hf1]
    obtain ⟨f, hfS, hfatt⟩ := hS_att (x - t • (v : E))
    have hmem_proj : t • (v : E) ∈ NormedSpace.metricProjSet (M : Set E) x :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩).mpr
        ⟨M.smul_mem t v.property, fun z hz ↦ (hfatt ▸ hall_le f hfS).trans (hmin0 z hz)⟩
    rw [huniq] at hmem_proj
    have hv0 : (v : E) = 0 :=
      (smul_eq_zero.mp (hmem_proj : t • (v : E) = 0)).resolve_left ht_pos.ne'
    rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
  have : ProperSpace M := FiniteDimensional.proper ℝ M
  let ψ : M → ℝ := fun v ↦ S₀.sup' hS₀_ne (fun f ↦ -f (v : E))
  have hψ_cont : Continuous ψ := by
    convert Continuous.finset_sup' hS₀_ne fun f _ ↦ (f.continuous.comp continuous_subtypeVal).neg
    ext v; simp [ψ]
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : M)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let s₀ : M := ‖u₀‖⁻¹ • u₀
  have hs₀_sph : s₀ ∈ Metric.sphere (0 : M) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le),
      inv_mul_cancel₀ hu₀_pos.ne']
  obtain ⟨v₀, hv₀_sph, hv₀_min⟩ :=
    (isCompact_sphere (0 : M) 1).exists_isMinOn ⟨s₀, hs₀_sph⟩ hψ_cont.continuousOn
  have hr_pos : 0 < ψ v₀ := by
    obtain ⟨f, hf₀, hf_pos⟩ := hneg_exists v₀ hv₀_sph
    exact lt_of_lt_of_le hf_pos (Finset.le_sup' (f := fun f ↦ -f (v₀ : E)) hf₀)
  refine ⟨M.zero_mem, ψ v₀, hr_pos, fun y hy ↦ ?_⟩
  rw [sub_zero, sub_zero]
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let v : M := ‖y‖⁻¹ • ⟨y, hy⟩
    have hv_sph : v ∈ Metric.sphere (0 : M) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
      change ‖y‖⁻¹ * ‖y‖ = 1
      exact inv_mul_cancel₀ hy_pos.ne'
    obtain ⟨f, hf₀, hf_eq⟩ := Finset.exists_mem_eq_sup' hS₀_ne (fun f ↦ -f (v : E))
    have hfv_ge : ψ v₀ ≤ -f (v : E) := by
      have hmin : ψ v₀ ≤ ψ v := hv₀_min hv_sph
      simpa only [ψ, hf_eq] using hmin
    have hy_eq : y = ‖y‖ • (v : E) := by simp [v, smul_smul, mul_inv_cancel₀ hy_pos.ne']
    calc
      ‖x‖ + ψ v₀ * ‖y‖ ≤ f x + (-f (v : E)) * ‖y‖ := by
        rw [(Finset.mem_filter.mp hf₀).2]; gcongr
      _ = f (x - y) := by
        (conv_rhs => rw [hy_eq, map_sub, map_smul, smul_eq_mul])
        ring
      _ ≤ ‖x - y‖ := hS_apply_le f (Finset.mem_filter.mp hf₀).1 (x - y)

/-- Shifted **Sudolski--Wójcik theorem**: in a finite-dimensional polyhedral real Banach space `E`,
every unique best approximation `y₀` to `x` from a subspace `M` is strongly unique of order `1`. -/
theorem isStronglyUniqueBestApprox_one_of_isPolyhedral_of_metricProjSet_eq_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : NormedSpace.IsPolyhedral E) (M : Submodule ℝ E) {x y₀ : E}
    (huniq : NormedSpace.metricProjSet (M : Set E) x = {y₀}) :
    NormedSpace.IsStronglyUniqueBestApprox 1 (M : Set E) x y₀ := by
  have hy₀_proj : y₀ ∈ NormedSpace.metricProjSet (M : Set E) x := by
    rw [huniq]; exact Set.mem_singleton y₀
  have hy₀ : y₀ ∈ M := NormedSpace.metricProjSet_subset (M : Set E) x hy₀_proj
  have huniq₀ : NormedSpace.metricProjSet (M : Set E) (x - y₀) = {0} := by
    ext z
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩, mem_singleton_iff]
    constructor
    · rintro ⟨hzM, hz_le⟩
      have hmem : z + y₀ ∈ NormedSpace.metricProjSet (M : Set E) x := by
        rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩]
        refine ⟨M.add_mem hzM hy₀, fun w hw ↦ ?_⟩
        simpa [show (x - y₀) - z = x - (z + y₀) by abel, sub_sub_sub_cancel_right] using
          hz_le (w - y₀) (M.sub_mem hw hy₀)
      rw [huniq, mem_singleton_iff] at hmem
      exact add_eq_right.mp hmem
    · rintro rfl
      refine ⟨M.zero_mem, fun w hw ↦ ?_⟩
      have hmin :=
        ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩).mp hy₀_proj).2
      simpa [sub_zero, show x - (w + y₀) = (x - y₀) - w by abel] using
        hmin (w + y₀) (M.add_mem hw hy₀)
  exact (M.isStronglyUniqueBestApprox_sub_iff 1 x hy₀).mp
    (M.isStronglyUniqueBestApprox_one_of_isPolyhedral hE huniq₀)

end SudolskiWojcik

end Submodule

namespace NormedSpace

/-! ### Positive and negative sharpness witnesses -/

section Witnesses

private lemma mem_euclideanFstAxisSubmodule_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ euclideanFstAxisSubmodule ↔
      ∃ c : ℝ, y = c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp only [euclideanFstAxisSubmodule_def, Submodule.mem_span_singleton, eq_comm]

private lemma inner_single_one_zero :
    inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_single_right]; simp

private lemma norm_sub_euclidean_single_fin_two (c : ℝ) :
    ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
        c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ =
      Real.sqrt (1 + c ^ 2) := by
  have hsq :
      ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
          c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 + c ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, inner_single_one_zero, mul_zero, mul_zero, sub_zero,
      norm_smul, PiLp.norm_single, PiLp.norm_single]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Positive Hilbert witness: `0` is a strongly unique best approximation of order `2` with constant
`1` to `(0, 1)` from the first coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isStronglyUniqueBestApproxWith_two_euclideanFstAxisSubmodule :
    IsStronglyUniqueBestApproxWith 2 1
      (euclideanFstAxisSubmodule : Set (EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
  refine isStronglyUniqueBestApproxWith_two_of_re_inner_nonpos (𝕜 := ℝ)
    euclideanFstAxisSubmodule.zero_mem fun y hy ↦ ?_
  obtain ⟨c, rfl⟩ := mem_euclideanFstAxisSubmodule_iff.mp hy
  simp [inner_smul_right, inner_single_one_zero]

/-- Positive Hilbert witness: `0` is a strongly unique best approximation of order `2` to `(0, 1)`
from the first coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isStronglyUniqueBestApprox_two_euclideanFstAxisSubmodule :
    IsStronglyUniqueBestApprox 2
      (euclideanFstAxisSubmodule : Set (EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 :=
  isStronglyUniqueBestApproxWith_two_euclideanFstAxisSubmodule.isStronglyUniqueBestApprox

/-- Negative Hilbert sharpness witness: in `EuclideanSpace ℝ (Fin 2)`, strong uniqueness of order
`α` fails for every `α < 2` at `(0, 1)` relative to the first coordinate axis. -/
theorem not_isStronglyUniqueBestApprox_lt_two_euclideanFstAxisSubmodule {α : ℝ} (hα : α < 2) :
    ¬ IsStronglyUniqueBestApprox α
        (euclideanFstAxisSubmodule : Set (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
  rw [isStronglyUniqueBestApprox_iff]
  rintro ⟨h1α, -, r, hr_pos, hfor⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hx_norm : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have h2α_pos : 0 < 2 - α := sub_pos.mpr hα
  let c : ℝ := (r / 2) ^ (2 - α)⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (half_pos hr_pos) _
  have hineq := hfor (c • e₀) (mem_euclideanFstAxisSubmodule_iff.mpr ⟨c, rfl⟩)
  have hy_norm : ‖c • e₀‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, PiLp.norm_single]; simp
  have hdiff_norm : ‖x - c • e₀‖ = Real.sqrt (1 + c ^ 2) := norm_sub_euclidean_single_fin_two c
  change ‖x - 0‖ ^ α + r * ‖c • e₀ - 0‖ ^ α ≤ ‖x - c • e₀‖ ^ α at hineq
  rw [sub_zero, sub_zero, hx_norm, Real.one_rpow, hy_norm, hdiff_norm] at hineq
  have hrpow_sqrt : Real.sqrt (1 + c ^ 2) ^ α = (1 + c ^ 2) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
  have hrpow_le : (1 + c ^ 2) ^ (α / 2) ≤ 1 + c ^ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith [sq_nonneg c] : (1 : ℝ) ≤ 1 + c ^ 2) (by linarith : α / 2 ≤ 1)
  have hc2 : c ^ 2 = c ^ α * (r / 2) := by
    have hc_pow : c ^ (2 - α) = r / 2 := by
      dsimp [c]
      rw [← Real.rpow_mul (half_pos hr_pos).le, inv_mul_cancel₀ h2α_pos.ne', Real.rpow_one]
    calc
      c ^ 2 = c ^ (2 : ℝ) := (Real.rpow_two c).symm
      _ = c ^ (α + (2 - α)) := by ring_nf
      _ = c ^ α * c ^ (2 - α) := Real.rpow_add hc_pos _ _
      _ = c ^ α * (r / 2) := by rw [hc_pow]
  have hcomb : 1 + r * c ^ α ≤ 1 + c ^ α * (r / 2) :=
    calc
      1 + r * c ^ α ≤ Real.sqrt (1 + c ^ 2) ^ α := hineq
      _ = (1 + c ^ 2) ^ (α / 2) := hrpow_sqrt
      _ ≤ 1 + c ^ 2 := hrpow_le
      _ = 1 + c ^ α * (r / 2) := by rw [hc2]
  have hcα_pos : 0 < c ^ α := Real.rpow_pos_of_pos hc_pos α
  nlinarith

/-- Positive polyhedral witness on `(ℝ × ℝ, ‖·‖_∞)`: `0` is a strongly unique best approximation of
order `1` with constant `1 / 2` to `(1, -1)` from `span {(2, 1)}`. -/
theorem isStronglyUniqueBestApproxWith_prod_real_one :
    IsStronglyUniqueBestApproxWith 1 (1 / 2 : ℝ)
      (Submodule.span ℝ {((2 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) ((1 : ℝ), (-1 : ℝ)) 0 := by
  rw [isStronglyUniqueBestApproxWith_one_iff]
  refine ⟨by norm_num, Submodule.zero_mem _, fun y hy ↦ ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hy
  obtain ⟨t, rfl⟩ := hy
  have hx : ‖((1 : ℝ), (-1 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
  have hy_norm : ‖t • ((2 : ℝ), (1 : ℝ))‖ = 2 * |t| := by
    rw [norm_smul, Real.norm_eq_abs, show ‖((2 : ℝ), (1 : ℝ))‖ = 2 by norm_num [Prod.norm_def]]
    ring
  have hdiff : ‖((1 : ℝ), (-1 : ℝ)) - t • ((2 : ℝ), (1 : ℝ))‖ = max |1 - 2 * t| |1 + t| := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
    rw [show (-1 : ℝ) - t = -(1 + t) by ring, show (1 : ℝ) - t * 2 = 1 - 2 * t by ring, abs_neg]
  rw [sub_zero, sub_zero, hx, hy_norm, hdiff]
  by_cases ht : 0 ≤ t
  · have habs : |t| = t := abs_of_nonneg ht
    have h1t : 1 + t = |1 + t| := (abs_of_nonneg (by linarith)).symm
    linarith [le_max_right |1 - 2 * t| |1 + t|]
  · push Not at ht
    have habs : |t| = -t := abs_of_neg ht
    have h12t : 1 - 2 * t = |1 - 2 * t| := (abs_of_nonneg (by linarith)).symm
    linarith [le_max_left |1 - 2 * t| |1 + t|]

/-- Negative sharpness witness on `(ℝ × ℝ, ‖·‖_∞)`: exponent monotonicity from `α = 1` to `α' = 3`
cannot preserve the same constant `1 / 2` (it must shrink to `(1 / 2) ^ 3 = 1 / 8`), failing at
`y = (4, 2)`. -/
theorem not_isStronglyUniqueBestApproxWith_prod_real_three_same_const :
    ¬ IsStronglyUniqueBestApproxWith 3 (1 / 2 : ℝ)
        (Submodule.span ℝ {((2 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) ((1 : ℝ), (-1 : ℝ)) 0 := by
  rw [isStronglyUniqueBestApproxWith_iff]
  rintro ⟨-, -, -, hfor⟩
  have hineq := hfor ((2 : ℝ) • ((2 : ℝ), (1 : ℝ))) (Submodule.mem_span_singleton.mpr ⟨2, rfl⟩)
  have hx : ‖((1 : ℝ), (-1 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
  have hy : ‖(2 : ℝ) • ((2 : ℝ), (1 : ℝ))‖ = 4 := by norm_num [Prod.norm_def]
  have hdiff : ‖((1 : ℝ), (-1 : ℝ)) - (2 : ℝ) • ((2 : ℝ), (1 : ℝ))‖ = 3 := by
    norm_num [Prod.norm_def]
  rw [sub_zero, sub_zero, hx, hy, hdiff] at hineq
  norm_num at hineq

end Witnesses

end NormedSpace
