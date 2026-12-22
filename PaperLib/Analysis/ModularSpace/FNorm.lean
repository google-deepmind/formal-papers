module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# F-Norms and β-Homogeneous Complex Banach Spaces

This module defines $F$-norms and $\beta$-homogeneous $F$-norms directly on canonical Mathlib
vector spaces (`[NormedAddCommGroup Y] [Module 𝕜 Y]`), proves their structural and sequential
continuity properties, connects them to Mathlib `NormedSpace`s (`β = 1`), and constructs the
canonical $\beta$-power Banach carrier `BetaPowerSpace Y β` (`0 < β ≤ 1`) alongside concrete
non-normable `β = 1 / 2` witnesses under standard Lean axioms.

## Main declarations

* `ModularSpace.IsFNorm`, `ModularSpace.isFNorm_def`, `ModularSpace.isFNorm_iff`: predicate
  characterizing an $F$-norm on `[NormedAddCommGroup Y] [Module 𝕜 Y]`, accessors,
  `tendsto_const_smul`, `tendsto_smul_const`, `tendsto_of_tendsto_const_smul`,
  `IsFNorm.of_normedSpace`, and `not_isFNorm_discreteNormedComplex`.
* `ModularSpace.IsBetaHomogeneousFNorm`, `ModularSpace.isBetaHomogeneousFNorm_def`,
  `ModularSpace.isBetaHomogeneousFNorm_iff`: predicate `0 < β ∧ ∀ α u, ‖α • u‖ = ‖α‖ ^ β * ‖u‖`,
  accessors `.pos` and `.norm_smul`, `.le_one`, `.isFNorm`, `.smul_two`, `.smul_two_pow`,
  `.smul_inv_four`, `.smul_inv_four_pow`, `.of_normedSpace`,
  `not_isBetaHomogeneousFNorm_of_nonpos`, and `not_isBetaHomogeneousFNorm_of_gt_one`.
* `ModularSpace.IsConcaveExponent`, `ModularSpace.isConcaveExponent_iff`: typeclass certifying
  `0 < β` and `β ≤ 1` for concave power and Luxemburg gauges, with canonical instances at `1`,
  `1 / 2`, and `2⁻¹`.
* `ModularSpace.BetaPowerSpace`: wrapper carrier equipping `Y` with `‖x‖ = ‖x.val‖ ^ β` and
  `dist x y = ‖x.val - y.val‖ ^ β` for `[IsConcaveExponent β]`, bundled `valEquiv`, `valAddEquiv`,
  `valLinearEquiv`, `valHomeomorph`, `NormedAddCommGroup`, `CompleteSpace`,
  `isBetaHomogeneousFNorm_betaPowerSpace`, `not_normedSpace_betaPowerSpace`, and concrete
  `β = 1 / 2` witnesses on `ℂ` and `Fin 2 → ℂ`.

## References

* Abderrahman Baza, Mohamed Rossafi, Arul Joseph Gnanaprakasam, *Stability of quadratic
  functional equation in modular spaces*, arXiv:2505.07822 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter
open scoped Topology

namespace ModularSpace

/-! ### Section 1: F-norms on `NormedAddCommGroup` modules -/

section FNorm

variable (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [Module 𝕜 Y]

/-- Predicate asserting that the `NormedAddCommGroup` norm `‖·‖` on a `𝕜`-vector space `Y`
(`𝕜 ∈ {ℝ, ℂ}`) is an $F$-norm: unit-circle invariant, scalar- and vector-coercive at `0` (with
`u ≠ 0` and `α ≠ 0` guards), and separately sequentially continuous at `0`. -/
def IsFNorm : Prop :=
  (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ‖α • u‖ = ‖u‖) ∧
    (∀ u : Y, u ≠ 0 → ∀ α : ℕ → 𝕜,
      Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0) → Tendsto α atTop (𝓝 0)) ∧
    (∀ α : 𝕜, α ≠ 0 → ∀ u : ℕ → Y,
      Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0) → Tendsto u atTop (𝓝 0)) ∧
    ((∀ (u : Y) (α : ℕ → 𝕜), Tendsto α atTop (𝓝 0) → Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0)) ∧
      (∀ (α : 𝕜) (u : ℕ → Y), Tendsto u atTop (𝓝 0) → Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0)))

/-- Definitional unfolding of `IsFNorm`. -/
theorem isFNorm_def :
    IsFNorm 𝕜 Y =
      ((∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ‖α • u‖ = ‖u‖) ∧
        (∀ u : Y, u ≠ 0 → ∀ α : ℕ → 𝕜,
          Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0) → Tendsto α atTop (𝓝 0)) ∧
        (∀ α : 𝕜, α ≠ 0 → ∀ u : ℕ → Y,
          Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0) → Tendsto u atTop (𝓝 0)) ∧
        ((∀ (u : Y) (α : ℕ → 𝕜),
            Tendsto α atTop (𝓝 0) → Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0)) ∧
          (∀ (α : 𝕜) (u : ℕ → Y),
            Tendsto u atTop (𝓝 0) → Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0)))) := by rfl

@[simp, grind =]
theorem isFNorm_iff :
    IsFNorm 𝕜 Y ↔
      (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ‖α • u‖ = ‖u‖) ∧
        (∀ u : Y, u ≠ 0 → ∀ α : ℕ → 𝕜,
          Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0) → Tendsto α atTop (𝓝 0)) ∧
        (∀ α : 𝕜, α ≠ 0 → ∀ u : ℕ → Y,
          Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0) → Tendsto u atTop (𝓝 0)) ∧
        ((∀ (u : Y) (α : ℕ → 𝕜),
            Tendsto α atTop (𝓝 0) → Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0)) ∧
          (∀ (α : 𝕜) (u : ℕ → Y),
            Tendsto u atTop (𝓝 0) → Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0))) := by rfl

variable {𝕜 Y}

/-- Unit-circle invariance of an $F$-norm: `‖α‖ = 1 → ‖α • u‖ = ‖u‖`. -/
theorem IsFNorm.norm_smul_of_norm_eq_one (h : IsFNorm 𝕜 Y) {α : 𝕜} (u : Y) (hα : ‖α‖ = 1) :
    ‖α • u‖ = ‖u‖ := h.1 α u hα

/-- Scalar coercivity of an $F$-norm at `u ≠ 0`: `‖α n • u‖ → 0` implies `α n → 0`. -/
theorem IsFNorm.tendsto_of_tendsto_norm_smul_left (h : IsFNorm 𝕜 Y) {u : Y} (hu : u ≠ 0)
    {α : ℕ → 𝕜} (hα : Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 0) := h.2.1 u hu α hα

/-- Vector coercivity of an $F$-norm at `α ≠ 0`: `‖α • u n‖ → 0` implies `u n → 0`. -/
theorem IsFNorm.tendsto_of_tendsto_norm_smul_right (h : IsFNorm 𝕜 Y) {α : 𝕜} (hα : α ≠ 0)
    {u : ℕ → Y} (hu : Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := h.2.2.1 α hα u hu

/-- Scalar continuity at `0` of an $F$-norm: `α n → 0` implies `‖α n • u‖ → 0`. -/
theorem IsFNorm.tendsto_norm_smul_left (h : IsFNorm 𝕜 Y) (u : Y) {α : ℕ → 𝕜}
    (hα : Tendsto α atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖α n • u‖) atTop (𝓝 0) := h.2.2.2.1 u α hα

/-- Vector continuity at `0` of an $F$-norm: `u n → 0` implies `‖α • u n‖ → 0`. -/
theorem IsFNorm.tendsto_norm_smul_right (h : IsFNorm 𝕜 Y) (α : 𝕜) {u : ℕ → Y}
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖α • u n‖) atTop (𝓝 0) := h.2.2.2.2 α u hu

/-- Sequential continuity of left scalar multiplication `u n ↦ α • u n` under an $F$-norm. -/
theorem IsFNorm.tendsto_const_smul (h : IsFNorm 𝕜 Y) (α : 𝕜) {u : ℕ → Y} {l : Y}
    (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n ↦ α • u n) atTop (𝓝 (α • l)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  simpa only [smul_sub] using
    h.tendsto_norm_smul_right α (tendsto_zero_iff_norm_tendsto_zero.mpr hu)

/-- Sequential continuity of right scalar multiplication `α n ↦ α n • u` under an $F$-norm. -/
theorem IsFNorm.tendsto_smul_const (h : IsFNorm 𝕜 Y) {α : ℕ → 𝕜} {c : 𝕜}
    (hα : Tendsto α atTop (𝓝 c)) (u : Y) :
    Tendsto (fun n ↦ α n • u) atTop (𝓝 (c • u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hα ⊢
  simpa only [sub_smul] using
    h.tendsto_norm_smul_left u (tendsto_zero_iff_norm_tendsto_zero.mpr hα)

/-- Cancellation of a nonzero scalar in sequential limits under an $F$-norm:
`α • u n → α • l` (`α ≠ 0`) implies `u n → l`. -/
theorem IsFNorm.tendsto_of_tendsto_const_smul (h : IsFNorm 𝕜 Y) {α : 𝕜} (hα : α ≠ 0)
    {u : ℕ → Y} {l : Y} (hu : Tendsto (fun n ↦ α • u n) atTop (𝓝 (α • l))) :
    Tendsto u atTop (𝓝 l) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (h.tendsto_of_tendsto_norm_smul_right hα (by simpa only [smul_sub] using hu))

end FNorm

/-- Non-instance discrete `NormedAddCommGroup` structure on `ℂ` (`‖0‖ = 0`, `‖z‖ = 1` for
`z ≠ 0`) sharing the standard additive group structure of `ℂ`. -/
@[expose, instance_reducible]
noncomputable def discreteNormedComplex : NormedAddCommGroup ℂ where
  toAddCommGroup := inferInstance
  norm z := @ite ℝ (z = 0) (Classical.propDecidable _) 0 1
  dist x y := @ite ℝ (x = y) (Classical.propDecidable _) 0 1
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp only [↓reduceIte]; split_ifs <;> norm_num
    · simp only [hxz, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · simp only [hxy, ↓reduceIte]; split_ifs <;> norm_num
  eq_of_dist_eq_zero {x y} h := by by_contra hxy; simp [hxy] at h
  dist_eq x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnz : -x + y ≠ 0 := fun h ↦ hxy (neg_add_eq_zero.mp h)
      simp [hxy, hnz]

/-- Negative witness: `discreteNormedComplex` is a valid `NormedAddCommGroup ℂ` sharing the
standard `ℂ`-module structure that is not an `IsFNorm` over `ℂ`. -/
theorem not_isFNorm_discreteNormedComplex :
    ¬ @IsFNorm ℂ ℂ _ discreteNormedComplex _ := by
  classical
  intro h
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ ?_
    rw [one_div, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hsmul := @IsFNorm.tendsto_norm_smul_left ℂ ℂ _ discreteNormedComplex _ h 1 _ hlim
  have hconst :
      (fun n : ℕ ↦ @norm ℂ discreteNormedComplex.toNorm (((n + 1 : ℕ) : ℂ)⁻¹ • (1 : ℂ))) =
        fun _ ↦ (1 : ℝ) := by
    ext n
    change (@ite ℝ (((n + 1 : ℕ) : ℂ)⁻¹ • (1 : ℂ) = 0) (Classical.propDecidable _) 0 1) = 1
    simp [smul_eq_mul, Nat.cast_add_one_ne_zero]
  change Tendsto
    (fun n : ℕ ↦ @norm ℂ discreteNormedComplex.toNorm (((n + 1 : ℕ) : ℂ)⁻¹ • (1 : ℂ)))
    atTop (𝓝 0) at hsmul
  rw [hconst] at hsmul
  exact one_ne_zero (tendsto_const_nhds_iff.mp hsmul)

/-! ### Section 2: `β`-homogeneous `F`-norms -/

section BetaHomogeneousFNorm

variable (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [Module 𝕜 Y]

/-- Predicate asserting that the `NormedAddCommGroup` norm on a `𝕜`-vector space `Y` is a
`β`-homogeneous $F$-norm: `0 < β` and `‖α • u‖ = ‖α‖ ^ β * ‖u‖` for all `α : 𝕜` and `u : Y`. -/
def IsBetaHomogeneousFNorm (β : ℝ) : Prop :=
  0 < β ∧ ∀ (α : 𝕜) (u : Y), ‖α • u‖ = ‖α‖ ^ β * ‖u‖

/-- Definitional unfolding of `IsBetaHomogeneousFNorm`. -/
theorem isBetaHomogeneousFNorm_def (β : ℝ) :
    IsBetaHomogeneousFNorm 𝕜 Y β = (0 < β ∧ ∀ (α : 𝕜) (u : Y), ‖α • u‖ = ‖α‖ ^ β * ‖u‖) := by
  rfl

@[simp, grind =]
theorem isBetaHomogeneousFNorm_iff (β : ℝ) :
    IsBetaHomogeneousFNorm 𝕜 Y β ↔ 0 < β ∧ ∀ (α : 𝕜) (u : Y), ‖α • u‖ = ‖α‖ ^ β * ‖u‖ := by
  rfl

variable {𝕜 Y} {β : ℝ}

/-- Positivity of the homogeneity exponent `β` in `IsBetaHomogeneousFNorm`. -/
theorem IsBetaHomogeneousFNorm.pos (h : IsBetaHomogeneousFNorm 𝕜 Y β) : 0 < β := h.1

/-- `β`-homogeneity identity `‖α • u‖ = ‖α‖ ^ β * ‖u‖`. -/
theorem IsBetaHomogeneousFNorm.norm_smul (h : IsBetaHomogeneousFNorm 𝕜 Y β) (α : 𝕜) (u : Y) :
    ‖α • u‖ = ‖α‖ ^ β * ‖u‖ := h.2 α u

/-- On any nontrivial space, a `β`-homogeneous $F$-norm satisfies `β ≤ 1` by the triangle
inequality applied to `2 • u = u + u`. -/
theorem IsBetaHomogeneousFNorm.le_one [Nontrivial Y] (h : IsBetaHomogeneousFNorm 𝕜 Y β) :
    β ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Y)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have htri : ‖(2 : 𝕜) • u‖ ≤ 2 * ‖u‖ := by
    rw [show (2 : 𝕜) • u = u + u by rw [← one_add_one_eq_two, add_smul, one_smul], two_mul]
    exact norm_add_le u u
  rw [h.norm_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num] at htri
  have hpow : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (mul_le_mul_iff_left₀ hu_pos).mp htri
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow

/-- Every `β`-homogeneous $F$-norm (`β > 0`) is an $F$-norm (`IsFNorm`). -/
theorem IsBetaHomogeneousFNorm.isFNorm (h : IsBetaHomogeneousFNorm 𝕜 Y β) : IsFNorm 𝕜 Y := by
  refine ⟨fun α u hα ↦ ?_, fun u hu α hα ↦ ?_, fun α hα u hu ↦ ?_,
    fun u α hα ↦ ?_, fun α u hu ↦ ?_⟩
  · rw [h.norm_smul, hα, Real.one_rpow, one_mul]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [Metric.tendsto_atTop] at hα ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hα (ε ^ β * ‖u‖) (mul_pos (Real.rpow_pos_of_pos hε β) hu_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), h.norm_smul] at hlt
    rw [dist_zero_right]
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le h.pos).mp
      ((mul_lt_mul_iff_left₀ hu_pos).mp hlt)
  · have hα_pos : 0 < ‖α‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.mpr hα) β
    rw [Metric.tendsto_atTop] at hu
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (‖α‖ ^ β * ε) (mul_pos hα_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), h.norm_smul] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (mul_lt_mul_iff_right₀ hα_pos).mp hlt
  · rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hα
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, fun n _ ↦ by simpa only [smul_zero, norm_zero, dist_self] using hε⟩
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      obtain ⟨N, hN⟩ := hα ((ε / ‖u‖) ^ β⁻¹) (Real.rpow_pos_of_pos (div_pos hε hu_pos) _)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      have hpow : ‖α n‖ ^ β < ((ε / ‖u‖) ^ β⁻¹) ^ β :=
        Real.rpow_lt_rpow (norm_nonneg _) hlt h.pos
      rw [← Real.rpow_mul (div_pos hε hu_pos).le, inv_mul_cancel₀ h.pos.ne',
        Real.rpow_one] at hpow
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), h.norm_smul]
      exact (lt_div_iff₀ hu_pos).mp hpow
  · rw [tendsto_zero_iff_norm_tendsto_zero] at hu
    simpa only [h.norm_smul, mul_zero] using tendsto_const_nhds.mul hu

/-- Dyadic scaling of a `β`-homogeneous $F$-norm: `‖(2 : 𝕜) • u‖ = (2 : ℝ) ^ β * ‖u‖`. -/
theorem IsBetaHomogeneousFNorm.smul_two (h : IsBetaHomogeneousFNorm 𝕜 Y β) (u : Y) :
    ‖(2 : 𝕜) • u‖ = (2 : ℝ) ^ β * ‖u‖ := by
  rw [h.norm_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num]

/-- Iterated dyadic scaling: `‖(2 : 𝕜) ^ n • u‖ = (2 : ℝ) ^ (β * n) * ‖u‖`. -/
theorem IsBetaHomogeneousFNorm.smul_two_pow (h : IsBetaHomogeneousFNorm 𝕜 Y β) (n : ℕ) (u : Y) :
    ‖(2 : 𝕜) ^ n • u‖ = (2 : ℝ) ^ (β * n) * ‖u‖ := by
  rw [h.norm_smul, norm_pow, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) β]

/-- Quaternary inverse scaling: `‖(4⁻¹ : 𝕜) • u‖ = (4 : ℝ) ^ (-β) * ‖u‖`. -/
theorem IsBetaHomogeneousFNorm.smul_inv_four (h : IsBetaHomogeneousFNorm 𝕜 Y β) (u : Y) :
    ‖(4⁻¹ : 𝕜) • u‖ = (4 : ℝ) ^ (-β) * ‖u‖ := by
  rw [h.norm_smul, norm_inv, show ‖(4 : 𝕜)‖ = (4 : ℝ) by norm_num,
    ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), neg_one_mul]

/-- Iterated quaternary inverse scaling: `‖((4 : 𝕜)⁻¹) ^ n • u‖ = (4 : ℝ) ^ (-β * n) * ‖u‖`. -/
theorem IsBetaHomogeneousFNorm.smul_inv_four_pow (h : IsBetaHomogeneousFNorm 𝕜 Y β)
    (n : ℕ) (u : Y) : ‖((4 : 𝕜)⁻¹) ^ n • u‖ = (4 : ℝ) ^ (-β * n) * ‖u‖ := by
  rw [h.norm_smul, norm_pow, norm_inv, show ‖(4 : 𝕜)‖ = (4 : ℝ) by norm_num,
    inv_pow, ← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_neg (by norm_num),
    ← Real.rpow_mul (by norm_num), show -(n : ℝ) * β = -β * n by ring]

/-- Negative witness: no space has a `β`-homogeneous $F$-norm for `β ≤ 0`. -/
theorem not_isBetaHomogeneousFNorm_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    ¬ IsBetaHomogeneousFNorm 𝕜 Y β :=
  fun h ↦ not_lt_of_ge hβ h.pos

/-- Negative witness: no nontrivial space has a `β`-homogeneous $F$-norm for `β > 1`. -/
theorem not_isBetaHomogeneousFNorm_of_gt_one [Nontrivial Y] {β : ℝ} (hβ : 1 < β) :
    ¬ IsBetaHomogeneousFNorm 𝕜 Y β :=
  fun h ↦ not_le_of_gt hβ h.le_one

end BetaHomogeneousFNorm

/-- Typeclass certifying that `β : ℝ` lies in the concave power exponent interval `(0, 1]`,
i.e., `0 < β` and `β ≤ 1`. -/
class IsConcaveExponent (β : ℝ) : Prop where
  /-- Strict positivity `0 < β` of the exponent. -/
  pos : 0 < β
  /-- Concavity upper bound `β ≤ 1`. -/
  le_one : β ≤ 1

@[simp, grind =]
theorem isConcaveExponent_iff (β : ℝ) :
    IsConcaveExponent β ↔ 0 < β ∧ β ≤ 1 :=
  ⟨fun h ↦ ⟨h.pos, h.le_one⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1⟩⟩

/-- Canonical `IsConcaveExponent` instance at `β = 1`. -/
instance instIsConcaveExponentOne : IsConcaveExponent 1 := ⟨one_pos, le_rfl⟩

/-- Canonical `IsConcaveExponent` instance at `β = 1 / 2`. -/
instance instIsConcaveExponentHalf : IsConcaveExponent (1 / 2) := ⟨by norm_num, by norm_num⟩

/-- Canonical `IsConcaveExponent` instance at `β = 2⁻¹`. -/
instance instIsConcaveExponentInvTwo : IsConcaveExponent 2⁻¹ := ⟨by norm_num, by norm_num⟩

/-- On any nontrivial space `Y`, every `β`-homogeneous $F$-norm exponent lies in `(0, 1]` and
therefore satisfies `IsConcaveExponent β`. -/
theorem IsBetaHomogeneousFNorm.isConcaveExponent {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [Module 𝕜 Y] [Nontrivial Y] {β : ℝ} (h : IsBetaHomogeneousFNorm 𝕜 Y β) :
    IsConcaveExponent β :=
  ⟨h.pos, h.le_one⟩

/-- Every Mathlib `[NormedSpace 𝕜 Y]` satisfies `IsBetaHomogeneousFNorm 𝕜 Y 1`. -/
theorem IsBetaHomogeneousFNorm.of_normedSpace (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : IsBetaHomogeneousFNorm 𝕜 Y 1 :=
  ⟨zero_lt_one, fun α u ↦ by rw [Real.rpow_one, _root_.norm_smul]⟩

/-- Every Mathlib `[NormedSpace 𝕜 Y]` satisfies `IsFNorm 𝕜 Y`. -/
theorem IsFNorm.of_normedSpace (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : IsFNorm 𝕜 Y :=
  (IsBetaHomogeneousFNorm.of_normedSpace 𝕜 Y).isFNorm

/-! ### Section 3: The `β`-power Banach space carrier `BetaPowerSpace` (`0 < β ≤ 1`) -/

/-- Carrier equipping a vector space `Y` with the `β`-power norm `‖x‖ = ‖x.val‖ ^ β`
(`0 < β ≤ 1`), yielding a genuine `β`-homogeneous Banach space over `𝕜 ∈ {ℝ, ℂ}`. -/
@[ext]
structure BetaPowerSpace (Y : Type*) (β : ℝ) where
  /-- Construct an element of `BetaPowerSpace Y β` from an underlying vector in `Y`. -/
  ofVal ::
  /-- Underlying vector in `Y`. -/
  val : Y

namespace BetaPowerSpace

section EquivAndAlgebra

variable (Y : Type*) (β : ℝ)

/-- Canonical bijection `BetaPowerSpace Y β ≃ Y` forgetting the `β`-power metric tag. -/
def valEquiv : BetaPowerSpace Y β ≃ Y where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `BetaPowerSpace.valEquiv`. -/
theorem valEquiv_def : valEquiv Y β = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem valEquiv_apply (x : BetaPowerSpace Y β) : valEquiv Y β x = x.val := by
  rfl

@[simp, grind =] theorem valEquiv_symm_apply (y : Y) : (valEquiv Y β).symm y = ofVal y := by rfl

variable {Y β}

@[simp] theorem ofVal_val (x : BetaPowerSpace Y β) :
    (ofVal x.val : BetaPowerSpace Y β) = x := by rfl

@[simp] theorem val_ofVal (y : Y) : (ofVal y : BetaPowerSpace Y β).val = y := by rfl

/-- `BetaPowerSpace.val` is injective. -/
theorem val_injective : Function.Injective (val : BetaPowerSpace Y β → Y) :=
  (valEquiv Y β).injective

/-- `BetaPowerSpace.ofVal` is injective. -/
theorem ofVal_injective : Function.Injective (ofVal : Y → BetaPowerSpace Y β) :=
  (valEquiv Y β).symm.injective

@[simp, grind =] theorem val_inj {x y : BetaPowerSpace Y β} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

/-- `BetaPowerSpace.ofVal` is injective as an iff. -/
@[grind =] theorem ofVal_inj {a b : Y} :
    (ofVal a : BetaPowerSpace Y β) = ofVal b ↔ a = b :=
  ofVal_injective.eq_iff

/-- `BetaPowerSpace Y β` inherits `Nontrivial` from `Y`. -/
instance instNontrivial [Nontrivial Y] : Nontrivial (BetaPowerSpace Y β) :=
  (valEquiv Y β).nontrivial

/-- `BetaPowerSpace Y β` inherits `Unique` from `Y`. -/
instance instUnique [Unique Y] : Unique (BetaPowerSpace Y β) :=
  (valEquiv Y β).unique

/-- `BetaPowerSpace Y β` inherits `DecidableEq` from `Y`. -/
instance instDecidableEq [DecidableEq Y] : DecidableEq (BetaPowerSpace Y β) :=
  (valEquiv Y β).decidableEq

/-- Zero element of `BetaPowerSpace Y β`. -/
instance instZero [Zero Y] : Zero (BetaPowerSpace Y β) := ⟨⟨0⟩⟩

/-- Addition on `BetaPowerSpace Y β`. -/
instance instAdd [Add Y] : Add (BetaPowerSpace Y β) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `BetaPowerSpace Y β`. -/
instance instNeg [Neg Y] : Neg (BetaPowerSpace Y β) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `BetaPowerSpace Y β`. -/
instance instSub [Sub Y] : Sub (BetaPowerSpace Y β) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `BetaPowerSpace Y β`. -/
instance instSMul {R : Type*} [SMul R Y] : SMul R (BetaPowerSpace Y β) :=
  ⟨fun c x ↦ ⟨c • x.val⟩⟩

/-- Additive commutative group structure on `BetaPowerSpace Y β`. -/
instance instAddCommGroup [AddCommGroup Y] : AddCommGroup (BetaPowerSpace Y β) where
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext; exact AddMonoid.nsmul_zero x.val
  nsmul_succ n x := by ext; exact AddMonoid.nsmul_succ n x.val
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by ext; exact SubNegMonoid.zsmul_zero' x.val
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

/-- `Module` structure on `BetaPowerSpace Y β`. -/
instance instModule {R : Type*} [Semiring R] [AddCommGroup Y] [Module R Y] :
    Module R (BetaPowerSpace Y β) where
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

@[simp, grind =] theorem zero_val [Zero Y] : (0 : BetaPowerSpace Y β).val = 0 := by rfl

@[simp, grind =] theorem add_val [Add Y] (x y : BetaPowerSpace Y β) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem neg_val [Neg Y] (x : BetaPowerSpace Y β) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem sub_val [Sub Y] (x y : BetaPowerSpace Y β) :
    (x - y).val = x.val - y.val := by rfl

@[simp, grind =] theorem smul_val {R : Type*} [SMul R Y] (c : R) (x : BetaPowerSpace Y β) :
    (c • x).val = c • x.val := by rfl

/-- Underlying vector of `n • x` for `n : ℕ`. -/
theorem nsmul_val [AddCommGroup Y] (n : ℕ) (x : BetaPowerSpace Y β) :
    (n • x).val = n • x.val := by rfl

/-- Underlying vector of `n • x` for `n : ℤ`. -/
theorem zsmul_val [AddCommGroup Y] (n : ℤ) (x : BetaPowerSpace Y β) :
    (n • x).val = n • x.val := by rfl

@[simp, grind =] theorem ofVal_zero [Zero Y] : (ofVal (0 : Y) : BetaPowerSpace Y β) = 0 := by rfl

/-- Additive equivalence `BetaPowerSpace Y β ≃+ Y`. -/
def valAddEquiv (Y : Type*) (β : ℝ) [AddCommGroup Y] : BetaPowerSpace Y β ≃+ Y where
  __ := valEquiv Y β
  map_add' _ _ := rfl

/-- `R`-linear equivalence `BetaPowerSpace Y β ≃ₗ[R] Y`. -/
def valLinearEquiv (R Y : Type*) (β : ℝ) [Semiring R] [AddCommGroup Y] [Module R Y] :
    BetaPowerSpace Y β ≃ₗ[R] Y where
  __ := valAddEquiv Y β
  map_smul' _ _ := rfl

@[simp, grind =]
theorem valAddEquiv_apply (Y : Type*) (β : ℝ) [AddCommGroup Y] (x : BetaPowerSpace Y β) :
    valAddEquiv Y β x = x.val := by rfl

@[simp, grind =]
theorem valAddEquiv_symm_apply (Y : Type*) (β : ℝ) [AddCommGroup Y] (y : Y) :
    (valAddEquiv Y β).symm y = ofVal y := by rfl

@[simp, grind =]
theorem valLinearEquiv_apply (R Y : Type*) (β : ℝ) [Semiring R] [AddCommGroup Y] [Module R Y]
    (x : BetaPowerSpace Y β) : valLinearEquiv R Y β x = x.val := by rfl

@[simp, grind =]
theorem valLinearEquiv_symm_apply (R Y : Type*) (β : ℝ) [Semiring R] [AddCommGroup Y]
    [Module R Y] (y : Y) : (valLinearEquiv R Y β).symm y = ofVal y := by rfl

end EquivAndAlgebra

section NormedAndComplete

private lemma rpow_add_le_add_rpow {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (a + b) ^ β ≤ a ^ β + b ^ β := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hβ0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hβ0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ (a / (a + b)) ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab)
      ((div_le_one hab).mpr (by linarith)) hβ1
  have hb_le : b / (a + b) ≤ (b / (a + b)) ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab)
      ((div_le_one hab).mpr (by linarith)) hβ1
  rw [Real.div_rpow ha_pos.le hab.le] at ha_le
  rw [Real.div_rpow hb_pos.le hab.le] at hb_le
  have hsum : (a + b) / (a + b) ≤ (a ^ β + b ^ β) / (a + b) ^ β := by
    rw [add_div, add_div]; exact add_le_add ha_le hb_le
  rw [div_self hab.ne'] at hsum
  exact (one_le_div (Real.rpow_pos_of_pos hab β)).mp hsum

variable {Y : Type*} {β : ℝ}

/-- The `β`-power norm `‖x‖ = ‖x.val‖ ^ β` on `BetaPowerSpace Y β`. -/
noncomputable instance instNorm [Norm Y] : Norm (BetaPowerSpace Y β) where
  norm x := ‖x.val‖ ^ β

/-- Definitional unfolding of the norm on `BetaPowerSpace Y β`. -/
theorem norm_def [Norm Y] (x : BetaPowerSpace Y β) : ‖x‖ = ‖x.val‖ ^ β := by rfl

@[simp, grind =]
theorem norm_eq_rpow [Norm Y] (x : BetaPowerSpace Y β) : ‖x‖ = ‖x.val‖ ^ β := by rfl

/-- Norm of `BetaPowerSpace.ofVal y` equals `‖y‖ ^ β`. -/
theorem norm_ofVal [Norm Y] (y : Y) : ‖(ofVal y : BetaPowerSpace Y β)‖ = ‖y‖ ^ β := by rfl

/-- `NormedAddCommGroup` structure on `BetaPowerSpace Y β` for `0 < β ≤ 1`, with
`‖x‖ = ‖x.val‖ ^ β` and `dist x y = ‖x.val - y.val‖ ^ β`. -/
noncomputable instance instNormedAddCommGroup [NormedAddCommGroup Y] [IsConcaveExponent β] :
    NormedAddCommGroup (BetaPowerSpace Y β) where
  toAddCommGroup := inferInstance
  toNorm := inferInstance
  dist x y := ‖x.val - y.val‖ ^ β
  dist_self x := by
    have hβ0 : 0 < β := IsConcaveExponent.pos
    simp only [sub_self, norm_zero, Real.zero_rpow hβ0.ne']
  dist_comm x y := by rw [norm_sub_rev]
  dist_triangle x y z := by
    have hβ0 : 0 < β := IsConcaveExponent.pos
    have hβ1 : β ≤ 1 := IsConcaveExponent.le_one
    calc ‖x.val - z.val‖ ^ β
        ≤ (‖x.val - y.val‖ + ‖y.val - z.val‖) ^ β :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) hβ0.le
      _ ≤ ‖x.val - y.val‖ ^ β + ‖y.val - z.val‖ ^ β :=
          rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hβ0 hβ1
  eq_of_dist_eq_zero {x y} h := by
    have hβ0 : 0 < β := IsConcaveExponent.pos
    have h0 : ‖x.val - y.val‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hβ0.ne').mp h
    exact BetaPowerSpace.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
  dist_eq x y := by rw [norm_def, add_val, neg_val, neg_add_eq_sub, norm_sub_rev]

/-- Definitional unfolding of the distance on `BetaPowerSpace Y β`. -/
theorem dist_def [NormedAddCommGroup Y] [IsConcaveExponent β] (x y : BetaPowerSpace Y β) :
    dist x y = ‖x.val - y.val‖ ^ β := by rfl

@[simp, grind =]
theorem dist_eq_norm_sub [NormedAddCommGroup Y] [IsConcaveExponent β]
    (x y : BetaPowerSpace Y β) : dist x y = ‖x.val - y.val‖ ^ β := by rfl

/-- For `0 < β ≤ 1`, `BetaPowerSpace.val` is uniformly continuous. -/
theorem uniformContinuous_val [NormedAddCommGroup Y] [IsConcaveExponent β] :
    UniformContinuous (val : BetaPowerSpace Y β → Y) := by
  have hβ0 : 0 < β := IsConcaveExponent.pos
  rw [Metric.uniformContinuous_iff]
  refine fun ε hε ↦ ⟨ε ^ β, Real.rpow_pos_of_pos hε β, fun {a b} hab ↦ ?_⟩
  rw [dist_def] at hab; rw [dist_eq_norm]
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hβ0).mp hab

/-- For `0 < β ≤ 1`, `BetaPowerSpace.ofVal` is uniformly continuous. -/
theorem uniformContinuous_ofVal [NormedAddCommGroup Y] [IsConcaveExponent β] :
    UniformContinuous (ofVal : Y → BetaPowerSpace Y β) := by
  have hβ0 : 0 < β := IsConcaveExponent.pos
  rw [Metric.uniformContinuous_iff]
  refine fun δ hδ ↦ ⟨δ ^ β⁻¹, Real.rpow_pos_of_pos hδ _, fun {a b} hab ↦ ?_⟩
  rw [dist_eq_norm] at hab; rw [dist_def, val_ofVal, val_ofVal]
  have hpow : ‖a - b‖ ^ β < (δ ^ β⁻¹) ^ β := Real.rpow_lt_rpow (norm_nonneg _) hab hβ0
  rwa [← Real.rpow_mul hδ.le, inv_mul_cancel₀ hβ0.ne', Real.rpow_one] at hpow

/-- For `0 < β ≤ 1`, `BetaPowerSpace.val` is a uniform embedding into `Y`. -/
theorem isUniformInducing_val [NormedAddCommGroup Y] [IsConcaveExponent β] :
    IsUniformInducing (val : BetaPowerSpace Y β → Y) := by
  have hβ0 : 0 < β := IsConcaveExponent.pos
  rw [Metric.isUniformInducing_iff]
  refine ⟨uniformContinuous_val, fun δ hδ ↦
    ⟨δ ^ β⁻¹, Real.rpow_pos_of_pos hδ _, fun {a b} hab ↦ ?_⟩⟩
  rw [dist_eq_norm] at hab; rw [dist_def]
  have hpow : ‖a.val - b.val‖ ^ β < (δ ^ β⁻¹) ^ β := Real.rpow_lt_rpow (norm_nonneg _) hab hβ0
  rwa [← Real.rpow_mul hδ.le, inv_mul_cancel₀ hβ0.ne', Real.rpow_one] at hpow

/-- For `0 < β ≤ 1`, `BetaPowerSpace.valEquiv` is a homeomorphism `BetaPowerSpace Y β ≃ₜ Y`. -/
def valHomeomorph (Y : Type*) (β : ℝ) [NormedAddCommGroup Y] [IsConcaveExponent β] :
    BetaPowerSpace Y β ≃ₜ Y where
  __ := valEquiv Y β
  continuous_toFun := uniformContinuous_val.continuous
  continuous_invFun := uniformContinuous_ofVal.continuous

@[simp, grind =]
theorem valHomeomorph_apply [NormedAddCommGroup Y] [IsConcaveExponent β]
    (x : BetaPowerSpace Y β) : valHomeomorph Y β x = x.val := by rfl

@[simp, grind =]
theorem valHomeomorph_symm_apply [NormedAddCommGroup Y] [IsConcaveExponent β] (y : Y) :
    (valHomeomorph Y β).symm y = ofVal y := by rfl

/-- Completeness of `BetaPowerSpace Y β` (`0 < β ≤ 1`) whenever `Y` is complete. -/
noncomputable instance instCompleteSpace [NormedAddCommGroup Y] [IsConcaveExponent β]
    [CompleteSpace Y] : CompleteSpace (BetaPowerSpace Y β) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hβ0 : 0 < β := IsConcaveExponent.pos
  have hval_cauchy : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ β) (Real.rpow_pos_of_pos hε β)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [dist_def] at hlt; rw [dist_eq_norm]
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hβ0).mp hlt
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hval_cauchy
  refine ⟨ofVal l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hl (ε ^ β⁻¹) (Real.rpow_pos_of_pos hε _)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [dist_eq_norm] at hlt; rw [dist_def, val_ofVal]
  have hpow : ‖(u n).val - l‖ ^ β < (ε ^ β⁻¹) ^ β := Real.rpow_lt_rpow (norm_nonneg _) hlt hβ0
  rwa [← Real.rpow_mul hε.le, inv_mul_cancel₀ hβ0.ne', Real.rpow_one] at hpow

end NormedAndComplete

end BetaPowerSpace

section BetaPowerHomogeneity

/-- `BetaPowerSpace Y β` (`0 < β ≤ 1`) carries a `β`-homogeneous $F$-norm over `𝕜` whenever `Y`
is a `NormedSpace` over `𝕜`. -/
theorem isBetaHomogeneousFNorm_betaPowerSpace {𝕜 Y : Type*} {β : ℝ} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [IsConcaveExponent β] :
    IsBetaHomogeneousFNorm 𝕜 (BetaPowerSpace Y β) β := by
  refine ⟨IsConcaveExponent.pos, fun α x ↦ ?_⟩
  rw [BetaPowerSpace.norm_def, BetaPowerSpace.norm_def, BetaPowerSpace.smul_val,
    _root_.norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- `BetaPowerSpace Y β` (`0 < β ≤ 1`) satisfies `IsFNorm` over `𝕜`. -/
theorem isFNorm_betaPowerSpace {𝕜 Y : Type*} {β : ℝ} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [IsConcaveExponent β] :
    IsFNorm 𝕜 (BetaPowerSpace Y β) :=
  isBetaHomogeneousFNorm_betaPowerSpace.isFNorm

/-- Negative witness: for `0 < β < 1` and nontrivial `Y`, `BetaPowerSpace Y β` cannot carry any
`NormedSpace 𝕜` structure compatible with its `NormedAddCommGroup` metric. -/
theorem not_normedSpace_betaPowerSpace {𝕜 Y : Type*} {β : ℝ} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Nontrivial Y] [IsConcaveExponent β]
    (hβ : β < 1) : ¬ ∃ (_ : NormedSpace 𝕜 (BetaPowerSpace Y β)), True := by
  rintro ⟨hns, _⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : BetaPowerSpace Y β := BetaPowerSpace.ofVal v
  let y : BetaPowerSpace Y β := @HSMul.hSMul 𝕜 (BetaPowerSpace Y β) (BetaPowerSpace Y β)
    (@instHSMul _ _ hns.toModule.toSMul) (1 / 2 : 𝕜) x
  have hsum : y + y = x := by
    have hadd := hns.toModule.add_smul (1 / 2 : 𝕜) (1 / 2 : 𝕜) x
    rw [add_halves, hns.toModule.one_smul] at hadd; exact hadd.symm
  have hval_sum : (2 : 𝕜) • y.val = v := by
    rw [show (2 : 𝕜) • y.val = y.val + y.val by rw [← one_add_one_eq_two, add_smul, one_smul]]
    change (y + y).val = x.val; rw [hsum]
  have hnorm_y_val : ‖y.val‖ = ‖v‖ / 2 := by
    have hnorm := congrArg norm hval_sum
    rw [_root_.norm_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num] at hnorm; linarith
  have hle := @NormedSpace.norm_smul_le 𝕜 (BetaPowerSpace Y β) _ _ hns (1 / 2 : 𝕜) x
  change ‖y‖ ≤ ‖(1 / 2 : 𝕜)‖ * ‖x‖ at hle
  rw [BetaPowerSpace.norm_def, BetaPowerSpace.norm_def, BetaPowerSpace.val_ofVal, hnorm_y_val,
    div_eq_mul_inv, mul_comm ‖v‖, Real.mul_rpow (by norm_num) hv_pos.le,
    show ‖(1 / 2 : 𝕜)‖ = (2 : ℝ)⁻¹ by norm_num] at hle
  have hpow : (2 : ℝ)⁻¹ ^ β ≤ (2 : ℝ)⁻¹ ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hv_pos β)).mp hle
  have h2 : (2 : ℝ) ^ (-β) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
    simpa only [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      neg_one_mul] using hpow
  exact not_le_of_gt hβ (by linarith [(Real.rpow_le_rpow_left_iff one_lt_two).mp h2])

end BetaPowerHomogeneity

/-! ### Section 4: Concrete non-normable `β = 1 / 2` witnesses -/

/-- Positive witness: `BetaPowerSpace ℂ (1 / 2)` is complete. -/
theorem completeSpace_betaPowerSpace_complex_half : CompleteSpace (BetaPowerSpace ℂ (1 / 2)) :=
  inferInstance

/-- Positive witness: `BetaPowerSpace ℂ (1 / 2)` is nontrivial. -/
theorem nontrivial_betaPowerSpace_complex_half : Nontrivial (BetaPowerSpace ℂ (1 / 2)) :=
  inferInstance

/-- Positive witness: `BetaPowerSpace ℂ (1 / 2)` carries a `(1 / 2)`-homogeneous complex
$F$-norm. -/
theorem isBetaHomogeneousFNorm_betaPowerSpace_complex_half :
    IsBetaHomogeneousFNorm ℂ (BetaPowerSpace ℂ (1 / 2)) (1 / 2) :=
  isBetaHomogeneousFNorm_betaPowerSpace

/-- Positive witness: `BetaPowerSpace ℂ (1 / 2)` satisfies `IsFNorm` over `ℂ`. -/
theorem isFNorm_betaPowerSpace_complex_half : IsFNorm ℂ (BetaPowerSpace ℂ (1 / 2)) :=
  isFNorm_betaPowerSpace

/-- Negative witness: `BetaPowerSpace ℂ (1 / 2)` admits no `NormedSpace ℂ` structure. -/
theorem not_normedSpace_betaPowerSpace_half :
    ¬ ∃ (_ : NormedSpace ℂ (BetaPowerSpace ℂ (1 / 2))), True :=
  not_normedSpace_betaPowerSpace (by norm_num)

/-- Negative witness: `BetaPowerSpace ℂ (1 / 2)` violates `‖c • x‖ = ‖c‖ * ‖x‖`. -/
theorem not_norm_smul_eq_betaPowerSpace_half :
    ¬ (∀ (c : ℂ) (x : BetaPowerSpace ℂ (1 / 2)), ‖c • x‖ = ‖c‖ * ‖x‖) := by
  intro h
  have h1 := h 4 (BetaPowerSpace.ofVal 1)
  rw [BetaPowerSpace.norm_def, BetaPowerSpace.norm_def, BetaPowerSpace.smul_val,
    BetaPowerSpace.val_ofVal, smul_eq_mul, mul_one,
    show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, norm_one, Real.one_rpow, mul_one] at h1
  have h2 : ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (4 : ℝ) ^ 2 := by rw [h1]
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by norm_num)] at h2
  norm_num at h2

/-- Positive witness: `BetaPowerSpace (Fin 2 → ℂ) (1 / 2)` is complete. -/
theorem completeSpace_betaPowerSpace_fin_two_complex_half :
    CompleteSpace (BetaPowerSpace (Fin 2 → ℂ) (1 / 2)) :=
  inferInstance

/-- Positive witness: `BetaPowerSpace (Fin 2 → ℂ) (1 / 2)` is nontrivial. -/
theorem nontrivial_betaPowerSpace_fin_two_complex_half :
    Nontrivial (BetaPowerSpace (Fin 2 → ℂ) (1 / 2)) :=
  inferInstance

/-- Positive witness: `BetaPowerSpace (Fin 2 → ℂ) (1 / 2)` carries a `(1 / 2)`-homogeneous
complex $F$-norm. -/
theorem isBetaHomogeneousFNorm_betaPowerSpace_fin_two_complex_half :
    IsBetaHomogeneousFNorm ℂ (BetaPowerSpace (Fin 2 → ℂ) (1 / 2)) (1 / 2) :=
  isBetaHomogeneousFNorm_betaPowerSpace

/-- Positive witness: `BetaPowerSpace (Fin 2 → ℂ) (1 / 2)` satisfies `IsFNorm` over `ℂ`. -/
theorem isFNorm_betaPowerSpace_fin_two_complex_half :
    IsFNorm ℂ (BetaPowerSpace (Fin 2 → ℂ) (1 / 2)) :=
  isFNorm_betaPowerSpace

/-- Negative witness: `BetaPowerSpace (Fin 2 → ℂ) (1 / 2)` admits no `NormedSpace ℂ` structure. -/
theorem not_normedSpace_betaPowerSpace_fin_two_half :
    ¬ ∃ (_ : NormedSpace ℂ (BetaPowerSpace (Fin 2 → ℂ) (1 / 2))), True :=
  not_normedSpace_betaPowerSpace (by norm_num)

end ModularSpace
