module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Big-$M$ Linearizations of Half-Open Interval Indicators

Optimization infrastructure for modeling half-open interval membership
`t ∈ [a, b)` in mixed-integer linear programs (MILPs) via $\varepsilon$-separated Big-$M$
inequalities and two-inequality Fortet conjunction linearizations over `ℝ`.

## Main declarations

- **Binary scalars and Fortet conjunction**: `Optimization.IsBinary`,
  `Optimization.IsConjLinearized`, `Optimization.isConjLinearized_iff_eq_mul`,
  `Optimization.isConjLinearized_iff_eq_one`, `Optimization.isConjLinearized_iff_eq_zero`,
  `Optimization.isConjLinearized_unique`.
- **Lower and upper Big-$M$ systems**: `Optimization.SatisfiesLowerBigM`,
  `Optimization.SatisfiesUpperBigM`,
  `Optimization.satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub`,
  `Optimization.satisfiesLowerBigM_iff_eq_one_iff`, `Optimization.not_satisfiesLowerBigM_of_strip`,
  `Optimization.satisfiesLowerBigM_zero_eps_ambiguous`,
  `Optimization.satisfiesUpperBigM_iff_eq_one_iff`, `Optimization.not_satisfiesUpperBigM_of_strip`,
  `Optimization.satisfiesUpperBigM_zero_eps_ambiguous`.
- **Half-open interval indicator and combined Big-$M$ exactness**:
  `Optimization.intervalIndicator`, `Optimization.intervalIndicator_eq_setIndicator`,
  `Optimization.intervalIndicator_add_partition`, `Optimization.SatisfiesIntervalBigM`,
  `Optimization.SatisfiesIntervalBigM.eq_intervalIndicator`,
  `Optimization.satisfiesIntervalBigM_iff_eq_indicators`,
  `Optimization.existsUnique_satisfiesIntervalBigM`, `Optimization.boxBounds_sufficient`,
  `Optimization.upper_boxBound_le_lower_boxBound`.
- **Interval overlap and inevitable containment**: `Optimization.MayOverlap`,
  `Optimization.MustContain`, `Optimization.intervalIndicator_eq_zero_of_not_mayOverlap`,
  `Optimization.mayOverlap_and_lt_iff_exists_intervalIndicator_eq_one`,
  `Optimization.intervalIndicator_eq_one_of_mustContain`,
  `Optimization.mustContain_iff_forall_intervalIndicator_eq_one`,
  `Optimization.MustContain.mayOverlap`.
- **Non-vacuity and sharpness witnesses**: exact Big-$M$ satisfaction across all four regimes,
  fractional Fortet relaxation gap, lower/upper strip infeasibility, `ε = 0` dual-solution
  ambiguity at both endpoints, and positive/negative `MayOverlap` and `MustContain` witnesses.

## References

* Zahed Shahmoradi, Taewoo Lee, *Quantile Inverse Optimization: Improving Stability in Inverse
  Linear Programming*, arXiv:1908.02376 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Binary indicators and Fortet conjunction linearization -/

section BinaryAndConjunction

/-- A real scalar `x` is binary if `x ∈ {0, 1}`. -/
def IsBinary (x : ℝ) : Prop := x = 0 ∨ x = 1

lemma isBinary_def (x : ℝ) : IsBinary x = (x = 0 ∨ x = 1) := rfl

@[simp, grind =]
lemma isBinary_iff (x : ℝ) : IsBinary x ↔ x = 0 ∨ x = 1 := Iff.rfl

lemma isBinary_zero : IsBinary 0 := Or.inl rfl

lemma isBinary_one : IsBinary 1 := Or.inr rfl

lemma isBinary_ite (P : Prop) [Decidable P] : IsBinary (if P then (1 : ℝ) else 0) := by
  split_ifs <;> [exact isBinary_one; exact isBinary_zero]

/-- Every binary scalar is nonnegative. -/
theorem IsBinary.nonneg {x : ℝ} (hx : IsBinary x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every binary scalar is at most `1`. -/
theorem IsBinary.le_one {x : ℝ} (hx : IsBinary x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every binary scalar lies in `[0, 1]`. -/
theorem IsBinary.mem_Icc {x : ℝ} (hx : IsBinary x) : x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.nonneg, hx.le_one⟩

lemma IsBinary.eq_zero_of_ne_one {x : ℝ} (hx : IsBinary x) (h : x ≠ 1) : x = 0 :=
  hx.resolve_right h

lemma IsBinary.eq_one_of_ne_zero {x : ℝ} (hx : IsBinary x) (h : x ≠ 0) : x = 1 :=
  hx.resolve_left h

/-- The complement `1 - x` of a binary scalar `x` is binary. -/
theorem IsBinary.one_sub {x : ℝ} (hx : IsBinary x) : IsBinary (1 - x) := by
  rcases hx with rfl | rfl <;> simp

/-- The product of two binary scalars is binary. -/
theorem IsBinary.mul {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) : IsBinary (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Every binary scalar is idempotent (`x * x = x`). -/
theorem IsBinary.mul_self {x : ℝ} (hx : IsBinary x) : x * x = x := by
  rcases hx with rfl | rfl <;> norm_num

/-- For binary `x, y`, `x * y = 1` if and only if `x = 1 ∧ y = 1`. -/
theorem IsBinary.mul_eq_one_iff {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) :
    x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- For binary `x, y`, `x * y = 0` if and only if `x = 0 ∨ y = 0`. -/
theorem IsBinary.mul_eq_zero_iff {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) :
    x * y = 0 ↔ x = 0 ∨ y = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- Two-inequality Fortet linearization of binary conjunction `γ = α * β`:
`-1 ≤ γ - α - β` and `2 * γ - α - β ≤ 0`. -/
def IsConjLinearized (α β γ : ℝ) : Prop :=
  -1 ≤ γ - α - β ∧ 2 * γ - α - β ≤ 0

lemma isConjLinearized_def (α β γ : ℝ) :
    IsConjLinearized α β γ = (-1 ≤ γ - α - β ∧ 2 * γ - α - β ≤ 0) := rfl

@[simp, grind =]
lemma isConjLinearized_iff (α β γ : ℝ) :
    IsConjLinearized α β γ ↔ -1 ≤ γ - α - β ∧ 2 * γ - α - β ≤ 0 := Iff.rfl

/-- `IsConjLinearized` is symmetric in its first two arguments. -/
theorem isConjLinearized_comm {α β γ : ℝ} :
    IsConjLinearized α β γ ↔ IsConjLinearized β α γ := by
  simp only [isConjLinearized_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The three-inequality Fortet–McCormick system implies `IsConjLinearized α β γ`. -/
theorem isConjLinearized_of_fortet {α β γ : ℝ} (h1 : α + β - 1 ≤ γ) (h2 : γ ≤ α) (h3 : γ ≤ β) :
    IsConjLinearized α β γ :=
  ⟨by linarith, by linarith⟩

/-- On binary triples `(α, β, γ) ∈ {0, 1}³`, `IsConjLinearized α β γ ↔ γ = α * β`. -/
theorem isConjLinearized_iff_eq_mul {α β γ : ℝ}
    (hα : IsBinary α) (hβ : IsBinary β) (hγ : IsBinary γ) :
    IsConjLinearized α β γ ↔ γ = α * β := by
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> rcases hγ with rfl | rfl <;>
    simp only [isConjLinearized_iff] <;> norm_num

/-- On binary triples `(α, β, γ) ∈ {0, 1}³`, `IsConjLinearized α β γ ↔ (γ = 1 ↔ α = 1 ∧ β = 1)`. -/
theorem isConjLinearized_iff_eq_one {α β γ : ℝ}
    (hα : IsBinary α) (hβ : IsBinary β) (hγ : IsBinary γ) :
    IsConjLinearized α β γ ↔ (γ = 1 ↔ α = 1 ∧ β = 1) := by
  rw [isConjLinearized_iff_eq_mul hα hβ hγ]
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> rcases hγ with rfl | rfl <;> norm_num

/-- On binary triples `(α, β, γ) ∈ {0, 1}³`, `IsConjLinearized α β γ ↔ (γ = 0 ↔ α = 0 ∨ β = 0)`. -/
theorem isConjLinearized_iff_eq_zero {α β γ : ℝ}
    (hα : IsBinary α) (hβ : IsBinary β) (hγ : IsBinary γ) :
    IsConjLinearized α β γ ↔ (γ = 0 ↔ α = 0 ∨ β = 0) := by
  rw [isConjLinearized_iff_eq_mul hα hβ hγ]
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> rcases hγ with rfl | rfl <;> norm_num

lemma IsConjLinearized.eq_mul {α β γ : ℝ}
    (hα : IsBinary α) (hβ : IsBinary β) (hγ : IsBinary γ) (h : IsConjLinearized α β γ) :
    γ = α * β :=
  (isConjLinearized_iff_eq_mul hα hβ hγ).mp h

/-- For binary `α, β, γ`, `IsConjLinearized α β γ` implies `γ ≤ α`. -/
theorem IsConjLinearized.le_left {α β γ : ℝ}
    (hα : IsBinary α) (hβ : IsBinary β) (hγ : IsBinary γ) (h : IsConjLinearized α β γ) :
    γ ≤ α := by
  rw [h.eq_mul hα hβ hγ]
  exact mul_le_of_le_one_right hα.nonneg hβ.le_one

/-- For binary `α, β, γ`, `IsConjLinearized α β γ` implies `γ ≤ β`. -/
theorem IsConjLinearized.le_right {α β γ : ℝ}
    (hα : IsBinary α) (hβ : IsBinary β) (hγ : IsBinary γ) (h : IsConjLinearized α β γ) :
    γ ≤ β :=
  (isConjLinearized_comm.mp h).le_left hβ hα hγ

/-- For any binary `α` and `β`, there is a unique binary `γ` satisfying `IsConjLinearized α β γ`. -/
theorem isConjLinearized_unique {α β : ℝ} (hα : IsBinary α) (hβ : IsBinary β) :
    ∃! γ : ℝ, IsBinary γ ∧ IsConjLinearized α β γ :=
  ⟨α * β, ⟨hα.mul hβ, (isConjLinearized_iff_eq_mul hα hβ (hα.mul hβ)).mpr rfl⟩,
    fun _ ⟨hγ, hc⟩ ↦ hc.eq_mul hα hβ hγ⟩

end BinaryAndConjunction

/-! ### Big-$M$ linearizations of lower and upper half-open bounds -/

section LowerAndUpperBigM

/-- Big-$M$ linearization of `a ≤ t` via binary indicator `α`, tolerance `ε`, and constants
`M₁, M₂`: `t - a + ε ≤ M₁ * α` and `a - t ≤ M₂ * (1 - α)`. -/
def SatisfiesLowerBigM (a t ε M₁ M₂ α : ℝ) : Prop :=
  t - a + ε ≤ M₁ * α ∧ a - t ≤ M₂ * (1 - α)

/-- Big-$M$ linearization of `t < b` via binary indicator `β`, tolerance `ε`, and constants
`M₃, M₄`: `b - t ≤ M₃ * β` and `t - b + ε ≤ M₄ * (1 - β)`. -/
def SatisfiesUpperBigM (b t ε M₃ M₄ β : ℝ) : Prop :=
  b - t ≤ M₃ * β ∧ t - b + ε ≤ M₄ * (1 - β)

lemma satisfiesLowerBigM_def (a t ε M₁ M₂ α : ℝ) :
    SatisfiesLowerBigM a t ε M₁ M₂ α = (t - a + ε ≤ M₁ * α ∧ a - t ≤ M₂ * (1 - α)) := rfl

@[simp, grind =]
lemma satisfiesLowerBigM_iff (a t ε M₁ M₂ α : ℝ) :
    SatisfiesLowerBigM a t ε M₁ M₂ α ↔ t - a + ε ≤ M₁ * α ∧ a - t ≤ M₂ * (1 - α) := Iff.rfl

lemma satisfiesUpperBigM_def (b t ε M₃ M₄ β : ℝ) :
    SatisfiesUpperBigM b t ε M₃ M₄ β = (b - t ≤ M₃ * β ∧ t - b + ε ≤ M₄ * (1 - β)) := rfl

@[simp, grind =]
lemma satisfiesUpperBigM_iff (b t ε M₃ M₄ β : ℝ) :
    SatisfiesUpperBigM b t ε M₃ M₄ β ↔ b - t ≤ M₃ * β ∧ t - b + ε ≤ M₄ * (1 - β) := Iff.rfl

/-- Complement duality: the upper Big-$M$ system for `β` encoding `t < b` is equivalent to the
lower Big-$M$ system for `1 - β` encoding `b ≤ t` with swapped constants `(M₄, M₃)`. -/
theorem satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub (b t ε M₃ M₄ β : ℝ) :
    SatisfiesUpperBigM b t ε M₃ M₄ β ↔ SatisfiesLowerBigM b t ε M₄ M₃ (1 - β) := by
  simp only [satisfiesUpperBigM_iff, satisfiesLowerBigM_iff, sub_sub_cancel]
  exact and_comm

/-- Increasing the Big-$M$ constants preserves `SatisfiesLowerBigM` whenever `α ∈ [0, 1]`. -/
theorem SatisfiesLowerBigM.mono_constants {a t ε M₁ M₂ M₁' M₂' α : ℝ}
    (h : SatisfiesLowerBigM a t ε M₁ M₂ α) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h1 : M₁ ≤ M₁') (h2 : M₂ ≤ M₂') :
    SatisfiesLowerBigM a t ε M₁' M₂' α :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right h1 hα0),
    h.2.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hα1))⟩

/-- Increasing the Big-$M$ constants preserves `SatisfiesUpperBigM` whenever `β ∈ [0, 1]`. -/
theorem SatisfiesUpperBigM.mono_constants {b t ε M₃ M₄ M₃' M₄' β : ℝ}
    (h : SatisfiesUpperBigM b t ε M₃ M₄ β) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h3 : M₃ ≤ M₃') (h4 : M₄ ≤ M₄') :
    SatisfiesUpperBigM b t ε M₃' M₄' β :=
  (satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub b t ε M₃' M₄' β).mpr
    (((satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub b t ε M₃ M₄ β).mp h).mono_constants
      (sub_nonneg.mpr hβ1) (by linarith) h4 h3)

lemma satisfiesLowerBigM_one_iff (a t ε M₁ M₂ : ℝ) :
    SatisfiesLowerBigM a t ε M₁ M₂ 1 ↔ t - a + ε ≤ M₁ ∧ a ≤ t := by
  simp only [satisfiesLowerBigM_iff, mul_one, sub_self, mul_zero, sub_nonpos]

lemma satisfiesLowerBigM_zero_iff (a t ε M₁ M₂ : ℝ) :
    SatisfiesLowerBigM a t ε M₁ M₂ 0 ↔ t ≤ a - ε ∧ a - t ≤ M₂ := by
  simp only [satisfiesLowerBigM_iff, mul_zero, sub_zero, mul_one]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma satisfiesUpperBigM_one_iff (b t ε M₃ M₄ : ℝ) :
    SatisfiesUpperBigM b t ε M₃ M₄ 1 ↔ b - t ≤ M₃ ∧ t ≤ b - ε := by
  simp only [satisfiesUpperBigM_iff, mul_one, sub_self, mul_zero]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma satisfiesUpperBigM_zero_iff (b t ε M₃ M₄ : ℝ) :
    SatisfiesUpperBigM b t ε M₃ M₄ 0 ↔ b ≤ t ∧ t - b + ε ≤ M₄ := by
  simp only [satisfiesUpperBigM_iff, mul_zero, sub_zero, mul_one, sub_nonpos]

/-- Unconditional soundness of the lower Big-$M$ system for `ε > 0`: any binary `α` satisfying
`SatisfiesLowerBigM a t ε M₁ M₂ α` must satisfy `α = 1 ↔ a ≤ t`, regardless of `M₁, M₂`. -/
theorem SatisfiesLowerBigM.eq_one_iff_le_of_pos {a t ε M₁ M₂ α : ℝ}
    (hε : 0 < ε) (hα : IsBinary α) (h : SatisfiesLowerBigM a t ε M₁ M₂ α) :
    α = 1 ↔ a ≤ t := by
  rcases hα with rfl | rfl
  · rw [satisfiesLowerBigM_zero_iff] at h
    exact ⟨fun h01 ↦ by norm_num at h01, fun hat ↦ by linarith⟩
  · rw [satisfiesLowerBigM_one_iff] at h
    exact ⟨fun _ ↦ h.2, fun _ ↦ rfl⟩

/-- Unconditional soundness of the lower Big-$M$ system in `0`/`1` indicator form. -/
theorem SatisfiesLowerBigM.eq_ite_of_pos {a t ε M₁ M₂ α : ℝ}
    (hε : 0 < ε) (hα : IsBinary α) (h : SatisfiesLowerBigM a t ε M₁ M₂ α) :
    α = if a ≤ t then 1 else 0 := by
  have hiff := h.eq_one_iff_le_of_pos hε hα
  split_ifs with hat
  · exact hiff.mpr hat
  · exact hα.eq_zero_of_ne_one fun h1 ↦ hat (hiff.mp h1)

/-- Exact equivalence for the lower Big-$M$ system on `ε`-separated pairs: when `0 < ε`,
`t ≤ a - ε ∨ a ≤ t`, `t - a + ε ≤ M₁`, `a - t ≤ M₂`, and `IsBinary α`, the lower Big-$M$
inequalities hold if and only if `α = 1 ↔ a ≤ t`. -/
theorem satisfiesLowerBigM_iff_eq_one_iff {a t ε M₁ M₂ α : ℝ}
    (hε : 0 < ε) (hsep : t ≤ a - ε ∨ a ≤ t)
    (hM₁ : t - a + ε ≤ M₁) (hM₂ : a - t ≤ M₂) (hα : IsBinary α) :
    SatisfiesLowerBigM a t ε M₁ M₂ α ↔ (α = 1 ↔ a ≤ t) := by
  refine ⟨SatisfiesLowerBigM.eq_one_iff_le_of_pos hε hα, fun hiff ↦ ?_⟩
  rcases hα with rfl | rfl
  · rw [satisfiesLowerBigM_zero_iff]
    refine ⟨hsep.resolve_right fun hat ↦ ?_, hM₂⟩
    have h01 := hiff.mpr hat
    norm_num at h01
  · rw [satisfiesLowerBigM_one_iff]
    exact ⟨hM₁, hiff.mp rfl⟩

/-- Existence and uniqueness of a binary solution to `SatisfiesLowerBigM` on `ε`-separated pairs
with valid Big-$M$ constants. -/
theorem existsUnique_satisfiesLowerBigM {a t ε M₁ M₂ : ℝ}
    (hε : 0 < ε) (hsep : t ≤ a - ε ∨ a ≤ t)
    (hM₁ : t - a + ε ≤ M₁) (hM₂ : a - t ≤ M₂) :
    ∃! α : ℝ, IsBinary α ∧ SatisfiesLowerBigM a t ε M₁ M₂ α := by
  refine ⟨if a ≤ t then 1 else 0, ⟨isBinary_ite (a ≤ t), ?_⟩,
    fun _ ⟨hα, hsat⟩ ↦ hsat.eq_ite_of_pos hε hα⟩
  rw [satisfiesLowerBigM_iff_eq_one_iff hε hsep hM₁ hM₂ (isBinary_ite (a ≤ t))]
  split_ifs with hat <;> simp [hat]

/-- Strip infeasibility for `SatisfiesLowerBigM`: whenever `a - ε < t < a` (which automatically
entails `0 < ε`), no binary `α` satisfies `SatisfiesLowerBigM a t ε M₁ M₂ α` for any `M₁, M₂`. -/
theorem not_satisfiesLowerBigM_of_strip {a t ε M₁ M₂ α : ℝ}
    (hstrip : a - ε < t ∧ t < a) (hα : IsBinary α) :
    ¬ SatisfiesLowerBigM a t ε M₁ M₂ α := by
  intro h
  rcases hα with rfl | rfl
  · rw [satisfiesLowerBigM_zero_iff] at h; linarith
  · rw [satisfiesLowerBigM_one_iff] at h; linarith

/-- Boundary ambiguity of `SatisfiesLowerBigM` at `ε = 0`: when `t = a` and `0 ≤ M₁`, `0 ≤ M₂`,
both `α = 0` and `α = 1` satisfy `SatisfiesLowerBigM a a 0 M₁ M₂ α`. -/
theorem satisfiesLowerBigM_zero_eps_ambiguous {a M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    SatisfiesLowerBigM a a 0 M₁ M₂ 0 ∧ SatisfiesLowerBigM a a 0 M₁ M₂ 1 := by
  rw [satisfiesLowerBigM_zero_iff, satisfiesLowerBigM_one_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩⟩

/-- Unconditional soundness of the upper Big-$M$ system for `ε > 0`: any binary `β` satisfying
`SatisfiesUpperBigM b t ε M₃ M₄ β` must satisfy `β = 1 ↔ t < b`, regardless of `M₃, M₄`. -/
theorem SatisfiesUpperBigM.eq_one_iff_lt_of_pos {b t ε M₃ M₄ β : ℝ}
    (hε : 0 < ε) (hβ : IsBinary β) (h : SatisfiesUpperBigM b t ε M₃ M₄ β) :
    β = 1 ↔ t < b := by
  have hiff := ((satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub b t ε M₃ M₄ β).mp h)
    |>.eq_one_iff_le_of_pos hε hβ.one_sub
  rcases hβ with rfl | rfl
  · exact ⟨fun h01 ↦ by norm_num at h01,
      fun htb ↦ by have hbt : b ≤ t := hiff.mp (by norm_num); linarith⟩
  · refine ⟨fun _ ↦ by_contra fun hntb ↦ ?_, fun _ ↦ rfl⟩
    have h01 : (1 : ℝ) - 1 = 1 := hiff.mpr (not_lt.mp hntb)
    norm_num at h01

/-- Unconditional soundness of the upper Big-$M$ system in `0`/`1` indicator form. -/
theorem SatisfiesUpperBigM.eq_ite_of_pos {b t ε M₃ M₄ β : ℝ}
    (hε : 0 < ε) (hβ : IsBinary β) (h : SatisfiesUpperBigM b t ε M₃ M₄ β) :
    β = if t < b then 1 else 0 := by
  have hiff := h.eq_one_iff_lt_of_pos hε hβ
  split_ifs with htb
  · exact hiff.mpr htb
  · exact hβ.eq_zero_of_ne_one fun h1 ↦ htb (hiff.mp h1)

/-- Exact equivalence for the upper Big-$M$ system on `ε`-separated pairs: when `0 < ε`,
`t ≤ b - ε ∨ b ≤ t`, `b - t ≤ M₃`, `t - b + ε ≤ M₄`, and `IsBinary β`, the upper Big-$M$
inequalities hold if and only if `β = 1 ↔ t < b`. -/
theorem satisfiesUpperBigM_iff_eq_one_iff {b t ε M₃ M₄ β : ℝ}
    (hε : 0 < ε) (hsep : t ≤ b - ε ∨ b ≤ t)
    (hM₃ : b - t ≤ M₃) (hM₄ : t - b + ε ≤ M₄) (hβ : IsBinary β) :
    SatisfiesUpperBigM b t ε M₃ M₄ β ↔ (β = 1 ↔ t < b) := by
  rw [satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub,
    satisfiesLowerBigM_iff_eq_one_iff hε hsep hM₄ hM₃ hβ.one_sub]
  rcases hβ with rfl | rfl <;> simp [not_lt, not_le]

/-- Existence and uniqueness of a binary solution to `SatisfiesUpperBigM` on `ε`-separated pairs
with valid Big-$M$ constants. -/
theorem existsUnique_satisfiesUpperBigM {b t ε M₃ M₄ : ℝ}
    (hε : 0 < ε) (hsep : t ≤ b - ε ∨ b ≤ t)
    (hM₃ : b - t ≤ M₃) (hM₄ : t - b + ε ≤ M₄) :
    ∃! β : ℝ, IsBinary β ∧ SatisfiesUpperBigM b t ε M₃ M₄ β := by
  refine ⟨if t < b then 1 else 0, ⟨isBinary_ite (t < b), ?_⟩,
    fun _ ⟨hβ, hsat⟩ ↦ hsat.eq_ite_of_pos hε hβ⟩
  rw [satisfiesUpperBigM_iff_eq_one_iff hε hsep hM₃ hM₄ (isBinary_ite (t < b))]
  split_ifs with htb <;> simp [htb]

/-- Strip infeasibility for `SatisfiesUpperBigM`: whenever `b - ε < t < b` (which automatically
entails `0 < ε`), no binary `β` satisfies `SatisfiesUpperBigM b t ε M₃ M₄ β` for any `M₃, M₄`. -/
theorem not_satisfiesUpperBigM_of_strip {b t ε M₃ M₄ β : ℝ}
    (hstrip : b - ε < t ∧ t < b) (hβ : IsBinary β) :
    ¬ SatisfiesUpperBigM b t ε M₃ M₄ β := by
  rw [satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub]
  exact not_satisfiesLowerBigM_of_strip hstrip hβ.one_sub

/-- Boundary ambiguity of `SatisfiesUpperBigM` at `ε = 0`: when `t = b` and `0 ≤ M₃`, `0 ≤ M₄`,
both `β = 0` and `β = 1` satisfy `SatisfiesUpperBigM b b 0 M₃ M₄ β`. -/
theorem satisfiesUpperBigM_zero_eps_ambiguous {b M₃ M₄ : ℝ} (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) :
    SatisfiesUpperBigM b b 0 M₃ M₄ 0 ∧ SatisfiesUpperBigM b b 0 M₃ M₄ 1 := by
  rw [satisfiesUpperBigM_zero_iff, satisfiesUpperBigM_one_iff]
  exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end LowerAndUpperBigM

/-! ### Half-open interval indicator and combined Big-$M$ exactness -/

section IntervalIndicator

/-- Indicator function of `[a, b)`, evaluating to `1` if `a ≤ t < b` and `0` otherwise. -/
noncomputable def intervalIndicator (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t < b then 1 else 0

lemma intervalIndicator_def (a b t : ℝ) :
    intervalIndicator a b t = if a ≤ t ∧ t < b then 1 else 0 := rfl

/-- `intervalIndicator a b` agrees pointwise with Mathlib's `Set.indicator (Set.Ico a b) 1`. -/
theorem intervalIndicator_eq_setIndicator (a b t : ℝ) :
    intervalIndicator a b t = Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) t := by
  rw [intervalIndicator_def, Set.indicator]
  split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1 h2; exact absurd h2 h1; rfl]

@[simp, grind =]
lemma intervalIndicator_eq_one_iff (a b t : ℝ) :
    intervalIndicator a b t = 1 ↔ a ≤ t ∧ t < b := by
  rw [intervalIndicator_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
lemma intervalIndicator_eq_zero_iff (a b t : ℝ) :
    intervalIndicator a b t = 0 ↔ t < a ∨ b ≤ t := by
  rw [intervalIndicator_def]
  split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hor ↦ by rcases hor with hta | hbt <;> linarith⟩
  · refine ⟨fun _ ↦ by_contra fun hnor ↦ ?_, fun _ ↦ rfl⟩
    push Not at hnor
    exact h hnor

/-- `intervalIndicator a b t` is always binary (`0` or `1`). -/
theorem isBinary_intervalIndicator (a b t : ℝ) : IsBinary (intervalIndicator a b t) :=
  isBinary_ite (a ≤ t ∧ t < b)

lemma intervalIndicator_nonneg (a b t : ℝ) : 0 ≤ intervalIndicator a b t :=
  (isBinary_intervalIndicator a b t).nonneg

lemma intervalIndicator_le_one (a b t : ℝ) : intervalIndicator a b t ≤ 1 :=
  (isBinary_intervalIndicator a b t).le_one

lemma intervalIndicator_of_le_of_lt {a b t : ℝ} (ha : a ≤ t) (hb : t < b) :
    intervalIndicator a b t = 1 :=
  (intervalIndicator_eq_one_iff a b t).mpr ⟨ha, hb⟩

lemma intervalIndicator_of_lt {a b t : ℝ} (ha : t < a) : intervalIndicator a b t = 0 :=
  (intervalIndicator_eq_zero_iff a b t).mpr (Or.inl ha)

lemma intervalIndicator_of_ge {a b t : ℝ} (hb : b ≤ t) : intervalIndicator a b t = 0 :=
  (intervalIndicator_eq_zero_iff a b t).mpr (Or.inr hb)

/-- If `b ≤ a`, the half-open interval `[a, b)` is empty and its indicator vanishes identically. -/
theorem intervalIndicator_of_le_empty {a b : ℝ} (hba : b ≤ a) (t : ℝ) :
    intervalIndicator a b t = 0 := by
  rw [intervalIndicator_eq_zero_iff]
  exact (lt_or_ge t a).imp id hba.trans

/-- Product factorization of the half-open interval indicator into lower and upper indicators. -/
theorem intervalIndicator_eq_mul (a b t : ℝ) :
    intervalIndicator a b t = (if a ≤ t then 1 else 0) * (if t < b then 1 else 0) := by
  rw [intervalIndicator_def]; split_ifs <;> simp_all

/-- Monotonicity of `intervalIndicator` under interval inclusion `[a₁, b₁) ⊆ [a₂, b₂)`. -/
theorem intervalIndicator_mono_interval {a₁ b₁ a₂ b₂ t : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    intervalIndicator a₁ b₁ t ≤ intervalIndicator a₂ b₂ t := by
  rw [intervalIndicator_def, intervalIndicator_def]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨ha.trans h1.1, h1.2.trans_le hb⟩ h2
  · exact zero_le_one
  · exact le_rfl

/-- Disjoint additivity of half-open interval indicators over `[a, c) ⊔ [c, b) = [a, b)`. -/
theorem intervalIndicator_add_partition {a c b t : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    intervalIndicator a c t + intervalIndicator c b t = intervalIndicator a b t := by
  rcases lt_or_ge t c with htc | hct
  · rw [intervalIndicator_of_lt htc, add_zero, intervalIndicator_def, intervalIndicator_def]
    simp [htc, lt_of_lt_of_le htc hcb]
  · rw [intervalIndicator_of_ge hct, zero_add, intervalIndicator_def, intervalIndicator_def]
    simp [hct, le_trans hac hct]

/-- Combined Big-$M$ + Fortet linearization system encoding `γ = intervalIndicator a b t` via
binary indicators `α` (for `a ≤ t`), `β` (for `t < b`), and `γ` (for `a ≤ t ∧ t < b`). -/
def SatisfiesIntervalBigM (a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ) : Prop :=
  IsBinary α ∧ IsBinary β ∧ IsBinary γ ∧
    SatisfiesLowerBigM a t ε M₁ M₂ α ∧
    SatisfiesUpperBigM b t ε M₃ M₄ β ∧
    IsConjLinearized α β γ

lemma satisfiesIntervalBigM_def (a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ) :
    SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ =
      (IsBinary α ∧ IsBinary β ∧ IsBinary γ ∧
        SatisfiesLowerBigM a t ε M₁ M₂ α ∧
        SatisfiesUpperBigM b t ε M₃ M₄ β ∧
        IsConjLinearized α β γ) := rfl

@[simp, grind =]
lemma satisfiesIntervalBigM_iff (a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ) :
    SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ ↔
      IsBinary α ∧ IsBinary β ∧ IsBinary γ ∧
        SatisfiesLowerBigM a t ε M₁ M₂ α ∧
        SatisfiesUpperBigM b t ε M₃ M₄ β ∧
        IsConjLinearized α β γ := Iff.rfl

/-- Unconditional soundness of the combined Big-$M$ system for `ε > 0`: any feasible `(α, β, γ)`
equals `(if a ≤ t then 1 else 0, if t < b then 1 else 0, intervalIndicator a b t)`. -/
theorem SatisfiesIntervalBigM.eq_indicators {a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hε : 0 < ε) (h : SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ) :
    α = (if a ≤ t then 1 else 0) ∧
      β = (if t < b then 1 else 0) ∧
      γ = intervalIndicator a b t := by
  rcases h with ⟨hα, hβ, hγ, hL, hU, hC⟩
  have hαeq := hL.eq_ite_of_pos hε hα
  have hβeq := hU.eq_ite_of_pos hε hβ
  exact ⟨hαeq, hβeq, by rw [hC.eq_mul hα hβ hγ, hαeq, hβeq, intervalIndicator_eq_mul]⟩

/-- Unconditional soundness of the combined Big-$M$ system for `ε > 0`: every feasible triple
`(α, β, γ)` satisfies `γ = intervalIndicator a b t`. -/
theorem SatisfiesIntervalBigM.eq_intervalIndicator {a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hε : 0 < ε) (h : SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ) :
    γ = intervalIndicator a b t :=
  (h.eq_indicators hε).2.2

/-- Exact characterization of `SatisfiesIntervalBigM` under `0 < ε`, `ε`-separation at both
endpoints, and valid Big-$M$ constants. -/
theorem satisfiesIntervalBigM_iff_eq_indicators {a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hε : 0 < ε) (hsepA : t ≤ a - ε ∨ a ≤ t) (hsepB : t ≤ b - ε ∨ b ≤ t)
    (hM₁ : t - a + ε ≤ M₁) (hM₂ : a - t ≤ M₂) (hM₃ : b - t ≤ M₃) (hM₄ : t - b + ε ≤ M₄) :
    SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ ↔
      α = (if a ≤ t then 1 else 0) ∧
        β = (if t < b then 1 else 0) ∧
        γ = intervalIndicator a b t := by
  refine ⟨SatisfiesIntervalBigM.eq_indicators hε, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  refine ⟨isBinary_ite (a ≤ t), isBinary_ite (t < b), isBinary_intervalIndicator a b t, ?_, ?_, ?_⟩
  · rw [satisfiesLowerBigM_iff_eq_one_iff hε hsepA hM₁ hM₂ (isBinary_ite (a ≤ t))]
    split_ifs with hat <;> simp [hat]
  · rw [satisfiesUpperBigM_iff_eq_one_iff hε hsepB hM₃ hM₄ (isBinary_ite (t < b))]
    split_ifs with htb <;> simp [htb]
  · rw [isConjLinearized_iff_eq_mul (isBinary_ite (a ≤ t)) (isBinary_ite (t < b))
      (isBinary_intervalIndicator a b t)]
    exact intervalIndicator_eq_mul a b t

/-- Main Interval-Indicator Exactness Theorem (existence and uniqueness): under `0 < ε`,
`ε`-separation at both endpoints `a` and `b`, and valid Big-$M$ constants `M₁, M₂, M₃, M₄`, there
exists a unique triple `(α, β, γ) : ℝ × ℝ × ℝ` satisfying `SatisfiesIntervalBigM`, and its third
coordinate equals `intervalIndicator a b t`. -/
theorem existsUnique_satisfiesIntervalBigM {a b t ε M₁ M₂ M₃ M₄ : ℝ}
    (hε : 0 < ε) (hsepA : t ≤ a - ε ∨ a ≤ t) (hsepB : t ≤ b - ε ∨ b ≤ t)
    (hM₁ : t - a + ε ≤ M₁) (hM₂ : a - t ≤ M₂) (hM₃ : b - t ≤ M₃) (hM₄ : t - b + ε ≤ M₄) :
    ∃! p : ℝ × ℝ × ℝ, SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ p.1 p.2.1 p.2.2 := by
  refine ⟨(if a ≤ t then 1 else 0, if t < b then 1 else 0, intervalIndicator a b t),
    (satisfiesIntervalBigM_iff_eq_indicators hε hsepA hsepB hM₁ hM₂ hM₃ hM₄).mpr ⟨rfl, rfl, rfl⟩,
    ?_⟩
  rintro ⟨α, β, γ⟩ hsat
  rcases (satisfiesIntervalBigM_iff_eq_indicators hε hsepA hsepB hM₁ hM₂ hM₃ hM₄).mp hsat with
    ⟨rfl, rfl, rfl⟩
  rfl

/-- Lower-strip infeasibility for the combined system: if `a - ε < t < a`, no triple `(α, β, γ)`
satisfies `SatisfiesIntervalBigM`. -/
theorem not_satisfiesIntervalBigM_of_lower_strip {a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hstrip : a - ε < t ∧ t < a) :
    ¬ SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ :=
  fun h ↦ not_satisfiesLowerBigM_of_strip hstrip h.1 h.2.2.2.1

/-- Upper-strip infeasibility for the combined system: if `b - ε < t < b`, no triple `(α, β, γ)`
satisfies `SatisfiesIntervalBigM`. -/
theorem not_satisfiesIntervalBigM_of_upper_strip {a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hstrip : b - ε < t ∧ t < b) :
    ¬ SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ :=
  fun h ↦ not_satisfiesUpperBigM_of_strip hstrip h.2.1 h.2.2.2.2.1

/-- Box-bound sufficiency: if `a ∈ [aLo, aHi]`, `b ∈ [bLo, bHi]`, and `t ∈ [tLo, tHi]`, then
`M₁ ≥ tHi - aLo + ε`, `M₂ ≥ aHi - tLo`, `M₃ ≥ bHi - tLo`, and `M₄ ≥ tHi - bLo + ε` guarantee all
four pointwise Big-$M$ validity inequalities. -/
theorem boxBounds_sufficient {a aLo aHi b bLo bHi t tLo tHi ε M₁ M₂ M₃ M₄ : ℝ}
    (haLo : aLo ≤ a) (haHi : a ≤ aHi) (hbLo : bLo ≤ b) (hbHi : b ≤ bHi)
    (htLo : tLo ≤ t) (htHi : t ≤ tHi)
    (hM₁ : tHi - aLo + ε ≤ M₁) (hM₂ : aHi - tLo ≤ M₂)
    (hM₃ : bHi - tLo ≤ M₃) (hM₄ : tHi - bLo + ε ≤ M₄) :
    t - a + ε ≤ M₁ ∧ a - t ≤ M₂ ∧ b - t ≤ M₃ ∧ t - b + ε ≤ M₄ :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- When `aLo ≤ bLo`, the threshold `tHi - aLo + ε` for `M₁` dominates `tHi - bLo + ε` for `M₄`. -/
theorem upper_boxBound_le_lower_boxBound {aLo bLo tHi ε : ℝ} (h : aLo ≤ bLo) :
    tHi - bLo + ε ≤ tHi - aLo + ε := by
  linarith

/-- Combined existence and uniqueness under box bounds on `a`, `b`, and `t`. -/
theorem existsUnique_satisfiesIntervalBigM_of_boxBounds
    {a aLo aHi b bLo bHi t tLo tHi ε M₁ M₂ M₃ M₄ : ℝ}
    (hε : 0 < ε) (hsepA : t ≤ a - ε ∨ a ≤ t) (hsepB : t ≤ b - ε ∨ b ≤ t)
    (haLo : aLo ≤ a) (haHi : a ≤ aHi) (hbLo : bLo ≤ b) (hbHi : b ≤ bHi)
    (htLo : tLo ≤ t) (htHi : t ≤ tHi)
    (hM₁ : tHi - aLo + ε ≤ M₁) (hM₂ : aHi - tLo ≤ M₂)
    (hM₃ : bHi - tLo ≤ M₃) (hM₄ : tHi - bLo + ε ≤ M₄) :
    ∃! p : ℝ × ℝ × ℝ, SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ p.1 p.2.1 p.2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    boxBounds_sufficient haLo haHi hbLo hbHi htLo htHi hM₁ hM₂ hM₃ hM₄
  exact existsUnique_satisfiesIntervalBigM hε hsepA hsepB h1 h2 h3 h4

end IntervalIndicator

/-! ### Interval conflict and inevitable-conflict predicates -/

section ConflictCriteria

/-- Potential-overlap predicate between `[eLo, eHi]` and a half-open interval `[a, b)` with
`a ≥ aLo` and `b ≤ bHi`: `eLo < bHi ∧ aLo ≤ eHi`. -/
def MayOverlap (eLo eHi aLo bHi : ℝ) : Prop :=
  eLo < bHi ∧ aLo ≤ eHi

/-- Inevitable-containment predicate guaranteeing `[eLo, eHi] ⊆ [a, b)` for every `a ≤ aHi` and
`b ≥ bLo`: `aHi ≤ eLo ∧ eHi < bLo`. -/
def MustContain (eLo eHi aHi bLo : ℝ) : Prop :=
  aHi ≤ eLo ∧ eHi < bLo

lemma mayOverlap_def (eLo eHi aLo bHi : ℝ) :
    MayOverlap eLo eHi aLo bHi = (eLo < bHi ∧ aLo ≤ eHi) := rfl

@[simp, grind =]
lemma mayOverlap_iff (eLo eHi aLo bHi : ℝ) :
    MayOverlap eLo eHi aLo bHi ↔ eLo < bHi ∧ aLo ≤ eHi := Iff.rfl

lemma mustContain_def (eLo eHi aHi bLo : ℝ) :
    MustContain eLo eHi aHi bLo = (aHi ≤ eLo ∧ eHi < bLo) := rfl

@[simp, grind =]
lemma mustContain_iff (eLo eHi aHi bLo : ℝ) :
    MustContain eLo eHi aHi bLo ↔ aHi ≤ eLo ∧ eHi < bLo := Iff.rfl

/-- If `MayOverlap eLo eHi aLo bHi` fails, `[eLo, eHi]` and `[a, b)` are disjoint whenever
`aLo ≤ a` and `b ≤ bHi`. -/
theorem disjoint_Icc_Ico_of_not_mayOverlap {eLo eHi aLo bHi a b : ℝ}
    (h : ¬ MayOverlap eLo eHi aLo bHi) (haLo : aLo ≤ a) (hbHi : b ≤ bHi) :
    Disjoint (Set.Icc eLo eHi) (Set.Ico a b) :=
  Set.disjoint_left.mpr fun _ htE htI ↦
    h ⟨lt_of_le_of_lt htE.1 (lt_of_lt_of_le htI.2 hbHi), le_trans haLo (le_trans htI.1 htE.2)⟩

/-- Conflict elimination: if `¬ MayOverlap eLo eHi aLo bHi`, then `intervalIndicator a b t = 0`
for every `t ∈ [eLo, eHi]`, `a ≥ aLo`, and `b ≤ bHi`. -/
theorem intervalIndicator_eq_zero_of_not_mayOverlap {eLo eHi aLo bHi a b t : ℝ}
    (h : ¬ MayOverlap eLo eHi aLo bHi)
    (htLo : eLo ≤ t) (htHi : t ≤ eHi) (haLo : aLo ≤ a) (hbHi : b ≤ bHi) :
    intervalIndicator a b t = 0 := by
  rw [intervalIndicator_eq_zero_iff]
  by_contra hmem
  push Not at hmem
  exact Set.disjoint_left.mp (disjoint_Icc_Ico_of_not_mayOverlap h haLo hbHi) ⟨htLo, htHi⟩ hmem

/-- Big-$M$ conflict elimination: if `¬ MayOverlap eLo eHi aLo bHi` and `0 < ε`, then every
feasible Big-$M$ triple `(α, β, γ)` has `γ = 0`. -/
theorem SatisfiesIntervalBigM.eq_zero_of_not_mayOverlap
    {eLo eHi aLo bHi a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hε : 0 < ε) (h : ¬ MayOverlap eLo eHi aLo bHi)
    (htLo : eLo ≤ t) (htHi : t ≤ eHi) (haLo : aLo ≤ a) (hbHi : b ≤ bHi)
    (hsat : SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ) :
    γ = 0 := by
  rw [hsat.eq_intervalIndicator hε,
    intervalIndicator_eq_zero_of_not_mayOverlap h htLo htHi haLo hbHi]

/-- Sharpness of `MayOverlap`: for nonempty boxes `[eLo, eHi]`, `[aLo, aHi]`, `[bLo, bHi]`, there
exist `a ∈ [aLo, aHi]`, `b ∈ [bLo, bHi]`, and `t ∈ [eLo, eHi]` with `intervalIndicator a b t = 1`
if and only if `MayOverlap eLo eHi aLo bHi ∧ aLo < bHi`. -/
theorem mayOverlap_and_lt_iff_exists_intervalIndicator_eq_one
    {eLo eHi aLo aHi bLo bHi : ℝ} (he : eLo ≤ eHi) (ha : aLo ≤ aHi) (hb : bLo ≤ bHi) :
    (MayOverlap eLo eHi aLo bHi ∧ aLo < bHi) ↔
      ∃ a ∈ Set.Icc aLo aHi, ∃ b ∈ Set.Icc bLo bHi, ∃ t ∈ Set.Icc eLo eHi,
        intervalIndicator a b t = 1 := by
  constructor
  · rintro ⟨⟨heLo_bHi, haLo_eHi⟩, haLo_bHi⟩
    exact ⟨aLo, ⟨le_rfl, ha⟩, bHi, ⟨hb, le_rfl⟩, max eLo aLo,
      ⟨le_max_left _ _, max_le he haLo_eHi⟩,
      intervalIndicator_of_le_of_lt (le_max_right _ _) (max_lt heLo_bHi haLo_bHi)⟩
  · rintro ⟨a, haI, b, hbI, t, htI, hind⟩
    obtain ⟨hat, htb⟩ := (intervalIndicator_eq_one_iff a b t).mp hind
    exact ⟨⟨by linarith [htI.1, hbI.2], by linarith [haI.1, htI.2]⟩, by linarith [haI.1, hbI.2]⟩

/-- If `MustContain eLo eHi aHi bLo` holds, `[eLo, eHi] ⊆ [a, b)` whenever `a ≤ aHi`, `bLo ≤ b`. -/
theorem Icc_subset_Ico_of_mustContain {eLo eHi aHi bLo a b : ℝ}
    (h : MustContain eLo eHi aHi bLo) (haHi : a ≤ aHi) (hbLo : bLo ≤ b) :
    Set.Icc eLo eHi ⊆ Set.Ico a b :=
  fun _ ht ↦ ⟨le_trans haHi (le_trans h.1 ht.1), lt_of_le_of_lt ht.2 (lt_of_lt_of_le h.2 hbLo)⟩

/-- Inevitable conflict: if `MustContain eLo eHi aHi bLo`, then `intervalIndicator a b t = 1`
for every `t ∈ [eLo, eHi]`, `a ≤ aHi`, and `b ≥ bLo`. -/
theorem intervalIndicator_eq_one_of_mustContain {eLo eHi aHi bLo a b t : ℝ}
    (h : MustContain eLo eHi aHi bLo)
    (htLo : eLo ≤ t) (htHi : t ≤ eHi) (haHi : a ≤ aHi) (hbLo : bLo ≤ b) :
    intervalIndicator a b t = 1 := by
  have hmem := Icc_subset_Ico_of_mustContain h haHi hbLo ⟨htLo, htHi⟩
  exact intervalIndicator_of_le_of_lt hmem.1 hmem.2

/-- Big-$M$ inevitable conflict: if `MustContain eLo eHi aHi bLo` and `0 < ε`, then every
feasible Big-$M$ triple `(α, β, γ)` has `γ = 1`. -/
theorem SatisfiesIntervalBigM.eq_one_of_mustContain
    {eLo eHi aHi bLo a b t ε M₁ M₂ M₃ M₄ α β γ : ℝ}
    (hε : 0 < ε) (h : MustContain eLo eHi aHi bLo)
    (htLo : eLo ≤ t) (htHi : t ≤ eHi) (haHi : a ≤ aHi) (hbLo : bLo ≤ b)
    (hsat : SatisfiesIntervalBigM a b t ε M₁ M₂ M₃ M₄ α β γ) :
    γ = 1 := by
  rw [hsat.eq_intervalIndicator hε,
    intervalIndicator_eq_one_of_mustContain h htLo htHi haHi hbLo]

/-- Exact characterization of `MustContain`: for nonempty boxes `[eLo, eHi]`, `[aLo, aHi]`,
`[bLo, bHi]`, `MustContain eLo eHi aHi bLo` holds if and only if `intervalIndicator a b t = 1`
for all `a ∈ [aLo, aHi]`, `b ∈ [bLo, bHi]`, and `t ∈ [eLo, eHi]`. -/
theorem mustContain_iff_forall_intervalIndicator_eq_one
    {eLo eHi aLo aHi bLo bHi : ℝ} (he : eLo ≤ eHi) (ha : aLo ≤ aHi) (hb : bLo ≤ bHi) :
    MustContain eLo eHi aHi bLo ↔
      ∀ a ∈ Set.Icc aLo aHi, ∀ b ∈ Set.Icc bLo bHi, ∀ t ∈ Set.Icc eLo eHi,
        intervalIndicator a b t = 1 := by
  refine ⟨fun h _ haI _ hbI _ htI ↦
    intervalIndicator_eq_one_of_mustContain h htI.1 htI.2 haI.2 hbI.1, fun hall ↦ ?_⟩
  have hLo := (intervalIndicator_eq_one_iff aHi bLo eLo).mp
    (hall aHi ⟨ha, le_rfl⟩ bLo ⟨le_rfl, hb⟩ eLo ⟨le_rfl, he⟩)
  have hHi := (intervalIndicator_eq_one_iff aHi bLo eHi).mp
    (hall aHi ⟨ha, le_rfl⟩ bLo ⟨le_rfl, hb⟩ eHi ⟨he, le_rfl⟩)
  exact ⟨hLo.1, hHi.2⟩

/-- Inevitable containment implies potential overlap whenever all three boxes are nonempty. -/
theorem MustContain.mayOverlap {eLo eHi aLo aHi bLo bHi : ℝ}
    (he : eLo ≤ eHi) (ha : aLo ≤ aHi) (hb : bLo ≤ bHi) (h : MustContain eLo eHi aHi bLo) :
    MayOverlap eLo eHi aLo bHi :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

end ConflictCriteria

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and negative witnesses for `IsBinary` and `IsConjLinearized`, including the
fractional relaxation gap witness `(1, 0, 1 / 2)` where `1 / 2 > 0`. -/
theorem binary_and_conj_witnesses :
    ¬ IsBinary (1 / 2 : ℝ) ∧ IsConjLinearized 1 1 1 ∧ ¬ IsConjLinearized 1 1 0 ∧
      IsConjLinearized 1 0 (1 / 2) := by
  simp only [isBinary_iff, isConjLinearized_iff]
  norm_num

/-- Concrete Big-$M$ satisfaction witnesses across all four regimes of `[2, 5)` with `ε = 1 / 2`
and `M = 5`: interior (`t = 3`), included left boundary (`t = 2`), excluded right boundary
(`t = 5`), and exterior (`t = 1`). -/
theorem satisfiesIntervalBigM_exact_witnesses :
    (SatisfiesIntervalBigM 2 5 3 (1 / 2) 5 5 5 5 1 1 1 ∧ intervalIndicator 2 5 3 = 1) ∧
    (SatisfiesIntervalBigM 2 5 2 (1 / 2) 5 5 5 5 1 1 1 ∧ intervalIndicator 2 5 2 = 1) ∧
    (SatisfiesIntervalBigM 2 5 5 (1 / 2) 5 5 5 5 1 0 0 ∧ intervalIndicator 2 5 5 = 0) ∧
    (SatisfiesIntervalBigM 2 5 1 (1 / 2) 5 5 5 5 0 1 0 ∧ intervalIndicator 2 5 1 = 0) := by
  simp only [satisfiesIntervalBigM_iff, isBinary_iff, satisfiesLowerBigM_iff,
    satisfiesUpperBigM_iff, isConjLinearized_iff, intervalIndicator_eq_one_iff,
    intervalIndicator_eq_zero_iff]
  norm_num

/-- Concrete lower-strip infeasibility witness: at `t = 7 / 4 ∈ (2 - 1 / 2, 2)`, no triple
`(α, β, γ)` satisfies `SatisfiesIntervalBigM 2 5 (7 / 4) (1 / 2) M₁ M₂ M₃ M₄ α β γ`. -/
theorem not_satisfiesIntervalBigM_lower_strip_witness (M₁ M₂ M₃ M₄ α β γ : ℝ) :
    ¬ SatisfiesIntervalBigM 2 5 (7 / 4) (1 / 2) M₁ M₂ M₃ M₄ α β γ :=
  not_satisfiesIntervalBigM_of_lower_strip ⟨by norm_num, by norm_num⟩

/-- Concrete upper-strip infeasibility witness: at `t = 19 / 4 ∈ (5 - 1 / 2, 5)`, no triple
`(α, β, γ)` satisfies `SatisfiesIntervalBigM 2 5 (19 / 4) (1 / 2) M₁ M₂ M₃ M₄ α β γ`. -/
theorem not_satisfiesIntervalBigM_upper_strip_witness (M₁ M₂ M₃ M₄ α β γ : ℝ) :
    ¬ SatisfiesIntervalBigM 2 5 (19 / 4) (1 / 2) M₁ M₂ M₃ M₄ α β γ :=
  not_satisfiesIntervalBigM_of_upper_strip ⟨by norm_num, by norm_num⟩

/-- Concrete `ε = 0` dual-solution ambiguity witnesses at both endpoints of `[2, 5)`: at `t = 2`
both `(0, 1, 0)` and `(1, 1, 1)` are feasible, and at `t = 5` both `(1, 0, 0)` and `(1, 1, 1)` are
feasible, showing that `0 < ε` is strictly necessary for exactness. -/
theorem satisfiesIntervalBigM_zero_eps_ambiguous_witnesses :
    (SatisfiesIntervalBigM 2 5 2 0 5 5 5 5 0 1 0 ∧
      SatisfiesIntervalBigM 2 5 2 0 5 5 5 5 1 1 1) ∧
    (SatisfiesIntervalBigM 2 5 5 0 5 5 5 5 1 0 0 ∧
      SatisfiesIntervalBigM 2 5 5 0 5 5 5 5 1 1 1) := by
  simp only [satisfiesIntervalBigM_iff, isBinary_iff, satisfiesLowerBigM_iff,
    satisfiesUpperBigM_iff, isConjLinearized_iff]
  norm_num

/-- Positive and negative witnesses for `MayOverlap` and `MustContain`. -/
theorem mayOverlap_and_mustContain_witnesses :
    MayOverlap 1 4 3 6 ∧ ¬ MayOverlap 1 2 3 6 ∧
      MustContain 3 4 2 5 ∧ ¬ MustContain 1 4 2 5 := by
  simp only [mayOverlap_iff, mustContain_iff]
  norm_num

end Witnesses

end Optimization
