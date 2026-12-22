module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Equitable

import Mathlib.Tactic.Linarith

/-!
# Discrete Convex Separable Equipartition and Robin Hood Transfer Optimality

Discrete convex separable minimization on natural-number tuples under a fixed sum constraint,
Pigou–Dalton / Robin Hood transfers, balanced equipartitions, and Turán's binomial formula:

1. **Discrete convexity and Robin Hood transfers (`IsDiscreteConvexNat`,
   `IsStrictDiscreteConvexNat`, `IsDiscreteConvexNatFrom`, `IsStrictDiscreteConvexNatFrom`)**:
   monotone / strictly monotone forward differences `k ↦ φ (k + 1) - φ k`, the transfer inequality
   `φ (a + 1) + φ (b - 1) ≤ φ a + φ b` (resp. `<`) for `m₀ ≤ a` and `a + 2 ≤ b`, and bridges from
   real `ConvexOn` / `StrictConvexOn` on `Set.Ici (m₀ : ℝ)` and `Set.univ`.
2. **Balanced integer equipartitions (`IsBalancedOn`, `canonicalEquipartition`)**: unit-gap balance
   `∀ i ∈ s, ∀ j ∈ s, d i ≤ d j + 1`, equivalence with `|(d i : ℤ) - (d j : ℤ)| ≤ 1` and
   `Set.EquitableOn`, quotient-remainder value and fiber-count formulas (`b % a` entries `b / a + 1`
   and `a - b % a` entries `b / a`), `1 ≤ d i` when `a ≤ b`, and `canonicalEquipartition a b`.
3. **Closed-form value, forward difference, and global optimality (`equipartitionCost`,
   `binomTwoReal`)**: balanced evaluation `∑ i ∈ s, φ (d i) = equipartitionCost φ a b`, forward
   difference `equipartitionCost φ a (b + 1) - equipartitionCost φ a b = φ (b / a + 1) - φ (b / a)`,
   inherited discrete convexity in `b`, global optimality and strict-convexity uniqueness of
   balanced minimizers (unconditional and `From m₀` / `From 1`), and Turán's `binomTwoReal` formula.
4. **Concrete non-vacuity and sharpness witnesses**: `(a, b) = (3, 8)` on `Fin 3`, affine
   non-uniqueness, concave maximization reversal, and `From 1` vs unconditional separation.

## Main declarations

- `Optimization.IsDiscreteConvexNat`, `Optimization.IsStrictDiscreteConvexNat`,
  `Optimization.IsDiscreteConvexNatFrom`, `Optimization.IsStrictDiscreteConvexNatFrom`,
  `Optimization.IsDiscreteConvexNatFrom.robinHood_le`,
  `Optimization.IsStrictDiscreteConvexNatFrom.robinHood_lt`,
  `Optimization.IsDiscreteConvexNat.robinHood_le`,
  `Optimization.IsStrictDiscreteConvexNat.robinHood_lt`,
  `Optimization.isDiscreteConvexNatFrom_of_convexOn`,
  `Optimization.isStrictDiscreteConvexNatFrom_of_strictConvexOn`.
- `Optimization.IsBalancedOn`, `Optimization.isBalancedOn_iff_natCast_abs_sub_le_one`,
  `Optimization.isBalancedOn_iff_equitableOn`, `Optimization.isBalancedOn_iff_eq_div_or_succ`,
  `Optimization.IsBalancedOn.card_filter_eq_div_add_one`,
  `Optimization.IsBalancedOn.card_filter_eq_div`, `Optimization.IsBalancedOn.one_le_of_card_le`,
  `Optimization.canonicalEquipartition`, `Optimization.sum_canonicalEquipartition`,
  `Optimization.isBalancedOn_canonicalEquipartition`, `Optimization.one_le_canonicalEquipartition`.
- `Optimization.equipartitionCost`, `Optimization.IsBalancedOn.sum_eq_equipartitionCost`,
  `Optimization.equipartitionCost_succ_sub`, `Optimization.isDiscreteConvexNat_equipartitionCost`,
  `Optimization.IsDiscreteConvexNat.equipartitionCost_le_sum`,
  `Optimization.IsDiscreteConvexNatFrom.equipartitionCost_le_sum`,
  `Optimization.IsStrictDiscreteConvexNat.sum_eq_equipartitionCost_iff_isBalancedOn`,
  `Optimization.IsStrictDiscreteConvexNat.isMinOn_sum_iff_isBalancedOn`,
  `Optimization.IsStrictDiscreteConvexNatFrom.sum_eq_equipartitionCost_iff_isBalancedOn`,
  `Optimization.IsStrictDiscreteConvexNatFrom.isMinOn_sum_iff_isBalancedOn`.
- `Optimization.binomTwoReal`, `Optimization.binomTwoReal_succ_sub`,
  `Optimization.isStrictDiscreteConvexNat_binomTwoReal`,
  `Optimization.equipartitionCost_binomTwoReal`,
  `Optimization.equipartitionCost_binomTwoReal_succ_sub`,
  `Optimization.turan_binomTwoReal_le_sum`,
  `Optimization.sum_binomTwoReal_eq_equipartitionCost_iff_isBalancedOn`.

## References

* Royi Jacobovic, Nikki Levering, *Minimizing the externalities variance in a LCFS-PR $M/G/1$
  queue under various constraints*, arXiv:2308.08189 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Discrete convexity and Pigou–Dalton / Robin Hood transfers -/

section DiscreteConvexDefs
variable {K : Type*}

/-- Discrete convexity of `φ : ℕ → K` on `ℕ`: forward differences `k ↦ φ (k + 1) - φ k` are
nondecreasing at every step `k`. -/
def IsDiscreteConvexNat [Sub K] [LE K] (φ : ℕ → K) : Prop :=
  ∀ k : ℕ, φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1)

/-- Definitional formula for `IsDiscreteConvexNat`. -/
theorem isDiscreteConvexNat_def [Sub K] [LE K] (φ : ℕ → K) :
    IsDiscreteConvexNat φ = ∀ k : ℕ, φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1) := rfl

@[simp, grind =] theorem isDiscreteConvexNat_iff [Sub K] [LE K] {φ : ℕ → K} :
    IsDiscreteConvexNat φ ↔ ∀ k : ℕ, φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1) := Iff.rfl

/-- Strict discrete convexity of `φ : ℕ → K` on `ℕ`: forward differences `k ↦ φ (k + 1) - φ k`
are strictly increasing at every step `k`. -/
def IsStrictDiscreteConvexNat [Sub K] [LT K] (φ : ℕ → K) : Prop :=
  ∀ k : ℕ, φ (k + 1) - φ k < φ (k + 2) - φ (k + 1)

/-- Definitional formula for `IsStrictDiscreteConvexNat`. -/
theorem isStrictDiscreteConvexNat_def [Sub K] [LT K] (φ : ℕ → K) :
    IsStrictDiscreteConvexNat φ = ∀ k : ℕ, φ (k + 1) - φ k < φ (k + 2) - φ (k + 1) := rfl

@[simp, grind =] theorem isStrictDiscreteConvexNat_iff [Sub K] [LT K] {φ : ℕ → K} :
    IsStrictDiscreteConvexNat φ ↔ ∀ k : ℕ, φ (k + 1) - φ k < φ (k + 2) - φ (k + 1) := Iff.rfl

/-- Discrete convexity of `φ : ℕ → K` from threshold `m₀ : ℕ`. -/
def IsDiscreteConvexNatFrom [Sub K] [LE K] (φ : ℕ → K) (m₀ : ℕ) : Prop :=
  ∀ k ≥ m₀, φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1)

/-- Definitional formula for `IsDiscreteConvexNatFrom`. -/
theorem isDiscreteConvexNatFrom_def [Sub K] [LE K] (φ : ℕ → K) (m₀ : ℕ) :
    IsDiscreteConvexNatFrom φ m₀ = ∀ k ≥ m₀, φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1) := rfl

@[simp, grind =] theorem isDiscreteConvexNatFrom_iff [Sub K] [LE K] {φ : ℕ → K} {m₀ : ℕ} :
    IsDiscreteConvexNatFrom φ m₀ ↔ ∀ k ≥ m₀, φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1) := Iff.rfl

/-- Strict discrete convexity of `φ : ℕ → K` from threshold `m₀ : ℕ`. -/
def IsStrictDiscreteConvexNatFrom [Sub K] [LT K] (φ : ℕ → K) (m₀ : ℕ) : Prop :=
  ∀ k ≥ m₀, φ (k + 1) - φ k < φ (k + 2) - φ (k + 1)

/-- Definitional formula for `IsStrictDiscreteConvexNatFrom`. -/
theorem isStrictDiscreteConvexNatFrom_def [Sub K] [LT K] (φ : ℕ → K) (m₀ : ℕ) :
    IsStrictDiscreteConvexNatFrom φ m₀ =
      ∀ k ≥ m₀, φ (k + 1) - φ k < φ (k + 2) - φ (k + 1) := rfl

@[simp, grind =] theorem isStrictDiscreteConvexNatFrom_iff [Sub K] [LT K] {φ : ℕ → K} {m₀ : ℕ} :
    IsStrictDiscreteConvexNatFrom φ m₀ ↔
      ∀ k ≥ m₀, φ (k + 1) - φ k < φ (k + 2) - φ (k + 1) := Iff.rfl

/-- `IsDiscreteConvexNatFrom φ 0` is equivalent to unconditional `IsDiscreteConvexNat φ`. -/
theorem isDiscreteConvexNatFrom_zero_iff [Sub K] [LE K] {φ : ℕ → K} :
    IsDiscreteConvexNatFrom φ 0 ↔ IsDiscreteConvexNat φ :=
  ⟨fun h k ↦ h k (Nat.zero_le k), fun h k _ ↦ h k⟩

/-- `IsStrictDiscreteConvexNatFrom φ 0` is equivalent to `IsStrictDiscreteConvexNat φ`. -/
theorem isStrictDiscreteConvexNatFrom_zero_iff [Sub K] [LT K] {φ : ℕ → K} :
    IsStrictDiscreteConvexNatFrom φ 0 ↔ IsStrictDiscreteConvexNat φ :=
  ⟨fun h k ↦ h k (Nat.zero_le k), fun h k _ ↦ h k⟩

/-- Unconditional discrete convexity implies discrete convexity from any threshold `m₀`. -/
theorem IsDiscreteConvexNat.isDiscreteConvexNatFrom [Sub K] [LE K] {φ : ℕ → K}
    (hφ : IsDiscreteConvexNat φ) (m₀ : ℕ) : IsDiscreteConvexNatFrom φ m₀ := fun k _ ↦ hφ k

/-- Unconditional strict discrete convexity implies strict discrete convexity from any `m₀`. -/
theorem IsStrictDiscreteConvexNat.isStrictDiscreteConvexNatFrom [Sub K] [LT K] {φ : ℕ → K}
    (hφ : IsStrictDiscreteConvexNat φ) (m₀ : ℕ) : IsStrictDiscreteConvexNatFrom φ m₀ :=
  fun k _ ↦ hφ k

/-- Discrete convexity from `m₀` restricts to any larger threshold `m₁ ≥ m₀`. -/
theorem IsDiscreteConvexNatFrom.mono [Sub K] [LE K] {φ : ℕ → K} {m₀ m₁ : ℕ}
    (hφ : IsDiscreteConvexNatFrom φ m₀) (hm : m₀ ≤ m₁) : IsDiscreteConvexNatFrom φ m₁ :=
  fun k hk ↦ hφ k (hm.trans hk)

/-- Strict discrete convexity from `m₀` restricts to any larger threshold `m₁ ≥ m₀`. -/
theorem IsStrictDiscreteConvexNatFrom.mono [Sub K] [LT K] {φ : ℕ → K} {m₀ m₁ : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) (hm : m₀ ≤ m₁) :
    IsStrictDiscreteConvexNatFrom φ m₁ := fun k hk ↦ hφ k (hm.trans hk)

end DiscreteConvexDefs

section DiscreteConvexPreorder
variable {K : Type*} [Sub K] [Preorder K]

/-- Strict discrete convexity from `m₀` implies discrete convexity from `m₀`. -/
theorem IsStrictDiscreteConvexNatFrom.isDiscreteConvexNatFrom {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) : IsDiscreteConvexNatFrom φ m₀ :=
  fun k hk ↦ (hφ k hk).le

/-- Unconditional strict discrete convexity implies discrete convexity. -/
theorem IsStrictDiscreteConvexNat.isDiscreteConvexNat {φ : ℕ → K}
    (hφ : IsStrictDiscreteConvexNat φ) : IsDiscreteConvexNat φ := fun k ↦ (hφ k).le

/-- Under `IsDiscreteConvexNatFrom φ m₀`, `k ↦ φ (k + 1) - φ k` is nondecreasing for
`m₀ ≤ j ≤ k`. -/
theorem IsDiscreteConvexNatFrom.sub_le_sub {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsDiscreteConvexNatFrom φ m₀) {j k : ℕ} (hm : m₀ ≤ j) (hjk : j ≤ k) :
    φ (j + 1) - φ j ≤ φ (k + 1) - φ k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m hjm ih => exact ih.trans (hφ m (hm.trans hjm))

/-- `IsDiscreteConvexNatFrom φ m₀` implies `MonotoneOn` for `k ↦ φ (k + 1) - φ k` on `Set.Ici m₀`.
-/
theorem IsDiscreteConvexNatFrom.monotoneOn_diff {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsDiscreteConvexNatFrom φ m₀) :
    MonotoneOn (fun k : ℕ ↦ φ (k + 1) - φ k) (Set.Ici m₀) :=
  fun _ hj _ _ hjk ↦ hφ.sub_le_sub hj hjk

/-- Forward differences of a discrete convex function on `ℕ` are monotone. -/
theorem IsDiscreteConvexNat.monotone_diff {φ : ℕ → K} (hφ : IsDiscreteConvexNat φ) :
    Monotone (fun k : ℕ ↦ φ (k + 1) - φ k) :=
  fun _ _ hjk ↦ (hφ.isDiscreteConvexNatFrom 0).sub_le_sub (Nat.zero_le _) hjk

/-- `IsDiscreteConvexNat φ` is equivalent to monotonicity of `k ↦ φ (k + 1) - φ k`. -/
theorem isDiscreteConvexNat_iff_monotone_diff {φ : ℕ → K} :
    IsDiscreteConvexNat φ ↔ Monotone (fun k : ℕ ↦ φ (k + 1) - φ k) :=
  ⟨IsDiscreteConvexNat.monotone_diff, fun h k ↦ h (Nat.le_succ k)⟩

/-- Under `IsStrictDiscreteConvexNatFrom φ m₀`, `k ↦ φ (k + 1) - φ k` is strictly increasing for
`m₀ ≤ j < k`. -/
theorem IsStrictDiscreteConvexNatFrom.sub_lt_sub {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) {j k : ℕ} (hm : m₀ ≤ j) (hjk : j < k) :
    φ (j + 1) - φ j < φ (k + 1) - φ k := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hk2 : k - 1 + 2 = k + 1 := by omega
  have hj_le : j ≤ k - 1 := by omega
  have hle := hφ.isDiscreteConvexNatFrom.sub_le_sub hm hj_le
  have hlt := hφ (k - 1) (hm.trans hj_le)
  rw [hk1] at hle; rw [hk1, hk2] at hlt; exact hle.trans_lt hlt

/-- `IsStrictDiscreteConvexNatFrom φ m₀` implies `StrictMonoOn` for `k ↦ φ (k + 1) - φ k` on
`Set.Ici m₀`. -/
theorem IsStrictDiscreteConvexNatFrom.strictMonoOn_diff {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) :
    StrictMonoOn (fun k : ℕ ↦ φ (k + 1) - φ k) (Set.Ici m₀) :=
  fun _ hj _ _ hjk ↦ hφ.sub_lt_sub hj hjk

/-- Forward differences of a strictly discrete convex function on `ℕ` are strictly monotone. -/
theorem IsStrictDiscreteConvexNat.strictMono_diff {φ : ℕ → K}
    (hφ : IsStrictDiscreteConvexNat φ) : StrictMono (fun k : ℕ ↦ φ (k + 1) - φ k) :=
  fun _ _ hjk ↦ (hφ.isStrictDiscreteConvexNatFrom 0).sub_lt_sub (Nat.zero_le _) hjk

/-- `IsStrictDiscreteConvexNat φ` is equivalent to strict monotonicity of `k ↦ φ (k + 1) - φ k`. -/
theorem isStrictDiscreteConvexNat_iff_strictMono_diff {φ : ℕ → K} :
    IsStrictDiscreteConvexNat φ ↔ StrictMono (fun k : ℕ ↦ φ (k + 1) - φ k) :=
  ⟨IsStrictDiscreteConvexNat.strictMono_diff, fun h k ↦ h (Nat.lt_succ_self k)⟩
end DiscreteConvexPreorder

section RobinHoodTransfer
variable {K : Type*} [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- **Robin Hood / Pigou–Dalton transfer inequality (lower-bounded)**: if `φ` is discrete convex
from `m₀`, `m₀ ≤ a`, and `a + 2 ≤ b`, then `φ (a + 1) + φ (b - 1) ≤ φ a + φ b`. -/
theorem IsDiscreteConvexNatFrom.robinHood_le {φ : ℕ → K} {m₀ a b : ℕ}
    (hφ : IsDiscreteConvexNatFrom φ m₀) (hm : m₀ ≤ a) (hab : a + 2 ≤ b) :
    φ (a + 1) + φ (b - 1) ≤ φ a + φ b := by
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hdiff : φ (a + 1) - φ a ≤ φ b - φ (b - 1) := by
    simpa only [hb1] using hφ.sub_le_sub hm (by omega : a ≤ b - 1)
  calc
    φ (a + 1) + φ (b - 1) = (φ (a + 1) - φ a) + (φ a + φ (b - 1)) := by abel
    _ ≤ (φ b - φ (b - 1)) + (φ a + φ (b - 1)) := add_le_add hdiff le_rfl
    _ = φ a + φ b := by abel

/-- **Strict Robin Hood / Pigou–Dalton transfer inequality (lower-bounded)**: if `φ` is strictly
discrete convex from `m₀`, `m₀ ≤ a`, and `a + 2 ≤ b`, then `φ (a + 1) + φ (b - 1) < φ a + φ b`. -/
theorem IsStrictDiscreteConvexNatFrom.robinHood_lt {φ : ℕ → K} {m₀ a b : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) (hm : m₀ ≤ a) (hab : a + 2 ≤ b) :
    φ (a + 1) + φ (b - 1) < φ a + φ b := by
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hdiff : φ (a + 1) - φ a < φ b - φ (b - 1) := by
    simpa only [hb1] using hφ.sub_lt_sub hm (by omega : a < b - 1)
  calc
    φ (a + 1) + φ (b - 1) = (φ (a + 1) - φ a) + (φ a + φ (b - 1)) := by abel
    _ < (φ b - φ (b - 1)) + (φ a + φ (b - 1)) := add_lt_add_of_lt_of_le hdiff le_rfl
    _ = φ a + φ b := by abel

/-- **Robin Hood / Pigou–Dalton transfer inequality**: for discrete convex `φ : ℕ → K` and
`a + 2 ≤ b`, `φ (a + 1) + φ (b - 1) ≤ φ a + φ b`. -/
theorem IsDiscreteConvexNat.robinHood_le {φ : ℕ → K} {a b : ℕ}
    (hφ : IsDiscreteConvexNat φ) (hab : a + 2 ≤ b) : φ (a + 1) + φ (b - 1) ≤ φ a + φ b :=
  (hφ.isDiscreteConvexNatFrom 0).robinHood_le (Nat.zero_le a) hab

/-- **Strict Robin Hood / Pigou–Dalton transfer inequality**: for strictly discrete convex
`φ : ℕ → K` and `a + 2 ≤ b`, `φ (a + 1) + φ (b - 1) < φ a + φ b`. -/
theorem IsStrictDiscreteConvexNat.robinHood_lt {φ : ℕ → K} {a b : ℕ}
    (hφ : IsStrictDiscreteConvexNat φ) (hab : a + 2 ≤ b) : φ (a + 1) + φ (b - 1) < φ a + φ b :=
  (hφ.isStrictDiscreteConvexNatFrom 0).robinHood_lt (Nat.zero_le a) hab
end RobinHoodTransfer

section RealConvexBridge
/-- Restricting `g : ℝ → ℝ` satisfying `ConvexOn ℝ (Set.Ici (m₀ : ℝ)) g` to `ℕ` yields
`IsDiscreteConvexNatFrom (fun k : ℕ ↦ g k) m₀`. -/
theorem isDiscreteConvexNatFrom_of_convexOn {g : ℝ → ℝ} {m₀ : ℕ}
    (hg : ConvexOn ℝ (Set.Ici (m₀ : ℝ)) g) : IsDiscreteConvexNatFrom (fun k : ℕ ↦ g k) m₀ := by
  intro k hk
  have hk0 : (k : ℝ) ∈ Set.Ici (m₀ : ℝ) := Set.mem_Ici.mpr (Nat.cast_le.mpr hk)
  have hk2 : ((k + 2 : ℕ) : ℝ) ∈ Set.Ici (m₀ : ℝ) := Set.mem_Ici.mpr (Nat.cast_le.mpr (by omega))
  have hmid := hg.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have harg : (1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [harg, smul_eq_mul, smul_eq_mul] at hmid; linarith

/-- Restricting `g : ℝ → ℝ` satisfying `StrictConvexOn ℝ (Set.Ici (m₀ : ℝ)) g` to `ℕ` yields
`IsStrictDiscreteConvexNatFrom (fun k : ℕ ↦ g k) m₀`. -/
theorem isStrictDiscreteConvexNatFrom_of_strictConvexOn {g : ℝ → ℝ} {m₀ : ℕ}
    (hg : StrictConvexOn ℝ (Set.Ici (m₀ : ℝ)) g) :
    IsStrictDiscreteConvexNatFrom (fun k : ℕ ↦ g k) m₀ := by
  intro k hk
  have hk0 : (k : ℝ) ∈ Set.Ici (m₀ : ℝ) := Set.mem_Ici.mpr (Nat.cast_le.mpr hk)
  have hk2 : ((k + 2 : ℕ) : ℝ) ∈ Set.Ici (m₀ : ℝ) := Set.mem_Ici.mpr (Nat.cast_le.mpr (by omega))
  have hne : (k : ℝ) ≠ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≠ k + 2)
  have hmid := hg.2 hk0 hk2 hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have harg : (1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [harg, smul_eq_mul, smul_eq_mul] at hmid; linarith

/-- Restricting `g : ℝ → ℝ` convex on `Set.univ` to `ℕ` yields `IsDiscreteConvexNat`. -/
theorem isDiscreteConvexNat_of_convexOn_univ {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    IsDiscreteConvexNat (fun k : ℕ ↦ g k) :=
  isDiscreteConvexNatFrom_zero_iff.mp (isDiscreteConvexNatFrom_of_convexOn
    (m₀ := 0) (hg.subset (Set.subset_univ _) (convex_Ici _)))

/-- Restricting `g : ℝ → ℝ` strictly convex on `Set.univ` to `ℕ` yields
`IsStrictDiscreteConvexNat`. -/
theorem isStrictDiscreteConvexNat_of_strictConvexOn_univ {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ Set.univ g) : IsStrictDiscreteConvexNat (fun k : ℕ ↦ g k) :=
  isStrictDiscreteConvexNatFrom_zero_iff.mp (isStrictDiscreteConvexNatFrom_of_strictConvexOn
    (m₀ := 0) (hg.subset (Set.subset_univ _) (convex_Ici _)))
end RealConvexBridge

/-! ### 2. Balanced integer equipartitions (`IsBalancedOn` and `canonicalEquipartition`) -/

section BalancedEquipartition
variable {ι : Type*}

/-- A natural-number tuple `d : ι → ℕ` is **balanced** (an integer equipartition) on `s : Finset ι`
if all pairs of entries on `s` differ by at most `1`: `∀ i ∈ s, ∀ j ∈ s, d i ≤ d j + 1`. -/
def IsBalancedOn (s : Finset ι) (d : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, d i ≤ d j + 1

/-- Definitional formula for `IsBalancedOn`. -/
theorem isBalancedOn_def (s : Finset ι) (d : ι → ℕ) :
    IsBalancedOn s d = ∀ i ∈ s, ∀ j ∈ s, d i ≤ d j + 1 := rfl

@[simp, grind =] theorem isBalancedOn_iff {s : Finset ι} {d : ι → ℕ} :
    IsBalancedOn s d ↔ ∀ i ∈ s, ∀ j ∈ s, d i ≤ d j + 1 := Iff.rfl

/-- Any tuple `d : ι → ℕ` is vacuously balanced on the empty finset. -/
theorem isBalancedOn_empty (d : ι → ℕ) : IsBalancedOn (∅ : Finset ι) d := by
  simp [IsBalancedOn]

/-- `IsBalancedOn s d` coincides with Mathlib's `Set.EquitableOn (s : Set ι) d`. -/
theorem isBalancedOn_iff_equitableOn {s : Finset ι} {d : ι → ℕ} :
    IsBalancedOn s d ↔ Set.EquitableOn (s : Set ι) d :=
  ⟨fun h _ _ hi hj ↦ h _ hi _ hj, fun h _ hi _ hj ↦ h hi hj⟩

/-- `IsBalancedOn s d` holds if and only if all pairwise integer differences on `s` have absolute
value at most `1`. -/
theorem isBalancedOn_iff_natCast_abs_sub_le_one {s : Finset ι} {d : ι → ℕ} :
    IsBalancedOn s d ↔ ∀ i ∈ s, ∀ j ∈ s, |(d i : ℤ) - (d j : ℤ)| ≤ 1 :=
  ⟨fun h i hi j hj ↦ by have := h i hi j hj; have := h j hj i hi; rw [abs_le]; omega,
    fun h i hi j hj ↦ by have := abs_le.mp (h i hi j hj); omega⟩

/-- Any tuple taking values in `{q, q + 1}` on `s` is balanced on `s`. -/
theorem isBalancedOn_of_eq_or_eq_succ {s : Finset ι} {d : ι → ℕ} {q : ℕ}
    (h : ∀ i ∈ s, d i = q ∨ d i = q + 1) : IsBalancedOn s d := fun i hi j hj ↦ by
  rcases h i hi with hi' | hi' <;> rcases h j hj with hj' | hj' <;> omega

/-- **Quotient-remainder characterization of balanced tuples**: for `s : Finset ι` of cardinality
`a > 0` and `d : ι → ℕ` summing to `b` on `s`, `IsBalancedOn s d` holds if and only if every entry
on `s` equals either `b / a` or `b / a + 1`. -/
theorem isBalancedOn_iff_eq_div_or_succ {s : Finset ι} {d : ι → ℕ} {a b : ℕ}
    (ha : s.card = a) (ha0 : 0 < a) (hb : ∑ i ∈ s, d i = b) :
    IsBalancedOn s d ↔ ∀ i ∈ s, d i = b / a ∨ d i = b / a + 1 := by
  have hmod : b % a < a := Nat.mod_lt b ha0
  have hdiv : a * (b / a) + b % a = b := Nat.div_add_mod b a
  refine ⟨fun hbal i₀ hi₀ ↦ ?_, isBalancedOn_of_eq_or_eq_succ⟩
  classical
  have hlow : b / a ≤ d i₀ := by
    by_contra hlt
    have hsum_er : ∑ j ∈ s.erase i₀, d j ≤ (a - 1) * (d i₀ + 1) := by
      calc
        ∑ j ∈ s.erase i₀, d j ≤ ∑ _j ∈ s.erase i₀, (d i₀ + 1) :=
          Finset.sum_le_sum fun j hj ↦ hbal j (Finset.mem_of_mem_erase hj) i₀ hi₀
        _ = (a - 1) * (d i₀ + 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi₀, ha, smul_eq_mul]
    have hsum_eq : d i₀ + ∑ j ∈ s.erase i₀, d j = b := by rw [Finset.add_sum_erase s d hi₀, hb]
    have hmul : a * (d i₀ + 1) ≤ a * (b / a) := Nat.mul_le_mul_left a (by omega)
    have hstep : d i₀ + (a - 1) * (d i₀ + 1) + 1 = a * (d i₀ + 1) := by
      have ha1 : 1 + (a - 1) = a := by omega
      calc
        d i₀ + (a - 1) * (d i₀ + 1) + 1 = 1 * (d i₀ + 1) + (a - 1) * (d i₀ + 1) := by ring
        _ = (1 + (a - 1)) * (d i₀ + 1) := (Nat.add_mul 1 (a - 1) (d i₀ + 1)).symm
        _ = a * (d i₀ + 1) := by rw [ha1]
    omega
  have hhigh : d i₀ ≤ b / a + 1 := by
    by_contra hgt
    have hall : ∀ j ∈ s, b / a + 1 ≤ d j := fun j hj ↦ by have := hbal i₀ hi₀ j hj; omega
    have hsum_ge : a * (b / a + 1) ≤ b := by
      calc
        a * (b / a + 1) = ∑ _j ∈ s, (b / a + 1) := by rw [Finset.sum_const, ha, smul_eq_mul]
        _ ≤ ∑ j ∈ s, d j := Finset.sum_le_sum hall
        _ = b := hb
    have hexpand : a * (b / a + 1) = a * (b / a) + a := Nat.mul_succ a (b / a)
    omega
  omega

/-- In a balanced tuple `d` on `s` (`s.card = a > 0`) with sum `b`, exactly `b % a` indices in `s`
attain `b / a + 1`. -/
theorem IsBalancedOn.card_filter_eq_div_add_one {s : Finset ι} {d : ι → ℕ} {a b : ℕ}
    (hbal : IsBalancedOn s d) (ha : s.card = a) (ha0 : 0 < a) (hb : ∑ i ∈ s, d i = b) :
    (s.filter fun i ↦ d i = b / a + 1).card = b % a := by
  have hvals := (isBalancedOn_iff_eq_div_or_succ ha ha0 hb).mp hbal
  set q := b / a; set s₁ := s.filter fun i ↦ d i = q + 1; set s₀ := s.filter fun i ↦ ¬ d i = q + 1
  have hcard : s₁.card + s₀.card = a := by
    simpa only [s₁, s₀, ha] using
      Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ d i = q + 1)
  have hs₁ : ∑ i ∈ s₁, d i = s₁.card * (q + 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
  have hs₀ : ∑ i ∈ s₀, d i = s₀.card * q := by
    have hq_on : ∀ i ∈ s₀, d i = q := fun i hi ↦
      (hvals i (Finset.mem_filter.mp hi).1).resolve_right (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hq_on, Finset.sum_const, smul_eq_mul]
  have hsum : s₁.card * (q + 1) + s₀.card * q = b := by
    rw [← hs₁, ← hs₀, ← hb]; exact Finset.sum_filter_add_sum_filter_not s (fun i ↦ d i = q + 1) d
  have hlin : a * q + s₁.card = b := by rw [← hcard]; linarith
  have hdiv : a * q + b % a = b := Nat.div_add_mod b a
  omega

/-- In a balanced tuple `d` on `s` (`s.card = a > 0`) with sum `b`, exactly `a - b % a` indices in
`s` attain `b / a`. -/
theorem IsBalancedOn.card_filter_eq_div {s : Finset ι} {d : ι → ℕ} {a b : ℕ}
    (hbal : IsBalancedOn s d) (ha : s.card = a) (ha0 : 0 < a) (hb : ∑ i ∈ s, d i = b) :
    (s.filter fun i ↦ d i = b / a).card = a - b % a := by
  have hvals := (isBalancedOn_iff_eq_div_or_succ ha ha0 hb).mp hbal
  have hcongr : (s.filter fun i ↦ d i = b / a) = (s.filter fun i ↦ ¬ d i = b / a + 1) :=
    Finset.filter_congr fun i hi ↦ by rcases hvals i hi with hq | hq1 <;> omega
  have hcard : (s.filter fun i ↦ d i = b / a + 1).card +
      (s.filter fun i ↦ ¬ d i = b / a + 1).card = a := by
    simpa only [ha] using Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ d i = b / a + 1)
  rw [hcongr]; have h1 := hbal.card_filter_eq_div_add_one ha ha0 hb; omega

/-- If `a ≤ b`, every balanced tuple `d` on `s` (`s.card = a`) summing to `b` satisfies `1 ≤ d i`
for all `i ∈ s`. -/
theorem IsBalancedOn.one_le_of_card_le {s : Finset ι} {d : ι → ℕ} {a b : ℕ}
    (hbal : IsBalancedOn s d) (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) (hab : a ≤ b)
    {i : ι} (hi : i ∈ s) : 1 ≤ d i := by
  have ha0 : 0 < a := ha ▸ Finset.card_pos.mpr ⟨i, hi⟩
  have hq : 1 ≤ b / a := Nat.div_pos hab ha0
  rcases (isBalancedOn_iff_eq_div_or_succ ha ha0 hb).mp hbal i hi with hdi | hdi <;> omega

/-- **Canonical balanced equipartition** of `b` into `a` parts on `Fin a`: the first `b % a`
indices receive `b / a + 1` and the remaining `a - b % a` indices receive `b / a`. -/
def canonicalEquipartition (a b : ℕ) (i : Fin a) : ℕ :=
  if i.val < b % a then b / a + 1 else b / a

/-- Definitional formula for `canonicalEquipartition`. -/
theorem canonicalEquipartition_def (a b : ℕ) (i : Fin a) :
    canonicalEquipartition a b i = if i.val < b % a then b / a + 1 else b / a := rfl

@[simp, grind =] theorem canonicalEquipartition_of_lt {a b : ℕ} {i : Fin a} (h : i.val < b % a) :
    canonicalEquipartition a b i = b / a + 1 := by
  simp only [canonicalEquipartition_def, h, ↓reduceIte]

@[simp, grind =] theorem canonicalEquipartition_of_le {a b : ℕ} {i : Fin a} (h : b % a ≤ i.val) :
    canonicalEquipartition a b i = b / a := by
  simp only [canonicalEquipartition_def, Nat.not_lt.mpr h, ↓reduceIte]

/-- Every entry of `canonicalEquipartition a b` equals `b / a` or `b / a + 1`. -/
theorem canonicalEquipartition_eq_div_or_succ (a b : ℕ) (i : Fin a) :
    canonicalEquipartition a b i = b / a ∨ canonicalEquipartition a b i = b / a + 1 := by
  rw [canonicalEquipartition_def]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]

/-- `canonicalEquipartition a b` is balanced on `Finset.univ`. -/
theorem isBalancedOn_canonicalEquipartition (a b : ℕ) :
    IsBalancedOn Finset.univ (canonicalEquipartition a b) :=
  isBalancedOn_of_eq_or_eq_succ fun i _ ↦ canonicalEquipartition_eq_div_or_succ a b i

private lemma card_univ_filter_lt_of_le {a r : ℕ} (hr : r ≤ a) :
    (Finset.univ.filter fun i : Fin a ↦ i.val < r).card = r :=
  (Finset.card_bij (fun (i : Fin a) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦
      ⟨⟨j.val, j.isLt.trans_le hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩).trans
    (Finset.card_fin r)

/-- For `0 < a`, the entries of `canonicalEquipartition a b` sum to `b`. -/
@[simp]
theorem sum_canonicalEquipartition {a : ℕ} (ha : 0 < a) (b : ℕ) :
    ∑ i : Fin a, canonicalEquipartition a b i = b := by
  set r := b % a
  have hr : r ≤ a := (Nat.mod_lt b ha).le
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin a ↦ i.val < r)]
  have hs₁ : ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ i.val < r), canonicalEquipartition a b i =
      r * (b / a + 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ canonicalEquipartition_of_lt (Finset.mem_filter.mp hi).2,
      Finset.sum_const, card_univ_filter_lt_of_le hr, smul_eq_mul]
  have hcard₀ : (Finset.univ.filter fun i : Fin a ↦ ¬ i.val < r).card = a - r := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin a))) (fun i : Fin a ↦ i.val < r)
    rw [card_univ_filter_lt_of_le hr, Finset.card_fin] at htot; omega
  have hs₀ : ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ ¬ i.val < r), canonicalEquipartition a b i =
      (a - r) * (b / a) := by
    rw [Finset.sum_congr rfl fun i hi ↦
      canonicalEquipartition_of_le (Nat.not_lt.mp (Finset.mem_filter.mp hi).2),
      Finset.sum_const, hcard₀, smul_eq_mul]
  rw [hs₁, hs₀]
  calc
    r * (b / a + 1) + (a - r) * (b / a) = (r + (a - r)) * (b / a) + r := by ring
    _ = a * (b / a) + r := by rw [Nat.add_sub_of_le hr]
    _ = b := Nat.div_add_mod b a

/-- When `a ≤ b`, every coordinate of `canonicalEquipartition a b` is at least `1`. -/
theorem one_le_canonicalEquipartition {a b : ℕ} (hab : a ≤ b) (i : Fin a) :
    1 ≤ canonicalEquipartition a b i := by
  have hq : 1 ≤ b / a := Nat.div_pos hab (Nat.zero_lt_of_lt i.isLt)
  rcases canonicalEquipartition_eq_div_or_succ a b i with h | h <;> omega

/-- On any nonempty `s : Finset ι` and target sum `b : ℕ`, there exists a balanced tuple
`d : ι → ℕ` on `s` summing to `b`. -/
theorem exists_isBalancedOn_sum_eq {s : Finset ι} (hs : s.Nonempty) (b : ℕ) :
    ∃ d : ι → ℕ, IsBalancedOn s d ∧ ∑ i ∈ s, d i = b := by
  classical
  have ha : 0 < s.card := Finset.card_pos.mpr hs
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  refine ⟨fun x ↦ if hx : x ∈ s then canonicalEquipartition s.card b (e ⟨x, hx⟩) else 0, ?_, ?_⟩
  · refine isBalancedOn_of_eq_or_eq_succ (q := b / s.card) fun x hx ↦ ?_
    simpa only [hx, ↓reduceDIte] using canonicalEquipartition_eq_div_or_succ s.card b (e ⟨x, hx⟩)
  · calc
      ∑ x ∈ s, (if hx : x ∈ s then canonicalEquipartition s.card b (e ⟨x, hx⟩) else 0) =
          ∑ x : s, canonicalEquipartition s.card b (e x) := by
        rw [← Finset.sum_attach s]
        exact Finset.sum_congr rfl fun x _ ↦ by simp only [x.property, ↓reduceDIte]
      _ = ∑ j : Fin s.card, canonicalEquipartition s.card b j :=
        Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = b := sum_canonicalEquipartition ha b

end BalancedEquipartition

/-! ### 3. Closed-form value, forward difference, and global optimality -/

section EquipartitionCostMonoid

variable {ι K : Type*}

/-- Closed-form separable cost of an equipartition of `b` items across `a` buckets under per-bucket
cost `φ : ℕ → K`: `(b % a) • φ (b / a + 1) + (a - b % a) • φ (b / a)`. -/
def equipartitionCost [AddMonoid K] (φ : ℕ → K) (a b : ℕ) : K :=
  (b % a) • φ (b / a + 1) + (a - b % a) • φ (b / a)

/-- Definitional formula for `equipartitionCost`. -/
theorem equipartitionCost_def [AddMonoid K] (φ : ℕ → K) (a b : ℕ) :
    equipartitionCost φ a b = (b % a) • φ (b / a + 1) + (a - b % a) • φ (b / a) := rfl

@[simp] theorem equipartitionCost_zero_right [AddMonoid K] (φ : ℕ → K) (a : ℕ) :
    equipartitionCost φ a 0 = a • φ 0 := by simp [equipartitionCost_def]

@[simp] theorem equipartitionCost_one_left [AddMonoid K] (φ : ℕ → K) (b : ℕ) :
    equipartitionCost φ 1 b = φ b := by simp [equipartitionCost_def, Nat.mod_one]

/-- **Separable cost on any balanced tuple**: for any `s : Finset ι` with `s.card = a > 0` and any
balanced tuple `d : ι → ℕ` summing to `b` on `s`, `∑ i ∈ s, φ (d i) = equipartitionCost φ a b`. -/
theorem IsBalancedOn.sum_eq_equipartitionCost [AddCommMonoid K] {s : Finset ι} {d : ι → ℕ}
    {a b : ℕ} (hbal : IsBalancedOn s d) (ha : s.card = a) (ha0 : 0 < a)
    (hb : ∑ i ∈ s, d i = b) (φ : ℕ → K) :
    ∑ i ∈ s, φ (d i) = equipartitionCost φ a b := by
  have hvals := (isBalancedOn_iff_eq_div_or_succ ha ha0 hb).mp hbal
  have hcard₁ := hbal.card_filter_eq_div_add_one ha ha0 hb
  have hcard₀ : (s.filter fun i ↦ ¬ d i = b / a + 1).card = a - b % a := by
    have htot := Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ d i = b / a + 1)
    rw [hcard₁, ha] at htot; omega
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ d i = b / a + 1) (fun i ↦ φ (d i)),
    equipartitionCost_def]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi ↦ congrArg φ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      hcard₁]
  · have hq_on : ∀ i ∈ s.filter (fun i ↦ ¬ d i = b / a + 1), φ (d i) = φ (b / a) := fun i hi ↦ by
      obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
      exact congrArg φ ((hvals i his).resolve_right hne)
    rw [Finset.sum_congr rfl hq_on, Finset.sum_const, hcard₀]

/-- Summing `φ` along `canonicalEquipartition a b` for `0 < a` equals `equipartitionCost φ a b`. -/
@[simp]
theorem sum_canonicalEquipartition_comp [AddCommMonoid K] (φ : ℕ → K) {a : ℕ} (ha : 0 < a)
    (b : ℕ) : ∑ i : Fin a, φ (canonicalEquipartition a b i) = equipartitionCost φ a b :=
  (isBalancedOn_canonicalEquipartition a b).sum_eq_equipartitionCost (Finset.card_fin a) ha
    (sum_canonicalEquipartition ha b) φ

end EquipartitionCostMonoid

section EquipartitionCostDiff

variable {K : Type*} [AddCommGroup K]

/-- **Forward difference of `equipartitionCost`**: for `0 < a` and every `b : ℕ`, adding one unit
to the total sum increases the balanced cost by `φ (b / a + 1) - φ (b / a)`. -/
theorem equipartitionCost_succ_sub (φ : ℕ → K) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    equipartitionCost φ a (b + 1) - equipartitionCost φ a b = φ (b / a + 1) - φ (b / a) := by
  set q := b / a with hq_def
  set r := b % a with hr_def
  have hr1_le : r + 1 ≤ a := Nat.succ_le_of_lt (Nat.mod_lt b ha)
  have hb_eq : b + 1 = (r + 1) + q * a := by
    have hdiv : a * q + r = b := Nat.div_add_mod b a
    linarith [Nat.mul_comm a q]
  rcases Nat.lt_or_eq_of_le hr1_le with hlt | heq
  · have hq1 : (b + 1) / a = q := by
      rw [hb_eq, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hr1 : (b + 1) % a = r + 1 := by
      rw [hb_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hsub : a - r = (a - (r + 1)) + 1 := by omega
    rw [equipartitionCost_def, equipartitionCost_def, hq1, hr1, ← hq_def, ← hr_def, hsub,
      succ_nsmul, succ_nsmul]; abel
  · have hb_mul : b + 1 = (q + 1) * a := by rw [hb_eq, heq]; ring
    have hq1 : (b + 1) / a = q + 1 := by rw [hb_mul, Nat.mul_div_cancel _ ha]
    have hr1 : (b + 1) % a = 0 := by rw [hb_mul, Nat.mul_mod_left]
    have hsub : a - r = 1 := by omega
    have hlhs : equipartitionCost φ a (b + 1) = (r + 1) • φ (q + 1) := by
      rw [equipartitionCost_def, hq1, hr1, zero_nsmul, zero_add, Nat.sub_zero, ← heq]
    have hrhs : equipartitionCost φ a b = r • φ (q + 1) + 1 • φ q := by
      rw [equipartitionCost_def, ← hq_def, ← hr_def, hsub]
    rw [hlhs, hrhs, succ_nsmul, one_nsmul]; abel

/-- If `φ : ℕ → K` is discrete convex from `m₀` and `0 < a`, then `b ↦ equipartitionCost φ a b` is
discrete convex from `a * m₀`. -/
theorem isDiscreteConvexNatFrom_equipartitionCost [Preorder K] {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsDiscreteConvexNatFrom φ m₀) {a : ℕ} (ha : 0 < a) :
    IsDiscreteConvexNatFrom (equipartitionCost φ a) (a * m₀) := fun b hb ↦ by
  rw [equipartitionCost_succ_sub φ ha b, equipartitionCost_succ_sub φ ha (b + 1)]
  exact hφ.sub_le_sub ((Nat.mul_div_cancel_left m₀ ha).symm.trans_le (Nat.div_le_div_right hb))
    (Nat.div_le_div_right (Nat.le_succ b))

/-- If `φ : ℕ → K` is discrete convex on `ℕ`, then `b ↦ equipartitionCost φ a b` is discrete convex
on `ℕ` for every `a : ℕ`. -/
theorem isDiscreteConvexNat_equipartitionCost [Preorder K] {φ : ℕ → K}
    (hφ : IsDiscreteConvexNat φ) (a : ℕ) : IsDiscreteConvexNat (equipartitionCost φ a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · intro b
    simp only [equipartitionCost_def, Nat.mod_zero, Nat.div_zero, Nat.zero_sub, zero_nsmul,
      add_zero, succ_nsmul]
    have h1 : b • φ 1 + φ 1 - b • φ 1 = φ 1 := by abel
    have h2 : b • φ 1 + φ 1 + φ 1 - (b • φ 1 + φ 1) = φ 1 := by abel
    rw [h1, h2]
  · exact isDiscreteConvexNatFrom_zero_iff.mp
      (by simpa using isDiscreteConvexNatFrom_equipartitionCost (hφ.isDiscreteConvexNatFrom 0) ha)
end EquipartitionCostDiff

section GlobalOptimality

variable {ι K : Type*}

private def robinHoodUpdate [DecidableEq ι] (d : ι → ℕ) (i j : ι) : ι → ℕ :=
  Function.update (Function.update d i (d i + 1)) j (d j - 1)

private lemma sum_robinHoodUpdate_add [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    {s : Finset ι} (d : ι → ℕ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (ψ : ℕ → M) :
    (∑ x ∈ s, ψ (robinHoodUpdate d i j x)) + (ψ (d i) + ψ (d j)) =
      (∑ x ∈ s, ψ (d x)) + (ψ (d i + 1) + ψ (d j - 1)) := by
  have hrest_mem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
  have hsplit' : ∑ x ∈ s, ψ (robinHoodUpdate d i j x) =
      ψ (d j - 1) + (ψ (d i + 1) + ∑ x ∈ (s.erase j).erase i, ψ (robinHoodUpdate d i j x)) := by
    rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase (s.erase j) _ hrest_mem]
    simp [robinHoodUpdate, hne]
  have hsplit : ∑ x ∈ s, ψ (d x) =
      ψ (d j) + (ψ (d i) + ∑ x ∈ (s.erase j).erase i, ψ (d x)) := by
    rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase (s.erase j) _ hrest_mem]
  have hsame : ∑ x ∈ (s.erase j).erase i, ψ (robinHoodUpdate d i j x) =
      ∑ x ∈ (s.erase j).erase i, ψ (d x) := Finset.sum_congr rfl fun x hx ↦ by
    have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
    have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [robinHoodUpdate, hxi, hxj]
  rw [hsplit', hsplit, hsame]
  ac_rfl

private lemma robinHoodUpdate_props [DecidableEq ι] {s : Finset ι} {d : ι → ℕ} {m₀ : ℕ}
    (hd : ∀ x ∈ s, m₀ ≤ d x) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : d i + 2 ≤ d j) :
    i ≠ j ∧ (∑ x ∈ s, robinHoodUpdate d i j x = ∑ x ∈ s, d x) ∧
      (∀ x ∈ s, m₀ ≤ robinHoodUpdate d i j x) ∧
      (∑ x ∈ s, robinHoodUpdate d i j x ^ 2 < ∑ x ∈ s, d x ^ 2) := by
  have hne : i ≠ j := by intro h; subst h; omega
  have hmi : m₀ ≤ d i := hd i hi
  refine ⟨hne, ?_, ?_, ?_⟩
  · have hnat := sum_robinHoodUpdate_add d hi hj hne (fun n : ℕ ↦ n)
    omega
  · intro x hx
    by_cases hxj : x = j
    · subst hxj; simp only [robinHoodUpdate, Function.update_self]; omega
    · by_cases hxi : x = i
      · subst hxi; simp only [robinHoodUpdate, Function.update_of_ne hne, Function.update_self]
        omega
      · simp only [robinHoodUpdate, Function.update_of_ne hxj, Function.update_of_ne hxi]
        exact hd x hx
  · have hnat := sum_robinHoodUpdate_add d hi hj hne (fun n : ℕ ↦ n ^ 2)
    set c := d j - 1
    have hdj : d j = c + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hsq_step : (d i + 1) ^ 2 + c ^ 2 < d i ^ 2 + d j ^ 2 := by
      have hexp1 : (d i + 1) ^ 2 + c ^ 2 = d i ^ 2 + c ^ 2 + (2 * d i + 1) := by ring
      have hexp2 : d i ^ 2 + (c + 1) ^ 2 = d i ^ 2 + c ^ 2 + (2 * c + 1) := by ring
      rw [hdj, hexp1, hexp2]; omega
    linarith

section OrderedGroupOptimality

variable [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- **Global optimality of balanced equipartitions (lower-bounded)**: if `φ : ℕ → K` is discrete
convex from `m₀`, `s` is nonempty with `s.card = a`, and `d : ι → ℕ` satisfies `∀ i ∈ s, m₀ ≤ d i`
and `∑ i ∈ s, d i = b`, then `equipartitionCost φ a b ≤ ∑ i ∈ s, φ (d i)`. -/
theorem IsDiscreteConvexNatFrom.equipartitionCost_le_sum {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsDiscreteConvexNatFrom φ m₀) {s : Finset ι} (hs : s.Nonempty) {d : ι → ℕ}
    (hd : ∀ i ∈ s, m₀ ≤ d i) {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    equipartitionCost φ a b ≤ ∑ i ∈ s, φ (d i) := by
  have ha0 : 0 < a := ha ▸ Finset.card_pos.mpr hs
  suffices hmain : ∀ (N : ℕ) (d : ι → ℕ),
      ∑ x ∈ s, d x ^ 2 = N → (∀ i ∈ s, m₀ ≤ d i) → ∑ i ∈ s, d i = b →
        equipartitionCost φ a b ≤ ∑ i ∈ s, φ (d i) from
    hmain (∑ x ∈ s, d x ^ 2) d rfl hd hb
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro d hN hd hsum
    by_cases hbal : IsBalancedOn s d
    · exact (hbal.sum_eq_equipartitionCost ha ha0 hsum φ).symm.le
    · classical
      rw [isBalancedOn_iff] at hbal; push Not at hbal
      obtain ⟨j, hj, i, hi, hij⟩ := hbal
      have hij2 : d i + 2 ≤ d j := by omega
      obtain ⟨hne, hsum', hlow', hsq⟩ := robinHoodUpdate_props hd hi hj hij2
      have hrel := sum_robinHoodUpdate_add d hi hj hne φ
      have hadd := add_le_add (le_refl (∑ x ∈ s, φ (robinHoodUpdate d i j x)))
        (hφ.robinHood_le (hd i hi) hij2)
      rw [hrel] at hadd
      exact (ih (∑ x ∈ s, robinHoodUpdate d i j x ^ 2) (hN ▸ hsq) (robinHoodUpdate d i j)
        rfl hlow' (hsum'.trans hsum)).trans (le_of_add_le_add_right hadd)

/-- **Global optimality of balanced equipartitions**: if `φ : ℕ → K` is discrete convex, `s` is
nonempty with `s.card = a`, and `∑ i ∈ s, d i = b`, then
`equipartitionCost φ a b ≤ ∑ i ∈ s, φ (d i)`. -/
theorem IsDiscreteConvexNat.equipartitionCost_le_sum {φ : ℕ → K}
    (hφ : IsDiscreteConvexNat φ) {s : Finset ι} (hs : s.Nonempty) (d : ι → ℕ)
    {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    equipartitionCost φ a b ≤ ∑ i ∈ s, φ (d i) :=
  (hφ.isDiscreteConvexNatFrom 0).equipartitionCost_le_sum hs (fun _ _ ↦ Nat.zero_le _) ha hb

private lemma exists_robinHood_strict_descent {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) {s : Finset ι} {d : ι → ℕ}
    (hd : ∀ i ∈ s, m₀ ≤ d i) (hnb : ¬ IsBalancedOn s d) :
    ∃ d' : ι → ℕ, s.Nonempty ∧ (∑ x ∈ s, d' x = ∑ x ∈ s, d x) ∧ (∀ x ∈ s, m₀ ≤ d' x) ∧
      (∑ x ∈ s, φ (d' x) < ∑ x ∈ s, φ (d x)) := by
  classical
  rw [isBalancedOn_iff] at hnb; push Not at hnb
  obtain ⟨j, hj, i, hi, hij⟩ := hnb
  have hij2 : d i + 2 ≤ d j := by omega
  obtain ⟨hne, hsum', hlow', _⟩ := robinHoodUpdate_props hd hi hj hij2
  have hrel := sum_robinHoodUpdate_add d hi hj hne φ
  have hadd := add_lt_add_of_le_of_lt (le_refl (∑ x ∈ s, φ (robinHoodUpdate d i j x)))
    (hφ.robinHood_lt (hd i hi) hij2)
  rw [hrel] at hadd
  exact ⟨robinHoodUpdate d i j, ⟨i, hi⟩, hsum', hlow', lt_of_add_lt_add_right hadd⟩

/-- Under `IsStrictDiscreteConvexNatFrom φ m₀`, any unbalanced tuple `d` with entries `≥ m₀` has
strictly larger separable cost than `equipartitionCost φ a b`. -/
theorem IsStrictDiscreteConvexNatFrom.equipartitionCost_lt_sum_of_not_isBalancedOn {φ : ℕ → K}
    {m₀ : ℕ} (hφ : IsStrictDiscreteConvexNatFrom φ m₀) {s : Finset ι} {d : ι → ℕ}
    (hd : ∀ i ∈ s, m₀ ≤ d i) (hnb : ¬ IsBalancedOn s d) {a b : ℕ} (ha : s.card = a)
    (hb : ∑ i ∈ s, d i = b) : equipartitionCost φ a b < ∑ i ∈ s, φ (d i) := by
  obtain ⟨d', hs, hsum', hlow', hlt⟩ := exists_robinHood_strict_descent hφ hd hnb
  exact (hφ.isDiscreteConvexNatFrom.equipartitionCost_le_sum hs hlow' ha
    (hsum'.trans hb)).trans_lt hlt

/-- Under `IsStrictDiscreteConvexNat φ`, any unbalanced tuple `d` has strictly larger separable
cost than `equipartitionCost φ a b`. -/
theorem IsStrictDiscreteConvexNat.equipartitionCost_lt_sum_of_not_isBalancedOn {φ : ℕ → K}
    (hφ : IsStrictDiscreteConvexNat φ) {s : Finset ι} {d : ι → ℕ}
    (hnb : ¬ IsBalancedOn s d) {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    equipartitionCost φ a b < ∑ i ∈ s, φ (d i) :=
  (hφ.isStrictDiscreteConvexNatFrom 0).equipartitionCost_lt_sum_of_not_isBalancedOn
    (fun _ _ ↦ Nat.zero_le _) hnb ha hb

/-- **Uniqueness of balanced minimizers (lower-bounded)**: under
`IsStrictDiscreteConvexNatFrom φ m₀` on a nonempty `s : Finset ι` (`s.card = a`) with
`∀ i ∈ s, m₀ ≤ d i` and `∑ i ∈ s, d i = b`, `∑ i ∈ s, φ (d i) = equipartitionCost φ a b` holds if
and only if `IsBalancedOn s d`. -/
theorem IsStrictDiscreteConvexNatFrom.sum_eq_equipartitionCost_iff_isBalancedOn {φ : ℕ → K}
    {m₀ : ℕ} (hφ : IsStrictDiscreteConvexNatFrom φ m₀) {s : Finset ι} (hs : s.Nonempty)
    {d : ι → ℕ} (hd : ∀ i ∈ s, m₀ ≤ d i) {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    ∑ i ∈ s, φ (d i) = equipartitionCost φ a b ↔ IsBalancedOn s d :=
  ⟨fun heq ↦ by
    by_contra hnb; exact (hφ.equipartitionCost_lt_sum_of_not_isBalancedOn hd hnb ha hb).ne' heq,
    fun hbal ↦ hbal.sum_eq_equipartitionCost ha (ha ▸ Finset.card_pos.mpr hs) hb φ⟩

/-- **Uniqueness of balanced minimizers**: under `IsStrictDiscreteConvexNat φ` on a nonempty
`s : Finset ι` (`s.card = a`) with `∑ i ∈ s, d i = b`,
`∑ i ∈ s, φ (d i) = equipartitionCost φ a b` holds if and only if `IsBalancedOn s d`. -/
theorem IsStrictDiscreteConvexNat.sum_eq_equipartitionCost_iff_isBalancedOn {φ : ℕ → K}
    (hφ : IsStrictDiscreteConvexNat φ) {s : Finset ι} (hs : s.Nonempty) (d : ι → ℕ)
    {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    ∑ i ∈ s, φ (d i) = equipartitionCost φ a b ↔ IsBalancedOn s d :=
  (hφ.isStrictDiscreteConvexNatFrom 0).sum_eq_equipartitionCost_iff_isBalancedOn hs
    (fun _ _ ↦ Nat.zero_le _) ha hb

/-- **Minimizer characterization (lower-bounded)**: under `IsStrictDiscreteConvexNatFrom φ m₀`, a
feasible tuple `d : ι → ℕ` (`∑ i ∈ s, d i = b` and `∀ i ∈ s, m₀ ≤ d i`) minimizes
`∑ i ∈ s, φ (d' i)` over `{d' | (∑ i ∈ s, d' i = b) ∧ ∀ i ∈ s, m₀ ≤ d' i}` if and only if
`IsBalancedOn s d`. -/
theorem IsStrictDiscreteConvexNatFrom.isMinOn_sum_iff_isBalancedOn {φ : ℕ → K} {m₀ : ℕ}
    (hφ : IsStrictDiscreteConvexNatFrom φ m₀) {s : Finset ι} {d : ι → ℕ} {b : ℕ}
    (hb : ∑ i ∈ s, d i = b) (hd : ∀ i ∈ s, m₀ ≤ d i) :
    IsMinOn (fun d' : ι → ℕ ↦ ∑ i ∈ s, φ (d' i))
      {d' : ι → ℕ | (∑ i ∈ s, d' i = b) ∧ ∀ i ∈ s, m₀ ≤ d' i} d ↔ IsBalancedOn s d := by
  refine ⟨fun hmin ↦ ?_, fun hbal d' ⟨hb', hd'⟩ ↦ ?_⟩
  · by_contra hnb
    obtain ⟨d', _, hsum', hlow', hlt⟩ := exists_robinHood_strict_descent hφ hd hnb
    exact hlt.not_ge (hmin ⟨hsum'.trans hb, hlow'⟩)
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact (hbal.sum_eq_equipartitionCost rfl (Finset.card_pos.mpr hs) hb φ).trans_le
        (hφ.isDiscreteConvexNatFrom.equipartitionCost_le_sum hs hd' rfl hb')

/-- **Minimizer characterization**: under `IsStrictDiscreteConvexNat φ`, a tuple `d : ι → ℕ` with
`∑ i ∈ s, d i = b` minimizes `∑ i ∈ s, φ (d' i)` over `{d' | ∑ i ∈ s, d' i = b}` if and only if
`IsBalancedOn s d`. -/
theorem IsStrictDiscreteConvexNat.isMinOn_sum_iff_isBalancedOn {φ : ℕ → K}
    (hφ : IsStrictDiscreteConvexNat φ) {s : Finset ι} {d : ι → ℕ} {b : ℕ}
    (hb : ∑ i ∈ s, d i = b) :
    IsMinOn (fun d' : ι → ℕ ↦ ∑ i ∈ s, φ (d' i)) {d' : ι → ℕ | ∑ i ∈ s, d' i = b} d ↔
      IsBalancedOn s d := by
  have h0 := (hφ.isStrictDiscreteConvexNatFrom 0).isMinOn_sum_iff_isBalancedOn hb
    (fun _ _ ↦ Nat.zero_le _)
  have hset : {d' : ι → ℕ | (∑ i ∈ s, d' i = b) ∧ ∀ i ∈ s, 0 ≤ d' i} =
      {d' : ι → ℕ | ∑ i ∈ s, d' i = b} := by ext d'; simp
  simpa only [hset] using h0

/-- Attainment of the positive-entry (`1 ≤ d i`) equipartition minimum when `s.Nonempty` and
`s.card ≤ b` under `IsDiscreteConvexNatFrom φ 1`. -/
theorem IsDiscreteConvexNatFrom.exists_isMinOn_sum_one_le {φ : ℕ → K}
    (hφ : IsDiscreteConvexNatFrom φ 1) {s : Finset ι} (hs : s.Nonempty) {a b : ℕ}
    (ha : s.card = a) (hab : a ≤ b) :
    ∃ d : ι → ℕ, IsBalancedOn s d ∧ (∑ i ∈ s, d i = b) ∧ (∀ i ∈ s, 1 ≤ d i) ∧
      (∑ i ∈ s, φ (d i) = equipartitionCost φ a b) ∧
      IsMinOn (fun d' : ι → ℕ ↦ ∑ i ∈ s, φ (d' i))
        {d' : ι → ℕ | (∑ i ∈ s, d' i = b) ∧ ∀ i ∈ s, 1 ≤ d' i} d := by
  obtain ⟨d, hbal, hsum⟩ := exists_isBalancedOn_sum_eq hs b
  have hcost := hbal.sum_eq_equipartitionCost ha (ha ▸ Finset.card_pos.mpr hs) hsum φ
  refine ⟨d, hbal, hsum, fun _ hi ↦ hbal.one_le_of_card_le ha hsum hab hi, hcost,
    fun d' ⟨hsum', hone'⟩ ↦ hcost.trans_le (hφ.equipartitionCost_le_sum hs hone' ha hsum')⟩
end OrderedGroupOptimality
end GlobalOptimality

/-! ### 4. Turán binomial specialization (`binomTwoReal`) -/

section TuranBinomTwo

/-- Real-valued binomial-two function `k ↦ k * (k - 1) / 2` on `ℕ`. -/
noncomputable def binomTwoReal (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1) / 2

/-- Definitional formula for `binomTwoReal`. -/
theorem binomTwoReal_def (k : ℕ) : binomTwoReal k = (k : ℝ) * ((k : ℝ) - 1) / 2 := rfl

@[simp] theorem binomTwoReal_zero : binomTwoReal 0 = 0 := by simp [binomTwoReal_def]

@[simp] theorem binomTwoReal_one : binomTwoReal 1 = 0 := by simp [binomTwoReal_def]

/-- Exact unit forward difference of `binomTwoReal`: `binomTwoReal (k + 1) - binomTwoReal k = k`. -/
@[simp, grind =]
theorem binomTwoReal_succ_sub (k : ℕ) : binomTwoReal (k + 1) - binomTwoReal k = (k : ℝ) := by
  rw [binomTwoReal_def, binomTwoReal_def, Nat.cast_add, Nat.cast_one]; ring

/-- `binomTwoReal k` agrees with `(Nat.choose k 2 : ℝ)`. -/
theorem binomTwoReal_eq_natCast_choose (k : ℕ) : binomTwoReal k = (Nat.choose k 2 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ← ih]
    linarith [binomTwoReal_succ_sub k]

/-- `binomTwoReal` is strictly discrete convex on all of `ℕ`. -/
theorem isStrictDiscreteConvexNat_binomTwoReal : IsStrictDiscreteConvexNat binomTwoReal :=
  fun k ↦ by simp only [binomTwoReal_succ_sub]; exact_mod_cast Nat.lt_succ_self k

/-- `binomTwoReal` is discrete convex on all of `ℕ`. -/
theorem isDiscreteConvexNat_binomTwoReal : IsDiscreteConvexNat binomTwoReal :=
  isStrictDiscreteConvexNat_binomTwoReal.isDiscreteConvexNat

/-- Closed-form formula for `equipartitionCost binomTwoReal a b` in terms of `b / a` and `b % a`. -/
theorem equipartitionCost_binomTwoReal (a b : ℕ) :
    equipartitionCost binomTwoReal a b =
      (((b % a : ℕ) : ℝ) * (((b / a : ℕ) : ℝ) + 1) * ((b / a : ℕ) : ℝ) +
        ((a - b % a : ℕ) : ℝ) * ((b / a : ℕ) : ℝ) * (((b / a : ℕ) : ℝ) - 1)) / 2 := by
  rw [equipartitionCost_def, binomTwoReal_def, binomTwoReal_def, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Exact forward difference of the Turán equipartition cost for `0 < a`:
`equipartitionCost binomTwoReal a (b + 1) - equipartitionCost binomTwoReal a b = (b / a : ℕ)`. -/
@[simp, grind =] theorem equipartitionCost_binomTwoReal_succ_sub {a : ℕ} (ha : 0 < a) (b : ℕ) :
    equipartitionCost binomTwoReal a (b + 1) - equipartitionCost binomTwoReal a b =
      ((b / a : ℕ) : ℝ) := by
  rw [equipartitionCost_succ_sub binomTwoReal ha b, binomTwoReal_succ_sub]

/-- **Turán's binomial sum inequality**: for any nonempty `s : Finset ι` (`s.card = a`) and any
`d : ι → ℕ` summing to `b` on `s`,
`equipartitionCost binomTwoReal a b ≤ ∑ i ∈ s, binomTwoReal (d i)`. -/
theorem turan_binomTwoReal_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (d : ι → ℕ)
    {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    equipartitionCost binomTwoReal a b ≤ ∑ i ∈ s, binomTwoReal (d i) :=
  isDiscreteConvexNat_binomTwoReal.equipartitionCost_le_sum hs d ha hb

/-- **Equality case in Turán's binomial sum inequality**: for any nonempty `s : Finset ι`
(`s.card = a`) and `d : ι → ℕ` summing to `b`, `∑ i ∈ s, binomTwoReal (d i)` attains
`equipartitionCost binomTwoReal a b` if and only if `IsBalancedOn s d`. -/
theorem sum_binomTwoReal_eq_equipartitionCost_iff_isBalancedOn {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (d : ι → ℕ) {a b : ℕ} (ha : s.card = a) (hb : ∑ i ∈ s, d i = b) :
    ∑ i ∈ s, binomTwoReal (d i) = equipartitionCost binomTwoReal a b ↔ IsBalancedOn s d :=
  isStrictDiscreteConvexNat_binomTwoReal.sum_eq_equipartitionCost_iff_isBalancedOn hs d ha hb

end TuranBinomTwo

/-! ### 5. Concrete witnesses and hypothesis-sharpness counterexamples -/

section ConcreteWitnesses

/-- Unbalanced `Fin 3` tuple `(4, 3, 1)` summing to `8` with positive entries. -/
def unbalancedThreeEight : Fin 3 → ℕ := ![4, 3, 1]

/-- Affine cost `k ↦ 2 * k + 1`, discrete convex but not strictly discrete convex. -/
noncomputable def affineCostWitness (k : ℕ) : ℝ := 2 * (k : ℝ) + 1

/-- Strictly discrete concave cost `k ↦ -binomTwoReal k`, reversing minimization. -/
noncomputable def concaveBinomWitness (k : ℕ) : ℝ := -binomTwoReal k

/-- Cost with a downward jump at `0`, separating `IsStrictDiscreteConvexNatFrom · 1` from
`IsDiscreteConvexNat`. -/
noncomputable def zeroJumpQuadWitness (k : ℕ) : ℝ := if k = 0 then -100 else (k : ℝ) ^ 2

/-- Concrete evaluation at `(a, b) = (3, 8)`: `canonicalEquipartition 3 8 = ![3, 3, 2]` has Turán
cost `7` (`equipartitionCost binomTwoReal 3 9 = 9`), while `(4, 3, 1)` has cost `9`. -/
theorem concrete_equipartition_three_eight :
    canonicalEquipartition 3 8 0 = 3 ∧ canonicalEquipartition 3 8 1 = 3 ∧
    canonicalEquipartition 3 8 2 = 2 ∧ (∑ i : Fin 3, unbalancedThreeEight i = 8) ∧
    (∀ i : Fin 3, 1 ≤ unbalancedThreeEight i) ∧ ¬ IsBalancedOn Finset.univ unbalancedThreeEight ∧
    equipartitionCost binomTwoReal 3 8 = 7 ∧ equipartitionCost binomTwoReal 3 9 = 9 ∧
    ∑ i : Fin 3, binomTwoReal (unbalancedThreeEight i) = 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_,
    by norm_num [equipartitionCost_binomTwoReal], by norm_num [equipartitionCost_binomTwoReal], ?_⟩
  · rw [isBalancedOn_iff]; push Not; exact ⟨0, Finset.mem_univ 0, 2, Finset.mem_univ 2, by decide⟩
  · rw [Fin.sum_univ_three]; norm_num [unbalancedThreeEight, binomTwoReal_def]

/-- **Sharpness of strict discrete convexity**: `affineCostWitness` is discrete convex (`¬` strict)
and the unbalanced tuple `(4, 3, 1)` attains `equipartitionCost affineCostWitness 3 8 = 19`. -/
theorem affineCostWitness_nonunique_minimizer :
    IsDiscreteConvexNat affineCostWitness ∧ ¬ IsStrictDiscreteConvexNat affineCostWitness ∧
    equipartitionCost affineCostWitness 3 8 = 19 ∧
    ∑ i : Fin 3, affineCostWitness (unbalancedThreeEight i) =
      equipartitionCost affineCostWitness 3 8 := by
  refine ⟨fun k ↦ ?_, fun h ↦ ?_, by norm_num [equipartitionCost_def, affineCostWitness], ?_⟩
  · simp only [affineCostWitness, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; linarith
  · have h0 := h 0
    simp only [affineCostWitness, Nat.zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0
    linarith
  · rw [Fin.sum_univ_three]
    norm_num [unbalancedThreeEight, equipartitionCost_def, affineCostWitness]

/-- **Sharpness of discrete convexity (concave reversal)**: `concaveBinomWitness` violates
`IsDiscreteConvexNat`, and `(4, 3, 1)` achieves `-9 < -7 = equipartitionCost _ 3 8`. -/
theorem concaveBinomWitness_strict_sub_equipartitionCost :
    ¬ IsDiscreteConvexNat concaveBinomWitness ∧ equipartitionCost concaveBinomWitness 3 8 = -7 ∧
    ∑ i : Fin 3, concaveBinomWitness (unbalancedThreeEight i) <
      equipartitionCost concaveBinomWitness 3 8 := by
  refine ⟨fun h ↦ by have h0 := h 0; norm_num [concaveBinomWitness, binomTwoReal_def] at h0,
    by norm_num [equipartitionCost_def, concaveBinomWitness, binomTwoReal_def], ?_⟩
  · rw [Fin.sum_univ_three]
    norm_num [unbalancedThreeEight, equipartitionCost_def, concaveBinomWitness, binomTwoReal_def]

/-- **Separation of `IsStrictDiscreteConvexNatFrom · 1` from `IsDiscreteConvexNat`**:
`zeroJumpQuadWitness` is strictly discrete convex from `1` with positive-entry minimum `22`, yet
fails `IsDiscreteConvexNat` and drops to `-136 < 22` on `![8, 0, 0]`. -/
theorem zeroJumpQuadWitness_separates_from_one :
    IsStrictDiscreteConvexNatFrom zeroJumpQuadWitness 1 ∧
    ¬ IsDiscreteConvexNat zeroJumpQuadWitness ∧ equipartitionCost zeroJumpQuadWitness 3 8 = 22 ∧
    ∑ i : Fin 3, zeroJumpQuadWitness (![8, 0, 0] i) <
      equipartitionCost zeroJumpQuadWitness 3 8 := by
  refine ⟨fun k hk ↦ ?_, fun h ↦ by have h0 := h 0; norm_num [zeroJumpQuadWitness] at h0,
    by norm_num [equipartitionCost_def, zeroJumpQuadWitness],
    by rw [Fin.sum_univ_three]; norm_num [equipartitionCost_def, zeroJumpQuadWitness]⟩
  have hk0 : k ≠ 0 := by omega
  have hk1 : k + 1 ≠ 0 := by omega
  have hk2 : k + 2 ≠ 0 := by omega
  simp only [zeroJumpQuadWitness, hk0, hk1, hk2, ↓reduceIte, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]; linarith

end ConcreteWitnesses

end Optimization
