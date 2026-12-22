module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Complementarity.Basic

import Mathlib.Tactic.Linarith

/-!
# Big-$M$ Linearization of Complementarity Constraints

This module develops the Fortuny-Amat and McCarl (1981) mixed-integer linear programming (MILP)
Big-$M$ reformulation of scalar and finite-dimensional complementarity constraints
`0 ≤ u`, `0 ≤ v`, `u * v = 0` over `ℝ`:

1. **Scalar Fortuny-Amat–McCarl Big-$M$ complementarity (`Optimization.SatisfiesComplBigM`)**:
   projection helpers, swap duality under `b ↦ 1 - b`, monotonicity in `(M₁, M₂)`, binary branch
   evaluations at `b = 0` and `b = 1`, unconditional soundness `u * v = 0` for arbitrary
   `M₁, M₂ : ℝ`, unconditional disjunctive characterization, canonical binary indicator witness
   `Optimization.complBigMBinary`, exact bounded equivalence under `0 ≤ M₁` and `0 ≤ M₂`, and
   strict-complementarity uniqueness (`0 < u + v`) versus degenerate ambiguity at `(u, v) = (0, 0)`.
2. **Vector / NCP / LCP and two-sided box KKT specializations**:
   coordinatewise lifting `Optimization.SatisfiesVecComplBigM`, soundness and bounded equivalence
   with `Complementarity.IsNCPSolution` and `Complementarity.IsLCPSolution`, explicit a priori
   matrix-entry slack Big-$M$ bounds `Optimization.lcpSlackBigM` on a primal box `0 ≤ x ≤ M₁`, and
   two-sided box-constraint KKT complementarity on `[lo, hi]` with natural primal Big-$M$ constant
   `hi - lo`, valid clique cut `bLo + bHi ≤ 1`, and dual multiplier orthogonality `μLo * μHi = 0`
   when `lo < hi`.
3. **Sharpness, LP relaxation gap, and failure-mode witnesses**:
   cutoff of valid complementary solutions under insufficient `M₁ < u` (`0 < u`), tight continuous
   LP relaxation product bound `u * v ≤ M₁ * M₂ / 4` on `b ∈ [0, 1]` attained at the fractional
   midpoint `(M₁ / 2, M₂ / 2, 1 / 2)`, sign-inverted unguarded Big-$M$ failure admitting
   `0 < u * v` at binary `b = 0`, and concrete numerical scalar and `Fin 2` LCP witnesses.

## Main declarations

- **Scalar complementarity Big-$M$ system**: `Optimization.SatisfiesComplBigM`,
  `Optimization.satisfiesComplBigM_swap_iff`, `Optimization.SatisfiesComplBigM.mono`,
  `Optimization.satisfiesComplBigM_zero_iff`, `Optimization.satisfiesComplBigM_one_iff`,
  `Optimization.SatisfiesComplBigM.mul_eq_zero`,
  `Optimization.exists_isBinary_satisfiesComplBigM_iff_or`,
  `Optimization.exists_isBinary_satisfiesComplBigM_iff`.
- **Canonical binary witness, uniqueness, and degenerate ambiguity**:
  `Optimization.complBigMBinary`, `Optimization.isBinary_complBigMBinary`,
  `Optimization.satisfiesComplBigM_complBigMBinary`,
  `Optimization.SatisfiesComplBigM.eq_one_of_u_pos`,
  `Optimization.SatisfiesComplBigM.eq_zero_of_v_pos`,
  `Optimization.existsUnique_isBinary_satisfiesComplBigM_of_add_pos`,
  `Optimization.satisfiesComplBigM_zero_zero_zero`,
  `Optimization.satisfiesComplBigM_zero_zero_one`,
  `Optimization.satisfiesComplBigM_zero_zero_ambiguous`.
- **Vector NCP/LCP bridges and box KKT complementarity**:
  `Optimization.SatisfiesVecComplBigM`, `Optimization.isNCPSolution_of_satisfiesVecComplBigM`,
  `Optimization.exists_satisfiesVecComplBigM_iff_isNCPSolution`,
  `Optimization.isLCPSolution_of_satisfiesVecComplBigM`,
  `Optimization.exists_satisfiesVecComplBigM_iff_isLCPSolution`,
  `Optimization.lcpSlackBigM`,
  `Optimization.exists_satisfiesVecComplBigM_lcpSlackBigM_iff_isLCPSolution`,
  `Optimization.exists_isBinary_satisfiesComplBigM_sub_lo_iff`,
  `Optimization.exists_isBinary_satisfiesComplBigM_hi_sub_iff`,
  `Optimization.box_kkt_complBigM_add_binary_le_one`,
  `Optimization.box_kkt_complBigM_mul_multipliers_eq_zero`.
- **Sharpness and relaxation-gap results**:
  `Optimization.not_exists_satisfiesComplBigM_of_lt`,
  `Optimization.SatisfiesComplBigM.mul_le_quarter_of_mem_Icc`,
  `Optimization.exists_lp_relaxation_complBigM_mul_pos`,
  `Optimization.exists_sign_inverted_complBigM_mul_pos`.

## References

* Amir Noori, Babak Tavassoli, Alireza Fereidunian, *Evaluation of Prosumer Networks for Peak
  Load Management in Iran: A Distributed Contextual Stochastic Optimization Approach*,
  arXiv:2409.00493 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace Optimization

/-! ### Scalar Fortuny-Amat–McCarl Big-$M$ complementarity -/

section ScalarComplementarity

/-- Scalar Fortuny-Amat–McCarl Big-$M$ complementarity system for variables `u, v : ℝ`, binary
disjunction indicator `b : ℝ`, and upper-bound constants `M₁, M₂ : ℝ`:
`0 ≤ u ∧ 0 ≤ v ∧ u ≤ M₁ * b ∧ v ≤ M₂ * (1 - b)`. -/
@[expose]
def SatisfiesComplBigM (M₁ M₂ u v b : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u ≤ M₁ * b ∧ v ≤ M₂ * (1 - b)

lemma satisfiesComplBigM_def (M₁ M₂ u v b : ℝ) :
    SatisfiesComplBigM M₁ M₂ u v b = (0 ≤ u ∧ 0 ≤ v ∧ u ≤ M₁ * b ∧ v ≤ M₂ * (1 - b)) := rfl

lemma satisfiesComplBigM_iff (M₁ M₂ u v b : ℝ) :
    SatisfiesComplBigM M₁ M₂ u v b ↔ 0 ≤ u ∧ 0 ≤ v ∧ u ≤ M₁ * b ∧ v ≤ M₂ * (1 - b) := Iff.rfl

/-- First nonnegativity projection `0 ≤ u` from `SatisfiesComplBigM M₁ M₂ u v b`. -/
theorem SatisfiesComplBigM.u_nonneg {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b) :
    0 ≤ u :=
  h.1

/-- Second nonnegativity projection `0 ≤ v` from `SatisfiesComplBigM M₁ M₂ u v b`. -/
theorem SatisfiesComplBigM.v_nonneg {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b) :
    0 ≤ v :=
  h.2.1

/-- Upper-bound projection `u ≤ M₁ * b` from `SatisfiesComplBigM M₁ M₂ u v b`. -/
theorem SatisfiesComplBigM.u_le {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b) :
    u ≤ M₁ * b :=
  h.2.2.1

/-- Upper-bound projection `v ≤ M₂ * (1 - b)` from `SatisfiesComplBigM M₁ M₂ u v b`. -/
theorem SatisfiesComplBigM.v_le {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b) :
    v ≤ M₂ * (1 - b) :=
  h.2.2.2

/-- Whenever `0 ≤ M₁` and `b ≤ 1`, `SatisfiesComplBigM M₁ M₂ u v b` implies `u ≤ M₁`. -/
theorem SatisfiesComplBigM.u_le_bound {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b)
    (hM₁ : 0 ≤ M₁) (hb : b ≤ 1) : u ≤ M₁ :=
  h.u_le.trans (mul_le_of_le_one_right hM₁ hb)

/-- Whenever `0 ≤ M₂` and `0 ≤ b`, `SatisfiesComplBigM M₁ M₂ u v b` implies `v ≤ M₂`. -/
theorem SatisfiesComplBigM.v_le_bound {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b)
    (hM₂ : 0 ≤ M₂) (hb : 0 ≤ b) : v ≤ M₂ :=
  h.v_le.trans (mul_le_of_le_one_right hM₂ (by linarith))

/-- Complement-swap duality: swapping `(u, v)` and `(M₁, M₂)` while replacing `b` with `1 - b`
preserves `SatisfiesComplBigM` identically. -/
theorem satisfiesComplBigM_swap_iff (M₁ M₂ u v b : ℝ) :
    SatisfiesComplBigM M₂ M₁ v u (1 - b) ↔ SatisfiesComplBigM M₁ M₂ u v b := by
  simp only [satisfiesComplBigM_iff, sub_sub_cancel]
  exact ⟨fun ⟨hv, hu, hvM, huM⟩ ↦ ⟨hu, hv, huM, hvM⟩,
    fun ⟨hu, hv, huM, hvM⟩ ↦ ⟨hv, hu, hvM, huM⟩⟩

/-- Swap symmetry projection from `SatisfiesComplBigM M₁ M₂ u v b` to `(M₂, M₁, v, u, 1 - b)`. -/
theorem SatisfiesComplBigM.swap {M₁ M₂ u v b : ℝ} (h : SatisfiesComplBigM M₁ M₂ u v b) :
    SatisfiesComplBigM M₂ M₁ v u (1 - b) :=
  (satisfiesComplBigM_swap_iff M₁ M₂ u v b).mpr h

/-- Monotonicity in the Big-$M$ constants across the continuous relaxation `b ∈ [0, 1]`. -/
theorem SatisfiesComplBigM.mono_of_mem_Icc {M₁ M₂ M₁' M₂' u v b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hM₁ : M₁ ≤ M₁') (hM₂ : M₂ ≤ M₂')
    (h : SatisfiesComplBigM M₁ M₂ u v b) :
    SatisfiesComplBigM M₁' M₂' u v b :=
  ⟨h.u_nonneg, h.v_nonneg,
    h.u_le.trans (mul_le_mul_of_nonneg_right hM₁ hb0),
    h.v_le.trans (mul_le_mul_of_nonneg_right hM₂ (sub_nonneg.mpr hb1))⟩

/-- Monotonicity in `(M₁, M₂)` for binary indicators `IsBinary b`. -/
theorem SatisfiesComplBigM.mono {M₁ M₂ M₁' M₂' u v b : ℝ}
    (hb : IsBinary b) (hM₁ : M₁ ≤ M₁') (hM₂ : M₂ ≤ M₂')
    (h : SatisfiesComplBigM M₁ M₂ u v b) :
    SatisfiesComplBigM M₁' M₂' u v b :=
  h.mono_of_mem_Icc hb.nonneg hb.le_one hM₁ hM₂

/-- Branch evaluation at `b = 0`: `SatisfiesComplBigM M₁ M₂ u v 0` holds iff
`u = 0 ∧ 0 ≤ v ∧ v ≤ M₂` (independent of `M₁`). -/
theorem satisfiesComplBigM_zero_iff (M₁ M₂ u v : ℝ) :
    SatisfiesComplBigM M₁ M₂ u v 0 ↔ u = 0 ∧ 0 ≤ v ∧ v ≤ M₂ := by
  simp only [satisfiesComplBigM_iff, mul_zero, sub_zero, mul_one]
  exact ⟨fun ⟨hu0, hv0, hule0, hvM⟩ ↦ ⟨le_antisymm hule0 hu0, hv0, hvM⟩,
    fun ⟨rfl, hv0, hvM⟩ ↦ ⟨le_rfl, hv0, le_rfl, hvM⟩⟩

/-- Branch evaluation at `b = 1`: `SatisfiesComplBigM M₁ M₂ u v 1` holds iff
`0 ≤ u ∧ u ≤ M₁ ∧ v = 0` (independent of `M₂`). -/
theorem satisfiesComplBigM_one_iff (M₁ M₂ u v : ℝ) :
    SatisfiesComplBigM M₁ M₂ u v 1 ↔ 0 ≤ u ∧ u ≤ M₁ ∧ v = 0 := by
  simp only [satisfiesComplBigM_iff, mul_one, sub_self, mul_zero]
  exact ⟨fun ⟨hu0, hv0, huM, hvle0⟩ ↦ ⟨hu0, huM, le_antisymm hvle0 hv0⟩,
    fun ⟨hu0, huM, rfl⟩ ↦ ⟨hu0, le_rfl, huM, le_rfl⟩⟩

/-- Unconditional disjunctive soundness: for any binary `b` satisfying `SatisfiesComplBigM`,
either `u = 0` or `v = 0`, with no sign assumptions on `M₁` or `M₂`. -/
theorem SatisfiesComplBigM.eq_zero_or_eq_zero {M₁ M₂ u v b : ℝ}
    (hb : IsBinary b) (h : SatisfiesComplBigM M₁ M₂ u v b) :
    u = 0 ∨ v = 0 := by
  rcases isBinary_iff b |>.mp hb with rfl | rfl
  · exact Or.inl ((satisfiesComplBigM_zero_iff M₁ M₂ u v).mp h).1
  · exact Or.inr ((satisfiesComplBigM_one_iff M₁ M₂ u v).mp h).2.2

/-- Unconditional complementarity soundness: for any binary `b` and arbitrary `M₁, M₂ : ℝ`,
`SatisfiesComplBigM M₁ M₂ u v b` forces `u * v = 0`. -/
theorem SatisfiesComplBigM.mul_eq_zero {M₁ M₂ u v b : ℝ}
    (hb : IsBinary b) (h : SatisfiesComplBigM M₁ M₂ u v b) :
    u * v = 0 :=
  _root_.mul_eq_zero.mpr (h.eq_zero_or_eq_zero hb)

/-- Exact disjunctive characterization (unconditional in `M₁, M₂`): a binary witness `b` exists iff
either `(u = 0 ∧ 0 ≤ v ∧ v ≤ M₂)` or `(0 ≤ u ∧ u ≤ M₁ ∧ v = 0)`. -/
theorem exists_isBinary_satisfiesComplBigM_iff_or (M₁ M₂ u v : ℝ) :
    (∃ b, IsBinary b ∧ SatisfiesComplBigM M₁ M₂ u v b) ↔
      (u = 0 ∧ 0 ≤ v ∧ v ≤ M₂) ∨ (0 ≤ u ∧ u ≤ M₁ ∧ v = 0) := by
  constructor
  · rintro ⟨b, hb, h⟩
    rcases isBinary_iff b |>.mp hb with rfl | rfl
    · exact Or.inl ((satisfiesComplBigM_zero_iff M₁ M₂ u v).mp h)
    · exact Or.inr ((satisfiesComplBigM_one_iff M₁ M₂ u v).mp h)
  · rintro (h0 | h1)
    · exact ⟨0, isBinary_zero, (satisfiesComplBigM_zero_iff M₁ M₂ u v).mpr h0⟩
    · exact ⟨1, isBinary_one, (satisfiesComplBigM_one_iff M₁ M₂ u v).mpr h1⟩

/-- Canonical binary indicator for Fortuny-Amat–McCarl complementarity: `0` when `u = 0` and `1`
when `u ≠ 0`. -/
@[expose]
noncomputable def complBigMBinary (u : ℝ) : ℝ :=
  if u = 0 then 0 else 1

lemma complBigMBinary_def (u : ℝ) :
    complBigMBinary u = if u = 0 then 0 else 1 := rfl

/-- `complBigMBinary u` is always binary (`0` or `1`). -/
theorem isBinary_complBigMBinary (u : ℝ) : IsBinary (complBigMBinary u) := by
  rw [complBigMBinary_def]
  split_ifs <;> [exact isBinary_zero; exact isBinary_one]

/-- When `u = 0`, `complBigMBinary u = 0`. -/
theorem complBigMBinary_of_eq_zero {u : ℝ} (hu : u = 0) : complBigMBinary u = 0 := by
  simp [complBigMBinary_def, hu]

/-- When `u ≠ 0`, `complBigMBinary u = 1`. -/
theorem complBigMBinary_of_ne_zero {u : ℝ} (hu : u ≠ 0) : complBigMBinary u = 1 := by
  simp [complBigMBinary_def, hu]

@[simp, grind =]
lemma complBigMBinary_eq_zero_iff (u : ℝ) : complBigMBinary u = 0 ↔ u = 0 := by
  rw [complBigMBinary_def]
  split_ifs with hu <;> simp [hu]

@[simp, grind =]
lemma complBigMBinary_eq_one_iff (u : ℝ) : complBigMBinary u = 1 ↔ u ≠ 0 := by
  rw [complBigMBinary_def]
  split_ifs with hu <;> simp [hu]

/-- Completeness via the canonical binary witness: if `0 ≤ u ≤ M₁`, `0 ≤ v ≤ M₂`, and `u * v = 0`,
then `complBigMBinary u` satisfies `SatisfiesComplBigM M₁ M₂ u v (complBigMBinary u)`. -/
theorem satisfiesComplBigM_complBigMBinary {M₁ M₂ u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M₁) (hvM : v ≤ M₂) (huv : u * v = 0) :
    SatisfiesComplBigM M₁ M₂ u v (complBigMBinary u) := by
  by_cases hu0 : u = 0
  · rw [complBigMBinary_of_eq_zero hu0, satisfiesComplBigM_zero_iff]
    exact ⟨hu0, hv, hvM⟩
  · rw [complBigMBinary_of_ne_zero hu0, satisfiesComplBigM_one_iff]
    exact ⟨hu, huM, (mul_eq_zero.mp huv).resolve_left hu0⟩

/-- Exact bounded complementarity characterization: when `0 ≤ M₁` and `0 ≤ M₂`, a binary Big-$M$
witness exists iff `0 ≤ u ∧ 0 ≤ v ∧ u ≤ M₁ ∧ v ≤ M₂ ∧ u * v = 0`. -/
theorem exists_isBinary_satisfiesComplBigM_iff {M₁ M₂ u v : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    (∃ b, IsBinary b ∧ SatisfiesComplBigM M₁ M₂ u v b) ↔
      0 ≤ u ∧ 0 ≤ v ∧ u ≤ M₁ ∧ v ≤ M₂ ∧ u * v = 0 := by
  refine ⟨?_, fun ⟨hu, hv, huM, hvM, huv⟩ ↦
    ⟨complBigMBinary u, isBinary_complBigMBinary u,
      satisfiesComplBigM_complBigMBinary hu hv huM hvM huv⟩⟩
  rintro ⟨b, hb, h⟩
  exact ⟨h.u_nonneg, h.v_nonneg, h.u_le_bound hM₁ hb.le_one,
    h.v_le_bound hM₂ hb.nonneg, h.mul_eq_zero hb⟩

/-- When `u ≠ 0`, any binary `b` satisfying `SatisfiesComplBigM M₁ M₂ u v b` equals `1`. -/
theorem SatisfiesComplBigM.eq_one_of_u_ne_zero {M₁ M₂ u v b : ℝ}
    (hu : u ≠ 0) (hb : IsBinary b) (h : SatisfiesComplBigM M₁ M₂ u v b) :
    b = 1 := by
  rcases isBinary_iff b |>.mp hb with rfl | rfl
  · exact absurd ((satisfiesComplBigM_zero_iff M₁ M₂ u v).mp h).1 hu
  · rfl

/-- When `0 < u`, any binary `b` satisfying `SatisfiesComplBigM M₁ M₂ u v b` equals `1`. -/
theorem SatisfiesComplBigM.eq_one_of_u_pos {M₁ M₂ u v b : ℝ}
    (hu : 0 < u) (hb : IsBinary b) (h : SatisfiesComplBigM M₁ M₂ u v b) :
    b = 1 :=
  h.eq_one_of_u_ne_zero hu.ne' hb

/-- When `v ≠ 0`, any binary `b` satisfying `SatisfiesComplBigM M₁ M₂ u v b` equals `0`. -/
theorem SatisfiesComplBigM.eq_zero_of_v_ne_zero {M₁ M₂ u v b : ℝ}
    (hv : v ≠ 0) (hb : IsBinary b) (h : SatisfiesComplBigM M₁ M₂ u v b) :
    b = 0 := by
  rcases isBinary_iff b |>.mp hb with rfl | rfl
  · rfl
  · exact absurd ((satisfiesComplBigM_one_iff M₁ M₂ u v).mp h).2.2 hv

/-- When `0 < v`, any binary `b` satisfying `SatisfiesComplBigM M₁ M₂ u v b` equals `0`. -/
theorem SatisfiesComplBigM.eq_zero_of_v_pos {M₁ M₂ u v b : ℝ}
    (hv : 0 < v) (hb : IsBinary b) (h : SatisfiesComplBigM M₁ M₂ u v b) :
    b = 0 :=
  h.eq_zero_of_v_ne_zero hv.ne' hb

/-- Strict-complementarity uniqueness: if `0 ≤ u ≤ M₁`, `0 ≤ v ≤ M₂`, `u * v = 0`, and
`0 < u + v`, there exists a unique binary `b` satisfying `SatisfiesComplBigM M₁ M₂ u v b`, namely
`complBigMBinary u`. -/
theorem existsUnique_isBinary_satisfiesComplBigM_of_add_pos {M₁ M₂ u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M₁) (hvM : v ≤ M₂)
    (huv : u * v = 0) (hstrict : 0 < u + v) :
    ∃! b, IsBinary b ∧ SatisfiesComplBigM M₁ M₂ u v b := by
  refine ⟨complBigMBinary u,
    ⟨isBinary_complBigMBinary u, satisfiesComplBigM_complBigMBinary hu hv huM hvM huv⟩, ?_⟩
  rintro b ⟨hb, hsat⟩
  by_cases hu0 : u = 0
  · have hvpos : 0 < v := by linarith
    rw [complBigMBinary_of_eq_zero hu0]
    exact hsat.eq_zero_of_v_pos hvpos hb
  · rw [complBigMBinary_of_ne_zero hu0]
    exact hsat.eq_one_of_u_ne_zero hu0 hb

/-- At the degenerate origin `(u, v) = (0, 0)`, `b = 0` satisfies `SatisfiesComplBigM M₁ M₂ 0 0 0`
whenever `0 ≤ M₂`. -/
theorem satisfiesComplBigM_zero_zero_zero {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂) :
    SatisfiesComplBigM M₁ M₂ 0 0 0 :=
  (satisfiesComplBigM_zero_iff M₁ M₂ 0 0).mpr ⟨rfl, le_rfl, hM₂⟩

/-- At the degenerate origin `(u, v) = (0, 0)`, `b = 1` satisfies `SatisfiesComplBigM M₁ M₂ 0 0 1`
whenever `0 ≤ M₁`. -/
theorem satisfiesComplBigM_zero_zero_one {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) :
    SatisfiesComplBigM M₁ M₂ 0 0 1 :=
  (satisfiesComplBigM_one_iff M₁ M₂ 0 0).mpr ⟨le_rfl, hM₁, rfl⟩

/-- Degenerate binary ambiguity at `(u, v) = (0, 0)`: when `0 ≤ M₁` and `0 ≤ M₂`, both `b = 0`
and `b = 1` satisfy `SatisfiesComplBigM M₁ M₂ 0 0 b`. -/
theorem satisfiesComplBigM_zero_zero_ambiguous {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    SatisfiesComplBigM M₁ M₂ 0 0 0 ∧ SatisfiesComplBigM M₁ M₂ 0 0 1 :=
  ⟨satisfiesComplBigM_zero_zero_zero hM₂, satisfiesComplBigM_zero_zero_one hM₁⟩

end ScalarComplementarity

/-! ### Vector complementarity, NCP/LCP bridges, and two-sided box KKT specialization -/

section VectorAndBoxComplementarity

/-- Coordinatewise Fortuny-Amat–McCarl Big-$M$ complementarity system for indexed vectors
`u, v, b : ι → ℝ` with coordinate upper-bound vectors `M₁, M₂ : ι → ℝ`. -/
@[expose]
def SatisfiesVecComplBigM {ι : Type*} (M₁ M₂ u v b : ι → ℝ) : Prop :=
  ∀ i, SatisfiesComplBigM (M₁ i) (M₂ i) (u i) (v i) (b i)

lemma satisfiesVecComplBigM_def {ι : Type*} (M₁ M₂ u v b : ι → ℝ) :
    SatisfiesVecComplBigM M₁ M₂ u v b =
      ∀ i, SatisfiesComplBigM (M₁ i) (M₂ i) (u i) (v i) (b i) := rfl

lemma satisfiesVecComplBigM_iff {ι : Type*} (M₁ M₂ u v b : ι → ℝ) :
    SatisfiesVecComplBigM M₁ M₂ u v b ↔
      ∀ i, SatisfiesComplBigM (M₁ i) (M₂ i) (u i) (v i) (b i) := Iff.rfl

/-- Coordinatewise swap symmetry for `SatisfiesVecComplBigM` under `b ↦ fun i ↦ 1 - b i`. -/
theorem satisfiesVecComplBigM_swap_iff {ι : Type*} (M₁ M₂ u v b : ι → ℝ) :
    SatisfiesVecComplBigM M₂ M₁ v u (fun i ↦ 1 - b i) ↔
      SatisfiesVecComplBigM M₁ M₂ u v b :=
  forall_congr' fun i ↦ satisfiesComplBigM_swap_iff (M₁ i) (M₂ i) (u i) (v i) (b i)

/-- Coordinatewise Big-$M$ monotonicity for `SatisfiesVecComplBigM` on binary vectors `b`. -/
theorem SatisfiesVecComplBigM.mono {ι : Type*} {M₁ M₂ M₁' M₂' u v b : ι → ℝ}
    (hb : ∀ i, IsBinary (b i)) (hM₁ : ∀ i, M₁ i ≤ M₁' i) (hM₂ : ∀ i, M₂ i ≤ M₂' i)
    (h : SatisfiesVecComplBigM M₁ M₂ u v b) :
    SatisfiesVecComplBigM M₁' M₂' u v b :=
  fun i ↦ (h i).mono (hb i) (hM₁ i) (hM₂ i)

/-- Unconditional NCP soundness: if `b` is coordinatewise binary and `(M₁, M₂, x, f x, b)`
satisfies `SatisfiesVecComplBigM`, then `x` solves `NCP(f)` regardless of `M₁, M₂`. -/
theorem isNCPSolution_of_satisfiesVecComplBigM {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    {M₁ M₂ x b : ι → ℝ} (hb : ∀ i, IsBinary (b i))
    (h : SatisfiesVecComplBigM M₁ M₂ x (f x) b) :
    Complementarity.IsNCPSolution f x := by
  rw [Complementarity.isNCPSolution_iff]
  exact ⟨fun i ↦ (h i).u_nonneg, fun i ↦ (h i).v_nonneg, fun i ↦ (h i).mul_eq_zero (hb i)⟩

/-- Exact bounded NCP equivalence: when `0 ≤ M₁ i` and `0 ≤ M₂ i` for all `i`, a coordinatewise
binary vector `b` satisfies `SatisfiesVecComplBigM M₁ M₂ x (f x) b` iff `x` solves `NCP(f)` and
satisfies the primal/image upper bounds `x ≤ M₁` and `f x ≤ M₂`. -/
theorem exists_satisfiesVecComplBigM_iff_isNCPSolution {ι : Type*}
    {f : (ι → ℝ) → (ι → ℝ)} {M₁ M₂ x : ι → ℝ}
    (hM₁ : ∀ i, 0 ≤ M₁ i) (hM₂ : ∀ i, 0 ≤ M₂ i) :
    (∃ b, (∀ i, IsBinary (b i)) ∧ SatisfiesVecComplBigM M₁ M₂ x (f x) b) ↔
      Complementarity.IsNCPSolution f x ∧ (∀ i, x i ≤ M₁ i) ∧ (∀ i, f x i ≤ M₂ i) := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨isNCPSolution_of_satisfiesVecComplBigM hb h,
      fun i ↦ (h i).u_le_bound (hM₁ i) (hb i).le_one,
      fun i ↦ (h i).v_le_bound (hM₂ i) (hb i).nonneg⟩
  · rintro ⟨hncp, hxM, hfxM⟩
    refine ⟨fun i ↦ complBigMBinary (x i), fun i ↦ isBinary_complBigMBinary (x i), fun i ↦ ?_⟩
    exact satisfiesComplBigM_complBigMBinary
      (hncp.nonneg i) (hncp.map_nonneg i) (hxM i) (hfxM i) (hncp.mul_eq_zero i)

/-- Strict-complementarity uniqueness for `NCP(f)`: if `x` solves `NCP(f)` with `x ≤ M₁`,
`f x ≤ M₂`, and `0 < x i + f x i` at every coordinate `i`, there is a unique coordinatewise binary
vector `b` satisfying `SatisfiesVecComplBigM M₁ M₂ x (f x) b`. -/
theorem existsUnique_satisfiesVecComplBigM_of_isNCPSolution {ι : Type*}
    {f : (ι → ℝ) → (ι → ℝ)} {M₁ M₂ x : ι → ℝ}
    (hncp : Complementarity.IsNCPSolution f x)
    (hxM : ∀ i, x i ≤ M₁ i) (hfxM : ∀ i, f x i ≤ M₂ i)
    (hstrict : ∀ i, 0 < x i + f x i) :
    ∃! b : ι → ℝ, (∀ i, IsBinary (b i)) ∧ SatisfiesVecComplBigM M₁ M₂ x (f x) b := by
  refine ⟨fun i ↦ complBigMBinary (x i),
    ⟨fun i ↦ isBinary_complBigMBinary (x i), fun i ↦
      satisfiesComplBigM_complBigMBinary
        (hncp.nonneg i) (hncp.map_nonneg i) (hxM i) (hfxM i) (hncp.mul_eq_zero i)⟩, ?_⟩
  rintro b ⟨hb, hsat⟩
  ext i
  exact (existsUnique_isBinary_satisfiesComplBigM_of_add_pos
    (hncp.nonneg i) (hncp.map_nonneg i) (hxM i) (hfxM i) (hncp.mul_eq_zero i) (hstrict i)).unique
    ⟨hb i, hsat i⟩
    ⟨isBinary_complBigMBinary (x i),
      satisfiesComplBigM_complBigMBinary
        (hncp.nonneg i) (hncp.map_nonneg i) (hxM i) (hfxM i) (hncp.mul_eq_zero i)⟩

/-- Unconditional LCP soundness: any coordinatewise binary solution to
`SatisfiesVecComplBigM M₁ M₂ x (M *ᵥ x + q) b` solves `LCP(M, q)`. -/
theorem isLCPSolution_of_satisfiesVecComplBigM {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q M₁ M₂ x b : ι → ℝ} (hb : ∀ i, IsBinary (b i))
    (h : SatisfiesVecComplBigM M₁ M₂ x (M *ᵥ x + q) b) :
    Complementarity.IsLCPSolution M q x :=
  (Complementarity.isLCPSolution_def M q x).mpr (isNCPSolution_of_satisfiesVecComplBigM hb h)

/-- Exact bounded LCP equivalence under `0 ≤ M₁` and `0 ≤ M₂`. -/
theorem exists_satisfiesVecComplBigM_iff_isLCPSolution {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q M₁ M₂ x : ι → ℝ}
    (hM₁ : ∀ i, 0 ≤ M₁ i) (hM₂ : ∀ i, 0 ≤ M₂ i) :
    (∃ b, (∀ i, IsBinary (b i)) ∧ SatisfiesVecComplBigM M₁ M₂ x (M *ᵥ x + q) b) ↔
      Complementarity.IsLCPSolution M q x ∧
        (∀ i, x i ≤ M₁ i) ∧ (∀ i, (M *ᵥ x + q) i ≤ M₂ i) := by
  rw [Complementarity.isLCPSolution_def]
  exact exists_satisfiesVecComplBigM_iff_isNCPSolution
    (f := fun v ↦ M *ᵥ v + q) (x := x) hM₁ hM₂

/-- Natural a priori nonnegative slack Big-$M$ vector for `LCP(M, q)` on a primal box `0 ≤ x ≤ M₁`:
`lcpSlackBigM M q M₁ i = max 0 ((∑ j, max (M i j) 0 * M₁ j) + q i)`. -/
@[expose]
noncomputable def lcpSlackBigM {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q M₁ : ι → ℝ) (i : ι) : ℝ :=
  max 0 ((∑ j, max (M i j) 0 * M₁ j) + q i)

lemma lcpSlackBigM_def {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q M₁ : ι → ℝ) (i : ι) :
    lcpSlackBigM M q M₁ i = max 0 ((∑ j, max (M i j) 0 * M₁ j) + q i) := rfl

lemma lcpSlackBigM_apply {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q M₁ : ι → ℝ) (i : ι) :
    lcpSlackBigM M q M₁ i = max 0 ((∑ j, max (M i j) 0 * M₁ j) + q i) := rfl

/-- `lcpSlackBigM M q M₁` is coordinatewise nonnegative. -/
theorem lcpSlackBigM_nonneg {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q M₁ : ι → ℝ) (i : ι) :
    0 ≤ lcpSlackBigM M q M₁ i :=
  le_max_left 0 _

/-- For every `x` in the nonnegative box `0 ≤ x ≤ M₁`, the affine LCP slack `M *ᵥ x + q` is bounded
coordinatewise above by `lcpSlackBigM M q M₁`. -/
theorem mulVec_add_le_lcpSlackBigM {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q : ι → ℝ) {M₁ x : ι → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hxM : ∀ j, x j ≤ M₁ j) (i : ι) :
    (M *ᵥ x + q) i ≤ lcpSlackBigM M q M₁ i := by
  rw [lcpSlackBigM_def]
  refine le_trans ?_ (le_max_right 0 _)
  simp only [Pi.add_apply, mulVec, dotProduct]
  refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) (q i)
  rcases le_total 0 (M i j) with hpos | hneg
  · rw [max_eq_left hpos]
    exact mul_le_mul_of_nonneg_left (hxM j) hpos
  · rw [max_eq_right hneg, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hneg (hx0 j)

/-- Exact LCP Big-$M$ reformulation with automatic slack bounds: when `0 ≤ M₁`, `x` solves
`LCP(M, q)` with `x ≤ M₁` iff a binary vector `b` satisfies
`SatisfiesVecComplBigM M₁ (lcpSlackBigM M q M₁) x (M *ᵥ x + q) b`. -/
theorem exists_satisfiesVecComplBigM_lcpSlackBigM_iff_isLCPSolution {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q M₁ x : ι → ℝ} (hM₁ : ∀ i, 0 ≤ M₁ i) :
    (∃ b, (∀ i, IsBinary (b i)) ∧
      SatisfiesVecComplBigM M₁ (lcpSlackBigM M q M₁) x (M *ᵥ x + q) b) ↔
      Complementarity.IsLCPSolution M q x ∧ ∀ i, x i ≤ M₁ i := by
  rw [exists_satisfiesVecComplBigM_iff_isLCPSolution hM₁ (lcpSlackBigM_nonneg M q M₁)]
  refine ⟨fun ⟨hlcp, hxM, _⟩ ↦ ⟨hlcp, hxM⟩, fun ⟨hlcp, hxM⟩ ↦ ⟨hlcp, hxM, fun i ↦ ?_⟩⟩
  rw [Complementarity.isLCPSolution_def] at hlcp
  exact mulVec_add_le_lcpSlackBigM M q hlcp.nonneg hxM i

/-- Two-sided box KKT lower-bound complementarity: for `lo ≤ x ≤ hi` and `0 ≤ MμLo`, the natural
primal Big-$M$ constant `hi - lo` makes `SatisfiesComplBigM MμLo (hi - lo) μLo (x - lo) b`
equivalent (up to binary existence) to `0 ≤ μLo ∧ μLo ≤ MμLo ∧ μLo * (x - lo) = 0`. -/
theorem exists_isBinary_satisfiesComplBigM_sub_lo_iff {lo hi x μLo MμLo : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hM : 0 ≤ MμLo) :
    (∃ b, IsBinary b ∧ SatisfiesComplBigM MμLo (hi - lo) μLo (x - lo) b) ↔
      0 ≤ μLo ∧ μLo ≤ MμLo ∧ μLo * (x - lo) = 0 := by
  rw [exists_isBinary_satisfiesComplBigM_iff hM (by linarith)]
  exact ⟨fun ⟨h1, _, h3, _, h5⟩ ↦ ⟨h1, h3, h5⟩,
    fun ⟨h1, h3, h5⟩ ↦ ⟨h1, by linarith, h3, by linarith, h5⟩⟩

/-- Two-sided box KKT upper-bound complementarity: for `lo ≤ x ≤ hi` and `0 ≤ MμHi`, the natural
primal Big-$M$ constant `hi - lo` makes `SatisfiesComplBigM MμHi (hi - lo) μHi (hi - x) b`
equivalent (up to binary existence) to `0 ≤ μHi ∧ μHi ≤ MμHi ∧ μHi * (hi - x) = 0`. -/
theorem exists_isBinary_satisfiesComplBigM_hi_sub_iff {lo hi x μHi MμHi : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hM : 0 ≤ MμHi) :
    (∃ b, IsBinary b ∧ SatisfiesComplBigM MμHi (hi - lo) μHi (hi - x) b) ↔
      0 ≤ μHi ∧ μHi ≤ MμHi ∧ μHi * (hi - x) = 0 := by
  rw [exists_isBinary_satisfiesComplBigM_iff hM (by linarith)]
  exact ⟨fun ⟨h1, _, h3, _, h5⟩ ↦ ⟨h1, h3, h5⟩,
    fun ⟨h1, h3, h5⟩ ↦ ⟨h1, by linarith, h3, by linarith, h5⟩⟩

/-- Combined two-sided box KKT complementarity equivalence on `[lo, hi]`. -/
theorem exists_isBinary_box_kkt_complBigM_iff {lo hi x μLo μHi MμLo MμHi : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hMLo : 0 ≤ MμLo) (hMHi : 0 ≤ MμHi) :
    ((∃ bLo, IsBinary bLo ∧ SatisfiesComplBigM MμLo (hi - lo) μLo (x - lo) bLo) ∧
      (∃ bHi, IsBinary bHi ∧ SatisfiesComplBigM MμHi (hi - lo) μHi (hi - x) bHi)) ↔
      (0 ≤ μLo ∧ μLo ≤ MμLo ∧ μLo * (x - lo) = 0) ∧
        (0 ≤ μHi ∧ μHi ≤ MμHi ∧ μHi * (hi - x) = 0) :=
  and_congr (exists_isBinary_satisfiesComplBigM_sub_lo_iff hlo hhi hMLo)
    (exists_isBinary_satisfiesComplBigM_hi_sub_iff hlo hhi hMHi)

/-- Valid clique cut for non-degenerate boxes `lo < hi`: lower and upper box KKT binary indicators
cannot simultaneously equal `1`, so `bLo + bHi ≤ 1`. -/
theorem box_kkt_complBigM_add_binary_le_one {lo hi x μLo μHi MμLo MμHi bLo bHi : ℝ}
    (hlt : lo < hi) (hbLo : IsBinary bLo) (hbHi : IsBinary bHi)
    (hLo : SatisfiesComplBigM MμLo (hi - lo) μLo (x - lo) bLo)
    (hHi : SatisfiesComplBigM MμHi (hi - lo) μHi (hi - x) bHi) :
    bLo + bHi ≤ 1 := by
  rcases isBinary_iff bLo |>.mp hbLo with rfl | rfl
  · linarith [hbHi.le_one]
  · rcases isBinary_iff bHi |>.mp hbHi with rfl | rfl
    · norm_num
    · have hxlo : x - lo = 0 :=
        ((satisfiesComplBigM_one_iff MμLo (hi - lo) μLo (x - lo)).mp hLo).2.2
      have hxhi : hi - x = 0 :=
        ((satisfiesComplBigM_one_iff MμHi (hi - lo) μHi (hi - x)).mp hHi).2.2
      linarith

/-- Dual multiplier orthogonality on non-degenerate boxes `lo < hi`: any binary solutions to the
lower and upper box Big-$M$ complementarity systems satisfy `μLo * μHi = 0`. -/
theorem box_kkt_complBigM_mul_multipliers_eq_zero {lo hi x μLo μHi MμLo MμHi bLo bHi : ℝ}
    (hlt : lo < hi) (hbLo : IsBinary bLo) (hbHi : IsBinary bHi)
    (hLo : SatisfiesComplBigM MμLo (hi - lo) μLo (x - lo) bLo)
    (hHi : SatisfiesComplBigM MμHi (hi - lo) μHi (hi - x) bHi) :
    μLo * μHi = 0 := by
  have hsum := box_kkt_complBigM_add_binary_le_one hlt hbLo hbHi hLo hHi
  rcases isBinary_iff bLo |>.mp hbLo with rfl | rfl
  · rw [((satisfiesComplBigM_zero_iff MμLo (hi - lo) μLo (x - lo)).mp hLo).1, zero_mul]
  · rcases isBinary_iff bHi |>.mp hbHi with rfl | rfl
    · rw [((satisfiesComplBigM_zero_iff MμHi (hi - lo) μHi (hi - x)).mp hHi).1, mul_zero]
    · norm_num at hsum

end VectorAndBoxComplementarity

/-! ### Sharpness, LP relaxation gap, and failure-mode witnesses -/

section SharpnessAndWitnesses

/-- Insufficient Big-$M$ cuts off valid complementarity points: whenever `0 < u` and `M₁ < u`, no
binary `b` satisfies `SatisfiesComplBigM M₁ M₂ u v b` for any `M₂, v : ℝ` (including `v = 0`). -/
theorem not_exists_satisfiesComplBigM_of_lt {M₁ M₂ u v : ℝ} (hu : 0 < u) (hM₁ : M₁ < u) :
    ¬ ∃ b, IsBinary b ∧ SatisfiesComplBigM M₁ M₂ u v b := by
  rintro ⟨b, hb, h⟩
  have hb1 : b = 1 := h.eq_one_of_u_pos hu hb
  subst hb1
  have hle : u ≤ M₁ := ((satisfiesComplBigM_one_iff M₁ M₂ u v).mp h).2.1
  linarith

/-- Nonnegative-constant corollary: whenever `0 ≤ M₁` and `M₁ < u`, no binary `b` satisfies
`SatisfiesComplBigM M₁ M₂ u v b`. -/
theorem not_exists_satisfiesComplBigM_of_nonneg_of_lt {M₁ M₂ u v : ℝ}
    (hM₁ : 0 ≤ M₁) (hlt : M₁ < u) :
    ¬ ∃ b, IsBinary b ∧ SatisfiesComplBigM M₁ M₂ u v b :=
  not_exists_satisfiesComplBigM_of_lt (lt_of_le_of_lt hM₁ hlt) hlt

/-- Symmetric cutoff under insufficient `M₂`: whenever `0 < v` and `M₂ < v`, no binary `b`
satisfies `SatisfiesComplBigM M₁ M₂ u v b`. -/
theorem not_exists_satisfiesComplBigM_of_lt_right {M₁ M₂ u v : ℝ} (hv : 0 < v) (hM₂ : M₂ < v) :
    ¬ ∃ b, IsBinary b ∧ SatisfiesComplBigM M₁ M₂ u v b := by
  rintro ⟨b, hb, h⟩
  exact not_exists_satisfiesComplBigM_of_lt hv hM₂ ⟨1 - b, hb.one_sub, h.swap⟩

/-- Concrete cutoff witness: `(u, v) = (2, 0)` is a valid complementary pair (`0 ≤ 2`, `0 ≤ 0`,
`2 * 0 = 0`), yet choosing `M₁ = 1 < 2` and `M₂ = 1` cuts it off completely. -/
private theorem not_exists_satisfiesComplBigM_cutoff_witness :
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 0 ∧ (2 : ℝ) * 0 = 0 ∧
      ¬ ∃ b, IsBinary b ∧ SatisfiesComplBigM 1 1 2 0 b :=
  ⟨by norm_num, le_rfl, mul_zero 2,
    not_exists_satisfiesComplBigM_of_lt (by norm_num) (by norm_num)⟩

/-- Sharpness of `0 < u` (or `0 ≤ M₁`) in `not_exists_satisfiesComplBigM_of_lt`: at
`(u, v) = (0, 0)` with `M₁ = -1 < 0 = u` and `M₂ = 1`, the binary choice `b = 0` remains
feasible. -/
private theorem exists_satisfiesComplBigM_neg_const_zero_witness :
    (-1 : ℝ) < 0 ∧ ∃ b, IsBinary b ∧ SatisfiesComplBigM (-1) 1 0 0 b :=
  ⟨by norm_num, 0, isBinary_zero, satisfiesComplBigM_zero_zero_zero (by norm_num)⟩

/-- Tight McCormick / AM–GM upper bound on the continuous LP relaxation (`b ∈ [0, 1]`): whenever
`0 ≤ M₁`, `0 ≤ M₂`, and `SatisfiesComplBigM M₁ M₂ u v b` holds with `b ∈ [0, 1]`, one has
`u * v ≤ M₁ * M₂ / 4`. -/
theorem SatisfiesComplBigM.mul_le_quarter_of_mem_Icc {M₁ M₂ u v b : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h : SatisfiesComplBigM M₁ M₂ u v b) :
    u * v ≤ M₁ * M₂ / 4 := by
  have hprod : u * v ≤ (M₁ * b) * (M₂ * (1 - b)) :=
    mul_le_mul h.u_le h.v_le h.v_nonneg (mul_nonneg hM₁ hb.1)
  have hquad : b * (1 - b) ≤ 1 / 4 := by
    have hsq : 0 ≤ (b - 1 / 2) ^ 2 := sq_nonneg (b - 1 / 2)
    nlinarith
  have hMprod : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
  calc
    u * v ≤ (M₁ * b) * (M₂ * (1 - b)) := hprod
    _ = (M₁ * M₂) * (b * (1 - b)) := by ring
    _ ≤ (M₁ * M₂) * (1 / 4) := mul_le_mul_of_nonneg_left hquad hMprod
    _ = M₁ * M₂ / 4 := by ring

/-- Explicit fractional midpoint witness on `b ∈ [0, 1]`: for `0 < M₁` and `0 < M₂`, setting
`u = M₁ / 2`, `v = M₂ / 2`, and `b = 1 / 2` satisfies `SatisfiesComplBigM M₁ M₂ u v b` while
attaining the maximum complementarity violation `u * v = M₁ * M₂ / 4 > 0`. -/
theorem lp_relaxation_complBigM_midpoint {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      SatisfiesComplBigM M₁ M₂ (M₁ / 2) (M₂ / 2) (1 / 2) ∧
      (M₁ / 2) * (M₂ / 2) = M₁ * M₂ / 4 ∧
      0 < (M₁ / 2) * (M₂ / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, by ring, by positivity⟩
  rw [satisfiesComplBigM_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Continuous LP relaxation gap (`b ∈ [0, 1]`): whenever `0 < M₁` and `0 < M₂`, there exist
`u, v` and `b ∈ [0, 1]` satisfying `SatisfiesComplBigM M₁ M₂ u v b` with
`u * v = M₁ * M₂ / 4 > 0`. -/
theorem exists_lp_relaxation_complBigM_mul_pos {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ∃ u v b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 ∧ SatisfiesComplBigM M₁ M₂ u v b ∧
      u * v = M₁ * M₂ / 4 ∧ 0 < u * v := by
  obtain ⟨hb, hsat, heq, hpos⟩ := lp_relaxation_complBigM_midpoint hM₁ hM₂
  exact ⟨M₁ / 2, M₂ / 2, 1 / 2, hb, hsat, heq, hpos⟩

/-- Sign-inverted / unguarded Big-$M$ failure: replacing `0 ≤ u` and `u ≤ M₁ * b` by the
sign-inverted inequality `-u ≤ M₁ * b` fails to enforce complementarity even on binary
`b ∈ {0, 1}`, admitting `u = M₁ > 0` and `v = M₂ > 0` with `u * v > 0` at `b = 0`. -/
theorem exists_sign_inverted_complBigM_mul_pos {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ∃ u v b : ℝ, IsBinary b ∧ -u ≤ M₁ * b ∧ 0 ≤ v ∧ v ≤ M₂ * (1 - b) ∧
      0 < u ∧ 0 < v ∧ 0 < u * v :=
  ⟨M₁, M₂, 0, isBinary_zero, by linarith, hM₂.le, by linarith, hM₁, hM₂, mul_pos hM₁ hM₂⟩

/-- Concrete two-dimensional `LCP(M, q)` Big-$M$ witness: for `M = 1` and `q = ![-1, 1]` on
`Fin 2`, the solution `x = ![1, 0]` with primal box `M₁ = ![2, 2]` and natural slack bound
`lcpSlackBigM M q M₁ = ![1, 3]` is certified by the unique binary vector `b = ![1, 0]`. -/
private theorem exists_satisfiesVecComplBigM_fin_two_lcp_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q M₁ x b : Fin 2 → ℝ),
      (∀ i, IsBinary (b i)) ∧
        SatisfiesVecComplBigM M₁ (lcpSlackBigM M q M₁) x (M *ᵥ x + q) b ∧
        Complementarity.IsLCPSolution M q x ∧
        b 0 = 1 ∧ b 1 = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let q : Fin 2 → ℝ := ![-1, 1]
  let M₁ : Fin 2 → ℝ := ![2, 2]
  let x : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → ℝ := ![1, 0]
  have hb : ∀ i, IsBinary (b i) := fun i ↦ by
    fin_cases i <;> [exact isBinary_one; exact isBinary_zero]
  have hsat : SatisfiesVecComplBigM M₁ (lcpSlackBigM M q M₁) x (M *ᵥ x + q) b := fun i ↦ by
    fin_cases i
    · rw [satisfiesComplBigM_iff, lcpSlackBigM_apply, Fin.sum_univ_two]
      norm_num [M, q, M₁, x, b]
    · rw [satisfiesComplBigM_iff, lcpSlackBigM_apply, Fin.sum_univ_two]
      norm_num [M, q, M₁, x, b]
  exact ⟨M, q, M₁, x, b, hb, hsat, isLCPSolution_of_satisfiesVecComplBigM hb hsat, rfl, rfl⟩

end SharpnessAndWitnesses

end Optimization
