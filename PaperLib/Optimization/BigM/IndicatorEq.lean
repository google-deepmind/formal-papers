module

public import PaperLib.Optimization.IntegerProgramming.BinaryKnapsack.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Big-$M$ Gated Affine Equalities and Monotone Binary Symmetry Chains

Reusable disjunctive and mixed-integer linear programming infrastructure over `ℝ` for:
1. Big-$M$ gated nonnegative affine equalities (`IsGatedAffineBigM`), encoding `y = fval` in the
   active state `z = 1` and `y = 0` in the inactive state `z = 0`, together with the sharp
   inactive-intercept condition `|fval| ≤ M` and explicit active-valid / inactive-infeasible
   separation when `|c| > M`;
2. Two-sided Big-$M$ residual relaxations (`IsTwoSidedBigM`) of indicator equalities
   `z = 1 → res = 0`;
3. Non-decreasing (`IsNonDecrBinaryChain`) and non-increasing (`IsNonIncrBinaryChain`) monotone
   binary symmetry-breaking chains on `Fin m → ℝ`, adjacent-difference linearizations, finite
   enumerations, exact reduction from `2 ^ m` binary assignments to `m + 1` canonical chains,
   priority-direction separation on `Fin 2 → ℝ`, and global-optimality preservation under
   `Equiv.Perm (Fin m)` symmetry invariance.

## Main declarations

- **Big-$M$ gated nonnegative affine equality**: `Optimization.IsGatedAffineBigM`,
  `Optimization.isGatedAffineBigM_one_iff`, `Optimization.isGatedAffineBigM_zero_iff`,
  `Optimization.isGatedAffineBigM_zero_iff_abs`, `Optimization.IsGatedAffineBigM.eq_zero_of_zero`,
  `Optimization.IsGatedAffineBigM.eq_of_one`,
  `Optimization.not_isGatedAffineBigM_zero_of_lt_abs`,
  `Optimization.isGatedAffineBigM_on_valid_off_infeasible`,
  `Optimization.exists_on_valid_off_infeasible_isGatedAffineBigM`,
  `Optimization.isGatedAffineBigM_iff_ite`, `Optimization.existsUnique_isGatedAffineBigM`.
- **Two-sided Big-$M$ residual relaxation**: `Optimization.IsTwoSidedBigM`,
  `Optimization.isTwoSidedBigM_one_iff`, `Optimization.isTwoSidedBigM_zero_iff`,
  `Optimization.isTwoSidedBigM_zero_iff_abs`, `Optimization.IsTwoSidedBigM.eq_zero_of_one`,
  `Optimization.IsTwoSidedBigM.abs_le_of_zero`,
  `Optimization.not_isTwoSidedBigM_zero_of_lt_abs`,
  `Optimization.isTwoSidedBigM_iff_eq_zero_of_one`,
  `Optimization.isGatedAffineBigM_iff_isTwoSidedBigM`.
- **Monotone binary symmetry-breaking chains & exact cardinality**:
  `Optimization.IsNonDecrBinaryChain`, `Optimization.isNonDecrBinaryChain_iff_succ`,
  `Optimization.IsNonIncrBinaryChain`, `Optimization.isNonIncrBinaryChain_iff_succ`,
  `Optimization.isNonIncrBinaryChain_iff_isSymmetryBroken`,
  `Optimization.binaryVecFinset`,
  `Optimization.mem_binaryVecFinset_iff`, `Optimization.card_binaryVecFinset`,
  `Optimization.nonDecrBinaryChainVec`, `Optimization.nonIncrBinaryChainVec`,
  `Optimization.sum_nonDecrBinaryChainVec`, `Optimization.sum_nonIncrBinaryChainVec`,
  `Optimization.nonDecrBinaryChainVec_injective`, `Optimization.nonIncrBinaryChainVec_injective`,
  `Optimization.isNonDecrBinaryChain_iff_exists_eq`,
  `Optimization.isNonIncrBinaryChain_iff_exists_eq`,
  `Optimization.nonDecrBinaryFinset`, `Optimization.nonIncrBinaryFinset`,
  `Optimization.mem_nonDecrBinaryFinset_iff`, `Optimization.card_nonDecrBinaryFinset`,
  `Optimization.mem_nonIncrBinaryFinset_iff`, `Optimization.card_nonIncrBinaryFinset`,
  `Optimization.card_nonDecrBinaryFinset_lt_binaryVecFinset`,
  `Optimization.card_nonIncrBinaryFinset_lt_binaryVecFinset`,
  `Optimization.nonIncr_vs_nonDecr_fin2_separation`,
  `Optimization.exists_perm_isNonIncrBinaryChain`, `Optimization.exists_perm_isNonDecrBinaryChain`,
  `Optimization.isMinOn_isNonIncrBinaryChain_comp_of_permInvariant`,
  `Optimization.isMinOn_isNonDecrBinaryChain_comp_of_permInvariant`,
  `Optimization.isMinOn_isNonIncrBinaryChain_of_permInvariant`,
  `Optimization.isMinOn_isNonDecrBinaryChain_of_permInvariant`.

## References

* Tomasz Janus, Bogumil Ulanicki, Kegong Diao, *Optimal Scheduling of Variable Speed Pumps Using
  Mixed Integer Linear Programming -- Towards An Automated Approach*, arXiv:2309.04715 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Big-$M$ gated nonnegative affine equalities -/

section GatedAffineBigM

/-- Big-$M$ gated nonnegative affine equality system coupling a binary status `z ∈ {0, 1}`, an
affine expression value `fval`, and a nonnegative output `y`:
`(z - 1) * M ≤ fval - y ≤ (1 - z) * M` and `0 ≤ y ≤ z * M`. -/
def IsGatedAffineBigM (M fval z y : ℝ) : Prop :=
  IsBinary z ∧ (z - 1) * M ≤ fval - y ∧ fval - y ≤ (1 - z) * M ∧ 0 ≤ y ∧ y ≤ z * M

lemma isGatedAffineBigM_def (M fval z y : ℝ) :
    IsGatedAffineBigM M fval z y =
      (IsBinary z ∧ (z - 1) * M ≤ fval - y ∧ fval - y ≤ (1 - z) * M ∧ 0 ≤ y ∧ y ≤ z * M) := rfl

@[simp, grind =]
lemma isGatedAffineBigM_iff {M fval z y : ℝ} :
    IsGatedAffineBigM M fval z y ↔
      IsBinary z ∧ (z - 1) * M ≤ fval - y ∧ fval - y ≤ (1 - z) * M ∧ 0 ≤ y ∧ y ≤ z * M :=
  Iff.rfl

/-- Every solution of `IsGatedAffineBigM M fval z y` has binary indicator `z`. -/
theorem IsGatedAffineBigM.isBinary {M fval z y : ℝ} (h : IsGatedAffineBigM M fval z y) :
    IsBinary z :=
  h.1

/-- Every solution of `IsGatedAffineBigM M fval z y` has nonnegative output `0 ≤ y`. -/
theorem IsGatedAffineBigM.nonneg {M fval z y : ℝ} (h : IsGatedAffineBigM M fval z y) :
    0 ≤ y :=
  h.2.2.2.1

/-- Increasing the Big-$M$ constant preserves `IsGatedAffineBigM`. -/
theorem IsGatedAffineBigM.mono {M M' fval z y : ℝ}
    (h : IsGatedAffineBigM M fval z y) (hMM : M ≤ M') :
    IsGatedAffineBigM M' fval z y := by
  rcases isGatedAffineBigM_iff.mp h with ⟨hz, hlo, hhi, hy0, hyM⟩
  have hz0 : 0 ≤ z := hz.nonneg
  have hz1 : z ≤ 1 := hz.le_one
  refine ⟨hz, ?_, ?_, hy0, hyM.trans (mul_le_mul_of_nonneg_left hMM hz0)⟩
  · exact (mul_le_mul_of_nonpos_left hMM (sub_nonpos.mpr hz1)).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_left hMM (sub_nonneg.mpr hz1))

/-- Active-state (`z = 1`) exactness of `IsGatedAffineBigM`: at `z = 1`, the gated Big-$M$ system
holds if and only if `y = fval` and `0 ≤ fval ≤ M`. -/
theorem isGatedAffineBigM_one_iff {M fval y : ℝ} :
    IsGatedAffineBigM M fval 1 y ↔ y = fval ∧ 0 ≤ fval ∧ fval ≤ M := by
  rw [isGatedAffineBigM_iff]
  refine ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ?_, fun ⟨hy, hf0, hfM⟩ ↦ ?_⟩
  · have hy : y = fval := by linarith
    exact ⟨hy, by linarith, by linarith⟩
  · exact ⟨isBinary_one, by linarith, by linarith, by linarith, by linarith⟩

/-- Inactive-state (`z = 0`) characterization of `IsGatedAffineBigM`: at `z = 0`, the gated Big-$M$
system holds if and only if `y = 0` and `-M ≤ fval ≤ M`. -/
theorem isGatedAffineBigM_zero_iff {M fval y : ℝ} :
    IsGatedAffineBigM M fval 0 y ↔ y = 0 ∧ -M ≤ fval ∧ fval ≤ M := by
  rw [isGatedAffineBigM_iff]
  refine ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ?_, fun ⟨hy, hlo, hhi⟩ ↦ ?_⟩
  · have hy : y = 0 := by linarith
    exact ⟨hy, by linarith, by linarith⟩
  · exact ⟨isBinary_zero, by linarith, by linarith, by linarith, by linarith⟩

/-- Absolute-value inactive-state (`z = 0`) characterization of `IsGatedAffineBigM`: at `z = 0`,
the gated Big-$M$ system holds if and only if `y = 0` and `|fval| ≤ M`. -/
theorem isGatedAffineBigM_zero_iff_abs {M fval y : ℝ} :
    IsGatedAffineBigM M fval 0 y ↔ y = 0 ∧ |fval| ≤ M := by
  rw [isGatedAffineBigM_zero_iff, abs_le]

/-- In the inactive state `z = 0`, any `y` satisfying `IsGatedAffineBigM M fval 0 y` vanishes. -/
theorem IsGatedAffineBigM.eq_zero_of_zero {M fval y : ℝ} (h : IsGatedAffineBigM M fval 0 y) :
    y = 0 :=
  (isGatedAffineBigM_zero_iff.mp h).1

/-- In the active state `z = 1`, any `y` satisfying `IsGatedAffineBigM M fval 1 y` equals `fval`. -/
theorem IsGatedAffineBigM.eq_of_one {M fval y : ℝ} (h : IsGatedAffineBigM M fval 1 y) :
    y = fval :=
  (isGatedAffineBigM_one_iff.mp h).1

/-- Inactive-state infeasibility when `M < |c|`: if the Big-$M$ constant is strictly smaller than
`|c|`, no scalar `y` satisfies `IsGatedAffineBigM M c 0 y`. -/
theorem not_isGatedAffineBigM_zero_of_lt_abs {M c : ℝ} (hM : M < |c|) (y : ℝ) :
    ¬ IsGatedAffineBigM M c 0 y := by
  rw [isGatedAffineBigM_zero_iff_abs]
  rintro ⟨_, hc⟩
  linarith

/-- Sharpness of inactive-intercept Big-$M$ scaling: there exist affine parameters `(m_q, m_s, c)`,
active upper bound `B`, Big-$M$ constant `M`, and active point `(q, s)` with `0 < B`, `B < M`,
`M < |c|`, and `0 ≤ m_q * q + m_s * s + c ≤ B` such that `IsGatedAffineBigM` holds in the active
state `z = 1` at `(q, s)` with `y = m_q * q + m_s * s + c`, while at `(q, s) = (0, 0)` no `y : ℝ`
satisfies `IsGatedAffineBigM M (m_q * 0 + m_s * 0 + c) 0 y`. -/
theorem exists_on_valid_off_infeasible_isGatedAffineBigM :
    ∃ m_q m_s c B M q s : ℝ,
      0 < B ∧ B < M ∧ M < |c| ∧
      0 ≤ m_q * q + m_s * s + c ∧ m_q * q + m_s * s + c ≤ B ∧
      IsGatedAffineBigM M (m_q * q + m_s * s + c) 1 (m_q * q + m_s * s + c) ∧
      ∀ y : ℝ, ¬ IsGatedAffineBigM M (m_q * 0 + m_s * 0 + c) 0 y := by
  refine ⟨3, 2, -4, 2, 3, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, fun y ↦ ?_⟩
  · rw [isGatedAffineBigM_one_iff]
    norm_num
  · simpa using not_isGatedAffineBigM_zero_of_lt_abs (M := 3) (c := -4) (by norm_num) y

/-- Exact conditional-output characterization of `IsGatedAffineBigM`: if `z` is binary,
`0 ≤ fval_on ≤ M`, `|fval| ≤ M` when `z = 0`, and `fval = fval_on` when `z = 1`, then
`IsGatedAffineBigM M fval z y` holds if and only if `y = if z = 1 then fval_on else 0`. -/
theorem isGatedAffineBigM_iff_ite {M fval fval_on z y : ℝ}
    (hz : IsBinary z) (h0 : 0 ≤ fval_on) (hM : fval_on ≤ M)
    (hoff : z = 0 → |fval| ≤ M) (hon : z = 1 → fval = fval_on) :
    IsGatedAffineBigM M fval z y ↔ y = if z = 1 then fval_on else 0 := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · rw [isGatedAffineBigM_zero_iff_abs]
    simp [hoff rfl]
  · rw [hon rfl, isGatedAffineBigM_one_iff]
    simp [h0, hM]

/-- Existence and uniqueness of the gated output `y` under valid active and inactive Big-$M$
bounds. -/
theorem existsUnique_isGatedAffineBigM {M fval fval_on z : ℝ}
    (hz : IsBinary z) (h0 : 0 ≤ fval_on) (hM : fval_on ≤ M)
    (hoff : z = 0 → |fval| ≤ M) (hon : z = 1 → fval = fval_on) :
    ∃! y : ℝ, IsGatedAffineBigM M fval z y := by
  refine ⟨if z = 1 then fval_on else 0,
    (isGatedAffineBigM_iff_ite hz h0 hM hoff hon).mpr rfl,
    fun y hy ↦ (isGatedAffineBigM_iff_ite hz h0 hM hoff hon).mp hy⟩

end GatedAffineBigM

/-! ### Two-sided Big-$M$ residual relaxations -/

section TwoSidedBigM

/-- Two-sided Big-$M$ residual relaxation of the indicator equality `z = 1 → res = 0`:
`z ∈ {0, 1}` and `-(1 - z) * M ≤ res ≤ (1 - z) * M`. -/
def IsTwoSidedBigM (M res z : ℝ) : Prop :=
  IsBinary z ∧ -(1 - z) * M ≤ res ∧ res ≤ (1 - z) * M

lemma isTwoSidedBigM_def (M res z : ℝ) :
    IsTwoSidedBigM M res z = (IsBinary z ∧ -(1 - z) * M ≤ res ∧ res ≤ (1 - z) * M) := rfl

@[simp, grind =]
lemma isTwoSidedBigM_iff {M res z : ℝ} :
    IsTwoSidedBigM M res z ↔ IsBinary z ∧ -(1 - z) * M ≤ res ∧ res ≤ (1 - z) * M := Iff.rfl

/-- Every solution of `IsTwoSidedBigM M res z` has binary indicator `z`. -/
theorem IsTwoSidedBigM.isBinary {M res z : ℝ} (h : IsTwoSidedBigM M res z) : IsBinary z :=
  h.1

/-- Increasing the Big-$M$ constant preserves `IsTwoSidedBigM`. -/
theorem IsTwoSidedBigM.mono {M M' res z : ℝ}
    (h : IsTwoSidedBigM M res z) (hMM : M ≤ M') :
    IsTwoSidedBigM M' res z := by
  rcases isTwoSidedBigM_iff.mp h with ⟨hz, hlo, hhi⟩
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz.le_one
  have hbound : (1 - z) * M ≤ (1 - z) * M' := mul_le_mul_of_nonneg_left hMM h1z
  exact ⟨hz, by linarith, hhi.trans hbound⟩

/-- Active-state (`z = 1`) exactness of `IsTwoSidedBigM`: at `z = 1`, the two-sided Big-$M$ system
holds if and only if `res = 0`. -/
theorem isTwoSidedBigM_one_iff {M res : ℝ} :
    IsTwoSidedBigM M res 1 ↔ res = 0 := by
  rw [isTwoSidedBigM_iff]
  exact ⟨fun ⟨_, hlo, hhi⟩ ↦ by linarith, fun h ↦ ⟨isBinary_one, by linarith, by linarith⟩⟩

/-- Inactive-state (`z = 0`) characterization of `IsTwoSidedBigM`: at `z = 0`, the two-sided Big-$M$
system holds if and only if `-M ≤ res ≤ M`. -/
theorem isTwoSidedBigM_zero_iff {M res : ℝ} :
    IsTwoSidedBigM M res 0 ↔ -M ≤ res ∧ res ≤ M := by
  rw [isTwoSidedBigM_iff]
  exact ⟨fun ⟨_, hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨isBinary_zero, by linarith, by linarith⟩⟩

/-- Absolute-value inactive-state (`z = 0`) characterization of `IsTwoSidedBigM`: at `z = 0`, the
two-sided Big-$M$ system holds if and only if `|res| ≤ M`. -/
theorem isTwoSidedBigM_zero_iff_abs {M res : ℝ} :
    IsTwoSidedBigM M res 0 ↔ |res| ≤ M := by
  rw [isTwoSidedBigM_zero_iff, abs_le]

/-- In the active state `z = 1`, `IsTwoSidedBigM M res 1` forces `res = 0`. -/
theorem IsTwoSidedBigM.eq_zero_of_one {M res : ℝ} (h : IsTwoSidedBigM M res 1) :
    res = 0 :=
  isTwoSidedBigM_one_iff.mp h

/-- In the inactive state `z = 0`, `IsTwoSidedBigM M res 0` implies `|res| ≤ M`. -/
theorem IsTwoSidedBigM.abs_le_of_zero {M res : ℝ} (h : IsTwoSidedBigM M res 0) :
    |res| ≤ M :=
  isTwoSidedBigM_zero_iff_abs.mp h

/-- Inactive-state infeasibility of `IsTwoSidedBigM`: when `M < |res|`, `IsTwoSidedBigM M res 0`
cannot hold. -/
theorem not_isTwoSidedBigM_zero_of_lt_abs {M res : ℝ} (hM : M < |res|) :
    ¬ IsTwoSidedBigM M res 0 := by
  rw [isTwoSidedBigM_zero_iff_abs]
  linarith

/-- Exactness of `IsTwoSidedBigM` for the indicator equality `z = 1 → res = 0` under binary `z`
and inactive residual bound `z = 0 → |res| ≤ M`. -/
theorem isTwoSidedBigM_iff_eq_zero_of_one {M res z : ℝ}
    (hz : IsBinary z) (hoff : z = 0 → |res| ≤ M) :
    IsTwoSidedBigM M res z ↔ (z = 1 → res = 0) := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · rw [isTwoSidedBigM_zero_iff_abs]
    simp [hoff rfl]
  · rw [isTwoSidedBigM_one_iff]
    simp

/-- Decomposition of `IsGatedAffineBigM M fval z y` into `IsTwoSidedBigM M (fval - y) z` and the
binary-scaled nonnegativity box `0 ≤ y ≤ z * M`. -/
theorem isGatedAffineBigM_iff_isTwoSidedBigM {M fval z y : ℝ} :
    IsGatedAffineBigM M fval z y ↔ IsTwoSidedBigM M (fval - y) z ∧ 0 ≤ y ∧ y ≤ z * M := by
  rw [isGatedAffineBigM_iff, isTwoSidedBigM_iff]
  refine ⟨fun ⟨hz, hlo, hhi, hy0, hyM⟩ ↦ ⟨⟨hz, by linarith, hhi⟩, hy0, hyM⟩,
    fun ⟨⟨hz, hlo, hhi⟩, hy0, hyM⟩ ↦ ⟨hz, by linarith, hhi, hy0, hyM⟩⟩

end TwoSidedBigM

/-! ### Monotone binary symmetry-breaking chains and exact `m + 1` cardinality -/

section MonotoneBinaryChains

/-- Non-decreasing binary symmetry-breaking chain on `Fin m → ℝ`: every entry is in `{0, 1}` and
`i ≤ j → n i ≤ n j` (so active `1`s form a contiguous suffix). -/
def IsNonDecrBinaryChain {m : ℕ} (n : Fin m → ℝ) : Prop :=
  IsBinaryVec n ∧ ∀ i j : Fin m, i ≤ j → n i ≤ n j

lemma isNonDecrBinaryChain_def {m : ℕ} (n : Fin m → ℝ) :
    IsNonDecrBinaryChain n = (IsBinaryVec n ∧ ∀ i j : Fin m, i ≤ j → n i ≤ n j) := rfl

@[simp, grind =]
lemma isNonDecrBinaryChain_iff {m : ℕ} {n : Fin m → ℝ} :
    IsNonDecrBinaryChain n ↔ IsBinaryVec n ∧ ∀ i j : Fin m, i ≤ j → n i ≤ n j := Iff.rfl

/-- Every non-decreasing binary chain is a binary vector. -/
theorem IsNonDecrBinaryChain.isBinaryVec {m : ℕ} {n : Fin m → ℝ} (h : IsNonDecrBinaryChain n) :
    IsBinaryVec n :=
  h.1

/-- Every non-decreasing binary chain is `Monotone`. -/
theorem IsNonDecrBinaryChain.monotone {m : ℕ} {n : Fin m → ℝ} (h : IsNonDecrBinaryChain n) :
    Monotone n :=
  fun i j hij ↦ h.2 i j hij

/-- Adjacent-difference MILP characterization of `IsNonDecrBinaryChain`: `n` is a non-decreasing
binary chain if and only if `n` is binary and `-n_{j+1} + n_j ≤ 0` for all `j : Fin (m - 1)`. -/
theorem isNonDecrBinaryChain_iff_succ {m : ℕ} {n : Fin m → ℝ} :
    IsNonDecrBinaryChain n ↔
      IsBinaryVec n ∧ ∀ j : Fin (m - 1), -n ⟨j.val + 1, by omega⟩ + n ⟨j.val, by omega⟩ ≤ 0 := by
  rw [isNonDecrBinaryChain_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmono j ↦ ?_, fun hsucc i j hij ↦ ?_⟩
  · have hle : (⟨j.val, by omega⟩ : Fin m) ≤ ⟨j.val + 1, by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_succ j.val)
    linarith [hmono ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ hle]
  · have aux : ∀ d : ℕ, ∀ r : Fin m, r.val = i.val + d → n i ≤ n r := by
      intro d
      induction d with
      | zero =>
        intro r hr
        rw [Fin.ext (by omega : i.val = r.val)]
      | succ d ih =>
        intro r hr
        have hrLt : r.val < m := r.isLt
        let mid : Fin m := ⟨i.val + d, by omega⟩
        have hstep := hsucc ⟨i.val + d, by omega⟩
        have hmid : (⟨i.val + d, by omega⟩ : Fin m) = mid := rfl
        have hnext : (⟨i.val + d + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        rw [hmid, hnext] at hstep
        exact (ih mid rfl).trans (by linarith)
    exact aux (j.val - i.val) j (by have := Fin.le_def.mp hij; omega)

/-- Non-increasing binary symmetry-breaking chain on `Fin m → ℝ`: every entry is in `{0, 1}` and
`i ≤ j → n j ≤ n i` (so active `1`s form a contiguous prefix). -/
def IsNonIncrBinaryChain {m : ℕ} (n : Fin m → ℝ) : Prop :=
  IsBinaryVec n ∧ ∀ i j : Fin m, i ≤ j → n j ≤ n i

lemma isNonIncrBinaryChain_def {m : ℕ} (n : Fin m → ℝ) :
    IsNonIncrBinaryChain n = (IsBinaryVec n ∧ ∀ i j : Fin m, i ≤ j → n j ≤ n i) := rfl

@[simp, grind =]
lemma isNonIncrBinaryChain_iff {m : ℕ} {n : Fin m → ℝ} :
    IsNonIncrBinaryChain n ↔ IsBinaryVec n ∧ ∀ i j : Fin m, i ≤ j → n j ≤ n i := Iff.rfl

/-- Every non-increasing binary chain is a binary vector. -/
theorem IsNonIncrBinaryChain.isBinaryVec {m : ℕ} {n : Fin m → ℝ} (h : IsNonIncrBinaryChain n) :
    IsBinaryVec n :=
  h.1

/-- Every non-increasing binary chain is `Antitone`. -/
theorem IsNonIncrBinaryChain.antitone {m : ℕ} {n : Fin m → ℝ} (h : IsNonIncrBinaryChain n) :
    Antitone n :=
  fun i j hij ↦ h.2 i j hij

/-- Adjacent-difference MILP characterization of `IsNonIncrBinaryChain`: `n` is a non-increasing
binary chain if and only if `n` is binary and `n_{j+1} - n_j ≤ 0` for all `j : Fin (m - 1)`. -/
theorem isNonIncrBinaryChain_iff_succ {m : ℕ} {n : Fin m → ℝ} :
    IsNonIncrBinaryChain n ↔
      IsBinaryVec n ∧ ∀ j : Fin (m - 1), n ⟨j.val + 1, by omega⟩ - n ⟨j.val, by omega⟩ ≤ 0 := by
  rw [isNonIncrBinaryChain_iff]
  refine and_congr_right fun _ ↦ ⟨fun hanti j ↦ ?_, fun hsucc i j hij ↦ ?_⟩
  · have hle : (⟨j.val, by omega⟩ : Fin m) ≤ ⟨j.val + 1, by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_succ j.val)
    linarith [hanti ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ hle]
  · have aux : ∀ d : ℕ, ∀ r : Fin m, r.val = i.val + d → n r ≤ n i := by
      intro d
      induction d with
      | zero =>
        intro r hr
        rw [Fin.ext (by omega : r.val = i.val)]
      | succ d ih =>
        intro r hr
        have hrLt : r.val < m := r.isLt
        let mid : Fin m := ⟨i.val + d, by omega⟩
        have hstep := hsucc ⟨i.val + d, by omega⟩
        have hmid : (⟨i.val + d, by omega⟩ : Fin m) = mid := rfl
        have hnext : (⟨i.val + d + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        rw [hmid, hnext] at hstep
        exact (by linarith : n r ≤ n mid).trans (ih mid rfl)
    exact aux (j.val - i.val) j (by have := Fin.le_def.mp hij; omega)

/-- Equivalence between `IsNonIncrBinaryChain n` and single-orbit `IsSymmetryBroken` on binary
vectors over `Fin m`. -/
theorem isNonIncrBinaryChain_iff_isSymmetryBroken {m : ℕ} {n : Fin m → ℝ} :
    IsNonIncrBinaryChain n ↔ IsBinaryVec n ∧ IsSymmetryBroken (fun _ : Fin m ↦ ()) n := by
  rw [isNonIncrBinaryChain_iff, isSymmetryBroken_iff]
  exact and_congr_right fun _ ↦ ⟨fun h i j _ hij ↦ h i j hij, fun h i j hij ↦ h i j rfl hij⟩

/-- Reversing indices via `Fin.revPerm` exchanges `IsNonDecrBinaryChain` and
`IsNonIncrBinaryChain`. -/
theorem isNonDecrBinaryChain_comp_revPerm_iff {m : ℕ} {n : Fin m → ℝ} :
    IsNonDecrBinaryChain (n ∘ Fin.revPerm) ↔ IsNonIncrBinaryChain n := by
  rw [isNonDecrBinaryChain_iff, isNonIncrBinaryChain_iff, isBinaryVec_comp_equiv_iff Fin.revPerm]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    simpa [Function.comp_apply, Fin.revPerm_apply] using h j.rev i.rev hrev
  · have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    simpa [Function.comp_apply, Fin.revPerm_apply] using h j.rev i.rev hrev

/-- Reversing indices via `Fin.revPerm` exchanges `IsNonIncrBinaryChain` and
`IsNonDecrBinaryChain`. -/
theorem isNonIncrBinaryChain_comp_revPerm_iff {m : ℕ} {n : Fin m → ℝ} :
    IsNonIncrBinaryChain (n ∘ Fin.revPerm) ↔ IsNonDecrBinaryChain n := by
  have h := isNonDecrBinaryChain_comp_revPerm_iff (n := n ∘ Fin.revPerm)
  have hcomp : (n ∘ Fin.revPerm) ∘ Fin.revPerm = n := by
    ext i
    simp [Function.comp_apply]
  rwa [hcomp, iff_comm] at h

/-- Finite set of all `{0, 1}`-valued real vectors in `Fin m → ℝ`. -/
noncomputable def binaryVecFinset (m : ℕ) : Finset (Fin m → ℝ) :=
  Finset.univ.map ⟨PaperLib.Optimization.boolToBinaryVec,
    PaperLib.Optimization.boolToBinaryVec_injective⟩

lemma binaryVecFinset_def (m : ℕ) :
    binaryVecFinset m = Finset.univ.map ⟨PaperLib.Optimization.boolToBinaryVec,
      PaperLib.Optimization.boolToBinaryVec_injective⟩ := rfl

@[simp, grind =]
lemma mem_binaryVecFinset_iff {m : ℕ} {n : Fin m → ℝ} :
    n ∈ binaryVecFinset m ↔ IsBinaryVec n := by
  rw [binaryVecFinset_def, Finset.mem_map]
  refine ⟨?_, fun hn ↦ ?_⟩
  · rintro ⟨b, _, rfl⟩
    exact PaperLib.Optimization.isBinaryVec_boolToBinaryVec b
  · exact ⟨PaperLib.Optimization.binaryVecToBool n, Finset.mem_univ _,
      PaperLib.Optimization.boolToBinaryVec_binaryVecToBool hn⟩

/-- The finite set of all binary vectors in `Fin m → ℝ` has cardinality `2 ^ m`. -/
@[simp, grind =]
theorem card_binaryVecFinset (m : ℕ) : (binaryVecFinset m).card = 2 ^ m := by
  simp [binaryVecFinset_def]

/-- The `k`-th canonical non-decreasing binary chain on `Fin m → ℝ` (`k : Fin (m + 1)`), placing
`k` ones in the suffix `{m - k, ..., m - 1}` and zeros elsewhere. -/
noncomputable def nonDecrBinaryChainVec (m : ℕ) (k : Fin (m + 1)) : Fin m → ℝ :=
  fun i ↦ if m - k.val ≤ i.val then 1 else 0

lemma nonDecrBinaryChainVec_def (m : ℕ) (k : Fin (m + 1)) :
    nonDecrBinaryChainVec m k = fun i ↦ if m - k.val ≤ i.val then 1 else 0 := rfl

@[simp, grind =]
lemma nonDecrBinaryChainVec_apply (m : ℕ) (k : Fin (m + 1)) (i : Fin m) :
    nonDecrBinaryChainVec m k i = if m - k.val ≤ i.val then 1 else 0 := rfl

/-- The `k`-th canonical non-increasing binary chain on `Fin m → ℝ` (`k : Fin (m + 1)`), placing
`k` ones in the prefix `{0, ..., k - 1}` and zeros elsewhere. -/
noncomputable def nonIncrBinaryChainVec (m : ℕ) (k : Fin (m + 1)) : Fin m → ℝ :=
  fun i ↦ if i.val < k.val then 1 else 0

lemma nonIncrBinaryChainVec_def (m : ℕ) (k : Fin (m + 1)) :
    nonIncrBinaryChainVec m k = fun i ↦ if i.val < k.val then 1 else 0 := rfl

@[simp, grind =]
lemma nonIncrBinaryChainVec_apply (m : ℕ) (k : Fin (m + 1)) (i : Fin m) :
    nonIncrBinaryChainVec m k i = if i.val < k.val then 1 else 0 := rfl

/-- Reversing indices maps `nonIncrBinaryChainVec m k` to `nonDecrBinaryChainVec m k`. -/
theorem nonIncrBinaryChainVec_comp_revPerm (m : ℕ) (k : Fin (m + 1)) :
    nonIncrBinaryChainVec m k ∘ Fin.revPerm = nonDecrBinaryChainVec m k := by
  ext i
  simp only [Function.comp_apply, Fin.revPerm_apply, nonIncrBinaryChainVec_apply,
    nonDecrBinaryChainVec_apply, Fin.val_rev]
  have hi : i.val < m := i.isLt
  have hk : k.val < m + 1 := k.isLt
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Reversing indices maps `nonDecrBinaryChainVec m k` to `nonIncrBinaryChainVec m k`. -/
theorem nonDecrBinaryChainVec_comp_revPerm (m : ℕ) (k : Fin (m + 1)) :
    nonDecrBinaryChainVec m k ∘ Fin.revPerm = nonIncrBinaryChainVec m k := by
  rw [← nonIncrBinaryChainVec_comp_revPerm]
  ext i
  simp [Function.comp_apply]

/-- Every `nonIncrBinaryChainVec m k` satisfies `IsNonIncrBinaryChain`. -/
theorem isNonIncrBinaryChain_nonIncrBinaryChainVec (m : ℕ) (k : Fin (m + 1)) :
    IsNonIncrBinaryChain (nonIncrBinaryChainVec m k) := by
  rw [isNonIncrBinaryChain_iff, isBinaryVec_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [nonIncrBinaryChainVec_apply]
    exact isBinary_ite (i.val < k.val)
  · simp only [nonIncrBinaryChainVec_apply]
    have hle : i.val ≤ j.val := Fin.le_def.mp hij
    split_ifs with hj hi hi
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl

/-- Every `nonDecrBinaryChainVec m k` satisfies `IsNonDecrBinaryChain`. -/
theorem isNonDecrBinaryChain_nonDecrBinaryChainVec (m : ℕ) (k : Fin (m + 1)) :
    IsNonDecrBinaryChain (nonDecrBinaryChainVec m k) := by
  rw [← nonIncrBinaryChainVec_comp_revPerm, isNonDecrBinaryChain_comp_revPerm_iff]
  exact isNonIncrBinaryChain_nonIncrBinaryChainVec m k

private lemma card_filter_val_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.val < r)).card = r := by
  have heq : Finset.univ.filter (fun i : Fin m ↦ i.val < r) =
      (Finset.univ : Finset (Fin r)).map
        ⟨fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩,
          fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The entries of `nonIncrBinaryChainVec m k` sum to the active count `k.val`. -/
theorem sum_nonIncrBinaryChainVec (m : ℕ) (k : Fin (m + 1)) :
    ∑ i : Fin m, nonIncrBinaryChainVec m k i = k.val := by
  simp only [nonIncrBinaryChainVec_apply]
  rw [Finset.sum_boole, card_filter_val_lt (Nat.le_of_lt_succ k.isLt)]

/-- The entries of `nonDecrBinaryChainVec m k` sum to the active count `k.val`. -/
theorem sum_nonDecrBinaryChainVec (m : ℕ) (k : Fin (m + 1)) :
    ∑ i : Fin m, nonDecrBinaryChainVec m k i = k.val := by
  have hcomp := nonIncrBinaryChainVec_comp_revPerm m k
  have hsum : (∑ i : Fin m, nonDecrBinaryChainVec m k i) =
      ∑ i : Fin m, nonIncrBinaryChainVec m k (Fin.revPerm i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (congr_fun hcomp i).symm
  rw [hsum, Equiv.sum_comp Fin.revPerm (nonIncrBinaryChainVec m k), sum_nonIncrBinaryChainVec]

/-- `nonIncrBinaryChainVec m` is injective in the active-unit count `k : Fin (m + 1)`. -/
theorem nonIncrBinaryChainVec_injective (m : ℕ) :
    Function.Injective (nonIncrBinaryChainVec m) := by
  intro k₁ k₂ h
  have hsum : (∑ i : Fin m, nonIncrBinaryChainVec m k₁ i) =
      ∑ i : Fin m, nonIncrBinaryChainVec m k₂ i := by rw [h]
  rw [sum_nonIncrBinaryChainVec, sum_nonIncrBinaryChainVec] at hsum
  exact Fin.ext (Nat.cast_injective hsum)

/-- `nonDecrBinaryChainVec m` is injective in the active-unit count `k : Fin (m + 1)`. -/
theorem nonDecrBinaryChainVec_injective (m : ℕ) :
    Function.Injective (nonDecrBinaryChainVec m) := by
  intro k₁ k₂ h
  have hsum : (∑ i : Fin m, nonDecrBinaryChainVec m k₁ i) =
      ∑ i : Fin m, nonDecrBinaryChainVec m k₂ i := by rw [h]
  rw [sum_nonDecrBinaryChainVec, sum_nonDecrBinaryChainVec] at hsum
  exact Fin.ext (Nat.cast_injective hsum)

/-- Classification of non-increasing binary chains: `n : Fin m → ℝ` satisfies
`IsNonIncrBinaryChain n` if and only if `n = nonIncrBinaryChainVec m k` for some
`k : Fin (m + 1)`. -/
theorem isNonIncrBinaryChain_iff_exists_eq {m : ℕ} {n : Fin m → ℝ} :
    IsNonIncrBinaryChain n ↔ ∃ k : Fin (m + 1), n = nonIncrBinaryChainVec m k := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · classical
    rcases isNonIncrBinaryChain_iff.mp hn with ⟨hbin, hanti⟩
    let ones : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ n i = 1)
    have hcard : ones.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ ones
    refine ⟨⟨ones.card, Nat.lt_succ_of_le hcard⟩, funext fun i ↦ ?_⟩
    rw [nonIncrBinaryChainVec_apply]
    have hbi : IsBinary (n i) := isBinaryVec_iff.mp hbin i
    rcases (isBinary_iff (n i)).mp hbi with hi0 | hi1
    · have hsub : ones ⊆ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val) := by
        intro j hj
        simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnotlt
        have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hnotlt)
        have hle : n j ≤ n i := hanti i j hij
        linarith
      have hle_i : ones.card ≤ i.val := by
        calc ones.card ≤ (Finset.univ.filter (fun j : Fin m ↦ j.val < i.val)).card :=
              Finset.card_le_card hsub
          _ = i.val := card_filter_val_lt (Nat.le_of_lt i.isLt)
      have hnot : ¬ i.val < ones.card := Nat.not_lt.mpr hle_i
      simp [hi0, hnot]
    · have hsub : Finset.univ.filter (fun j : Fin m ↦ j.val < i.val + 1) ⊆ ones := by
        intro j hj
        simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
        have hge : n i ≤ n j := hanti j i hji
        have hle1 : n j ≤ 1 := (isBinaryVec_iff.mp hbin j).le_one
        linarith
      have hlt_c : i.val < ones.card := by
        have hle_succ : i.val + 1 ≤ ones.card := by
          calc i.val + 1 = (Finset.univ.filter (fun j : Fin m ↦ j.val < i.val + 1)).card :=
                (card_filter_val_lt (Nat.succ_le_of_lt i.isLt)).symm
            _ ≤ ones.card := Finset.card_le_card hsub
        exact Nat.lt_of_succ_le hle_succ
      simp [hi1, hlt_c]
  · rintro ⟨k, rfl⟩
    exact isNonIncrBinaryChain_nonIncrBinaryChainVec m k

/-- Classification of non-decreasing binary chains: `n : Fin m → ℝ` satisfies
`IsNonDecrBinaryChain n` if and only if `n = nonDecrBinaryChainVec m k` for some
`k : Fin (m + 1)`. -/
theorem isNonDecrBinaryChain_iff_exists_eq {m : ℕ} {n : Fin m → ℝ} :
    IsNonDecrBinaryChain n ↔ ∃ k : Fin (m + 1), n = nonDecrBinaryChainVec m k := by
  rw [← isNonIncrBinaryChain_comp_revPerm_iff, isNonIncrBinaryChain_iff_exists_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← nonIncrBinaryChainVec_comp_revPerm, ← hk]
    ext i
    simp [Function.comp_apply]
  · rintro ⟨k, rfl⟩
    exact ⟨k, nonDecrBinaryChainVec_comp_revPerm m k⟩

/-- Finite set of all non-decreasing binary chains on `Fin m → ℝ`. -/
noncomputable def nonDecrBinaryFinset (m : ℕ) : Finset (Fin m → ℝ) :=
  Finset.univ.map ⟨nonDecrBinaryChainVec m, nonDecrBinaryChainVec_injective m⟩

lemma nonDecrBinaryFinset_def (m : ℕ) :
    nonDecrBinaryFinset m =
      Finset.univ.map ⟨nonDecrBinaryChainVec m, nonDecrBinaryChainVec_injective m⟩ := rfl

@[simp, grind =]
lemma mem_nonDecrBinaryFinset_iff {m : ℕ} {n : Fin m → ℝ} :
    n ∈ nonDecrBinaryFinset m ↔ IsNonDecrBinaryChain n := by
  rw [nonDecrBinaryFinset_def, Finset.mem_map, isNonDecrBinaryChain_iff_exists_eq]
  simp [eq_comm]

/-- Exact cardinality of non-decreasing binary chains: `(nonDecrBinaryFinset m).card = m + 1`. -/
@[simp, grind =]
theorem card_nonDecrBinaryFinset (m : ℕ) : (nonDecrBinaryFinset m).card = m + 1 := by
  simp [nonDecrBinaryFinset_def]

/-- Finite set of all non-increasing binary chains on `Fin m → ℝ`. -/
noncomputable def nonIncrBinaryFinset (m : ℕ) : Finset (Fin m → ℝ) :=
  Finset.univ.map ⟨nonIncrBinaryChainVec m, nonIncrBinaryChainVec_injective m⟩

lemma nonIncrBinaryFinset_def (m : ℕ) :
    nonIncrBinaryFinset m =
      Finset.univ.map ⟨nonIncrBinaryChainVec m, nonIncrBinaryChainVec_injective m⟩ := rfl

@[simp, grind =]
lemma mem_nonIncrBinaryFinset_iff {m : ℕ} {n : Fin m → ℝ} :
    n ∈ nonIncrBinaryFinset m ↔ IsNonIncrBinaryChain n := by
  rw [nonIncrBinaryFinset_def, Finset.mem_map, isNonIncrBinaryChain_iff_exists_eq]
  simp [eq_comm]

/-- Exact cardinality of non-increasing binary chains: `(nonIncrBinaryFinset m).card = m + 1`. -/
@[simp, grind =]
theorem card_nonIncrBinaryFinset (m : ℕ) : (nonIncrBinaryFinset m).card = m + 1 := by
  simp [nonIncrBinaryFinset_def]

/-- Every non-decreasing binary chain lies in `binaryVecFinset m`. -/
theorem nonDecrBinaryFinset_subset_binaryVecFinset (m : ℕ) :
    nonDecrBinaryFinset m ⊆ binaryVecFinset m := by
  intro n hn
  exact mem_binaryVecFinset_iff.mpr (mem_nonDecrBinaryFinset_iff.mp hn).isBinaryVec

/-- Every non-increasing binary chain lies in `binaryVecFinset m`. -/
theorem nonIncrBinaryFinset_subset_binaryVecFinset (m : ℕ) :
    nonIncrBinaryFinset m ⊆ binaryVecFinset m := by
  intro n hn
  exact mem_binaryVecFinset_iff.mpr (mem_nonIncrBinaryFinset_iff.mp hn).isBinaryVec

private lemma add_one_lt_two_pow {m : ℕ} (hm : 2 ≤ m) : m + 1 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Strict symmetry-breaking search-space reduction for non-decreasing binary chains (`2 ≤ m`):
`m + 1 = (nonDecrBinaryFinset m).card < (binaryVecFinset m).card = 2 ^ m`. -/
theorem card_nonDecrBinaryFinset_lt_binaryVecFinset {m : ℕ} (hm : 2 ≤ m) :
    (nonDecrBinaryFinset m).card < (binaryVecFinset m).card := by
  rw [card_nonDecrBinaryFinset, card_binaryVecFinset]
  exact add_one_lt_two_pow hm

/-- Strict symmetry-breaking search-space reduction for non-increasing binary chains (`2 ≤ m`):
`m + 1 = (nonIncrBinaryFinset m).card < (binaryVecFinset m).card = 2 ^ m`. -/
theorem card_nonIncrBinaryFinset_lt_binaryVecFinset {m : ℕ} (hm : 2 ≤ m) :
    (nonIncrBinaryFinset m).card < (binaryVecFinset m).card := by
  rw [card_nonIncrBinaryFinset, card_binaryVecFinset]
  exact add_one_lt_two_pow hm

/-- Priority-direction separation on `Fin 2 → ℝ`: `![1, 0]` (first unit ON, second unit OFF)
satisfies `IsNonIncrBinaryChain` and violates `IsNonDecrBinaryChain`, whereas `![0, 1]` (first unit
OFF, second unit ON) satisfies `IsNonDecrBinaryChain` and violates `IsNonIncrBinaryChain`. -/
theorem nonIncr_vs_nonDecr_fin2_separation :
    IsNonIncrBinaryChain (![1, 0] : Fin 2 → ℝ) ∧
      ¬ IsNonDecrBinaryChain (![1, 0] : Fin 2 → ℝ) ∧
      IsNonDecrBinaryChain (![0, 1] : Fin 2 → ℝ) ∧
      ¬ IsNonIncrBinaryChain (![0, 1] : Fin 2 → ℝ) := by
  have h10 : (![1, 0] : Fin 2 → ℝ) = nonIncrBinaryChainVec 2 1 := by
    ext i
    fin_cases i <;> simp
  have h01 : (![0, 1] : Fin 2 → ℝ) = nonDecrBinaryChainVec 2 1 := by
    ext i
    fin_cases i <;> simp
  refine ⟨h10 ▸ isNonIncrBinaryChain_nonIncrBinaryChainVec 2 1, ?_,
    h01 ▸ isNonDecrBinaryChain_nonDecrBinaryChainVec 2 1, ?_⟩
  · intro h
    have hle := h.2 0 1 (by decide)
    norm_num at hle
  · intro h
    have hle := h.2 0 1 (by decide)
    norm_num at hle

/-- Full `Equiv.Perm ι` invariance is equivalent to `IsClassPermInvariant` for the single-class
map `fun _ : ι ↦ ()`. -/
theorem isClassPermInvariant_unit_iff {ι α : Type*} {Feas : (ι → α) → Prop} {obj : (ι → α) → ℝ} :
    IsClassPermInvariant (fun _ : ι ↦ ()) Feas obj ↔
      ∀ (u : ι → α) (π : Equiv.Perm ι), (Feas (u ∘ π) ↔ Feas u) ∧ obj (u ∘ π) = obj u := by
  rw [isClassPermInvariant_iff]
  exact ⟨fun h u π ↦ h u π (isClassPreservingPerm_iff.mpr fun _ ↦ rfl),
    fun h u π _ ↦ h u π⟩

/-- Every binary vector `n : Fin m → ℝ` can be permuted into a non-increasing binary chain. -/
theorem exists_perm_isNonIncrBinaryChain {m : ℕ} {n : Fin m → ℝ} (hn : IsBinaryVec n) :
    ∃ π : Equiv.Perm (Fin m), IsNonIncrBinaryChain (n ∘ π) := by
  rcases exists_classPreservingPerm_isSymmetryBroken (fun _ : Fin m ↦ ()) n with ⟨π, _, hSB⟩
  exact ⟨π, isNonIncrBinaryChain_iff_isSymmetryBroken.mpr
    ⟨(isBinaryVec_comp_equiv_iff π).mpr hn, hSB⟩⟩

/-- Every binary vector `n : Fin m → ℝ` can be permuted into a non-decreasing binary chain. -/
theorem exists_perm_isNonDecrBinaryChain {m : ℕ} {n : Fin m → ℝ} (hn : IsBinaryVec n) :
    ∃ π : Equiv.Perm (Fin m), IsNonDecrBinaryChain (n ∘ π) := by
  rcases exists_perm_isNonIncrBinaryChain hn with ⟨π, hIncr⟩
  refine ⟨Fin.revPerm.trans π, ?_⟩
  have hcomp : n ∘ Fin.revPerm.trans π = (n ∘ π) ∘ Fin.revPerm := rfl
  rw [hcomp, isNonDecrBinaryChain_comp_revPerm_iff]
  exact hIncr

/-- Feasibility and objective-preserving reduction to `IsNonIncrBinaryChain` for per-unit decision
tuples `u : Fin m → α` with binary status projection `scoreOf : α → ℝ`. -/
theorem exists_isNonIncrBinaryChain_of_isClassPermInvariant {m : ℕ} {α : Type*}
    {Feas : (Fin m → α) → Prop} {obj : (Fin m → α) → ℝ}
    (hInv : IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    (scoreOf : α → ℝ) {u : Fin m → α} (hu : Feas u) (hbin : IsBinaryVec (scoreOf ∘ u)) :
    ∃ π : Equiv.Perm (Fin m), Feas (u ∘ π) ∧ obj (u ∘ π) = obj u ∧
      IsNonIncrBinaryChain (scoreOf ∘ (u ∘ π)) := by
  rcases exists_symmetryBroken_of_isClassPermInvariant hInv scoreOf hu with
    ⟨π, _, hFeas, hObj, hSB⟩
  have hbin' : IsBinaryVec (scoreOf ∘ (u ∘ π)) :=
    (isBinaryVec_comp_equiv_iff π).mpr hbin
  exact ⟨π, hFeas, hObj, isNonIncrBinaryChain_iff_isSymmetryBroken.mpr ⟨hbin', hSB⟩⟩

/-- Feasibility and objective-preserving reduction to `IsNonDecrBinaryChain` for per-unit decision
tuples `u : Fin m → α` with binary status projection `scoreOf : α → ℝ`. -/
theorem exists_isNonDecrBinaryChain_of_isClassPermInvariant {m : ℕ} {α : Type*}
    {Feas : (Fin m → α) → Prop} {obj : (Fin m → α) → ℝ}
    (hInv : IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    (scoreOf : α → ℝ) {u : Fin m → α} (hu : Feas u) (hbin : IsBinaryVec (scoreOf ∘ u)) :
    ∃ π : Equiv.Perm (Fin m), Feas (u ∘ π) ∧ obj (u ∘ π) = obj u ∧
      IsNonDecrBinaryChain (scoreOf ∘ (u ∘ π)) := by
  rcases exists_isNonIncrBinaryChain_of_isClassPermInvariant hInv scoreOf hu hbin with
    ⟨π, hFeas, hObj, hIncr⟩
  let π' : Equiv.Perm (Fin m) := Fin.revPerm.trans π
  have hRev := isClassPermInvariant_unit_iff.mp hInv (u ∘ π) Fin.revPerm
  have hcomp_u : (u ∘ π) ∘ Fin.revPerm = u ∘ π' := rfl
  have hcomp_s : scoreOf ∘ (u ∘ π') = (scoreOf ∘ (u ∘ π)) ∘ Fin.revPerm := rfl
  rw [hcomp_u] at hRev
  exact ⟨π', hRev.1.mpr hFeas, hRev.2.trans hObj,
    by rw [hcomp_s, isNonDecrBinaryChain_comp_revPerm_iff]; exact hIncr⟩

/-- Global-optimality preservation under `IsNonIncrBinaryChain` symmetry breaking for per-unit
decision tuples `u : Fin m → α` with binary status projection `scoreOf : α → ℝ`. -/
theorem isMinOn_isNonIncrBinaryChain_comp_of_permInvariant {m : ℕ} {α : Type*}
    {Feas : (Fin m → α) → Prop} {obj : (Fin m → α) → ℝ}
    (hInv : IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    (scoreOf : α → ℝ) {u : Fin m → α} (hu : Feas u) (hbin : IsBinaryVec (scoreOf ∘ u))
    (hMin : IsMinOn obj {v | Feas v} u) :
    ∃ π : Equiv.Perm (Fin m), Feas (u ∘ π) ∧
      IsNonIncrBinaryChain (scoreOf ∘ (u ∘ π)) ∧ obj (u ∘ π) = obj u ∧
      IsMinOn obj {v | Feas v} (u ∘ π) ∧
      IsMinOn obj {v | Feas v ∧ IsNonIncrBinaryChain (scoreOf ∘ v)} (u ∘ π) := by
  rcases isMinOn_symmetryBroken_of_isMinOn hInv scoreOf hu hMin with
    ⟨π, _, hFeas, hSB, hObj, hMinFull, _⟩
  have hbin' : IsBinaryVec (scoreOf ∘ (u ∘ π)) :=
    (isBinaryVec_comp_equiv_iff π).mpr hbin
  refine ⟨π, hFeas, isNonIncrBinaryChain_iff_isSymmetryBroken.mpr ⟨hbin', hSB⟩,
    hObj, hMinFull, isMinOn_iff.mpr fun v hv ↦ isMinOn_iff.mp hMinFull v hv.1⟩

/-- Global-optimality preservation under `IsNonDecrBinaryChain` symmetry breaking for per-unit
decision tuples `u : Fin m → α` with binary status projection `scoreOf : α → ℝ`. -/
theorem isMinOn_isNonDecrBinaryChain_comp_of_permInvariant {m : ℕ} {α : Type*}
    {Feas : (Fin m → α) → Prop} {obj : (Fin m → α) → ℝ}
    (hInv : IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    (scoreOf : α → ℝ) {u : Fin m → α} (hu : Feas u) (hbin : IsBinaryVec (scoreOf ∘ u))
    (hMin : IsMinOn obj {v | Feas v} u) :
    ∃ π : Equiv.Perm (Fin m), Feas (u ∘ π) ∧
      IsNonDecrBinaryChain (scoreOf ∘ (u ∘ π)) ∧ obj (u ∘ π) = obj u ∧
      IsMinOn obj {v | Feas v} (u ∘ π) ∧
      IsMinOn obj {v | Feas v ∧ IsNonDecrBinaryChain (scoreOf ∘ v)} (u ∘ π) := by
  rcases exists_isNonDecrBinaryChain_of_isClassPermInvariant hInv scoreOf hu hbin with
    ⟨π, hFeas, hObj, hDecr⟩
  have hMinFull : IsMinOn obj {v | Feas v} (u ∘ π) :=
    isMinOn_iff.mpr fun v hv ↦ by rw [hObj]; exact isMinOn_iff.mp hMin v hv
  exact ⟨π, hFeas, hDecr, hObj, hMinFull,
    isMinOn_iff.mpr fun v hv ↦ isMinOn_iff.mp hMinFull v hv.1⟩

/-- Global-optimality preservation under `IsNonIncrBinaryChain` symmetry breaking on binary
vectors `n : Fin m → ℝ`. -/
theorem isMinOn_isNonIncrBinaryChain_of_permInvariant {m : ℕ}
    {Feas : (Fin m → ℝ) → Prop} {obj : (Fin m → ℝ) → ℝ}
    (hInv : IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    {n : Fin m → ℝ} (hn : Feas n) (hbin : IsBinaryVec n)
    (hMin : IsMinOn obj {v | Feas v} n) :
    ∃ π : Equiv.Perm (Fin m), Feas (n ∘ π) ∧
      IsNonIncrBinaryChain (n ∘ π) ∧ obj (n ∘ π) = obj n ∧
      IsMinOn obj {v | Feas v} (n ∘ π) ∧
      IsMinOn obj {v | Feas v ∧ IsNonIncrBinaryChain v} (n ∘ π) :=
  isMinOn_isNonIncrBinaryChain_comp_of_permInvariant hInv id hn hbin hMin

/-- Global-optimality preservation under `IsNonDecrBinaryChain` symmetry breaking on binary
vectors `n : Fin m → ℝ`. -/
theorem isMinOn_isNonDecrBinaryChain_of_permInvariant {m : ℕ}
    {Feas : (Fin m → ℝ) → Prop} {obj : (Fin m → ℝ) → ℝ}
    (hInv : IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    {n : Fin m → ℝ} (hn : Feas n) (hbin : IsBinaryVec n)
    (hMin : IsMinOn obj {v | Feas v} n) :
    ∃ π : Equiv.Perm (Fin m), Feas (n ∘ π) ∧
      IsNonDecrBinaryChain (n ∘ π) ∧ obj (n ∘ π) = obj n ∧
      IsMinOn obj {v | Feas v} (n ∘ π) ∧
      IsMinOn obj {v | Feas v ∧ IsNonDecrBinaryChain v} (n ∘ π) :=
  isMinOn_isNonDecrBinaryChain_comp_of_permInvariant hInv id hn hbin hMin

end MonotoneBinaryChains

end Optimization
