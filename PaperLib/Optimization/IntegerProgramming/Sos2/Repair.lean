module

public import PaperLib.Optimization.IntegerProgramming.Sos2.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SOS2 Index-Interval Branching and Coordinate Repair

Reusable mixed-integer optimization infrastructure for index-interval restrictions, Beale–Tomlin
overlapping branching partitions, and primal coordinate clipping with adjacent-segment barycentric
weight repair for Special Ordered Sets of Type 2 (SOS2):

- **Index-interval support restrictions and Beale–Tomlin branching**: discrete interval support
  `PaperLib.Optimization.IsSupportedInInterval`, monotonicity
  (`PaperLib.Optimization.isSupportedInInterval_mono`), full-range containment
  (`PaperLib.Optimization.isSupportedInInterval_zero_self`), automatic SOS2 satisfaction on
  width-one intervals (`PaperLib.Optimization.isSos2_of_isSupportedInInterval_sub_le_one`), exact
  overlapping branching dichotomy (`PaperLib.Optimization.isSos2_and_interval_split_iff`), and
  straddling-segment counterexamples to disjoint splitting
  (`PaperLib.Optimization.straddling_not_isSupportedInInterval_disjoint_split`).
- **Coordinate clipping and adjacent-segment barycentric repair**: interval clipping
  `PaperLib.Optimization.clampToInterval` (`PaperLib.Optimization.clampToInterval_mem_Icc`,
  `PaperLib.Optimization.clampToInterval_eq_self`,
  `PaperLib.Optimization.clampToInterval_eq_left`,
  `PaperLib.Optimization.clampToInterval_eq_right`), canonical active-segment locator
  `PaperLib.Optimization.sos2RepairIndex` (`PaperLib.Optimization.sos2RepairIndex_spec`),
  barycentric weight reconstruction `PaperLib.Optimization.sos2RepairWeights` and point evaluation
  `PaperLib.Optimization.sos2RepairPoint` with nonnegativity
  (`PaperLib.Optimization.sos2RepairWeights_nonneg`), partition of unity
  (`PaperLib.Optimization.sum_sos2RepairWeights_eq_one`), interval support
  (`PaperLib.Optimization.isSupportedInInterval_sos2RepairWeights`), SOS2 feasibility
  (`PaperLib.Optimization.isSos2_sos2RepairWeights`), clipped-abscissa recovery
  (`PaperLib.Optimization.pwlEval_sos2RepairWeights_fst`), PWL graph membership
  (`PaperLib.Optimization.isOnPwlSegment_sos2RepairPoint`,
  `PaperLib.Optimization.isOnPwlGraph_sos2RepairPoint`), equivalence with canonical breakpoint-grid
  weights (`PaperLib.Optimization.sos2RepairWeights_eq_gridWeights`), segment-choice invariance at
  interior breakpoints (`PaperLib.Optimization.sos2RepairWeights_eq_of_mem_segment`,
  `PaperLib.Optimization.pwlEval_sos2RepairWeights_eq_of_mem_segment`), and exact idempotence on
  already-SOS2 interval-feasible weight vectors
  (`PaperLib.Optimization.sos2RepairWeights_eq_of_isSos2`,
  `PaperLib.Optimization.pwlEval_sos2RepairWeights_eq_of_isSos2`).
- **Non-vacuity and sharpness witnesses**: concrete `Fin 3` witnesses on a three-breakpoint
  nonconvex tent function with breakpoints `[0, 1, 2]` and nodal values `[0, 1, 0]` illustrating
  coordinate clipping, interior breakpoint invariance, and idempotence.

## Main declarations

- `PaperLib.Optimization.IsSupportedInInterval`,
  `PaperLib.Optimization.isSupportedInInterval_def`,
  `PaperLib.Optimization.isSupportedInInterval_iff`,
  `PaperLib.Optimization.isSupportedInInterval_mono`,
  `PaperLib.Optimization.isSupportedInInterval_zero_self`,
  `PaperLib.Optimization.isSupportedInInterval_adjacentPair`,
  `PaperLib.Optimization.pwlEval_fst_mem_Icc_of_isSupportedInInterval`,
  `PaperLib.Optimization.isSos2_of_isSupportedInInterval_sub_le_one`,
  `PaperLib.Optimization.isSos2_and_interval_split_iff`,
  `PaperLib.Optimization.straddling_not_isSupportedInInterval_disjoint_split`.
- `PaperLib.Optimization.clampToInterval`, `PaperLib.Optimization.clampToInterval_def`,
  `PaperLib.Optimization.clampToInterval_apply`, `PaperLib.Optimization.clampToInterval_mem_Icc`,
  `PaperLib.Optimization.clampToInterval_eq_self`,
  `PaperLib.Optimization.clampToInterval_eq_left`,
  `PaperLib.Optimization.clampToInterval_eq_right`, `PaperLib.Optimization.sos2RepairIndex`,
  `PaperLib.Optimization.sos2RepairIndex_spec`,
  `PaperLib.Optimization.sos2RepairIndex_eq_of_lt_of_le`,
  `PaperLib.Optimization.sos2RepairWeights`, `PaperLib.Optimization.sos2RepairWeights_def`,
  `PaperLib.Optimization.sos2RepairWeights_apply`,
  `PaperLib.Optimization.sos2RepairWeights_castSucc`,
  `PaperLib.Optimization.sos2RepairWeights_succ`, `PaperLib.Optimization.sos2RepairPoint`,
  `PaperLib.Optimization.sos2RepairPoint_def`, `PaperLib.Optimization.sos2RepairPoint_apply`,
  `PaperLib.Optimization.sos2RepairWeights_nonneg`,
  `PaperLib.Optimization.sum_sos2RepairWeights_eq_one`,
  `PaperLib.Optimization.isSupportedInInterval_sos2RepairWeights`,
  `PaperLib.Optimization.isSos2_sos2RepairWeights`,
  `PaperLib.Optimization.pwlEval_sos2RepairWeights_fst`,
  `PaperLib.Optimization.isOnPwlSegment_sos2RepairPoint`,
  `PaperLib.Optimization.isOnPwlGraph_sos2RepairPoint`,
  `PaperLib.Optimization.sos2RepairWeights_eq_gridWeights`,
  `PaperLib.Optimization.sos2RepairWeights_eq_of_mem_segment`,
  `PaperLib.Optimization.pwlEval_sos2RepairWeights_eq_of_mem_segment`,
  `PaperLib.Optimization.sos2RepairWeights_eq_of_isSos2`,
  `PaperLib.Optimization.pwlEval_sos2RepairWeights_eq_of_isSos2`.

## References

- E. M. L. Beale and J. J. H. Forrest (1976), *Global optimization using special ordered sets*,
  Mathematical Programming, doi:10.1007/bf01580653.
- E. L. Johnson and M. W. Padberg (1981), *A note of the knapsack problem with special ordered
  sets*, Operations Research Letters, doi:10.1016/0167-6377(81)90019-5.
- J. P. Vielma, S. Ahmed, and G. Nemhauser (2009), *Mixed-Integer Models for Nonseparable
  Piecewise-Linear Optimization: Unifying Framework and Extensions*, Operations Research,
  doi:10.1287/opre.1090.0721.
- M. Conforti, G. Cornuéjols, and G. Zambelli (2014), *Integer Programming*, Springer,
  doi:10.1007/978-3-319-11008-0.
- L. Wolsey (2020), *Integer Programming*, John Wiley & Sons, doi:10.1002/9781119606475.
* Yilin Guan, Shuqing Luo, Pingzhi Li, Tianlong Chen, Kaidi Xu, *B$^3$-PWL: GPU-Batched
  Branch-and-Bound for Piecewise-Linear Optimization with SOS2 Constraints*, arXiv:2608.28988
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Index-interval restrictions and Beale–Tomlin branching -/

section IntervalBranching

/-- A weight vector `w : Fin (T + 1) → ℝ` is supported in the discrete index interval `[L, U]`
if `w i = 0` for every index `i` outside `L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U`. -/
@[expose]
def IsSupportedInInterval {T : ℕ} (L U : ℕ) (w : Fin (T + 1) → ℝ) : Prop :=
  ∀ i : Fin (T + 1), ¬ (L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U) → w i = 0

/-- Definitional equality for `IsSupportedInInterval`. -/
lemma isSupportedInInterval_def {T : ℕ} (L U : ℕ) (w : Fin (T + 1) → ℝ) :
    IsSupportedInInterval L U w =
      (∀ i : Fin (T + 1), ¬ (L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U) → w i = 0) :=
  rfl

/-- Unfolding equivalence for `IsSupportedInInterval`. -/
@[grind =]
lemma isSupportedInInterval_iff {T : ℕ} (L U : ℕ) (w : Fin (T + 1) → ℝ) :
    IsSupportedInInterval L U w ↔
      ∀ i : Fin (T + 1), ¬ (L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U) → w i = 0 :=
  Iff.rfl

/-- Interval monotonicity of `IsSupportedInInterval`: if `[L₂, U₂] ⊆ [L₁, U₁]`, then any weight
vector supported in `[L₂, U₂]` is also supported in `[L₁, U₁]`. -/
theorem isSupportedInInterval_mono {T L₁ L₂ U₁ U₂ : ℕ} (hL : L₁ ≤ L₂) (hU : U₂ ≤ U₁)
    {w : Fin (T + 1) → ℝ} (hw : IsSupportedInInterval L₂ U₂ w) :
    IsSupportedInInterval L₁ U₁ w := by
  intro i hi
  exact hw i (fun h ↦ hi ⟨hL.trans h.1, h.2.trans hU⟩)

/-- Every weight vector on `Fin (T + 1)` is supported in the full index interval `[0, T]`. -/
theorem isSupportedInInterval_zero_self {T : ℕ} (w : Fin (T + 1) → ℝ) :
    IsSupportedInInterval 0 T w := by
  intro i hi
  exfalso
  exact hi ⟨Nat.zero_le i, Nat.lt_succ_iff.mp i.isLt⟩

/-- Any weight vector supported only on `{k.castSucc, k.succ}` with `L ≤ k` and `k + 1 ≤ U` is
supported in `[L, U]`. -/
theorem isSupportedInInterval_adjacentPair {T L U : ℕ} (k : Fin T)
    (hLk : L ≤ (k : ℕ)) (hkU : (k : ℕ) + 1 ≤ U) (a b : ℝ) :
    IsSupportedInInterval L U
      (fun i ↦ if i = k.castSucc then a else if i = k.succ then b else 0) := by
  intro i hi
  have hi1 : i ≠ k.castSucc := fun h ↦ hi ⟨h ▸ hLk, h ▸ Nat.le_trans (Nat.le_succ k) hkU⟩
  have hi2 : i ≠ k.succ := fun h ↦ hi ⟨h ▸ Nat.le_trans hLk (Nat.le_succ k), h ▸ hkU⟩
  simp [hi1, hi2]

/-- Under monotone breakpoints `d`, the first coordinate of `pwlEval d y w` for any convex
combination `w` supported in `[L, U]` (`L ≤ U ≤ T`) lies in `[d L, d U]`. -/
theorem pwlEval_fst_mem_Icc_of_isSupportedInInterval {T : ℕ} {d y w : Fin (T + 1) → ℝ}
    (hd : Monotone d) {L U : ℕ} (hLU : L ≤ U) (hUT : U ≤ T)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hsupp : IsSupportedInInterval L U w) :
    (pwlEval d y w).1 ∈
      Set.Icc (d ⟨L, Nat.lt_succ_of_le (hLU.trans hUT)⟩)
        (d ⟨U, Nat.lt_succ_of_le hUT⟩) := by
  let iL : Fin (T + 1) := ⟨L, Nat.lt_succ_of_le (hLU.trans hUT)⟩
  let iU : Fin (T + 1) := ⟨U, Nat.lt_succ_of_le hUT⟩
  rw [pwlEval_apply]
  have hconstL : ∑ i : Fin (T + 1), d iL * w i = d iL := by rw [← Finset.mul_sum, hw_sum, mul_one]
  have hconstU : ∑ i : Fin (T + 1), d iU * w i = d iU := by rw [← Finset.mul_sum, hw_sum, mul_one]
  refine ⟨?_, ?_⟩
  · have hle : ∑ i : Fin (T + 1), d iL * w i ≤ ∑ i : Fin (T + 1), d i * w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U
      · exact mul_le_mul_of_nonneg_right (hd hi.1) (hw_nn i)
      · rw [hsupp i hi, mul_zero, mul_zero]
    linarith
  · have hle : ∑ i : Fin (T + 1), d i * w i ≤ ∑ i : Fin (T + 1), d iU * w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U
      · exact mul_le_mul_of_nonneg_right (hd hi.2) (hw_nn i)
      · rw [hsupp i hi, mul_zero, mul_zero]
    linarith

/-- Automatic SOS2 satisfaction on intervals of width at most one: if `U ≤ L + 1`, every weight
vector supported in `[L, U]` satisfies `IsSos2`. -/
theorem isSos2_of_isSupportedInInterval_sub_le_one {T L U : ℕ} {w : Fin (T + 1) → ℝ}
    (hsupp : IsSupportedInInterval L U w) (hLU : U ≤ L + 1) :
    IsSos2 w := by
  rw [isSos2_iff]
  intro i j hwi hwj hij
  have hi : L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U := by
    by_contra hnot
    exact hwi.ne' (hsupp i hnot)
  have hj : L ≤ (j : ℕ) ∧ (j : ℕ) ≤ U := by
    by_contra hnot
    exact hwj.ne' (hsupp j hnot)
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  omega

/-- Beale–Tomlin overlapping branching partition: for `L ≤ m ≤ U` and nonnegative weights `w`,
`IsSos2 w ∧ IsSupportedInInterval L U w` holds if and only if either
`IsSos2 w ∧ IsSupportedInInterval L m w` or `IsSos2 w ∧ IsSupportedInInterval m U w`. -/
theorem isSos2_and_interval_split_iff {T L m U : ℕ} (hLm : L ≤ m) (hmU : m ≤ U)
    {w : Fin (T + 1) → ℝ} (hw_nn : ∀ i, 0 ≤ w i) :
    (IsSos2 w ∧ IsSupportedInInterval L U w) ↔
      (IsSos2 w ∧ IsSupportedInInterval L m w) ∨
        (IsSos2 w ∧ IsSupportedInInterval m U w) := by
  constructor
  · rintro ⟨hsos, hLU⟩
    by_cases hLm_supp : IsSupportedInInterval L m w
    · exact Or.inl ⟨hsos, hLm_supp⟩
    · by_cases hmU_supp : IsSupportedInInterval m U w
      · exact Or.inr ⟨hsos, hmU_supp⟩
      · exfalso
        simp only [isSupportedInInterval_iff, not_forall] at hLm_supp hmU_supp
        obtain ⟨j, hj_out, hj_ne⟩ := hLm_supp
        obtain ⟨i, hi_out, hi_ne⟩ := hmU_supp
        have hj_in : L ≤ (j : ℕ) ∧ (j : ℕ) ≤ U := by
          by_contra hnot
          exact hj_ne (hLU j hnot)
        have hi_in : L ≤ (i : ℕ) ∧ (i : ℕ) ≤ U := by
          by_contra hnot
          exact hi_ne (hLU i hnot)
        have hij : (i : ℕ) + 2 ≤ (j : ℕ) := by omega
        rcases hsos.eq_zero_of_add_two_le (hw_nn i) (hw_nn j) hij with h0 | h0
        · exact hi_ne h0
        · exact hj_ne h0
  · rintro (⟨hsos, hLm_supp⟩ | ⟨hsos, hmU_supp⟩)
    · exact ⟨hsos, isSupportedInInterval_mono le_rfl hmU hLm_supp⟩
    · exact ⟨hsos, isSupportedInInterval_mono hLm le_rfl hmU_supp⟩

private lemma sum_adjacentPair_pair {T : ℕ} (k : Fin T) (a b : ℝ) :
    (∑ i : Fin (T + 1), if i = k.castSucc then a else if i = k.succ then b else 0) = a + b := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have hpt :
      (fun i : Fin (T + 1) ↦ if i = k.castSucc then a else if i = k.succ then b else (0 : ℝ)) =
        (fun i : Fin (T + 1) ↦
          (if i = k.castSucc then a else 0) + (if i = k.succ then b else 0)) := by
    ext i
    by_cases h1 : i = k.castSucc
    · subst h1; simp [hne]
    · by_cases h2 : i = k.succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hpt, Finset.sum_add_distrib]
  simp

/-- Failure of disjoint splitting `[L, m] ∪ [m + 1, U]` on straddling segments: for any
`L ≤ m < U ≤ T` and `t ∈ (0, 1)`, the convex combination `(1 - t) e_m + t e_{m + 1}` is SOS2 and
supported in `[L, U]`, yet fails support in both `[L, m]` and `[m + 1, U]`. -/
theorem straddling_not_isSupportedInInterval_disjoint_split {T L m U : ℕ}
    (hLm : L ≤ m) (hmU : m < U) (hUT : U ≤ T) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let k : Fin T := ⟨m, Nat.lt_of_lt_of_le hmU hUT⟩
    let w : Fin (T + 1) → ℝ :=
      fun i ↦ if i = k.castSucc then 1 - t else if i = k.succ then t else 0
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ IsSos2 w ∧ IsSupportedInInterval L U w ∧
      ¬ IsSupportedInInterval L m w ∧ ¬ IsSupportedInInterval (m + 1) U w := by
  intro k w
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by dsimp only [w]; split_ifs <;> linarith
  have hw_sum : ∑ i, w i = 1 := by
    rw [sum_adjacentPair_pair k (1 - t) t]
    ring
  have hsos : IsSos2 w := isSos2_adjacentPair k ht0.le ht1.le
  have hLU : IsSupportedInInterval L U w :=
    isSupportedInInterval_adjacentPair k hLm hmU (1 - t) t
  have hnot_Lm : ¬ IsSupportedInInterval L m w := by
    intro hsupp
    have h0 : w k.succ = 0 := hsupp k.succ (by simp [k])
    have hne : k.succ ≠ k.castSucc := (Fin.ne_of_lt k.castSucc_lt_succ).symm
    have hval : w k.succ = t := by simp [w, hne]
    linarith
  have hnot_mU : ¬ IsSupportedInInterval (m + 1) U w := by
    intro hsupp
    have h0 : w k.castSucc = 0 := hsupp k.castSucc (by simp [k])
    have hval : w k.castSucc = 1 - t := by simp [w]
    linarith
  exact ⟨hw_nn, hw_sum, hsos, hLU, hnot_Lm, hnot_mU⟩

/-- Concrete `T = 2` (`Fin 3`) witness showing that splitting `[0, 2]` into the disjoint
subintervals `[0, 1]` and `[2, 2]` loses the straddling SOS2 weight vector `![0, 1 / 2, 1 / 2]`. -/
private theorem exists_not_isSos2_disjoint_split_witness :
    ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        IsSos2 w ∧ IsSupportedInInterval 0 2 w ∧
        ¬ IsSupportedInInterval 0 1 w ∧ ¬ IsSupportedInInterval 2 2 w := by
  let w : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  refine ⟨w, fun i ↦ ?_, ?_, ?_, isSupportedInInterval_zero_self w, ?_, ?_⟩
  · fin_cases i <;> norm_num [w]
  · rw [Fin.sum_univ_three]; norm_num [w]
  · rw [isSos2_iff]
    intro i j hwi hwj hij
    fin_cases i <;> fin_cases j <;> simp [w] at hwi hwj
    · exact False.elim (hij rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hij rfl)
  · intro hsupp; have h0 : w 2 = 0 := hsupp 2 (by decide); norm_num [w] at h0
  · intro hsupp; have h0 : w 1 = 0 := hsupp 1 (by decide); norm_num [w] at h0

end IntervalBranching

/-! ### Coordinate clipping and adjacent-segment barycentric repair -/

section CoordinateRepair

/-- Clamps `x : ℝ` to `[a, b]` via `max a (min x b)`. -/
@[expose]
def clampToInterval (a b x : ℝ) : ℝ :=
  max a (min x b)

/-- Definitional equality for `clampToInterval`. -/
lemma clampToInterval_def (a b x : ℝ) :
    clampToInterval a b x = max a (min x b) :=
  rfl

/-- Unfolding equality for `clampToInterval`. -/
@[simp, grind =]
lemma clampToInterval_apply (a b x : ℝ) :
    clampToInterval a b x = max a (min x b) :=
  rfl

/-- Whenever `a ≤ b`, `clampToInterval a b x` lies in `Set.Icc a b`. -/
theorem clampToInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampToInterval a b x ∈ Set.Icc a b := by
  rw [clampToInterval_apply, Set.mem_Icc]
  exact ⟨le_max_left a (min x b), max_le hab (min_le_right x b)⟩

/-- Clamping is the identity on `Set.Icc a b`. -/
theorem clampToInterval_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampToInterval a b x = x := by
  rw [clampToInterval_apply, min_eq_left hx.2, max_eq_right hx.1]

/-- Clamping saturates to the left endpoint `a` whenever `a ≤ b` and `x ≤ a`. -/
theorem clampToInterval_eq_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    clampToInterval a b x = a := by
  rw [clampToInterval_apply, min_eq_left (hx.trans hab), max_eq_left hx]

/-- Clamping saturates to the right endpoint `b` whenever `a ≤ b` and `b ≤ x`. -/
theorem clampToInterval_eq_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampToInterval a b x = b := by
  rw [clampToInterval_apply, min_eq_right hx, max_eq_right hab]

/-- Canonical segment locator on `[L, U]` (`L < U ≤ T`): returns the smallest segment index
`k ∈ {L, ..., U - 1}` whose right breakpoint `d k.succ` is at least the clipped coordinate
`clampToInterval (d L) (d U) x`, defaulting to `L` if the filtered set is empty. -/
@[expose]
noncomputable def sos2RepairIndex {T : ℕ} (d : Fin (T + 1) → ℝ)
    (L U : ℕ) (hLU : L < U) (hUT : U ≤ T) (x : ℝ) : Fin T :=
  let xClip := clampToInterval (d ⟨L, by omega⟩) (d ⟨U, by omega⟩) x
  let S : Finset (Fin T) :=
    Finset.univ.filter (fun k : Fin T ↦
      L ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ U ∧ xClip ≤ d k.succ)
  if hS : S.Nonempty then S.min' hS else ⟨L, by omega⟩

/-- Specification of `sos2RepairIndex`: under `Monotone d`, `L < U`, and `U ≤ T`, the returned
segment index `k` satisfies `L ≤ k`, `k + 1 ≤ U`, and brackets the clipped coordinate
`clampToInterval (d L) (d U) x ∈ [d k.castSucc, d k.succ]`. -/
theorem sos2RepairIndex_spec {T : ℕ} {d : Fin (T + 1) → ℝ} (hd : Monotone d)
    (L U : ℕ) (hLU : L < U) (hUT : U ≤ T) (x : ℝ) :
    let k := sos2RepairIndex d L U hLU hUT x
    let xClip := clampToInterval (d ⟨L, by omega⟩) (d ⟨U, by omega⟩) x
    L ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ U ∧ d k.castSucc ≤ xClip ∧ xClip ≤ d k.succ := by
  intro k xClip
  let iL : Fin (T + 1) := ⟨L, by omega⟩
  let iU : Fin (T + 1) := ⟨U, by omega⟩
  have hx_mem : xClip ∈ Set.Icc (d iL) (d iU) :=
    clampToInterval_mem_Icc (hd (Fin.mk_le_mk.mpr hLU.le)) x
  let S : Finset (Fin T) :=
    Finset.univ.filter (fun j : Fin T ↦
      L ≤ (j : ℕ) ∧ (j : ℕ) + 1 ≤ U ∧ xClip ≤ d j.succ)
  let kLast : Fin T := ⟨U - 1, by omega⟩
  have hkLast_succ : kLast.succ = iU := Fin.ext (by simp only [Fin.val_succ, kLast, iU]; omega)
  have hkLast_mem : kLast ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ kLast, by simp only [kLast]; omega,
      by simp only [kLast]; omega, hkLast_succ ▸ hx_mem.2⟩
  have hS : S.Nonempty := ⟨kLast, hkLast_mem⟩
  have hk_eq : k = S.min' hS := dite_eq_left hS
  obtain ⟨_, hkL, hkU, hk_hi⟩ := Finset.mem_filter.mp (hk_eq ▸ Finset.min'_mem S hS)
  refine ⟨hkL, hkU, ?_, hk_hi⟩
  rcases eq_or_lt_of_le hkL with hEq | hLt
  · exact (Fin.ext (by simp [iL, hEq]) : k.castSucc = iL) ▸ hx_mem.1
  · let kPrev : Fin T := ⟨(k : ℕ) - 1, by omega⟩
    have hkPrev_lt : kPrev < k := Fin.lt_def.mpr (by simp only [kPrev]; omega)
    have hkPrev_succ : kPrev.succ = k.castSucc :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, kPrev]; omega)
    have hnot_le : ¬ (xClip ≤ d kPrev.succ) := fun hle ↦
      (not_le_of_gt hkPrev_lt) (hk_eq ▸ Finset.min'_le S kPrev
        (Finset.mem_filter.mpr ⟨Finset.mem_univ kPrev, by simp only [kPrev]; omega,
          by simp only [kPrev]; omega, hle⟩))
    exact hkPrev_succ ▸ le_of_lt (lt_of_not_ge hnot_le)

/-- Uniqueness criterion for `sos2RepairIndex`: if `k` lies in `[L, U - 1]` and satisfies
`d k.castSucc < xClip ≤ d k.succ`, then `sos2RepairIndex d L U hLU hUT x = k`. -/
theorem sos2RepairIndex_eq_of_lt_of_le {T : ℕ} {d : Fin (T + 1) → ℝ} (hd : Monotone d)
    (L U : ℕ) (hLU : L < U) (hUT : U ≤ T) (x : ℝ) (k : Fin T)
    (hLk : L ≤ (k : ℕ)) (hkU : (k : ℕ) + 1 ≤ U)
    (hlo : d k.castSucc < clampToInterval (d ⟨L, by omega⟩) (d ⟨U, by omega⟩) x)
    (hhi : clampToInterval (d ⟨L, by omega⟩) (d ⟨U, by omega⟩) x ≤ d k.succ) :
    sos2RepairIndex d L U hLU hUT x = k := by
  let xClip := clampToInterval (d ⟨L, by omega⟩) (d ⟨U, by omega⟩) x
  let S : Finset (Fin T) :=
    Finset.univ.filter (fun j : Fin T ↦
      L ≤ (j : ℕ) ∧ (j : ℕ) + 1 ≤ U ∧ xClip ≤ d j.succ)
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hLk, hkU, hhi⟩
  have hS : S.Nonempty := ⟨k, hk_mem⟩
  change (if hS' : S.Nonempty then S.min' hS' else ⟨L, by omega⟩) = k
  rw [dite_eq_left hS]
  apply le_antisymm (Finset.min'_le S k hk_mem)
  by_contra hlt
  obtain ⟨_, _, _, hmin_hi⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hd_le : d (S.min' hS).succ ≤ d k.castSucc := hd (lt_of_not_ge hlt)
  linarith

/-- Barycentric weight vector on segment `k` for abscissa `xClip`: assigns
`(d k.succ - xClip) / (d k.succ - d k.castSucc)` to `k.castSucc`,
`(xClip - d k.castSucc) / (d k.succ - d k.castSucc)` to `k.succ`, and `0` elsewhere. -/
@[expose]
noncomputable def sos2RepairWeights {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ) :
    Fin (T + 1) → ℝ :=
  fun i ↦
    if i = k.castSucc then (d k.succ - xClip) / (d k.succ - d k.castSucc)
    else if i = k.succ then (xClip - d k.castSucc) / (d k.succ - d k.castSucc)
    else 0

/-- Definitional equality for `sos2RepairWeights`. -/
lemma sos2RepairWeights_def {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ) :
    sos2RepairWeights d k xClip =
      fun i ↦
        if i = k.castSucc then (d k.succ - xClip) / (d k.succ - d k.castSucc)
        else if i = k.succ then (xClip - d k.castSucc) / (d k.succ - d k.castSucc)
        else 0 :=
  rfl

/-- Unfolding equality for `sos2RepairWeights`. -/
@[simp, grind =]
lemma sos2RepairWeights_apply {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ)
    (i : Fin (T + 1)) :
    sos2RepairWeights d k xClip i =
      if i = k.castSucc then (d k.succ - xClip) / (d k.succ - d k.castSucc)
      else if i = k.succ then (xClip - d k.castSucc) / (d k.succ - d k.castSucc)
      else 0 :=
  rfl

/-- At the left endpoint `xClip = d k.castSucc` (when `d k.castSucc ≠ d k.succ`),
`sos2RepairWeights` reduces to the unit basis vector at `k.castSucc`. -/
theorem sos2RepairWeights_castSucc {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T)
    (hdk : d k.castSucc ≠ d k.succ) :
    sos2RepairWeights d k (d k.castSucc) =
      fun i ↦ if i = k.castSucc then (1 : ℝ) else 0 := by
  have hden : d k.succ - d k.castSucc ≠ 0 := sub_ne_zero.mpr hdk.symm
  ext i
  simp only [sos2RepairWeights_apply]
  split_ifs
  · exact div_self hden
  · simp
  · rfl

/-- At the right endpoint `xClip = d k.succ` (when `d k.castSucc ≠ d k.succ`),
`sos2RepairWeights` reduces to the unit basis vector at `k.succ`. -/
theorem sos2RepairWeights_succ {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T)
    (hdk : d k.castSucc ≠ d k.succ) :
    sos2RepairWeights d k (d k.succ) =
      fun i ↦ if i = k.succ then (1 : ℝ) else 0 := by
  have hden : d k.succ - d k.castSucc ≠ 0 := sub_ne_zero.mpr hdk.symm
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  ext i
  simp only [sos2RepairWeights_apply]
  by_cases h1 : i = k.castSucc
  · subst h1; simp [hne]
  · by_cases h2 : i = k.succ
    · subst h2; simp [h1, div_self hden]
    · simp [h1, h2]

/-- Planar point evaluated by `pwlEval` at the barycentric repair weights
`sos2RepairWeights d k xClip`. -/
@[expose]
noncomputable def sos2RepairPoint {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ) :
    ℝ × ℝ :=
  pwlEval d y (sos2RepairWeights d k xClip)

/-- Definitional equality for `sos2RepairPoint`. -/
lemma sos2RepairPoint_def {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ) :
    sos2RepairPoint d y k xClip = pwlEval d y (sos2RepairWeights d k xClip) :=
  rfl

/-- Unfolding equality for `sos2RepairPoint`. -/
@[simp, grind =]
lemma sos2RepairPoint_apply {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ) :
    sos2RepairPoint d y k xClip = pwlEval d y (sos2RepairWeights d k xClip) :=
  rfl

private lemma sos2RepairWeights_eq_adjacentPair {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T)
    (xClip : ℝ) (hdk : d k.castSucc ≠ d k.succ) :
    sos2RepairWeights d k xClip =
      fun i ↦
        let t := (xClip - d k.castSucc) / (d k.succ - d k.castSucc)
        if i = k.castSucc then 1 - t else if i = k.succ then t else 0 := by
  ext i
  have hden : d k.succ - d k.castSucc ≠ 0 := sub_ne_zero.mpr hdk.symm
  simp only [sos2RepairWeights_apply]
  split_ifs
  · field_simp; ring
  · rfl
  · rfl

/-- Nonnegativity of `sos2RepairWeights` when `d k.castSucc < d k.succ` and
`d k.castSucc ≤ xClip ≤ d k.succ`. -/
theorem sos2RepairWeights_nonneg {T : ℕ} {d : Fin (T + 1) → ℝ} {k : Fin T} {xClip : ℝ}
    (hdk : d k.castSucc < d k.succ)
    (hx1 : d k.castSucc ≤ xClip) (hx2 : xClip ≤ d k.succ) :
    ∀ i : Fin (T + 1), 0 ≤ sos2RepairWeights d k xClip i := by
  intro i
  have hden : 0 < d k.succ - d k.castSucc := sub_pos.mpr hdk
  simp only [sos2RepairWeights_apply]
  split_ifs
  · exact div_nonneg (sub_nonneg.mpr hx2) hden.le
  · exact div_nonneg (sub_nonneg.mpr hx1) hden.le
  · exact le_rfl

/-- Partition of unity for `sos2RepairWeights` whenever `d k.castSucc ≠ d k.succ`. -/
theorem sum_sos2RepairWeights_eq_one {T : ℕ} {d : Fin (T + 1) → ℝ} {k : Fin T} (xClip : ℝ)
    (hdk : d k.castSucc ≠ d k.succ) :
    ∑ i : Fin (T + 1), sos2RepairWeights d k xClip i = 1 := by
  rw [sos2RepairWeights_eq_adjacentPair d k xClip hdk, sum_adjacentPair_pair]
  ring

/-- Interval support of `sos2RepairWeights` on `[L, U]` whenever `L ≤ k` and `k + 1 ≤ U`. -/
theorem isSupportedInInterval_sos2RepairWeights {T L U : ℕ} (d : Fin (T + 1) → ℝ)
    (k : Fin T) (xClip : ℝ) (hLk : L ≤ (k : ℕ)) (hkU : (k : ℕ) + 1 ≤ U) :
    IsSupportedInInterval L U (sos2RepairWeights d k xClip) := by
  simpa [sos2RepairWeights_def] using
    isSupportedInInterval_adjacentPair k hLk hkU
      ((d k.succ - xClip) / (d k.succ - d k.castSucc))
      ((xClip - d k.castSucc) / (d k.succ - d k.castSucc))

/-- Every barycentric repair weight vector `sos2RepairWeights d k xClip` satisfies `IsSos2`. -/
theorem isSos2_sos2RepairWeights {T : ℕ} (d : Fin (T + 1) → ℝ) (k : Fin T) (xClip : ℝ) :
    IsSos2 (sos2RepairWeights d k xClip) := by
  rw [isSos2_iff]
  intro i j hwi hwj hij
  simp only [sos2RepairWeights_apply] at hwi hwj
  have hi : i = k.castSucc ∨ i = k.succ := by
    by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at hwi
  have hj : j = k.castSucc ∨ j = k.succ := by
    by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at hwj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact False.elim (hij rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hij rfl)

/-- Exact recovery of the abscissa `xClip` by `pwlEval d y (sos2RepairWeights d k xClip)` whenever
`d k.castSucc ≠ d k.succ`. -/
theorem pwlEval_sos2RepairWeights_fst {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T)
    (xClip : ℝ) (hdk : d k.castSucc ≠ d k.succ) :
    (pwlEval d y (sos2RepairWeights d k xClip)).1 = xClip := by
  rw [sos2RepairWeights_eq_adjacentPair d k xClip hdk, pwlEval_adjacentPair]
  have hden : d k.succ - d k.castSucc ≠ 0 := sub_ne_zero.mpr hdk.symm
  field_simp
  ring

/-- Membership of `sos2RepairPoint d y k xClip` in the `k`-th piecewise-linear segment when
`d k.castSucc < d k.succ` and `d k.castSucc ≤ xClip ≤ d k.succ`. -/
theorem isOnPwlSegment_sos2RepairPoint {T : ℕ} {d y : Fin (T + 1) → ℝ} {k : Fin T} {xClip : ℝ}
    (hdk : d k.castSucc < d k.succ)
    (hx1 : d k.castSucc ≤ xClip) (hx2 : xClip ≤ d k.succ) :
    IsOnPwlSegment d y k (sos2RepairPoint d y k xClip) := by
  rw [sos2RepairPoint_apply, sos2RepairWeights_eq_adjacentPair d k xClip hdk.ne,
    pwlEval_adjacentPair, isOnPwlSegment_iff]
  have hden : 0 < d k.succ - d k.castSucc := sub_pos.mpr hdk
  refine ⟨(xClip - d k.castSucc) / (d k.succ - d k.castSucc),
    ⟨div_nonneg (sub_nonneg.mpr hx1) hden.le, (div_le_one hden).mpr (sub_le_sub_right hx2 _)⟩,
    rfl⟩

/-- Membership of `sos2RepairPoint d y k xClip` in the planar piecewise-linear breakpoint graph
when `d k.castSucc < d k.succ` and `d k.castSucc ≤ xClip ≤ d k.succ`. -/
theorem isOnPwlGraph_sos2RepairPoint {T : ℕ} {d y : Fin (T + 1) → ℝ} {k : Fin T} {xClip : ℝ}
    (hdk : d k.castSucc < d k.succ)
    (hx1 : d k.castSucc ≤ xClip) (hx2 : xClip ≤ d k.succ) :
    IsOnPwlGraph d y (sos2RepairPoint d y k xClip) := by
  rw [isOnPwlGraph_iff]
  exact Or.inr ⟨k, isOnPwlSegment_sos2RepairPoint hdk hx1 hx2⟩

/-- On any strictly increasing breakpoint grid `g : BreakpointGrid T`, the barycentric repair
weights `sos2RepairWeights g.point k xClip` for `xClip ∈ [g.point k.castSucc, g.point k.succ]`
coincide with the canonical grid weights `g.gridWeights xClip`. -/
theorem sos2RepairWeights_eq_gridWeights {T : ℕ} (g : BreakpointGrid T) (k : Fin T)
    {xClip : ℝ} (hk_lo : g.point k.castSucc ≤ xClip) (hk_hi : xClip ≤ g.point k.succ) :
    sos2RepairWeights g.point k xClip = g.gridWeights xClip := by
  have hdk : g.point k.castSucc < g.point k.succ := g.strictMono k.castSucc_lt_succ
  refine (gridWeights_eq_of_isGridWeights (g := g) (x := xClip) ?_).symm
  refine isGridWeights_iff.mpr ⟨sos2RepairWeights_nonneg hdk hk_lo hk_hi,
    sum_sos2RepairWeights_eq_one xClip hdk.ne, ?_, isSos2_sos2RepairWeights g.point k xClip⟩
  have hfst := pwlEval_sos2RepairWeights_fst g.point (fun _ ↦ (0 : ℝ)) k xClip hdk.ne
  rw [pwlEval_apply] at hfst
  simpa only [mul_comm] using hfst

/-- Segment-choice invariance of barycentric repair weights at interior breakpoints: under
`StrictMono d`, if segments `k₁` and `k₂` both bracket `xClip`, they produce identical repair
weights. -/
theorem sos2RepairWeights_eq_of_mem_segment {T : ℕ} {d : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {k₁ k₂ : Fin T} {xClip : ℝ}
    (hk₁_lo : d k₁.castSucc ≤ xClip) (hk₁_hi : xClip ≤ d k₁.succ)
    (hk₂_lo : d k₂.castSucc ≤ xClip) (hk₂_hi : xClip ≤ d k₂.succ) :
    sos2RepairWeights d k₁ xClip = sos2RepairWeights d k₂ xClip := by
  let g : BreakpointGrid T := ⟨d, hd⟩
  exact (sos2RepairWeights_eq_gridWeights g k₁ hk₁_lo hk₁_hi).trans
    (sos2RepairWeights_eq_gridWeights g k₂ hk₂_lo hk₂_hi).symm

/-- Segment-choice invariance of `pwlEval` under barycentric repair at interior breakpoints: under
`StrictMono d`, if segments `k₁` and `k₂` both bracket `xClip`, then
`pwlEval d y (sos2RepairWeights d k₁ xClip) = pwlEval d y (sos2RepairWeights d k₂ xClip)`. -/
theorem pwlEval_sos2RepairWeights_eq_of_mem_segment {T : ℕ} {d y : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {k₁ k₂ : Fin T} {xClip : ℝ}
    (hk₁_lo : d k₁.castSucc ≤ xClip) (hk₁_hi : xClip ≤ d k₁.succ)
    (hk₂_lo : d k₂.castSucc ≤ xClip) (hk₂_hi : xClip ≤ d k₂.succ) :
    pwlEval d y (sos2RepairWeights d k₁ xClip) =
      pwlEval d y (sos2RepairWeights d k₂ xClip) := by
  rw [sos2RepairWeights_eq_of_mem_segment hd hk₁_lo hk₁_hi hk₂_lo hk₂_hi]

/-- Exact weight-vector idempotence on already-SOS2 points: under `StrictMono d`, for any
nonnegative sum-to-one SOS2 weight vector `w` supported in `[L, U]` (`L < U ≤ T`), letting
`x := (pwlEval d y w).1` and `k := sos2RepairIndex d L U hLU hUT x`, one has `x ∈ [d L, d U]` and
`sos2RepairWeights d k x = w`. -/
theorem sos2RepairWeights_eq_of_isSos2 {T : ℕ} {d y w : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {L U : ℕ} (hLU : L < U) (hUT : U ≤ T)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hsos : IsSos2 w)
    (hsupp : IsSupportedInInterval L U w) :
    let x := (pwlEval d y w).1
    let k := sos2RepairIndex d L U hLU hUT x
    x ∈ Set.Icc (d ⟨L, Nat.lt_succ_of_le (hLU.le.trans hUT)⟩)
        (d ⟨U, Nat.lt_succ_of_le hUT⟩) ∧
      sos2RepairWeights d k x = w := by
  intro x k
  have hx_mem :
      x ∈ Set.Icc (d ⟨L, Nat.lt_succ_of_le (hLU.le.trans hUT)⟩)
        (d ⟨U, Nat.lt_succ_of_le hUT⟩) :=
    pwlEval_fst_mem_Icc_of_isSupportedInInterval hd.monotone hLU.le hUT hw_nn hw_sum hsupp
  refine ⟨hx_mem, ?_⟩
  let g : BreakpointGrid T := ⟨d, hd⟩
  have hspec := sos2RepairIndex_spec hd.monotone L U hLU hUT x
  have hclip : clampToInterval (d ⟨L, by omega⟩) (d ⟨U, by omega⟩) x = x :=
    clampToInterval_eq_self hx_mem
  have hw_grid : IsGridWeights g x w :=
    isGridWeights_iff.mpr ⟨hw_nn, hw_sum, by
      change ∑ i, w i * d i = (pwlEval d y w).1
      rw [pwlEval_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, hsos⟩
  exact (sos2RepairWeights_eq_gridWeights g k
    (hclip ▸ hspec.2.2.1) (hclip ▸ hspec.2.2.2)).trans (gridWeights_eq_of_isGridWeights hw_grid)

/-- Exact point-evaluation idempotence on already-SOS2 points: under `StrictMono d`, for any
nonnegative sum-to-one SOS2 weight vector `w` supported in `[L, U]` (`L < U ≤ T`), letting
`x := (pwlEval d y w).1` and `k := sos2RepairIndex d L U hLU hUT x`, one has `x ∈ [d L, d U]` and
`pwlEval d y (sos2RepairWeights d k x) = pwlEval d y w`. -/
theorem pwlEval_sos2RepairWeights_eq_of_isSos2 {T : ℕ} {d y w : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {L U : ℕ} (hLU : L < U) (hUT : U ≤ T)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hsos : IsSos2 w)
    (hsupp : IsSupportedInInterval L U w) :
    let x := (pwlEval d y w).1
    let k := sos2RepairIndex d L U hLU hUT x
    x ∈ Set.Icc (d ⟨L, Nat.lt_succ_of_le (hLU.le.trans hUT)⟩)
        (d ⟨U, Nat.lt_succ_of_le hUT⟩) ∧
      pwlEval d y (sos2RepairWeights d k x) = pwlEval d y w := by
  intro x k
  obtain ⟨hx_mem, hw_eq⟩ := sos2RepairWeights_eq_of_isSos2 hd hLU hUT hw_nn hw_sum hsos hsupp
  exact ⟨hx_mem, congrArg (pwlEval d y) hw_eq⟩

end CoordinateRepair

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma strictMono_tentBreakpoints : StrictMono (![0, 1, 2] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma isSos2_half_half : IsSos2 (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) := by
  rw [isSos2_iff]
  intro i j hwi hwj hij
  fin_cases i <;> fin_cases j <;> simp at hwi hwj
  · exact False.elim (hij rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hij rfl)

/-- Coordinate clipping witness on `Fin 3` (`d = ![0, 1, 2]`, `y = ![0, 1, 0]`): on the
right branch `[1, 2]`, clipping `x = 5 / 2` yields `2`, selects segment `1`, produces SOS2 weights
`![0, 0, 1]` supported in `[1, 2]`, and evaluates to `(2, 0)` on the PWL breakpoint graph. -/
private theorem sos2_coordinate_clipping_witness :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 1, 0]
    let xClip := clampToInterval (d 1) (d 2) (5 / 2)
    let k := sos2RepairIndex d 1 2 (by decide) (by decide) (5 / 2)
    let w := sos2RepairWeights d k xClip
    xClip = 2 ∧ k = (1 : Fin 2) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ IsSos2 w ∧ IsSupportedInInterval 1 2 w ∧
      sos2RepairPoint d y k xClip = (2, 0) ∧ IsOnPwlGraph d y (sos2RepairPoint d y k xClip) := by
  intro d y xClip k w
  have hd : StrictMono d := strictMono_tentBreakpoints
  have hxClip : xClip = 2 := by
    simpa [xClip, d] using clampToInterval_eq_right (by norm_num [d] : d 1 ≤ d 2)
      (by norm_num [d] : d 2 ≤ (5 / 2 : ℝ))
  have hspec := sos2RepairIndex_spec hd.monotone 1 2 (by decide) (by decide) (5 / 2)
  have hk : k = (1 : Fin 2) := Fin.ext (by omega)
  have hk_lo : d k.castSucc ≤ xClip := by simpa [k, xClip] using hspec.2.2.1
  have hk_hi : xClip ≤ d k.succ := by simpa [k, xClip] using hspec.2.2.2
  have hpt : sos2RepairPoint d y k xClip = (2, 0) := by
    rw [sos2RepairPoint_apply, pwlEval_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hk, hxClip, sos2RepairWeights_apply]
    norm_num [d, y]
  exact ⟨hxClip, hk, sos2RepairWeights_nonneg (hd k.castSucc_lt_succ) hk_lo hk_hi,
    sum_sos2RepairWeights_eq_one xClip (hd k.castSucc_lt_succ).ne,
    isSos2_sos2RepairWeights d k xClip,
    isSupportedInInterval_sos2RepairWeights d k xClip hspec.1 hspec.2.1, hpt,
    isOnPwlGraph_sos2RepairPoint (hd k.castSucc_lt_succ) hk_lo hk_hi⟩

/-- Interior breakpoint invariance witness on `Fin 3` (`d = ![0, 1, 2]`, `y = ![0, 1, 0]`): at the
shared interior breakpoint `x = 1 = d 1`, both adjacent segments `0` and `1` produce identical
repair weights and identical PWL evaluations `(1, 1)`. -/
private theorem sos2_breakpoint_invariance_witness :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 1, 0]
    sos2RepairWeights d (0 : Fin 2) 1 = sos2RepairWeights d (1 : Fin 2) 1 ∧
      pwlEval d y (sos2RepairWeights d (0 : Fin 2) 1) =
        pwlEval d y (sos2RepairWeights d (1 : Fin 2) 1) ∧
      pwlEval d y (sos2RepairWeights d (0 : Fin 2) 1) = (1, 1) := by
  intro d y
  have hd : StrictMono d := strictMono_tentBreakpoints
  have h0_lo : d (0 : Fin 2).castSucc ≤ (1 : ℝ) := by norm_num [d]
  have h0_hi : (1 : ℝ) ≤ d (0 : Fin 2).succ := by norm_num [d]
  have h1_lo : d (1 : Fin 2).castSucc ≤ (1 : ℝ) := by norm_num [d]
  have h1_hi : (1 : ℝ) ≤ d (1 : Fin 2).succ := by norm_num [d]
  refine ⟨sos2RepairWeights_eq_of_mem_segment hd h0_lo h0_hi h1_lo h1_hi,
    pwlEval_sos2RepairWeights_eq_of_mem_segment hd h0_lo h0_hi h1_lo h1_hi, ?_⟩
  rw [pwlEval_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [sos2RepairWeights_apply]
  norm_num [d, y]

/-- Idempotence witness on `Fin 3` (`d = ![0, 1, 2]`, `y = ![0, 1, 0]`): for the straddling
SOS2 weight vector `w = ![0, 1 / 2, 1 / 2]` supported in `[0, 2]`, its abscissa `x = 3 / 2` lies in
`[d 0, d 2] = [0, 2]`, the repair locator selects segment `1`, and barycentric repair recovers
both `w` and `pwlEval d y w = (3 / 2, 1 / 2)` identically. -/
private theorem sos2_repair_idempotence_witness :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 1, 0]
    let w : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    let x := (pwlEval d y w).1
    let k := sos2RepairIndex d 0 2 (by decide) (by decide) x
    x ∈ Set.Icc (d 0) (d 2) ∧ k = (1 : Fin 2) ∧
      sos2RepairWeights d k x = w ∧
      pwlEval d y (sos2RepairWeights d k x) = pwlEval d y w ∧
      pwlEval d y w = (3 / 2, 1 / 2) := by
  intro d y w x k
  have hd : StrictMono d := strictMono_tentBreakpoints
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i, w i = 1 := by rw [Fin.sum_univ_three]; norm_num [w]
  have heval : pwlEval d y w = (3 / 2, 1 / 2) := by
    rw [pwlEval_apply, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [d, y, w]
  have hx_val : x = 3 / 2 := congrArg Prod.fst heval
  obtain ⟨hx_mem, hw_eq⟩ := sos2RepairWeights_eq_of_isSos2 hd (by decide : 0 < 2)
    (by decide : 2 ≤ 2) hw_nn hw_sum isSos2_half_half (isSupportedInInterval_zero_self w)
  have hclip : clampToInterval (d 0) (d 2) x = x := clampToInterval_eq_self hx_mem
  have hk_eq : k = (1 : Fin 2) := sos2RepairIndex_eq_of_lt_of_le hd.monotone 0 2
    (by decide) (by decide) x (1 : Fin 2) (by decide) (by decide)
    (by change d (1 : Fin 2).castSucc < clampToInterval (d 0) (d 2) x
        rw [hclip, hx_val]; norm_num [d])
    (by change clampToInterval (d 0) (d 2) x ≤ d (1 : Fin 2).succ
        rw [hclip, hx_val]; norm_num [d])
  exact ⟨hx_mem, hk_eq, hw_eq, congrArg (pwlEval d y) hw_eq, heval⟩

/-- Combined non-vacuity and sharpness witness on `Fin 3` (`d = ![0, 1, 2]`, `y = ![0, 1, 0]`):
packages coordinate clipping on `[1, 2]`, interior breakpoint invariance at `x = 1`, and exact
idempotence at `(3 / 2, 1 / 2)`. -/
private theorem sos2_repair_witnesses :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 1, 0]
    let w : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    clampToInterval (d 1) (d 2) (5 / 2) = 2 ∧
      sos2RepairPoint d y (sos2RepairIndex d 1 2 (by decide) (by decide) (5 / 2))
        (clampToInterval (d 1) (d 2) (5 / 2)) = (2, 0) ∧
      pwlEval d y (sos2RepairWeights d (0 : Fin 2) 1) =
        pwlEval d y (sos2RepairWeights d (1 : Fin 2) 1) ∧
      pwlEval d y (sos2RepairWeights d (sos2RepairIndex d 0 2 (by decide) (by decide)
        (pwlEval d y w).1) (pwlEval d y w).1) = pwlEval d y w := by
  intro d y w
  obtain ⟨hclip, _, _, _, _, _, hpt, _⟩ := sos2_coordinate_clipping_witness
  obtain ⟨_, hp_eq, _⟩ := sos2_breakpoint_invariance_witness
  obtain ⟨_, _, _, hidem, _⟩ := sos2_repair_idempotence_witness
  exact ⟨hclip, hpt, hp_eq, hidem⟩

end Witnesses

end PaperLib.Optimization
