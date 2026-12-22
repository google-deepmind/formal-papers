module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyFinite

/-!
# Special Ordered Sets of Type 2 (SOS2), Breakpoint Grids, and Piecewise-Linear Graphs

Reusable mixed-integer optimization infrastructure for Special Ordered Sets of Type 2 (SOS2)
over finite ordered index sets `Fin (T + 1)`, planar piecewise-linear breakpoint graphs, and
canonical barycentric grid weights on strictly increasing one-dimensional breakpoint grids:

- **SOS2 predicate and support characterizations**: `PaperLib.Optimization.IsSos2`,
  `PaperLib.Optimization.isSos2_def`, `PaperLib.Optimization.isSos2_iff`,
  `PaperLib.Optimization.isSos2_iff_natAbs`, `PaperLib.Optimization.isSos2_iff_natAbs_le`,
  `PaperLib.Optimization.isSos2_iff_ne_zero`, `PaperLib.Optimization.isSos2_abs_iff`,
  `PaperLib.Optimization.isSos2_abs_iff_of_nonneg`,
  `PaperLib.Optimization.IsSos2.eq_zero_of_add_two_le`,
  `PaperLib.Optimization.IsSos2.eq_zero_of_ne_adj`, `PaperLib.Optimization.IsSos2.mono_support`,
  `PaperLib.Optimization.IsSos2.smul_nonneg`, zero/unit/adjacent-pair constructors
  (`PaperLib.Optimization.isSos2_zero`, `PaperLib.Optimization.isSos2_single`,
  `PaperLib.Optimization.isSos2_pi_single`, `PaperLib.Optimization.isSos2_adjacentPair`,
  `PaperLib.Optimization.isSos2_pair_succ`), adjacent-pair support localization
  (`PaperLib.Optimization.IsSos2.exists_adjacent_support`,
  `PaperLib.Optimization.IsSos2.exists_adjacent_pair`,
  `PaperLib.Optimization.isSos2_iff_exists_adjacent_support`), and the two-point support
  cardinality bound (`PaperLib.Optimization.IsSos2.ncard_support_le_two`).
- **Piecewise-linear breakpoint graph and SOS2 equivalence**: convex-combination breakpoint
  evaluation (`PaperLib.Optimization.pwlEval`), single-segment membership
  (`PaperLib.Optimization.IsOnPwlSegment`), global breakpoint graph membership
  (`PaperLib.Optimization.IsOnPwlGraph`), exact SOS2 convex-combination equivalence
  (`PaperLib.Optimization.exists_isSos2_pwlEval_iff_isOnPwlGraph`), horizontal interval containment
  under monotone breakpoints (`PaperLib.Optimization.pwlEval_fst_mem_Icc`,
  `PaperLib.Optimization.isOnPwlGraph_fst_mem_Icc`), and single-valued vertical functionality under
  strictly monotone breakpoints (`PaperLib.Optimization.pwlEval_snd_eq_of_strictMono`,
  `PaperLib.Optimization.isOnPwlGraph_snd_eq_of_strictMono`).
- **One-dimensional breakpoint grids and canonical barycentric weights**:
  `PaperLib.Optimization.BreakpointGrid` storing strictly increasing real breakpoints with
  extremal bounds `BreakpointGrid.minPoint` and `BreakpointGrid.maxPoint`, barycentric SOS2
  representation predicate `PaperLib.Optimization.IsGridWeights`, global existence and uniqueness
  on `[g.minPoint, g.maxPoint]` (`PaperLib.Optimization.IsGridWeights.unique`,
  `PaperLib.Optimization.existsUnique_isGridWeights_of_mem_Icc`), canonical weight map
  `PaperLib.Optimization.BreakpointGrid.gridWeights` with nodal and closed-form affine segment
  identities (`PaperLib.Optimization.BreakpointGrid.gridWeights_point`,
  `PaperLib.Optimization.gridWeights_segment`), continuity on `[g.minPoint, g.maxPoint]`
  (`PaperLib.Optimization.continuousOn_gridWeights`), convex-hull identity
  `PaperLib.Optimization.BreakpointGrid.convexHull_point_eq_Icc`, and adjacent-cell localization
  under dominating SOS2 vectors (`PaperLib.Optimization.IsGridWeights.mem_cell_of_le_sos2`).
- **Non-vacuity and LP-relaxation sharpness witnesses**: concrete `Fin 3` witnesses on a
  nonconvex tent function with breakpoints `[0, 1, 2]` and values `[0, 2, 0]` showing that
  `(1, 2)` lies on the PWL graph and is realized by SOS2 weights, while `(1, 0)` is realized by
  the non-SOS2 convex combination `(1 / 2, 0, 1 / 2)` and does not lie on the PWL graph, together
  with a non-uniform three-breakpoint grid witness `[0, 1, 4]` at `x = 2`.

## Main declarations

- `PaperLib.Optimization.IsSos2`, `PaperLib.Optimization.isSos2_def`,
  `PaperLib.Optimization.isSos2_iff`, `PaperLib.Optimization.isSos2_iff_natAbs`,
  `PaperLib.Optimization.isSos2_iff_natAbs_le`, `PaperLib.Optimization.isSos2_iff_ne_zero`,
  `PaperLib.Optimization.isSos2_abs_iff`, `PaperLib.Optimization.isSos2_abs_iff_of_nonneg`,
  `PaperLib.Optimization.IsSos2.eq_zero_of_add_two_le`,
  `PaperLib.Optimization.IsSos2.eq_zero_of_ne_adj`, `PaperLib.Optimization.IsSos2.mono_support`,
  `PaperLib.Optimization.IsSos2.smul_nonneg`, `PaperLib.Optimization.isSos2_zero`,
  `PaperLib.Optimization.isSos2_single`, `PaperLib.Optimization.isSos2_pi_single`,
  `PaperLib.Optimization.isSos2_adjacentPair`, `PaperLib.Optimization.isSos2_pair_succ`,
  `PaperLib.Optimization.IsSos2.exists_adjacent_support`,
  `PaperLib.Optimization.IsSos2.exists_adjacent_pair`,
  `PaperLib.Optimization.isSos2_iff_exists_adjacent_support`,
  `PaperLib.Optimization.IsSos2.ncard_support_le_two`.
- `PaperLib.Optimization.pwlEval`, `PaperLib.Optimization.pwlEval_def`,
  `PaperLib.Optimization.pwlEval_apply`, `PaperLib.Optimization.pwlEval_single`,
  `PaperLib.Optimization.pwlEval_adjacentPair`, `PaperLib.Optimization.IsOnPwlSegment`,
  `PaperLib.Optimization.isOnPwlSegment_def`, `PaperLib.Optimization.isOnPwlSegment_iff`,
  `PaperLib.Optimization.isOnPwlSegment_castSucc`, `PaperLib.Optimization.isOnPwlSegment_succ`,
  `PaperLib.Optimization.IsOnPwlGraph`, `PaperLib.Optimization.isOnPwlGraph_def`,
  `PaperLib.Optimization.isOnPwlGraph_iff`, `PaperLib.Optimization.isOnPwlGraph_breakpoint`,
  `PaperLib.Optimization.exists_isSos2_pwlEval_iff_isOnPwlGraph`,
  `PaperLib.Optimization.pwlEval_fst_mem_Icc`, `PaperLib.Optimization.isOnPwlGraph_fst_mem_Icc`,
  `PaperLib.Optimization.pwlEval_snd_eq_of_strictMono`,
  `PaperLib.Optimization.isOnPwlGraph_snd_eq_of_strictMono`.
- `PaperLib.Optimization.BreakpointGrid`, `PaperLib.Optimization.BreakpointGrid.minPoint`,
  `PaperLib.Optimization.BreakpointGrid.maxPoint`,
  `PaperLib.Optimization.BreakpointGrid.minPoint_def`,
  `PaperLib.Optimization.BreakpointGrid.maxPoint_def`,
  `PaperLib.Optimization.BreakpointGrid.minPoint_le_maxPoint`,
  `PaperLib.Optimization.BreakpointGrid.point_mem_Icc`,
  `PaperLib.Optimization.BreakpointGrid.point_mono`, `PaperLib.Optimization.IsGridWeights`,
  `PaperLib.Optimization.isGridWeights_def`, `PaperLib.Optimization.isGridWeights_iff`,
  `PaperLib.Optimization.IsGridWeights.nonneg`, `PaperLib.Optimization.IsGridWeights.sum_eq_one`,
  `PaperLib.Optimization.IsGridWeights.sum_mul_point`, `PaperLib.Optimization.IsGridWeights.isSos2`,
  `PaperLib.Optimization.IsGridWeights.mem_Icc`, `PaperLib.Optimization.IsGridWeights.pwlEval_fst`,
  `PaperLib.Optimization.IsGridWeights.isOnPwlGraph`,
  `PaperLib.Optimization.exists_isGridWeights_of_mem_Icc`,
  `PaperLib.Optimization.IsGridWeights.unique`,
  `PaperLib.Optimization.existsUnique_isGridWeights_of_mem_Icc`,
  `PaperLib.Optimization.BreakpointGrid.gridWeights`,
  `PaperLib.Optimization.BreakpointGrid.gridWeights_def`,
  `PaperLib.Optimization.isGridWeights_gridWeights`,
  `PaperLib.Optimization.gridWeights_eq_of_isGridWeights`,
  `PaperLib.Optimization.BreakpointGrid.gridWeights_point`,
  `PaperLib.Optimization.gridWeights_segment`, `PaperLib.Optimization.continuousOn_gridWeights`,
  `PaperLib.Optimization.IsGridWeights.mem_cell_of_le_sos2`,
  `PaperLib.Optimization.BreakpointGrid.convexHull_point_eq_Icc`.

## References

- E. M. L. Beale and J. J. H. Forrest (1976), *Global optimization using special ordered sets*,
  Mathematical Programming, doi:10.1007/bf01580653.
- G. Nemhauser and L. Wolsey (1988), *Integer and Combinatorial Optimization*, John Wiley & Sons,
  doi:10.1002/9781118627372.
- A. B. Keha, I. R. de Farias, and G. L. Nemhauser (2003), *Models for representing piecewise
  linear cost functions*, Operations Research Letters, doi:10.1016/s0167-6377(03)00059-2.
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

/-! ### SOS2 predicate and support characterizations -/

section Sos2Predicate

/-- A weight vector `w : Fin (T + 1) → ℝ` satisfies the Special Ordered Set of Type 2 (SOS2)
condition if any two distinct indices `i ≠ j` carrying strictly positive weights `0 < w i` and
`0 < w j` are adjacent (`(i : ℕ) + 1 = j` or `(j : ℕ) + 1 = i`). -/
@[expose]
def IsSos2 {T : ℕ} (w : Fin (T + 1) → ℝ) : Prop :=
  ∀ i j : Fin (T + 1), 0 < w i → 0 < w j → i ≠ j →
    (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i

/-- Definitional equality for `IsSos2`. -/
lemma isSos2_def {T : ℕ} (w : Fin (T + 1) → ℝ) :
    IsSos2 w =
      (∀ i j : Fin (T + 1), 0 < w i → 0 < w j → i ≠ j →
        (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :=
  rfl

/-- Unfolding equivalence for `IsSos2`. -/
@[grind =]
lemma isSos2_iff {T : ℕ} (w : Fin (T + 1) → ℝ) :
    IsSos2 w ↔
      ∀ i j : Fin (T + 1), 0 < w i → 0 < w j → i ≠ j →
        (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i :=
  Iff.rfl

/-- Signed-difference characterization of `IsSos2`: distinct strictly positive weights occur only
at indices `i, j` satisfying `Int.natAbs ((i : ℤ) - j) = 1`. -/
theorem isSos2_iff_natAbs {T : ℕ} (w : Fin (T + 1) → ℝ) :
    IsSos2 w ↔
      ∀ i j : Fin (T + 1), 0 < w i → 0 < w j → i ≠ j →
        Int.natAbs ((i : ℤ) - j) = 1 := by
  refine forall₅_congr fun i j _ _ _ ↦ ?_
  omega

/-- Distance-one characterization of `IsSos2`: all pairs of strictly positive weights satisfy
`Int.natAbs ((i : ℤ) - j) ≤ 1` (including `i = j`). -/
theorem isSos2_iff_natAbs_le {T : ℕ} (w : Fin (T + 1) → ℝ) :
    IsSos2 w ↔
      ∀ i j : Fin (T + 1), 0 < w i → 0 < w j →
        Int.natAbs ((i : ℤ) - j) ≤ 1 := by
  rw [isSos2_iff_natAbs]
  constructor
  · intro h i j hwi hwj
    by_cases hij : i = j
    · subst hij; simp
    · exact le_of_eq (h i j hwi hwj hij)
  · intro h i j hwi hwj hij
    have hle := h i j hwi hwj
    have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv)
    omega

/-- Sign-equivalence characterization of `IsSos2` for nonnegative weights: `IsSos2 w` holds if and
only if every pair of indices with nonzero weights lies at distance at most `1`. -/
theorem isSos2_iff_ne_zero {T : ℕ} {w : Fin (T + 1) → ℝ} (hw_nn : ∀ i, 0 ≤ w i) :
    IsSos2 w ↔
      ∀ i j : Fin (T + 1), w i ≠ 0 → w j ≠ 0 →
        (i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1 := by
  rw [isSos2_iff]
  constructor
  · intro hsos i j hi hj
    by_cases hij : i = j
    · subst hij; omega
    · have hpi : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hi)
      have hpj : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hj)
      rcases hsos i j hpi hpj hij with h | h <;> omega
  · intro h i j hpi hpj hij
    have ⟨h1, h2⟩ := h i j hpi.ne' hpj.ne'
    have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv)
    omega

/-- Nonzero-support characterization via coordinatewise absolute value: `IsSos2 (fun i ↦ |w i|)`
holds if and only if every pair of indices with nonzero entries of `w` lies at distance at most
`1`. -/
theorem isSos2_abs_iff {T : ℕ} (w : Fin (T + 1) → ℝ) :
    IsSos2 (fun i ↦ |w i|) ↔
      ∀ i j : Fin (T + 1), w i ≠ 0 → w j ≠ 0 →
        (i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1 := by
  rw [isSos2_iff_ne_zero (fun i ↦ abs_nonneg (w i))]
  refine forall₂_congr fun i j ↦ ?_
  simp only [abs_ne_zero]

/-- On nonnegative weight vectors, `IsSos2 (fun i ↦ |w i|)` is equivalent to `IsSos2 w`. -/
theorem isSos2_abs_iff_of_nonneg {T : ℕ} {w : Fin (T + 1) → ℝ} (hw_nn : ∀ i, 0 ≤ w i) :
    IsSos2 (fun i ↦ |w i|) ↔ IsSos2 w := by
  rw [isSos2_abs_iff, ← isSos2_iff_ne_zero hw_nn]

/-- Non-adjacent separation for nonnegative SOS2 weights: if `(i : ℕ) + 2 ≤ j`, then at least
one of `w i` and `w j` vanishes. -/
theorem IsSos2.eq_zero_of_add_two_le {T : ℕ} {w : Fin (T + 1) → ℝ} (hsos : IsSos2 w)
    {i j : Fin (T + 1)} (hwi : 0 ≤ w i) (hwj : 0 ≤ w j) (hij : (i : ℕ) + 2 ≤ j) :
    w i = 0 ∨ w j = 0 := by
  by_cases hi0 : w i = 0
  · exact Or.inl hi0
  · by_cases hj0 : w j = 0
    · exact Or.inr hj0
    · exfalso
      have hpi : 0 < w i := lt_of_le_of_ne hwi (Ne.symm hi0)
      have hpj : 0 < w j := lt_of_le_of_ne hwj (Ne.symm hj0)
      have hne : i ≠ j := fun h ↦ by subst h; omega
      have hadj := hsos i j hpi hpj hne
      omega

/-- General non-adjacency exclusion for nonnegative SOS2 weights: if `i ≠ j` are not adjacent,
then at least one of `w i` and `w j` is zero. -/
theorem IsSos2.eq_zero_of_ne_adj {T : ℕ} {w : Fin (T + 1) → ℝ} (hsos : IsSos2 w)
    {i j : Fin (T + 1)} (hwi : 0 ≤ w i) (hwj : 0 ≤ w j) (hne : i ≠ j)
    (h1 : (i : ℕ) + 1 ≠ j) (h2 : (j : ℕ) + 1 ≠ i) :
    w i = 0 ∨ w j = 0 := by
  rcases lt_or_gt_of_ne (fun hv ↦ hne (Fin.ext hv)) with hlt | hlt
  · exact hsos.eq_zero_of_add_two_le hwi hwj (by omega)
  · exact (hsos.eq_zero_of_add_two_le hwj hwi (by omega)).symm

/-- Monotonicity of `IsSos2` under positive-support inclusion. -/
theorem IsSos2.mono_support {T : ℕ} {v w : Fin (T + 1) → ℝ} (hsos : IsSos2 w)
    (hsupp : ∀ i, 0 < v i → 0 < w i) :
    IsSos2 v :=
  fun i j hvi hvj hij ↦ hsos i j (hsupp i hvi) (hsupp j hvj) hij

/-- Nonnegative scalar multiplication preserves `IsSos2`. -/
theorem IsSos2.smul_nonneg {T : ℕ} {w : Fin (T + 1) → ℝ} (hsos : IsSos2 w)
    {c : ℝ} (hc : 0 ≤ c) :
    IsSos2 (c • w) := by
  refine hsos.mono_support fun i hi ↦ ?_
  by_cases hwi : 0 < w i
  · exact hwi
  · exfalso
    have hle : w i ≤ 0 := not_lt.mp hwi
    have hmul : c * w i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hle
    exact not_lt.mpr hmul hi

/-- The zero weight vector satisfies `IsSos2`. -/
theorem isSos2_zero (T : ℕ) : IsSos2 (0 : Fin (T + 1) → ℝ) := by
  intro i _ hi _
  exact absurd hi (lt_irrefl 0)

/-- Every canonical basis weight vector supported on a single index `k` satisfies `IsSos2`. -/
theorem isSos2_single {T : ℕ} (k : Fin (T + 1)) :
    IsSos2 (fun i ↦ if i = k then (1 : ℝ) else 0) := by
  intro i j hwi hwj hij
  dsimp only at hwi hwj
  split_ifs at hwi hwj with hik hjk
  · exact False.elim (hij (hik.trans hjk.symm))
  · norm_num at hwj
  · norm_num at hwi
  · norm_num at hwi

/-- Any vector `Pi.single k a` supported at a single coordinate satisfies `IsSos2`. -/
theorem isSos2_pi_single {T : ℕ} (k : Fin (T + 1)) (a : ℝ) : IsSos2 (Pi.single k a) := by
  intro i j hwi hwj hij
  have hi : i = k := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hwi
    exact lt_irrefl 0 hwi
  have hj : j = k := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hwj
    exact lt_irrefl 0 hwj
  exact False.elim (hij (hi.trans hj.symm))

/-- Every convex combination supported on an adjacent pair `(k.castSucc, k.succ)` satisfies
`IsSos2`. -/
theorem isSos2_adjacentPair {T : ℕ} (k : Fin T) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsSos2 (fun i ↦ if i = k.castSucc then 1 - t else if i = k.succ then t else 0) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa using isSos2_single k.castSucc
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
      have hfun :
          (fun i : Fin (T + 1) ↦
            if i = k.castSucc then (1 - 1 : ℝ) else if i = k.succ then 1 else 0) =
          (fun i : Fin (T + 1) ↦ if i = k.succ then (1 : ℝ) else 0) := by
        ext i
        by_cases h : i = k.castSucc
        · subst h; simp [hne]
        · simp [h]
      rw [hfun]
      exact isSos2_single k.succ
    · intro i j hwi hwj hij
      dsimp only at hwi hwj
      have hi : i = k.castSucc ∨ i = k.succ := by
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2] at hwi
      have hj : j = k.castSucc ∨ j = k.succ := by
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2] at hwj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact False.elim (hij rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hij rfl)

/-- Any linear combination of two consecutive coordinate basis vectors satisfies `IsSos2`. -/
theorem isSos2_pair_succ {T : ℕ} (k : Fin T) (a b : ℝ) :
    IsSos2 (fun j : Fin (T + 1) ↦ (if j = k.castSucc then a else 0) +
      (if j = k.succ then b else 0)) := by
  intro j₁ j₂ h₁ h₂ hij
  have hmem (j : Fin (T + 1))
      (hj : 0 < (if j = k.castSucc then a else 0) + (if j = k.succ then b else 0)) :
      j = k.castSucc ∨ j = k.succ := by
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hj
  rcases hmem j₁ h₁ with rfl | rfl <;> rcases hmem j₂ h₂ with rfl | rfl
  · exact False.elim (hij rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hij rfl)

/-- Adjacent-pair support localization: for `1 ≤ T`, every nonnegative SOS2 weight vector
vanishes outside `{k.castSucc, k.succ}` for at least one segment index `k : Fin T`. -/
theorem IsSos2.exists_adjacent_support {T : ℕ} (hT : 1 ≤ T) {w : Fin (T + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hsos : IsSos2 w) :
    ∃ k : Fin T, ∀ i : Fin (T + 1), i ≠ k.castSucc → i ≠ k.succ → w i = 0 := by
  let S : Finset (Fin (T + 1)) := Finset.univ.filter (fun i ↦ 0 < w i)
  rcases Finset.eq_empty_or_nonempty S with hS_empty | hS_ne
  · refine ⟨⟨0, hT⟩, fun i _ _ ↦ ?_⟩
    have hi_not_mem : i ∉ S := hS_empty ▸ Finset.notMem_empty i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not_mem
    exact le_antisymm hi_not_mem (hw_nn i)
  · let m := S.min' hS_ne
    have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
    have hwm : 0 < w m := (Finset.mem_filter.mp hm_mem).2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp m.isLt) with hm_lt | hm_eq
    · refine ⟨⟨m, hm_lt⟩, fun i hi0 hi1 ↦ ?_⟩
      by_contra hwi_ne
      have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi_ne)
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi_pos⟩
      have hm_le : m ≤ i := Finset.min'_le S i hi_mem
      have hi0' : (i : ℕ) ≠ m := fun hv ↦ hi0 (Fin.ext hv)
      have hi1' : (i : ℕ) ≠ (m : ℕ) + 1 := fun hv ↦ hi1 (Fin.ext hv)
      have hle2 : (m : ℕ) + 2 ≤ i := by omega
      rcases hsos.eq_zero_of_add_two_le (hw_nn m) (hw_nn i) hle2 with h0 | h0
      · exact hwm.ne' h0
      · exact hwi_ne h0
    · have hk_lt : T - 1 < T := Nat.sub_lt hT Nat.one_pos
      refine ⟨⟨T - 1, hk_lt⟩, fun i _ hi1 ↦ ?_⟩
      have hm_succ : (⟨T - 1, hk_lt⟩ : Fin T).succ = m := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [hm_succ] at hi1
      by_contra hwi_ne
      have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi_ne)
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi_pos⟩
      have hm_le : m ≤ i := Finset.min'_le S i hi_mem
      have hi_lt : (i : ℕ) < T + 1 := i.isLt
      have hi_eq : i = m := Fin.ext (by omega)
      exact hi1 hi_eq

/-- Every nonnegative SOS2 vector on `Fin (T + 1)` has all nonzero entries contained in
`{k, k + 1}` for some `k : Fin (T + 1)`. -/
theorem IsSos2.exists_adjacent_pair {T : ℕ} {w : Fin (T + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hsos : IsSos2 w) :
    ∃ k : Fin (T + 1), ∀ j : Fin (T + 1), w j ≠ 0 → j = k ∨ (j : ℕ) = (k : ℕ) + 1 := by
  cases T with
  | zero => exact ⟨0, fun j _ ↦ Or.inl (Fin.eq_zero j)⟩
  | succ T =>
    obtain ⟨k, hk⟩ := hsos.exists_adjacent_support (Nat.succ_pos T) hw_nn
    refine ⟨k.castSucc, fun j hj ↦ ?_⟩
    by_cases h1 : j = k.castSucc
    · exact Or.inl h1
    · by_cases h2 : j = k.succ
      · exact Or.inr (by rw [h2, Fin.val_succ, Fin.val_castSucc])
      · exact absurd (hk j h1 h2) hj

/-- Characterization of `IsSos2` for nonnegative weight vectors (`1 ≤ T`) as vanishing outside
some adjacent pair `{k.castSucc, k.succ}`. -/
theorem isSos2_iff_exists_adjacent_support {T : ℕ} (hT : 1 ≤ T) {w : Fin (T + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) :
    IsSos2 w ↔ ∃ k : Fin T, ∀ i : Fin (T + 1), i ≠ k.castSucc → i ≠ k.succ → w i = 0 := by
  constructor
  · exact fun hsos ↦ hsos.exists_adjacent_support hT hw_nn
  · rintro ⟨k, hk⟩ i j hwi hwj hij
    have hi_mem : i = k.castSucc ∨ i = k.succ := by
      by_contra hnot
      push Not at hnot
      exact hwi.ne' (hk i hnot.1 hnot.2)
    have hj_mem : j = k.castSucc ∨ j = k.succ := by
      by_contra hnot
      push Not at hnot
      exact hwj.ne' (hk j hnot.1 hnot.2)
    rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl
    · exact False.elim (hij rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hij rfl)

/-- Every nonnegative SOS2 weight vector has at most two nonzero coordinates. -/
theorem IsSos2.ncard_support_le_two {T : ℕ} {w : Fin (T + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hsos : IsSos2 w) :
    {i : Fin (T + 1) | w i ≠ 0}.ncard ≤ 2 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hsub : {i : Fin 1 | w i ≠ 0} ⊆ Set.univ := Set.subset_univ _
    have hle := Set.ncard_le_ncard hsub (Set.toFinite Set.univ)
    rw [Set.ncard_univ, Nat.card_fin] at hle
    exact hle.trans (by decide)
  · obtain ⟨k, hk⟩ := hsos.exists_adjacent_support hT hw_nn
    have hsub : {i : Fin (T + 1) | w i ≠ 0} ⊆ ({k.castSucc, k.succ} : Set (Fin (T + 1))) := by
      intro i hi
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hi (hk i hnot.1 hnot.2)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({k.castSucc, k.succ} : Set (Fin (T + 1))).ncard ≤ 2 := by
      have hins := Set.ncard_insert_le k.castSucc ({k.succ} : Set (Fin (T + 1)))
      rw [Set.ncard_singleton] at hins
      exact hins
    exact hle.trans hpair

end Sos2Predicate

/-! ### Piecewise-linear breakpoint graph and SOS2 convex combination equivalence -/

section PwlBreakpointGraph

private lemma sum_mul_adjacentPair {T : ℕ} (f : Fin (T + 1) → ℝ) (k : Fin T) (a b : ℝ) :
    (∑ i : Fin (T + 1), f i * (if i = k.castSucc then a else if i = k.succ then b else 0)) =
      a * f k.castSucc + b * f k.succ := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have hpt :
      (fun i : Fin (T + 1) ↦
        f i * (if i = k.castSucc then a else if i = k.succ then b else 0)) =
      (fun i : Fin (T + 1) ↦
        (if i = k.castSucc then a * f k.castSucc else 0) +
          (if i = k.succ then b * f k.succ else 0)) := by
    ext i
    by_cases h1 : i = k.castSucc
    · subst h1; simp [hne]; ring
    · by_cases h2 : i = k.succ
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  rw [hpt, Finset.sum_add_distrib]
  simp

private lemma sum_adjacentPair {T : ℕ} (k : Fin T) (t : ℝ) :
    (∑ i : Fin (T + 1),
      (if i = k.castSucc then 1 - t else if i = k.succ then t else (0 : ℝ))) = 1 := by
  have h := sum_mul_adjacentPair (fun _ : Fin (T + 1) ↦ (1 : ℝ)) k (1 - t) t
  simpa using h

/-- Planar convex-combination evaluation of breakpoints `(d i, y i)` against weight vector `w`:
`pwlEval d y w = (∑ i, d i * w i, ∑ i, y i * w i)`. -/
@[expose]
def pwlEval {T : ℕ} (d y w : Fin (T + 1) → ℝ) : ℝ × ℝ :=
  (∑ i, d i * w i, ∑ i, y i * w i)

/-- Definitional equality for `pwlEval`. -/
lemma pwlEval_def {T : ℕ} (d y w : Fin (T + 1) → ℝ) :
    pwlEval d y w = (∑ i, d i * w i, ∑ i, y i * w i) :=
  rfl

/-- Unfolding equality for `pwlEval`. -/
@[simp, grind =]
lemma pwlEval_apply {T : ℕ} (d y w : Fin (T + 1) → ℝ) :
    pwlEval d y w = (∑ i, d i * w i, ∑ i, y i * w i) :=
  rfl

/-- Evaluating `pwlEval` on a unit basis vector recovers the breakpoint `(d k, y k)`. -/
theorem pwlEval_single {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin (T + 1)) :
    pwlEval d y (fun i ↦ if i = k then (1 : ℝ) else 0) = (d k, y k) := by
  simp [pwlEval_apply]

/-- Evaluating `pwlEval` on an adjacent-pair convex combination recovers the linear interpolation
along segment `k`. -/
theorem pwlEval_adjacentPair {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (t : ℝ) :
    pwlEval d y (fun i ↦ if i = k.castSucc then 1 - t else if i = k.succ then t else 0) =
      ((1 - t) * d k.castSucc + t * d k.succ, (1 - t) * y k.castSucc + t * y k.succ) := by
  rw [pwlEval_apply, sum_mul_adjacentPair d k (1 - t) t, sum_mul_adjacentPair y k (1 - t) t]

/-- Membership of `p : ℝ × ℝ` in the `k`-th affine line segment joining `(d k.castSucc,
y k.castSucc)` and `(d k.succ, y k.succ)`. -/
@[expose]
def IsOnPwlSegment {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (p : ℝ × ℝ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1,
    p = ((1 - t) * d k.castSucc + t * d k.succ, (1 - t) * y k.castSucc + t * y k.succ)

/-- Definitional equality for `IsOnPwlSegment`. -/
lemma isOnPwlSegment_def {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (p : ℝ × ℝ) :
    IsOnPwlSegment d y k p =
      (∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = ((1 - t) * d k.castSucc + t * d k.succ,
          (1 - t) * y k.castSucc + t * y k.succ)) :=
  rfl

/-- Unfolding equivalence for `IsOnPwlSegment`. -/
@[grind =]
lemma isOnPwlSegment_iff {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) (p : ℝ × ℝ) :
    IsOnPwlSegment d y k p ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = ((1 - t) * d k.castSucc + t * d k.succ,
          (1 - t) * y k.castSucc + t * y k.succ) :=
  Iff.rfl

/-- The left endpoint `(d k.castSucc, y k.castSucc)` belongs to segment `k`. -/
theorem isOnPwlSegment_castSucc {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) :
    IsOnPwlSegment d y k (d k.castSucc, y k.castSucc) :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- The right endpoint `(d k.succ, y k.succ)` belongs to segment `k`. -/
theorem isOnPwlSegment_succ {T : ℕ} (d y : Fin (T + 1) → ℝ) (k : Fin T) :
    IsOnPwlSegment d y k (d k.succ, y k.succ) :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- Membership of `p : ℝ × ℝ` in the planar piecewise-linear breakpoint graph generated by
`((d i, y i))_{i : Fin (T + 1)}`: for `T = 0` it is the singleton `{(d 0, y 0)}`, and for `T ≥ 1`
it is the union of the `T` affine segments `IsOnPwlSegment d y k`. -/
@[expose]
def IsOnPwlGraph {T : ℕ} (d y : Fin (T + 1) → ℝ) (p : ℝ × ℝ) : Prop :=
  (T = 0 ∧ p = (d 0, y 0)) ∨ ∃ k : Fin T, IsOnPwlSegment d y k p

/-- Definitional equality for `IsOnPwlGraph`. -/
lemma isOnPwlGraph_def {T : ℕ} (d y : Fin (T + 1) → ℝ) (p : ℝ × ℝ) :
    IsOnPwlGraph d y p =
      ((T = 0 ∧ p = (d 0, y 0)) ∨ ∃ k : Fin T, IsOnPwlSegment d y k p) :=
  rfl

/-- Unfolding equivalence for `IsOnPwlGraph`. -/
@[grind =]
lemma isOnPwlGraph_iff {T : ℕ} (d y : Fin (T + 1) → ℝ) (p : ℝ × ℝ) :
    IsOnPwlGraph d y p ↔
      (T = 0 ∧ p = (d 0, y 0)) ∨ ∃ k : Fin T, IsOnPwlSegment d y k p :=
  Iff.rfl

/-- Every breakpoint `(d i, y i)` lies on the piecewise-linear breakpoint graph. -/
theorem isOnPwlGraph_breakpoint {T : ℕ} (d y : Fin (T + 1) → ℝ) (i : Fin (T + 1)) :
    IsOnPwlGraph d y (d i, y i) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Or.inl ⟨rfl, by rw [Fin.eq_zero i]⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi_lt | hi_eq
    · refine Or.inr ⟨⟨i, hi_lt⟩, ?_⟩
      simpa using isOnPwlSegment_castSucc d y ⟨i, hi_lt⟩
    · have hk_lt : T - 1 < T := Nat.sub_lt hT Nat.one_pos
      have hi_succ : (⟨T - 1, hk_lt⟩ : Fin T).succ = i := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      refine Or.inr ⟨⟨T - 1, hk_lt⟩, ?_⟩
      simpa [hi_succ] using isOnPwlSegment_succ d y ⟨T - 1, hk_lt⟩

private lemma exists_adjacentPair_of_isSos2 {T : ℕ} (hT : 1 ≤ T) {w : Fin (T + 1) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hsos : IsSos2 w) :
    ∃ (k : Fin T) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
      w = fun i ↦ if i = k.castSucc then 1 - t else if i = k.succ then t else 0 := by
  obtain ⟨k, hk⟩ := hsos.exists_adjacent_support hT hw_nn
  have hw_sum_pair : w k.castSucc + w k.succ = 1 := by
    have hsum_eq :
        (∑ i : Fin (T + 1), w i) =
          ∑ i : Fin (T + 1),
            (if i = k.castSucc then w k.castSucc else if i = k.succ then w k.succ else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · exact hk i h1 h2
    rw [hsum_eq] at hw_sum
    have hpair :=
      sum_mul_adjacentPair (fun _ : Fin (T + 1) ↦ (1 : ℝ)) k (w k.castSucc) (w k.succ)
    simp only [one_mul] at hpair
    linarith
  have hcast : w k.castSucc = 1 - w k.succ := by linarith
  refine ⟨k, w k.succ, ⟨hw_nn k.succ, by linarith [hw_nn k.castSucc]⟩, ?_⟩
  ext i
  split_ifs with h1 h2
  · rw [h1, hcast]
  · rw [h2]
  · exact hk i h1 h2

/-- Fundamental equivalence between SOS2 convex combinations and the planar piecewise-linear
breakpoint graph: a point `p : ℝ × ℝ` equals `pwlEval d y w` for some nonnegative, sum-to-one
SOS2 weight vector `w` if and only if `IsOnPwlGraph d y p`. -/
theorem exists_isSos2_pwlEval_iff_isOnPwlGraph {T : ℕ} (d y : Fin (T + 1) → ℝ) (p : ℝ × ℝ) :
    (∃ w : Fin (T + 1) → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ IsSos2 w ∧ pwlEval d y w = p) ↔
    IsOnPwlGraph d y p := by
  constructor
  · rintro ⟨w, hw_nn, hw_sum, hsos, rfl⟩
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · refine Or.inl ⟨rfl, ?_⟩
      have hw0 : w 0 = 1 := by simpa using hw_sum
      simp [pwlEval_apply, hw0]
    · obtain ⟨k, t, ht, hw_eq⟩ := exists_adjacentPair_of_isSos2 hT hw_nn hw_sum hsos
      refine Or.inr ⟨k, t, ht, ?_⟩
      rw [hw_eq, pwlEval_adjacentPair]
  · rintro (⟨rfl, rfl⟩ | ⟨k, t, ⟨ht0, ht1⟩, rfl⟩)
    · refine ⟨fun i ↦ if i = (0 : Fin 1) then (1 : ℝ) else 0, fun i ↦ ?_, ?_,
        isSos2_single 0, pwlEval_single d y 0⟩
      · dsimp only
        split_ifs <;> norm_num
      · simp
    · refine ⟨fun i ↦ if i = k.castSucc then 1 - t else if i = k.succ then t else 0,
        fun i ↦ ?_, sum_adjacentPair k t, isSos2_adjacentPair k ht0 ht1,
        pwlEval_adjacentPair d y k t⟩
      dsimp only
      split_ifs <;> linarith

/-- Under monotone breakpoints `d`, the first coordinate of `pwlEval d y w` for any convex
combination `w` lies in `[d 0, d T]`. -/
theorem pwlEval_fst_mem_Icc {T : ℕ} {d y w : Fin (T + 1) → ℝ}
    (hd : Monotone d) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (pwlEval d y w).1 ∈ Set.Icc (d 0) (d ⟨T, Nat.lt_succ_self T⟩) := by
  rw [pwlEval_apply]
  constructor
  · have hle : ∑ i : Fin (T + 1), d 0 * w i ≤ ∑ i : Fin (T + 1), d i * w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hd (Fin.zero_le i)) (hw_nn i)
    have hconst : ∑ i : Fin (T + 1), d 0 * w i = d 0 := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    linarith
  · have hle :
        ∑ i : Fin (T + 1), d i * w i ≤
          ∑ i : Fin (T + 1), d ⟨T, Nat.lt_succ_self T⟩ * w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : i ≤ ⟨T, Nat.lt_succ_self T⟩ := Nat.lt_succ_iff.mp i.isLt
      exact mul_le_mul_of_nonneg_right (hd hi_le) (hw_nn i)
    have hconst :
        ∑ i : Fin (T + 1), d ⟨T, Nat.lt_succ_self T⟩ * w i = d ⟨T, Nat.lt_succ_self T⟩ := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    linarith

/-- Under monotone breakpoints `d`, the first coordinate of any point on `IsOnPwlGraph d y`
lies in `[d 0, d T]`. -/
theorem isOnPwlGraph_fst_mem_Icc {T : ℕ} {d y : Fin (T + 1) → ℝ}
    (hd : Monotone d) {p : ℝ × ℝ} (hp : IsOnPwlGraph d y p) :
    p.1 ∈ Set.Icc (d 0) (d ⟨T, Nat.lt_succ_self T⟩) := by
  obtain ⟨w, hw_nn, hw_sum, _, rfl⟩ := (exists_isSos2_pwlEval_iff_isOnPwlGraph d y p).mpr hp
  exact pwlEval_fst_mem_Icc hd hw_nn hw_sum

private lemma pwlSegment_weights_eq_of_strictMono_le {T : ℕ} {d : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {k₁ k₂ : Fin T} (hk : k₁ ≤ k₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hx : (1 - t₁) * d k₁.castSucc + t₁ * d k₁.succ =
      (1 - t₂) * d k₂.castSucc + t₂ * d k₂.succ) :
    (fun i : Fin (T + 1) ↦
        if i = k₁.castSucc then 1 - t₁ else if i = k₁.succ then t₁ else 0) =
      (fun i : Fin (T + 1) ↦
        if i = k₂.castSucc then 1 - t₂ else if i = k₂.succ then t₂ else 0) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hd_lt : d k₁.castSucc < d k₁.succ := hd k₁.castSucc_lt_succ
    have hprod : (t₁ - t₂) * (d k₁.succ - d k₁.castSucc) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hdiff | hd_eq
    · rw [sub_eq_zero.mp hdiff]
    · exact False.elim (hd_lt.ne' (sub_eq_zero.mp hd_eq))
  · have hd_mid : d k₁.succ ≤ d k₂.castSucc := hd.monotone hlt
    have hd₁ : d k₁.castSucc < d k₁.succ := hd k₁.castSucc_lt_succ
    have hd₂ : d k₂.castSucc < d k₂.succ := hd k₂.castSucc_lt_succ
    have h_ub : (1 - t₁) * d k₁.castSucc + t₁ * d k₁.succ ≤ d k₁.succ := by
      have h1 : 0 ≤ 1 - t₁ := sub_nonneg.mpr ht₁.2
      nlinarith
    have h_lb : d k₂.castSucc ≤ (1 - t₂) * d k₂.castSucc + t₂ * d k₂.succ := by
      have h2 : 0 ≤ t₂ := ht₂.1
      nlinarith
    have hd_eq : d k₁.succ = d k₂.castSucc := by linarith
    have hk_eq : k₁.succ = k₂.castSucc := hd.injective hd_eq
    have hprod₁ : (1 - t₁) * (d k₁.succ - d k₁.castSucc) = 0 := by linarith
    have hprod₂ : t₂ * (d k₂.succ - d k₂.castSucc) = 0 := by linarith
    have ht₁_eq : t₁ = 1 := by
      rcases mul_eq_zero.mp hprod₁ with h | h
      · linarith
      · exact False.elim (hd₁.ne' (sub_eq_zero.mp h))
    have ht₂_eq : t₂ = 0 := by
      rcases mul_eq_zero.mp hprod₂ with h | h
      · exact h
      · exact False.elim (hd₂.ne' (sub_eq_zero.mp h))
    subst ht₁_eq ht₂_eq
    ext i
    by_cases h1 : i = k₁.succ
    · subst h1
      simp [hk_eq, hlt.ne']
    · have h2 : i ≠ k₂.castSucc := hk_eq ▸ h1
      simp [h1, h2]

private lemma pwlSegment_snd_eq_of_strictMono_le {T : ℕ} {d y : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {k₁ k₂ : Fin T} (hk : k₁ ≤ k₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hx : (1 - t₁) * d k₁.castSucc + t₁ * d k₁.succ =
      (1 - t₂) * d k₂.castSucc + t₂ * d k₂.succ) :
    (1 - t₁) * y k₁.castSucc + t₁ * y k₁.succ =
      (1 - t₂) * y k₂.castSucc + t₂ * y k₂.succ := by
  have hwt := pwlSegment_weights_eq_of_strictMono_le hd hk ht₁ ht₂ hx
  have h2 := congrArg (fun w ↦ (pwlEval d y w).2) hwt
  simpa only [pwlEval_adjacentPair] using h2

/-- Single-valued vertical functionality of the SOS2 piecewise-linear graph: under strictly
monotone breakpoints `d`, any two SOS2 convex combinations producing the same first coordinate
produce the same second coordinate. -/
theorem pwlEval_snd_eq_of_strictMono {T : ℕ} {d y w₁ w₂ : Fin (T + 1) → ℝ}
    (hd : StrictMono d)
    (hw₁_nn : ∀ i, 0 ≤ w₁ i) (hw₁_sum : ∑ i, w₁ i = 1) (hsos₁ : IsSos2 w₁)
    (hw₂_nn : ∀ i, 0 ≤ w₂ i) (hw₂_sum : ∑ i, w₂ i = 1) (hsos₂ : IsSos2 w₂)
    (hx : (pwlEval d y w₁).1 = (pwlEval d y w₂).1) :
    (pwlEval d y w₁).2 = (pwlEval d y w₂).2 := by
  have hg₁ : IsOnPwlGraph d y (pwlEval d y w₁) :=
    (exists_isSos2_pwlEval_iff_isOnPwlGraph d y (pwlEval d y w₁)).mp
      ⟨w₁, hw₁_nn, hw₁_sum, hsos₁, rfl⟩
  have hg₂ : IsOnPwlGraph d y (pwlEval d y w₂) :=
    (exists_isSos2_pwlEval_iff_isOnPwlGraph d y (pwlEval d y w₂)).mp
      ⟨w₂, hw₂_nn, hw₂_sum, hsos₂, rfl⟩
  rcases hg₁ with ⟨rfl, hp₁⟩ | ⟨k₁, t₁, ht₁, hp₁⟩
  · rcases hg₂ with ⟨_, hp₂⟩ | ⟨k₂, _⟩
    · rw [hp₁, hp₂]
    · exact Fin.elim0 k₂
  · rcases hg₂ with ⟨rfl, _⟩ | ⟨k₂, t₂, ht₂, hp₂⟩
    · exact Fin.elim0 k₁
    · have hx' :
          (1 - t₁) * d k₁.castSucc + t₁ * d k₁.succ =
            (1 - t₂) * d k₂.castSucc + t₂ * d k₂.succ := by
        have h1 : (pwlEval d y w₁).1 = (1 - t₁) * d k₁.castSucc + t₁ * d k₁.succ :=
          congrArg Prod.fst hp₁
        have h2 : (pwlEval d y w₂).1 = (1 - t₂) * d k₂.castSucc + t₂ * d k₂.succ :=
          congrArg Prod.fst hp₂
        linarith
      have hy1 : (pwlEval d y w₁).2 = (1 - t₁) * y k₁.castSucc + t₁ * y k₁.succ :=
        congrArg Prod.snd hp₁
      have hy2 : (pwlEval d y w₂).2 = (1 - t₂) * y k₂.castSucc + t₂ * y k₂.succ :=
        congrArg Prod.snd hp₂
      rw [hy1, hy2]
      rcases le_total k₁ k₂ with hk | hk
      · exact pwlSegment_snd_eq_of_strictMono_le hd hk ht₁ ht₂ hx'
      · exact (pwlSegment_snd_eq_of_strictMono_le hd hk ht₂ ht₁ hx'.symm).symm

/-- Single-valued vertical functionality on `IsOnPwlGraph`: under strictly monotone breakpoints
`d`, two points on `IsOnPwlGraph d y` with equal first coordinates have equal second
coordinates. -/
theorem isOnPwlGraph_snd_eq_of_strictMono {T : ℕ} {d y : Fin (T + 1) → ℝ}
    (hd : StrictMono d) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : IsOnPwlGraph d y p₁) (hp₂ : IsOnPwlGraph d y p₂) (hx : p₁.1 = p₂.1) :
    p₁.2 = p₂.2 := by
  obtain ⟨w₁, hw₁_nn, hw₁_sum, hsos₁, rfl⟩ :=
    (exists_isSos2_pwlEval_iff_isOnPwlGraph d y p₁).mpr hp₁
  obtain ⟨w₂, hw₂_nn, hw₂_sum, hsos₂, rfl⟩ :=
    (exists_isSos2_pwlEval_iff_isOnPwlGraph d y p₂).mpr hp₂
  exact pwlEval_snd_eq_of_strictMono hd hw₁_nn hw₁_sum hsos₁ hw₂_nn hw₂_sum hsos₂ hx

end PwlBreakpointGraph

/-! ### One-dimensional breakpoint grids and canonical barycentric weights -/

section BreakpointGridSection

/-- A non-uniform one-dimensional grid of `m + 1` strictly increasing real breakpoints. -/
@[ext]
structure BreakpointGrid (m : ℕ) where
  /-- Strictly increasing sequence of breakpoints. -/
  point : Fin (m + 1) → ℝ
  /-- Strict monotonicity of the breakpoint values. -/
  strictMono : StrictMono point

namespace BreakpointGrid

variable {m : ℕ} (g : BreakpointGrid m)

/-- Smallest breakpoint in `g`. -/
@[expose]
def minPoint : ℝ := g.point 0

/-- Largest breakpoint in `g`. -/
@[expose]
def maxPoint : ℝ := g.point (Fin.last m)

/-- Definitional equality for `BreakpointGrid.minPoint`. -/
lemma minPoint_def : g.minPoint = g.point 0 := rfl

/-- Definitional equality for `BreakpointGrid.maxPoint`. -/
lemma maxPoint_def : g.maxPoint = g.point (Fin.last m) := rfl

/-- `g.minPoint ≤ g.maxPoint`. -/
@[simp]
theorem minPoint_le_maxPoint : g.minPoint ≤ g.maxPoint :=
  g.strictMono.monotone (Fin.zero_le (Fin.last m))

/-- Every breakpoint of `g` lies in `[g.minPoint, g.maxPoint]`. -/
theorem point_mem_Icc (k : Fin (m + 1)) : g.point k ∈ Set.Icc g.minPoint g.maxPoint :=
  ⟨g.strictMono.monotone (Fin.zero_le k), g.strictMono.monotone (Fin.le_last k)⟩

/-- Monotonicity of `g.point`. -/
theorem point_mono : Monotone g.point := g.strictMono.monotone

end BreakpointGrid

/-- Predicate asserting that `ξ : Fin (m + 1) → ℝ` gives nonnegative `SOS2` barycentric weights
representing `x` on `g : BreakpointGrid m`. -/
@[expose]
def IsGridWeights {m : ℕ} (g : BreakpointGrid m) (x : ℝ) (ξ : Fin (m + 1) → ℝ) : Prop :=
  (∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSos2 ξ

/-- Definitional equality for `IsGridWeights`. -/
lemma isGridWeights_def {m : ℕ} (g : BreakpointGrid m) (x : ℝ) (ξ : Fin (m + 1) → ℝ) :
    IsGridWeights g x ξ =
      ((∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSos2 ξ) :=
  rfl

/-- Unfolding equivalence for `IsGridWeights`. -/
@[grind =]
lemma isGridWeights_iff {m : ℕ} {g : BreakpointGrid m} {x : ℝ} {ξ : Fin (m + 1) → ℝ} :
    IsGridWeights g x ξ ↔
      (∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSos2 ξ :=
  Iff.rfl

/-- Nonnegativity of `IsGridWeights` coordinates. -/
theorem IsGridWeights.nonneg {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) (k : Fin (m + 1)) : 0 ≤ ξ k :=
  hξ.1 k

/-- Normalization `∑ k, ξ k = 1` for `IsGridWeights`. -/
theorem IsGridWeights.sum_eq_one {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : ∑ k, ξ k = 1 :=
  hξ.2.1

/-- Barycentric coordinate identity `∑ k, ξ k * g.point k = x` for `IsGridWeights`. -/
theorem IsGridWeights.sum_mul_point {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : ∑ k, ξ k * g.point k = x :=
  hξ.2.2.1

/-- `IsSos2` property for `IsGridWeights`. -/
theorem IsGridWeights.isSos2 {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : IsSos2 ξ :=
  hξ.2.2.2

/-- First coordinate of `pwlEval g.point y ξ` equals `x` whenever `IsGridWeights g x ξ`. -/
theorem IsGridWeights.pwlEval_fst {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) (y : Fin (m + 1) → ℝ) :
    (pwlEval g.point y ξ).1 = x := by
  rw [pwlEval_apply]
  simpa only [mul_comm] using hξ.sum_mul_point

/-- Every `IsGridWeights` representation yields a point `(x, ∑ k, y k * ξ k)` on
`IsOnPwlGraph g.point y`. -/
theorem IsGridWeights.isOnPwlGraph {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) (y : Fin (m + 1) → ℝ) :
    IsOnPwlGraph g.point y (x, ∑ k, y k * ξ k) := by
  refine (exists_isSos2_pwlEval_iff_isOnPwlGraph g.point y _).mp
    ⟨ξ, hξ.nonneg, hξ.sum_eq_one, hξ.isSos2, ?_⟩
  exact Prod.ext (hξ.pwlEval_fst y) rfl

/-- If `IsGridWeights g x ξ`, then `x` lies in `[g.minPoint, g.maxPoint]`. -/
theorem IsGridWeights.mem_Icc {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) :
    x ∈ Set.Icc g.minPoint g.maxPoint := by
  have hmem := pwlEval_fst_mem_Icc (y := fun _ ↦ (0 : ℝ)) g.point_mono hξ.nonneg hξ.sum_eq_one
  rwa [hξ.pwlEval_fst] at hmem

/-- Existence of nonnegative `SOS2` barycentric weights for any `x ∈ [g.minPoint, g.maxPoint]`. -/
theorem exists_isGridWeights_of_mem_Icc {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    ∃ ξ : Fin (m + 1) → ℝ, IsGridWeights g x ξ := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ g.point k ≤ x
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx.1⟩⟩
  let k₀ := s.max' hs
  have hk₀_le : g.point k₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  by_cases heq : g.point k₀ = x
  · refine ⟨Pi.single k₀ 1, fun j ↦ ?_, by simp, by simp [Pi.single_apply, heq],
        isSos2_pi_single k₀ 1⟩
    by_cases hj : j = k₀ <;> simp [hj]
  · have hlt : g.point k₀ < x := lt_of_le_of_ne hk₀_le heq
    have hk₀_not_last : (k₀ : ℕ) < m := by
      by_contra hge
      have hlast : k₀ = Fin.last m := Fin.ext (by
        have hklt : (k₀ : ℕ) ≤ m := Nat.lt_succ_iff.mp k₀.isLt
        rw [Fin.val_last]
        omega)
      have hx2 : x ≤ g.point k₀ := by
        simpa only [hlast, BreakpointGrid.maxPoint_def] using hx.2
      linarith
    let kbase : Fin m := ⟨k₀, hk₀_not_last⟩
    have hlt₁ : x < g.point kbase.succ := by
      by_contra hle
      have hmem : kbase.succ ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ kbase.succ, not_lt.mp hle⟩
      have hle' := Finset.le_max' s kbase.succ hmem
      have hval : (kbase.succ : ℕ) ≤ (k₀ : ℕ) := Fin.le_def.mp hle'
      simp [kbase] at hval
    have hk₀_cs : k₀ = kbase.castSucc := Fin.ext rfl
    have hx_ge_cs : g.point kbase.castSucc ≤ x := by simpa [hk₀_cs] using hk₀_le
    have hstep : 0 < g.point kbase.succ - g.point kbase.castSucc := by linarith
    let t : ℝ := (x - g.point kbase.castSucc) / (g.point kbase.succ - g.point kbase.castSucc)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_ge_cs) hstep.le
    have ht1 : t ≤ 1 := (div_le_one hstep).mpr (by linarith)
    let ξ : Fin (m + 1) → ℝ := fun j ↦
      (if j = kbase.castSucc then 1 - t else 0) + (if j = kbase.succ then t else 0)
    have hne : g.point kbase.succ - g.point kbase.castSucc ≠ 0 := hstep.ne'
    refine ⟨ξ, fun j ↦ ?_, ?_, ?_, isSos2_pair_succ kbase (1 - t) t⟩
    · dsimp [ξ]; split_ifs <;> linarith
    · simp only [ξ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [ξ, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      dsimp [t]
      field_simp [hne]
      ring

/-- Global uniqueness of nonnegative `SOS2` barycentric weights on any `BreakpointGrid m`,
including at exact breakpoints. -/
theorem IsGridWeights.unique {m : ℕ} {g : BreakpointGrid m} {x : ℝ} {ξ₁ ξ₂ : Fin (m + 1) → ℝ}
    (h₁ : IsGridWeights g x ξ₁) (h₂ : IsGridWeights g x ξ₂) :
    ξ₁ = ξ₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    rw [Fin.eq_zero i]
    have hs1 : ξ₁ 0 = 1 := by simpa using h₁.sum_eq_one
    have hs2 : ξ₂ 0 = 1 := by simpa using h₂.sum_eq_one
    exact hs1.trans hs2.symm
  · obtain ⟨k₁, t₁, ht₁, hξ₁⟩ :=
      exists_adjacentPair_of_isSos2 hm h₁.nonneg h₁.sum_eq_one h₁.isSos2
    obtain ⟨k₂, t₂, ht₂, hξ₂⟩ :=
      exists_adjacentPair_of_isSos2 hm h₂.nonneg h₂.sum_eq_one h₂.isSos2
    have hx₁ : (1 - t₁) * g.point k₁.castSucc + t₁ * g.point k₁.succ = x := by
      have h := h₁.pwlEval_fst (fun _ ↦ (0 : ℝ))
      rw [hξ₁, pwlEval_adjacentPair] at h
      exact h
    have hx₂ : (1 - t₂) * g.point k₂.castSucc + t₂ * g.point k₂.succ = x := by
      have h := h₂.pwlEval_fst (fun _ ↦ (0 : ℝ))
      rw [hξ₂, pwlEval_adjacentPair] at h
      exact h
    rw [hξ₁, hξ₂]
    rcases le_total k₁ k₂ with hk | hk
    · exact pwlSegment_weights_eq_of_strictMono_le g.strictMono hk ht₁ ht₂ (hx₁.trans hx₂.symm)
    · exact (pwlSegment_weights_eq_of_strictMono_le g.strictMono hk ht₂ ht₁
        (hx₂.trans hx₁.symm)).symm

/-- Existence and uniqueness of nonnegative `SOS2` barycentric weights for any
`x ∈ [g.minPoint, g.maxPoint]`. -/
theorem existsUnique_isGridWeights_of_mem_Icc {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    ∃! ξ : Fin (m + 1) → ℝ, IsGridWeights g x ξ := by
  rcases exists_isGridWeights_of_mem_Icc g hx with ⟨ξ, hξ⟩
  exact ⟨ξ, hξ, fun _ h₂ ↦ h₂.unique hξ⟩

namespace BreakpointGrid

/-- Canonical nonnegative `SOS2` barycentric weights representing `x ∈ [g.minPoint, g.maxPoint]` on
`g : BreakpointGrid m` (defaulting to `0` off `[g.minPoint, g.maxPoint]`). -/
@[expose]
noncomputable def gridWeights {m : ℕ} (g : BreakpointGrid m) (x : ℝ) : Fin (m + 1) → ℝ :=
  if hx : x ∈ Set.Icc g.minPoint g.maxPoint then
    Classical.choose (exists_isGridWeights_of_mem_Icc g hx)
  else 0

/-- Definitional equality for `BreakpointGrid.gridWeights`. -/
lemma gridWeights_def {m : ℕ} (g : BreakpointGrid m) (x : ℝ) :
    g.gridWeights x =
      if hx : x ∈ Set.Icc g.minPoint g.maxPoint then
        Classical.choose (exists_isGridWeights_of_mem_Icc g hx)
      else 0 :=
  rfl

end BreakpointGrid

/-- For `x ∈ [g.minPoint, g.maxPoint]`, `g.gridWeights x` satisfies `IsGridWeights g x`. -/
theorem isGridWeights_gridWeights {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    IsGridWeights g x (g.gridWeights x) := by
  rw [BreakpointGrid.gridWeights_def, dite_eq_left hx]
  exact Classical.choose_spec (exists_isGridWeights_of_mem_Icc g hx)

/-- Uniqueness characterization: any `ξ` satisfying `IsGridWeights g x ξ` equals
`g.gridWeights x`. -/
theorem gridWeights_eq_of_isGridWeights {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) :
    g.gridWeights x = ξ :=
  (isGridWeights_gridWeights g hξ.mem_Icc).unique hξ

/-- At every breakpoint `g.point k`, `g.gridWeights (g.point k) = Pi.single k 1`. -/
@[simp]
theorem BreakpointGrid.gridWeights_point {m : ℕ} (g : BreakpointGrid m) (k : Fin (m + 1)) :
    g.gridWeights (g.point k) = Pi.single k 1 := by
  refine gridWeights_eq_of_isGridWeights ⟨fun j ↦ ?_, by simp, ?_, isSos2_pi_single k 1⟩
  · by_cases hj : j = k <;> simp [hj]
  · simp [Pi.single_apply]

/-- Explicit closed-form formula for `gridWeights` on any consecutive breakpoint interval
`[g.point k.castSucc, g.point k.succ]`. -/
theorem gridWeights_segment {m : ℕ} (g : BreakpointGrid m) (k : Fin m) {x : ℝ}
    (hx : x ∈ Set.Icc (g.point k.castSucc) (g.point k.succ)) :
    g.gridWeights x = fun j : Fin (m + 1) ↦
      (if j = k.castSucc then
        (g.point k.succ - x) / (g.point k.succ - g.point k.castSucc) else 0) +
      (if j = k.succ then
        (x - g.point k.castSucc) / (g.point k.succ - g.point k.castSucc) else 0) := by
  have hstep : 0 < g.point k.succ - g.point k.castSucc :=
    sub_pos.mpr (g.strictMono k.castSucc_lt_succ)
  have hne : g.point k.succ - g.point k.castSucc ≠ 0 := hstep.ne'
  refine gridWeights_eq_of_isGridWeights ⟨fun j ↦ ?_, ?_, ?_, isSos2_pair_succ k _ _⟩
  · dsimp only
    split_ifs
    · exact add_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hstep.le)
        (div_nonneg (sub_nonneg.mpr hx.1) hstep.le)
    · exact add_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hstep.le) le_rfl
    · exact add_nonneg le_rfl (div_nonneg (sub_nonneg.mpr hx.1) hstep.le)
    · norm_num
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]
    ring
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    field_simp [hne]
    ring

/-- The barycentric weight map `x ↦ g.gridWeights x` is continuous on `[g.minPoint, g.maxPoint]`. -/
theorem continuousOn_gridWeights {m : ℕ} (g : BreakpointGrid m) :
    ContinuousOn g.gridWeights (Set.Icc g.minPoint g.maxPoint) := by
  rw [continuousOn_pi]
  intro j
  cases m with
  | zero =>
    have hconst : Set.EqOn (fun x ↦ g.gridWeights x j) (fun _ ↦ (1 : ℝ))
        (Set.Icc g.minPoint g.maxPoint) := by
      intro x hx
      have heq : x = g.point 0 :=
        le_antisymm (hx.2.trans_eq g.maxPoint_def) (g.minPoint_def.symm.trans_le hx.1)
      dsimp only
      rw [heq, BreakpointGrid.gridWeights_point]
      fin_cases j
      simp
    exact continuousOn_const.congr hconst
  | succ m =>
    let cell (k : Fin (m + 1)) : Set ℝ := Set.Icc (g.point k.castSucc) (g.point k.succ)
    have hcover : Set.Icc g.minPoint g.maxPoint ⊆ ⋃ k : Fin (m + 1), cell k := by
      intro x hx
      rw [Set.mem_iUnion]
      classical
      let s : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ g.point i ≤ x
      have hs : s.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, g.minPoint_def.symm.trans_le hx.1⟩⟩
      let i₀ := s.max' hs
      by_cases hlast : (i₀ : ℕ) = m + 1
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_, ?_⟩
        · have hle := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
          have hcs : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc ≤ i₀ :=
            Fin.le_def.mpr (by simp; omega)
          exact le_trans (g.strictMono.monotone hcs) hle
        · exact (hx.2.trans_eq g.maxPoint_def).trans_eq (congrArg g.point (Fin.ext (by simp)))
      · have hlt : (i₀ : ℕ) < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) hlast
        let k : Fin (m + 1) := ⟨i₀, hlt⟩
        refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
        by_contra hlt'
        have hmem : k.succ ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hlt').le⟩
        have hle' := Finset.le_max' s k.succ hmem
        have : (k.succ : ℕ) ≤ (i₀ : ℕ) := Fin.le_def.mp hle'
        simp [k] at this
    have hseg (k : Fin (m + 1)) : ContinuousOn (fun x ↦ g.gridWeights x j) (cell k) := by
      let f : ℝ → ℝ := fun x ↦
        (if j = k.castSucc then
          (g.point k.succ - x) / (g.point k.succ - g.point k.castSucc) else 0) +
        (if j = k.succ then
          (x - g.point k.castSucc) / (g.point k.succ - g.point k.castSucc) else 0)
      have hf : Continuous f := by
        dsimp [f]
        refine Continuous.add ?_ ?_ <;> split_ifs <;> fun_prop
      exact hf.continuousOn.congr fun x hx ↦ congrFun (gridWeights_segment g k hx) j
    have hbi : ContinuousOn (fun x ↦ g.gridWeights x j) (⋃ k : Fin (m + 1), cell k) :=
      (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) (fun k ↦ hseg k)
    exact hbi.mono hcover

/-- For any `SOS2` dominating vector `ζ : Fin (m + 2) → ℝ` with `ξ ≤ ζ` and
`IsGridWeights g x ξ`, `x` lies in `[g.point k.castSucc, g.point k.succ]` for some adjacent cell
`k : Fin (m + 1)`. -/
theorem IsGridWeights.mem_cell_of_le_sos2 {m : ℕ} {g : BreakpointGrid (m + 1)} {x : ℝ}
    {ξ ζ : Fin (m + 2) → ℝ} (hξ : IsGridWeights g x ξ) (hsos : IsSos2 ζ) (hle : ξ ≤ ζ) :
    ∃ k : Fin (m + 1), x ∈ Set.Icc (g.point k.castSucc) (g.point k.succ) := by
  have hζ_nn : ∀ j, 0 ≤ ζ j := fun j ↦ (hξ.nonneg j).trans (hle j)
  obtain ⟨k, hk⟩ := hsos.exists_adjacent_support (Nat.succ_pos m) hζ_nn
  refine ⟨k, ?_, ?_⟩
  · rw [← hξ.sum_mul_point]
    calc
      g.point k.castSucc = ∑ j : Fin (m + 2), ξ j * g.point k.castSucc := by
        rw [← Finset.sum_mul, hξ.sum_eq_one, one_mul]
      _ ≤ ∑ j : Fin (m + 2), ξ j * g.point j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hzj : ξ j = 0
        · simp [hzj]
        · have hζ : ζ j ≠ 0 := fun hz ↦ hzj (le_antisymm (hz ▸ hle j) (hξ.nonneg j))
          have hkcs_le : k.castSucc ≤ j := by
            by_cases h1 : j = k.castSucc
            · exact h1.symm.le
            · by_cases h2 : j = k.succ
              · exact h2 ▸ k.castSucc_lt_succ.le
              · exact absurd (hk j h1 h2) hζ
          exact mul_le_mul_of_nonneg_left (g.point_mono hkcs_le) (hξ.nonneg j)
  · rw [← hξ.sum_mul_point]
    calc
      ∑ j : Fin (m + 2), ξ j * g.point j ≤ ∑ j : Fin (m + 2), ξ j * g.point k.succ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hzj : ξ j = 0
        · simp [hzj]
        · have hζ : ζ j ≠ 0 := fun hz ↦ hzj (le_antisymm (hz ▸ hle j) (hξ.nonneg j))
          have hj_le_succ : j ≤ k.succ := by
            by_cases h1 : j = k.castSucc
            · exact h1 ▸ k.castSucc_lt_succ.le
            · by_cases h2 : j = k.succ
              · exact h2.le
              · exact absurd (hk j h1 h2) hζ
          exact mul_le_mul_of_nonneg_left (g.point_mono hj_le_succ) (hξ.nonneg j)
      _ = g.point k.succ := by
        rw [← Finset.sum_mul, hξ.sum_eq_one, one_mul]

/-- The convex hull of the breakpoints of `g` equals the closed interval
`[g.minPoint, g.maxPoint]`. -/
theorem BreakpointGrid.convexHull_point_eq_Icc {m : ℕ} (g : BreakpointGrid m) :
    convexHull ℝ (Set.range g.point) = Set.Icc g.minPoint g.maxPoint := by
  refine subset_antisymm ?_ ?_
  · exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact g.point_mem_Icc k) (convex_Icc _ _)
  · exact (convex_convexHull ℝ (Set.range g.point)).ordConnected.out
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨Fin.last m, rfl⟩)

end BreakpointGridSection

/-! ### Non-vacuity and LP-relaxation sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 3` (`T = 2`, breakpoints `[0, 1, 2]`, nonconvex values
`[0, 2, 0]`): the midpoint `(1, 2)` lies on the PWL graph and is realized by the SOS2 weight
vector `(0, 1, 0)`. -/
private theorem pwlGraph_nonconvex_midpoint_witness :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 2, 0]
    let w : Fin 3 → ℝ := ![0, 1, 0]
    IsOnPwlGraph d y (1, 2) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ IsSos2 w ∧ pwlEval d y w = (1, 2) := by
  intro d y w
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := by
    intro i
    fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [w]
  have hsos : IsSos2 w := by
    intro i j hwi hwj hij
    fin_cases i <;> fin_cases j <;> simp [w] at hwi hwj
    exact False.elim (hij rfl)
  have heval : pwlEval d y w = (1, 2) := by
    rw [pwlEval_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [d, y, w]
  refine ⟨?_, hw_nn, hw_sum, hsos, heval⟩
  exact (exists_isSos2_pwlEval_iff_isOnPwlGraph d y (1, 2)).mp
    ⟨w, hw_nn, hw_sum, hsos, heval⟩

/-- LP-relaxation sharpness witness on `Fin 3`: for breakpoints `[0, 1, 2]` and nonconvex values
`[0, 2, 0]`, the point `(1, 0)` is realized by the convex combination `(1 / 2, 0, 1 / 2)`, which
violates `IsSos2` because indices `0` and `2` are non-adjacent. -/
private theorem lpRelaxation_nonSos2_witness :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 2, 0]
    let w : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ pwlEval d y w = (1, 0) ∧ ¬ IsSos2 w := by
  intro d y w
  refine ⟨fun i ↦ ?_, ?_, ?_, fun hsos ↦ ?_⟩
  · fin_cases i <;> norm_num [w]
  · rw [Fin.sum_univ_three]
    norm_num [w]
  · rw [pwlEval_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [d, y, w]
  · have hadj := hsos (0 : Fin 3) (2 : Fin 3) (by norm_num [w]) (by norm_num [w]) (by decide)
    simp at hadj

/-- Graph exclusion witness on `Fin 3`: for breakpoints `[0, 1, 2]` and nonconvex values
`[0, 2, 0]`, the LP-relaxation point `(1, 0)` does not lie on the PWL breakpoint graph. -/
private theorem not_isOnPwlGraph_lpRelaxation_witness :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 2, 0]
    ¬ IsOnPwlGraph d y (1, 0) := by
  intro d y hp
  have hd : StrictMono d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hmid : IsOnPwlGraph d y (1, 2) := pwlGraph_nonconvex_midpoint_witness.1
  have hy_eq : ((1 : ℝ), (2 : ℝ)).2 = ((1 : ℝ), (0 : ℝ)).2 :=
    isOnPwlGraph_snd_eq_of_strictMono hd hmid hp rfl
  norm_num at hy_eq

/-- Sharpness of `StrictMono d` for vertical uniqueness on `Fin 3`: with non-strictly monotone
breakpoints `[0, 1, 1]` and values `[0, 2, 0]`, both `(1, 2)` and `(1, 1)` lie on the PWL
breakpoint graph with equal first coordinate `1` and distinct second coordinates `2 ≠ 1`. -/
private theorem pwlGraph_non_strictMono_witness :
    let d : Fin 3 → ℝ := ![0, 1, 1]
    let y : Fin 3 → ℝ := ![0, 2, 0]
    IsOnPwlGraph d y (1, 2) ∧ IsOnPwlGraph d y (1, 1) ∧
      ((1 : ℝ), (2 : ℝ)).1 = ((1 : ℝ), (1 : ℝ)).1 ∧
      ((1 : ℝ), (2 : ℝ)).2 ≠ ((1 : ℝ), (1 : ℝ)).2 := by
  intro d y
  refine ⟨?_, ?_, rfl, by norm_num⟩
  · refine Or.inr ⟨(0 : Fin 2), 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp [d, y]
  · refine Or.inr ⟨(1 : Fin 2), 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [d, y]
    norm_num

/-- Non-uniform three-breakpoint grid witness `[0, 1, 4]` at `x = 2`: verifies unique fractional
`SOS2` barycentric weights `![0, 2 / 3, 1 / 3]`. -/
private theorem breakpointGrid_gridWeights_witness :
    ∃ g : BreakpointGrid 2, g.gridWeights 2 = ![0, 2 / 3, 1 / 3] := by
  let g : BreakpointGrid 2 :=
    { point := ![0, 1, 4]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  refine ⟨g, gridWeights_eq_of_isGridWeights (isGridWeights_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, ?_, ?_⟩)⟩
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three, g]; norm_num
  · have hvec : (![0, 2 / 3, 1 / 3] : Fin 3 → ℝ) = fun j : Fin 3 ↦
        (if j = (1 : Fin 2).castSucc then (2 / 3 : ℝ) else 0) +
          (if j = (1 : Fin 2).succ then 1 / 3 else 0) := by
      ext j; fin_cases j <;> norm_num
    rw [hvec]
    exact isSos2_pair_succ (1 : Fin 2) (2 / 3) (1 / 3)

/-- Combined non-vacuity and sharpness witness on `Fin 3` (`T = 2`, breakpoints `[0, 1, 2]`,
nonconvex values `[0, 2, 0]`): `(1, 2)` is on the PWL graph with SOS2 realization `(0, 1, 0)`,
`(1, 0)` is realized by the non-SOS2 convex combination `(1 / 2, 0, 1 / 2)`, and `(1, 0)` is not
on the PWL graph. -/
private theorem sos2_pwlGraph_witnesses :
    let d : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 2, 0]
    let wSos : Fin 3 → ℝ := ![0, 1, 0]
    let wLp : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    (IsOnPwlGraph d y (1, 2) ∧
      (∀ i, 0 ≤ wSos i) ∧ (∑ i, wSos i = 1) ∧ IsSos2 wSos ∧ pwlEval d y wSos = (1, 2)) ∧
    ((∀ i, 0 ≤ wLp i) ∧ (∑ i, wLp i = 1) ∧ pwlEval d y wLp = (1, 0) ∧ ¬ IsSos2 wLp) ∧
    ¬ IsOnPwlGraph d y (1, 0) :=
  ⟨pwlGraph_nonconvex_midpoint_witness, lpRelaxation_nonSos2_witness,
    not_isOnPwlGraph_lpRelaxation_witness⟩

end Witnesses

end PaperLib.Optimization
