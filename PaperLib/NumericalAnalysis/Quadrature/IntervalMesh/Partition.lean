module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical 1D Interval Partitions, Uniform Meshes, Cell Averages, and Riemann Sums

Strictly increasing finite partitions of a compact interval `[a, b]`, uniform meshes,
quasi-uniformity ratios, the refinement partial order and common refinement, piecewise-constant
cell-average projections with `L^p` contractivity and `O(h)` error bounds for Lipschitz and
`W^{1,p}` functions, and tagged Riemann-sum error estimates in `C^1`/Lipschitz and bounded
variation norms.

## Main declarations

- `NumericalAnalysis.IntervalMesh.Partition1D`: finite strictly increasing partition of `[a, b]`
  with endpoints `left`, `right`, `midpoint`, positive cell widths `stepLen`, half-open cells
  `cell`, telescoping sums (`sum_stepLen`, `sum_sub_eq`), integral decomposition
  (`integral_eq_sum`), and variation additivity (`sum_eVariationOn_Icc`).
- `NumericalAnalysis.IntervalMesh.Partition1D.meshSize`, `minStepLen`, `quasiUniformityRatio`,
  `IsQuasiUniform`: mesh size, minimum step length, and quasi-uniformity ratio.
- `NumericalAnalysis.IntervalMesh.Partition1D.Refines`, `commonRefinement`, `instPartialOrder`:
  refinement partial order and least common refinement.
- `NumericalAnalysis.IntervalMesh.uniformPartition1D`: uniform `N`-cell partition of `[a, b]`.
- `NumericalAnalysis.IntervalMesh.Partition1D.cellMean`, `cellAverage`: piecewise-constant cell
  average projection, `L^p` contractivity (`eLpNorm_cellAverage_le`), and `O(h)` accuracy for
  Lipschitz (`norm_sub_cellAverage_le_of_lip`, `eLpNorm_sub_cellAverage_le_of_lip`) and `W^{1,p}`
  functions (`eLpNorm_sub_cellAverage_le_of_integral_deriv`,
  `eLpNorm_sub_cellAverage_le_of_hasDerivAt`, `eLpNorm_sub_cellAverage_le_of_ac`).
- `NumericalAnalysis.IntervalMesh.TaggedPartition1D`, `riemannSum`, `leftRiemannSum`,
  `rightRiemannSum`: tagged partitions and Riemann-sum error bounds in Lipschitz/`C^1` and
  bounded variation norms.
-/

@[expose] public section

namespace NumericalAnalysis.IntervalMesh

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1D Interval Partitions -/

/-- A finite strictly increasing partition of `[a, b]` into `n` subintervals `[x_i, x_{i+1}]`.
When `a = b`, the unique partition has `n = 0`; when `a < b`, necessarily `0 < n`. -/
structure Partition1D (a b : ℝ) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- Strictly increasing sequence of `n + 1` nodes from `a` to `b`. -/
  node : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the partition nodes. -/
  strictMono : StrictMono node
  /-- The initial node equals `a`. -/
  node_zero : node 0 = a
  /-- The terminal node equals `b`. -/
  node_last : node (Fin.last n) = b

namespace Partition1D

/-- Extensionality for `Partition1D a b`: equal cell counts and matching nodes yield equality. -/
@[ext (iff := false)]
theorem ext {a b : ℝ} {P Q : Partition1D a b} (hn : P.n = Q.n)
    (hnode : ∀ i : Fin (P.n + 1), P.node i = Q.node ⟨i.val, hn ▸ i.isLt⟩) : P = Q := by
  rcases P with ⟨n₁, node₁, sm₁, z₁, l₁⟩
  rcases Q with ⟨n₂, node₂, sm₂, z₂, l₂⟩
  dsimp only at hn hnode
  subst hn
  have h : node₁ = node₂ := funext hnode
  subst h; rfl

/-- Extensionality characterization for `Partition1D a b`. -/
theorem ext_iff {a b : ℝ} {P Q : Partition1D a b} :
    P = Q ↔ ∃ hn : P.n = Q.n, ∀ i : Fin (P.n + 1), P.node i = Q.node ⟨i.val, hn ▸ i.isLt⟩ :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hn, hnode⟩ ↦ ext hn hnode⟩

/-- Any partition of `[a, b]` witnesses `a ≤ b`. -/
theorem le_endpoints {a b : ℝ} (P : Partition1D a b) : a ≤ b := by
  have h := P.strictMono.monotone (Fin.zero_le (Fin.last P.n))
  rwa [P.node_zero, P.node_last] at h

/-- A zero-cell partition forces `a = b`. -/
theorem eq_of_n_eq_zero {a b : ℝ} (P : Partition1D a b) (hn : P.n = 0) : a = b := by
  have h0 : (0 : Fin (P.n + 1)) = Fin.last P.n := Fin.ext (by simp [hn])
  calc a = P.node 0 := P.node_zero.symm
    _ = P.node (Fin.last P.n) := congrArg P.node h0
    _ = b := P.node_last

/-- Any partition of a nondegenerate interval `[a, b]` (`a < b`) has at least one cell. -/
theorem pos_n_of_lt {a b : ℝ} (P : Partition1D a b) (hab : a < b) : 0 < P.n := by
  by_contra h
  exact hab.ne (P.eq_of_n_eq_zero (Nat.eq_zero_of_le_zero (Nat.not_lt.mp h)))

/-- A partition with at least one cell forces `a < b`. -/
theorem lt_of_pos_n {a b : ℝ} (P : Partition1D a b) (hn : 0 < P.n) : a < b := by
  have h : P.node 0 < P.node (Fin.last P.n) := P.strictMono (Fin.mk_lt_mk.mpr hn)
  rwa [P.node_zero, P.node_last] at h

/-- Left endpoint `x_i` of the `i`-th cell. -/
def left {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : ℝ := P.node i.castSucc

theorem left_def {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : P.left i = P.node i.castSucc := rfl

/-- Right endpoint `x_{i+1}` of the `i`-th cell. -/
def right {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : ℝ := P.node i.succ

theorem right_def {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : P.right i = P.node i.succ := rfl

/-- Midpoint `(x_i + x_{i+1}) / 2` of the `i`-th cell. -/
noncomputable def midpoint {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : ℝ :=
  (P.left i + P.right i) / 2

theorem midpoint_def {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.midpoint i = (P.left i + P.right i) / 2 := rfl

/-- Length `x_{i+1} - x_i` of the `i`-th cell. -/
def stepLen {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : ℝ := P.right i - P.left i

theorem stepLen_def {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.stepLen i = P.right i - P.left i := rfl

/-- Half-open cell `[x_i, x_{i+1})` associated to index `i`. -/
def cell {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : Set ℝ := Set.Ico (P.left i) (P.right i)

theorem cell_def {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.cell i = Set.Ico (P.left i) (P.right i) := rfl

theorem left_lt_right {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : P.left i < P.right i :=
  P.strictMono (Fin.castSucc_lt_succ (i := i))

theorem left_le_right {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : P.left i ≤ P.right i :=
  (P.left_lt_right i).le

theorem stepLen_pos {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : 0 < P.stepLen i :=
  sub_pos.mpr (P.left_lt_right i)

theorem stepLen_nonneg {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : 0 ≤ P.stepLen i :=
  (P.stepLen_pos i).le

theorem node_mem_Icc {a b : ℝ} (P : Partition1D a b) (i : Fin (P.n + 1)) :
    P.node i ∈ Set.Icc a b :=
  ⟨by simpa [P.node_zero] using P.strictMono.monotone (Fin.zero_le i),
    by simpa [P.node_last] using P.strictMono.monotone (Fin.le_last i)⟩

theorem left_mem_Icc {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : P.left i ∈ Set.Icc a b :=
  P.node_mem_Icc i.castSucc

theorem right_mem_Icc {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) : P.right i ∈ Set.Icc a b :=
  P.node_mem_Icc i.succ

theorem midpoint_mem_Ioo {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.midpoint i ∈ Set.Ioo (P.left i) (P.right i) :=
  ⟨by rw [midpoint_def]; linarith [P.left_lt_right i],
    by rw [midpoint_def]; linarith [P.left_lt_right i]⟩

theorem midpoint_mem_Icc {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.midpoint i ∈ Set.Icc a b :=
  ⟨(P.left_mem_Icc i).1.trans (P.midpoint_mem_Ioo i).1.le,
    (P.midpoint_mem_Ioo i).2.le.trans (P.right_mem_Icc i).2⟩

theorem cell_subset_Ico {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.cell i ⊆ Set.Ico a b := fun _ hx ↦
  ⟨(P.left_mem_Icc i).1.trans hx.1, hx.2.trans_le (P.right_mem_Icc i).2⟩

theorem Icc_cell_subset_Icc {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    Set.Icc (P.left i) (P.right i) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (P.left_mem_Icc i).1 (P.right_mem_Icc i).2

theorem cell_subset_Icc {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.cell i ⊆ Set.Icc a b := (P.cell_subset_Ico i).trans Set.Ico_subset_Icc_self

theorem measurableSet_cell {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    MeasurableSet (P.cell i) := measurableSet_Ico

theorem volume_cell {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    volume (P.cell i) = ENNReal.ofReal (P.stepLen i) := Real.volume_Ico

/-- Distinct half-open cells `[x_i, x_{i+1})` are pairwise disjoint. -/
theorem pairwiseDisjoint_cell {a b : ℝ} (P : Partition1D a b) :
    Pairwise (Disjoint on P.cell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [cell_def, left_def, right_def] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt), hxi.2, hxj.1]
  · linarith [P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt), hxj.2, hxi.1]

/-- The half-open cells partition `[a, b)`. -/
theorem iUnion_cell_eq_Ico {a b : ℝ} (P : Partition1D a b) :
    ⋃ i : Fin P.n, P.cell i = Set.Ico a b := by
  ext x; simp only [Set.mem_iUnion, cell_def, Set.mem_Ico]
  refine ⟨fun ⟨i, hx1, hx2⟩ ↦
      ⟨(P.left_mem_Icc i).1.trans hx1, hx2.trans_le (P.right_mem_Icc i).2⟩, fun ⟨hax, hxb⟩ ↦ ?_⟩
  let s := Finset.univ.filter fun k : Fin (P.n + 1) ↦ P.node k ≤ x
  have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.node_zero.symm ▸ hax⟩⟩
  let k := s.max' hne
  have hk_le : P.node k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s hne)).2
  have hk_lt : k.val < P.n := by
    by_contra h
    have hkeq : k = Fin.last P.n := Fin.ext (by simp; omega)
    rw [hkeq, P.node_last] at hk_le; linarith
  refine ⟨⟨k.val, hk_lt⟩, hk_le, ?_⟩
  by_contra hxge; push Not at hxge; rw [right_def] at hxge
  have hle := Finset.le_max' s ((⟨k.val, hk_lt⟩ : Fin P.n).succ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxge⟩)
  change k.val + 1 ≤ k.val at hle; omega

/-! ### Telescoping Sums, Integral Decomposition, and Variation Additivity -/

/-- Exact telescoping identity `∑ i, (g (P.right i) - g (P.left i)) = g b - g a`. -/
theorem sum_sub_eq {E : Type*} [AddCommGroup E] {a b : ℝ} (P : Partition1D a b) (g : ℝ → E) :
    ∑ i : Fin P.n, (g (P.right i) - g (P.left i)) = g b - g a := by
  suffices h : ∀ (m : ℕ) (x : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (g (x i.succ) - g (x i.castSucc)) = g (x (Fin.last m)) - g (x 0) by
    simpa [right_def, left_def, P.node_zero, P.node_last] using h P.n P.node
  intro m; induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x; rw [Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin m, (g (x i.castSucc.succ) - g (x i.castSucc.castSucc)) =
        ∑ i : Fin m, (g (x i.succ.castSucc) - g (x i.castSucc.castSucc)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hsum, ih (fun i ↦ x i.castSucc), Fin.succ_last, Fin.castSucc_zero]; abel

/-- Exact telescoping sum of cell widths: `∑ i, P.stepLen i = b - a`. -/
theorem sum_stepLen {a b : ℝ} (P : Partition1D a b) :
    ∑ i : Fin P.n, P.stepLen i = b - a := P.sum_sub_eq id

/-- Exact integral decomposition over the cells of `P`. -/
theorem integral_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) {f : ℝ → E} (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = ∑ i : Fin P.n, ∫ x in P.left i..P.right i, f x := by
  let extNode : ℕ → ℝ := fun k ↦ if hk : k ≤ P.n then P.node ⟨k, Nat.lt_succ_of_le hk⟩ else b
  have hsub : ∀ k < P.n, IntervalIntegrable f volume (extNode k) (extNode (k + 1)) := by
    intro k hk
    have hk2 : k + 1 ≤ P.n := Nat.succ_le_of_lt hk
    simp only [extNode, hk.le, hk2, ↓reduceDIte]
    exact hf.mono_set (Set.uIcc_subset_uIcc
      (Set.Icc_subset_uIcc (P.node_mem_Icc ⟨k, Nat.lt_succ_of_le hk.le⟩))
      (Set.Icc_subset_uIcc (P.node_mem_Icc ⟨k + 1, Nat.lt_succ_of_le hk2⟩)))
  have h := intervalIntegral.sum_integral_adjacent_intervals hsub
  have h0 : extNode 0 = a := by simp [extNode, P.node_zero]
  have hn : extNode P.n = b := by simp only [extNode, le_rfl, ↓reduceDIte]; exact P.node_last
  rw [h0, hn] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in extNode k..extNode (k + 1), f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi2 : i.val + 1 ≤ P.n := Nat.succ_le_of_lt i.isLt
  simp only [extNode, i.isLt.le, hi2, ↓reduceDIte, left_def, right_def]; rfl

/-- Exact additivity of total variation (`eVariationOn`) across the closed cells of `P`. -/
theorem sum_eVariationOn_Icc {E : Type*} [PseudoEMetricSpace E] {a b : ℝ}
    (P : Partition1D a b) (f : ℝ → E) :
    ∑ i : Fin P.n, eVariationOn f (Set.Icc (P.left i) (P.right i)) =
      eVariationOn f (Set.Icc a b) := by
  suffices h : ∀ (m : ℕ) (x : Fin (m + 1) → ℝ), StrictMono x →
      ∑ i : Fin m, eVariationOn f (Set.Icc (x i.castSucc) (x i.succ)) =
        eVariationOn f (Set.Icc (x 0) (x (Fin.last m))) by
    simpa [left_def, right_def, P.node_zero, P.node_last] using h P.n P.node P.strictMono
  intro m; induction m with
  | zero => intro x _; simp [Set.Icc_self, eVariationOn.subsingleton]
  | succ m ih =>
    intro x hx; rw [Fin.sum_univ_castSucc]
    have hx' : StrictMono (fun i : Fin (m + 1) ↦ x i.castSucc) :=
      fun i j hij ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hsum_eq : ∑ i : Fin m, eVariationOn f (Set.Icc (x i.castSucc.castSucc)
        (x i.castSucc.succ)) =
        ∑ i : Fin m, eVariationOn f (Set.Icc (x i.castSucc.castSucc) (x i.succ.castSucc)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hsum_eq, ih (fun i ↦ x i.castSucc) hx']
    have hadd := eVariationOn.Icc_add_Icc (s := Set.univ) (b := x (Fin.last m).castSucc) f
      (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)) (Set.mem_univ _)
    simp only [Set.univ_inter] at hadd
    simpa [Fin.castSucc_zero, Fin.succ_last] using hadd

/-! ### Mesh Size, Minimum Step Length, and Quasi-Uniformity -/

/-- The mesh size `h(P) = max_i (x_{i+1} - x_i)` of `P` (equal to `0` if `P.n = 0`). -/
noncomputable def meshSize {a b : ℝ} (P : Partition1D a b) : ℝ :=
  if h : 0 < P.n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ P.stepLen else 0

theorem meshSize_def {a b : ℝ} (P : Partition1D a b) :
    P.meshSize = if h : 0 < P.n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ P.stepLen else 0 := rfl

@[simp, grind =]
theorem meshSize_eq_zero_of_n_eq_zero {a b : ℝ} (P : Partition1D a b) (hn : P.n = 0) :
    P.meshSize = 0 := by simp [meshSize_def, hn]

theorem stepLen_le_meshSize {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.stepLen i ≤ P.meshSize := by
  have hn : 0 < P.n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [meshSize_def, hn, ↓reduceDIte]; exact Finset.le_sup' P.stepLen (Finset.mem_univ i)

theorem meshSize_nonneg {a b : ℝ} (P : Partition1D a b) : 0 ≤ P.meshSize := by
  by_cases hn : 0 < P.n
  · exact (P.stepLen_nonneg ⟨0, hn⟩).trans (P.stepLen_le_meshSize ⟨0, hn⟩)
  · simp [meshSize_def, hn]

theorem meshSize_pos_of_pos_n {a b : ℝ} (P : Partition1D a b) (hn : 0 < P.n) : 0 < P.meshSize :=
  (P.stepLen_pos ⟨0, hn⟩).trans_le (P.stepLen_le_meshSize ⟨0, hn⟩)

theorem meshSize_pos {a b : ℝ} (P : Partition1D a b) (hab : a < b) : 0 < P.meshSize :=
  P.meshSize_pos_of_pos_n (P.pos_n_of_lt hab)

theorem exists_stepLen_eq_meshSize {a b : ℝ} (P : Partition1D a b) (hn : 0 < P.n) :
    ∃ i : Fin P.n, P.stepLen i = P.meshSize := by
  simp only [meshSize_def, hn, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ P.stepLen
  exact ⟨i, hi.symm⟩

theorem meshSize_le_iff {a b : ℝ} (P : Partition1D a b) {M : ℝ} (hM : 0 ≤ M) :
    P.meshSize ≤ M ↔ ∀ i : Fin P.n, P.stepLen i ≤ M := by
  refine ⟨fun h i ↦ (P.stepLen_le_meshSize i).trans h, fun h ↦ ?_⟩
  by_cases hn : 0 < P.n
  · simp only [meshSize_def, hn, ↓reduceDIte]; exact Finset.sup'_le _ _ fun i _ ↦ h i
  · simp only [meshSize_def, hn, ↓reduceDIte]; exact hM

theorem meshSize_le_sub {a b : ℝ} (P : Partition1D a b) : P.meshSize ≤ b - a := by
  rw [P.meshSize_le_iff (sub_nonneg.mpr P.le_endpoints)]
  intro i; rw [stepLen_def]; linarith [(P.left_mem_Icc i).1, (P.right_mem_Icc i).2]

/-- The minimum cell width `h_min(P) = min_i (x_{i+1} - x_i)` (equal to `0` if `P.n = 0`). -/
noncomputable def minStepLen {a b : ℝ} (P : Partition1D a b) : ℝ :=
  if h : 0 < P.n then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ P.stepLen else 0

theorem minStepLen_def {a b : ℝ} (P : Partition1D a b) :
    P.minStepLen = if h : 0 < P.n then
      Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ P.stepLen else 0 := rfl

theorem minStepLen_le_stepLen {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    P.minStepLen ≤ P.stepLen i := by
  have hn : 0 < P.n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [minStepLen_def, hn, ↓reduceDIte]; exact Finset.inf'_le P.stepLen (Finset.mem_univ i)

theorem minStepLen_pos_of_pos_n {a b : ℝ} (P : Partition1D a b) (hn : 0 < P.n) :
    0 < P.minStepLen := by
  simp only [minStepLen_def, hn, ↓reduceDIte]
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ P.stepLen_pos i

theorem minStepLen_le_meshSize {a b : ℝ} (P : Partition1D a b) : P.minStepLen ≤ P.meshSize := by
  by_cases hn : 0 < P.n
  · exact (P.minStepLen_le_stepLen ⟨0, hn⟩).trans (P.stepLen_le_meshSize ⟨0, hn⟩)
  · simp [minStepLen_def, meshSize_def, hn]

/-- Quasi-uniformity ratio `h_max(P) / h_min(P)` (meaningful when `0 < P.n`). -/
noncomputable def quasiUniformityRatio {a b : ℝ} (P : Partition1D a b) : ℝ :=
  P.meshSize / P.minStepLen

theorem quasiUniformityRatio_def {a b : ℝ} (P : Partition1D a b) :
    P.quasiUniformityRatio = P.meshSize / P.minStepLen := rfl

theorem one_le_quasiUniformityRatio {a b : ℝ} (P : Partition1D a b) (hn : 0 < P.n) :
    1 ≤ P.quasiUniformityRatio := by
  rw [quasiUniformityRatio_def, one_le_div (P.minStepLen_pos_of_pos_n hn)]
  exact P.minStepLen_le_meshSize

/-- Multiplication-form predicate for `ρ`-quasi-uniformity: `P.meshSize ≤ ρ * P.stepLen i` for
every cell `i`. Avoids division by zero when `P.n = 0`. -/
def IsQuasiUniform {a b : ℝ} (P : Partition1D a b) (ρ : ℝ) : Prop :=
  ∀ i : Fin P.n, P.meshSize ≤ ρ * P.stepLen i

@[simp, grind =]
theorem isQuasiUniform_iff {a b : ℝ} (P : Partition1D a b) (ρ : ℝ) :
    P.IsQuasiUniform ρ ↔ ∀ i : Fin P.n, P.meshSize ≤ ρ * P.stepLen i := Iff.rfl

theorem isQuasiUniform_iff_ratio_le {a b : ℝ} (P : Partition1D a b) (hn : 0 < P.n) (ρ : ℝ) :
    P.IsQuasiUniform ρ ↔ P.quasiUniformityRatio ≤ ρ := by
  have hmin : 0 < P.minStepLen := P.minStepLen_pos_of_pos_n hn
  rw [isQuasiUniform_iff, quasiUniformityRatio_def, div_le_iff₀ hmin]
  refine ⟨fun h ↦ ?_, fun h i ↦
    h.trans (mul_le_mul_of_nonneg_left (P.minStepLen_le_stepLen i)
      (by nlinarith [P.meshSize_pos_of_pos_n hn]))⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ P.stepLen
  have hmin_eq : P.minStepLen = P.stepLen i := by simp only [minStepLen_def, hn, ↓reduceDIte, hi]
  exact hmin_eq ▸ h i

/-! ### Constructors: Single-Cell and Finite-Set Partitions -/

/-- The single-cell partition of `[a, b]` (`a < b`). -/
def single {a b : ℝ} (hab : a < b) : Partition1D a b where
  n := 1
  node i := if i = 0 then a else b
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  node_zero := rfl
  node_last := rfl

@[simp, grind =] theorem single_n {a b : ℝ} (hab : a < b) : (single hab).n = 1 := rfl

@[simp, grind =] theorem single_left {a b : ℝ} (hab : a < b) (i : Fin (single hab).n) :
    (single hab).left i = a := by fin_cases i; rfl

@[simp, grind =] theorem single_right {a b : ℝ} (hab : a < b) (i : Fin (single hab).n) :
    (single hab).right i = b := by fin_cases i; rfl

@[simp, grind =] theorem single_stepLen {a b : ℝ} (hab : a < b) (i : Fin (single hab).n) :
    (single hab).stepLen i = b - a := by simp [stepLen_def]

@[simp, grind =]
theorem single_meshSize {a b : ℝ} (hab : a < b) : (single hab).meshSize = b - a := by
  have h1 : (0 : ℕ) < (single hab).n := Nat.zero_lt_one
  simp only [meshSize_def, h1, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp) ?_
  exact (single_stepLen hab ⟨0, h1⟩) ▸ Finset.le_sup' (single hab).stepLen (Finset.mem_univ ⟨0, h1⟩)

/-- Construct a `Partition1D a b` from any finite set `S ⊆ [a, b]` containing `a` and `b`. -/
noncomputable def ofFinset {a b : ℝ} (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hS : ∀ x ∈ S, x ∈ Set.Icc a b) : Partition1D a b := by
  have hEq : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨a, ha⟩)
  let e : Fin (S.card - 1 + 1) ↪o ℝ := S.orderEmbOfFin hEq.symm
  refine
    { n := S.card - 1
      node := e
      strictMono := e.strictMono
      node_zero := ?_
      node_last := ?_ }
  · obtain ⟨j, hj⟩ : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
    exact le_antisymm (hj ▸ e.monotone (Fin.zero_le j)) (hS _ (S.orderEmbOfFin_mem hEq.symm 0)).1
  · obtain ⟨j, hj⟩ : b ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hb
    exact le_antisymm (hS _ (S.orderEmbOfFin_mem hEq.symm (Fin.last (S.card - 1)))).2
      (hj ▸ e.monotone (Fin.le_last j))

@[simp, grind =]
theorem range_ofFinset {a b : ℝ} (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hS : ∀ x ∈ S, x ∈ Set.Icc a b) :
    Set.range (ofFinset S ha hb hS).node = (S : Set ℝ) :=
  Finset.range_orderEmbOfFin S _

/-! ### Refinement Preorder and Common Refinement -/

/-- `Q.Refines P` holds when every node of `P` is a node of `Q`. -/
def Refines {a b : ℝ} (Q P : Partition1D a b) : Prop :=
  Set.range P.node ⊆ Set.range Q.node

@[simp, grind =]
theorem refines_iff {a b : ℝ} (Q P : Partition1D a b) :
    Q.Refines P ↔ Set.range P.node ⊆ Set.range Q.node := Iff.rfl

theorem refines_refl {a b : ℝ} (P : Partition1D a b) : P.Refines P := Set.Subset.rfl

theorem Refines.trans {a b : ℝ} {R Q P : Partition1D a b}
    (hRQ : R.Refines Q) (hQP : Q.Refines P) : R.Refines P := Set.Subset.trans hQP hRQ

/-- Two strictly increasing partitions with the same node set are equal. -/
theorem eq_of_range_eq {a b : ℝ} {P Q : Partition1D a b}
    (h : Set.range P.node = Set.range Q.node) : P = Q := by
  have hS : Finset.univ.image P.node = Finset.univ.image Q.node := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact Set.ext_iff.mp h x
  have hn : P.n = Q.n := by
    have h1 := Finset.card_image_of_injective (s := Finset.univ) P.strictMono.injective
    have h2 := Finset.card_image_of_injective (s := Finset.univ) Q.strictMono.injective
    rw [hS] at h1; rw [Finset.card_fin] at h1 h2; omega
  refine ext hn fun i ↦ ?_
  let eP : Fin (P.n + 1) ↪o ℝ := OrderEmbedding.ofStrictMono P.node P.strictMono
  let eQ : Fin (P.n + 1) ↪o ℝ :=
    OrderEmbedding.ofStrictMono (fun k ↦ Q.node ⟨k.val, hn ▸ k.isLt⟩)
      (fun j k hjk ↦ Q.strictMono (Fin.mk_lt_mk.mpr hjk))
  have hrange : Set.range eP = Set.range eQ := by
    ext x
    simp only [eP, eQ, OrderEmbedding.coe_ofStrictMono, Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ : x ∈ Set.range Q.node := h ▸ ⟨j, hj⟩
      exact ⟨⟨k.val, hn.symm ▸ k.isLt⟩, hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ : x ∈ Set.range P.node := h.symm ▸ ⟨⟨k.val, hn ▸ k.isLt⟩, hk⟩
      exact ⟨j, hj⟩
  exact congrArg (fun f : Fin (P.n + 1) ↪o ℝ ↦ f i) (OrderEmbedding.eq_of_range_eq hrange)

theorem eq_of_refines_of_refines {a b : ℝ} {P Q : Partition1D a b}
    (hPQ : P.Refines Q) (hQP : Q.Refines P) : P = Q :=
  eq_of_range_eq (Set.Subset.antisymm hQP hPQ)

/-- Refinement does not increase mesh size. -/
theorem meshSize_le_of_refines {a b : ℝ} {Q P : Partition1D a b} (hQP : Q.Refines P) :
    Q.meshSize ≤ P.meshSize := by
  rw [Q.meshSize_le_iff P.meshSize_nonneg]
  intro j
  let s := Finset.univ.filter fun k : Fin (P.n + 1) ↦ P.node k ≤ Q.left j
  have hne : s.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.node_zero.symm ▸ (Q.left_mem_Icc j).1⟩⟩
  let k := s.max' hne
  have hk_le : P.node k ≤ Q.left j := (Finset.mem_filter.mp (Finset.max'_mem s hne)).2
  have hk_lt : k.val < P.n := by
    by_contra h
    have hkeq : k = Fin.last P.n := Fin.ext (by simp; omega)
    rw [hkeq, P.node_last] at hk_le; linarith [Q.left_lt_right j, (Q.right_mem_Icc j).2]
  let idx : Fin P.n := ⟨k.val, hk_lt⟩
  have hnext_gt : Q.left j < P.right idx := by
    by_contra hle; push Not at hle; rw [right_def] at hle
    have hmax := Finset.le_max' s idx.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change k.val + 1 ≤ k.val at hmax; omega
  obtain ⟨m, hm⟩ : ∃ m : Fin (Q.n + 1), Q.node m = P.right idx := hQP ⟨idx.succ, rfl⟩
  have hjm : j.castSucc < m := by
    by_contra hle
    have h1 := Q.strictMono.monotone (not_lt.mp hle)
    rw [hm, ← left_def] at h1; linarith
  have hright_le : Q.right j ≤ P.right idx :=
    hm ▸ Q.strictMono.monotone (show j.succ ≤ m from Nat.succ_le_of_lt hjm)
  have hstep : Q.stepLen j ≤ P.stepLen idx := by
    rw [stepLen_def, stepLen_def]; change Q.right j - Q.left j ≤ P.right idx - P.node k; linarith
  exact hstep.trans (P.stepLen_le_meshSize idx)

/-- Least common refinement of two partitions `P` and `Q` of `[a, b]`, obtained by taking the
sorted union of their node sets. -/
noncomputable def commonRefinement {a b : ℝ} (P Q : Partition1D a b) : Partition1D a b :=
  ofFinset ((Finset.univ.image P.node) ∪ (Finset.univ.image Q.node))
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P.node_zero⟩))
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last P.n, Finset.mem_univ _, P.node_last⟩))
    (fun _ hx ↦ by
      rcases Finset.mem_union.mp hx with hP | hQ
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP; exact P.node_mem_Icc i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ; exact Q.node_mem_Icc j)

@[simp, grind =]
theorem range_commonRefinement {a b : ℝ} (P Q : Partition1D a b) :
    Set.range (P.commonRefinement Q).node = Set.range P.node ∪ Set.range Q.node := by
  rw [commonRefinement, range_ofFinset]; ext x; simp

theorem commonRefinement_refines_left {a b : ℝ} (P Q : Partition1D a b) :
    (P.commonRefinement Q).Refines P := by
  rw [refines_iff, range_commonRefinement]; exact Set.subset_union_left

theorem commonRefinement_refines_right {a b : ℝ} (P Q : Partition1D a b) :
    (P.commonRefinement Q).Refines Q := by
  rw [refines_iff, range_commonRefinement]; exact Set.subset_union_right

theorem refines_commonRefinement_of_refines {a b : ℝ} {P Q R : Partition1D a b}
    (hRP : R.Refines P) (hRQ : R.Refines Q) : R.Refines (P.commonRefinement Q) := by
  rw [refines_iff, range_commonRefinement]; exact Set.union_subset hRP hRQ

theorem commonRefinement_comm {a b : ℝ} (P Q : Partition1D a b) :
    P.commonRefinement Q = Q.commonRefinement P := eq_of_range_eq (by simp [Set.union_comm])

theorem meshSize_commonRefinement_le_left {a b : ℝ} (P Q : Partition1D a b) :
    (P.commonRefinement Q).meshSize ≤ P.meshSize :=
  meshSize_le_of_refines (commonRefinement_refines_left P Q)

theorem meshSize_commonRefinement_le_right {a b : ℝ} (P Q : Partition1D a b) :
    (P.commonRefinement Q).meshSize ≤ Q.meshSize :=
  meshSize_le_of_refines (commonRefinement_refines_right P Q)

/-- Partial order on `Partition1D a b` by refinement: `P ≤ Q` iff `Q` refines `P`. -/
instance instPartialOrder (a b : ℝ) : PartialOrder (Partition1D a b) where
  le P Q := Q.Refines P
  le_refl := refines_refl
  le_trans _ _ _ hPQ hQR := hQR.trans hPQ
  le_antisymm _ _ hPQ hQP := eq_of_refines_of_refines hQP hPQ

@[simp, grind =]
theorem le_iff_refines {a b : ℝ} {P Q : Partition1D a b} : P ≤ Q ↔ Q.Refines P := Iff.rfl

theorem meshSize_antitone {a b : ℝ} : Antitone (Partition1D.meshSize (a := a) (b := b)) :=
  fun _ _ h ↦ meshSize_le_of_refines h

end Partition1D

/-! ### Uniform Partitions -/

/-- The uniform `N`-subinterval partition of `[a, b]` (`a < b`, `0 < N`) with constant step size
`h = (b - a) / N` and nodes `x_i = a + i * (b - a) / N`. -/
noncomputable def uniformPartition1D (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    Partition1D a b where
  n := N
  node i := a + (i.val : ℝ) * ((b - a) / N)
  strictMono := fun _ _ hij ↦ by
    have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
    have hlt : (_ : ℝ) < _ := Nat.cast_lt.mpr hij
    nlinarith
  node_zero := by simp
  node_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Fin.val_last]; field_simp; ring

@[simp, grind =] theorem uniformPartition1D_n (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    (uniformPartition1D a b N hab hN).n = N := rfl

@[simp, grind =] theorem uniformPartition1D_node (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
    (i : Fin ((uniformPartition1D a b N hab hN).n + 1)) :
    (uniformPartition1D a b N hab hN).node i = a + (i.val : ℝ) * ((b - a) / N) := rfl

@[simp, grind =] theorem uniformPartition1D_stepLen (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
    (i : Fin (uniformPartition1D a b N hab hN).n) :
    (uniformPartition1D a b N hab hN).stepLen i = (b - a) / N := by
  simp only [Partition1D.stepLen_def, Partition1D.right_def, Partition1D.left_def,
    uniformPartition1D_node, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

@[simp, grind =] theorem uniformPartition1D_meshSize (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    (uniformPartition1D a b N hab hN).meshSize = (b - a) / N := by
  refine le_antisymm ?_ ?_
  · rw [Partition1D.meshSize_le_iff _ (div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg N))]
    intro i; rw [uniformPartition1D_stepLen]
  · let i0 : Fin (uniformPartition1D a b N hab hN).n := ⟨0, hN⟩
    exact (uniformPartition1D_stepLen a b N hab hN i0) ▸
      (uniformPartition1D a b N hab hN).stepLen_le_meshSize i0

@[simp, grind =] theorem uniformPartition1D_minStepLen (a b : ℝ) (N : ℕ) (hab : a < b)
    (hN : 0 < N) : (uniformPartition1D a b N hab hN).minStepLen = (b - a) / N := by
  refine le_antisymm ?_ ?_
  · let i0 : Fin (uniformPartition1D a b N hab hN).n := ⟨0, hN⟩
    exact (uniformPartition1D_stepLen a b N hab hN i0) ▸
      (uniformPartition1D a b N hab hN).minStepLen_le_stepLen i0
  · have hpos : 0 < (uniformPartition1D a b N hab hN).n := hN
    simp only [Partition1D.minStepLen_def, hpos, ↓reduceDIte]
    exact Finset.le_inf' _ _ fun i _ ↦ by rw [uniformPartition1D_stepLen]

@[simp, grind =] theorem uniformPartition1D_quasiUniformityRatio (a b : ℝ) (N : ℕ) (hab : a < b)
    (hN : 0 < N) : (uniformPartition1D a b N hab hN).quasiUniformityRatio = 1 := by
  rw [Partition1D.quasiUniformityRatio_def, uniformPartition1D_meshSize,
    uniformPartition1D_minStepLen]
  exact div_self (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).ne'

theorem isQuasiUniform_uniformPartition1D (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    (uniformPartition1D a b N hab hN).IsQuasiUniform 1 := by
  rw [Partition1D.isQuasiUniform_iff_ratio_le _ hN, uniformPartition1D_quasiUniformityRatio]

/-! ### Piecewise-Constant Cell Average Projection -/

namespace Partition1D

/-- Average value of `f` on the `i`-th cell `[x_i, x_{i+1}]`. -/
noncomputable def cellMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) (i : Fin P.n) : E :=
  (P.stepLen i)⁻¹ • ∫ x in P.left i..P.right i, f x

theorem cellMean_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) (i : Fin P.n) :
    P.cellMean f i = (P.stepLen i)⁻¹ • ∫ x in P.left i..P.right i, f x := rfl

@[simp] theorem cellMean_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (P : Partition1D a b) (c : E) (i : Fin P.n) :
    P.cellMean (fun _ ↦ c) i = c := by
  rw [cellMean_def, intervalIntegral.integral_const, smul_smul, ← stepLen_def,
    inv_mul_cancel₀ (P.stepLen_pos i).ne', one_smul]

theorem cellMean_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) {f g : ℝ → E} (i : Fin P.n)
    (hf : IntervalIntegrable f volume (P.left i) (P.right i))
    (hg : IntervalIntegrable g volume (P.left i) (P.right i)) :
    P.cellMean (fun x ↦ f x + g x) i = P.cellMean f i + P.cellMean g i := by
  rw [cellMean_def, intervalIntegral.integral_add hf hg, smul_add]; rfl

theorem cellMean_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (c : ℝ) (f : ℝ → E) (i : Fin P.n) :
    P.cellMean (fun x ↦ c • f x) i = c • P.cellMean f i := by
  rw [cellMean_def, intervalIntegral.integral_smul, smul_comm]; rfl

/-- Piecewise-constant cell-average projection on `[a, b)`, equal to `P.cellMean f i` on each
half-open cell `P.cell i = [x_i, x_{i+1})` and `0` outside `[a, b)`. -/
noncomputable def cellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) (x : ℝ) : E :=
  ∑ i : Fin P.n, (P.cell i).indicator (fun _ ↦ P.cellMean f i) x

/-- Unfolding lemma for `Partition1D.cellAverage`. -/
theorem cellAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) (x : ℝ) :
    P.cellAverage f x = ∑ i : Fin P.n, (P.cell i).indicator (fun _ ↦ P.cellMean f i) x := rfl

theorem cellAverage_eq_cellMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) {i : Fin P.n} {x : ℝ} (hx : x ∈ P.cell i) :
    P.cellAverage f x = P.cellMean f i := by
  rw [cellAverage_def, Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    simp [Set.indicator_of_notMem (fun hxj ↦
      Set.disjoint_left.mp (P.pairwiseDisjoint_cell hji) hxj hx)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem cellAverage_eq_zero_of_notMem_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) {x : ℝ} (hx : x ∉ Set.Ico a b) :
    P.cellAverage f x = 0 := by
  rw [cellAverage_def]
  exact Finset.sum_eq_zero fun i _ ↦
    by simp [Set.indicator_of_notMem (fun hxi ↦ hx (P.cell_subset_Ico i hxi))]

theorem stronglyMeasurable_cellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) :
    StronglyMeasurable (P.cellAverage f) := by
  classical
  change StronglyMeasurable (fun x ↦ ∑ i : Fin P.n, (P.cell i).indicator (fun _ ↦ P.cellMean f i) x)
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    stronglyMeasurable_const.indicator (P.measurableSet_cell i)

theorem integral_cellAverage_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) (i : Fin P.n) :
    ∫ x in P.left i..P.right i, P.cellAverage f x = ∫ x in P.left i..P.right i, f x := by
  rw [intervalIntegral.integral_of_le (P.left_le_right i),
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm, ← cell_def]
  have hcongr : ∫ x in P.cell i, P.cellAverage f x = ∫ _ in P.cell i, P.cellMean f i :=
    MeasureTheory.setIntegral_congr_fun (P.measurableSet_cell i)
      fun x hx ↦ P.cellAverage_eq_cellMean f hx
  rw [hcongr, MeasureTheory.setIntegral_const, Measure.real, P.volume_cell i,
    ENNReal.toReal_ofReal (P.stepLen_nonneg i), cellMean_def, smul_smul,
    mul_inv_cancel₀ (P.stepLen_pos i).ne', one_smul]

theorem cellAverage_idempotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (P : Partition1D a b) (f : ℝ → E) :
    P.cellAverage (P.cellAverage f) = P.cellAverage f := by
  funext x
  by_cases hx : x ∈ Set.Ico a b
  · rw [← P.iUnion_cell_eq_Ico, Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    rw [P.cellAverage_eq_cellMean _ hxi, P.cellAverage_eq_cellMean _ hxi,
      cellMean_def, cellMean_def, P.integral_cellAverage_cell]
  · rw [P.cellAverage_eq_zero_of_notMem_Ico _ hx, P.cellAverage_eq_zero_of_notMem_Ico _ hx]

theorem integral_cellAverage_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (P : Partition1D a b) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, P.cellAverage f x = ∫ x in a..b, f x := by
  have hint : IntervalIntegrable (P.cellAverage f) volume a b := by
    refine ⟨?_, by rw [Set.Ioc_eq_empty_of_le P.le_endpoints]; exact integrableOn_empty⟩
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (P.stronglyMeasurable_cellAverage f).aestronglyMeasurable
      (∑ i : Fin P.n, ‖P.cellMean f i‖)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
    rw [cellAverage_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hx : x ∈ P.cell i <;> simp [hx]
  rw [P.integral_eq_sum hint, P.integral_eq_sum hf]
  exact Finset.sum_congr rfl fun i _ ↦ P.integral_cellAverage_cell f i

private theorem lintegral_Icc_eq_sum_cells {a b : ℝ} (P : Partition1D a b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Icc a b, g x = ∑ i : Fin P.n, ∫⁻ x in P.cell i, g x := by
  rw [setLIntegral_congr MeasureTheory.Ico_ae_eq_Icc.symm, ← P.iUnion_cell_eq_Ico,
    lintegral_iUnion P.measurableSet_cell P.pairwiseDisjoint_cell, tsum_fintype]

private theorem isFiniteMeasure_cell {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    IsFiniteMeasure (volume.restrict (P.cell i)) :=
  ⟨by rw [Measure.restrict_apply_univ, P.volume_cell i]; exact ENNReal.ofReal_lt_top⟩

private theorem neZero_cell {a b : ℝ} (P : Partition1D a b) (i : Fin P.n) :
    NeZero (volume.restrict (P.cell i)) :=
  ⟨fun h0 ↦ by
    have hvol : volume (P.cell i) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
    rw [P.volume_cell i, ENNReal.ofReal_eq_zero] at hvol; linarith [P.stepLen_pos i]⟩

/-- Helper: Jensen inequality for `r ↦ r ^ q` (`1 ≤ q`) on a single cell `P.cell i`. -/
private theorem rpow_integral_norm_le_cell {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (P : Partition1D a b) {q : ℝ} (hq : 1 ≤ q) {g : ℝ → E} (i : Fin P.n)
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (P.cell i))) :
    (P.stepLen i)⁻¹ ^ q * (∫ x in P.cell i, ‖g x‖) ^ q ≤
      (P.stepLen i)⁻¹ * ∫ x in P.cell i, ‖g x‖ ^ q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have : IsFiniteMeasure (volume.restrict (P.cell i)) := P.isFiniteMeasure_cell i
  have : NeZero (volume.restrict (P.cell i)) := P.neZero_cell i
  have hgi : IntegrableOn g (P.cell i) volume := hg.integrable hp1
  have hrpow_int : Integrable (fun x ↦ ‖g x‖ ^ q) (volume.restrict (P.cell i)) := by
    simpa [ENNReal.toReal_ofReal hq0.le] using hg.integrable_norm_rpow (by positivity) (by simp)
  have hjensen := ConvexOn.map_average_le (μ := volume.restrict (P.cell i))
    (convexOn_rpow hq) (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
    isClosed_Ici (ae_of_all _ fun x ↦ norm_nonneg (g x)) hgi.norm hrpow_int
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, Measure.real, P.volume_cell i,
    ENNReal.toReal_ofReal (P.stepLen_nonneg i), smul_eq_mul, smul_eq_mul,
    Real.mul_rpow (inv_nonneg.mpr (P.stepLen_nonneg i))
      (MeasureTheory.setIntegral_nonneg (P.measurableSet_cell i) fun x _ ↦ norm_nonneg (g x))]
    at hjensen
  exact hjensen

/-- Helper: assemble cellwise `L^∞` and `L^q` (`1 ≤ q < ∞`) bounds into a global `eLpNorm` bound
on `volume.restrict (Set.Icc a b)` for positive constant `C > 0`. -/
private theorem eLpNorm_le_of_cell_bounds {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {a b C : ℝ} (P : Partition1D a b) (hC : 0 < C) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {g : ℝ → E} {h : ℝ → F}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hh : AEStronglyMeasurable h (volume.restrict (Set.Icc a b)))
    (hinf : ∀ (i : Fin P.n) (B : ℝ), 0 ≤ B →
      (∀ᵐ x ∂volume.restrict (P.cell i), ‖h x‖ ≤ B) →
      ∀ᵐ x ∂volume.restrict (P.cell i), ‖g x‖ ≤ C * B)
    (hfin : ∀ (q : ℝ), 1 ≤ q → ∀ (i : Fin P.n),
      MemLp h (ENNReal.ofReal q) (volume.restrict (P.cell i)) →
      ∫⁻ x in P.cell i, ‖g x‖ₑ ^ q ≤ ENNReal.ofReal (C ^ q) * ∫⁻ x in P.cell i, ‖h x‖ₑ ^ q) :
    eLpNorm g p (volume.restrict (Set.Icc a b)) ≤
      ENNReal.ofReal C * eLpNorm h p (volume.restrict (Set.Icc a b)) := by
  by_cases hn : P.n = 0
  · have hab : a = b := P.eq_of_n_eq_zero hn
    subst hab
    have h0 : volume.restrict (Set.Icc a a) = 0 := by
      rw [Set.Icc_self, Measure.restrict_eq_zero, Real.volume_singleton]
    rw [h0]; simp
  by_cases htop : eLpNorm h p (volume.restrict (Set.Icc a b)) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
  have hmem : MemLp h p (volume.restrict (Set.Icc a b)) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr (lt_top_iff_ne_top.mpr htop)
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top hh]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    set B := (eLpNormEssSup h (volume.restrict (Set.Icc a b))).toReal
    have hB_eq : ENNReal.ofReal B = eLpNormEssSup h (volume.restrict (Set.Icc a b)) :=
      ENNReal.ofReal_toReal (by rwa [← eLpNorm_exponent_top hh])
    have hae : ∀ᵐ x ∂volume.restrict (Set.Icc a b), ‖h x‖ ≤ B := by
      filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume.restrict (Set.Icc a b))] with x hx
      rw [← hB_eq, ← ofReal_norm] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
    have hmeas_eq : volume.restrict (Set.Icc a b) = volume.restrict (⋃ i : Fin P.n, P.cell i) := by
      rw [P.iUnion_cell_eq_Ico, Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc.symm]
    rw [hmeas_eq, ae_restrict_iUnion_iff]
    intro i
    have hae_i : ∀ᵐ x ∂volume.restrict (P.cell i), ‖h x‖ ≤ B :=
      ae_mono (Measure.restrict_mono (P.cell_subset_Icc i) le_rfl) hae
    filter_upwards [hinf i B ENNReal.toReal_nonneg hae_i] with x hx
    rw [← hmeas_eq, ← hB_eq, ← ENNReal.ofReal_mul hC.le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    set q := p.toReal
    have hq : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hp_eq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh]
    have hfac : ENNReal.ofReal C = (ENNReal.ofReal (C ^ q)) ^ (1 / q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hC.le hq0.le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    rw [hfac, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le)]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hq0.le)
    rw [P.lintegral_Icc_eq_sum_cells, P.lintegral_Icc_eq_sum_cells, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      hfin q hq i ((hp_eq.symm ▸ hmem).mono_measure
        (Measure.restrict_mono (P.cell_subset_Icc i) le_rfl))

/-- **`L^p` contractivity of the piecewise-constant cell-average projection** (`1 ≤ p ≤ ∞`):
`‖P.cellAverage f‖_{L^p([a, b])} ≤ ‖f‖_{L^p([a, b])}` for every normed-space-valued function `f`. -/
theorem eLpNorm_cellAverage_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (P : Partition1D a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc a b))) :
    eLpNorm (P.cellAverage f) p (volume.restrict (Set.Icc a b)) ≤
      eLpNorm f p (volume.restrict (Set.Icc a b)) := by
  have h := P.eLpNorm_le_of_cell_bounds zero_lt_one hp
    (P.stronglyMeasurable_cellAverage f).aestronglyMeasurable hf ?_ ?_
  · simpa using h
  · intro i B hB hae_i
    filter_upwards [ae_restrict_mem (P.measurableSet_cell i)] with x hx
    rw [P.cellAverage_eq_cellMean f hx, one_mul, cellMean_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (P.stepLen_nonneg i)),
      intervalIntegral.integral_of_le (P.left_le_right i),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm, ← cell_def]
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae
      (by rw [P.volume_cell i]; exact ENNReal.ofReal_lt_top) hae_i
    rw [Measure.real, P.volume_cell i, ENNReal.toReal_ofReal (P.stepLen_nonneg i)] at hle
    have hpos : 0 < P.stepLen i := P.stepLen_pos i
    calc (P.stepLen i)⁻¹ * ‖∫ y in P.cell i, f y‖
        ≤ (P.stepLen i)⁻¹ * (B * P.stepLen i) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = B := by field_simp [hpos.ne']
  · intro q hq i hcell_mem
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hpos : 0 < P.stepLen i := P.stepLen_pos i
    have hnorm_le : ‖P.cellMean f i‖ ≤ (P.stepLen i)⁻¹ * ∫ x in P.cell i, ‖f x‖ := by
      rw [cellMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        intervalIntegral.integral_of_le (P.left_le_right i),
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc.symm, ← cell_def]
      exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _)
        (inv_nonneg.mpr hpos.le)
    have hrpow_le : ‖P.cellMean f i‖ ^ q ≤ (P.stepLen i)⁻¹ * ∫ x in P.cell i, ‖f x‖ ^ q := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hq0.le
      rw [Real.mul_rpow (inv_nonneg.mpr hpos.le)
        (MeasureTheory.setIntegral_nonneg (P.measurableSet_cell i) fun x _ ↦ norm_nonneg _)] at h1
      exact h1.trans (P.rpow_integral_norm_le_cell hq i hcell_mem)
    have hreal_le : P.stepLen i * ‖P.cellMean f i‖ ^ q ≤ ∫ x in P.cell i, ‖f x‖ ^ q := by
      have hmul := mul_le_mul_of_nonneg_left hrpow_le hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hrpow_int : Integrable (fun x ↦ ‖f x‖ ^ q) (volume.restrict (P.cell i)) := by
      simpa [ENNReal.toReal_ofReal hq0.le] using
        hcell_mem.integrable_norm_rpow (by positivity) (by simp)
    have hlhs : ∫⁻ x in P.cell i, ‖P.cellAverage f x‖ₑ ^ q =
        ENNReal.ofReal (P.stepLen i * ‖P.cellMean f i‖ ^ q) := by
      rw [setLIntegral_congr_fun (P.measurableSet_cell i)
          (fun x hx ↦ by rw [P.cellAverage_eq_cellMean f hx]),
        setLIntegral_const, P.volume_cell i, ENNReal.ofReal_mul hpos.le, mul_comm,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
    have hrhs : ∫⁻ x in P.cell i, ‖f x‖ₑ ^ q = ENNReal.ofReal (∫ x in P.cell i, ‖f x‖ ^ q) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrpow_int
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Pointwise `O(h)` error bound for `cellAverage` on Lipschitz functions**. -/
theorem norm_sub_cellAverage_le_of_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b L : ℝ} (P : Partition1D a b) {f : ℝ → E}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖f x - f y‖ ≤ L * |x - y|)
    {x : ℝ} (hx : x ∈ Set.Ico a b) :
    ‖f x - P.cellAverage f x‖ ≤ L * P.meshSize := by
  have hL : 0 ≤ L := by
    have h0 : 0 < P.n := P.pos_n_of_lt (lt_of_le_of_lt hx.1 hx.2)
    have h := hlip (P.right ⟨0, h0⟩) (P.right_mem_Icc _) (P.left ⟨0, h0⟩) (P.left_mem_Icc _)
    have hpos : 0 < |P.right ⟨0, h0⟩ - P.left ⟨0, h0⟩| :=
      abs_pos.mpr (sub_pos.mpr (P.left_lt_right ⟨0, h0⟩)).ne'
    nlinarith [norm_nonneg (f (P.right ⟨0, h0⟩) - f (P.left ⟨0, h0⟩))]
  rw [← P.iUnion_cell_eq_Ico, Set.mem_iUnion] at hx
  obtain ⟨i, hxi⟩ := hx
  rw [P.cellAverage_eq_cellMean f hxi, cellMean_def]
  have hpos : 0 < P.stepLen i := P.stepLen_pos i
  have hsub_eq : f x - (P.stepLen i)⁻¹ • ∫ t in P.left i..P.right i, f t =
      (P.stepLen i)⁻¹ • ∫ t in P.left i..P.right i, (f x - f t) := by
    have hint : IntervalIntegrable f volume (P.left i) (P.right i) :=
      (hcont.mono (P.Icc_cell_subset_Icc i)).intervalIntegrable_of_Icc (P.left_le_right i)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_sub, smul_smul, ← stepLen_def,
      inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hbound : ∀ t ∈ Set.uIoc (P.left i) (P.right i), ‖f x - f t‖ ≤ L * P.stepLen i := by
    rw [Set.uIoc_of_le (P.left_le_right i)]
    intro t ht
    have h1 := hlip x (P.cell_subset_Icc i hxi) t (P.Icc_cell_subset_Icc i ⟨ht.1.le, ht.2⟩)
    have habs : |x - t| ≤ P.stepLen i := by
      rw [abs_le, stepLen_def]; constructor <;> linarith [hxi.1, hxi.2, ht.1, ht.2]
    exact h1.trans (mul_le_mul_of_nonneg_left habs hL)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc (P.stepLen i)⁻¹ * ‖∫ t in P.left i..P.right i, (f x - f t)‖
      ≤ (P.stepLen i)⁻¹ * (L * P.stepLen i * |P.right i - P.left i|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
    _ = L * P.stepLen i := by rw [← stepLen_def, abs_of_pos hpos]; field_simp [hpos.ne']
    _ ≤ L * P.meshSize := mul_le_mul_of_nonneg_left (P.stepLen_le_meshSize i) hL

/-- **`L^p` `O(h)` error bound for `cellAverage` on Lipschitz functions** (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_sub_cellAverage_le_of_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b L : ℝ} (P : Partition1D a b) {p : ℝ≥0∞} {f : ℝ → E}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖f x - f y‖ ≤ L * |x - y|) :
    eLpNorm (fun x ↦ f x - P.cellAverage f x) p (volume.restrict (Set.Icc a b)) ≤
      (volume (Set.Icc a b)) ^ p.toReal⁻¹ * ENNReal.ofReal (L * P.meshSize) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - P.cellAverage f x)
      (volume.restrict (Set.Icc a b)) :=
    (hcont.aestronglyMeasurable measurableSet_Icc).sub
      (P.stronglyMeasurable_cellAverage f).aestronglyMeasurable
  have hae : ∀ᵐ x ∂volume.restrict (Set.Icc a b), ‖f x - P.cellAverage f x‖ ≤ L * P.meshSize := by
    rw [Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact P.norm_sub_cellAverage_le_of_lip hcont hlip hx
  simpa [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound hmeas hae

/-- **`W^{1,p}` `O(h)` error bound for `cellAverage`** (`1 ≤ p ≤ ∞`): if `f` satisfies
`f y - f x = ∫ t in x..y, f' t` on `[a, b]`, then
`‖f - P.cellAverage f‖_{L^p([a, b])} ≤ h(P) · ‖f'‖_{L^p([a, b])}`. -/
theorem eLpNorm_sub_cellAverage_le_of_integral_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (P : Partition1D a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f f' : ℝ → E} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Set.Icc a b)))
    (hftc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f y - f x = ∫ t in x..y, f' t) :
    eLpNorm (fun x ↦ f x - P.cellAverage f x) p (volume.restrict (Set.Icc a b)) ≤
      ENNReal.ofReal P.meshSize * eLpNorm f' p (volume.restrict (Set.Icc a b)) := by
  by_cases hn : P.n = 0
  · have hab : a = b := P.eq_of_n_eq_zero hn
    subst hab
    have h0 : volume.restrict (Set.Icc a a) = 0 := by
      rw [Set.Icc_self, Measure.restrict_eq_zero, Real.volume_singleton]
    rw [h0]; simp
  have hpos_n : 0 < P.n := Nat.pos_of_ne_zero hn
  by_cases htop : eLpNorm f' p (volume.restrict (Set.Icc a b)) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (P.meshSize_pos_of_pos_n hpos_n)).ne']
    exact le_top
  have hmem' : MemLp f' p (volume.restrict (Set.Icc a b)) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr (lt_top_iff_ne_top.mpr htop)
  have hfi'_all : IntegrableOn f' (Set.Icc a b) volume := hmem'.integrable hp
  have hf_int_cell : ∀ i : Fin P.n, IntervalIntegrable f volume (P.left i) (P.right i) := by
    intro i
    have hint_Icc : IntervalIntegrable f' volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le P.le_endpoints).mpr hfi'_all
    have hcont : ContinuousOn f (Set.Icc a b) := by
      refine ((continuousOn_const (c := f a)).add
        ((intervalIntegral.continuousOn_primitive_interval' hint_Icc Set.left_mem_uIcc).mono
          (by rw [Set.uIcc_of_le P.le_endpoints]))).congr fun y hy ↦ ?_
      have h := hftc a (Set.left_mem_Icc.mpr P.le_endpoints) y hy
      simp only [Pi.add_apply]; rw [← h]; abel
    exact (hcont.mono (P.Icc_cell_subset_Icc i)).intervalIntegrable_of_Icc (P.left_le_right i)
  have hcell_pt : ∀ (i : Fin P.n) {x : ℝ}, x ∈ P.cell i →
      ‖f x - P.cellAverage f x‖ ≤ ∫ t in P.cell i, ‖f' t‖ := by
    intro i x hxi
    rw [P.cellAverage_eq_cellMean f hxi, cellMean_def]
    have hpos : 0 < P.stepLen i := P.stepLen_pos i
    have hsub_eq : f x - (P.stepLen i)⁻¹ • ∫ y in P.left i..P.right i, f y =
        (P.stepLen i)⁻¹ • ∫ y in P.left i..P.right i, (f x - f y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf_int_cell i),
        intervalIntegral.integral_const, smul_sub, smul_smul, ← stepLen_def,
        inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hbound : ∀ y ∈ Set.uIoc (P.left i) (P.right i),
        ‖f x - f y‖ ≤ ∫ t in P.cell i, ‖f' t‖ := by
      rw [Set.uIoc_of_le (P.left_le_right i)]
      intro y hy
      rw [hftc y (P.Icc_cell_subset_Icc i ⟨hy.1.le, hy.2⟩) x (P.cell_subset_Icc i hxi)]
      have hnorm_int : ‖∫ t in y..x, f' t‖ ≤ ∫ t in Set.uIoc y x, ‖f' t‖ := by
        rcases le_total y x with hyx | hxy
        · rw [intervalIntegral.integral_of_le hyx, Set.uIoc_of_le hyx]
          exact MeasureTheory.norm_integral_le_integral_norm _
        · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hxy,
            Set.uIoc_of_ge hxy]
          exact MeasureTheory.norm_integral_le_integral_norm _
      refine hnorm_int.trans ?_
      have hsub : Set.uIoc y x ⊆ Set.Icc (P.left i) (P.right i) := fun t ht ↦ by
        rcases le_total y x with hyx | hxy
        · rw [Set.uIoc_of_le hyx] at ht; exact ⟨hy.1.le.trans ht.1.le, ht.2.trans hxi.2.le⟩
        · rw [Set.uIoc_of_ge hxy] at ht; exact ⟨hxi.1.trans ht.1.le, ht.2.trans hy.2⟩
      calc ∫ t in Set.uIoc y x, ‖f' t‖
          ≤ ∫ t in Set.Icc (P.left i) (P.right i), ‖f' t‖ :=
            MeasureTheory.setIntegral_mono_set
              ((hfi'_all.mono_set (P.Icc_cell_subset_Icc i)).norm)
              (ae_of_all _ fun t ↦ norm_nonneg (f' t)) hsub.eventuallySubset
        _ = ∫ t in P.cell i, ‖f' t‖ :=
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Icc.symm
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    calc (P.stepLen i)⁻¹ * ‖∫ y in P.left i..P.right i, (f x - f y)‖
        ≤ (P.stepLen i)⁻¹ * ((∫ t in P.cell i, ‖f' t‖) * |P.right i - P.left i|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
      _ = ∫ t in P.cell i, ‖f' t‖ := by rw [← stepLen_def, abs_of_pos hpos]; field_simp [hpos.ne']
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ f x - P.cellAverage f x)
      (volume.restrict (Set.Icc a b)) :=
    hf_meas.sub (P.stronglyMeasurable_cellAverage f).aestronglyMeasurable
  refine P.eLpNorm_le_of_cell_bounds (P.meshSize_pos_of_pos_n hpos_n) hp hdiff_meas hf'_meas ?_ ?_
  · intro i B hB hae_i
    have hint_le : ∫ t in P.cell i, ‖f' t‖ ≤ P.meshSize * B := by
      have h1 : ∫ t in P.cell i, ‖f' t‖ ≤ ∫ _ in P.cell i, B :=
        MeasureTheory.setIntegral_mono_ae_restrict ((hfi'_all.mono_set (P.cell_subset_Icc i)).norm)
          (integrableOn_const (by rw [P.volume_cell i]; exact ENNReal.ofReal_ne_top)) hae_i
      rw [MeasureTheory.setIntegral_const, Measure.real, P.volume_cell i,
        ENNReal.toReal_ofReal (P.stepLen_nonneg i), smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (P.stepLen_le_meshSize i) hB)
    filter_upwards [ae_restrict_mem (P.measurableSet_cell i)] with x hxi
    exact (hcell_pt i hxi).trans hint_le
  · intro q hq i hcell_mem
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hpos : 0 < P.stepLen i := P.stepLen_pos i
    have hpow_le : P.stepLen i * (∫ t in P.cell i, ‖f' t‖) ^ q ≤
        P.meshSize ^ q * ∫ t in P.cell i, ‖f' t‖ ^ q := by
      have hmul := mul_le_mul_of_nonneg_left (P.rpow_integral_norm_le_cell hq i hcell_mem)
        (Real.rpow_nonneg hpos.le q)
      have hcancel : P.stepLen i ^ q * (P.stepLen i)⁻¹ ^ q = 1 := by
        rw [← Real.mul_rpow hpos.le (inv_nonneg.mpr hpos.le), mul_inv_cancel₀ hpos.ne',
          Real.one_rpow]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      calc P.stepLen i * (∫ t in P.cell i, ‖f' t‖) ^ q
          ≤ P.stepLen i * (P.stepLen i ^ q * ((P.stepLen i)⁻¹ *
              ∫ t in P.cell i, ‖f' t‖ ^ q)) := mul_le_mul_of_nonneg_left hmul hpos.le
        _ = P.stepLen i ^ q * ∫ t in P.cell i, ‖f' t‖ ^ q := by field_simp [hpos.ne']
        _ ≤ P.meshSize ^ q * ∫ t in P.cell i, ‖f' t‖ ^ q :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hpos.le (P.stepLen_le_meshSize i) hq0.le)
              (MeasureTheory.setIntegral_nonneg (P.measurableSet_cell i)
                fun t _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hlhs : ∫⁻ x in P.cell i, ‖f x - P.cellAverage f x‖ₑ ^ q ≤
        ENNReal.ofReal (P.stepLen i * (∫ t in P.cell i, ‖f' t‖) ^ q) := by
      have hconst : ∫⁻ _ in P.cell i, ENNReal.ofReal ((∫ t in P.cell i, ‖f' t‖) ^ q) =
          ENNReal.ofReal (P.stepLen i * (∫ t in P.cell i, ‖f' t‖) ^ q) := by
        rw [setLIntegral_const, P.volume_cell i, ENNReal.ofReal_mul hpos.le, mul_comm]
      rw [← hconst]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hxi ↦ ?_)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hcell_pt i hxi) hq0.le)
    have hrpow_int : Integrable (fun t ↦ ‖f' t‖ ^ q) (volume.restrict (P.cell i)) := by
      simpa [ENNReal.toReal_ofReal hq0.le] using
        hcell_mem.integrable_norm_rpow (by positivity) (by simp)
    have hrhs : ENNReal.ofReal (P.meshSize ^ q) * ∫⁻ x in P.cell i, ‖f' x‖ₑ ^ q =
        ENNReal.ofReal (P.meshSize ^ q * ∫ t in P.cell i, ‖f' t‖ ^ q) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg P.meshSize_nonneg _),
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrpow_int
          (ae_of_all _ fun t ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1; refine lintegral_congr fun t ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hrhs]; exact hlhs.trans (ENNReal.ofReal_le_ofReal hpow_le)

/-- `O(h)` error bound for `cellAverage` in `L^p([a, b])` (`1 ≤ p ≤ ∞`) for differentiable
functions with `HasDerivAt f (f' x) x` on `[a, b]` and integrable `f'`. -/
theorem eLpNorm_sub_cellAverage_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (P : Partition1D a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f f' : ℝ → E} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    eLpNorm (fun x ↦ f x - P.cellAverage f x) p (volume.restrict (Set.Icc a b)) ≤
      ENNReal.ofReal P.meshSize * eLpNorm f' p (volume.restrict (Set.Icc a b)) := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  have hmeas' : AEStronglyMeasurable f' (volume.restrict (Set.Icc a b)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le P.le_endpoints).mp hf').aestronglyMeasurable
  refine P.eLpNorm_sub_cellAverage_le_of_integral_deriv hp hmeas hmeas' fun x hx y hy ↦ ?_
  have hsub : Set.uIcc x y ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx hy
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hf t (hsub ht))
    (hf'.mono_set (by rwa [Set.uIcc_of_le P.le_endpoints]))).symm

/-- `O(h)` error bound for `cellAverage` in `L^p([a, b])` (`1 ≤ p ≤ ∞`) for absolutely
continuous (`W^{1,p}`) functions on `[a, b]`. -/
theorem eLpNorm_sub_cellAverage_le_of_ac {a b : ℝ} (P : Partition1D a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    eLpNorm (fun x ↦ f x - P.cellAverage f x) p (volume.restrict (Set.Icc a b)) ≤
      ENNReal.ofReal P.meshSize * eLpNorm (deriv f) p (volume.restrict (Set.Icc a b)) := by
  have hcont : ContinuousOn f (Set.Icc a b) := by
    simpa [Set.uIcc_of_le P.le_endpoints] using hf.continuousOn
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  have hmeas' : AEStronglyMeasurable (deriv f) (volume.restrict (Set.Icc a b)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le P.le_endpoints).mp
      hf.intervalIntegrable_deriv).aestronglyMeasurable
  refine P.eLpNorm_sub_cellAverage_le_of_integral_deriv hp hmeas hmeas' fun x hx y hy ↦ ?_
  have hsub : AbsolutelyContinuousOnInterval f x y :=
    hf.mono (by rw [Set.uIcc_of_le P.le_endpoints]; exact Set.uIcc_subset_Icc hx hy)
  exact hsub.integral_deriv_eq_sub.symm

end Partition1D

/-! ### Tagged Partitions and Riemann Sums -/

/-- A tagged partition of `[a, b]`: a `Partition1D a b` equipped with a sample point
`tag i ∈ [P.left i, P.right i]` in each subinterval. -/
structure TaggedPartition1D (a b : ℝ) extends Partition1D a b where
  /-- Sample tag in each subinterval `[node i, node (i + 1)]`. -/
  tag : Fin n → ℝ
  /-- Each tag lies in its closed subinterval. -/
  tag_mem : ∀ i : Fin n, tag i ∈ Set.Icc (node i.castSucc) (node i.succ)

namespace TaggedPartition1D

/-- The Riemann sum `∑ i, stepLen i • f (tag i)` of `f` on a tagged partition `T`. -/
def riemannSum {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (T : TaggedPartition1D a b) (f : ℝ → E) : E :=
  ∑ i : Fin T.n, T.toPartition1D.stepLen i • f (T.tag i)

/-- Unfolding lemma for `TaggedPartition1D.riemannSum`. -/
theorem riemannSum_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (T : TaggedPartition1D a b) (f : ℝ → E) :
    T.riemannSum f = ∑ i : Fin T.n, T.toPartition1D.stepLen i • f (T.tag i) := rfl

theorem tag_mem_Icc {a b : ℝ} (T : TaggedPartition1D a b) (i : Fin T.n) :
    T.tag i ∈ Set.Icc a b := T.toPartition1D.Icc_cell_subset_Icc i (T.tag_mem i)

@[simp]
theorem riemannSum_const {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : ℝ}
    (T : TaggedPartition1D a b) (c : E) :
    T.riemannSum (fun _ ↦ c) = (b - a) • c := by
  rw [riemannSum_def, ← Finset.sum_smul, T.toPartition1D.sum_stepLen]

theorem riemannSum_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (T : TaggedPartition1D a b) (f g : ℝ → E) :
    T.riemannSum (fun x ↦ f x + g x) = T.riemannSum f + T.riemannSum g := by
  simp [riemannSum_def, smul_add, Finset.sum_add_distrib]

theorem riemannSum_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (T : TaggedPartition1D a b) (c : ℝ) (f : ℝ → E) :
    T.riemannSum (fun x ↦ c • f x) = c • T.riemannSum f := by
  rw [riemannSum_def, riemannSum_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- **Lipschitz Riemann-sum error bound**:
`‖∫ x in a..b, f x - T.riemannSum f‖ ≤ L * (b - a) * T.meshSize`. -/
theorem norm_integral_sub_riemannSum_le_of_lip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b L : ℝ} (T : TaggedPartition1D a b) {f : ℝ → E}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖f x - f y‖ ≤ L * |x - y|) :
    ‖(∫ x in a..b, f x) - T.riemannSum f‖ ≤ L * (b - a) * T.toPartition1D.meshSize := by
  let P := T.toPartition1D
  have hint : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc P.le_endpoints
  rw [P.integral_eq_sum hint, riemannSum_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcell : ∀ i : Fin P.n,
      ‖(∫ x in P.left i..P.right i, f x) - P.stepLen i • f (T.tag i)‖ ≤
        L * P.meshSize * P.stepLen i := by
    intro i
    have hL : 0 ≤ L := by
      have hpos : 0 < |P.right i - P.left i| := abs_pos.mpr (P.stepLen_pos i).ne'
      have h := hlip (P.right i) (P.right_mem_Icc i) (P.left i) (P.left_mem_Icc i)
      nlinarith [norm_nonneg (f (P.right i) - f (P.left i))]
    have hsub : (∫ x in P.left i..P.right i, f x) - P.stepLen i • f (T.tag i) =
        ∫ x in P.left i..P.right i, (f x - f (T.tag i)) := by
      have hi : IntervalIntegrable f volume (P.left i) (P.right i) :=
        (hcont.mono (P.Icc_cell_subset_Icc i)).intervalIntegrable_of_Icc (P.left_le_right i)
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, Partition1D.stepLen_def]
    rw [hsub]
    have hbd : ∀ x ∈ Set.uIoc (P.left i) (P.right i), ‖f x - f (T.tag i)‖ ≤ L * P.meshSize := by
      rw [Set.uIoc_of_le (P.left_le_right i)]
      intro x hx
      have h1 := hlip x (P.Icc_cell_subset_Icc i ⟨hx.1.le, hx.2⟩) (T.tag i) (T.tag_mem_Icc i)
      have htag : T.tag i ∈ Set.Icc (P.left i) (P.right i) := T.tag_mem i
      have habs : |x - T.tag i| ≤ P.stepLen i := by
        rw [abs_le, Partition1D.stepLen_def]; constructor <;> linarith [hx.1, hx.2, htag.1, htag.2]
      exact h1.trans (mul_le_mul_of_nonneg_left (habs.trans (P.stepLen_le_meshSize i)) hL)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [← Partition1D.stepLen_def, abs_of_pos (P.stepLen_pos i)] at hle
  calc ∑ i : Fin P.n, ‖(∫ x in P.left i..P.right i, f x) - P.stepLen i • f (T.tag i)‖
      ≤ ∑ i : Fin P.n, L * P.meshSize * P.stepLen i := Finset.sum_le_sum fun i _ ↦ hcell i
    _ = L * P.meshSize * ∑ i : Fin P.n, P.stepLen i := by rw [← Finset.mul_sum]
    _ = L * (b - a) * P.meshSize := by rw [P.sum_stepLen]; ring

/-- Mean-value Lipschitz bound from a bounded derivative on `(a, b)`. -/
private theorem lip_of_hasDerivAt_Ioo {a b M₁ : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₁) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ M₁ * |x - y| := by
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Ioo hx.1 hy.2 ht))
    have hdiff : f y - f x = f' c * (y - x) := by
      rw [hce, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
    rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hbound c (Set.Ioo_subset_Ioo hx.1 hy.2 hc)) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hyx
      (hcont.mono (Set.Icc_subset_Icc hy.1 hx.2))
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Ioo hy.1 hx.2 ht))
    have hdiff : f x - f y = f' c * (x - y) := by
      rw [hce, div_mul_cancel₀ _ (sub_pos.mpr hyx).ne']
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c (Set.Ioo_subset_Ioo hy.1 hx.2 hc)) (abs_nonneg _)

/-- **`C^1` Riemann-sum error bound**:
`|(∫ x in a..b, f x) - T.riemannSum f| ≤ (b - a) * h * M₁`. -/
theorem abs_integral_sub_riemannSum_le_of_hasDerivAt {a b M₁ : ℝ} (T : TaggedPartition1D a b)
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₁) :
    |(∫ x in a..b, f x) - T.riemannSum f| ≤ (b - a) * T.toPartition1D.meshSize * M₁ := by
  have h := T.norm_integral_sub_riemannSum_le_of_lip hcont (fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using lip_of_hasDerivAt_Ioo hcont hderiv hbound x hx y hy)
  rw [Real.norm_eq_abs] at h; linarith

/-- **Bounded-variation Riemann-sum error bound (in `ℝ≥0∞`)**:
`ENNReal.ofReal |(∫ x in a..b, f x) - T.riemannSum f| ≤ ENNReal.ofReal T.meshSize * V_a^b(f)`. -/
theorem enorm_integral_sub_riemannSum_le_eVariationOn {a b : ℝ} (T : TaggedPartition1D a b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    ENNReal.ofReal |(∫ x in a..b, f x) - T.riemannSum f| ≤
      ENNReal.ofReal T.toPartition1D.meshSize * eVariationOn f (Set.Icc a b) := by
  let P := T.toPartition1D
  by_cases htop : eVariationOn f (Set.Icc a b) = ⊤
  · by_cases hn : P.n = 0
    · have hab : a = b := P.eq_of_n_eq_zero hn; subst hab; simp [riemannSum_def, P, hn]
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (P.meshSize_pos_of_pos_n
        (Nat.pos_of_ne_zero hn))).ne']; exact le_top
  rw [P.integral_eq_sum hf, riemannSum_def, ← Finset.sum_sub_distrib, ← P.sum_eVariationOn_Icc f,
    Finset.mul_sum]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcell_ne_top : eVariationOn f (Set.Icc (P.left i) (P.right i)) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (eVariationOn.mono _ (P.Icc_cell_subset_Icc i))
  set V := (eVariationOn f (Set.Icc (P.left i) (P.right i))).toReal
  have hV_eq : ENNReal.ofReal V = eVariationOn f (Set.Icc (P.left i) (P.right i)) :=
    ENNReal.ofReal_toReal hcell_ne_top
  rw [← hV_eq, ← ENNReal.ofReal_mul P.meshSize_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : (∫ x in P.left i..P.right i, f x) - P.stepLen i • f (T.tag i) =
      ∫ x in P.left i..P.right i, (f x - f (T.tag i)) := by
    have hi : IntervalIntegrable f volume (P.left i) (P.right i) :=
      hf.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc (P.left_mem_Icc i))
        (Set.Icc_subset_uIcc (P.right_mem_Icc i)))
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, Partition1D.stepLen_def]
  rw [hsub]
  have hbd : ∀ x ∈ Set.uIoc (P.left i) (P.right i), ‖f x - f (T.tag i)‖ ≤ V := by
    rw [Set.uIoc_of_le (P.left_le_right i)]
    intro x hx
    have hed : edist (f x) (f (T.tag i)) ≤ eVariationOn f (Set.Icc (P.left i) (P.right i)) :=
      eVariationOn.edist_le f ⟨hx.1.le, hx.2⟩ (T.tag_mem i)
    rw [edist_dist, Real.dist_eq, ← hV_eq] at hed
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hed
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, ← Partition1D.stepLen_def, abs_of_pos (P.stepLen_pos i)] at hle
  refine hle.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (P.stepLen_le_meshSize i) ENNReal.toReal_nonneg

/-- **Real bounded-variation Riemann-sum error bound**:
`|(∫ x in a..b, f x) - T.riemannSum f| ≤ h * (eVariationOn f [a, b]).toReal`. -/
theorem abs_integral_sub_riemannSum_le_eVariationOn {a b : ℝ} (T : TaggedPartition1D a b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hbv : eVariationOn f (Set.Icc a b) ≠ ⊤) :
    |(∫ x in a..b, f x) - T.riemannSum f| ≤
      T.toPartition1D.meshSize * (eVariationOn f (Set.Icc a b)).toReal := by
  have h := T.enorm_integral_sub_riemannSum_le_eVariationOn hf
  rw [← ENNReal.ofReal_toReal hbv, ← ENNReal.ofReal_mul T.toPartition1D.meshSize_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg T.toPartition1D.meshSize_nonneg ENNReal.toReal_nonneg)).mp h

end TaggedPartition1D

namespace Partition1D

/-- Left-endpoint tagging of `P`. -/
def leftTagged {a b : ℝ} (P : Partition1D a b) : TaggedPartition1D a b :=
  ⟨P, P.left, fun i ↦ ⟨le_rfl, P.left_le_right i⟩⟩

/-- Right-endpoint tagging of `P`. -/
def rightTagged {a b : ℝ} (P : Partition1D a b) : TaggedPartition1D a b :=
  ⟨P, P.right, fun i ↦ ⟨P.left_le_right i, le_rfl⟩⟩

/-- Midpoint tagging of `P`. -/
noncomputable def midpointTagged {a b : ℝ} (P : Partition1D a b) : TaggedPartition1D a b :=
  ⟨P, P.midpoint, fun i ↦ ⟨(P.midpoint_mem_Ioo i).1.le, (P.midpoint_mem_Ioo i).2.le⟩⟩

/-- Left Riemann sum `∑ i, stepLen i • f (P.left i)`. -/
def leftRiemannSum {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (P : Partition1D a b) (f : ℝ → E) : E := P.leftTagged.riemannSum f

theorem leftRiemannSum_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (P : Partition1D a b) (f : ℝ → E) :
    P.leftRiemannSum f = ∑ i : Fin P.n, P.stepLen i • f (P.left i) := rfl

/-- Right Riemann sum `∑ i, stepLen i • f (P.right i)`. -/
def rightRiemannSum {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (P : Partition1D a b) (f : ℝ → E) : E := P.rightTagged.riemannSum f

theorem rightRiemannSum_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b : ℝ}
    (P : Partition1D a b) (f : ℝ → E) :
    P.rightRiemannSum f = ∑ i : Fin P.n, P.stepLen i • f (P.right i) := rfl

/-- Helper: sharp `((b - a) / 2) * h * M₁` error bound for endpoint Riemann sums. -/
private theorem abs_integral_sub_endpoint_sum_le_half {a b M₁ : ℝ} (P : Partition1D a b)
    (endpt : Fin P.n → ℝ) (hendpt : ∀ i, endpt i = P.left i ∨ endpt i = P.right i)
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₁) :
    |(∫ x in a..b, f x) - ∑ i : Fin P.n, P.stepLen i • f (endpt i)| ≤
      ((b - a) / 2) * P.meshSize * M₁ := by
  have hint : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc P.le_endpoints
  have hlip_all := TaggedPartition1D.lip_of_hasDerivAt_Ioo hcont hderiv hbound
  rw [P.integral_eq_sum hint, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell : ∀ i : Fin P.n,
      |(∫ x in P.left i..P.right i, f x) - P.stepLen i * f (endpt i)| ≤
        (M₁ / 2) * P.meshSize * P.stepLen i := by
    intro i
    have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbound (P.midpoint i)
      ⟨(P.left_mem_Icc i).1.trans_lt (P.midpoint_mem_Ioo i).1,
        (P.midpoint_mem_Ioo i).2.trans_le (P.right_mem_Icc i).2⟩)
    have huv : P.left i ≤ P.right i := P.left_le_right i
    have hi : IntervalIntegrable f volume (P.left i) (P.right i) :=
      (hcont.mono (P.Icc_cell_subset_Icc i)).intervalIntegrable_of_Icc huv
    have hsub : (∫ x in P.left i..P.right i, f x) - P.stepLen i * f (endpt i) =
        ∫ x in P.left i..P.right i, (f x - f (endpt i)) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, stepLen_def]
    rw [hsub]
    have hc_mem : endpt i ∈ Set.Icc (P.left i) (P.right i) := by
      rcases hendpt i with h | h <;> rw [h] <;> simp [huv]
    have hlip : ∀ x ∈ Set.Icc (P.left i) (P.right i), |f x - f (endpt i)| ≤ M₁ * |x - endpt i| :=
      fun x hx ↦ hlip_all x (P.Icc_cell_subset_Icc i hx) (endpt i) (P.Icc_cell_subset_Icc i hc_mem)
    have hint_abs : IntervalIntegrable (fun x ↦ M₁ * |x - endpt i|) volume
        (P.left i) (P.right i) :=
      (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable _ _
    have h1 : |∫ x in P.left i..P.right i, (f x - f (endpt i))| ≤
        M₁ * ∫ x in P.left i..P.right i, |x - endpt i| := by
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
        (intervalIntegral.integral_mono_on huv (hi.sub intervalIntegrable_const).abs hint_abs hlip)
    have hint_val : ∫ x in P.left i..P.right i, |x - endpt i| = P.stepLen i ^ 2 / 2 := by
      rcases hendpt i with hl | hr
      · rw [hl, intervalIntegral.integral_congr (g := fun x ↦ x - P.left i) fun x hx ↦ by
            rw [Set.uIcc_of_le huv] at hx; exact abs_of_nonneg (sub_nonneg.mpr hx.1),
          intervalIntegral.integral_comp_sub_right (fun x ↦ x), sub_self, integral_id, stepLen_def]
        ring
      · rw [hr, intervalIntegral.integral_congr (g := fun x ↦ P.right i - x) fun x hx ↦ by
            rw [Set.uIcc_of_le huv] at hx; rw [abs_sub_comm]
            exact abs_of_nonneg (sub_nonneg.mpr hx.2),
          intervalIntegral.integral_comp_sub_left (fun x ↦ x), sub_self, integral_id, stepLen_def]
        ring
    rw [hint_val] at h1
    have hsq : P.stepLen i ^ 2 ≤ P.meshSize * P.stepLen i := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (P.stepLen_le_meshSize i) (P.stepLen_nonneg i)
    calc |∫ x in P.left i..P.right i, (f x - f (endpt i))|
        ≤ (M₁ / 2) * P.stepLen i ^ 2 := by linarith
      _ ≤ (M₁ / 2) * (P.meshSize * P.stepLen i) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (M₁ / 2) * P.meshSize * P.stepLen i := by ring
  calc ∑ i : Fin P.n, |(∫ x in P.left i..P.right i, f x) - P.stepLen i • f (endpt i)|
      ≤ ∑ i : Fin P.n, (M₁ / 2) * P.meshSize * P.stepLen i :=
        Finset.sum_le_sum fun i _ ↦ by simpa [smul_eq_mul] using hcell i
    _ = (M₁ / 2) * P.meshSize * ∑ i : Fin P.n, P.stepLen i := by rw [← Finset.mul_sum]
    _ = ((b - a) / 2) * P.meshSize * M₁ := by rw [P.sum_stepLen]; ring

/-- **Sharp `C^1` error bound for the left Riemann sum**. -/
theorem abs_integral_sub_leftRiemannSum_le_half {a b M₁ : ℝ} (P : Partition1D a b)
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₁) :
    |(∫ x in a..b, f x) - P.leftRiemannSum f| ≤ ((b - a) / 2) * P.meshSize * M₁ :=
  P.abs_integral_sub_endpoint_sum_le_half P.left (fun _ ↦ Or.inl rfl) hcont hderiv hbound

/-- **Sharp `C^1` error bound for the right Riemann sum**. -/
theorem abs_integral_sub_rightRiemannSum_le_half {a b M₁ : ℝ} (P : Partition1D a b)
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₁) :
    |(∫ x in a..b, f x) - P.rightRiemannSum f| ≤ ((b - a) / 2) * P.meshSize * M₁ :=
  P.abs_integral_sub_endpoint_sum_le_half P.right (fun _ ↦ Or.inr rfl) hcont hderiv hbound

theorem abs_integral_sub_leftRiemannSum_le_eVariationOn {a b : ℝ} (P : Partition1D a b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hbv : eVariationOn f (Set.Icc a b) ≠ ⊤) :
    |(∫ x in a..b, f x) - P.leftRiemannSum f| ≤
      P.meshSize * (eVariationOn f (Set.Icc a b)).toReal :=
  P.leftTagged.abs_integral_sub_riemannSum_le_eVariationOn hf hbv

theorem abs_integral_sub_rightRiemannSum_le_eVariationOn {a b : ℝ} (P : Partition1D a b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hbv : eVariationOn f (Set.Icc a b) ≠ ⊤) :
    |(∫ x in a..b, f x) - P.rightRiemannSum f| ≤
      P.meshSize * (eVariationOn f (Set.Icc a b)).toReal :=
  P.rightTagged.abs_integral_sub_riemannSum_le_eVariationOn hf hbv

end Partition1D

/-! ### Non-Degenerate Concrete Witnesses -/

/-- A non-uniform `2`-cell partition of `[0, 3]` with nodes `0 < 1 < 3`, mesh size `2`,
minimum step `1`, and quasi-uniformity ratio `2`. -/
def nonUniformPartitionWitness : Partition1D (0 : ℝ) 3 where
  n := 2
  node := ![0, 1, 3]
  strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  node_zero := rfl
  node_last := rfl

/-- Witness check: `nonUniformPartitionWitness` has mesh size `2`, min step `1`, ratio `2`,
is `2`-quasi-uniform, and is not `1`-quasi-uniform. -/
theorem nonUniformPartitionWitness_props :
    nonUniformPartitionWitness.meshSize = 2 ∧
      nonUniformPartitionWitness.minStepLen = 1 ∧
      nonUniformPartitionWitness.quasiUniformityRatio = 2 ∧
      nonUniformPartitionWitness.IsQuasiUniform 2 ∧
      ¬ nonUniformPartitionWitness.IsQuasiUniform 1 := by
  have hs0 : nonUniformPartitionWitness.stepLen (0 : Fin 2) = 1 := by
    simp [nonUniformPartitionWitness, Partition1D.stepLen_def, Partition1D.left_def,
      Partition1D.right_def]
  have hs1 : nonUniformPartitionWitness.stepLen (1 : Fin 2) = 2 := by
    simp [nonUniformPartitionWitness, Partition1D.stepLen_def, Partition1D.left_def,
      Partition1D.right_def]; norm_num
  have hmesh : nonUniformPartitionWitness.meshSize = 2 := by
    refine le_antisymm ?_ (hs1 ▸ nonUniformPartitionWitness.stepLen_le_meshSize (1 : Fin 2))
    rw [nonUniformPartitionWitness.meshSize_le_iff (by norm_num)]
    intro i; fin_cases i
    · change nonUniformPartitionWitness.stepLen (0 : Fin 2) ≤ 2; rw [hs0]; norm_num
    · change nonUniformPartitionWitness.stepLen (1 : Fin 2) ≤ 2; rw [hs1]
  have hmin : nonUniformPartitionWitness.minStepLen = 1 := by
    refine le_antisymm (hs0 ▸ nonUniformPartitionWitness.minStepLen_le_stepLen (0 : Fin 2)) ?_
    simp only [Partition1D.minStepLen_def, nonUniformPartitionWitness, Nat.ofNat_pos, ↓reduceDIte]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · change 1 ≤ nonUniformPartitionWitness.stepLen (0 : Fin 2); rw [hs0]
    · change 1 ≤ nonUniformPartitionWitness.stepLen (1 : Fin 2); rw [hs1]; norm_num
  have hrat : nonUniformPartitionWitness.quasiUniformityRatio = 2 := by
    rw [Partition1D.quasiUniformityRatio_def, hmesh, hmin, div_one]
  refine ⟨hmesh, hmin, hrat, ?_, ?_⟩
  · rw [nonUniformPartitionWitness.isQuasiUniform_iff_ratio_le (by decide), hrat]
  · rw [nonUniformPartitionWitness.isQuasiUniform_iff_ratio_le (by decide), hrat]; norm_num

/-- Sharpness witness for left Riemann sums on `[0, 1]` with `f(x) = x` and `N = 2` uniform cells:
the error `1/4` attains `((1 - 0) / 2) * (1 / 2) * 1 = 1/4`. -/
theorem leftRiemannSum_id_uniform_two :
    (∫ x in (0 : ℝ)..1, x) -
      (uniformPartition1D 0 1 2 zero_lt_one (by decide)).leftRiemannSum id = 1 / 4 := by
  let P := uniformPartition1D 0 1 2 zero_lt_one (by decide)
  have hsum : P.leftRiemannSum id =
      P.stepLen (⟨0, by decide⟩ : Fin P.n) * P.left (⟨0, by decide⟩ : Fin P.n) +
        P.stepLen (⟨1, by decide⟩ : Fin P.n) * P.left (⟨1, by decide⟩ : Fin P.n) := by
    simp only [Partition1D.leftRiemannSum_def, smul_eq_mul, id]
    exact Fin.sum_univ_two (fun i : Fin P.n ↦ P.stepLen i * P.left i)
  rw [integral_id, hsum]
  simp only [P, uniformPartition1D_stepLen, Partition1D.left_def, uniformPartition1D_node]
  norm_num

end NumericalAnalysis.IntervalMesh
