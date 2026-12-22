module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Impulse Grids and Piecewise Continuous Banach Spaces

Develops finite impulse grids $0 = \tau_0 < \tau_1 < \dots < \tau_m < \tau_{m+1} = T$ and the
associated Banach space $\mathcal{IC}([0, T]; E)$ (`MeasureTheory.ImpulsiveCont`) of piecewise
continuous Banach-valued functions on $[0, T]$ that are left-continuous at impulse nodes with finite
right-hand limits:

1. `MeasureTheory.ImpulseGrid`: finite strictly increasing partition geometry, interior impulse
   nodes, closed pieces $[\tau_j, \tau_{j+1}]$, half-open partition subintervals $J_j$, and unique
   piece-index lookup on $[0, T]$.
2. `MeasureTheory.ImpulsiveCont`: Banach space structure isometric to
   $\prod_{j=0}^m C([\tau_j, \tau_{j+1}], E)$, supremum norm formula on $[0, T]$, pointwise
   extensionality on $[0, T]$, left/right limits, jumps, continuity after jump subtraction, raw and
   continuous-function constructors, measurability, interval integrability, finite products, unary
   and binary Nemytskii superposition operators, and step-jump perturbations.

## Main declarations

- `MeasureTheory.ImpulseGrid`, `MeasureTheory.ImpulseGrid.pos_T`,
  `MeasureTheory.ImpulseGrid.node`, `MeasureTheory.ImpulseGrid.node_mem_Ioo`,
  `MeasureTheory.ImpulseGrid.closedPiece`, `MeasureTheory.ImpulseGrid.subinterval`,
  `MeasureTheory.ImpulseGrid.iUnion_subinterval_eq_Icc`,
  `MeasureTheory.ImpulseGrid.pairwise_disjoint_subinterval`,
  `MeasureTheory.ImpulseGrid.pieceIndex`,
  `MeasureTheory.ImpulseGrid.pieceIndex_le_of_le_succ`.
- `MeasureTheory.ImpulsiveCont`, `MeasureTheory.IsImpulsiveCont`,
  `MeasureTheory.ImpulsiveCont.eval`, `MeasureTheory.ImpulsiveCont.ext_Icc`,
  `MeasureTheory.ImpulsiveCont.norm_eq_iSup_Icc`,
  `MeasureTheory.ImpulsiveCont.rightLim`, `MeasureTheory.ImpulsiveCont.leftLim`,
  `MeasureTheory.ImpulsiveCont.jump`, `MeasureTheory.ImpulsiveCont.tendsto_rightLim`,
  `MeasureTheory.ImpulsiveCont.tendsto_leftLim`,
  `MeasureTheory.ImpulsiveCont.continuousOn_sub_sum_jump`.
- `MeasureTheory.ImpulsiveCont.ofRaw`, `MeasureTheory.ImpulsiveCont.ofContinuousOn`,
  `MeasureTheory.ImpulsiveCont.aestronglyMeasurable`,
  `MeasureTheory.ImpulsiveCont.aestronglyMeasurable_Icc`,
  `MeasureTheory.ImpulsiveCont.intervalIntegrable`,
  `MeasureTheory.ImpulsiveCont.prod`, `MeasureTheory.ImpulsiveCont.compContinuous`,
  `MeasureTheory.ImpulsiveCont.compOfLipschitz`,
  `MeasureTheory.ImpulsiveCont.compOfContinuousOnLipschitz`,
  `MeasureTheory.ImpulsiveCont.compContinuous₂`,
  `MeasureTheory.ImpulsiveCont.compOfLipschitz₂`,
  `MeasureTheory.ImpulsiveCont.addImpulses`.

## References

* Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan, *A new class of fractional impulsive
  differential hemivariational inequalities with an application*, arXiv:2011.07789 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Impulse Grid and Partition Geometry -/

/-- A strictly increasing finite impulse grid
$0 = \tau_0 < \tau_1 < \dots < \tau_m < \tau_{m+1} = T$ on $[0, T]$ with $m$ interior impulse
nodes. -/
@[ext]
structure ImpulseGrid (m : ℕ) where
  /-- Terminal time $T > 0$ of the interval $[0, T]$. -/
  T : ℝ
  /-- Strictly increasing grid points $\tau_0 < \tau_1 < \dots < \tau_{m+1}$. -/
  τ : Fin (m + 2) → ℝ
  /-- Strict monotonicity of the grid points. -/
  strictMono : StrictMono τ
  /-- Initial endpoint $\tau_0 = 0$. -/
  zero_eq : τ 0 = 0
  /-- Terminal endpoint $\tau_{m+1} = T$. -/
  last_eq : τ (Fin.last (m + 1)) = T

namespace ImpulseGrid

variable {m : ℕ} (g : ImpulseGrid m)

/-- The terminal time $T$ of any impulse grid is strictly positive. -/
theorem pos_T : 0 < g.T := by
  rw [← g.zero_eq, ← g.last_eq]
  exact g.strictMono (Fin.pos_iff_ne_zero.mpr (by simp))

/-- The $j$-th interior impulse node $\tau_{j + 1} \in (0, T)$ for $j : \mathrm{Fin}\, m$. -/
def node (j : Fin m) : ℝ := g.τ j.succ.castSucc

/-- Definitional unfolding of `ImpulseGrid.node`. -/
lemma node_def (j : Fin m) : g.node j = g.τ j.succ.castSucc := rfl

/-- The interior impulse nodes are strictly increasing. -/
theorem strictMono_node : StrictMono g.node := fun _ _ h ↦
  g.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h))

/-- Every interior impulse node lies strictly inside $(0, T)$. -/
theorem node_mem_Ioo (j : Fin m) : g.node j ∈ Ioo 0 g.T := by
  rw [← g.zero_eq, ← g.last_eq, node_def]
  exact ⟨g.strictMono (Fin.castSucc_pos (Fin.succ_pos j)),
    g.strictMono (Fin.castSucc_lt_last j.succ)⟩

/-- Lower endpoint $\tau_j$ of the $j$-th subinterval is strictly below its upper endpoint
$\tau_{j+1}$. -/
theorem castSucc_lt_succ (j : Fin (m + 1)) : g.τ j.castSucc < g.τ j.succ :=
  g.strictMono Fin.castSucc_lt_succ

/-- Every grid point lies in $[0, T]$. -/
theorem grid_mem_Icc (k : Fin (m + 2)) : g.τ k ∈ Icc 0 g.T := by
  rw [← g.zero_eq, ← g.last_eq]
  exact ⟨g.strictMono.monotone (Fin.zero_le k), g.strictMono.monotone (Fin.le_last k)⟩

/-- Closed subinterval $[\tau_j, \tau_{j+1}]$ for piece index $j : \mathrm{Fin}\,(m+1)$. -/
def closedPiece (j : Fin (m + 1)) : Set ℝ := Icc (g.τ j.castSucc) (g.τ j.succ)

/-- Definitional unfolding of `ImpulseGrid.closedPiece`. -/
lemma closedPiece_def (j : Fin (m + 1)) :
    g.closedPiece j = Icc (g.τ j.castSucc) (g.τ j.succ) := rfl

/-- Every closed grid piece is a closed subset of $\mathbb{R}$. -/
theorem isClosed_closedPiece (j : Fin (m + 1)) : IsClosed (g.closedPiece j) := isClosed_Icc

/-- Half-open / initial partition subinterval $J_j \subseteq [0, T]$:
$J_0 = [\tau_0, \tau_1]$ and $J_j = (\tau_j, \tau_{j+1}]$ for $j > 0$. -/
def subinterval (j : Fin (m + 1)) : Set ℝ :=
  if j.val = 0 then Icc (g.τ 0) (g.τ 1) else Ioc (g.τ j.castSucc) (g.τ j.succ)

/-- Definitional unfolding of `ImpulseGrid.subinterval`. -/
lemma subinterval_def (j : Fin (m + 1)) :
    g.subinterval j =
      if j.val = 0 then Icc (g.τ 0) (g.τ 1) else Ioc (g.τ j.castSucc) (g.τ j.succ) := rfl

/-- The initial partition piece is $[\tau_0, \tau_1]$. -/
@[simp] theorem subinterval_zero : g.subinterval 0 = Icc (g.τ 0) (g.τ 1) := by
  simp [subinterval_def]

/-- For $j \neq 0$, the $j$-th partition piece is $(\tau_j, \tau_{j+1}]$. -/
theorem subinterval_of_ne_zero {j : Fin (m + 1)} (hj : j ≠ 0) :
    g.subinterval j = Ioc (g.τ j.castSucc) (g.τ j.succ) := by
  simp [subinterval_def, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]

/-- Every partition subinterval is Borel measurable. -/
theorem measurableSet_subinterval (j : Fin (m + 1)) : MeasurableSet (g.subinterval j) := by
  by_cases hj : j.val = 0
  · rw [(Fin.ext hj : j = 0), g.subinterval_zero]; exact measurableSet_Icc
  · rw [g.subinterval_of_ne_zero (fun h ↦ hj (by simp [h]))]; exact measurableSet_Ioc

/-- Every partition subinterval is contained in its closed piece $[\tau_j, \tau_{j+1}]$. -/
theorem subinterval_subset_closedPiece (j : Fin (m + 1)) :
    g.subinterval j ⊆ g.closedPiece j := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0; simp [subinterval_def, closedPiece_def]
  · simp only [subinterval_def, hj, ↓reduceIte, closedPiece_def]; exact Ioc_subset_Icc_self

/-- Every closed piece $[\tau_j, \tau_{j+1}]$ is contained in $[0, T]$. -/
theorem closedPiece_subset_Icc (j : Fin (m + 1)) : g.closedPiece j ⊆ Icc 0 g.T := fun _ ht ↦
  ⟨(g.grid_mem_Icc j.castSucc).1.trans ht.1, ht.2.trans (g.grid_mem_Icc j.succ).2⟩

/-- Every partition subinterval is contained in $[0, T]$. -/
theorem subinterval_subset_Icc (j : Fin (m + 1)) : g.subinterval j ⊆ Icc 0 g.T :=
  (g.subinterval_subset_closedPiece j).trans (g.closedPiece_subset_Icc j)

/-- The partition subintervals are pairwise disjoint. -/
theorem pairwise_disjoint_subinterval :
    Pairwise (Function.onFun Disjoint g.subinterval) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hti' := g.subinterval_subset_closedPiece i hti
    rw [g.subinterval_of_ne_zero (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le i) hlt))]
      at htj
    have hle : g.τ i.succ ≤ g.τ j.castSucc :=
      g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
    linarith [hti'.2, htj.1]
  · have htj' := g.subinterval_subset_closedPiece j htj
    rw [g.subinterval_of_ne_zero (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le j) hgt))]
      at hti
    have hle : g.τ j.succ ≤ g.τ i.castSucc :=
      g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
    linarith [htj'.2, hti.1]

/-- The unique piece index $j \in \mathrm{Fin}\,(m+1)$ whose partition subinterval contains
$t \in [0, T]$ (defaulting to `Fin.last m` for $t > T$). -/
def pieceIndex (t : ℝ) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun j : Fin (m + 1) ↦ t ≤ g.τ j.succ).Nonempty then
    (Finset.univ.filter fun j : Fin (m + 1) ↦ t ≤ g.τ j.succ).min' h
  else Fin.last m

/-- Definitional unfolding of `ImpulseGrid.pieceIndex`. -/
lemma pieceIndex_def (t : ℝ) :
    g.pieceIndex t =
      if h : (Finset.univ.filter fun j : Fin (m + 1) ↦ t ≤ g.τ j.succ).Nonempty then
        (Finset.univ.filter fun j : Fin (m + 1) ↦ t ≤ g.τ j.succ).min' h
      else Fin.last m := rfl

/-- Every $t \in [0, T]$ lies in `g.subinterval (g.pieceIndex t)`. -/
theorem mem_subinterval_pieceIndex {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    t ∈ g.subinterval (g.pieceIndex t) := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ t ≤ g.τ j.succ
  have hne : S.Nonempty :=
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [g.last_eq] using ht.2⟩⟩
  have hidx : g.pieceIndex t = S.min' hne := by simp only [pieceIndex_def, S, hne, ↓reduceDIte]
  rw [hidx]
  set j := S.min' hne
  have hj_mem : t ≤ g.τ j.succ := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    rw [hj_eq, g.subinterval_zero, g.zero_eq]
    exact ⟨ht.1, by simpa [hj_eq] using hj_mem⟩
  · rw [g.subinterval_of_ne_zero (fun h ↦ hj0 (by simp [h]))]
    refine ⟨?_, hj_mem⟩
    let jprev : Fin (m + 1) := ⟨j.val - 1, by omega⟩
    have hjprev_lt : jprev < j := by simp only [Fin.lt_def, jprev]; omega
    have hnot : ¬ (t ≤ g.τ jprev.succ) := fun hle ↦
      not_le_of_gt hjprev_lt
        (Finset.min'_le S jprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    have heq : jprev.succ = j.castSucc := by ext; simp [jprev]; omega
    rw [← heq]; exact lt_of_not_ge hnot

/-- Upper bound on `pieceIndex`: if $t \le \tau_{j+1}$, then `g.pieceIndex t ≤ j`. -/
theorem pieceIndex_le_of_le_succ {j : Fin (m + 1)} {t : ℝ} (ht : t ≤ g.τ j.succ) :
    g.pieceIndex t ≤ j := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ t ≤ g.τ k.succ
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩
  have hne : S.Nonempty := ⟨j, hjS⟩
  have hidx : g.pieceIndex t = S.min' hne := by simp only [pieceIndex_def, S, hne, ↓reduceDIte]
  rw [hidx]; exact Finset.min'_le S j hjS

/-- The union of all partition subintervals equals $[0, T]$. -/
theorem iUnion_subinterval_eq_Icc : ⋃ j : Fin (m + 1), g.subinterval j = Icc 0 g.T := by
  ext t; simp only [mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ g.subinterval_subset_Icc j hj,
    fun ht ↦ ⟨g.pieceIndex t, g.mem_subinterval_pieceIndex ht⟩⟩

/-- The union of all closed pieces equals $[0, T]$. -/
theorem iUnion_closedPiece_eq_Icc : ⋃ j : Fin (m + 1), g.closedPiece j = Icc 0 g.T := by
  refine Subset.antisymm (iUnion_subset fun j ↦ g.closedPiece_subset_Icc j) ?_
  rw [← g.iUnion_subinterval_eq_Icc]
  exact iUnion_mono fun j ↦ g.subinterval_subset_closedPiece j

/-- Uniqueness of the partition index: if $t \in J_j$, then `g.pieceIndex t = j`. -/
theorem pieceIndex_eq_of_mem_subinterval {j : Fin (m + 1)} {t : ℝ} (ht : t ∈ g.subinterval j) :
    g.pieceIndex t = j := by
  by_contra hne
  exact Set.disjoint_left.mp (g.pairwise_disjoint_subinterval hne)
    (g.mem_subinterval_pieceIndex (g.subinterval_subset_Icc j ht)) ht

/-- Every $t \in [0, T]$ belongs to the closed piece `g.closedPiece (g.pieceIndex t)`. -/
theorem mem_closedPiece_pieceIndex {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    t ∈ g.closedPiece (g.pieceIndex t) :=
  g.subinterval_subset_closedPiece _ (g.mem_subinterval_pieceIndex ht)

/-- The interior node `g.node j` belongs to the subinterval `g.subinterval j.castSucc`. -/
theorem node_mem_subinterval (j : Fin m) : g.node j ∈ g.subinterval j.castSucc := by
  by_cases hj : j.val = 0
  · have hj0 : j.castSucc = 0 := Fin.ext hj
    have h1 : j.succ.castSucc = 1 := by ext; simp [hj]
    rw [hj0, g.subinterval_zero, node_def, h1]
    exact ⟨(g.strictMono (show (0 : Fin (m + 2)) < 1 by simp)).le, le_rfl⟩
  · have hjne : j.castSucc ≠ 0 := fun h ↦ hj (by simpa using congrArg Fin.val h)
    have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [g.subinterval_of_ne_zero hjne, node_def, hsucc]
    exact ⟨g.strictMono Fin.castSucc_lt_succ, le_rfl⟩

/-- At the interior node `g.node j`, the piece index is `j.castSucc`. -/
@[simp] theorem pieceIndex_node (j : Fin m) : g.pieceIndex (g.node j) = j.castSucc :=
  g.pieceIndex_eq_of_mem_subinterval (g.node_mem_subinterval j)

/-- At $t = 0$, the piece index is `0`. -/
@[simp] theorem pieceIndex_zero : g.pieceIndex 0 = 0 := by
  refine g.pieceIndex_eq_of_mem_subinterval ?_
  rw [g.subinterval_zero, g.zero_eq]; exact ⟨le_rfl, (g.grid_mem_Icc 1).1⟩

/-- For any $t \in J_j$, the impulse nodes strictly below $t$ are precisely those with $i < j$. -/
theorem filter_node_lt_eq_of_mem_subinterval {j : Fin (m + 1)} {t : ℝ} (ht : t ∈ g.subinterval j) :
    Finset.univ.filter (fun i : Fin m ↦ g.node i < t) =
      Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    have hti := (g.subinterval_subset_closedPiece j ht).2
    have hle : g.τ j.succ ≤ g.node i := by
      rw [node_def]; exact g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
    linarith
  · intro hilt
    rw [g.subinterval_of_ne_zero (fun h ↦ by simp [h] at hilt)] at ht
    have hle : g.node i ≤ g.τ j.castSucc := by
      rw [node_def]; exact g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
    exact lt_of_le_of_lt hle ht.1

end ImpulseGrid

/-! ### 2. The Piecewise Continuous Banach Space $\mathcal{IC}([0, T]; E)$ -/

/-- Piecewise continuous Banach-valued functions $\mathcal{IC}([0, T]; E)$ over an impulse grid
`g : ImpulseGrid m`, represented canonically by their continuous restrictions to each closed piece
$[\tau_j, \tau_{j+1}]$ ($j \in \mathrm{Fin}\,(m+1)$). Evaluation on $[0, T]$ selects the unique
partition subinterval $J_j$ containing $t$, making every element left-continuous on $[0, T]$ with
finite right-hand limits at every impulse node $\tau_{j+1}$. -/
@[ext]
structure ImpulsiveCont {m : ℕ} (g : ImpulseGrid m) (E : Type*) [NormedAddCommGroup E] where
  /-- Continuous restriction to each closed subinterval $[\tau_j, \tau_{j+1}]$. -/
  pieces : ∀ j : Fin (m + 1), C(g.closedPiece j, E)

/-- Predicate characterizing raw functions $f : \mathbb{R} \to E$ that are piecewise continuous on
the impulse grid `g`: continuous on every partition subinterval $J_j$ and admitting a finite
right-hand limit at every interior impulse node $\tau_{j+1}$. -/
def IsImpulsiveCont {m : ℕ} (g : ImpulseGrid m) {E : Type*} [TopologicalSpace E] (f : ℝ → E) :
    Prop :=
  (∀ j : Fin (m + 1), ContinuousOn f (g.subinterval j)) ∧
    ∀ j : Fin m, ∃ y : E, Tendsto f (𝓝[>] (g.node j)) (𝓝 y)

/-- Unfolding equivalence for `MeasureTheory.IsImpulsiveCont`. -/
theorem isImpulsiveCont_iff {m : ℕ} {g : ImpulseGrid m}
    {E : Type*} [TopologicalSpace E] {f : ℝ → E} :
    IsImpulsiveCont g f ↔
      (∀ j : Fin (m + 1), ContinuousOn f (g.subinterval j)) ∧
        ∀ j : Fin m, ∃ y : E, Tendsto f (𝓝[>] (g.node j)) (𝓝 y) := Iff.rfl

namespace ImpulsiveCont

section NormedGroup

variable {m : ℕ} {g : ImpulseGrid m} {E : Type*} [NormedAddCommGroup E]

/-- Each closed grid piece $[\tau_j, \tau_{j+1}]$ is a compact subtype. -/
instance instCompactSpaceClosedPiece (j : Fin (m + 1)) : CompactSpace (g.closedPiece j) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Underlying equivalence between `ImpulsiveCont g E` and the finite product of continuous-map
Banach spaces $\prod_{j = 0}^m C([\tau_j, \tau_{j+1}], E)$. -/
def toPiecesEquiv : ImpulsiveCont g E ≃ ∀ j : Fin (m + 1), C(g.closedPiece j, E) where
  toFun z := z.pieces
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toPiecesEquiv_apply (z : ImpulsiveCont g E) :
    toPiecesEquiv z = z.pieces := rfl

@[simp] theorem toPiecesEquiv_symm_apply (p : ∀ j : Fin (m + 1), C(g.closedPiece j, E)) :
    (toPiecesEquiv.symm p).pieces = p := rfl

/-- Pointwise evaluation of `z : ImpulsiveCont g E` at $t \in \mathbb{R}$, returning the unique
partition-piece value on $[0, T]$ and $0$ outside $[0, T]$. -/
def eval (z : ImpulsiveCont g E) (t : ℝ) : E :=
  if h : t ∈ Icc 0 g.T then
    z.pieces (g.pieceIndex t) ⟨t, g.mem_closedPiece_pieceIndex h⟩
  else 0

/-- Definitional unfolding of `ImpulsiveCont.eval`. -/
lemma eval_def (z : ImpulsiveCont g E) (t : ℝ) :
    z.eval t =
      if h : t ∈ Icc 0 g.T then
        z.pieces (g.pieceIndex t) ⟨t, g.mem_closedPiece_pieceIndex h⟩
      else 0 := rfl

instance instCoeFun : CoeFun (ImpulsiveCont g E) (fun _ ↦ ℝ → E) := ⟨eval⟩

/-- Evaluation on the $j$-th partition subinterval $J_j$ agrees with the $j$-th piece. -/
theorem eval_eq_piece_of_mem_subinterval (z : ImpulsiveCont g E) {j : Fin (m + 1)} {t : ℝ}
    (ht : t ∈ g.subinterval j) :
    z t = z.pieces j ⟨t, g.subinterval_subset_closedPiece j ht⟩ := by
  have hIcc := g.subinterval_subset_Icc j ht
  have hidx := g.pieceIndex_eq_of_mem_subinterval ht
  rw [show (z : ℝ → E) t = z.eval t from rfl, eval_def]
  simp only [hIcc, ↓reduceDIte]
  cases hidx; rfl

/-- Evaluation outside $[0, T]$ vanishes. -/
theorem eval_of_not_mem_Icc (z : ImpulsiveCont g E) {t : ℝ} (ht : t ∉ Icc 0 g.T) :
    z t = 0 := by rw [show (z : ℝ → E) t = z.eval t from rfl, eval_def]; simp [ht]

/-- At the initial time $t = 0$, evaluation equals the $0$-th piece at $0$. -/
theorem eval_zero (z : ImpulsiveCont g E) :
    z 0 = z.pieces 0 ⟨0, by
      rw [ImpulseGrid.closedPiece_def, Fin.castSucc_zero, g.zero_eq]
      exact ⟨le_rfl, (g.grid_mem_Icc 1).1⟩⟩ := by
  refine z.eval_eq_piece_of_mem_subinterval ?_
  rw [g.subinterval_zero, g.zero_eq]; exact ⟨le_rfl, (g.grid_mem_Icc 1).1⟩

/-- Right-hand limit $z(\tau_{j+1}^+)$ at the $j$-th interior impulse node. -/
def rightLim (z : ImpulsiveCont g E) (j : Fin m) : E :=
  z.pieces j.succ ⟨g.node j, by
    rw [ImpulseGrid.closedPiece_def, ImpulseGrid.node_def]
    exact ⟨le_rfl, (g.castSucc_lt_succ j.succ).le⟩⟩

/-- Definitional unfolding of `ImpulsiveCont.rightLim`. -/
lemma rightLim_def (z : ImpulsiveCont g E) (j : Fin m) :
    z.rightLim j = z.pieces j.succ ⟨g.node j, by
      rw [ImpulseGrid.closedPiece_def, ImpulseGrid.node_def]
      exact ⟨le_rfl, (g.castSucc_lt_succ j.succ).le⟩⟩ := rfl

/-- Left-hand value $z(\tau_{j+1}^-) = z(\tau_{j+1})$ at the $j$-th interior impulse node. -/
def leftLim (z : ImpulsiveCont g E) (j : Fin m) : E := z (g.node j)

/-- Definitional unfolding of `ImpulsiveCont.leftLim`. -/
lemma leftLim_def (z : ImpulsiveCont g E) (j : Fin m) : z.leftLim j = z (g.node j) := rfl

/-- Jump $\Delta z(\tau_{j+1}) = z(\tau_{j+1}^+) - z(\tau_{j+1}^-)$ at the $j$-th interior
impulse node. -/
def jump (z : ImpulsiveCont g E) (j : Fin m) : E := z.rightLim j - z (g.node j)

/-- Definitional unfolding of `ImpulsiveCont.jump`. -/
lemma jump_def (z : ImpulsiveCont g E) (j : Fin m) : z.jump j = z.rightLim j - z (g.node j) := rfl

/-- Left limit agrees with evaluation at the impulse node. -/
@[simp] lemma leftLim_eq (z : ImpulsiveCont g E) (j : Fin m) : z.leftLim j = z (g.node j) := rfl

/-- Evaluation at the impulse node equals the right endpoint of piece `j.castSucc`. -/
theorem eval_node (z : ImpulsiveCont g E) (j : Fin m) :
    z (g.node j) = z.pieces j.castSucc
      ⟨g.node j, g.subinterval_subset_closedPiece _ (g.node_mem_subinterval j)⟩ :=
  z.eval_eq_piece_of_mem_subinterval (g.node_mem_subinterval j)

instance instZero : Zero (ImpulsiveCont g E) := ⟨⟨0⟩⟩

instance instAdd : Add (ImpulsiveCont g E) := ⟨fun x y ↦ ⟨x.pieces + y.pieces⟩⟩

instance instNeg : Neg (ImpulsiveCont g E) := ⟨fun x ↦ ⟨-x.pieces⟩⟩

instance instSub : Sub (ImpulsiveCont g E) := ⟨fun x y ↦ ⟨x.pieces - y.pieces⟩⟩

instance instSMulNat : SMul ℕ (ImpulsiveCont g E) := ⟨fun n x ↦ ⟨n • x.pieces⟩⟩

instance instSMulInt : SMul ℤ (ImpulsiveCont g E) := ⟨fun n x ↦ ⟨n • x.pieces⟩⟩

instance instNorm : Norm (ImpulsiveCont g E) := ⟨fun x ↦ ‖x.pieces‖⟩

instance instDist : Dist (ImpulsiveCont g E) := ⟨fun x y ↦ dist x.pieces y.pieces⟩

instance instEDist : EDist (ImpulsiveCont g E) := ⟨fun x y ↦ edist x.pieces y.pieces⟩

@[simp] lemma pieces_zero : (0 : ImpulsiveCont g E).pieces = 0 := rfl

@[simp] lemma pieces_add (x y : ImpulsiveCont g E) : (x + y).pieces = x.pieces + y.pieces := rfl

@[simp] lemma pieces_neg (x : ImpulsiveCont g E) : (-x).pieces = -x.pieces := rfl

@[simp] lemma pieces_sub (x y : ImpulsiveCont g E) : (x - y).pieces = x.pieces - y.pieces := rfl

@[simp] lemma pieces_nsmul (n : ℕ) (x : ImpulsiveCont g E) : (n • x).pieces = n • x.pieces := rfl

@[simp] lemma pieces_zsmul (n : ℤ) (x : ImpulsiveCont g E) : (n • x).pieces = n • x.pieces := rfl

@[simp] lemma norm_pieces (x : ImpulsiveCont g E) : ‖x.pieces‖ = ‖x‖ := rfl

@[simp] lemma dist_pieces (x y : ImpulsiveCont g E) : dist x.pieces y.pieces = dist x y := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (ImpulsiveCont g E) where
  add_assoc a b c := ImpulsiveCont.ext (add_assoc a.pieces b.pieces c.pieces)
  zero_add a := ImpulsiveCont.ext (zero_add a.pieces)
  add_zero a := ImpulsiveCont.ext (add_zero a.pieces)
  nsmul := (· • ·)
  nsmul_zero a := ImpulsiveCont.ext (zero_nsmul a.pieces)
  nsmul_succ n a := ImpulsiveCont.ext (succ_nsmul a.pieces n)
  zsmul := (· • ·)
  zsmul_zero' a := ImpulsiveCont.ext (zero_zsmul a.pieces)
  zsmul_succ' n a := ImpulsiveCont.ext (SubNegMonoid.zsmul_succ' n a.pieces)
  zsmul_neg' n a := ImpulsiveCont.ext (SubNegMonoid.zsmul_neg' n a.pieces)
  neg_add_cancel a := ImpulsiveCont.ext (neg_add_cancel a.pieces)
  add_comm a b := ImpulsiveCont.ext (add_comm a.pieces b.pieces)
  sub_eq_add_neg a b := ImpulsiveCont.ext (sub_eq_add_neg a.pieces b.pieces)
  dist_self a := dist_self a.pieces
  dist_comm a b := dist_comm a.pieces b.pieces
  dist_triangle a b c := dist_triangle a.pieces b.pieces c.pieces
  edist_dist a b := edist_dist a.pieces b.pieces
  eq_of_dist_eq_zero {a b} h := ImpulsiveCont.ext (eq_of_dist_eq_zero h)
  dist_eq a b := NormedAddGroup.dist_eq a.pieces b.pieces

/-- Isometric equivalence between `ImpulsiveCont g E` and the finite product
$\prod_{j = 0}^m C([\tau_j, \tau_{j+1}], E)$. -/
def toPiecesIsometry : ImpulsiveCont g E ≃ᵢ ∀ j : Fin (m + 1), C(g.closedPiece j, E) where
  toEquiv := toPiecesEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by simp [toPiecesEquiv]

instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ImpulsiveCont g E) :=
  (completeSpace_congr toPiecesIsometry.isometry.isUniformEmbedding).mpr inferInstance

@[simp] theorem zero_apply (t : ℝ) : ((0 : ImpulsiveCont g E) : ℝ → E) t = 0 := by
  by_cases h : t ∈ Icc 0 g.T
  · rw [show ((0 : ImpulsiveCont g E) : ℝ → E) t = (0 : ImpulsiveCont g E).eval t from rfl,
      eval_def]
    simp only [h, ↓reduceDIte]; rfl
  · exact eval_of_not_mem_Icc 0 h

@[simp] theorem add_apply (x y : ImpulsiveCont g E) (t : ℝ) :
    ((x + y : ImpulsiveCont g E) : ℝ → E) t = x t + y t := by
  by_cases h : t ∈ Icc 0 g.T
  · have hsub := g.mem_subinterval_pieceIndex h
    rw [(x + y).eval_eq_piece_of_mem_subinterval hsub, x.eval_eq_piece_of_mem_subinterval hsub,
      y.eval_eq_piece_of_mem_subinterval hsub]; rfl
  · simp [eval_of_not_mem_Icc _ h]

@[simp] theorem sub_apply (x y : ImpulsiveCont g E) (t : ℝ) :
    ((x - y : ImpulsiveCont g E) : ℝ → E) t = x t - y t := by
  by_cases h : t ∈ Icc 0 g.T
  · have hsub := g.mem_subinterval_pieceIndex h
    rw [(x - y).eval_eq_piece_of_mem_subinterval hsub, x.eval_eq_piece_of_mem_subinterval hsub,
      y.eval_eq_piece_of_mem_subinterval hsub]; rfl
  · simp [eval_of_not_mem_Icc _ h]

@[simp] theorem neg_apply (x : ImpulsiveCont g E) (t : ℝ) :
    ((-x : ImpulsiveCont g E) : ℝ → E) t = -x t := by
  by_cases h : t ∈ Icc 0 g.T
  · have hsub := g.mem_subinterval_pieceIndex h
    rw [(-x).eval_eq_piece_of_mem_subinterval hsub, x.eval_eq_piece_of_mem_subinterval hsub]; rfl
  · simp [eval_of_not_mem_Icc _ h]

/-- Norm of each piece is bounded by the norm of `z`. -/
theorem norm_piece_le (z : ImpulsiveCont g E) (j : Fin (m + 1)) : ‖z.pieces j‖ ≤ ‖z‖ :=
  norm_le_pi_norm z.pieces j

/-- Pointwise norm bound $\|z(t)\| \le \|z\|$ for all $t \in \mathbb{R}$. -/
theorem norm_eval_le (z : ImpulsiveCont g E) (t : ℝ) : ‖z t‖ ≤ ‖z‖ := by
  by_cases ht : t ∈ Icc 0 g.T
  · have hmem := g.mem_subinterval_pieceIndex ht
    rw [z.eval_eq_piece_of_mem_subinterval hmem]
    exact (ContinuousMap.norm_coe_le_norm (z.pieces (g.pieceIndex t)) _).trans (z.norm_piece_le _)
  · rw [z.eval_of_not_mem_Icc ht, norm_zero]; exact norm_nonneg z

/-- Supremum norm characterization $\|z\| = \sup_{t \in [0, T]} \|z(t)\|$. -/
theorem norm_eq_iSup_Icc (z : ImpulsiveCont g E) :
    ‖z‖ = ⨆ t : Icc (0 : ℝ) g.T, ‖z t.val‖ := by
  let t0 : Icc (0 : ℝ) g.T := ⟨0, le_rfl, g.pos_T.le⟩
  let _ : Nonempty (Icc (0 : ℝ) g.T) := ⟨t0⟩
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ) g.T ↦ ‖z t.val‖) :=
    ⟨‖z‖, by rintro _ ⟨t, rfl⟩; exact z.norm_eval_le t.val⟩
  refine le_antisymm ?_ (ciSup_le fun t ↦ z.norm_eval_le t.val)
  rw [← norm_pieces, pi_norm_le_iff_of_nonneg (le_ciSup_of_le hbdd t0 (norm_nonneg _))]
  intro j
  rw [ContinuousMap.norm_le _ (le_ciSup_of_le hbdd t0 (norm_nonneg _))]
  intro ⟨s, hs⟩
  by_cases hs_mem : s ∈ g.subinterval j
  · rw [← z.eval_eq_piece_of_mem_subinterval hs_mem]
    exact le_ciSup hbdd ⟨s, g.subinterval_subset_Icc j hs_mem⟩
  · have hjne : j ≠ 0 := fun h0 ↦ by
      subst h0; exact hs_mem (by simpa [ImpulseGrid.closedPiece_def] using hs)
    have hseq : s = g.τ j.castSucc := by
      rw [g.subinterval_of_ne_zero hjne] at hs_mem
      have hle : s ≤ g.τ j.castSucc := by
        by_contra hlt; push Not at hlt; exact hs_mem ⟨hlt, hs.2⟩
      exact le_antisymm hle hs.1
    have hlt : g.τ j.castSucc < g.τ j.succ := g.castSucc_lt_succ j
    let seq : ℕ → g.closedPiece j := fun n ↦
      ⟨min (g.τ j.succ) (g.τ j.castSucc + (g.τ j.succ - g.τ j.castSucc) / ((n : ℝ) + 1)), by
        have hpos : 0 < (g.τ j.succ - g.τ j.castSucc) / ((n : ℝ) + 1) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        exact ⟨le_min hlt.le (by linarith), min_le_left _ _⟩⟩
    have htend_val : Tendsto (fun n ↦ (seq n).val) atTop (𝓝 s) := by
      rw [hseq]
      have h0 : Tendsto (fun n : ℕ ↦ (g.τ j.succ - g.τ j.castSucc) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
      have hadd := (tendsto_const_nhds (x := g.τ j.castSucc)).add h0
      rw [add_zero] at hadd
      simpa [seq, min_eq_right hlt.le] using (tendsto_const_nhds (x := g.τ j.succ)).min hadd
    have hnorm_tend : Tendsto (fun n ↦ ‖z.pieces j (seq n)‖) atTop (𝓝 ‖z.pieces j ⟨s, hs⟩‖) :=
      ((z.pieces j).continuous.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr htend_val)).norm
    refine le_of_tendsto hnorm_tend (Eventually.of_forall fun n ↦ ?_)
    have hmem_n : (seq n).val ∈ g.subinterval j := by
      rw [g.subinterval_of_ne_zero hjne]
      have hpos : 0 < (g.τ j.succ - g.τ j.castSucc) / ((n : ℝ) + 1) :=
        div_pos (sub_pos.mpr hlt) (by positivity)
      exact ⟨lt_min hlt (by linarith), min_le_left _ _⟩
    rw [← z.eval_eq_piece_of_mem_subinterval hmem_n]
    exact le_ciSup hbdd ⟨(seq n).val, g.subinterval_subset_Icc j hmem_n⟩

/-- Pointwise extensionality on $[0, T]$: two elements of `ImpulsiveCont g E` agreeing everywhere on
$[0, T]$ are equal. -/
theorem ext_Icc {x y : ImpulsiveCont g E} (h : ∀ t ∈ Icc 0 g.T, x t = y t) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero, (x - y).norm_eq_iSup_Icc]
  let t0 : Icc (0 : ℝ) g.T := ⟨0, le_rfl, g.pos_T.le⟩
  let _ : Nonempty (Icc (0 : ℝ) g.T) := ⟨t0⟩
  have hzero : ∀ t : Icc (0 : ℝ) g.T, ‖(x - y) t.val‖ = 0 := fun t ↦ by simp [h t.val t.property]
  simp_rw [hzero, ciSup_const]

/-- Right-hand limit convergence $\lim_{t \to \tau_{j+1}^+} z(t) = z(\tau_{j+1}^+)$ at every
interior impulse node. -/
theorem tendsto_rightLim (z : ImpulsiveCont g E) (j : Fin m) :
    Tendsto z (𝓝[>] (g.node j)) (𝓝 (z.rightLim j)) := by
  let a : ℝ := g.node j
  let b : ℝ := g.τ j.succ.succ
  have hab : a < b := g.castSucc_lt_succ j.succ
  let clamp : ℝ → g.closedPiece j.succ := fun t ↦
    ⟨max a (min b t), ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl : Tendsto (fun t : ℝ ↦ z.pieces j.succ (clamp t)) (𝓝[>] a)
      (𝓝 (z.pieces j.succ (clamp a))) :=
    ((z.pieces j.succ).continuous.comp hclamp_cont).continuousAt.continuousWithinAt.tendsto
  have hcl_a : z.pieces j.succ (clamp a) = z.rightLim j := by
    rw [rightLim_def]; congr 1; ext; dsimp only [clamp]; rw [min_eq_right hab.le, max_self]
  rw [hcl_a] at hcl
  refine hcl.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  have hsub : t ∈ g.subinterval j.succ := by
    rw [g.subinterval_of_ne_zero (Fin.succ_ne_zero j)]; exact ⟨ht.1, ht.2.le⟩
  rw [z.eval_eq_piece_of_mem_subinterval hsub]
  congr 1; ext; dsimp only [clamp]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]

/-- Left-hand limit convergence $\lim_{t \to \tau_{j+1}^-} z(t) = z(\tau_{j+1})$ at every interior
impulse node. -/
theorem tendsto_leftLim (z : ImpulsiveCont g E) (j : Fin m) :
    Tendsto z (𝓝[<] (g.node j)) (𝓝 (z (g.node j))) := by
  have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
  let a : ℝ := g.τ j.castSucc.castSucc
  let b : ℝ := g.node j
  have hab : a < b := by
    dsimp only [a, b]; rw [ImpulseGrid.node_def, ← hsucc]; exact g.castSucc_lt_succ j.castSucc
  let clamp : ℝ → g.closedPiece j.castSucc := fun t ↦
    ⟨max a (min b t), by
      rw [ImpulseGrid.closedPiece_def, hsucc]
      exact ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl : Tendsto (fun t : ℝ ↦ z.pieces j.castSucc (clamp t)) (𝓝[<] b)
      (𝓝 (z.pieces j.castSucc (clamp b))) :=
    ((z.pieces j.castSucc).continuous.comp hclamp_cont).continuousAt.continuousWithinAt.tendsto
  have hcl_b : z.pieces j.castSucc (clamp b) = z (g.node j) := by
    rw [z.eval_node j]; congr 1; ext; dsimp only [clamp]; rw [min_self, max_eq_right hab.le]
  rw [hcl_b] at hcl
  refine hcl.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  have hsub : t ∈ g.subinterval j.castSucc := by
    by_cases hj : j.val = 0
    · have hj0 : j.castSucc = 0 := Fin.ext hj
      have h1 : j.succ.castSucc = 1 := by ext; simp [hj]
      rw [hj0, g.subinterval_zero]
      exact ⟨by simpa [a, hj0] using ht.1.le,
        by simpa [b, ImpulseGrid.node_def, h1] using ht.2.le⟩
    · rw [g.subinterval_of_ne_zero (fun h ↦ hj (by simpa using congrArg Fin.val h)), hsucc]
      exact ⟨ht.1, ht.2.le⟩
  rw [z.eval_eq_piece_of_mem_subinterval hsub]
  congr 1; ext; dsimp only [clamp]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]

/-- Every `z : ImpulsiveCont g E` is continuous on each partition subinterval `g.subinterval j`. -/
theorem continuousOn_subinterval (z : ImpulsiveCont g E) (j : Fin (m + 1)) :
    ContinuousOn z (g.subinterval j) := by
  let clamp : ℝ → g.closedPiece j := fun t ↦
    ⟨max (g.τ j.castSucc) (min (g.τ j.succ) t),
      ⟨le_max_left _ _, max_le (g.castSucc_lt_succ j).le (min_le_left _ _)⟩⟩
  have hf : Continuous fun t ↦ z.pieces j (clamp t) :=
    (z.pieces j).continuous.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  refine hf.continuousOn.congr fun t ht ↦ ?_
  have ht_cl := g.subinterval_subset_closedPiece j ht
  rw [z.eval_eq_piece_of_mem_subinterval ht]
  congr 1; ext; dsimp only [clamp]; rw [min_eq_right ht_cl.2, max_eq_right ht_cl.1]

/-- Subtracting the step sum of jumps $\sum_{\tau_{i+1} < t} \Delta z(\tau_{i+1})$ from any
`z : ImpulsiveCont g E` produces a function globally continuous on $[0, T]$. -/
theorem continuousOn_sub_sum_jump (z : ImpulsiveCont g E) :
    ContinuousOn
      (fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i)
      (Icc 0 g.T) := by
  let f : ℝ → E :=
    fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i
  have hpiece : ∀ j : Fin (m + 1), ContinuousOn f (g.closedPiece j) := by
    intro j
    let clamp : ℝ → g.closedPiece j := fun t ↦
      ⟨max (g.τ j.castSucc) (min (g.τ j.succ) t),
        ⟨le_max_left _ _, max_le (g.castSucc_lt_succ j).le (min_le_left _ _)⟩⟩
    let c : E := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), z.jump i
    have hcont : Continuous fun t ↦ z.pieces j (clamp t) - c :=
      ((z.pieces j).continuous.comp
        (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)).sub
        continuous_const
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    have hclamp_t : clamp t = ⟨t, ht⟩ := by
      ext; dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
    dsimp only
    rw [hclamp_t]
    by_cases hsub : t ∈ g.subinterval j
    · dsimp only [f, c]
      rw [z.eval_eq_piece_of_mem_subinterval hsub, g.filter_node_lt_eq_of_mem_subinterval hsub]
    · obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
        Fin.eq_succ_of_ne_zero fun h0 ↦ by
          subst h0; exact hsub (by simpa [ImpulseGrid.closedPiece_def] using ht)
      rw [g.subinterval_of_ne_zero (Fin.succ_ne_zero k)] at hsub
      have ht_eq : t = g.node k := by
        have hle : t ≤ g.τ k.succ.castSucc := by
          by_contra hlt; push Not at hlt; exact hsub ⟨hlt, ht.2⟩
        exact le_antisymm hle ht.1
      subst ht_eq
      have hright : z.pieces k.succ ⟨g.node k, ht⟩ = z.rightLim k := rfl
      have hfilt_node : Finset.univ.filter (fun i : Fin m ↦ g.node i < g.node k) =
          Finset.univ.filter (fun i : Fin m ↦ i.val < k.castSucc.val) :=
        g.filter_node_lt_eq_of_mem_subinterval (g.node_mem_subinterval k)
      have hset : Finset.univ.filter (fun i : Fin m ↦ i.val < k.succ.val) =
          insert k (Finset.univ.filter (fun i : Fin m ↦ i.val < k.castSucc.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < k.castSucc.val) := by simp
      dsimp only [f, c]
      rw [hright, hfilt_node, hset, Finset.sum_insert hnotmem, z.jump_def]; abel
  rw [← g.iUnion_closedPiece_eq_Icc]
  intro t _
  rw [ContinuousWithinAt, nhdsWithin_iUnion]
  refine tendsto_iSup.mpr fun j ↦ ?_
  by_cases htj : t ∈ g.closedPiece j
  · exact hpiece j t htj
  · have hbot : 𝓝[g.closedPiece j] t = ⊥ :=
      empty_mem_iff_bot.mp (by
        rw [← inter_compl_self (g.closedPiece j)]
        exact inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((g.isClosed_closedPiece j).isOpen_compl.mem_nhds htj)))
    simp [hbot]

/-- Every bundled element `z : ImpulsiveCont g E` satisfies `IsImpulsiveCont g z`. -/
theorem isImpulsiveCont (z : ImpulsiveCont g E) : IsImpulsiveCont g z :=
  ⟨z.continuousOn_subinterval, fun j ↦ ⟨z.rightLim j, z.tendsto_rightLim j⟩⟩

/-- Construct an `ImpulsiveCont g E` from any raw function $f : \mathbb{R} \to E$ satisfying
`IsImpulsiveCont g f`, agreeing with $f$ everywhere on $[0, T]$. -/
def ofRaw {f : ℝ → E} (hf : IsImpulsiveCont g f) : ImpulsiveCont g E where
  pieces j :=
    if hj : j.val = 0 then
      ⟨fun x ↦ f x.val, by
        have hcont : ContinuousOn f (g.closedPiece j) := by
          rw [(Fin.ext hj : j = 0)]; simpa [ImpulseGrid.closedPiece_def] using hf.1 0
        exact hcont.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
    else
      let i : Fin m := ⟨j.val - 1, by omega⟩
      let y : E := (hf.2 i).choose
      ⟨fun x ↦ if x.val = g.τ j.castSucc then y else f x.val, by
        have hjne : j ≠ 0 := fun h ↦ hj (by simp [h])
        have hi_eq : g.node i = g.τ j.castSucc := by
          rw [ImpulseGrid.node_def]; congr 1; ext; simp [i]; omega
        have hy_tend : Tendsto f (𝓝[>] (g.τ j.castSucc)) (𝓝 y) := by
          rw [← hi_eq]; exact (hf.2 i).choose_spec
        have hcont_sub : ContinuousOn f (Ioc (g.τ j.castSucc) (g.τ j.succ)) := by
          simpa [g.subinterval_of_ne_zero hjne] using hf.1 j
        rw [continuous_iff_continuousAt]
        intro ⟨x, hx⟩
        by_cases hxa : x = g.τ j.castSucc
        · rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ :=
            Metric.mem_nhdsWithin_iff.mp (hy_tend.eventually (Metric.ball_mem_nhds y hε))
          refine ⟨δ, hδ_pos, fun ⟨t, ht⟩ hdist ↦ ?_⟩
          by_cases hta : t = g.τ j.castSucc
          · simp [hta, hxa, hε]
          · simp only [hta, ↓reduceIte, hxa]
            exact hδ ⟨by simpa [hxa, Subtype.dist_eq] using hdist,
              lt_of_le_of_ne ht.1 (Ne.symm hta)⟩
        · have hxgt : g.τ j.castSucc < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
          have hcw : ContinuousWithinAt f (Ioc (g.τ j.castSucc) (g.τ j.succ)) x :=
            hcont_sub x ⟨hxgt, hx.2⟩
          have hopen : IsOpen {z : g.closedPiece j | g.τ j.castSucc < z.val} :=
            isOpen_lt continuous_const continuous_subtypeVal
          have htend_sub : Tendsto (fun z : g.closedPiece j ↦ z.val) (𝓝 ⟨x, hx⟩)
              (𝓝[Ioc (g.τ j.castSucc) (g.τ j.succ)] x) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              continuous_subtypeVal.continuousAt.tendsto ?_
            filter_upwards [hopen.mem_nhds hxgt] with z hz; exact ⟨hz, z.property.2⟩
          rw [ContinuousAt]; simp only [hxa, ↓reduceIte]
          refine (hcw.tendsto.comp htend_sub).congr' ?_
          filter_upwards [hopen.mem_nhds hxgt] with z hz; simp [ne_of_gt hz]⟩

/-- `ofRaw` agrees pointwise with the underlying function $f$ on $[0, T]$. -/
theorem ofRaw_apply {f : ℝ → E} (hf : IsImpulsiveCont g f) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    ofRaw hf t = f t := by
  have hsub := g.mem_subinterval_pieceIndex ht
  rw [(ofRaw hf).eval_eq_piece_of_mem_subinterval hsub]
  dsimp only [ofRaw]
  split_ifs with hj0
  · rfl
  · rw [g.subinterval_of_ne_zero (fun h ↦ hj0 (by simp [h]))] at hsub
    simp [ne_of_gt hsub.1]

/-- Construct an `ImpulsiveCont g E` from any function continuous on $[0, T]$. -/
def ofContinuousOn {f : ℝ → E} (hf : ContinuousOn f (Icc 0 g.T)) : ImpulsiveCont g E where
  pieces j := ⟨fun x ↦ f x.val,
    (hf.mono (g.closedPiece_subset_Icc j)).comp_continuous continuous_subtypeVal fun x ↦ x.property⟩

/-- `ofContinuousOn` agrees pointwise with $f$ on $[0, T]$. -/
theorem ofContinuousOn_apply {f : ℝ → E} (hf : ContinuousOn f (Icc 0 g.T))
    {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    ofContinuousOn hf t = f t := by
  rw [(ofContinuousOn hf).eval_eq_piece_of_mem_subinterval (g.mem_subinterval_pieceIndex ht)]; rfl

/-- Every function constructed via `ofContinuousOn` has zero jump at every impulse node. -/
@[simp] theorem jump_ofContinuousOn {f : ℝ → E} (hf : ContinuousOn f (Icc 0 g.T)) (j : Fin m) :
    (ofContinuousOn hf).jump j = 0 := by
  rw [jump_def, rightLim_def, ofContinuousOn_apply hf (Ioo_subset_Icc_self (g.node_mem_Ioo j))]
  simp [ofContinuousOn]

/-- Every `z : ImpulsiveCont g E` is `AEStronglyMeasurable` on $[0, T]$ with respect to any Borel
measure on $\mathbb{R}$. -/
theorem aestronglyMeasurable_Icc (z : ImpulsiveCont g E) {μ : Measure ℝ} :
    AEStronglyMeasurable z (μ.restrict (Icc 0 g.T)) := by
  rw [← g.iUnion_subinterval_eq_Icc]
  exact aestronglyMeasurable_iUnion_iff.mpr fun j ↦
    (z.continuousOn_subinterval j).aestronglyMeasurable (g.measurableSet_subinterval j)

/-- Every `z : ImpulsiveCont g E` is globally `AEStronglyMeasurable` on $\mathbb{R}$ with respect
to any Borel measure $\mu$. -/
theorem aestronglyMeasurable (z : ImpulsiveCont g E) {μ : Measure ℝ} :
    AEStronglyMeasurable z μ := by
  have hind : (z : ℝ → E) = (Icc 0 g.T).indicator z := by
    ext t
    by_cases ht : t ∈ Icc 0 g.T <;> simp [ht, z.eval_of_not_mem_Icc]
  rw [hind]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr z.aestronglyMeasurable_Icc

/-- Every `z : ImpulsiveCont g E` is `IntegrableOn` $[0, T]$. -/
theorem integrableOn_Icc (z : ImpulsiveCont g E) : IntegrableOn z (Icc 0 g.T) volume :=
  (integrableOn_const (C := ‖z‖) measure_Icc_lt_top.ne).mono' z.aestronglyMeasurable_Icc
    (Eventually.of_forall fun t ↦ z.norm_eval_le t)

/-- Every `z : ImpulsiveCont g E` is `IntervalIntegrable` on $[0, T]$. -/
theorem intervalIntegrable (z : ImpulsiveCont g E) : IntervalIntegrable z volume 0 g.T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le g.pos_T.le).mpr z.integrableOn_Icc

/-- Pointwise product pairing of `z : ImpulsiveCont g E` and `y : ImpulsiveCont g F` into
`ImpulsiveCont g (E × F)`. -/
def prod {F : Type*} [NormedAddCommGroup F] (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) :
    ImpulsiveCont g (E × F) where
  pieces j := (z.pieces j).prodMk (y.pieces j)

/-- Evaluation formula for `ImpulsiveCont.prod` at every $t \in \mathbb{R}$. -/
@[simp, grind =] theorem prod_apply {F : Type*} [NormedAddCommGroup F]
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) (t : ℝ) :
    z.prod y t = (z t, y t) := by
  by_cases ht : t ∈ Icc 0 g.T
  · have hsub := g.mem_subinterval_pieceIndex ht
    rw [(z.prod y).eval_eq_piece_of_mem_subinterval hsub,
      z.eval_eq_piece_of_mem_subinterval hsub, y.eval_eq_piece_of_mem_subinterval hsub]; rfl
  · ext <;> simp [eval_of_not_mem_Icc _ ht]

/-- Right-hand limit of `ImpulsiveCont.prod` at each impulse node. -/
@[simp] theorem rightLim_prod {F : Type*} [NormedAddCommGroup F]
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) (j : Fin m) :
    (z.prod y).rightLim j = (z.rightLim j, y.rightLim j) := rfl

/-- Jump of `ImpulsiveCont.prod` at each impulse node. -/
@[simp] theorem jump_prod {F : Type*} [NormedAddCommGroup F]
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) (j : Fin m) :
    (z.prod y).jump j = (z.jump j, y.jump j) := by
  rw [jump_def, rightLim_prod, prod_apply]; ext <;> rfl

/-- Composition of `z : ImpulsiveCont g E` with a jointly continuous map $\Phi : \mathbb{R} \to E
\to F$ remains in `ImpulsiveCont g F`. -/
def compContinuous {F : Type*} [NormedAddCommGroup F] (Φ : ℝ → E → F)
    (hΦ : Continuous (Function.uncurry Φ)) (z : ImpulsiveCont g E) : ImpulsiveCont g F where
  pieces j :=
    ⟨fun x ↦ Φ x.val (z.pieces j x),
      hΦ.comp (continuous_subtypeVal.prodMk (z.pieces j).continuous)⟩

/-- Evaluation formula for `compContinuous` on $[0, T]$. -/
theorem compContinuous_apply {F : Type*} [NormedAddCommGroup F] (Φ : ℝ → E → F)
    (hΦ : Continuous (Function.uncurry Φ)) (z : ImpulsiveCont g E)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    z.compContinuous Φ hΦ t = Φ t (z t) := by
  have hsub := g.mem_subinterval_pieceIndex ht
  rw [(z.compContinuous Φ hΦ).eval_eq_piece_of_mem_subinterval hsub,
    z.eval_eq_piece_of_mem_subinterval hsub]; rfl

/-- Binary composition of `z : ImpulsiveCont g E` and `y : ImpulsiveCont g F` with a map
$\Psi : \mathbb{R} \to E \to F \to G$ jointly continuous on $[0, T] \times E \times F$. -/
def compContinuous₂ {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (Ψ : ℝ → E → F → G)
    (hΨ : ContinuousOn (fun p : ℝ × E × F ↦ Ψ p.1 p.2.1 p.2.2) (Icc 0 g.T ×ˢ univ))
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) : ImpulsiveCont g G where
  pieces j :=
    ⟨fun x ↦ Ψ x.val (z.pieces j x) (y.pieces j x),
      hΨ.comp_continuous
        (continuous_subtypeVal.prodMk ((z.pieces j).continuous.prodMk (y.pieces j).continuous))
        fun x ↦ ⟨g.closedPiece_subset_Icc j x.property, trivial⟩⟩

/-- Evaluation formula for `compContinuous₂` on $[0, T]$. -/
theorem compContinuous₂_apply {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (Ψ : ℝ → E → F → G)
    (hΨ : ContinuousOn (fun p : ℝ × E × F ↦ Ψ p.1 p.2.1 p.2.2) (Icc 0 g.T ×ˢ univ))
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    compContinuous₂ Ψ hΨ z y t = Ψ t (z t) (y t) := by
  have hsub := g.mem_subinterval_pieceIndex ht
  rw [(compContinuous₂ Ψ hΨ z y).eval_eq_piece_of_mem_subinterval hsub,
    z.eval_eq_piece_of_mem_subinterval hsub, y.eval_eq_piece_of_mem_subinterval hsub]; rfl

/-- Composition of `z : ImpulsiveCont g E` with a map $\Phi : \mathbb{R} \to E \to F$ that is
continuous in $t$ on $[0, T]$ for each fixed $x \in E$ and uniformly Lipschitz in $x$ on $[0, T]$
remains in `ImpulsiveCont g F`. -/
def compOfContinuousOnLipschitz {F : Type*} [NormedAddCommGroup F] (Φ : ℝ → E → F) {L : ℝ}
    (hL : 0 ≤ L)
    (hΦ_t : ∀ x : E, ContinuousOn (fun t ↦ Φ t x) (Icc 0 g.T))
    (hΦ_lip : ∀ t ∈ Icc 0 g.T, ∀ x₁ x₂ : E, ‖Φ t x₁ - Φ t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (z : ImpulsiveCont g E) : ImpulsiveCont g F where
  pieces j :=
    ⟨fun x ↦ Φ x.val (z.pieces j x), by
      let w := z.pieces j
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont_t : Continuous fun x : g.closedPiece j ↦ Φ x.val (w x₀) :=
        ((hΦ_t (w x₀)).mono (g.closedPiece_subset_Icc j)).comp_continuous
          continuous_subtypeVal fun x ↦ x.property
      have h1 : ∀ᶠ x : g.closedPiece j in 𝓝 x₀, dist (Φ x.val (w x₀)) (Φ x₀.val (w x₀)) < ε / 2 :=
        hcont_t.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 : ∀ᶠ x : g.closedPiece j in 𝓝 x₀, L * dist (w x) (w x₀) < ε / 2 := by
        rcases hL.eq_or_lt with rfl | hLpos
        · exact Eventually.of_forall fun _ ↦ by simp [half_pos hε]
        · filter_upwards [w.continuous.continuousAt.eventually
              (Metric.ball_mem_nhds _ (div_pos (half_pos hε) hLpos))] with x hx
          exact (lt_div_iff₀' hLpos).mp hx
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
      refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
      obtain ⟨hx1, hx2⟩ := hδ hx
      have hlip : dist (Φ x.val (w x)) (Φ x.val (w x₀)) ≤ L * dist (w x) (w x₀) := by
        simpa [dist_eq_norm] using hΦ_lip x.val (g.closedPiece_subset_Icc j x.property) (w x) (w x₀)
      calc dist (Φ x.val (w x)) (Φ x₀.val (w x₀))
          ≤ dist (Φ x.val (w x)) (Φ x.val (w x₀)) + dist (Φ x.val (w x₀)) (Φ x₀.val (w x₀)) :=
            dist_triangle _ _ _
        _ ≤ L * dist (w x) (w x₀) + dist (Φ x.val (w x₀)) (Φ x₀.val (w x₀)) := by gcongr
        _ < ε / 2 + ε / 2 := add_lt_add hx2 hx1
        _ = ε := add_halves ε⟩

/-- Evaluation formula for `compOfContinuousOnLipschitz` on $[0, T]$. -/
theorem compOfContinuousOnLipschitz_apply {F : Type*} [NormedAddCommGroup F]
    (Φ : ℝ → E → F) {L : ℝ} (hL : 0 ≤ L)
    (hΦ_t : ∀ x : E, ContinuousOn (fun t ↦ Φ t x) (Icc 0 g.T))
    (hΦ_lip : ∀ t ∈ Icc 0 g.T, ∀ x₁ x₂ : E, ‖Φ t x₁ - Φ t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (z : ImpulsiveCont g E) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    z.compOfContinuousOnLipschitz Φ hL hΦ_t hΦ_lip t = Φ t (z t) := by
  have hsub := g.mem_subinterval_pieceIndex ht
  rw [(z.compOfContinuousOnLipschitz Φ hL hΦ_t hΦ_lip).eval_eq_piece_of_mem_subinterval hsub,
    z.eval_eq_piece_of_mem_subinterval hsub]; rfl

/-- Composition of `z : ImpulsiveCont g E` with a map $\Phi : \mathbb{R} \to E \to F$ that is
continuous in $t$ for each fixed $x \in E$ and uniformly Lipschitz in $x$ remains in
`ImpulsiveCont g F`. -/
def compOfLipschitz {F : Type*} [NormedAddCommGroup F] (Φ : ℝ → E → F) {L : ℝ≥0}
    (hΦ_t : ∀ x, Continuous fun t ↦ Φ t x)
    (hΦ_lip : ∀ t ∈ Icc 0 g.T, LipschitzWith L (Φ t))
    (z : ImpulsiveCont g E) : ImpulsiveCont g F :=
  z.compOfContinuousOnLipschitz Φ L.val_nonneg (fun x ↦ (hΦ_t x).continuousOn)
    (fun t ht x₁ x₂ ↦ by simpa [dist_eq_norm] using (hΦ_lip t ht).dist_le_mul x₁ x₂)

/-- Evaluation formula for `compOfLipschitz` on $[0, T]$. -/
theorem compOfLipschitz_apply {F : Type*} [NormedAddCommGroup F] (Φ : ℝ → E → F) {L : ℝ≥0}
    (hΦ_t : ∀ x, Continuous fun t ↦ Φ t x)
    (hΦ_lip : ∀ t ∈ Icc 0 g.T, LipschitzWith L (Φ t))
    (z : ImpulsiveCont g E) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    z.compOfLipschitz Φ hΦ_t hΦ_lip t = Φ t (z t) :=
  z.compOfContinuousOnLipschitz_apply Φ L.val_nonneg _ _ ht

/-- Binary Nemytskii composition `(z, y) ↦ (t ↦ Ψ t (z t) (y t))` on `ImpulsiveCont` for a map
$\Psi : \mathbb{R} \to E \to F \to G$ continuous in $t$ on $[0, T]$ for fixed $(x, y)$ and
uniformly Lipschitz in $(x, y)$ on $[0, T]$. -/
def compOfLipschitz₂ {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (Ψ : ℝ → E → F → G) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hΨ_t : ∀ (x : E) (y : F), ContinuousOn (fun t ↦ Ψ t x y) (Icc 0 g.T))
    (hΨ_lip : ∀ t ∈ Icc 0 g.T, ∀ (x₁ x₂ : E) (y₁ y₂ : F),
      ‖Ψ t x₁ y₁ - Ψ t x₂ y₂‖ ≤ L₁ * ‖x₁ - x₂‖ + L₂ * ‖y₁ - y₂‖)
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) : ImpulsiveCont g G :=
  (z.prod y).compOfContinuousOnLipschitz (fun t p ↦ Ψ t p.1 p.2) (add_nonneg hL₁ hL₂)
    (fun p ↦ hΨ_t p.1 p.2)
    (fun t ht p₁ p₂ ↦ by
      have h1 : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := norm_fst_le (p₁ - p₂)
      have h2 : ‖p₁.2 - p₂.2‖ ≤ ‖p₁ - p₂‖ := norm_snd_le (p₁ - p₂)
      calc ‖Ψ t p₁.1 p₁.2 - Ψ t p₂.1 p₂.2‖
          ≤ L₁ * ‖p₁.1 - p₂.1‖ + L₂ * ‖p₁.2 - p₂.2‖ := hΨ_lip t ht p₁.1 p₂.1 p₁.2 p₂.2
        _ ≤ L₁ * ‖p₁ - p₂‖ + L₂ * ‖p₁ - p₂‖ := by gcongr
        _ = (L₁ + L₂) * ‖p₁ - p₂‖ := (add_mul L₁ L₂ _).symm)

/-- Evaluation formula for `compOfLipschitz₂` on $[0, T]$. -/
theorem compOfLipschitz₂_apply {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (Ψ : ℝ → E → F → G) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hΨ_t : ∀ (x : E) (y : F), ContinuousOn (fun t ↦ Ψ t x y) (Icc 0 g.T))
    (hΨ_lip : ∀ t ∈ Icc 0 g.T, ∀ (x₁ x₂ : E) (y₁ y₂ : F),
      ‖Ψ t x₁ y₁ - Ψ t x₂ y₂‖ ≤ L₁ * ‖x₁ - x₂‖ + L₂ * ‖y₁ - y₂‖)
    (z : ImpulsiveCont g E) (y : ImpulsiveCont g F) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    compOfLipschitz₂ Ψ hL₁ hL₂ hΨ_t hΨ_lip z y t = Ψ t (z t) (y t) := by
  rw [compOfLipschitz₂, compOfContinuousOnLipschitz_apply _ _ _ _ _ ht, prod_apply]

/-- Adding finite impulse jumps $\sum_{\tau_{i+1} < t} c_i$ to a function $f$ continuous on
$[0, T]$ produces an element of `ImpulsiveCont g E` with jump `c j` at each node `g.node j`. -/
def addImpulses {f : ℝ → E} (hf : ContinuousOn f (Icc 0 g.T)) (c : Fin m → E) :
    ImpulsiveCont g E where
  pieces j :=
    ⟨fun x ↦ f x.val + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), c i,
      ((hf.mono (g.closedPiece_subset_Icc j)).comp_continuous continuous_subtypeVal
        fun x ↦ x.property).add continuous_const⟩

/-- Evaluation formula for `addImpulses` on $[0, T]$. -/
theorem addImpulses_apply {f : ℝ → E} (hf : ContinuousOn f (Icc 0 g.T)) (c : Fin m → E)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    addImpulses hf c t = f t + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), c i := by
  have hsub := g.mem_subinterval_pieceIndex ht
  rw [(addImpulses hf c).eval_eq_piece_of_mem_subinterval hsub,
    g.filter_node_lt_eq_of_mem_subinterval hsub]; rfl

/-- The jump of `addImpulses hf c` at each interior impulse node `g.node j` is exactly `c j`. -/
@[simp] theorem jump_addImpulses {f : ℝ → E} (hf : ContinuousOn f (Icc 0 g.T)) (c : Fin m → E)
    (j : Fin m) :
    (addImpulses hf c).jump j = c j := by
  rw [jump_def, rightLim_def, eval_node]
  change (f (g.node j) + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.succ.val), c i) -
      (f (g.node j) + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.castSucc.val), c i) = c j
  have hset : Finset.univ.filter (fun i : Fin m ↦ i.val < j.succ.val) =
      insert j (Finset.univ.filter (fun i : Fin m ↦ i.val < j.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < j.castSucc.val) := by simp
  rw [hset, Finset.sum_insert hnotmem]; abel

end NormedGroup

section NormedSpace

variable {m : ℕ} {g : ImpulseGrid m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instSMulReal : SMul ℝ (ImpulsiveCont g E) := ⟨fun r x ↦ ⟨r • x.pieces⟩⟩

@[simp] lemma pieces_smul (r : ℝ) (x : ImpulsiveCont g E) : (r • x).pieces = r • x.pieces := rfl

instance instNormedSpace : NormedSpace ℝ (ImpulsiveCont g E) where
  one_smul x := ImpulsiveCont.ext (one_smul ℝ x.pieces)
  mul_smul r s x := ImpulsiveCont.ext (mul_smul r s x.pieces)
  smul_zero r := ImpulsiveCont.ext (smul_zero r)
  smul_add r x y := ImpulsiveCont.ext (smul_add r x.pieces y.pieces)
  add_smul r s x := ImpulsiveCont.ext (add_smul r s x.pieces)
  zero_smul x := ImpulsiveCont.ext (zero_smul ℝ x.pieces)
  norm_smul_le r x := by simpa only [← norm_pieces, pieces_smul] using norm_smul_le r x.pieces

@[simp] theorem smul_apply (r : ℝ) (x : ImpulsiveCont g E) (t : ℝ) :
    ((r • x : ImpulsiveCont g E) : ℝ → E) t = r • x t := by
  by_cases h : t ∈ Icc 0 g.T
  · have hsub := g.mem_subinterval_pieceIndex h
    rw [(r • x).eval_eq_piece_of_mem_subinterval hsub, x.eval_eq_piece_of_mem_subinterval hsub]; rfl
  · simp [eval_of_not_mem_Icc _ h]

/-- Bundled linear isometric equivalence between `ImpulsiveCont g E` and the finite product of
continuous-map Banach spaces $\prod_{j = 0}^m C([\tau_j, \tau_{j+1}], E)$. -/
def toPiecesLinearIsometryEquiv :
    ImpulsiveCont g E ≃ₗᵢ[ℝ] ∀ j : Fin (m + 1), C(g.closedPiece j, E) where
  toFun z := z.pieces
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := z.norm_pieces

@[simp] theorem toPiecesLinearIsometryEquiv_apply (z : ImpulsiveCont g E) :
    toPiecesLinearIsometryEquiv z = z.pieces := by rfl

@[simp] theorem toPiecesLinearIsometryEquiv_symm_apply
    (p : ∀ j : Fin (m + 1), C(g.closedPiece j, E)) :
    (toPiecesLinearIsometryEquiv.symm p).pieces = p := by rfl

end NormedSpace

end ImpulsiveCont

end MeasureTheory

end
