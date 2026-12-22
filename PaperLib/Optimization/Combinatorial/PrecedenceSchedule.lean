module

public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Optimization.Scheduling.CapacityWorkload
public import PaperLib.Optimization.Scheduling.ParallelServer

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Precedence-Constrained Parallel Scheduling on Rooted In-Tree Digraphs

Foundational theory for non-preemptive identical-machine precedence-constrained scheduling
($P_m \mid \mathrm{prec} \mid C_{\max}$ and $P_m \mid \mathrm{intree} \mid C_{\max}$) over
arbitrary (universe-polymorphic) job index types `ι`, bridging `Digraph` (`InTree`, `OutForest`)
and `Scheduling` (`ParallelServer`, `CapacityWorkload`):

1. **Precedence feasibility and path monotonicity**: `Scheduling.RespectsPrecedence` over an
   arbitrary ordered additive monoid `R`, transitive completion-time propagation along directed
   paths (`reflTransGen_le`, `transGen_add_le`, `transGen_lt_of_pos`), and floor rounding
   (`RespectsPrecedence.floor`) preserving feasibility from `ℝ` to `ℕ`.
2. **Machine availability and makespan conservation**: `Scheduling.machineAvailability`
   ($\alpha_k = \max_{j : \sigma(j) = k} (S_j + d_j)$, defaulting to $0$ on idle machines),
   vanishing on idle machines, upper bounds by makespan, and equality
   $\max_k \alpha_k = \max_j (S_j + d_j)$.
3. **Rooted sink makespan lower bound ($P_m \mid \mathrm{prec}, r\text{-sink} \mid C_{\max}$)**:
   whenever every job reaches a common root task $r$, the remaining $m - 1$ machines cannot execute
   during the final job $r$, yielding $\sum_u d_u + (m - 1) d_r \le m C_{\max}$
   (`Scheduling.sum_procTime_add_root_le_mul_makespan`) and strict sub-linear scaling
   $\frac{1}{m} \sum_u d_u < C_{\max}$ for $m > 1$ and $d_r > 0$.
4. **Antichain width and strict in-tree machine-count bound**: active-set antichain property
   (`Scheduling.isAntichain_activeSet_of_respectsPrecedence`), cumulative capacity and parallel-slot
   machine coloring bounded by maximum antichain size (`Scheduling.exists_mach_le_antichain_card`),
   strict rooted in-tree converse out-forest duality
   (`Digraph.IsStrictRootedInTree.isOutForest_reverse`,
   `Digraph.IsStrictRootedInTree.antichain_card_le_card_leaves`), and sufficiency of leaf-count
   many machines for any precedence-valid timing
   (`Scheduling.exists_mach_le_card_leaves_of_isStrictRootedInTree`).

## Main declarations

- `Scheduling.RespectsPrecedence`, `Scheduling.respectsPrecedence_def`,
  `Scheduling.respectsPrecedence_iff`, `Scheduling.RespectsPrecedence.bot`,
  `Scheduling.RespectsPrecedence.anti`, `Scheduling.RespectsPrecedence.reflTransGen_le`,
  `Scheduling.RespectsPrecedence.transGen_add_le`,
  `Scheduling.RespectsPrecedence.transGen_lt_of_pos`, `Scheduling.RespectsPrecedence.floor`,
  `Scheduling.IsParallelSchedule.floor`.
- `Scheduling.machineAvailability`, `Scheduling.machineAvailability_def`,
  `Scheduling.machineAvailability_eq_zero_of_idle`,
  `Scheduling.completionTime_le_machineAvailability`, `Scheduling.machineAvailability_le_makespan`,
  `Scheduling.sup_machineAvailability_eq_makespan`.
- `Scheduling.sum_procTime_add_root_le_mul_makespan`, `Scheduling.sum_procTime_lt_mul_makespan`,
  `Scheduling.one_div_mul_sum_procTime_lt_makespan`.
- `Scheduling.isAntichain_activeSet_of_respectsPrecedence`,
  `Scheduling.respectsCapacity_of_antichain_card_le`, `Scheduling.exists_mach_le_antichain_card`,
  `Digraph.IsStrictRootedInTree.isOutForest_reverse`, `Digraph.isAntichain_reverse_iff`,
  `Digraph.IsStrictRootedInTree.leafCount_reverse_pos`, `Digraph.leafCount_reverse_eq_card_leaves`,
  `Digraph.IsStrictRootedInTree.antichain_card_le_leafCount_reverse`,
  `Digraph.IsStrictRootedInTree.antichain_card_le_card_leaves`,
  `Scheduling.exists_mach_le_card_leaves_of_isStrictRootedInTree`,
  `Scheduling.exists_mach_le_card_inTreeLeaves`.
-/

public section

open Finset Relation

namespace Scheduling

/-! ### Precedence Constraints and Path Propagation -/

section Precedence

variable {ι R : Type*}

/-- A start-time assignment `S` with processing durations `d` respects precedence constraints `D`
when every directed dependency arc `D.Adj u v` enforces `S u + d u ≤ S v`. -/
@[expose] def RespectsPrecedence [Add R] [LE R] (D : Digraph ι) (d S : ι → R) : Prop :=
  ∀ ⦃u v : ι⦄, D.Adj u v → S u + d u ≤ S v

/-- Definitional unfolding of `Scheduling.RespectsPrecedence`. -/
lemma respectsPrecedence_def [Add R] [LE R] (D : Digraph ι) (d S : ι → R) :
    RespectsPrecedence D d S = (∀ ⦃u v : ι⦄, D.Adj u v → S u + d u ≤ S v) := rfl

/-- Characterization of `Scheduling.RespectsPrecedence`. -/
lemma respectsPrecedence_iff [Add R] [LE R] {D : Digraph ι} {d S : ι → R} :
    RespectsPrecedence D d S ↔ ∀ ⦃u v : ι⦄, D.Adj u v → S u + d u ≤ S v := .rfl

/-- Every start-time vector trivially respects the empty precedence digraph `⊥`. -/
theorem RespectsPrecedence.bot [Add R] [LE R] (d S : ι → R) :
    RespectsPrecedence (⊥ : Digraph ι) d S :=
  fun _ _ h ↦ h.elim

/-- Weakening precedence arcs preserves `Scheduling.RespectsPrecedence`. -/
theorem RespectsPrecedence.anti [Add R] [LE R] {D₁ D₂ : Digraph ι} (hle : D₁ ≤ D₂) {d S : ι → R}
    (h : RespectsPrecedence D₂ d S) : RespectsPrecedence D₁ d S :=
  fun _ _ huv ↦ h (hle huv)

/-- Transitive start-time monotonicity along directed paths under nonnegative durations. -/
theorem RespectsPrecedence.reflTransGen_le [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {D : Digraph ι} {d S : ι → R} (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u)
    {u v : ι} (huv : ReflTransGen D.Adj u v) : S u ≤ S v := by
  induction huv with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    have hstep : S x ≤ S y := le_trans (le_add_of_nonneg_right (hd x)) (hprec hxy)
    exact ih.trans hstep

/-- Transitive completion-before-start propagation along non-empty directed paths under
nonnegative durations. -/
theorem RespectsPrecedence.transGen_add_le [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {D : Digraph ι} {d S : ι → R} (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u)
    {u v : ι} (huv : TransGen D.Adj u v) : S u + d u ≤ S v := by
  obtain ⟨w, huw, hwr⟩ := TransGen.head'_iff.mp huv
  exact (hprec huw).trans (hprec.reflTransGen_le hd hwr)

/-- Strict start-time separation along non-empty directed paths when durations are strictly
positive. -/
theorem RespectsPrecedence.transGen_lt_of_pos [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {D : Digraph ι} {d S : ι → R}
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 < d u) {u v : ι}
    (huv : TransGen D.Adj u v) : S u < S v :=
  (lt_add_of_pos_right (S u) (hd u)).trans_le (hprec.transGen_add_le (fun w ↦ (hd w).le) huv)

/-- Floor rounding preserves precedence feasibility for integer-duration schedules with
nonnegative real start times. -/
theorem RespectsPrecedence.floor {D : Digraph ι} {d : ι → ℕ} {S : ι → ℝ}
    (hS : ∀ u, 0 ≤ S u) (hprec : RespectsPrecedence D (fun u ↦ (d u : ℝ)) S) :
    RespectsPrecedence D (fun u ↦ (d u : ℝ)) (fun u ↦ (⌊S u⌋₊ : ℝ)) := by
  intro u v huv
  have hreal : S u + (d u : ℝ) ≤ S v := hprec huv
  have hnat : ⌊S u⌋₊ + d u ≤ ⌊S v⌋₊ :=
    Nat.le_floor (by push_cast; linarith [Nat.floor_le (hS u)])
  change ((⌊S u⌋₊ : ℝ) + (d u : ℝ)) ≤ (⌊S v⌋₊ : ℝ)
  exact_mod_cast hnat

/-- Floor rounding preserves non-preemptive `m`-machine parallel schedule feasibility when
durations are natural numbers. -/
theorem IsParallelSchedule.floor {m : ℕ} {d : ι → ℕ} {S : ι → ℝ} {mach : ι → Fin m}
    (hsched : IsParallelSchedule (fun i ↦ (d i : ℝ)) S mach) :
    IsParallelSchedule (fun i ↦ (d i : ℝ)) (fun i ↦ (⌊S i⌋₊ : ℝ)) mach := by
  refine ⟨fun i ↦ Nat.cast_nonneg _, fun i j hij hmach ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (d i) with hdi | hdi
  · simp [hdi]
  rcases Nat.eq_zero_or_pos (d j) with hdj | hdj
  · simp [hdj]
  have hdi_r : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hdi
  have hdj_r : (0 : ℝ) < (d j : ℝ) := by exact_mod_cast hdj
  have hdisj := (disjoint_Ico_iff hdi_r hdj_r).mp (hsched.2 i j hij hmach)
  rw [disjoint_Ico_iff hdi_r hdj_r]
  rcases hdisj with h | h
  · left
    have hnat : ⌊S i⌋₊ + d i ≤ ⌊S j⌋₊ :=
      Nat.le_floor (by push_cast; linarith [Nat.floor_le (hsched.1 i)])
    change ((⌊S i⌋₊ : ℝ) + (d i : ℝ)) ≤ (⌊S j⌋₊ : ℝ)
    exact_mod_cast hnat
  · right
    have hnat : ⌊S j⌋₊ + d j ≤ ⌊S i⌋₊ :=
      Nat.le_floor (by push_cast; linarith [Nat.floor_le (hsched.1 j)])
    change ((⌊S j⌋₊ : ℝ) + (d j : ℝ)) ≤ (⌊S i⌋₊ : ℝ)
    exact_mod_cast hnat

end Precedence

/-! ### Machine Availability and Makespan Identity -/

section MachineAvailability

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- Availability time $\alpha_k = \max_{j : \sigma(j) = k} (S_j + d_j)$ of machine `k : Fin m`,
defaulting to `0` when no job is assigned to machine `k`. -/
@[expose] noncomputable def machineAvailability (d S : ι → ℝ) (mach : ι → Fin m) (k : Fin m) : ℝ :=
  if h : (Finset.univ.filter (fun j : ι ↦ mach j = k)).Nonempty then
    (Finset.univ.filter (fun j : ι ↦ mach j = k)).sup' h (fun j ↦ S j + d j)
  else
    0

/-- Definitional unfolding of `Scheduling.machineAvailability`. -/
lemma machineAvailability_def (d S : ι → ℝ) (mach : ι → Fin m) (k : Fin m) :
    machineAvailability d S mach k =
      if h : (Finset.univ.filter (fun j : ι ↦ mach j = k)).Nonempty then
        (Finset.univ.filter (fun j : ι ↦ mach j = k)).sup' h (fun j ↦ S j + d j)
      else
        0 := rfl

/-- An idle machine (assigned no jobs) has availability `0`. -/
theorem machineAvailability_eq_zero_of_idle {d S : ι → ℝ} {mach : ι → Fin m} {k : Fin m}
    (hidle : ∀ j : ι, mach j ≠ k) :
    machineAvailability d S mach k = 0 := by
  unfold machineAvailability
  have hnot : ¬ (Finset.univ.filter (fun j : ι ↦ mach j = k)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, not_not, Finset.filter_eq_empty_iff]
    intro j _
    exact hidle j
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Every job `j` completes no later than the availability of its assigned machine `mach j`. -/
theorem completionTime_le_machineAvailability (d S : ι → ℝ) (mach : ι → Fin m) (j : ι) :
    S j + d j ≤ machineAvailability d S mach (mach j) := by
  unfold machineAvailability
  have hmem : j ∈ Finset.univ.filter (fun x : ι ↦ mach x = mach j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
  have hne : (Finset.univ.filter (fun x : ι ↦ mach x = mach j)).Nonempty := ⟨j, hmem⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun x ↦ S x + d x) hmem

/-- Every machine's availability is bounded above by any feasible parallel makespan `C`. -/
theorem machineAvailability_le_makespan {d S : ι → ℝ} {mach : ι → Fin m} {C : ℝ}
    (hmake : MeetsParallelMakespan d S C) (k : Fin m) :
    machineAvailability d S mach k ≤ C := by
  unfold machineAvailability
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun j _ ↦ hmake.2 j
  · exact hmake.1

/-- On a nonempty job set with nonnegative completion times, the maximum machine availability across
all `m` machines equals the makespan `max_j (S_j + d_j)`. -/
theorem sup_machineAvailability_eq_makespan [Nonempty ι] {d S : ι → ℝ} (mach : ι → Fin m)
    (hnonneg : ∀ j : ι, 0 ≤ S j + d j) :
    (Finset.univ : Finset (Fin m)).sup' ⟨mach (Classical.arbitrary ι), Finset.mem_univ _⟩
        (machineAvailability d S mach) =
      (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun j ↦ S j + d j) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le ⟨mach (Classical.arbitrary ι), Finset.mem_univ _⟩ _ fun k _ ↦ ?_
    unfold machineAvailability
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun x ↦ S x + d x) (Finset.mem_univ j)
    · obtain ⟨j₀⟩ := ‹Nonempty ι›
      exact (hnonneg j₀).trans (Finset.le_sup' (fun x ↦ S x + d x) (Finset.mem_univ j₀))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    exact (completionTime_le_machineAvailability d S mach j).trans
      (Finset.le_sup' (machineAvailability d S mach) (Finset.mem_univ (mach j)))

end MachineAvailability

/-! ### Rooted Sink Makespan Lower Bound -/

section RootedSinkBound

variable {ι : Type*} [Fintype ι] {m : ℕ}

private lemma sum_nonRoot_le_mul_startTime_root [DecidableEq ι] {D : Digraph ι} {d S : ι → ℝ}
    {mach : ι → Fin m} {r : ι} (hsched : IsParallelSchedule d S mach)
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u)
    (hreach : ∀ u, ReflTransGen D.Adj u r) :
    ∑ u ∈ Finset.univ.erase r, d u ≤ (m : ℝ) * S r := by
  have hsub : ∀ k : Fin m,
      ∑ u ∈ (Finset.univ.erase r).filter (fun u ↦ mach u = k), d u ≤ S r := by
    intro k
    let Ak : Finset ι := (Finset.univ.erase r).filter (fun u ↦ mach u = k)
    have hdisj : (Ak : Set ι).PairwiseDisjoint (fun u ↦ Set.Ico (S u) (S u + d u)) := by
      intro u hu v hv huv
      have hu' : mach u = k := (Finset.mem_filter.mp hu).2
      have hv' : mach v = k := (Finset.mem_filter.mp hv).2
      exact hsched.2 u v huv (hu'.trans hv'.symm)
    have hSr_le : ∀ u ∈ Ak, S u + d u ≤ S r := by
      intro u hu
      have hur : u ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
      have htr : TransGen D.Adj u r := by
        cases hreach u with
        | refl => exact (hur rfl).elim
        | tail hxw hwr => exact TransGen.tail' hxw hwr
      exact hprec.transGen_add_le hd htr
    exact sum_le_of_pairwiseDisjoint_Ico Ak (hsched.1 r)
      (fun u _ ↦ hsched.1 u) (fun u _ ↦ hd u) hSr_le hdisj
  calc
    ∑ u ∈ Finset.univ.erase r, d u
      = ∑ k : Fin m, ∑ u ∈ (Finset.univ.erase r).filter (fun u ↦ mach u = k), d u := by
          symm
          exact Finset.sum_fiberwise (Finset.univ.erase r) mach d
    _ ≤ ∑ _k : Fin m, S r := Finset.sum_le_sum fun k _ ↦ hsub k
    _ = (m : ℝ) * S r := by simp [Finset.sum_const]

/-- **Rooted Sink Makespan Bound**: if every job reaches a common root task `r` in the precedence
digraph `D`, then in any non-preemptive `m`-machine parallel schedule respecting `D` and meeting
makespan `C`, the other `m - 1` machines cannot contribute during the final job `r`, forcing
$\sum_u d_u + (m - 1) d_r \le m C$. -/
theorem sum_procTime_add_root_le_mul_makespan {D : Digraph ι} {d S : ι → ℝ}
    {mach : ι → Fin m} {r : ι} {C : ℝ}
    (hsched : IsParallelSchedule d S mach) (hmake : MeetsParallelMakespan d S C)
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u)
    (hreach : ∀ u, ReflTransGen D.Adj u r) :
    ∑ u : ι, d u + ((m : ℝ) - 1) * d r ≤ (m : ℝ) * C := by
  classical
  have hm_pos : 0 < m := Fin.pos_iff_nonempty.mpr ⟨mach r⟩
  have hnonRoot := sum_nonRoot_le_mul_startTime_root hsched hprec hd hreach
  have hsplit : ∑ u ∈ Finset.univ.erase r, d u + d r = ∑ u : ι, d u :=
    Finset.sum_erase_add Finset.univ d (Finset.mem_univ r)
  have hroot_end : S r + d r ≤ C := hmake.2 r
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Strict sub-linear speedup bound under positive root duration and `m > 1` machines:
$\sum_u d_u < m C$. -/
theorem sum_procTime_lt_mul_makespan {D : Digraph ι} {d S : ι → ℝ}
    {mach : ι → Fin m} {r : ι} {C : ℝ}
    (hm : 1 < m) (hsched : IsParallelSchedule d S mach) (hmake : MeetsParallelMakespan d S C)
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u) (hr : 0 < d r)
    (hreach : ∀ u, ReflTransGen D.Adj u r) :
    ∑ u : ι, d u < (m : ℝ) * C := by
  have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle := sum_procTime_add_root_le_mul_makespan hsched hmake hprec hd hreach
  nlinarith

/-- Division form of the strict sub-linear speedup bound: $\frac{1}{m} \sum_u d_u < C$ whenever
`1 < m` and `0 < d r`. -/
theorem one_div_mul_sum_procTime_lt_makespan {D : Digraph ι} {d S : ι → ℝ}
    {mach : ι → Fin m} {r : ι} {C : ℝ}
    (hm : 1 < m) (hsched : IsParallelSchedule d S mach) (hmake : MeetsParallelMakespan d S C)
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u) (hr : 0 < d r)
    (hreach : ∀ u, ReflTransGen D.Adj u r) :
    (1 / (m : ℝ)) * ∑ u : ι, d u < C := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [one_div_mul_eq_div, div_lt_iff₀' hm_pos]
  exact sum_procTime_lt_mul_makespan hm hsched hmake hprec hd hr hreach

end RootedSinkBound

/-! ### Antichain Width and Strict In-Tree Machine-Count Bounds -/

section AntichainColoring

variable {ι R : Type*}

/-- Under precedence feasibility and nonnegative durations, all jobs active at any instant `t`
form a directed reachability antichain `D.IsAntichain (activeSet A S d t : Set ι)`. -/
theorem isAntichain_activeSet_of_respectsPrecedence [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {D : Digraph ι} {A : Finset ι} {S d : ι → R}
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u) (t : R) :
    D.IsAntichain (activeSet A S d t : Set ι) := by
  intro u hu v hv huv hreach
  simp only [Finset.mem_coe, mem_activeSet_iff] at hu hv
  have htr : TransGen D.Adj u v := by
    cases hreach with
    | refl => exact (huv rfl).elim
    | tail hxw hwr => exact TransGen.tail' hxw hwr
  have hle : S u + d u ≤ S v := hprec.transGen_add_le hd htr
  exact not_lt_of_ge (hv.2.1.trans' (hle.trans' hu.2.2.le)) (hu.2.2.trans_le (hle.trans hv.2.1))

/-- If every reachability antichain in `A` has cardinality at most `c`, then any
nonnegative-duration start-time assignment respecting precedence `D` respects cumulative capacity
`c` on `A`. -/
theorem respectsCapacity_of_antichain_card_le [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {D : Digraph ι} {A : Finset ι} {S d : ι → R} {c : ℕ}
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u)
    (hcard : ∀ Q : Finset ι, Q ⊆ A → D.IsAntichain (Q : Set ι) → Q.card ≤ c) :
    RespectsCapacity A S d c := fun t ↦ by
  rw [activeLoad_def]
  exact hcard (activeSet A S d t) (activeSet_subset A S d t)
    (isAntichain_activeSet_of_respectsPrecedence hprec hd t)

/-- If every reachability antichain of `D` has cardinality at most `c > 0`, then any nonnegative
precedence-respecting start-time vector `S` can be colored across `c` identical parallel
machines. -/
theorem exists_mach_le_antichain_card [Finite ι] {D : Digraph ι} {d S : ι → ℝ} {c : ℕ}
    (hc : 0 < c) (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u) (hS : ∀ u, 0 ≤ S u)
    (hcard : ∀ Q : Finset ι, D.IsAntichain (Q : Set ι) → Q.card ≤ c) :
    ∃ mach : ι → Fin c, IsParallelSchedule d S mach := by
  let _ := Fintype.ofFinite ι
  have hcap : RespectsCapacity (Finset.univ : Finset ι) S d c :=
    respectsCapacity_of_antichain_card_le hprec hd fun Q _ hQ ↦ hcard Q hQ
  obtain ⟨slot, hslot⟩ := exists_slotAssign_of_respectsCapacity hc hcap
  refine ⟨slot, hS, fun i j hij hEq ↦ ?_⟩
  simpa [execInterval_def] using hslot i (Finset.mem_univ i) j (Finset.mem_univ j) hij hEq

end AntichainColoring

end Scheduling

namespace Digraph

section InTreeDuality

variable {V : Type*}

/-- The converse digraph `D.reverse` of any strict rooted in-tree is an out-forest. -/
theorem IsStrictRootedInTree.isOutForest_reverse {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.reverse.IsOutForest :=
  ⟨h.isAcyclic.reverse, fun _ _ _ h₁ h₂ ↦ h.eq_of_adj_left h₁ h₂⟩

/-- Directed reachability antichains are invariant under arc reversal. -/
@[simp] theorem isAntichain_reverse_iff (D : Digraph V) (A : Set V) :
    D.reverse.IsAntichain A ↔ D.IsAntichain A := by
  simp only [isAntichain_iff, reflTransGen_reverse_iff]
  constructor
  · intro h u hu v hv huv hvu
    exact h hv hu huv.symm hvu
  · intro h u hu v hv huv hvu
    exact h hv hu huv.symm hvu

/-- On a finite vertex type, the converse of a strict rooted in-tree has at least one leaf (a
source of `D`). -/
theorem IsStrictRootedInTree.leafCount_reverse_pos [Finite V] {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : 0 < D.reverse.leafCount := by
  obtain ⟨s, hs, -⟩ := h.isAcyclic.exists_isSource_reflTransGen r
  rw [leafCount_def]
  exact (Set.ncard_pos (s := D.reverse.leafSet)).mpr
    ⟨s, mem_leafSet_iff.mpr (isSink_reverse_iff.mpr hs)⟩

/-- On a `Fintype`, `D.reverse.leafCount` equals the cardinality of the finset of in-tree leaves of
`D`. -/
theorem leafCount_reverse_eq_card_leaves [Fintype V] (D : Digraph V)
    [DecidablePred D.IsInTreeLeaf] :
    D.reverse.leafCount = (Finset.univ.filter D.IsInTreeLeaf).card := by
  rw [leafCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [mem_leafSet_iff, isSink_reverse_iff, isInTreeLeaf_iff_isSource]

/-- In a finite strict rooted in-tree, every reachability antichain has cardinality at most
`D.reverse.leafCount`. -/
theorem IsStrictRootedInTree.antichain_card_le_leafCount_reverse [Finite V] {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) {Q : Finset V} (hQ : D.IsAntichain (Q : Set V)) :
    Q.card ≤ D.reverse.leafCount :=
  h.isOutForest_reverse.card_le_leafCount_of_isAntichain ((isAntichain_reverse_iff D _).mpr hQ)

/-- In a strict rooted in-tree on a `Fintype`, every reachability antichain has cardinality at most
the number of in-tree leaves of `D`. -/
theorem IsStrictRootedInTree.antichain_card_le_card_leaves [Fintype V] {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) [DecidablePred D.IsInTreeLeaf] {Q : Finset V}
    (hQ : D.IsAntichain (Q : Set V)) :
    Q.card ≤ (Finset.univ.filter D.IsInTreeLeaf).card := by
  rw [← leafCount_reverse_eq_card_leaves D]
  exact h.antichain_card_le_leafCount_reverse hQ

end InTreeDuality

end Digraph

namespace Scheduling

section InTreeColoring

/-- **Strict In-Tree Leaf Machine-Count Bound**: for any strict rooted in-tree `D` at `r` and any
nonnegative precedence-valid start-time vector `S`, `c` machines suffice to form a valid parallel
schedule whenever `D.reverse.leafCount ≤ c`. -/
theorem exists_mach_le_card_leaves_of_isStrictRootedInTree {ι : Type*} [Finite ι] {D : Digraph ι}
    {r : ι} (hT : D.IsStrictRootedInTree r) {d S : ι → ℝ} {c : ℕ}
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u) (hS : ∀ u, 0 ≤ S u)
    (hc : D.reverse.leafCount ≤ c) :
    ∃ mach : ι → Fin c, IsParallelSchedule d S mach :=
  exists_mach_le_antichain_card (hT.leafCount_reverse_pos.trans_le hc) hprec hd hS
    fun _ hQ ↦ (hT.antichain_card_le_leafCount_reverse hQ).trans hc

/-- Finset-leaf formulation of `exists_mach_le_card_leaves_of_isStrictRootedInTree`: whenever the
number of in-tree leaves of `D` is at most `c`, any nonnegative precedence-valid start-time vector
admits a non-preemptive `c`-machine parallel schedule. -/
theorem exists_mach_le_card_inTreeLeaves {ι : Type*} [Fintype ι] {D : Digraph ι} {r : ι}
    (hT : D.IsStrictRootedInTree r) [DecidablePred D.IsInTreeLeaf] {d S : ι → ℝ} {c : ℕ}
    (hprec : RespectsPrecedence D d S) (hd : ∀ u, 0 ≤ d u) (hS : ∀ u, 0 ≤ S u)
    (hc : (Finset.univ.filter D.IsInTreeLeaf).card ≤ c) :
    ∃ mach : ι → Fin c, IsParallelSchedule d S mach :=
  exists_mach_le_card_leaves_of_isStrictRootedInTree hT hprec hd hS
    (by rwa [Digraph.leafCount_reverse_eq_card_leaves])

end InTreeColoring

end Scheduling
