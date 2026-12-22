module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Dynamics.FixedPoint.BooleanNetwork.Basic

/-!
# Update Schedules, Block-Parallel Modes, and Anteriority Partial Orders

This module develops the theory of update schedules for Boolean networks on arbitrary and finite
node types `V`:

1. **Periodic and fair schedules**: `PaperLib.Dynamics.PeriodicSchedule`, period
   `PaperLib.Dynamics.PeriodicSchedule.period`, ordered global transition
   `PaperLib.Dynamics.PeriodicSchedule.globalTransition`, transition digraph
   `PaperLib.Dynamics.PeriodicSchedule.transitionDigraph`, guarded step trajectory
   `PaperLib.Dynamics.PeriodicSchedule.completeTrajectory`, fairness
   `PaperLib.Dynamics.PeriodicSchedule.IsFair`, empty schedule `PaperLib.Dynamics.emptySchedule`,
   strong ergodicity `PaperLib.Dynamics.IsStrongErgodic`, and the characterization
   `PaperLib.Dynamics.isFair_iff_isStrongErgodic`.
2. **Block-sequential, parallel, and sequential schedules**:
   `PaperLib.Dynamics.PeriodicSchedule.IsBlockSequential`, unique block-index map
   `PaperLib.Dynamics.PeriodicSchedule.blockIdx`, the parallel schedule
   `PaperLib.Dynamics.parallelSchedule`, sequential schedules
   `PaperLib.Dynamics.PeriodicSchedule.IsSequential` and `PaperLib.Dynamics.sequentialSchedule`,
   the equivalence `PaperLib.Dynamics.sequentialScheduleEquiv`, `Fintype` instance
   `PaperLib.Dynamics.instFintypeSubtypeIsSequential`, and the factorial count
   `PaperLib.Dynamics.card_isSequential_eq_factorial`.
3. **Block-parallel schedules, anteriorities, and intersection**:
   `PaperLib.Dynamics.BlockParallelSchedule`, canonical LCM period
   `PaperLib.Dynamics.BlockParallelSchedule.canonicalPeriod`, periodic realization
   `PaperLib.Dynamics.BlockParallelSchedule.toPeriodicSchedule`,
   `PaperLib.Dynamics.PeriodicSchedule.IsBlockParallel`, the acyclic anteriority digraph
   `PaperLib.Dynamics.BlockParallelSchedule.anteriorityDigraph` and partial order
   `PaperLib.Dynamics.BlockParallelSchedule.anteriorityOrder`, cardinality bounds and extremal
   characterizations, the exact intersection theorem
   `PaperLib.Dynamics.isBlockParallel_and_isBlockSequential_iff`, and strict-inclusion witnesses
   showing block-sequential and block-parallel schedules form a proper subfamily of fair schedules
   whenever `3 ≤ Fintype.card V`.

## Main declarations

- `PaperLib.Dynamics.PeriodicSchedule`, `PaperLib.Dynamics.PeriodicSchedule.period`,
  `PaperLib.Dynamics.PeriodicSchedule.globalTransition`,
  `PaperLib.Dynamics.PeriodicSchedule.transitionDigraph`,
  `PaperLib.Dynamics.PeriodicSchedule.completeTrajectory`,
  `PaperLib.Dynamics.PeriodicSchedule.IsFair`, `PaperLib.Dynamics.emptySchedule`,
  `PaperLib.Dynamics.IsStrongErgodic`, `PaperLib.Dynamics.isFair_iff_isStrongErgodic`
- `PaperLib.Dynamics.PeriodicSchedule.IsBlockSequential`,
  `PaperLib.Dynamics.PeriodicSchedule.blockIdx`, `PaperLib.Dynamics.parallelSchedule`,
  `PaperLib.Dynamics.eq_parallelSchedule_of_period_eq_one`,
  `PaperLib.Dynamics.PeriodicSchedule.IsSequential`, `PaperLib.Dynamics.sequentialSchedule`,
  `PaperLib.Dynamics.sequentialScheduleEquiv`, `PaperLib.Dynamics.instFintypeSubtypeIsSequential`,
  `PaperLib.Dynamics.card_isSequential_eq_factorial`
- `PaperLib.Dynamics.BlockParallelSchedule`,
  `PaperLib.Dynamics.BlockParallelSchedule.canonicalPeriod`,
  `PaperLib.Dynamics.BlockParallelSchedule.toPeriodicSchedule`,
  `PaperLib.Dynamics.PeriodicSchedule.IsBlockParallel`,
  `PaperLib.Dynamics.BlockParallelSchedule.anteriorityDigraph`,
  `PaperLib.Dynamics.BlockParallelSchedule.isAcyclic_anteriorityDigraph`,
  `PaperLib.Dynamics.BlockParallelSchedule.anteriorityOrder`,
  `PaperLib.Dynamics.BlockParallelSchedule.one_le_card_sequences`,
  `PaperLib.Dynamics.BlockParallelSchedule.card_sequences_le_card`,
  `PaperLib.Dynamics.BlockParallelSchedule.card_sequences_eq_one_iff_isSequential`,
  `PaperLib.Dynamics.BlockParallelSchedule.card_sequences_eq_card_iff_eq_parallelSchedule`,
  `PaperLib.Dynamics.isBlockParallel_and_isBlockSequential_iff`,
  `PaperLib.Dynamics.exists_isBlockParallel_and_isBlockSequential`,
  `PaperLib.Dynamics.exists_fin_three_isFair_not_isBlockSequential_not_isBlockParallel`,
  `PaperLib.Dynamics.exists_isFair_not_isBlockSequential_not_isBlockParallel_of_three_le_card`

## References

- F. Robert, *Discrete Iterations: A Metric Study*, Springer, 1986.
  DOI: `10.1007/978-3-642-61607-5`.
- E. Goles and M. Noual, *Block-sequential update schedules and Boolean automata circuits*,
  Discrete Math. Theor. Comput. Sci. (2010). DOI: `10.46298/dmtcs.2762`.
- J. Aracena, J. Demongeot, E. Fanchon, and M. Montalva, *On the number of different dynamics in
  Boolean networks with deterministic update schedules*, Math. Biosci. 242 (2013), 188–194.
  DOI: `10.1016/j.mbs.2013.01.007`.
- J. Demongeot and S. Sené, *About block-parallel Boolean networks: a position paper*,
  Nat. Comput. 19 (2020), 5–13. DOI: `10.1007/s11047-019-09779-x`.
-/

public section

open scoped Nat

namespace PaperLib.Dynamics

/-! ### Periodic and Fair Update Schedules -/

section PeriodicAndFair

/-- A periodic update schedule on node type `V`, given by a finite ordered list of nonempty
update blocks `(B₀, ..., B_{p-1})`. -/
@[ext]
structure PeriodicSchedule (V : Type*) where
  /-- The ordered list of nonempty node blocks updated across one period. -/
  blocks : List (Finset V)
  /-- Every block in the schedule is nonempty. -/
  nonempty : ∀ B ∈ blocks, B.Nonempty

namespace PeriodicSchedule

variable {V : Type*}

/-- The period `|δ| = δ.blocks.length` of a periodic update schedule `δ`. -/
@[expose]
def period (δ : PeriodicSchedule V) : ℕ := δ.blocks.length

/-- The period of a periodic schedule equals the length of its block list. -/
@[simp]
theorem period_eq_length (δ : PeriodicSchedule V) : δ.period = δ.blocks.length := rfl

/-- The global transition map `F[δ](f) = F_{B_{p-1}}(f) ∘ ⋯ ∘ F_{B_0}(f)` associated to a
Boolean network `f` and periodic schedule `δ`. -/
@[expose]
noncomputable def globalTransition (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V)
    (x : V → Bool) : V → Bool :=
  δ.blocks.foldl (fun acc B ↦ updateBlock f B acc) x

/-- Pointwise evaluation of `δ.globalTransition f x` as a fold over `δ.blocks`. -/
theorem globalTransition_apply (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V)
    (x : V → Bool) :
    δ.globalTransition f x = δ.blocks.foldl (fun acc B ↦ updateBlock f B acc) x :=
  rfl

/-- A periodic schedule with empty block list induces the identity global transition map. -/
theorem globalTransition_of_blocks_eq_nil {f : (V → Bool) → (V → Bool)} {δ : PeriodicSchedule V}
    (h : δ.blocks = []) : δ.globalTransition f = id := by
  funext x
  simp [globalTransition, h]

/-- A periodic schedule with a single block `[B]` induces `updateBlock f B`. -/
theorem globalTransition_singleton {f : (V → Bool) → (V → Bool)} {δ : PeriodicSchedule V}
    {B : Finset V} (h : δ.blocks = [B]) : δ.globalTransition f = updateBlock f B := by
  funext x
  simp [globalTransition, h]

private lemma foldl_updateBlock_eq_self_of_fixed (f : (V → Bool) → (V → Bool))
    (bs : List (Finset V)) {x : V → Bool} (hx : f x = x) :
    bs.foldl (fun acc B ↦ updateBlock f B acc) x = x := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.foldl_cons, updateBlock_eq_self_of_fixed B hx]
    exact ih

/-- Every fixed point of `f` is also a fixed point of `δ.globalTransition f` for every periodic
schedule `δ`. -/
theorem globalTransition_eq_self_of_fixed {f : (V → Bool) → (V → Bool)} (δ : PeriodicSchedule V)
    {x : V → Bool} (hx : f x = x) : δ.globalTransition f x = x :=
  foldl_updateBlock_eq_self_of_fixed f δ.blocks hx

/-- The transition digraph `𝒢_δ(f)` on configurations `V → Bool`, having a directed arc `x → y`
iff `y = δ.globalTransition f x`. -/
@[expose]
def transitionDigraph (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V) :
    Digraph (V → Bool) where
  Adj x y := y = δ.globalTransition f x

/-- Adjacency characterization for `PaperLib.Dynamics.PeriodicSchedule.transitionDigraph`. -/
@[simp, grind =]
theorem transitionDigraph_adj (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V)
    (x y : V → Bool) : (δ.transitionDigraph f).Adj x y ↔ y = δ.globalTransition f x :=
  Iff.rfl

/-- The complete step trajectory `(y_t)_{t ∈ ℕ}` starting at `x` under periodic schedule `δ`
(staying constant at `x` when `δ.blocks = []`). -/
@[expose]
noncomputable def completeTrajectory (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V)
    (x : V → Bool) : ℕ → V → Bool
  | 0 => x
  | t + 1 =>
    if h : 0 < δ.blocks.length then
      updateBlock f (δ.blocks[t % δ.blocks.length]'(Nat.mod_lt _ h))
        (completeTrajectory f δ x t)
    else
      completeTrajectory f δ x t

/-- At step `0`, `completeTrajectory` equals the initial configuration `x`. -/
@[simp]
theorem completeTrajectory_zero (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V)
    (x : V → Bool) : δ.completeTrajectory f x 0 = x :=
  rfl

/-- Step recurrence for `completeTrajectory` when `0 < δ.period`. -/
theorem completeTrajectory_succ (f : (V → Bool) → (V → Bool)) {δ : PeriodicSchedule V}
    (hpos : 0 < δ.period) (x : V → Bool) (t : ℕ) :
    δ.completeTrajectory f x (t + 1) =
      updateBlock f (δ.blocks[t % δ.period]'(Nat.mod_lt _ hpos))
        (δ.completeTrajectory f x t) := by
  have hlen : 0 < δ.blocks.length := hpos
  simp only [completeTrajectory, period_eq_length, hlen, ↓reduceDIte]

/-- When `δ.period = 0`, `completeTrajectory` remains constant at `x`. -/
theorem completeTrajectory_of_period_eq_zero (f : (V → Bool) → (V → Bool))
    {δ : PeriodicSchedule V} (hzero : δ.period = 0) (x : V → Bool) (t : ℕ) :
    δ.completeTrajectory f x t = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hnot : ¬ 0 < δ.blocks.length := by
      rw [← period_eq_length, hzero]
      exact Nat.lt_irrefl 0
    simp only [completeTrajectory, hnot, ↓reduceDIte, ih]

private lemma completeTrajectory_mul_add_take (f : (V → Bool) → (V → Bool))
    {δ : PeriodicSchedule V} (hpos : 0 < δ.period) (x : V → Bool) (k i : ℕ)
    (hi : i ≤ δ.blocks.length) :
    δ.completeTrajectory f x (k * δ.period + i) =
      (δ.blocks.take i).foldl (fun acc B ↦ updateBlock f B acc)
        (δ.completeTrajectory f x (k * δ.period)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < δ.blocks.length := by omega
    have hih := ih hi_lt.le
    rw [← add_assoc, completeTrajectory_succ f hpos, hih]
    have hmod : (k * δ.period + i) % δ.period = i := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by simpa using hi_lt)]
    have htake : δ.blocks.take (i + 1) = δ.blocks.take i ++ [δ.blocks[i]'hi_lt] :=
      List.take_add_one.trans (by simp [hi_lt])
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [hmod]

/-- Sampling `completeTrajectory` at multiples of `δ.period` recovers iterates of
`δ.globalTransition f`. -/
theorem completeTrajectory_mul_period (f : (V → Bool) → (V → Bool)) (δ : PeriodicSchedule V)
    (x : V → Bool) (k : ℕ) :
    δ.completeTrajectory f x (k * δ.period) = ((δ.globalTransition f)^[k]) x := by
  rcases Nat.eq_zero_or_pos δ.period with hzero | hpos
  · have hnil : δ.blocks = [] := List.length_eq_zero_iff.mp hzero
    rw [hzero, mul_zero, completeTrajectory_zero, globalTransition_of_blocks_eq_nil hnil]
    simp
  · induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * δ.period = k * δ.period + δ.blocks.length := by
        rw [add_mul, one_mul, period_eq_length]
      rw [hmul, completeTrajectory_mul_add_take f hpos x k δ.blocks.length le_rfl,
        List.take_length, ih, Function.iterate_succ_apply']
      rfl

/-- A periodic schedule `δ` is fair if every node `v : V` belongs to at least one block of `δ`. -/
@[expose]
def IsFair (δ : PeriodicSchedule V) : Prop :=
  ∀ v : V, ∃ B ∈ δ.blocks, v ∈ B

/-- Every periodic schedule on an empty node type is vacuously fair. -/
theorem isFair_of_isEmpty [IsEmpty V] (δ : PeriodicSchedule V) : δ.IsFair :=
  fun v ↦ isEmptyElim v

/-- A fair periodic schedule on a nonempty node type has positive period. -/
theorem period_pos_of_isFair [Nonempty V] {δ : PeriodicSchedule V} (h : δ.IsFair) :
    0 < δ.period := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨B, hB, _⟩ := h v
  exact List.length_pos_of_mem hB

end PeriodicSchedule

/-- The empty periodic update schedule of period `0`. -/
@[expose]
def emptySchedule (V : Type*) : PeriodicSchedule V where
  blocks := []
  nonempty _ h := by cases h

/-- On an empty node type, the empty schedule is fair. -/
theorem isFair_emptySchedule {V : Type*} [IsEmpty V] : (emptySchedule V).IsFair :=
  PeriodicSchedule.isFair_of_isEmpty (emptySchedule V)

/-- An infinite schedule `C : ℕ → Finset V` is strongly ergodic if there exists a window length `m`
such that every window `{k, ..., k + m}` covers every node `v : V`. -/
@[expose]
def IsStrongErgodic {V : Type*} (C : ℕ → Finset V) : Prop :=
  ∃ m : ℕ, ∀ k : ℕ, ∀ v : V, ∃ t : ℕ, k ≤ t ∧ t ≤ k + m ∧ v ∈ C t

/-- A periodic update schedule of positive period is fair if and only if its periodic extension
`t ↦ δ.blocks[t % δ.blocks.length]` is strongly ergodic. -/
theorem isFair_iff_isStrongErgodic {V : Type*} {δ : PeriodicSchedule V}
    (hpos : 0 < δ.blocks.length) :
    δ.IsFair ↔ IsStrongErgodic (fun t ↦ δ.blocks[t % δ.blocks.length]'(Nat.mod_lt _ hpos)) := by
  constructor
  · intro hfair
    refine ⟨δ.blocks.length - 1, fun k v ↦ ?_⟩
    obtain ⟨B, hB, hvB⟩ := hfair v
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hB
    let p := δ.blocks.length
    let j := (r + p - k % p) % p
    have hj_lt : j < p := Nat.mod_lt _ hpos
    refine ⟨k + j, Nat.le_add_right k j, by omega, ?_⟩
    have hmod : (k + j) % p = r := by
      have hk : k % p < p := Nat.mod_lt k hpos
      have h1 : (k + j) % p = (k + (r + p - k % p)) % p :=
        Nat.add_mod_mod k (r + p - k % p) p
      have h2 : k + (r + p - k % p) = p * (k / p + 1) + r := by
        have hdecomp := Nat.div_add_mod k p
        rw [Nat.mul_add, mul_one]
        omega
      rw [h1, h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
    dsimp only [p] at hmod
    simpa only [hmod] using hvB
  · rintro ⟨m, hm⟩ v
    obtain ⟨t, -, -, hvt⟩ := hm 0 v
    exact ⟨_, List.getElem_mem (Nat.mod_lt t hpos), hvt⟩

end PeriodicAndFair

/-! ### Block-Sequential, Parallel, and Sequential Schedules -/

section BlockSequentialAndParallel

namespace PeriodicSchedule

variable {V : Type*}

/-- A periodic schedule `δ` is block-sequential if it is fair and its blocks are pairwise
disjoint. -/
@[expose]
def IsBlockSequential (δ : PeriodicSchedule V) : Prop :=
  δ.IsFair ∧ δ.blocks.Pairwise Disjoint

/-- Every block-sequential schedule is fair. -/
theorem IsBlockSequential.isFair {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential) :
    δ.IsFair :=
  hδ.1

/-- Distinct positions in a block-sequential schedule hold disjoint blocks. -/
theorem IsBlockSequential.disjoint_getElem {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < δ.blocks.length) (hk₂ : k₂ < δ.blocks.length) (hne : k₁ ≠ k₂) :
    Disjoint δ.blocks[k₁] δ.blocks[k₂] := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact List.pairwise_iff_getElem.mp hδ.2 k₁ k₂ hk₁ hk₂ hlt
  · exact absurd rfl hne
  · exact (List.pairwise_iff_getElem.mp hδ.2 k₂ k₁ hk₂ hk₁ hgt).symm

/-- The block list of a block-sequential schedule has no duplicate blocks. -/
theorem IsBlockSequential.nodup {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential) :
    δ.blocks.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hdisj := hδ.disjoint_getElem hi hj hij.ne
  rw [heq] at hdisj
  exact (δ.nonempty _ (List.getElem_mem hj)).ne_empty (disjoint_self.mp hdisj)

/-- Every node `v : V` belongs to a unique block index `k < δ.blocks.length` of a
block-sequential schedule `δ`. -/
theorem IsBlockSequential.existsUnique_blockIdx {δ : PeriodicSchedule V}
    (hδ : δ.IsBlockSequential) (v : V) :
    ∃! k : ℕ, ∃ hk : k < δ.blocks.length, v ∈ δ.blocks[k] := by
  obtain ⟨B, hB, hvB⟩ := hδ.isFair v
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
  refine ⟨k, ⟨hk, hvB⟩, ?_⟩
  rintro k' ⟨hk', hv'⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hδ.disjoint_getElem hk' hk hne) hv' hvB

/-- The unique block index `τ_δ(v) < δ.blocks.length` at which node `v` is updated in a
block-sequential schedule `δ`. -/
@[expose]
noncomputable def blockIdx (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential) (v : V) : ℕ :=
  Classical.choose (hδ.existsUnique_blockIdx v)

/-- The block index `δ.blockIdx hδ v` is strictly less than `δ.blocks.length`. -/
theorem blockIdx_lt (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential) (v : V) :
    δ.blockIdx hδ v < δ.blocks.length :=
  (Classical.choose_spec (hδ.existsUnique_blockIdx v)).1.1

/-- Every node `v` belongs to the block `δ.blocks[δ.blockIdx hδ v]`. -/
theorem mem_block_blockIdx (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential) (v : V) :
    v ∈ δ.blocks[δ.blockIdx hδ v]'(δ.blockIdx_lt hδ v) :=
  (Classical.choose_spec (hδ.existsUnique_blockIdx v)).1.2

/-- Node `v` belongs to block `δ.blocks[k]` if and only if `δ.blockIdx hδ v = k`. -/
theorem blockIdx_eq_iff (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential) {v : V}
    {k : ℕ} (hk : k < δ.blocks.length) :
    v ∈ δ.blocks[k] ↔ δ.blockIdx hδ v = k := by
  constructor
  · intro hv
    exact ((Classical.choose_spec (hδ.existsUnique_blockIdx v)).2 k ⟨hk, hv⟩).symm
  · rintro rfl
    exact δ.mem_block_blockIdx hδ v

end PeriodicSchedule

/-- The parallel update schedule `π_V` on a finite node type `V`: `[Finset.univ]` when `V` is
nonempty, and the empty schedule `[]` when `V` is empty. -/
@[expose]
noncomputable def parallelSchedule (V : Type*) [Fintype V] : PeriodicSchedule V where
  blocks := by
    classical exact if (Finset.univ : Finset V).Nonempty then [Finset.univ] else []
  nonempty B hB := by
    classical
    split_ifs at hB with hne
    · simp only [List.mem_singleton] at hB
      subst hB
      exact hne
    · cases hB

/-- On a nonempty finite type `V`, `(parallelSchedule V).blocks = [Finset.univ]`. -/
@[simp]
theorem parallelSchedule_blocks_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    (parallelSchedule V).blocks = [Finset.univ] := by
  classical
  simp [parallelSchedule, Finset.univ_nonempty]

/-- On an empty finite type `V`, `(parallelSchedule V).blocks = []`. -/
@[simp]
theorem parallelSchedule_blocks_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] :
    (parallelSchedule V).blocks = [] := by
  classical
  simp [parallelSchedule]

/-- The parallel schedule is block-sequential on every finite node type `V`. -/
theorem isBlockSequential_parallelSchedule {V : Type*} [Fintype V] :
    (parallelSchedule V).IsBlockSequential := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · exact ⟨PeriodicSchedule.isFair_of_isEmpty _, by simp⟩
  · exact ⟨fun v ↦ ⟨Finset.univ, by simp, Finset.mem_univ v⟩, by simp⟩

/-- On a nonempty finite type `V`, the parallel schedule has period `1`. -/
theorem parallelSchedule_period_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    (parallelSchedule V).period = 1 := by
  simp

/-- The global transition map of `parallelSchedule V` equals `f` on every finite node type `V`. -/
@[simp]
theorem globalTransition_parallelSchedule {V : Type*} [Fintype V]
    (f : (V → Bool) → (V → Bool)) :
    (parallelSchedule V).globalTransition f = f := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · rw [PeriodicSchedule.globalTransition_of_blocks_eq_nil parallelSchedule_blocks_of_isEmpty]
    funext x i
    exact isEmptyElim i
  · rw [PeriodicSchedule.globalTransition_singleton parallelSchedule_blocks_of_nonempty,
      updateBlock_univ]

/-- Every node `v : V` has block index `0` under `parallelSchedule V`. -/
@[simp]
theorem blockIdx_parallelSchedule {V : Type*} [Fintype V] (v : V) :
    (parallelSchedule V).blockIdx isBlockSequential_parallelSchedule v = 0 := by
  have : Nonempty V := ⟨v⟩
  have hk : 0 < (parallelSchedule V).blocks.length := by simp
  exact ((parallelSchedule V).blockIdx_eq_iff isBlockSequential_parallelSchedule hk).mp (by simp)

/-- Every block-sequential schedule of period `1` on a finite node type `V` equals
`parallelSchedule V`. -/
theorem eq_parallelSchedule_of_period_eq_one {V : Type*} [Fintype V]
    {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential) (hp : δ.period = 1) :
    δ = parallelSchedule V := by
  obtain ⟨B, hB⟩ := List.length_eq_one_iff.mp hp
  obtain ⟨v, hv⟩ := δ.nonempty B (by simp [hB])
  have : Nonempty V := ⟨v⟩
  have hBuniv : B = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro w
    obtain ⟨B', hB', hwB'⟩ := hδ.isFair w
    rw [hB, List.mem_singleton] at hB'
    subst hB'
    exact hwB'
  ext1
  rw [hB, hBuniv, parallelSchedule_blocks_of_nonempty]

namespace PeriodicSchedule

variable {V : Type*}

/-- A periodic schedule is sequential if it is block-sequential and every block is a singleton. -/
@[expose]
def IsSequential (δ : PeriodicSchedule V) : Prop :=
  δ.IsBlockSequential ∧ ∀ B ∈ δ.blocks, B.card = 1

private lemma disjoint_foldr_union_of_forall_disjoint [DecidableEq V]
    {B : Finset V} {bs : List (Finset V)} (h : ∀ C ∈ bs, Disjoint B C) :
    Disjoint B (bs.foldr (· ∪ ·) (∅ : Finset V)) := by
  rw [Finset.disjoint_left]
  intro v hvB hvf
  induction bs with
  | nil => simp at hvf
  | cons C cs ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hvf
    rcases hvf with hvC | hvcs
    · exact Finset.disjoint_left.mp (h C (by simp)) hvB hvC
    · exact ih (fun D hD ↦ h D (by simp [hD])) hvcs

private lemma sum_card_blocks_eq_card_foldr [DecidableEq V] :
    ∀ {bs : List (Finset V)}, bs.Pairwise Disjoint →
      (bs.map Finset.card).sum = (bs.foldr (· ∪ ·) (∅ : Finset V)).card
  | [], _ => by simp
  | B :: bs, hpw => by
    rw [List.pairwise_cons] at hpw
    have hdisj := disjoint_foldr_union_of_forall_disjoint hpw.1
    rw [List.map_cons, List.sum_cons, List.foldr_cons,
      Finset.card_union_of_disjoint hdisj, sum_card_blocks_eq_card_foldr hpw.2]

private lemma mem_foldr_union_of_mem {V : Type*} [DecidableEq V] {v : V} {B : Finset V} :
    ∀ {bs : List (Finset V)}, B ∈ bs → v ∈ B → v ∈ bs.foldr (· ∪ ·) (∅ : Finset V)
  | [], hB, _ => by cases hB
  | C :: cs, hB, hvB => by
    simp only [List.mem_cons] at hB
    simp only [List.foldr_cons, Finset.mem_union]
    rcases hB with rfl | hBcs
    · exact Or.inl hvB
    · exact Or.inr (mem_foldr_union_of_mem hBcs hvB)

private lemma foldr_union_eq_univ_of_covers [Fintype V] [DecidableEq V]
    {bs : List (Finset V)} (hcov : ∀ v : V, ∃ B ∈ bs, v ∈ B) :
    bs.foldr (· ∪ ·) (∅ : Finset V) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro v
  obtain ⟨B, hB, hvB⟩ := hcov v
  exact mem_foldr_union_of_mem hB hvB

private lemma sum_card_blocks_eq_card [Fintype V] {δ : PeriodicSchedule V}
    (hδ : δ.IsBlockSequential) :
    (δ.blocks.map Finset.card).sum = Fintype.card V := by
  classical
  rw [sum_card_blocks_eq_card_foldr hδ.2, foldr_union_eq_univ_of_covers hδ.isFair,
    Finset.card_univ]

private lemma sum_map_eq_length_of_forall_eq_one {α : Type*} {f : α → ℕ} :
    ∀ (l : List α), (∀ a ∈ l, f a = 1) → (l.map f).sum = l.length
  | [], _ => rfl
  | a :: l, h => by
    have htail : ∀ x ∈ l, f x = 1 := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, h a (List.mem_cons_self),
      sum_map_eq_length_of_forall_eq_one l htail, add_comm]

private lemma length_le_sum_map {α : Type*} {f : α → ℕ} :
    ∀ (l : List α), (∀ a ∈ l, 1 ≤ f a) → l.length ≤ (l.map f).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ih := length_le_sum_map l (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    omega

private lemma forall_eq_one_of_one_le_of_sum_eq_length {α : Type*} {f : α → ℕ} :
    ∀ (l : List α), (∀ a ∈ l, 1 ≤ f a) → (l.map f).sum = l.length → ∀ a ∈ l, f a = 1
  | [], _, _, _, ha => by cases ha
  | a :: l, hge, hsum, b, hb => by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have ha1 : 1 ≤ f a := hge a List.mem_cons_self
    have htail : l.length ≤ (l.map f).sum :=
      length_le_sum_map l (fun x hx ↦ hge x (List.mem_cons_of_mem a hx))
    have hfa : f a = 1 := by omega
    have htail_sum : (l.map f).sum = l.length := by omega
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hbl
    · exact hfa
    · exact forall_eq_one_of_one_le_of_sum_eq_length l
        (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) htail_sum b hbl

/-- On a finite node type `V`, a periodic schedule is sequential if and only if it is
block-sequential of period `Fintype.card V`. -/
theorem isSequential_iff_period_eq_card [Fintype V] {δ : PeriodicSchedule V} :
    δ.IsSequential ↔ δ.IsBlockSequential ∧ δ.period = Fintype.card V := by
  constructor
  · rintro ⟨hδ, hcard⟩
    refine ⟨hδ, ?_⟩
    rw [← sum_card_blocks_eq_card hδ, period_eq_length]
    exact (sum_map_eq_length_of_forall_eq_one δ.blocks hcard).symm
  · rintro ⟨hδ, hp⟩
    refine ⟨hδ, ?_⟩
    apply forall_eq_one_of_one_le_of_sum_eq_length δ.blocks
    · intro B hB
      exact (δ.nonempty B hB).card_pos
    · rw [sum_card_blocks_eq_card hδ, ← period_eq_length, hp]

end PeriodicSchedule

/-- The sequential periodic update schedule on `V` ordered by a bijection
`e : Fin (Fintype.card V) ≃ V`. -/
@[expose]
def sequentialSchedule {V : Type*} [Fintype V] (e : Fin (Fintype.card V) ≃ V) :
    PeriodicSchedule V where
  blocks := (List.finRange (Fintype.card V)).map fun i ↦ {e i}
  nonempty B hB := by
    simp only [List.mem_map, List.mem_finRange] at hB
    obtain ⟨i, _, rfl⟩ := hB
    exact Finset.singleton_nonempty (e i)

/-- Every `sequentialSchedule e` is sequential. -/
theorem isSequential_sequentialSchedule {V : Type*} [Fintype V]
    (e : Fin (Fintype.card V) ≃ V) : (sequentialSchedule e).IsSequential := by
  refine ⟨⟨fun v ↦ ?_, ?_⟩, fun B hB ↦ ?_⟩
  · refine ⟨{e (e.symm v)}, ?_, by simp⟩
    simp only [sequentialSchedule, List.mem_map, List.mem_finRange]
    exact ⟨e.symm v, trivial, rfl⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [sequentialSchedule, List.length_map, List.length_finRange] at hi hj
    simp only [sequentialSchedule, List.getElem_map, List.getElem_finRange,
      Finset.disjoint_singleton]
    intro heq
    have hfin : (⟨i, hi⟩ : Fin (Fintype.card V)) = ⟨j, hj⟩ := e.injective heq
    exact hij.ne (Fin.ext_iff.mp hfin)
  · simp only [sequentialSchedule, List.mem_map, List.mem_finRange] at hB
    obtain ⟨i, _, rfl⟩ := hB
    exact Finset.card_singleton (e i)

/-- Bijection between linear orderings `Fin (Fintype.card V) ≃ V` and sequential schedules on
a finite node type `V`. -/
@[expose]
noncomputable def sequentialScheduleEquiv {V : Type*} [Fintype V] :
    (Fin (Fintype.card V) ≃ V) ≃ {δ : PeriodicSchedule V // δ.IsSequential} where
  toFun e := ⟨sequentialSchedule e, isSequential_sequentialSchedule e⟩
  invFun s :=
    { toFun := fun i ↦
        have hi : i.val < s.val.blocks.length := by
          have hp := (PeriodicSchedule.isSequential_iff_period_eq_card.mp s.property).2
          rw [PeriodicSchedule.period_eq_length] at hp
          omega
        Classical.choose (s.val.nonempty _ (List.getElem_mem hi))
      invFun := fun v ↦
        ⟨s.val.blockIdx s.property.1 v, by
          have hp := (PeriodicSchedule.isSequential_iff_period_eq_card.mp s.property).2
          rw [PeriodicSchedule.period_eq_length] at hp
          rw [← hp]
          exact s.val.blockIdx_lt s.property.1 v⟩
      left_inv := fun i ↦ by
        have hi : i.val < s.val.blocks.length := by
          have hp := (PeriodicSchedule.isSequential_iff_period_eq_card.mp s.property).2
          rw [PeriodicSchedule.period_eq_length] at hp
          omega
        have hv :
            Classical.choose (s.val.nonempty _ (List.getElem_mem hi)) ∈ s.val.blocks[i.val]'hi :=
          Classical.choose_spec (s.val.nonempty _ (List.getElem_mem hi))
        ext
        exact (s.val.blockIdx_eq_iff s.property.1 hi).mp hv
      right_inv := fun v ↦ by
        have hk : s.val.blockIdx s.property.1 v < s.val.blocks.length :=
            s.val.blockIdx_lt s.property.1 v
        have hmem1 :
            Classical.choose (s.val.nonempty _ (List.getElem_mem hk)) ∈
              s.val.blocks[s.val.blockIdx s.property.1 v]'hk :=
          Classical.choose_spec (s.val.nonempty _ (List.getElem_mem hk))
        have hmem2 : v ∈ s.val.blocks[s.val.blockIdx s.property.1 v]'hk :=
            s.val.mem_block_blockIdx s.property.1 v
        have hcard1 : (s.val.blocks[s.val.blockIdx s.property.1 v]'hk).card = 1 :=
          s.property.2 _ (List.getElem_mem hk)
        exact Finset.card_le_one.mp hcard1.le _ hmem1 _ hmem2 }
  left_inv e := by
    ext i
    dsimp only
    have hi : i.val < (sequentialSchedule e).blocks.length := by
      simp [sequentialSchedule]
    have hmem : ∀ x, x ∈ (sequentialSchedule e).blocks[i.val]'hi → x = e i := by
      simp [sequentialSchedule]
    exact hmem _ (Classical.choose_spec ((sequentialSchedule e).nonempty _ (List.getElem_mem hi)))
  right_inv s := by
    apply Subtype.ext
    ext1
    have hp := (PeriodicSchedule.isSequential_iff_period_eq_card.mp s.property).2
    rw [PeriodicSchedule.period_eq_length] at hp
    refine List.ext_getElem (by simp [sequentialSchedule, hp]) fun k hk1 hk2 ↦ ?_
    simp only [sequentialSchedule, List.getElem_map, List.getElem_finRange]
    have hmem :
        Classical.choose (s.val.nonempty _ (List.getElem_mem hk2)) ∈ s.val.blocks[k]'hk2 :=
      Classical.choose_spec (s.val.nonempty _ (List.getElem_mem hk2))
    have hcard1 : (s.val.blocks[k]'hk2).card = 1 := s.property.2 _ (List.getElem_mem hk2)
    have hsing :
        {Classical.choose (s.val.nonempty _ (List.getElem_mem hk2))} = s.val.blocks[k]'hk2 :=
      (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard1.le _ hy _ hmem⟩).symm
    exact hsing

/-- Forward evaluation of `PaperLib.Dynamics.sequentialScheduleEquiv`. -/
@[simp]
theorem sequentialScheduleEquiv_apply {V : Type*} [Fintype V] (e : Fin (Fintype.card V) ≃ V) :
    (sequentialScheduleEquiv e : PeriodicSchedule V) = sequentialSchedule e :=
  rfl

/-- Inverse evaluation of `(PaperLib.Dynamics.sequentialScheduleEquiv).symm` on the reverse map. -/
@[simp]
theorem sequentialScheduleEquiv_symm_apply {V : Type*} [Fintype V]
    (s : {δ : PeriodicSchedule V // δ.IsSequential}) (v : V) :
    ((sequentialScheduleEquiv.symm s).symm v : ℕ) = s.val.blockIdx s.property.1 v :=
  rfl

/-- `Fintype` instance on sequential schedules `{δ : PeriodicSchedule V // δ.IsSequential}`,
transported along `PaperLib.Dynamics.sequentialScheduleEquiv`. -/
noncomputable instance instFintypeSubtypeIsSequential {V : Type*} [Fintype V] :
    Fintype {δ : PeriodicSchedule V // δ.IsSequential} :=
  @Fintype.ofEquiv _ _ (@Equiv.instFintype (Fin (Fintype.card V)) V inferInstance
    (Classical.decEq V) _ _) sequentialScheduleEquiv

/-- There are exactly `(Fintype.card V)!` sequential update schedules on a finite node type `V`. -/
theorem card_isSequential_eq_factorial {V : Type*} [Fintype V] :
    Fintype.card {δ : PeriodicSchedule V // δ.IsSequential} = (Fintype.card V)! := by
  classical
  rw [Fintype.card_congr sequentialScheduleEquiv.symm,
    Fintype.card_equiv (Fintype.equivFin V).symm, Fintype.card_fin]

end BlockSequentialAndParallel

/-! ### Block-Parallel Schedules, Anteriorities, and Intersection -/

section BlockParallel

/-- A block-parallel update schedule on node type `V`, given by a finite set of nonempty,
duplicate-free, pairwise disjoint finite sequences partitioning `V`. -/
@[ext]
structure BlockParallelSchedule (V : Type*) where
  /-- The finite set of parallel sub-sequences `(S₀, ..., S_{m-1})`. -/
  sequences : Finset (List V)
  /-- Every sub-sequence in `sequences` is nonempty. -/
  nonempty : ∀ S ∈ sequences, S ≠ []
  /-- Every sub-sequence in `sequences` is duplicate-free. -/
  nodup : ∀ S ∈ sequences, S.Nodup
  /-- Distinct sub-sequences in `sequences` are disjoint. -/
  pairwiseDisjoint : (sequences : Set (List V)).Pairwise List.Disjoint
  /-- The sub-sequences in `sequences` cover every node in `V`. -/
  covers : ∀ v : V, ∃ S ∈ sequences, v ∈ S

namespace BlockParallelSchedule

variable {V : Type*}

/-- The canonical period `L(σ)` of a block-parallel schedule `σ`, equal to `0` if `σ.sequences = ∅`
and to the least common multiple of sequence lengths otherwise. -/
@[expose]
noncomputable def canonicalPeriod (σ : BlockParallelSchedule V) : ℕ := by
  classical exact if σ.sequences = ∅ then 0 else σ.sequences.lcm List.length

/-- For a nonempty block-parallel schedule, `σ.canonicalPeriod` equals the least common multiple
of its sequence lengths. -/
theorem canonicalPeriod_eq_lcm (σ : BlockParallelSchedule V) (hne : σ.sequences.Nonempty) :
    σ.canonicalPeriod = σ.sequences.lcm List.length := by
  classical
  simp [canonicalPeriod, hne.ne_empty]

private lemma sequences_nonempty_of_nonempty [Nonempty V] (σ : BlockParallelSchedule V) :
    σ.sequences.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨S, hS, _⟩ := σ.covers v
  exact ⟨S, hS⟩

/-- On a nonempty node type `V`, the canonical period of `σ` is strictly positive. -/
theorem canonicalPeriod_pos_of_nonempty [Nonempty V] (σ : BlockParallelSchedule V) :
    0 < σ.canonicalPeriod := by
  classical
  have hne : σ.sequences ≠ ∅ := σ.sequences_nonempty_of_nonempty.ne_empty
  have hlcm : σ.sequences.lcm List.length ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro S hS
    exact List.length_pos_iff_ne_nil.mpr (σ.nonempty S hS) |>.ne'
  simp only [canonicalPeriod]
  split_ifs with h
  · exact absurd h hne
  · exact Nat.pos_of_ne_zero hlcm

/-- The length of every sequence in `σ.sequences` divides `σ.canonicalPeriod`. -/
theorem dvd_canonicalPeriod (σ : BlockParallelSchedule V) {S : List V} (hS : S ∈ σ.sequences) :
    S.length ∣ σ.canonicalPeriod := by
  classical
  have hne : σ.sequences ≠ ∅ := Finset.ne_empty_of_mem hS
  rw [canonicalPeriod]
  split_ifs with h
  · exact absurd h hne
  · exact Finset.dvd_lcm hS

/-- The periodic update schedule `δ(σ)` induced by a block-parallel schedule `σ`. -/
@[expose]
noncomputable def toPeriodicSchedule (σ : BlockParallelSchedule V) : PeriodicSchedule V where
  blocks := by
    classical
    exact (List.range σ.canonicalPeriod).map fun t ↦
      σ.sequences.attach.image fun ⟨S, hS⟩ ↦
        S[t % S.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S hS)))
  nonempty B hB := by
    classical
    simp only [List.mem_map, List.mem_range] at hB
    obtain ⟨t, ht, rfl⟩ := hB
    have hne : σ.sequences.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : σ.canonicalPeriod = 0 := by simp [canonicalPeriod, hemp]
      omega
    obtain ⟨S, hS⟩ := hne
    exact ⟨S[t % S.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S hS))),
      Finset.mem_image.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- The period of `σ.toPeriodicSchedule` equals `σ.canonicalPeriod`. -/
theorem toPeriodicSchedule_period (σ : BlockParallelSchedule V) :
    σ.toPeriodicSchedule.period = σ.canonicalPeriod := by
  classical
  simp [PeriodicSchedule.period, toPeriodicSchedule]

/-- Membership characterization for the `t`-th block of `σ.toPeriodicSchedule`. -/
theorem mem_toPeriodicSchedule_blocks_getElem_iff (σ : BlockParallelSchedule V)
    {t : ℕ} (ht : t < σ.toPeriodicSchedule.blocks.length) (v : V) :
    v ∈ σ.toPeriodicSchedule.blocks[t] ↔
      ∃ (S : List V) (hS : S ∈ σ.sequences),
        S[t % S.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S hS))) = v := by
  classical
  simp [toPeriodicSchedule]

/-- Every block of `σ.toPeriodicSchedule` has cardinality equal to `σ.sequences.card`. -/
theorem card_block_toPeriodicSchedule (σ : BlockParallelSchedule V)
    {B : Finset V} (hB : B ∈ σ.toPeriodicSchedule.blocks) :
    B.card = σ.sequences.card := by
  classical
  simp only [toPeriodicSchedule, List.mem_map, List.mem_range] at hB
  obtain ⟨t, -, rfl⟩ := hB
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
    have hveq :
        S₁[t % S₁.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S₁ hS₁))) =
          S₂[t % S₂.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S₂ hS₂))) :=
      heq
    have hmem₁ :
        S₁[t % S₁.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S₁ hS₁))) ∈
          S₁ :=
      List.getElem_mem _
    have hmem₂ :
        S₂[t % S₂.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr (σ.nonempty S₂ hS₂))) ∈
          S₂ :=
      List.getElem_mem _
    rw [← hveq] at hmem₂
    have hEqS : S₁ = S₂ := by
      by_contra hne
      exact σ.pairwiseDisjoint hS₁ hS₂ hne hmem₁ hmem₂
    exact Subtype.ext hEqS

/-- The periodic schedule `σ.toPeriodicSchedule` induced by any block-parallel schedule `σ` is
fair. -/
theorem isFair_toPeriodicSchedule (σ : BlockParallelSchedule V) :
    σ.toPeriodicSchedule.IsFair := by
  intro v
  have : Nonempty V := ⟨v⟩
  obtain ⟨S, hS, hvS⟩ := σ.covers v
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvS
  have hdvd : S.length ∣ σ.canonicalPeriod := σ.dvd_canonicalPeriod hS
  have hle : S.length ≤ σ.canonicalPeriod := Nat.le_of_dvd σ.canonicalPeriod_pos_of_nonempty hdvd
  have hj_len : j < σ.toPeriodicSchedule.blocks.length := by
    rw [← PeriodicSchedule.period_eq_length, toPeriodicSchedule_period]
    exact lt_of_lt_of_le hj hle
  refine ⟨σ.toPeriodicSchedule.blocks[j]'hj_len, List.getElem_mem hj_len, ?_⟩
  rw [σ.mem_toPeriodicSchedule_blocks_getElem_iff hj_len]
  exact ⟨S, hS, by simp [Nat.mod_eq_of_lt hj]⟩

end BlockParallelSchedule

/-- A periodic schedule `δ` is block-parallel if it arises as `σ.toPeriodicSchedule` for some
block-parallel schedule `σ`. -/
@[expose]
def PeriodicSchedule.IsBlockParallel {V : Type*} (δ : PeriodicSchedule V) : Prop :=
  ∃ σ : BlockParallelSchedule V, δ = σ.toPeriodicSchedule

namespace BlockParallelSchedule

variable {V : Type*}

/-- The anteriority digraph `A(σ)` on `V`, with arc `u → v` iff `u` strictly precedes `v` inside
some sub-sequence `S ∈ σ.sequences`. -/
@[expose]
def anteriorityDigraph (σ : BlockParallelSchedule V) : Digraph V where
  Adj u v :=
    ∃ S ∈ σ.sequences, ∃ (i j : ℕ) (hi : i < S.length) (hj : j < S.length),
      i < j ∧ S[i] = u ∧ S[j] = v

/-- Adjacency characterization for `PaperLib.Dynamics.BlockParallelSchedule.anteriorityDigraph`. -/
@[grind =]
theorem anteriorityDigraph_adj (σ : BlockParallelSchedule V) (u v : V) :
    σ.anteriorityDigraph.Adj u v ↔
      ∃ S ∈ σ.sequences, ∃ (i j : ℕ) (hi : i < S.length) (hj : j < S.length),
        i < j ∧ S[i] = u ∧ S[j] = v :=
  Iff.rfl

/-- No node strictly precedes itself in `σ.anteriorityDigraph`. -/
theorem anteriorityDigraph_irrefl (σ : BlockParallelSchedule V) (v : V) :
    ¬ σ.anteriorityDigraph.Adj v v := by
  rintro ⟨S, hS, i, j, hi, hj, hij, hvi, hvj⟩
  have heq : i = j := ((σ.nodup S hS).getElem_inj_iff).mp (hvi.trans hvj.symm)
  omega

/-- Strict anteriority in `σ.anteriorityDigraph` is transitive. -/
theorem anteriorityDigraph_trans (σ : BlockParallelSchedule V) {u v w : V}
    (huv : σ.anteriorityDigraph.Adj u v) (hvw : σ.anteriorityDigraph.Adj v w) :
    σ.anteriorityDigraph.Adj u w := by
  obtain ⟨S₁, hS₁, i₁, j₁, hi₁, hj₁, hij₁, hu₁, hv₁⟩ := huv
  obtain ⟨S₂, hS₂, i₂, j₂, hi₂, hj₂, hij₂, hv₂, hw₂⟩ := hvw
  have hS_eq : S₁ = S₂ := by
    by_contra hne
    exact σ.pairwiseDisjoint hS₁ hS₂ hne (hv₁ ▸ List.getElem_mem hj₁) (hv₂ ▸ List.getElem_mem hi₂)
  subst hS_eq
  have hj_eq : j₁ = i₂ := ((σ.nodup S₁ hS₁).getElem_inj_iff).mp (hv₁.trans hv₂.symm)
  exact ⟨S₁, hS₁, i₁, j₂, hi₁, hj₂, by omega, hu₁, hw₂⟩

/-- The anteriority digraph `σ.anteriorityDigraph` of every block-parallel schedule `σ` is
acyclic. -/
theorem isAcyclic_anteriorityDigraph (σ : BlockParallelSchedule V) :
    σ.anteriorityDigraph.IsAcyclic := by
  have htrans : ∀ {u v : V},
      Relation.TransGen σ.anteriorityDigraph.Adj u v → σ.anteriorityDigraph.Adj u v := by
    intro u v ht
    induction ht with
    | single hadj => exact hadj
    | tail _ hadj ih => exact anteriorityDigraph_trans σ ih hadj
  intro v hv
  exact anteriorityDigraph_irrefl σ v (htrans hv)

/-- The anteriority partial order `⪯_σ` on `V`, defined as the reflexive closure of
`σ.anteriorityDigraph`. -/
@[expose, instance_reducible]
def anteriorityOrder (σ : BlockParallelSchedule V) : PartialOrder V where
  le u v := u = v ∨ σ.anteriorityDigraph.Adj u v
  lt u v := σ.anteriorityDigraph.Adj u v
  le_refl _ := Or.inl rfl
  le_trans _ _ _ huv hvw :=
    huv.elim (fun h ↦ h ▸ hvw) fun huv' ↦
      hvw.elim (fun h ↦ h ▸ Or.inr huv') fun hvw' ↦
        Or.inr (anteriorityDigraph_trans σ huv' hvw')
  le_antisymm _ _ huv hvu :=
    huv.elim id fun huv' ↦
      hvu.elim Eq.symm fun hvu' ↦
        False.elim (anteriorityDigraph_irrefl σ _ (anteriorityDigraph_trans σ huv' hvu'))
  lt_iff_le_not_ge _ _ :=
    ⟨fun huv ↦ ⟨Or.inr huv, fun hvu ↦
      hvu.elim (fun h ↦ anteriorityDigraph_irrefl σ _ (h ▸ huv))
        fun hvu' ↦ anteriorityDigraph_irrefl σ _ (anteriorityDigraph_trans σ huv hvu')⟩,
     fun ⟨hle, hnot⟩ ↦ hle.elim (fun h ↦ False.elim (hnot (Or.inl h.symm))) id⟩

/-- Characterization of `≤` in `σ.anteriorityOrder`. -/
theorem anteriorityOrder_le_iff (σ : BlockParallelSchedule V) (u v : V) :
    @LE.le V σ.anteriorityOrder.toLE u v ↔ u = v ∨ σ.anteriorityDigraph.Adj u v :=
  Iff.rfl

/-- Characterization of `<` in `σ.anteriorityOrder`. -/
theorem anteriorityOrder_lt_iff (σ : BlockParallelSchedule V) (u v : V) :
    @LT.lt V σ.anteriorityOrder.toLT u v ↔ σ.anteriorityDigraph.Adj u v :=
  Iff.rfl

/-- On a nonempty node type `V`, every block-parallel schedule has at least `1` sequence. -/
theorem one_le_card_sequences [Nonempty V] (σ : BlockParallelSchedule V) :
    1 ≤ σ.sequences.card :=
  Finset.one_le_card.mpr σ.sequences_nonempty_of_nonempty

private lemma sum_length_sequences_eq_card [Fintype V] (σ : BlockParallelSchedule V) :
    ∑ S ∈ σ.sequences, S.length = Fintype.card V := by
  classical
  have huniv : σ.sequences.biUnion List.toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_univ, iff_true]
    exact σ.covers v
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    exact (List.toFinset_card_of_nodup (σ.nodup S hS)).symm
  · intro S₁ hS₁ S₂ hS₂ hne
    change Disjoint S₁.toFinset S₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [List.mem_toFinset] at hv₁ hv₂
    exact σ.pairwiseDisjoint hS₁ hS₂ hne hv₁ hv₂

/-- On a finite node type `V`, the number of sequences in `σ` is at most `Fintype.card V`. -/
theorem card_sequences_le_card [Fintype V] (σ : BlockParallelSchedule V) :
    σ.sequences.card ≤ Fintype.card V := by
  rw [← σ.sum_length_sequences_eq_card, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun S hS ↦ List.length_pos_iff_ne_nil.mpr (σ.nonempty S hS)

/-- On a nonempty node type `V`, `σ.sequences.card = 1` if and only if `σ.toPeriodicSchedule`
is sequential. -/
theorem card_sequences_eq_one_iff_isSequential [Nonempty V] (σ : BlockParallelSchedule V) :
    σ.sequences.card = 1 ↔ σ.toPeriodicSchedule.IsSequential := by
  constructor
  · intro hcard
    obtain ⟨S, hSeq⟩ := Finset.card_eq_one.mp hcard
    have hcanon : σ.canonicalPeriod = S.length := by
      classical
      simp only [canonicalPeriod, hSeq, (Finset.singleton_nonempty S).ne_empty, ↓reduceIte,
        Finset.lcm_singleton, normalize_eq]
    have hlen : σ.toPeriodicSchedule.blocks.length = S.length := by
      rw [← PeriodicSchedule.period_eq_length, toPeriodicSchedule_period, hcanon]
    refine ⟨⟨σ.isFair_toPeriodicSchedule, ?_⟩, fun B hB ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rw [σ.mem_toPeriodicSchedule_blocks_getElem_iff hi] at hvi
      rw [σ.mem_toPeriodicSchedule_blocks_getElem_iff hj] at hvj
      obtain ⟨S₁, hS₁, hv₁⟩ := hvi
      obtain ⟨S₂, hS₂, hv₂⟩ := hvj
      rw [hSeq, Finset.mem_singleton] at hS₁ hS₂
      subst S₁
      subst S₂
      have hiS : i < S.length := hlen ▸ hi
      have hjS : j < S.length := hlen ▸ hj
      simp only [Nat.mod_eq_of_lt hiS, Nat.mod_eq_of_lt hjS] at hv₁ hv₂
      have heq := ((σ.nodup S (by simp [hSeq])).getElem_inj_iff).mp (hv₁.trans hv₂.symm)
      omega
    · rw [σ.card_block_toPeriodicSchedule hB, hcard]
  · rintro ⟨-, hcard1⟩
    have hpos : 0 < σ.toPeriodicSchedule.blocks.length := by
      rw [← PeriodicSchedule.period_eq_length, toPeriodicSchedule_period]
      exact σ.canonicalPeriod_pos_of_nonempty
    have hB := List.getElem_mem hpos
    rw [← σ.card_block_toPeriodicSchedule hB, hcard1 _ hB]

/-- On a finite node type `V`, `σ.sequences.card = Fintype.card V` if and only if
`σ.toPeriodicSchedule = parallelSchedule V`. -/
theorem card_sequences_eq_card_iff_eq_parallelSchedule [Fintype V]
    (σ : BlockParallelSchedule V) :
    σ.sequences.card = Fintype.card V ↔ σ.toPeriodicSchedule = parallelSchedule V := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · have hemp : σ.sequences = ∅ := by
      by_contra hne'
      obtain ⟨S, hS⟩ := Finset.ne_empty_iff_nonempty.mp hne'
      have hne_nil := σ.nonempty S hS
      obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil S hne_nil
      exact isEmptyElim v
    have hcanon : σ.canonicalPeriod = 0 := by
      classical simp [canonicalPeriod, hemp]
    have hnil : σ.toPeriodicSchedule.blocks = [] := by
      rw [← List.length_eq_zero_iff, ← PeriodicSchedule.period_eq_length,
        toPeriodicSchedule_period, hcanon]
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    simp only [hemp, Finset.card_empty, hcard0, true_iff]
    ext1
    rw [hnil, parallelSchedule_blocks_of_isEmpty]
  · constructor
    · intro hcard
      have hsum : ∑ S ∈ σ.sequences, S.length = ∑ _S ∈ σ.sequences, 1 := by
        rw [σ.sum_length_sequences_eq_card, ← hcard, Finset.card_eq_sum_ones]
      have hlen1 : ∀ S ∈ σ.sequences, S.length = 1 := by
        intro S hS
        by_contra hne1
        have hpos : 1 ≤ S.length := List.length_pos_iff_ne_nil.mpr (σ.nonempty S hS)
        have hgt : 1 < S.length := lt_of_le_of_ne hpos (Ne.symm hne1)
        have hlt_sum : ∑ _T ∈ σ.sequences, 1 < ∑ T ∈ σ.sequences, T.length :=
          Finset.sum_lt_sum (fun T hT ↦ List.length_pos_iff_ne_nil.mpr (σ.nonempty T hT))
            ⟨S, hS, hgt⟩
        omega
      have hcanon1 : σ.canonicalPeriod = 1 := by
        classical
        have hne_seq : σ.sequences ≠ ∅ := σ.sequences_nonempty_of_nonempty.ne_empty
        simp only [canonicalPeriod, hne_seq, ↓reduceIte]
        have hdvd1 : σ.sequences.lcm List.length ∣ 1 :=
          Finset.lcm_dvd fun S hS ↦ (hlen1 S hS).symm ▸ dvd_rfl
        exact Nat.eq_one_of_dvd_one hdvd1
      have hlen_blocks : σ.toPeriodicSchedule.blocks.length = 1 := by
        rw [← PeriodicSchedule.period_eq_length, toPeriodicSchedule_period, hcanon1]
      obtain ⟨B, hB⟩ := List.length_eq_one_iff.mp hlen_blocks
      have hBcard : B.card = Fintype.card V := by
        rw [σ.card_block_toPeriodicSchedule (by simp [hB]), hcard]
      have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B hBcard
      ext1
      rw [hB, hBuniv, parallelSchedule_blocks_of_nonempty]
    · intro heq
      have hmem : Finset.univ ∈ σ.toPeriodicSchedule.blocks := by
        rw [heq, parallelSchedule_blocks_of_nonempty]
        simp
      rw [← σ.card_block_toPeriodicSchedule hmem, Finset.card_univ]

end BlockParallelSchedule

private lemma forall_card_eq_of_equicardinal_blocks {V : Type*} {δ : PeriodicSchedule V}
    {c : ℕ} (hc : ∀ B ∈ δ.blocks, B.card = c) (hpos : 0 < δ.blocks.length) : 0 < c := by
  have hB := List.getElem_mem hpos
  rw [← hc _ hB]
  exact (δ.nonempty _ hB).card_pos

/-- **Exact intersection theorem**: a periodic update schedule `δ` is both block-parallel and
block-sequential if and only if `δ` is block-sequential with equicardinal blocks. -/
theorem isBlockParallel_and_isBlockSequential_iff {V : Type*} (δ : PeriodicSchedule V) :
    δ.IsBlockParallel ∧ δ.IsBlockSequential ↔
      δ.IsBlockSequential ∧ ∃ c : ℕ, ∀ B ∈ δ.blocks, B.card = c := by
  constructor
  · rintro ⟨⟨σ, rfl⟩, hseq⟩
    exact ⟨hseq, σ.sequences.card, fun B hB ↦ σ.card_block_toPeriodicSchedule hB⟩
  · rintro ⟨hseq, c, hc⟩
    refine ⟨?_, hseq⟩
    rcases Nat.eq_zero_or_pos δ.blocks.length with hzero | hpos
    · have hnil : δ.blocks = [] := List.length_eq_zero_iff.mp hzero
      have hemp : IsEmpty V := ⟨fun v ↦ by
        obtain ⟨B, hB, _⟩ := hseq.isFair v
        rw [hnil] at hB
        cases hB⟩
      let σ : BlockParallelSchedule V :=
        { sequences := ∅
          nonempty _ h := by cases h
          nodup _ h := by cases h
          pairwiseDisjoint _ h := by cases h
          covers v := isEmptyElim v }
      refine ⟨σ, ?_⟩
      ext1
      have hcanon : σ.canonicalPeriod = 0 := by
        classical simp [BlockParallelSchedule.canonicalPeriod, σ]
      have hnil' : σ.toPeriodicSchedule.blocks = [] := by
        rw [← List.length_eq_zero_iff, ← PeriodicSchedule.period_eq_length,
          σ.toPeriodicSchedule_period, hcanon]
      rw [hnil, hnil']
    · classical
      let p := δ.blocks.length
      have hcpos : 0 < c := forall_card_eq_of_equicardinal_blocks hc hpos
      let psi : ∀ k : Fin p, Fin c ≃ δ.blocks[k.val]'k.isLt := fun k ↦
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_coe]
          exact hc _ (List.getElem_mem k.isLt))).symm
      let S : Fin c → List V := fun j ↦ (List.finRange p).map fun k ↦ (psi k j).val
      have hS_len : ∀ j, (S j).length = p := fun j ↦ by simp [S]
      have hS_nodup : ∀ j, (S j).Nodup := fun j ↦ by
        refine (List.nodup_finRange p).map ?_
        intro k₁ k₂ heq
        by_contra hne
        have hk_ne : k₁.val ≠ k₂.val := Fin.val_ne_of_ne hne
        have hdisj := hseq.disjoint_getElem k₁.isLt k₂.isLt hk_ne
        have hm₁ : (psi k₁ j).val ∈ δ.blocks[k₁.val]'k₁.isLt := (psi k₁ j).property
        have hm₂ : (psi k₂ j).val ∈ δ.blocks[k₂.val]'k₂.isLt := (psi k₂ j).property
        have hveq : (psi k₁ j).val = (psi k₂ j).val := heq
        rw [hveq] at hm₁
        exact Finset.disjoint_left.mp hdisj hm₁ hm₂
      let σ : BlockParallelSchedule V :=
        { sequences := (Finset.univ : Finset (Fin c)).image S
          nonempty T hT := by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
            rw [← List.length_pos_iff_ne_nil, hS_len j]
            exact hpos
          nodup T hT := by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
            exact hS_nodup j
          pairwiseDisjoint := by
            intro T₁ hT₁ T₂ hT₂ hne
            obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hT₁
            obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hT₂
            have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg S h)
            rw [List.Disjoint]
            intro v hv₁ hv₂
            simp only [S, List.mem_map, List.mem_finRange, true_and] at hv₁ hv₂
            obtain ⟨k₁, hk₁⟩ := hv₁
            obtain ⟨k₂, hk₂⟩ := hv₂
            have hk_eq : k₁ = k₂ := by
              by_contra hkne
              have hdisj := hseq.disjoint_getElem k₁.isLt k₂.isLt (Fin.val_ne_of_ne hkne)
              exact Finset.disjoint_left.mp hdisj (hk₁ ▸ (psi k₁ j₁).property) (hk₂ ▸
                  (psi k₂ j₂).property)
            subst hk_eq
            have hj_eq : j₁ = j₂ := (psi k₁).injective (Subtype.ext (hk₁.trans hk₂.symm))
            exact hj_ne hj_eq
          covers v := by
            obtain ⟨B, hB, hvB⟩ := hseq.isFair v
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
            let k' : Fin p := ⟨k, hk⟩
            let j := (psi k').symm ⟨v, hvB⟩
            refine ⟨S j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
            simp only [S, List.mem_map, List.mem_finRange, true_and]
            refine ⟨k', ?_⟩
            simp [j] }
      have hcanon : σ.canonicalPeriod = p := by
        have hmem0 : S ⟨0, hcpos⟩ ∈ σ.sequences :=
          Finset.mem_image.mpr ⟨⟨0, hcpos⟩, Finset.mem_univ _, rfl⟩
        have hne_seq : σ.sequences ≠ ∅ := Finset.ne_empty_of_mem hmem0
        simp only [BlockParallelSchedule.canonicalPeriod, hne_seq, ↓reduceIte]
        have hdvd1 : σ.sequences.lcm List.length ∣ p := by
          refine Finset.lcm_dvd fun T hT ↦ ?_
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
          rw [hS_len j]
        have hdvd2 : (S ⟨0, hcpos⟩).length ∣ σ.sequences.lcm List.length :=
          Finset.dvd_lcm hmem0
        rw [hS_len ⟨0, hcpos⟩] at hdvd2
        exact Nat.dvd_antisymm hdvd1 hdvd2
      refine ⟨σ, ?_⟩
      ext1
      have hlen_eq : σ.toPeriodicSchedule.blocks.length = δ.blocks.length := by
        rw [← PeriodicSchedule.period_eq_length, σ.toPeriodicSchedule_period, hcanon]
      refine List.ext_getElem hlen_eq.symm fun k hk1 hk2 ↦ ?_
      refine Finset.ext fun v ↦ ?_
      rw [σ.mem_toPeriodicSchedule_blocks_getElem_iff hk2 v]
      have hpsi : ∀ (j' : Fin c) (h : k < (List.finRange p).length),
          (psi ((List.finRange p)[k]'h) j').val = (psi ⟨k, hk1⟩ j').val :=
        fun j' h ↦ congrArg (fun idx ↦ (psi idx j').val) (by simp : (List.finRange p)[k]'h =
            ⟨k, hk1⟩)
      constructor
      · intro hv
        let k' : Fin p := ⟨k, hk1⟩
        let j := (psi k').symm ⟨v, hv⟩
        refine ⟨S j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
        have hkmod : k % (S j).length = k := Nat.mod_eq_of_lt ((hS_len j).symm ▸ hk1)
        simp only [S, hkmod, List.getElem_map, hpsi]
        simp [k', j]
      · rintro ⟨T, hT, hTv⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
        have hkmod : k % (S j).length = k := Nat.mod_eq_of_lt ((hS_len j).symm ▸ hk1)
        simp only [S, hkmod, List.getElem_map, hpsi] at hTv
        exact hTv ▸ (psi ⟨k, hk1⟩ j).property

/-- On every finite node type `V`, there exists a schedule that is both block-parallel and
block-sequential. -/
theorem exists_isBlockParallel_and_isBlockSequential {V : Type*} [Finite V] :
    ∃ δ : PeriodicSchedule V, δ.IsBlockParallel ∧ δ.IsBlockSequential := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨parallelSchedule V, (isBlockParallel_and_isBlockSequential_iff _).mpr
    ⟨isBlockSequential_parallelSchedule, ?_⟩⟩
  rcases isEmpty_or_nonempty V with hempty | hne
  · exact ⟨0, fun B hB ↦ by simp at hB⟩
  · refine ⟨Fintype.card V, fun B hB ↦ ?_⟩
    simp only [parallelSchedule_blocks_of_nonempty, List.mem_singleton] at hB
    rw [hB, Finset.card_univ]

/-- On `Fin 3`, the explicit fair schedule `[{0, 1}, {1, 2}, {0, 1, 2}, {0, 1, 2}, {0, 1}, {1, 2}]`
is neither block-sequential nor block-parallel. -/
theorem exists_fin_three_isFair_not_isBlockSequential_not_isBlockParallel :
    ∃ δ : PeriodicSchedule (Fin 3),
      δ.IsFair ∧ ¬ δ.IsBlockSequential ∧ ¬ δ.IsBlockParallel := by
  let δ : PeriodicSchedule (Fin 3) :=
    { blocks := [{0, 1}, {1, 2}, {0, 1, 2}, {0, 1, 2}, {0, 1}, {1, 2}]
      nonempty B hB := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨{0, 1}, by simp [δ], by decide⟩
    · exact ⟨{0, 1}, by simp [δ], by decide⟩
    · exact ⟨{1, 2}, by simp [δ], by decide⟩
  · intro hseq
    have hdisj := hseq.disjoint_getElem (k₁ := 0) (k₂ := 1) (by decide) (by decide) (by decide)
    exact Finset.disjoint_left.mp hdisj (by decide : (1 : Fin 3) ∈ δ.blocks[0])
      (by decide : (1 : Fin 3) ∈ δ.blocks[1])
  · rintro ⟨σ, hσ⟩
    have hc0 : ({0, 1} : Finset (Fin 3)).card = σ.sequences.card :=
      σ.card_block_toPeriodicSchedule (hσ ▸ by simp [δ])
    have hc2 : ({0, 1, 2} : Finset (Fin 3)).card = σ.sequences.card :=
      σ.card_block_toPeriodicSchedule (hσ ▸ by simp [δ])
    have hcard0 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hcard2 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    omega

/-- Whenever `3 ≤ Fintype.card V`, there exists a fair periodic update schedule on `V` that is
neither block-sequential nor block-parallel. -/
theorem exists_isFair_not_isBlockSequential_not_isBlockParallel_of_three_le_card
    {V : Type*} [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    ∃ δ : PeriodicSchedule V, δ.IsFair ∧ ¬ δ.IsBlockSequential ∧ ¬ δ.IsBlockParallel := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b, c, hbc⟩ := exists_pair_ne V
  let δ : PeriodicSchedule V :=
    { blocks := [{b, c}, Finset.univ]
      nonempty B hB := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact ⟨b, by simp⟩
        · exact ⟨b, Finset.mem_univ b⟩ }
  refine ⟨δ, ?_, ?_, ?_⟩
  · exact fun v ↦ ⟨Finset.univ, by simp [δ], Finset.mem_univ v⟩
  · intro hseq
    have hdisj := hseq.disjoint_getElem (k₁ := 0) (k₂ := 1)
      (by simp [δ]) (by simp [δ]) (by decide)
    exact Finset.disjoint_left.mp hdisj
      (by simp [δ] : b ∈ δ.blocks[0]'(by simp [δ]))
      (by simp [δ] : b ∈ δ.blocks[1]'(by simp [δ]))
  · rintro ⟨σ, hσ⟩
    have hc0 : ({b, c} : Finset V).card = σ.sequences.card :=
      σ.card_block_toPeriodicSchedule (hσ ▸ by simp [δ])
    have hc1 : (Finset.univ : Finset V).card = σ.sequences.card :=
      σ.card_block_toPeriodicSchedule (hσ ▸ by simp [δ])
    rw [Finset.card_pair hbc] at hc0
    rw [Finset.card_univ] at hc1
    omega

end BlockParallel

end PaperLib.Dynamics
