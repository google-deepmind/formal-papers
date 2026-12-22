module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Cyclic Block Coordinate Ascent and Localized Tseng Convergence

General convergence theory for cyclic block coordinate ascent (BCA) on finite Cartesian products
`∀ i : Fin k, E i` over block constraint sets `C : ∀ i : Fin k, Set (E i)` (Luenberger 1984;
Tseng 2001, *Journal of Optimization Theory and Applications* 109(3), 475–494):

- **Block and coordinatewise optimality**: `Optimization.IsBlockMaximizer`,
  `Optimization.IsCoordMaximizer`, `Optimization.HasUniqueBlockMaximizerAt`, uniqueness transfer,
  and strict-concavity sufficiency (`Optimization.hasUniqueBlockMaximizerAt_of_strictConcaveOn`).
- **Cyclic BCA sequences and deterministic constructor**: `Optimization.IsCyclicBCASeq`, explicit
  sweeps `Optimization.cyclicBCAStage` and iterates `Optimization.cyclicBCASeq` from block update
  maps, and invariant-set bridges (`Optimization.isCyclicBCASeq_cyclicBCASeq`,
  `Optimization.isCyclicBCASeq_cyclicBCASeq_of_mem_pi`).
- **Monotonicity, objective convergence, and localized Tseng stationarity**: stage/iterate
  feasibility and monotone ascent, common objective limit
  (`Optimization.exists_tendsto_objective_of_isCyclicBCASeq`), subsequential convergence
  (`Optimization.exists_subseq_tendsto_of_isCyclicBCASeq`), and coordinatewise optimality of any
  subsequential limit or cluster point where the first `k - 1` blocks (`j.val + 1 < k`) admit
  unique block maximizers (`Optimization.isCoordMaximizer_of_subseq_tendsto`,
  `Optimization.isCoordMaximizer_of_mapClusterPt`,
  `Optimization.isCoordMaximizer_of_mapClusterPt_mem`).
- **Concrete witnesses and sharpness**: a two-block strictly concave quadratic witness on
  `[-1, 1]^2` (`Optimization.twoBlockQuad_convergence_witness`) and a three-block smooth
  multilinear counterexample on `[0, 1]^3` (`Optimization.threeBlockSharpness_witness`).

## Main declarations

- `Optimization.IsBlockMaximizer`, `Optimization.IsCoordMaximizer`,
  `Optimization.HasUniqueBlockMaximizerAt`,
  `Optimization.hasUniqueBlockMaximizerAt_of_strictConcaveOn`.
- `Optimization.IsCyclicBCASeq`, `Optimization.cyclicBCASeq`, `Optimization.cyclicBCAStage`,
  `Optimization.isCyclicBCASeq_cyclicBCASeq`,
  `Optimization.isCyclicBCASeq_cyclicBCASeq_of_mem_pi`.
- `Optimization.exists_tendsto_objective_of_isCyclicBCASeq`,
  `Optimization.exists_mapClusterPt_of_isCyclicBCASeq`,
  `Optimization.exists_subseq_tendsto_of_isCyclicBCASeq`.
- `Optimization.isCoordMaximizer_of_subseq_tendsto`,
  `Optimization.isCoordMaximizer_of_subseq_tendsto_of_forall_unique`,
  `Optimization.isCoordMaximizer_of_subseq_tendsto_mem`,
  `Optimization.isCoordMaximizer_of_mapClusterPt`,
  `Optimization.isCoordMaximizer_of_mapClusterPt_mem`,
  `Optimization.exists_isCoordMaximizer_subseq_tendsto`.
- `Optimization.twoBlockQuad_convergence_witness`, `Optimization.threeBlockSharpness_witness`.

## References

* Mary Chriselda Antony Oliver, Emmanuel Hartman, Tom Needham, *Conic Formulations of Transport
  Metrics for Unbalanced Measure Networks and Hypernetworks*, arXiv:2508.10888 (2026) (source
  licensed under CC0 1.0).
-/

public section

namespace Optimization

section Maximizers

variable {k : ℕ} {E : Fin k → Type*}

/-- Point `x` maximizes objective `F` with respect to block coordinate `i` over `C i`, keeping all
other coordinates fixed. -/
def IsBlockMaximizer (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i)) (i : Fin k)
    (x : ∀ j, E j) : Prop :=
  x i ∈ C i ∧ ∀ y ∈ C i, F (Function.update x i y) ≤ F x

/-- Point `x` is a coordinatewise maximizer of `F` over the product constraint set if it maximizes
`F` along every block coordinate individually. -/
def IsCoordMaximizer (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i)) (x : ∀ j, E j) : Prop :=
  ∀ i, IsBlockMaximizer F C i x

/-- The slice `y ↦ F (Function.update x i y)` admits a unique maximizer over `C i`. -/
def HasUniqueBlockMaximizerAt (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i)) (i : Fin k)
    (x : ∀ j, E j) : Prop :=
  ∃ y ∈ C i, (∀ z ∈ C i, F (Function.update x i z) ≤ F (Function.update x i y)) ∧
    ∀ z ∈ C i, F (Function.update x i y) ≤ F (Function.update x i z) → z = y

section MaximizerAPI

variable {F : (∀ i, E i) → ℝ} {C : ∀ i, Set (E i)} {i : Fin k} {x z w : ∀ j, E j}

theorem isBlockMaximizer_def (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i)) (i : Fin k)
    (x : ∀ j, E j) :
    IsBlockMaximizer F C i x =
      (x i ∈ C i ∧ ∀ y ∈ C i, F (Function.update x i y) ≤ F x) := by rfl

@[simp, grind =]
theorem isBlockMaximizer_iff :
    IsBlockMaximizer F C i x ↔
      x i ∈ C i ∧ ∀ y ∈ C i, F (Function.update x i y) ≤ F x := by rfl

/-- Feasibility of the `i`-th coordinate of a block maximizer. -/
theorem IsBlockMaximizer.mem (h : IsBlockMaximizer F C i x) : x i ∈ C i := h.1

/-- Optimality inequality of a block maximizer against any feasible coordinate update. -/
theorem IsBlockMaximizer.le_update (h : IsBlockMaximizer F C i x) {y : E i} (hy : y ∈ C i) :
    F (Function.update x i y) ≤ F x := h.2 y hy

/-- If `x` is a block-`i` maximizer and `z` agrees with `x` outside block `i` with `z i ∈ C i`,
then `F z ≤ F x`. -/
theorem IsBlockMaximizer.le_of_eq_of_ne (h : IsBlockMaximizer F C i x) (hz : z i ∈ C i)
    (heq : ∀ j ≠ i, x j = z j) : F z ≤ F x := by
  have hupd : Function.update x i (z i) = z := by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, heq j hji]
  exact hupd ▸ h.le_update hz

theorem isCoordMaximizer_def (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i)) (x : ∀ j, E j) :
    IsCoordMaximizer F C x = ∀ i, IsBlockMaximizer F C i x := by rfl

@[simp, grind =]
theorem isCoordMaximizer_iff : IsCoordMaximizer F C x ↔ ∀ j, IsBlockMaximizer F C j x := by rfl

/-- Every coordinatewise maximizer lies in `Set.pi Set.univ C`. -/
theorem IsCoordMaximizer.mem_pi (h : IsCoordMaximizer F C x) : x ∈ Set.pi Set.univ C :=
  fun j _ ↦ (h j).1

/-- Any global maximizer of `F` on `Set.pi Set.univ C` is a coordinatewise maximizer. -/
theorem isCoordMaximizer_of_isMaxOn (hx : x ∈ Set.pi Set.univ C)
    (hmax : IsMaxOn F (Set.pi Set.univ C) x) : IsCoordMaximizer F C x := by
  refine fun j ↦ ⟨hx j (Set.mem_univ j), fun y hy ↦ hmax (fun l _ ↦ ?_)⟩
  by_cases hlj : l = j
  · subst hlj; simpa using hy
  · simp [Function.update_of_ne hlj, hx l (Set.mem_univ l)]

theorem hasUniqueBlockMaximizerAt_def (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i)) (i : Fin k)
    (x : ∀ j, E j) :
    HasUniqueBlockMaximizerAt F C i x =
      (∃ y ∈ C i, (∀ z ∈ C i, F (Function.update x i z) ≤ F (Function.update x i y)) ∧
        ∀ z ∈ C i, F (Function.update x i y) ≤ F (Function.update x i z) → z = y) := by rfl

@[simp, grind =]
theorem hasUniqueBlockMaximizerAt_iff :
    HasUniqueBlockMaximizerAt F C i x ↔
      ∃ y ∈ C i, (∀ z ∈ C i, F (Function.update x i z) ≤ F (Function.update x i y)) ∧
        ∀ z ∈ C i, F (Function.update x i y) ≤ F (Function.update x i z) → z = y := by rfl

/-- If `x` is a block-`i` maximizer at which the block-`i` maximizer is unique, then any point `w`
agreeing with `x` outside block `i` with `w i ∈ C i` and `F x ≤ F w` equals `x`. -/
theorem HasUniqueBlockMaximizerAt.eq_of_isBlockMaximizer
    (huniq : HasUniqueBlockMaximizerAt F C i x) (hmax : IsBlockMaximizer F C i x)
    (hw : w i ∈ C i) (hother : ∀ j ≠ i, w j = x j) (hle : F x ≤ F w) : w = x := by
  rcases huniq with ⟨y, hyC, _, hy_uniq⟩
  have hx_eq : Function.update x i (x i) = x := Function.update_eq_self i x
  have hw_eq : Function.update x i (w i) = w := by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, (hother j hji).symm]
  have hxy : x i = y := hy_uniq (x i) hmax.1 (hx_eq.symm ▸ hmax.2 y hyC)
  have hwy : w i = y := by
    apply hy_uniq (w i) hw
    rw [← hxy, hx_eq, hw_eq]; exact hle
  ext j; by_cases hji : j = i
  · subst hji; exact hwy.trans hxy.symm
  · exact hother j hji

/-- A continuous strictly concave block slice on a nonempty compact convex set admits a unique
block maximizer. -/
theorem hasUniqueBlockMaximizerAt_of_strictConcaveOn
    [AddCommGroup (E i)] [Module ℝ (E i)] [TopologicalSpace (E i)]
    (hC : IsCompact (C i)) (hne : (C i).Nonempty)
    (hcont : ContinuousOn (fun y ↦ F (Function.update x i y)) (C i))
    (hconc : StrictConcaveOn ℝ (C i) (fun y ↦ F (Function.update x i y))) :
    HasUniqueBlockMaximizerAt F C i x := by
  obtain ⟨y, hyC, hymax⟩ := hC.exists_isMaxOn hne hcont
  refine ⟨y, hyC, fun z hz ↦ hymax hz, fun z hz hle ↦ ?_⟩
  by_contra hzy
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_le : F (Function.update x i ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y)) ≤
      F (Function.update x i y) := hymax (hconc.1 hz hyC hhalf.le hhalf.le hsum)
  have hstrict := hconc.2 hz hyC hzy hhalf hhalf hsum
  simp only [smul_eq_mul] at hstrict
  linarith

end MaximizerAPI

end Maximizers

section CyclicSequence

variable {k : ℕ} {E : Fin k → Type*}

/-- Relational specification of a cyclic block coordinate ascent sequence `x` with intermediate
within-cycle stages `stage n : Fin (k + 1) → ∀ i, E i`. -/
def IsCyclicBCASeq (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i))
    (x : ℕ → ∀ i, E i) (stage : ℕ → Fin (k + 1) → ∀ i, E i) : Prop :=
  (∀ n, stage n 0 = x n) ∧
  (∀ n, stage n (Fin.last k) = x (n + 1)) ∧
  (∀ n i, stage n 0 i ∈ C i) ∧
  (∀ n (j : Fin k),
    (∀ i ≠ j, stage n j.succ i = stage n j.castSucc i) ∧
      IsBlockMaximizer F C j (stage n j.succ))

theorem isCyclicBCASeq_def (F : (∀ i, E i) → ℝ) (C : ∀ i, Set (E i))
    (x : ℕ → ∀ i, E i) (stage : ℕ → Fin (k + 1) → ∀ i, E i) :
    IsCyclicBCASeq F C x stage =
      ((∀ n, stage n 0 = x n) ∧ (∀ n, stage n (Fin.last k) = x (n + 1)) ∧
      (∀ n i, stage n 0 i ∈ C i) ∧
      (∀ n (j : Fin k), (∀ i ≠ j, stage n j.succ i = stage n j.castSucc i) ∧
        IsBlockMaximizer F C j (stage n j.succ))) := by rfl

section SeqProjections

variable {F : (∀ i, E i) → ℝ} {C : ∀ i, Set (E i)}
  {x : ℕ → ∀ i, E i} {stage : ℕ → Fin (k + 1) → ∀ i, E i}

@[simp, grind =]
theorem isCyclicBCASeq_iff :
    IsCyclicBCASeq F C x stage ↔
      (∀ n, stage n 0 = x n) ∧ (∀ n, stage n (Fin.last k) = x (n + 1)) ∧
      (∀ n i, stage n 0 i ∈ C i) ∧
      (∀ n (j : Fin k), (∀ i ≠ j, stage n j.succ i = stage n j.castSucc i) ∧
        IsBlockMaximizer F C j (stage n j.succ)) := by rfl

/-- Stage `0` of cycle `n` equals `x n`. -/
theorem IsCyclicBCASeq.stage_zero (h : IsCyclicBCASeq F C x stage) (n : ℕ) :
    stage n 0 = x n := h.1 n

/-- The final stage `Fin.last k` of cycle `n` equals `x (n + 1)`. -/
theorem IsCyclicBCASeq.stage_last (h : IsCyclicBCASeq F C x stage) (n : ℕ) :
    stage n (Fin.last k) = x (n + 1) := h.2.1 n

/-- Initial stage membership in each block constraint set. -/
theorem IsCyclicBCASeq.stage_zero_mem (h : IsCyclicBCASeq F C x stage) (n : ℕ) (i : Fin k) :
    stage n 0 i ∈ C i := h.2.2.1 n i

/-- Non-updated coordinates remain unchanged across stage transition `j`. -/
theorem IsCyclicBCASeq.stage_succ_eq_of_ne (h : IsCyclicBCASeq F C x stage) (n : ℕ) (j i : Fin k)
    (hne : i ≠ j) : stage n j.succ i = stage n j.castSucc i := (h.2.2.2 n j).1 i hne

/-- Stage `j.succ` maximizes `F` with respect to block `j`. -/
theorem IsCyclicBCASeq.isBlockMaximizer_stage_succ (h : IsCyclicBCASeq F C x stage) (n : ℕ)
    (j : Fin k) : IsBlockMaximizer F C j (stage n j.succ) := (h.2.2.2 n j).2

end SeqProjections

private def cyclicBCASweep (upd : (j : Fin k) → (∀ i, E i) → E j) (z : ∀ i, E i) :
    Fin (k + 1) → ∀ i, E i :=
  Fin.induction z (fun j w ↦ Function.update w j (upd j w))

/-- Deterministic outer iterate sequence generated by applying block update maps `upd 0, …,
upd (k - 1)` cyclically from initial point `x₀`. -/
def cyclicBCASeq (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) : ℕ → ∀ i, E i
  | 0 => x₀
  | n + 1 => cyclicBCASweep upd (cyclicBCASeq upd x₀ n) (Fin.last k)

/-- Deterministic within-cycle stage trajectory during cycle `n` from initial point `x₀` under
block update maps `upd`. -/
def cyclicBCAStage (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) (n : ℕ) :
    Fin (k + 1) → ∀ i, E i :=
  cyclicBCASweep upd (cyclicBCASeq upd x₀ n)

@[simp, grind =]
theorem cyclicBCASeq_zero (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) :
    cyclicBCASeq upd x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem cyclicBCASeq_succ (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) (n : ℕ) :
    cyclicBCASeq upd x₀ (n + 1) = cyclicBCAStage upd x₀ n (Fin.last k) := by rfl

@[simp, grind =]
theorem cyclicBCAStage_zero (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) (n : ℕ) :
    cyclicBCAStage upd x₀ n 0 = cyclicBCASeq upd x₀ n := by
  simp [cyclicBCAStage, cyclicBCASweep]

@[simp, grind =]
theorem cyclicBCAStage_succ (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) (n : ℕ)
    (j : Fin k) :
    cyclicBCAStage upd x₀ n j.succ =
      Function.update (cyclicBCAStage upd x₀ n j.castSucc) j
        (upd j (cyclicBCAStage upd x₀ n j.castSucc)) := by
  simp [cyclicBCAStage, cyclicBCASweep]

/-- The final stage of cycle `n` agrees with the `(n + 1)`-st outer iterate. -/
theorem cyclicBCAStage_last (upd : (j : Fin k) → (∀ i, E i) → E j) (x₀ : ∀ i, E i) (n : ℕ) :
    cyclicBCAStage upd x₀ n (Fin.last k) = cyclicBCASeq upd x₀ (n + 1) := by rfl

private lemma cyclicBCASweep_mem_of_invariant {S : Set (∀ i, E i)}
    {upd : (j : Fin k) → (∀ i, E i) → E j} {z : ∀ i, E i} (hz : z ∈ S)
    (hinv : ∀ w ∈ S, ∀ j : Fin k, Function.update w j (upd j w) ∈ S) :
    ∀ m : Fin (k + 1), cyclicBCASweep upd z m ∈ S :=
  Fin.induction hz (fun j ih ↦ by
    simpa only [cyclicBCASweep, Fin.induction_succ] using hinv _ ih j)

/-- If `S` contains `x₀` and is closed under every single-block update `z ↦ update z j (upd j z)`,
then every outer iterate `cyclicBCASeq upd x₀ n` remains in `S`. -/
theorem cyclicBCASeq_mem_of_invariant {S : Set (∀ i, E i)}
    {upd : (j : Fin k) → (∀ i, E i) → E j} {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ S)
    (hinv : ∀ z ∈ S, ∀ j : Fin k, Function.update z j (upd j z) ∈ S) :
    ∀ n : ℕ, cyclicBCASeq upd x₀ n ∈ S
  | 0 => hx₀
  | n + 1 =>
    cyclicBCASweep_mem_of_invariant (cyclicBCASeq_mem_of_invariant hx₀ hinv n) hinv (Fin.last k)

/-- If `S` contains `x₀` and is closed under every single-block update, then every intermediate
stage `cyclicBCAStage upd x₀ n m` remains in `S`. -/
theorem cyclicBCAStage_mem_of_invariant {S : Set (∀ i, E i)}
    {upd : (j : Fin k) → (∀ i, E i) → E j} {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ S)
    (hinv : ∀ z ∈ S, ∀ j : Fin k, Function.update z j (upd j z) ∈ S) (n : ℕ)
    (m : Fin (k + 1)) : cyclicBCAStage upd x₀ n m ∈ S :=
  cyclicBCASweep_mem_of_invariant (cyclicBCASeq_mem_of_invariant hx₀ hinv n) hinv m

/-- Deterministic block update rules preserving an invariant subset `S ⊆ Set.pi Set.univ C` and
achieving block optimality on `S` generate a valid `IsCyclicBCASeq`. -/
theorem isCyclicBCASeq_cyclicBCASeq {F : (∀ i, E i) → ℝ} {C : ∀ i, Set (E i)}
    {S : Set (∀ i, E i)} {upd : (j : Fin k) → (∀ i, E i) → E j} {x₀ : ∀ i, E i}
    (hS : S ⊆ Set.pi Set.univ C) (hx₀ : x₀ ∈ S)
    (hinv : ∀ z ∈ S, ∀ j : Fin k, Function.update z j (upd j z) ∈ S)
    (hmax : ∀ z ∈ S, ∀ j : Fin k, IsBlockMaximizer F C j (Function.update z j (upd j z))) :
    IsCyclicBCASeq F C (cyclicBCASeq upd x₀) (cyclicBCAStage upd x₀) := by
  refine ⟨fun n ↦ cyclicBCAStage_zero upd x₀ n, fun n ↦ cyclicBCAStage_last upd x₀ n,
    fun n i ↦ hS (cyclicBCAStage_mem_of_invariant hx₀ hinv n 0) i (Set.mem_univ i),
    fun n j ↦ ?_⟩
  have hmem := cyclicBCAStage_mem_of_invariant hx₀ hinv n j.castSucc
  rw [cyclicBCAStage_succ]
  exact ⟨fun i hne ↦ Function.update_of_ne hne _ _, hmax _ hmem j⟩

/-- Specialization of `isCyclicBCASeq_cyclicBCASeq` to `S = Set.pi Set.univ C`: block optimality
automatically preserves membership in `Set.pi Set.univ C`. -/
theorem isCyclicBCASeq_cyclicBCASeq_of_mem_pi {F : (∀ i, E i) → ℝ} {C : ∀ i, Set (E i)}
    {upd : (j : Fin k) → (∀ i, E i) → E j} {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hmax : ∀ z ∈ Set.pi Set.univ C, ∀ j : Fin k,
      IsBlockMaximizer F C j (Function.update z j (upd j z))) :
    IsCyclicBCASeq F C (cyclicBCASeq upd x₀) (cyclicBCAStage upd x₀) := by
  refine isCyclicBCASeq_cyclicBCASeq Set.Subset.rfl hx₀ (fun z hz j i _ ↦ ?_) hmax
  by_cases hij : i = j
  · subst hij; simpa using (hmax z hz i).mem
  · simp [Function.update_of_ne hij, hz i (Set.mem_univ i)]

end CyclicSequence

section Monotonicity

variable {k : ℕ} {E : Fin k → Type*} {F : (∀ i, E i) → ℝ} {C : ∀ i, Set (E i)}
  {x : ℕ → ∀ i, E i} {stage : ℕ → Fin (k + 1) → ∀ i, E i}

/-- Every within-cycle stage of a cyclic BCA sequence lies in `Set.pi Set.univ C`. -/
theorem IsCyclicBCASeq.stage_mem_pi (h : IsCyclicBCASeq F C x stage) (n : ℕ) :
    ∀ m : Fin (k + 1), stage n m ∈ Set.pi Set.univ C := by
  refine Fin.induction (fun i _ ↦ h.stage_zero_mem n i) (fun j ih i _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; exact (h.isBlockMaximizer_stage_succ n i).mem
  · rw [h.stage_succ_eq_of_ne n j i hij]; exact ih i (Set.mem_univ i)

/-- Every outer iterate of a cyclic BCA sequence lies in `Set.pi Set.univ C`. -/
theorem IsCyclicBCASeq.iter_mem_pi (h : IsCyclicBCASeq F C x stage) (n : ℕ) :
    x n ∈ Set.pi Set.univ C := by
  rw [← h.stage_zero n]; exact h.stage_mem_pi n 0

/-- Each individual block update in a cyclic BCA sweep is nondecreasing in objective value. -/
theorem IsCyclicBCASeq.le_stage_succ (h : IsCyclicBCASeq F C x stage) (n : ℕ) (j : Fin k) :
    F (stage n j.castSucc) ≤ F (stage n j.succ) :=
  (h.isBlockMaximizer_stage_succ n j).le_of_eq_of_ne
    (h.stage_mem_pi n j.castSucc j (Set.mem_univ j))
    (fun i hne ↦ h.stage_succ_eq_of_ne n j i hne)

/-- Within each cycle `n`, the stage objective values `m ↦ F (stage n m)` are monotone. -/
theorem IsCyclicBCASeq.monotone_stage (h : IsCyclicBCASeq F C x stage) (n : ℕ) :
    Monotone (fun m : Fin (k + 1) ↦ F (stage n m)) :=
  Fin.monotone_iff_le_succ.mpr (h.le_stage_succ n)

/-- Every stage `m` in cycle `n` has objective value at least `F (x n)`. -/
theorem IsCyclicBCASeq.le_stage (h : IsCyclicBCASeq F C x stage) (n : ℕ) (m : Fin (k + 1)) :
    F (x n) ≤ F (stage n m) := by
  rw [← h.stage_zero n]; exact h.monotone_stage n (Fin.zero_le m)

/-- Every stage `m` in cycle `n` has objective value at most `F (x (n + 1))`. -/
theorem IsCyclicBCASeq.stage_le_succ_iter (h : IsCyclicBCASeq F C x stage) (n : ℕ)
    (m : Fin (k + 1)) : F (stage n m) ≤ F (x (n + 1)) := by
  rw [← h.stage_last n]; exact h.monotone_stage n (Fin.le_last m)

/-- One full cycle of BCA never decreases the objective value. -/
theorem IsCyclicBCASeq.le_succ_iter (h : IsCyclicBCASeq F C x stage) (n : ℕ) :
    F (x n) ≤ F (x (n + 1)) :=
  (h.le_stage n 0).trans (h.stage_le_succ_iter n 0)

/-- The sequence of outer-iterate objective values `n ↦ F (x n)` is monotone nondecreasing. -/
theorem IsCyclicBCASeq.monotone_objective (h : IsCyclicBCASeq F C x stage) :
    Monotone (fun n ↦ F (x n)) :=
  monotone_nat_of_le_succ h.le_succ_iter

end Monotonicity

section Convergence

variable {k : ℕ} {E : Fin k → Type*} [∀ i, TopologicalSpace (E i)]
  {F : (∀ i, E i) → ℝ} {C : ∀ i, Set (E i)}
  {x : ℕ → ∀ i, E i} {stage : ℕ → Fin (k + 1) → ∀ i, E i}

/-- When all block constraint sets `C i` are compact and `F` is continuous on their product, the
objective values `F (x n)` and all stage objective sequences `F (stage n m)` converge to a common
finite limit `fStar`. -/
theorem exists_tendsto_objective_of_isCyclicBCASeq (hC : ∀ i, IsCompact (C i))
    (hF : ContinuousOn F (Set.pi Set.univ C)) (hBCA : IsCyclicBCASeq F C x stage) :
    ∃ fStar : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (nhds fStar) ∧
      ∀ m : Fin (k + 1), Filter.Tendsto (fun n ↦ F (stage n m)) Filter.atTop (nhds fStar) := by
  have hbdd : BddAbove (Set.range (fun n ↦ F (x n))) := by
    refine ((isCompact_univ_pi hC).bddAbove_image hF).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨x n, hBCA.iter_mem_pi n, rfl⟩
  have hlim := tendsto_atTop_ciSup hBCA.monotone_objective hbdd
  have hlim_shift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  exact ⟨⨆ n, F (x n), hlim, fun m ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hlim_shift
    (fun n ↦ hBCA.le_stage n m) (fun n ↦ hBCA.stage_le_succ_iter n m)⟩

/-- Every cyclic BCA sequence on compact block constraint sets admits at least one cluster point
in `Set.pi Set.univ C`. -/
theorem exists_mapClusterPt_of_isCyclicBCASeq (hC : ∀ i, IsCompact (C i))
    (hBCA : IsCyclicBCASeq F C x stage) :
    ∃ xStar ∈ Set.pi Set.univ C, MapClusterPt xStar Filter.atTop x := by
  refine (isCompact_univ_pi hC).exists_mapClusterPt ?_
  rw [Filter.le_principal_iff, Filter.mem_map]
  exact Filter.Eventually.of_forall hBCA.iter_mem_pi

/-- On first-countable block spaces with compact constraint sets `C i`, every cyclic BCA sequence
admits a convergent subsequence in `Set.pi Set.univ C`. -/
theorem exists_subseq_tendsto_of_isCyclicBCASeq [∀ i, FirstCountableTopology (E i)]
    (hC : ∀ i, IsCompact (C i)) (hBCA : IsCyclicBCASeq F C x stage) :
    ∃ xStar ∈ Set.pi Set.univ C, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar) :=
  (isCompact_univ_pi hC).tendsto_subseq hBCA.iter_mem_pi

private lemma continuous_update_const (j : Fin k) (z : E j) :
    Continuous (fun w : ∀ i, E i ↦ Function.update w j z) := by
  refine continuous_pi (fun i ↦ ?_)
  by_cases hij : i = j
  · subst hij; simpa using continuous_const
  · simpa [Function.update_of_ne hij] using continuous_apply i

private lemma tendsto_comp_of_continuousOn_pi {u : ℕ → ∀ i, E i} {w : ∀ i, E i}
    (hF : ContinuousOn F (Set.pi Set.univ C)) (hu_mem : ∀ r, u r ∈ Set.pi Set.univ C)
    (hw_mem : w ∈ Set.pi Set.univ C) (hu : Filter.Tendsto u Filter.atTop (nhds w)) :
    Filter.Tendsto (fun r ↦ F (u r)) Filter.atTop (nhds (F w)) :=
  (hF.continuousWithinAt hw_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu
      (Filter.Eventually.of_forall hu_mem))

section Tseng

variable [∀ i, T2Space (E i)] [∀ i, FirstCountableTopology (E i)]

/-- **Localized Tseng Convergence Theorem**: if a subsequence `(x ∘ φ)` of a cyclic BCA sequence
on compact Hausdorff first-countable blocks converges to `xStar`, `F` is continuous on the product
constraint set, and at `xStar` each of the first `k - 1` blocks (`j.val + 1 < k`) has a unique
block maximizer, then `xStar` is a coordinatewise maximizer of `F`. -/
theorem isCoordMaximizer_of_subseq_tendsto {φ : ℕ → ℕ} {xStar : ∀ i, E i}
    (hC : ∀ i, IsCompact (C i)) (hF : ContinuousOn F (Set.pi Set.univ C))
    (hBCA : IsCyclicBCASeq F C x stage) (hφ : StrictMono φ)
    (hxStar : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar))
    (huniq : ∀ j : Fin k, j.val + 1 < k → HasUniqueBlockMaximizerAt F C j xStar) :
    IsCoordMaximizer F C xStar := by
  let K : Set (∀ i, E i) := Set.pi Set.univ C
  have hK : IsCompact K := isCompact_univ_pi hC
  have hxStar_mem : xStar ∈ K := hK.isClosed.mem_of_tendsto hxStar
    (Filter.Eventually.of_forall (fun r ↦ hBCA.iter_mem_pi (φ r)))
  obtain ⟨fStar, hf_iter, hf_stage⟩ := exists_tendsto_objective_of_isCyclicBCASeq hC hF hBCA
  have hfStar_eq : fStar = F xStar :=
    tendsto_nhds_unique (hf_iter.comp hφ.tendsto_atTop)
      (tendsto_comp_of_continuousOn_pi hF (fun r ↦ hBCA.iter_mem_pi (φ r)) hxStar_mem hxStar)
  obtain ⟨y, hy_mem_all, ψ, hψ, hy_lim⟩ :=
    (isCompact_univ_pi (fun _ : Fin (k + 1) ↦ hK)).tendsto_subseq (x := fun r ↦ stage (φ r))
      (fun r m _ ↦ hBCA.stage_mem_pi (φ r) m)
  have hy_mem : ∀ m : Fin (k + 1), y m ∈ K := fun m ↦ hy_mem_all m (Set.mem_univ m)
  have hy_tendsto : ∀ m : Fin (k + 1),
      Filter.Tendsto (fun r ↦ stage (φ (ψ r)) m) Filter.atTop (nhds (y m)) :=
    fun m ↦ (continuous_apply m).tendsto y |>.comp hy_lim
  have hy_F : ∀ m : Fin (k + 1), F (y m) = F xStar := fun m ↦
    tendsto_nhds_unique
      (tendsto_comp_of_continuousOn_pi hF (fun r ↦ hBCA.stage_mem_pi (φ (ψ r)) m)
        (hy_mem m) (hy_tendsto m))
      (hfStar_eq ▸ (hf_stage m).comp (hφ.comp hψ).tendsto_atTop)
  have hy_zero : y 0 = xStar := by
    have h0 : (fun r ↦ stage (φ (ψ r)) 0) = fun r ↦ x (φ (ψ r)) :=
      funext (fun r ↦ hBCA.stage_zero (φ (ψ r)))
    have h1 := hy_tendsto 0; rw [h0] at h1
    exact tendsto_nhds_unique h1 (hxStar.comp hψ.tendsto_atTop)
  have hy_other : ∀ (j i : Fin k), i ≠ j → y j.succ i = y j.castSucc i := by
    intro j i hne
    have h1 : Filter.Tendsto (fun r ↦ stage (φ (ψ r)) j.succ i) Filter.atTop
        (nhds (y j.succ i)) := (continuous_apply i).tendsto _ |>.comp (hy_tendsto j.succ)
    have h2 : Filter.Tendsto (fun r ↦ stage (φ (ψ r)) j.castSucc i) Filter.atTop
        (nhds (y j.castSucc i)) := (continuous_apply i).tendsto _ |>.comp (hy_tendsto j.castSucc)
    have heq : (fun r ↦ stage (φ (ψ r)) j.succ i) = fun r ↦ stage (φ (ψ r)) j.castSucc i :=
      funext (fun r ↦ hBCA.stage_succ_eq_of_ne (φ (ψ r)) j i hne)
    rw [heq] at h1; exact tendsto_nhds_unique h1 h2
  have hy_slice_le : ∀ (j : Fin k) {z : E j}, z ∈ C j →
      F (Function.update (y j.castSucc) j z) ≤ F xStar := by
    intro j z hz
    have hupd_mem : ∀ w ∈ K, Function.update w j z ∈ K := by
      intro w hw i _; by_cases hij : i = j
      · subst hij; simpa using hz
      · simp [Function.update_of_ne hij, hw i (Set.mem_univ i)]
    have hF_lhs := tendsto_comp_of_continuousOn_pi hF
      (fun r ↦ hupd_mem _ (hBCA.stage_mem_pi (φ (ψ r)) j.castSucc))
      (hupd_mem _ (hy_mem j.castSucc))
      ((continuous_update_const j z).tendsto _ |>.comp (hy_tendsto j.castSucc))
    have hF_rhs : Filter.Tendsto (fun r ↦ F (stage (φ (ψ r)) j.succ)) Filter.atTop
        (nhds (F xStar)) :=
      hy_F j.succ ▸ tendsto_comp_of_continuousOn_pi hF
        (fun r ↦ hBCA.stage_mem_pi (φ (ψ r)) j.succ) (hy_mem j.succ) (hy_tendsto j.succ)
    refine le_of_tendsto_of_tendsto' hF_lhs hF_rhs (fun r ↦ ?_)
    have hupd_eq : Function.update (stage (φ (ψ r)) j.castSucc) j z =
        Function.update (stage (φ (ψ r)) j.succ) j z := by
      ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, hBCA.stage_succ_eq_of_ne (φ (ψ r)) j i hij]
    exact hupd_eq ▸ (hBCA.isBlockMaximizer_stage_succ (φ (ψ r)) j).le_update hz
  have hy_eq_xStar : ∀ (m : ℕ) (hm : m < k), y ⟨m, Nat.lt_succ_of_lt hm⟩ = xStar := by
    intro m; induction m with
    | zero => exact fun _ ↦ hy_zero
    | succ m ih =>
      intro hm1
      let j : Fin k := ⟨m, Nat.lt_of_succ_lt hm1⟩
      have hj_cast : y j.castSucc = xStar := ih (Nat.lt_of_succ_lt hm1)
      have hj_max : IsBlockMaximizer F C j xStar :=
        ⟨hxStar_mem j (Set.mem_univ j), fun z hz ↦ hj_cast ▸ hy_slice_le j hz⟩
      exact (huniq j hm1).eq_of_isBlockMaximizer hj_max (hy_mem j.succ j (Set.mem_univ j))
        (fun i hne ↦ (hy_other j i hne).trans (congrFun hj_cast i)) (hy_F j.succ).ge
  exact fun j ↦ ⟨hxStar_mem j (Set.mem_univ j),
    fun z hz ↦ hy_eq_xStar j.val j.isLt ▸ hy_slice_le j hz⟩

/-- Specialization of `isCoordMaximizer_of_subseq_tendsto` when all `k` blocks admit unique block
maximizers at `xStar`. -/
theorem isCoordMaximizer_of_subseq_tendsto_of_forall_unique {φ : ℕ → ℕ} {xStar : ∀ i, E i}
    (hC : ∀ i, IsCompact (C i)) (hF : ContinuousOn F (Set.pi Set.univ C))
    (hBCA : IsCyclicBCASeq F C x stage) (hφ : StrictMono φ)
    (hxStar : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar))
    (huniq : ∀ j : Fin k, HasUniqueBlockMaximizerAt F C j xStar) :
    IsCoordMaximizer F C xStar :=
  isCoordMaximizer_of_subseq_tendsto hC hF hBCA hφ hxStar (fun j _ ↦ huniq j)

/-- Region-localized subsequence corollary: if `U` is a subset on which the first `k - 1` blocks
admit unique block maximizers, then any subsequential limit `xStar ∈ U` is a coordinatewise
maximizer. -/
theorem isCoordMaximizer_of_subseq_tendsto_mem {U : Set (∀ i, E i)} {φ : ℕ → ℕ}
    {xStar : ∀ i, E i} (hC : ∀ i, IsCompact (C i)) (hF : ContinuousOn F (Set.pi Set.univ C))
    (hBCA : IsCyclicBCASeq F C x stage)
    (hU : ∀ z ∈ U, ∀ j : Fin k, j.val + 1 < k → HasUniqueBlockMaximizerAt F C j z)
    (hφ : StrictMono φ) (hxStar : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar))
    (hmem : xStar ∈ U) : IsCoordMaximizer F C xStar :=
  isCoordMaximizer_of_subseq_tendsto hC hF hBCA hφ hxStar (hU xStar hmem)

/-- Cluster-point form of the localized Tseng theorem: any asymptotic cluster point `xStar` of `x`
at which the first `k - 1` blocks have unique block maximizers is a coordinatewise maximizer. -/
theorem isCoordMaximizer_of_mapClusterPt {xStar : ∀ i, E i} (hC : ∀ i, IsCompact (C i))
    (hF : ContinuousOn F (Set.pi Set.univ C)) (hBCA : IsCyclicBCASeq F C x stage)
    (hxStar : MapClusterPt xStar Filter.atTop x)
    (huniq : ∀ j : Fin k, j.val + 1 < k → HasUniqueBlockMaximizerAt F C j xStar) :
    IsCoordMaximizer F C xStar := by
  obtain ⟨φ, hφ, hlim⟩ := hxStar.tendsto_subseq
  exact isCoordMaximizer_of_subseq_tendsto hC hF hBCA hφ hlim huniq

/-- Region-localized Tseng corollary: if `U` is a subset on which the first `k - 1` blocks admit
unique block maximizers, then any cluster point `xStar ∈ U` of a cyclic BCA sequence is a
coordinatewise maximizer. -/
theorem isCoordMaximizer_of_mapClusterPt_mem {U : Set (∀ i, E i)} {xStar : ∀ i, E i}
    (hC : ∀ i, IsCompact (C i)) (hF : ContinuousOn F (Set.pi Set.univ C))
    (hBCA : IsCyclicBCASeq F C x stage)
    (hU : ∀ z ∈ U, ∀ j : Fin k, j.val + 1 < k → HasUniqueBlockMaximizerAt F C j z)
    (hxStar : MapClusterPt xStar Filter.atTop x) (hmem : xStar ∈ U) :
    IsCoordMaximizer F C xStar :=
  isCoordMaximizer_of_mapClusterPt hC hF hBCA hxStar (hU xStar hmem)

/-- Global existence of a stationary subsequential limit (Tseng's Theorem): if every feasible point
in `Set.pi Set.univ C` has unique block maximizers in its first `k - 1` blocks, then any cyclic BCA
sequence admits a subsequence converging to a coordinatewise maximizer in `Set.pi Set.univ C`. -/
theorem exists_isCoordMaximizer_subseq_tendsto (hC : ∀ i, IsCompact (C i))
    (hF : ContinuousOn F (Set.pi Set.univ C)) (hBCA : IsCyclicBCASeq F C x stage)
    (huniq : ∀ z ∈ Set.pi Set.univ C, ∀ j : Fin k,
      j.val + 1 < k → HasUniqueBlockMaximizerAt F C j z) :
    ∃ xStar ∈ Set.pi Set.univ C, IsCoordMaximizer F C xStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar) := by
  obtain ⟨xStar, hxStar_mem, φ, hφ, hlim⟩ := exists_subseq_tendsto_of_isCyclicBCASeq hC hBCA
  exact ⟨xStar, hxStar_mem,
    isCoordMaximizer_of_subseq_tendsto hC hF hBCA hφ hlim (huniq xStar hxStar_mem), φ, hφ, hlim⟩

end Tseng

end Convergence

section Witnesses

private noncomputable def twoBlockQuadObj (u : Fin 2 → ℝ) : ℝ :=
  -(u 0 - u 1 / 2) ^ 2 - u 1 ^ 2

private def twoBlockBox : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1

private noncomputable def twoBlockUpd (j : Fin 2) (u : Fin 2 → ℝ) : ℝ :=
  if j = 0 then u 1 / 2 else (2 / 5 : ℝ) * u 0

private lemma isBlockMaximizer_twoBlockUpd {z : Fin 2 → ℝ}
    (hz : z ∈ Set.pi Set.univ twoBlockBox) :
    ∀ j : Fin 2,
      IsBlockMaximizer twoBlockQuadObj twoBlockBox j (Function.update z j (twoBlockUpd j z))
  | 0 => by
    have hz1 : z 1 ∈ Set.Icc (-1 : ℝ) 1 := hz 1 (Set.mem_univ 1)
    have hne : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨?_, fun y _ ↦ ?_⟩
    · simp only [Function.update_self, twoBlockUpd, ↓reduceIte, twoBlockBox, Set.mem_Icc]
      constructor <;> linarith [hz1.1, hz1.2]
    · simp only [twoBlockQuadObj, Function.update_self, Function.update_of_ne hne, twoBlockUpd,
        ↓reduceIte]
      nlinarith [sq_nonneg (y - z 1 / 2)]
  | 1 => by
    have hz0 : z 0 ∈ Set.Icc (-1 : ℝ) 1 := hz 0 (Set.mem_univ 0)
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨?_, fun y _ ↦ ?_⟩
    · simp only [Function.update_self, twoBlockUpd, h10, ↓reduceIte, twoBlockBox, Set.mem_Icc]
      constructor <;> linarith [hz0.1, hz0.2]
    · simp only [twoBlockQuadObj, Function.update_self, Function.update_of_ne hne, twoBlockUpd,
        h10, ↓reduceIte]
      nlinarith [sq_nonneg (y - (2 / 5 : ℝ) * z 0)]

private lemma hasUniqueBlockMaximizerAt_twoBlockQuadObj_zero (x : Fin 2 → ℝ)
    (hx1 : x 1 ∈ Set.Icc (-1 : ℝ) 1) :
    HasUniqueBlockMaximizerAt twoBlockQuadObj twoBlockBox 0 x := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨x 1 / 2, ?_, fun z _ ↦ ?_, fun z _ hle ↦ ?_⟩
  · simp only [twoBlockBox, Set.mem_Icc]; constructor <;> linarith [hx1.1, hx1.2]
  · simp only [twoBlockQuadObj, Function.update_self, Function.update_of_ne hne]
    nlinarith [sq_nonneg (z - x 1 / 2)]
  · simp only [twoBlockQuadObj, Function.update_self, Function.update_of_ne hne] at hle
    have hzero : z - x 1 / 2 = 0 := by nlinarith [sq_nonneg (z - x 1 / 2)]
    linarith

private lemma eq_zero_of_isCoordMaximizer_twoBlockQuadObj {u : Fin 2 → ℝ}
    (h : IsCoordMaximizer twoBlockQuadObj twoBlockBox u) : u = 0 := by
  have hu0 : u 0 ∈ Set.Icc (-1 : ℝ) 1 := (h 0).mem
  have hu1 : u 1 ∈ Set.Icc (-1 : ℝ) 1 := (h 1).mem
  have h0_mem : u 1 / 2 ∈ twoBlockBox 0 := by
    simp only [twoBlockBox, Set.mem_Icc]; constructor <;> linarith [hu1.1, hu1.2]
  have h1_mem : (2 / 5 : ℝ) * u 0 ∈ twoBlockBox 1 := by
    simp only [twoBlockBox, Set.mem_Icc]; constructor <;> linarith [hu0.1, hu0.2]
  have hle0 := (h 0).le_update h0_mem
  have hle1 := (h 1).le_update h1_mem
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [twoBlockQuadObj, Function.update_self, Function.update_of_ne hne10] at hle0
  simp only [twoBlockQuadObj, Function.update_self, Function.update_of_ne hne01] at hle1
  have hu0_eq : u 0 = u 1 / 2 := by nlinarith [sq_nonneg (u 0 - u 1 / 2)]
  have hu1_eq : u 1 = (2 / 5 : ℝ) * u 0 := by nlinarith [sq_nonneg (u 1 - (2 / 5 : ℝ) * u 0)]
  ext i; fin_cases i <;> simp <;> linarith

/-- Non-vacuous two-block witness on `[-1, 1]^2` for `F u = -(u 0 - u 1 / 2) ^ 2 - (u 1) ^ 2`:
starting from the non-stationary corner `x₀ = (1, 1)`, the deterministic cyclic BCA trajectory
satisfies `IsCyclicBCASeq`, strictly increases `F` on the first sweep, and admits a subsequence
converging to the unique coordinatewise maximizer `0`. -/
theorem twoBlockQuad_convergence_witness :
    let C : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
    let F : (Fin 2 → ℝ) → ℝ := fun u ↦ -(u 0 - u 1 / 2) ^ 2 - u 1 ^ 2
    let upd : (j : Fin 2) → (Fin 2 → ℝ) → ℝ :=
      fun j u ↦ if j = 0 then u 1 / 2 else (2 / 5 : ℝ) * u 0
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let x := cyclicBCASeq upd x₀
    let stage := cyclicBCAStage upd x₀
    ¬ IsCoordMaximizer F C x₀ ∧ IsCyclicBCASeq F C x stage ∧ F x₀ < F (x 1) ∧
      ∃ xStar ∈ Set.pi Set.univ C, IsCoordMaximizer F C xStar ∧ xStar = 0 ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar) := by
  change ¬ IsCoordMaximizer twoBlockQuadObj twoBlockBox (fun _ ↦ 1) ∧
    IsCyclicBCASeq twoBlockQuadObj twoBlockBox (cyclicBCASeq twoBlockUpd (fun _ ↦ 1))
      (cyclicBCAStage twoBlockUpd (fun _ ↦ 1)) ∧
    twoBlockQuadObj (fun _ ↦ 1) < twoBlockQuadObj (cyclicBCASeq twoBlockUpd (fun _ ↦ 1) 1) ∧
    ∃ xStar ∈ Set.pi Set.univ twoBlockBox, IsCoordMaximizer twoBlockQuadObj twoBlockBox xStar ∧
      xStar = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (cyclicBCASeq twoBlockUpd (fun _ ↦ 1) ∘ φ) Filter.atTop (nhds xStar)
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hx₀_mem : x₀ ∈ Set.pi Set.univ twoBlockBox := fun i _ ↦ by simp [x₀, twoBlockBox]
  have hBCA : IsCyclicBCASeq twoBlockQuadObj twoBlockBox
      (cyclicBCASeq twoBlockUpd x₀) (cyclicBCAStage twoBlockUpd x₀) :=
    isCyclicBCASeq_cyclicBCASeq_of_mem_pi hx₀_mem (fun _ hz j ↦ isBlockMaximizer_twoBlockUpd hz j)
  have hnot_max : ¬ IsCoordMaximizer twoBlockQuadObj twoBlockBox x₀ := fun hmax ↦ by
    have h0 := congrFun (eq_zero_of_isCoordMaximizer_twoBlockQuadObj hmax) 0
    norm_num [x₀] at h0
  have hstrict : twoBlockQuadObj x₀ < twoBlockQuadObj (cyclicBCASeq twoBlockUpd x₀ 1) := by
    have hs1 : cyclicBCAStage twoBlockUpd x₀ 0 1 = Function.update x₀ 0 (1 / 2 : ℝ) := by
      simpa [Fin.succ_zero_eq_one, twoBlockUpd, x₀] using cyclicBCAStage_succ twoBlockUpd x₀ 0 0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hx1 : cyclicBCASeq twoBlockUpd x₀ 1 =
        Function.update (cyclicBCAStage twoBlockUpd x₀ 0 1) 1
          ((2 / 5 : ℝ) * (cyclicBCAStage twoBlockUpd x₀ 0 1 0)) := by
      simpa [Fin.last, twoBlockUpd, h10] using cyclicBCAStage_succ twoBlockUpd x₀ 0 1
    simp only [twoBlockQuadObj, hx1, hs1, Function.update_self, Function.update_of_ne h01]
    norm_num [x₀]
  have hcont : ContinuousOn twoBlockQuadObj (Set.pi Set.univ twoBlockBox) :=
    Continuous.continuousOn (by change Continuous (fun u : Fin 2 → ℝ ↦
      -(u 0 - u 1 / 2) ^ 2 - u 1 ^ 2); fun_prop)
  obtain ⟨xStar, hxStar_mem, hcoord, φ, hφ, hlim⟩ :=
    exists_isCoordMaximizer_subseq_tendsto (fun _ ↦ isCompact_Icc) hcont hBCA (fun z hz j hj ↦ by
      have hj0 : j = 0 := by omega
      exact hj0 ▸ hasUniqueBlockMaximizerAt_twoBlockQuadObj_zero z (hz 1 (Set.mem_univ 1)))
  exact ⟨hnot_max, hBCA, hstrict, xStar, hxStar_mem, hcoord,
    eq_zero_of_isCoordMaximizer_twoBlockQuadObj hcoord, φ, hφ, hlim⟩

/-- Sharpness of the block-uniqueness hypothesis in `isCoordMaximizer_of_subseq_tendsto`: on
`[0, 1]^3`, the smooth multilinear objective `F u = u 1 * (1 - u 0) * (1 - u 2)` admits a valid
`IsCyclicBCASeq` whose even subsequence `n ↦ x (2 * n)` converges to `0`, yet `0` is not a
coordinatewise maximizer because block `0` fails to have a unique maximizer at `0`. -/
theorem threeBlockSharpness_witness :
    let C : Fin 3 → Set ℝ := fun _ ↦ Set.Icc 0 1
    let F : (Fin 3 → ℝ) → ℝ := fun u ↦ u 1 * (1 - u 0) * (1 - u 2)
    ∃ (x : ℕ → Fin 3 → ℝ) (stage : ℕ → Fin 4 → Fin 3 → ℝ) (φ : ℕ → ℕ),
      (∀ i, IsCompact (C i)) ∧ ContinuousOn F (Set.pi Set.univ C) ∧
      IsCyclicBCASeq F C x stage ∧ StrictMono φ ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds 0) ∧
      ¬ HasUniqueBlockMaximizerAt F C 0 0 ∧ ¬ IsCoordMaximizer F C 0 := by
  intro C F
  let v000 : Fin 3 → ℝ := ![0, 0, 0]
  let v100 : Fin 3 → ℝ := ![1, 0, 0]
  let v101 : Fin 3 → ℝ := ![1, 0, 1]
  let v001 : Fin 3 → ℝ := ![0, 0, 1]
  let x : ℕ → Fin 3 → ℝ := fun n ↦ if n % 2 = 0 then v000 else v101
  let stage : ℕ → Fin 4 → Fin 3 → ℝ := fun n m ↦
    if n % 2 = 0 then match m with | 0 => v000 | 1 => v100 | 2 => v100 | 3 => v101
    else match m with | 0 => v101 | 1 => v001 | 2 => v001 | 3 => v000
  refine ⟨x, stage, fun r ↦ 2 * r, fun _ ↦ isCompact_Icc, Continuous.continuousOn (by fun_prop),
    ?_, fun a b hab ↦ by dsimp; omega, ?_, ?_, ?_⟩
  · refine ⟨fun n ↦ by simp [stage, x], fun n ↦ ?_,
      fun n i ↦ by by_cases hn : n % 2 = 0 <;> fin_cases i <;> simp [stage, hn, C, v000, v101],
      fun n j ↦ ?_⟩
    · by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        simp [stage, x, Fin.last, hn, hn1]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        simp [stage, x, Fin.last, hn, hn1]
    · by_cases hn : n % 2 = 0 <;> fin_cases j <;>
        refine ⟨fun i hne ↦ by fin_cases i <;> simp_all [stage, v000, v100, v101, v001],
          ⟨by simp [stage, hn, C, v000, v100, v101, v001],
            fun y _ ↦ by simp [stage, hn, F, v000, v100, v101, v001, Function.update]⟩⟩
  · have hconst : (x ∘ fun r ↦ 2 * r) = fun _ ↦ (0 : Fin 3 → ℝ) := by
      ext r i; have heven : (2 * r) % 2 = 0 := by omega
      fin_cases i <;> simp [x, heven, v000]
    exact hconst ▸ tendsto_const_nhds
  · rintro ⟨y, _, _, hy_uniq⟩
    have h0 : y = 0 := (hy_uniq 0 (by simp [C]) (by simp [F, Function.update])).symm
    have h1 : y = 1 := (hy_uniq 1 (by simp [C]) (by simp [F, Function.update])).symm
    linarith
  · intro hcoord
    have hle := (hcoord 1).le_update (y := 1) (by simp [C])
    norm_num [F, Function.update] at hle

end Witnesses

end Optimization
