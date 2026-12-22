module

public import PaperLib.Optimization.FirstOrder.BlockGaussSeidel.Basic

/-!
# Multi-Block Constrained Nonlinear Gauss--Seidel Methods

Sequential cyclic block coordinate descent (nonlinear Gauss--Seidel iteration) over `Fin K`
product domains `Set.pi Set.univ X` for `K : ℕ`:

1. **Sequential multi-block Gauss--Seidel iteration** (`PaperLib.Optimization.IsMultiBlockGSSeq`,
   `PaperLib.Optimization.multiBlockGSSweep`, `PaperLib.Optimization.multiBlockGSSeq`):
   all-time feasibility (`PaperLib.Optimization.IsMultiBlockGSSeq.mem`), restriction congruence
   (`PaperLib.Optimization.IsMultiBlockGSSeq.congr_on`), inner-sweep and outer-sweep monotone
   descent (`PaperLib.Optimization.IsMultiBlockGSSeq.apply_succ_le`,
   `PaperLib.Optimization.IsMultiBlockGSSeq.antitone_obj`,
   `PaperLib.Optimization.IsMultiBlockGSSeq.apply_le_init`), and constructive generation on
   compact product domains (`PaperLib.Optimization.exists_isMultiBlockGSSeq_of_isCompact`).
2. **Objective convergence and compact cluster-point existence**
   (`PaperLib.Optimization.IsMultiBlockGSSeq.tendsto_obj_of_bddBelow`,
   `PaperLib.Optimization.IsMultiBlockGSSeq.tendsto_obj_of_mapClusterPt`,
   `PaperLib.Optimization.IsMultiBlockGSSeq.exists_mapClusterPt_of_isCompact`): on products of
   compact sets `Set.pi Set.univ X` (such as products of unit spheres or intervals), every
   multi-block Gauss--Seidel sequence admits at least one cluster point `xBar ∈ Set.pi Set.univ X`
   and the full objective sequence `g (x n)` converges monotonically to `g xBar`.
3. **Bertsekas blockwise optimality, two-block reduction, and sharpness of slice uniqueness**
   (`PaperLib.Optimization.IsMultiBlockGSSeq.isMinOn_blocks_of_unique_of_mapClusterPt`,
   `PaperLib.Optimization.isMultiBlockGSSeq_finTwo_iff_isTwoBlockGSSeq`).

## Main declarations

- `PaperLib.Optimization.IsMultiBlockGSSeq`, `PaperLib.Optimization.isMultiBlockGSSeq_def`,
  `PaperLib.Optimization.isMultiBlockGSSeq_iff`, `PaperLib.Optimization.IsMultiBlockGSSeq.mem`,
  `PaperLib.Optimization.IsMultiBlockGSSeq.congr_on`.
- `PaperLib.Optimization.multiBlockGSStep`, `PaperLib.Optimization.multiBlockGSStep_def`,
  `PaperLib.Optimization.multiBlockGSSweep`, `PaperLib.Optimization.multiBlockGSSweep_def`,
  `PaperLib.Optimization.multiBlockGSSeq`, `PaperLib.Optimization.multiBlockGSSeq_def`,
  `PaperLib.Optimization.multiBlockGSSeq_zero`, `PaperLib.Optimization.multiBlockGSSeq_succ`,
  `PaperLib.Optimization.isMultiBlockGSSeq_multiBlockGSSeq`,
  `PaperLib.Optimization.exists_isMultiBlockGSSeq_of_isCompact`.
- `PaperLib.Optimization.IsMultiBlockGSSeq.apply_succ_le`,
  `PaperLib.Optimization.IsMultiBlockGSSeq.antitone_obj`,
  `PaperLib.Optimization.IsMultiBlockGSSeq.apply_le_init`,
  `PaperLib.Optimization.IsMultiBlockGSSeq.tendsto_obj_of_bddBelow`,
  `PaperLib.Optimization.IsMultiBlockGSSeq.tendsto_obj_of_mapClusterPt`,
  `PaperLib.Optimization.IsMultiBlockGSSeq.exists_mapClusterPt_of_isCompact`.
- `PaperLib.Optimization.IsMultiBlockGSSeq.isMinOn_blocks_of_unique_of_mapClusterPt`,
  `PaperLib.Optimization.isMultiBlockGSSeq_finTwo_iff_isTwoBlockGSSeq`.

## References

- L. Grippo and M. Sciandrone, *On the convergence of the block nonlinear Gauss--Seidel method
  under convex constraints*, Oper. Res. Lett. **26** (2000), no. 3, 127--136,
  DOI `10.1016/s0167-6377(99)00074-7`.
- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  J. Optim. Theory Appl. **109** (2001), no. 3, 475--494, DOI `10.1023/a:1017501703105`.
- M. J. D. Powell, *On search directions for minimization algorithms*, Math. Program. **4** (1973),
  193--201, DOI `10.1007/bf01584660`.
- D. P. Bertsekas, *Nonlinear Programming*, 2nd ed., Athena Scientific, 1999.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  DOI `10.1007/978-0-387-40065-5`.
- S. J. Wright, *Coordinate descent algorithms*, Math. Program. **151** (2015), 3--34,
  DOI `10.1007/s10107-015-0892-3`.
* Placido Mursia, Italo Atzeni, Laura Cottatellucci, David Gesbert, *Enforcing Statistical
  Orthogonality in Massive MIMO Systems via Covariance Shaping*, arXiv:2106.07952 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

section MultiBlockBasic

variable {K : ℕ} {α : Type*}

/-- Predicate characterizing a `K`-block sequential cyclic nonlinear Gauss--Seidel sequence
`x : ℕ → Fin K → α` for `g : (Fin K → α) → ℝ` over `Set.pi Set.univ X`: `∀ k, x 0 k ∈ X k`,
and each sweep `n ↦ n + 1` updates coordinates `k = 0, ..., K - 1` sequentially, each time
globally minimizing `v ↦ g (Function.update z k v)` over `X k`. -/
@[expose] def IsMultiBlockGSSeq (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (x : ℕ → Fin K → α) : Prop :=
  (∀ k : Fin K, x 0 k ∈ X k) ∧
    ∀ n : ℕ, ∃ z : Fin (K + 1) → Fin K → α,
      z 0 = x n ∧
      z ⟨K, Nat.lt_succ_self K⟩ = x (n + 1) ∧
      ∀ k : Fin K,
        z k.succ = Function.update (z k.castSucc) k (z k.succ k) ∧
        z k.succ k ∈ X k ∧
        IsMinOn (fun v ↦ g (Function.update (z k.castSucc) k v)) (X k) (z k.succ k)

/-- Definitional unfolding of `PaperLib.Optimization.IsMultiBlockGSSeq`. -/
theorem isMultiBlockGSSeq_def (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (x : ℕ → Fin K → α) :
    IsMultiBlockGSSeq g X x ↔
      (∀ k : Fin K, x 0 k ∈ X k) ∧
        ∀ n : ℕ, ∃ z : Fin (K + 1) → Fin K → α,
          z 0 = x n ∧
          z ⟨K, Nat.lt_succ_self K⟩ = x (n + 1) ∧
          ∀ k : Fin K,
            z k.succ = Function.update (z k.castSucc) k (z k.succ k) ∧
            z k.succ k ∈ X k ∧
            IsMinOn (fun v ↦ g (Function.update (z k.castSucc) k v)) (X k) (z k.succ k) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsMultiBlockGSSeq`. -/
@[grind =]
theorem isMultiBlockGSSeq_iff {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} :
    IsMultiBlockGSSeq g X x ↔
      (∀ k : Fin K, x 0 k ∈ X k) ∧
        ∀ n : ℕ, ∃ z : Fin (K + 1) → Fin K → α,
          z 0 = x n ∧
          z ⟨K, Nat.lt_succ_self K⟩ = x (n + 1) ∧
          ∀ k : Fin K,
            z k.succ = Function.update (z k.castSucc) k (z k.succ k) ∧
            z k.succ k ∈ X k ∧
            IsMinOn (fun v ↦ g (Function.update (z k.castSucc) k v)) (X k) (z k.succ k) := by
  rfl

private lemma update_mem_univ_pi {X : Fin K → Set α} {y : Fin K → α}
    (hy : y ∈ Set.pi Set.univ X) {k : Fin K} {v : α} (hv : v ∈ X k) :
    Function.update y k v ∈ Set.pi Set.univ X := by
  rw [Set.mem_univ_pi]
  intro j
  by_cases hj : j = k
  · subst hj; simpa using hv
  · simpa [Function.update_of_ne hj] using Set.mem_univ_pi.mp hy j

private lemma inner_sweep_mem {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {z : Fin (K + 1) → Fin K → α} (hz0 : ∀ k, z 0 k ∈ X k)
    (hstep : ∀ k : Fin K, z k.succ = Function.update (z k.castSucc) k (z k.succ k) ∧
      z k.succ k ∈ X k ∧
      IsMinOn (fun v ↦ g (Function.update (z k.castSucc) k v)) (X k) (z k.succ k))
    (j : Fin (K + 1)) :
    ∀ k : Fin K, z j k ∈ X k := by
  induction j using Fin.induction with
  | zero => exact hz0
  | succ i ih =>
    intro k
    rw [(hstep i).1]
    by_cases hk : k = i
    · rcases hk with rfl; simpa using (hstep k).2.1
    · simpa [Function.update_of_ne hk] using ih k

/-- Every iterate of a multi-block Gauss--Seidel sequence belongs to `Set.pi Set.univ X`. -/
theorem IsMultiBlockGSSeq.mem {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} (hx : IsMultiBlockGSSeq g X x) (n : ℕ) :
    x n ∈ Set.pi Set.univ X := by
  rw [Set.mem_univ_pi]
  induction n with
  | zero => exact hx.1
  | succ n ih =>
    obtain ⟨z, hz0, hzK, hstep⟩ := hx.2 n
    rw [← hzK]
    exact inner_sweep_mem (hz0 ▸ ih) hstep ⟨K, Nat.lt_succ_self K⟩

/-- `PaperLib.Optimization.IsMultiBlockGSSeq` is invariant under objective congruence on
`Set.pi Set.univ X`. -/
theorem IsMultiBlockGSSeq.congr_on {g₁ g₂ : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} (hx : IsMultiBlockGSSeq g₁ X x)
    (heq : EqOn g₁ g₂ (Set.pi Set.univ X)) :
    IsMultiBlockGSSeq g₂ X x := by
  refine ⟨hx.1, fun n ↦ ?_⟩
  obtain ⟨z, hz0, hzK, hstep⟩ := hx.2 n
  have hz_mem : ∀ j : Fin (K + 1), z j ∈ Set.pi Set.univ X := fun j ↦
    Set.mem_univ_pi.mpr (inner_sweep_mem (hz0 ▸ Set.mem_univ_pi.mp (hx.mem n)) hstep j)
  refine ⟨z, hz0, hzK, fun k ↦ ?_⟩
  obtain ⟨hupd, hk_mem, hmin⟩ := hstep k
  refine ⟨hupd, hk_mem, isMinOn_iff.mpr fun v hv ↦ ?_⟩
  rw [← heq (update_mem_univ_pi (hz_mem k.castSucc) hk_mem),
    ← heq (update_mem_univ_pi (hz_mem k.castSucc) hv)]
  exact isMinOn_iff.mp hmin v hv

/-- Single-coordinate classical update operator at block `k : Fin K`. -/
@[expose] noncomputable def multiBlockGSStep (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (k : Fin K) (p : Fin K → α) : Fin K → α :=
  let v :=
    @dite α (∃ v ∈ X k, IsMinOn (fun w ↦ g (Function.update p k w)) (X k) v)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ p k)
  Function.update p k v

/-- Definitional unfolding of `PaperLib.Optimization.multiBlockGSStep`. -/
theorem multiBlockGSStep_def (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (k : Fin K) (p : Fin K → α) :
    multiBlockGSStep g X k p =
      let v :=
        @dite α (∃ v ∈ X k, IsMinOn (fun w ↦ g (Function.update p k w)) (X k) v)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ p k)
      Function.update p k v := by
  rfl

/-- Auxiliary `j`-step prefix of a cyclic block Gauss--Seidel sweep over `Fin K`. -/
@[expose] noncomputable def multiBlockGSSweepAux (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (p : Fin K → α) : ∀ j : ℕ, j ≤ K → Fin K → α
  | 0, _ => p
  | j + 1, hj =>
    multiBlockGSStep g X ⟨j, Nat.lt_of_succ_le hj⟩
      (multiBlockGSSweepAux g X p j (Nat.le_of_succ_le hj))

/-- Base step (`j = 0`) of `PaperLib.Optimization.multiBlockGSSweepAux`. -/
@[simp, grind =]
theorem multiBlockGSSweepAux_zero (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (p : Fin K → α) (h0 : 0 ≤ K) :
    multiBlockGSSweepAux g X p 0 h0 = p := by
  rfl

/-- Successor step (`j + 1`) of `PaperLib.Optimization.multiBlockGSSweepAux`. -/
@[simp, grind =]
theorem multiBlockGSSweepAux_succ (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (p : Fin K → α) (j : ℕ) (hj : j + 1 ≤ K) :
    multiBlockGSSweepAux g X p (j + 1) hj =
      multiBlockGSStep g X ⟨j, Nat.lt_of_succ_le hj⟩
        (multiBlockGSSweepAux g X p j (Nat.le_of_succ_le hj)) := by
  rfl

/-- Full cyclic sweep over blocks `k = 0, ..., K - 1` using
`PaperLib.Optimization.multiBlockGSStep`. -/
@[expose] noncomputable def multiBlockGSSweep (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (p : Fin K → α) : Fin K → α :=
  multiBlockGSSweepAux g X p K le_rfl

/-- Definitional unfolding of `PaperLib.Optimization.multiBlockGSSweep`. -/
theorem multiBlockGSSweep_def (g : (Fin K → α) → ℝ) (X : Fin K → Set α) (p : Fin K → α) :
    multiBlockGSSweep g X p = multiBlockGSSweepAux g X p K le_rfl := by
  rfl

/-- Classical sequence constructor for `K`-block sequential cyclic nonlinear Gauss--Seidel
starting from `x₀ : Fin K → α`. -/
@[expose] noncomputable def multiBlockGSSeq (g : (Fin K → α) → ℝ) (X : Fin K → Set α)
    (x₀ : Fin K → α) : ℕ → Fin K → α
  | 0 => x₀
  | n + 1 => multiBlockGSSweep g X (multiBlockGSSeq g X x₀ n)

/-- Definitional unfolding of `PaperLib.Optimization.multiBlockGSSeq`. -/
theorem multiBlockGSSeq_def (g : (Fin K → α) → ℝ) (X : Fin K → Set α) (x₀ : Fin K → α) :
    multiBlockGSSeq g X x₀ = Nat.rec x₀ (fun _ p ↦ multiBlockGSSweep g X p) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (multiBlockGSSweep g X) ih

/-- Initial iterate of `PaperLib.Optimization.multiBlockGSSeq`. -/
@[simp, grind =]
theorem multiBlockGSSeq_zero (g : (Fin K → α) → ℝ) (X : Fin K → Set α) (x₀ : Fin K → α) :
    multiBlockGSSeq g X x₀ 0 = x₀ := by
  rfl

/-- Successor recurrence of `PaperLib.Optimization.multiBlockGSSeq`. -/
@[simp, grind =]
theorem multiBlockGSSeq_succ (g : (Fin K → α) → ℝ) (X : Fin K → Set α) (x₀ : Fin K → α)
    (n : ℕ) :
    multiBlockGSSeq g X x₀ (n + 1) =
      multiBlockGSSweep g X (multiBlockGSSeq g X x₀ n) := by
  rfl

/-- Whenever `∀ k, x₀ k ∈ X k` and every feasible single-block slice subproblem admits a global
minimizer, `PaperLib.Optimization.multiBlockGSSeq g X x₀` is a valid multi-block Gauss--Seidel
sequence. -/
theorem isMultiBlockGSSeq_multiBlockGSSeq {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x₀ : Fin K → α} (hx₀ : ∀ k, x₀ k ∈ X k)
    (hmin : ∀ p : Fin K → α, (∀ j, p j ∈ X j) → ∀ k : Fin K,
      ∃ v ∈ X k, IsMinOn (fun w ↦ g (Function.update p k w)) (X k) v) :
    IsMultiBlockGSSeq g X (multiBlockGSSeq g X x₀) := by
  have hsweep : ∀ p : Fin K → α, (∀ k, p k ∈ X k) →
      ∃ z : Fin (K + 1) → Fin K → α,
        z 0 = p ∧
        z ⟨K, Nat.lt_succ_self K⟩ = multiBlockGSSweep g X p ∧
        ∀ k : Fin K,
          z k.succ = Function.update (z k.castSucc) k (z k.succ k) ∧
          z k.succ k ∈ X k ∧
          IsMinOn (fun v ↦ g (Function.update (z k.castSucc) k v)) (X k) (z k.succ k) := by
    intro p hp
    let z : Fin (K + 1) → Fin K → α :=
      fun j ↦ multiBlockGSSweepAux g X p j.val (Nat.lt_succ_iff.mp j.isLt)
    have hz_mem : ∀ j : Fin (K + 1), ∀ k : Fin K, z j k ∈ X k := by
      intro j
      induction j using Fin.induction with
      | zero => exact hp
      | succ i ih =>
        intro k
        have hex := hmin (z i.castSucc) ih i
        set v := @dite α
          (∃ v ∈ X i, IsMinOn (fun w ↦ g (Function.update (z i.castSucc) i w)) (X i) v)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ z i.castSucc i)
        have hv_eq : v = hex.choose := dite_eq_left hex
        have hv_mem : v ∈ X i := hv_eq ▸ hex.choose_spec.1
        have hz_eq : z i.succ = Function.update (z i.castSucc) i v := rfl
        rw [hz_eq]
        by_cases hk : k = i
        · subst hk; simpa using hv_mem
        · simpa [Function.update_of_ne hk] using ih k
    refine ⟨z, rfl, rfl, fun k ↦ ?_⟩
    have hex := hmin (z k.castSucc) (hz_mem k.castSucc) k
    set v := @dite α
      (∃ v ∈ X k, IsMinOn (fun w ↦ g (Function.update (z k.castSucc) k w)) (X k) v)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ z k.castSucc k)
    have hv_eq : v = hex.choose := dite_eq_left hex
    have hv_mem : v ∈ X k := hv_eq ▸ hex.choose_spec.1
    have hv_min : IsMinOn (fun w ↦ g (Function.update (z k.castSucc) k w)) (X k) v :=
      hv_eq ▸ hex.choose_spec.2
    have hz_eq : z k.succ = Function.update (z k.castSucc) k v := rfl
    have hzk : z k.succ k = v := by simp [hz_eq]
    rw [hzk]
    exact ⟨hz_eq, hv_mem, hv_min⟩
  have hmem : ∀ n : ℕ, ∀ k : Fin K, multiBlockGSSeq g X x₀ n k ∈ X k := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      obtain ⟨z, hz0, hzK, hstep⟩ := hsweep (multiBlockGSSeq g X x₀ n) ih
      rw [multiBlockGSSeq_succ, ← hzK]
      exact inner_sweep_mem (hz0 ▸ ih) hstep ⟨K, Nat.lt_succ_self K⟩
  exact ⟨hx₀, fun n ↦ hsweep (multiBlockGSSeq g X x₀ n) (hmem n)⟩

/-- Full-sweep monotone descent inequality: `g (x (n + 1)) ≤ g (x n)`. -/
theorem IsMultiBlockGSSeq.apply_succ_le {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} (hx : IsMultiBlockGSSeq g X x) (n : ℕ) :
    g (x (n + 1)) ≤ g (x n) := by
  obtain ⟨z, hz0, hzK, hstep⟩ := hx.2 n
  have hz_mem : ∀ j : Fin (K + 1), ∀ k : Fin K, z j k ∈ X k :=
    inner_sweep_mem (hz0 ▸ Set.mem_univ_pi.mp (hx.mem n)) hstep
  have hdec : ∀ j : Fin (K + 1), g (z j) ≤ g (z 0) := by
    intro j
    induction j using Fin.induction with
    | zero => exact le_rfl
    | succ i ih =>
      obtain ⟨hupd, -, hmin⟩ := hstep i
      have hstep_le : g (z i.succ) ≤ g (z i.castSucc) := by
        rw [hupd]
        have hself : Function.update (z i.castSucc) i (z i.castSucc i) = z i.castSucc :=
          Function.update_eq_self i (z i.castSucc)
        calc
          g (Function.update (z i.castSucc) i (z i.succ i))
              ≤ g (Function.update (z i.castSucc) i (z i.castSucc i)) :=
                isMinOn_iff.mp hmin (z i.castSucc i) (hz_mem i.castSucc i)
          _ = g (z i.castSucc) := by rw [hself]
      exact hstep_le.trans ih
  rw [← hzK, ← hz0]
  exact hdec ⟨K, Nat.lt_succ_self K⟩

/-- The objective sequence `fun n ↦ g (x n)` along any multi-block nonlinear Gauss--Seidel
sequence is antitone (nonincreasing). -/
theorem IsMultiBlockGSSeq.antitone_obj {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} (hx : IsMultiBlockGSSeq g X x) :
    Antitone (fun n ↦ g (x n)) :=
  antitone_nat_of_succ_le hx.apply_succ_le

/-- Every objective value along a multi-block nonlinear Gauss--Seidel sequence is bounded above by
the initial objective value `g (x 0)`. -/
theorem IsMultiBlockGSSeq.apply_le_init {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} (hx : IsMultiBlockGSSeq g X x) (n : ℕ) :
    g (x n) ≤ g (x 0) :=
  hx.antitone_obj (Nat.zero_le n)

/-- Whenever `g` is bounded below on `Set.pi Set.univ X`, the objective sequence `fun n ↦ g (x n)`
converges to a finite limit. -/
theorem IsMultiBlockGSSeq.tendsto_obj_of_bddBelow {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    {x : ℕ → Fin K → α} (hx : IsMultiBlockGSSeq g X x)
    (hbdd : BddBelow (g '' Set.pi Set.univ X)) :
    ∃ L : ℝ, Tendsto (fun n ↦ g (x n)) atTop (𝓝 L) := by
  have hrange : BddBelow (Set.range fun n ↦ g (x n)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM ⟨x n, hx.mem n, rfl⟩
  exact ⟨⨅ n, g (x n), tendsto_atTop_ciInf hx.antitone_obj hrange⟩

end MultiBlockBasic

section MultiBlockTopological

variable {K : ℕ} {α : Type*} [TopologicalSpace α]

/-- If each constraint set `X k` is closed, `g` is continuous on `Set.pi Set.univ X`, and `xBar`
is a cluster point of `x`, then `xBar ∈ Set.pi Set.univ X` and `g (x n) → g xBar`. -/
theorem IsMultiBlockGSSeq.tendsto_obj_of_mapClusterPt {g : (Fin K → α) → ℝ}
    {X : Fin K → Set α} {x : ℕ → Fin K → α} {xBar : Fin K → α}
    (hx : IsMultiBlockGSSeq g X x) (hX : ∀ k, IsClosed (X k))
    (hcont : ContinuousOn g (Set.pi Set.univ X)) (hcluster : MapClusterPt xBar atTop x) :
    xBar ∈ Set.pi Set.univ X ∧ Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g xBar)) := by
  have hpi_cl : IsClosed (Set.pi Set.univ X) := isClosed_set_pi fun k _ ↦ hX k
  have hxBar : xBar ∈ Set.pi Set.univ X :=
    hpi_cl.mem_of_mapClusterPt hcluster (Eventually.of_forall hx.mem)
  have hg_freq : ∀ U ∈ 𝓝 (g xBar), ∃ᶠ n in atTop, g (x n) ∈ U := by
    intro U hU
    have hpre : g ⁻¹' U ∈ 𝓝[Set.pi Set.univ X] xBar :=
      (hcont xBar hxBar).preimage_mem_nhdsWithin hU
    obtain ⟨V, hV_open, hxV, hVU⟩ := mem_nhdsWithin.mp hpre
    rw [mapClusterPt_iff_frequently] at hcluster
    exact (hcluster V (hV_open.mem_nhds hxV)).mono fun n hn ↦ hVU ⟨hn, hx.mem n⟩
  have hg_ge : ∀ n, g xBar ≤ g (x n) := fun n ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq := hg_freq _ (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))
    obtain ⟨m, hm_mem, hm_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop n)).exists
    linarith [hm_mem.1, hx.antitone_obj hm_ge]
  refine ⟨hxBar, tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hg_ge n),
    fun b hb ↦ ?_⟩⟩
  obtain ⟨n₀, hn₀⟩ := (hg_freq _ (Iio_mem_nhds hb)).exists
  exact eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hx.antitone_obj hn).trans_lt hn₀⟩

/-- On a product of compact sets `Set.pi Set.univ X`, every multi-block nonlinear Gauss--Seidel
sequence admits at least one cluster point `xBar ∈ Set.pi Set.univ X`. -/
theorem IsMultiBlockGSSeq.exists_mapClusterPt_of_isCompact {g : (Fin K → α) → ℝ}
    {X : Fin K → Set α} {x : ℕ → Fin K → α}
    (hx : IsMultiBlockGSSeq g X x) (hX : ∀ k, IsCompact (X k)) :
    ∃ xBar ∈ Set.pi Set.univ X, MapClusterPt xBar atTop x := by
  have hpi_comp : IsCompact (Set.pi Set.univ X) := isCompact_univ_pi hX
  exact hpi_comp.exists_mapClusterPt (Filter.tendsto_principal.mpr (Eventually.of_forall hx.mem))

/-- On a product of compact sets `Set.pi Set.univ X` with `g` continuous on `Set.pi Set.univ X`,
every initial point `x₀ ∈ Set.pi Set.univ X` generates a valid multi-block nonlinear Gauss--Seidel
sequence via `PaperLib.Optimization.multiBlockGSSeq`. -/
theorem exists_isMultiBlockGSSeq_of_isCompact {g : (Fin K → α) → ℝ} {X : Fin K → Set α}
    (hX : ∀ k, IsCompact (X k)) (hcont : ContinuousOn g (Set.pi Set.univ X))
    {x₀ : Fin K → α} (hx₀ : ∀ k, x₀ k ∈ X k) :
    IsMultiBlockGSSeq g X (multiBlockGSSeq g X x₀) := by
  refine isMultiBlockGSSeq_multiBlockGSSeq hx₀ fun p hp k ↦ ?_
  have hupdate_cont : ContinuousOn (fun w ↦ g (Function.update p k w)) (X k) := by
    refine hcont.comp ?_ fun w hw ↦ update_mem_univ_pi (Set.mem_univ_pi.mpr hp) hw
    refine (continuous_pi fun j ↦ ?_).continuousOn
    by_cases hj : j = k
    · rcases hj with rfl
      have hfun : (fun w : α ↦ Function.update p j w j) = id := by ext w; simp
      rw [hfun]; exact continuous_id
    · simp only [Function.update_of_ne hj]; exact continuous_const
  exact (hX k).exists_isMinOn ⟨p k, hp k⟩ hupdate_cont

end MultiBlockTopological

section BertsekasAndBridge

variable {K : ℕ} {α : Type*} [TopologicalSpace α] [T2Space α] [FirstCountableTopology α]

/-- **Bertsekas Coordinatewise Optimality under Unique Block Minimizers**: on Hausdorff
first-countable spaces with compact constraint sets `X k`, if `g` is continuous on
`Set.pi Set.univ X` and every feasible single-block subproblem has at most one global minimizer,
then every cluster point `xBar` of a multi-block nonlinear Gauss--Seidel sequence globally
minimizes each coordinate slice `w ↦ g (Function.update xBar k w)` over `X k`. -/
theorem IsMultiBlockGSSeq.isMinOn_blocks_of_unique_of_mapClusterPt
    {g : (Fin K → α) → ℝ} {X : Fin K → Set α} {x : ℕ → Fin K → α} {xBar : Fin K → α}
    (hx : IsMultiBlockGSSeq g X x) (hX : ∀ k, IsCompact (X k))
    (hcont : ContinuousOn g (Set.pi Set.univ X)) (hcluster : MapClusterPt xBar atTop x)
    (huniq : ∀ y : Fin K → α, (∀ j, y j ∈ X j) → ∀ k : Fin K, ∀ v₁ ∈ X k, ∀ v₂ ∈ X k,
      IsMinOn (fun w ↦ g (Function.update y k w)) (X k) v₁ →
      IsMinOn (fun w ↦ g (Function.update y k w)) (X k) v₂ → v₁ = v₂) :
    xBar ∈ Set.pi Set.univ X ∧
      Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g xBar)) ∧
      ∀ k : Fin K, IsMinOn (fun w ↦ g (Function.update xBar k w)) (X k) (xBar k) := by
  have hX_cl : ∀ k, IsClosed (X k) := fun k ↦ (hX k).isClosed
  obtain ⟨hxBar, hg_full⟩ := hx.tendsto_obj_of_mapClusterPt hX_cl hcont hcluster
  refine ⟨hxBar, hg_full, fun k ↦ ?_⟩
  obtain ⟨ns, hns, hlim⟩ := hcluster.tendsto_subseq
  choose z hz0 hzK hstep using hx.2
  have hz_mem : ∀ n (j : Fin (K + 1)), z n j ∈ Set.pi Set.univ X := fun n j ↦
    Set.mem_univ_pi.mpr (inner_sweep_mem (hz0 n ▸ Set.mem_univ_pi.mp (hx.mem n)) (hstep n) j)
  have hpi_comp : IsCompact (Set.pi Set.univ X) := isCompact_univ_pi hX
  have hlim_sweep : ∀ m : ℕ, m ≤ K →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun t ↦ x (ns (φ t))) atTop (𝓝 xBar) ∧
        ∀ (j : Fin (K + 1)), j.val ≤ m →
          Tendsto (fun t ↦ z (ns (φ t)) j) atTop (𝓝 xBar) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨id, strictMono_id, hlim, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      rw [hj0]; simp_rw [hz0]; exact hlim
    | succ m ih =>
      obtain ⟨φ, hφ_mono, hφ_x, hφ_z⟩ := ih (Nat.le_of_succ_le hm)
      let j₀ : Fin K := ⟨m, hm⟩
      have hsub_seq : ∀ t, z (ns (φ t)) j₀.succ ∈ Set.pi Set.univ X :=
        fun t ↦ hz_mem (ns (φ t)) j₀.succ
      obtain ⟨w, hw_mem, ψ, hψ_mono, hw_lim⟩ := hpi_comp.tendsto_subseq hsub_seq
      have hw_cast : Tendsto (fun t ↦ z (ns (φ (ψ t))) j₀.castSucc) atTop (𝓝 xBar) :=
        (hφ_z j₀.castSucc le_rfl).comp hψ_mono.tendsto_atTop
      have hw_eq_upd : w = Function.update xBar j₀ (w j₀) := by
        have h1 : Tendsto (fun t ↦ Function.update (z (ns (φ (ψ t))) j₀.castSucc) j₀
            (z (ns (φ (ψ t))) j₀.succ j₀)) atTop (𝓝 (Function.update xBar j₀ (w j₀))) := by
          refine tendsto_pi_nhds.mpr fun i ↦ ?_
          by_cases hi : i = j₀
          · subst hi; simpa using (tendsto_pi_nhds.mp hw_lim) j₀
          · simpa [Function.update_of_ne hi] using (tendsto_pi_nhds.mp hw_cast) i
        have h2 : (fun t ↦ Function.update (z (ns (φ (ψ t))) j₀.castSucc) j₀
            (z (ns (φ (ψ t))) j₀.succ j₀)) = (fun t ↦ z (ns (φ (ψ t))) j₀.succ) :=
          funext fun t ↦ (hstep (ns (φ (ψ t))) j₀).1.symm
        rw [h2] at h1; exact tendsto_nhds_unique hw_lim h1
      have hw_min : IsMinOn (fun v ↦ g (Function.update xBar j₀ v)) (X j₀) (w j₀) := by
        refine isMinOn_iff.mpr fun v hv ↦ ?_
        have hineq : ∀ t, g (z (ns (φ (ψ t))) j₀.succ) ≤
            g (Function.update (z (ns (φ (ψ t))) j₀.castSucc) j₀ v) := fun t ↦ by
          rw [(hstep (ns (φ (ψ t))) j₀).1]
          exact isMinOn_iff.mp (hstep (ns (φ (ψ t))) j₀).2.2 v hv
        have hlim_lhs : Tendsto (fun t ↦ g (z (ns (φ (ψ t))) j₀.succ)) atTop (𝓝 (g w)) :=
          (hcont w hw_mem).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun t ↦ hz_mem _ _⟩)
        have hlim_rhs_pt : Tendsto (fun t ↦ Function.update (z (ns (φ (ψ t))) j₀.castSucc) j₀ v)
            atTop (𝓝 (Function.update xBar j₀ v)) := by
          refine tendsto_pi_nhds.mpr fun i ↦ ?_
          by_cases hi : i = j₀
          · subst hi; simp
          · simpa [Function.update_of_ne hi] using (tendsto_pi_nhds.mp hw_cast) i
        have hlim_rhs : Tendsto (fun t ↦ g (Function.update (z (ns (φ (ψ t))) j₀.castSucc) j₀ v))
            atTop (𝓝 (g (Function.update xBar j₀ v))) :=
          (hcont _ (update_mem_univ_pi hxBar hv)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
            ⟨hlim_rhs_pt, Eventually.of_forall fun t ↦ update_mem_univ_pi (hz_mem _ _) hv⟩)
        have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hineq)
        rwa [hw_eq_upd] at hle
      have hg_w : g w = g xBar := by
        have hlim_lhs : Tendsto (fun t ↦ g (z (ns (φ (ψ t))) j₀.succ)) atTop (𝓝 (g w)) :=
          (hcont w hw_mem).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun t ↦ hz_mem _ _⟩)
        have hsandwich : ∀ t, g (x (ns (φ (ψ t)) + 1)) ≤ g (z (ns (φ (ψ t))) j₀.succ) ∧
            g (z (ns (φ (ψ t))) j₀.succ) ≤ g (x (ns (φ (ψ t)))) := fun t ↦ by
          let n := ns (φ (ψ t))
          have hz_antitone : ∀ a b : Fin (K + 1), a ≤ b → g (z n b) ≤ g (z n a) := by
            intro a b hab
            induction b using Fin.induction with
            | zero =>
              have ha0 : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hab))
              rw [ha0]
            | succ b ihb =>
              rcases eq_or_lt_of_le hab with rfl | hlt
              · exact le_rfl
              · have hstep_b : g (z n b.succ) ≤ g (z n b.castSucc) := by
                  rw [(hstep n b).1]
                  calc
                    g (Function.update (z n b.castSucc) b (z n b.succ b))
                        ≤ g (Function.update (z n b.castSucc) b (z n b.castSucc b)) :=
                          isMinOn_iff.mp (hstep n b).2.2 _
                            (Set.mem_univ_pi.mp (hz_mem n b.castSucc) b)
                    _ = g (z n b.castSucc) := by rw [Function.update_eq_self]
                exact hstep_b.trans (ihb (Nat.le_of_lt_succ (Fin.lt_def.mp hlt)))
          exact ⟨hzK n ▸ hz_antitone j₀.succ ⟨K, Nat.lt_succ_self K⟩
              (Fin.le_def.mpr (Nat.succ_le_of_lt hm)),
            hz0 n ▸ hz_antitone 0 j₀.succ (Fin.zero_le _)⟩
        have hlim_lo : Tendsto (fun t ↦ g (x (ns (φ (ψ t)) + 1))) atTop (𝓝 (g xBar)) :=
          hg_full.comp (tendsto_add_atTop_nat 1 |>.comp
            (hns.comp (hφ_mono.comp hψ_mono)).tendsto_atTop)
        have hlim_hi : Tendsto (fun t ↦ g (x (ns (φ (ψ t))))) atTop (𝓝 (g xBar)) :=
          hg_full.comp (hns.comp (hφ_mono.comp hψ_mono)).tendsto_atTop
        exact le_antisymm
          (le_of_tendsto_of_tendsto hlim_lhs hlim_hi
            (Eventually.of_forall fun t ↦ (hsandwich t).2))
          (le_of_tendsto_of_tendsto hlim_lo hlim_lhs
            (Eventually.of_forall fun t ↦ (hsandwich t).1))
      have hxBar_min : IsMinOn (fun v ↦ g (Function.update xBar j₀ v)) (X j₀) (xBar j₀) := by
        refine isMinOn_iff.mpr fun v hv ↦ ?_
        rw [Function.update_eq_self, ← hg_w, hw_eq_upd]
        exact isMinOn_iff.mp hw_min v hv
      have hw_j₀_eq : w j₀ = xBar j₀ :=
        huniq xBar (Set.mem_univ_pi.mp hxBar) j₀ (w j₀) (Set.mem_univ_pi.mp hw_mem j₀)
          (xBar j₀) (Set.mem_univ_pi.mp hxBar j₀) hw_min hxBar_min
      have hw_eq_xBar : w = xBar := by rw [hw_eq_upd, hw_j₀_eq, Function.update_eq_self]
      refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, hφ_x.comp hψ_mono.tendsto_atTop, fun j hj ↦ ?_⟩
      rcases eq_or_lt_of_le hj with hj_eq | hj_lt
      · rw [(Fin.ext hj_eq : j = j₀.succ), ← hw_eq_xBar]; exact hw_lim
      · exact (hφ_z j (Nat.lt_succ_iff.mp hj_lt)).comp hψ_mono.tendsto_atTop
  obtain ⟨φ, _, _, hφ_z⟩ := hlim_sweep K le_rfl
  have hw_cast : Tendsto (fun t ↦ z (ns (φ t)) k.castSucc) atTop (𝓝 xBar) :=
    hφ_z k.castSucc (Nat.le_of_lt k.isLt)
  have hw_succ : Tendsto (fun t ↦ z (ns (φ t)) k.succ) atTop (𝓝 xBar) :=
    hφ_z k.succ (Nat.succ_le_of_lt k.isLt)
  refine isMinOn_iff.mpr fun v hv ↦ ?_
  have hineq : ∀ t, g (z (ns (φ t)) k.succ) ≤ g (Function.update (z (ns (φ t)) k.castSucc) k v) :=
    fun t ↦ by
      rw [(hstep (ns (φ t)) k).1]
      exact isMinOn_iff.mp (hstep (ns (φ t)) k).2.2 v hv
  have hlim_lhs : Tendsto (fun t ↦ g (z (ns (φ t)) k.succ)) atTop (𝓝 (g xBar)) :=
    (hcont xBar hxBar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hw_succ, Eventually.of_forall fun t ↦ hz_mem _ _⟩)
  have hlim_rhs_pt : Tendsto (fun t ↦ Function.update (z (ns (φ t)) k.castSucc) k v)
      atTop (𝓝 (Function.update xBar k v)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    by_cases hi : i = k
    · subst hi; simp
    · simpa [Function.update_of_ne hi] using (tendsto_pi_nhds.mp hw_cast) i
  have hlim_rhs : Tendsto (fun t ↦ g (Function.update (z (ns (φ t)) k.castSucc) k v))
      atTop (𝓝 (g (Function.update xBar k v))) :=
    (hcont _ (update_mem_univ_pi hxBar hv)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim_rhs_pt, Eventually.of_forall fun t ↦ update_mem_univ_pi (hz_mem _ _) hv⟩)
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hineq)
  simpa only [Function.update_eq_self] using hle

omit [TopologicalSpace α] [T2Space α] [FirstCountableTopology α] in
/-- Two-block specialization (`K = 2`): `IsMultiBlockGSSeq` over `Fin 2 → α` coincides with
`PaperLib.Optimization.IsTwoBlockGSSeq` over `α × α` via pair-to-vector embedding
`![p.1, p.2]`. -/
theorem isMultiBlockGSSeq_finTwo_iff_isTwoBlockGSSeq {g : (Fin 2 → α) → ℝ}
    {X : Fin 2 → Set α} {x : ℕ → Fin 2 → α} :
    IsMultiBlockGSSeq g X x ↔
      IsTwoBlockGSSeq (fun p : α × α ↦ g ![p.1, p.2])
        (X 0) (X 1) (fun n ↦ (x n 0, x n 1)) := by
  have he_upd0 : ∀ (p : Fin 2 → α) (v : α), Function.update p 0 v = ![v, p 1] :=
    fun p v ↦ by ext i; fin_cases i <;> rfl
  have he_upd1 : ∀ (p : Fin 2 → α) (v : α), Function.update p 1 v = ![p 0, v] :=
    fun p v ↦ by ext i; fin_cases i <;> rfl
  rw [isMultiBlockGSSeq_iff, isTwoBlockGSSeq_iff]
  constructor
  · rintro ⟨hx0, hstep⟩
    refine ⟨⟨hx0 0, hx0 1⟩, fun n ↦ ?_⟩
    obtain ⟨z, hz0, hz2, hk⟩ := hstep n
    obtain ⟨_, hz10, hmin0⟩ := hk 0
    obtain ⟨hupd1, hz21, hmin1⟩ := hk 1
    have hz2' : z 2 = x (n + 1) := hz2
    have hupd1' : z 2 = Function.update (z 1) 1 (z 2 1) := hupd1
    have hx10 : x (n + 1) 0 = z 1 0 := by
      rw [← hz2', hupd1', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hx11 : x (n + 1) 1 = z 2 1 := by rw [← hz2']
    refine ⟨hx10 ▸ hz10, isMinOn_iff.mpr fun v₁ hv₁ ↦ ?_,
      hx11 ▸ hz21, isMinOn_iff.mpr fun v₂ hv₂ ↦ ?_⟩
    · dsimp only
      have hL : ![x (n + 1) 0, x n 1] = Function.update (z 0) 0 (z 1 0) := by
        rw [hx10, he_upd0, hz0]
      have hR : ![v₁, x n 1] = Function.update (z 0) 0 v₁ := by rw [he_upd0, hz0]
      rw [hL, hR]; exact isMinOn_iff.mp hmin0 v₁ hv₁
    · dsimp only
      have hL : ![x (n + 1) 0, x (n + 1) 1] = Function.update (z 1) 1 (z 2 1) := by
        rw [hx10, hx11, he_upd1]
      have hR : ![x (n + 1) 0, v₂] = Function.update (z 1) 1 v₂ := by rw [hx10, he_upd1]
      rw [hL, hR]; exact isMinOn_iff.mp hmin1 v₂ hv₂
  · rintro ⟨hx0, hstep⟩
    refine ⟨fun k ↦ by fin_cases k <;> [exact hx0.1; exact hx0.2], fun n ↦ ?_⟩
    obtain ⟨hx10, hmin0, hx11, hmin1⟩ := hstep n
    let z : Fin 3 → Fin 2 → α := ![x n, Function.update (x n) 0 (x (n + 1) 0), x (n + 1)]
    refine ⟨z, rfl, rfl, fun k ↦ ?_⟩
    fin_cases k
    · refine ⟨by ext i; fin_cases i <;> simp [z], hx10, isMinOn_iff.mpr fun v hv ↦ ?_⟩
      change g (Function.update (z 0) 0 (z 1 0)) ≤ g (Function.update (z 0) 0 v)
      have hz0' : z 0 = x n := rfl
      have hz10' : z 1 0 = x (n + 1) 0 := by simp [z]
      rw [hz0', hz10', he_upd0 (x n) (x (n + 1) 0), he_upd0 (x n) v]
      exact isMinOn_iff.mp hmin0 v hv
    · refine ⟨by ext i; fin_cases i <;> simp [z], hx11, isMinOn_iff.mpr fun v hv ↦ ?_⟩
      change g (Function.update (z 1) 1 (z 2 1)) ≤ g (Function.update (z 1) 1 v)
      have hz1' : z 1 = Function.update (x n) 0 (x (n + 1) 0) := rfl
      have hz21' : z 2 1 = x (n + 1) 1 := rfl
      rw [hz1', hz21', he_upd1 _ (x (n + 1) 1), he_upd1 _ v]
      simp only [Function.update_self]
      exact isMinOn_iff.mp hmin1 v hv

end BertsekasAndBridge

section Witnesses

/-- Concrete 3-block smooth coupled Gauss--Seidel convergence witness on `[-1, 1]^3`: for
`g(x) = (x 0 - x 1 / 2)^2 + (x 1 - x 2 / 2)^2 + (x 2 - 1 / 2)^2`, `multiBlockGSSeq` starting from
`0` is a valid 3-block sequential Gauss--Seidel sequence on the compact box `[-1, 1]^3`, descends
monotonically, admits a cluster point `xBar = ![1 / 8, 1 / 4, 1 / 2]` satisfying coordinatewise
optimality on all three blocks, and its objective converges to `0`. -/
private theorem coupled_smooth_multiBlockGS_witness :
    let g : (Fin 3 → ℝ) → ℝ := fun x ↦
      (x 0 - x 1 / 2) ^ 2 + (x 1 - x 2 / 2) ^ 2 + (x 2 - 1 / 2) ^ 2
    let X : Fin 3 → Set ℝ := fun _ ↦ Set.Icc (-1) 1
    let x := multiBlockGSSeq g X 0
    IsMultiBlockGSSeq g X x ∧
      Antitone (fun n ↦ g (x n)) ∧
      ∃ xBar ∈ Set.pi Set.univ X,
        MapClusterPt xBar atTop x ∧
        (∀ k : Fin 3, IsMinOn (fun w ↦ g (Function.update xBar k w)) (X k) (xBar k)) ∧
        xBar = ![1 / 8, 1 / 4, 1 / 2] ∧
        Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) := by
  intro g X x
  have hX_comp : ∀ k : Fin 3, IsCompact (X k) := fun _ ↦ isCompact_Icc
  have hcont : ContinuousOn g (Set.pi Set.univ X) := (by fun_prop : Continuous g).continuousOn
  have hx0 : ∀ k : Fin 3, (0 : Fin 3 → ℝ) k ∈ X k := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hseq : IsMultiBlockGSSeq g X x := exists_isMultiBlockGSSeq_of_isCompact hX_comp hcont hx0
  obtain ⟨xBar, hxBar, hcluster⟩ := hseq.exists_mapClusterPt_of_isCompact hX_comp
  have huniq : ∀ y : Fin 3 → ℝ, (∀ j, y j ∈ X j) → ∀ k : Fin 3, ∀ v₁ ∈ X k, ∀ v₂ ∈ X k,
      IsMinOn (fun w ↦ g (Function.update y k w)) (X k) v₁ →
      IsMinOn (fun w ↦ g (Function.update y k w)) (X k) v₂ → v₁ = v₂ := by
    intro y _ k v₁ hv₁ v₂ hv₂ h₁ h₂
    have hmid : (v₁ + v₂) / 2 ∈ X k := ⟨by linarith [hv₁.1, hv₂.1], by linarith [hv₁.2, hv₂.2]⟩
    have hm₁ := isMinOn_iff.mp h₁ ((v₁ + v₂) / 2) hmid
    have hm₂ := isMinOn_iff.mp h₂ ((v₁ + v₂) / 2) hmid
    fin_cases k <;> simp only [g, Function.update] at hm₁ hm₂ <;>
      norm_num at hm₁ hm₂ <;> nlinarith
  obtain ⟨-, hlim, hmin⟩ :=
    hseq.isMinOn_blocks_of_unique_of_mapClusterPt hX_comp hcont hcluster huniq
  have hb1 : xBar 1 / 2 ∈ X 0 :=
    ⟨by linarith [(hxBar 1 trivial).1], by linarith [(hxBar 1 trivial).2]⟩
  have hb2 : xBar 2 / 2 ∈ X 1 :=
    ⟨by linarith [(hxBar 2 trivial).1], by linarith [(hxBar 2 trivial).2]⟩
  have hm0 := isMinOn_iff.mp (hmin 0) (xBar 1 / 2) hb1
  have hm1 := isMinOn_iff.mp (hmin 1) (xBar 2 / 2) hb2
  have hm2 := isMinOn_iff.mp (hmin 2) (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [g, Function.update] at hm0 hm1 hm2
  norm_num at hm0 hm1 hm2
  have hx0_eq : xBar 0 = xBar 1 / 2 := by linarith
  have hx1_eq : xBar 1 = xBar 2 / 2 := by rw [hx0_eq] at hm1; nlinarith
  have hx2_eq : xBar 2 = 1 / 2 := by rw [hx0_eq, hx1_eq] at hm2; nlinarith
  have hxBar_eq : xBar = ![1 / 8, 1 / 4, 1 / 2] := by
    ext i; fin_cases i <;> simp [hx0_eq, hx1_eq, hx2_eq] <;> norm_num
  have hg0 : g xBar = 0 := by rw [hxBar_eq]; simp [g]; norm_num
  exact ⟨hseq, hseq.antitone_obj, xBar, hxBar, hcluster, hmin, hxBar_eq, hg0 ▸ hlim⟩

/-- Three-block non-uniqueness sharpness witness on `[-1, 1]^3`: for the smooth polynomial
`h(y) = -y 0 * y 1 * (1 - y 2)`, non-unique slice minimizers allow a 2-periodic sequential
3-block Gauss--Seidel sequence `x (2 * m) = ![1, 0, 0]`, `x (2 * m + 1) = ![0, 0, 1]` whose
cluster point `![1, 0, 0]` fails block-1 optimality (`h ![1, 1, 0] = -1 < 0 = h ![1, 0, 0]`),
demonstrating that `huniq` cannot be omitted in
`PaperLib.Optimization.IsMultiBlockGSSeq.isMinOn_blocks_of_unique_of_mapClusterPt`. -/
private theorem nonunique_threeBlockGS_cycle_witness :
    let h : (Fin 3 → ℝ) → ℝ := fun y ↦ -y 0 * y 1 * (1 - y 2)
    let X : Fin 3 → Set ℝ := fun _ ↦ Set.Icc (-1) 1
    let x : ℕ → Fin 3 → ℝ := fun n ↦ if n % 2 = 0 then ![1, 0, 0] else ![0, 0, 1]
    (∀ k : Fin 3, IsCompact (X k)) ∧
      ContinuousOn h (Set.pi Set.univ X) ∧
      IsMultiBlockGSSeq h X x ∧
      (∀ m : ℕ, x (2 * m) = ![1, 0, 0] ∧ x (2 * m + 1) = ![0, 0, 1]) ∧
      (¬ ∃ L : Fin 3 → ℝ, Tendsto x atTop (𝓝 L)) ∧
      MapClusterPt (![1, 0, 0] : Fin 3 → ℝ) atTop x ∧
      ¬ IsMinOn (fun w ↦ h (Function.update ![1, 0, 0] 1 w)) (X 1) (![1, 0, 0] 1) := by
  intro h X x
  have hper : ∀ m : ℕ, x (2 * m) = ![1, 0, 0] ∧ x (2 * m + 1) = ![0, 0, 1] := fun m ↦
    ⟨by simp [x], by simp [x, Nat.add_mod]⟩
  refine ⟨fun _ ↦ isCompact_Icc, (by fun_prop : Continuous h).continuousOn, ?_, hper, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ by fin_cases k <;> simp [x, X], fun n ↦ ?_⟩
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      let z : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
      refine ⟨z, by simp [z, x, hn], by simp [z, x, hn1], fun k ↦ ?_⟩
      fin_cases k <;>
        refine ⟨by ext i; fin_cases i <;> simp [z], by simp [z, X],
          isMinOn_iff.mpr fun v _ ↦ by simp [z, h, Function.update]⟩
    · have hn1 : (n + 1) % 2 = 0 := by omega
      let z : Fin 4 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 0, 1], ![1, 0, 1], ![1, 0, 0]]
      refine ⟨z, by simp [z, x, hn], by simp [z, x, hn1], fun k ↦ ?_⟩
      fin_cases k <;>
        refine ⟨by ext i; fin_cases i <;> simp [z], by simp [z, X],
          isMinOn_iff.mpr fun v _ ↦ by simp [z, h, Function.update]⟩
  · rintro ⟨L, hL⟩
    have hL0 : Tendsto (fun n ↦ x n 0) atTop (𝓝 (L 0)) := (tendsto_pi_nhds.mp hL) 0
    have hev : Tendsto (fun m : ℕ ↦ x (2 * m) 0) atTop (𝓝 (L 0)) :=
      hL0.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
    have hod : Tendsto (fun m : ℕ ↦ x (2 * m + 1) 0) atTop (𝓝 (L 0)) :=
      hL0.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
    simp only [fun m ↦ (hper m).1, fun m ↦ (hper m).2, Matrix.cons_val_zero] at hev hod
    linarith [tendsto_nhds_unique hev tendsto_const_nhds,
      tendsto_nhds_unique hod tendsto_const_nhds]
  · rw [mapClusterPt_iff_frequently]
    exact fun s hs ↦ frequently_atTop.mpr fun N ↦
      ⟨2 * N, by omega, (hper N).1.symm ▸ mem_of_mem_nhds hs⟩
  · intro hmin
    have hle := isMinOn_iff.mp hmin 1 ⟨by norm_num, by norm_num⟩
    norm_num [h, Function.update] at hle

end Witnesses

end PaperLib.Optimization
