module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Parallel-Machine Interval Coloring and Shared-Server Scheduling

Foundational theory for non-preemptive parallel-machine interval scheduling
($P_m \mid \mid C_{\max}$) and no-wait loading–processing–unloading shared-server scheduling
($P_m, S_1 \mid s_j, t_j \mid C_{\max}$ and $P_m, S_2 \mid s_j, t_j \mid C_{\max}$) over an
arbitrary job index type `ι` and `m : ℕ` machines:

1. **Half-open interval disjointness and Lebesgue idle complement**: exact endpoint disjointness,
   integer-slot characterizations, pairwise-disjoint total-duration bounds, and Lebesgue measure of
   the uncovered complement inside `[0, C)`.
2. **Parallel-machine schedules, Lebesgue idle time, and greedy interval coloring**:
   `Scheduling.IsParallelSchedule`, `Scheduling.MeetsParallelMakespan`, genuine geometric busy/idle
   sets and Lebesgue idle time (`Scheduling.machineBusySet`, `Scheduling.machineIdleSet`,
   `Scheduling.machineIdleTime`), machine load and idle-time conservation, and the greedy
   $m$-machine interval-load coloring equivalence.
3. **No-wait loading–processing–unloading server schedules**: `Scheduling.jobLength`, stage
   intervals (`Scheduling.loadInterval`, `Scheduling.procInterval`, `Scheduling.unloadInterval`),
   `Scheduling.IsSingleServerSchedule`, `Scheduling.IsTwoServerSchedule`, real-to-natural floor
   rounding, the single-server service lower bound, the two-machine boundary staggering lower bound,
   and sequential non-overlap criteria when processing time is dominated by loading or unloading.
4. **Non-vacuity and sharpness witnesses**: `Fin 3` ($m = 2$) server-count separation (`6` vs.
   `≥ 7`) and a 3-interval overlap failure for 2-machine interval coloring.

## Main declarations

- `Scheduling.disjoint_Ico_iff`, `Scheduling.disjoint_Ico_natCast_iff`,
  `Scheduling.disjoint_Ico_natCast_iff_le`, `Scheduling.sum_le_of_pairwiseDisjoint_Ico`,
  `Scheduling.measureReal_diff_biUnion_Ico`.
- `Scheduling.IsParallelSchedule`, `Scheduling.MeetsParallelMakespan`,
  `Scheduling.machineBusySet`, `Scheduling.machineIdleSet`, `Scheduling.machineIdleTime`,
  `Scheduling.machineLoad_le_makespan`, `Scheduling.machineIdleTime_eq`,
  `Scheduling.sum_machineIdleTime_eq`, `Scheduling.exists_mach_isParallelSchedule_natCast_iff`.
- `Scheduling.jobLength`, `Scheduling.loadInterval`, `Scheduling.procInterval`,
  `Scheduling.unloadInterval`, `Scheduling.disjoint_loadInterval_unloadInterval_self`,
  `Scheduling.IsSingleServerSchedule`, `Scheduling.IsTwoServerSchedule`,
  `Scheduling.IsSingleServerSchedule.toIsTwoServerSchedule`,
  `Scheduling.IsSingleServerSchedule.floor`, `Scheduling.IsTwoServerSchedule.floor`,
  `Scheduling.MeetsParallelMakespan.floor_real`,
  `Scheduling.IsSingleServerSchedule.sum_load_add_unload_le`,
  `Scheduling.IsTwoServerSchedule.two_machine_staggered_lower_bound`,
  `Scheduling.IsSingleServerSchedule.two_machine_staggered_lower_bound`,
  `Scheduling.IsSingleServerSchedule.sum_jobLength_le_of_proc_lt_load`,
  `Scheduling.IsSingleServerSchedule.sum_jobLength_le_of_proc_lt_unload`.
- `Scheduling.exists_isTwoServerSchedule_fin3_six`,
  `Scheduling.not_exists_isSingleServerSchedule_fin3_lt_seven`,
  `Scheduling.not_exists_mach_isParallelSchedule_three_overlap`.

## References

* Abdelhak Elidrissi, Rachid Benmansour, Keramat Hasani, Frank Werner, *Scheduling on parallel
  machines with a common server in charge of loading and unloading operations*, arXiv:2306.16669
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

/-! ### Half-open interval disjointness, integer slots, and Lebesgue measure -/

section IntervalDisjointness

/-- Two positive-length half-open real intervals `[a, a + d₁)` and `[b, b + d₂)` are disjoint if
and only if one lies completely to the left of the other. -/
theorem disjoint_Ico_iff {a d₁ b d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    Disjoint (Set.Ico a (a + d₁)) (Set.Ico b (b + d₂)) ↔ a + d₁ ≤ b ∨ b + d₂ ≤ a := by
  rw [Set.Ico_disjoint_Ico, min_le_iff, le_max_iff, le_max_iff]
  constructor
  · rintro ((h | h) | (h | h))
    · exfalso; linarith
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
  · rintro (h | h) <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inl h)]

/-- Two natural-endpoint half-open real intervals `[a, a + d₁)` and `[b, b + d₂)` are disjoint if
and only if no integer time slot `t : ℕ` lies inside both `[a, a + d₁)` and `[b, b + d₂)`. -/
theorem disjoint_Ico_natCast_iff {a d₁ b d₂ : ℕ} :
    Disjoint (Set.Ico (a : ℝ) (a + d₁)) (Set.Ico (b : ℝ) (b + d₂)) ↔
      ∀ t : ℕ, ¬((a ≤ t ∧ t < a + d₁) ∧ (b ≤ t ∧ t < b + d₂)) := by
  rw [Set.Ico_disjoint_Ico]
  constructor
  · intro h t ⟨⟨hat, hta⟩, ⟨hbt, htb⟩⟩
    have hmax : max (a : ℝ) (b : ℝ) ≤ (t : ℝ) :=
      max_le (by exact_mod_cast hat) (by exact_mod_cast hbt)
    have hmin : ((t + 1 : ℕ) : ℝ) ≤ min ((a : ℝ) + d₁) ((b : ℝ) + d₂) := by
      refine le_min ?_ ?_ <;> exact_mod_cast (by omega : t + 1 ≤ _)
    push_cast at hmin
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have hlt_a1 : max (a : ℝ) (b : ℝ) < (a : ℝ) + d₁ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_b2 : max (a : ℝ) (b : ℝ) < (b : ℝ) + d₂ := lt_of_lt_of_le hlt (min_le_right _ _)
    have h1n : a < a + d₁ := by exact_mod_cast lt_of_le_of_lt (le_max_left (a : ℝ) (b : ℝ)) hlt_a1
    have h2n : b < b + d₂ := by exact_mod_cast lt_of_le_of_lt (le_max_right (a : ℝ) (b : ℝ)) hlt_b2
    have h3n : a < b + d₂ := by exact_mod_cast lt_of_le_of_lt (le_max_left (a : ℝ) (b : ℝ)) hlt_b2
    have h4n : b < a + d₁ := by exact_mod_cast lt_of_le_of_lt (le_max_right (a : ℝ) (b : ℝ)) hlt_a1
    exact h (max a b) ⟨⟨le_max_left _ _, max_lt h1n h4n⟩, ⟨le_max_right _ _, max_lt h3n h2n⟩⟩

/-- Bounded-horizon integer-slot characterization of disjointness for natural-endpoint half-open
intervals when `[a, a + d₁)` lies inside `[0, T)`. -/
theorem disjoint_Ico_natCast_iff_le {a d₁ b d₂ T : ℕ} (ha : a + d₁ ≤ T) :
    Disjoint (Set.Ico (a : ℝ) (a + d₁)) (Set.Ico (b : ℝ) (b + d₂)) ↔
      ∀ t ≤ T, ¬((a ≤ t ∧ t < a + d₁) ∧ (b ≤ t ∧ t < b + d₂)) := by
  rw [disjoint_Ico_natCast_iff]
  refine ⟨fun h t _ ht ↦ h t ht, fun h t ht ↦ h t (le_trans (le_of_lt ht.1.2) ha) ht⟩

private lemma pair_Ico_subset {ι : Type*} (s : Finset ι) {S d : ι → ℝ} {C : ℝ}
    (hS : ∀ i ∈ s, 0 ≤ S i) (hSC : ∀ i ∈ s, S i + d i ≤ C) :
    (⋃ i ∈ s, Set.Ico (S i) (S i + d i)) ⊆ Set.Ico 0 C :=
  Set.iUnion₂_subset fun i hi _ hx ↦ ⟨(hS i hi).trans hx.1, hx.2.trans_le (hSC i hi)⟩

/-- Measure-theoretic complement identity: if pairwise disjoint half-open intervals
`[S i, S i + d i)` indexed by `i ∈ s` all lie inside `[0, C)`, then the Lebesgue measure of the
uncovered complement `[0, C) \ ⋃ i ∈ s, [S i, S i + d i)` equals `C - ∑ i ∈ s, d i`. -/
theorem measureReal_diff_biUnion_Ico {ι : Type*} (s : Finset ι) {S d : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hS : ∀ i ∈ s, 0 ≤ S i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hSC : ∀ i ∈ s, S i + d i ≤ C)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ico (S i) (S i + d i))) :
    MeasureTheory.volume.real (Set.Ico 0 C \ ⋃ i ∈ s, Set.Ico (S i) (S i + d i)) =
      C - ∑ i ∈ s, d i := by
  have hsub : (⋃ i ∈ s, Set.Ico (S i) (S i + d i)) ⊆ Set.Ico 0 C := pair_Ico_subset s hS hSC
  have hmeas_union : MeasurableSet (⋃ i ∈ s, Set.Ico (S i) (S i + d i)) :=
    Finset.measurableSet_biUnion s fun _ _ ↦ measurableSet_Ico
  have hfin_C : MeasureTheory.volume (Set.Ico (0 : ℝ) C) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.measureReal_sdiff hsub hmeas_union hfin_C,
    Real.volume_real_Ico_of_le hC, sub_zero,
    MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)
      (fun _ _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Real.volume_real_Ico_of_le (le_add_of_nonneg_right (hd i hi)), add_sub_cancel_left]

/-- Total-duration bound for pairwise disjoint half-open intervals inside `[0, C)`. -/
theorem sum_le_of_pairwiseDisjoint_Ico {ι : Type*} (s : Finset ι) {S d : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hS : ∀ i ∈ s, 0 ≤ S i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hSC : ∀ i ∈ s, S i + d i ≤ C)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ico (S i) (S i + d i))) :
    ∑ i ∈ s, d i ≤ C := by
  have hdiff := measureReal_diff_biUnion_Ico s hC hS hd hSC hdisj
  linarith [show 0 ≤ MeasureTheory.volume.real
      (Set.Ico 0 C \ ⋃ i ∈ s, Set.Ico (S i) (S i + d i)) from MeasureTheory.measureReal_nonneg]

end IntervalDisjointness

/-! ### Parallel-machine schedules, Lebesgue idle time, and greedy interval coloring -/

section ParallelSchedules

variable {ι : Type*} {m : ℕ}

/-- A non-preemptive `m`-machine parallel schedule with job durations `d`, start times `S`, and
machine assignment `mach`: all start times are nonnegative and jobs assigned to the same machine
have disjoint half-open execution intervals `[S i, S i + d i)`. -/
def IsParallelSchedule (d S : ι → ℝ) (mach : ι → Fin m) : Prop :=
  (∀ i, 0 ≤ S i) ∧
    ∀ i j, i ≠ j → mach i = mach j →
      Disjoint (Set.Ico (S i) (S i + d i)) (Set.Ico (S j) (S j + d j))

/-- Definitional unfolding of `Scheduling.IsParallelSchedule`. -/
lemma isParallelSchedule_def (d S : ι → ℝ) (mach : ι → Fin m) :
    IsParallelSchedule d S mach =
      ((∀ i, 0 ≤ S i) ∧ ∀ i j, i ≠ j → mach i = mach j →
        Disjoint (Set.Ico (S i) (S i + d i)) (Set.Ico (S j) (S j + d j))) := rfl

@[simp, grind =] lemma isParallelSchedule_iff {d S : ι → ℝ} {mach : ι → Fin m} :
    IsParallelSchedule d S mach ↔ (∀ i, 0 ≤ S i) ∧ ∀ i j, i ≠ j → mach i = mach j →
      Disjoint (Set.Ico (S i) (S i + d i)) (Set.Ico (S j) (S j + d j)) := Iff.rfl

/-- A start-time vector `S` with durations `d` meets parallel makespan `C` if `0 ≤ C` and every
job completes by time `C`. -/
def MeetsParallelMakespan (d S : ι → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ i, S i + d i ≤ C

/-- Definitional unfolding of `Scheduling.MeetsParallelMakespan`. -/
lemma meetsParallelMakespan_def (d S : ι → ℝ) (C : ℝ) :
    MeetsParallelMakespan d S C = (0 ≤ C ∧ ∀ i, S i + d i ≤ C) := rfl

@[simp, grind =] lemma meetsParallelMakespan_iff {d S : ι → ℝ} {C : ℝ} :
    MeetsParallelMakespan d S C ↔ 0 ≤ C ∧ ∀ i, S i + d i ≤ C := Iff.rfl

/-- Monotonicity of parallel makespan feasibility in the target bound `C`. -/
theorem MeetsParallelMakespan.mono {d S : ι → ℝ} {C₁ C₂ : ℝ}
    (h : MeetsParallelMakespan d S C₁) (hC : C₁ ≤ C₂) : MeetsParallelMakespan d S C₂ :=
  ⟨h.1.trans hC, fun i ↦ (h.2 i).trans hC⟩

section BusyIdle

variable [Fintype ι]

/-- The busy subset of `[0, ∞)` on machine `k : Fin m`, defined as the union of execution intervals
`[S i, S i + d i)` for jobs assigned to machine `k`. -/
def machineBusySet (d S : ι → ℝ) (mach : ι → Fin m) (k : Fin m) : Set ℝ :=
  ⋃ i ∈ Finset.univ.filter (fun i ↦ mach i = k), Set.Ico (S i) (S i + d i)

/-- Definitional unfolding of `Scheduling.machineBusySet`. -/
lemma machineBusySet_def (d S : ι → ℝ) (mach : ι → Fin m) (k : Fin m) :
    machineBusySet d S mach k =
      ⋃ i ∈ Finset.univ.filter (fun i ↦ mach i = k), Set.Ico (S i) (S i + d i) := rfl

@[simp, grind =] lemma mem_machineBusySet_iff {d S : ι → ℝ} {mach : ι → Fin m} {k : Fin m} {t : ℝ} :
    t ∈ machineBusySet d S mach k ↔
      ∃ i, mach i = k ∧ t ∈ Set.Ico (S i) (S i + d i) := by
  simp only [machineBusySet, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]

/-- The idle subset of `[0, C)` on machine `k : Fin m`, given by `[0, C) \ machineBusySet`. -/
def machineIdleSet (d S : ι → ℝ) (mach : ι → Fin m) (C : ℝ) (k : Fin m) : Set ℝ :=
  Set.Ico 0 C \ machineBusySet d S mach k

/-- Definitional unfolding of `Scheduling.machineIdleSet`. -/
lemma machineIdleSet_def (d S : ι → ℝ) (mach : ι → Fin m) (C : ℝ) (k : Fin m) :
    machineIdleSet d S mach C k = Set.Ico 0 C \ machineBusySet d S mach k := rfl

@[simp, grind =] lemma mem_machineIdleSet_iff {d S : ι → ℝ} {mach : ι → Fin m} {C : ℝ}
    {k : Fin m} {t : ℝ} :
    t ∈ machineIdleSet d S mach C k ↔
      t ∈ Set.Ico 0 C ∧ ∀ i, mach i = k → t ∉ Set.Ico (S i) (S i + d i) := by
  simp only [machineIdleSet, Set.mem_sdiff, mem_machineBusySet_iff, not_exists, not_and]

/-- The Lebesgue idle time of machine `k : Fin m` over `[0, C)`. -/
noncomputable def machineIdleTime (d S : ι → ℝ) (mach : ι → Fin m) (C : ℝ) (k : Fin m) : ℝ :=
  MeasureTheory.volume.real (machineIdleSet d S mach C k)

/-- Definitional unfolding of `Scheduling.machineIdleTime`. -/
lemma machineIdleTime_def (d S : ι → ℝ) (mach : ι → Fin m) (C : ℝ) (k : Fin m) :
    machineIdleTime d S mach C k = MeasureTheory.volume.real (machineIdleSet d S mach C k) := rfl

/-- Machine idle time is always nonnegative. -/
theorem machineIdleTime_nonneg (d S : ι → ℝ) (mach : ι → Fin m) (C : ℝ) (k : Fin m) :
    0 ≤ machineIdleTime d S mach C k :=
  MeasureTheory.measureReal_nonneg

private lemma pairwiseDisjoint_machine_filter {d S : ι → ℝ} {mach : ι → Fin m}
    (hsched : IsParallelSchedule d S mach) (k : Fin m) :
    ((Finset.univ.filter (fun i ↦ mach i = k) : Finset ι) : Set ι).PairwiseDisjoint
      (fun i ↦ Set.Ico (S i) (S i + d i)) := by
  intro i hi j hj hij
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi hj
  exact hsched.2 i j hij (hi.trans hj.symm)

/-- On every machine `k`, the total processing duration assigned to `k` cannot exceed any feasible
makespan `C`. -/
theorem machineLoad_le_makespan {d S : ι → ℝ} {mach : ι → Fin m} {C : ℝ}
    (hsched : IsParallelSchedule d S mach) (hmake : MeetsParallelMakespan d S C)
    (hd : ∀ i, 0 ≤ d i) (k : Fin m) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ mach i = k), d i ≤ C :=
  sum_le_of_pairwiseDisjoint_Ico (Finset.univ.filter (fun i ↦ mach i = k)) hmake.1
    (fun i _ ↦ hsched.1 i) (fun i _ ↦ hd i) (fun i _ ↦ hmake.2 i)
    (pairwiseDisjoint_machine_filter hsched k)

/-- Exact Lebesgue idle time on machine `k` over `[0, C)`: it equals `C` minus the sum of durations
of jobs scheduled on machine `k`. -/
theorem machineIdleTime_eq {d S : ι → ℝ} {mach : ι → Fin m} {C : ℝ}
    (hsched : IsParallelSchedule d S mach) (hmake : MeetsParallelMakespan d S C)
    (hd : ∀ i, 0 ≤ d i) (k : Fin m) :
    machineIdleTime d S mach C k = C - ∑ i ∈ Finset.univ.filter (fun i ↦ mach i = k), d i := by
  rw [machineIdleTime_def, machineIdleSet_def, machineBusySet_def]
  exact measureReal_diff_biUnion_Ico (Finset.univ.filter (fun i ↦ mach i = k)) hmake.1
    (fun i _ ↦ hsched.1 i) (fun i _ ↦ hd i) (fun i _ ↦ hmake.2 i)
    (pairwiseDisjoint_machine_filter hsched k)

/-- Total idle-time conservation across all `m` machines: the sum of machine idle times over
`[0, C)` equals `m * C - ∑ i : ι, d i`. -/
theorem sum_machineIdleTime_eq {d S : ι → ℝ} {mach : ι → Fin m} {C : ℝ}
    (hsched : IsParallelSchedule d S mach) (hmake : MeetsParallelMakespan d S C)
    (hd : ∀ i, 0 ≤ d i) :
    ∑ k : Fin m, machineIdleTime d S mach C k = (m : ℝ) * C - ∑ i : ι, d i := by
  have hcongr : ∑ k : Fin m, machineIdleTime d S mach C k =
      ∑ k : Fin m, (C - ∑ i ∈ Finset.univ.filter (fun i ↦ mach i = k), d i) :=
    Finset.sum_congr rfl fun k _ ↦ machineIdleTime_eq hsched hmake hd k
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  congr 1
  exact Finset.sum_fiberwise Finset.univ mach d

end BusyIdle

end ParallelSchedules

/-! ### Greedy `m`-machine interval coloring for discrete intervals -/

section GreedyIntervalColoring

/-- Greedy `m`-machine interval-load coloring equivalence: a finite collection of positive-length
integer intervals `[S i, S i + d i)` inside `[0, T)` can be assigned to `m` machines without
overlap if and only if at every integer slot `t ≤ T`, at most `m` intervals contain `t`. -/
theorem exists_mach_isParallelSchedule_natCast_iff {ι : Type*} [Fintype ι] {m : ℕ}
    {d S : ι → ℕ} {T : ℕ} (hd : ∀ i, 0 < d i) (hST : ∀ i, S i + d i ≤ T) :
    (∃ mach : ι → Fin m,
        IsParallelSchedule (fun i ↦ (d i : ℝ)) (fun i ↦ (S i : ℝ)) mach) ↔
      ∀ t ≤ T, (Finset.univ.filter (fun i ↦ S i ≤ t ∧ t < S i + d i)).card ≤ m := by
  classical
  constructor
  · rintro ⟨mach, hsched⟩ t _ht
    let act : Finset ι := Finset.univ.filter (fun i ↦ S i ≤ t ∧ t < S i + d i)
    have hinj : Set.InjOn mach (act : Set ι) := by
      intro i hi j hj hmach
      by_contra hij
      simp only [act, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi hj
      have hdisj := hsched.2 i j hij hmach
      rw [disjoint_Ico_natCast_iff] at hdisj
      exact hdisj t ⟨hi, hj⟩
    simpa [act, Fintype.card_fin] using Finset.card_le_card_of_injOn mach
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  · intro hload
    let leKey : ι → ι → Bool := fun i j ↦ decide (S i ≤ S j)
    let L : List ι := (Finset.univ : Finset ι).toList.mergeSort leKey
    have hperm : L.Perm (Finset.univ : Finset ι).toList :=
      List.mergeSort_perm (Finset.univ : Finset ι).toList leKey
    have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.univ : Finset ι).nodup_toList
    have hmem : ∀ i : ι, i ∈ L := fun i ↦ by
      rw [hperm.mem_iff, Finset.mem_toList]
      exact Finset.mem_univ i
    have hsorted : L.Pairwise (fun i j ↦ S i ≤ S j) := by
      have hp := List.pairwise_mergeSort (le := leKey)
        (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
          (of_decide_eq_true hbc)))
        (fun a b ↦ by simp [leKey, le_total]) (Finset.univ : Finset ι).toList
      exact hp.imp (by simp only [leKey, decide_eq_true_eq]; exact id)
    have hinv : ∀ n : ℕ, (hn : n ≤ L.length) →
        ∃ c : Fin n → Fin m,
          ∀ (p q : Fin n), p < q → c p = c q →
            S (L[p.val]'(lt_of_lt_of_le p.isLt hn)) + d (L[p.val]'(lt_of_lt_of_le p.isLt hn)) ≤
              S (L[q.val]'(lt_of_lt_of_le q.isLt hn)) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨fun p ↦ Fin.elim0 p, fun p ↦ Fin.elim0 p⟩
      | succ n ih =>
        intro hn
        obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hn)
        let x : ι := L[n]'(by omega)
        let prevActive : Finset (Fin n) :=
          Finset.univ.filter (fun p : Fin n ↦
            S x < S (L[p.val]'(by omega)) + d (L[p.val]'(by omega)))
        have hprev_card : prevActive.card < m := by
          let img : Finset ι := prevActive.image (fun p : Fin n ↦ L[p.val]'(by omega))
          have himg_card : img.card = prevActive.card :=
            Finset.card_image_of_injOn fun p _ q _ hpq ↦
              Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hpq)
          have hsub : insert x img ⊆
              Finset.univ.filter (fun i ↦ S i ≤ S x ∧ S x < S i + d i) := by
            intro i hi
            rw [Finset.mem_insert] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hi with rfl | himg
            · exact ⟨le_rfl, Nat.lt_add_of_pos_right (hd x)⟩
            · rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
              simp only [prevActive, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨(List.pairwise_iff_getElem.mp hsorted) p.val n (by omega) hn p.isLt, hp⟩
          have hx_not : x ∉ img := fun hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨p, _, hp⟩
            have hp_eq : p.val = n := (List.Nodup.getElem_inj_iff hnodup).mp hp; omega
          have hbound : prevActive.card + 1 ≤ m := by
            calc prevActive.card + 1 = img.card + 1 := by rw [himg_card]
              _ = (insert x img).card := (Finset.card_insert_of_notMem hx_not).symm
              _ ≤ (Finset.univ.filter (fun i ↦ S i ≤ S x ∧ S x < S i + d i)).card :=
                  Finset.card_le_card hsub
              _ ≤ m := hload (S x) (le_trans (Nat.le_add_right _ _) (hST x))
          omega
        let used : Finset (Fin m) := prevActive.image c
        have hused_lt : used.card < (Finset.univ : Finset (Fin m)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt Finset.card_image_le hprev_card
        obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        refine ⟨fun p ↦ if hp : p.val < n then c ⟨p.val, hp⟩ else k, fun p q hpq hcol ↦ ?_⟩
        by_cases hqn : q.val < n
        · have hpn : p.val < n := lt_trans hpq hqn
          simp only [hpn, hqn, ↓reduceDIte] at hcol
          exact hc ⟨p.val, hpn⟩ ⟨q.val, hqn⟩ hpq hcol
        · have hq_eq : q.val = n := by omega
          have hpn : p.val < n := by omega
          simp only [hpn, hqn, ↓reduceDIte] at hcol
          have hp_not : ⟨p.val, hpn⟩ ∉ prevActive := fun hmem ↦
            hk_not (Finset.mem_image.mpr ⟨⟨p.val, hpn⟩, hmem, hcol⟩)
          simp only [prevActive, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp_not
          have hxq : L[q.val]'(lt_of_lt_of_le q.isLt hn) = x := by simp [x, hq_eq]
          rw [hxq]; exact hp_not
    obtain ⟨c, hc⟩ := hinv L.length le_rfl
    let mach : ι → Fin m := fun i ↦ c ⟨L.idxOf i, List.idxOf_lt_length_iff.mpr (hmem i)⟩
    refine ⟨mach, ⟨fun i ↦ Nat.cast_nonneg (S i), fun i j hij hmach ↦ ?_⟩⟩
    have hi_lt : L.idxOf i < L.length := List.idxOf_lt_length_iff.mpr (hmem i)
    have hj_lt : L.idxOf j < L.length := List.idxOf_lt_length_iff.mpr (hmem j)
    have hne : L.idxOf i ≠ L.idxOf j := fun heq ↦ by
      have hi_eq := List.getElem_idxOf hi_lt; have hj_eq := List.getElem_idxOf hj_lt
      have heq_e : L[L.idxOf i]'hi_lt = L[L.idxOf j]'hj_lt := by congr 1
      exact hij (hi_eq.symm.trans (heq_e.trans hj_eq))
    have hd_pos : ∀ z : ι, (0 : ℝ) < (d z : ℝ) := fun z ↦ by exact_mod_cast hd z
    rw [disjoint_Ico_iff (hd_pos i) (hd_pos j)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hle := hc ⟨L.idxOf i, hi_lt⟩ ⟨L.idxOf j, hj_lt⟩ hlt hmach
      rw [List.getElem_idxOf hi_lt, List.getElem_idxOf hj_lt] at hle
      dsimp only; exact_mod_cast hle
    · right
      have hle := hc ⟨L.idxOf j, hj_lt⟩ ⟨L.idxOf i, hi_lt⟩ hgt hmach.symm
      rw [List.getElem_idxOf hj_lt, List.getElem_idxOf hi_lt] at hle
      dsimp only; exact_mod_cast hle

end GreedyIntervalColoring

/-! ### No-wait loading–processing–unloading server schedules -/

section SharedServer

variable {ι R : Type*} {m : ℕ}

/-- Total job length `s i + p i + t i` for a three-stage loading–processing–unloading job. -/
def jobLength [Add R] (s p t : ι → R) (i : ι) : R :=
  s i + p i + t i

/-- Definitional unfolding of `Scheduling.jobLength`. -/
lemma jobLength_def [Add R] (s p t : ι → R) (i : ι) :
    jobLength s p t i = s i + p i + t i := rfl

@[simp, grind =] lemma jobLength_apply [Add R] (s p t : ι → R) (i : ι) :
    jobLength s p t i = s i + p i + t i := rfl

/-- Loading interval `[S i, S i + s i)` of job `i`. -/
def loadInterval (s S : ι → ℝ) (i : ι) : Set ℝ :=
  Set.Ico (S i) (S i + s i)

/-- Definitional unfolding of `Scheduling.loadInterval`. -/
lemma loadInterval_def (s S : ι → ℝ) (i : ι) :
    loadInterval s S i = Set.Ico (S i) (S i + s i) := rfl

@[simp, grind =] lemma mem_loadInterval_iff {s S : ι → ℝ} {i : ι} {x : ℝ} :
    x ∈ loadInterval s S i ↔ S i ≤ x ∧ x < S i + s i := Iff.rfl

/-- Processing interval `[S i + s i, S i + s i + p i)` of job `i`. -/
def procInterval (s p S : ι → ℝ) (i : ι) : Set ℝ :=
  Set.Ico (S i + s i) (S i + s i + p i)

/-- Definitional unfolding of `Scheduling.procInterval`. -/
lemma procInterval_def (s p S : ι → ℝ) (i : ι) :
    procInterval s p S i = Set.Ico (S i + s i) (S i + s i + p i) := rfl

@[simp, grind =] lemma mem_procInterval_iff {s p S : ι → ℝ} {i : ι} {x : ℝ} :
    x ∈ procInterval s p S i ↔ S i + s i ≤ x ∧ x < S i + s i + p i := Iff.rfl

/-- Unloading interval `[S i + s i + p i, S i + jobLength s p t i)` of job `i`. -/
def unloadInterval (s p t S : ι → ℝ) (i : ι) : Set ℝ :=
  Set.Ico (S i + s i + p i) (S i + jobLength s p t i)

/-- Definitional unfolding of `Scheduling.unloadInterval`. -/
lemma unloadInterval_def (s p t S : ι → ℝ) (i : ι) :
    unloadInterval s p t S i = Set.Ico (S i + s i + p i) (S i + jobLength s p t i) := rfl

@[simp, grind =] lemma mem_unloadInterval_iff {s p t S : ι → ℝ} {i : ι} {x : ℝ} :
    x ∈ unloadInterval s p t S i ↔ S i + s i + p i ≤ x ∧ x < S i + jobLength s p t i := Iff.rfl

/-- For any job with nonnegative processing time `0 ≤ p i`, its own loading and unloading intervals
are disjoint. -/
theorem disjoint_loadInterval_unloadInterval_self {s p t S : ι → ℝ} {i : ι} (hp : 0 ≤ p i) :
    Disjoint (loadInterval s S i) (unloadInterval s p t S i) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_loadInterval_iff, mem_unloadInterval_iff] at hx₁ hx₂
  linarith

/-- A single-server parallel-machine schedule (`P_m, S_1 | s_j, t_j | C_{max}`): jobs execute
non-preemptively on machines without overlap, loading intervals of distinct jobs are disjoint,
unloading intervals of distinct jobs are disjoint, and every loading interval is disjoint from every
unloading interval. -/
def IsSingleServerSchedule (s p t S : ι → ℝ) (mach : ι → Fin m) : Prop :=
  IsParallelSchedule (jobLength s p t) S mach ∧
    (∀ i j, i ≠ j → Disjoint (loadInterval s S i) (loadInterval s S j)) ∧
    (∀ i j, i ≠ j → Disjoint (unloadInterval s p t S i) (unloadInterval s p t S j)) ∧
    (∀ i j, Disjoint (loadInterval s S i) (unloadInterval s p t S j))

/-- Definitional unfolding of `Scheduling.IsSingleServerSchedule`. -/
lemma isSingleServerSchedule_def (s p t S : ι → ℝ) (mach : ι → Fin m) :
    IsSingleServerSchedule s p t S mach =
      (IsParallelSchedule (jobLength s p t) S mach ∧
        (∀ i j, i ≠ j → Disjoint (loadInterval s S i) (loadInterval s S j)) ∧
        (∀ i j, i ≠ j → Disjoint (unloadInterval s p t S i) (unloadInterval s p t S j)) ∧
        (∀ i j, Disjoint (loadInterval s S i) (unloadInterval s p t S j))) := rfl

@[simp, grind =] lemma isSingleServerSchedule_iff {s p t S : ι → ℝ} {mach : ι → Fin m} :
    IsSingleServerSchedule s p t S mach ↔
      IsParallelSchedule (jobLength s p t) S mach ∧
        (∀ i j, i ≠ j → Disjoint (loadInterval s S i) (loadInterval s S j)) ∧
        (∀ i j, i ≠ j → Disjoint (unloadInterval s p t S i) (unloadInterval s p t S j)) ∧
        (∀ i j, Disjoint (loadInterval s S i) (unloadInterval s p t S j)) := Iff.rfl

/-- A two-server (dedicated loading and unloading servers) parallel-machine schedule
(`P_m, S_2 | s_j, t_j | C_{max}`): machine intervals do not overlap on the same machine, loading
intervals of distinct jobs are disjoint, and unloading intervals of distinct jobs are disjoint. -/
def IsTwoServerSchedule (s p t S : ι → ℝ) (mach : ι → Fin m) : Prop :=
  IsParallelSchedule (jobLength s p t) S mach ∧
    (∀ i j, i ≠ j → Disjoint (loadInterval s S i) (loadInterval s S j)) ∧
    (∀ i j, i ≠ j → Disjoint (unloadInterval s p t S i) (unloadInterval s p t S j))

/-- Definitional unfolding of `Scheduling.IsTwoServerSchedule`. -/
lemma isTwoServerSchedule_def (s p t S : ι → ℝ) (mach : ι → Fin m) :
    IsTwoServerSchedule s p t S mach =
      (IsParallelSchedule (jobLength s p t) S mach ∧
        (∀ i j, i ≠ j → Disjoint (loadInterval s S i) (loadInterval s S j)) ∧
        (∀ i j, i ≠ j → Disjoint (unloadInterval s p t S i) (unloadInterval s p t S j))) := rfl

@[simp, grind =] lemma isTwoServerSchedule_iff {s p t S : ι → ℝ} {mach : ι → Fin m} :
    IsTwoServerSchedule s p t S mach ↔
      IsParallelSchedule (jobLength s p t) S mach ∧
        (∀ i j, i ≠ j → Disjoint (loadInterval s S i) (loadInterval s S j)) ∧
        (∀ i j, i ≠ j → Disjoint (unloadInterval s p t S i) (unloadInterval s p t S j)) := Iff.rfl

/-- Every single-server schedule is in particular a two-server schedule. -/
theorem IsSingleServerSchedule.toIsTwoServerSchedule {s p t S : ι → ℝ} {mach : ι → Fin m}
    (h : IsSingleServerSchedule s p t S mach) :
    IsTwoServerSchedule s p t S mach :=
  ⟨h.1, h.2.1, h.2.2.1⟩

end SharedServer

/-! ### Floor rounding for integer-parameter server schedules -/

section ServerFloorRounding

variable {ι : Type*} {m : ℕ}

private lemma floor_Ico_disjoint {x y : ℝ} {a b : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hdisj : Disjoint (Set.Ico x (x + a)) (Set.Ico y (y + b))) :
    Disjoint (Set.Ico (⌊x⌋₊ : ℝ) (⌊x⌋₊ + a)) (Set.Ico (⌊y⌋₊ : ℝ) (⌊y⌋₊ + b)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [disjoint_Ico_iff ha_pos hb_pos] at hdisj ⊢
  have hx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  rcases hdisj with hxy | hyx
  · left
    have hnat : ⌊x⌋₊ + a ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast hnat
  · right
    have hnat : ⌊y⌋₊ + b ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast hnat

private lemma floor_Ico_shift_disjoint {x y : ℝ} {k₁ a k₂ b : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hdisj : Disjoint (Set.Ico (x + k₁) (x + k₁ + a)) (Set.Ico (y + k₂) (y + k₂ + b))) :
    Disjoint (Set.Ico ((⌊x⌋₊ : ℝ) + k₁) ((⌊x⌋₊ : ℝ) + k₁ + a))
      (Set.Ico ((⌊y⌋₊ : ℝ) + k₂) ((⌊y⌋₊ : ℝ) + k₂ + b)) := by
  have hdisj' : Disjoint (Set.Ico (x + k₁) (x + k₁ + a)) (Set.Ico (y + k₂) (y + k₂ + b)) := hdisj
  have hf := floor_Ico_disjoint (add_nonneg hx (Nat.cast_nonneg k₁))
    (add_nonneg hy (Nat.cast_nonneg k₂)) ha hb hdisj'
  rwa [Nat.floor_add_natCast hx k₁, Nat.floor_add_natCast hy k₂, Nat.cast_add, Nat.cast_add] at hf

/-- Floor rounding preserves real makespan feasibility for integer-duration parallel schedules,
reducing `C : ℝ` to `(⌊C⌋₊ : ℝ) ≤ C`. -/
theorem MeetsParallelMakespan.floor_real {d : ι → ℕ} {S : ι → ℝ} {C : ℝ}
    (hmake : MeetsParallelMakespan (fun i ↦ (d i : ℝ)) S C) (hS : ∀ i, 0 ≤ S i) :
    MeetsParallelMakespan (fun i ↦ (d i : ℝ)) (fun i ↦ (⌊S i⌋₊ : ℝ)) (⌊C⌋₊ : ℝ) ∧
      (⌊C⌋₊ : ℝ) ≤ C := by
  refine ⟨⟨Nat.cast_nonneg ⌊C⌋₊, fun i ↦ ?_⟩, Nat.floor_le hmake.1⟩
  have hnat : ⌊S i⌋₊ + d i ≤ ⌊C⌋₊ :=
    Nat.le_floor (by push_cast; linarith [Nat.floor_le (hS i), hmake.2 i])
  dsimp only; exact_mod_cast hnat

/-- Floor rounding preserves two-server schedule feasibility when stage durations `s, p, t : ι → ℕ`
are positive integers. -/
theorem IsTwoServerSchedule.floor {s p t : ι → ℕ} {S : ι → ℝ} {mach : ι → Fin m}
    (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (h : IsTwoServerSchedule (fun i ↦ (s i : ℝ)) (fun i ↦ (p i : ℝ)) (fun i ↦ (t i : ℝ)) S mach) :
    IsTwoServerSchedule (fun i ↦ (s i : ℝ)) (fun i ↦ (p i : ℝ)) (fun i ↦ (t i : ℝ))
      (fun i ↦ (⌊S i⌋₊ : ℝ)) mach := by
  refine ⟨⟨fun i ↦ Nat.cast_nonneg _, fun i j hij hmach ↦ ?_⟩, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have hlen : ∀ z : ι, jobLength (fun i ↦ (s i : ℝ)) (fun i ↦ (p i : ℝ)) (fun i ↦ (t i : ℝ)) z =
        ((jobLength s p t z : ℕ) : ℝ) := fun z ↦ by simp [jobLength]
    have hpos_z : ∀ z : ι, 0 < jobLength s p t z := fun z ↦ by
      simp only [jobLength]; have := hs z; have := hp z; have := ht z; omega
    rw [hlen i, hlen j]
    refine floor_Ico_disjoint (h.1.1 i) (h.1.1 j) (hpos_z i) (hpos_z j) ?_
    simpa [hlen i, hlen j] using h.1.2 i j hij hmach
  · simpa [loadInterval] using floor_Ico_disjoint (h.1.1 i) (h.1.1 j) (hs i) (hs j) (h.2.1 i j hij)
  · have hu := h.2.2 i j hij
    simp only [unloadInterval, jobLength] at hu ⊢
    have hre : ∀ (z : ℝ) (w : ι),
        Set.Ico (z + (s w : ℝ) + (p w : ℝ)) (z + ((s w : ℝ) + (p w : ℝ) + (t w : ℝ))) =
          Set.Ico (z + ((s w + p w : ℕ) : ℝ)) (z + ((s w + p w : ℕ) : ℝ) + (t w : ℝ)) :=
      fun z w ↦ by push_cast; ring_nf
    rw [hre (S i) i, hre (S j) j] at hu; rw [hre ⌊S i⌋₊ i, hre ⌊S j⌋₊ j]
    exact floor_Ico_shift_disjoint (h.1.1 i) (h.1.1 j) (ht i) (ht j) hu

/-- Floor rounding preserves single-server schedule feasibility when stage durations
`s, p, t : ι → ℕ` are positive integers. -/
theorem IsSingleServerSchedule.floor {s p t : ι → ℕ} {S : ι → ℝ} {mach : ι → Fin m}
    (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (h : IsSingleServerSchedule (fun i ↦ (s i : ℝ)) (fun i ↦ (p i : ℝ))
      (fun i ↦ (t i : ℝ)) S mach) :
    IsSingleServerSchedule (fun i ↦ (s i : ℝ)) (fun i ↦ (p i : ℝ)) (fun i ↦ (t i : ℝ))
      (fun i ↦ (⌊S i⌋₊ : ℝ)) mach := by
  have h2 := h.toIsTwoServerSchedule.floor hs hp ht
  refine ⟨h2.1, h2.2.1, h2.2.2, fun i j ↦ ?_⟩
  have hlu := h.2.2.2 i j
  simp only [loadInterval, unloadInterval, jobLength] at hlu ⊢
  have hli : ∀ z : ℝ, Set.Ico z (z + (s i : ℝ)) =
      Set.Ico (z + ((0 : ℕ) : ℝ)) (z + ((0 : ℕ) : ℝ) + (s i : ℝ)) := fun _ ↦ by simp
  have huj : ∀ z : ℝ, Set.Ico (z + (s j : ℝ) + (p j : ℝ))
        (z + ((s j : ℝ) + (p j : ℝ) + (t j : ℝ))) =
      Set.Ico (z + ((s j + p j : ℕ) : ℝ)) (z + ((s j + p j : ℕ) : ℝ) + (t j : ℝ)) :=
    fun z ↦ by push_cast; ring_nf
  rw [hli (S i), huj (S j)] at hlu; rw [hli ⌊S i⌋₊, huj ⌊S j⌋₊]
  exact floor_Ico_shift_disjoint (h.1.1 i) (h.1.1 j) (hs i) (ht j) hlu

end ServerFloorRounding

/-! ### Server lower bounds and sequential non-overlap criteria -/

section ServerLowerBounds

variable {ι : Type*} {m : ℕ}

/-- Single-server total service lower bound: in any single-server schedule meeting makespan `C`,
the sum of all loading and unloading durations cannot exceed `C`. -/
theorem IsSingleServerSchedule.sum_load_add_unload_le [Fintype ι] {s p t S : ι → ℝ}
    {mach : ι → Fin m} {C : ℝ} (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i)
    (hsched : IsSingleServerSchedule s p t S mach)
    (hmake : MeetsParallelMakespan (jobLength s p t) S C) :
    ∑ i : ι, (s i + t i) ≤ C := by
  let startFn : Bool × ι → ℝ := fun x ↦ if x.1 then S x.2 + s x.2 + p x.2 else S x.2
  let durFn : Bool × ι → ℝ := fun x ↦ if x.1 then t x.2 else s x.2
  have hdisj : ((Finset.univ : Finset (Bool × ι)) : Set (Bool × ι)).PairwiseDisjoint
      (fun x ↦ Set.Ico (startFn x) (startFn x + durFn x)) := by
    rintro ⟨b₁, i⟩ _ ⟨b₂, j⟩ _ hne
    have heq_i : ∀ z, Set.Ico (startFn (false, z)) (startFn (false, z) + durFn (false, z)) =
        loadInterval s S z := fun z ↦ rfl
    have heq_u : ∀ z, Set.Ico (startFn (true, z)) (startFn (true, z) + durFn (true, z)) =
        unloadInterval s p t S z := fun z ↦ by
      dsimp only [startFn, durFn]
      simp only [unloadInterval, jobLength, ↓reduceIte, add_assoc]
    cases b₁ <;> cases b₂
    · have hij : i ≠ j := fun heq ↦ hne (by subst heq; rfl)
      change Disjoint (Set.Ico (startFn (false, i)) (startFn (false, i) + durFn (false, i)))
        (Set.Ico (startFn (false, j)) (startFn (false, j) + durFn (false, j)))
      rw [heq_i i, heq_i j]; exact hsched.2.1 i j hij
    · change Disjoint (Set.Ico (startFn (false, i)) (startFn (false, i) + durFn (false, i)))
        (Set.Ico (startFn (true, j)) (startFn (true, j) + durFn (true, j)))
      rw [heq_i i, heq_u j]; exact hsched.2.2.2 i j
    · change Disjoint (Set.Ico (startFn (true, i)) (startFn (true, i) + durFn (true, i)))
        (Set.Ico (startFn (false, j)) (startFn (false, j) + durFn (false, j)))
      rw [heq_u i, heq_i j]; exact (hsched.2.2.2 j i).symm
    · have hij : i ≠ j := fun heq ↦ hne (by subst heq; rfl)
      change Disjoint (Set.Ico (startFn (true, i)) (startFn (true, i) + durFn (true, i)))
        (Set.Ico (startFn (true, j)) (startFn (true, j) + durFn (true, j)))
      rw [heq_u i, heq_u j]; exact hsched.2.2.1 i j hij
  have hsum_le := sum_le_of_pairwiseDisjoint_Ico (Finset.univ : Finset (Bool × ι)) hmake.1
    (fun ⟨b, i⟩ _ ↦ by
      cases b
      · exact hsched.1.1 i
      · dsimp only [startFn]; simp only [↓reduceIte]; linarith [hsched.1.1 i, hs i, hp i])
    (fun ⟨b, i⟩ _ ↦ by cases b <;> [exact hs i; exact ht i])
    (fun ⟨b, i⟩ _ ↦ by
      have hmk := hmake.2 i; simp only [jobLength] at hmk
      cases b <;> dsimp only [startFn, durFn]
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp i, ht i]
      · simp only [↓reduceIte]; linarith)
    hdisj
  have hsum_eq : ∑ x : Bool × ι, durFn x = ∑ i : ι, (s i + t i) := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, durFn]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_comm (t i) (s i)
  linarith

/-- Two-machine boundary staggering lower bound for two-server schedules (`P_2, S_2 | s_j, t_j |
C_{max}`): on two machines, at least `min_j s_j` time elapses before both machines can start and at
least `min_j t_j` time elapses after one machine finishes its last unload, giving
`(min_i s_i + ∑ i, (s_i + p_i + t_i) + min_i t_i) / 2 ≤ C`. -/
theorem IsTwoServerSchedule.two_machine_staggered_lower_bound [Fintype ι] [Nonempty ι]
    {s p t S : ι → ℝ} {mach : ι → Fin 2} {C : ℝ}
    (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (hsched : IsTwoServerSchedule s p t S mach)
    (hmake : MeetsParallelMakespan (jobLength s p t) S C) :
    ((Finset.univ.inf' Finset.univ_nonempty s) + ∑ i : ι, jobLength s p t i +
        (Finset.univ.inf' Finset.univ_nonempty t)) / 2 ≤ C := by
  let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
  let tMin : ℝ := Finset.univ.inf' Finset.univ_nonempty t
  have hlen : ∀ i, 0 ≤ jobLength s p t i := fun i ↦ by
    simp only [jobLength]; linarith [hs i, hp i, ht i]
  have hsum_part : ∑ i ∈ Finset.univ.filter (fun i ↦ mach i = 0), jobLength s p t i +
      ∑ i ∈ Finset.univ.filter (fun i ↦ mach i = 1), jobLength s p t i =
      ∑ i : ι, jobLength s p t i := by
    have hfib := Finset.sum_fiberwise Finset.univ mach (jobLength s p t)
    simpa [Fin.sum_univ_two] using hfib
  have hload0 := machineLoad_le_makespan hsched.1 hmake hlen (0 : Fin 2)
  have hload1 := machineLoad_le_makespan hsched.1 hmake hlen (1 : Fin 2)
  have hs_le : ∀ i, sMin ≤ s i := fun i ↦ Finset.inf'_le s (Finset.mem_univ i)
  have ht_le : ∀ i, tMin ≤ t i := fun i ↦ Finset.inf'_le t (Finset.mem_univ i)
  let A₀ := Finset.univ.filter (fun i ↦ mach i = (0 : Fin 2))
  let A₁ := Finset.univ.filter (fun i ↦ mach i = (1 : Fin 2))
  have hsingle_mach : ∀ (k : Fin 2) (Ak' : Finset ι), (∀ i ∈ Ak', mach i = k) →
      (∑ i ∈ Ak', jobLength s p t i = ∑ i : ι, jobLength s p t i) → Ak'.Nonempty →
      ∑ i ∈ Ak', jobLength s p t i ≤ C →
      sMin + ∑ i : ι, jobLength s p t i + tMin ≤ 2 * C := by
    rintro k Ak' _ hsum ⟨w, hw⟩ hloadk
    have hsw : sMin ≤ s w := hs_le w; have htw : tMin ≤ t w := ht_le w
    have hw_len : s w + t w ≤ jobLength s p t w := by simp only [jobLength]; linarith [hp w]
    have hsingle_le : jobLength s p t w ≤ ∑ i ∈ Ak', jobLength s p t i :=
      Finset.single_le_sum (fun i _ ↦ hlen i) hw
    have hw_le_C : jobLength s p t w ≤ C := by linarith [hsched.1.1 w, hmake.2 w]
    linarith
  by_cases h0 : A₀.Nonempty
  · by_cases h1 : A₁.Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_mem_eq_inf' h0 S
      obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_mem_eq_inf' h1 S
      have hi₀_ne_i₁ : i₀ ≠ i₁ := fun heq ↦ by
        simp only [A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem hi₁_mem
        exact absurd (hi₀_mem.symm.trans (heq ▸ hi₁_mem)) (by decide)
      have hstart_gap : sMin ≤ max (S i₀) (S i₁) := by
        have hdisj_load := hsched.2.1 i₀ i₁ hi₀_ne_i₁
        rw [loadInterval_def, loadInterval_def, disjoint_Ico_iff (hs i₀) (hs i₁)] at hdisj_load
        rcases hdisj_load with hle | hle
        · exact (hs_le i₀).trans (by linarith [hsched.1.1 i₀, le_max_right (S i₀) (S i₁)])
        · exact (hs_le i₁).trans (by linarith [hsched.1.1 i₁, le_max_left (S i₀) (S i₁)])
      let endFn : ι → ℝ := fun i ↦ S i + jobLength s p t i
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_mem_eq_sup' h0 endFn
      obtain ⟨j₁, hj₁_mem, hj₁_max⟩ := Finset.exists_mem_eq_sup' h1 endFn
      have hj₀_ne_j₁ : j₀ ≠ j₁ := fun heq ↦ by
        simp only [A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem hj₁_mem
        exact absurd (hj₀_mem.symm.trans (heq ▸ hj₁_mem)) (by decide)
      have hend_gap : min (endFn j₀) (endFn j₁) + tMin ≤ C := by
        have hdisj_unload := hsched.2.2 j₀ j₁ hj₀_ne_j₁
        simp only [unloadInterval_def, jobLength_apply] at hdisj_unload
        have hre : ∀ z : ι,
            Set.Ico (S z + s z + p z) (S z + (s z + p z + t z)) =
              Set.Ico (S z + s z + p z) (S z + s z + p z + t z) := fun z ↦ by ring_nf
        rw [hre j₀, hre j₁, disjoint_Ico_iff (ht j₀) (ht j₁)] at hdisj_unload
        rcases hdisj_unload with hle | hle
        · have : endFn j₀ + t j₁ ≤ endFn j₁ := by
            simp only [endFn, jobLength] at hle ⊢; linarith
          have hj₁_le : endFn j₁ ≤ C := hmake.2 j₁
          linarith [min_le_left (endFn j₀) (endFn j₁), ht_le j₁]
        · have : endFn j₁ + t j₀ ≤ endFn j₀ := by
            simp only [endFn, jobLength] at hle ⊢; linarith
          have hj₀_le : endFn j₀ ≤ C := hmake.2 j₀
          linarith [min_le_right (endFn j₀) (endFn j₁), ht_le j₀]
      have hmach_window : ∀ (k : Fin 2)
          (hk_ne : (Finset.univ.filter (fun i ↦ mach i = k)).Nonempty)
          (iMin iMax : ι)
          (hiMin : S iMin = (Finset.univ.filter (fun i ↦ mach i = k)).inf' hk_ne S)
          (hiMax : endFn iMax = (Finset.univ.filter (fun i ↦ mach i = k)).sup' hk_ne endFn),
          ∑ i ∈ Finset.univ.filter (fun i ↦ mach i = k), jobLength s p t i ≤
            endFn iMax - S iMin := by
        intro k hk_ne iMin iMax hiMin hiMax
        let Ak := Finset.univ.filter (fun i ↦ mach i = k)
        let shiftS : ι → ℝ := fun i ↦ S i - S iMin
        have hshiftS_nonneg : ∀ i ∈ Ak, 0 ≤ shiftS i := fun i hi ↦ by
          have : S iMin ≤ S i := hiMin ▸ Finset.inf'_le S hi; linarith
        have hshiftS_le : ∀ i ∈ Ak, shiftS i + jobLength s p t i ≤ endFn iMax - S iMin :=
          fun i hi ↦ by
            have : endFn i ≤ endFn iMax := hiMax ▸ Finset.le_sup' endFn hi
            dsimp only [endFn, shiftS] at this ⊢; linarith
        have hshift_disj : (Ak : Set ι).PairwiseDisjoint
            (fun i ↦ Set.Ico (shiftS i) (shiftS i + jobLength s p t i)) := by
          intro a ha b hb hab
          have hdisj_ab : Disjoint (Set.Ico (S a) (S a + jobLength s p t a))
              (Set.Ico (S b) (S b + jobLength s p t b)) :=
            (pairwiseDisjoint_machine_filter hsched.1 k) ha hb hab
          have hpos_a : 0 < jobLength s p t a := by
            simp only [jobLength]; linarith [hs a, hp a, ht a]
          have hpos_b : 0 < jobLength s p t b := by
            simp only [jobLength]; linarith [hs b, hp b, ht b]
          rw [disjoint_Ico_iff hpos_a hpos_b] at hdisj_ab
          change Disjoint (Set.Ico (shiftS a) (shiftS a + jobLength s p t a))
            (Set.Ico (shiftS b) (shiftS b + jobLength s p t b))
          rw [disjoint_Ico_iff hpos_a hpos_b]; dsimp only [shiftS]
          rcases hdisj_ab with hle | hle <;> [left; right] <;> linarith
        have hspan_nonneg : 0 ≤ endFn iMax - S iMin := by
          obtain ⟨w, hw⟩ := hk_ne
          have h1w : S iMin ≤ S w := hiMin ▸ Finset.inf'_le S hw
          have h2w : endFn w ≤ endFn iMax := hiMax ▸ Finset.le_sup' endFn hw
          dsimp only [endFn] at h2w; linarith [hlen w]
        exact sum_le_of_pairwiseDisjoint_Ico Ak hspan_nonneg hshiftS_nonneg
          (fun i _ ↦ hlen i) hshiftS_le hshift_disj
      have hw0 := hmach_window 0 h0 i₀ j₀ hi₀_min.symm hj₀_max.symm
      have hw1 := hmach_window 1 h1 i₁ j₁ hi₁_min.symm hj₁_max.symm
      have hmax_end : max (endFn j₀) (endFn j₁) ≤ C := max_le (hmake.2 j₀) (hmake.2 j₁)
      have hmin_start : 0 ≤ min (S i₀) (S i₁) := le_min (hsched.1.1 i₀) (hsched.1.1 i₁)
      linarith [hsum_part, min_add_max (endFn j₀) (endFn j₁), min_add_max (S i₀) (S i₁)]
    · have hA1_empty : A₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      have hsum0 : ∑ i ∈ A₀, jobLength s p t i = ∑ i : ι, jobLength s p t i := by
        have hA1_zero : ∑ i ∈ A₁, jobLength s p t i = 0 := by rw [hA1_empty, Finset.sum_empty]
        linarith [hsum_part]
      linarith [hsingle_mach 0 A₀ (fun i hi ↦ (Finset.mem_filter.mp hi).2) hsum0 h0 hload0]
  · have hA0_empty : A₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    have h1 : A₁.Nonempty := by
      obtain ⟨w⟩ := ‹Nonempty ι›
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
      have h0ne : mach w ≠ 0 := fun hmw ↦ by
        have hw0 : w ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmw⟩
        rw [hA0_empty] at hw0; exact Finset.notMem_empty w hw0
      omega
    have hsum1 : ∑ i ∈ A₁, jobLength s p t i = ∑ i : ι, jobLength s p t i := by
      have hA0_zero : ∑ i ∈ A₀, jobLength s p t i = 0 := by rw [hA0_empty, Finset.sum_empty]
      linarith [hsum_part]
    linarith [hsingle_mach 1 A₁ (fun i hi ↦ (Finset.mem_filter.mp hi).2) hsum1 h1 hload1]

/-- Two-machine boundary staggering lower bound for single-server schedules. -/
theorem IsSingleServerSchedule.two_machine_staggered_lower_bound [Fintype ι] [Nonempty ι]
    {s p t S : ι → ℝ} {mach : ι → Fin 2} {C : ℝ}
    (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (hsched : IsSingleServerSchedule s p t S mach)
    (hmake : MeetsParallelMakespan (jobLength s p t) S C) :
    ((Finset.univ.inf' Finset.univ_nonempty s) + ∑ i : ι, jobLength s p t i +
        (Finset.univ.inf' Finset.univ_nonempty t)) / 2 ≤ C :=
  hsched.toIsTwoServerSchedule.two_machine_staggered_lower_bound hs hp ht hmake

private lemma pairwise_job_disjoint_of_server_gap {ι : Type*} {m : ℕ} {s p t S : ι → ℝ}
    {mach : ι → Fin m} (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (hsched : IsSingleServerSchedule s p t S mach)
    (hgap : ∀ i j, i ≠ j → Disjoint (Set.Ico (S i) (S i + jobLength s p t i))
      (Set.Ico (S j) (S j + jobLength s p t j)))
    {C : ℝ} [Fintype ι] (hmake : MeetsParallelMakespan (jobLength s p t) S C) :
    ∑ i : ι, jobLength s p t i ≤ C :=
  sum_le_of_pairwiseDisjoint_Ico Finset.univ hmake.1 (fun i _ ↦ hsched.1.1 i)
    (fun i _ ↦ by simp only [jobLength]; linarith [hs i, hp i, ht i])
    (fun i _ ↦ hmake.2 i) (fun i _ j _ hij ↦ hgap i j hij)

/-- Sequential non-overlap criterion (long loading): if every job's loading time strictly exceeds
every job's processing time (`∀ i j, p j < s i`), then in any single-server schedule all full job
intervals `[S i, S i + s i + p i + t i)` are pairwise disjoint, forcing sequential makespan
`∑ i, jobLength s p t i ≤ C`. -/
theorem IsSingleServerSchedule.sum_jobLength_le_of_proc_lt_load [Fintype ι] {s p t S : ι → ℝ}
    {mach : ι → Fin m} {C : ℝ} (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (hdom : ∀ i j, p j < s i) (hsched : IsSingleServerSchedule s p t S mach)
    (hmake : MeetsParallelMakespan (jobLength s p t) S C) :
    ∑ i : ι, jobLength s p t i ≤ C := by
  refine pairwise_job_disjoint_of_server_gap hs hp ht hsched (fun i j hij ↦ ?_) hmake
  have hlen_pos : ∀ z : ι, 0 < jobLength s p t z := fun z ↦ by
    simp only [jobLength]; linarith [hs z, hp z, ht z]
  rw [disjoint_Ico_iff (hlen_pos i) (hlen_pos j)]
  have hll := hsched.2.1 i j hij
  have hlu_ij := hsched.2.2.2 i j
  have hlu_ji := hsched.2.2.2 j i
  have hre : ∀ z : ι,
      unloadInterval s p t S z = Set.Ico (S z + s z + p z) (S z + s z + p z + t z) := fun z ↦ by
    simp only [unloadInterval, jobLength]; ring_nf
  rw [loadInterval_def, loadInterval_def, disjoint_Ico_iff (hs i) (hs j)] at hll
  rw [loadInterval_def, hre j, disjoint_Ico_iff (hs i) (ht j)] at hlu_ij
  rw [loadInterval_def, hre i, disjoint_Ico_iff (hs j) (ht i)] at hlu_ji
  simp only [jobLength]
  rcases hll with hSi_lt_Sj | hSj_lt_Si
  · have h_not : ¬ (S j + s j + p j + t j ≤ S i) := by
      linarith [hs i, hp i, ht i, hs j, hp j, ht j]
    rcases hlu_ij with h_i_before_j | h_j_before_i
    · rcases hlu_ji with h_j_before_i2 | h_i_before_j2
      · exfalso; linarith [hdom j i]
      · exact Or.inl (by linarith)
    · exact (h_not h_j_before_i).elim
  · have h_not : ¬ (S i + s i + p i + t i ≤ S j) := by
      linarith [hs i, hp i, ht i, hs j, hp j, ht j]
    rcases hlu_ji with h_j_before_i | h_i_before_j
    · rcases hlu_ij with h_i_before_j2 | h_j_before_i2
      · exfalso; linarith [hdom i j]
      · exact Or.inr (by linarith)
    · exact (h_not h_i_before_j).elim

/-- Sequential non-overlap criterion (long unloading): if every job's unloading time strictly
exceeds every job's processing time (`∀ i j, p i < t j`), then in any single-server schedule all
full job intervals are pairwise disjoint, forcing `∑ i, jobLength s p t i ≤ C`. -/
theorem IsSingleServerSchedule.sum_jobLength_le_of_proc_lt_unload [Fintype ι] {s p t S : ι → ℝ}
    {mach : ι → Fin m} {C : ℝ} (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < t i)
    (hdom : ∀ i j, p i < t j) (hsched : IsSingleServerSchedule s p t S mach)
    (hmake : MeetsParallelMakespan (jobLength s p t) S C) :
    ∑ i : ι, jobLength s p t i ≤ C := by
  refine pairwise_job_disjoint_of_server_gap hs hp ht hsched (fun i j hij ↦ ?_) hmake
  have hlen_pos : ∀ z : ι, 0 < jobLength s p t z := fun z ↦ by
    simp only [jobLength]; linarith [hs z, hp z, ht z]
  rw [disjoint_Ico_iff (hlen_pos i) (hlen_pos j)]
  have huu := hsched.2.2.1 i j hij
  have hlu_ij := hsched.2.2.2 i j; have hlu_ji := hsched.2.2.2 j i
  have hre : ∀ z : ι,
      unloadInterval s p t S z = Set.Ico (S z + s z + p z) (S z + s z + p z + t z) := fun z ↦ by
    simp only [unloadInterval, jobLength]; ring_nf
  rw [hre i, hre j, disjoint_Ico_iff (ht i) (ht j)] at huu
  rw [loadInterval_def, hre j, disjoint_Ico_iff (hs i) (ht j)] at hlu_ij
  rw [loadInterval_def, hre i, disjoint_Ico_iff (hs j) (ht i)] at hlu_ji
  simp only [jobLength]
  rcases huu with hUi_lt_Uj | hUj_lt_Ui
  · rcases hlu_ji with h_j_before_i | h_i_before_j
    · exfalso; linarith [hdom j i]
    · exact Or.inl (by linarith)
  · rcases hlu_ij with h_i_before_j | h_j_before_i
    · exfalso; linarith [hdom i j]
    · exact Or.inr (by linarith)

end ServerLowerBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and server-count separation (positive witness): on `m = 2` machines and `Fin 3`
unit-stage jobs (`s = p = t = 1`, length `3`), a two-server schedule achieves makespan `6` via
start times `(0, 1, 3)` on machines `(0, 1, 0)`. -/
theorem exists_isTwoServerSchedule_fin3_six :
    ∃ (S : Fin 3 → ℝ) (mach : Fin 3 → Fin 2),
      IsTwoServerSchedule (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) S mach ∧
        MeetsParallelMakespan
          (jobLength (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)) S 6 := by
  refine ⟨![0, 1, 3], fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨⟨fun i ↦ ?_, fun i j hij hmach ↦ ?_⟩, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩,
    ⟨by norm_num, fun i ↦ ?_⟩⟩
  · fin_cases i <;> norm_num
  · rw [disjoint_Ico_iff (by norm_num [jobLength]) (by norm_num [jobLength])]
    fin_cases i <;> fin_cases j <;> norm_num [jobLength] at *
  · rw [loadInterval_def, loadInterval_def, disjoint_Ico_iff zero_lt_one zero_lt_one]
    fin_cases i <;> fin_cases j <;> norm_num at *
  · simp only [unloadInterval_def, jobLength_apply]
    have hre : ∀ z : Fin 3,
        Set.Ico ((![0, 1, 3] : Fin 3 → ℝ) z + 1 + 1)
            ((![0, 1, 3] : Fin 3 → ℝ) z + (1 + 1 + 1)) =
          Set.Ico ((![0, 1, 3] : Fin 3 → ℝ) z + 2)
            ((![0, 1, 3] : Fin 3 → ℝ) z + 2 + 1) := fun _ ↦ by ring_nf
    rw [hre i, hre j, disjoint_Ico_iff zero_lt_one zero_lt_one]
    fin_cases i <;> fin_cases j <;> norm_num at *
  · fin_cases i <;> norm_num [jobLength]

/-- Sharpness of two servers vs. one server (negative witness): on `m = 2` machines and `Fin 3`
unit-stage jobs (`s = p = t = 1`), any single-server schedule requires makespan at least `7`
(strictly worse than the two-server makespan `6`), because `6` server operations fill `[0, 6)` and
at least one processing interval must separate the loading and unloading of each job. -/
theorem not_exists_isSingleServerSchedule_fin3_lt_seven :
    ¬ ∃ (S : Fin 3 → ℝ) (mach : Fin 3 → Fin 2) (C : ℝ),
      C < 7 ∧
        IsSingleServerSchedule (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) S mach ∧
          MeetsParallelMakespan
            (jobLength (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)) S C := by
  rintro ⟨S, mach, C, hC, hsched, hmake⟩
  have h1n : ∀ i : Fin 3, 0 < (1 : ℕ) := fun _ ↦ Nat.zero_lt_one
  have hschedCast : IsSingleServerSchedule (fun i : Fin 3 ↦ ((1 : ℕ) : ℝ))
      (fun i ↦ ((1 : ℕ) : ℝ)) (fun i ↦ ((1 : ℕ) : ℝ)) S mach := by simpa using hsched
  have hsched' := hschedCast.floor h1n h1n h1n
  have hmakeCast : MeetsParallelMakespan (fun i : Fin 3 ↦ ((3 : ℕ) : ℝ)) S C := by
    refine ⟨hmake.1, fun i ↦ ?_⟩
    have hi := hmake.2 i; simp only [jobLength] at hi; norm_num at hi ⊢; exact hi
  obtain ⟨hmake', _⟩ := hmakeCast.floor_real hsched.1.1
  let sN : Fin 3 → ℕ := fun i ↦ ⌊S i⌋₊
  have hC6 : ⌊C⌋₊ ≤ 6 := by
    by_contra h7; push Not at h7
    have h7' : (7 : ℝ) ≤ (⌊C⌋₊ : ℝ) := by exact_mod_cast h7
    linarith
  have hle6 : ∀ i : Fin 3, sN i + 3 ≤ 6 := fun i ↦ by
    have hi : ((sN i + 3 : ℕ) : ℝ) ≤ (⌊C⌋₊ : ℝ) := by
      have hmi := hmake'.2 i; dsimp only at hmi
      have : ((sN i + 3 : ℕ) : ℝ) = (⌊S i⌋₊ : ℝ) + ((3 : ℕ) : ℝ) := by push_cast; rfl
      rw [this]; exact hmi
    have : sN i + 3 ≤ ⌊C⌋₊ := by exact_mod_cast hi
    omega
  have hdisj_unit : ∀ (a b : ℕ), Disjoint (Set.Ico (a : ℝ) (a + 1)) (Set.Ico (b : ℝ) (b + 1)) →
      a ≠ b := fun a b h heq ↦ by
    subst heq; exact Set.disjoint_left.mp h ⟨le_rfl, lt_add_one _⟩ ⟨le_rfl, lt_add_one _⟩
  have hslot : ∀ i j : Fin 3, i ≠ j → sN i ≠ sN j ∧ sN i + 2 ≠ sN j + 2 := fun i j hij ↦
    ⟨hdisj_unit _ _ (by simpa [sN, loadInterval] using hsched'.2.1 i j hij),
      hdisj_unit _ _ (by
        have huu := hsched'.2.2.1 i j hij; simp only [unloadInterval, jobLength] at huu
        convert huu using 2 <;> push_cast <;> ring)⟩
  have hcross : ∀ i j : Fin 3, sN i ≠ sN j + 2 := fun i j ↦ hdisj_unit _ _ (by
    have hlu := hsched'.2.2.2 i j; simp only [loadInterval, unloadInterval, jobLength] at hlu
    convert hlu using 2 <;> push_cast <;> ring)
  have h01 := hslot 0 1 (by decide); have h02 := hslot 0 2 (by decide)
  have h12 := hslot 1 2 (by decide)
  have c00 := hcross 0 0; have c01 := hcross 0 1; have c02 := hcross 0 2
  have c10 := hcross 1 0; have c11 := hcross 1 1; have c12 := hcross 1 2
  have c20 := hcross 2 0; have c21 := hcross 2 1; have c22 := hcross 2 2
  have hb0 := hle6 0; have hb1 := hle6 1; have hb2 := hle6 2; omega

/-- Negative sharpness witness for the greedy interval coloring theorem
(`Scheduling.exists_mach_isParallelSchedule_natCast_iff`): three mutually overlapping unit
intervals on `Fin 3` at time `0` cannot be scheduled on `m = 2` parallel machines. -/
theorem not_exists_mach_isParallelSchedule_three_overlap :
    ¬ ∃ mach : Fin 3 → Fin 2,
      IsParallelSchedule (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) mach := by
  have heq : (fun _ : Fin 3 ↦ (1 : ℝ)) = (fun i ↦ ((1 : ℕ) : ℝ)) := by funext _; norm_num
  have heq0 : (fun _ : Fin 3 ↦ (0 : ℝ)) = (fun i ↦ ((0 : ℕ) : ℝ)) := by funext _; norm_num
  rw [heq, heq0, exists_mach_isParallelSchedule_natCast_iff (T := 1)
    (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ le_rfl)]
  push Not; exact ⟨0, Nat.zero_le 1, by simp⟩

end Witnesses

end Scheduling
