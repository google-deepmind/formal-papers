/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeBox
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.WiredSampling

/-!
# Driven Wired Activated Random Walk on Lattice Cubes and Wired Threshold Density

This module specializes the uniformly driven wired activated random walk (ARW) Markov chain to the
positive integer lattice cube `[1, L]^d ⊆ ℤ^d` under standard Lean axioms, proving escape-path
existence, particle-count conservation bounds, expected sleeping-count bounds, properties of the
wired threshold density, and the canonical statement of the ARW hockey-stick conjecture.

## Main declarations

- **Positive lattice cube and uniformly driven chain law**:
  `posLatticeBox`, `card_posLatticeBox`, `hasEscapePaths_posLatticeBox`, `wiredUniformChainVec`,
  `isProbDist_wiredUniformChainVec`, `wiredUniformChainLaw`,
  `isProbabilityMeasure_wiredUniformChainLaw`.
- **Particle conservation, wired threshold density, and hockey-stick conjecture**:
  `wiredConfigCount`, `wiredUniformChainVec_eq_zero_of_lt_count`,
  `wiredUniformChainLaw_count_le`, `wiredExpectedSleepingCount`,
  `wiredExpectedSleepingCount_le_volume`, `wiredExpectedSleepingCount_le_steps`,
  `wiredDensityRatio`, `wiredThresholdDensity`, `wiredThresholdDensity_nonneg`,
  `wiredThresholdDensity_le_one`, `wiredThresholdDensity_eq_zero_of_nonpos`,
  `ARWHockeyStickConjecture`, `exists_nontrivial_wiredChain_witness`.

## References

* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix ENNReal Topology

namespace ProbabilityTheory

private lemma measure_smul_apply_eq {Ω : Type*} [MeasurableSpace Ω] (c : ℝ≥0∞)
    (μ : Measure Ω) (s : Set Ω) : (c • μ) s = c * μ s := rfl

private lemma sleepCount_addActive (s : ARWState) : s.addActive.sleepCount = 0 := by
  cases s <;> rfl

private lemma sleepCount_subActive_of_isActive {s : ARWState} (hs : s.IsActive) :
    s.subActive.sleepCount = 0 := by
  rcases ARWState.isActive_iff_exists.mp hs with ⟨_ | n, rfl⟩ <;> rfl

section LatticeCubeAndThreshold

/-- The positive integer lattice cube `[1, L]^d ⊆ ℤ^d`. -/
def posLatticeBox (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (L : ℤ)

/-- Definitional expansion of `posLatticeBox`. -/
theorem posLatticeBox_def (d L : ℕ) :
    posLatticeBox d L = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (L : ℤ) := by rfl

/-- Membership characterization for `posLatticeBox d L`. -/
@[simp]
theorem mem_posLatticeBox {d L : ℕ} {x : Fin d → ℤ} :
    x ∈ posLatticeBox d L ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [posLatticeBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The cardinality of `posLatticeBox d L` is `L ^ d`. -/
@[simp]
theorem card_posLatticeBox (d L : ℕ) : (posLatticeBox d L).card = L ^ d := by
  rw [posLatticeBox_def, Fintype.card_piFinset_const, Int.card_Icc]
  have : ((L : ℤ) + 1 - 1).toNat = L := by omega
  rw [this]

/-- `posLatticeBox d L` is nonempty whenever `1 ≤ L`. -/
theorem posLatticeBox_nonempty (d : ℕ) {L : ℕ} (hL : 1 ≤ L) : (posLatticeBox d L).Nonempty :=
  ⟨fun _ ↦ 1, mem_posLatticeBox.mpr fun _ ↦ ⟨le_rfl, by omega⟩⟩

/-- Every positive lattice cube `[1, L]^d` (`d ≥ 1`) admits escape paths under
`latticeNeighbors d`. -/
theorem hasEscapePaths_posLatticeBox (d L : ℕ) [NeZero d] :
    HasEscapePaths (latticeNeighbors d) (posLatticeBox d L) := by
  refine hasEscapePaths_iff_exists_dist.mpr ⟨fun x ↦ (x 0).toNat, fun x hx ↦ ?_⟩
  have h1 := (mem_posLatticeBox.mp hx) 0
  refine ⟨x + PaperLib.ProbabilityTheory.latticeSignedBasis d (0, false),
    add_latticeSignedBasis_mem_latticeNeighbors x (0, false), ?_⟩
  by_cases htop : x 0 = 1
  · left; intro hmem; have h0 := ((mem_posLatticeBox.mp hmem) 0).1; simp [htop] at h0
  · right; refine ⟨mem_posLatticeBox.mpr fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        simp only [Pi.add_apply, PaperLib.ProbabilityTheory.latticeSignedBasis_apply,
          ↓reduceIte, Bool.false_eq_true]
        omega
      · simp only [Pi.add_apply, PaperLib.ProbabilityTheory.latticeSignedBasis_apply, hi,
          ↓reduceIte, add_zero]
        exact (mem_posLatticeBox.mp hx) i
    · dsimp only
      simp only [Pi.add_apply, PaperLib.ProbabilityTheory.latticeSignedBasis_apply,
        ↓reduceIte, Bool.false_eq_true]
      omega

/-- State distribution vector after `k` steps of the uniformly driven wired ARW chain on `[1, L]^d`
started from the empty configuration. -/
noncomputable def wiredUniformChainVec (d : ℕ) (lam : ℝ) (L k : ℕ) :
    (posLatticeBox d L → Bool) → ℝ :=
  (fun w ↦ if w = (fun _ ↦ false) then (1 : ℝ) else 0) ᵥ*
    (wiredUniformMatrix (posLatticeBox d L) (latticeNeighbors d) lam) ^ k

/-- Definitional expansion of `wiredUniformChainVec`. -/
theorem wiredUniformChainVec_def (d : ℕ) (lam : ℝ) (L k : ℕ) :
    wiredUniformChainVec d lam L k =
      (fun w ↦ if w = (fun _ ↦ false) then (1 : ℝ) else 0) ᵥ*
        (wiredUniformMatrix (posLatticeBox d L) (latticeNeighbors d) lam) ^ k := by rfl

/-- `wiredUniformChainVec d lam L k` is a finite probability distribution for `[NeZero d]`. -/
theorem isProbDist_wiredUniformChainVec (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    IsProbDist (wiredUniformChainVec d lam L k) := by
  rw [wiredUniformChainVec_def]
  exact ((isStochasticMatrix_wiredUniformMatrix (posLatticeBox d L)
      (latticeNeighbors_nonempty d) lam).pow k).vecMul_isProbDist
    (isProbDist_ite_eq (fun _ : posLatticeBox d L ↦ false))

/-- Law of the uniformly driven wired ARW chain on `[1, L]^d` after `k` steps, started from the
empty configuration. -/
noncomputable def wiredUniformChainLaw (d : ℕ) (lam : ℝ) (L k : ℕ) :
    Measure (posLatticeBox d L → Bool) :=
  ∑ w : posLatticeBox d L → Bool,
    ENNReal.ofReal (wiredUniformChainVec d lam L k w) • Measure.dirac w

/-- Definitional expansion of `wiredUniformChainLaw`. -/
theorem wiredUniformChainLaw_def (d : ℕ) (lam : ℝ) (L k : ℕ) :
    wiredUniformChainLaw d lam L k =
      ∑ w : posLatticeBox d L → Bool,
        ENNReal.ofReal (wiredUniformChainVec d lam L k w) • Measure.dirac w := by rfl

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (μ : ι → Measure Ω) (t : Set Ω) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Singleton mass of `wiredUniformChainLaw d lam L k` at `w`. -/
@[simp]
theorem wiredUniformChainLaw_singleton (d : ℕ) (lam : ℝ) (L k : ℕ)
    (w : posLatticeBox d L → Bool) :
    wiredUniformChainLaw d lam L k {w} = ENNReal.ofReal (wiredUniformChainVec d lam L k w) := by
  rw [wiredUniformChainLaw_def, measure_finset_sum_apply, Finset.sum_eq_single w]
  · simp
  · intro u _ hu; simp [hu.symm]
  · intro h; exact (h (Finset.mem_univ w)).elim

/-- `wiredUniformChainLaw d lam L k` is a probability measure for `[NeZero d]`. -/
theorem isProbabilityMeasure_wiredUniformChainLaw (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    IsProbabilityMeasure (wiredUniformChainLaw d lam L k) := by
  refine ⟨?_⟩
  rw [wiredUniformChainLaw_def, measure_finset_sum_apply]
  simp only [measure_smul_apply_eq, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  exact (isProbDist_wiredUniformChainVec d lam L k).sum_ofReal

/-- Number of sleeping particles in a Boolean configuration `w : Λ → Bool`. -/
def wiredConfigCount {V : Type*} {Λ : Finset V} (w : Λ → Bool) : ℕ :=
  (Finset.univ.filter fun x : Λ ↦ w x = true).card

/-- Definitional expansion of `wiredConfigCount`. -/
theorem wiredConfigCount_def {V : Type*} {Λ : Finset V} (w : Λ → Bool) :
    wiredConfigCount w = (Finset.univ.filter fun x : Λ ↦ w x = true).card := by rfl

/-- `wiredConfigCount w` is at most `Λ.card`. -/
theorem wiredConfigCount_le_card {V : Type*} {Λ : Finset V} (w : Λ → Bool) :
    wiredConfigCount w ≤ Λ.card := by
  rw [wiredConfigCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_coe Λ)

/-- The empty configuration has `wiredConfigCount = 0`. -/
@[simp]
theorem wiredConfigCount_false {V : Type*} {Λ : Finset V} :
    wiredConfigCount (fun _ : Λ ↦ false) = 0 := by simp [wiredConfigCount_def]

private lemma sum_particleCount_boolToARWConfig {V : Type*} [DecidableEq V] (Λ : Finset V)
    (w : Λ → Bool) :
    ∑ z ∈ Λ, (boolToARWConfig Λ w z).particleCount = wiredConfigCount w := by
  rw [wiredConfigCount_def, Finset.card_filter, ← Finset.sum_attach Λ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [boolToARWConfig_apply, x.property, ↓reduceDIte]; cases w x <;> rfl

private lemma wiredSingleSiteMatrix_eq_zero_of_count_gt {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    {v : V} {w w' : Λ → Bool} (hgt : wiredConfigCount w + 1 < wiredConfigCount w') :
    wiredSingleSiteMatrix Λ adj lam v w w' = 0 := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  rw [wiredSingleSiteMatrix_apply, measureReal_def]
  suffices h0 : arwStackMeasure adj lam
      {ω | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'} = 0 by simp [h0]
  refine measure_mono_null (t := {ω | ¬ StabilizesOn Λ ω (wiredAddActive Λ v w)}) ?_
    (ae_iff.mp (ae_stabilizesOn_arwState hadj hEsc lam (wiredAddActive Λ v w)))
  intro ω hω hstab
  rcases (stabilizesOn_iff _ _ _).mp hstab with ⟨β, hβ⟩
  have hpc_le := sum_particleCount_toppleOn_le hβ.1
  have hpc_w' : wiredConfigCount w' =
      ∑ z ∈ Λ, (toppleOn Λ ω (wiredAddActive Λ v w) β z).particleCount := by
    rw [← sum_particleCount_boolToARWConfig Λ w', ← hω,
      boolToARWConfig_terminalBoolConfig hstab, terminalStateConfig_eq_of_isStabilizingSeq hβ]
  have hpc_init : ∑ z ∈ Λ, (wiredAddActive Λ v w z).particleCount ≤ wiredConfigCount w + 1 := by
    rw [← sum_particleCount_boolToARWConfig Λ w]
    by_cases hv : v ∈ Λ
    · have her : ∑ z ∈ Λ.erase v, (wiredAddActive Λ v w z).particleCount =
          ∑ z ∈ Λ.erase v, (boolToARWConfig Λ w z).particleCount :=
        Finset.sum_congr rfl fun z hz ↦ by
          simp [wiredAddActive_apply, Function.update_of_ne (Finset.mem_erase.mp hz).1]
      rw [← Finset.add_sum_erase Λ (fun z ↦ (wiredAddActive Λ v w z).particleCount) hv,
        ← Finset.add_sum_erase Λ (fun z ↦ (boolToARWConfig Λ w z).particleCount) hv,
        wiredAddActive_apply, Function.update_self, ARWState.particleCount_addActive, her]
      omega
    · have heq : ∑ z ∈ Λ, (wiredAddActive Λ v w z).particleCount =
          ∑ z ∈ Λ, (boolToARWConfig Λ w z).particleCount :=
        Finset.sum_congr rfl fun z hz ↦ by
          have hzv : z ≠ v := fun h ↦ hv (h ▸ hz)
          simp [wiredAddActive_apply, Function.update_of_ne hzv]
      rw [heq]; exact Nat.le_succ _
  omega

/-- Particle-count conservation bound for the uniformly driven chain on `[1, L]^d`: after `k` steps
from the empty configuration, every configuration with strictly more than `k` sleeping particles
has zero probability. -/
theorem wiredUniformChainVec_eq_zero_of_lt_count (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ)
    {w : posLatticeBox d L → Bool} (hlt : k < wiredConfigCount w) :
    wiredUniformChainVec d lam L k w = 0 := by
  induction k generalizing w with
  | zero =>
    rw [wiredUniformChainVec_def, pow_zero, Matrix.vecMul_one]
    have hne : w ≠ fun _ ↦ false := fun h ↦ by rw [h, wiredConfigCount_false] at hlt; omega
    simp [hne]
  | succ k ih =>
    rw [wiredUniformChainVec_def, pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : k < wiredConfigCount u
    · rw [show ((fun x ↦ if x = (fun _ ↦ false) then (1 : ℝ) else 0) ᵥ*
          wiredUniformMatrix (posLatticeBox d L) (latticeNeighbors d) lam ^ k) u =
          wiredUniformChainVec d lam L k u from rfl, ih hu, zero_mul]
    · have hgt : wiredConfigCount u + 1 < wiredConfigCount w := by omega
      have hM0 : wiredUniformMatrix (posLatticeBox d L) (latticeNeighbors d) lam u w = 0 := by
        by_cases hne : (posLatticeBox d L).Nonempty
        · rw [wiredUniformMatrix_apply_of_nonempty hne,
            Finset.sum_eq_zero fun v _ ↦ wiredSingleSiteMatrix_eq_zero_of_count_gt
              (latticeNeighbors_nonempty d) (hasEscapePaths_posLatticeBox d L) lam hgt, mul_zero]
        · rw [wiredUniformMatrix_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          have hne_uw : u ≠ w := fun h ↦ by rw [h] at hu; omega
          simp [hne_uw]
      rw [hM0, mul_zero]

/-- Under `wiredUniformChainLaw d lam L k`, the event `{w | k < wiredConfigCount w}` has measure
zero (so `wiredConfigCount w ≤ k` holds almost surely). -/
theorem wiredUniformChainLaw_count_le (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    wiredUniformChainLaw d lam L k {w : posLatticeBox d L → Bool | k < wiredConfigCount w} = 0 := by
  rw [wiredUniformChainLaw_def, measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  simp only [measure_smul_apply_eq, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator]
  split_ifs with h
  · simp [wiredUniformChainVec_eq_zero_of_lt_count d lam L k h]
  · simp

/-- Expected number of sleeping particles after `k` steps of the uniformly driven wired ARW chain on
`[1, L]^d`. -/
noncomputable def wiredExpectedSleepingCount (d : ℕ) (lam : ℝ) (L k : ℕ) : ℝ :=
  ∑ w : posLatticeBox d L → Bool, wiredUniformChainVec d lam L k w * (wiredConfigCount w : ℝ)

/-- Definitional expansion of `wiredExpectedSleepingCount`. -/
theorem wiredExpectedSleepingCount_def (d : ℕ) (lam : ℝ) (L k : ℕ) :
    wiredExpectedSleepingCount d lam L k =
      ∑ w : posLatticeBox d L → Bool,
        wiredUniformChainVec d lam L k w * (wiredConfigCount w : ℝ) := by rfl

/-- `wiredExpectedSleepingCount` is nonnegative for `[NeZero d]`. -/
theorem wiredExpectedSleepingCount_nonneg (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    0 ≤ wiredExpectedSleepingCount d lam L k :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg ((isProbDist_wiredUniformChainVec d lam L k).nonneg w) (Nat.cast_nonneg _)

/-- `wiredExpectedSleepingCount` is bounded above by the box volume `L ^ d`. -/
theorem wiredExpectedSleepingCount_le_volume (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    wiredExpectedSleepingCount d lam L k ≤ (L ^ d : ℝ) := by
  have hpd := isProbDist_wiredUniformChainVec d lam L k
  calc wiredExpectedSleepingCount d lam L k
      ≤ ∑ w : posLatticeBox d L → Bool, wiredUniformChainVec d lam L k w * (L ^ d : ℝ) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (by
          have hle := wiredConfigCount_le_card w; rw [card_posLatticeBox] at hle
          exact_mod_cast hle) (hpd.nonneg w)
    _ = (∑ w : posLatticeBox d L → Bool, wiredUniformChainVec d lam L k w) * (L ^ d : ℝ) :=
        (Finset.sum_mul ..).symm
    _ = (L ^ d : ℝ) := by rw [hpd.sum_eq_one, one_mul]

/-- `wiredExpectedSleepingCount` is bounded above by the driving step count `k`. -/
theorem wiredExpectedSleepingCount_le_steps (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    wiredExpectedSleepingCount d lam L k ≤ (k : ℝ) := by
  have hpd := isProbDist_wiredUniformChainVec d lam L k
  calc wiredExpectedSleepingCount d lam L k
      ≤ ∑ w : posLatticeBox d L → Bool, wiredUniformChainVec d lam L k w * (k : ℝ) :=
        Finset.sum_le_sum fun w _ ↦ by
          by_cases hlt : k < wiredConfigCount w
          · rw [wiredUniformChainVec_eq_zero_of_lt_count d lam L k hlt, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_lt.mp hlt)) (hpd.nonneg w)
    _ = (∑ w : posLatticeBox d L → Bool, wiredUniformChainVec d lam L k w) * (k : ℝ) :=
        (Finset.sum_mul ..).symm
    _ = (k : ℝ) := by rw [hpd.sum_eq_one, one_mul]

/-- Finite-volume expected sleeping density after `⌊t * L^d⌋₊` steps on `[1, L]^d`
(`0` at `L = 0`). -/
noncomputable def wiredDensityRatio (d : ℕ) (lam t : ℝ) (L : ℕ) : ℝ :=
  if L = 0 then 0 else wiredExpectedSleepingCount d lam L ⌊t * (L ^ d : ℝ)⌋₊ / (L ^ d : ℝ)

/-- Definitional expansion of `wiredDensityRatio`. -/
theorem wiredDensityRatio_def (d : ℕ) (lam t : ℝ) (L : ℕ) :
    wiredDensityRatio d lam t L =
      if L = 0 then 0 else
        wiredExpectedSleepingCount d lam L ⌊t * (L ^ d : ℝ)⌋₊ / (L ^ d : ℝ) := by rfl

/-- `wiredDensityRatio` is nonnegative for `[NeZero d]`. -/
theorem wiredDensityRatio_nonneg (d : ℕ) [NeZero d] (lam t : ℝ) (L : ℕ) :
    0 ≤ wiredDensityRatio d lam t L := by
  rw [wiredDensityRatio_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (wiredExpectedSleepingCount_nonneg d lam L _) (by positivity)

/-- `wiredDensityRatio` is at most `1` for `[NeZero d]`. -/
theorem wiredDensityRatio_le_one (d : ℕ) [NeZero d] (lam t : ℝ) (L : ℕ) :
    wiredDensityRatio d lam t L ≤ 1 := by
  rw [wiredDensityRatio_def]; split_ifs with hL
  · exact zero_le_one
  · have hpos : (0 : ℝ) < (L ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)) d
    exact (div_le_one hpos).mpr (wiredExpectedSleepingCount_le_volume d lam L _)

/-- `wiredDensityRatio` is at most `t` whenever `0 ≤ t` and `[NeZero d]`. -/
theorem wiredDensityRatio_le_self (d : ℕ) [NeZero d] (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) (L : ℕ) :
    wiredDensityRatio d lam t L ≤ t := by
  rw [wiredDensityRatio_def]; split_ifs with hL
  · exact ht
  · have hpos : (0 : ℝ) < (L ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)) d
    exact (div_le_iff₀ hpos).mpr ((wiredExpectedSleepingCount_le_steps d lam L _).trans
      (Nat.floor_le (mul_nonneg ht hpos.le)))

/-- Upper boundedness of `wiredDensityRatio d lam t` along `atTop`. -/
theorem isBoundedUnder_wiredDensityRatio (d : ℕ) [NeZero d] (lam t : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (wiredDensityRatio d lam t) :=
  ⟨1, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall fun L ↦ wiredDensityRatio_le_one d lam t L)⟩

/-- Coboundedness of `wiredDensityRatio d lam t` along `atTop`. -/
theorem isCoboundedUnder_wiredDensityRatio (d : ℕ) [NeZero d] (lam t : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (wiredDensityRatio d lam t) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun L ↦ wiredDensityRatio_nonneg d lam t L)

/-- The wired-chain threshold density `ρ_w(d, lam)`: the infimum of all `t > 0` where the asymptotic
upper density of sleeping particles after `⌊t * L^d⌋₊` uniformly driven steps falls strictly below
`t`. -/
noncomputable def wiredThresholdDensity (d : ℕ) (lam : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t}

/-- Definitional expansion of `wiredThresholdDensity`. -/
theorem wiredThresholdDensity_def (d : ℕ) (lam : ℝ) :
    wiredThresholdDensity d lam =
      sInf {t : ℝ | 0 < t ∧ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t} := by rfl

/-- `wiredThresholdDensity d lam` is always nonnegative. -/
theorem wiredThresholdDensity_nonneg (d : ℕ) (lam : ℝ) : 0 ≤ wiredThresholdDensity d lam :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- `wiredThresholdDensity d lam` is at most `1` in every positive dimension `d ≥ 1`. -/
theorem wiredThresholdDensity_le_one (d : ℕ) [NeZero d] (lam : ℝ) :
    wiredThresholdDensity d lam ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by linarith, ?_⟩
  exact lt_of_le_of_lt (Filter.limsup_le_of_le (isCoboundedUnder_wiredDensityRatio d lam (1 + ε))
    (Filter.Eventually.of_forall fun L ↦ wiredDensityRatio_le_one d lam (1 + ε) L)) (by linarith)

private lemma wiredExpectedSleepingCount_eq_zero_of_nonpos (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : lam ≤ 0) (L k : ℕ) :
    wiredExpectedSleepingCount d lam L k = 0 := by
  have hp1 : sleepSuccessProb lam = 1 :=
    Subtype.ext (by
      change 1 / (1 + max lam 0) = (1 : ℝ)
      rw [max_eq_right hlam]; norm_num)
  have hsleep_zero_ae (Λ : Finset (Fin d → ℤ)) :
      ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam, ∀ x ∈ Λ, ∀ j : ℕ, ω.sleep x j = 0 := by
    have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
    refine (ae_ball_iff Λ.countable_toSet).mpr fun x _ ↦ ae_all_iff.mpr fun j ↦ ?_
    rw [ae_iff]
    have hms : Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ ω.sleep x j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_sleep)
    have h1 : arwStackMeasure (latticeNeighbors d) lam
        ((fun ω : ARWStack (Fin d → ℤ) ↦ ω.sleep x j) ⁻¹' {0}) = 1 := by
      rw [← Measure.map_apply hms (measurableSet_singleton 0),
        map_sleep_eval_arwStackMeasure (latticeNeighbors_nonempty d) lam x j,
        geometricMeasure_singleton (sleepSuccessProb_ne_zero lam) 0, hp1]
      simp
    have hcomp := measure_compl (hms (measurableSet_singleton 0))
      (measure_ne_top (arwStackMeasure (latticeNeighbors d) lam) _)
    rw [h1, measure_univ, tsub_self] at hcomp; exact hcomp
  have hstep_zero (v : Fin d → ℤ) (w' : posLatticeBox d L → Bool)
      (hne : w' ≠ fun _ ↦ false) :
      wiredSingleSiteMatrix (posLatticeBox d L) (latticeNeighbors d) lam v
        (fun _ ↦ false) w' = 0 := by
    have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
    rw [wiredSingleSiteMatrix_apply, measureReal_def]
    suffices h0 : arwStackMeasure (latticeNeighbors d) lam
        {ω | terminalBoolConfig (posLatticeBox d L)
          (wiredAddActive (posLatticeBox d L) v fun _ ↦ false) ω = w'} = 0 by simp [h0]
    have hae := (ae_stabilizesOn_arwState (latticeNeighbors_nonempty d)
      (hasEscapePaths_posLatticeBox d L) lam
      (wiredAddActive (posLatticeBox d L) v fun _ ↦ false)).and
      (hsleep_zero_ae (posLatticeBox d L))
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro ω hω ⟨hstab, hsz⟩
    rcases (stabilizesOn_iff _ _ _).mp hstab with ⟨β, hβ⟩
    have hno_sleep : ∀ α : List (Fin d → ℤ),
        IsLegalSeq (posLatticeBox d L) ω (wiredAddActive (posLatticeBox d L) v fun _ ↦ false) α →
        ∀ z ∈ posLatticeBox d L,
          (toppleOn (posLatticeBox d L) ω
            (wiredAddActive (posLatticeBox d L) v fun _ ↦ false) α z).sleepCount = 0 := by
      intro α; induction α with
      | nil =>
        intro _ z hz
        simp only [toppleOn_nil, restrictConfig_apply, hz, ↓reduceIte, wiredAddActive_apply]
        by_cases hzv : z = v
        · subst hzv; rw [Function.update_self, sleepCount_addActive]
        · simp [hzv, boolToARWConfig_apply, hz]
      | cons x γ ih =>
        intro hleg z hz; rcases hleg with ⟨hγ, hxΛ, hxact⟩
        have hbi_eq : ∀ m : ℕ, blockStart (ω.sleep x) m = m := fun m ↦ by
          induction m with | zero => rfl | succ m ihm => rw [blockStart_succ, ihm, hsz x hxΛ m]
        have hfi : flatInstr (ω.move x) (ω.sleep x) (wordOdom γ x) =
            .move (ω.move x (wordOdom γ x)) := by
          have := flatInstr_blockStart_add_eq_move (ω.move x) (ω.sleep x) (wordOdom γ x)
          rwa [hbi_eq, hsz x hxΛ _, add_zero] at this
        rw [toppleOn_cons, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim,
          hfi, applyInstr_move]
        by_cases hself : ω.move x (wordOdom γ x) = x
        · rw [hself, moveTrans_self_of_isActive hxact]; exact ih hγ z hz
        · have hne' : x ≠ ω.move x (wordOdom γ x) := Ne.symm hself
          by_cases hzx : z = x
          · subst hzx; rw [moveTrans_apply_self hne', sleepCount_subActive_of_isActive hxact]
          · by_cases hzm : z = ω.move x (wordOdom γ x)
            · subst hzm; rw [moveTrans_apply_target hne', sleepCount_addActive]
            · rw [moveTrans_apply_of_ne hzx hzm]; exact ih hγ z hz
    apply hne; rw [← hω]; ext x
    simp only [terminalBoolConfig_apply, terminalStateConfig_eq_of_isStabilizingSeq hβ,
      hno_sleep β hβ.1 x.val x.property]; decide
  have hvec_zero (w : posLatticeBox d L → Bool) (hne : w ≠ fun _ ↦ false) :
      wiredUniformChainVec d lam L k w = 0 := by
    induction k generalizing w with
    | zero => rw [wiredUniformChainVec_def, pow_zero, Matrix.vecMul_one]; simp [hne]
    | succ k ih =>
      rw [wiredUniformChainVec_def, pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u = fun _ ↦ false
      · subst u
        by_cases hLne : (posLatticeBox d L).Nonempty
        · rw [wiredUniformMatrix_apply_of_nonempty hLne,
            Finset.sum_eq_zero fun v _ ↦ hstep_zero v w hne, mul_zero, mul_zero]
        · rw [wiredUniformMatrix_def, ite_eq_right_iff.mpr fun h ↦ (hLne h).elim,
            Matrix.one_apply,
            ite_eq_right_iff.mpr (fun h : (fun _ ↦ false) = w ↦ (hne h.symm).elim), mul_zero]
      · rw [show ((fun x ↦ if x = (fun _ ↦ false) then (1 : ℝ) else 0) ᵥ*
            wiredUniformMatrix (posLatticeBox d L) (latticeNeighbors d) lam ^ k) u =
            wiredUniformChainVec d lam L k u from rfl, ih u hu, zero_mul]
  rw [wiredExpectedSleepingCount_def]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w = fun _ ↦ false
  · subst hw; simp
  · rw [hvec_zero w hw, zero_mul]

/-- At sleep rate `lam ≤ 0`, no particles ever sleep, so `wiredThresholdDensity d lam = 0`. -/
theorem wiredThresholdDensity_eq_zero_of_nonpos (d : ℕ) [NeZero d] {lam : ℝ} (hlam : lam ≤ 0) :
    wiredThresholdDensity d lam = 0 := by
  refine le_antisymm ?_ (wiredThresholdDensity_nonneg d lam)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hzero : wiredDensityRatio d lam ε = fun _ ↦ 0 := funext fun L ↦ by
    rw [wiredDensityRatio_def]; split_ifs
    · rfl
    · rw [wiredExpectedSleepingCount_eq_zero_of_nonpos d hlam L _, zero_div]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε, by rw [hzero, Filter.limsup_const]; exact hε⟩

/-- **ARW Hockey-Stick Conjecture** (L. Levine and V. Silvestri (2024), *Universality Conjectures
for Activated Random Walk*, Probability Surveys, DOI `10.1214/24-PS25`): for every `t ≥ 0`, the
sleeping particle density `wiredConfigCount w / L^d` of the uniformly driven wired ARW chain on
`[1, L]^d` after `⌊t * L^d⌋₊` steps converges in probability to `min t (arwCriticalDensity d lam)`
as `L → ∞`. -/
def ARWHockeyStickConjecture (d : ℕ) (lam : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto
      (fun L : ℕ ↦ (wiredUniformChainLaw d lam L ⌊t * (L ^ d : ℝ)⌋₊).real
        {w : posLatticeBox d L → Bool |
          ε ≤ |(wiredConfigCount w : ℝ) / (L ^ d : ℝ) - min t (arwCriticalDensity d lam)|})
      Filter.atTop (nhds 0)

/-- Definitional expansion of `ARWHockeyStickConjecture`. -/
theorem arwHockeyStickConjecture_def (d : ℕ) (lam : ℝ) :
    ARWHockeyStickConjecture d lam =
      (∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun L : ℕ ↦ (wiredUniformChainLaw d lam L ⌊t * (L ^ d : ℝ)⌋₊).real
            {w : posLatticeBox d L → Bool |
              ε ≤ |(wiredConfigCount w : ℝ) / (L ^ d : ℝ) - min t (arwCriticalDensity d lam)|})
          Filter.atTop (nhds 0)) := by rfl

@[simp]
theorem arwHockeyStickConjecture_iff (d : ℕ) (lam : ℝ) :
    ARWHockeyStickConjecture d lam ↔
      ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun L : ℕ ↦ (wiredUniformChainLaw d lam L ⌊t * (L ^ d : ℝ)⌋₊).real
            {w : posLatticeBox d L → Bool |
              ε ≤ |(wiredConfigCount w : ℝ) / (L ^ d : ℝ) - min t (arwCriticalDensity d lam)|})
          Filter.atTop (nhds 0) := Iff.rfl

/-! ### 5. Non-vacuity witness on `[1, 1]^2` -/

/-- Non-vacuity witness on the positive lattice cube `posLatticeBox 2 1 = {(1, 1)}` at sleep rate
`lam = 1`: the cube has cardinality `1` and escape paths, its uniformly driven wired transition
matrix is stochastic with unique stationary distribution `wiredExactSampleVec`, and its threshold
density lies in `[0, 1]`. -/
theorem exists_nontrivial_wiredChain_witness :
    (posLatticeBox 2 1).card = 1 ∧
      HasEscapePaths (latticeNeighbors 2) (posLatticeBox 2 1) ∧
      IsStochasticMatrix (wiredUniformMatrix (posLatticeBox 2 1) (latticeNeighbors 2) 1) ∧
      IsStationaryMeasure (wiredUniformMatrix (posLatticeBox 2 1) (latticeNeighbors 2) 1)
        (wiredExactSampleVec (posLatticeBox 2 1) (latticeNeighbors 2) 1) ∧
      0 ≤ wiredThresholdDensity 2 1 ∧ wiredThresholdDensity 2 1 ≤ 1 :=
  ⟨by simp, hasEscapePaths_posLatticeBox 2 1,
    isStochasticMatrix_wiredUniformMatrix (posLatticeBox 2 1) (latticeNeighbors_nonempty 2) 1,
    isStationaryMeasure_wiredUniform (latticeNeighbors_nonempty 2)
      (hasEscapePaths_posLatticeBox 2 1) 1,
    wiredThresholdDensity_nonneg 2 1, wiredThresholdDensity_le_one 2 1⟩

end LatticeCubeAndThreshold

end ProbabilityTheory
