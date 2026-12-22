module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chronological Finite-Horizon Temporal Aggregation, Block Telescoping, and Cluster Jensen

Reusable infrastructure for chronological clustering of `Fin K` into `R` blocks
`C : Fin R → Finset (Fin K)`:
1. **Chronological partitions & endpoints**: `Optimization.IsChronologicalPartition`,
   `Optimization.HasSingletonEndpoints`, unique membership, sum identities, `R ≤ K`.
2. **Cluster extrema & intervals**: `Optimization.clusterMinIdx`, `Optimization.clusterMaxIdx`,
   `Optimization.mem_iff_clusterMinIdx_le_le_clusterMaxIdx`, `Optimization.cluster_card_eq`,
   boundary endpoints, adjacency `clusterMinIdx r = clusterMaxIdx (r - 1) + 1`, singleton endpoints.
3. **Block telescoping & ramping averages**: `Optimization.sum_cluster_diff_eq_clusterMaxIdx_sub`,
   `Optimization.sum_cluster_diff_one_eq_sub_zero`, `Optimization.cluster_avg_sub_prev_sum_le`,
   `Optimization.prev_cluster_avg_sub_sum_le`.
4. **Cluster-weighted Jensen**: `Optimization.cluster_card_mul_convexOn_le`,
   `Optimization.sum_cluster_card_mul_convexOn_le`,
   `Optimization.cluster_card_mul_sq_mean_sub_le`,
   `Optimization.sum_cluster_card_mul_sq_mean_sub_le`.
5. **Witnesses**: `Optimization.exists_clusterMinIdx_telescoping_failure` on `({0}, {1, 2}, {3})`,
   together with a private strict-Jensen and ramping-sharpness witness.

## References

* Luca Santosuosso, Sonja Wogrin, *Distributed Stochastic Model Predictive Control with Temporal
  Aggregation for the Joint Dispatch of Cascaded Hydropower and Renewables*, arXiv:2510.11998
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### 1. Chronological finite-horizon partitions and singleton endpoints -/

section ChronologicalPartitions

/-- Predicate asserting that `C : Fin R → Finset (Fin K)` is a chronological partition of `Fin K`
into `R` nonempty, pairwise-disjoint, strictly order-preserving clusters. -/
def IsChronologicalPartition {K R : ℕ} (C : Fin R → Finset (Fin K)) : Prop :=
  (∀ r : Fin R, (C r).Nonempty) ∧
    Pairwise (fun r₁ r₂ ↦ Disjoint (C r₁) (C r₂)) ∧
    (∀ k : Fin K, ∃ r : Fin R, k ∈ C r) ∧
    (∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ C r₁, ∀ k₂ ∈ C r₂, k₁ < k₂)

/-- Definitional equality for `IsChronologicalPartition`. -/
lemma isChronologicalPartition_def {K R : ℕ} (C : Fin R → Finset (Fin K)) :
    IsChronologicalPartition C = ((∀ r : Fin R, (C r).Nonempty) ∧
      Pairwise (fun r₁ r₂ ↦ Disjoint (C r₁) (C r₂)) ∧
      (∀ k : Fin K, ∃ r : Fin R, k ∈ C r) ∧
      (∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ C r₁, ∀ k₂ ∈ C r₂, k₁ < k₂)) := by rfl

/-- Characterization of `IsChronologicalPartition`. -/
@[simp, grind =] lemma isChronologicalPartition_iff {K R : ℕ} {C : Fin R → Finset (Fin K)} :
    IsChronologicalPartition C ↔ (∀ r : Fin R, (C r).Nonempty) ∧
      Pairwise (fun r₁ r₂ ↦ Disjoint (C r₁) (C r₂)) ∧
      (∀ k : Fin K, ∃ r : Fin R, k ∈ C r) ∧
      (∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ C r₁, ∀ k₂ ∈ C r₂, k₁ < k₂) := by exact Iff.rfl

/-- Every cluster in a chronological partition is nonempty. -/
theorem IsChronologicalPartition.nonempty {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (r : Fin R) : (C r).Nonempty :=
  (isChronologicalPartition_iff.mp hC).1 r

/-- Distinct cluster indices map to disjoint clusters. -/
theorem IsChronologicalPartition.disjoint {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r₁ r₂ : Fin R} (hNe : r₁ ≠ r₂) : Disjoint (C r₁) (C r₂) :=
  (isChronologicalPartition_iff.mp hC).2.1 hNe

/-- Every period `k : Fin K` belongs to at least one cluster. -/
theorem IsChronologicalPartition.exists_mem {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (k : Fin K) : ∃ r : Fin R, k ∈ C r :=
  (isChronologicalPartition_iff.mp hC).2.2.1 k

/-- Every period `k : Fin K` belongs to a unique cluster. -/
theorem IsChronologicalPartition.existsUnique_mem {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (k : Fin K) : ∃! r : Fin R, k ∈ C r := by
  obtain ⟨r, hr⟩ := hC.exists_mem k; refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hNe; exact Finset.disjoint_left.mp (hC.disjoint hNe) hr' hr

/-- If a period `k` belongs to both `C r₁` and `C r₂`, then `r₁ = r₂`. -/
theorem IsChronologicalPartition.eq_of_mem {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r₁ r₂ : Fin R} {k : Fin K}
    (hk₁ : k ∈ C r₁) (hk₂ : k ∈ C r₂) : r₁ = r₂ := by
  by_contra hNe; exact Finset.disjoint_left.mp (hC.disjoint hNe) hk₁ hk₂

/-- Elements in earlier clusters strictly precede elements in later clusters. -/
theorem IsChronologicalPartition.lt_of_lt {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r₁ r₂ : Fin R} (hr : r₁ < r₂)
    {k₁ k₂ : Fin K} (hk₁ : k₁ ∈ C r₁) (hk₂ : k₂ ∈ C r₂) : k₁ < k₂ :=
  (isChronologicalPartition_iff.mp hC).2.2.2 r₁ r₂ hr k₁ hk₁ k₂ hk₂

/-- Weak monotonicity of cluster indices with respect to period order. -/
theorem IsChronologicalPartition.le_of_mem_le {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r₁ r₂ : Fin R} {k₁ k₂ : Fin K}
    (hk₁ : k₁ ∈ C r₁) (hk₂ : k₂ ∈ C r₂) (hle : k₁ ≤ k₂) : r₁ ≤ r₂ := by
  by_contra hLt; exact (not_le_of_gt (hC.lt_of_lt (not_le.mp hLt) hk₂ hk₁)) hle

/-- Every cluster in a chronological partition has positive cardinality. -/
theorem IsChronologicalPartition.card_pos {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (r : Fin R) : 0 < (C r).card := (hC.nonempty r).card_pos

/-- The disjoint union of all clusters in a chronological partition equals `Finset.univ`. -/
theorem IsChronologicalPartition.disjiUnion_eq_univ {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) :
    Finset.univ.disjiUnion C (fun _ _ _ _ h ↦ hC.disjoint h) = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun k ↦
    let ⟨r, hr⟩ := hC.exists_mem k; Finset.mem_disjiUnion.mpr ⟨r, Finset.mem_univ r, hr⟩

/-- Summing over each cluster and then over all clusters equals the total sum over `Fin K`. -/
theorem IsChronologicalPartition.sum_eq_univ {K R : ℕ} {M : Type*} [AddCommMonoid M]
    {C : Fin R → Finset (Fin K)} (hC : IsChronologicalPartition C) (f : Fin K → M) :
    ∑ r : Fin R, ∑ k ∈ C r, f k = ∑ k : Fin K, f k := by
  rw [← Finset.sum_disjiUnion Finset.univ C (fun _ _ _ _ h ↦ hC.disjoint h),
    hC.disjiUnion_eq_univ]

/-- The cluster cardinalities of a chronological partition sum to `K`. -/
theorem IsChronologicalPartition.sum_card_eq {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) : ∑ r : Fin R, (C r).card = K := by
  simpa using hC.sum_eq_univ (fun _ ↦ (1 : ℕ))

/-- The number of clusters `R` is at most the horizon length `K`. -/
theorem IsChronologicalPartition.card_le {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) : R ≤ K :=
  ((by simp : R = ∑ _r : Fin R, 1).trans_le
    (Finset.sum_le_sum fun r _ ↦ hC.card_pos r)).trans_eq hC.sum_card_eq

/-- Predicate asserting that the first and last clusters of `C` have cardinality `1`. -/
def HasSingletonEndpoints {K R : ℕ} (C : Fin R → Finset (Fin K)) : Prop :=
  (∀ r : Fin R, r.val = 0 → (C r).card = 1) ∧ (∀ r : Fin R, r.val + 1 = R → (C r).card = 1)

/-- Definitional equality for `HasSingletonEndpoints`. -/
lemma hasSingletonEndpoints_def {K R : ℕ} (C : Fin R → Finset (Fin K)) :
    HasSingletonEndpoints C = ((∀ r : Fin R, r.val = 0 → (C r).card = 1) ∧
      (∀ r : Fin R, r.val + 1 = R → (C r).card = 1)) := by rfl

/-- Characterization of `HasSingletonEndpoints`. -/
@[simp, grind =] lemma hasSingletonEndpoints_iff {K R : ℕ} {C : Fin R → Finset (Fin K)} :
    HasSingletonEndpoints C ↔ (∀ r : Fin R, r.val = 0 → (C r).card = 1) ∧
      (∀ r : Fin R, r.val + 1 = R → (C r).card = 1) := by exact Iff.rfl

/-- Under `HasSingletonEndpoints`, the initial cluster `r.1 = 0` has cardinality `1`. -/
theorem HasSingletonEndpoints.card_eq_one_zero {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hEnd : HasSingletonEndpoints C) {r : Fin R} (hr : r.val = 0) : (C r).card = 1 :=
  (hasSingletonEndpoints_iff.mp hEnd).1 r hr

/-- Under `HasSingletonEndpoints`, the terminal cluster `r.1 + 1 = R` has cardinality `1`. -/
theorem HasSingletonEndpoints.card_eq_one_last {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hEnd : HasSingletonEndpoints C) {r : Fin R} (hr : r.val + 1 = R) : (C r).card = 1 :=
  (hasSingletonEndpoints_iff.mp hEnd).2 r hr

end ChronologicalPartitions

/-! ### 2. Cluster extrema and contiguous interval structure -/

section ClusterExtrema

/-- Minimum horizon index belonging to cluster `C r`. -/
def clusterMinIdx {K R : ℕ} (C : Fin R → Finset (Fin K)) (hC : ∀ r : Fin R, (C r).Nonempty)
    (r : Fin R) : Fin K := (C r).min' (hC r)

/-- Definitional equality for `clusterMinIdx`. -/
lemma clusterMinIdx_def {K R : ℕ} (C : Fin R → Finset (Fin K)) (hC : ∀ r : Fin R, (C r).Nonempty) :
    clusterMinIdx C hC = fun r ↦ (C r).min' (hC r) := by rfl

/-- Applied characterization of `clusterMinIdx`. -/
@[simp, grind =] lemma clusterMinIdx_apply {K R : ℕ} (C : Fin R → Finset (Fin K))
    (hC : ∀ r : Fin R, (C r).Nonempty) (r : Fin R) : clusterMinIdx C hC r = (C r).min' (hC r) := by
  rfl

/-- Maximum horizon index belonging to cluster `C r`. -/
def clusterMaxIdx {K R : ℕ} (C : Fin R → Finset (Fin K)) (hC : ∀ r : Fin R, (C r).Nonempty)
    (r : Fin R) : Fin K := (C r).max' (hC r)

/-- Definitional equality for `clusterMaxIdx`. -/
lemma clusterMaxIdx_def {K R : ℕ} (C : Fin R → Finset (Fin K)) (hC : ∀ r : Fin R, (C r).Nonempty) :
    clusterMaxIdx C hC = fun r ↦ (C r).max' (hC r) := by rfl

/-- Applied characterization of `clusterMaxIdx`. -/
@[simp, grind =] lemma clusterMaxIdx_apply {K R : ℕ} (C : Fin R → Finset (Fin K))
    (hC : ∀ r : Fin R, (C r).Nonempty) (r : Fin R) : clusterMaxIdx C hC r = (C r).max' (hC r) := by
  rfl

/-- `clusterMinIdx C hC r` belongs to `C r`. -/
theorem clusterMinIdx_mem {K R : ℕ} (C : Fin R → Finset (Fin K))
    (hC : ∀ r : Fin R, (C r).Nonempty) (r : Fin R) : clusterMinIdx C hC r ∈ C r := by
  rw [clusterMinIdx_apply]; exact Finset.min'_mem (C r) (hC r)

/-- `clusterMaxIdx C hC r` belongs to `C r`. -/
theorem clusterMaxIdx_mem {K R : ℕ} (C : Fin R → Finset (Fin K))
    (hC : ∀ r : Fin R, (C r).Nonempty) (r : Fin R) : clusterMaxIdx C hC r ∈ C r := by
  rw [clusterMaxIdx_apply]; exact Finset.max'_mem (C r) (hC r)

/-- Every element of `C r` is at least `clusterMinIdx C hC r`. -/
theorem clusterMinIdx_le_of_mem {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : ∀ r : Fin R, (C r).Nonempty) {r : Fin R} {k : Fin K} (hk : k ∈ C r) :
    clusterMinIdx C hC r ≤ k := by rw [clusterMinIdx_apply]; exact Finset.min'_le (C r) k hk

/-- Every element of `C r` is at most `clusterMaxIdx C hC r`. -/
theorem le_clusterMaxIdx_of_mem {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : ∀ r : Fin R, (C r).Nonempty) {r : Fin R} {k : Fin K} (hk : k ∈ C r) :
    k ≤ clusterMaxIdx C hC r := by rw [clusterMaxIdx_apply]; exact Finset.le_max' (C r) k hk

/-- `clusterMinIdx C hC r` is at most `clusterMaxIdx C hC r`. -/
theorem clusterMinIdx_le_clusterMaxIdx {K R : ℕ} (C : Fin R → Finset (Fin K))
    (hC : ∀ r : Fin R, (C r).Nonempty) (r : Fin R) : clusterMinIdx C hC r ≤ clusterMaxIdx C hC r :=
  clusterMinIdx_le_of_mem hC (clusterMaxIdx_mem C hC r)

/-- In a chronological partition, `C r` equals the discrete closed interval
`[clusterMinIdx, clusterMaxIdx]`. -/
theorem mem_iff_clusterMinIdx_le_le_clusterMaxIdx {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r : Fin R} {k : Fin K} :
    k ∈ C r ↔ clusterMinIdx C hC.nonempty r ≤ k ∧ k ≤ clusterMaxIdx C hC.nonempty r := by
  refine ⟨fun hk ↦ ⟨clusterMinIdx_le_of_mem hC.nonempty hk, le_clusterMaxIdx_of_mem hC.nonempty hk⟩,
    fun ⟨hLo, hHi⟩ ↦ ?_⟩
  obtain ⟨r', hr'⟩ := hC.exists_mem k
  have hLe₁ : r ≤ r' := hC.le_of_mem_le (clusterMinIdx_mem C hC.nonempty r) hr' hLo
  have hLe₂ : r' ≤ r := hC.le_of_mem_le hr' (clusterMaxIdx_mem C hC.nonempty r) hHi
  exact (le_antisymm hLe₂ hLe₁) ▸ hr'

private lemma cluster_sum_eq_sum_fin {K R : ℕ} {M : Type*} [AddCommMonoid M]
    {C : Fin R → Finset (Fin K)} (hC : IsChronologicalPartition C) (r : Fin R) (f : Fin K → M) :
    let a : ℕ := (clusterMinIdx C hC.nonempty r).val
    let b : ℕ := (clusterMaxIdx C hC.nonempty r).val
    ∑ k ∈ C r, f k = ∑ j : Fin (b - a + 1), f ⟨a + j.val, by
      have hab : a ≤ b := clusterMinIdx_le_clusterMaxIdx C hC.nonempty r
      have : b < K := (clusterMaxIdx C hC.nonempty r).isLt; have hj := j.isLt; omega⟩ := by
  intro a b
  have hab : a ≤ b := clusterMinIdx_le_clusterMaxIdx C hC.nonempty r
  have : b < K := (clusterMaxIdx C hC.nonempty r).isLt
  let φ : Fin (b - a + 1) → Fin K := fun j ↦ ⟨a + j.val, by have hj := j.isLt; omega⟩
  have hInj : Function.Injective φ := fun j₁ j₂ hEq ↦
    Fin.ext (by have := congrArg Fin.val hEq; dsimp [φ] at this; omega)
  have hImg : Finset.univ.image φ = C r := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      mem_iff_clusterMinIdx_le_le_clusterMaxIdx hC, Fin.le_def]
    change (∃ j : Fin (b - a + 1), φ j = k) ↔ a ≤ k.val ∧ k.val ≤ b
    constructor
    · rintro ⟨j, rfl⟩; have hj := j.isLt; dsimp [φ]; omega
    · rintro ⟨hkLo, hkHi⟩; exact ⟨⟨k.val - a, by omega⟩, Fin.ext (by dsimp [φ]; omega)⟩
  rw [← hImg, Finset.sum_image (fun x _ y _ hxy ↦ hInj hxy)]

/-- Exact cardinality of a cluster in a chronological partition. -/
theorem cluster_card_eq {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (r : Fin R) :
    (C r).card = (clusterMaxIdx C hC.nonempty r).val - (clusterMinIdx C hC.nonempty r).val + 1 := by
  simpa using cluster_sum_eq_sum_fin hC r (fun _ ↦ (1 : ℕ))

/-- The minimum element of the initial cluster (`r.1 = 0`) is `0`. -/
theorem clusterMinIdx_zero_eq_zero {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r : Fin R} (hr : r.val = 0) (hK : 0 < K) :
    clusterMinIdx C hC.nonempty r = ⟨0, hK⟩ := by
  obtain ⟨r₀, hr₀⟩ := hC.exists_mem ⟨0, hK⟩
  rcases eq_or_lt_of_le (Fin.le_def.mpr (by rw [hr]; exact Nat.zero_le _) : r ≤ r₀) with
    rfl | hLt
  · exact le_antisymm (clusterMinIdx_le_of_mem hC.nonempty hr₀) (Fin.le_def.mpr (Nat.zero_le _))
  · exact absurd (Fin.lt_def.mp (hC.lt_of_lt hLt (clusterMinIdx_mem C hC.nonempty r) hr₀))
      (Nat.not_lt_zero _)

/-- The maximum element of the final cluster (`r.1 + 1 = R`) is `K - 1`. -/
theorem clusterMaxIdx_last_eq_last {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r : Fin R} (hr : r.val + 1 = R) (hK : 0 < K) :
    clusterMaxIdx C hC.nonempty r = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by
  let kEnd : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  obtain ⟨r₁, hr₁⟩ := hC.exists_mem kEnd
  rcases eq_or_lt_of_le (Fin.le_def.mpr (by have := r₁.isLt; omega) : r₁ ≤ r) with rfl | hLt
  · have hLtK : (clusterMaxIdx C hC.nonempty r₁).val < K := (clusterMaxIdx C hC.nonempty r₁).isLt
    exact le_antisymm (Fin.le_def.mpr (by dsimp [kEnd]; omega))
      (le_clusterMaxIdx_of_mem hC.nonempty hr₁)
  · have hGt := Fin.lt_def.mp (hC.lt_of_lt hLt hr₁ (clusterMaxIdx_mem C hC.nonempty r))
    have hk := (clusterMaxIdx C hC.nonempty r).isLt; dsimp [kEnd] at hGt; omega

/-- Consecutive clusters satisfy `clusterMinIdx r = clusterMaxIdx (r - 1) + 1`. -/
theorem clusterMinIdx_eq_clusterMaxIdx_pred_add_one {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r : Fin R} (hr : 0 < r.val) :
    (clusterMinIdx C hC.nonempty r).val =
      (clusterMaxIdx C hC.nonempty ⟨r.val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩).val +
        1 := by
  let rPrev : Fin R := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩
  have hLe : (clusterMaxIdx C hC.nonempty rPrev).val + 1 ≤ (clusterMinIdx C hC.nonempty r).val :=
    Fin.lt_def.mp (hC.lt_of_lt (Fin.lt_def.mpr (by dsimp [rPrev]; omega))
      (clusterMaxIdx_mem C hC.nonempty rPrev) (clusterMinIdx_mem C hC.nonempty r))
  by_contra hNe
  have hStrict : (clusterMaxIdx C hC.nonempty rPrev).val +
    1 < (clusterMinIdx C hC.nonempty r).val :=
    lt_of_le_of_ne hLe (Ne.symm hNe)
  let kMid : Fin K := ⟨(clusterMaxIdx C hC.nonempty rPrev).val + 1,
    lt_trans hStrict (clusterMinIdx C hC.nonempty r).isLt⟩
  obtain ⟨rMid, hrMid⟩ := hC.exists_mem kMid
  have h1 := Fin.le_def.mp (hC.le_of_mem_le (clusterMaxIdx_mem C hC.nonempty rPrev) hrMid
    (Fin.le_def.mpr (by dsimp [kMid]; omega)))
  have h2 := Fin.le_def.mp (hC.le_of_mem_le hrMid (clusterMinIdx_mem C hC.nonempty r)
    (Fin.le_def.mpr (by dsimp [kMid]; exact Nat.le_of_lt hStrict)))
  have hNe1 : rMid ≠ rPrev := fun h ↦ by
    have hM := Fin.le_def.mp (le_clusterMaxIdx_of_mem hC.nonempty (h ▸ hrMid))
    dsimp [kMid] at hM; omega
  have hNe2 : rMid ≠ r := fun h ↦ by
    have hM := Fin.le_def.mp (clusterMinIdx_le_of_mem hC.nonempty (h ▸ hrMid))
    dsimp [kMid] at hM; exact Nat.not_le_of_gt hStrict hM
  have h1' : rPrev.val < rMid.val := lt_of_le_of_ne h1 (fun h ↦ hNe1 (Fin.ext h.symm))
  have h2' : rMid.val < r.val := lt_of_le_of_ne h2 (fun h ↦ hNe2 (Fin.ext h))
  dsimp [rPrev] at h1'; omega

/-- Every period belonging to a positive-index cluster `C r` (`0 < r.1`) is positive. -/
theorem cluster_pos_of_pos {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {r : Fin R} (hr : 0 < r.val) {k : Fin K} (hk : k ∈ C r) :
    0 < k.val := by
  have hMin : (clusterMinIdx C hC.nonempty r).val ≤ k.val :=
    Fin.le_def.mp (clusterMinIdx_le_of_mem hC.nonempty hk)
  rw [clusterMinIdx_eq_clusterMaxIdx_pred_add_one hC hr] at hMin; omega

/-- In any cluster of cardinality `1`, `clusterMinIdx` equals `clusterMaxIdx`. -/
theorem clusterMinIdx_eq_clusterMaxIdx_of_card_one {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : ∀ r : Fin R, (C r).Nonempty) {r : Fin R} (hCard : (C r).card = 1) :
    clusterMinIdx C hC r = clusterMaxIdx C hC r := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hCard
  have h1 := clusterMinIdx_mem C hC r; have h2 := clusterMaxIdx_mem C hC r
  rw [hk, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm

/-- Under `IsChronologicalPartition` and `HasSingletonEndpoints`, `r.1 = 0` gives `{⟨0, hK⟩}`. -/
theorem eq_singleton_zero_of_singletonEndpoints {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    {r : Fin R} (hr : r.val = 0) (hK : 0 < K) : C r = {⟨0, hK⟩} := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hEnd.card_eq_one_zero hr)
  have hMem := clusterMinIdx_mem C hC.nonempty r
  rw [clusterMinIdx_zero_eq_zero hC hr hK, hk, Finset.mem_singleton] at hMem; rw [hk, hMem]

/-- Under `IsChronologicalPartition` and `HasSingletonEndpoints`, `r.1 + 1 = R` gives
`{⟨K - 1, _⟩}`. -/
theorem eq_singleton_last_of_singletonEndpoints {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    {r : Fin R} (hr : r.val + 1 = R) (hK : 0 < K) :
    C r = {⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩} := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hEnd.card_eq_one_last hr)
  have hMem := clusterMaxIdx_mem C hC.nonempty r
  rw [clusterMaxIdx_last_eq_last hC hr hK, hk, Finset.mem_singleton] at hMem; rw [hk, hMem]

end ClusterExtrema

/-! ### 3. Block telescoping and discrete ramping average inequalities -/

section TelescopingAndRamping

private lemma fin_sum_succ_sub_castSucc {M : Type*} [AddCommGroup M] (m : ℕ)
    (g : Fin (m + 1) → M) : ∑ j : Fin m, (g j.succ - g j.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hSub : ∑ x : Fin m, (g x.castSucc.succ - g x.castSucc.castSucc) =
        g (Fin.last m).castSucc - g 0 := by
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (ih (fun i ↦ g i.castSucc))
      rw [show x.castSucc.succ = x.succ.castSucc from Fin.ext (by simp)]
    rw [hSub, show (Fin.last m).succ = Fin.last (m + 1) from rfl]; abel

/-- Contiguous block telescoping: for any positive-index cluster `C r` (`0 < r.1`), summing
`l k - l (k - 1)` over `k ∈ C r` equals `l (clusterMaxIdx r) - l (clusterMaxIdx (r - 1))`. -/
theorem sum_cluster_diff_eq_clusterMaxIdx_sub {K R : ℕ} {M : Type*} [AddCommGroup M]
    {C : Fin R → Finset (Fin K)} (hC : IsChronologicalPartition C) (l : Fin K → M)
    {r : Fin R} (hr : 0 < r.val) :
    ∑ k ∈ C r, (l k - l ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) =
      l (clusterMaxIdx C hC.nonempty r) -
        l (clusterMaxIdx C hC.nonempty ⟨r.val -
          1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩) := by
  let rPrev : Fin R := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩
  let a : ℕ := (clusterMinIdx C hC.nonempty r).val; let b : ℕ := (clusterMaxIdx C hC.nonempty r).val
  let a' : ℕ := (clusterMaxIdx C hC.nonempty rPrev).val
  have haEq : a = a' + 1 := clusterMinIdx_eq_clusterMaxIdx_pred_add_one hC hr
  have hab : a ≤ b := clusterMinIdx_le_clusterMaxIdx C hC.nonempty r
  have : b < K := (clusterMaxIdx C hC.nonempty r).isLt
  let m : ℕ := b - a + 1
  let g : Fin (m + 1) → M := fun i ↦ l ⟨a' + i.val, by have hi := i.isLt; omega⟩
  rw [cluster_sum_eq_sum_fin hC r
    (fun k ↦ l k - l ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩)]
  have hRewrite :
      (∑ j : Fin m, (l ⟨a + j.val, by have hj := j.isLt; omega⟩ -
          l ⟨(a + j.val) - 1, by have hj := j.isLt; omega⟩)) =
        ∑ j : Fin m, (g j.succ - g j.castSucc) := Finset.sum_congr rfl fun j _ ↦ by
    rw [show (⟨a + j.val, by have hj := j.isLt; omega⟩ : Fin K) =
        ⟨a' + j.succ.val, by have hj := j.succ.isLt; omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨(a + j.val) - 1, by have hj := j.isLt; omega⟩ : Fin K) =
        ⟨a' + j.castSucc.val, by have hj := j.castSucc.isLt; omega⟩ from Fin.ext (by dsimp; omega)]
  rw [hRewrite, fin_sum_succ_sub_castSucc,
    show g (Fin.last m) = l (clusterMaxIdx C hC.nonempty r) from
      congrArg l (Fin.ext (by dsimp [g, Fin.last]; omega)),
    show g 0 = l (clusterMaxIdx C hC.nonempty rPrev) from congrArg l (Fin.ext (by simp [a']))]

/-- Specialization of block telescoping to `r.1 = 1` under `HasSingletonEndpoints`: the backward
endpoint equals `⟨0, hK⟩`. -/
theorem sum_cluster_diff_one_eq_sub_zero {K R : ℕ} {M : Type*} [AddCommGroup M]
    {C : Fin R → Finset (Fin K)} (hC : IsChronologicalPartition C)
    (hEnd : HasSingletonEndpoints C) (l : Fin K → M) {r : Fin R} (hr : r.val = 1) (hK : 0 < K) :
    ∑ k ∈ C r, (l k - l ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) =
      l (clusterMaxIdx C hC.nonempty r) - l ⟨0, hK⟩ := by
  rw [sum_cluster_diff_eq_clusterMaxIdx_sub hC l (by omega)]
  let rZero : Fin R := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩
  have hrZero : rZero.val = 0 := by dsimp [rZero]; omega
  rw [← clusterMinIdx_eq_clusterMaxIdx_of_card_one hC.nonempty (hEnd.card_eq_one_zero hrZero),
    clusterMinIdx_zero_eq_zero hC hrZero hK]

private lemma two_mul_sum_fin_succ_eq (m : ℕ) :
    2 * ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    change 2 * ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)
    rw [ih]; push_cast; ring

private lemma avg_sub_point_le_ramp_bound {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty)
    {q : Fin K → ℝ} {bpt Δ : ℝ}
    (hDiff : ∑ k ∈ S, (q k - bpt) ≤ ((S.card : ℝ) * ((S.card : ℝ) + 1) / 2) * Δ) :
    (∑ k ∈ S, q k) / (S.card : ℝ) - bpt ≤ Δ + Δ * ((S.card : ℝ) - 1) / 2 := by
  have hmPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [show (∑ k ∈ S, q k) / (S.card : ℝ) - bpt = (∑ k ∈ S, (q k - bpt)) / (S.card : ℝ) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hmPos.ne']]
  refine (div_le_div_of_nonneg_right hDiff hmPos.le).trans_eq ?_; field_simp; ring

private lemma rampUp_iterate {K : ℕ} {q : Fin K → ℝ} {Δ : ℝ}
    (hRampUp : ∀ k : Fin K, 0 < k.val →
      q k - q ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ ≤ Δ)
    (a' : ℕ) (ha' : a' < K) : ∀ j : ℕ, ∀ hlt : a' + (j + 1) < K,
      q ⟨a' + (j + 1), hlt⟩ - q ⟨a', ha'⟩ ≤ ((j + 1 : ℕ) : ℝ) * Δ := by
  intro j; induction j with
  | zero =>
    intro hlt
    have hEq : (⟨(a' + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ : Fin K) = ⟨a', ha'⟩ :=
      Fin.ext (by simp)
    simpa [hEq] using hRampUp ⟨a' + 1, hlt⟩ (by simp)
  | succ j ih =>
    intro hlt; have hlt' : a' + (j + 1) < K := by omega
    have hStep := hRampUp ⟨a' + (j + 1 + 1), hlt⟩ (by simp)
    rw [show (⟨(a' + (j + 1 + 1)) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ : Fin K) =
      ⟨a' + (j + 1), hlt'⟩ from Fin.ext (by simp)] at hStep
    have hIH := ih hlt'; push_cast at hIH ⊢; linarith

private lemma rampDown_iterate {K : ℕ} {q : Fin K → ℝ} {Δ : ℝ}
    (hRampDown : ∀ k : Fin K, 0 < k.val →
      q ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ - q k ≤ Δ)
    (a' : ℕ) (ha' : a' + 1 < K) : ∀ j : ℕ, j ≤ a' →
      q ⟨a' - j, by omega⟩ - q ⟨a' + 1, ha'⟩ ≤ ((j + 1 : ℕ) : ℝ) * Δ := by
  intro j; induction j with
  | zero =>
    intro _
    have hEq : (⟨(a' + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) ha'⟩ : Fin K) =
        ⟨a' - 0, by omega⟩ := Fin.ext (by simp)
    simpa [hEq] using hRampDown ⟨a' + 1, ha'⟩ (by simp)
  | succ j ih =>
    intro hj; have hlt : a' - j < K := by omega
    have hStep := hRampDown ⟨a' - j, hlt⟩ (by dsimp; omega)
    rw [show (⟨(a' - j) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ : Fin K) =
      ⟨a' - (j + 1), by omega⟩ from Fin.ext (by dsimp; omega)] at hStep
    have hIH := ih (by omega); push_cast at hIH ⊢; linarith

/-- Forward discrete ramping average inequality for a nonnegative upward-ramping sequence. -/
theorem cluster_avg_sub_prev_sum_le {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {q : Fin K → ℝ} {Δ : ℝ} (hq_nonneg : ∀ k : Fin K, 0 ≤ q k)
    (hRampUp : ∀ k : Fin K, 0 < k.val →
      q k - q ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ ≤ Δ)
    {r : Fin R} (hr : 0 < r.val) :
    (∑ k ∈ C r, q k) / ((C r).card : ℝ) -
        ∑ k ∈ C ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩, q k ≤
      Δ + Δ * (((C r).card : ℝ) - 1) / 2 := by
  let rPrev : Fin R := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩
  let a : ℕ := (clusterMinIdx C hC.nonempty r).val; let b : ℕ := (clusterMaxIdx C hC.nonempty r).val
  let kPrev : Fin K := clusterMaxIdx C hC.nonempty rPrev
  have haEq : a = kPrev.val + 1 := clusterMinIdx_eq_clusterMaxIdx_pred_add_one hC hr
  have hab : a ≤ b := clusterMinIdx_le_clusterMaxIdx C hC.nonempty r
  have : b < K := (clusterMaxIdx C hC.nonempty r).isLt
  have hmEq : (C r).card = b - a + 1 := cluster_card_eq hC r
  have hSumId : ∑ j : Fin (b - a + 1), ((j.val + 1 : ℕ) : ℝ) =
      ((C r).card : ℝ) * (((C r).card : ℝ) + 1) / 2 := by
    rw [hmEq]; linarith [two_mul_sum_fin_succ_eq (b - a + 1)]
  have hDiffSum : ∑ k ∈ C r, (q k - q kPrev) ≤
      (((C r).card : ℝ) * (((C r).card : ℝ) + 1) / 2) * Δ := by
    rw [cluster_sum_eq_sum_fin hC r (fun k ↦ q k - q kPrev), ← hSumId, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlt : kPrev.val + (j.val + 1) < K := by have hj := j.isLt; omega
    rw [show (⟨a + j.val, by have hj := j.isLt; omega⟩ : Fin K) =
      ⟨kPrev.val + (j.val + 1), hlt⟩ from Fin.ext (by dsimp; omega)]
    exact rampUp_iterate hRampUp kPrev.val kPrev.isLt j.val hlt
  have hAvg := avg_sub_point_le_ramp_bound (hC.nonempty r) hDiffSum
  linarith [Finset.single_le_sum (fun k _ ↦ hq_nonneg k) (clusterMaxIdx_mem C hC.nonempty rPrev)]

/-- Backward discrete ramping average inequality for a nonnegative downward-ramping sequence. -/
theorem prev_cluster_avg_sub_sum_le {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) {q : Fin K → ℝ} {Δ : ℝ} (hq_nonneg : ∀ k : Fin K, 0 ≤ q k)
    (hRampDown : ∀ k : Fin K, 0 < k.val →
      q ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ - q k ≤ Δ)
    {r : Fin R} (hr : 0 < r.val) :
    (∑ k ∈ C ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩, q k) /
          ((C ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩).card : ℝ) -
        ∑ k ∈ C r, q k ≤
      Δ + Δ * (((C ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩).card : ℝ) -
        1) / 2 := by
  let rPrev : Fin R := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩
  let c : ℕ := (clusterMinIdx C hC.nonempty rPrev).val
  let a' : ℕ := (clusterMaxIdx C hC.nonempty rPrev).val
  let kNext : Fin K := clusterMinIdx C hC.nonempty r
  have haEq : kNext.val = a' + 1 := clusterMinIdx_eq_clusterMaxIdx_pred_add_one hC hr
  have hca' : c ≤ a' := clusterMinIdx_le_clusterMaxIdx C hC.nonempty rPrev
  have hmEq : (C rPrev).card = a' - c + 1 := cluster_card_eq hC rPrev
  have hSumId : ∑ j : Fin (a' - c + 1), ((j.val + 1 : ℕ) : ℝ) =
      ((C rPrev).card : ℝ) * (((C rPrev).card : ℝ) + 1) / 2 := by
    rw [hmEq]; linarith [two_mul_sum_fin_succ_eq (a' - c + 1)]
  have hSumRev : ∑ k ∈ C rPrev, (q k - q kNext) =
      ∑ j : Fin (a' - c + 1), (q ⟨a' - j.val, by have hj := j.isLt; omega⟩ - q kNext) := by
    rw [cluster_sum_eq_sum_fin hC rPrev (fun k ↦ q k - q kNext)]
    refine Finset.sum_bij (fun j _ ↦ ⟨a' - c - j.val, by have hj := j.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ hEq ↦ Fin.ext (by
        have h1 := j₁.isLt; have h2 := j₂.isLt; have hv :=
          congrArg Fin.val hEq; dsimp at hv; omega))
      (fun j _ ↦ ⟨⟨a' - c - j.val, by have hj := j.isLt; omega⟩, Finset.mem_univ _,
        Fin.ext (by have hj := j.isLt; dsimp; omega)⟩)
      (fun j _ ↦ by congr 2; exact Fin.ext (by have hj := j.isLt; dsimp; omega))
  have hDiffSum : ∑ k ∈ C rPrev, (q k - q kNext) ≤
      (((C rPrev).card : ℝ) * (((C rPrev).card : ℝ) + 1) / 2) * Δ := by
    rw [hSumRev, ← hSumId, Finset.sum_mul]
    have ha'Lt : a' + 1 < K := haEq ▸ kNext.isLt
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show kNext = ⟨a' + 1, ha'Lt⟩ from Fin.ext haEq]
    exact rampDown_iterate hRampDown a' ha'Lt j.val (by have hj := j.isLt; omega)
  have hAvg := avg_sub_point_le_ramp_bound (hC.nonempty rPrev) hDiffSum
  have hNextLe := Finset.single_le_sum (fun k _ ↦ hq_nonneg k) (clusterMinIdx_mem C hC.nonempty r)
  linarith

end TelescopingAndRamping

/-! ### 4. Cluster-weighted Jensen inequalities -/

section ClusterJensen

/-- Single-cluster Jensen inequality for a convex function `φ` on `s ⊆ E`. -/
theorem cluster_card_mul_convexOn_le {K R : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin R → Finset (Fin K)} {r : Fin R} (hCr : (C r).Nonempty)
    {s : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) {x : Fin K → E} (hx : ∀ k ∈ C r, x k ∈ s) :
    ((C r).card : ℝ) * φ (((C r).card : ℝ)⁻¹ • ∑ k ∈ C r, x k) ≤ ∑ k ∈ C r, φ (x k) := by
  have hmPos : (0 : ℝ) < ((C r).card : ℝ) := Nat.cast_pos.mpr hCr.card_pos
  have hSumOne : ∑ _k ∈ C r, ((C r).card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hmPos.ne']
  have hJensen := hφ.map_sum_le (fun _ _ ↦ by positivity) hSumOne hx
  simp only [smul_eq_mul, ← Finset.smul_sum, ← Finset.mul_sum] at hJensen
  have hMul := mul_le_mul_of_nonneg_left hJensen hmPos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hmPos.ne', one_mul] at hMul

/-- Chronological-partition Jensen inequality summed over all clusters. -/
theorem sum_cluster_card_mul_convexOn_le {K R : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin R → Finset (Fin K)} (hC : IsChronologicalPartition C)
    {s : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) {x : Fin K → E} (hx : ∀ k : Fin K, x k ∈ s) :
    ∑ r : Fin R, ((C r).card : ℝ) * φ (((C r).card : ℝ)⁻¹ • ∑ k ∈ C r, x k) ≤
      ∑ k : Fin K, φ (x k) :=
  (Finset.sum_le_sum fun r _ ↦ cluster_card_mul_convexOn_le (hC.nonempty r) hφ fun k _ ↦
    hx k).trans_eq (hC.sum_eq_univ fun k ↦ φ (x k))

/-- Single-cluster squared-deviation Jensen bound. -/
theorem cluster_card_mul_sq_mean_sub_le {K R : ℕ} (C : Fin R → Finset (Fin K)) (r : Fin R)
    (p pref : Fin K → ℝ) :
    ((C r).card : ℝ) * ((∑ k ∈ C r, p k) / ((C r).card : ℝ) -
        (∑ k ∈ C r, pref k) / ((C r).card : ℝ)) ^ 2 ≤ ∑ k ∈ C r, (p k - pref k) ^ 2 := by
  rcases (C r).eq_empty_or_nonempty with hEmpty | hNe
  · simp [hEmpty]
  · have hJen := cluster_card_mul_convexOn_le hNe (by decide : Even 2).convexOn_pow
      (x := fun k ↦ p k - pref k) (fun _ _ ↦ Set.mem_univ _)
    rwa [show ((C r).card : ℝ)⁻¹ • ∑ k ∈ C r, (p k - pref k) = (∑ k ∈ C r, p k) / ((C r).card : ℝ)
      - (∑ k ∈ C r, pref k) / ((C r).card : ℝ) by
      rw [smul_eq_mul, Finset.sum_sub_distrib, inv_mul_eq_div, sub_div]] at hJen

/-- Summed squared-deviation Jensen bound across all clusters of a chronological partition. -/
theorem sum_cluster_card_mul_sq_mean_sub_le {K R : ℕ} {C : Fin R → Finset (Fin K)}
    (hC : IsChronologicalPartition C) (p pref : Fin K → ℝ) :
    ∑ r : Fin R, ((C r).card : ℝ) * ((∑ k ∈ C r, p k) / ((C r).card : ℝ) -
        (∑ k ∈ C r, pref k) / ((C r).card : ℝ)) ^ 2 ≤ ∑ k : Fin K, (p k - pref k) ^ 2 :=
  (Finset.sum_le_sum fun r _ ↦ cluster_card_mul_sq_mean_sub_le C r p pref).trans_eq
    (hC.sum_eq_univ fun k ↦ (p k - pref k) ^ 2)

end ClusterJensen

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Four-period, three-cluster witness `({0}, {1, 2}, {3})` satisfying `IsChronologicalPartition`
and `HasSingletonEndpoints`, attaining strict squared-deviation Jensen separation (`3 < 5`) and
exact equality in both `cluster_avg_sub_prev_sum_le` and `prev_cluster_avg_sub_sum_le`. -/
private theorem exists_chronologicalPartition_strict_jensen_witness :
    let C : Fin 3 → Finset (Fin 4) := fun r ↦ if r = 0 then {0} else if r = 1 then {1, 2} else {3}
    let p : Fin 4 → ℝ := fun k ↦ if k = 1 then 2 else 0
    let pref : Fin 4 → ℝ := fun k ↦ if k = 0 then 1 else 0
    let qUp : Fin 4 → ℝ := fun k ↦ (k.val : ℝ)
    let qDown : Fin 4 → ℝ := fun k ↦ 3 - (k.val : ℝ)
    IsChronologicalPartition C ∧ HasSingletonEndpoints C ∧
      0 < ∑ r : Fin 3, ((C r).card : ℝ) * ((∑ k ∈ C r, p k) / ((C r).card : ℝ) -
        (∑ k ∈ C r, pref k) / ((C r).card : ℝ)) ^ 2 ∧
      ∑ r : Fin 3, ((C r).card : ℝ) * ((∑ k ∈ C r, p k) / ((C r).card : ℝ) -
        (∑ k ∈ C r, pref k) / ((C r).card : ℝ)) ^ 2 < ∑ k : Fin 4, (p k - pref k) ^ 2 ∧
      (∀ k : Fin 4, 0 ≤ qUp k) ∧ (∀ k : Fin 4, 0 < k.val →
        qUp k - qUp ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ ≤ 1) ∧
      (∑ k ∈ C 1, qUp k) / ((C 1).card : ℝ) - ∑ k ∈ C 0, qUp k =
        1 + 1 * (((C 1).card : ℝ) - 1) / 2 ∧
      (∀ k : Fin 4, 0 ≤ qDown k) ∧ (∀ k : Fin 4, 0 < k.val →
        qDown ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ - qDown k ≤ 1) ∧
      (∑ k ∈ C 1, qDown k) / ((C 1).card : ℝ) - ∑ k ∈ C 2, qDown k =
        1 + 1 * (((C 1).card : ℝ) - 1) / 2 := by
  intro C p pref qUp qDown
  have hC : IsChronologicalPartition C := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hNe ↦ ?_, fun k ↦ ?_, fun r₁ r₂ hr k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    · fin_cases r <;> simp [C]
    · fin_cases r₁ <;> fin_cases r₂ <;> simp [C] at hNe ⊢
    · fin_cases k <;> [exact ⟨0, by simp [C]⟩; exact ⟨1, by simp [C]⟩;
        exact ⟨1, by simp [C]⟩; exact ⟨2, by simp [C]⟩]
    · fin_cases r₁ <;> fin_cases r₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all [C]
  have hEnd : HasSingletonEndpoints C := by
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;> fin_cases r <;> simp [C] at hr ⊢
  have hC0 : C 0 = {0} := by simp [C]
  have hC1 : C 1 = {1, 2} := by simp [C]
  have hC2 : C 2 = {3} := by simp [C]
  have hLhs : ∑ r : Fin 3, ((C r).card : ℝ) * ((∑ k ∈ C r, p k) / ((C r).card : ℝ) -
      (∑ k ∈ C r, pref k) / ((C r).card : ℝ)) ^ 2 = 3 := by
    rw [Fin.sum_univ_three, hC0, hC1, hC2]
    norm_num [p, pref, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
  have hRhs : ∑ k : Fin 4, (p k - pref k) ^ 2 = 5 := by
    rw [Fin.sum_univ_four]; norm_num [p, pref]
  have hUpRamp : ∀ k : Fin 4, 0 < k.val →
      qUp k - qUp ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ ≤ 1 := fun k hk ↦ by
    fin_cases k <;> [exact absurd hk (by decide); norm_num [qUp]; norm_num [qUp]; norm_num [qUp]]
  have hDownRamp : ∀ k : Fin 4, 0 < k.val →
      qDown ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ - qDown k ≤ 1 :=
        fun k hk ↦ by
    fin_cases k <;> [exact absurd hk (by decide); norm_num [qDown]; norm_num [qDown];
      norm_num [qDown]]
  refine ⟨hC, hEnd, by linarith, by linarith, fun k ↦ Nat.cast_nonneg k.val, hUpRamp,
    by rw [hC0, hC1]; norm_num [qUp, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)],
    fun k ↦ by fin_cases k <;> norm_num [qDown], hDownRamp,
    by rw [hC1, hC2]; norm_num [qDown, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]⟩

/-- Witness showing that replacing `clusterMaxIdx` by `clusterMinIdx` in block telescoping fails
even when both `IsChronologicalPartition` and `HasSingletonEndpoints` hold. -/
theorem exists_clusterMinIdx_telescoping_failure :
    ∃ (C : Fin 3 → Finset (Fin 4)) (hC : IsChronologicalPartition C)
      (l : Fin 4 → ℝ) (r : Fin 3), HasSingletonEndpoints C ∧ 0 < r.val ∧
        ∑ k ∈ C r, (l k - l ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) ≠
          l (clusterMinIdx C hC.nonempty r) -
            l (clusterMinIdx C hC.nonempty
              ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩) := by
  let C : Fin 3 → Finset (Fin 4) := fun r ↦ if r = 0 then {0} else if r = 1 then {1, 2} else {3}
  have hWit := exists_chronologicalPartition_strict_jensen_witness
  refine ⟨C, hWit.1, fun k ↦ (k.val : ℝ), 1, hWit.2.1, by decide, ?_⟩
  have hC0 : C ⟨(1 : Fin 3).val - 1, by decide⟩ = {0} := by simp [C]
  have hC1 : C 1 = {1, 2} := by simp [C]
  have hMin0 : clusterMinIdx C hWit.1.nonempty ⟨(1 : Fin 3).val - 1, by decide⟩ = 0 := by
    have hM := clusterMinIdx_mem C hWit.1.nonempty ⟨(1 : Fin 3).val - 1, by decide⟩
    rwa [hC0, Finset.mem_singleton] at hM
  have hMin1 : clusterMinIdx C hWit.1.nonempty 1 = 1 := by
    have hM := clusterMinIdx_mem C hWit.1.nonempty 1
    have hL := clusterMinIdx_le_of_mem hWit.1.nonempty (by simp [hC1] : (1 : Fin 4) ∈ C 1)
    rw [hC1, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with h | h <;> [exact h; exact absurd hL (by rw [h]; decide)]
  rw [hC1, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hMin1, hMin0]; norm_num

end Witnesses
end Optimization
