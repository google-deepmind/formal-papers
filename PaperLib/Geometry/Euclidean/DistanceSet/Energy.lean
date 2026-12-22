/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Pi

/-!
# Higher Distance Energies, Hölder Moment Bounds, and Erdős Conjectures

General metric-space and Euclidean infrastructure for pairwise distance multiplicities, higher
distance energies, Hölder lower bounds on the number of distinct distances, canonical `Prop`
formulations of Erdős's distinct-distances and distance-energy conjectures with conditional
moment reductions, and Lenz's (1955) orthogonal-circles counterexample in dimensions $m \ge 4$,
all proved under standard Lean axioms.

## Main declarations

* `Finset.distinctDistances`: finite set of off-diagonal pairwise distances of `P : Finset M`,
  bridging cleanly to `Set.distances`, `Set.sqDistances`, and `Set.IsDistanceSet`.
* `Finset.distPairCount`: ordered off-diagonal multiplicity $m_P(r)$ of distance `r` in `P`, with
  the partition identity `Finset.sum_distinctDistances_distPairCount`
  ($\sum_{r \in \mathrm{dist}(P)} m_P(r) = |P|(|P| - 1) = 2\binom{|P|}{2}$).
* `Finset.distanceEnergy`, `Finset.allPairsDistanceEnergy`: $k$-th off-diagonal and all-pairs
  distance energies $E_k(P)$ and $\widetilde{E}_k(P)$, with tuple characterizations
  `Finset.distanceEnergy_eq_ncard_tuples` and
  `Finset.allPairsDistanceEnergy_eq_pow_add_distanceEnergy`.
* `Finset.holder_le_card_distinctDistances`, `Finset.sq_sub_card_div_distanceEnergy_two_le`,
  `Finset.holder_allPairs_le_card_distinctDistances`: Hölder and Cauchy–Schwarz lower bounds on
  `P.distinctDistances.card`.
* `EuclideanGeometry.ErdosPlanarDistinctDistancesConjecture`,
  `EuclideanGeometry.ErdosHigherMomentPlanarBound`,
  `EuclideanGeometry.ErdosDistanceEnergyBound`,
  `EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`,
  `EuclideanGeometry.ErdosDistinctDistancesBound`: canonical `Prop` predicates for Erdős's planar
  and ambient-dimension distinct-distances and distance-energy problems.
* `EuclideanGeometry.erdosPlanarDistinctDistancesConjecture_of_higherMoment`,
  `EuclideanGeometry.erdosDistinctDistancesBound_of_distanceEnergyBound`: conditional Hölder
  reductions from distance-energy bounds to distinct-distances bounds.
* `EuclideanGeometry.exists_lenz_orthogonal_circles`,
  `EuclideanGeometry.not_erdosDistanceEnergyBound_of_four_le`,
  `EuclideanGeometry.not_erdosDistanceEnergyBound_one`: Lenz's orthogonal-circles construction
  ($|P| = 2n$, $E_2(P) \ge 4n^4$) refuting the naive energy bound for $m \ge 4$, together with the
  collinear refutation for $m = 1$ and the planar equilateral benchmark
  `EuclideanGeometry.exists_equilateral_finset_distanceEnergy`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### Part A: Metric-Space Distinct Distances, Pair Multiplicities, and Higher Energies -/

namespace Finset

section PseudoMetric

variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- The finite set $\mathrm{dist}(P)$ of pairwise distances `dist x y` between distinct points
`x ≠ y` of a finite set `P : Finset M`. -/
noncomputable def distinctDistances (P : Finset M) : Finset ℝ :=
  P.finite_toSet.distances_finite.toFinset

theorem distinctDistances_def (P : Finset M) :
    P.distinctDistances = P.finite_toSet.distances_finite.toFinset := rfl

@[simp]
theorem coe_distinctDistances (P : Finset M) :
    (P.distinctDistances : Set ℝ) = (P : Set M).distances :=
  Set.Finite.coe_toFinset _

@[simp, grind =]
theorem mem_distinctDistances_iff {P : Finset M} {r : ℝ} :
    r ∈ P.distinctDistances ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  rw [distinctDistances_def, Set.Finite.mem_toFinset, Set.mem_distances_iff]
  simp

/-- Explicit `offDiag` image representation of `P.distinctDistances` under decidable equality. -/
theorem distinctDistances_eq_image_offDiag [DecidableEq ℝ] (P : Finset M) :
    P.distinctDistances = P.offDiag.image (fun pq ↦ dist pq.1 pq.2) := by
  ext r
  simp only [mem_distinctDistances_iff, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩

@[simp]
theorem card_distinctDistances_eq_ncard (P : Finset M) :
    P.distinctDistances.card = (P : Set M).distances.ncard :=
  (Set.ncard_eq_toFinset_card (P : Set M).distances P.finite_toSet.distances_finite).symm

/-- `P.distinctDistances.card` agrees with `(P : Set M).sqDistances.ncard`. -/
theorem card_distinctDistances_eq_ncard_sqDistances (P : Finset M) :
    P.distinctDistances.card = (P : Set M).sqDistances.ncard := by
  rw [card_distinctDistances_eq_ncard, Set.ncard_distances_eq_ncard_sqDistances]

/-- Every `P : Finset M` is a finite `P.distinctDistances.card`-distance set in the sense of
`Set.IsDistanceSet`. -/
theorem isDistanceSet_coe_distinctDistances (P : Finset M) :
    (P : Set M).IsDistanceSet P.distinctDistances.card := by
  rw [Set.isDistanceSet_iff]
  exact ⟨P.finite_toSet, (card_distinctDistances_eq_ncard P).symm⟩

@[simp]
theorem distinctDistances_empty : (∅ : Finset M).distinctDistances = ∅ := by
  ext r
  simp

@[simp]
theorem distinctDistances_singleton (x : M) : ({x} : Finset M).distinctDistances = ∅ := by
  ext r
  simp

/-- Monotonicity of `distinctDistances` under subset inclusion. -/
theorem distinctDistances_mono {P Q : Finset M} (h : P ⊆ Q) :
    P.distinctDistances ⊆ Q.distinctDistances := by
  intro r hr
  rw [mem_distinctDistances_iff] at hr ⊢
  rcases hr with ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, h hx, y, h hy, hxy, rfl⟩

/-- Every element of `P.distinctDistances` is nonnegative. -/
theorem distinctDistances_nonneg {P : Finset M} {r : ℝ} (hr : r ∈ P.distinctDistances) :
    0 ≤ r :=
  Set.distances_nonneg (coe_distinctDistances P ▸ mem_coe.mpr hr)

/-- If `1 < P.card`, then `P.distinctDistances` is nonempty. -/
theorem distinctDistances_nonempty_of_one_lt_card {P : Finset M} (hP : 1 < P.card) :
    P.distinctDistances.Nonempty := by
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp hP
  exact ⟨dist x y, mem_distinctDistances_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩⟩

/-- If `2 ≤ P.card`, then `P.distinctDistances` is nonempty. -/
theorem distinctDistances_nonempty_of_two_le_card {P : Finset M} (hP : 2 ≤ P.card) :
    P.distinctDistances.Nonempty :=
  distinctDistances_nonempty_of_one_lt_card (by omega)

/-- An injective isometry preserves `distinctDistances` under `Finset.map`. -/
theorem distinctDistances_map_isometry_of_injective {P : Finset M} {f : M → N}
    (hf : Isometry f) (hinj : Function.Injective f) :
    (P.map ⟨f, hinj⟩).distinctDistances = P.distinctDistances := by
  ext r
  simp only [mem_distinctDistances_iff, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg f h), (hf.dist_eq x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun h ↦ hxy (hinj h), hf.dist_eq x y⟩

/-- An injective isometry preserves `distinctDistances` under `Finset.image`. -/
theorem distinctDistances_image_isometry_of_injective [DecidableEq N] {P : Finset M} {f : M → N}
    (hf : Isometry f) (hinj : Function.Injective f) :
    (P.image f).distinctDistances = P.distinctDistances := by
  have himg : P.image f = P.map ⟨f, hinj⟩ := by
    ext y
    simp
  rw [himg, distinctDistances_map_isometry_of_injective hf hinj]

/-- Ordered off-diagonal multiplicity $m_P(r)$ of a pairwise distance `r : ℝ` in `P : Finset M`:
the number of ordered pairs `(x, y) ∈ P × P` with `x ≠ y` and `dist x y = r`. -/
noncomputable def distPairCount (P : Finset M) (r : ℝ) : ℕ :=
  {pq : M × M | pq.1 ∈ P ∧ pq.2 ∈ P ∧ pq.1 ≠ pq.2 ∧ dist pq.1 pq.2 = r}.ncard

theorem distPairCount_def (P : Finset M) (r : ℝ) :
    P.distPairCount r =
      {pq : M × M | pq.1 ∈ P ∧ pq.2 ∈ P ∧ pq.1 ≠ pq.2 ∧ dist pq.1 pq.2 = r}.ncard := rfl

private theorem finite_distPairs (P : Finset M) (r : ℝ) :
    {pq : M × M | pq.1 ∈ P ∧ pq.2 ∈ P ∧ pq.1 ≠ pq.2 ∧ dist pq.1 pq.2 = r}.Finite :=
  (P.finite_toSet.prod P.finite_toSet).subset fun _ hpq ↦ ⟨hpq.1, hpq.2.1⟩

/-- Equivalence of `P.distPairCount r` with filtering `P.offDiag` when the distance predicate is
decidable. -/
theorem distPairCount_eq_card_filter_offDiag (P : Finset M) (r : ℝ)
    [DecidablePred fun pq : M × M ↦ dist pq.1 pq.2 = r] :
    P.distPairCount r = (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r).card := by
  have hcoe :
      ((P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r : Finset (M × M)) : Set (M × M)) =
        {pq : M × M | pq.1 ∈ P ∧ pq.2 ∈ P ∧ pq.1 ≠ pq.2 ∧ dist pq.1 pq.2 = r} := by
    ext ⟨x, y⟩
    simp [mem_offDiag, and_assoc]
  rw [distPairCount_def, ← hcoe, Set.ncard_coe_finset]

@[simp]
theorem distPairCount_empty (r : ℝ) : (∅ : Finset M).distPairCount r = 0 := by
  classical
  rw [distPairCount_eq_card_filter_offDiag]
  simp

@[simp]
theorem distPairCount_singleton (x : M) (r : ℝ) : ({x} : Finset M).distPairCount r = 0 := by
  classical
  rw [distPairCount_eq_card_filter_offDiag]
  simp

/-- If `r ∉ P.distinctDistances`, no off-diagonal pair in `P` has distance `r`. -/
theorem distPairCount_eq_zero_of_notMem {P : Finset M} {r : ℝ} (hr : r ∉ P.distinctDistances) :
    P.distPairCount r = 0 := by
  rw [distPairCount_def, Set.ncard_eq_zero (finite_distPairs P r)]
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hy hxy hd
  exact hr (mem_distinctDistances_iff.mpr ⟨x, hx, y, hy, hxy, hd⟩)

@[simp, grind =]
theorem distPairCount_pos_iff_mem_distinctDistances {P : Finset M} {r : ℝ} :
    0 < P.distPairCount r ↔ r ∈ P.distinctDistances := by
  rw [distPairCount_def, Set.ncard_pos (finite_distPairs P r)]
  simp only [Set.Nonempty, Prod.exists, Set.mem_ofPred_eq, mem_distinctDistances_iff]
  tauto

theorem distPairCount_eq_zero_iff_notMem {P : Finset M} {r : ℝ} :
    P.distPairCount r = 0 ↔ r ∉ P.distinctDistances := by
  by_cases h : r ∈ P.distinctDistances
  · have hpos : 0 < P.distPairCount r := distPairCount_pos_iff_mem_distinctDistances.mpr h
    exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ distPairCount_eq_zero_of_notMem h⟩

/-- An injective isometry preserves `distPairCount` under `Finset.map`. -/
theorem distPairCount_map_isometry_of_injective {P : Finset M} {f : M → N}
    (hf : Isometry f) (hinj : Function.Injective f) (r : ℝ) :
    (P.map ⟨f, hinj⟩).distPairCount r = P.distPairCount r := by
  classical
  rw [distPairCount_eq_card_filter_offDiag, distPairCount_eq_card_filter_offDiag]
  let g : M × M ↪ N × N :=
    ⟨fun pq ↦ (f pq.1, f pq.2), fun a b hab ↦
      Prod.ext (hinj (congrArg Prod.fst hab)) (hinj (congrArg Prod.snd hab))⟩
  have hmap :
      ((P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r).map g) =
        (P.map ⟨f, hinj⟩).offDiag.filter fun pq ↦ dist pq.1 pq.2 = r := by
    ext ⟨u, v⟩
    simp only [mem_map, mem_filter, mem_offDiag, Function.Embedding.coeFn_mk, Prod.exists, g]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, hy, hxy⟩, hd⟩, heq⟩
      cases heq
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h ↦ hxy (hinj h)⟩, by rw [hf.dist_eq, hd]⟩
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩, hd⟩
      exact ⟨x, y, ⟨⟨hx, hy, fun h ↦ hne (congrArg f h)⟩, by rw [← hf.dist_eq, hd]⟩, rfl⟩
  rw [← hmap, card_map]

private theorem card_eq_sum_filter_of_mapsTo {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) :
    s.card = ∑ b ∈ t, (s.filter fun a ↦ f a = b).card := by
  classical
  have hs : s = t.biUnion fun b ↦ s.filter fun a ↦ f a = b := by
    ext a
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ha ↦ ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
  conv_lhs => rw [hs]
  rw [card_biUnion]
  intro b₁ _ b₂ _ hne
  refine disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
  rw [mem_filter] at ha₁ ha₂
  exact ha₁.2.symm.trans ha₂.2

/-- Partitioning the ordered off-diagonal pairs of `P` by pairwise distance gives
$\sum_{r \in \mathrm{dist}(P)} m_P(r) = |P|(|P| - 1)$. -/
@[simp]
theorem sum_distinctDistances_distPairCount (P : Finset M) :
    ∑ r ∈ P.distinctDistances, P.distPairCount r = P.card * (P.card - 1) := by
  classical
  have hsum :
      P.offDiag.card =
        ∑ r ∈ P.distinctDistances, (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r).card := by
    refine card_eq_sum_filter_of_mapsTo P.offDiag P.distinctDistances
      (fun pq ↦ dist pq.1 pq.2) fun pq hpq ↦ ?_
    rw [mem_offDiag] at hpq
    exact mem_distinctDistances_iff.mpr ⟨pq.1, hpq.1, pq.2, hpq.2.1, hpq.2.2, rfl⟩
  have hmul : P.card * P.card - P.card = P.card * (P.card - 1) := by
    cases P.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ, Nat.succ_mul]
  calc
    ∑ r ∈ P.distinctDistances, P.distPairCount r
      = ∑ r ∈ P.distinctDistances, (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r).card := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [distPairCount_eq_card_filter_offDiag]
    _ = P.offDiag.card := hsum.symm
    _ = P.card * P.card - P.card := offDiag_card P
    _ = P.card * (P.card - 1) := hmul

/-- Binomial form of the pair-multiplicity partition:
$\sum_{r \in \mathrm{dist}(P)} m_P(r) = 2 \binom{|P|}{2}$. -/
theorem sum_distinctDistances_distPairCount_eq_two_mul_choose (P : Finset M) :
    ∑ r ∈ P.distinctDistances, P.distPairCount r = 2 * P.card.choose 2 := by
  rw [sum_distinctDistances_distPairCount, Nat.choose_two_right]
  have h2 : 2 ∣ P.card * (P.card - 1) := by
    rcases Nat.even_or_odd P.card with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m * (P.card - 1), ?_⟩
      rw [hm]
      ring
    · refine ⟨(2 * m + 1) * m, ?_⟩
      rw [hm]
      simp
      ring
  exact (Nat.mul_div_cancel' h2).symm

/-- The **$k$-th off-diagonal distance energy** $E_k(P) = \sum_{r \in \mathrm{dist}(P)} m_P(r)^k$
of a finite point set `P : Finset M`. -/
noncomputable def distanceEnergy (k : ℕ) (P : Finset M) : ℕ :=
  ∑ r ∈ P.distinctDistances, P.distPairCount r ^ k

theorem distanceEnergy_def (k : ℕ) (P : Finset M) :
    P.distanceEnergy k = ∑ r ∈ P.distinctDistances, P.distPairCount r ^ k := rfl

@[simp]
theorem distanceEnergy_zero (P : Finset M) :
    P.distanceEnergy 0 = P.distinctDistances.card := by
  simp [distanceEnergy_def]

@[simp]
theorem distanceEnergy_one (P : Finset M) :
    P.distanceEnergy 1 = P.card * (P.card - 1) := by
  simp [distanceEnergy_def]

@[simp]
theorem distanceEnergy_empty (k : ℕ) : (∅ : Finset M).distanceEnergy k = 0 := by
  simp [distanceEnergy_def]

@[simp]
theorem distanceEnergy_singleton (k : ℕ) (x : M) : ({x} : Finset M).distanceEnergy k = 0 := by
  simp [distanceEnergy_def]

/-- Whenever `2 ≤ P.card`, the $k$-th distance energy `P.distanceEnergy k` is strictly positive. -/
theorem distanceEnergy_pos_of_two_le_card {k : ℕ} {P : Finset M} (hP : 2 ≤ P.card) :
    0 < P.distanceEnergy k := by
  obtain ⟨r₀, hr₀⟩ := distinctDistances_nonempty_of_two_le_card hP
  have hpos : 0 < P.distPairCount r₀ ^ k :=
    pow_pos (distPairCount_pos_iff_mem_distinctDistances.mpr hr₀) k
  exact lt_of_lt_of_le hpos
    (single_le_sum (f := fun r ↦ P.distPairCount r ^ k) (fun _ _ ↦ Nat.zero_le _) hr₀)

/-- An injective isometry preserves `distanceEnergy` under `Finset.map`. -/
theorem distanceEnergy_map_isometry_of_injective {P : Finset M} {f : M → N}
    (hf : Isometry f) (hinj : Function.Injective f) (k : ℕ) :
    (P.map ⟨f, hinj⟩).distanceEnergy k = P.distanceEnergy k := by
  simp_rw [distanceEnergy_def, distinctDistances_map_isometry_of_injective hf hinj,
    distPairCount_map_isometry_of_injective hf hinj]

private theorem card_const_tuples_eq_sum_pow {α β : Type*} [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k) (U : Finset α) (V : Finset β) (h : α → β)
    (hUV : ∀ a ∈ U, h a ∈ V) :
    ((Fintype.piFinset fun _ : Fin k ↦ U).filter
        fun f ↦ ∀ i j, h (f i) = h (f j)).card =
      ∑ b ∈ V, (U.filter fun a ↦ h a = b).card ^ k := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let S := (Fintype.piFinset fun _ : Fin k ↦ U).filter fun f ↦ ∀ i j, h (f i) = h (f j)
  have hmaps : ∀ f ∈ S, h (f i₀) ∈ V := by
    intro f hf
    rw [mem_filter, Fintype.mem_piFinset] at hf
    exact hUV (f i₀) (hf.1 i₀)
  rw [card_eq_sum_filter_of_mapsTo S V (fun f ↦ h (f i₀)) hmaps]
  refine sum_congr rfl fun b _ ↦ ?_
  have hfiber :
      (S.filter fun f ↦ h (f i₀) = b) =
        Fintype.piFinset fun _ : Fin k ↦ U.filter fun a ↦ h a = b := by
    ext f
    simp only [S, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hfU, hconst⟩, h0⟩ i
      exact ⟨hfU i, (hconst i i₀).trans h0⟩
    · intro hf
      refine ⟨⟨fun i ↦ (hf i).1, fun i j ↦ (hf i).2.trans (hf j).2.symm⟩, (hf i₀).2⟩
  rw [hfiber, Fintype.card_piFinset]
  simp

/-- Tuple characterization of the $k$-th off-diagonal distance energy for `1 ≤ k`:
`P.distanceEnergy k` counts `k`-tuples of ordered off-diagonal pairs in `P` sharing a common
pairwise distance. -/
theorem distanceEnergy_eq_ncard_tuples {k : ℕ} (hk : 1 ≤ k) (P : Finset M) :
    P.distanceEnergy k =
      {f : Fin k → M × M |
        (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P ∧ (f i).1 ≠ (f i).2) ∧
          ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2}.ncard := by
  classical
  let S : Finset (Fin k → M × M) :=
    (Fintype.piFinset fun _ : Fin k ↦ P.offDiag).filter
      fun f ↦ ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2
  have hcoe :
      (S : Set (Fin k → M × M)) =
        {f : Fin k → M × M |
          (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P ∧ (f i).1 ≠ (f i).2) ∧
            ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2} := by
    ext f
    simp [S, Fintype.mem_piFinset, mem_offDiag]
  rw [← hcoe, Set.ncard_coe_finset]
  have hcard :=
    card_const_tuples_eq_sum_pow hk P.offDiag P.distinctDistances (fun pq ↦ dist pq.1 pq.2)
      (fun pq hpq ↦ by
        rw [mem_offDiag] at hpq
        exact mem_distinctDistances_iff.mpr ⟨pq.1, hpq.1, pq.2, hpq.2.1, hpq.2.2, rfl⟩)
  rw [S |> fun _ ↦ hcard, distanceEnergy_def]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [distPairCount_eq_card_filter_offDiag]

/-- The **all-pairs $k$-th distance energy** $\widetilde{E}_k(P)$ of `P : Finset M`, counting all
`k`-tuples of ordered pairs in `P × P` (including diagonal pairs) sharing a common distance. -/
noncomputable def allPairsDistanceEnergy (k : ℕ) (P : Finset M) : ℕ :=
  {f : Fin k → M × M |
    (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P) ∧
      ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2}.ncard

theorem allPairsDistanceEnergy_def (k : ℕ) (P : Finset M) :
    P.allPairsDistanceEnergy k =
      {f : Fin k → M × M |
        (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P) ∧
          ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2}.ncard := rfl

@[simp]
theorem allPairsDistanceEnergy_zero (P : Finset M) : P.allPairsDistanceEnergy 0 = 1 := by
  have hset :
      {f : Fin 0 → M × M |
        (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P) ∧
          ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2} = Set.univ := by
    ext f
    simp
  rw [allPairsDistanceEnergy_def, hset, Set.ncard_univ, Nat.card_unique]

/-- Polynomial-power Hölder inequality for distance energies (`1 ≤ k`):
`(|P|(|P| - 1)) ^ k ≤ |dist(P)| ^ (k - 1) * E_k(P)`. -/
theorem pow_card_mul_sub_one_le_card_distinctDistances_mul_distanceEnergy
    {k : ℕ} (hk : 1 ≤ k) (P : Finset M) :
    (P.card * (P.card - 1)) ^ k ≤ P.distinctDistances.card ^ (k - 1) * P.distanceEnergy k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hreal :=
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := P.distinctDistances)
      (f := fun r ↦ (P.distPairCount r : ℝ)) hk1 (fun _ _ ↦ Nat.cast_nonneg _)
  have hsum :
      (∑ r ∈ P.distinctDistances, (P.distPairCount r : ℝ)) =
        ((P.card * (P.card - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_distinctDistances_distPairCount]
  have hrhs :
      (#P.distinctDistances : ℝ) ^ ((k : ℝ) - 1) *
          ∑ r ∈ P.distinctDistances, (P.distPairCount r : ℝ) ^ (k : ℝ) =
        ((P.distinctDistances.card ^ (k - 1) * P.distanceEnergy k : ℕ) : ℝ) := by
    have hksub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hksub, Real.rpow_natCast, distanceEnergy_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Real.rpow_natCast, Nat.cast_pow]
  rw [hsum, Real.rpow_natCast, hrhs] at hreal
  exact_mod_cast hreal

private theorem cast_card_mul_sub_one_eq_sq_sub (n : ℕ) :
    ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    push_cast
    ring

/-- **Hölder distinct-distance lower bound**: for every `2 ≤ k` and every finite subset `P` of a
pseudometric space,
`((|P|^2 - |P|) ^ (k / (k - 1))) / (E_k(P) ^ (1 / (k - 1))) ≤ |dist(P)|`. -/
theorem holder_le_card_distinctDistances {k : ℕ} (hk : 2 ≤ k) (P : Finset M) :
    (((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1))) /
        ((P.distanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1))) ≤
      (P.distinctDistances.card : ℝ) := by
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  by_cases hP : P.card ≤ 1
  · have hzero : (P.card : ℝ) ^ 2 - (P.card : ℝ) = 0 := by
      interval_cases P.card <;> norm_num
    have hexp : (k : ℝ) / ((k : ℝ) - 1) ≠ 0 := by
      refine ne_of_gt (div_pos ?_ hk_sub_pos)
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hzero, Real.zero_rpow hexp, zero_div]
    exact Nat.cast_nonneg _
  · push Not at hP
    have hE_nat : 0 < P.distanceEnergy k := distanceEnergy_pos_of_two_le_card hP
    have hE_pos : (0 : ℝ) < (P.distanceEnergy k : ℝ) := by exact_mod_cast hE_nat
    have hpoly_nat :=
      pow_card_mul_sub_one_le_card_distinctDistances_mul_distanceEnergy (by omega : 1 ≤ k) P
    have hpoly :
        ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ k ≤
          (P.distinctDistances.card : ℝ) ^ (k - 1) * (P.distanceEnergy k : ℝ) := by
      rw [← cast_card_mul_sub_one_eq_sq_sub]
      exact_mod_cast hpoly_nat
    have hdiv :
        ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ k / (P.distanceEnergy k : ℝ) ≤
          (P.distinctDistances.card : ℝ) ^ (k - 1) :=
      (div_le_iff₀ hE_pos).mpr hpoly
    have hbase_nonneg : 0 ≤ (P.card : ℝ) ^ 2 - (P.card : ℝ) := by
      rw [← cast_card_mul_sub_one_eq_sq_sub]
      exact Nat.cast_nonneg _
    have hinv_nonneg : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) := le_of_lt (one_div_pos.mpr hk_sub_pos)
    have hrpow :=
      Real.rpow_le_rpow (div_nonneg (pow_nonneg hbase_nonneg k) hE_pos.le) hdiv hinv_nonneg
    have hlhs :
        (((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ k / (P.distanceEnergy k : ℝ)) ^
            (1 / ((k : ℝ) - 1)) =
          (((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1))) /
            ((P.distanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1))) := by
      rw [Real.div_rpow (pow_nonneg hbase_nonneg k) hE_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hbase_nonneg, mul_one_div]
    have hrhs :
        ((P.distinctDistances.card : ℝ) ^ (k - 1)) ^ (1 / ((k : ℝ) - 1)) =
          (P.distinctDistances.card : ℝ) := by
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [← Real.rpow_natCast, hksub, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hk_sub_pos.ne', Real.rpow_one]
    rwa [hlhs, hrhs] at hrpow

/-- Cauchy–Schwarz (`k = 2`) distinct-distance lower bound:
`(|P|^2 - |P|)^2 / E_2(P) ≤ |dist(P)|`. -/
theorem sq_sub_card_div_distanceEnergy_two_le (P : Finset M) :
    ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ 2 / (P.distanceEnergy 2 : ℝ) ≤
      (P.distinctDistances.card : ℝ) := by
  have h := holder_le_card_distinctDistances (k := 2) le_rfl P
  have hexp1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = (2 : ℝ) := by norm_num
  have hexp2 : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = (1 : ℝ) := by norm_num
  rw [hexp1, hexp2, Real.rpow_two, Real.rpow_one] at h
  exact h

end PseudoMetric

section Metric

variable {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]

/-- In a metric space, every element of `P.distinctDistances` is strictly positive. -/
theorem distinctDistances_pos {P : Finset M} {r : ℝ} (hr : r ∈ P.distinctDistances) :
    0 < r :=
  Set.distances_pos (coe_distinctDistances P ▸ mem_coe.mpr hr)

/-- An isometry out of a metric space preserves `distinctDistances` under `Finset.map`. -/
theorem distinctDistances_map_isometry {P : Finset M} {f : M → N} (hf : Isometry f) :
    (P.map ⟨f, hf.injective⟩).distinctDistances = P.distinctDistances :=
  distinctDistances_map_isometry_of_injective hf hf.injective

/-- An isometry out of a metric space preserves `distinctDistances` under `Finset.image`. -/
theorem distinctDistances_image_isometry [DecidableEq N] {P : Finset M} {f : M → N}
    (hf : Isometry f) :
    (P.image f).distinctDistances = P.distinctDistances :=
  distinctDistances_image_isometry_of_injective hf hf.injective

/-- An isometry out of a metric space preserves `distPairCount` under `Finset.map`. -/
theorem distPairCount_map_isometry {P : Finset M} {f : M → N} (hf : Isometry f) (r : ℝ) :
    (P.map ⟨f, hf.injective⟩).distPairCount r = P.distPairCount r :=
  distPairCount_map_isometry_of_injective hf hf.injective r

/-- An isometry out of a metric space preserves `distPairCount` under `Finset.image`. -/
theorem distPairCount_image_isometry [DecidableEq N] {P : Finset M} {f : M → N}
    (hf : Isometry f) (r : ℝ) :
    (P.image f).distPairCount r = P.distPairCount r := by
  have himg : P.image f = P.map ⟨f, hf.injective⟩ := by
    ext y
    simp
  rw [himg, distPairCount_map_isometry hf r]

/-- An isometry out of a metric space preserves `distanceEnergy` under `Finset.map`. -/
theorem distanceEnergy_map_isometry {P : Finset M} {f : M → N} (hf : Isometry f) (k : ℕ) :
    (P.map ⟨f, hf.injective⟩).distanceEnergy k = P.distanceEnergy k :=
  distanceEnergy_map_isometry_of_injective hf hf.injective k

/-- An isometry out of a metric space preserves `distanceEnergy` under `Finset.image`. -/
theorem distanceEnergy_image_isometry [DecidableEq N] {P : Finset M} {f : M → N}
    (hf : Isometry f) (k : ℕ) :
    (P.image f).distanceEnergy k = P.distanceEnergy k := by
  have himg : P.image f = P.map ⟨f, hf.injective⟩ := by
    ext y
    simp
  rw [himg, distanceEnergy_map_isometry hf k]

/-- In a metric space, for `1 ≤ k`, the all-pairs $k$-th distance energy splits into the diagonal
contribution `P.card ^ k` (distance `0`) plus the off-diagonal energy `P.distanceEnergy k`. -/
theorem allPairsDistanceEnergy_eq_pow_add_distanceEnergy {k : ℕ} (hk : 1 ≤ k) (P : Finset M) :
    P.allPairsDistanceEnergy k = P.card ^ k + P.distanceEnergy k := by
  classical
  let T : Finset (Fin k → M × M) :=
    (Fintype.piFinset fun _ : Fin k ↦ P ×ˢ P).filter
      fun f ↦ ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2
  have hcoe :
      (T : Set (Fin k → M × M)) =
        {f : Fin k → M × M |
          (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P) ∧
            ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2} := by
    ext f
    simp [T, Fintype.mem_piFinset]
  rw [allPairsDistanceEnergy_def, ← hcoe, Set.ncard_coe_finset]
  have h0_notMem : (0 : ℝ) ∉ P.distinctDistances := fun h0 ↦
    (lt_irrefl (0 : ℝ)) (distinctDistances_pos h0)
  have hmaps : ∀ pq ∈ P ×ˢ P, dist pq.1 pq.2 ∈ insert (0 : ℝ) P.distinctDistances := by
    intro pq hpq
    rw [mem_product] at hpq
    by_cases heq : pq.1 = pq.2
    · rw [heq, dist_self]
      exact mem_insert_self 0 _
    · exact mem_insert_of_mem (mem_distinctDistances_iff.mpr ⟨pq.1, hpq.1, pq.2, hpq.2, heq, rfl⟩)
  have hcard :=
    card_const_tuples_eq_sum_pow hk (P ×ˢ P) (insert (0 : ℝ) P.distinctDistances)
      (fun pq ↦ dist pq.1 pq.2) hmaps
  rw [T |> fun _ ↦ hcard, sum_insert h0_notMem]
  have hdiag : ((P ×ˢ P).filter fun pq ↦ dist pq.1 pq.2 = 0) = P.diag := by
    ext ⟨x, y⟩
    simp +contextual [mem_diag, dist_eq_zero]
  rw [hdiag, diag_card, distanceEnergy_def]
  congr 1
  refine sum_congr rfl fun r hr ↦ ?_
  have hr_pos : 0 < r := distinctDistances_pos hr
  have hoff :
      ((P ×ˢ P).filter fun pq ↦ dist pq.1 pq.2 = r) =
        P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ⟨⟨hx, hy⟩, hd⟩
      refine ⟨⟨hx, hy, fun hxy ↦ ?_⟩, hd⟩
      rw [hxy, dist_self] at hd
      linarith
    · rintro ⟨⟨hx, hy, _⟩, hd⟩
      exact ⟨⟨hx, hy⟩, hd⟩
  rw [hoff, ← distPairCount_eq_card_filter_offDiag]

/-- In a metric space, for `1 ≤ k`, `P.distanceEnergy k ≤ P.allPairsDistanceEnergy k`. -/
theorem distanceEnergy_le_allPairsDistanceEnergy {k : ℕ} (hk : 1 ≤ k) (P : Finset M) :
    P.distanceEnergy k ≤ P.allPairsDistanceEnergy k := by
  rw [allPairsDistanceEnergy_eq_pow_add_distanceEnergy hk]
  exact Nat.le_add_left _ _

/-- **All-pairs Hölder distinct-distance lower bound**: in a metric space, for `2 ≤ k`,
`((|P|^2 - |P|) ^ (k / (k - 1))) / (allPairsDistanceEnergy k P ^ (1 / (k - 1))) ≤ |dist(P)|`. -/
theorem holder_allPairs_le_card_distinctDistances {k : ℕ} (hk : 2 ≤ k) (P : Finset M) :
    (((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1))) /
        ((P.allPairsDistanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1))) ≤
      (P.distinctDistances.card : ℝ) := by
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  by_cases hP : P.card ≤ 1
  · have hzero : (P.card : ℝ) ^ 2 - (P.card : ℝ) = 0 := by
      interval_cases P.card <;> norm_num
    have hexp : (k : ℝ) / ((k : ℝ) - 1) ≠ 0 := by
      refine ne_of_gt (div_pos ?_ hk_sub_pos)
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hzero, Real.zero_rpow hexp, zero_div]
    exact Nat.cast_nonneg _
  · push Not at hP
    have hE_pos : (0 : ℝ) < (P.distanceEnergy k : ℝ) := by
      exact_mod_cast distanceEnergy_pos_of_two_le_card (k := k) hP
    have hle : (P.distanceEnergy k : ℝ) ≤ (P.allPairsDistanceEnergy k : ℝ) := by
      exact_mod_cast distanceEnergy_le_allPairsDistanceEnergy (by omega : 1 ≤ k) P
    have hrpow_le :
        (P.distanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1)) ≤
          (P.allPairsDistanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
      Real.rpow_le_rpow hE_pos.le hle (le_of_lt (one_div_pos.mpr hk_sub_pos))
    have hnum_nonneg :
        0 ≤ ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
      refine Real.rpow_nonneg ?_ _
      rw [← cast_card_mul_sub_one_eq_sq_sub]
      exact Nat.cast_nonneg _
    exact (div_le_div_of_nonneg_left hnum_nonneg
      (Real.rpow_pos_of_pos hE_pos _) hrpow_le).trans (holder_le_card_distinctDistances hk P)

/-- All-pairs Cauchy–Schwarz (`k = 2`) distinct-distance lower bound in a metric space. -/
theorem sq_sub_card_div_allPairsDistanceEnergy_two_le (P : Finset M) :
    ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ 2 / (P.allPairsDistanceEnergy 2 : ℝ) ≤
      (P.distinctDistances.card : ℝ) := by
  have h := holder_allPairs_le_card_distinctDistances (k := 2) le_rfl P
  have hexp1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = (2 : ℝ) := by norm_num
  have hexp2 : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = (1 : ℝ) := by norm_num
  rw [hexp1, hexp2, Real.rpow_two, Real.rpow_one] at h
  exact h

end Metric

end Finset

/-! ### Part B: Erdős Distinct-Distances Conjectures, Reductions, and Lenz's Theorem -/

namespace EuclideanGeometry

/-- **Erdős Planar Distinct-Distances Conjecture** (P. Erdős, *On sets of distances of $n$ points*,
Amer. Math. Monthly 53 (1946), 248–250): there exists an absolute constant `C > 0` such that every
finite set `P` of at least `2` points in the Euclidean plane `ℝ²` determines at least
`C * |P| / √(log |P|)` distinct pairwise distances. -/
def ErdosPlanarDistinctDistancesConjecture : Prop :=
  ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
    C * (P.card : ℝ) / Real.sqrt (Real.log (P.card : ℝ)) ≤ (P.distinctDistances.card : ℝ)

theorem erdosPlanarDistinctDistancesConjecture_def :
    ErdosPlanarDistinctDistancesConjecture =
      (∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        C * (P.card : ℝ) / Real.sqrt (Real.log (P.card : ℝ)) ≤ (P.distinctDistances.card : ℝ)) :=
  rfl

@[simp, grind =]
theorem erdosPlanarDistinctDistancesConjecture_iff :
    ErdosPlanarDistinctDistancesConjecture ↔
      ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        C * (P.card : ℝ) / Real.sqrt (Real.log (P.card : ℝ)) ≤ (P.distinctDistances.card : ℝ) :=
  Iff.rfl

/-- **Higher-Moment Planar Distance Bound** of order `k`: there exists a constant `C > 0` such that
every finite set `P` of at least `2` points in `ℝ²` satisfies
$E_k(P) \le C |P|^{k + 1} (\log |P|)^{(k - 1) / 2}$. -/
def ErdosHigherMomentPlanarBound (k : ℕ) : Prop :=
  ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
    (P.distanceEnergy k : ℝ) ≤
      C * (P.card : ℝ) ^ (k + 1) * (Real.log (P.card : ℝ)) ^ (((k : ℝ) - 1) / 2)

theorem erdosHigherMomentPlanarBound_def (k : ℕ) :
    ErdosHigherMomentPlanarBound k =
      (∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        (P.distanceEnergy k : ℝ) ≤
          C * (P.card : ℝ) ^ (k + 1) * (Real.log (P.card : ℝ)) ^ (((k : ℝ) - 1) / 2)) :=
  rfl

@[simp, grind =]
theorem erdosHigherMomentPlanarBound_iff (k : ℕ) :
    ErdosHigherMomentPlanarBound k ↔
      ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        (P.distanceEnergy k : ℝ) ≤
          C * (P.card : ℝ) ^ (k + 1) * (Real.log (P.card : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
  Iff.rfl

/-- **Ambient-Dimension $L^2$ Distance-Energy Bound** in `ℝᵐ`: there exists `C > 0` such that
every finite set `P` in `ℝᵐ` satisfies $E_2(P) \le C |P|^{2 + (2m - 2) / m}$ (open for `m = 3`,
refuted for `m = 1` and `m ≥ 4`; see P. Erdős, Magyar Tud. Akad. Mat. Kutató Int. Közl. 5 (1960),
165–169, and L. Guth and N. H. Katz, Ann. of Math. (2) 181 (2015), 155–190). -/
def ErdosDistanceEnergyBound (m : ℕ) : Prop :=
  ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin m)),
    (P.distanceEnergy 2 : ℝ) ≤ C * (P.card : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))

theorem erdosDistanceEnergyBound_def (m : ℕ) :
    ErdosDistanceEnergyBound m =
      (∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin m)),
        (P.distanceEnergy 2 : ℝ) ≤ C * (P.card : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) :=
  rfl

@[simp, grind =]
theorem erdosDistanceEnergyBound_iff (m : ℕ) :
    ErdosDistanceEnergyBound m ↔
      ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin m)),
        (P.distanceEnergy 2 : ℝ) ≤ C * (P.card : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) :=
  Iff.rfl

/-- **Spatial Distance-Energy Conjecture** (`m = 3`): there exists `C > 0` such that every finite
point set `P` in `ℝ³` satisfies $E_2(P) \le C |P|^{10 / 3}$. -/
def ErdosSpatialDistanceEnergyConjecture : Prop :=
  ErdosDistanceEnergyBound 3

theorem erdosSpatialDistanceEnergyConjecture_def :
    ErdosSpatialDistanceEnergyConjecture = ErdosDistanceEnergyBound 3 := rfl

@[simp, grind =]
theorem erdosSpatialDistanceEnergyConjecture_iff :
    ErdosSpatialDistanceEnergyConjecture ↔
      ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin 3)),
        (P.distanceEnergy 2 : ℝ) ≤ C * (P.card : ℝ) ^ (2 + (2 * (3 : ℝ) - 2) / (3 : ℝ)) :=
  Iff.rfl

/-- **Ambient-Dimension Distinct-Distances Lower Bound** in `ℝᵐ` (P. Erdős, *On sets of distances
of $n$ points*, Amer. Math. Monthly 53 (1946), 248–250): there exists `C > 0` such that every
finite set `P` of at least `2` points in `ℝᵐ` determines at least `C * |P| ^ (2 / m)` distinct
pairwise distances. -/
def ErdosDistinctDistancesBound (m : ℕ) : Prop :=
  ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin m)), 2 ≤ P.card →
    C * (P.card : ℝ) ^ (2 / (m : ℝ)) ≤ (P.distinctDistances.card : ℝ)

theorem erdosDistinctDistancesBound_def (m : ℕ) :
    ErdosDistinctDistancesBound m =
      (∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin m)), 2 ≤ P.card →
        C * (P.card : ℝ) ^ (2 / (m : ℝ)) ≤ (P.distinctDistances.card : ℝ)) :=
  rfl

@[simp, grind =]
theorem erdosDistinctDistancesBound_iff (m : ℕ) :
    ErdosDistinctDistancesBound m ↔
      ∃ C > 0, ∀ P : Finset (EuclideanSpace ℝ (Fin m)), 2 ≤ P.card →
        C * (P.card : ℝ) ^ (2 / (m : ℝ)) ≤ (P.distinctDistances.card : ℝ) :=
  Iff.rfl

/-- For any `2 ≤ k`, `ErdosHigherMomentPlanarBound k` implies
`ErdosPlanarDistinctDistancesConjecture` via the Hölder distinct-distance bound. -/
theorem erdosPlanarDistinctDistancesConjecture_of_higherMoment {k : ℕ} (hk : 2 ≤ k)
    (h : ErdosHigherMomentPlanarBound k) :
    ErdosPlanarDistinctDistancesConjecture := by
  obtain ⟨C, hC, hbound⟩ := h
  let q : ℝ := (k : ℝ) - 1
  have hq : 0 < q := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [q]
    linarith
  let C' : ℝ := (1 / 2 : ℝ) ^ ((k : ℝ) / q) / C ^ (1 / q)
  have hC' : 0 < C' :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hC _)
  refine ⟨C', hC', fun P hP ↦ ?_⟩
  let N : ℝ := (P.card : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast hP
  have hN_pos : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlog_pos
  have hE_pos : (0 : ℝ) < (P.distanceEnergy k : ℝ) := by
    exact_mod_cast Finset.distanceEnergy_pos_of_two_le_card (k := k) hP
  have hnum_le :
      ((1 / 2 : ℝ) * N ^ 2) ^ ((k : ℝ) / q) ≤ (N ^ 2 - N) ^ ((k : ℝ) / q) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg (Nat.cast_nonneg k) hq.le)
    nlinarith
  have hden_le :
      (P.distanceEnergy k : ℝ) ^ (1 / q) ≤
        C ^ (1 / q) * N ^ (((k : ℝ) + 1) / q) * Real.sqrt (Real.log N) := by
    have h1 :=
      Real.rpow_le_rpow hE_pos.le (hbound P hP) (le_of_lt (one_div_pos.mpr hq))
    have hrhs :
        (C * N ^ (k + 1) * (Real.log N) ^ (q / 2)) ^ (1 / q) =
          C ^ (1 / q) * N ^ (((k : ℝ) + 1) / q) * Real.sqrt (Real.log N) := by
      rw [Real.mul_rpow (mul_nonneg hC.le (pow_nonneg hN_pos.le _))
          (Real.rpow_nonneg hlog_pos.le _),
        Real.mul_rpow hC.le (pow_nonneg hN_pos.le _),
        ← Real.rpow_natCast N (k + 1), Nat.cast_add, Nat.cast_one,
        ← Real.rpow_mul hN_pos.le, mul_one_div,
        ← Real.rpow_mul hlog_pos.le, Real.sqrt_eq_rpow]
      have hexp : q / 2 * (1 / q) = 1 / 2 := by
        field_simp [hq.ne']
      rw [hexp]
    rwa [hrhs] at h1
  have halg :
      C' * N / Real.sqrt (Real.log N) =
        ((1 / 2 : ℝ) * N ^ 2) ^ ((k : ℝ) / q) /
          (C ^ (1 / q) * N ^ (((k : ℝ) + 1) / q) * Real.sqrt (Real.log N)) := by
    have hCq_pos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC _
    have hNq_pos : 0 < N ^ (((k : ℝ) + 1) / q) := Real.rpow_pos_of_pos hN_pos _
    have hNpow :
        N * N ^ (((k : ℝ) + 1) / q) = (N ^ 2) ^ ((k : ℝ) / q) := by
      calc
        N * N ^ (((k : ℝ) + 1) / q)
          = N ^ (1 : ℝ) * N ^ (((k : ℝ) + 1) / q) := by rw [Real.rpow_one]
        _ = N ^ (1 + ((k : ℝ) + 1) / q) := (Real.rpow_add hN_pos 1 _).symm
        _ = N ^ ((2 : ℝ) * ((k : ℝ) / q)) := by
              congr 1
              field_simp [hq.ne']
              dsimp [q]
              ring
        _ = (N ^ (2 : ℝ)) ^ ((k : ℝ) / q) := Real.rpow_mul hN_pos.le 2 _
        _ = (N ^ 2) ^ ((k : ℝ) / q) := by rw [Real.rpow_two]
    rw [Real.mul_rpow (by norm_num) (sq_nonneg N), ← hNpow]
    dsimp [C']
    field_simp [hCq_pos.ne', hNq_pos.ne', hsqrt_pos.ne']
  calc
    C' * N / Real.sqrt (Real.log N)
      = ((1 / 2 : ℝ) * N ^ 2) ^ ((k : ℝ) / q) /
          (C ^ (1 / q) * N ^ (((k : ℝ) + 1) / q) * Real.sqrt (Real.log N)) := halg
    _ ≤ ((1 / 2 : ℝ) * N ^ 2) ^ ((k : ℝ) / q) / (P.distanceEnergy k : ℝ) ^ (1 / q) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_pos_of_pos hE_pos _) hden_le
    _ ≤ (N ^ 2 - N) ^ ((k : ℝ) / q) / (P.distanceEnergy k : ℝ) ^ (1 / q) :=
        div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hE_pos.le _)
    _ ≤ (P.distinctDistances.card : ℝ) := Finset.holder_le_card_distinctDistances hk P

/-- For any `1 ≤ m`, `ErdosDistanceEnergyBound m` implies `ErdosDistinctDistancesBound m`
via the Cauchy–Schwarz (`k = 2`) distinct-distance bound. -/
theorem erdosDistinctDistancesBound_of_distanceEnergyBound {m : ℕ} (hm : 1 ≤ m)
    (h : ErdosDistanceEnergyBound m) :
    ErdosDistinctDistancesBound m := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨1 / (4 * C), by positivity, fun P hP ↦ ?_⟩
  let N : ℝ := (P.card : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast hP
  have hN_pos : 0 < N := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hE_pos : (0 : ℝ) < (P.distanceEnergy 2 : ℝ) := by
    exact_mod_cast Finset.distanceEnergy_pos_of_two_le_card (k := 2) hP
  have hprod :
      (1 / (4 * C) * N ^ (2 / (m : ℝ))) *
          (C * N ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) =
        (1 / 4 : ℝ) * N ^ 4 := by
    have hexp : 2 / (m : ℝ) + (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) = 4 := by
      field_simp [hm_pos.ne']
      ring
    calc
      (1 / (4 * C) * N ^ (2 / (m : ℝ))) * (C * N ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)))
        = (1 / (4 * C) * C) *
            (N ^ (2 / (m : ℝ)) * N ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) := by ring
      _ = (1 / 4 : ℝ) * N ^ (2 / (m : ℝ) + (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) := by
            rw [← Real.rpow_add hN_pos]
            congr 1
            field_simp [hC.ne']
      _ = (1 / 4 : ℝ) * N ^ (4 : ℝ) := by rw [hexp]
      _ = (1 / 4 : ℝ) * N ^ 4 := by norm_cast
  have hstep :
      1 / (4 * C) * N ^ (2 / (m : ℝ)) ≤ (N ^ 2 - N) ^ 2 / (P.distanceEnergy 2 : ℝ) := by
    rw [le_div_iff₀ hE_pos]
    have hmul :
        (1 / (4 * C) * N ^ (2 / (m : ℝ))) * (P.distanceEnergy 2 : ℝ) ≤
          (1 / (4 * C) * N ^ (2 / (m : ℝ))) *
            (C * N ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (hbound P) (by positivity)
    have hquartic : (1 / 4 : ℝ) * N ^ 4 ≤ (N ^ 2 - N) ^ 2 := by
      have hsub : (1 / 2 : ℝ) * N ^ 2 ≤ N ^ 2 - N := by nlinarith
      nlinarith [sq_nonneg N]
    exact hmul.trans (hprod.le.trans hquartic)
  exact hstep.trans (Finset.sq_sub_card_div_distanceEnergy_two_le P)

private noncomputable def circleCos (t : ℕ) : ℝ :=
  (1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)

private noncomputable def circleSin (t : ℕ) : ℝ :=
  2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)

private theorem circleCos_sq_add_circleSin_sq (t : ℕ) :
    circleCos t ^ 2 + circleSin t ^ 2 = 1 := by
  have hden : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
  dsimp [circleCos, circleSin]
  field_simp [hden]
  ring

private theorem circleCos_injective : Function.Injective circleCos := by
  intro a b hab
  have ha : (1 + (a : ℝ) ^ 2) ≠ 0 := by positivity
  have hb : (1 + (b : ℝ) ^ 2) ≠ 0 := by positivity
  dsimp [circleCos] at hab
  rw [div_eq_div_iff ha hb] at hab
  have hsq : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := by linarith
  have hab_real : (a : ℝ) = (b : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  exact_mod_cast hab_real

private noncomputable def lenzCircle1 {m : ℕ} (hm : 4 ≤ m) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single ⟨0, by omega⟩ (circleCos t) +
    EuclideanSpace.single ⟨1, by omega⟩ (circleSin t)

private noncomputable def lenzCircle2 {m : ℕ} (hm : 4 ≤ m) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single ⟨2, by omega⟩ (circleCos t) +
    EuclideanSpace.single ⟨3, by omega⟩ (circleSin t)

private theorem lenzCircle1_injective {m : ℕ} (hm : 4 ≤ m) :
    Function.Injective (lenzCircle1 hm) := by
  intro a b hab
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) hab
  simp only [lenzCircle1, PiLp.add_apply, PiLp.single_apply, Fin.ext_iff] at h0
  norm_num at h0
  exact circleCos_injective h0

private theorem lenzCircle2_injective {m : ℕ} (hm : 4 ≤ m) :
    Function.Injective (lenzCircle2 hm) := by
  intro a b hab
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨2, by omega⟩) hab
  simp only [lenzCircle2, PiLp.add_apply, PiLp.single_apply, Fin.ext_iff] at h2
  norm_num at h2
  exact circleCos_injective h2

private theorem lenzCircle1_ne_lenzCircle2 {m : ℕ} (hm : 4 ≤ m) (t u : ℕ) :
    lenzCircle1 hm t ≠ lenzCircle2 hm u := by
  intro heq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨2, by omega⟩) heq
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨3, by omega⟩) heq
  simp only [lenzCircle1, lenzCircle2, PiLp.add_apply, PiLp.single_apply, Fin.ext_iff] at h2 h3
  norm_num at h2 h3
  have hunit := circleCos_sq_add_circleSin_sq u
  rw [← h2, ← h3] at hunit
  norm_num at hunit

private theorem dist_lenzCircle1_lenzCircle2 {m : ℕ} (hm : 4 ≤ m) (t u : ℕ) :
    dist (lenzCircle1 hm t) (lenzCircle2 hm u) = Real.sqrt 2 := by
  have hnorm1 : ‖lenzCircle1 hm t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [lenzCircle1, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply, Fin.ext_iff, RCLike.conj_to_real]
    norm_num
    linear_combination circleCos_sq_add_circleSin_sq t
  have hnorm2 : ‖lenzCircle2 hm u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [lenzCircle2, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply, Fin.ext_iff, RCLike.conj_to_real]
    norm_num
    linear_combination circleCos_sq_add_circleSin_sq u
  have horth : inner ℝ (lenzCircle1 hm t) (lenzCircle2 hm u) = 0 := by
    simp only [lenzCircle1, lenzCircle2, inner_add_left, inner_add_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff, RCLike.conj_to_real]
    norm_num
  have hdist_sq : dist (lenzCircle1 hm t) (lenzCircle2 hm u) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm1, hnorm2, horth]
    ring
  rw [← Real.sqrt_sq dist_nonneg, hdist_sq]

/-- **Lenz's Orthogonal-Circles Construction** (H. Lenz, *Zur Zerlegung von Punktmengen in solche
kleineren Durchmessers*, Arch. Math. 6 (1955), 413–416): for every ambient dimension `m ≥ 4` and
every `n ≥ 1`, placing `n` points on each of two mutually orthogonal unit circles in `ℝᵐ` produces
a `2n`-point set with at least `2n²` ordered pairs at distance `√2` and $E_2(P) \ge 4n^4$. -/
theorem exists_lenz_orthogonal_circles {m : ℕ} (hm : 4 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin m)),
      P.card = 2 * n ∧
        2 * n ^ 2 ≤ P.distPairCount (Real.sqrt 2) ∧
        4 * n ^ 4 ≤ P.distanceEnergy 2 := by
  classical
  let A₁ : Finset (EuclideanSpace ℝ (Fin m)) :=
    (Finset.range n).map ⟨lenzCircle1 hm, lenzCircle1_injective hm⟩
  let A₂ : Finset (EuclideanSpace ℝ (Fin m)) :=
    (Finset.range n).map ⟨lenzCircle2 hm, lenzCircle2_injective hm⟩
  have hdisj : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [A₁, A₂, Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
    rcases hx₁ with ⟨t, _, rfl⟩
    rcases hx₂ with ⟨u, _, hu⟩
    exact lenzCircle1_ne_lenzCircle2 hm t u hu.symm
  let P := A₁ ∪ A₂
  have hcard1 : A₁.card = n := by simp [A₁]
  have hcard2 : A₂.card = n := by simp [A₂]
  have hPcard : P.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, two_mul]
  let B₁ := A₁ ×ˢ A₂
  let B₂ := A₂ ×ˢ A₁
  have hdisjB : Disjoint B₁ B₂ := by
    refine Finset.disjoint_left.mpr fun pq hpq₁ hpq₂ ↦ ?_
    rw [Finset.mem_product] at hpq₁ hpq₂
    exact Finset.disjoint_left.mp hdisj hpq₁.1 hpq₂.1
  have hsub :
      B₁ ∪ B₂ ⊆ P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = Real.sqrt 2 := by
    intro ⟨x, y⟩ hxy
    simp only [Finset.mem_union, B₁, B₂, Finset.mem_product, A₁, A₂, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hxy
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    rcases hxy with ⟨⟨t, ht, rfl⟩, ⟨u, hu, rfl⟩⟩ | ⟨⟨u, hu, rfl⟩, ⟨t, ht, rfl⟩⟩
    · refine ⟨⟨Finset.mem_union_left _ (Finset.mem_map_of_mem _ ht),
        Finset.mem_union_right _ (Finset.mem_map_of_mem _ hu),
        lenzCircle1_ne_lenzCircle2 hm t u⟩, dist_lenzCircle1_lenzCircle2 hm t u⟩
    · refine ⟨⟨Finset.mem_union_right _ (Finset.mem_map_of_mem _ hu),
        Finset.mem_union_left _ (Finset.mem_map_of_mem _ ht),
        (lenzCircle1_ne_lenzCircle2 hm t u).symm⟩, ?_⟩
      rw [dist_comm, dist_lenzCircle1_lenzCircle2 hm t u]
  have hcount : 2 * n ^ 2 ≤ P.distPairCount (Real.sqrt 2) := by
    rw [Finset.distPairCount_eq_card_filter_offDiag]
    have hBcard : (B₁ ∪ B₂).card = 2 * n ^ 2 := by
      rw [Finset.card_union_of_disjoint hdisjB]
      simp [B₁, B₂, hcard1, hcard2, sq, two_mul]
    rw [← hBcard]
    exact Finset.card_le_card hsub
  have hmem : Real.sqrt 2 ∈ P.distinctDistances := by
    rw [← Finset.distPairCount_pos_iff_mem_distinctDistances]
    have : 2 * 1 ^ 2 ≤ 2 * n ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2)
    omega
  have henergy : 4 * n ^ 4 ≤ P.distanceEnergy 2 := by
    have hle : P.distPairCount (Real.sqrt 2) ^ 2 ≤ P.distanceEnergy 2 :=
      Finset.single_le_sum (f := fun r ↦ P.distPairCount r ^ 2) (fun _ _ ↦ Nat.zero_le _) hmem
    have hsq : 4 * n ^ 4 ≤ P.distPairCount (Real.sqrt 2) ^ 2 := by
      calc
        4 * n ^ 4 = (2 * n ^ 2) ^ 2 := by ring
        _ ≤ P.distPairCount (Real.sqrt 2) ^ 2 := Nat.pow_le_pow_left hcount 2
    exact hsq.trans hle
  exact ⟨P, hPcard, hcount, henergy⟩

/-- **Lenz's Refutation for `m ≥ 4`**: the naive $L^2$ distance-energy bound
`ErdosDistanceEnergyBound m` ($E_2(P) \le C |P|^{2 + (2m - 2) / m}$) is false in every
dimension `m ≥ 4`. -/
theorem not_erdosDistanceEnergyBound_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    ¬ ErdosDistanceEnergyBound m := by
  rintro ⟨C, hC, hbound⟩
  let p : ℝ := 2 + (2 * (m : ℝ) - 2) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let n : ℕ := ⌈(4 * C) ^ m⌉₊ + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 _
  obtain ⟨P, hPcard, _, henergy⟩ := exists_lenz_orthogonal_circles hm n hn
  let x : ℝ := 2 * (n : ℝ)
  have hx_pos : 0 < x := by
    dsimp [x]
    positivity
  have hE_le : 4 * (n : ℝ) ^ 4 ≤ C * x ^ p := by
    have h1 : (4 * n ^ 4 : ℝ) ≤ (P.distanceEnergy 2 : ℝ) := by exact_mod_cast henergy
    have h2 : (P.distanceEnergy 2 : ℝ) ≤ C * x ^ p := by
      simpa [hPcard, x, Nat.cast_mul] using hbound P
    exact h1.trans h2
  have hx4_le : x ^ 4 ≤ 4 * C * x ^ p := by
    have hx4 : x ^ 4 = 4 * (4 * (n : ℝ) ^ 4) := by
      dsimp [x]
      ring
    linarith
  have hx4_split : x ^ 4 = x ^ p * x ^ (2 / (m : ℝ)) := by
    have hexp : p + 2 / (m : ℝ) = 4 := by
      dsimp [p]
      field_simp [hm_pos.ne']
      ring
    calc
      x ^ 4 = x ^ (4 : ℝ) := by norm_cast
      _ = x ^ (p + 2 / (m : ℝ)) := by rw [hexp]
      _ = x ^ p * x ^ (2 / (m : ℝ)) := Real.rpow_add hx_pos p (2 / (m : ℝ))
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
  have hx_le_4C : x ^ (2 / (m : ℝ)) ≤ 4 * C := by
    nlinarith [hx4_le, hx4_split, hxp_pos]
  have hpow : (x ^ (2 / (m : ℝ))) ^ m ≤ (4 * C) ^ m :=
    pow_le_pow_left₀ (Real.rpow_nonneg hx_pos.le _) hx_le_4C m
  have hlhs : (x ^ (2 / (m : ℝ))) ^ m = 4 * (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hx_pos.le, div_mul_cancel₀ 2 hm_pos.ne',
      Real.rpow_two]
    dsimp [x]
    ring
  rw [hlhs] at hpow
  have hceil : (4 * C) ^ m < (n : ℝ) := by
    have hle : (4 * C) ^ m ≤ (⌈(4 * C) ^ m⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [n]
    push_cast
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private noncomputable def linePt (j : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (j : ℝ)

private theorem linePt_injective : Function.Injective linePt := by
  intro a b hab
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab
  simp only [linePt, PiLp.single_apply, ite_true] at h0
  exact_mod_cast h0

/-- **Collinear Refutation for `m = 1`**: `ErdosDistanceEnergyBound 1` ($E_2(P) \le C |P|^2$)
is false, as an `n`-point arithmetic progression in `ℝ¹` determines at most `n` distinct distances
and therefore satisfies $E_2(P) = \Omega(n^3)$ by Cauchy–Schwarz. -/
theorem not_erdosDistanceEnergyBound_one : ¬ ErdosDistanceEnergyBound 1 := by
  intro h
  obtain ⟨C, hC, hdist⟩ := erdosDistinctDistancesBound_of_distanceEnergyBound le_rfl h
  classical
  let n : ℕ := max 2 (⌈1 / C⌉₊ + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  let P : Finset (EuclideanSpace ℝ (Fin 1)) :=
    (Finset.range n).map ⟨linePt, linePt_injective⟩
  have hPcard : P.card = n := by simp [P]
  have hsub : P.distinctDistances ⊆ (Finset.range n).image fun d : ℕ ↦ (d : ℝ) := by
    intro r hr
    rw [Finset.mem_distinctDistances_iff] at hr
    rcases hr with ⟨_, hx, _, hy, hxy, rfl⟩
    simp only [P, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    have hcalc : dist (linePt i) (linePt j) = |(i : ℝ) - (j : ℝ)| := by
      have hsq : dist (linePt i) (linePt j) ^ 2 = ((i : ℝ) - (j : ℝ)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        simp [linePt, PiLp.single_apply]
      rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]
    rw [hcalc, Finset.mem_image]
    rcases le_total i j with hij | hji
    · refine ⟨j - i, Finset.mem_range.mpr (by omega), ?_⟩
      have hij_real : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      rw [Nat.cast_sub hij, abs_of_nonpos (sub_nonpos.mpr hij_real), neg_sub]
    · refine ⟨i - j, Finset.mem_range.mpr (by omega), ?_⟩
      have hji_real : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
      rw [Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr hji_real)]
  have hcard_le : P.distinctDistances.card ≤ n :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hlower := hdist P (by omega)
  have hexp : (2 : ℝ) / ((1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hPcard, hexp, Real.rpow_two] at hlower
  have hupper : (P.distinctDistances.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_le
  have hCn2 : C * (n : ℝ) ^ 2 ≤ (n : ℝ) := hlower.trans hupper
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hCn : C * (n : ℝ) ≤ 1 := by nlinarith
  have hn_gt : 1 / C < (n : ℝ) := by
    have h1 : 1 / C ≤ (⌈1 / C⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈1 / C⌉₊ + 1 ≤ n := le_max_right _ _
    have h3 : ((⌈1 / C⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have : 1 < C * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hn_gt hC
    rwa [mul_one_div_cancel hC.ne'] at this
  linarith

private noncomputable def equilateralVertex (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

private theorem equilateralVertex_injective : Function.Injective equilateralVertex := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    simp [equilateralVertex] at h0 h1

/-- Concrete planar benchmark: the unit equilateral triangle in `ℝ²` has `P.card = 3`,
`P.distinctDistances = {1}`, `P.distPairCount 1 = 6`, `P.distanceEnergy k = 6 ^ k` for all `k`,
and `P.allPairsDistanceEnergy k = 3 ^ k + 6 ^ k` for all `1 ≤ k`. -/
theorem exists_equilateral_finset_distanceEnergy :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (P : Set (EuclideanSpace ℝ (Fin 2))) =
          {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} ∧
        P.card = 3 ∧
        P.distinctDistances = {1} ∧
        P.distinctDistances.card = 1 ∧
        P.distPairCount 1 = 6 ∧
        (∀ k : ℕ, P.distanceEnergy k = 6 ^ k) ∧
        (∀ k : ℕ, 1 ≤ k → P.allPairsDistanceEnergy k = 3 ^ k + 6 ^ k) := by
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ : Finset (Fin 3)).map ⟨equilateralVertex, equilateralVertex_injective⟩
  have hPcard : P.card = 3 := by simp [P]
  have hdist_pair : ∀ a b : Fin 3, a ≠ b →
      dist (equilateralVertex a) (equilateralVertex b) = 1 := by
    intro a b hab
    have hsq : dist (equilateralVertex a) (equilateralVertex b) ^ 2 = 1 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hab
        | (simp [equilateralVertex]; done)
        | (simp [equilateralVertex]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
    nlinarith [dist_nonneg (x := equilateralVertex a) (y := equilateralVertex b)]
  have hcoe :
      (P : Set (EuclideanSpace ℝ (Fin 2))) =
        {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} := by
    ext x
    simp only [P, Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk,
      Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, equilateralVertex]
    tauto
  have hdd : P.distinctDistances = {1} := by
    ext r
    simp only [Finset.mem_distinctDistances_iff, Finset.mem_singleton, P, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, rfl⟩
      exact hdist_pair a b fun h ↦ hab (congrArg equilateralVertex h)
    · rintro rfl
      exact ⟨equilateralVertex 0, ⟨0, rfl⟩, equilateralVertex 1, ⟨1, rfl⟩,
        fun h ↦ absurd (equilateralVertex_injective h) (by decide), hdist_pair 0 1 (by decide)⟩
  have hcount : P.distPairCount 1 = 6 := by
    have hsum := Finset.sum_distinctDistances_distPairCount P
    rw [hdd, Finset.sum_singleton, hPcard] at hsum
    exact hsum
  have henergy : ∀ k : ℕ, P.distanceEnergy k = 6 ^ k := by
    intro k
    rw [Finset.distanceEnergy_def, hdd, Finset.sum_singleton, hcount]
  have hall : ∀ k : ℕ, 1 ≤ k → P.allPairsDistanceEnergy k = 3 ^ k + 6 ^ k := by
    intro k hk
    rw [Finset.allPairsDistanceEnergy_eq_pow_add_distanceEnergy hk P, hPcard, henergy k]
  exact ⟨P, hcoe, hPcard, hdd, by rw [hdd, Finset.card_singleton], hcount, henergy, hall⟩

end EuclideanGeometry
