module

public import PaperLib.Topology.BorsukUlam.OctahedralTucker

/-!
# Discrete Necklace Splitting and Interval Cut Rounding

This module formalizes ordered interval partitions of finite linearly ordered sets and establishes
the **Goldberg–West Discrete Two-Thief Necklace-Splitting Theorem** (Goldberg & West 1985;
Alon & West 1986) under standard Lean axioms via continuous sphere-cut bead weights, the classical
Euclidean Borsuk–Ulam odd-map zero theorem (`exists_zero_of_continuous_odd_sphere`), fractional-bead
weight rounding, and monotone active-piece fiber assignment, together with cut-count and
disjointness sharpness counterexamples.

## Main declarations

* `BorsukUlam.IsOrderedIntervalPartition`: predicate stating that `I : Fin m → Finset V` partitions
  a finite linearly ordered type `V` into `m` pairwise disjoint intervals in strict left-to-right
  order, together with order-convexity (`BorsukUlam.IsOrderedIntervalPartition.ordConnected`),
  `OrderIso` transport, and monotone fiber construction
  (`BorsukUlam.isOrderedIntervalPartition_fiber_of_monotone`).
* `BorsukUlam.sphereCutPos`, `BorsukUlam.beadPieceOverlap`, `BorsukUlam.signedBeadPieceWeight`, and
  `BorsukUlam.exists_sphere_signedBeadPieceWeight_sum_eq_zero`: continuous sphere-parameterized
  cumulative cut positions on $[0, n]$, bead-piece overlap lengths summing to $1$ with cross-bead
  active-piece monotonicity (`BorsukUlam.le_of_beadPieceOverlap_pos`), continuous strictly odd
  signed piece weights, and existence of a simultaneous zero on $S^k$.
* `BorsukUlam.exists_orderedIntervalPartition_necklace_splitting_fin`,
  `BorsukUlam.exists_orderedIntervalPartition_necklace_splitting`,
  `BorsukUlam.exists_orderedIntervalPartition_necklace_splitting_fintype`, and
  `BorsukUlam.exists_orderedIntervalPartition_partial_coloring`: the Goldberg–West two-thief
  discrete necklace-splitting theorem on `Fin n` and arbitrary finite linear orders `V` for $k$
  (or `Fintype.card ι`) pairwise disjoint color classes and partial $k$-colorings.
* `BorsukUlam.pairedBeadColoring`,
  `BorsukUlam.not_exists_orderedIntervalPartition_pairedBeadColoring`,
  `BorsukUlam.overlappingPairColoring`,
  `BorsukUlam.not_exists_balanced_bipartition_overlappingPairColoring`, and
  `BorsukUlam.not_exists_orderedIntervalPartition_overlappingPairColoring`: cut-count sharpness
  ($k$ intervals do not suffice for $k \ge 1$ disjoint color pairs on `Fin (2 * k)`) and
  disjointness sharpness (three pairwise overlapping color pairs on `Fin 3` admit no balanced
  bipartition or interval partition of any size).

## References

* Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, Raphael Steiner,
  *Size‐Ramsey Numbers of Structurally Sparse Graphs* (`arXiv:2307.12028v1` header:
  *\vspace{-0.85 cm} Size-Ramsey numbers of structurally sparse graphs*)*, arXiv:2307.12028
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Function

namespace BorsukUlam

section OrderedIntervalPartition

variable {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}

/-- An `m`-tuple `I : Fin m → Finset V` of subsets of a finite linearly ordered type `V` is an
**ordered interval partition** of `V` if the parts `I a` are pairwise disjoint, their union covers
`V`, and every element of an earlier part strictly precedes every element of a later part
(`a < b → x ∈ I a → y ∈ I b → x < y`). -/
def IsOrderedIntervalPartition (I : Fin m → Finset V) : Prop :=
  (Finset.univ : Finset (Fin m)).SupIndep I ∧
    Finset.univ.biUnion I = Finset.univ ∧
    ∀ a b : Fin m, a < b → ∀ x ∈ I a, ∀ y ∈ I b, x < y

/-- Explicit definitional formula for `IsOrderedIntervalPartition`. -/
theorem isOrderedIntervalPartition_def (I : Fin m → Finset V) :
    IsOrderedIntervalPartition I =
      ((Finset.univ : Finset (Fin m)).SupIndep I ∧
        Finset.univ.biUnion I = Finset.univ ∧
        ∀ a b : Fin m, a < b → ∀ x ∈ I a, ∀ y ∈ I b, x < y) := by
  rfl

/-- Characterization of `IsOrderedIntervalPartition`. -/
theorem isOrderedIntervalPartition_iff {I : Fin m → Finset V} :
    IsOrderedIntervalPartition I ↔
      (Finset.univ : Finset (Fin m)).SupIndep I ∧
        Finset.univ.biUnion I = Finset.univ ∧
        ∀ a b : Fin m, a < b → ∀ x ∈ I a, ∀ y ∈ I b, x < y := by
  rfl

/-- `SupIndep` projection of `IsOrderedIntervalPartition`. -/
theorem IsOrderedIntervalPartition.supIndep {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) :
    (Finset.univ : Finset (Fin m)).SupIndep I :=
  hI.1

/-- Exhaustive cover projection `Finset.univ.biUnion I = Finset.univ` of
`IsOrderedIntervalPartition`. -/
theorem IsOrderedIntervalPartition.biUnion_univ {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) :
    Finset.univ.biUnion I = Finset.univ :=
  hI.2.1

/-- Strict left-to-right ordering projection of `IsOrderedIntervalPartition`. -/
theorem IsOrderedIntervalPartition.lt_of_lt {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {a b : Fin m} (hab : a < b) {x y : V}
    (hx : x ∈ I a) (hy : y ∈ I b) :
    x < y :=
  hI.2.2 a b hab x hx y hy

/-- Distinct parts of an ordered interval partition are disjoint. -/
theorem IsOrderedIntervalPartition.disjoint_of_ne {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {a b : Fin m} (hab : a ≠ b) :
    Disjoint (I a) (I b) :=
  Finset.supIndep_iff_pairwiseDisjoint.mp hI.supIndep (Finset.mem_univ a) (Finset.mem_univ b) hab

/-- Pairwise disjointness `Pairwise (Disjoint on I)` of an ordered interval partition. -/
theorem IsOrderedIntervalPartition.pairwise_disjoint {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) :
    Pairwise (Disjoint on I) :=
  fun _ _ hab ↦ hI.disjoint_of_ne hab

/-- Every element of `V` belongs to `Finset.univ.biUnion I`. -/
theorem IsOrderedIntervalPartition.mem_biUnion {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) (v : V) :
    v ∈ Finset.univ.biUnion I := by
  rw [hI.biUnion_univ]
  exact Finset.mem_univ v

/-- Every element of `V` belongs to some part `I a` of an ordered interval partition. -/
theorem IsOrderedIntervalPartition.exists_mem {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) (v : V) :
    ∃ a : Fin m, v ∈ I a := by
  simpa using Finset.mem_biUnion.mp (hI.mem_biUnion v)

/-- Part indices in an ordered interval partition are uniquely determined by any shared element. -/
theorem IsOrderedIntervalPartition.eq_of_mem {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {a b : Fin m} {v : V} (ha : v ∈ I a) (hb : v ∈ I b) :
    a = b := by
  by_contra hab
  exact Finset.disjoint_left.mp (hI.disjoint_of_ne hab) ha hb

/-- Monotone reflection of part indices: if `x ∈ I a`, `y ∈ I b`, and `x ≤ y`, then `a ≤ b`. -/
theorem IsOrderedIntervalPartition.le_of_mem_of_le {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {a b : Fin m} {x y : V}
    (hx : x ∈ I a) (hy : y ∈ I b) (hxy : x ≤ y) :
    a ≤ b := by
  by_contra! hba
  exact not_lt_of_ge hxy (hI.lt_of_lt hba hy hx)

/-- Every part `I a` of an ordered interval partition is order-convex (`Set.OrdConnected`). -/
theorem IsOrderedIntervalPartition.ordConnected {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) (a : Fin m) :
    Set.OrdConnected (I a : Set V) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨c, hc⟩ := hI.exists_mem z
  obtain rfl := le_antisymm (hI.le_of_mem_of_le hx hc hz.1) (hI.le_of_mem_of_le hc hy hz.2)
  exact hc

/-- Transporting an ordered interval partition along an order isomorphism `e : V ≃o W` yields an
ordered interval partition of `W`. -/
theorem IsOrderedIntervalPartition.map_orderIso {W : Type*} [Fintype W] [LinearOrder W]
    {I : Fin m → Finset V} (hI : IsOrderedIntervalPartition I) (e : V ≃o W) :
    IsOrderedIntervalPartition (fun a ↦ (I a).map e.toEquiv.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a _ b _ hab
    exact (Finset.disjoint_map e.toEquiv.toEmbedding).mpr (hI.disjoint_of_ne hab)
  · ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv, iff_true]
    exact hI.exists_mem (e.symm w)
  · intro a b hab x hx y hy
    rw [Finset.mem_map_equiv] at hx hy
    exact e.symm.lt_iff_lt.mp (hI.lt_of_lt hab hx hy)

/-- Equivalence of `IsOrderedIntervalPartition` under transport along an order isomorphism
`e : V ≃o W`. -/
theorem isOrderedIntervalPartition_map_orderIso_iff {W : Type*} [Fintype W] [LinearOrder W]
    {I : Fin m → Finset V} (e : V ≃o W) :
    IsOrderedIntervalPartition (fun a ↦ (I a).map e.toEquiv.toEmbedding) ↔
      IsOrderedIntervalPartition I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_orderIso e⟩
  convert h.map_orderIso e.symm with a; ext v; simp

/-- Any monotone map `g : V → Fin m` induces an ordered interval partition of `V` into its fibers
`Finset.univ.filter (fun v ↦ g v = a)`. -/
theorem isOrderedIntervalPartition_fiber_of_monotone {g : V → Fin m} (hg : Monotone g) :
    IsOrderedIntervalPartition (fun a ↦ Finset.univ.filter (fun v ↦ g v = a)) := by
  refine ⟨?_, by ext v; simp, fun a b hab x hx y hy ↦ ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
    exact fun _ _ hva hvb ↦ hab (hva.symm.trans hvb)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra! hyx; exact not_le_of_gt hab (hx ▸ hy ▸ hg hyx)

/-- Disjoint index sets `A, B : Finset (Fin m)` assemble disjoint unions `A.biUnion I` and
`B.biUnion I` under an ordered interval partition `I`. -/
theorem IsOrderedIntervalPartition.disjoint_biUnion_of_disjoint {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    Disjoint (A.biUnion I) (B.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]; intro a ha; rw [Finset.disjoint_biUnion_right]; intro b hb
  exact hI.disjoint_of_ne (fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb))

/-- Complementary index sets `A ∪ B = Finset.univ` assemble a cover of `Finset.univ` under an
ordered interval partition `I`. -/
theorem IsOrderedIntervalPartition.biUnion_union_biUnion_eq_univ {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {A B : Finset (Fin m)} (hAB : A ∪ B = Finset.univ) :
    A.biUnion I ∪ B.biUnion I = Finset.univ := by
  ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
  obtain ⟨a, ha⟩ := hI.exists_mem v
  rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ a) with hA | hB
  · exact Or.inl ⟨a, hA, ha⟩
  · exact Or.inr ⟨a, hB, ha⟩

/-- If `(A, B)` partitions `Fin m`, then for every subset `S : Finset V`, the cardinalities of
`(A.biUnion I) ∩ S` and `(B.biUnion I) ∩ S` sum to `#S`. -/
theorem IsOrderedIntervalPartition.card_inter_add_card_inter {I : Fin m → Finset V}
    (hI : IsOrderedIntervalPartition I) {A B : Finset (Fin m)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (S : Finset V) :
    #((A.biUnion I) ∩ S) + #((B.biUnion I) ∩ S) = #S := by
  have hd : Disjoint ((A.biUnion I) ∩ S) ((B.biUnion I) ∩ S) :=
    (hI.disjoint_biUnion_of_disjoint hdisj).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hd, ← Finset.union_inter_distrib_right,
    hI.biUnion_union_biUnion_eq_univ hcov, Finset.univ_inter]

end OrderedIntervalPartition

section SphereCutBeadWeights

/-- Scaled cumulative sphere-cut position `s_j(x) = n * ∑_{r < j} x_r^2` in `[0, n]` associated to
a point `x` on the unit Euclidean `k`-sphere `S^k ⊂ ℝ^{k+1}`. -/
noncomputable def sphereCutPos (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : ℕ) : ℝ :=
  (n : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j), (x.val r) ^ 2

/-- Explicit definitional formula for `sphereCutPos`. -/
theorem sphereCutPos_def (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : ℕ) :
    sphereCutPos n x j =
      (n : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j), (x.val r) ^ 2 := by
  rfl

@[simp, grind =]
theorem sphereCutPos_zero (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphereCutPos n x 0 = 0 := by simp [sphereCutPos]

/-- Step recurrence `s_{j+1}(x) = s_j(x) + n * x_j^2` for `j < k + 1`. -/
theorem sphereCutPos_succ_of_lt (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {j : ℕ} (hj : j < k + 1) :
    sphereCutPos n x (j + 1) = sphereCutPos n x j + (n : ℝ) * (x.val ⟨j, hj⟩) ^ 2 := by
  have hfilt : Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j + 1) =
      insert (⟨j, hj⟩ : Fin (k + 1)) (Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem :
      (⟨j, hj⟩ : Fin (k + 1)) ∉ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < j) := by
    simp
  rw [sphereCutPos_def, sphereCutPos_def, hfilt, Finset.sum_insert hnotMem]; ring

/-- Piece width identity `s_{j+1}(x) - s_j(x) = n * x_j^2` for `j : Fin (k + 1)`. -/
theorem sphereCutPos_succ_sub (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : Fin (k + 1)) :
    sphereCutPos n x (j.val + 1) - sphereCutPos n x j.val = (n : ℝ) * (x.val j) ^ 2 := by
  rw [sphereCutPos_succ_of_lt n x j.isLt]; ring

/-- Cumulative sphere-cut positions `j ↦ sphereCutPos n x j` are monotone. -/
theorem sphereCutPos_mono (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Monotone (sphereCutPos n x) := by
  intro j₁ j₂ hj; rw [sphereCutPos_def, sphereCutPos_def]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun r _ _ ↦ sq_nonneg (x.val r))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact lt_of_lt_of_le hr hj

/-- Cumulative sphere-cut positions are nonnegative. -/
theorem sphereCutPos_nonneg (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : ℕ) :
    0 ≤ sphereCutPos n x j := by
  simpa only [sphereCutPos_zero] using sphereCutPos_mono n x (Nat.zero_le j)

/-- Right-endpoint identity `s_{k+1}(x) = n` on the unit sphere `S^k`. -/
@[simp, grind =]
theorem sphereCutPos_last (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphereCutPos n x (k + 1) = (n : ℝ) := by
  have hfilt : Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val < k + 1) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.isLt
  let v : EuclideanSpace ℝ (Fin (k + 1)) := x.val
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := x.property
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow] at hv
  rw [sphereCutPos_def, hfilt, hv, mul_one]

/-- Antipodal invariance `s_j(-x) = s_j(x)` of cumulative sphere-cut positions. -/
@[simp, grind =]
theorem sphereCutPos_neg (n : ℕ) {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : ℕ) :
    sphereCutPos n (-x) j = sphereCutPos n x j := by
  have hcoord : ∀ r : Fin (k + 1), ((-x).val r) ^ 2 = (x.val r) ^ 2 := fun r ↦ by
    change (-x.val r) ^ 2 = (x.val r) ^ 2; ring
  simp only [sphereCutPos_def, hcoord]

private lemma continuous_sphereCoord {k : ℕ} (j : Fin (k + 1)) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ x.val j) :=
  (EuclideanSpace.proj j).continuous.comp continuous_subtypeVal

/-- Continuity of `x ↦ sphereCutPos n x j` on `S^k`. -/
theorem continuous_sphereCutPos (n : ℕ) {k : ℕ} (j : ℕ) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      sphereCutPos n x j) := by
  unfold sphereCutPos
  exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦ (continuous_sphereCoord r).pow 2)

/-- Overlap length `L_j(x, b) = max 0 (min (s_{j+1}(x)) (b + 1) - max (s_j(x)) b)` of the `b`-th
unit bead interval `[b, b + 1] ⊆ [0, n]` with the `j`-th sphere-cut piece `[s_j(x), s_{j+1}(x)]`. -/
noncomputable def beadPieceOverlap {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) : ℝ :=
  max 0 (min (sphereCutPos n x (j.val + 1)) ((b.val : ℝ) + 1) -
    max (sphereCutPos n x j.val) (b.val : ℝ))

/-- Explicit definitional formula for `beadPieceOverlap`. -/
theorem beadPieceOverlap_def {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    beadPieceOverlap x b j =
      max 0 (min (sphereCutPos n x (j.val + 1)) ((b.val : ℝ) + 1) -
        max (sphereCutPos n x j.val) (b.val : ℝ)) := by
  rfl

/-- Antipodal invariance `L_j(-x, b) = L_j(x, b)` of bead-piece overlap lengths. -/
@[simp, grind =]
theorem beadPieceOverlap_neg {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    beadPieceOverlap (-x) b j = beadPieceOverlap x b j := by
  simp [beadPieceOverlap]

/-- Continuity of `x ↦ beadPieceOverlap x b j` on `S^k`. -/
theorem continuous_beadPieceOverlap {n k : ℕ} (b : Fin n) (j : Fin (k + 1)) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      beadPieceOverlap x b j) := by
  unfold beadPieceOverlap
  exact continuous_const.max
    (((continuous_sphereCutPos n (j.val + 1)).min continuous_const).sub
      ((continuous_sphereCutPos n j.val).max continuous_const))

/-- Nonnegativity `0 ≤ L_j(x, b)` of bead-piece overlap lengths. -/
theorem beadPieceOverlap_nonneg {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    0 ≤ beadPieceOverlap x b j :=
  le_max_left 0 _

/-- Upper bound `L_j(x, b) ≤ n * x_j^2` by the total width of the `j`-th sphere-cut piece. -/
theorem beadPieceOverlap_le {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    beadPieceOverlap x b j ≤ (n : ℝ) * (x.val j) ^ 2 := by
  rw [beadPieceOverlap_def]
  refine max_le (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (x.val j))) ?_
  have h1 : min (sphereCutPos n x (j.val + 1)) ((b.val : ℝ) + 1) ≤ sphereCutPos n x (j.val + 1) :=
    min_le_left _ _
  have h2 : sphereCutPos n x j.val ≤ max (sphereCutPos n x j.val) (b.val : ℝ) :=
    le_max_left _ _
  linarith [sphereCutPos_succ_sub n x j]

/-- Vanishing of `L_j(x, b)` whenever the `j`-th sphere coordinate `x.1 j` is zero. -/
theorem beadPieceOverlap_eq_zero_of_coord_eq_zero {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (b : Fin n)
    {j : Fin (k + 1)} (hj : x.val j = 0) :
    beadPieceOverlap x b j = 0 := by
  have hle := beadPieceOverlap_le x b j
  rw [hj, sq, mul_zero, mul_zero] at hle
  exact le_antisymm hle (beadPieceOverlap_nonneg x b j)

private lemma max_zero_min_sub_max_eq {a c u v : ℝ} (hac : a ≤ c) (huv : u ≤ v) :
    max 0 (min v c - max u a) = max a (min c v) - max a (min c u) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

/-- Partition-of-unity identity `∑ j, L_j(x, b) = 1`: every unit bead interval `[b, b + 1]` is
covered up to endpoints by the `(k + 1)` sphere-cut pieces. -/
theorem sum_beadPieceOverlap {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n) :
    ∑ j : Fin (k + 1), beadPieceOverlap x b j = 1 := by
  let F : ℕ → ℝ := fun m ↦
    max 0 (min (sphereCutPos n x (m + 1)) ((b.val : ℝ) + 1) - max (sphereCutPos n x m) (b.val : ℝ))
  let g : ℕ → ℝ := fun m ↦ max (b.val : ℝ) (min ((b.val : ℝ) + 1) (sphereCutPos n x m))
  have hterm : ∀ m : ℕ, F m = g (m + 1) - g m := fun m ↦
    max_zero_min_sub_max_eq (by linarith) (sphereCutPos_mono n x (Nat.le_succ m))
  change ∑ j : Fin (k + 1), F j.val = 1
  rw [Fin.sum_univ_eq_sum_range F]; simp_rw [hterm]; rw [Finset.sum_range_sub]
  have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg b.val
  have hbn : (b.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast b.isLt
  have hg0 : g 0 = (b.val : ℝ) := by
    dsimp only [g]; rw [sphereCutPos_zero, min_eq_right (by linarith), max_eq_left hb0]
  have hglast : g (k + 1) = (b.val : ℝ) + 1 := by
    dsimp only [g]; rw [sphereCutPos_last, min_eq_left hbn, max_eq_right (by linarith)]
  linarith

/-- **Cross-bead active-piece monotonicity**: if bead `b₁` strictly precedes bead `b₂` (`b₁ < b₂`)
and pieces `j₁, j₂` have strictly positive overlap with `b₁, b₂` respectively, then `j₁ ≤ j₂`. -/
theorem le_of_beadPieceOverlap_pos {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} {b₁ b₂ : Fin n} (hb : b₁ < b₂)
    {j₁ j₂ : Fin (k + 1)} (hj₁ : 0 < beadPieceOverlap x b₁ j₁)
    (hj₂ : 0 < beadPieceOverlap x b₂ j₂) :
    j₁ ≤ j₂ := by
  rw [beadPieceOverlap_def, lt_max_iff] at hj₁ hj₂
  have h1 : max (sphereCutPos n x j₁.val) (b₁.val : ℝ) <
      min (sphereCutPos n x (j₁.val + 1)) ((b₁.val : ℝ) + 1) := by
    rcases hj₁ with h | h; · exact absurd h (lt_irrefl 0)
    linarith
  have h2 : max (sphereCutPos n x j₂.val) (b₂.val : ℝ) <
      min (sphereCutPos n x (j₂.val + 1)) ((b₂.val : ℝ) + 1) := by
    rcases hj₂ with h | h; · exact absurd h (lt_irrefl 0)
    linarith
  have hs₁ : sphereCutPos n x j₁.val < (b₁.val : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h1 (min_le_right _ _))
  have hs₂ : (b₂.val : ℝ) < sphereCutPos n x (j₂.val + 1) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h2 (min_le_left _ _))
  have hb₁₂ : (b₁.val : ℝ) + 1 ≤ (b₂.val : ℝ) := by exact_mod_cast hb
  have hslt : sphereCutPos n x j₁.val < sphereCutPos n x (j₂.val + 1) := by linarith
  by_contra! hgt; exact not_le_of_gt hslt (sphereCutPos_mono n x hgt)

/-- Signed bead-piece weight `g_j(x, b) = (if 0 ≤ x_j then 1 else -1) * L_j(x, b)` assigned to bead
`b : Fin n` by piece `j : Fin (k + 1)` at sphere point `x ∈ S^k`. -/
noncomputable def signedBeadPieceWeight {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) : ℝ :=
  if 0 ≤ x.val j then beadPieceOverlap x b j else -beadPieceOverlap x b j

/-- Explicit definitional formula for `signedBeadPieceWeight`. -/
theorem signedBeadPieceWeight_def {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    signedBeadPieceWeight x b j =
      if 0 ≤ x.val j then beadPieceOverlap x b j else -beadPieceOverlap x b j := by
  rfl

/-- Evaluation of `signedBeadPieceWeight` when `0 ≤ x.1 j`. -/
theorem signedBeadPieceWeight_of_nonneg {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (b : Fin n)
    {j : Fin (k + 1)} (hj : 0 ≤ x.val j) :
    signedBeadPieceWeight x b j = beadPieceOverlap x b j := by
  simp [signedBeadPieceWeight, hj]

/-- Evaluation of `signedBeadPieceWeight` when `x.1 j < 0`. -/
theorem signedBeadPieceWeight_of_neg {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (b : Fin n)
    {j : Fin (k + 1)} (hj : x.val j < 0) :
    signedBeadPieceWeight x b j = -beadPieceOverlap x b j := by
  simp [signedBeadPieceWeight, not_le_of_gt hj]

/-- Vanishing of `signedBeadPieceWeight` when `x.1 j = 0`. -/
theorem signedBeadPieceWeight_of_coord_eq_zero {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (b : Fin n)
    {j : Fin (k + 1)} (hj : x.val j = 0) :
    signedBeadPieceWeight x b j = 0 := by
  rw [signedBeadPieceWeight_def, beadPieceOverlap_eq_zero_of_coord_eq_zero b hj, neg_zero, ite_self]

/-- Continuity of `x ↦ signedBeadPieceWeight x b j` on `S^k`: across the hyperplane `x.1 j = 0`,
both branches vanish since `0 ≤ L_j(x, b) ≤ n * x_j^2`. -/
theorem continuous_signedBeadPieceWeight {n k : ℕ} (b : Fin n) (j : Fin (k + 1)) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      signedBeadPieceWeight x b j) := by
  unfold signedBeadPieceWeight
  refine Continuous.if_le (continuous_beadPieceOverlap b j) (continuous_beadPieceOverlap b j).neg
    continuous_const (continuous_sphereCoord j) (fun x hx ↦ ?_)
  rw [beadPieceOverlap_eq_zero_of_coord_eq_zero b hx.symm, neg_zero]

/-- Strict antipodal oddness `g_j(-x, b) = -g_j(x, b)` of `signedBeadPieceWeight` everywhere on
`S^k`. -/
@[simp, grind =]
theorem signedBeadPieceWeight_neg {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    signedBeadPieceWeight (-x) b j = -signedBeadPieceWeight x b j := by
  have hneg : (-x).val j = -(x.val j) := rfl
  rcases lt_trichotomy (x.val j) 0 with hlt | hzero | hgt
  · have hpos : 0 ≤ (-x).val j := by rw [hneg]; linarith
    rw [signedBeadPieceWeight_of_nonneg b hpos, signedBeadPieceWeight_of_neg b hlt,
      beadPieceOverlap_neg, neg_neg]
  · have hneg0 : (-x).val j = 0 := by rw [hneg, hzero, neg_zero]
    rw [signedBeadPieceWeight_of_coord_eq_zero b hneg0,
      signedBeadPieceWeight_of_coord_eq_zero b hzero, neg_zero]
  · have hneg_lt : (-x).val j < 0 := by rw [hneg]; linarith
    rw [signedBeadPieceWeight_of_neg b hneg_lt, signedBeadPieceWeight_of_nonneg b (le_of_lt hgt),
      beadPieceOverlap_neg]

/-- **Borsuk–Ulam zero for sphere-cut bead weights**: for any `k` subsets
`C : Fin k → Finset (Fin n)` of beads, there exists `x ∈ S^k` at which the total signed weight of
each `C i` vanishes. -/
theorem exists_sphere_signedBeadPieceWeight_sum_eq_zero {n k : ℕ} (C : Fin k → Finset (Fin n)) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      ∀ i : Fin k, ∑ b ∈ C i, ∑ j : Fin (k + 1), signedBeadPieceWeight x b j = 0 := by
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → (Fin k → ℝ) :=
    fun x i ↦ ∑ b ∈ C i, ∑ j : Fin (k + 1), signedBeadPieceWeight x b j
  have hcont : Continuous ψ :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun b _ ↦
      continuous_finsetSum _ fun j _ ↦ continuous_signedBeadPieceWeight b j
  have hodd : ∀ x, ψ (-x) = -ψ x := fun x ↦ by
    ext i
    simp only [ψ, Pi.neg_apply, signedBeadPieceWeight_neg, Finset.sum_neg_distrib]
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere (le_rfl : k ≤ k) hcont hodd
  exact ⟨x, fun i ↦ congrFun hx i⟩

end SphereCutBeadWeights

section NecklaceSplitting

private noncomputable def spherePieceSign {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : Fin (k + 1)) : ℤ :=
  if 0 ≤ x.val j then 1 else -1

private lemma spherePieceSign_eq_one_or_neg_one {k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (j : Fin (k + 1)) :
    spherePieceSign x j = 1 ∨ spherePieceSign x j = -1 := by
  unfold spherePieceSign
  split_ifs <;> simp

private lemma signedBeadPieceWeight_eq_sign_mul {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n)
    (j : Fin (k + 1)) :
    signedBeadPieceWeight x b j = (spherePieceSign x j : ℝ) * beadPieceOverlap x b j := by
  unfold signedBeadPieceWeight spherePieceSign
  split_ifs <;> simp

private noncomputable def beadTotalWeight {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n) : ℝ :=
  ∑ j : Fin (k + 1), signedBeadPieceWeight x b j

private lemma beadTotalWeight_mem_Icc {n k : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b : Fin n) :
    -1 ≤ beadTotalWeight x b ∧ beadTotalWeight x b ≤ 1 := by
  have hsum := sum_beadPieceOverlap x b
  refine ⟨?_, ?_⟩
  · rw [← hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [signedBeadPieceWeight_eq_sign_mul]
    rcases spherePieceSign_eq_one_or_neg_one x j with h | h <;>
      · rw [h]; push_cast; linarith [beadPieceOverlap_nonneg x b j]
  · rw [← hsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [signedBeadPieceWeight_eq_sign_mul]
    rcases spherePieceSign_eq_one_or_neg_one x j with h | h <;>
      · rw [h]; push_cast; linarith [beadPieceOverlap_nonneg x b j]

private lemma exists_pos_sign_eq_one_of_neg_one_lt {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} {b : Fin n}
    (hb : -1 < beadTotalWeight x b) :
    ∃ j : Fin (k + 1), 0 < beadPieceOverlap x b j ∧ spherePieceSign x j = 1 := by
  by_contra! hall
  have hval : beadTotalWeight x b = ∑ j : Fin (k + 1), -beadPieceOverlap x b j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [signedBeadPieceWeight_eq_sign_mul]
    rcases eq_or_lt_of_le (beadPieceOverlap_nonneg x b j) with h0 | hpos
    · rw [← h0, mul_zero, neg_zero]
    · rcases spherePieceSign_eq_one_or_neg_one x j with h1 | hm1
      · exact absurd h1 (hall j hpos)
      · rw [hm1]; push_cast; ring
  rw [Finset.sum_neg_distrib, sum_beadPieceOverlap] at hval; linarith

private lemma exists_pos_sign_eq_neg_one_of_lt_one {n k : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} {b : Fin n}
    (hb : beadTotalWeight x b < 1) :
    ∃ j : Fin (k + 1), 0 < beadPieceOverlap x b j ∧ spherePieceSign x j = -1 := by
  by_contra! hall
  have hval : beadTotalWeight x b = ∑ j : Fin (k + 1), beadPieceOverlap x b j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [signedBeadPieceWeight_eq_sign_mul]
    rcases eq_or_lt_of_le (beadPieceOverlap_nonneg x b j) with h0 | hpos
    · rw [← h0, mul_zero]
    · rcases spherePieceSign_eq_one_or_neg_one x j with h1 | hm1
      · rw [h1]; push_cast; ring
      · exact absurd hm1 (hall j hpos)
  rw [sum_beadPieceOverlap] at hval; linarith

/-- Single-color fractional rounding: if `w : Fin n → ℝ` takes values in `[-1, 1]` and sums to `0`
on `T : Finset (Fin n)`, then one can choose a subset of fractional elements of `T` so that the
`+1` elements together with the chosen fractional elements have cardinality `#T / 2`. -/
private lemma exists_fractional_subset_card_half {n : ℕ} {w : Fin n → ℝ}
    [DecidablePred (fun b ↦ w b = 1)] [DecidablePred (fun b ↦ w b ≠ 1 ∧ w b ≠ -1)]
    (hw : ∀ b : Fin n, -1 ≤ w b ∧ w b ≤ 1) {T : Finset (Fin n)} (hsum : ∑ b ∈ T, w b = 0) :
    ∃ Fpos ⊆ T.filter (fun b ↦ w b ≠ 1 ∧ w b ≠ -1),
      #(T.filter (fun b ↦ w b = 1) ∪ Fpos) = #T / 2 := by
  classical
  let P := T.filter (fun b ↦ w b = 1)
  let M := T.filter (fun b ↦ w b = -1)
  let F := T.filter (fun b ↦ w b ≠ 1 ∧ w b ≠ -1)
  have hP_eq : T.filter (fun b ↦ w b = 1) = P := Finset.filter_congr fun _ _ ↦ Iff.rfl
  have hF_eq : T.filter (fun b ↦ w b ≠ 1 ∧ w b ≠ -1) = F := Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hP_eq, hF_eq]
  have hPM : Disjoint P M := by
    rw [Finset.disjoint_filter]; intro b _ h1 hm1; linarith
  have hPMF : Disjoint (P ∪ M) F := by
    rw [Finset.disjoint_left]; intro b hb hF
    simp only [P, M, F, Finset.mem_union, Finset.mem_filter] at hb hF
    rcases hb with ⟨_, h⟩ | ⟨_, h⟩
    · exact hF.2.1 h
    · exact hF.2.2 h
  have hcov : (P ∪ M) ∪ F = T := by
    ext b; simp only [P, M, F, Finset.mem_union, Finset.mem_filter]; tauto
  have hcardT : #T = #P + #M + #F := by
    rw [← hcov, Finset.card_union_of_disjoint hPMF, Finset.card_union_of_disjoint hPM]
  have hsumP : ∑ b ∈ P, w b = (#P : ℝ) := by
    rw [Finset.sum_congr rfl fun b (hb : b ∈ P) ↦ (Finset.mem_filter.mp hb).2]; simp
  have hsumM : ∑ b ∈ M, w b = -(#M : ℝ) := by
    rw [Finset.sum_congr rfl fun b (hb : b ∈ M) ↦ (Finset.mem_filter.mp hb).2]; simp
  have hsumF : ∑ b ∈ F, w b = (#M : ℝ) - (#P : ℝ) := by
    have hsplit : ∑ b ∈ T, w b = (∑ b ∈ P, w b) + (∑ b ∈ M, w b) + ∑ b ∈ F, w b := by
      rw [← hcov, Finset.sum_union hPMF, Finset.sum_union hPM]
    linarith
  have hbounds : #P ≤ #T / 2 ∧ #T / 2 - #P ≤ #F := by
    rcases F.eq_empty_or_nonempty with hF0 | hFne
    · rw [hF0, Finset.sum_empty] at hsumF
      have hPM_eq : #P = #M := by exact_mod_cast (sub_eq_zero.mp hsumF.symm).symm
      have hFcard : #F = 0 := by simp [hF0]
      omega
    · have habs_lt : |(#M : ℝ) - (#P : ℝ)| < (#F : ℝ) := by
        rw [← hsumF]
        refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
        have hlt1 : ∑ b ∈ F, |w b| < ∑ _b ∈ F, (1 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty hFne fun b hb ↦ abs_lt.mpr ?_
          have hne := (Finset.mem_filter.mp hb).2
          exact ⟨lt_of_le_of_ne (hw b).1 hne.2.symm, lt_of_le_of_ne (hw b).2 hne.1⟩
        simpa using hlt1
      have h1 : #P < #M + #F := by
        have hlt : (#P : ℝ) - (#M : ℝ) < (#F : ℝ) :=
          lt_of_le_of_lt (by rw [← abs_neg, neg_sub]; exact le_abs_self _) habs_lt
        exact_mod_cast (by linarith : (#P : ℝ) < (#M : ℝ) + (#F : ℝ))
      have h2 : #M < #P + #F := by
        have hlt : (#M : ℝ) - (#P : ℝ) < (#F : ℝ) := lt_of_le_of_lt (le_abs_self _) habs_lt
        exact_mod_cast (by linarith : (#M : ℝ) < (#P : ℝ) + (#F : ℝ))
      omega
  obtain ⟨Fpos, hFpos_sub, hFpos_card⟩ := Finset.exists_subset_card_eq hbounds.2
  have hdisj : Disjoint P Fpos :=
    Disjoint.mono_right hFpos_sub (Disjoint.mono_left Finset.subset_union_left hPMF)
  refine ⟨Fpos, hFpos_sub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hFpos_card]; omega

/-- **Goldberg–West Discrete Two-Thief Necklace-Splitting Theorem on `Fin n`**: for any `k`
pairwise disjoint subsets `C : Fin k → Finset (Fin n)`, `Fin n` admits an ordered interval
partition `I : Fin (k + 1) → Finset (Fin n)` into `k + 1` order-convex intervals and a bipartition
`(A, B)` of `Fin (k + 1)` splitting each color class `C i` within `⌊#(C i) / 2⌋` and
`⌈#(C i) / 2⌉ = (#(C i) + 1) / 2`. -/
theorem exists_orderedIntervalPartition_necklace_splitting_fin {n k : ℕ}
    {C : Fin k → Finset (Fin n)} (hC : Pairwise (Disjoint on C)) :
    ∃ (I : Fin (k + 1) → Finset (Fin n)) (A B : Finset (Fin (k + 1))),
      IsOrderedIntervalPartition I ∧
      (∀ a : Fin (k + 1), Set.OrdConnected (I a : Set (Fin n))) ∧
      Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      ∀ i : Fin k,
        #(C i) / 2 ≤ #((A.biUnion I) ∩ C i) ∧
        #((A.biUnion I) ∩ C i) ≤ (#(C i) + 1) / 2 ∧
        #(C i) / 2 ≤ #((B.biUnion I) ∩ C i) ∧
        #((B.biUnion I) ∩ C i) ≤ (#(C i) + 1) / 2 := by
  classical
  obtain ⟨x, hx⟩ := exists_sphere_signedBeadPieceWeight_sum_eq_zero C
  let w : Fin n → ℝ := beadTotalWeight x
  have hw : ∀ b : Fin n, -1 ≤ w b ∧ w b ≤ 1 := beadTotalWeight_mem_Icc x
  choose Fpos hFpos_sub hFpos_card using fun i : Fin k ↦
    exists_fractional_subset_card_half hw (hx i)
  let Upos : Finset (Fin n) :=
    Finset.univ.biUnion (fun i : Fin k ↦ (C i).filter (fun b ↦ w b = 1) ∪ Fpos i) ∪
      (Finset.univ \ Finset.univ.biUnion C).filter (fun b ↦ w b ≠ -1)
  let ε : Fin n → ℤ := fun b ↦ if b ∈ Upos then 1 else -1
  have h_avail : ∀ b : Fin n,
      ∃ j : Fin (k + 1), 0 < beadPieceOverlap x b j ∧ spherePieceSign x j = ε b := by
    intro b
    by_cases hb : b ∈ Upos
    · simp only [ε, hb, ↓reduceIte]
      have hne_neg : w b ≠ -1 := by
        simp only [Upos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter] at hb
        rcases hb with ⟨i, hi | hi⟩ | ⟨_, hne⟩
        · rw [hi.2]; norm_num
        · exact (Finset.mem_filter.mp (hFpos_sub i hi)).2.2
        · exact hne
      exact exists_pos_sign_eq_one_of_neg_one_lt (lt_of_le_of_ne (hw b).1 hne_neg.symm)
    · simp only [ε, hb, ↓reduceIte]
      have hne_one : w b ≠ 1 := by
        intro h1
        apply hb
        by_cases hbC : b ∈ Finset.univ.biUnion C
        · obtain ⟨i, _, hbi⟩ := Finset.mem_biUnion.mp hbC
          exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbi, h1⟩)⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, by linarith⟩)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbC⟩
      exact exists_pos_sign_eq_neg_one_of_lt_one (lt_of_le_of_ne (hw b).2 hne_one)
  choose g hg_pos hg_sign using h_avail
  have hg_mono : Monotone g := fun b₁ b₂ hb ↦ by
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact le_rfl
    · exact le_of_beadPieceOverlap_pos hlt (hg_pos b₁) (hg_pos b₂)
  let I : Fin (k + 1) → Finset (Fin n) := fun a ↦ Finset.univ.filter (fun b ↦ g b = a)
  let A : Finset (Fin (k + 1)) := Finset.univ.filter (fun a ↦ spherePieceSign x a = 1)
  let B : Finset (Fin (k + 1)) := Finset.univ.filter (fun a ↦ spherePieceSign x a = -1)
  have hI : IsOrderedIntervalPartition I := isOrderedIntervalPartition_fiber_of_monotone hg_mono
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro a _ ha1 ham1; omega
  have hAB_cov : A ∪ B = Finset.univ := by
    ext a
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact spherePieceSign_eq_one_or_neg_one x a
  have hA_biUnion : A.biUnion I = Upos := by
    ext b
    simp only [A, I, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hε : ε b = 1 := (hg_sign b).symm.trans ha
      by_contra hnb
      simp [ε, hnb] at hε
    · intro hb
      exact ⟨g b, by simpa [ε, hb] using hg_sign b, rfl⟩
  refine ⟨I, A, B, hI, hI.ordConnected, hAB_disj, hAB_cov, fun i ↦ ?_⟩
  have hUpos_inter : Upos ∩ C i = (C i).filter (fun b ↦ w b = 1) ∪ Fpos i := by
    ext b
    simp only [Upos, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨j, hj⟩ | ⟨hnotC, _⟩, hbi⟩
      · by_cases hij : j = i
        · subst hij; exact hj
        · exfalso
          have hbj : b ∈ C j := by
            rcases hj with hj1 | hjF
            · exact hj1.1
            · exact (Finset.mem_filter.mp (hFpos_sub j hjF)).1
          exact Finset.disjoint_left.mp (hC hij) hbj hbi
      · exact absurd ⟨i, hbi⟩ hnotC
    · intro hb
      have hbi : b ∈ C i := by
        rcases hb with hb1 | hbF
        · exact hb1.1
        · exact (Finset.mem_filter.mp (hFpos_sub i hbF)).1
      exact ⟨Or.inl ⟨i, hb⟩, hbi⟩
  have hcardA : #((A.biUnion I) ∩ C i) = #(C i) / 2 := by
    rw [hA_biUnion, hUpos_inter]
    exact hFpos_card i
  have hsumAB := hI.card_inter_add_card_inter hAB_disj hAB_cov (C i)
  omega

/-- **Goldberg–West Discrete Two-Thief Necklace-Splitting Theorem**: for any finite linearly ordered
type `V` and `k` pairwise disjoint subsets `C : Fin k → Finset V`, `V` admits an ordered interval
partition `I : Fin (k + 1) → Finset V` into `k + 1` pairwise disjoint order-convex intervals and a
bipartition `(A, B)` of `Fin (k + 1)` splitting each color class `C i` within `⌊#(C i) / 2⌋` and
`⌈#(C i) / 2⌉ = (#(C i) + 1) / 2`. -/
theorem exists_orderedIntervalPartition_necklace_splitting {V : Type*} [Fintype V] [LinearOrder V]
    {k : ℕ} {C : Fin k → Finset V} (hC : Pairwise (Disjoint on C)) :
    ∃ (I : Fin (k + 1) → Finset V) (A B : Finset (Fin (k + 1))),
      IsOrderedIntervalPartition I ∧
      (∀ a : Fin (k + 1), Set.OrdConnected (I a : Set V)) ∧
      Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      ∀ i : Fin k,
        #(C i) / 2 ≤ #((A.biUnion I) ∩ C i) ∧
        #((A.biUnion I) ∩ C i) ≤ (#(C i) + 1) / 2 ∧
        #(C i) / 2 ≤ #((B.biUnion I) ∩ C i) ∧
        #((B.biUnion I) ∩ C i) ≤ (#(C i) + 1) / 2 := by
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let C' : Fin k → Finset (Fin (Fintype.card V)) :=
    fun i ↦ (C i).map e.toEquiv.toEmbedding
  have hC' : Pairwise (Disjoint on C') := fun i j hij ↦
    (Finset.disjoint_map e.toEquiv.toEmbedding).mpr (hC hij)
  obtain ⟨J, A, B, hJ, _, hAB_disj, hAB_cov, hbounds⟩ :=
    exists_orderedIntervalPartition_necklace_splitting_fin hC'
  let I : Fin (k + 1) → Finset V := fun a ↦ (J a).map e.symm.toEquiv.toEmbedding
  have hI : IsOrderedIntervalPartition I := hJ.map_orderIso e.symm
  refine ⟨I, A, B, hI, hI.ordConnected, hAB_disj, hAB_cov, fun i ↦ ?_⟩
  have hcardC : #(C' i) = #(C i) := Finset.card_map _
  have hcardInter : ∀ S : Finset (Fin (k + 1)),
      #((S.biUnion I) ∩ C i) = #((S.biUnion J) ∩ C' i) := fun S ↦ by
    have himg :
        ((S.biUnion J) ∩ C' i).map e.symm.toEquiv.toEmbedding = (S.biUnion I) ∩ C i := by
      ext v
      simp [I, C']
    rw [← himg, Finset.card_map]
  rw [hcardInter A, hcardInter B, ← hcardC]
  exact hbounds i

/-- Arbitrary finite index corollary of the Goldberg–West theorem: for any finite index type `ι` of
colors and pairwise disjoint subsets `C : ι → Finset V`, `V` admits an ordered interval partition
into `Fintype.card ι + 1` order-convex intervals whose pieces split into `(A, B)` halving every
`C i`. -/
theorem exists_orderedIntervalPartition_necklace_splitting_fintype {V ι : Type*} [Fintype V]
    [LinearOrder V] [Fintype ι] {C : ι → Finset V} (hC : Pairwise (Disjoint on C)) :
    ∃ (I : Fin (Fintype.card ι + 1) → Finset V) (A B : Finset (Fin (Fintype.card ι + 1))),
      IsOrderedIntervalPartition I ∧
      (∀ a : Fin (Fintype.card ι + 1), Set.OrdConnected (I a : Set V)) ∧
      Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      ∀ i : ι,
        #(C i) / 2 ≤ #((A.biUnion I) ∩ C i) ∧
        #((A.biUnion I) ∩ C i) ≤ (#(C i) + 1) / 2 ∧
        #(C i) / 2 ≤ #((B.biUnion I) ∩ C i) ∧
        #((B.biUnion I) ∩ C i) ≤ (#(C i) + 1) / 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hCe : Pairwise (Disjoint on fun j : Fin (Fintype.card ι) ↦ C (e j)) :=
    fun j₁ j₂ hj ↦ hC (e.injective.ne hj)
  obtain ⟨I, A, B, hI, hord, hdisj, hcov, hbounds⟩ :=
    exists_orderedIntervalPartition_necklace_splitting hCe
  refine ⟨I, A, B, hI, hord, hdisj, hcov, fun i ↦ ?_⟩
  simpa only [Equiv.apply_symm_apply] using hbounds (e.symm i)

/-- Partial `k`-coloring formulation of the Goldberg–West theorem: given a subset `R : Finset V` of
colored vertices and a color map `c : V → Fin k`, `V` admits an ordered interval partition into
`k + 1` order-convex intervals and a bipartition `(A, B)` of `Fin (k + 1)` splitting each color
fiber `R.filter (fun v ↦ c v = i)` within `⌊m / 2⌋` and `⌈m / 2⌉`. -/
theorem exists_orderedIntervalPartition_partial_coloring {V : Type*} [Fintype V] [LinearOrder V]
    {k : ℕ} (R : Finset V) (c : V → Fin k) :
    ∃ (I : Fin (k + 1) → Finset V) (A B : Finset (Fin (k + 1))),
      IsOrderedIntervalPartition I ∧
      (∀ a : Fin (k + 1), Set.OrdConnected (I a : Set V)) ∧
      Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      ∀ i : Fin k,
        #(R.filter (fun v ↦ c v = i)) / 2 ≤
          #((A.biUnion I) ∩ R.filter (fun v ↦ c v = i)) ∧
        #((A.biUnion I) ∩ R.filter (fun v ↦ c v = i)) ≤
          (#(R.filter (fun v ↦ c v = i)) + 1) / 2 ∧
        #(R.filter (fun v ↦ c v = i)) / 2 ≤
          #((B.biUnion I) ∩ R.filter (fun v ↦ c v = i)) ∧
        #((B.biUnion I) ∩ R.filter (fun v ↦ c v = i)) ≤
          (#(R.filter (fun v ↦ c v = i)) + 1) / 2 := by
  have hC : Pairwise (Disjoint on fun i : Fin k ↦ R.filter (fun v ↦ c v = i)) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro v _ hvi hvj
    exact hij (hvi.symm.trans hvj)
  exact exists_orderedIntervalPartition_necklace_splitting hC

end NecklaceSplitting

section Sharpness

/-- Contiguous monochromatic bead pairs `C_i = {2 * i, 2 * i + 1}` on `Fin (2 * k)` witnessing
sharpness of the `k + 1` interval count in the Goldberg–West theorem. -/
def pairedBeadColoring (k : ℕ) (i : Fin k) : Finset (Fin (2 * k)) :=
  {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}

/-- Explicit definitional formula for `pairedBeadColoring`. -/
theorem pairedBeadColoring_def (k : ℕ) (i : Fin k) :
    pairedBeadColoring k i = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} := by
  rfl

/-- Every color class `pairedBeadColoring k i` has cardinality `2`. -/
@[simp, grind =]
theorem card_pairedBeadColoring (k : ℕ) (i : Fin k) :
    #(pairedBeadColoring k i) = 2 := by
  rw [pairedBeadColoring_def, Finset.card_pair]
  intro h; simp only [Fin.ext_iff] at h; omega

/-- The `k` paired color classes `pairedBeadColoring k` on `Fin (2 * k)` are pairwise disjoint. -/
theorem pairwise_disjoint_pairedBeadColoring (k : ℕ) :
    Pairwise (Disjoint on pairedBeadColoring k) := by
  intro i j hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hvi hvj
  simp only [pairedBeadColoring_def, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff] at hvi hvj
  apply hij; ext
  rcases hvi with hvi | hvi <;> rcases hvj with hvj | hvj <;> omega

/-- `pairedBeadColoring k` admits a balanced ordered interval partition into `k + 1` intervals on
`Fin (2 * k)` for every `k : ℕ`. -/
theorem exists_orderedIntervalPartition_pairedBeadColoring_succ (k : ℕ) :
    ∃ (I : Fin (k + 1) → Finset (Fin (2 * k))) (A B : Finset (Fin (k + 1))),
      IsOrderedIntervalPartition I ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ∀ i : Fin k,
        #((A.biUnion I) ∩ pairedBeadColoring k i) ≤ 1 ∧
        #((B.biUnion I) ∩ pairedBeadColoring k i) ≤ 1 := by
  obtain ⟨I, A, B, hI, _, hdisj, hcov, hbounds⟩ :=
    exists_orderedIntervalPartition_necklace_splitting_fin (pairwise_disjoint_pairedBeadColoring k)
  refine ⟨I, A, B, hI, hdisj, hcov, fun i ↦ ?_⟩
  have hi := hbounds i; rw [card_pairedBeadColoring] at hi; exact ⟨hi.2.1, hi.2.2.2⟩

/-- **Cut-count sharpness of the Goldberg–West theorem**: for every `k ≥ 1`, no ordered interval
partition `I : Fin k → Finset (Fin (2 * k))` into `k` intervals (at most `k - 1` cuts) admits a
bipartition `(A, B)` of `Fin k` placing at most `1 = (#(C_i) + 1) / 2` bead of each pair
`pairedBeadColoring k i` on each side. -/
theorem not_exists_orderedIntervalPartition_pairedBeadColoring {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (I : Fin k → Finset (Fin (2 * k))) (A B : Finset (Fin k)),
      IsOrderedIntervalPartition I ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ∀ i : Fin k,
        #((A.biUnion I) ∩ pairedBeadColoring k i) ≤ 1 ∧
        #((B.biUnion I) ∩ pairedBeadColoring k i) ≤ 1 := by
  rintro ⟨I, A, B, hI, _, hcov, hbounds⟩
  let x : Fin k → Fin (2 * k) := fun i ↦ ⟨2 * i.val, by omega⟩
  let y : Fin k → Fin (2 * k) := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  choose a ha using fun i : Fin k ↦ hI.exists_mem (x i)
  choose b hb using fun i : Fin k ↦ hI.exists_mem (y i)
  have hsub_pair : ∀ (i : Fin k) (S : Finset (Fin k)), b i ∈ S → a i = b i →
      pairedBeadColoring k i ⊆ (S.biUnion I) ∩ pairedBeadColoring k i := by
    intro i S hbS heq v hv
    refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨b i, hbS, ?_⟩, hv⟩
    simp only [pairedBeadColoring_def, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; · exact heq ▸ ha i
    exact hb i
  have hab_lt : ∀ i : Fin k, a i < b i := by
    intro i
    have hxy : x i ≤ y i := by simp [x, y, Fin.le_iff_val_le_val]
    refine lt_of_le_of_ne (hI.le_of_mem_of_le (ha i) (hb i) hxy) fun heq ↦ ?_
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ (b i)) with hbA | hbB
    · have hcard := Finset.card_le_card (hsub_pair i A hbA heq)
      rw [card_pairedBeadColoring] at hcard; exact absurd ((hbounds i).1) (by omega)
    · have hcard := Finset.card_le_card (hsub_pair i B hbB heq)
      rw [card_pairedBeadColoring] at hcard; exact absurd ((hbounds i).2) (by omega)
  have hstep : ∀ (m : ℕ) (hm : m < k), m + 1 ≤ (b ⟨m, hm⟩).val := by
    intro m; induction m with
    | zero => intro hm; have hlt : (a ⟨0, hm⟩).val < (b ⟨0, hm⟩).val := hab_lt ⟨0, hm⟩; omega
    | succ m ih =>
      intro hm; have hm' : m < k := Nat.lt_of_succ_lt hm
      have hih : m + 1 ≤ (b ⟨m, hm'⟩).val := ih hm'
      have hyx : y ⟨m, hm'⟩ ≤ x ⟨m + 1, hm⟩ := by simp only [x, y, Fin.le_iff_val_le_val]; omega
      have hba : (b ⟨m, hm'⟩).val ≤ (a ⟨m + 1, hm⟩).val :=
        hI.le_of_mem_of_le (hb ⟨m, hm'⟩) (ha ⟨m + 1, hm⟩) hyx
      have hlt : (a ⟨m + 1, hm⟩).val < (b ⟨m + 1, hm⟩).val := hab_lt ⟨m + 1, hm⟩
      omega
  have hlast_lt : k - 1 < k := by omega
  have hge := hstep (k - 1) hlast_lt
  have hlt := (b ⟨k - 1, hlast_lt⟩).isLt
  omega

/-- The three pairwise-overlapping two-element subsets `{0, 1}`, `{1, 2}`, `{0, 2}` of `Fin 3`,
witnessing necessity of pairwise disjointness in the Goldberg–West theorem. -/
def overlappingPairColoring : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

/-- Explicit definitional formula for `overlappingPairColoring`. -/
theorem overlappingPairColoring_def (i : Fin 3) :
    overlappingPairColoring i = match i with | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} := by
  fin_cases i <;> rfl

/-- Each of the three overlapping pairs `overlappingPairColoring i` has cardinality `2`. -/
@[simp, grind =]
theorem card_overlappingPairColoring (i : Fin 3) : #(overlappingPairColoring i) = 2 := by
  fin_cases i <;> decide

/-- **Disjointness sharpness (set bipartition form)**: on `Fin 3`, no subset `U : Finset (Fin 3)`
splits all three overlapping pairs `overlappingPairColoring i` (`i : Fin 3`) with at most `1`
element in `U` and at most `1` element in `Finset.univ \ U`. -/
theorem not_exists_balanced_bipartition_overlappingPairColoring :
    ¬ ∃ U : Finset (Fin 3), ∀ i : Fin 3,
      #(U ∩ overlappingPairColoring i) ≤ 1 ∧
      #((Finset.univ \ U) ∩ overlappingPairColoring i) ≤ 1 := by decide

/-- **Disjointness sharpness (interval partition form)**: for every interval count `m : ℕ`, no
ordered interval partition `I : Fin m → Finset (Fin 3)` and bipartition `(A, B)` of `Fin m` split
all three overlapping pairs `overlappingPairColoring i` within `(#(C_i) + 1) / 2 = 1`. -/
theorem not_exists_orderedIntervalPartition_overlappingPairColoring (m : ℕ) :
    ¬ ∃ (I : Fin m → Finset (Fin 3)) (A B : Finset (Fin m)),
      IsOrderedIntervalPartition I ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ∀ i : Fin 3,
        #((A.biUnion I) ∩ overlappingPairColoring i) ≤
          (#(overlappingPairColoring i) + 1) / 2 ∧
        #((B.biUnion I) ∩ overlappingPairColoring i) ≤
          (#(overlappingPairColoring i) + 1) / 2 := by
  rintro ⟨I, A, B, hI, hdisj, hcov, hbounds⟩
  refine not_exists_balanced_bipartition_overlappingPairColoring ⟨A.biUnion I, fun i ↦ ?_⟩
  have hcomp : Finset.univ \ A.biUnion I = B.biUnion I := by
    ext v
    have hd := Finset.disjoint_left.mp (hI.disjoint_biUnion_of_disjoint hdisj)
    have hv : v ∈ A.biUnion I ∪ B.biUnion I :=
      hI.biUnion_union_biUnion_eq_univ hcov ▸ Finset.mem_univ v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; simp only [Finset.mem_union] at hv
    exact ⟨fun hnotA ↦ hv.resolve_left hnotA, fun hB hA ↦ hd hA hB⟩
  have hi := hbounds i; rw [card_overlappingPairColoring] at hi; rw [hcomp]; exact hi

end Sharpness

end BorsukUlam

end
