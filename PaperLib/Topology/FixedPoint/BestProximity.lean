module

public import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Best Proximity Points, Proximal Contractions, and Approximative Compactness

This module develops the classical metric theory of best proximity points and proximal contractions
for non-self mappings $T : A \to B$ between subsets of a pseudometric or metric space $(X, d)$,
building on `Metric.setInfDist` and `Metric.infDist`:

1. **Proximal subsets and best proximity points**: the proximal subset `Metric.proximalSubset A B`
   of points $x \in A$ attaining `Metric.setInfDist A B` to some $y \in B$, symmetry and
   nonemptiness equivalences between $A_0$ and $B_0$, the predicate `Metric.IsBestProximityPoint`,
   global displacement optimality on $A$, and reduction to fixed points when $B = A$.
2. **Proximal contractions**: `Metric.IsProximalContractionWith` and `Metric.IsProximalContraction`,
   uniqueness of proximal preimages and best proximity points, reduction to standard contractions on
   $A = B = X$, and a concrete discontinuous $0$-proximal contraction on $\mathbb{R}$ separating
   proximal contractivity from continuity.
3. **Approximative compactness and Basha's proximal contraction theorem**:
   `Metric.IsApproximativelyCompactWRT`, reflexivity and compactness instances, the
   Eldred--Veeramani nonemptiness theorem for $A_0$ and $B_0$, and Basha's existence, uniqueness,
   and proximal-iteration convergence theorem under standard Lean axioms.

## Main declarations

- `Metric.setInfDist_le_infDist`, `Metric.setInfDist_eq_zero_of_inter_nonempty`,
  `Metric.setInfDist_self`: additional set-separation bounds and vanishing criteria.
- `Metric.proximalSubset`, `Metric.proximalSubset_def`, `Metric.mem_proximalSubset_iff`,
  `Metric.proximalSubset_subset`, `Metric.mem_proximalSubset_symm_iff`,
  `Metric.exists_mem_proximalSubset_of_mem`, `Metric.proximalSubset_nonempty_iff`,
  `Metric.inter_subset_proximalSubset`, `Metric.proximalSubset_nonempty_of_inter_nonempty`,
  `Metric.proximalSubset_self`: proximal subsets $A_0$ and $B_0$ and their symmetry calculus.
- `Metric.IsBestProximityPoint`, `Metric.isBestProximityPoint_def`,
  `Metric.isBestProximityPoint_iff`, `Metric.IsBestProximityPoint.mem_proximalSubset`,
  `Metric.IsBestProximityPoint.apply_mem_proximalSubset`, `Metric.IsBestProximityPoint.isMinOn`,
  `Metric.isBestProximityPoint_self_iff`: best proximity points and self-map specialization.
- `Metric.IsProximalContractionWith`, `Metric.isProximalContractionWith_def`,
  `Metric.isProximalContractionWith_iff`, `Metric.IsProximalContraction`,
  `Metric.isProximalContraction_def`, `Metric.isProximalContraction_iff`,
  `Metric.IsProximalContractionWith.eq_of_dist_eq_setInfDist`,
  `Metric.IsProximalContraction.eq_of_dist_eq_setInfDist`,
  `Metric.IsProximalContraction.eq_of_isBestProximityPoint`,
  `Metric.isProximalContraction_univ_iff`, `Metric.discontinuousProximalMap`,
  `Metric.setInfDist_Icc_zero_one_two_three`,
  `Metric.isProximalContractionWith_discontinuousProximalMap`,
  `Metric.isProximalContraction_discontinuousProximalMap`,
  `Metric.not_continuous_discontinuousProximalMap`: proximal contractions and discontinuous witness.
- `Metric.IsApproximativelyCompactWRT`, `Metric.isApproximativelyCompactWRT_def`,
  `Metric.isApproximativelyCompactWRT_iff`, `Metric.isApproximativelyCompactWRT_self`,
  `Metric.IsCompact.isApproximativelyCompactWRT`,
  `Metric.IsCompact.proximalSubset_nonempty_of_isApproximativelyCompactWRT`,
  `Metric.IsProximalContraction.existsUnique_isBestProximityPoint_of_isApproximativelyCompactWRT`:
  approximative compactness, Eldred--Veeramani attainment, and Basha's proximal contraction theorem.

## References

* Aftab Alam, *A modified proximal contraction principle with applications to variational
  inequality problems*, arXiv:2405.02635 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Proximal Subsets and Best Proximity Points -/

section ProximalSubsets

variable {X : Type*} [PseudoMetricSpace X]

/-- If $x \in A$ and $B$ is nonempty, the set-to-set infimum distance `Metric.setInfDist A B` is at
most the point-to-set distance `Metric.infDist x B`. -/
theorem setInfDist_le_infDist {A B : Set X} {x : X} (hx : x ∈ A) (hB : B.Nonempty) :
    setInfDist A B ≤ infDist x B :=
  (le_infDist hB).mpr fun _ hy ↦ setInfDist_le_dist hx hy

/-- Whenever $A$ and $B$ intersect, their infimum separation `Metric.setInfDist A B` vanishes. -/
theorem setInfDist_eq_zero_of_inter_nonempty {A B : Set X} (h : (A ∩ B).Nonempty) :
    setInfDist A B = 0 := by
  obtain ⟨z, hzA, hzB⟩ := h
  exact le_antisymm ((setInfDist_le_dist hzA hzB).trans_eq (dist_self z)) (setInfDist_nonneg A B)

/-- The infimum separation of any subset $A \subseteq X$ from itself is zero. -/
theorem setInfDist_self (A : Set X) : setInfDist A A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact setInfDist_empty_left ∅
  · exact setInfDist_eq_zero_of_inter_nonempty (by rwa [inter_self])

/-- The *proximal subset* $A_0$ of $A$ with respect to $B$: the set of points $x \in A$ attaining
the separation $d(x, y) = d(A, B)$ for some $y \in B$. -/
def proximalSubset (A B : Set X) : Set X :=
  {x ∈ A | ∃ y ∈ B, dist x y = setInfDist A B}

/-- Definitional unfolding of `Metric.proximalSubset`. -/
theorem proximalSubset_def (A B : Set X) :
    proximalSubset A B = {x ∈ A | ∃ y ∈ B, dist x y = setInfDist A B} := by
  rfl

/-- Membership characterization for `Metric.proximalSubset`. -/
@[simp, grind =]
theorem mem_proximalSubset_iff {A B : Set X} {x : X} :
    x ∈ proximalSubset A B ↔ x ∈ A ∧ ∃ y ∈ B, dist x y = setInfDist A B :=
  Iff.rfl

/-- Every point of `Metric.proximalSubset A B` belongs to $A$. -/
theorem proximalSubset_subset (A B : Set X) : proximalSubset A B ⊆ A :=
  fun _ hx ↦ hx.1

/-- Symmetric membership characterization of the dual proximal subset `proximalSubset B A` in terms
of `dist x y = setInfDist A B`. -/
theorem mem_proximalSubset_symm_iff {A B : Set X} {y : X} :
    y ∈ proximalSubset B A ↔ y ∈ B ∧ ∃ x ∈ A, dist x y = setInfDist A B := by
  rw [mem_proximalSubset_iff, setInfDist_comm B A]
  exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    by rw [dist_comm]

/-- Every $x \in A_0$ admits a dual witness $y \in B_0$ satisfying $d(x, y) = d(A, B)$. -/
theorem exists_mem_proximalSubset_of_mem {A B : Set X} {x : X} (hx : x ∈ proximalSubset A B) :
    ∃ y ∈ proximalSubset B A, dist x y = setInfDist A B := by
  obtain ⟨hxA, y, hyB, hdist⟩ := mem_proximalSubset_iff.mp hx
  exact ⟨y, mem_proximalSubset_symm_iff.mpr ⟨hyB, x, hxA, hdist⟩, hdist⟩

/-- The proximal subset $A_0$ is nonempty if and only if the dual proximal subset $B_0$ is
nonempty. -/
theorem proximalSubset_nonempty_iff {A B : Set X} :
    (proximalSubset A B).Nonempty ↔ (proximalSubset B A).Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨y, hy, _⟩ := exists_mem_proximalSubset_of_mem hx; ⟨y, hy⟩,
   fun ⟨_, hy⟩ ↦ let ⟨x, hx, _⟩ := exists_mem_proximalSubset_of_mem hy; ⟨x, hx⟩⟩

/-- Every point in the intersection $A \cap B$ belongs to `Metric.proximalSubset A B`. -/
theorem inter_subset_proximalSubset (A B : Set X) : A ∩ B ⊆ proximalSubset A B := by
  intro z ⟨hzA, hzB⟩
  refine mem_proximalSubset_iff.mpr ⟨hzA, z, hzB, ?_⟩
  rw [dist_self, setInfDist_eq_zero_of_inter_nonempty ⟨z, hzA, hzB⟩]

/-- Whenever $A$ intersects $B$, both proximal subsets $A_0$ and $B_0$ are nonempty. -/
theorem proximalSubset_nonempty_of_inter_nonempty {A B : Set X} (h : (A ∩ B).Nonempty) :
    (proximalSubset A B).Nonempty ∧ (proximalSubset B A).Nonempty := by
  have hA₀ : (proximalSubset A B).Nonempty := h.mono (inter_subset_proximalSubset A B)
  exact ⟨hA₀, proximalSubset_nonempty_iff.mp hA₀⟩

/-- The proximal subset of any $A \subseteq X$ with respect to itself is $A$. -/
@[simp, grind =]
theorem proximalSubset_self (A : Set X) : proximalSubset A A = A :=
  Subset.antisymm (proximalSubset_subset A A)
    (by simpa only [inter_self] using inter_subset_proximalSubset A A)

/-- An element $x \in A$ is a *best proximity point* of $T : A \to B$ if $d(x, Tx) = d(A, B)$. -/
def IsBestProximityPoint (A B : Set X) (T : A → B) (x : A) : Prop :=
  dist (x : X) (T x : X) = setInfDist A B

/-- Definitional unfolding of `Metric.IsBestProximityPoint`. -/
theorem isBestProximityPoint_def (A B : Set X) (T : A → B) (x : A) :
    IsBestProximityPoint A B T x = (dist (x : X) (T x : X) = setInfDist A B) := by
  rfl

/-- Logical equivalence unfolding `Metric.IsBestProximityPoint`. -/
@[simp, grind =]
theorem isBestProximityPoint_iff {A B : Set X} {T : A → B} {x : A} :
    IsBestProximityPoint A B T x ↔ dist (x : X) (T x : X) = setInfDist A B :=
  Iff.rfl

/-- Any best proximity point $x \in A$ of $T : A \to B$ belongs to the proximal subset $A_0$. -/
theorem IsBestProximityPoint.mem_proximalSubset {A B : Set X} {T : A → B} {x : A}
    (hx : IsBestProximityPoint A B T x) : (x : X) ∈ proximalSubset A B :=
  mem_proximalSubset_iff.mpr ⟨x.property, (T x : X), (T x).property, hx⟩

/-- For any best proximity point $x \in A$ of $T : A \to B$, its image $Tx$ belongs to $B_0$. -/
theorem IsBestProximityPoint.apply_mem_proximalSubset {A B : Set X} {T : A → B} {x : A}
    (hx : IsBestProximityPoint A B T x) : (T x : X) ∈ proximalSubset B A :=
  mem_proximalSubset_symm_iff.mpr ⟨(T x).property, (x : X), x.property, hx⟩

/-- At any best proximity point $x \in A$, the displacement $z \mapsto d(z, Tz)$ attains its global
minimum over $A$. -/
theorem IsBestProximityPoint.isMinOn {A B : Set X} {T : A → B} {x : A}
    (hx : IsBestProximityPoint A B T x) :
    IsMinOn (fun z : A ↦ dist (z : X) (T z : X)) univ x := by
  intro z _
  simpa only [Set.mem_ofPred_eq, isBestProximityPoint_iff.mp hx] using
    setInfDist_le_dist z.property (T z).property

end ProximalSubsets

section MetricBestProximity

variable {X : Type*} [MetricSpace X]

/-- On a metric space, a point $x \in A$ is a best proximity point of a self-map $T : A \to A$ if
and only if $Tx = x$. -/
theorem isBestProximityPoint_self_iff {A : Set X} {T : A → A} {x : A} :
    IsBestProximityPoint A A T x ↔ T x = x := by
  rw [isBestProximityPoint_iff, setInfDist_self, dist_eq_zero, Subtype.ext_iff, eq_comm]

end MetricBestProximity

/-! ### Proximal Contractions and Discontinuous Witness -/

section ProximalContractions

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $T : A \to B$ is a *$k$-proximal contraction* if $0 \le k < 1$ and any points
$x, y, u, v \in A$ satisfying $d(u, Tx) = d(A, B)$ and $d(v, Ty) = d(A, B)$ obey
$d(u, v) \le k \, d(x, y)$. -/
def IsProximalContractionWith (A B : Set X) (k : ℝ) (T : A → B) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y u v : A,
    dist (u : X) (T x : X) = setInfDist A B →
    dist (v : X) (T y : X) = setInfDist A B →
    dist (u : X) (v : X) ≤ k * dist (x : X) (y : X)

/-- Definitional unfolding of `Metric.IsProximalContractionWith`. -/
theorem isProximalContractionWith_def (A B : Set X) (k : ℝ) (T : A → B) :
    IsProximalContractionWith A B k T =
      (0 ≤ k ∧ k < 1 ∧ ∀ x y u v : A,
        dist (u : X) (T x : X) = setInfDist A B →
        dist (v : X) (T y : X) = setInfDist A B →
        dist (u : X) (v : X) ≤ k * dist (x : X) (y : X)) := by
  rfl

/-- Logical equivalence unfolding `Metric.IsProximalContractionWith`. -/
@[simp, grind =]
theorem isProximalContractionWith_iff {A B : Set X} {k : ℝ} {T : A → B} :
    IsProximalContractionWith A B k T ↔
      0 ≤ k ∧ k < 1 ∧ ∀ x y u v : A,
        dist (u : X) (T x : X) = setInfDist A B →
        dist (v : X) (T y : X) = setInfDist A B →
        dist (u : X) (v : X) ≤ k * dist (x : X) (y : X) :=
  Iff.rfl

/-- A mapping $T : A \to B$ is a *proximal contraction* if it is a $k$-proximal contraction for some
$k \in [0, 1)$. -/
def IsProximalContraction (A B : Set X) (T : A → B) : Prop :=
  ∃ k : ℝ, IsProximalContractionWith A B k T

/-- Definitional unfolding of `Metric.IsProximalContraction`. -/
theorem isProximalContraction_def (A B : Set X) (T : A → B) :
    IsProximalContraction A B T = ∃ k : ℝ, IsProximalContractionWith A B k T := by
  rfl

/-- Logical equivalence unfolding `Metric.IsProximalContraction`. -/
@[simp, grind =]
theorem isProximalContraction_iff {A B : Set X} {T : A → B} :
    IsProximalContraction A B T ↔ ∃ k : ℝ, IsProximalContractionWith A B k T :=
  Iff.rfl

end ProximalContractions

section MetricProximalContractions

variable {X : Type*} [MetricSpace X]

/-- Under a $k$-proximal contraction $T : A \to B$, any element $x \in A$ admits at most one point
$u \in A$ satisfying $d(u, Tx) = d(A, B)$. -/
theorem IsProximalContractionWith.eq_of_dist_eq_setInfDist {A B : Set X} {k : ℝ} {T : A → B}
    (hT : IsProximalContractionWith A B k T) {x u v : A}
    (hu : dist (u : X) (T x : X) = setInfDist A B)
    (hv : dist (v : X) (T x : X) = setInfDist A B) : u = v := by
  obtain ⟨_, _, hcon⟩ := isProximalContractionWith_iff.mp hT
  have hle := hcon x x u v hu hv
  rw [dist_self, mul_zero] at hle
  exact Subtype.ext (dist_le_zero.mp hle)

/-- Under a proximal contraction $T : A \to B$, any element $x \in A$ admits at most one point
$u \in A$ satisfying $d(u, Tx) = d(A, B)$. -/
theorem IsProximalContraction.eq_of_dist_eq_setInfDist {A B : Set X} {T : A → B}
    (hT : IsProximalContraction A B T) {x u v : A}
    (hu : dist (u : X) (T x : X) = setInfDist A B)
    (hv : dist (v : X) (T x : X) = setInfDist A B) : u = v := by
  obtain ⟨_, hk⟩ := isProximalContraction_iff.mp hT
  exact hk.eq_of_dist_eq_setInfDist hu hv

/-- Any proximal contraction $T : A \to B$ on a metric space has at most one best proximity
point. -/
theorem IsProximalContraction.eq_of_isBestProximityPoint {A B : Set X} {T : A → B}
    (hT : IsProximalContraction A B T) {x y : A}
    (hx : IsBestProximityPoint A B T x) (hy : IsBestProximityPoint A B T y) : x = y := by
  obtain ⟨k, _, hk1, hcon⟩ := hT
  have hle : dist (x : X) (y : X) ≤ k * dist (x : X) (y : X) :=
    hcon x y x y hx hy
  have h0 : dist (x : X) (y : X) = 0 := by
    nlinarith [(dist_nonneg : 0 ≤ dist (x : X) (y : X))]
  exact Subtype.ext (dist_eq_zero.mp h0)

/-- Under the restriction $A = B = X$, a self-mapping $f : X \to X$ induces a proximal contraction
on `Set.univ` if and only if $f$ is a usual contraction with constant $k \in [0, 1)$. -/
theorem isProximalContraction_univ_iff {f : X → X} :
    IsProximalContraction (univ : Set X) (univ : Set X) (fun x ↦ ⟨f x.val, trivial⟩) ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ k * dist x y := by
  rw [isProximalContraction_iff]
  refine exists_congr fun k ↦ ?_
  rw [isProximalContractionWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y
    exact h ⟨x, trivial⟩ ⟨y, trivial⟩ ⟨f x, trivial⟩ ⟨f y, trivial⟩
      (by simp [setInfDist_self]) (by simp [setInfDist_self])
  · intro h x y u v hu hv
    rw [setInfDist_self, dist_eq_zero] at hu hv
    rw [hu, hv]
    exact h x.val y.val

/-- Concrete mapping $T : [0, 1] \to [2, 3]$ on $\mathbb{R}$ sending $1 \mapsto 2$ and every
$x \in [0, 1)$ to $3$, witnessing that proximal contractions need not be continuous. -/
noncomputable def discontinuousProximalMap : Icc (0 : ℝ) 1 → Icc (2 : ℝ) 3 :=
  fun x ↦ if (x : ℝ) = 1 then ⟨2, by norm_num⟩ else ⟨3, by norm_num⟩

/-- Definitional unfolding of `Metric.discontinuousProximalMap`. -/
theorem discontinuousProximalMap_def :
    discontinuousProximalMap =
      fun x : Icc (0 : ℝ) 1 ↦ if (x : ℝ) = 1 then ⟨2, by norm_num⟩ else ⟨3, by norm_num⟩ := by
  rfl

/-- Pointwise evaluation of `Metric.discontinuousProximalMap`. -/
@[simp, grind =]
theorem discontinuousProximalMap_apply (x : Icc (0 : ℝ) 1) :
    (discontinuousProximalMap x : ℝ) = if (x : ℝ) = 1 then 2 else 3 := by
  dsimp [discontinuousProximalMap]
  split_ifs <;> rfl

/-- The set-to-set separation between $[0, 1]$ and $[2, 3]$ in $\mathbb{R}$ equals $1$. -/
theorem setInfDist_Icc_zero_one_two_three :
    setInfDist (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) = 1 := by
  have hA : (Icc (0 : ℝ) 1).Nonempty := ⟨1, by norm_num⟩
  have hB : (Icc (2 : ℝ) 3).Nonempty := ⟨2, by norm_num⟩
  apply le_antisymm
  · calc setInfDist (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3)
        ≤ dist (1 : ℝ) 2 := setInfDist_le_dist (by norm_num) (by norm_num)
      _ = 1 := by norm_num [Real.dist_eq]
  · refine (le_setInfDist_iff hA hB).mpr fun x hx y hy ↦ ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2, hy.1])]
    linarith [hx.2, hy.1]

/-- The mapping `Metric.discontinuousProximalMap` is a $0$-proximal contraction from $[0, 1]$ to
$[2, 3]$ preserving proximal subsets. -/
theorem isProximalContractionWith_discontinuousProximalMap :
    IsProximalContractionWith (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) 0 discontinuousProximalMap ∧
      ∀ x : Icc (0 : ℝ) 1,
        (x : ℝ) ∈ proximalSubset (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) →
          (discontinuousProximalMap x : ℝ) ∈ proximalSubset (Icc (2 : ℝ) 3) (Icc (0 : ℝ) 1) := by
  have hsep := setInfDist_Icc_zero_one_two_three
  have hforce : ∀ x u : Icc (0 : ℝ) 1,
      dist (u : ℝ) (discontinuousProximalMap x : ℝ) = 1 → (x : ℝ) = 1 ∧ (u : ℝ) = 1 := by
    intro x u hd
    rw [discontinuousProximalMap_apply] at hd
    split_ifs at hd with hx1
    · refine ⟨hx1, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith [u.property.2])] at hd
      linarith
    · exfalso
      rw [Real.dist_eq, abs_of_nonpos (by linarith [u.property.2])] at hd
      linarith [u.property.2]
  refine ⟨⟨by norm_num, by norm_num, fun x y u v hu hv ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [hsep] at hu hv
    have hu1 := (hforce x u hu).2
    have hv1 := (hforce y v hv).2
    simp [hu1, hv1]
  · obtain ⟨_, y, hy, hxy⟩ := mem_proximalSubset_iff.mp hx
    rw [hsep, Real.dist_eq, abs_of_nonpos (by linarith [x.property.2, hy.1])] at hxy
    have hx1 : (x : ℝ) = 1 := by linarith [x.property.2, hy.1]
    refine mem_proximalSubset_symm_iff.mpr ⟨(discontinuousProximalMap x).property, 1, by norm_num,
        ?_⟩
    simp [hx1, hsep, Real.dist_eq]
    norm_num

/-- The mapping `Metric.discontinuousProximalMap` is a proximal contraction from $[0, 1]$ to
$[2, 3]$ preserving proximal subsets. -/
theorem isProximalContraction_discontinuousProximalMap :
    IsProximalContraction (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) discontinuousProximalMap ∧
      ∀ x : Icc (0 : ℝ) 1,
        (x : ℝ) ∈ proximalSubset (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) →
          (discontinuousProximalMap x : ℝ) ∈ proximalSubset (Icc (2 : ℝ) 3) (Icc (0 : ℝ) 1) :=
  let ⟨h0, hmaps⟩ := isProximalContractionWith_discontinuousProximalMap
  ⟨⟨0, h0⟩, hmaps⟩

/-- The proximal contraction `Metric.discontinuousProximalMap` is not continuous on $[0, 1]$. -/
theorem not_continuous_discontinuousProximalMap : ¬ Continuous discontinuousProximalMap := by
  intro hcont
  let seq : ℕ → Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), by
      constructor
      · have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [div_le_one_of_le₀ this (by positivity)]
      · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hlim : Tendsto seq atTop (𝓝 (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hshift := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine hshift.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      push_cast
      ring
    simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hTlim : Tendsto (fun n ↦ (discontinuousProximalMap (seq n) : ℝ)) atTop
      (𝓝 (discontinuousProximalMap ⟨1, by norm_num⟩ : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (hcont.continuousAt.tendsto.comp hlim)
  have hconst : (fun n ↦ (discontinuousProximalMap (seq n) : ℝ)) = fun _ ↦ (3 : ℝ) := by
    ext n
    have hne : (seq n : ℝ) ≠ 1 := by
      dsimp [seq]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    simp [hne]
  have hval : (discontinuousProximalMap ⟨1, by norm_num⟩ : ℝ) = 2 := by simp
  rw [hconst, hval] at hTlim
  have h32 : (3 : ℝ) = 2 := tendsto_nhds_unique tendsto_const_nhds hTlim
  norm_num at h32

end MetricProximalContractions

/-! ### Approximative Compactness and Basha's Proximal Contraction Theorem -/

section ApproximativeCompactness

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $B \subseteq X$ is *approximatively compact with respect to $A$* if every sequence
$(y_n)$ in $B$ for which some $x \in A$ satisfies $d(x, y_n) \to d(x, B)$ admits a subsequence
converging to an element $b \in B$. -/
def IsApproximativelyCompactWRT (B A : Set X) : Prop :=
  ∀ y : ℕ → X, (∀ n, y n ∈ B) →
    (∃ x ∈ A, Tendsto (fun n ↦ dist x (y n)) atTop (𝓝 (infDist x B))) →
    ∃ b ∈ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 b)

/-- Definitional unfolding of `Metric.IsApproximativelyCompactWRT`. -/
theorem isApproximativelyCompactWRT_def (B A : Set X) :
    IsApproximativelyCompactWRT B A =
      (∀ y : ℕ → X, (∀ n, y n ∈ B) →
        (∃ x ∈ A, Tendsto (fun n ↦ dist x (y n)) atTop (𝓝 (infDist x B))) →
        ∃ b ∈ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 b)) := by
  rfl

/-- Logical equivalence unfolding `Metric.IsApproximativelyCompactWRT`. -/
@[simp, grind =]
theorem isApproximativelyCompactWRT_iff {B A : Set X} :
    IsApproximativelyCompactWRT B A ↔
      ∀ y : ℕ → X, (∀ n, y n ∈ B) →
        (∃ x ∈ A, Tendsto (fun n ↦ dist x (y n)) atTop (𝓝 (infDist x B))) →
        ∃ b ∈ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 b) :=
  Iff.rfl

/-- Every subset $A \subseteq X$ is approximatively compact with respect to itself. -/
theorem isApproximativelyCompactWRT_self (A : Set X) : IsApproximativelyCompactWRT A A := by
  intro y _ ⟨x, hxA, hlim⟩
  rw [infDist_zero_of_mem hxA] at hlim
  have hyx : Tendsto y atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hlim)
  exact ⟨x, hxA, id, strictMono_id, hyx⟩

/-- Every compact subset $B \subseteq X$ is approximatively compact with respect to any subset
$A \subseteq X$. -/
theorem IsCompact.isApproximativelyCompactWRT {B : Set X} (hB : IsCompact B) (A : Set X) :
    IsApproximativelyCompactWRT B A :=
  fun _ hy _ ↦ hB.tendsto_subseq hy

/-- **Eldred--Veeramani proximal attainment theorem**: if $A$ and $B$ are nonempty subsets of a
pseudometric space, $A$ is compact, and $B$ is approximatively compact with respect to $A$, then
both proximal subsets $A_0$ and $B_0$ are nonempty. -/
theorem IsCompact.proximalSubset_nonempty_of_isApproximativelyCompactWRT {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA : IsCompact A)
    (hB : IsApproximativelyCompactWRT B A) :
    (proximalSubset A B).Nonempty ∧ (proximalSubset B A).Nonempty := by
  have hex : ∀ n : ℕ, ∃ p : X × X, p.1 ∈ A ∧ p.2 ∈ B ∧
      dist p.1 p.2 < setInfDist A B + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : setInfDist A B < setInfDist A B + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ Nat.one_div_pos_of_nat
    obtain ⟨x, hx, y, hy, hd⟩ := (setInfDist_lt_iff hA_ne hB_ne).mp hlt
    exact ⟨(x, y), hx, hy, hd⟩
  choose p hpA hpB hp_lt using hex
  obtain ⟨x, hxA, φ, hφ, hx_lim⟩ := hA.tendsto_subseq hpA
  have hφ_tend : Tendsto (fun k ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hdx_lim : Tendsto (fun k ↦ dist x (p (φ k)).1) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp hx_lim).congr fun k ↦ dist_comm _ _
  have hupper_lim : Tendsto
      (fun k ↦ dist x (p (φ k)).1 + setInfDist A B + 1 / (((φ k : ℕ) : ℝ) + 1))
      atTop (𝓝 (setInfDist A B)) := by
    simpa using (hdx_lim.add tendsto_const_nhds).add hφ_tend
  have hle_low : ∀ k, setInfDist A B ≤ dist x (p (φ k)).2 :=
    fun k ↦ (setInfDist_le_infDist hxA hB_ne).trans (infDist_le_dist_of_mem (hpB (φ k)))
  have hle_up : ∀ k, dist x (p (φ k)).2 ≤
      dist x (p (φ k)).1 + setInfDist A B + 1 / (((φ k : ℕ) : ℝ) + 1) := by
    intro k
    linarith [dist_triangle x (p (φ k)).1 (p (φ k)).2, hp_lt (φ k)]
  have hdist_lim : Tendsto (fun k ↦ dist x (p (φ k)).2) atTop (𝓝 (setInfDist A B)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim hle_low hle_up
  have hinf_eq : infDist x B = setInfDist A B := by
    apply le_antisymm _ (setInfDist_le_infDist hxA hB_ne)
    exact ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ infDist_le_dist_of_mem (hpB (φ k)))
  have hdist_inf : Tendsto (fun k ↦ dist x (p (φ k)).2) atTop (𝓝 (infDist x B)) :=
    hinf_eq.symm ▸ hdist_lim
  obtain ⟨b, hbB, ψ, hψ, hb_lim⟩ :=
    hB (fun k ↦ (p (φ k)).2) (fun k ↦ hpB (φ k)) ⟨x, hxA, hdist_inf⟩
  have hxb_lim1 : Tendsto (fun m ↦ dist x (p (φ (ψ m))).2) atTop (𝓝 (dist x b)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hb_lim
  have hxb_lim2 : Tendsto (fun m ↦ dist x (p (φ (ψ m))).2) atTop (𝓝 (setInfDist A B)) :=
    hdist_lim.comp hψ.tendsto_atTop
  have hA₀ : (proximalSubset A B).Nonempty :=
    ⟨x, mem_proximalSubset_iff.mpr ⟨hxA, b, hbB, tendsto_nhds_unique hxb_lim1 hxb_lim2⟩⟩
  exact ⟨hA₀, proximalSubset_nonempty_iff.mp hA₀⟩

end ApproximativeCompactness

section BashaTheorem

variable {X : Type*} [MetricSpace X]

private noncomputable def bashaNext {A B : Set X} {T : A → B}
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (x : {z : A // (z.val : X) ∈ proximalSubset A B}) :
    {z : A // (z.val : X) ∈ proximalSubset A B} :=
  let h := exists_mem_proximalSubset_of_mem (hTA₀ x.val x.property)
  ⟨⟨h.choose, proximalSubset_subset A B h.choose_spec.1⟩, h.choose_spec.1⟩

private theorem bashaNext_dist {A B : Set X} {T : A → B}
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (x : {z : A // (z.val : X) ∈ proximalSubset A B}) :
    dist ((bashaNext hTA₀ x).val : X) (T x.val : X) = setInfDist A B := by
  dsimp [bashaNext]
  exact (dist_comm _ _).trans
    ((exists_mem_proximalSubset_of_mem (hTA₀ x.val x.property)).choose_spec.2.trans
        (setInfDist_comm B A))

/-- **Basha's proximal contraction theorem**: on a complete metric space $X$, if $A_0$ is nonempty,
$T(A_0) \subseteq B_0$, $T : A \to B$ is a proximal contraction, $A$ is closed in $X$, and $B$ is
approximatively compact with respect to $A$, then $T$ admits a unique best proximity point
$x^* \in A$, and for every $x_0 \in A$ with $x_0 \in A_0$ there exists a unique sequence $(x_n)$ in
$A$ starting at $x_0$ with $d(x_{n+1}, Tx_n) = d(A, B)$, which converges to $x^*$. -/
theorem IsProximalContraction.existsUnique_isBestProximityPoint_of_isApproximativelyCompactWRT
    [CompleteSpace X] {A B : Set X} {T : A → B}
    (hA₀ : (proximalSubset A B).Nonempty)
    (hTA₀ : ∀ x : A, (x : X) ∈ proximalSubset A B → (T x : X) ∈ proximalSubset B A)
    (hT : IsProximalContraction A B T) (hA_closed : IsClosed A)
    (hB_ac : IsApproximativelyCompactWRT B A) :
    (∃! xStar : A, IsBestProximityPoint A B T xStar) ∧
      ∀ (x₀ : A), (x₀ : X) ∈ proximalSubset A B →
        (∃! x : ℕ → A, x 0 = x₀ ∧ ∀ n, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B) ∧
          ∀ (x : ℕ → A) (xStar : A), x 0 = x₀ →
            (∀ n, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B) →
            IsBestProximityPoint A B T xStar → Tendsto x atTop (𝓝 xStar) := by
  have hB_ne : B.Nonempty := by
    obtain ⟨_, _, b, hb, _⟩ := hA₀
    exact ⟨b, hb⟩
  have hseq_exists : ∀ (x₀ : A), (x₀ : X) ∈ proximalSubset A B →
      ∃ x : ℕ → A, x 0 = x₀ ∧ (∀ n, (x n : X) ∈ proximalSubset A B) ∧
        (∀ n, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B) ∧
        ∃ xStar : A, IsBestProximityPoint A B T xStar ∧ Tendsto x atTop (𝓝 xStar) := by
    intro x₀ hx₀
    let z : ℕ → {w : A // (w.val : X) ∈ proximalSubset A B} :=
      fun n ↦ (bashaNext hTA₀)^[n] ⟨x₀, hx₀⟩
    let x : ℕ → A := fun n ↦ (z n).val
    have hx_prox : ∀ n, dist (x (n + 1) : X) (T (x n) : X) = setInfDist A B := by
      intro n
      simpa only [x, z, Function.iterate_succ_apply'] using bashaNext_dist hTA₀ (z n)
    obtain ⟨k, hk0, hk1, hcon⟩ := hT
    have hstep : ∀ n, dist (x n) (x (n + 1)) ≤ dist (x 0) (x 1) * k ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hm : dist (x (m + 1) : X) (x (m + 2) : X) ≤ k * dist (x m : X) (x (m + 1) : X) :=
          hcon (x m) (x (m + 1)) (x (m + 1)) (x (m + 2)) (hx_prox m) (hx_prox (m + 1))
        calc dist (x (m + 1)) (x (m + 2))
            ≤ k * dist (x m) (x (m + 1)) := hm
          _ ≤ k * (dist (x 0) (x 1) * k ^ m) := mul_le_mul_of_nonneg_left ih hk0
          _ = dist (x 0) (x 1) * k ^ (m + 1) := by ring
    have hcauchy : CauchySeq x := cauchySeq_of_le_geometric k (dist (x 0) (x 1)) hk1 hstep
    have hcompA : CompleteSpace ↥A := completeSpace_coe_iff_isComplete.mpr hA_closed.isComplete
    obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx_succ_lim : Tendsto (fun n ↦ dist (xStar : X) (x (n + 1) : X)) atTop (𝓝 0) := by
      have hsub := (tendsto_subtype_rng.mp hx_lim).comp (tendsto_add_atTop_nat 1)
      exact (tendsto_iff_dist_tendsto_zero.mp hsub).congr fun n ↦ dist_comm _ _
    have hle1 : ∀ n, setInfDist A B ≤ dist (xStar : X) (T (x n) : X) :=
      fun n ↦ (setInfDist_le_infDist xStar.property hB_ne).trans (infDist_le_dist_of_mem (T
          (x n)).property)
    have hle2 : ∀ n, dist (xStar : X) (T (x n) : X) ≤
        dist (xStar : X) (x (n + 1) : X) + setInfDist A B := by
      intro n
      simpa only [hx_prox n] using dist_triangle (xStar : X) (x (n + 1) : X) (T (x n) : X)
    have hTdist_lim : Tendsto (fun n ↦ dist (xStar : X) (T (x n) : X)) atTop
        (𝓝 (setInfDist A B)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hx_succ_lim.add tendsto_const_nhds) hle1 hle2
    have hinf_eq : infDist (xStar : X) B = setInfDist A B := by
      apply le_antisymm _ (setInfDist_le_infDist xStar.property hB_ne)
      exact ge_of_tendsto hTdist_lim
        (Eventually.of_forall fun n ↦ infDist_le_dist_of_mem (T (x n)).property)
    obtain ⟨b, hbB, φ, hφ, hb_lim⟩ := hB_ac (fun n ↦ (T (x n) : X)) (fun n ↦ (T (x n)).property)
      ⟨(xStar : X), xStar.property, hinf_eq.symm ▸ hTdist_lim⟩
    have hxStar_A₀ : (xStar : X) ∈ proximalSubset A B := by
      have h1 : Tendsto (fun m ↦ dist (xStar : X) (T (x (φ m)) : X)) atTop
          (𝓝 (dist (xStar : X) b)) :=
        (continuous_const.dist continuous_id).continuousAt.tendsto.comp hb_lim
      have h2 : Tendsto (fun m ↦ dist (xStar : X) (T (x (φ m)) : X)) atTop
          (𝓝 (setInfDist A B)) := hTdist_lim.comp hφ.tendsto_atTop
      exact mem_proximalSubset_iff.mpr ⟨xStar.property, b, hbB, tendsto_nhds_unique h1 h2⟩
    obtain ⟨w_val, hwA₀, hw_dist⟩ := exists_mem_proximalSubset_of_mem (hTA₀ xStar hxStar_A₀)
    let w : A := ⟨w_val, proximalSubset_subset A B hwA₀⟩
    have hw_eq : dist (w : X) (T xStar : X) = setInfDist A B :=
      (dist_comm _ _).trans (hw_dist.trans (setInfDist_comm B A))
    have hw_lim : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 w) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h0 : Tendsto (fun n ↦ k * dist (x n) xStar) atTop (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.mp hx_lim).const_mul k
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ hcon (x n) xStar (x (n + 1)) w (hx_prox n) hw_eq) h0
    have hw_xStar : w = xStar :=
      tendsto_nhds_unique hw_lim (hx_lim.comp (tendsto_add_atTop_nat 1))
    refine ⟨x, rfl, fun n ↦ (z n).property, hx_prox, xStar, ?_, hx_lim⟩
    simpa only [isBestProximityPoint_iff, hw_xStar] using hw_eq
  obtain ⟨z₀, hz₀⟩ := hA₀
  obtain ⟨_, _, _, _, xStar₀, hxStar₀, _⟩ :=
    hseq_exists ⟨z₀, proximalSubset_subset A B hz₀⟩ hz₀
  refine ⟨⟨xStar₀, hxStar₀, fun y hy ↦ hT.eq_of_isBestProximityPoint hy hxStar₀⟩,
    fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨x, hx0, _, hx_prox, xStar₁, hxStar₁, hx_lim⟩ := hseq_exists x₀ hx₀
  have hunique_seq : ∀ y : ℕ → A, y 0 = x₀ →
      (∀ n, dist (y (n + 1) : X) (T (y n) : X) = setInfDist A B) → y = x := by
    intro y hy0 hy_prox
    ext n
    have heq : y n = x n := by
      induction n with
      | zero => rw [hy0, hx0]
      | succ m ih =>
        have hy_m : dist (y (m + 1) : X) (T (x m) : X) = setInfDist A B := by
          simpa only [ih] using hy_prox m
        exact hT.eq_of_dist_eq_setInfDist hy_m (hx_prox m)
    rw [heq]
  refine ⟨⟨x, ⟨hx0, hx_prox⟩, fun y ⟨hy0, hy_prox⟩ ↦ hunique_seq y hy0 hy_prox⟩,
    fun y xStar hy0 hy_prox hxStar ↦ ?_⟩
  rw [hunique_seq y hy0 hy_prox, hT.eq_of_isBestProximityPoint hxStar hxStar₁]
  exact hx_lim

end BashaTheorem

end Metric
