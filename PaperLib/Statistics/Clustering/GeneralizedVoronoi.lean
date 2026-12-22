module

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Generalized Centroidal Voronoi Tessellations, Lloyd Descent, and Min–Expectation Interchange

Generalized Voronoi tessellations (gVT) and generalized centroidal Voronoi tessellations (gCVT)
for arbitrary dissimilarity functionals `loss : U → G → ℝ` separating the data space `U` from the
generator space `G` (generalizing Euclidean $K$-means and subspace/projection clustering). Built
on `ProbabilityTheory.IsClusterPartition` and `ProbabilityTheory.voronoiCluster` from
`PaperLib.Statistics.Clustering.KMeans` together with Mathlib's Bochner integral.

## Main declarations

- `ProbabilityTheory.clusterFiber`, `ProbabilityTheory.isClusterPartition_clusterFiber`,
  `ProbabilityTheory.sum_card_clusterFiber`, `ProbabilityTheory.sum_clusterFiber`,
  `ProbabilityTheory.sum_clusterFiber_reindex`: cluster fibers, partition and reindexing identities.
- `ProbabilityTheory.IsInGenVoronoiCell`, `ProbabilityTheory.genVoronoiCellSet`,
  `ProbabilityTheory.IsGenVoronoiPartition`, `ProbabilityTheory.IsGenVoronoiSetPartition`,
  `ProbabilityTheory.IsGenVoronoiAssignment`, `ProbabilityTheory.genVoronoiAssign`,
  `ProbabilityTheory.loss_genVoronoiAssign_eq_inf'`, `ProbabilityTheory.genVoronoiAssign_eq_iff`,
  `ProbabilityTheory.genVoronoiAssign_eq_of_strict`: generalized Voronoi cells, partitions, and
  canonical tie-breaking nearest-generator assignment.
- `ProbabilityTheory.genClusterLoss`, `ProbabilityTheory.indexedGenClusterLoss`,
  `ProbabilityTheory.genCVTEnergy`, `ProbabilityTheory.indexedGenCVTEnergy`,
  `ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign`, `ProbabilityTheory.IsGenCentroid`,
  `ProbabilityTheory.IsIndexedGenCentroid`, `ProbabilityTheory.IsGenCVT`,
  `ProbabilityTheory.IsIndexedGenCVT`, `ProbabilityTheory.expectedClusterLoss`,
  `ProbabilityTheory.IsExpectedGenCentroid`, `ProbabilityTheory.IsContinuousGenCVT`: discrete and
  measure-theoretic generalized cluster losses, centroids, and gCVT fixed points.
- `ProbabilityTheory.indexedGenCVTEnergy_voronoi_le`,
  `ProbabilityTheory.indexedGenCVTEnergy_centroid_le`,
  `ProbabilityTheory.indexedGenCVTEnergy_lloydStep_le`, `ProbabilityTheory.lloydGenStep`,
  `ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate`, `ProbabilityTheory.IsGenCVTStopped`,
  `ProbabilityTheory.isIndexedGenCVT_of_isGenCVTStopped`: generalized Lloyd alternating-minimization
  monotone energy descent, antitone iteration, and fixed-point gCVT optimality.
- `ProbabilityTheory.integrable_finset_inf'`, `ProbabilityTheory.integral_finset_inf'_le`,
  `ProbabilityTheory.integral_sInf_le`, `ProbabilityTheory.integral_sInf_le_of_nonneg`,
  `ProbabilityTheory.sum_finset_inf'_le`, `ProbabilityTheory.sum_sInf_le`,
  `ProbabilityTheory.empirical_finset_inf'_le_scaled`,
  `ProbabilityTheory.empirical_sInf_le_scaled`: min–expectation interchange and scaling bounds.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Cluster Fibers and Finite Index Partitions -/

section ClusterFiber
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- Cluster fiber $\{i \in \iota : c(i) = k\}$ of a finite index type $\iota$ induced by a cluster
assignment map $c : \iota \to \kappa$. -/
def clusterFiber (c : ι → κ) (k : κ) : Finset ι :=
  Finset.univ.filter fun i ↦ c i = k

lemma clusterFiber_def (c : ι → κ) :
    clusterFiber c = fun k ↦ Finset.univ.filter fun i ↦ c i = k := rfl

/-- Bridge identifying `clusterFiber` with `voronoiCluster` on `Finset.univ`. -/
lemma clusterFiber_eq_voronoiCluster (c : ι → κ) (k : κ) :
    clusterFiber c k = voronoiCluster Finset.univ c k := by rw [voronoiCluster_apply]; rfl

@[simp, grind =]
lemma mem_clusterFiber_iff (c : ι → κ) (k : κ) (i : ι) :
    i ∈ clusterFiber c k ↔ c i = k := by simp [clusterFiber]

/-- Distinct cluster labels yield disjoint `clusterFiber` sets. -/
lemma disjoint_clusterFiber (c : ι → κ) {k₁ k₂ : κ} (hne : k₁ ≠ k₂) :
    Disjoint (clusterFiber c k₁) (clusterFiber c k₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have h1 := (mem_clusterFiber_iff c k₁ i).mp hi₁
  have h2 := (mem_clusterFiber_iff c k₂ i).mp hi₂
  exact hne (h1.symm.trans h2)

/-- The cluster fibers of `c : ι → κ` are pairwise disjoint across any set of labels. -/
lemma pairwiseDisjoint_clusterFiber (c : ι → κ) (C : Set κ) :
    C.PairwiseDisjoint (clusterFiber c) :=
  fun _ _ _ _ hne ↦ disjoint_clusterFiber c hne

/-- The union of all cluster fibers of `c : ι → κ` recovers `Finset.univ`. -/
lemma biUnion_clusterFiber [DecidableEq ι] [Fintype κ] (c : ι → κ) :
    Finset.univ.biUnion (clusterFiber c) = (Finset.univ : Finset ι) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_clusterFiber_iff, true_and, iff_true]
  exact ⟨c i, rfl⟩

/-- The cluster fibers of any assignment `c : ι → κ` form an `IsClusterPartition` of
`Finset.univ`. -/
theorem isClusterPartition_clusterFiber [DecidableEq ι] [Fintype κ] (c : ι → κ) :
    IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) (clusterFiber c) := by
  rw [show clusterFiber c = voronoiCluster (Finset.univ : Finset ι) c from
    funext fun k ↦ clusterFiber_eq_voronoiCluster c k]
  exact isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

/-- The cardinalities of all cluster fibers of `c : ι → κ` sum to `Fintype.card ι`. -/
theorem sum_card_clusterFiber [Fintype κ] (c : ι → κ) :
    ∑ k : κ, (clusterFiber c k).card = Fintype.card ι := by
  classical
  simpa only [Finset.card_univ] using (isClusterPartition_clusterFiber c).card_sum

/-- Summing any `AddCommMonoid`-valued function over `ι` decomposes across the cluster fibers of
`c : ι → κ`. -/
theorem sum_clusterFiber [Fintype κ] {M : Type*} [AddCommMonoid M] (c : ι → κ) (f : ι → M) :
    ∑ k : κ, ∑ i ∈ clusterFiber c k, f i = ∑ i : ι, f i := by
  classical
  exact ((isClusterPartition_clusterFiber c).sum_biUnion f).symm

/-- Reindexing a sum over `ι` along equivalences `e k : Fin (n k) ≃ {i // i ∈ clusterFiber c k}`
for each cluster label `k : κ`. -/
theorem sum_clusterFiber_reindex [Fintype κ] {M : Type*} [AddCommMonoid M] (c : ι → κ) (n : κ → ℕ)
    (e : ∀ k, Fin (n k) ≃ {i // i ∈ clusterFiber c k}) (f : ι → M) :
    ∑ k : κ, ∑ j : Fin (n k), f (e k j).val = ∑ i : ι, f i := by
  rw [← sum_clusterFiber c f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_attach (clusterFiber c k) f]
  exact Fintype.sum_equiv (e k) (fun j ↦ f (e k j).val) (fun x ↦ f x.val) fun _ ↦ rfl

/-- Under cluster-fiber equivalences `e k : Fin (n k) ≃ {i // i ∈ clusterFiber c k}`, the cluster
sizes `n k` sum to `Fintype.card ι`. -/
theorem sum_card_clusterFiber_reindex [Fintype κ] (c : ι → κ) (n : κ → ℕ)
    (e : ∀ k, Fin (n k) ≃ {i // i ∈ clusterFiber c k}) :
    ∑ k : κ, n k = Fintype.card ι := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    sum_clusterFiber_reindex c n e (fun _ ↦ (1 : ℕ))
end ClusterFiber

/-! ### Section 2: Generalized Voronoi Cells, Canonical Tie-Breaking Assignment, and Partitions -/

section GenVoronoi
variable {U G ι κ : Type*}

/-- Predicate asserting that `u : U` lies in the `k`-th generalized Voronoi cell generated by
`g : κ → G` under the dissimilarity functional `loss : U → G → ℝ`. -/
def IsInGenVoronoiCell (loss : U → G → ℝ) (g : κ → G) (k : κ) (u : U) : Prop :=
  ∀ j : κ, loss u (g k) ≤ loss u (g j)

lemma isInGenVoronoiCell_def (loss : U → G → ℝ) (g : κ → G) (k : κ) (u : U) :
    IsInGenVoronoiCell loss g k u = (∀ j : κ, loss u (g k) ≤ loss u (g j)) := rfl

@[simp, grind =]
lemma isInGenVoronoiCell_iff (loss : U → G → ℝ) (g : κ → G) (k : κ) (u : U) :
    IsInGenVoronoiCell loss g k u ↔ ∀ j : κ, loss u (g k) ≤ loss u (g j) := Iff.rfl

/-- Membership in a generalized Voronoi cell is equivalent to comparing only against distinct
generator indices `j ≠ k`. -/
lemma isInGenVoronoiCell_iff_forall_ne (loss : U → G → ℝ) (g : κ → G) (k : κ) (u : U) :
    IsInGenVoronoiCell loss g k u ↔ ∀ j : κ, j ≠ k → loss u (g k) ≤ loss u (g j) := by
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · exact h j hjk

/-- Over a nonempty finite generator index type, membership in the `k`-th generalized Voronoi cell
holds iff `loss u (g k)` achieves the finite infimum over all generators. -/
theorem isInGenVoronoiCell_iff_eq_inf' [Fintype κ] [Nonempty κ] (loss : U → G → ℝ) (g : κ → G)
    (k : κ) (u : U) :
    IsInGenVoronoiCell loss g k u ↔
      loss u (g k) = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ loss u (g j)) := by
  refine ⟨fun h ↦ le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ h j)
    (Finset.inf'_le (fun j ↦ loss u (g j)) (Finset.mem_univ k)), fun heq j ↦ ?_⟩
  rw [heq]; exact Finset.inf'_le (fun j ↦ loss u (g j)) (Finset.mem_univ j)

/-- The `k`-th generalized Voronoi cell as a subset of `U`. -/
def genVoronoiCellSet (loss : U → G → ℝ) (g : κ → G) (k : κ) : Set U :=
  {u | IsInGenVoronoiCell loss g k u}

lemma genVoronoiCellSet_def (loss : U → G → ℝ) (g : κ → G) (k : κ) :
    genVoronoiCellSet loss g k = {u | IsInGenVoronoiCell loss g k u} := rfl

@[simp, grind =]
lemma mem_genVoronoiCellSet_iff (loss : U → G → ℝ) (g : κ → G) (k : κ) (u : U) :
    u ∈ genVoronoiCellSet loss g k ↔ IsInGenVoronoiCell loss g k u := Iff.rfl

/-- Over any nonempty finite generator index type, the generalized Voronoi cells cover `U`. -/
theorem iUnion_genVoronoiCellSet [Finite κ] [Nonempty κ] (loss : U → G → ℝ) (g : κ → G) :
    ⋃ k : κ, genVoronoiCellSet loss g k = Set.univ := by
  let _ := Fintype.ofFinite κ
  ext u
  simp only [Set.mem_iUnion, mem_genVoronoiCellSet_iff, Set.mem_univ, iff_true]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : κ ↦ loss u (g j))
  exact ⟨k, (isInGenVoronoiCell_iff_eq_inf' loss g k u).mpr hk.symm⟩

/-- Predicate asserting that `P : κ → Finset U` is a generalized Voronoi partition of the finite
set `S : Finset U` with respect to generators `g : κ → G` indexed by `C : Finset κ`. -/
def IsGenVoronoiPartition [DecidableEq U] (loss : U → G → ℝ) (g : κ → G) (S : Finset U)
    (C : Finset κ) (P : κ → Finset U) : Prop :=
  IsClusterPartition S C P ∧ ∀ k ∈ C, ∀ u ∈ P k, ∀ j ∈ C, loss u (g k) ≤ loss u (g j)

lemma isGenVoronoiPartition_def [DecidableEq U] (loss : U → G → ℝ) (g : κ → G) (S : Finset U)
    (C : Finset κ) (P : κ → Finset U) :
    IsGenVoronoiPartition loss g S C P =
      (IsClusterPartition S C P ∧ ∀ k ∈ C, ∀ u ∈ P k, ∀ j ∈ C, loss u (g k) ≤ loss u (g j)) := rfl

@[simp, grind =]
lemma isGenVoronoiPartition_iff [DecidableEq U] (loss : U → G → ℝ) (g : κ → G) (S : Finset U)
    (C : Finset κ) (P : κ → Finset U) :
    IsGenVoronoiPartition loss g S C P ↔
      IsClusterPartition S C P ∧ ∀ k ∈ C, ∀ u ∈ P k, ∀ j ∈ C, loss u (g k) ≤ loss u (g j) :=
  Iff.rfl

/-- Predicate asserting that `V : κ → Set U` is a disjoint generalized Voronoi tessellation
covering `U`. -/
def IsGenVoronoiSetPartition (loss : U → G → ℝ) (g : κ → G) (V : κ → Set U) : Prop :=
  (⋃ k : κ, V k = Set.univ) ∧ Pairwise (fun k₁ k₂ ↦ Disjoint (V k₁) (V k₂)) ∧
    ∀ k : κ, ∀ u ∈ V k, IsInGenVoronoiCell loss g k u

lemma isGenVoronoiSetPartition_def (loss : U → G → ℝ) (g : κ → G) (V : κ → Set U) :
    IsGenVoronoiSetPartition loss g V =
      ((⋃ k : κ, V k = Set.univ) ∧ Pairwise (fun k₁ k₂ ↦ Disjoint (V k₁) (V k₂)) ∧
        ∀ k : κ, ∀ u ∈ V k, IsInGenVoronoiCell loss g k u) := rfl

@[simp, grind =]
lemma isGenVoronoiSetPartition_iff (loss : U → G → ℝ) (g : κ → G) (V : κ → Set U) :
    IsGenVoronoiSetPartition loss g V ↔
      (⋃ k : κ, V k = Set.univ) ∧ Pairwise (fun k₁ k₂ ↦ Disjoint (V k₁) (V k₂)) ∧
        ∀ k : κ, ∀ u ∈ V k, IsInGenVoronoiCell loss g k u := Iff.rfl

/-- Predicate asserting that every indexed sample point `u i` is assigned by `c i` to a
minimizing generator in `g : κ → G`. -/
def IsGenVoronoiAssignment (loss : U → G → ℝ) (g : κ → G) (u : ι → U) (c : ι → κ) : Prop :=
  ∀ i : ι, IsInGenVoronoiCell loss g (c i) (u i)

lemma isGenVoronoiAssignment_def (loss : U → G → ℝ) (g : κ → G) (u : ι → U) (c : ι → κ) :
    IsGenVoronoiAssignment loss g u c = (∀ i : ι, IsInGenVoronoiCell loss g (c i) (u i)) := rfl

@[simp, grind =]
lemma isGenVoronoiAssignment_iff (loss : U → G → ℝ) (g : κ → G) (u : ι → U) (c : ι → κ) :
    IsGenVoronoiAssignment loss g u c ↔ ∀ i : ι, IsInGenVoronoiCell loss g (c i) (u i) := Iff.rfl

section CanonicalAssign
variable {K : ℕ} [NeZero K]

/-- Canonical tie-breaking nearest-generator assignment on `Fin K` (`[NeZero K]`): selects the
minimum index `k : Fin K` attaining the infimal dissimilarity `loss u (g k)`. -/
noncomputable def genVoronoiAssign (loss : U → G → ℝ) (g : Fin K → G) (u : U) : Fin K := by
  classical
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ loss u (g k))
  have hne : (Finset.univ.filter fun k : Fin K ↦ loss u (g k) = m).Nonempty := by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin K ↦ loss u (g k))
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  exact (Finset.univ.filter fun k : Fin K ↦ loss u (g k) = m).min' hne

/-- The canonical tie-breaking assignment `genVoronoiAssign` attains the finite infimum of
`loss u (g k)` over `Fin K`. -/
theorem loss_genVoronoiAssign_eq_inf' (loss : U → G → ℝ) (g : Fin K → G) (u : U) :
    loss u (g (genVoronoiAssign loss g u)) =
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ loss u (g k)) := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦
    loss u (g k) = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ loss u (g j))
  have hmem : genVoronoiAssign loss g u ∈ s := by unfold genVoronoiAssign; exact Finset.min'_mem s _
  exact (Finset.mem_filter.mp hmem).2

/-- Every point `u : U` belongs to the generalized Voronoi cell of `genVoronoiAssign loss g u`. -/
theorem isInGenVoronoiCell_genVoronoiAssign (loss : U → G → ℝ) (g : Fin K → G) (u : U) :
    IsInGenVoronoiCell loss g (genVoronoiAssign loss g u) u :=
  (isInGenVoronoiCell_iff_eq_inf' loss g (genVoronoiAssign loss g u) u).mpr
    (loss_genVoronoiAssign_eq_inf' loss g u)

/-- Tie-breaking minimality: `genVoronoiAssign loss g u` is the smallest index among all
generalized Voronoi cells containing `u`. -/
theorem genVoronoiAssign_le_of_isInGenVoronoiCell (loss : U → G → ℝ) (g : Fin K → G) {k : Fin K}
    {u : U} (hk : IsInGenVoronoiCell loss g k u) :
    genVoronoiAssign loss g u ≤ k := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦
    loss u (g j) = Finset.univ.inf' Finset.univ_nonempty (fun l : Fin K ↦ loss u (g l))
  have hmem : k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (isInGenVoronoiCell_iff_eq_inf' loss g k u).mp hk⟩
  unfold genVoronoiAssign
  exact Finset.min'_le s k hmem

/-- Exact characterization of `genVoronoiAssign`: `genVoronoiAssign loss g u = k` iff `u` lies in
the `k`-th generalized Voronoi cell and no strictly smaller index `j < k` attains the same loss. -/
theorem genVoronoiAssign_eq_iff (loss : U → G → ℝ) (g : Fin K → G) (k : Fin K) (u : U) :
    genVoronoiAssign loss g u = k ↔
      IsInGenVoronoiCell loss g k u ∧ ∀ j : Fin K, j < k → loss u (g k) < loss u (g j) := by
  constructor
  · rintro rfl
    refine ⟨isInGenVoronoiCell_genVoronoiAssign loss g u, fun j hj ↦ ?_⟩
    refine lt_of_le_of_ne (isInGenVoronoiCell_genVoronoiAssign loss g u j) fun heq ↦ ?_
    have hjcell : IsInGenVoronoiCell loss g j u := fun l ↦
      heq.symm.trans_le (isInGenVoronoiCell_genVoronoiAssign loss g u l)
    exact not_le_of_gt hj (genVoronoiAssign_le_of_isInGenVoronoiCell loss g hjcell)
  · rintro ⟨hk, hlt⟩
    refine le_antisymm (genVoronoiAssign_le_of_isInGenVoronoiCell loss g hk) ?_
    by_contra hnot
    have h1 := hlt (genVoronoiAssign loss g u) (lt_of_not_ge hnot)
    have h2 := isInGenVoronoiCell_genVoronoiAssign loss g u k
    linarith

/-- If `k : Fin K` strictly minimizes `loss u (g ·)` over all other indices, then
`genVoronoiAssign loss g u = k`. -/
theorem genVoronoiAssign_eq_of_strict (loss : U → G → ℝ) (g : Fin K → G) {k : Fin K} {u : U}
    (hstrict : ∀ j : Fin K, j ≠ k → loss u (g k) < loss u (g j)) :
    genVoronoiAssign loss g u = k :=
  (genVoronoiAssign_eq_iff loss g k u).mpr
    ⟨(isInGenVoronoiCell_iff_forall_ne loss g k u).mpr fun j hne ↦ le_of_lt (hstrict j hne),
      fun j hj ↦ hstrict j (ne_of_lt hj)⟩

/-- Composing `genVoronoiAssign loss g` with any sample family `u : ι → U` produces a valid
generalized Voronoi assignment. -/
theorem isGenVoronoiAssignment_comp_genVoronoiAssign (loss : U → G → ℝ) (g : Fin K → G)
    (u : ι → U) :
    IsGenVoronoiAssignment loss g u (genVoronoiAssign loss g ∘ u) :=
  fun i ↦ isInGenVoronoiCell_genVoronoiAssign loss g (u i)

/-- The fibers of `genVoronoiAssign loss g` form a disjoint generalized Voronoi tessellation of
`U`. -/
theorem isGenVoronoiSetPartition_preimage_genVoronoiAssign (loss : U → G → ℝ) (g : Fin K → G) :
    IsGenVoronoiSetPartition loss g (fun k ↦ genVoronoiAssign loss g ⁻¹' {k}) := by
  refine ⟨?_, fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂), ?_⟩
  · ext u
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨genVoronoiAssign loss g u, rfl⟩
  · intro k u hu
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hu
    rw [← hu]; exact isInGenVoronoiCell_genVoronoiAssign loss g u

/-- Restricting `genVoronoiAssign loss g` to any finite set `S : Finset U` via `voronoiCluster`
yields a generalized Voronoi partition of `S`. -/
theorem isGenVoronoiPartition_voronoiCluster_genVoronoiAssign [DecidableEq U] (loss : U → G → ℝ)
    (g : Fin K → G) (S : Finset U) :
    IsGenVoronoiPartition loss g S Finset.univ (voronoiCluster S (genVoronoiAssign loss g)) := by
  refine ⟨isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _, fun k _ u hu j _ ↦ ?_⟩
  rw [← ((mem_voronoiCluster_iff S (genVoronoiAssign loss g) k u).mp hu).2]
  exact isInGenVoronoiCell_genVoronoiAssign loss g u j
end CanonicalAssign
end GenVoronoi

/-! ### Section 3: Generalized Centroids, gCVT Fixed Points, and Lloyd Alternating Minimization -/

section GenCVTAndLloyd
variable {U G ι κ : Type*}

/-- Empirical generalized cluster loss $\sum_{u \in s} \mathrm{loss}(u, g)$ over `s : Finset U`. -/
def genClusterLoss (loss : U → G → ℝ) (s : Finset U) (g : G) : ℝ := ∑ u ∈ s, loss u g

lemma genClusterLoss_def (loss : U → G → ℝ) (s : Finset U) :
    genClusterLoss loss s = fun g ↦ ∑ u ∈ s, loss u g := rfl

@[simp, grind =]
lemma genClusterLoss_apply (loss : U → G → ℝ) (s : Finset U) (g : G) :
    genClusterLoss loss s g = ∑ u ∈ s, loss u g := rfl

lemma genClusterLoss_empty (loss : U → G → ℝ) (g : G) : genClusterLoss loss (∅ : Finset U) g = 0 :=
  by simp

lemma genClusterLoss_nonneg {loss : U → G → ℝ} {s : Finset U} {g : G}
    (hnn : ∀ u ∈ s, 0 ≤ loss u g) : 0 ≤ genClusterLoss loss s g := Finset.sum_nonneg hnn

/-- Indexed generalized cluster loss $\sum_{i \in s} \mathrm{loss}(u_i, g)$ over `s : Finset ι`. -/
def indexedGenClusterLoss (loss : U → G → ℝ) (u : ι → U) (s : Finset ι) (g : G) : ℝ :=
  ∑ i ∈ s, loss (u i) g

lemma indexedGenClusterLoss_def (loss : U → G → ℝ) (u : ι → U) (s : Finset ι) :
    indexedGenClusterLoss loss u s = fun g ↦ ∑ i ∈ s, loss (u i) g := rfl

@[simp, grind =]
lemma indexedGenClusterLoss_apply (loss : U → G → ℝ) (u : ι → U) (s : Finset ι) (g : G) :
    indexedGenClusterLoss loss u s g = ∑ i ∈ s, loss (u i) g := rfl

lemma indexedGenClusterLoss_empty (loss : U → G → ℝ) (u : ι → U) (g : G) :
    indexedGenClusterLoss loss u (∅ : Finset ι) g = 0 := by simp

lemma indexedGenClusterLoss_nonneg {loss : U → G → ℝ} {u : ι → U} {s : Finset ι} {g : G}
    (hnn : ∀ i ∈ s, 0 ≤ loss (u i) g) : 0 ≤ indexedGenClusterLoss loss u s g :=
  Finset.sum_nonneg hnn

/-- Specialization bridge: under squared norm loss, `indexedGenClusterLoss` equals `clusterWCSS`. -/
lemma indexedGenClusterLoss_norm_sq_eq_clusterWCSS {E : Type*} [NormedAddCommGroup E] (x : ι → E)
    (s : Finset ι) (μ : E) :
    indexedGenClusterLoss (fun a b ↦ ‖a - b‖ ^ 2) x s μ = clusterWCSS s x μ := by
  rw [indexedGenClusterLoss_apply, clusterWCSS_apply]

/-- Total generalized CVT energy $\sum_{k \in C} \sum_{u \in P(k)} \mathrm{loss}(u, g_k)$. -/
def genCVTEnergy (loss : U → G → ℝ) (C : Finset κ) (P : κ → Finset U) (g : κ → G) : ℝ :=
  ∑ k ∈ C, genClusterLoss loss (P k) (g k)

lemma genCVTEnergy_def (loss : U → G → ℝ) (C : Finset κ) (P : κ → Finset U) :
    genCVTEnergy loss C P = fun g ↦ ∑ k ∈ C, genClusterLoss loss (P k) (g k) := rfl

@[simp, grind =]
lemma genCVTEnergy_apply (loss : U → G → ℝ) (C : Finset κ) (P : κ → Finset U) (g : κ → G) :
    genCVTEnergy loss C P g = ∑ k ∈ C, genClusterLoss loss (P k) (g k) := rfl

/-- Single-cluster reduction of `ProbabilityTheory.genCVTEnergy` on `Fin 1`. -/
theorem genCVTEnergy_fin_one (loss : U → G → ℝ) (P : Fin 1 → Finset U) (g : Fin 1 → G) :
    genCVTEnergy loss Finset.univ P g = genClusterLoss loss (P 0) (g 0) := by
  simp [genCVTEnergy_apply]

/-- Total indexed generalized CVT energy
$\sum_{k \in \kappa} \sum_{i : c(i) = k} \mathrm{loss}(u_i, g_k)$. -/
def indexedGenCVTEnergy [Fintype ι] [Fintype κ] [DecidableEq κ] (loss : U → G → ℝ) (u : ι → U)
    (c : ι → κ) (g : κ → G) : ℝ :=
  ∑ k : κ, indexedGenClusterLoss loss u (clusterFiber c k) (g k)

lemma indexedGenCVTEnergy_def [Fintype ι] [Fintype κ] [DecidableEq κ] (loss : U → G → ℝ)
    (u : ι → U) (c : ι → κ) :
    indexedGenCVTEnergy loss u c =
      fun g ↦ ∑ k : κ, indexedGenClusterLoss loss u (clusterFiber c k) (g k) := rfl

@[simp, grind =]
lemma indexedGenCVTEnergy_apply [Fintype ι] [Fintype κ] [DecidableEq κ] (loss : U → G → ℝ)
    (u : ι → U) (c : ι → κ) (g : κ → G) :
    indexedGenCVTEnergy loss u c g =
      ∑ k : κ, indexedGenClusterLoss loss u (clusterFiber c k) (g k) := rfl

/-- Assignment-sum identity: `indexedGenCVTEnergy` equals $\sum_{i \in \iota} \mathrm{loss}(u_i,
g_{c(i)})$. -/
theorem indexedGenCVTEnergy_eq_sum_assign [Fintype ι] [Fintype κ] [DecidableEq κ]
    (loss : U → G → ℝ) (u : ι → U) (c : ι → κ) (g : κ → G) :
    indexedGenCVTEnergy loss u c g = ∑ i : ι, loss (u i) (g (c i)) := by
  rw [indexedGenCVTEnergy_apply, ← sum_clusterFiber c (fun i ↦ loss (u i) (g (c i)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [indexedGenClusterLoss_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(mem_clusterFiber_iff c k i).mp hi]

/-- Single-cluster reduction of `ProbabilityTheory.indexedGenCVTEnergy` on `Fin 1`. -/
theorem indexedGenCVTEnergy_fin_one [Fintype ι] (loss : U → G → ℝ) (u : ι → U) (c : ι → Fin 1)
    (g : Fin 1 → G) :
    indexedGenCVTEnergy loss u c g = ∑ i : ι, loss (u i) (g 0) := by
  rw [indexedGenCVTEnergy_eq_sum_assign]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.eq_zero (c i)]

/-- Predicate asserting that `g` is a generalized centroid of `s : Finset U` within `A : Set G`. -/
def IsGenCentroid (loss : U → G → ℝ) (A : Set G) (s : Finset U) (g : G) : Prop :=
  g ∈ A ∧ ∀ g' ∈ A, genClusterLoss loss s g ≤ genClusterLoss loss s g'

lemma isGenCentroid_def (loss : U → G → ℝ) (A : Set G) (s : Finset U) (g : G) :
    IsGenCentroid loss A s g =
      (g ∈ A ∧ ∀ g' ∈ A, genClusterLoss loss s g ≤ genClusterLoss loss s g') := rfl

@[simp, grind =]
lemma isGenCentroid_iff (loss : U → G → ℝ) (A : Set G) (s : Finset U) (g : G) :
    IsGenCentroid loss A s g ↔
      g ∈ A ∧ ∀ g' ∈ A, genClusterLoss loss s g ≤ genClusterLoss loss s g' := Iff.rfl

/-- Predicate asserting that `g` is an indexed generalized centroid of `s : Finset ι` for sample
`u : ι → U` within `A : Set G`. -/
def IsIndexedGenCentroid (loss : U → G → ℝ) (u : ι → U) (A : Set G) (s : Finset ι) (g : G) :
    Prop :=
  g ∈ A ∧ ∀ g' ∈ A, indexedGenClusterLoss loss u s g ≤ indexedGenClusterLoss loss u s g'

lemma isIndexedGenCentroid_def (loss : U → G → ℝ) (u : ι → U) (A : Set G) (s : Finset ι) (g : G) :
    IsIndexedGenCentroid loss u A s g =
      (g ∈ A ∧ ∀ g' ∈ A, indexedGenClusterLoss loss u s g ≤ indexedGenClusterLoss loss u s g') :=
  rfl

@[simp, grind =]
lemma isIndexedGenCentroid_iff (loss : U → G → ℝ) (u : ι → U) (A : Set G) (s : Finset ι) (g : G) :
    IsIndexedGenCentroid loss u A s g ↔
      g ∈ A ∧ ∀ g' ∈ A, indexedGenClusterLoss loss u s g ≤ indexedGenClusterLoss loss u s g' :=
  Iff.rfl

/-- Predicate asserting that `(P, g)` is a finite-set generalized centroidal Voronoi tessellation
(gCVT) of `S : Finset U` over labels `C : Finset κ` with admissible generator sets `A`. -/
def IsGenCVT [DecidableEq U] (loss : U → G → ℝ) (S : Finset U) (C : Finset κ) (P : κ → Finset U)
    (A : κ → Set G) (g : κ → G) : Prop :=
  IsGenVoronoiPartition loss g S C P ∧ ∀ k ∈ C, IsGenCentroid loss (A k) (P k) (g k)

lemma isGenCVT_def [DecidableEq U] (loss : U → G → ℝ) (S : Finset U) (C : Finset κ)
    (P : κ → Finset U) (A : κ → Set G) (g : κ → G) :
    IsGenCVT loss S C P A g =
      (IsGenVoronoiPartition loss g S C P ∧ ∀ k ∈ C, IsGenCentroid loss (A k) (P k) (g k)) := rfl

@[simp, grind =]
lemma isGenCVT_iff [DecidableEq U] (loss : U → G → ℝ) (S : Finset U) (C : Finset κ)
    (P : κ → Finset U) (A : κ → Set G) (g : κ → G) :
    IsGenCVT loss S C P A g ↔
      IsGenVoronoiPartition loss g S C P ∧ ∀ k ∈ C, IsGenCentroid loss (A k) (P k) (g k) := Iff.rfl

/-- Predicate asserting that `(c, g)` is an indexed generalized centroidal Voronoi tessellation
(gCVT) of `u : ι → U` with admissible generator sets `A : κ → Set G`. -/
def IsIndexedGenCVT [Fintype ι] [DecidableEq κ] (loss : U → G → ℝ) (u : ι → U) (A : κ → Set G)
    (c : ι → κ) (g : κ → G) : Prop :=
  IsGenVoronoiAssignment loss g u c ∧
    ∀ k : κ, IsIndexedGenCentroid loss u (A k) (clusterFiber c k) (g k)

lemma isIndexedGenCVT_def [Fintype ι] [DecidableEq κ] (loss : U → G → ℝ) (u : ι → U)
    (A : κ → Set G) (c : ι → κ) (g : κ → G) :
    IsIndexedGenCVT loss u A c g =
      (IsGenVoronoiAssignment loss g u c ∧
        ∀ k : κ, IsIndexedGenCentroid loss u (A k) (clusterFiber c k) (g k)) := rfl

@[simp, grind =]
lemma isIndexedGenCVT_iff [Fintype ι] [DecidableEq κ] (loss : U → G → ℝ) (u : ι → U)
    (A : κ → Set G) (c : ι → κ) (g : κ → G) :
    IsIndexedGenCVT loss u A c g ↔
      IsGenVoronoiAssignment loss g u c ∧
        ∀ k : κ, IsIndexedGenCentroid loss u (A k) (clusterFiber c k) (g k) := Iff.rfl

/-- **Voronoi reassignment descent (indexed)**: replacing any assignment `c` by a generalized
Voronoi assignment `c'` for fixed generators `g` does not increase `indexedGenCVTEnergy`. -/
theorem indexedGenCVTEnergy_voronoi_le [Fintype ι] [Fintype κ] [DecidableEq κ] {loss : U → G → ℝ}
    {u : ι → U} {c c' : ι → κ} {g : κ → G} (hc' : IsGenVoronoiAssignment loss g u c') :
    indexedGenCVTEnergy loss u c' g ≤ indexedGenCVTEnergy loss u c g := by
  rw [indexedGenCVTEnergy_eq_sum_assign, indexedGenCVTEnergy_eq_sum_assign]
  exact Finset.sum_le_sum fun i _ ↦ hc' i (c i)

/-- **Voronoi reassignment descent (finite-set)**: reassigning `S : Finset U` via a nearest-
generator map `a : U → κ` does not increase `genCVTEnergy` relative to any cluster partition `P`. -/
theorem genCVTEnergy_voronoi_le [DecidableEq U] [DecidableEq κ] {loss : U → G → ℝ} {S : Finset U}
    {C : Finset κ} {P : κ → Finset U} {a : U → κ} {g : κ → G} (hP : IsClusterPartition S C P)
    (ha : ∀ u ∈ S, a u ∈ C) (hvor : ∀ u ∈ S, ∀ k ∈ C, loss u (g (a u)) ≤ loss u (g k)) :
    genCVTEnergy loss C (voronoiCluster S a) g ≤ genCVTEnergy loss C P g := by
  have hV := isClusterPartition_voronoiCluster ha
  have hlhs : genCVTEnergy loss C (voronoiCluster S a) g = ∑ u ∈ S, loss u (g (a u)) :=
    calc genCVTEnergy loss C (voronoiCluster S a) g
        = ∑ k ∈ C, ∑ u ∈ voronoiCluster S a k, loss u (g k) := by
          simp [genCVTEnergy_apply, genClusterLoss_apply]
      _ = ∑ k ∈ C, ∑ u ∈ voronoiCluster S a k, loss u (g (a u)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u hu ↦ by
            rw [((mem_voronoiCluster_iff S a k u).mp hu).2]
      _ = ∑ u ∈ S, loss u (g (a u)) := (hV.sum_biUnion _).symm
  rw [hlhs, hP.sum_biUnion (fun u ↦ loss u (g (a u))), genCVTEnergy_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [genClusterLoss_apply]
  exact Finset.sum_le_sum fun u hu ↦ hvor u (hP.subset hk hu) k hk

/-- **Centroid update descent (indexed)**: replacing admissible generators `g` by generalized
centroids `g'` on each cluster fiber does not increase `indexedGenCVTEnergy`. -/
theorem indexedGenCVTEnergy_centroid_le [Fintype ι] [Fintype κ] [DecidableEq κ] {loss : U → G → ℝ}
    {u : ι → U} {A : κ → Set G} {c : ι → κ} {g g' : κ → G} (hg : ∀ k : κ, g k ∈ A k)
    (hg' : ∀ k : κ, IsIndexedGenCentroid loss u (A k) (clusterFiber c k) (g' k)) :
    indexedGenCVTEnergy loss u c g' ≤ indexedGenCVTEnergy loss u c g := by
  simp only [indexedGenCVTEnergy_apply]
  exact Finset.sum_le_sum fun k _ ↦ (hg' k).2 (g k) (hg k)

/-- **Centroid update descent (finite-set)**: replacing admissible generators `g` by generalized
centroids `g'` on each cluster `P k` (`k ∈ C`) does not increase `genCVTEnergy`. -/
theorem genCVTEnergy_centroid_le {loss : U → G → ℝ} {C : Finset κ} {P : κ → Finset U}
    {A : κ → Set G} {g g' : κ → G} (hg : ∀ k ∈ C, g k ∈ A k)
    (hg' : ∀ k ∈ C, IsGenCentroid loss (A k) (P k) (g' k)) :
    genCVTEnergy loss C P g' ≤ genCVTEnergy loss C P g := by
  simp only [genCVTEnergy_apply]
  exact Finset.sum_le_sum fun k hk ↦ (hg' k hk).2 (g k) (hg k hk)

/-- **Generalized Lloyd one-step descent (indexed)**: alternating a generalized Voronoi assignment
update `c ↦ c'` with a generalized centroid update `g ↦ g'` monotonically decreases
`indexedGenCVTEnergy`. -/
theorem indexedGenCVTEnergy_lloydStep_le [Fintype ι] [Fintype κ] [DecidableEq κ] {loss : U → G → ℝ}
    {u : ι → U} {A : κ → Set G} {c c' : ι → κ} {g g' : κ → G} (hg : ∀ k : κ, g k ∈ A k)
    (hc' : IsGenVoronoiAssignment loss g u c')
    (hg' : ∀ k : κ, IsIndexedGenCentroid loss u (A k) (clusterFiber c' k) (g' k)) :
    indexedGenCVTEnergy loss u c' g' ≤ indexedGenCVTEnergy loss u c g :=
  (indexedGenCVTEnergy_centroid_le hg hg').trans (indexedGenCVTEnergy_voronoi_le hc')

/-- **Generalized Lloyd one-step descent (finite-set)**: alternating Voronoi reassignment with
generalized centroid updates monotonically decreases `genCVTEnergy`. -/
theorem genCVTEnergy_lloydStep_le [DecidableEq U] [DecidableEq κ] {loss : U → G → ℝ} {S : Finset U}
    {C : Finset κ} {P : κ → Finset U} {A : κ → Set G} {a : U → κ} {g g' : κ → G}
    (hP : IsClusterPartition S C P) (ha : ∀ u ∈ S, a u ∈ C)
    (hvor : ∀ u ∈ S, ∀ k ∈ C, loss u (g (a u)) ≤ loss u (g k)) (hg : ∀ k ∈ C, g k ∈ A k)
    (hg' : ∀ k ∈ C, IsGenCentroid loss (A k) (voronoiCluster S a k) (g' k)) :
    genCVTEnergy loss C (voronoiCluster S a) g' ≤ genCVTEnergy loss C P g :=
  (genCVTEnergy_centroid_le hg hg').trans (genCVTEnergy_voronoi_le hP ha hvor)

section LloydIterate
variable [Fintype ι] {K : ℕ} [NeZero K]

/-- One iteration of the generalized Lloyd alternating-minimization operator on `(c, g)`: first
reassign every point via `genVoronoiAssign loss g ∘ u`, then update each cluster generator via `φ`.
-/
noncomputable def lloydGenStep (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) : (ι → Fin K) × (Fin K → G) :=
  let c' : ι → Fin K := genVoronoiAssign loss state.2 ∘ u
  (c', fun k ↦ φ k (clusterFiber c' k))

lemma lloydGenStep_def (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) :
    lloydGenStep loss u φ state =
      (genVoronoiAssign loss state.2 ∘ u,
        fun k ↦ φ k (clusterFiber (genVoronoiAssign loss state.2 ∘ u) k)) := rfl

@[simp, grind =]
lemma lloydGenStep_fst (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) :
    (lloydGenStep loss u φ state).1 = genVoronoiAssign loss state.2 ∘ u := rfl

@[simp, grind =]
lemma lloydGenStep_snd (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) (k : Fin K) :
    (lloydGenStep loss u φ state).2 k =
      φ k (clusterFiber (genVoronoiAssign loss state.2 ∘ u) k) := rfl

/-- One application of `lloydGenStep` does not increase `indexedGenCVTEnergy` whenever `state.2` is
admissible and `φ` selects generalized centroids. -/
theorem indexedGenCVTEnergy_lloydGenStep_le {loss : U → G → ℝ} {u : ι → U} {A : Fin K → Set G}
    {φ : Fin K → Finset ι → G} {state : (ι → Fin K) × (Fin K → G)}
    (hg : ∀ k : Fin K, state.2 k ∈ A k)
    (hcent : ∀ (k : Fin K) (s : Finset ι), IsIndexedGenCentroid loss u (A k) s (φ k s)) :
    indexedGenCVTEnergy loss u (lloydGenStep loss u φ state).1 (lloydGenStep loss u φ state).2 ≤
      indexedGenCVTEnergy loss u state.1 state.2 :=
  indexedGenCVTEnergy_lloydStep_le hg
    (isGenVoronoiAssignment_comp_genVoronoiAssign loss state.2 u)
    (fun k ↦ hcent k (clusterFiber (genVoronoiAssign loss state.2 ∘ u) k))

/-- **Antitone Lloyd iteration**: iterating `lloydGenStep` from an admissible initial generator
tuple produces a monotonically nonincreasing sequence of `indexedGenCVTEnergy` values. -/
theorem antitone_indexedGenCVTEnergy_iterate {loss : U → G → ℝ} {u : ι → U} {A : Fin K → Set G}
    {φ : Fin K → Finset ι → G} {state : (ι → Fin K) × (Fin K → G)}
    (hg : ∀ k : Fin K, state.2 k ∈ A k)
    (hcent : ∀ (k : Fin K) (s : Finset ι), IsIndexedGenCentroid loss u (A k) s (φ k s)) :
    Antitone fun n : ℕ ↦
      indexedGenCVTEnergy loss u ((lloydGenStep loss u φ)^[n] state).1
        ((lloydGenStep loss u φ)^[n] state).2 := by
  have hadm : ∀ n : ℕ, ∀ k : Fin K, ((lloydGenStep loss u φ)^[n] state).2 k ∈ A k := fun n ↦ by
    induction n with
    | zero => simpa using hg
    | succ n _ => intro k; rw [Function.iterate_succ_apply', lloydGenStep_snd]; exact (hcent k _).1
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact indexedGenCVTEnergy_lloydGenStep_le (hadm n) hcent

/-- Stopping criterion for generalized Lloyd iteration: `state` is a fixed point of
`lloydGenStep`. -/
def IsGenCVTStopped (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) : Prop :=
  lloydGenStep loss u φ state = state

lemma isGenCVTStopped_def (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) :
    IsGenCVTStopped loss u φ state = (lloydGenStep loss u φ state = state) := rfl

@[simp, grind =]
lemma isGenCVTStopped_iff (loss : U → G → ℝ) (u : ι → U) (φ : Fin K → Finset ι → G)
    (state : (ι → Fin K) × (Fin K → G)) :
    IsGenCVTStopped loss u φ state ↔ lloydGenStep loss u φ state = state := Iff.rfl

/-- Any stopped state `IsGenCVTStopped` of `lloydGenStep` with a valid centroid oracle is an
indexed generalized centroidal Voronoi tessellation (`IsIndexedGenCVT`). -/
theorem isIndexedGenCVT_of_isGenCVTStopped {loss : U → G → ℝ} {u : ι → U} {A : Fin K → Set G}
    {φ : Fin K → Finset ι → G} {state : (ι → Fin K) × (Fin K → G)}
    (hstop : IsGenCVTStopped loss u φ state)
    (hcent : ∀ (k : Fin K) (s : Finset ι), IsIndexedGenCentroid loss u (A k) s (φ k s)) :
    IsIndexedGenCVT loss u A state.1 state.2 := by
  have h1 : genVoronoiAssign loss state.2 ∘ u = state.1 := by
    simpa only [lloydGenStep_fst] using congrArg Prod.fst hstop
  refine ⟨h1 ▸ isGenVoronoiAssignment_comp_genVoronoiAssign loss state.2 u, fun k ↦ ?_⟩
  have h2 : φ k (clusterFiber (genVoronoiAssign loss state.2 ∘ u) k) = state.2 k := by
    simpa only [lloydGenStep_snd] using congrFun (congrArg Prod.snd hstop) k
  rw [h1] at h2; rw [← h2]; exact hcent k (clusterFiber state.1 k)
end LloydIterate
end GenCVTAndLloyd

/-! ### Section 4: Measure-Theoretic Continuous gCVT and Min–Expectation Interchange -/

section ContinuousAndMinExpectation
open MeasureTheory
variable {U G ι κ : Type*}

section ContinuousCVT
variable [MeasurableSpace U]

/-- Population / measure-theoretic expected cluster loss $\int_C \mathrm{loss}(u, g)\, d\mu(u)$
over a region `C : Set U`. Under Bochner integration, evaluates to `0` when `u ↦ loss u g` is not
integrable on `C`. -/
noncomputable def expectedClusterLoss (μ : Measure U) (loss : U → G → ℝ) (C : Set U) (g : G) : ℝ :=
  ∫ u in C, loss u g ∂μ

lemma expectedClusterLoss_def (μ : Measure U) (loss : U → G → ℝ) (C : Set U) :
    expectedClusterLoss μ loss C = fun g ↦ ∫ u in C, loss u g ∂μ := rfl

@[simp, grind =]
lemma expectedClusterLoss_apply (μ : Measure U) (loss : U → G → ℝ) (C : Set U) (g : G) :
    expectedClusterLoss μ loss C g = ∫ u in C, loss u g ∂μ := rfl

lemma expectedClusterLoss_empty (μ : Measure U) (loss : U → G → ℝ) (g : G) :
    expectedClusterLoss μ loss (∅ : Set U) g = 0 := by simp [expectedClusterLoss_apply]

lemma expectedClusterLoss_nonneg {μ : Measure U} {loss : U → G → ℝ} {C : Set U} {g : G}
    (hC : MeasurableSet C) (hnn : ∀ u ∈ C, 0 ≤ loss u g) : 0 ≤ expectedClusterLoss μ loss C g :=
  setIntegral_nonneg hC hnn

/-- Predicate asserting that `g` minimizes `expectedClusterLoss μ loss C` over `A`. -/
def IsExpectedGenCentroid (μ : Measure U) (loss : U → G → ℝ) (A : Set G) (C : Set U) (g : G) :
    Prop :=
  g ∈ A ∧ ∀ g' ∈ A, expectedClusterLoss μ loss C g ≤ expectedClusterLoss μ loss C g'

lemma isExpectedGenCentroid_def (μ : Measure U) (loss : U → G → ℝ) (A : Set G) (C : Set U) (g : G) :
    IsExpectedGenCentroid μ loss A C g =
      (g ∈ A ∧ ∀ g' ∈ A, expectedClusterLoss μ loss C g ≤ expectedClusterLoss μ loss C g') := rfl

@[simp, grind =]
lemma isExpectedGenCentroid_iff (μ : Measure U) (loss : U → G → ℝ) (A : Set G) (C : Set U) (g : G) :
    IsExpectedGenCentroid μ loss A C g ↔
      g ∈ A ∧ ∀ g' ∈ A, expectedClusterLoss μ loss C g ≤ expectedClusterLoss μ loss C g' := Iff.rfl

/-- Predicate asserting that `(V, g)` is a continuous measure-theoretic generalized centroidal
Voronoi tessellation with respect to `μ` and admissible generator sets `A`. -/
def IsContinuousGenCVT (μ : Measure U) (loss : U → G → ℝ) (A : κ → Set G) (V : κ → Set U)
    (g : κ → G) : Prop :=
  IsGenVoronoiSetPartition loss g V ∧ ∀ k : κ, IsExpectedGenCentroid μ loss (A k) (V k) (g k)

lemma isContinuousGenCVT_def (μ : Measure U) (loss : U → G → ℝ) (A : κ → Set G) (V : κ → Set U)
    (g : κ → G) :
    IsContinuousGenCVT μ loss A V g =
      (IsGenVoronoiSetPartition loss g V ∧
        ∀ k : κ, IsExpectedGenCentroid μ loss (A k) (V k) (g k)) := rfl

@[simp, grind =]
lemma isContinuousGenCVT_iff (μ : Measure U) (loss : U → G → ℝ) (A : κ → Set G) (V : κ → Set U)
    (g : κ → G) :
    IsContinuousGenCVT μ loss A V g ↔
      IsGenVoronoiSetPartition loss g V ∧
        ∀ k : κ, IsExpectedGenCentroid μ loss (A k) (V k) (g k) := Iff.rfl

/-- Total continuous gCVT energy $\sum_{k \in \kappa} \int_{V_k} \mathrm{loss}(u, g_k)\, d\mu(u)$
over a finite generator index type `κ`. -/
noncomputable def continuousGenCVTEnergy [Fintype κ] (μ : Measure U) (loss : U → G → ℝ)
    (V : κ → Set U) (g : κ → G) : ℝ :=
  ∑ k : κ, expectedClusterLoss μ loss (V k) (g k)

lemma continuousGenCVTEnergy_def [Fintype κ] (μ : Measure U) (loss : U → G → ℝ) (V : κ → Set U) :
    continuousGenCVTEnergy μ loss V = fun g ↦ ∑ k : κ, expectedClusterLoss μ loss (V k) (g k) := rfl

@[simp, grind =]
lemma continuousGenCVTEnergy_apply [Fintype κ] (μ : Measure U) (loss : U → G → ℝ) (V : κ → Set U)
    (g : κ → G) :
    continuousGenCVTEnergy μ loss V g = ∑ k : κ, expectedClusterLoss μ loss (V k) (g k) := rfl

/-- **Centroid update descent (continuous)**: replacing admissible generators `g` by expected
generalized centroids `g'` on each region `V k` does not increase `continuousGenCVTEnergy`. -/
theorem continuousGenCVTEnergy_centroid_le [Fintype κ] {μ : Measure U} {loss : U → G → ℝ}
    {A : κ → Set G} {V : κ → Set U} {g g' : κ → G} (hg : ∀ k : κ, g k ∈ A k)
    (hg' : ∀ k : κ, IsExpectedGenCentroid μ loss (A k) (V k) (g' k)) :
    continuousGenCVTEnergy μ loss V g' ≤ continuousGenCVTEnergy μ loss V g := by
  simp only [continuousGenCVTEnergy_apply]
  exact Finset.sum_le_sum fun k _ ↦ (hg' k).2 (g k) (hg k)

/-- Integrability of the pointwise finite infimum `u ↦ S.inf' hS (fun g ↦ loss u g)` when each
`u ↦ loss u g` (`g ∈ S`) is Bochner integrable. -/
theorem integrable_finset_inf' {μ : Measure U} {S : Finset G} (hS : S.Nonempty)
    {loss : U → G → ℝ} (hint : ∀ g ∈ S, Integrable (fun u ↦ loss u g) μ) :
    Integrable (fun u ↦ S.inf' hS (fun g ↦ loss u g)) μ := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.inf'_singleton] using hint a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : Integrable (fun u ↦ loss u a) μ := hint a (Finset.mem_cons_self a t)
    have ht_int : Integrable (fun u ↦ t.inf' ht (fun g ↦ loss u g)) μ :=
      ih fun g hg ↦ hint g (Finset.mem_cons_of_mem hg)
    have hinf : Integrable (fun u ↦ loss u a ⊓ t.inf' ht (fun g ↦ loss u g)) μ := ha.inf ht_int
    simpa only [Finset.inf'_cons ht] using hinf

/-- **Min–expectation interchange (finite generator set)**: the Bochner integral of the pointwise
minimum over a nonempty finite set `S : Finset G` is at most the minimum of the integrals. -/
theorem integral_finset_inf'_le {μ : Measure U} {S : Finset G} (hS : S.Nonempty)
    {loss : U → G → ℝ} (hint : ∀ g ∈ S, Integrable (fun u ↦ loss u g) μ) :
    ∫ u, S.inf' hS (fun g ↦ loss u g) ∂μ ≤ S.inf' hS (fun g ↦ ∫ u, loss u g ∂μ) :=
  Finset.le_inf' hS _ fun g hg ↦
    integral_mono (integrable_finset_inf' hS hint) (hint g hg) fun u ↦
      Finset.inf'_le (fun g' ↦ loss u g') hg

/-- **Infimum–integral interchange (general generator set)**: for any nonempty `S : Set G`, if
each `u ↦ loss u g` (`g ∈ S`) is integrable and the pointwise infimum is bounded below everywhere
and integrable, then the integral of the pointwise infimum is at most the infimum of the integrals.
-/
theorem integral_sInf_le {μ : Measure U} {S : Set G} (hS : S.Nonempty) {loss : U → G → ℝ}
    (hint : ∀ g ∈ S, Integrable (fun u ↦ loss u g) μ)
    (hbdd : ∀ u : U, BddBelow ((fun g ↦ loss u g) '' S))
    (hinf_int : Integrable (fun u ↦ sInf ((fun g ↦ loss u g) '' S)) μ) :
    ∫ u, sInf ((fun g ↦ loss u g) '' S) ∂μ ≤ sInf ((fun g ↦ ∫ u, loss u g ∂μ) '' S) := by
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact integral_mono hinf_int (hint g hg) fun u ↦ csInf_le (hbdd u) ⟨g, hg, rfl⟩

/-- **Infimum–integral interchange for nonnegative losses**: nonnegativity on `S` supplies
pointwise lower bounds and (together with `AEStronglyMeasurable`) integrability of the infimum. -/
theorem integral_sInf_le_of_nonneg {μ : Measure U} {S : Set G} (hS : S.Nonempty) {loss : U → G → ℝ}
    (hnn : ∀ u : U, ∀ g ∈ S, 0 ≤ loss u g) (hint : ∀ g ∈ S, Integrable (fun u ↦ loss u g) μ)
    (hmeas : AEStronglyMeasurable (fun u ↦ sInf ((fun g ↦ loss u g) '' S)) μ) :
    ∫ u, sInf ((fun g ↦ loss u g) '' S) ∂μ ≤ sInf ((fun g ↦ ∫ u, loss u g ∂μ) '' S) := by
  have hbdd : ∀ u : U, BddBelow ((fun g ↦ loss u g) '' S) :=
    fun u ↦ ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact hnn u g hg⟩
  obtain ⟨g₀, hg₀⟩ := hS
  have hinf_int : Integrable (fun u ↦ sInf ((fun g ↦ loss u g) '' S)) μ := by
    refine (hint g₀ hg₀).mono' hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sInf_nonneg (by rintro _ ⟨g, hg, rfl⟩; exact hnn u g hg))]
    exact csInf_le (hbdd u) ⟨g₀, hg₀, rfl⟩
  exact integral_sInf_le ⟨g₀, hg₀⟩ hint hbdd hinf_int
end ContinuousCVT

/-- Nonnegative scalar multiplication commutes with `Finset.inf'` on `ℝ`. -/
theorem finset_inf'_mul_left {S : Finset G} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) (f : G → ℝ) :
    S.inf' hS (fun g ↦ c * f g) = c * S.inf' hS f := by
  refine le_antisymm ?_ (Finset.le_inf' hS _ fun g hg ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f hg) hc)
  obtain ⟨g, hg, hmin⟩ := Finset.exists_mem_eq_inf' hS f
  rw [hmin]; exact Finset.inf'_le (fun g ↦ c * f g) hg

/-- Nonnegative scalar multiplication commutes with `sInf` of an image set on `ℝ`. -/
theorem sInf_image_mul_left {S : Set G} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) {f : G → ℝ}
    (hbdd : BddBelow (f '' S)) :
    sInf ((fun g ↦ c * f g) '' S) = c * sInf (f '' S) := by
  refine le_antisymm ?_ (le_csInf (hS.image _) (by
    rintro _ ⟨g, hg, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨g, hg, rfl⟩) hc))
  rcases eq_or_lt_of_le hc with rfl | hpos
  · obtain ⟨g, hg⟩ := hS
    have h0 : ((fun g : G ↦ (0 : ℝ) * f g) '' S) = {0} := by
      ext y; simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨g, hg, hy.symm⟩⟩
    rw [h0, csInf_singleton, zero_mul]
  · obtain ⟨b, hb⟩ := hbdd
    have hbdd' : BddBelow ((fun g ↦ c * f g) '' S) := ⟨c * b, by
      rintro _ ⟨g, hg, rfl⟩; exact mul_le_mul_of_nonneg_left (hb ⟨g, hg, rfl⟩) hc⟩
    rw [← div_le_iff₀' hpos]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [div_le_iff₀' hpos]; exact csInf_le hbdd' ⟨g, hg, rfl⟩

/-- **Finite-sample sum–infimum inequality (finite generator set)**: summing pointwise minima over
`s : Finset ι` is at most the minimum of the summed losses. -/
theorem sum_finset_inf'_le {s : Finset ι} {S : Finset G} (hS : S.Nonempty) (loss : U → G → ℝ)
    (u : ι → U) :
    ∑ i ∈ s, S.inf' hS (fun g ↦ loss (u i) g) ≤ S.inf' hS (fun g ↦ ∑ i ∈ s, loss (u i) g) :=
  Finset.le_inf' hS _ fun _ hg ↦
    Finset.sum_le_sum fun i _ ↦ Finset.inf'_le (fun g' ↦ loss (u i) g') hg

/-- **Finite-sample sum–infimum inequality (general generator set)**: summing pointwise `sInf`
losses over `s : Finset ι` is at most the `sInf` of the summed losses. -/
theorem sum_sInf_le {s : Finset ι} {S : Set G} (hS : S.Nonempty) {loss : U → G → ℝ} (u : ι → U)
    (hbdd : ∀ i ∈ s, BddBelow ((fun g ↦ loss (u i) g) '' S)) :
    ∑ i ∈ s, sInf ((fun g ↦ loss (u i) g) '' S) ≤ sInf ((fun g ↦ ∑ i ∈ s, loss (u i) g) '' S) := by
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact Finset.sum_le_sum fun i hi ↦ csInf_le (hbdd i hi) ⟨g, hg, rfl⟩

/-- **Scaled finite-sample sum–infimum inequality (finite generator set)** under
`loss₁ x g = c * loss₂ x g` (`0 ≤ c`). -/
theorem sum_finset_inf'_le_scaled {s : Finset ι} {S : Finset G} (hS : S.Nonempty)
    {loss₁ loss₂ : U → G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ x : U, ∀ g ∈ S, loss₁ x g = c * loss₂ x g) (u : ι → U) :
    ∑ i ∈ s, S.inf' hS (fun g ↦ loss₁ (u i) g) ≤ c * S.inf' hS (fun g ↦ ∑ i ∈ s, loss₂ (u i) g) :=
  by
  have hcongr : ∀ i ∈ s, S.inf' hS (fun g ↦ loss₁ (u i) g) =
      c * S.inf' hS (fun g ↦ loss₂ (u i) g) := fun i _ ↦ by
    rw [Finset.inf'_congr hS rfl fun g hg ↦ hscale (u i) g hg, finset_inf'_mul_left hS hc]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_finset_inf'_le hS loss₂ u) hc

/-- **Scaled empirical-average infimum inequality (finite generator set)** under
`loss₁ x g = c * loss₂ x g` (`0 ≤ c`). -/
theorem empirical_finset_inf'_le_scaled {s : Finset ι} {S : Finset G} (hS : S.Nonempty)
    {loss₁ loss₂ : U → G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ x : U, ∀ g ∈ S, loss₁ x g = c * loss₂ x g) (u : ι → U) :
    (∑ i ∈ s, S.inf' hS (fun g ↦ loss₁ (u i) g)) / (s.card : ℝ) ≤
      (c / (s.card : ℝ)) * S.inf' hS (fun g ↦ ∑ i ∈ s, loss₂ (u i) g) := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (sum_finset_inf'_le_scaled hS hc hscale u) (Nat.cast_nonneg _)

/-- **Scaled finite-sample sum–infimum inequality (general generator set)** under
`loss₁ x g = c * loss₂ x g` (`0 ≤ c`). -/
theorem sum_sInf_le_scaled {s : Finset ι} {S : Set G} (hS : S.Nonempty) {loss₁ loss₂ : U → G → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hscale : ∀ x : U, ∀ g ∈ S, loss₁ x g = c * loss₂ x g) (u : ι → U)
    (hbdd : ∀ i ∈ s, BddBelow ((fun g ↦ loss₂ (u i) g) '' S)) :
    ∑ i ∈ s, sInf ((fun g ↦ loss₁ (u i) g) '' S) ≤
      c * sInf ((fun g ↦ ∑ i ∈ s, loss₂ (u i) g) '' S) := by
  have hcongr : ∀ i ∈ s, sInf ((fun g ↦ loss₁ (u i) g) '' S) =
      c * sInf ((fun g ↦ loss₂ (u i) g) '' S) := fun i hi ↦ by
    rw [Set.image_congr fun g hg ↦ hscale (u i) g hg, sInf_image_mul_left hS hc (hbdd i hi)]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sInf_le hS u hbdd) hc

/-- **Scaled empirical-average infimum inequality (general generator set)** under
`loss₁ x g = c * loss₂ x g` (`0 ≤ c`). -/
theorem empirical_sInf_le_scaled {s : Finset ι} {S : Set G} (hS : S.Nonempty)
    {loss₁ loss₂ : U → G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ x : U, ∀ g ∈ S, loss₁ x g = c * loss₂ x g) (u : ι → U)
    (hbdd : ∀ i ∈ s, BddBelow ((fun g ↦ loss₂ (u i) g) '' S)) :
    (∑ i ∈ s, sInf ((fun g ↦ loss₁ (u i) g) '' S)) / (s.card : ℝ) ≤
      (c / (s.card : ℝ)) * sInf ((fun g ↦ ∑ i ∈ s, loss₂ (u i) g) '' S) := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (sum_sInf_le_scaled hS hc hscale u hbdd) (Nat.cast_nonneg _)

/-- **Scaled min–expectation interchange (finite generator set)** under
`loss₁ x g = c * loss₂ x g` (`0 ≤ c`). -/
theorem integral_finset_inf'_le_scaled [MeasurableSpace U] {μ : Measure U} {S : Finset G}
    (hS : S.Nonempty) {loss₁ loss₂ : U → G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ x : U, ∀ g ∈ S, loss₁ x g = c * loss₂ x g)
    (hint : ∀ g ∈ S, Integrable (fun u ↦ loss₂ u g) μ) :
    ∫ u, S.inf' hS (fun g ↦ loss₁ u g) ∂μ ≤ c * S.inf' hS (fun g ↦ ∫ u, loss₂ u g ∂μ) := by
  have hfun : (fun u ↦ S.inf' hS (fun g ↦ loss₁ u g)) =
      fun u ↦ c * S.inf' hS (fun g ↦ loss₂ u g) := funext fun u ↦ by
    rw [Finset.inf'_congr hS rfl fun g hg ↦ hscale u g hg, finset_inf'_mul_left hS hc]
  rw [hfun, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_finset_inf'_le hS hint) hc

/-- **Scaled infimum–integral interchange (general generator set)** under
`loss₁ x g = c * loss₂ x g` (`0 ≤ c`). -/
theorem integral_sInf_le_scaled [MeasurableSpace U] {μ : Measure U} {S : Set G} (hS : S.Nonempty)
    {loss₁ loss₂ : U → G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ x : U, ∀ g ∈ S, loss₁ x g = c * loss₂ x g)
    (hint : ∀ g ∈ S, Integrable (fun u ↦ loss₂ u g) μ)
    (hbdd : ∀ u : U, BddBelow ((fun g ↦ loss₂ u g) '' S))
    (hinf_int : Integrable (fun u ↦ sInf ((fun g ↦ loss₂ u g) '' S)) μ) :
    ∫ u, sInf ((fun g ↦ loss₁ u g) '' S) ∂μ ≤ c * sInf ((fun g ↦ ∫ u, loss₂ u g ∂μ) '' S) := by
  have hfun : (fun u ↦ sInf ((fun g ↦ loss₁ u g) '' S)) =
      fun u ↦ c * sInf ((fun g ↦ loss₂ u g) '' S) := funext fun u ↦ by
    rw [Set.image_congr fun g hg ↦ hscale u g hg, sInf_image_mul_left hS hc (hbdd u)]
  rw [hfun, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_sInf_le hS hint hbdd hinf_int) hc
end ContinuousAndMinExpectation

/-! ### Section 5: Nontrivial Positive, Negative, and Strict Separation Witnesses -/

section Witnesses
open MeasureTheory

/-- Non-vacuity witness on `Fin 2` and `ℝ` exhibiting a genuine `IsIndexedGenCVT` configuration. -/
theorem exists_nontrivial_isIndexedGenCVT :
    ∃ (loss : ℝ → ℝ → ℝ) (u : Fin 2 → ℝ) (A : Fin 2 → Set ℝ) (c : Fin 2 → Fin 2) (g : Fin 2 → ℝ),
      u 0 ≠ u 1 ∧ IsIndexedGenCVT loss u A c g := by
  refine ⟨fun x y ↦ (x - y) ^ 2, ![0, 2], fun _ ↦ Set.univ, id, ![0, 2], by norm_num, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro k
    refine ⟨Set.mem_univ _, fun g' _ ↦ ?_⟩
    have hfib : clusterFiber (id : Fin 2 → Fin 2) k = {k} := by ext i; simp [mem_clusterFiber_iff]
    rw [hfib, indexedGenClusterLoss_apply, indexedGenClusterLoss_apply,
      Finset.sum_singleton, Finset.sum_singleton]
    fin_cases k <;> nlinarith [sq_nonneg ((![(0 : ℝ), 2] 0) - g'),
      sq_nonneg ((![(0 : ℝ), 2] 1) - g')]

/-- Negative witness on `Fin 2` and `ℝ` where swapped cluster assignments violate
`IsIndexedGenCVT`. -/
theorem exists_nontrivial_not_isIndexedGenCVT :
    ∃ (loss : ℝ → ℝ → ℝ) (u : Fin 2 → ℝ) (A : Fin 2 → Set ℝ) (c : Fin 2 → Fin 2) (g : Fin 2 → ℝ),
      u 0 ≠ u 1 ∧ ¬ IsIndexedGenCVT loss u A c g := by
  refine ⟨fun x y ↦ (x - y) ^ 2, ![0, 2], fun _ ↦ Set.univ, ![1, 0], ![0, 2], by norm_num, ?_⟩
  intro h; have h0 := h.1 0 0; norm_num at h0

/-- Independence witness on `Fin 2` and `ℝ`: a configuration satisfying `IsGenVoronoiAssignment`
while failing `IsIndexedGenCVT` because a generator is not a cluster centroid. -/
theorem exists_nontrivial_voronoi_not_centroid :
    ∃ (loss : ℝ → ℝ → ℝ) (u : Fin 2 → ℝ) (A : Fin 2 → Set ℝ) (c : Fin 2 → Fin 2) (g : Fin 2 → ℝ),
      IsGenVoronoiAssignment loss g u c ∧ ¬ IsIndexedGenCVT loss u A c g := by
  refine ⟨fun x y ↦ (x - y) ^ 2, ![0, 2], fun _ ↦ Set.univ, id, ![1, 3], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    have hcent := (h.2 0).2 0 (Set.mem_univ _)
    have hfib : clusterFiber (id : Fin 2 → Fin 2) 0 = {0} := by ext i; simp [mem_clusterFiber_iff]
    rw [hfib, indexedGenClusterLoss_apply, indexedGenClusterLoss_apply,
      Finset.sum_singleton, Finset.sum_singleton] at hcent
    norm_num at hcent

/-- Strict inequality witness for min–expectation interchange on `Fin 2` equipped with the nonzero
finite measure `Measure.dirac 0 + Measure.dirac 1`. -/
theorem exists_nontrivial_integral_finset_inf'_lt :
    ∃ (μ : Measure (Fin 2)) (S : Finset (Fin 2)) (hS : S.Nonempty) (loss : Fin 2 → Fin 2 → ℝ),
      μ ≠ 0 ∧ (∀ g ∈ S, Integrable (fun u ↦ loss u g) μ) ∧
      ∫ u, S.inf' hS (fun g ↦ loss u g) ∂μ < S.inf' hS (fun g ↦ ∫ u, loss u g ∂μ) := by
  let μ : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1
  let loss : Fin 2 → Fin 2 → ℝ := fun u g ↦ if u = g then 0 else 1
  have hμne : μ ≠ 0 := by
    intro h0
    have h1 : μ Set.univ = 0 := by rw [h0]; simp
    simp [μ] at h1
  have hint : ∀ g ∈ (Finset.univ : Finset (Fin 2)), Integrable (fun u ↦ loss u g) μ := fun g _ ↦
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  have hlhs : ∫ u, (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (fun g ↦ loss u g) ∂μ =
      0 := by
    have hzero : (fun u : Fin 2 ↦ (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun g ↦ loss u g)) = fun _ ↦ 0 := funext fun u ↦ le_antisymm
      ((Finset.inf'_le (fun g ↦ loss u g) (Finset.mem_univ u)).trans_eq (by simp [loss]))
      (Finset.le_inf' Finset.univ_nonempty _ fun g _ ↦ by dsimp only [loss]; split_ifs <;> norm_num)
    rw [hzero, integral_zero]
  have hrhs : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
      (fun g ↦ ∫ u, loss u g ∂μ) = 1 := by
    have hval : ∀ g : Fin 2, ∫ u, loss u g ∂μ = 1 := fun g ↦ by
      rw [show μ = Measure.dirac 0 + Measure.dirac 1 from rfl,
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      fin_cases g <;> simp [loss]
    simp_rw [hval]; exact Finset.inf'_const Finset.univ_nonempty 1
  refine ⟨μ, Finset.univ, Finset.univ_nonempty, loss, hμne, hint, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Strict inequality witness for the finite-sample sum–infimum inequality on `Fin 2`. -/
theorem exists_nontrivial_sum_finset_inf'_lt :
    ∃ (S : Finset (Fin 2)) (hS : S.Nonempty) (loss : Fin 2 → Fin 2 → ℝ),
      ∑ i : Fin 2, S.inf' hS (fun g ↦ loss i g) < S.inf' hS (fun g ↦ ∑ i : Fin 2, loss i g) := by
  let loss : Fin 2 → Fin 2 → ℝ := fun u g ↦ if u = g then 0 else 1
  refine ⟨Finset.univ, Finset.univ_nonempty, loss, ?_⟩
  have hlhs : ∑ i : Fin 2, (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
      (fun g ↦ loss i g) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm
      ((Finset.inf'_le (fun g ↦ loss i g) (Finset.mem_univ i)).trans_eq (by simp [loss]))
      (Finset.le_inf' Finset.univ_nonempty _ fun g _ ↦ by dsimp only [loss]; split_ifs <;> norm_num)
  have hrhs : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
      (fun g ↦ ∑ i : Fin 2, loss i g) = 1 := by
    have hval : ∀ g : Fin 2, ∑ i : Fin 2, loss i g = 1 := fun g ↦ by
      rw [Fin.sum_univ_two]; fin_cases g <;> simp [loss]
    simp_rw [hval]; exact Finset.inf'_const Finset.univ_nonempty 1
  rw [hlhs, hrhs]; norm_num
end Witnesses

end ProbabilityTheory
