module

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Single-Linkage Hierarchical Clustering, Minimax Ultrametric Duality, and Dendrogram Gaps

Single-linkage hierarchical clustering on finite observation sets equipped with a real-valued
dissimilarity `d : ι → ι → ℝ`, threshold-graph connected components, dendrogram partition
refinement and cluster-count antitonicity across scales, Jardine–Sibson / Carlsson–Mémoli minimax
path ultrametric duality and maximal sub-ultrametricity, merge-height gap cutoff persistence, and
a planar Euclidean four-point chaining benchmark on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ProbabilityTheory.SingleLinkStep`, `ProbabilityTheory.SingleLinkRel`: $\delta$-threshold step
  and reflexive-transitive $\delta$-reachability on $S$.
- `ProbabilityTheory.singleLinkCluster`, `ProbabilityTheory.singleLinkPartition`,
  `ProbabilityTheory.singleLinkCount`: single-linkage clusters, partition, and cluster count.
- `ProbabilityTheory.isClusterPartition_singleLinkPartition`,
  `ProbabilityTheory.existsUnique_superset_of_mem_singleLinkPartition`,
  `ProbabilityTheory.singleLinkCount_anti`: cluster partition theorem, dendrogram refinement, and
  cluster-count antitonicity.
- `ProbabilityTheory.chainMaxStep`, `ProbabilityTheory.nodupChains`,
  `ProbabilityTheory.ultrametricDist`,
  `ProbabilityTheory.mem_singleLinkCluster_iff_ultrametricDist_le`,
  `ProbabilityTheory.ultrametricDist_le_max`, `ProbabilityTheory.le_ultrametricDist`: minimax path
  ultrametric, threshold duality, strong triangle inequality, and maximal sub-ultrametricity.
- `ProbabilityTheory.dendrogramGap`, `ProbabilityTheory.singleLinkCount_eq_of_mem_Ico`,
  `ProbabilityTheory.planarFourPointSet`: merge-height gaps, cutoff persistence, and Euclidean
  four-point benchmark.

## References

* Julian G. Soltes, *Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
  High-Dimensional Numerical Optimization*, arXiv:2511.07836 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Threshold Graph Reachability and Single-Linkage Partitions -/

section SingleLinkPartition
variable {ι : Type*}

/-- One-step $\delta$-threshold proximity relation on a finite sample set $S$: $x \in S$, $y \in S$,
and $d(x, y) \le \delta$. -/
def SingleLinkStep (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) : Prop :=
  x ∈ S ∧ y ∈ S ∧ d x y ≤ δ

lemma singleLinkStep_def (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) :
    SingleLinkStep S d δ x y = (x ∈ S ∧ y ∈ S ∧ d x y ≤ δ) := rfl

@[simp, grind =]
lemma singleLinkStep_iff (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) :
    SingleLinkStep S d δ x y ↔ x ∈ S ∧ y ∈ S ∧ d x y ≤ δ := Iff.rfl

/-- Symmetry of `SingleLinkStep` when `d` is symmetric on `S`. -/
lemma SingleLinkStep.symm {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) {x y : ι} (h : SingleLinkStep S d δ x y) :
    SingleLinkStep S d δ y x := ⟨h.2.1, h.1, (hsym y h.2.1 x h.1).trans_le h.2.2⟩

/-- Monotonicity of `SingleLinkStep` in the threshold $\delta$. -/
lemma SingleLinkStep.mono {S : Finset ι} {d : ι → ι → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {x y : ι} (h : SingleLinkStep S d δ₁ x y) : SingleLinkStep S d δ₂ x y :=
  ⟨h.1, h.2.1, h.2.2.trans hδ⟩

/-- Single-linkage $\delta$-reachability relation on $S$: $x, y \in S$ and $y$ is reachable from
$x$ along `SingleLinkStep S d δ`. -/
def SingleLinkRel (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) : Prop :=
  x ∈ S ∧ y ∈ S ∧ Relation.ReflTransGen (SingleLinkStep S d δ) x y

lemma singleLinkRel_def (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) :
    SingleLinkRel S d δ x y =
      (x ∈ S ∧ y ∈ S ∧ Relation.ReflTransGen (SingleLinkStep S d δ) x y) := rfl

@[simp, grind =]
lemma singleLinkRel_iff (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) :
    SingleLinkRel S d δ x y ↔
      x ∈ S ∧ y ∈ S ∧ Relation.ReflTransGen (SingleLinkStep S d δ) x y := Iff.rfl

/-- Reflexivity of `SingleLinkRel` on elements of `S`. -/
lemma SingleLinkRel.refl_of_mem {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} {x : ι} (hx : x ∈ S) :
    SingleLinkRel S d δ x x := ⟨hx, hx, Relation.ReflTransGen.refl⟩

/-- Embedding of a single $\delta$-step into `SingleLinkRel`. -/
lemma SingleLinkRel.of_step {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} {x y : ι}
    (h : SingleLinkStep S d δ x y) : SingleLinkRel S d δ x y :=
  ⟨h.1, h.2.1, Relation.ReflTransGen.single h⟩

/-- Transitivity of `SingleLinkRel`. -/
lemma SingleLinkRel.trans {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} {x y z : ι}
    (hxy : SingleLinkRel S d δ x y) (hyz : SingleLinkRel S d δ y z) :
    SingleLinkRel S d δ x z := ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

/-- Symmetry of `SingleLinkRel` whenever `d` is symmetric on `S`. -/
theorem SingleLinkRel.symm {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) {x y : ι} (h : SingleLinkRel S d δ x y) :
    SingleLinkRel S d δ y x := by
  rcases h with ⟨hx, hy, hrel⟩; refine ⟨hy, hx, ?_⟩; clear hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hbc.symm hsym)).trans ih

/-- Monotonicity of `SingleLinkRel` in the threshold $\delta$. -/
lemma SingleLinkRel.mono {S : Finset ι} {d : ι → ι → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {x y : ι} (h : SingleLinkRel S d δ₁ x y) : SingleLinkRel S d δ₂ x y := by
  rcases h with ⟨hx, hy, hrel⟩; refine ⟨hx, hy, ?_⟩; clear hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hbc.mono hδ)

/-- Single-linkage cluster $C_{S, d, \delta}(x) = \{y \in S : x \sim_{S, d, \delta} y\}$ of $x$ in
$S$ at threshold $\delta$ (evaluating to $\emptyset$ when $x \notin S$). -/
noncomputable def singleLinkCluster (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x : ι) : Finset ι :=
  @Finset.filter ι (SingleLinkRel S d δ x) (fun _ ↦ Classical.propDecidable _) S

lemma singleLinkCluster_def (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x : ι) :
    singleLinkCluster S d δ x =
      @Finset.filter ι (SingleLinkRel S d δ x) (fun _ ↦ Classical.propDecidable _) S := rfl

@[simp, grind =]
lemma mem_singleLinkCluster (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x y : ι) :
    y ∈ singleLinkCluster S d δ x ↔ SingleLinkRel S d δ x y := by
  rw [singleLinkCluster_def, @Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Every single-linkage cluster in `S` is a subset of `S`. -/
lemma singleLinkCluster_subset (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (x : ι) :
    singleLinkCluster S d δ x ⊆ S := fun y hy ↦ ((mem_singleLinkCluster S d δ x y).mp hy).2.1

/-- Every sample point $x \in S$ belongs to its own single-linkage cluster. -/
lemma self_mem_singleLinkCluster {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} {x : ι} (hx : x ∈ S) :
    x ∈ singleLinkCluster S d δ x :=
  (mem_singleLinkCluster S d δ x x).mpr (SingleLinkRel.refl_of_mem hx)

/-- On any $x \in S$, `singleLinkCluster S d δ x` is nonempty. -/
lemma singleLinkCluster_nonempty_of_mem {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} {x : ι}
    (hx : x ∈ S) : (singleLinkCluster S d δ x).Nonempty := ⟨x, self_mem_singleLinkCluster hx⟩

/-- Outside `S`, `singleLinkCluster S d δ x` is empty. -/
lemma singleLinkCluster_eq_empty_of_notMem {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} {x : ι}
    (hx : x ∉ S) : singleLinkCluster S d δ x = ∅ := by
  ext y
  simp only [mem_singleLinkCluster, singleLinkRel_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun hx' ↦ absurd hx' hx

/-- Single-linkage partition $\mathcal{P}_{S, d}(\delta) = \{C_{S, d, \delta}(x) : x \in S\}$ of
connected components of the $\delta$-threshold graph on $S$. -/
noncomputable def singleLinkPartition (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) :
    Finset (Finset ι) :=
  @Finset.image ι (Finset ι) (Classical.typeDecidableEq _) (singleLinkCluster S d δ) S

lemma singleLinkPartition_def (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) :
    singleLinkPartition S d δ =
      @Finset.image ι (Finset ι) (Classical.typeDecidableEq _) (singleLinkCluster S d δ) S := rfl

@[simp, grind =]
lemma mem_singleLinkPartition (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) (C : Finset ι) :
    C ∈ singleLinkPartition S d δ ↔ ∃ x ∈ S, singleLinkCluster S d δ x = C := by
  rw [singleLinkPartition_def, @Finset.mem_image]

@[simp]
lemma singleLinkPartition_empty (d : ι → ι → ℝ) (δ : ℝ) :
    singleLinkPartition (∅ : Finset ι) d δ = ∅ := by ext C; simp

/-- Number of single-linkage clusters $N_{S, d}(\delta) = |\mathcal{P}_{S, d}(\delta)|$ at threshold
$\delta$. -/
noncomputable def singleLinkCount (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) : ℕ :=
  (singleLinkPartition S d δ).card

lemma singleLinkCount_def (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) :
    singleLinkCount S d δ = (singleLinkPartition S d δ).card := rfl

@[simp, grind =]
lemma singleLinkCount_apply (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) :
    singleLinkCount S d δ = (singleLinkPartition S d δ).card := rfl

/-- On the empty sample set, `singleLinkCount` vanishes. -/
theorem singleLinkCount_empty (d : ι → ι → ℝ) (δ : ℝ) :
    singleLinkCount (∅ : Finset ι) d δ = 0 := by simp

/-- The number of single-linkage clusters never exceeds `S.card`. -/
theorem singleLinkCount_le_card (S : Finset ι) (d : ι → ι → ℝ) (δ : ℝ) :
    singleLinkCount S d δ ≤ S.card := by
  rw [singleLinkCount_apply, singleLinkPartition_def]
  exact @Finset.card_image_le ι (Finset ι) S (singleLinkCluster S d δ) (Classical.typeDecidableEq _)

/-- On any nonempty sample set `S`, `singleLinkCount S d δ` is at least `1`. -/
theorem singleLinkCount_pos {S : Finset ι} (hS : S.Nonempty) (d : ι → ι → ℝ) (δ : ℝ) :
    1 ≤ singleLinkCount S d δ := by
  obtain ⟨x, hx⟩ := hS
  exact Finset.card_pos.mpr ⟨_, (mem_singleLinkPartition S d δ _).mpr ⟨x, hx, rfl⟩⟩

/-- Under symmetry of `d` on `S`, for any $x \in S$, $y \in C_{S, d, \delta}(x)$ holds if and only
if $C_{S, d, \delta}(x) = C_{S, d, \delta}(y)$. -/
theorem mem_singleLinkCluster_iff_eq {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) {x : ι} (hx : x ∈ S) {y : ι} :
    y ∈ singleLinkCluster S d δ x ↔
      singleLinkCluster S d δ x = singleLinkCluster S d δ y := by
  constructor
  · intro hxy
    have hrel : SingleLinkRel S d δ x y := (mem_singleLinkCluster S d δ x y).mp hxy
    ext z; simp only [mem_singleLinkCluster]
    exact ⟨fun hxz ↦ (hrel.symm hsym).trans hxz, fun hyz ↦ hrel.trans hyz⟩
  · intro heq
    have hxx : x ∈ singleLinkCluster S d δ y := heq ▸ self_mem_singleLinkCluster hx
    exact (mem_singleLinkCluster S d δ x y).mpr
      (((mem_singleLinkCluster S d δ y x).mp hxx).symm hsym)

/-- Under symmetry of `d` on `S`, distinct clusters in `singleLinkPartition S d δ` are disjoint. -/
theorem pairwiseDisjoint_singleLinkPartition {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) :
    (singleLinkPartition S d δ : Set (Finset ι)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨x₁, hx₁, rfl⟩ := (mem_singleLinkPartition S d δ C₁).mp hC₁
  obtain ⟨x₂, hx₂, rfl⟩ := (mem_singleLinkPartition S d δ C₂).mp hC₂
  dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]
  exact fun _ hz₁ hz₂ ↦ hne (((mem_singleLinkCluster_iff_eq hsym hx₁).mp hz₁).trans
    ((mem_singleLinkCluster_iff_eq hsym hx₂).mp hz₂).symm)

/-- Under symmetry of `d` on `S`, `singleLinkPartition S d δ` forms a valid `IsClusterPartition` of
`S`. -/
theorem isClusterPartition_singleLinkPartition [DecidableEq ι] {S : Finset ι} {d : ι → ι → ℝ}
    {δ : ℝ} (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) :
    IsClusterPartition S (singleLinkPartition S d δ) id := by
  rw [isClusterPartition_iff]
  refine ⟨Finset.ext fun z ↦ ?_, pairwiseDisjoint_singleLinkPartition hsym⟩
  simp only [Finset.mem_biUnion, mem_singleLinkPartition, id_eq]
  refine ⟨?_, fun hz ↦ ⟨singleLinkCluster S d δ z, ⟨z, hz, rfl⟩, self_mem_singleLinkCluster hz⟩⟩
  rintro ⟨_, ⟨x, _, rfl⟩, hz⟩; exact singleLinkCluster_subset S d δ x hz

/-- Under symmetry of `d` on `S`, the cardinalities of the clusters in `singleLinkPartition S d δ`
sum to `S.card`. -/
theorem sum_card_singleLinkPartition {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) :
    ∑ C ∈ singleLinkPartition S d δ, C.card = S.card := by
  classical exact (isClusterPartition_singleLinkPartition hsym).card_sum
end SingleLinkPartition

/-! ### Section 2: Dendrogram Refinement, Antitonicity, and Boundary Regimes -/

section DendrogramMonotonicity
variable {ι : Type*}

/-- Increasing the threshold $\delta_1 \le \delta_2$ enlarges every single-linkage cluster. -/
theorem singleLinkCluster_mono {S : Finset ι} {d : ι → ι → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (x : ι) : singleLinkCluster S d δ₁ x ⊆ singleLinkCluster S d δ₂ x :=
  fun y hy ↦ (mem_singleLinkCluster S d δ₂ x y).mpr
    (((mem_singleLinkCluster S d δ₁ x y).mp hy).mono hδ)

private lemma singleLinkCluster_eq_of_eq_of_le {S : Finset ι} {d : ι → ι → ℝ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) {x y : ι} (hx : x ∈ S) (hy : y ∈ S)
    (heq : singleLinkCluster S d δ₁ x = singleLinkCluster S d δ₁ y) :
    singleLinkCluster S d δ₂ x = singleLinkCluster S d δ₂ y := by
  have hyx₂ : SingleLinkRel S d δ₂ y x :=
    ((mem_singleLinkCluster S d δ₁ y x).mp (heq ▸ self_mem_singleLinkCluster hx)).mono hδ
  have hxy₂ : SingleLinkRel S d δ₂ x y :=
    ((mem_singleLinkCluster S d δ₁ x y).mp (heq.symm ▸ self_mem_singleLinkCluster hy)).mono hδ
  ext z; simp only [mem_singleLinkCluster]
  exact ⟨fun hxz ↦ hyx₂.trans hxz, fun hyz ↦ hxy₂.trans hyz⟩

/-- **Dendrogram partition refinement**: under symmetry of `d` on `S`, whenever $\delta_1 \le
\delta_2$, every cluster $C \in \mathcal{P}_{S, d}(\delta_1)$ is contained in a unique cluster
$C' \in \mathcal{P}_{S, d}(\delta_2)$. -/
theorem existsUnique_superset_of_mem_singleLinkPartition {S : Finset ι} {d : ι → ι → ℝ}
    {δ₁ δ₂ : ℝ} (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) (hδ : δ₁ ≤ δ₂)
    {C : Finset ι} (hC : C ∈ singleLinkPartition S d δ₁) :
    ∃! C', C' ∈ singleLinkPartition S d δ₂ ∧ C ⊆ C' := by
  obtain ⟨x, hx, rfl⟩ := (mem_singleLinkPartition S d δ₁ C).mp hC
  refine ⟨singleLinkCluster S d δ₂ x,
    ⟨(mem_singleLinkPartition S d δ₂ _).mpr ⟨x, hx, rfl⟩, singleLinkCluster_mono hδ x⟩, ?_⟩
  rintro C'' ⟨hC'', hsub⟩; by_contra hne
  exact Finset.disjoint_left.mp (pairwiseDisjoint_singleLinkPartition hsym hC''
    ((mem_singleLinkPartition S d δ₂ _).mpr ⟨x, hx, rfl⟩) hne)
    (hsub (self_mem_singleLinkCluster hx)) (self_mem_singleLinkCluster hx)

/-- **Antitonicity of single-linkage cluster count**: for any finite sample set `S` and any
dissimilarity `d`, `δ ↦ singleLinkCount S d δ` is antitone. -/
theorem singleLinkCount_anti (S : Finset ι) (d : ι → ι → ℝ) : Antitone (singleLinkCount S d) := by
  classical
  intro δ₁ δ₂ hδ
  let liftCluster : Finset ι → Finset ι := fun C ↦
    if h : ∃ x ∈ S, singleLinkCluster S d δ₁ x = C then singleLinkCluster S d δ₂ h.choose else ∅
  have hsub : singleLinkPartition S d δ₂ ⊆ (singleLinkPartition S d δ₁).image liftCluster := by
    intro C' hC'; obtain ⟨x, hx, rfl⟩ := (mem_singleLinkPartition S d δ₂ C').mp hC'
    rw [Finset.mem_image]
    refine ⟨singleLinkCluster S d δ₁ x, (mem_singleLinkPartition S d δ₁ _).mpr ⟨x, hx, rfl⟩, ?_⟩
    have hex : ∃ y ∈ S, singleLinkCluster S d δ₁ y = singleLinkCluster S d δ₁ x := ⟨x, hx, rfl⟩
    dsimp only [liftCluster]; split
    · next h => exact singleLinkCluster_eq_of_eq_of_le hδ h.choose_spec.1 hx h.choose_spec.2
    · next h => exact absurd hex h
  rw [singleLinkCount_apply, singleLinkCount_apply]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Discrete bottom regime (clusters)**: when $\delta < d(x, y)$ for all distinct $x, y \in S$,
every single-linkage cluster of $x \in S$ reduces to $\{x\}$. -/
theorem singleLinkCluster_eq_singleton {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < d x y) {x : ι} (hx : x ∈ S) :
    singleLinkCluster S d δ x = {x} := by
  ext y; simp only [mem_singleLinkCluster, singleLinkRel_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, hchain⟩
    induction hchain with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih; by_contra hne; linarith [hsep b hx c hbc.2.1 (Ne.symm hne), hbc.2.2]
  · rintro rfl; exact ⟨hx, hx, Relation.ReflTransGen.refl⟩

/-- **Discrete bottom regime (count)**: when $\delta < d(x, y)$ for all distinct $x, y \in S$, the
single-linkage cluster count equals `S.card`. -/
theorem singleLinkCount_eq_card {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < d x y) : singleLinkCount S d δ = S.card := by
  classical
  have himg : singleLinkPartition S d δ = S.image (fun x : ι ↦ ({x} : Finset ι)) := by
    ext C; simp only [mem_singleLinkPartition, Finset.mem_image]
    exact ⟨fun ⟨x, hx, hC⟩ ↦ ⟨x, hx, hC ▸ (singleLinkCluster_eq_singleton hsep hx).symm⟩,
      fun ⟨x, hx, hC⟩ ↦ ⟨x, hx, hC ▸ singleLinkCluster_eq_singleton hsep hx⟩⟩
  rw [singleLinkCount_apply, himg]
  exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ Finset.singleton_injective h

/-- **Merged top regime (clusters)**: when $d(x, y) \le \delta$ on `S`, every cluster of $x \in S$
equals `S`. -/
theorem singleLinkCluster_eq_of_forall_le {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    (htop : ∀ x ∈ S, ∀ y ∈ S, d x y ≤ δ) {x : ι} (hx : x ∈ S) :
    singleLinkCluster S d δ x = S := by
  ext y; simp only [mem_singleLinkCluster, singleLinkRel_iff]
  exact ⟨fun h ↦ h.2.1, fun hy ↦ ⟨hx, hy, Relation.ReflTransGen.single ⟨hx, hy, htop x hx y hy⟩⟩⟩

/-- **Merged top regime (count)**: on nonempty `S`, when $d(x, y) \le \delta$ on `S`, the
single-linkage cluster count equals `1`. -/
theorem singleLinkCount_eq_one {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} (hS : S.Nonempty)
    (htop : ∀ x ∈ S, ∀ y ∈ S, d x y ≤ δ) : singleLinkCount S d δ = 1 := by
  have hpart : singleLinkPartition S d δ = {S} := by
    ext C; simp only [mem_singleLinkPartition, Finset.mem_singleton]; obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨fun ⟨x, hx, hC⟩ ↦ hC ▸ singleLinkCluster_eq_of_forall_le htop hx,
      fun hC ↦ ⟨x₀, hx₀, hC ▸ singleLinkCluster_eq_of_forall_le htop hx₀⟩⟩
  rw [singleLinkCount_apply, hpart, Finset.card_singleton]

end DendrogramMonotonicity

section MetricSpecializations

/-- In any pseudometric space, `singleLinkPartition S dist δ` is a cluster partition of `S`. -/
theorem isClusterPartition_singleLinkPartition_dist {ι : Type*} [PseudoMetricSpace ι]
    [DecidableEq ι] (S : Finset ι) (δ : ℝ) :
    IsClusterPartition S (singleLinkPartition S dist δ) id :=
  isClusterPartition_singleLinkPartition fun x _ y _ ↦ dist_comm x y

/-- In any pseudometric space, `δ ↦ singleLinkCount S dist δ` is antitone. -/
theorem singleLinkCount_dist_anti {ι : Type*} [PseudoMetricSpace ι] (S : Finset ι) :
    Antitone (singleLinkCount S dist) := singleLinkCount_anti S dist

/-- In any pseudometric space, negative thresholds $\delta < 0$ isolate all points of `S`. -/
theorem singleLinkCount_dist_eq_card_of_neg {ι : Type*} [PseudoMetricSpace ι] (S : Finset ι)
    {δ : ℝ} (hδ : δ < 0) : singleLinkCount S dist δ = S.card :=
  singleLinkCount_eq_card fun _ _ _ _ _ ↦ hδ.trans_le dist_nonneg

/-- In any metric space, nonpositive thresholds $\delta \le 0$ isolate all points of `S`. -/
theorem singleLinkCount_dist_eq_card_of_nonpos {ι : Type*} [MetricSpace ι] (S : Finset ι)
    {δ : ℝ} (hδ : δ ≤ 0) : singleLinkCount S dist δ = S.card :=
  singleLinkCount_eq_card fun _ _ _ _ hne ↦ hδ.trans_lt (dist_pos.mpr hne)

/-- In any pseudometric space, on a nonempty finite set `S`, $\delta \ge \mathrm{diam}(S)$ merges
`S` into a single cluster. -/
theorem singleLinkCount_dist_eq_one_of_diam_le {ι : Type*} [PseudoMetricSpace ι] {S : Finset ι}
    (hS : S.Nonempty) {δ : ℝ} (hδ : Metric.diam (S : Set ι) ≤ δ) :
    singleLinkCount S dist δ = 1 :=
  singleLinkCount_eq_one hS fun _ hx _ hy ↦
    (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy).trans hδ

end MetricSpecializations

/-! ### Section 3: Minimax Path Ultrametric Duality and Maximal Sub-Ultrametricity -/

section MinimaxUltrametric
variable {ι : Type*}

/-- Maximum consecutive step dissimilarity $\max_{0 \le r < k} d(z_r, z_{r+1})$ along a finite
vertex chain, returning $0$ on chains with fewer than two vertices. -/
def chainMaxStep (d : ι → ι → ℝ) : List ι → ℝ
  | [] => 0
  | [_] => 0
  | [a, b] => d a b
  | a :: b :: c' :: tl => max (d a b) (chainMaxStep d (b :: c' :: tl))

lemma chainMaxStep_def (d : ι → ι → ℝ) (c : List ι) :
    chainMaxStep d c = match c with
      | [] => 0
      | [_] => 0
      | [a, b] => d a b
      | a :: b :: c' :: tl => max (d a b) (chainMaxStep d (b :: c' :: tl)) := by
  rcases c with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl

@[simp, grind =]
lemma chainMaxStep_nil (d : ι → ι → ℝ) : chainMaxStep d [] = 0 := rfl

@[simp, grind =]
lemma chainMaxStep_singleton (d : ι → ι → ℝ) (a : ι) : chainMaxStep d [a] = 0 := rfl

@[simp, grind =]
lemma chainMaxStep_pair (d : ι → ι → ℝ) (a b : ι) : chainMaxStep d [a, b] = d a b := rfl

@[simp, grind =]
lemma chainMaxStep_cons_cons_cons (d : ι → ι → ℝ) (a b c : ι) (tl : List ι) :
    chainMaxStep d (a :: b :: c :: tl) = max (d a b) (chainMaxStep d (b :: c :: tl)) := rfl

/-- Finite set $\Gamma_S(x, y)$ of duplicate-free chains $c = (z_0, \dots, z_k)$ of vertices in $S$
starting at $x$ and ending at $y$. -/
noncomputable def nodupChains (S : Finset ι) (x y : ι) : Finset (List ι) :=
  let ofLen : ℕ → Finset (List ι) := fun n ↦
    @Nat.rec (fun _ ↦ Finset (List ι)) ({[]} : Finset (List ι))
      (fun _ prev ↦ @Finset.biUnion ι (List ι) (Classical.typeDecidableEq _) S fun a ↦
        @Finset.image (List ι) (List ι) (Classical.typeDecidableEq _) (a :: ·) prev) n
  @Finset.filter (List ι)
    (fun c ↦ c.Nodup ∧ c.head? = some x ∧ c.getLast? = some y)
    (fun _ ↦ Classical.propDecidable _)
    (@Finset.biUnion ℕ (List ι) (Classical.typeDecidableEq _) (Finset.range (S.card + 1)) ofLen)

lemma nodupChains_def (S : Finset ι) (x y : ι) :
    nodupChains S x y =
      let ofLen : ℕ → Finset (List ι) := fun n ↦
        @Nat.rec (fun _ ↦ Finset (List ι)) ({[]} : Finset (List ι))
          (fun _ prev ↦ @Finset.biUnion ι (List ι) (Classical.typeDecidableEq _) S fun a ↦
            @Finset.image (List ι) (List ι) (Classical.typeDecidableEq _) (a :: ·) prev) n
      @Finset.filter (List ι)
        (fun c ↦ c.Nodup ∧ c.head? = some x ∧ c.getLast? = some y)
        (fun _ ↦ Classical.propDecidable _)
        (@Finset.biUnion ℕ (List ι) (Classical.typeDecidableEq _)
          (Finset.range (S.card + 1)) ofLen) := rfl

private lemma mem_listsOfLength_rec (S : Finset ι) (k : ℕ) :
    ∀ (c : List ι),
      c ∈ (@Nat.rec (fun _ ↦ Finset (List ι)) ({[]} : Finset (List ι))
        (fun _ prev ↦ @Finset.biUnion ι (List ι) (Classical.typeDecidableEq _) S fun a ↦
          @Finset.image (List ι) (List ι) (Classical.typeDecidableEq _) (a :: ·) prev) k) ↔
      c.length = k ∧ ∀ z ∈ c, z ∈ S := by
  induction k with
  | zero =>
    intro c; change c ∈ ({[]} : Finset (List ι)) ↔ _
    rw [Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun _ hz ↦ by simp [h] at hz⟩, fun h ↦ h.1⟩
  | succ k ih =>
    intro c
    change c ∈ (@Finset.biUnion ι (List ι) (Classical.typeDecidableEq _) S fun a ↦
      @Finset.image (List ι) (List ι) (Classical.typeDecidableEq _) (a :: ·) _) ↔ _
    simp only [@Finset.mem_biUnion, @Finset.mem_image, ih]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, tl, ⟨hlen, hsub⟩, rfl⟩; refine ⟨by simp [hlen], fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hztl
      · exact ha
      · exact hsub z hztl
    · rintro ⟨hlen, hsub⟩
      cases c with
      | nil => simp at hlen
      | cons a tl =>
        exact ⟨a, hsub a List.mem_cons_self, tl,
          ⟨by simpa using hlen, fun z hz ↦ hsub z (List.mem_cons_of_mem a hz)⟩, rfl⟩

private lemma nodup_length_le_card {S : Finset ι} {c : List ι}
    (hsub : ∀ z ∈ c, z ∈ S) (hnodup : c.Nodup) : c.length ≤ S.card := by
  classical
  exact (List.toFinset_card_of_nodup hnodup) ▸
    Finset.card_le_card fun z hz ↦ hsub z (List.mem_toFinset.mp hz)

@[simp, grind =]
lemma mem_nodupChains (S : Finset ι) (x y : ι) (c : List ι) :
    c ∈ nodupChains S x y ↔
      (∀ z ∈ c, z ∈ S) ∧ c.Nodup ∧ c.head? = some x ∧ c.getLast? = some y := by
  rw [nodupChains_def, @Finset.mem_filter, @Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff, mem_listsOfLength_rec]
  exact ⟨fun ⟨⟨_, _, _, hsub⟩, hnod, hh, hl⟩ ↦ ⟨hsub, hnod, hh, hl⟩,
    fun ⟨hsub, hnod, hh, hl⟩ ↦ ⟨⟨c.length, nodup_length_le_card hsub hnod, rfl, hsub⟩,
      hnod, hh, hl⟩⟩

private lemma two_le_length_of_head_last_ne {x y : ι} (hxy : x ≠ y) {c : List ι}
    (hhead : c.head? = some x) (hlast : c.getLast? = some y) : 2 ≤ c.length := by
  rcases c with _ | ⟨_, _ | ⟨_, _⟩⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd (hhead.symm.trans hlast) hxy
  · simp

/-- Direct two-vertex chain `[x, y]` for distinct $x, y \in S$. -/
lemma pair_mem_nodupChains {S : Finset ι} {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    [x, y] ∈ nodupChains S x y := by
  rw [mem_nodupChains]; refine ⟨fun z hz ↦ ?_, by simp [hne], rfl, rfl⟩
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact hx
  · exact (List.mem_singleton.mp hz') ▸ hy

/-- For distinct $x, y \in S$, `nodupChains S x y` is nonempty. -/
lemma nodupChains_nonempty_of_ne {S : Finset ι} {x y : ι} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : (nodupChains S x y).Nonempty := ⟨[x, y], pair_mem_nodupChains hx hy hne⟩

/-- Minimax path ultrametric $u^*_{S, d}(x, y)$: $0$ when $x = y$ or $x \notin S$ or $y \notin S$,
and otherwise the minimum of `chainMaxStep d` over `nodupChains S x y`. -/
noncomputable def ultrametricDist (S : Finset ι) (d : ι → ι → ℝ) (x y : ι) : ℝ :=
  @dite ℝ (x ≠ y ∧ x ∈ S ∧ y ∈ S) (Classical.propDecidable _)
    (fun h ↦ (nodupChains S x y).inf' (nodupChains_nonempty_of_ne h.2.1 h.2.2 h.1) (chainMaxStep d))
    (fun _ ↦ 0)

lemma ultrametricDist_def (S : Finset ι) (d : ι → ι → ℝ) (x y : ι) :
    ultrametricDist S d x y =
      @dite ℝ (x ≠ y ∧ x ∈ S ∧ y ∈ S) (Classical.propDecidable _)
        (fun h ↦
          (nodupChains S x y).inf' (nodupChains_nonempty_of_ne h.2.1 h.2.2 h.1) (chainMaxStep d))
        (fun _ ↦ 0) := rfl

/-- Explicit `Finset.inf'` representation of `ultrametricDist` for distinct $x, y \in S$. -/
lemma ultrametricDist_eq_inf'_of_ne {S : Finset ι} (d : ι → ι → ℝ) {x y : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ultrametricDist S d x y =
      (nodupChains S x y).inf' (nodupChains_nonempty_of_ne hx hy hne) (chainMaxStep d) := by
  rw [ultrametricDist_def]; split
  · rfl
  · next h => exact absurd ⟨hne, hx, hy⟩ h

/-- Diagonal vanishing $u^*_{S, d}(x, x) = 0$. -/
@[simp, grind =]
theorem ultrametricDist_self (S : Finset ι) (d : ι → ι → ℝ) (x : ι) :
    ultrametricDist S d x x = 0 := by
  rw [ultrametricDist_def]; split
  · next h => exact absurd rfl h.1
  · rfl

/-- Outside `S` on the left, `ultrametricDist S d x y = 0`. -/
lemma ultrametricDist_of_notMem_left {S : Finset ι} (d : ι → ι → ℝ) {x : ι} (hx : x ∉ S)
    (y : ι) : ultrametricDist S d x y = 0 := by
  rw [ultrametricDist_def]; split
  · next h => exact absurd h.2.1 hx
  · rfl

/-- Outside `S` on the right, `ultrametricDist S d x y = 0`. -/
lemma ultrametricDist_of_notMem_right {S : Finset ι} (d : ι → ι → ℝ) (x : ι) {y : ι}
    (hy : y ∉ S) : ultrametricDist S d x y = 0 := by
  rw [ultrametricDist_def]; split
  · next h => exact absurd h.2.2 hy
  · rfl

private lemma chainMaxStep_nonneg {S : Finset ι} {d : ι → ι → ℝ}
    (hnonneg : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ d a b) :
    ∀ (c : List ι), (∀ z ∈ c, z ∈ S) → 0 ≤ chainMaxStep d c
  | [], _ => le_rfl | [_], _ => le_rfl
  | [a, b], hsub => hnonneg a (hsub a (by simp)) b (hsub b (by simp))
  | a :: b :: _ :: _, hsub => le_max_of_le_left (hnonneg a (hsub a (by simp)) b (hsub b (by simp)))

/-- Nonnegativity of `ultrametricDist` whenever `d` is nonnegative on `S`. -/
theorem ultrametricDist_nonneg {S : Finset ι} {d : ι → ι → ℝ}
    (hnonneg : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ d a b) (x y : ι) : 0 ≤ ultrametricDist S d x y := by
  rw [ultrametricDist_def]; split
  · exact Finset.le_inf' _ _ fun c hc ↦
      chainMaxStep_nonneg hnonneg c ((mem_nodupChains S x y c).mp hc).1
  · exact le_rfl

private lemma chainMaxStep_append_singleton (d : ι → ι → ℝ) :
    ∀ (a b : ι) (tl : List ι) (w z : ι), (b :: tl).getLast? = some w →
      chainMaxStep d ((a :: b :: tl) ++ [z]) = max (chainMaxStep d (a :: b :: tl)) (d w z)
  | _, b, [], w, _, hw => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hw; subst hw; rfl
  | a, b, c :: tl, w, z, hw => by
    have ih := chainMaxStep_append_singleton d b c tl w z (by simpa using hw)
    change max (d a b) (chainMaxStep d ((b :: c :: tl) ++ [z])) =
      max (max (d a b) (chainMaxStep d (b :: c :: tl))) (d w z)
    rw [ih, max_assoc]

private lemma chainMaxStep_reverse {S : Finset ι} {d : ι → ι → ℝ}
    (hsym : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a) :
    ∀ (c : List ι), (∀ z ∈ c, z ∈ S) → chainMaxStep d c.reverse = chainMaxStep d c
  | [], _ => rfl | [_], _ => rfl
  | [a, b], hsub => hsym b (hsub b (by simp)) a (hsub a (by simp))
  | a :: b :: c' :: tl, hsub => by
    have ih := chainMaxStep_reverse hsym (b :: c' :: tl)
      (fun z hz ↦ hsub z (List.mem_cons_of_mem a hz))
    obtain ⟨u, v, rest, hrev⟩ : ∃ u v rest, (b :: c' :: tl).reverse = u :: v :: rest := by
      have hlen : 2 ≤ (b :: c' :: tl).reverse.length := by simp
      rcases hrev_eq : (b :: c' :: tl).reverse with _ | ⟨u, _ | ⟨v, rest⟩⟩
      · simp [hrev_eq] at hlen
      · simp [hrev_eq] at hlen
      · exact ⟨u, v, rest, rfl⟩
    have hlast : (v :: rest).getLast? = some b := by
      have h1 : (u :: v :: rest).getLast? = some b := by rw [← hrev, List.getLast?_reverse]; rfl
      simpa using h1
    calc chainMaxStep d (a :: b :: c' :: tl).reverse
        = chainMaxStep d ((u :: v :: rest) ++ [a]) := by rw [List.reverse_cons, hrev]
      _ = max (chainMaxStep d (u :: v :: rest)) (d b a) :=
          chainMaxStep_append_singleton d u v rest b a hlast
      _ = max (chainMaxStep d (b :: c' :: tl)) (d a b) := by
          rw [← hrev, ih, hsym b (hsub b (by simp)) a (hsub a (by simp))]
      _ = chainMaxStep d (a :: b :: c' :: tl) := by rw [max_comm]; rfl

private lemma reverse_mem_nodupChains {S : Finset ι} {x y : ι} {c : List ι}
    (hc : c ∈ nodupChains S x y) : c.reverse ∈ nodupChains S y x := by
  obtain ⟨hsub, hnodup, hhead, hlast⟩ := (mem_nodupChains S x y c).mp hc; rw [mem_nodupChains]
  exact ⟨fun z hz ↦ hsub z (List.mem_reverse.mp hz), List.nodup_reverse.mpr hnodup,
    by rw [List.head?_reverse, hlast], by rw [List.getLast?_reverse, hhead]⟩

/-- Symmetry of `ultrametricDist` whenever `d` is symmetric on `S`. -/
theorem ultrametricDist_symm {S : Finset ι} {d : ι → ι → ℝ}
    (hsym : ∀ a ∈ S, ∀ b ∈ S, d a b = d b a) (x y : ι) :
    ultrametricDist S d x y = ultrametricDist S d y x := by
  by_cases h : x ≠ y ∧ x ∈ S ∧ y ∈ S
  · rw [ultrametricDist_eq_inf'_of_ne d h.2.1 h.2.2 h.1,
      ultrametricDist_eq_inf'_of_ne d h.2.2 h.2.1 h.1.symm]
    refine le_antisymm (Finset.le_inf' _ _ fun c hc ↦ ?_) (Finset.le_inf' _ _ fun c hc ↦ ?_)
    · rw [← chainMaxStep_reverse hsym c ((mem_nodupChains S y x c).mp hc).1]
      exact Finset.inf'_le (chainMaxStep d) (reverse_mem_nodupChains hc)
    · rw [← chainMaxStep_reverse hsym c ((mem_nodupChains S x y c).mp hc).1]
      exact Finset.inf'_le (chainMaxStep d) (reverse_mem_nodupChains hc)
  · rw [ultrametricDist_def, ultrametricDist_def]; split
    · next hxy => exact absurd hxy h
    · split
      · next hyx => exact absurd ⟨hyx.1.symm, hyx.2.2, hyx.2.1⟩ h
      · rfl

/-- Sub-dominance $u^*_{S, d}(x, y) \le d(x, y)$ for distinct points $x, y \in S$. -/
theorem ultrametricDist_le_of_ne {S : Finset ι} (d : ι → ι → ℝ) {x y : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : ultrametricDist S d x y ≤ d x y := by
  rw [ultrametricDist_eq_inf'_of_ne d hx hy hne]
  exact Finset.inf'_le (chainMaxStep d) (pair_mem_nodupChains hx hy hne)

private def IsStepChain (R : ι → ι → Prop) : List ι → Prop
  | [] => True | [_] => True | a :: b :: tl => R a b ∧ IsStepChain R (b :: tl)

private lemma isStepChain_append_singleton {R : ι → ι → Prop} {b z : ι} :
    ∀ (c : List ι), c.getLast? = some b → IsStepChain R c → R b z → IsStepChain R (c ++ [z])
  | [], hlast, _, _ => by simp at hlast
  | [_], hlast, _, hbz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast; exact ⟨hbz, trivial⟩
  | _ :: a' :: tl, hlast, ⟨haa', htl⟩, hbz =>
    ⟨haa', isStepChain_append_singleton (a' :: tl) (by simpa using hlast) htl hbz⟩

private lemma isStepChain_prefix_of_append {R : ι → ι → Prop} (z : ι) (c₂ : List ι) :
    ∀ (c₁ : List ι), IsStepChain R (c₁ ++ z :: c₂) → IsStepChain R (c₁ ++ [z])
  | [], _ => trivial | [_], ⟨haz, _⟩ => ⟨haz, trivial⟩
  | _ :: b :: tl, ⟨hab, htl⟩ => ⟨hab, isStepChain_prefix_of_append z c₂ (b :: tl) htl⟩

private lemma exists_nodupChain_of_reflTransGen {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    {x y : ι} (hx : x ∈ S) (hrel : Relation.ReflTransGen (SingleLinkStep S d δ) x y) :
    ∃ c ∈ nodupChains S x y, IsStepChain (SingleLinkStep S d δ) c := by
  classical
  induction hrel with
  | refl =>
    exact ⟨[x], (mem_nodupChains S x x [x]).mpr ⟨by simp [hx], List.nodup_singleton x, rfl, rfl⟩,
      trivial⟩
  | @tail b w _ hbw ih =>
    obtain ⟨c, hc, hchain⟩ := ih
    obtain ⟨hsub, hnodup, hhead, hlast⟩ := (mem_nodupChains S x b c).mp hc
    by_cases hw : w ∈ c
    · obtain ⟨c₁, c₂, rfl⟩ := List.append_of_mem hw
      refine ⟨c₁ ++ [w], (mem_nodupChains S x w _).mpr ⟨?_, ?_, ?_, by simp⟩,
        isStepChain_prefix_of_append w c₂ c₁ hchain⟩
      · intro z hz; rcases List.mem_append.mp hz with hz₁ | hzw
        · exact hsub z (List.mem_append_left _ hz₁)
        · exact (List.mem_singleton.mp hzw) ▸ hbw.2.1
      · exact hnodup.sublist
          (List.Sublist.append_left (List.singleton_sublist.mpr List.mem_cons_self) c₁)
      · cases c₁ <;> simpa using hhead
    · refine ⟨c ++ [w], (mem_nodupChains S x w _).mpr ⟨?_, ?_, ?_, by simp⟩,
        isStepChain_append_singleton c hlast hchain hbw⟩
      · intro z hz; rcases List.mem_append.mp hz with hzc | hzw
        · exact hsub z hzc
        · exact (List.mem_singleton.mp hzw) ▸ hbw.2.1
      · rw [List.nodup_append]; exact ⟨hnodup, List.nodup_singleton w, fun z hzc _ hz' heq ↦
          hw ((heq.trans (List.mem_singleton.mp hz')) ▸ hzc)⟩
      · cases c with | nil => simp at hhead | cons _ _ => simpa using hhead

private lemma chainMaxStep_le_of_isStepChain {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} :
    ∀ (c : List ι), 2 ≤ c.length → IsStepChain (SingleLinkStep S d δ) c → chainMaxStep d c ≤ δ
  | [], hlen, _ => by simp at hlen | [_], hlen, _ => by simp at hlen
  | [_, _], _, ⟨hab, _⟩ => hab.2.2
  | _ :: b :: c' :: tl, _, ⟨hab, htl⟩ =>
    max_le hab.2.2 (chainMaxStep_le_of_isStepChain (b :: c' :: tl) (by simp) htl)

private lemma reflTransGen_of_chainMaxStep_le {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ} :
    ∀ (c : List ι) (x y : ι),
      (∀ z ∈ c, z ∈ S) → c.head? = some x → c.getLast? = some y → 2 ≤ c.length →
      chainMaxStep d c ≤ δ → Relation.ReflTransGen (SingleLinkStep S d δ) x y
  | [], _, _, _, hhead, _, _, _ => by simp at hhead
  | [_], _, _, _, _, _, hlen, _ => by simp at hlen
  | [a, b], _, _, hsub, hhead, hlast, _, hmax => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact Relation.ReflTransGen.single ⟨hsub _ (by simp), hsub _ (by simp), hmax⟩
  | a :: b :: c' :: tl, _, y, hsub, hhead, hlast, _, hmax => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [chainMaxStep_cons_cons_cons, max_le_iff] at hmax
    exact (Relation.ReflTransGen.single ⟨hsub _ (by simp), hsub _ (by simp), hmax.1⟩).trans
      (reflTransGen_of_chainMaxStep_le (b :: c' :: tl) b y
        (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) rfl (by simpa using hlast) (by simp) hmax.2)

/-- **Threshold reachability duality**: for any $x, y \in S$ and nonnegative threshold
$\delta \ge 0$, $y \in C_{S, d, \delta}(x)$ holds if and only if $u^*_{S, d}(x, y) \le \delta$. -/
theorem mem_singleLinkCluster_iff_ultrametricDist_le {S : Finset ι} {d : ι → ι → ℝ} {δ : ℝ}
    {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (hδ : 0 ≤ δ) :
    y ∈ singleLinkCluster S d δ x ↔ ultrametricDist S d x y ≤ δ := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ (ultrametricDist_self S d x).trans_le hδ, fun _ ↦ self_mem_singleLinkCluster hx⟩
  · rw [ultrametricDist_eq_inf'_of_ne d hx hy hxy]
    constructor
    · intro hmem
      obtain ⟨c, hc, hchain⟩ :=
        exists_nodupChain_of_reflTransGen hx (((mem_singleLinkCluster S d δ x y).mp hmem).2.2)
      obtain ⟨_, _, hhead, hlast⟩ := (mem_nodupChains S x y c).mp hc
      exact (Finset.inf'_le (chainMaxStep d) hc).trans
        (chainMaxStep_le_of_isStepChain c (two_le_length_of_head_last_ne hxy hhead hlast) hchain)
    · intro hinf
      obtain ⟨c, hc, hmin⟩ :=
        Finset.exists_mem_eq_inf' (nodupChains_nonempty_of_ne hx hy hxy) (chainMaxStep d)
      obtain ⟨hsub, _, hhead, hlast⟩ := (mem_nodupChains S x y c).mp hc
      exact (mem_singleLinkCluster S d δ x y).mpr
        ⟨hx, hy, reflTransGen_of_chainMaxStep_le c x y hsub hhead hlast
          (two_le_length_of_head_last_ne hxy hhead hlast) (hmin ▸ hinf)⟩

/-- **Strong ultrametric inequality**: when `d` is nonnegative on `S`, for all $x, y, z \in S$,
$u^*_{S, d}(x, z) \le \max(u^*_{S, d}(x, y), u^*_{S, d}(y, z))$. -/
theorem ultrametricDist_le_max {S : Finset ι} {d : ι → ι → ℝ}
    (hnonneg : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ d a b) {x y z : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ultrametricDist S d x z ≤ max (ultrametricDist S d x y) (ultrametricDist S d y z) := by
  let δ : ℝ := max (ultrametricDist S d x y) (ultrametricDist S d y z)
  have hδ : 0 ≤ δ := (ultrametricDist_nonneg hnonneg x y).trans (le_max_left _ _)
  have hxy : SingleLinkRel S d δ x y := (mem_singleLinkCluster S d δ x y).mp
    ((mem_singleLinkCluster_iff_ultrametricDist_le hx hy hδ).mpr (le_max_left _ _))
  have hyz : SingleLinkRel S d δ y z := (mem_singleLinkCluster S d δ y z).mp
    ((mem_singleLinkCluster_iff_ultrametricDist_le hy hz hδ).mpr (le_max_right _ _))
  exact (mem_singleLinkCluster_iff_ultrametricDist_le hx hz hδ).mp
    ((mem_singleLinkCluster S d δ x z).mpr (hxy.trans hyz))

private lemma le_chainMaxStep_of_sub_ultrametric {S : Finset ι} {d u : ι → ι → ℝ}
    (hu_le : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a b ≤ d a b)
    (hu_ultra : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, u a c ≤ max (u a b) (u b c)) :
    ∀ (chain : List ι) (x y : ι),
      (∀ z ∈ chain, z ∈ S) → chain.Nodup → chain.head? = some x → chain.getLast? = some y →
      2 ≤ chain.length → u x y ≤ chainMaxStep d chain
  | [], _, _, _, _, _, _, hlen => by simp at hlen
  | [_], _, _, _, _, _, _, hlen => by simp at hlen
  | [a, b], _, _, hsub, hnodup, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact hu_le a (hsub a (by simp)) b (hsub b (by simp)) (by simpa using hnodup)
  | a :: b :: c' :: tl, _, y, hsub, hnodup, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.nodup_cons] at hnodup
    have hab : a ≠ b := fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
    have ha : a ∈ S := hsub a (by simp); have hb : b ∈ S := hsub b (by simp)
    have hlast' : (b :: c' :: tl).getLast? = some y := by simpa using hlast
    have hy : y ∈ S := hsub y (List.mem_cons_of_mem a (List.mem_of_getLast? hlast'))
    exact (hu_ultra a ha b hb y hy).trans (max_le_max (hu_le a ha b hb hab)
      (le_chainMaxStep_of_sub_ultrametric hu_le hu_ultra (b :: c' :: tl) b y
        (fun z hz ↦ hsub z (List.mem_cons_of_mem a hz)) hnodup.2 rfl hlast' (by simp)))

/-- **Maximal sub-ultrametricity**: any `u : ι → ι → ℝ` satisfying $u(a, a) \le 0$ on `S`,
$u(a, b) \le d(a, b)$ for distinct $a, b \in S$, and $u(a, c) \le \max(u(a, b), u(b, c))$ on `S` is
dominated pointwise on `S` by `ultrametricDist S d`. -/
theorem le_ultrametricDist {S : Finset ι} {d u : ι → ι → ℝ}
    (hu_diag : ∀ a ∈ S, u a a ≤ 0) (hu_le : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a b ≤ d a b)
    (hu_ultra : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, u a c ≤ max (u a b) (u b c))
    {x y : ι} (hx : x ∈ S) (hy : y ∈ S) : u x y ≤ ultrametricDist S d x y := by
  by_cases hxy : x = y
  · subst hxy; rw [ultrametricDist_self]; exact hu_diag x hx
  · rw [ultrametricDist_eq_inf'_of_ne d hx hy hxy]; refine Finset.le_inf' _ _ fun c hc ↦ ?_
    obtain ⟨hsub, hnodup, hhead, hlast⟩ := (mem_nodupChains S x y c).mp hc
    exact le_chainMaxStep_of_sub_ultrametric hu_le hu_ultra c x y hsub hnodup hhead hlast
      (two_le_length_of_head_last_ne hxy hhead hlast)
end MinimaxUltrametric

/-! ### Section 4: Dendrogram Merge-Height Gaps and Planar Euclidean Benchmark -/

section DendrogramGaps

/-- Consecutive merge-height increment $\Delta_i(h) := h_{i+1} - h_i$ along $m + 1$ heights. -/
def dendrogramGap {m : ℕ} (heights : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  heights i.succ - heights i.castSucc

lemma dendrogramGap_def {m : ℕ} (heights : Fin (m + 1) → ℝ) :
    dendrogramGap heights = fun i ↦ heights i.succ - heights i.castSucc := rfl

@[simp, grind =]
lemma dendrogramGap_apply {m : ℕ} (heights : Fin (m + 1) → ℝ) (i : Fin m) :
    dendrogramGap heights i = heights i.succ - heights i.castSucc := rfl

/-- Nonnegativity of `dendrogramGap` for any monotone sequence of threshold heights. -/
theorem dendrogramGap_nonneg {m : ℕ} {heights : Fin (m + 1) → ℝ} (hmono : Monotone heights)
    (i : Fin m) : 0 ≤ dendrogramGap heights i := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))

/-- Telescoping sum identity $\sum_{i=0}^{m-1} \Delta_i(h) = h_m - h_0$ for merge-height gaps. -/
theorem sum_dendrogramGap {m : ℕ} (heights : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, dendrogramGap heights i = heights (Fin.last m) - heights 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; have hprev := ih (heights ∘ Fin.castSucc)
    simp only [Function.comp_apply, dendrogramGap_apply, Fin.succ_castSucc, Fin.castSucc_zero,
      Fin.succ_last] at hprev ⊢
    linarith

/-- Whenever $m \ge 1$, some index $i \in \mathrm{Fin}\,m$ maximizes `dendrogramGap heights`. -/
theorem exists_max_dendrogramGap {m : ℕ} (hm : 0 < m) (heights : Fin (m + 1) → ℝ) :
    ∃ i : Fin m, ∀ j : Fin m, dendrogramGap heights j ≤ dendrogramGap heights i := by
  have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (dendrogramGap heights)
    ⟨Classical.choice hne, Finset.mem_univ _⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Whenever `0 < dendrogramGap heights i`, the midpoint lies strictly inside $(h_i, h_{i+1})$. -/
theorem midpoint_mem_Ioo_of_dendrogramGap_pos {m : ℕ} {heights : Fin (m + 1) → ℝ} {i : Fin m}
    (hpos : 0 < dendrogramGap heights i) :
    (heights i.castSucc + heights i.succ) / 2 ∈ Set.Ioo (heights i.castSucc) (heights i.succ) := by
  rw [dendrogramGap_apply] at hpos; exact ⟨by linarith, by linarith⟩

/-- **Partition persistence across gap-free intervals**: when no pairwise dissimilarity on `S` lies
in $(a, b)$, `singleLinkPartition S d δ = singleLinkPartition S d a` for all $\delta \in [a, b)$. -/
theorem singleLinkPartition_eq_of_mem_Ico {ι : Type*} {S : Finset ι} {d : ι → ι → ℝ} {a b δ : ℝ}
    (hgap : ∀ x ∈ S, ∀ y ∈ S, d x y < b → d x y ≤ a) (hδ : δ ∈ Set.Ico a b) :
    singleLinkPartition S d δ = singleLinkPartition S d a := by
  have hstep_eq : SingleLinkStep S d δ = SingleLinkStep S d a := by
    ext x y; simp only [singleLinkStep_iff]
    exact ⟨fun ⟨hx, hy, hd⟩ ↦ ⟨hx, hy, hgap x hx y hy (hd.trans_lt hδ.2)⟩,
      fun ⟨hx, hy, hd⟩ ↦ ⟨hx, hy, hd.trans hδ.1⟩⟩
  have hclus_eq : ∀ x : ι, singleLinkCluster S d δ x = singleLinkCluster S d a x := fun x ↦ by
    ext y; simp only [mem_singleLinkCluster, singleLinkRel_iff, hstep_eq]
  ext C; simp only [mem_singleLinkPartition, hclus_eq]

/-- **Cluster-count persistence across gap-free intervals**: when no pairwise dissimilarity on `S`
lies in $(a, b)$, `singleLinkCount S d δ = singleLinkCount S d a` for all $\delta \in [a, b)$. -/
theorem singleLinkCount_eq_of_mem_Ico {ι : Type*} {S : Finset ι} {d : ι → ι → ℝ} {a b δ : ℝ}
    (hgap : ∀ x ∈ S, ∀ y ∈ S, d x y < b → d x y ≤ a) (hδ : δ ∈ Set.Ico a b) :
    singleLinkCount S d δ = singleLinkCount S d a := by
  rw [singleLinkCount_apply, singleLinkCount_apply, singleLinkPartition_eq_of_mem_Ico hgap hδ]
end DendrogramGaps

section PlanarBenchmark

/-- First-coordinate vector $(0, 1, 10, 11)$ for the planar four-point single-linkage benchmark. -/
def planarFourPointCoord : Fin 4 → ℝ := ![0, 1, 10, 11]

/-- Indexed family of four points $(0, 0), (1, 0), (10, 0), (11, 0)$ in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def planarFourPoint (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  !₂[planarFourPointCoord i, 0]

/-- Concrete four-point benchmark set $\{(0, 0), (1, 0), (10, 0), (11, 0)\} \subseteq
\mathbb{R}^2$ realized in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarFourPointSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.image (Fin 4) (EuclideanSpace ℝ (Fin 2))
    (Classical.typeDecidableEq _) planarFourPoint Finset.univ

private lemma dist_planarFourPoint (i j : Fin 4) :
    dist (planarFourPoint i) (planarFourPoint j) =
      |planarFourPointCoord i - planarFourPointCoord j| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp only [planarFourPoint, Real.dist_eq]
  change √(|planarFourPointCoord i - planarFourPointCoord j| ^ 2 + |(0 : ℝ) - 0| ^ 2) = _
  rw [sub_self, abs_zero, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private lemma planarFourPoint_injective : Function.Injective planarFourPoint := by
  intro i j hij
  have hd : dist (planarFourPoint i) (planarFourPoint j) = 0 := by rw [hij, dist_self]
  rw [dist_planarFourPoint, abs_eq_zero, sub_eq_zero] at hd
  fin_cases i <;> fin_cases j <;> simp [planarFourPointCoord] at hd ⊢

private lemma mem_planarFourPointSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarFourPointSet ↔ ∃ i : Fin 4, planarFourPoint i = p := by
  rw [planarFourPointSet, @Finset.mem_image]; simp

private lemma planarFourPoint_mem (i : Fin 4) : planarFourPoint i ∈ planarFourPointSet :=
  (mem_planarFourPointSet_iff _).mpr ⟨i, rfl⟩

private lemma planarFourPoint_step {δ : ℝ} {i j : Fin 4}
    (h : |planarFourPointCoord i - planarFourPointCoord j| ≤ δ) :
    SingleLinkRel planarFourPointSet dist δ (planarFourPoint i) (planarFourPoint j) :=
  SingleLinkRel.of_step
    ⟨planarFourPoint_mem i, planarFourPoint_mem j, (dist_planarFourPoint i j).trans_le h⟩

private lemma planarFourPoint_chain_of_nine_le {δ : ℝ} (hδ : 9 ≤ δ) (i : Fin 4) :
    SingleLinkRel planarFourPointSet dist δ (planarFourPoint 0) (planarFourPoint i) := by
  have h01 := planarFourPoint_step (i := 0) (j := 1) (by norm_num [planarFourPointCoord]; linarith)
  have h12 := planarFourPoint_step (i := 1) (j := 2) (by norm_num [planarFourPointCoord]; linarith)
  have h23 := planarFourPoint_step (i := 2) (j := 3) (by norm_num [planarFourPointCoord]; linarith)
  fin_cases i
  · exact SingleLinkRel.refl_of_mem (planarFourPoint_mem 0)
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23

/-- The planar four-point benchmark set has cardinality `4`. -/
theorem card_planarFourPointSet : planarFourPointSet.card = 4 := by
  classical
  have heq : planarFourPointSet = Finset.univ.image planarFourPoint := by
    rw [planarFourPointSet]; congr 1; exact Subsingleton.elim _ _
  rw [heq, Finset.card_image_of_injective Finset.univ planarFourPoint_injective]; simp

/-- At threshold $\delta = 1/2$, `planarFourPointSet` decomposes into `4` isolated clusters. -/
theorem singleLinkCount_planarFourPointSet_half :
    singleLinkCount planarFourPointSet dist (1 / 2 : ℝ) = 4 := by
  rw [singleLinkCount_eq_card, card_planarFourPointSet]
  intro x hx y hy hne
  obtain ⟨i, rfl⟩ := (mem_planarFourPointSet_iff x).mp hx
  obtain ⟨j, rfl⟩ := (mem_planarFourPointSet_iff y).mp hy
  have hij : i ≠ j := fun h ↦ hne (congrArg planarFourPoint h)
  rw [dist_planarFourPoint]
  fin_cases i <;> fin_cases j <;> simp_all [planarFourPointCoord] <;> norm_num

private lemma not_singleLinkRel_left_right {δ : ℝ} (hδ : δ < 9) {i j : Fin 4}
    (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    ¬ SingleLinkRel planarFourPointSet dist δ (planarFourPoint i) (planarFourPoint j) := by
  rintro ⟨_, _, hchain⟩
  have hstay : ∀ {p q : EuclideanSpace ℝ (Fin 2)},
      Relation.ReflTransGen (SingleLinkStep planarFourPointSet dist δ) p q →
      (∃ k : Fin 4, (k = 0 ∨ k = 1) ∧ planarFourPoint k = p) →
      ∃ k : Fin 4, (k = 0 ∨ k = 1) ∧ planarFourPoint k = q := by
    intro p q hpq hp
    induction hpq with
    | refl => exact hp
    | @tail b c _ hbc ih =>
      obtain ⟨k₁, hk₁, rfl⟩ := ih
      obtain ⟨k₂, rfl⟩ := (mem_planarFourPointSet_iff c).mp hbc.2.1
      refine ⟨k₂, ?_, rfl⟩; by_contra hk₂
      have hdist := (dist_planarFourPoint k₁ k₂).symm.trans_le hbc.2.2
      have hge9 : (9 : ℝ) ≤ |planarFourPointCoord k₁ - planarFourPointCoord k₂| := by
        fin_cases k₁ <;> fin_cases k₂ <;> simp_all [planarFourPointCoord] <;> norm_num
      linarith
  obtain ⟨k, hk, heq⟩ := hstay hchain ⟨i, hi, rfl⟩
  have hkj : k = j := planarFourPoint_injective heq; subst hkj
  rcases hk with rfl | rfl <;> rcases hj with h | h <;> simp at h

/-- At threshold $\delta = 2$, `planarFourPointSet` forms `2` clusters $\{(0, 0), (1, 0)\}$ and
$\{(10, 0), (11, 0)\}$. -/
theorem singleLinkCount_planarFourPointSet_two :
    singleLinkCount planarFourPointSet dist 2 = 2 := by
  classical
  let C₀ := singleLinkCluster planarFourPointSet dist 2 (planarFourPoint 0)
  let C₂ := singleLinkCluster planarFourPointSet dist 2 (planarFourPoint 2)
  have hsym : ∀ x ∈ planarFourPointSet, ∀ y ∈ planarFourPointSet, dist x y = dist y x :=
    fun x _ y _ ↦ dist_comm x y
  have hC01 : C₀ = singleLinkCluster planarFourPointSet dist 2 (planarFourPoint 1) :=
    (mem_singleLinkCluster_iff_eq hsym (planarFourPoint_mem 0)).mp
      ((mem_singleLinkCluster _ _ _ _ _).mpr
        (planarFourPoint_step (by norm_num [planarFourPointCoord])))
  have hC23 : C₂ = singleLinkCluster planarFourPointSet dist 2 (planarFourPoint 3) :=
    (mem_singleLinkCluster_iff_eq hsym (planarFourPoint_mem 2)).mp
      ((mem_singleLinkCluster _ _ _ _ _).mpr
        (planarFourPoint_step (by norm_num [planarFourPointCoord])))
  have hpart : singleLinkPartition planarFourPointSet dist 2 = {C₀, C₂} := by
    ext C; simp only [mem_singleLinkPartition, mem_planarFourPointSet_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl hC01.symm
      · exact Or.inr rfl
      · exact Or.inr hC23.symm
    · rintro (rfl | rfl)
      · exact ⟨planarFourPoint 0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨planarFourPoint 2, ⟨2, rfl⟩, rfl⟩
  have hne : C₀ ≠ C₂ := by
    intro heq
    have hmem : planarFourPoint 2 ∈ C₂ := self_mem_singleLinkCluster (planarFourPoint_mem 2)
    rw [← heq] at hmem
    exact not_singleLinkRel_left_right (by norm_num : (2 : ℝ) < 9) (Or.inl rfl) (Or.inl rfl)
      ((mem_singleLinkCluster _ _ _ _ _).mp hmem)
  rw [singleLinkCount_apply, hpart, Finset.card_pair hne]

/-- At threshold $\delta = 10$, single-linkage chaining merges `planarFourPointSet` into `1`
connected cluster even though $\mathrm{dist}((0, 0), (11, 0)) = 11 > 10$. -/
theorem singleLinkCount_planarFourPointSet_ten :
    singleLinkCount planarFourPointSet dist 10 = 1 := by
  have hsym : ∀ x ∈ planarFourPointSet, ∀ y ∈ planarFourPointSet, dist x y = dist y x :=
    fun x _ y _ ↦ dist_comm x y
  have hall := planarFourPoint_chain_of_nine_le (by norm_num : (9 : ℝ) ≤ 10)
  have hC0 : singleLinkCluster planarFourPointSet dist 10 (planarFourPoint 0) =
      planarFourPointSet := by
    ext p; simp only [mem_singleLinkCluster]; refine ⟨fun h ↦ h.2.1, fun hp ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (mem_planarFourPointSet_iff p).mp hp; exact hall i
  have hpart : singleLinkPartition planarFourPointSet dist 10 = {planarFourPointSet} := by
    ext C; simp only [mem_singleLinkPartition, Finset.mem_singleton]
    refine ⟨?_, fun hC ↦ ⟨planarFourPoint 0, planarFourPoint_mem 0, hC ▸ hC0⟩⟩
    rintro ⟨p, hp, rfl⟩; obtain ⟨i, rfl⟩ := (mem_planarFourPointSet_iff p).mp hp
    exact ((mem_singleLinkCluster_iff_eq hsym (planarFourPoint_mem 0)).mp
      ((mem_singleLinkCluster _ _ _ _ _).mpr (hall i))).symm.trans hC0
  rw [singleLinkCount_apply, hpart, Finset.card_singleton]

/-- On `planarFourPointSet`, the minimax path ultrametric between `(0, 0)` and `(11, 0)` equals
`9`. -/
theorem ultrametricDist_planarFourPointSet_zero_three :
    ultrametricDist planarFourPointSet dist (planarFourPoint 0) (planarFourPoint 3) = 9 := by
  apply le_antisymm
  · rw [← mem_singleLinkCluster_iff_ultrametricDist_le
      (planarFourPoint_mem 0) (planarFourPoint_mem 3) (by norm_num : (0 : ℝ) ≤ 9),
      mem_singleLinkCluster]
    exact planarFourPoint_chain_of_nine_le le_rfl 3
  · by_contra! hlt
    let δ : ℝ := max 0 (ultrametricDist planarFourPointSet dist
      (planarFourPoint 0) (planarFourPoint 3))
    have hmem : planarFourPoint 3 ∈
        singleLinkCluster planarFourPointSet dist δ (planarFourPoint 0) :=
      (mem_singleLinkCluster_iff_ultrametricDist_le
        (planarFourPoint_mem 0) (planarFourPoint_mem 3) (le_max_left _ _)).mpr (le_max_right _ _)
    exact not_singleLinkRel_left_right (max_lt (by norm_num) hlt) (Or.inl rfl) (Or.inr rfl)
      ((mem_singleLinkCluster _ _ _ _ _).mp hmem)

/-- Strict sub-dominance witness: on `planarFourPointSet`, the minimax ultrametric distance `9`
between `(0, 0)` and `(11, 0)` is strictly smaller than their Euclidean distance `11`. -/
theorem ultrametricDist_planarFourPointSet_lt_dist :
    ultrametricDist planarFourPointSet dist (planarFourPoint 0) (planarFourPoint 3) <
      dist (planarFourPoint 0) (planarFourPoint 3) := by
  rw [ultrametricDist_planarFourPointSet_zero_three, dist_planarFourPoint]
  norm_num [planarFourPointCoord]

end PlanarBenchmark

end ProbabilityTheory
