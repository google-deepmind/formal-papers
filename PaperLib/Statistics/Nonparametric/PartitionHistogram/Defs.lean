module

public import Mathlib.Order.Setoid.Partition
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Partition Mesh, Cell-Average Differentiation, and Partition Histogram Estimators: Definitions

This module introduces measurable set partitions, choice-free partition cell lookup, extended-real
and real partition meshes, local Lebesgue-type cell-average differentiation at continuity points,
atomless cell-measure vanishing, real-valued empirical finite-measure evaluation helpers built on
`TauCeti.Probability.empiricalFiniteMeasure`, and the partition histogram density estimator together
with its measurability and unit normalization $\int_E f_S(x)\,\mathrm{d}\nu(x) = 1$.

## Main definitions

- `PaperLib.ProbabilityTheory.IsMeasurableSetPartition`: predicate that a family of subsets is a
  partition into measurable sets.
- `PaperLib.ProbabilityTheory.partitionCell`: choice-free canonical lookup cell of a set family
  containing a point $x$.
- `PaperLib.ProbabilityTheory.partitionEMesh`, `PaperLib.ProbabilityTheory.setPartitionMesh`:
  supremum of extended and real cell diameters across a family of sets.
- `PaperLib.ProbabilityTheory.partitionHistogram`: partition histogram density estimator
  $f_S(x) = \widehat{\nu}_{\mathrm{emp}}(S)(C_P(x)) / \nu_{\mathbb{R}}(C_P(x))$ on a measurable
  space over an arbitrary finite sample family.

## Main results

- `PaperLib.ProbabilityTheory.tendsto_partitionEMesh_zero_iff_tendsto_setPartitionMesh_zero`:
  equivalence between vanishing extended mesh and vanishing real mesh along arbitrary filters under
  eventual finiteness (and unconditionally on bounded pseudo-metric spaces).
- `PaperLib.ProbabilityTheory.tendsto_inv_measureReal_mul_setIntegral_of_tendsto_partitionEMesh`:
  local Lebesgue-type cell-average convergence
  $(\nu_{\mathbb{R}}(C_k))^{-1} \int_{C_k} f\,\mathrm{d}\nu \to f(x)$ at continuity points under
  vanishing extended mesh.
- `PaperLib.ProbabilityTheory.tendsto_measure_zero_of_tendsto_ediam`: vanishing cell measure under
  finite atomless measures along shrinking cells.
- `PaperLib.ProbabilityTheory.empiricalFiniteMeasure_real_apply`: real-valued evaluation of
  `TauCeti.Probability.empiricalFiniteMeasure` on a measurable set as an indicator average.
- `PaperLib.ProbabilityTheory.measurable_partitionHistogram`: spatial measurability of the
  partition histogram density estimator over arbitrary measurable partitions without countability
  assumptions.
- `PaperLib.ProbabilityTheory.integral_partitionHistogram_eq_one`: unit normalization
  $\int_E f_S(x)\,\mathrm{d}\nu(x) = 1$.

## References

- B. L. S. Prakasa Rao, *Nonparametric Functional Estimation*, Academic Press, 1983,
  doi:10.1016/c2013-0-11326-8.
- L. Györfi, M. Kohler, A. Krzyżak, and H. Walk, *A Distribution-Free Theory of Nonparametric
  Regression*, Springer Series in Statistics, Springer-Verlag, New York, 2002,
  doi:10.1007/b97848.
- D. W. Scott, *Multivariate Density Estimation*, John Wiley & Sons, 2015,
  doi:10.1002/9781118575574.
- B. W. Silverman, *Density Estimation for Statistics and Data Analysis*, Routledge / Chapman &
  Hall, 2018, doi:10.1201/9781315140919.
* Yury Zabegaev, Inga Berre, Eirik Keilegavlen, *Data-driven linear solver selection and
  performance tuning for multiphysics simulations in porous media*, arXiv:2510.04920 (2025)
  (source licensed under CC BY 4.0).
-/

public section

section MeasurablePartitions

namespace PaperLib.ProbabilityTheory

variable {E : Type*}

/-- A collection $P$ of subsets of a measurable space $E$ is a measurable partition if $P$ is a
setoid partition of $E$ (`Setoid.IsPartition P`) and every cell $C \in P$ is measurable. -/
def IsMeasurableSetPartition [MeasurableSpace E] (P : Set (Set E)) : Prop :=
  Setoid.IsPartition P ∧ ∀ C ∈ P, MeasurableSet C

/-- Unfolding lemma for `IsMeasurableSetPartition`. -/
lemma isMeasurableSetPartition_def [MeasurableSpace E] (P : Set (Set E)) :
    IsMeasurableSetPartition P = (Setoid.IsPartition P ∧ ∀ C ∈ P, MeasurableSet C) := by
  rfl

/-- Characterization of `IsMeasurableSetPartition`. -/
@[grind =]
lemma isMeasurableSetPartition_iff [MeasurableSpace E] {P : Set (Set E)} :
    IsMeasurableSetPartition P ↔ Setoid.IsPartition P ∧ ∀ C ∈ P, MeasurableSet C :=
  Iff.rfl

/-- Every measurable partition of $E$ is a setoid partition of $E$. -/
lemma IsMeasurableSetPartition.isPartition [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) : Setoid.IsPartition P :=
  hP.1

/-- Every cell belonging to a measurable partition of $E$ is a measurable set. -/
lemma IsMeasurableSetPartition.measurableSet [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) {C : Set E} (hC : C ∈ P) : MeasurableSet C :=
  hP.2 C hC

/-- Distinct cells of a measurable partition of $E$ are pairwise disjoint. -/
lemma IsMeasurableSetPartition.pairwiseDisjoint [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) : P.PairwiseDisjoint id :=
  hP.1.pairwiseDisjoint

/-- The union of all cells in a measurable partition of $E$ covers the entire space $E$. -/
lemma IsMeasurableSetPartition.sUnion_eq_univ [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) : ⋃₀ P = Set.univ :=
  hP.1.sUnion_eq_univ

/-- Every cell belonging to a measurable partition of $E$ is nonempty. -/
lemma IsMeasurableSetPartition.nonempty_of_mem [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) {C : Set E} (hC : C ∈ P) : C.Nonempty :=
  Setoid.nonempty_of_mem_partition hP.1 hC

/-- Any pairwise-disjoint collection $P$ of measurable subsets covering $E$ and excluding
$\emptyset$ is a measurable partition of $E$. -/
lemma isMeasurableSetPartition_of_pairwiseDisjoint [MeasurableSpace E] {P : Set (Set E)}
    (hdisj : P.PairwiseDisjoint id) (hcov : ∀ x : E, ∃ C ∈ P, x ∈ C) (hemp : ∅ ∉ P)
    (hmeas : ∀ C ∈ P, MeasurableSet C) : IsMeasurableSetPartition P :=
  ⟨hdisj.isPartition_of_exists_of_ne_empty hcov hemp, hmeas⟩

/-- A collection $P$ of subsets of $E$ is a measurable partition of $E$ if and only if
$\emptyset \notin P$, $P$ is pairwise disjoint, $\bigcup P = E$, and every $C \in P$ is
measurable. -/
lemma isMeasurableSetPartition_iff_pairwiseDisjoint [MeasurableSpace E] {P : Set (Set E)} :
    IsMeasurableSetPartition P ↔
      ∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧ ∀ C ∈ P, MeasurableSet C :=
  ⟨fun hP ↦ ⟨hP.1.1, hP.pairwiseDisjoint, hP.sUnion_eq_univ, hP.2⟩,
    fun ⟨hemp, hdisj, hcov, hmeas⟩ ↦ isMeasurableSetPartition_of_pairwiseDisjoint hdisj
      (fun x ↦ Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)) hemp hmeas⟩

/-- An indexed family $B : \iota \to \mathrm{Set}\,E$ of nonempty measurable sets covering $E$ such
that overlapping members coincide ($B_i \cap B_j \ne \emptyset \implies B_i = B_j$) induces a
measurable partition `Set.range B`. -/
lemma isMeasurableSetPartition_range [MeasurableSpace E] {ι : Type*} {B : ι → Set E}
    (hmeas : ∀ i, MeasurableSet (B i)) (hne : ∀ i, (B i).Nonempty)
    (hdisj : ∀ i j, (B i ∩ B j).Nonempty → B i = B j) (hcov : (⋃ i, B i) = Set.univ) :
    IsMeasurableSetPartition (Set.range B) := by
  refine isMeasurableSetPartition_of_pairwiseDisjoint ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp (mt (hdisj i j) hij))
  · intro x
    rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x) with ⟨i, hi⟩
    exact ⟨B i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨i, hi⟩
    exact (hne i).ne_empty hi
  · rintro _ ⟨i, rfl⟩
    exact hmeas i

/-- An indexed family $B : \iota \to \mathrm{Set}\,E$ of nonempty, pairwise-disjoint, measurable
sets covering $E$ induces a measurable partition `Set.range B`. -/
lemma isMeasurableSetPartition_range_of_pairwiseDisjoint [MeasurableSpace E] {ι : Type*}
    {B : ι → Set E} (hmeas : ∀ i, MeasurableSet (B i)) (hne : ∀ i, (B i).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcov : (⋃ i, B i) = Set.univ) :
    IsMeasurableSetPartition (Set.range B) :=
  isMeasurableSetPartition_range hmeas hne
    (fun _ _ ⟨_, hxi, hxj⟩ ↦
      congrArg B (by_contra fun hij ↦ Set.disjoint_left.mp (hdisj hij) hxi hxj)) hcov

/-- On $\mathbb{R}$ equipped with its Borel $\sigma$-algebra, the two complementary rays
$(-\infty, 0]$ and $(0, \infty)$ form a measurable partition. -/
theorem isMeasurableSetPartition_real_halfLines :
    IsMeasurableSetPartition ({Set.Iic (0 : ℝ), Set.Ioi (0 : ℝ)} : Set (Set ℝ)) := by
  refine isMeasurableSetPartition_of_pairwiseDisjoint ?_ ?_ ?_ ?_
  · rintro A (rfl | rfl) B (rfl | rfl) hAB
    · exact (hAB rfl).elim
    · exact Set.Iic_disjoint_Ioi le_rfl
    · exact (Set.Iic_disjoint_Ioi le_rfl).symm
    · exact (hAB rfl).elim
  · exact fun x ↦ if hx : x ≤ 0 then ⟨Set.Iic 0, Or.inl rfl, hx⟩
      else ⟨Set.Ioi 0, Or.inr rfl, not_le.mp hx⟩
  · rintro (h | h)
    · exact Set.notMem_empty (0 : ℝ) (h ▸ (le_rfl : (0 : ℝ) ≤ 0))
    · exact Set.notMem_empty (1 : ℝ) ((Set.mem_singleton_iff.mp h) ▸ (zero_lt_one : (0 : ℝ) < 1))
  · rintro C (rfl | rfl)
    · exact measurableSet_Iic
    · exact measurableSet_Ioi

/-- On $\mathbb{R}$ equipped with its Borel $\sigma$-algebra, the overlapping closed rays
$(-\infty, 1]$ and $[0, \infty)$ do not form a measurable partition. -/
theorem not_isMeasurableSetPartition_Iic_one_Ici_zero :
    ¬ IsMeasurableSetPartition ({Set.Iic (1 : ℝ), Set.Ici (0 : ℝ)} : Set (Set ℝ)) := by
  intro h
  have hdisj := h.pairwiseDisjoint (Or.inl rfl) (Or.inr rfl) (by
    intro heq
    have hmem : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    rw [← heq] at hmem
    norm_num at hmem)
  exact Set.disjoint_left.mp hdisj (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- There exists a nontrivial measurable space admitting a two-cell measurable partition. -/
theorem exists_nontrivial_isMeasurableSetPartition :
    ∃ (E : Type) (_ : MeasurableSpace E) (_ : Nontrivial E) (P : Set (Set E)),
      IsMeasurableSetPartition P :=
  ⟨ℝ, inferInstance, inferInstance, {Set.Iic 0, Set.Ioi 0}, isMeasurableSetPartition_real_halfLines⟩

/-- There exists a nontrivial measurable space and a nonempty family of measurable sets that is not
a measurable partition. -/
theorem exists_nontrivial_not_isMeasurableSetPartition :
    ∃ (E : Type) (_ : MeasurableSpace E) (_ : Nontrivial E) (P : Set (Set E)),
      ¬ IsMeasurableSetPartition P :=
  ⟨ℝ, inferInstance, inferInstance, {Set.Iic 1, Set.Ici 0},
    not_isMeasurableSetPartition_Iic_one_Ici_zero⟩

/-- Choice-free lookup of the cell in $P$ containing $x$, defined as the union of all $C \in P$
with $x \in C$. When $P$ is pairwise disjoint and $x \in C \in P$, this coincides with $C$. -/
def partitionCell (P : Set (Set E)) (x : E) : Set E :=
  ⋃₀ {C : Set E | C ∈ P ∧ x ∈ C}

/-- Unfolding lemma for `partitionCell`. -/
lemma partitionCell_def (P : Set (Set E)) (x : E) :
    partitionCell P x = ⋃₀ {C : Set E | C ∈ P ∧ x ∈ C} := by
  rfl

/-- Membership characterization for `partitionCell`: `y ∈ partitionCell P x` iff some cell in `P`
contains both `x` and `y`. -/
@[grind =]
lemma mem_partitionCell_iff {P : Set (Set E)} {x y : E} :
    y ∈ partitionCell P x ↔ ∃ C ∈ P, x ∈ C ∧ y ∈ C := by
  simp only [partitionCell, Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨C, ⟨hCP, hxC⟩, hyC⟩ ↦ ⟨C, hCP, hxC, hyC⟩,
    fun ⟨C, hCP, hxC, hyC⟩ ↦ ⟨C, ⟨hCP, hxC⟩, hyC⟩⟩

/-- The lookup cell of the empty set family at any point $x \in E$ is empty. -/
@[simp, grind =]
lemma partitionCell_empty (x : E) : partitionCell (∅ : Set (Set E)) x = ∅ := by
  ext y
  simp [mem_partitionCell_iff]

/-- For a pairwise-disjoint family $P$ of subsets of $E$, if $x \in C \in P$, then the lookup cell
`partitionCell P x` equals $C$. -/
lemma partitionCell_eq_of_mem {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id)
    {C : Set E} (hCP : C ∈ P) {x : E} (hx : x ∈ C) :
    partitionCell P x = C := by
  ext y
  rw [mem_partitionCell_iff]
  refine ⟨fun ⟨C', hC'P, hxC', hyC'⟩ ↦ ?_, fun hy ↦ ⟨C, hCP, hx, hy⟩⟩
  have h_eq : C' = C := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hC'P hCP hne) hxC' hx
  exact h_eq ▸ hyC'

/-- For any setoid partition $P$ of $E$, every point $x \in E$ belongs to `partitionCell P x`. -/
lemma self_mem_partitionCell {P : Set (Set E)} (hP : Setoid.IsPartition P) (x : E) :
    x ∈ partitionCell P x := by
  obtain ⟨C, ⟨hCP, hxC⟩, -⟩ := hP.2 x
  exact mem_partitionCell_iff.mpr ⟨C, hCP, hxC, hxC⟩

/-- For any setoid partition $P$ of $E$, `partitionCell P x` belongs to $P$ for every $x \in E$. -/
lemma partitionCell_mem {P : Set (Set E)} (hP : Setoid.IsPartition P) (x : E) :
    partitionCell P x ∈ P := by
  obtain ⟨C, ⟨hCP, hxC⟩, -⟩ := hP.2 x
  rwa [partitionCell_eq_of_mem hP.pairwiseDisjoint hCP hxC]

/-- For any measurable partition $P$ of $E$, `partitionCell P x` is measurable for every
$x \in E$. -/
lemma measurableSet_partitionCell [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) (x : E) :
    MeasurableSet (partitionCell P x) :=
  hP.measurableSet (partitionCell_mem hP.isPartition x)

/-- For any setoid partition $P$ of $E$, a point $y \in E$ belongs to `partitionCell P x` if and
only if `partitionCell P y = partitionCell P x`. -/
lemma mem_partitionCell_iff_partitionCell_eq {P : Set (Set E)} (hP : Setoid.IsPartition P)
    {x y : E} :
    y ∈ partitionCell P x ↔ partitionCell P y = partitionCell P x :=
  ⟨fun hy ↦ partitionCell_eq_of_mem hP.pairwiseDisjoint (partitionCell_mem hP x) hy,
    fun heq ↦ heq ▸ self_mem_partitionCell hP y⟩

end PaperLib.ProbabilityTheory

end MeasurablePartitions

section PartitionMesh

open Filter
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Extended-real mesh $\mathrm{emesh}(P) = \sup_{C \in P} \mathrm{ediam}(C) \in [0, \infty]$ of a
collection $P$ of subsets of a space equipped with an extended distance. -/
noncomputable def partitionEMesh {E : Type*} [EDist E] (P : Set (Set E)) : ℝ≥0∞ :=
  sSup (Metric.ediam '' P)

/-- Unfolding lemma for `partitionEMesh`. -/
lemma partitionEMesh_def {E : Type*} [EDist E] (P : Set (Set E)) :
    partitionEMesh P = sSup (Metric.ediam '' P) := by
  rfl

/-- The extended partition mesh of the empty family of sets is zero. -/
@[simp, grind =]
lemma partitionEMesh_empty {E : Type*} [EDist E] :
    partitionEMesh (∅ : Set (Set E)) = 0 := by
  simp [partitionEMesh]

/-- The extended partition mesh of a singleton family $\{C\}$ equals the extended diameter
$\mathrm{ediam}(C)$. -/
@[simp, grind =]
lemma partitionEMesh_singleton {E : Type*} [EDist E] (C : Set E) :
    partitionEMesh ({C} : Set (Set E)) = Metric.ediam C := by
  simp [partitionEMesh]

/-- Extended partition mesh is monotone with respect to inclusion of set families
$P \subseteq Q$. -/
lemma partitionEMesh_mono {E : Type*} [EDist E] {P Q : Set (Set E)} (hPQ : P ⊆ Q) :
    partitionEMesh P ≤ partitionEMesh Q :=
  sSup_le_sSup (Set.image_mono hPQ)

/-- Every cell $C \in P$ has extended diameter bounded above by `partitionEMesh P`. -/
lemma ediam_le_partitionEMesh {E : Type*} [EDist E] {P : Set (Set E)} {C : Set E} (hC : C ∈ P) :
    Metric.ediam C ≤ partitionEMesh P :=
  le_sSup ⟨C, hC, rfl⟩

/-- For a pairwise-disjoint family $P$ and any point $x \in \bigcup P$, the lookup cell
`partitionCell P x` has extended diameter bounded above by `partitionEMesh P`. -/
lemma ediam_partitionCell_le_partitionEMesh {E : Type*} [EDist E] {P : Set (Set E)}
    (hdisj : P.PairwiseDisjoint id) {x : E} (hx : x ∈ ⋃₀ P) :
    Metric.ediam (partitionCell P x) ≤ partitionEMesh P := by
  rcases Set.mem_sUnion.mp hx with ⟨C, hCP, hxC⟩
  rw [partitionCell_eq_of_mem hdisj hCP hxC]
  exact ediam_le_partitionEMesh hCP

/-- `partitionEMesh P` is bounded above by $r \in [0, \infty]$ if and only if every cell $C \in P$
satisfies $\mathrm{ediam}(C) \le r$. -/
lemma partitionEMesh_le_iff {E : Type*} [EDist E] {P : Set (Set E)} {r : ℝ≥0∞} :
    partitionEMesh P ≤ r ↔ ∀ C ∈ P, Metric.ediam C ≤ r := by
  simp [partitionEMesh, sSup_le_iff]

/-- On a space equipped with an extended distance, any two points $x, y$ in a common cell $C \in P$
satisfy $\mathrm{edist}(x, y) \le \mathrm{emesh}(P)$. -/
lemma edist_le_partitionEMesh {E : Type*} [EDist E] {P : Set (Set E)} {C : Set E}
    (hC : C ∈ P) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    edist x y ≤ partitionEMesh P :=
  (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl) : edist x y ≤ Metric.ediam C).trans
    (ediam_le_partitionEMesh hC)

/-- Real-valued mesh $\mathrm{mesh}(P) = \sup_{C \in P} \mathrm{diam}(C) \in \mathbb{R}$ of a
collection $P$ of subsets of a pseudo-metric space. Meaningful as an upper bound on pairwise
distances whenever each cell is bounded and $\{\mathrm{diam}(C) \mid C \in P\}$ is bounded
above. -/
noncomputable def setPartitionMesh {E : Type*} [PseudoMetricSpace E] (P : Set (Set E)) : ℝ :=
  sSup (Metric.diam '' P)

/-- Unfolding lemma for `setPartitionMesh`. -/
lemma setPartitionMesh_def {E : Type*} [PseudoMetricSpace E] (P : Set (Set E)) :
    setPartitionMesh P = sSup (Metric.diam '' P) := by
  rfl

/-- The real partition mesh of the empty family of sets is zero. -/
@[simp, grind =]
lemma setPartitionMesh_empty {E : Type*} [PseudoMetricSpace E] :
    setPartitionMesh (∅ : Set (Set E)) = 0 := by
  simp [setPartitionMesh]

/-- The real partition mesh of a singleton family $\{C\}$ equals the real diameter
$\mathrm{diam}(C)$. -/
@[simp, grind =]
lemma setPartitionMesh_singleton {E : Type*} [PseudoMetricSpace E] (C : Set E) :
    setPartitionMesh ({C} : Set (Set E)) = Metric.diam C := by
  simp [setPartitionMesh]

/-- On any pseudo-metric space, the real partition mesh `setPartitionMesh P` is nonnegative. -/
lemma setPartitionMesh_nonneg {E : Type*} [PseudoMetricSpace E] (P : Set (Set E)) :
    0 ≤ setPartitionMesh P :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.diam_nonneg

/-- On a bounded pseudo-metric space $E$, the set of real cell diameters
$\{\mathrm{diam}(C) \mid C \in P\}$ is bounded above for every family $P$. -/
lemma bddAbove_image_diam_of_boundedSpace {E : Type*} [PseudoMetricSpace E] [BoundedSpace E]
    (P : Set (Set E)) : BddAbove (Metric.diam '' P) :=
  ⟨Metric.diam (Set.univ : Set E), fun _ ⟨C, _, h⟩ ↦
    h ▸ Metric.diam_mono (Set.subset_univ C) BoundedSpace.bounded_univ⟩

/-- When $\{\mathrm{diam}(C) \mid C \in P\}$ is bounded above, every cell $C \in P$ satisfies
$\mathrm{diam}(C) \le \mathrm{mesh}(P)$. -/
lemma diam_le_setPartitionMesh {E : Type*} [PseudoMetricSpace E] {P : Set (Set E)}
    (hbdd : BddAbove (Metric.diam '' P)) {C : Set E} (hC : C ∈ P) :
    Metric.diam C ≤ setPartitionMesh P :=
  le_csSup hbdd ⟨C, hC, rfl⟩

/-- Real partition mesh is monotone with respect to inclusion $P \subseteq Q$ whenever
$\{\mathrm{diam}(C) \mid C \in Q\}$ is bounded above. -/
lemma setPartitionMesh_mono {E : Type*} [PseudoMetricSpace E] {P Q : Set (Set E)}
    (hbdd : BddAbove (Metric.diam '' Q)) (hPQ : P ⊆ Q) :
    setPartitionMesh P ≤ setPartitionMesh Q := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simpa using setPartitionMesh_nonneg Q
  · exact csSup_le_csSup hbdd (hP.image _) (Set.image_mono hPQ)

/-- On a pseudo-metric space, if $\{\mathrm{diam}(C) \mid C \in P\}$ is bounded above and
$C \in P$ is metrically bounded, any two points $x, y \in C$ satisfy
$d(x, y) \le \mathrm{mesh}(P)$. -/
lemma dist_le_setPartitionMesh {E : Type*} [PseudoMetricSpace E] {P : Set (Set E)}
    (hbdd : BddAbove (Metric.diam '' P)) {C : Set E} (hCP : C ∈ P)
    (hC : Bornology.IsBounded C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    dist x y ≤ setPartitionMesh P :=
  (Metric.dist_le_diam_of_mem hC hx hy).trans (diam_le_setPartitionMesh hbdd hCP)

/-- On a bounded pseudo-metric space, any two points $x, y$ in a common cell $C \in P$ satisfy
$d(x, y) \le \mathrm{mesh}(P)$. -/
lemma dist_le_setPartitionMesh_of_boundedSpace {E : Type*} [PseudoMetricSpace E] [BoundedSpace E]
    {P : Set (Set E)} {C : Set E} (hCP : C ∈ P) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    dist x y ≤ setPartitionMesh P :=
  dist_le_setPartitionMesh (bddAbove_image_diam_of_boundedSpace P) hCP
    (BoundedSpace.bounded_univ.subset (Set.subset_univ C)) hx hy

/-- On a pseudo-metric space, whenever `partitionEMesh P` is finite, the canonical image of the real
mesh `setPartitionMesh P` in $[0, \infty]$ coincides with `partitionEMesh P`. -/
theorem ofReal_setPartitionMesh_eq_partitionEMesh {E : Type*} [PseudoMetricSpace E]
    {P : Set (Set E)} (hfin : partitionEMesh P ≠ ⊤) :
    ENNReal.ofReal (setPartitionMesh P) = partitionEMesh P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · have hle : ∀ C ∈ P, Metric.diam C ≤ (partitionEMesh P).toReal := fun C hC ↦
      ENNReal.toReal_mono hfin (ediam_le_partitionEMesh hC)
    refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
      (partitionEMesh_le_iff.mpr fun C hC ↦ ?_)
    · exact csSup_le (hP.image _) fun _ ⟨C, hC, h⟩ ↦ h ▸ hle C hC
    · rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin (ediam_le_partitionEMesh hC))]
      exact ENNReal.ofReal_le_ofReal
        (diam_le_setPartitionMesh ⟨(partitionEMesh P).toReal, fun _ ⟨D, hD, h⟩ ↦ h ▸ hle D hD⟩ hC)

/-- On a bounded pseudo-metric space, the canonical image of `setPartitionMesh P` in $[0, \infty]$
coincides with `partitionEMesh P` for every family $P$ of subsets of $E$. -/
theorem ofReal_setPartitionMesh_eq_partitionEMesh_of_boundedSpace {E : Type*} [PseudoMetricSpace E]
    [BoundedSpace E] (P : Set (Set E)) :
    ENNReal.ofReal (setPartitionMesh P) = partitionEMesh P :=
  ofReal_setPartitionMesh_eq_partitionEMesh (ne_top_of_le_ne_top
    BoundedSpace.bounded_univ.ediam_ne_top
    (partitionEMesh_le_iff.mpr fun C _ ↦ Metric.ediam_mono (Set.subset_univ C)))

/-- Equivalence between vanishing extended mesh `partitionEMesh (P k) → 0` and vanishing real mesh
`setPartitionMesh (P k) → 0` along a filter $l$ whenever `partitionEMesh (P k)` is eventually
finite. -/
theorem tendsto_partitionEMesh_zero_iff_tendsto_setPartitionMesh_zero {E : Type*}
    [PseudoMetricSpace E] {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)}
    (hfin : ∀ᶠ k in l, partitionEMesh (P k) ≠ ⊤) :
    Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0) ↔
      Tendsto (fun k ↦ setPartitionMesh (P k)) l (𝓝 0) := by
  have heq : (fun k ↦ ENNReal.ofReal (setPartitionMesh (P k))) =ᶠ[l]
      fun k ↦ partitionEMesh (P k) :=
    hfin.mono fun _ hk ↦ ofReal_setPartitionMesh_eq_partitionEMesh hk
  refine ⟨fun he ↦ ?_, fun hm ↦ ?_⟩
  · have hto : (fun k ↦ (partitionEMesh (P k)).toReal) =ᶠ[l] fun k ↦ setPartitionMesh (P k) :=
      hfin.mono fun k hk ↦ by
        dsimp
        rw [← ofReal_setPartitionMesh_eq_partitionEMesh hk,
          ENNReal.toReal_ofReal (setPartitionMesh_nonneg (P k))]
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he).congr' hto
  · simpa using (ENNReal.tendsto_ofReal hm).congr' heq

/-- On a bounded pseudo-metric space (in particular, any compact metric space), vanishing extended
mesh `partitionEMesh (P k) → 0` and vanishing real mesh `setPartitionMesh (P k) → 0` along a filter
$l$ are unconditionally equivalent for every indexed collection of subset families $P$. -/
theorem tendsto_partitionEMesh_zero_iff_tendsto_setPartitionMesh_zero_of_boundedSpace {E : Type*}
    [PseudoMetricSpace E] [BoundedSpace E] {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} :
    Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0) ↔
      Tendsto (fun k ↦ setPartitionMesh (P k)) l (𝓝 0) :=
  tendsto_partitionEMesh_zero_iff_tendsto_setPartitionMesh_zero
    (Filter.Eventually.of_forall fun _ ↦ ne_top_of_le_ne_top
      BoundedSpace.bounded_univ.ediam_ne_top
      (partitionEMesh_le_iff.mpr fun C _ ↦ Metric.ediam_mono (Set.subset_univ C)))

end PaperLib.ProbabilityTheory

end PartitionMesh

section CellAverageDifferentiation

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Local Lebesgue-type cell-average differentiation along measurable cells of vanishing extended
diameter along a filter $l$: if eventually $x \in C_k$, $C_k$ is measurable,
$0 < \nu(C_k) < \infty$, $f$ is integrable on $C_k$, $\mathrm{ediam}(C_k) \to 0$, and $f$ is
continuous at $x$, then $(\nu_{\mathbb{R}}(C_k))^{-1} \int_{C_k} f\,\mathrm{d}\nu \to f(x)$. -/
theorem tendsto_inv_measureReal_mul_setIntegral_of_tendsto_ediam {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {ι : Type*} {l : Filter ι}
    {C : ι → Set E} {x : E}
    (hx : ∀ᶠ k in l, x ∈ C k) (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    {f : E → ℝ} (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ (ν.real (C k))⁻¹ * ∫ t in C k, f t ∂ν) l (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnhds : {t : E | |f t - f x| ≤ ε / 2} ∈ 𝓝 x := by
    have h1 : ∀ᶠ t in 𝓝 x, dist (f t) (f x) < ε / 2 :=
      (Metric.tendsto_nhds.mp hcont.tendsto) (ε / 2) (half_pos hε)
    exact h1.mono fun t ht ↦ (Real.dist_eq (f t) (f x) ▸ ht).le
  rcases EMetric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
  have hdiam_lt : ∀ᶠ k in l, Metric.ediam (C k) < δ :=
    hdiam.eventually (gt_mem_nhds hδ_pos)
  filter_upwards [hx, hmeas, hpos, hfin, hdiam_lt, hint] with k hxk hmeask hposk hfink hdiamk hintk
  have hreal_pos : 0 < ν.real (C k) := ENNReal.toReal_pos hposk.ne' hfink
  have h_const_int : IntegrableOn (fun _ ↦ f x) (C k) ν := integrableOn_const hfink
  have h_fx_eq : f x = (ν.real (C k))⁻¹ * ∫ _ in C k, f x ∂ν := by
    rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hreal_pos.ne']
  rw [Real.dist_eq, h_fx_eq, ← mul_sub, ← integral_sub hintk h_const_int, abs_mul,
    abs_of_pos (inv_pos.mpr hreal_pos)]
  have h_sub_ball : ∀ t ∈ C k, |f t - f x| ≤ ε / 2 := fun t ht ↦
    hδ_sub ((Metric.edist_le_ediam_of_mem ht hxk).trans_lt hdiamk)
  have h_norm_le : ‖∫ t in C k, (f t - f x) ∂ν‖ ≤ (ε / 2) * ν.real (C k) := by
    refine norm_setIntegral_le_of_norm_le_const hfink.lt_top fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact h_sub_ball t ht
  rw [← Real.norm_eq_abs]
  calc (ν.real (C k))⁻¹ * ‖∫ t in C k, (f t - f x) ∂ν‖
    _ ≤ (ν.real (C k))⁻¹ * ((ε / 2) * ν.real (C k)) :=
      mul_le_mul_of_nonneg_left h_norm_le (inv_nonneg.mpr hreal_pos.le)
    _ = ε / 2 := by field_simp [hreal_pos.ne']
    _ < ε := half_lt_self hε

/-- Local Lebesgue-type cell-average differentiation along partition cells under vanishing extended
partition mesh `partitionEMesh (P k) → 0` along a filter $l$. -/
theorem tendsto_inv_measureReal_mul_setIntegral_of_tendsto_partitionEMesh {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {ι : Type*} {l : Filter ι}
    {P : ι → Set (Set E)} {C : ι → Set E} {x : E}
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hmesh : Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0))
    {f : E → ℝ} (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ (ν.real (C k))⁻¹ * ∫ t in C k, f t ∂ν) l (𝓝 (f x)) := by
  refine tendsto_inv_measureReal_mul_setIntegral_of_tendsto_ediam hx hmeas hpos hfin ?_ hcont hint
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmesh
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  exact hCP.mono fun _ hk ↦ ediam_le_partitionEMesh hk

/-- Local Lebesgue-type cell-average differentiation on a bounded pseudo-metric space under
vanishing real partition mesh `setPartitionMesh (P k) → 0` along a filter $l$. -/
theorem tendsto_inv_measureReal_mul_setIntegral_of_tendsto_setPartitionMesh {E : Type*}
    [PseudoMetricSpace E] [BoundedSpace E] [MeasurableSpace E] {ν : Measure E}
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {x : E}
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hmesh : Tendsto (fun k ↦ setPartitionMesh (P k)) l (𝓝 0))
    {f : E → ℝ} (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ (ν.real (C k))⁻¹ * ∫ t in C k, f t ∂ν) l (𝓝 (f x)) :=
  tendsto_inv_measureReal_mul_setIntegral_of_tendsto_partitionEMesh hCP hx hmeas hpos hfin
    (tendsto_partitionEMesh_zero_iff_tendsto_setPartitionMesh_zero_of_boundedSpace.mpr hmesh)
    hcont hint

/-- On an extended metric space with measurable open sets, any finite atomless measure assigns
vanishing measure along $l$ to cells $C_k \ni x$ whose extended diameters tend to zero along $l$. -/
theorem tendsto_measure_zero_of_tendsto_ediam {E : Type*} [EMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {ι : Type*} {l : Filter ι} {C : ι → Set E} {x : E} (hx : ∀ᶠ k in l, x ∈ C k)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0)) :
    Tendsto (fun k ↦ μ (C k)) l (𝓝 0) := by
  let B : ℕ → Set E := fun n ↦ Metric.closedEBall x (1 / ((n : ℝ≥0∞) + 1))
  have hB_meas : ∀ n : ℕ, NullMeasurableSet (B n) μ :=
    fun _ ↦ Metric.isClosed_closedEBall.measurableSet.nullMeasurableSet
  have hB_anti : Antitone B := fun m n hmn ↦
    Metric.closedEBall_subset_closedEBall
      (ENNReal.div_le_div_left (by gcongr) (1 : ℝ≥0∞))
  have hB_inter : (⋂ n : ℕ, B n) = {x} := by
    ext y
    simp only [Set.mem_iInter, B, Metric.mem_closedEBall, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ edist_le_zero.mp ?_, fun hy n ↦ by simp [hy]⟩
    by_contra hpos_y
    have hpos' : 0 < edist y x := not_le.mp hpos_y
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos'.ne'
    have hle := hy n
    rw [one_div] at hle
    have hinv : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
    exact not_lt_of_ge (hle.trans hinv) hn
  have hB_tendsto : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top μ (B 0)⟩
    rwa [hB_inter, measure_singleton] at h
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hB_tendsto ε hε).exists_forall_of_atTop
  have hr_pos : (0 : ℝ≥0∞) < 1 / ((N : ℝ≥0∞) + 1) := by
    rw [one_div, ENNReal.inv_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩
  have hdiam_lt : ∀ᶠ k in l, Metric.ediam (C k) < 1 / ((N : ℝ≥0∞) + 1) :=
    hdiam.eventually (gt_mem_nhds hr_pos)
  filter_upwards [hx, hdiam_lt] with k hxk hdiamk
  have hsub : C k ⊆ B N := fun y hy ↦
    Metric.mem_closedEBall.mpr ((Metric.edist_le_ediam_of_mem hy hxk).trans hdiamk.le)
  exact (measure_mono hsub).trans (hN N le_rfl)

/-- On an extended metric space with measurable open sets, any finite atomless measure $\mu$
assigns vanishing real-valued measure $\mu_{\mathbb{R}}(C_k) \to 0$ along $l$ to cells $C_k \ni x$
whose extended diameters tend to zero along $l$. -/
theorem tendsto_measureReal_zero_of_tendsto_ediam {E : Type*} [EMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {ι : Type*} {l : Filter ι} {C : ι → Set E} {x : E} (hx : ∀ᶠ k in l, x ∈ C k)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0)) :
    Tendsto (fun k ↦ μ.real (C k)) l (𝓝 0) := by
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_zero_of_tendsto_ediam hx hdiam)

end PaperLib.ProbabilityTheory

end CellAverageDifferentiation

section PartitionHistogramNormalization

open MeasureTheory

namespace PaperLib.ProbabilityTheory

variable {E : Type*}

/-- For a measurable set $B \subseteq E$ and a finite sample $S : \kappa \to E$, the real-valued
empirical measure of $B$ equals the sample average of the indicator of $B$. -/
theorem empiricalFiniteMeasure_real_apply [MeasurableSpace E] {κ : Type*} [Fintype κ]
    (S : κ → E) {B : Set E} (hB : MeasurableSet B) :
    (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : κ, B.indicator (fun _ ↦ (1 : ℝ)) (S j) := by
  rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hB,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : S j ∈ B <;> simp [hj]
  · intro j _
    by_cases hj : S j ∈ B <;> simp [hj]

/-- On an empty index type $\kappa$, the real-valued empirical finite measure of any set $B$ is
zero. -/
@[grind =]
theorem empiricalFiniteMeasure_real_of_isEmpty [MeasurableSpace E] {κ : Type*} [Fintype κ]
    [IsEmpty κ] (S : κ → E) (B : Set E) :
    (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B = 0 := by
  simp

/-- The real-valued empirical finite measure of any set $B \subseteq E$ is nonnegative. -/
theorem empiricalFiniteMeasure_real_nonneg [MeasurableSpace E] {κ : Type*} [Fintype κ]
    (S : κ → E) (B : Set E) :
    0 ≤ (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B :=
  measureReal_nonneg

/-- The real-valued empirical finite measure of any set $B \subseteq E$ is at most $1$. -/
theorem empiricalFiniteMeasure_real_le_one [MeasurableSpace E] {κ : Type*} [Fintype κ]
    (S : κ → E) (B : Set E) :
    (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B ≤ 1 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [empiricalFiniteMeasure_real_of_isEmpty]
    exact zero_le_one
  · exact measureReal_le_one

/-- For a nonempty finite index type $\kappa$, a measurable set $B \subseteq E$, and any scalar
$c \in \mathbb{R}$, subtracting $c$ from the real-valued empirical measure of $B$ averages the
centered indicators $\mathbf{1}_B(S_j) - c$. -/
theorem empiricalFiniteMeasure_real_sub_eq_inv_mul_sum [MeasurableSpace E] {κ : Type*}
    [Fintype κ] [Nonempty κ] (S : κ → E) {B : Set E} (hB : MeasurableSet B) (c : ℝ) :
    (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B - c =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : κ, (B.indicator (fun _ ↦ (1 : ℝ)) (S j) - c) := by
  have hcard_ne : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [empiricalFiniteMeasure_real_apply S hB, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hcard_ne]

/-- Evaluation of the real-valued empirical finite measure on a measurable set $B \subseteq E$
depends measurably on the sample family $S : \kappa \to E$. -/
theorem measurable_empiricalFiniteMeasure_real_apply [MeasurableSpace E] {κ : Type*} [Fintype κ]
    {B : Set E} (hB : MeasurableSet B) :
    Measurable (fun S : κ → E ↦
      (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B) := by
  simp_rw [empiricalFiniteMeasure_real_apply _ hB]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.indicator hB).comp (measurable_pi_apply j))

/-- Under the product measure $\mu^{\otimes \kappa}$ of a probability measure $\mu$ over a nonempty
finite index type $\kappa$, the expectation of the real-valued empirical measure of a measurable
event $B \subseteq E$ equals $\mu_{\mathbb{R}}(B)$. -/
theorem integral_empiricalFiniteMeasure_real_pi [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [Nonempty κ] {B : Set E}
    (hB : MeasurableSet B) :
    ∫ S : κ → E, (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B
      ∂Measure.pi (fun _ : κ ↦ μ) = μ.real B := by
  have h_int : ∀ j ∈ (Finset.univ : Finset κ),
      Integrable (fun S : κ → E ↦ B.indicator (fun _ ↦ (1 : ℝ)) (S j))
        (Measure.pi fun _ : κ ↦ μ) := fun j _ ↦
    (measurePreserving_eval (fun _ : κ ↦ μ) j).integrable_comp_of_integrable
      ((integrable_const (1 : ℝ)).indicator hB)
  simp_rw [empiricalFiniteMeasure_real_apply _ hB]
  rw [integral_const_mul, integral_finsetSum Finset.univ h_int]
  have h_coord : ∀ j ∈ (Finset.univ : Finset κ),
      ∫ S : κ → E, B.indicator (fun _ ↦ (1 : ℝ)) (S j) ∂Measure.pi (fun _ : κ ↦ μ) =
        μ.real B := fun j _ ↦ by
    have hmp := measurePreserving_eval (fun _ : κ ↦ μ) j
    have hg : Integrable (B.indicator fun _ ↦ (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hB
    have h_ae : AEStronglyMeasurable (B.indicator fun _ ↦ (1 : ℝ))
        ((Measure.pi fun _ : κ ↦ μ).map (Function.eval j)) :=
      hmp.map_eq.symm ▸ hg.aestronglyMeasurable
    rw [← integral_map (measurable_pi_apply j).aemeasurable h_ae, hmp.map_eq,
      integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl h_coord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The partition histogram density estimator
$f_S(x) = \widehat{\nu}_{\mathrm{emp}}(S)(C_P(x)) / \nu_{\mathbb{R}}(C_P(x))$ evaluated at
$x \in E$ from a finite sample $S : \kappa \to E$, a set family $P$, and a reference measure $\nu$
on a measurable space $E$. Totalized to $0$ when $\kappa$ is empty or
$\nu_{\mathbb{R}}(C_P(x)) = 0$. -/
noncomputable def partitionHistogram [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    {κ : Type*} [Fintype κ] (S : κ → E) (x : E) : ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real (partitionCell P x) /
    ν.real (partitionCell P x)

/-- Unfolding lemma for `partitionHistogram`. -/
lemma partitionHistogram_def [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    {κ : Type*} [Fintype κ] (S : κ → E) :
    partitionHistogram P ν S =
      fun x ↦ (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real (partitionCell P x) /
        ν.real (partitionCell P x) := by
  rfl

/-- Pointwise evaluation of `partitionHistogram`. -/
@[simp, grind =]
lemma partitionHistogram_apply [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    {κ : Type*} [Fintype κ] (S : κ → E) (x : E) :
    partitionHistogram P ν S x =
      (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real (partitionCell P x) /
        ν.real (partitionCell P x) := by
  rfl

/-- On an empty index type $\kappa$, the partition histogram estimator evaluates identically to
zero. -/
@[grind =]
lemma partitionHistogram_of_isEmpty [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    {κ : Type*} [Fintype κ] [IsEmpty κ] (S : κ → E) (x : E) :
    partitionHistogram P ν S x = 0 := by
  simp

/-- On an empty sample `S : Fin 0 → E` of size $N = 0$, the partition histogram estimator evaluates
identically to zero. -/
lemma partitionHistogram_zero [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    (S : Fin 0 → E) (x : E) :
    partitionHistogram P ν S x = 0 :=
  partitionHistogram_of_isEmpty P ν S x

/-- For a pairwise-disjoint family $P$ and a point $x \in C \in P$, the partition histogram at $x$
reduces to $\widehat{\nu}_{\mathrm{emp}}(S)(C) / \nu_{\mathbb{R}}(C)$. -/
lemma partitionHistogram_eq_of_mem [MeasurableSpace E] {P : Set (Set E)}
    (hdisj : P.PairwiseDisjoint id) (ν : Measure E) {κ : Type*} [Fintype κ] (S : κ → E)
    {C : Set E} (hCP : C ∈ P) {x : E} (hx : x ∈ C) :
    partitionHistogram P ν S x =
      (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C / ν.real C := by
  rw [partitionHistogram_apply, partitionCell_eq_of_mem hdisj hCP hx]

/-- For a pairwise-disjoint family $P$ and a point $x$ in a measurable cell $C \in P$, the
partition histogram at $x$ equals the normalized empirical indicator sum over $C$ divided by
$\nu_{\mathbb{R}}(C)$. -/
lemma partitionHistogram_eq_sum_indicator_of_mem [MeasurableSpace E] {P : Set (Set E)}
    (hdisj : P.PairwiseDisjoint id) (ν : Measure E) {κ : Type*} [Fintype κ] (S : κ → E)
    {C : Set E} (hCP : C ∈ P) (hC : MeasurableSet C) {x : E} (hx : x ∈ C) :
    partitionHistogram P ν S x =
      (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : κ, C.indicator (fun _ ↦ (1 : ℝ)) (S j)) /
        ν.real C := by
  rw [partitionHistogram_eq_of_mem hdisj ν S hCP hx, empiricalFiniteMeasure_real_apply S hC]

/-- The partition histogram estimator is nonnegative at every point $x \in E$. -/
lemma partitionHistogram_nonneg [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    {κ : Type*} [Fintype κ] (S : κ → E) (x : E) :
    0 ≤ partitionHistogram P ν S x :=
  div_nonneg (empiricalFiniteMeasure_real_nonneg S _) measureReal_nonneg

/-- At every point $x \in E$, the partition histogram estimator is bounded above by
$(\nu_{\mathbb{R}}(C_P(x)))^{-1}$. -/
lemma partitionHistogram_le_inv_measureReal [MeasurableSpace E] (P : Set (Set E)) (ν : Measure E)
    {κ : Type*} [Fintype κ] (S : κ → E) (x : E) :
    partitionHistogram P ν S x ≤ (ν.real (partitionCell P x))⁻¹ := by
  simpa only [partitionHistogram_apply, one_div] using
    div_le_div_of_nonneg_right (empiricalFiniteMeasure_real_le_one S _) measureReal_nonneg

/-- Measurability of `partitionHistogram P ν · x` in the sample family $S : \kappa \to E$ whenever
the cell `partitionCell P x` is measurable. -/
theorem measurable_partitionHistogram_sample [MeasurableSpace E] {P : Set (Set E)} (ν : Measure E)
    {κ : Type*} [Fintype κ] {x : E} (hx : MeasurableSet (partitionCell P x)) :
    Measurable (fun S : κ → E ↦ partitionHistogram P ν S x) := by
  simp_rw [partitionHistogram_apply]
  exact (measurable_empiricalFiniteMeasure_real_apply hx).div_const _

/-- For any setoid partition $P$ of $E$ and any sample family $S : \kappa \to E$, the occupied cell
family $\{C_P(S_j) : j \in \kappa\}$ is a subset of $P$. -/
lemma range_partitionCell_subset {P : Set (Set E)} (hP : Setoid.IsPartition P)
    {κ : Type*} (S : κ → E) :
    Set.range (fun j : κ ↦ partitionCell P (S j)) ⊆ P := by
  rintro _ ⟨j, rfl⟩
  exact partitionCell_mem hP (S j)

/-- For any finite index type $\kappa$ and sample $S : \kappa \to E$, the family of occupied lookup
cells $\{C_P(S_j) : j \in \kappa\}$ is finite. -/
lemma finite_range_partitionCell (P : Set (Set E)) {κ : Type*} [Finite κ] (S : κ → E) :
    (Set.range fun j : κ ↦ partitionCell P (S j)).Finite :=
  Set.finite_range _

/-- For any finite sample $S : \kappa \to E$, the cardinality of the occupied cell family
$\{C_P(S_j) : j \in \kappa\}$ is at most $|\kappa|$. -/
lemma ncard_range_partitionCell_le (P : Set (Set E)) {κ : Type*} [Fintype κ] (S : κ → E) :
    (Set.range fun j : κ ↦ partitionCell P (S j)).ncard ≤ Fintype.card κ := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans
    (by simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Std.le_refl])

private lemma partitionHistogram_eq_sum_indicator [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) (ν : Measure E) {κ : Type*} [Fintype κ] (S : κ → E) :
    partitionHistogram P ν S =
      fun x ↦ ∑ C ∈ (finite_range_partitionCell P S).toFinset,
        C.indicator (fun _ ↦
          (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C / ν.real C) x := by
  classical
  let hfin := finite_range_partitionCell P S
  ext x
  obtain ⟨C₀, ⟨hC₀P, hxC₀⟩, -⟩ := hP.isPartition.2 x
  rw [partitionHistogram_eq_of_mem hP.pairwiseDisjoint ν S hC₀P hxC₀]
  by_cases hmem : C₀ ∈ hfin.toFinset
  · rw [Finset.sum_eq_single C₀]
    · simp [hxC₀]
    · intro C hCs hne
      have hCP : C ∈ P := range_partitionCell_subset hP.isPartition S (hfin.mem_toFinset.mp hCs)
      exact Set.indicator_of_notMem
        (Set.disjoint_right.mp (hP.pairwiseDisjoint hCP hC₀P hne) hxC₀) _
    · exact fun hnot ↦ (hnot hmem).elim
  · have hnot_range : C₀ ∉ Set.range (fun j : κ ↦ partitionCell P (S j)) :=
      fun hr ↦ hmem (hfin.mem_toFinset.mpr hr)
    have hz : (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C₀ = 0 := by
      rw [empiricalFiniteMeasure_real_apply S (hP.measurableSet hC₀P),
        Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
          (fun hj ↦ hnot_range ⟨j, partitionCell_eq_of_mem hP.pairwiseDisjoint hC₀P hj⟩) _,
        mul_zero]
    have hsum0 : (∑ C ∈ hfin.toFinset, C.indicator
        (fun _ ↦ (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C /
          ν.real C) x) = 0 :=
      Finset.sum_eq_zero fun C hCs ↦ Set.indicator_of_notMem
        (Set.disjoint_right.mp (hP.pairwiseDisjoint
          (range_partitionCell_subset hP.isPartition S (hfin.mem_toFinset.mp hCs))
          hC₀P (fun heq ↦ hmem (heq ▸ hCs))) hxC₀) _
    rw [hz, zero_div, hsum0]

/-- Over any measurable partition $P$ of $E$, the partition histogram estimator expands at every
$x \in E$ as a finite sum over the occupied cell family $\{C_P(S_j) : j \in \kappa\}$. -/
theorem partitionHistogram_eq_finsum_indicator [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) (ν : Measure E) {κ : Type*} [Fintype κ]
    (S : κ → E) (x : E) :
    partitionHistogram P ν S x =
      ∑ᶠ C ∈ Set.range (fun j : κ ↦ partitionCell P (S j)),
        C.indicator (fun _ ↦
          (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C / ν.real C) x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_range_partitionCell P S),
    congrFun (partitionHistogram_eq_sum_indicator hP ν S) x]

/-- Over any measurable partition $P$ of $E$, `partitionHistogram P ν S` is a measurable function
of $x \in E$ (being supported on finitely many occupied cells). -/
theorem measurable_partitionHistogram [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) (ν : Measure E) {κ : Type*} [Fintype κ] (S : κ → E) :
    Measurable (partitionHistogram P ν S) := by
  rw [partitionHistogram_eq_sum_indicator hP ν S]
  exact Finset.measurable_sum _ fun C hC ↦ measurable_const.indicator
    (hP.measurableSet (range_partitionCell_subset hP.isPartition S
      ((finite_range_partitionCell P S).mem_toFinset.mp hC)))

/-- Over any measurable partition $P$ of $E$ whose cells all have finite $\nu$-measure, the
partition histogram estimator `partitionHistogram P ν S` is $\nu$-integrable for every finite
sample $S : \kappa \to E$. -/
theorem integrable_partitionHistogram [MeasurableSpace E] {P : Set (Set E)}
    (hP : IsMeasurableSetPartition P) {ν : Measure E} (hfin : ∀ C ∈ P, ν C ≠ ⊤)
    {κ : Type*} [Fintype κ] (S : κ → E) :
    Integrable (partitionHistogram P ν S) ν := by
  rw [partitionHistogram_eq_sum_indicator hP ν S]
  refine integrable_finsetSum _ fun C hC ↦ ?_
  have hCP : C ∈ P := range_partitionCell_subset hP.isPartition S
    ((finite_range_partitionCell P S).mem_toFinset.mp hC)
  exact (integrableOn_const (hfin C hCP)).integrable_indicator (hP.measurableSet hCP)

/-- **Unit normalization of the partition histogram estimator**: for any nonempty finite sample
$S : \kappa \to E$ and any measurable partition $P$ of $E$ whose cells all have strictly positive
finite $\nu$-measure, $\int_E f_S(x)\,\mathrm{d}\nu(x) = 1$. -/
theorem integral_partitionHistogram_eq_one [MeasurableSpace E]
    {P : Set (Set E)} (hP : IsMeasurableSetPartition P) {ν : Measure E}
    (hpos : ∀ C ∈ P, 0 < ν C) (hfin : ∀ C ∈ P, ν C ≠ ⊤)
    {κ : Type*} [Fintype κ] [Nonempty κ] (S : κ → E) :
    ∫ x, partitionHistogram P ν S x ∂ν = 1 := by
  classical
  let hfin_r := finite_range_partitionCell P S
  let s : Finset (Set E) := hfin_r.toFinset
  have hsP : ∀ C ∈ s, C ∈ P := fun C hC ↦
    range_partitionCell_subset hP.isPartition S (hfin_r.mem_toFinset.mp hC)
  have h_int_term : ∀ C ∈ s, Integrable (C.indicator
      (fun _ ↦ (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C /
        ν.real C)) ν := fun C hC ↦
    (integrableOn_const (hfin C (hsP C hC))).integrable_indicator (hP.measurableSet (hsP C hC))
  rw [partitionHistogram_eq_sum_indicator hP ν S, integral_finsetSum s h_int_term]
  have h_cell : ∀ C ∈ s,
      ∫ x, C.indicator
        (fun _ ↦ (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C /
          ν.real C) x ∂ν =
        (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C := fun C hC ↦ by
    have hreal_pos : 0 < ν.real C := ENNReal.toReal_pos (hpos C (hsP C hC)).ne' (hfin C (hsP C hC))
    rw [integral_indicator (hP.measurableSet (hsP C hC)), setIntegral_const, smul_eq_mul,
      mul_div_cancel₀ _ hreal_pos.ne']
  rw [Finset.sum_congr rfl h_cell]
  have h_emp : ∀ C ∈ s,
      (TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C =
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : κ, C.indicator (fun _ ↦ (1 : ℝ)) (S j) :=
    fun C hC ↦ empiricalFiniteMeasure_real_apply S (hP.measurableSet (hsP C hC))
  rw [Finset.sum_congr rfl h_emp, ← Finset.mul_sum, Finset.sum_comm]
  have hj_one : ∀ j : κ, (∑ C ∈ s, C.indicator (fun _ ↦ (1 : ℝ)) (S j)) = 1 := fun j ↦ by
    have hSj : S j ∈ partitionCell P (S j) := self_mem_partitionCell hP.isPartition (S j)
    have hCj_mem : partitionCell P (S j) ∈ s := hfin_r.mem_toFinset.mpr ⟨j, rfl⟩
    rw [Finset.sum_eq_single (partitionCell P (S j))]
    · simp [hSj]
    · intro C hCs hne
      exact Set.indicator_of_notMem (Set.disjoint_right.mp
        (hP.pairwiseDisjoint (hsP C hCs) (partitionCell_mem hP.isPartition (S j)) hne) hSj) _
    · exact fun hnot ↦ (hnot hCj_mem).elim
  simp only [hj_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Specialization of `integral_partitionHistogram_eq_one` to finite tuples `S : Fin N → E` with
$N \ge 1$. -/
theorem integral_partitionHistogram_of_one_le [MeasurableSpace E]
    {P : Set (Set E)} (hP : IsMeasurableSetPartition P) {ν : Measure E}
    (hpos : ∀ C ∈ P, 0 < ν C) (hfin : ∀ C ∈ P, ν C ≠ ⊤)
    {N : ℕ} (hN : 1 ≤ N) (S : Fin N → E) :
    ∫ x, partitionHistogram P ν S x ∂ν = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact integral_partitionHistogram_eq_one hP hpos hfin S

end PaperLib.ProbabilityTheory

end PartitionHistogramNormalization
