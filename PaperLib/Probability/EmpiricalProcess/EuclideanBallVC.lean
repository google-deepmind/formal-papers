module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Radon

/-!
# Vapnik–Chervonenkis Dimension of Closed Balls in Euclidean and Hilbert Spaces

Combinatorial shattering and exact Vapnik–Chervonenkis dimension of the family of positive-radius
closed balls $\mathcal{B}(E) := \{\overline{B}(c, r) : c \in E,\ r > 0\}$ in finite-dimensional
real inner product spaces and Euclidean spaces $\mathbb{R}^d$: Radon's affine-partition theorem for
finite subsets of cardinality at least $\dim(E) + 2$, the quadratic-cancellation proof that
$\mathcal{B}(E)$ shatters no $(\dim(E) + 2)$-element subset, the resulting upper bound
$\mathrm{VC}(\mathcal{B}(E)) \le \dim(E) + 1$ (sharpened to $0$ when $\dim(E) = 0$), the sharp
$(d + 1)$-point shattering witness $\{0, e_0, \dots, e_{d-1}\}$ for $d \ge 1$, and concrete
one-dimensional witnesses.

## Main declarations

- `ProbabilityTheory.closedBallFamily`, `ProbabilityTheory.closedBallFamily_def`,
  `ProbabilityTheory.mem_closedBallFamily_iff`,
  `ProbabilityTheory.measurableSet_of_mem_closedBallFamily`: positive-radius closed ball set
  family and Borel measurability.
- `ProbabilityTheory.exists_radon_partition`: Radon's affine-partition theorem for finite subsets of
  cardinality at least `Module.finrank ℝ E + 2` with strictly positive normalized weights.
- `ProbabilityTheory.not_shattersSet_closedBallFamily`,
  `ProbabilityTheory.hasVCDimLe_closedBallFamily`,
  `ProbabilityTheory.hasVCDimLe_closedBallFamily_euclideanSpace`,
  `ProbabilityTheory.hasVCDimLe_closedBallFamily_two_mul`,
  `ProbabilityTheory.hasVCDimLe_closedBallFamily_euclideanSpace_zero`: quadratic-cancellation
  shattering obstruction and VC dimension upper bounds in finite-dimensional inner product spaces
  and `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.euclideanBallWitnessFinset`,
  `ProbabilityTheory.shattersSet_closedBallFamily_euclideanBallWitness`,
  `ProbabilityTheory.shattersSet_closedBallFamily_insert_zero_range_single`,
  `ProbabilityTheory.not_hasVCDimLe_closedBallFamily_euclideanSpace`,
  `ProbabilityTheory.not_shattersSet_closedBallFamily_one_dim_triple`,
  `ProbabilityTheory.not_hasVCDimLe_closedBallFamily_one`: sharp $(d + 1)$-point shattering witness
  for $1 \le d$ and explicit $d = 1$ witnesses.

## References

* Petr Zamolodtchikov, *A Minimax Theory of Nonparametric Regression Under Covariate Shift*,
  arXiv:2603.05897 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Positive-Radius Closed Ball Family and Borel Measurability -/

section ClosedBallFamily

/-- Family of all positive-radius closed metric balls
$\mathcal{B}(E) := \{\overline{B}(c, r) : c \in E,\ r > 0\}$ in a pseudometric space $E$. -/
@[expose] def closedBallFamily (E : Type*) [PseudoMetricSpace E] : Set (Set E) :=
  {B | ∃ c : E, ∃ r : ℝ, 0 < r ∧ B = Metric.closedBall c r}

/-- Definitional expansion of `closedBallFamily`. -/
lemma closedBallFamily_def (E : Type*) [PseudoMetricSpace E] :
    closedBallFamily E = {B | ∃ c : E, ∃ r : ℝ, 0 < r ∧ B = Metric.closedBall c r} := rfl

/-- Membership characterization for `closedBallFamily`. -/
@[simp, grind =] theorem mem_closedBallFamily_iff {E : Type*} [PseudoMetricSpace E] {B : Set E} :
    B ∈ closedBallFamily E ↔ ∃ c : E, ∃ r : ℝ, 0 < r ∧ B = Metric.closedBall c r := Iff.rfl

/-- Every positive-radius closed ball belongs to `closedBallFamily E`. -/
theorem closedBall_mem_closedBallFamily {E : Type*} [PseudoMetricSpace E] (c : E) {r : ℝ}
    (hr : 0 < r) : Metric.closedBall c r ∈ closedBallFamily E :=
  ⟨c, r, hr, rfl⟩

/-- `closedBallFamily E` is nonempty whenever $E$ is nonempty. -/
theorem closedBallFamily_nonempty {E : Type*} [PseudoMetricSpace E] [Nonempty E] :
    (closedBallFamily E).Nonempty :=
  let ⟨c⟩ := ‹Nonempty E›
  ⟨Metric.closedBall c 1, closedBall_mem_closedBallFamily c zero_lt_one⟩

/-- Every member of `closedBallFamily E` is Borel measurable under `OpensMeasurableSpace E`. -/
theorem measurableSet_of_mem_closedBallFamily {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {B : Set E} (hB : B ∈ closedBallFamily E) :
    MeasurableSet B := by
  obtain ⟨c, r, _, rfl⟩ := mem_closedBallFamily_iff.mp hB
  exact Metric.isClosed_closedBall.measurableSet

end ClosedBallFamily

/-! ### 2. Radon's Affine-Partition Theorem -/

section RadonPartition

/-- **Radon's Affine-Partition Theorem**: in any finite-dimensional real vector space $E$, every
finite subset $S \subseteq E$ of cardinality $|S| \ge \dim(E) + 2$ partitions into disjoint nonempty
subsets $A, B \subseteq S$ admitting strictly positive weights $\alpha : A \to \mathbb{R}_{>0}$
and $\beta : B \to \mathbb{R}_{>0}$ summing to $1$ with common barycenter
$\sum_{a \in A} \alpha_a a = \sum_{b \in B} \beta_b b$. -/
theorem exists_radon_partition {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} (hS : Module.finrank ℝ E + 2 ≤ S.card) :
    ∃ (A B : Finset E) (α : A → ℝ) (β : B → ℝ),
      A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ a : A, 0 < α a) ∧ (∀ b : B, 0 < β b) ∧
      (∑ a : A, α a = 1) ∧ (∑ b : B, β b = 1) ∧
      ∑ a : A, α a • (a : E) = ∑ b : B, β b • (b : E) := by
  classical
  have hdep : ¬ AffineIndependent ℝ (Subtype.val : S → E) := by
    intro hind
    have hle := hind.card_le_finrank_succ
    have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : S → E))) ≤
        Module.finrank ℝ E := Submodule.finrank_le _
    rw [Fintype.card_coe] at hle
    omega
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition hdep
  let If : Finset S := I.toFinset
  let A₀ : Finset E := If.image Subtype.val
  let B₀ : Finset E := Ifᶜ.image Subtype.val
  have hA₀S : A₀ ⊆ S := fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact x.property
  have hB₀S : B₀ ⊆ S := fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact x.property
  have hdisj₀ : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun y hyA hyB ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hyA
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hyB
    exact (Finset.mem_compl.mp hb) (Subtype.ext hbe.symm ▸ ha)
  have hzA₀ : z ∈ convexHull ℝ (A₀ : Set E) := by
    rwa [show (A₀ : Set E) = Subtype.val '' I by simp [A₀, If, Finset.coe_image]]
  have hzB₀ : z ∈ convexHull ℝ (B₀ : Set E) := by
    rwa [show (B₀ : Set E) = Subtype.val '' Iᶜ by
      simp [B₀, If, Finset.coe_image, Finset.coe_compl]]
  obtain ⟨wA, hwA0, hwA1, hzwA⟩ := Finset.mem_convexHull'.mp hzA₀
  obtain ⟨wB, hwB0, hwB1, hzwB⟩ := Finset.mem_convexHull'.mp hzB₀
  let A : Finset E := A₀.filter fun a ↦ 0 < wA a
  let B : Finset E := B₀.filter fun b ↦ 0 < wB b
  have hAS : A ⊆ S := (Finset.filter_subset _ _).trans hA₀S
  have hBS : B ⊆ S := (Finset.filter_subset _ _).trans hB₀S
  have hdisj : Disjoint A B :=
    hdisj₀.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsumA_eq : ∑ a ∈ A, wA a = 1 := by
    rw [← hwA1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hwA0 a ha)).symm
  have hsumB_eq : ∑ b ∈ B, wB b = 1 := by
    rw [← hwB1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hwB0 b hb)).symm
  have hvecA_eq : ∑ a ∈ A, wA a • a = z := by
    rw [← hzwA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    split_ifs with h
    · rfl
    · simp [le_antisymm (not_lt.mp h) (hwA0 a ha)]
  have hvecB_eq : ∑ b ∈ B, wB b • b = z := by
    rw [← hzwB, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with h
    · rfl
    · simp [le_antisymm (not_lt.mp h) (hwB0 b hb)]
  have hAne : A.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hsumA_eq
    norm_num at hsumA_eq
  have hBne : B.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hsumB_eq
    norm_num at hsumB_eq
  refine ⟨A, B, fun a ↦ wA a.val, fun b ↦ wB b.val, hAS, hBS, hdisj, hAne, hBne,
    fun a ↦ (Finset.mem_filter.mp a.property).2, fun b ↦
        (Finset.mem_filter.mp b.property).2, ?_, ?_, ?_⟩
  · rwa [Finset.sum_coe_sort A wA]
  · rwa [Finset.sum_coe_sort B wB]
  · rw [Finset.sum_coe_sort A (fun a ↦ wA a • a), Finset.sum_coe_sort B (fun b ↦ wB b • b),
      hvecA_eq, hvecB_eq]

end RadonPartition

/-! ### 3. Quadratic Cancellation and VC Dimension Upper Bounds for Closed Balls -/

section BallVCUpperBound

private lemma sum_sq_norm_lt_of_separates_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Finset E} (hBne : B.Nonempty)
    {α : A → ℝ} {β : B → ℝ} (hα_pos : ∀ a, 0 < α a) (hβ_pos : ∀ b, 0 < β b)
    (hα_sum : ∑ a : A, α a = 1) (hβ_sum : ∑ b : B, β b = 1)
    (heq : ∑ a : A, α a • (a : E) = ∑ b : B, β b • (b : E))
    {c : E} {r : ℝ} (hr : 0 < r)
    (hA : ∀ a ∈ A, a ∈ Metric.closedBall c r) (hB : ∀ b ∈ B, b ∉ Metric.closedBall c r) :
    ∑ a : A, α a * ‖(a : E)‖ ^ 2 < ∑ b : B, β b * ‖(b : E)‖ ^ 2 := by
  have hsumA : ∑ a : A, α a * ‖(a : E) - c‖ ^ 2 =
      (∑ a : A, α a * ‖(a : E)‖ ^ 2) - 2 * ⟪∑ a : A, α a • (a : E), c⟫ + ‖c‖ ^ 2 := by
    calc ∑ a : A, α a * ‖(a : E) - c‖ ^ 2
        = ∑ a : A, (α a * ‖(a : E)‖ ^ 2 - 2 * ⟪α a • (a : E), c⟫ + α a * ‖c‖ ^ 2) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_sub_sq_real, real_inner_smul_left]
          ring
      _ = (∑ a : A, α a * ‖(a : E)‖ ^ 2) - 2 * ∑ a : A, ⟪α a • (a : E), c⟫ +
            (∑ a : A, α a) * ‖c‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = (∑ a : A, α a * ‖(a : E)‖ ^ 2) - 2 * ⟪∑ a : A, α a • (a : E), c⟫ + ‖c‖ ^ 2 := by
          rw [hα_sum, one_mul, sum_inner]
  have hsumB : ∑ b : B, β b * ‖(b : E) - c‖ ^ 2 =
      (∑ b : B, β b * ‖(b : E)‖ ^ 2) - 2 * ⟪∑ b : B, β b • (b : E), c⟫ + ‖c‖ ^ 2 := by
    calc ∑ b : B, β b * ‖(b : E) - c‖ ^ 2
        = ∑ b : B, (β b * ‖(b : E)‖ ^ 2 - 2 * ⟪β b • (b : E), c⟫ + β b * ‖c‖ ^ 2) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [norm_sub_sq_real, real_inner_smul_left]
          ring
      _ = (∑ b : B, β b * ‖(b : E)‖ ^ 2) - 2 * ∑ b : B, ⟪β b • (b : E), c⟫ +
            (∑ b : B, β b) * ‖c‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = (∑ b : B, β b * ‖(b : E)‖ ^ 2) - 2 * ⟪∑ b : B, β b • (b : E), c⟫ + ‖c‖ ^ 2 := by
          rw [hβ_sum, one_mul, sum_inner]
  have hle_r : ∑ a : A, α a * ‖(a : E) - c‖ ^ 2 ≤ r ^ 2 := by
    calc ∑ a : A, α a * ‖(a : E) - c‖ ^ 2
        ≤ ∑ a : A, α a * r ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have ha_mem := Metric.mem_closedBall.mp (hA a.val a.property)
          rw [dist_eq_norm] at ha_mem
          have hsq : ‖(a : E) - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg ((a : E) - c)]
          exact mul_le_mul_of_nonneg_left hsq (hα_pos a).le
      _ = (∑ a : A, α a) * r ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = r ^ 2 := by rw [hα_sum, one_mul]
  have hlt_r : r ^ 2 < ∑ b : B, β b * ‖(b : E) - c‖ ^ 2 := by
    have huniv : (Finset.univ : Finset B).Nonempty :=
      let ⟨b₀, hb₀⟩ := hBne
      ⟨⟨b₀, hb₀⟩, Finset.mem_univ _⟩
    have hlt_sum : ∑ b : B, β b * r ^ 2 < ∑ b : B, β b * ‖(b : E) - c‖ ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty huniv fun b _ ↦ ?_
      have hb_not := hB b.val b.property
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hb_not
      have hsq : r ^ 2 < ‖(b : E) - c‖ ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_left hsq (hβ_pos b)
    calc r ^ 2 = (∑ b : B, β b) * r ^ 2 := by rw [hβ_sum, one_mul]
      _ = ∑ b : B, β b * r ^ 2 := Finset.sum_mul _ _ _
      _ < ∑ b : B, β b * ‖(b : E) - c‖ ^ 2 := hlt_sum
  have hlt_sq := hle_r.trans_lt hlt_r
  rw [hsumA, hsumB, heq] at hlt_sq
  linarith

/-- **Radon–Quadratic Shattering Obstruction**: in any finite-dimensional real inner product
space $E$, the family `closedBallFamily E` of positive-radius closed balls shatters no finite
subset $S \subseteq E$ of cardinality $|S| \ge \dim(E) + 2$. -/
theorem not_shattersSet_closedBallFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Finset E}
    (hS : Module.finrank ℝ E + 2 ≤ S.card) :
    ¬ ShattersSet (closedBallFamily E) (S : Set E) := by
  intro hshat
  obtain ⟨A, B, α, β, hAS, hBS, hdisj, hAne, hBne, hα_pos, hβ_pos, hα_sum, hβ_sum, heq⟩ :=
    exists_radon_partition hS
  obtain ⟨B₁, hB₁_mem, hB₁_eq⟩ := hshat (Finset.coe_subset.mpr hAS)
  obtain ⟨c₁, r₁, hr₁, rfl⟩ := mem_closedBallFamily_iff.mp hB₁_mem
  have hA₁ : ∀ a ∈ A, a ∈ Metric.closedBall c₁ r₁ := fun a ha ↦ by
    have : a ∈ (S : Set E) ∩ Metric.closedBall c₁ r₁ := hB₁_eq.symm ▸ Finset.mem_coe.mpr ha
    exact this.2
  have hB₁ : ∀ b ∈ B, b ∉ Metric.closedBall c₁ r₁ := fun b hb hmem ↦ by
    have : b ∈ (S : Set E) ∩ Metric.closedBall c₁ r₁ := ⟨Finset.mem_coe.mpr (hBS hb), hmem⟩
    rw [hB₁_eq] at this
    exact Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp this) hb
  have hlt₁ := sum_sq_norm_lt_of_separates_closedBall hBne hα_pos hβ_pos hα_sum hβ_sum heq
    hr₁ hA₁ hB₁
  obtain ⟨B₂, hB₂_mem, hB₂_eq⟩ := hshat (Finset.coe_subset.mpr hBS)
  obtain ⟨c₂, r₂, hr₂, rfl⟩ := mem_closedBallFamily_iff.mp hB₂_mem
  have hB₂ : ∀ b ∈ B, b ∈ Metric.closedBall c₂ r₂ := fun b hb ↦ by
    have : b ∈ (S : Set E) ∩ Metric.closedBall c₂ r₂ := hB₂_eq.symm ▸ Finset.mem_coe.mpr hb
    exact this.2
  have hA₂ : ∀ a ∈ A, a ∉ Metric.closedBall c₂ r₂ := fun a ha hmem ↦ by
    have : a ∈ (S : Set E) ∩ Metric.closedBall c₂ r₂ := ⟨Finset.mem_coe.mpr (hAS ha), hmem⟩
    rw [hB₂_eq] at this
    exact Finset.disjoint_left.mp hdisj ha (Finset.mem_coe.mp this)
  have hlt₂ := sum_sq_norm_lt_of_separates_closedBall hAne hβ_pos hα_pos hβ_sum hα_sum
    heq.symm hr₂ hB₂ hA₂
  exact lt_asymm hlt₁ hlt₂

/-- Vapnik–Chervonenkis upper bound $\mathrm{VC}(\mathcal{B}(E)) \le \dim(E) + 1$ for
positive-radius closed balls in any finite-dimensional real inner product space $E$. -/
theorem hasVCDimLe_closedBallFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    HasVCDimLe (closedBallFamily E) (Module.finrank ℝ E + 1) :=
  fun _ hS ↦ not_shattersSet_closedBallFamily (by omega)

/-- In any subsingleton pseudometric space $E$, every positive-radius closed ball equals `Set.univ`,
so `closedBallFamily E` shatters no singleton and has VC dimension at most $0$. -/
theorem hasVCDimLe_closedBallFamily_of_subsingleton (E : Type*) [PseudoMetricSpace E]
    [Subsingleton E] :
    HasVCDimLe (closedBallFamily E) 0 := by
  intro S hS hshat
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  obtain ⟨B, hB, hEmpty⟩ := hshat (Set.empty_subset _)
  obtain ⟨c, r, hr, rfl⟩ := mem_closedBallFamily_iff.mp hB
  rw [Finset.coe_singleton] at hEmpty
  have ha_mem : a ∈ ({a} : Set E) ∩ Metric.closedBall c r := by
    refine ⟨Set.mem_singleton a, ?_⟩
    rw [Metric.mem_closedBall, Subsingleton.elim a c, dist_self]
    exact hr.le
  rw [hEmpty] at ha_mem
  exact Set.notMem_empty a ha_mem

/-- Zero-dimensional Euclidean specialization:
`HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin 0))) 0`. -/
theorem hasVCDimLe_closedBallFamily_euclideanSpace_zero :
    HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin 0))) 0 := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun x y ↦ by ext i; exact Fin.elim0 i⟩
  exact hasVCDimLe_closedBallFamily_of_subsingleton _

/-- Euclidean VC upper bound `HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) (d + 1)`
for every $d \in \mathbb{N}$. -/
theorem hasVCDimLe_closedBallFamily_euclideanSpace (d : ℕ) :
    HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) (d + 1) := by
  simpa [finrank_euclideanSpace_fin] using
    hasVCDimLe_closedBallFamily (EuclideanSpace ℝ (Fin d))

/-- Coarse Euclidean VC upper bound `2 * d` for `closedBallFamily (EuclideanSpace ℝ (Fin d))`
whenever $1 \le d$. -/
theorem hasVCDimLe_closedBallFamily_two_mul {d : ℕ} (hd : 1 ≤ d) :
    HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) (2 * d) :=
  (hasVCDimLe_closedBallFamily_euclideanSpace d).mono_dim (by omega)

end BallVCUpperBound

/-! ### 4. Sharp $(d + 1)$-Point Shattering Witnesses and $d = 1$ Examples -/

section ShatteringWitnesses

private lemma norm_euclideanSingle_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

private lemma inner_euclideanSingle_one {d : ℕ} (i j : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
      if i = j then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  split_ifs <;> simp

private lemma norm_sub_euclideanSingle_sq {d : ℕ} (i : Fin d) (c : EuclideanSpace ℝ (Fin d)) :
    ‖EuclideanSpace.single i (1 : ℝ) - c‖ ^ 2 =
      1 - 2 * ⟪EuclideanSpace.single i (1 : ℝ), c⟫ + ‖c‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_euclideanSingle_one i, one_pow]

/-- Canonical $(d + 1)$-point simplex witness $\{0\} \cup \{e_i : i \in \mathrm{Fin}\,d\}$ in
`EuclideanSpace ℝ (Fin d)`, where $e_i = \mathrm{EuclideanSpace.single}\,i\,1$. -/
@[expose] def euclideanBallWitnessFinset (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.cons 0 (Finset.univ.map ⟨fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ),
    fun i j hij ↦ by
      by_contra hne
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦
        ⟪EuclideanSpace.single i (1 : ℝ), v⟫) hij
      simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul,
        ↓reduceIte] at hcoord
      exact (by simp [hne] at hcoord : False).elim⟩) (by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i hi
    change EuclideanSpace.single i (1 : ℝ) = 0 at hi
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦
      ⟪EuclideanSpace.single i (1 : ℝ), v⟫) hi
    simp at hcoord)

/-- The canonical witness `euclideanBallWitnessFinset d` has exact cardinality $d + 1$. -/
@[simp] theorem card_euclideanBallWitnessFinset (d : ℕ) :
    (euclideanBallWitnessFinset d).card = d + 1 := by
  dsimp only [euclideanBallWitnessFinset]
  rw [Finset.card_cons, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Set coercion of `euclideanBallWitnessFinset d` as
$\{0\} \cup \{e_i : i \in \mathrm{Fin}\,d\}$. -/
theorem coe_euclideanBallWitnessFinset (d : ℕ) :
    (euclideanBallWitnessFinset d : Set (EuclideanSpace ℝ (Fin d))) =
      insert 0 (Set.range fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  dsimp only [euclideanBallWitnessFinset]
  rw [Finset.coe_cons, Finset.coe_map, Finset.coe_univ, Set.image_univ]
  rfl

/-- **Sharp Lower-Bound Witness**: for every $d \ge 1$, the $(d + 1)$-element set
`euclideanBallWitnessFinset d` ($= \{0\} \cup \{e_i : i \in \mathrm{Fin}\,d\}$) is shattered by
`closedBallFamily (EuclideanSpace ℝ (Fin d))`. -/
theorem shattersSet_closedBallFamily_euclideanBallWitness {d : ℕ} (hd : 1 ≤ d) :
    ShattersSet (closedBallFamily (EuclideanSpace ℝ (Fin d)))
      (euclideanBallWitnessFinset d : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    (euclideanBallWitnessFinset d : Set (EuclideanSpace ℝ (Fin d)))
  change ShattersSet (closedBallFamily (EuclideanSpace ℝ (Fin d))) S
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hS_eq : S = insert 0 (Set.range e) := coe_euclideanBallWitnessFinset d
  have he_norm : ∀ i : Fin d, ‖e i‖ = 1 := norm_euclideanSingle_one
  have he_inner : ∀ i j : Fin d, ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 :=
    inner_euclideanSingle_one
  have he_sub_sq : ∀ (i : Fin d) (c : EuclideanSpace ℝ (Fin d)),
      ‖e i - c‖ ^ 2 = 1 - 2 * ⟪e i, c⟫ + ‖c‖ ^ 2 := norm_sub_euclideanSingle_sq
  intro T hT
  let J : Finset (Fin d) := Finset.univ.filter fun i ↦ e i ∈ T
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T
  · let c : EuclideanSpace ℝ (Fin d) := ∑ j ∈ J, (1 / 2 : ℝ) • e j
    let r : ℝ := √(‖c‖ ^ 2 + 1 / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = ‖c‖ ^ 2 + 1 / 2 := Real.sq_sqrt (by positivity)
    have hinner : ∀ i : Fin d, ⟪e i, c⟫ = if i ∈ J then (1 / 2 : ℝ) else 0 := fun i ↦ by
      simp only [c, inner_sum, inner_smul_right, he_inner]
      split_ifs with hi
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hni; exact (hni hi).elim
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [hij]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
      rw [← sq_le_sq₀ (norm_nonneg c) hr_pos.le, hr_sq]
      linarith
    have he_mem : ∀ i : Fin d, e i ∈ Metric.closedBall c r ↔ e i ∈ T := fun i ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr_pos.le,
        he_sub_sq, hinner i, hr_sq]
      by_cases hi : i ∈ J
      · have heiT : e i ∈ T := (Finset.mem_filter.mp hi).2
        simp only [hi, ↓reduceIte, heiT, iff_true]
        linarith
      · have heiT : e i ∉ T := fun hm ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
        simp only [hi, ↓reduceIte, heiT, iff_false, not_le]
        linarith
    refine ⟨Metric.closedBall c r, closedBall_mem_closedBallFamily c hr_pos, Set.ext fun x ↦ ?_⟩
    rw [Set.mem_inter_iff, hS_eq, Set.mem_insert_iff, Set.mem_range]
    refine ⟨?_, fun hxT ↦ ?_⟩
    · rintro ⟨rfl | ⟨i, rfl⟩, hxB⟩
      · exact h0
      · exact (he_mem i).mp hxB
    · have hxS := hT hxT
      rw [hS_eq, Set.mem_insert_iff, Set.mem_range] at hxS
      rcases hxS with rfl | ⟨i, rfl⟩
      · exact ⟨Or.inl rfl, h0_mem⟩
      · exact ⟨Or.inr ⟨i, rfl⟩, (he_mem i).mpr hxT⟩
  · by_cases hJ : J.Nonempty
    · let c : EuclideanSpace ℝ (Fin d) := ∑ j ∈ J, e j
      have hinner : ∀ i : Fin d, ⟪e i, c⟫ = if i ∈ J then (1 : ℝ) else 0 := fun i ↦ by
        simp only [c, inner_sum, he_inner]
        split_ifs with hi
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro hni; exact (hni hi).elim
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          simp [hij]
      have hnorm_sq : ‖c‖ ^ 2 = (J.card : ℝ) := by
        calc ‖c‖ ^ 2 = ⟪c, c⟫ := (real_inner_self_eq_norm_sq c).symm
          _ = ∑ j ∈ J, ⟪e j, c⟫ := sum_inner J e c
          _ = ∑ j ∈ J, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by simp [hinner j, hj]
          _ = (J.card : ℝ) := by simp
      have hc_ge_one : 1 ≤ ‖c‖ ^ 2 := by
        rw [hnorm_sq]
        exact_mod_cast hJ.card_pos
      let r : ℝ := √(‖c‖ ^ 2 - 1 / 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr_sq : r ^ 2 = ‖c‖ ^ 2 - 1 / 2 := Real.sq_sqrt (by linarith)
      have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, not_le]
        rw [← sq_lt_sq₀ hr_pos.le (norm_nonneg c), hr_sq]
        linarith
      have he_mem : ∀ i : Fin d, e i ∈ Metric.closedBall c r ↔ e i ∈ T := fun i ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr_pos.le,
          he_sub_sq, hinner i, hr_sq]
        by_cases hi : i ∈ J
        · have heiT : e i ∈ T := (Finset.mem_filter.mp hi).2
          simp only [hi, ↓reduceIte, heiT, iff_true]
          linarith
        · have heiT : e i ∉ T := fun hm ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
          simp only [hi, ↓reduceIte, heiT, iff_false, not_le]
          linarith
      refine ⟨Metric.closedBall c r, closedBall_mem_closedBallFamily c hr_pos, Set.ext fun x ↦ ?_⟩
      rw [Set.mem_inter_iff, hS_eq, Set.mem_insert_iff, Set.mem_range]
      refine ⟨?_, fun hxT ↦ ?_⟩
      · rintro ⟨rfl | ⟨i, rfl⟩, hxB⟩
        · exact (h0_not hxB).elim
        · exact (he_mem i).mp hxB
      · have hxS := hT hxT
        rw [hS_eq, Set.mem_insert_iff, Set.mem_range] at hxS
        rcases hxS with rfl | ⟨i, rfl⟩
        · exact (h0 hxT).elim
        · exact ⟨Or.inr ⟨i, rfl⟩, (he_mem i).mpr hxT⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      have hT_empty : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hxT ↦ by
        have hxS := hT hxT
        rw [hS_eq, Set.mem_insert_iff, Set.mem_range] at hxS
        rcases hxS with rfl | ⟨i, rfl⟩
        · exact h0 hxT
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxT⟩
          rw [hJ] at hiJ
          exact Finset.notMem_empty i hiJ
      let i₀ : Fin d := ⟨0, hd⟩
      let c : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • e i₀
      let r : ℝ := 1 / 2
      have hr_pos : 0 < r := by norm_num
      have hnorm_c : ‖c‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm i₀, mul_one]
      have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, hnorm_c]
        norm_num [r]
      have he_not : ∀ i : Fin d, e i ∉ Metric.closedBall c r := fun i hmem ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr_pos.le,
          he_sub_sq, hnorm_c] at hmem
        have hinner : ⟪e i, c⟫ = if i = i₀ then (2 : ℝ) else 0 := by
          simp only [c, inner_smul_right, he_inner]
          split_ifs <;> ring
        rw [hinner] at hmem
        split_ifs at hmem <;> norm_num [r] at hmem
      refine ⟨Metric.closedBall c r, closedBall_mem_closedBallFamily c hr_pos, ?_⟩
      rw [hT_empty]
      refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxB⟩ ↦ ?_
      rw [hS_eq, Set.mem_insert_iff, Set.mem_range] at hxS
      rcases hxS with rfl | ⟨i, rfl⟩
      · exact h0_not hxB
      · exact he_not i hxB

/-- **Sharp Lower-Bound Witness**: for every $1 \le d$,
`closedBallFamily (EuclideanSpace ℝ (Fin d))` shatters the $(d + 1)$-element simplex
$\{0\} \cup \{e_i : i \in \mathrm{Fin}\,d\}$. -/
theorem shattersSet_closedBallFamily_insert_zero_range_single {d : ℕ} (hd : 1 ≤ d) :
    ShattersSet (closedBallFamily (EuclideanSpace ℝ (Fin d)))
      (insert 0 (Set.range fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))) := by
  rw [← coe_euclideanBallWitnessFinset d]
  exact shattersSet_closedBallFamily_euclideanBallWitness hd

/-- For every $d \ge 1$, `closedBallFamily (EuclideanSpace ℝ (Fin d))` fails `HasVCDimLe _ d`. -/
theorem not_hasVCDimLe_closedBallFamily_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) d :=
  fun h ↦ h (euclideanBallWitnessFinset d) (card_euclideanBallWitnessFinset d)
    (shattersSet_closedBallFamily_euclideanBallWitness hd)

/-- Exact Vapnik–Chervonenkis dimension characterization for closed Euclidean balls when $1 \le d$:
`HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) k ↔ d + 1 ≤ k`. -/
theorem hasVCDimLe_closedBallFamily_euclideanSpace_iff {d k : ℕ} (hd : 1 ≤ d) :
    HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) k ↔ d + 1 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ (hasVCDimLe_closedBallFamily_euclideanSpace d).mono_dim hk⟩
  by_contra! hlt
  exact not_hasVCDimLe_closedBallFamily_euclideanSpace hd (h.mono_dim (Nat.lt_succ_iff.mp hlt))

/-- Concrete $d = 1$ lower-bound non-inclusion witness:
`¬ HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin 1))) 1`. -/
theorem not_hasVCDimLe_closedBallFamily_one :
    ¬ HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin 1))) 1 :=
  not_hasVCDimLe_closedBallFamily_euclideanSpace le_rfl

/-- Concrete $d = 1$ three-point non-shattering witness on $\{0, e_0, 2 e_0\}$ in
`EuclideanSpace ℝ (Fin 1)`: no closed ball contains $\{0, 2 e_0\}$ without also containing $e_0$. -/
theorem not_shattersSet_closedBallFamily_one_dim_triple :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    ¬ ShattersSet (closedBallFamily (EuclideanSpace ℝ (Fin 1)))
        ({0, e₀, (2 : ℝ) • e₀} : Set _) := by
  intro e₀ hshat
  obtain ⟨B, hB, hEq⟩ := hshat
    (by rintro x (rfl | rfl) <;> simp : ({0, (2 : ℝ) • e₀} : Set _) ⊆ {0, e₀, (2 : ℝ) • e₀})
  obtain ⟨c, r, _, rfl⟩ := mem_closedBallFamily_iff.mp hB
  have h0_mem : 0 ∈ Metric.closedBall c r :=
    (hEq.symm ▸ (by simp : (0 : _) ∈ ({0, (2 : ℝ) • e₀} : Set _))).2
  have h2_mem : (2 : ℝ) • e₀ ∈ Metric.closedBall c r :=
    (hEq.symm ▸ (by simp : (2 : ℝ) • e₀ ∈ ({0, (2 : ℝ) • e₀} : Set _))).2
  have he_mem : e₀ ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at h0_mem h2_mem ⊢
    have hmid : e₀ - c = (1 / 2 : ℝ) • ((0 - c) + ((2 : ℝ) • e₀ - c)) := by module
    calc ‖e₀ - c‖ = ‖(1 / 2 : ℝ) • ((0 - c) + ((2 : ℝ) • e₀ - c))‖ := by rw [hmid]
      _ = (1 / 2 : ℝ) * ‖(0 - c) + ((2 : ℝ) • e₀ - c)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖0 - c‖ + ‖(2 : ℝ) • e₀ - c‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (r + r) := by gcongr
      _ = r := by ring
  have he_in : e₀ ∈ ({0, (2 : ℝ) • e₀} : Set _) := hEq ▸ ⟨by simp, he_mem⟩
  rcases he_in with h0 | h2
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [e₀] at hcoord
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h2
    simp [e₀] at hcoord

/-- One-dimensional real witness: `closedBallFamily ℝ` shatters `{0, 1}`. -/
theorem shattersSet_closedBallFamily_real_pair :
    ShattersSet (closedBallFamily ℝ) ({(0 : ℝ), 1} : Set ℝ) := by
  intro T hT
  by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T
  · refine ⟨Metric.closedBall (1 / 2) 1, closedBall_mem_closedBallFamily _ zero_lt_one, ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Metric.mem_closedBall, Real.dist_eq]
    constructor
    · rintro ⟨rfl | rfl, _⟩ <;> assumption
    · intro hx
      have := hT hx
      rcases this with rfl | rfl <;> norm_num
  · refine ⟨Metric.closedBall 0 (1 / 2), closedBall_mem_closedBallFamily _ (by norm_num), ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Metric.mem_closedBall, Real.dist_eq]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · exact h0
      · norm_num at hx
    · intro hx
      rcases hT hx with rfl | rfl
      · norm_num
      · exact (h1 hx).elim
  · refine ⟨Metric.closedBall 1 (1 / 2), closedBall_mem_closedBallFamily _ (by norm_num), ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Metric.mem_closedBall, Real.dist_eq]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · norm_num at hx
      · exact h1
    · intro hx
      rcases hT hx with rfl | rfl
      · exact (h0 hx).elim
      · norm_num
  · refine ⟨Metric.closedBall 5 (1 / 2), closedBall_mem_closedBallFamily _ (by norm_num), ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Metric.mem_closedBall, Real.dist_eq]
    constructor
    · rintro ⟨rfl | rfl, hx⟩ <;> norm_num at hx
    · intro hx
      rcases hT hx with rfl | rfl
      · exact (h0 hx).elim
      · exact (h1 hx).elim

/-- One-dimensional real witness: `closedBallFamily ℝ` does not shatter `{0, 1, 2}`. -/
theorem not_shattersSet_closedBallFamily_real_triple :
    ¬ ShattersSet (closedBallFamily ℝ) ({(0 : ℝ), 1, 2} : Set ℝ) := by
  intro hshat
  obtain ⟨B, hB, hEq⟩ := hshat (by simp : ({(0 : ℝ), 2} : Set ℝ) ⊆ {0, 1, 2})
  obtain ⟨c, r, _, rfl⟩ := mem_closedBallFamily_iff.mp hB
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall c r :=
    (hEq.symm ▸ (by simp : (0 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ))).2
  have h2_mem : (2 : ℝ) ∈ Metric.closedBall c r :=
    (hEq.symm ▸ (by simp : (2 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ))).2
  rw [Metric.mem_closedBall, Real.dist_eq] at h0_mem h2_mem
  have h1_mem : (1 : ℝ) ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    rw [abs_le] at h0_mem h2_mem
    constructor <;> linarith
  have h1_in : (1 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ) := hEq ▸ ⟨by simp, h1_mem⟩
  norm_num at h1_in

/-- On `ℝ`, `closedBallFamily ℝ` fails `HasVCDimLe _ 1`. -/
theorem not_hasVCDimLe_closedBallFamily_real_one : ¬ HasVCDimLe (closedBallFamily ℝ) 1 :=
  fun h ↦ h ({0, 1} : Finset ℝ) (by simp)
    (by simpa using shattersSet_closedBallFamily_real_pair)

/-- On `ℝ`, `closedBallFamily ℝ` has VC dimension at most $2$. -/
theorem hasVCDimLe_closedBallFamily_real_two : HasVCDimLe (closedBallFamily ℝ) 2 := by
  simpa using hasVCDimLe_closedBallFamily ℝ

end ShatteringWitnesses

end ProbabilityTheory
