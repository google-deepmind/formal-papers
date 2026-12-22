module

public import PaperLib.Statistics.Nonparametric.Regression

/-!
# Finite-Sample $k$-Nearest Neighbor Sets, Weights, and Linear Smoothers

Rank-count $k$-nearest neighbor index sets on general pseudo-metric covariate spaces, tie-aware
cardinality bounds and tie-free rank bijections, fixed-denominator ($1 / k$) versus self-normalized
($1 / |N_k|$) $k$-nearest neighbor local weights, binary convex weight mixtures and finite-family
weight averages, and finite-sample equivariance, range, and Hölder fixed-design mean squared error
bounds for the $k$-nearest neighbor linear smoother.

## Main declarations

- `ProbabilityTheory.knnCloserOrEqualCount`, `ProbabilityTheory.knnSet`,
  `ProbabilityTheory.card_knnSet_le`, `ProbabilityTheory.card_knnSet_eq_of_injective_dist`,
  `ProbabilityTheory.mem_knnSet_of_unique_min`,
  `ProbabilityTheory.exists_knnSet_empty_of_tie_fin2`: rank-count distance multiplicity, $k$-nearest
  neighbor index set, universal $|N_k(X, x)| \le k$ bound, exact $|N_k(X, x)| = k$ cardinality under
  injective distances, nonemptiness under a unique closest neighbor, and tie-induced emptiness on
  $\mathrm{Fin}\,2$.
- `ProbabilityTheory.knnFixedWeight`, `ProbabilityTheory.sum_knnFixedWeight`,
  `ProbabilityTheory.sum_knnFixedWeight_le_one`, `ProbabilityTheory.sum_knnFixedWeight_eq_one_iff`,
  `ProbabilityTheory.knnWeight`, `ProbabilityTheory.knnWeight_eq_knnFixedWeight_of_card_eq`,
  `ProbabilityTheory.sum_knnWeight_eq_one`, `ProbabilityTheory.sum_knnWeight_eq_zero_of_eq_empty`:
  fixed-$1/k$ versus self-normalized $k$-NN local weights, normalization dichotomy under ties, and
  squared-weight sum formulas.
- `ProbabilityTheory.mixWeights`, `ProbabilityTheory.linearSmoother_mixWeights`,
  `ProbabilityTheory.IsStoneWeightSeq.mixWeights`, `ProbabilityTheory.avgFamilyWeights`,
  `ProbabilityTheory.linearSmoother_avgFamilyWeights`, `ProbabilityTheory.knnEstimator`,
  `ProbabilityTheory.knnEstimator_const`, `ProbabilityTheory.le_knnEstimator`,
  `ProbabilityTheory.knnEstimator_le`, `ProbabilityTheory.mse_knnEstimator_fixed_le`: convex weight
  mixtures, family-averaged weights, closure of Stone's weight cone, and finite-sample $k$-NN
  regression properties and fixed-design Hölder MSE bound.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace ProbabilityTheory

/-! ### Rank-Count Nearest-Neighbor Sets and Distance Ties -/

section KnnSet
variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

/-- Number of training covariates in `X` whose distance from the query `x` is at most
`dist x (X i)`, $N_{\le}(X, x, i) = |\{j \in \kappa : d(x, X_j) \le d(x, X_i)\}|$. -/
noncomputable def knnCloserOrEqualCount (X : κ → α) (x : α) (i : κ) : ℕ :=
  (@Finset.filter κ (fun j ↦ dist x (X j) ≤ dist x (X i)) (Classical.decPred _) Finset.univ).card

/-- Unfolding lemma for `knnCloserOrEqualCount`. -/
lemma knnCloserOrEqualCount_def (X : κ → α) (x : α) (i : κ) :
    knnCloserOrEqualCount X x i =
      (@Finset.filter κ (fun j ↦ dist x (X j) ≤ dist x (X i))
        (Classical.decPred _) Finset.univ).card := rfl

private lemma knnCloserOrEqualCount_eq_filter_card (X : κ → α) (x : α) (i : κ)
    [DecidablePred fun j : κ ↦ dist x (X j) ≤ dist x (X i)] :
    knnCloserOrEqualCount X x i =
      (Finset.univ.filter fun j ↦ dist x (X j) ≤ dist x (X i)).card := by
  rw [knnCloserOrEqualCount_def]
  congr 2

/-- Every sample index `i` is at least as close to `x` as itself, so
$1 \le N_{\le}(X, x, i)$. -/
theorem one_le_knnCloserOrEqualCount (X : κ → α) (x : α) (i : κ) :
    1 ≤ knnCloserOrEqualCount X x i := by
  classical
  rw [knnCloserOrEqualCount_eq_filter_card]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Strict positivity of `knnCloserOrEqualCount`. -/
lemma knnCloserOrEqualCount_pos (X : κ → α) (x : α) (i : κ) :
    0 < knnCloserOrEqualCount X x i :=
  one_le_knnCloserOrEqualCount X x i

/-- `knnCloserOrEqualCount` never vanishes. -/
lemma knnCloserOrEqualCount_ne_zero (X : κ → α) (x : α) (i : κ) :
    knnCloserOrEqualCount X x i ≠ 0 :=
  (knnCloserOrEqualCount_pos X x i).ne'

/-- `knnCloserOrEqualCount` is at most the total sample size $|\kappa|$. -/
theorem knnCloserOrEqualCount_le_card (X : κ → α) (x : α) (i : κ) :
    knnCloserOrEqualCount X x i ≤ Fintype.card κ := by
  rw [knnCloserOrEqualCount_def]
  exact Finset.card_le_univ _

/-- Reindexing training covariates along an equivalence preserves `knnCloserOrEqualCount`. -/
theorem knnCloserOrEqualCount_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (X : κ → α) (x : α) (i : κ') :
    knnCloserOrEqualCount (X ∘ e) x i = knnCloserOrEqualCount X x (e i) := by
  classical
  rw [knnCloserOrEqualCount_eq_filter_card, knnCloserOrEqualCount_eq_filter_card]
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
    Function.comp_apply]
  exact ⟨fun ⟨k, hk, hke⟩ ↦ hke ▸ hk, fun hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩⟩

/-- Monotonicity of `knnCloserOrEqualCount` with respect to query-to-covariate distance. -/
theorem knnCloserOrEqualCount_le_of_dist_le {X : κ → α} {x : α} {i₁ i₂ : κ}
    (h : dist x (X i₁) ≤ dist x (X i₂)) :
    knnCloserOrEqualCount X x i₁ ≤ knnCloserOrEqualCount X x i₂ := by
  classical
  rw [knnCloserOrEqualCount_eq_filter_card, knnCloserOrEqualCount_eq_filter_card]
  exact Finset.card_le_card fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans h⟩

/-- Equal distances from the query induce equal `knnCloserOrEqualCount` ranks. -/
theorem knnCloserOrEqualCount_eq_of_dist_eq {X : κ → α} {x : α} {i₁ i₂ : κ}
    (h : dist x (X i₁) = dist x (X i₂)) :
    knnCloserOrEqualCount X x i₁ = knnCloserOrEqualCount X x i₂ :=
  le_antisymm (knnCloserOrEqualCount_le_of_dist_le h.le)
    (knnCloserOrEqualCount_le_of_dist_le h.ge)

/-- Strict distance inequality induces a strictly larger `knnCloserOrEqualCount` rank. -/
theorem knnCloserOrEqualCount_lt_of_dist_lt {X : κ → α} {x : α} {i₁ i₂ : κ}
    (h : dist x (X i₁) < dist x (X i₂)) :
    knnCloserOrEqualCount X x i₁ < knnCloserOrEqualCount X x i₂ := by
  classical
  rw [knnCloserOrEqualCount_eq_filter_card, knnCloserOrEqualCount_eq_filter_card]
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans h.le⟩
  · have hi₂ : i₂ ∈ Finset.univ.filter fun j ↦ dist x (X j) ≤ dist x (X i₁) :=
      hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, le_rfl⟩)
    exact not_lt_of_ge (Finset.mem_filter.mp hi₂).2 h

/-- When distances from `x` are pairwise distinct, `knnCloserOrEqualCount X x` is injective. -/
theorem injective_knnCloserOrEqualCount_of_injective_dist {X : κ → α} {x : α}
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) :
    Function.Injective (knnCloserOrEqualCount X x) := by
  intro i₁ i₂ heq
  rcases lt_trichotomy (dist x (X i₁)) (dist x (X i₂)) with hlt | hd | hgt
  · exact absurd heq (knnCloserOrEqualCount_lt_of_dist_lt hlt).ne
  · exact hinj hd
  · exact absurd heq (knnCloserOrEqualCount_lt_of_dist_lt hgt).ne'

/-- Under pairwise distinct distances from `x`, `knnCloserOrEqualCount X x` maps `Finset.univ`
onto $\{1, \dots, |\kappa|\}$. -/
theorem image_knnCloserOrEqualCount_eq_Icc {X : κ → α} {x : α}
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) :
    Finset.univ.image (knnCloserOrEqualCount X x) = Finset.Icc 1 (Fintype.card κ) := by
  refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨one_le_knnCloserOrEqualCount X x i,
      knnCloserOrEqualCount_le_card X x i⟩
  · rw [Nat.card_Icc, Finset.card_image_of_injective _
      (injective_knnCloserOrEqualCount_of_injective_dist hinj), Finset.card_univ]
    omega

/-- For constant covariates $X_j \equiv x_0$, every index has rank $|\kappa|$. -/
@[simp] theorem knnCloserOrEqualCount_const (x₀ x : α) (i : κ) :
    knnCloserOrEqualCount (fun _ : κ ↦ x₀) x i = Fintype.card κ := by
  classical
  rw [knnCloserOrEqualCount_eq_filter_card]
  simp

/-- Finite index set of $k$-nearest neighbors
$N_k(X, x) = \{i \in \kappa : N_{\le}(X, x, i) \le k\}$. -/
noncomputable def knnSet (k : ℕ) (X : κ → α) (x : α) : Finset κ :=
  @Finset.filter κ (fun i ↦ knnCloserOrEqualCount X x i ≤ k) (Classical.decPred _) Finset.univ

/-- Unfolding lemma for `knnSet`. -/
lemma knnSet_def (k : ℕ) (X : κ → α) (x : α) :
    knnSet k X x =
      @Finset.filter κ (fun i ↦ knnCloserOrEqualCount X x i ≤ k)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `knnSet`. -/
@[simp, grind =] theorem mem_knnSet_iff {k : ℕ} {X : κ → α} {x : α} {i : κ} :
    i ∈ knnSet k X x ↔ knnCloserOrEqualCount X x i ≤ k := by
  rw [knnSet_def, @Finset.mem_filter]
  simp

/-- For $k = 0$, the $k$-nearest neighbor set is always empty. -/
@[simp] theorem knnSet_zero (X : κ → α) (x : α) : knnSet 0 X x = ∅ := by
  ext i
  simp only [mem_knnSet_iff, Finset.notMem_empty, iff_false, not_le]
  exact knnCloserOrEqualCount_pos X x i

/-- Over an empty sample index type, `knnSet` is empty. -/
@[simp] lemma knnSet_of_isEmpty [IsEmpty κ] (k : ℕ) (X : κ → α) (x : α) :
    knnSet k X x = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Monotonicity of `knnSet` in the neighbor parameter $k$. -/
theorem knnSet_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : κ → α) (x : α) :
    knnSet k₁ X x ⊆ knnSet k₂ X x := fun _ hi ↦
  mem_knnSet_iff.mpr ((mem_knnSet_iff.mp hi).trans hk)

/-- Whenever $|\kappa| \le k$, every sample belongs to `knnSet k X x`. -/
theorem knnSet_eq_univ_of_card_le {k : ℕ} (hk : Fintype.card κ ≤ k) (X : κ → α) (x : α) :
    knnSet k X x = Finset.univ := by
  ext i
  simp only [mem_knnSet_iff, Finset.mem_univ, iff_true]
  exact (knnCloserOrEqualCount_le_card X x i).trans hk

/-- Equivariance of `knnSet` under reindexing along an equivalence. -/
theorem map_equiv_knnSet {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (k : ℕ) (X : κ → α) (x : α) :
    (knnSet k (X ∘ e) x).map e.toEmbedding = knnSet k X x := by
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_knnSet_iff,
    knnCloserOrEqualCount_comp_equiv]
  exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩⟩

/-- Reindexing training covariates along an equivalence preserves `(knnSet k X x).card`. -/
theorem card_knnSet_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (k : ℕ) (X : κ → α) (x : α) :
    (knnSet k (X ∘ e) x).card = (knnSet k X x).card := by
  rw [← map_equiv_knnSet e k X x, Finset.card_map]

/-- Any sample at least as close to `x` as a member of `knnSet k X x` also lies in
`knnSet k X x`. -/
theorem mem_knnSet_of_dist_le {k : ℕ} {X : κ → α} {x : α} {i j : κ}
    (hi : i ∈ knnSet k X x) (hd : dist x (X j) ≤ dist x (X i)) :
    j ∈ knnSet k X x :=
  mem_knnSet_iff.mpr ((knnCloserOrEqualCount_le_of_dist_le hd).trans (mem_knnSet_iff.mp hi))

/-- Universal cardinality bound $|N_k(X, x)| \le k$, valid in the presence of arbitrary distance
ties. -/
theorem card_knnSet_le (k : ℕ) (X : κ → α) (x : α) : (knnSet k X x).card ≤ k := by
  classical
  rcases (knnSet k X x).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact Nat.zero_le k
  · obtain ⟨i_max, hi_mem, hi_max⟩ :=
      (knnSet k X x).exists_max_image (fun i ↦ dist x (X i)) hne
    have hsub : knnSet k X x ⊆ Finset.univ.filter fun j ↦ dist x (X j) ≤ dist x (X i_max) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi_max j hj⟩
    calc
      (knnSet k X x).card
        ≤ (Finset.univ.filter fun j ↦ dist x (X j) ≤ dist x (X i_max)).card :=
          Finset.card_le_card hsub
      _ = knnCloserOrEqualCount X x i_max := (knnCloserOrEqualCount_eq_filter_card X x i_max).symm
      _ ≤ k := mem_knnSet_iff.mp hi_mem

/-- Exact cardinality $|N_k(X, x)| = k$ whenever $k \le |\kappa|$ and the distances
$i \mapsto d(x, X_i)$ are pairwise distinct. -/
theorem card_knnSet_eq_of_injective_dist {k : ℕ} {X : κ → α} {x : α}
    (hk : k ≤ Fintype.card κ) (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) :
    (knnSet k X x).card = k := by
  have hinj_rank := injective_knnCloserOrEqualCount_of_injective_dist hinj
  have himg : ((knnSet k X x).image (knnCloserOrEqualCount X x)) = Finset.Icc 1 k := by
    ext m
    simp only [Finset.mem_image, mem_knnSet_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hik, rfl⟩
      exact ⟨one_le_knnCloserOrEqualCount X x i, hik⟩
    · rintro ⟨hm1, hmk⟩
      have hm_mem : m ∈ Finset.univ.image (knnCloserOrEqualCount X x) := by
        rw [image_knnCloserOrEqualCount_eq_Icc hinj]
        exact Finset.mem_Icc.mpr ⟨hm1, hmk.trans hk⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm_mem
      exact ⟨i, hmk, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj_rank, himg, Nat.card_Icc]
  omega

/-- Under pairwise distinct distances from `x` and $1 \le k \le |\kappa|$, `knnSet k X x` is
nonempty. -/
theorem knnSet_nonempty_of_injective_dist {k : ℕ} {X : κ → α} {x : α}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card κ)
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) :
    (knnSet k X x).Nonempty := by
  rw [← Finset.card_pos, card_knnSet_eq_of_injective_dist hkn hinj]
  exact hk1

/-- A strictly unique closest sample index `i₀` has `knnCloserOrEqualCount X x i₀ = 1`. -/
theorem knnCloserOrEqualCount_eq_one_of_unique_min {X : κ → α} {x : α} {i₀ : κ}
    (hmin : ∀ j ≠ i₀, dist x (X i₀) < dist x (X j)) :
    knnCloserOrEqualCount X x i₀ = 1 := by
  classical
  rw [knnCloserOrEqualCount_eq_filter_card]
  have hfilter : (Finset.univ.filter fun j ↦ dist x (X j) ≤ dist x (X i₀)) = {i₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hle ↦ by_contra fun hj ↦ not_lt_of_ge hle (hmin j hj), fun hj ↦ hj ▸ le_rfl⟩
  rw [hfilter, Finset.card_singleton]

/-- If `i₀` is the strictly unique closest sample to `x` and $1 \le k$, then
`i₀ ∈ knnSet k X x`. -/
theorem mem_knnSet_of_unique_min {k : ℕ} {X : κ → α} {x : α} {i₀ : κ}
    (hk : 1 ≤ k) (hmin : ∀ j ≠ i₀, dist x (X i₀) < dist x (X j)) :
    i₀ ∈ knnSet k X x := by
  rw [mem_knnSet_iff, knnCloserOrEqualCount_eq_one_of_unique_min hmin]
  exact hk

/-- If `x` admits a strictly unique closest sample index and $1 \le k$, then `knnSet k X x` is
nonempty. -/
theorem knnSet_nonempty_of_unique_min {k : ℕ} {X : κ → α} {x : α} {i₀ : κ}
    (hk : 1 ≤ k) (hmin : ∀ j ≠ i₀, dist x (X i₀) < dist x (X j)) :
    (knnSet k X x).Nonempty :=
  ⟨i₀, mem_knnSet_of_unique_min hk hmin⟩

/-- For constant covariates $X_j \equiv x_0$ and $k < |\kappa|$, tie multiplicity forces
`knnSet k X x = ∅`. -/
theorem knnSet_const_eq_empty_of_lt_card {k : ℕ} (hk : k < Fintype.card κ) (x₀ x : α) :
    knnSet k (fun _ : κ ↦ x₀) x = ∅ := by
  ext i
  simp only [mem_knnSet_iff, knnCloserOrEqualCount_const, Finset.notMem_empty, iff_false, not_le]
  exact hk

end KnnSet

/-- Concrete tie-induced emptiness witness on $\kappa = \mathrm{Fin}\,2$: for identical covariates
$X = (0, 0)$ in $\mathbb{R}$ and $k = 1$, every sample has rank $2$, so $N_1(X, 0) = \emptyset$ and
$|N_1(X, 0)| = 0 < 1$. -/
theorem exists_knnSet_empty_of_tie_fin2 :
    ∃ (X : Fin 2 → ℝ) (x : ℝ),
      (∀ i : Fin 2, knnCloserOrEqualCount X x i = 2) ∧
        knnSet 1 X x = ∅ ∧
        (knnSet 1 X x).card < 1 := by
  refine ⟨fun _ ↦ 0, 0, fun i ↦ ?_, ?_, ?_⟩
  · simp [knnCloserOrEqualCount_const]
  · exact knnSet_const_eq_empty_of_lt_card (by decide) 0 0
  · rw [knnSet_const_eq_empty_of_lt_card (by decide) (0 : ℝ) 0]
    simp

/-! ### Fixed-Denominator versus Self-Normalized $k$-NN Weights -/

section KnnWeights
variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

/-- Fixed-denominator $k$-nearest neighbor weight
$w^{\mathrm{fix}}_{k, i}(X, x) = k^{-1} \mathbf{1}_{i \in N_k(X, x)}$ (equal to $0$ when
$k = 0$). -/
noncomputable def knnFixedWeight (k : ℕ) (X : κ → α) (x : α) (i : κ) : ℝ :=
  @ite ℝ (i ∈ knnSet k X x) (Classical.propDecidable _) (k : ℝ)⁻¹ 0

/-- Unfolding lemma for `knnFixedWeight`. -/
lemma knnFixedWeight_def (k : ℕ) (X : κ → α) (x : α) :
    knnFixedWeight k X x =
      fun i ↦ @ite ℝ (i ∈ knnSet k X x) (Classical.propDecidable _) (k : ℝ)⁻¹ 0 := rfl

/-- Pointwise evaluation of `knnFixedWeight`. -/
@[grind =] lemma knnFixedWeight_apply (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    knnFixedWeight k X x i =
      @ite ℝ (i ∈ knnSet k X x) (Classical.propDecidable _) (k : ℝ)⁻¹ 0 := rfl

/-- Evaluation of `knnFixedWeight` on a member of `knnSet k X x`. -/
lemma knnFixedWeight_of_mem {k : ℕ} {X : κ → α} {x : α} {i : κ} (hi : i ∈ knnSet k X x) :
    knnFixedWeight k X x i = (k : ℝ)⁻¹ := by
  rw [knnFixedWeight_apply, ite_eq_left hi]

/-- Evaluation of `knnFixedWeight` outside `knnSet k X x`. -/
lemma knnFixedWeight_of_notMem {k : ℕ} {X : κ → α} {x : α} {i : κ} (hi : i ∉ knnSet k X x) :
    knnFixedWeight k X x i = 0 := by
  rw [knnFixedWeight_apply, ite_eq_right hi]

/-- At $k = 0$, every fixed-denominator $k$-NN weight vanishes. -/
@[simp] lemma knnFixedWeight_zero (X : κ → α) (x : α) (i : κ) :
    knnFixedWeight 0 X x i = 0 := by
  rw [knnFixedWeight_apply]
  simp

/-- Nonnegativity of `knnFixedWeight`. -/
theorem knnFixedWeight_nonneg (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    0 ≤ knnFixedWeight k X x i := by
  rw [knnFixedWeight_apply]
  split_ifs <;> positivity

/-- Every coordinate of `knnFixedWeight k X x` is at most $k^{-1}$. -/
theorem knnFixedWeight_le_inv (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    knnFixedWeight k X x i ≤ (k : ℝ)⁻¹ := by
  rw [knnFixedWeight_apply]
  split_ifs
  · exact le_rfl
  · positivity

/-- Reindexing covariates along an equivalence preserves `knnFixedWeight`. -/
theorem knnFixedWeight_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (k : ℕ) (X : κ → α) (x : α) (i : κ') :
    knnFixedWeight k (X ∘ e) x i = knnFixedWeight k X x (e i) := by
  rw [knnFixedWeight_apply, knnFixedWeight_apply]
  congr 1
  simp only [mem_knnSet_iff, knnCloserOrEqualCount_comp_equiv]

/-- Total mass of `knnFixedWeight` equals $|N_k(X, x)| / k$ (including $0 / 0 = 0$ at $k = 0$). -/
theorem sum_knnFixedWeight (k : ℕ) (X : κ → α) (x : α) :
    ∑ i, knnFixedWeight k X x i = ((knnSet k X x).card : ℝ) / k := by
  classical
  have hcongr : ∀ i : κ, knnFixedWeight k X x i = if i ∈ knnSet k X x then (k : ℝ)⁻¹ else 0 :=
    fun i ↦ by rw [knnFixedWeight_apply]; congr 1
  simp_rw [hcongr]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Total mass of `knnFixedWeight` never exceeds $1$, even under distance ties or $k = 0$. -/
theorem sum_knnFixedWeight_le_one (k : ℕ) (X : κ → α) (x : α) :
    ∑ i, knnFixedWeight k X x i ≤ 1 := by
  rw [sum_knnFixedWeight]
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))]
    exact_mod_cast card_knnSet_le k X x

/-- For $1 \le k$, `knnFixedWeight` sums to $1$ if and only if $|N_k(X, x)| = k$. -/
theorem sum_knnFixedWeight_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (X : κ → α) (x : α) :
    ∑ i, knnFixedWeight k X x i = 1 ↔ (knnSet k X x).card = k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_knnFixedWeight, div_eq_one_iff_eq hk_ne, Nat.cast_inj]

/-- Under pairwise distinct distances from `x` and $1 \le k \le |\kappa|$, `knnFixedWeight` sums
to $1$. -/
theorem sum_knnFixedWeight_eq_one_of_injective_dist {k : ℕ} {X : κ → α} {x : α}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card κ)
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) :
    ∑ i, knnFixedWeight k X x i = 1 :=
  (sum_knnFixedWeight_eq_one_iff hk1 X x).mpr (card_knnSet_eq_of_injective_dist hkn hinj)

/-- For $1 \le k$, `knnFixedWeight` is strictly sub-normalized ($\sum_i w_i < 1$) if and only if
$|N_k(X, x)| < k$. -/
theorem sum_knnFixedWeight_lt_one_iff {k : ℕ} (hk : 1 ≤ k) (X : κ → α) (x : α) :
    ∑ i, knnFixedWeight k X x i < 1 ↔ (knnSet k X x).card < k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [sum_knnFixedWeight, div_lt_one hk_pos, Nat.cast_lt]

/-- Squared-weight sum bound $\sum_i w^{\mathrm{fix}}_{k, i}(X, x)^2 \le k^{-1}$. -/
theorem sum_knnFixedWeight_sq_le_inv (k : ℕ) (X : κ → α) (x : α) :
    ∑ i, knnFixedWeight k X x i ^ 2 ≤ (k : ℝ)⁻¹ := by
  calc
    ∑ i, knnFixedWeight k X x i ^ 2
      ≤ ∑ i, (k : ℝ)⁻¹ * knnFixedWeight k X x i := Finset.sum_le_sum fun i _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (knnFixedWeight_le_inv k X x i)
          (knnFixedWeight_nonneg k X x i)
    _ = (k : ℝ)⁻¹ * ∑ i, knnFixedWeight k X x i := (Finset.mul_sum _ _ _).symm
    _ ≤ (k : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (sum_knnFixedWeight_le_one k X x) (by positivity)
    _ = (k : ℝ)⁻¹ := mul_one _

/-- Self-normalized $k$-nearest neighbor weight
$w_{k, i}(X, x) = |N_k(X, x)|^{-1} \mathbf{1}_{i \in N_k(X, x)}$ (guarded to $0$ when
$N_k(X, x) = \emptyset$). -/
noncomputable def knnWeight (k : ℕ) (X : κ → α) (x : α) (i : κ) : ℝ :=
  @ite ℝ (i ∈ knnSet k X x) (Classical.propDecidable _) ((knnSet k X x).card : ℝ)⁻¹ 0

/-- Unfolding lemma for `knnWeight`. -/
lemma knnWeight_def (k : ℕ) (X : κ → α) (x : α) :
    knnWeight k X x = fun i ↦
      @ite ℝ (i ∈ knnSet k X x) (Classical.propDecidable _) ((knnSet k X x).card : ℝ)⁻¹ 0 := rfl

/-- Pointwise evaluation of `knnWeight`. -/
@[grind =] lemma knnWeight_apply (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    knnWeight k X x i =
      @ite ℝ (i ∈ knnSet k X x) (Classical.propDecidable _) ((knnSet k X x).card : ℝ)⁻¹ 0 := rfl

/-- Evaluation of `knnWeight` on a member of `knnSet k X x`. -/
lemma knnWeight_of_mem {k : ℕ} {X : κ → α} {x : α} {i : κ} (hi : i ∈ knnSet k X x) :
    knnWeight k X x i = ((knnSet k X x).card : ℝ)⁻¹ := by
  rw [knnWeight_apply, ite_eq_left hi]

/-- Evaluation of `knnWeight` outside `knnSet k X x`. -/
lemma knnWeight_of_notMem {k : ℕ} {X : κ → α} {x : α} {i : κ} (hi : i ∉ knnSet k X x) :
    knnWeight k X x i = 0 := by
  rw [knnWeight_apply, ite_eq_right hi]

/-- When `knnSet k X x = ∅`, every self-normalized $k$-NN weight vanishes. -/
lemma knnWeight_of_eq_empty {k : ℕ} {X : κ → α} {x : α} (hemp : knnSet k X x = ∅) (i : κ) :
    knnWeight k X x i = 0 := by
  rw [knnWeight_apply, hemp]
  simp

/-- At $k = 0$, every self-normalized $k$-NN weight vanishes. -/
@[simp] lemma knnWeight_zero (X : κ → α) (x : α) (i : κ) : knnWeight 0 X x i = 0 :=
  knnWeight_of_eq_empty (knnSet_zero X x) i

/-- Nonnegativity of `knnWeight`. -/
theorem knnWeight_nonneg (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    0 ≤ knnWeight k X x i := by
  rw [knnWeight_apply]
  split_ifs <;> positivity

/-- Every coordinate of `knnWeight` is at most $1$. -/
theorem knnWeight_le_one (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    knnWeight k X x i ≤ 1 := by
  by_cases hi : i ∈ knnSet k X x
  · rw [knnWeight_of_mem hi]
    have hcard : (1 : ℝ) ≤ (knnSet k X x).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    exact inv_le_one_of_one_le₀ hcard
  · rw [knnWeight_of_notMem hi]
    exact zero_le_one

/-- Reindexing covariates along an equivalence preserves `knnWeight`. -/
theorem knnWeight_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (k : ℕ) (X : κ → α) (x : α) (i : κ') :
    knnWeight k (X ∘ e) x i = knnWeight k X x (e i) := by
  rw [knnWeight_apply, knnWeight_apply, card_knnSet_comp_equiv e k X x]
  congr 1
  simp only [mem_knnSet_iff, knnCloserOrEqualCount_comp_equiv]

/-- Whenever $|N_k(X, x)| = k$, `knnWeight` coincides with `knnFixedWeight`. -/
theorem knnWeight_eq_knnFixedWeight_of_card_eq {k : ℕ} {X : κ → α} {x : α}
    (hcard : (knnSet k X x).card = k) (i : κ) :
    knnWeight k X x i = knnFixedWeight k X x i := by
  rw [knnWeight_apply, knnFixedWeight_apply, hcard]

/-- Under pairwise distinct distances from `x` and $k \le |\kappa|$, `knnWeight` coincides with
`knnFixedWeight`. -/
theorem knnWeight_eq_knnFixedWeight_of_injective_dist {k : ℕ} {X : κ → α} {x : α}
    (hkn : k ≤ Fintype.card κ) (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) (i : κ) :
    knnWeight k X x i = knnFixedWeight k X x i :=
  knnWeight_eq_knnFixedWeight_of_card_eq (card_knnSet_eq_of_injective_dist hkn hinj) i

/-- Whenever `knnSet k X x` is nonempty, the self-normalized $k$-NN weights sum to $1$. -/
theorem sum_knnWeight_eq_one {k : ℕ} {X : κ → α} {x : α} (hne : (knnSet k X x).Nonempty) :
    ∑ i, knnWeight k X x i = 1 := by
  classical
  have hcongr : ∀ i : κ,
      knnWeight k X x i = if i ∈ knnSet k X x then ((knnSet k X x).card : ℝ)⁻¹ else 0 :=
    fun i ↦ by rw [knnWeight_apply]; congr 1
  simp_rw [hcongr]
  have hcard_ne : ((knnSet k X x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hcard_ne]

/-- When `knnSet k X x = ∅`, the self-normalized $k$-NN weights sum to $0$. -/
theorem sum_knnWeight_eq_zero_of_eq_empty {k : ℕ} {X : κ → α} {x : α}
    (hemp : knnSet k X x = ∅) :
    ∑ i, knnWeight k X x i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ knnWeight_of_eq_empty hemp i

/-- Unconditionally, the self-normalized $k$-NN weights sum to at most $1$. -/
theorem sum_knnWeight_le_one (k : ℕ) (X : κ → α) (x : α) :
    ∑ i, knnWeight k X x i ≤ 1 := by
  rcases (knnSet k X x).eq_empty_or_nonempty with hemp | hne
  · rw [sum_knnWeight_eq_zero_of_eq_empty hemp]
    exact zero_le_one
  · rw [sum_knnWeight_eq_one hne]

/-- Exact squared-weight sum identity $\sum_i w_{k, i}(X, x)^2 = |N_k(X, x)|^{-1}$ (including
$0^{-1} = 0$ when $N_k(X, x) = \emptyset$). -/
theorem sum_knnWeight_sq_eq_inv_card (k : ℕ) (X : κ → α) (x : α) :
    ∑ i, knnWeight k X x i ^ 2 = ((knnSet k X x).card : ℝ)⁻¹ := by
  classical
  rcases (knnSet k X x).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero, inv_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [knnWeight_of_eq_empty hemp, sq, zero_mul]
  · have hcongr : ∀ i : κ,
        knnWeight k X x i ^ 2 =
          if i ∈ knnSet k X x then (((knnSet k X x).card : ℝ)⁻¹) ^ 2 else 0 := fun i ↦ by
      by_cases hi : i ∈ knnSet k X x
      · rw [ite_eq_left hi, knnWeight_of_mem hi]
      · rw [ite_eq_right hi, knnWeight_of_notMem hi, sq, zero_mul]
    simp_rw [hcongr]
    have hcard_ne : ((knnSet k X x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, sq, ← mul_assoc,
      mul_inv_cancel₀ hcard_ne, one_mul]

end KnnWeights

/-! ### Convex Weight Mixtures, Family Averaging, and the $k$-NN Linear Smoother -/

section WeightMixturesPointwise

/-- Affine or convex combination of two weight vectors,
$w^{(\gamma)}_i = \gamma w_{1, i} + (1 - \gamma) w_{2, i}$. -/
def mixWeights {κ : Type*} (γ : ℝ) (w₁ w₂ : κ → ℝ) (i : κ) : ℝ :=
  γ * w₁ i + (1 - γ) * w₂ i

/-- Unfolding lemma for `mixWeights`. -/
lemma mixWeights_def {κ : Type*} (γ : ℝ) (w₁ w₂ : κ → ℝ) :
    mixWeights γ w₁ w₂ = fun i ↦ γ * w₁ i + (1 - γ) * w₂ i := rfl

/-- Pointwise evaluation of `mixWeights`. -/
@[simp, grind =] lemma mixWeights_apply {κ : Type*} (γ : ℝ) (w₁ w₂ : κ → ℝ) (i : κ) :
    mixWeights γ w₁ w₂ i = γ * w₁ i + (1 - γ) * w₂ i := rfl

/-- Nonnegativity of `mixWeights` for mixing parameter $\gamma \in [0, 1]$ and nonnegative weight
vectors. -/
theorem mixWeights_nonneg {κ : Type*} {γ : ℝ} {w₁ w₂ : κ → ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) (i : κ) :
    0 ≤ mixWeights γ w₁ w₂ i := by
  rw [mixWeights_apply]
  exact add_nonneg (mul_nonneg hγ0 (hw₁ i)) (mul_nonneg (sub_nonneg.mpr hγ1) (hw₂ i))

/-- Uniform average of a family of weight vectors over a finite index set `N`,
$\bar{w}_{N, i} = |N|^{-1} \sum_{m \in N} w_{m, i}$ (equal to $0$ when $N = \emptyset$). -/
noncomputable def avgFamilyWeights {μ κ : Type*} (N : Finset μ) (w : μ → κ → ℝ) (i : κ) : ℝ :=
  (N.card : ℝ)⁻¹ * ∑ m ∈ N, w m i

/-- Unfolding lemma for `avgFamilyWeights`. -/
lemma avgFamilyWeights_def {μ κ : Type*} (N : Finset μ) (w : μ → κ → ℝ) :
    avgFamilyWeights N w = fun i ↦ (N.card : ℝ)⁻¹ * ∑ m ∈ N, w m i := rfl

/-- Pointwise evaluation of `avgFamilyWeights`. -/
@[simp, grind =] lemma avgFamilyWeights_apply {μ κ : Type*}
    (N : Finset μ) (w : μ → κ → ℝ) (i : κ) :
    avgFamilyWeights N w i = (N.card : ℝ)⁻¹ * ∑ m ∈ N, w m i := rfl

/-- Nonnegativity of `avgFamilyWeights` when every member weight vector in `N` is nonnegative. -/
theorem avgFamilyWeights_nonneg {μ κ : Type*} {N : Finset μ} {w : μ → κ → ℝ}
    (hw : ∀ m ∈ N, ∀ i, 0 ≤ w m i) (i : κ) :
    0 ≤ avgFamilyWeights N w i := by
  rw [avgFamilyWeights_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N.card))
    (Finset.sum_nonneg fun m hm ↦ hw m hm i)

end WeightMixturesPointwise

section WeightMixturesFintype
variable {κ : Type*} [Fintype κ]

/-- Total weight sum of `mixWeights` is the affine combination of the component weight sums. -/
theorem sum_mixWeights (γ : ℝ) (w₁ w₂ : κ → ℝ) :
    ∑ i, mixWeights γ w₁ w₂ i = γ * ∑ i, w₁ i + (1 - γ) * ∑ i, w₂ i := by
  simp only [mixWeights_apply, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `mixWeights` preserves unit weight normalization for every $\gamma \in \mathbb{R}$. -/
theorem sum_mixWeights_eq_one (γ : ℝ) {w₁ w₂ : κ → ℝ}
    (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ i, w₂ i = 1) :
    ∑ i, mixWeights γ w₁ w₂ i = 1 := by
  rw [sum_mixWeights, hw₁, hw₂]
  ring

/-- Convexity bound for the squared-weight sum of `mixWeights` when $\gamma \in [0, 1]$. -/
theorem sum_mixWeights_sq_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w₁ w₂ : κ → ℝ) :
    ∑ i, mixWeights γ w₁ w₂ i ^ 2 ≤
      γ * ∑ i, w₁ i ^ 2 + (1 - γ) * ∑ i, w₂ i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mixWeights_apply]
  have hnonneg : 0 ≤ γ * (1 - γ) * (w₁ i - w₂ i) ^ 2 :=
    mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hγ1)) (sq_nonneg _)
  nlinarith

/-- `linearSmoother` commutes with `mixWeights` in its weight argument. -/
theorem linearSmoother_mixWeights (γ : ℝ) (w₁ w₂ y : κ → ℝ) :
    linearSmoother (mixWeights γ w₁ w₂) y =
      γ * linearSmoother w₁ y + (1 - γ) * linearSmoother w₂ y := by
  simp only [linearSmoother_apply, mixWeights_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Total weight sum of `avgFamilyWeights` equals the average of the family's weight sums. -/
theorem sum_avgFamilyWeights {μ : Type*} (N : Finset μ) (w : μ → κ → ℝ) :
    ∑ i, avgFamilyWeights N w i = (N.card : ℝ)⁻¹ * ∑ m ∈ N, ∑ i, w m i := by
  simp only [avgFamilyWeights_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- `avgFamilyWeights` preserves unit weight normalization over any nonempty index set `N`. -/
theorem sum_avgFamilyWeights_eq_one {μ : Type*} {N : Finset μ} {w : μ → κ → ℝ}
    (hN : N.Nonempty) (hw : ∀ m ∈ N, ∑ i, w m i = 1) :
    ∑ i, avgFamilyWeights N w i = 1 := by
  have hcard_ne : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.card_pos.ne'
  rw [sum_avgFamilyWeights, Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hcard_ne]

/-- Jensen--Cauchy--Schwarz bound for the squared-weight sum of `avgFamilyWeights`. -/
theorem sum_avgFamilyWeights_sq_le {μ : Type*} (N : Finset μ) (w : μ → κ → ℝ) :
    ∑ i, avgFamilyWeights N w i ^ 2 ≤ (N.card : ℝ)⁻¹ * ∑ m ∈ N, ∑ i, w m i ^ 2 := by
  rcases N.eq_empty_or_nonempty with rfl | hN
  · simp
  · have hpos : (0 : ℝ) < N.card := Nat.cast_pos.mpr hN.card_pos
    rw [Finset.mul_sum]
    have hcomm : ∑ m ∈ N, (N.card : ℝ)⁻¹ * ∑ i, w m i ^ 2 =
        ∑ i, (N.card : ℝ)⁻¹ * ∑ m ∈ N, w m i ^ 2 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [avgFamilyWeights_apply, mul_pow, sq]
    have hcs : (∑ m ∈ N, 1 * w m i) ^ 2 ≤ (∑ m ∈ N, (1 : ℝ) ^ 2) * ∑ m ∈ N, w m i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq N (fun _ ↦ (1 : ℝ)) (fun m ↦ w m i)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc
      (N.card : ℝ)⁻¹ * (N.card : ℝ)⁻¹ * (∑ m ∈ N, w m i) ^ 2
        ≤ (N.card : ℝ)⁻¹ * (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ∑ m ∈ N, w m i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (N.card : ℝ)⁻¹ * ∑ m ∈ N, w m i ^ 2 := by
          rw [mul_assoc ((N.card : ℝ)⁻¹), inv_mul_cancel_left₀ hpos.ne']

/-- `linearSmoother` commutes with `avgFamilyWeights` in its weight argument. -/
theorem linearSmoother_avgFamilyWeights {μ : Type*} (N : Finset μ) (w : μ → κ → ℝ) (y : κ → ℝ) :
    linearSmoother (avgFamilyWeights N w) y =
      (N.card : ℝ)⁻¹ * ∑ m ∈ N, linearSmoother (w m) y := by
  simp only [linearSmoother_apply, avgFamilyWeights_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

end WeightMixturesFintype

/-- Stone's asymptotic local-weight conditions at `z` are closed under binary convex combinations
`mixWeights γ` for $\gamma \in [0, 1]$. -/
theorem IsStoneWeightSeq.mixWeights {α : Type*} [PseudoMetricSpace α]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {x : ∀ n, κ n → α} {w₁ w₂ : ∀ n, κ n → ℝ} {z : α}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw₁ : IsStoneWeightSeq x w₁ z) (hw₂ : IsStoneWeightSeq x w₂ z) :
    IsStoneWeightSeq x (fun n ↦ ProbabilityTheory.mixWeights γ (w₁ n) (w₂ n)) z := by
  rw [isStoneWeightSeq_iff]
  refine ⟨fun n i ↦ mixWeights_nonneg hγ0 hγ1 (hw₁.nonneg n) (hw₂.nonneg n) i, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun n ↦ γ * ∑ i, w₁ n i + (1 - γ) * ∑ i, w₂ n i)
        atTop (𝓝 (γ * 1 + (1 - γ) * 1)) :=
      (hw₁.tendsto_sum.const_mul γ).add (hw₂.tendsto_sum.const_mul (1 - γ))
    rw [show γ * 1 + (1 - γ) * 1 = (1 : ℝ) by ring] at hlim
    exact hlim.congr fun n ↦ (sum_mixWeights γ (w₁ n) (w₂ n)).symm
  · intro δ hδ
    have hlim : Tendsto
        (fun n ↦ γ * ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w₁ n i) (x n i) +
          (1 - γ) * ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w₂ n i) (x n i))
        atTop (𝓝 (γ * 0 + (1 - γ) * 0)) :=
      ((hw₁.tendsto_tail hδ).const_mul γ).add ((hw₂.tendsto_tail hδ).const_mul (1 - γ))
    rw [show γ * 0 + (1 - γ) * 0 = (0 : ℝ) by ring] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hfar : x n i ∈ {u : α | δ ≤ dist z u}
    · rw [Set.indicator_of_mem hfar, Set.indicator_of_mem hfar, Set.indicator_of_mem hfar,
        mixWeights_apply]
    · rw [Set.indicator_of_notMem hfar, Set.indicator_of_notMem hfar,
        Set.indicator_of_notMem hfar]
      ring
  · have hupper : Tendsto (fun n ↦ γ * ∑ i, w₁ n i ^ 2 + (1 - γ) * ∑ i, w₂ n i ^ 2)
        atTop (𝓝 (γ * 0 + (1 - γ) * 0)) :=
      (hw₁.tendsto_sum_sq.const_mul γ).add (hw₂.tendsto_sum_sq.const_mul (1 - γ))
    rw [show γ * 0 + (1 - γ) * 0 = (0 : ℝ) by ring] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (fun n ↦ sum_mixWeights_sq_le hγ0 hγ1 (w₁ n) (w₂ n))

section KnnEstimator
variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

/-- Self-normalized $k$-nearest neighbor regression estimator
$\hat{m}_k(X, y; x) = \sum_{i \in \kappa} w_{k, i}(X, x) y_i$. -/
noncomputable def knnEstimator (k : ℕ) (X : κ → α) (y : κ → ℝ) (x : α) : ℝ :=
  linearSmoother (knnWeight k X x) y

/-- Unfolding lemma for `knnEstimator`. -/
lemma knnEstimator_def (k : ℕ) (X : κ → α) (y : κ → ℝ) :
    knnEstimator k X y = fun x ↦ linearSmoother (knnWeight k X x) y := rfl

/-- Pointwise evaluation of `knnEstimator`. -/
@[grind =] lemma knnEstimator_apply (k : ℕ) (X : κ → α) (y : κ → ℝ) (x : α) :
    knnEstimator k X y x = linearSmoother (knnWeight k X x) y := rfl

/-- Sample-average representation
$\hat{m}_k(X, y; x) = |N_k(X, x)|^{-1} \sum_{i \in N_k(X, x)} y_i$ (evaluating to $0$ when
$N_k(X, x) = \emptyset$). -/
theorem knnEstimator_eq_inv_card_mul_sum (k : ℕ) (X : κ → α) (y : κ → ℝ) (x : α) :
    knnEstimator k X y x = ((knnSet k X x).card : ℝ)⁻¹ * ∑ i ∈ knnSet k X x, y i := by
  classical
  rw [knnEstimator_apply, linearSmoother_apply, Finset.mul_sum]
  have hcongr : ∀ i : κ,
      knnWeight k X x i * y i =
        if i ∈ knnSet k X x then ((knnSet k X x).card : ℝ)⁻¹ * y i else 0 := fun i ↦ by
    by_cases hi : i ∈ knnSet k X x
    · rw [ite_eq_left hi, knnWeight_of_mem hi]
    · rw [ite_eq_right hi, knnWeight_of_notMem hi, zero_mul]
  simp_rw [hcongr]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- At $k = 0$, `knnEstimator` evaluates to $0$. -/
@[simp] theorem knnEstimator_zero (X : κ → α) (y : κ → ℝ) (x : α) :
    knnEstimator 0 X y x = 0 := by
  rw [knnEstimator_eq_inv_card_mul_sum, knnSet_zero]
  simp

/-- When `knnSet k X x = ∅`, `knnEstimator` evaluates to $0$. -/
theorem knnEstimator_of_eq_empty {k : ℕ} {X : κ → α} {x : α} (y : κ → ℝ)
    (hemp : knnSet k X x = ∅) :
    knnEstimator k X y x = 0 := by
  rw [knnEstimator_eq_inv_card_mul_sum, hemp]
  simp

/-- Reindexing covariates and responses along an equivalence preserves `knnEstimator`. -/
theorem knnEstimator_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (k : ℕ) (X : κ → α) (y : κ → ℝ) (x : α) :
    knnEstimator k (X ∘ e) (y ∘ e) x = knnEstimator k X y x := by
  rw [knnEstimator_apply, knnEstimator_apply,
    show knnWeight k (X ∘ e) x = knnWeight k X x ∘ e by
      ext i; exact knnWeight_comp_equiv e k X x i,
    linearSmoother_comp_equiv]

/-- Additivity of `knnEstimator` in the response vector `y`. -/
theorem knnEstimator_add (k : ℕ) (X : κ → α) (y₁ y₂ : κ → ℝ) (x : α) :
    knnEstimator k X (fun i ↦ y₁ i + y₂ i) x = knnEstimator k X y₁ x + knnEstimator k X y₂ x := by
  simp only [knnEstimator_apply, linearSmoother_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `knnEstimator` in the response vector `y`. -/
theorem knnEstimator_smul (k : ℕ) (X : κ → α) (c : ℝ) (y : κ → ℝ) (x : α) :
    knnEstimator k X (fun i ↦ c * y i) x = c * knnEstimator k X y x := by
  simp only [knnEstimator_apply, linearSmoother_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Constant-response preservation: whenever `knnSet k X x` is nonempty, `knnEstimator` reproduces
any constant $c \in \mathbb{R}$. -/
theorem knnEstimator_const {k : ℕ} {X : κ → α} {x : α}
    (hne : (knnSet k X x).Nonempty) (c : ℝ) :
    knnEstimator k X (fun _ ↦ c) x = c := by
  rw [knnEstimator_apply, linearSmoother_apply, ← Finset.sum_mul, sum_knnWeight_eq_one hne, one_mul]

/-- Constant-shift equivariance of `knnEstimator` whenever `knnSet k X x` is nonempty. -/
theorem knnEstimator_add_const {k : ℕ} {X : κ → α} {x : α}
    (hne : (knnSet k X x).Nonempty) (y : κ → ℝ) (c : ℝ) :
    knnEstimator k X (fun i ↦ y i + c) x = knnEstimator k X y x + c := by
  rw [knnEstimator_add, knnEstimator_const hne c]

/-- When `knnSet k X x = ∅`, constant preservation fails for every $c \ne 0$. -/
theorem knnEstimator_const_ne_of_eq_empty {k : ℕ} {X : κ → α} {x : α}
    (hemp : knnSet k X x = ∅) {c : ℝ} (hc : c ≠ 0) :
    knnEstimator k X (fun _ ↦ c) x ≠ c := by
  rw [knnEstimator_of_eq_empty _ hemp]
  exact hc.symm

/-- Lower interval bound: if `knnSet k X x` is nonempty and $a \le y_i$ on `knnSet k X x`, then
$a \le \hat{m}_k(X, y; x)$. -/
theorem le_knnEstimator {k : ℕ} {X : κ → α} {y : κ → ℝ} {x : α} {a : ℝ}
    (hne : (knnSet k X x).Nonempty) (ha : ∀ i ∈ knnSet k X x, a ≤ y i) :
    a ≤ knnEstimator k X y x := by
  have hcard_pos : (0 : ℝ) < (knnSet k X x).card := Nat.cast_pos.mpr hne.card_pos
  rw [knnEstimator_eq_inv_card_mul_sum, le_inv_mul_iff₀ hcard_pos]
  calc
    (knnSet k X x).card * a = ∑ _i ∈ knnSet k X x, a := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ knnSet k X x, y i := Finset.sum_le_sum ha

/-- Upper interval bound: if `knnSet k X x` is nonempty and $y_i \le b$ on `knnSet k X x`, then
$\hat{m}_k(X, y; x) \le b$. -/
theorem knnEstimator_le {k : ℕ} {X : κ → α} {y : κ → ℝ} {x : α} {b : ℝ}
    (hne : (knnSet k X x).Nonempty) (hb : ∀ i ∈ knnSet k X x, y i ≤ b) :
    knnEstimator k X y x ≤ b := by
  have hcard_pos : (0 : ℝ) < (knnSet k X x).card := Nat.cast_pos.mpr hne.card_pos
  rw [knnEstimator_eq_inv_card_mul_sum, inv_mul_le_iff₀ hcard_pos]
  calc
    ∑ i ∈ knnSet k X x, y i ≤ ∑ _i ∈ knnSet k X x, b := Finset.sum_le_sum hb
    _ = (knnSet k X x).card * b := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Pointwise Hölder bias bound for `knnEstimator` when `knnSet k X x` is nonempty. -/
theorem abs_knnEstimator_sub_le_of_holder {k : ℕ} {X : κ → α} {m : α → ℝ} {x : α} {L β : ℝ}
    (hne : (knnSet k X x).Nonempty) (hm : ∀ u, |m u - m x| ≤ L * dist x u ^ β) :
    |knnEstimator k X (fun i ↦ m (X i)) x - m x| ≤
      L * (((knnSet k X x).card : ℝ)⁻¹ * ∑ i ∈ knnSet k X x, dist x (X i) ^ β) := by
  rw [knnEstimator_apply, linearSmoother_apply, ← knnEstimator_eq_inv_card_mul_sum,
    knnEstimator_apply, linearSmoother_apply]
  exact abs_sum_mul_sub_le_of_holder (knnWeight_nonneg k X x) (sum_knnWeight_eq_one hne) hm

/-- Fixed-design mean squared error bound for `knnEstimator` under Hölder smoothness of `m` and
pairwise independent $L^2(\mu)$ responses with $\mathbb{E}[Y_i] = m(X_i)$ and
$\mathrm{Var}(Y_i) \le v$. -/
theorem mse_knnEstimator_fixed_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {X : κ → α} {m : α → ℝ} {x : α} {L β v : ℝ}
    {Y : κ → Ω → ℝ} (hne : (knnSet k X x).Nonempty)
    (hm : ∀ u, |m u - m x| ≤ L * dist x u ^ β)
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[μ] Y j) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = m (X i)) (hvar : ∀ i, Var[Y i; μ] ≤ v) :
    ∫ ω, (knnEstimator k X (fun i ↦ Y i ω) x - m x) ^ 2 ∂μ ≤
      (L * (((knnSet k X x).card : ℝ)⁻¹ * ∑ i ∈ knnSet k X x, dist x (X i) ^ β)) ^ 2 +
        v / (knnSet k X x).card := by
  simp only [knnEstimator_apply]
  rw [integral_linearSmoother_sub_sq X (knnWeight k X x) m x hindep hY hmean]
  have hbias_abs := abs_knnEstimator_sub_le_of_holder hne hm
  rw [knnEstimator_apply, linearSmoother_apply] at hbias_abs
  have hbias_sq :
      (∑ i, knnWeight k X x i * m (X i) - m x) ^ 2 ≤
        (L * (((knnSet k X x).card : ℝ)⁻¹ * ∑ i ∈ knnSet k X x, dist x (X i) ^ β)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbias_abs 2
  have hvar_sum : ∑ i, knnWeight k X x i ^ 2 * Var[Y i; μ] ≤ v / (knnSet k X x).card := by
    calc
      ∑ i, knnWeight k X x i ^ 2 * Var[Y i; μ]
        ≤ ∑ i, knnWeight k X x i ^ 2 * v :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)
      _ = (∑ i, knnWeight k X x i ^ 2) * v := (Finset.sum_mul _ _ _).symm
      _ = v / (knnSet k X x).card := by
          rw [sum_knnWeight_sq_eq_inv_card, div_eq_mul_inv, mul_comm]
  exact add_le_add hbias_sq hvar_sum

end KnnEstimator

/-- Concrete distinct-distance witness on $\kappa = \mathrm{Fin}\,3$: for covariates
$X = (0, 1, 2)$ in $\mathbb{R}$, query $x = -1$, $k = 2$, and responses $y = (2, 4, 6)$, the
distances $i \mapsto d(-1, X_i) = i + 1$ are injective, $|N_2(X, -1)| = 2$, the fixed and
self-normalized weights coincide and sum to $1$, and $\hat{m}_2(X, y; -1) = 3$. -/
theorem exists_knnEstimator_distinct_fin3 :
    ∃ (X y : Fin 3 → ℝ) (x : ℝ),
      Function.Injective (fun i : Fin 3 ↦ dist x (X i)) ∧
        knnSet 2 X x = {0, 1} ∧
        (knnSet 2 X x).card = 2 ∧
        knnWeight 2 X x = knnFixedWeight 2 X x ∧
        ∑ i, knnWeight 2 X x i = 1 ∧
        knnEstimator 2 X y x = 3 := by
  let X : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 3 → ℝ := fun i ↦ 2 * (i : ℝ) + 2
  have hdist : ∀ i : Fin 3, dist (-1 : ℝ) (X i) = (i : ℝ) + 1 := fun i ↦ by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  have hinj : Function.Injective (fun i : Fin 3 ↦ dist (-1 : ℝ) (X i)) := by
    intro i j hij
    dsimp only at hij
    rw [hdist, hdist] at hij
    have hij_nat : (i : ℕ) = (j : ℕ) := by exact_mod_cast add_right_cancel hij
    exact Fin.ext hij_nat
  have hr0_ge : 1 ≤ knnCloserOrEqualCount X (-1) 0 := one_le_knnCloserOrEqualCount X (-1) 0
  have hr01 : knnCloserOrEqualCount X (-1) 0 < knnCloserOrEqualCount X (-1) 1 :=
    knnCloserOrEqualCount_lt_of_dist_lt (by rw [hdist, hdist]; norm_num)
  have hr12 : knnCloserOrEqualCount X (-1) 1 < knnCloserOrEqualCount X (-1) 2 :=
    knnCloserOrEqualCount_lt_of_dist_lt (by rw [hdist, hdist]; norm_num)
  have hr2_le : knnCloserOrEqualCount X (-1) 2 ≤ 3 := by
    simpa using knnCloserOrEqualCount_le_card X (-1) 2
  have hset : knnSet 2 X (-1) = {0, 1} := by
    ext i
    fin_cases i <;> simp only [mem_knnSet_iff]
    · simp; omega
    · simp; omega
    · simp; omega
  have hcard : (knnSet 2 X (-1)).card = 2 :=
    card_knnSet_eq_of_injective_dist (by decide) hinj
  refine ⟨X, y, -1, hinj, hset, hcard, ?_, ?_, ?_⟩
  · ext i
    exact knnWeight_eq_knnFixedWeight_of_card_eq hcard i
  · exact sum_knnWeight_eq_one (by rw [hset]; simp)
  · rw [knnEstimator_eq_inv_card_mul_sum, hset]
    norm_num [y]

end ProbabilityTheory
