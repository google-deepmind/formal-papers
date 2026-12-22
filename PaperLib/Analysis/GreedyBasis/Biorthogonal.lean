module

public import PaperLib.Analysis.GreedyBasis.EnlargedGreedy

/-!
# Semi-Normalized Biorthogonal Bases, UL Property, and Enlarged Quasi-Greediness

Develops semi-normalized biorthogonal bases (`GreedyBasis.BiorthogonalBasis`) in normed spaces over
`𝕜 ∈ {ℝ, ℂ}` (`0`-indexed `ℕ`) without assuming totality (`total`) of the coordinate functionals:
1. `BiorthogonalBasis`, `CoeFun` coercion, `linearIndependent`, `infiniteDimensional`, and
   conversions with `MarkushevichBasis`.
2. Core API (`proj`, `projCLM`, `partialSum`, `indicatorSum`, `unsignedIndicatorSum`, `support`,
   `coordSupNorm`), disjoint finite-support approximation, extreme-point unit-sign convexity,
   greedy sets, Schauder/unconditional predicates, projection vs. suppression quasi-greediness
   (`IsQuasiGreedyProjWith`, `IsSuppressionQuasiGreedyWith`, `quasiGreedyProjConst`,
   `suppressionQuasiGreedyConst`), and automatic totality.
3. Algebraic finite-sum level truncation and coefficient-adding without `total`, sharp `2 * C_q`
   (`ℝ`) and `4 * C_q` (`𝕜 ∈ {ℝ, ℂ}`) UL and sign-equivalence bounds, enlarged quasi-greediness
   for `m ↦ ⌈λ m⌉₊` (`isSuppressionQuasiGreedy_of_enlarged_ceilMul`), and `C₀(ℕ, ℝ)` witnesses.

## Main declarations

- `GreedyBasis.BiorthogonalBasis`, `GreedyBasis.BiorthogonalBasis.linearIndependent`,
  `GreedyBasis.BiorthogonalBasis.infiniteDimensional`,
  `GreedyBasis.MarkushevichBasis.toBiorthogonalBasis`,
  `GreedyBasis.BiorthogonalBasis.toMarkushevichBasis`
- `GreedyBasis.BiorthogonalBasis.proj`, `GreedyBasis.BiorthogonalBasis.projCLM`,
  `GreedyBasis.BiorthogonalBasis.partialSum`, `GreedyBasis.BiorthogonalBasis.indicatorSum`,
  `GreedyBasis.BiorthogonalBasis.unsignedIndicatorSum`, `GreedyBasis.BiorthogonalBasis.support`,
  `GreedyBasis.BiorthogonalBasis.coordSupNorm`,
  `GreedyBasis.BiorthogonalBasis.disjoint_coe_support_iff`,
  `GreedyBasis.BiorthogonalBasis.proj_eq_zero_of_disjoint_support`,
  `GreedyBasis.BiorthogonalBasis.support_sub_proj_eq`,
  `GreedyBasis.BiorthogonalBasis.proj_proj_of_subset`,
  `GreedyBasis.BiorthogonalBasis.proj_sub_proj`,
  `GreedyBasis.BiorthogonalBasis.exists_tendsto_finiteSupport_disjoint`,
  `GreedyBasis.BiorthogonalBasis.norm_add_sum_le_exists_unitSign`,
  `GreedyBasis.BiorthogonalBasis.norm_add_proj_le_exists_unitSign`
- `GreedyBasis.BiorthogonalBasis.IsGreedySet`, `GreedyBasis.BiorthogonalBasis.IsSchauderWith`,
  `GreedyBasis.BiorthogonalBasis.IsUnconditionalWith`,
  `GreedyBasis.BiorthogonalBasis.IsQuasiGreedyProjWith`,
  `GreedyBasis.BiorthogonalBasis.IsSuppressionQuasiGreedyWith`,
  `GreedyBasis.BiorthogonalBasis.quasiGreedyProjConst`,
  `GreedyBasis.BiorthogonalBasis.suppressionQuasiGreedyConst`,
  `GreedyBasis.BiorthogonalBasis.IsSuppressionQuasiGreedyWith.total`,
  `GreedyBasis.BiorthogonalBasis.IsQuasiGreedyProjWith.total`,
  `GreedyBasis.BiorthogonalBasis.IsSuppressionQuasiGreedy.toMarkushevichBasis`
- `GreedyBasis.BiorthogonalBasis.levelTruncation`, `GreedyBasis.BiorthogonalBasis.strictLevelSet`,
  `GreedyBasis.BiorthogonalBasis.truncationOp`,
  `GreedyBasis.BiorthogonalBasis.isSuppressionQuasiGreedyWith_one_of_norm_le_norm_add_basis`,
  `GreedyBasis.BiorthogonalBasis.IsQuasiGreedyProjWith.norm_sum_le_two_mul_of_real`,
  `GreedyBasis.BiorthogonalBasis.IsQuasiGreedyProjWith.norm_sum_le_four_mul`,
  `GreedyBasis.BiorthogonalBasis.IsQuasiGreedyProjWith.mul_norm_unsigned_le_of_isSuppression`,
  `GreedyBasis.BiorthogonalBasis.isSuppressionQuasiGreedy_of_enlarged_ceilMul`
- `ZeroAtInftyContinuousMap.biorthogonalBasis`,
  `ZeroAtInftyContinuousMap.biorthogonalBasis_isQuasiGreedyProjWith_one`,
  `ZeroAtInftyContinuousMap.biorthogonalBasis_isSuppressionQuasiGreedyWith_one`,
  `ZeroAtInftyContinuousMap.biorthogonalBasis_isUnconditionalWith_one`

## References

* Hung Viet Chu, *Larger Greedy Sums for Reverse Partially Greedy Bases*, arXiv:2208.13291
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis

/-! ### Section 1: Semi-normalized biorthogonal bases and bridges -/

section DefinitionAndBridges

/-- A semi-normalized biorthogonal basis `(basis, coord)` of a normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` indexed by `ℕ`, without assuming totality of `coord`. -/
@[ext]
structure BiorthogonalBasis (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  /-- The sequence of basis vectors. -/
  basis : ℕ → X
  /-- The sequence of continuous biorthogonal coordinate functionals. -/
  coord : ℕ → (X →L[𝕜] 𝕜)
  /-- Biorthogonality: `coord i (basis j) = δ_{i,j}`. -/
  biorthogonal : ∀ i j : ℕ, coord i (basis j) = if i = j then 1 else 0
  /-- The linear span of the basis vectors is dense in `X`. -/
  dense_span : Dense (Submodule.span 𝕜 (Set.range basis) : Set X)
  /-- Semi-normalization: `0 < c₁ ≤ ‖basis n‖ ≤ c₂` and `c₁ ≤ ‖coord n‖ ≤ c₂`. -/
  seminormalized : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧
    (∀ n : ℕ, c₁ ≤ ‖basis n‖ ∧ ‖basis n‖ ≤ c₂) ∧
    (∀ n : ℕ, c₁ ≤ ‖coord n‖ ∧ ‖coord n‖ ≤ c₂)

/-- Coercion from a `BiorthogonalBasis` to its underlying sequence of basis vectors. -/
instance instCoeFunBiorthogonalBasis {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : CoeFun (BiorthogonalBasis 𝕜 X) (fun _ ↦ ℕ → X) where
  coe b := b.basis

attribute [coe] BiorthogonalBasis.basis

namespace BiorthogonalBasis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

@[simp, grind =] theorem biorthogonal_self (n : ℕ) : b.coord n (b n) = 1 := by
  simpa using b.biorthogonal n n

@[simp] theorem biorthogonal_ne {i j : ℕ} (h : i ≠ j) : b.coord i (b j) = 0 := by
  simpa [h] using b.biorthogonal i j

@[simp 1100] theorem coord_sum (c : ℕ → 𝕜) (A : Finset ℕ) (i : ℕ) :
    b.coord i (∑ n ∈ A, c n • b n) = if i ∈ A then c i else 0 := by
  classical rw [map_sum]
  simp only [map_smul, b.biorthogonal, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- Every basis vector of a biorthogonal basis is nonzero. -/
theorem basis_ne_zero (n : ℕ) : b n ≠ 0 := fun h ↦ by
  have h1 := b.biorthogonal_self n; rw [h, map_zero] at h1; exact zero_ne_one h1

/-- Every basis vector of a semi-normalized biorthogonal basis has strictly positive norm. -/
theorem norm_basis_pos (n : ℕ) : 0 < ‖b n‖ := by
  obtain ⟨c₁, _, hc₁, hbn, _⟩ := b.seminormalized; exact hc₁.trans_le (hbn n).1

/-- Every coordinate functional of a semi-normalized biorthogonal basis has positive norm. -/
theorem norm_coord_pos (n : ℕ) : 0 < ‖b.coord n‖ := by
  obtain ⟨c₁, _, hc₁, _, hcn⟩ := b.seminormalized; exact hc₁.trans_le (hcn n).1

/-- The basis sequence of a biorthogonal basis is linearly independent. -/
theorem linearIndependent : LinearIndependent 𝕜 b.basis := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have h0 := congrArg (b.coord i) hg; rw [map_zero] at h0
  change b.coord i (∑ n ∈ s, g n • b n) = 0 at h0; rwa [b.coord_sum, ite_eq_left hi] at h0

include b in
/-- Any normed space admitting a `BiorthogonalBasis` is infinite-dimensional. -/
theorem infiniteDimensional : ¬ FiniteDimensional 𝕜 X := fun hfin ↦ by
  have hmod : Module.Finite 𝕜 X := hfin
  have hle := LinearIndependent.fintype_card_le_finrank
    (LinearIndependent.comp b.linearIndependent
      (fun i : Finset.range (Module.finrank 𝕜 X + 1) ↦ i.val) Subtype.val_injective)
  rw [Fintype.card_coe, Finset.card_range] at hle; omega

end BiorthogonalBasis

/-- Every semi-normalized `MarkushevichBasis` of a normed space induces a `BiorthogonalBasis`. -/
def MarkushevichBasis.toBiorthogonalBasis {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (b : MarkushevichBasis 𝕜 X) : BiorthogonalBasis 𝕜 X where
  basis := b.basis
  coord := b.coord
  biorthogonal := b.biorthogonal
  dense_span := b.dense_span
  seminormalized := by
    obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
    have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
    refine ⟨min c₁ (1 / c₂), c₂, lt_min hc₁ (one_div_pos.mpr hc₂),
      fun n ↦ ⟨(min_le_left _ _).trans (hbn n).1, (hbn n).2⟩, fun n ↦ ⟨(min_le_right _ _).trans ?_,
        ContinuousLinearMap.opNorm_le_bound _ hc₂.le fun x ↦ hcn n x⟩⟩
    exact (div_le_iff₀ hc₂).mpr <| calc
      (1 : ℝ) = ‖b.coord n (b n)‖ := by rw [b.biorthogonal_self, norm_one]
      _ ≤ ‖b.coord n‖ * ‖b n‖ := (b.coord n).le_opNorm (b n)
      _ ≤ ‖b.coord n‖ * c₂ := mul_le_mul_of_nonneg_left (hbn n).2 (norm_nonneg _)

@[simp, grind =] theorem MarkushevichBasis.coe_toBiorthogonalBasis {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : MarkushevichBasis 𝕜 X) :
    ⇑(b.toBiorthogonalBasis) = ⇑b := (rfl)

@[simp, grind =] theorem MarkushevichBasis.toBiorthogonalBasis_coord {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : MarkushevichBasis 𝕜 X) :
    b.toBiorthogonalBasis.coord = b.coord := (rfl)

/-- Every `BiorthogonalBasis` whose coordinate functionals are total induces a
`MarkushevichBasis`. -/
def BiorthogonalBasis.toMarkushevichBasis {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (b : BiorthogonalBasis 𝕜 X)
    (htot : ∀ x : X, (∀ n : ℕ, b.coord n x = 0) → x = 0) : MarkushevichBasis 𝕜 X where
  basis := b.basis; coord := b.coord; biorthogonal := b.biorthogonal
  dense_span := b.dense_span; total := htot
  seminormalized := by
    obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
    exact ⟨c₁, c₂, hc₁, hbn, fun n x ↦
      ((b.coord n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hcn n).2 (norm_nonneg x))⟩

@[simp, grind =] theorem BiorthogonalBasis.coe_toMarkushevichBasis {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : BiorthogonalBasis 𝕜 X)
    (htot : ∀ x : X, (∀ n : ℕ, b.coord n x = 0) → x = 0) :
    ⇑(b.toMarkushevichBasis htot) = ⇑b := (rfl)

@[simp, grind =] theorem BiorthogonalBasis.toMarkushevichBasis_coord {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : BiorthogonalBasis 𝕜 X)
    (htot : ∀ x : X, (∀ n : ℕ, b.coord n x = 0) → x = 0) :
    (b.toMarkushevichBasis htot).coord = b.coord := (rfl)

end DefinitionAndBridges

/-! ### Section 2: Core API, greedy sets, quasi-greediness, and automatic totality -/

namespace BiorthogonalBasis

section CoreAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

private lemma exists_span_approx (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℕ →₀ 𝕜, ‖(f.sum fun i a ↦ a • b i) - x‖ < δ := by
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp (b.dense_span x) δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨f, rfl⟩ := hy_span; exact ⟨f, by simpa only [dist_eq_norm, norm_sub_rev] using hy_dist⟩

/-- Coordinate functionals of a semi-normalized biorthogonal basis tend to `0` pointwise. -/
theorem tendsto_coord_zero (x : X) : Tendsto (fun n ↦ b.coord n x) atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨f, hf⟩ := b.exists_span_approx x (div_pos hε hc₂)
  refine ⟨f.support.sup id + 1, fun n hn ↦ ?_⟩
  have hyn : b.coord n (f.sum fun i a ↦ a • b i) = 0 := by
    rw [Finsupp.sum, b.coord_sum]
    have hnot : n ∉ f.support := fun h ↦ by
      have hle : n ≤ f.support.sup id := by simpa using Finset.le_sup (f := id) h
      omega
    simp [hnot]
  rw [dist_zero_right, show b.coord n x = b.coord n (x - f.sum fun i a ↦ a • b i) by
    rw [map_sub, hyn, sub_zero]]
  calc ‖b.coord n (x - f.sum fun i a ↦ a • b i)‖
      ≤ ‖b.coord n‖ * ‖x - f.sum fun i a ↦ a • b i‖ := (b.coord n).le_opNorm _
    _ ≤ c₂ * ‖x - f.sum fun i a ↦ a • b i‖ :=
        mul_le_mul_of_nonneg_right (hcn n).2 (norm_nonneg _)
    _ < c₂ * (ε / c₂) := mul_lt_mul_of_pos_left (by rwa [norm_sub_rev]) hc₂
    _ = ε := mul_div_cancel₀ ε hc₂.ne'

/-- Coordinate projection `P_A(x) = ∑ n ∈ A, coord n x • b n`. -/
def proj (A : Finset ℕ) (x : X) : X := ∑ n ∈ A, b.coord n x • b n

theorem proj_def (A : Finset ℕ) (x : X) : b.proj A x = ∑ n ∈ A, b.coord n x • b n := (rfl)

@[simp, grind =] theorem proj_empty (x : X) : b.proj ∅ x = 0 := by simp [proj_def]

@[simp, grind =] theorem proj_zero (A : Finset ℕ) : b.proj A 0 = 0 := by simp [proj_def]

@[simp, grind =] theorem proj_add (A : Finset ℕ) (x y : X) :
    b.proj A (x + y) = b.proj A x + b.proj A y := by
  simp [proj_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem proj_sub (A : Finset ℕ) (x y : X) :
    b.proj A (x - y) = b.proj A x - b.proj A y := by
  simp [proj_def, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =] theorem proj_smul (A : Finset ℕ) (c : 𝕜) (x : X) :
    b.proj A (c • x) = c • b.proj A x := by simp [proj_def, Finset.smul_sum, smul_smul]

@[simp, grind =] theorem coord_proj (A : Finset ℕ) (x : X) (i : ℕ) [Decidable (i ∈ A)] :
    b.coord i (b.proj A x) = if i ∈ A then b.coord i x else 0 := by
  classical rw [proj_def, b.coord_sum]; convert rfl

@[simp, grind =] theorem coord_sub_proj (A : Finset ℕ) (x : X) (i : ℕ) [Decidable (i ∈ A)] :
    b.coord i (x - b.proj A x) = if i ∈ A then 0 else b.coord i x := by
  rw [map_sub, b.coord_proj]; split_ifs <;> simp

/-- Coordinate projection `P_A` bundled as a continuous linear map `X →L[𝕜] X`. -/
def projCLM (A : Finset ℕ) : X →L[𝕜] X := ∑ n ∈ A, (b.coord n).smulRight (b n)

theorem projCLM_def (A : Finset ℕ) :
    b.projCLM A = ∑ n ∈ A, (b.coord n).smulRight (b n) := (rfl)

@[simp, grind =] theorem projCLM_apply (A : Finset ℕ) (x : X) : b.projCLM A x = b.proj A x := by
  simp [projCLM_def, proj_def, ContinuousLinearMap.smulRight_apply]

/-- The `m`-th partial sum `S_m(x) = P_{range m}(x)`. -/
def partialSum (m : ℕ) (x : X) : X := b.proj (Finset.range m) x

theorem partialSum_def (m : ℕ) (x : X) :
    b.partialSum m x = ∑ n ∈ Finset.range m, b.coord n x • b n := (rfl)

theorem partialSum_eq_proj (m : ℕ) (x : X) : b.partialSum m x = b.proj (Finset.range m) x := (rfl)

@[simp, grind =] theorem partialSum_zero (x : X) : b.partialSum 0 x = 0 := by simp [partialSum_def]

@[simp, grind =] theorem partialSum_add (m : ℕ) (x y : X) :
    b.partialSum m (x + y) = b.partialSum m x + b.partialSum m y := by simp [partialSum_eq_proj]

@[simp, grind =] theorem partialSum_sub (m : ℕ) (x y : X) :
    b.partialSum m (x - y) = b.partialSum m x - b.partialSum m y := by simp [partialSum_eq_proj]

@[simp, grind =] theorem partialSum_smul (m : ℕ) (c : 𝕜) (x : X) :
    b.partialSum m (c • x) = c • b.partialSum m x := by simp [partialSum_eq_proj]

/-- Block-difference identity: `S_{m₂}(x) - S_{m₁}(x) = P_{[m₁, m₂)}(x)` for `m₁ ≤ m₂`. -/
theorem partialSum_sub_partialSum {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : X) :
    b.partialSum m₂ x - b.partialSum m₁ x = b.proj (Finset.Ico m₁ m₂) x := by
  simp only [partialSum_def, proj_def]
  have hunion : Finset.range m₁ ∪ Finset.Ico m₁ m₂ = Finset.range m₂ := by
    ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m₁) (Finset.Ico m₁ m₂) := Finset.disjoint_left.mpr
    fun n h1 h2 ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Signed indicator sum `1_{ε A} = ∑ n ∈ A, ε n • b n`. -/
def indicatorSum (ε : ℕ → 𝕜) (A : Finset ℕ) : X := ∑ n ∈ A, ε n • b n

theorem indicatorSum_def (ε : ℕ → 𝕜) (A : Finset ℕ) :
    b.indicatorSum ε A = ∑ n ∈ A, ε n • b n := (rfl)

@[simp, grind =] theorem indicatorSum_empty (ε : ℕ → 𝕜) : b.indicatorSum ε ∅ = 0 := by
  simp [indicatorSum_def]

@[simp, grind =] theorem coord_indicatorSum (ε : ℕ → 𝕜) (A : Finset ℕ) (i : ℕ)
    [Decidable (i ∈ A)] : b.coord i (b.indicatorSum ε A) = if i ∈ A then ε i else 0 := by
  classical rw [indicatorSum_def, b.coord_sum]; convert rfl

@[simp, grind =] theorem proj_indicatorSum (A B : Finset ℕ) (ε : ℕ → 𝕜) :
    b.proj A (b.indicatorSum ε B) = b.indicatorSum ε (A ∩ B) := by
  classical
  simp only [proj_def, indicatorSum_def, b.coord_sum, ite_smul, zero_smul, Finset.sum_ite_mem]

/-- Unsigned indicator sum `1_A = ∑ n ∈ A, b n`. -/
def unsignedIndicatorSum (A : Finset ℕ) : X := ∑ n ∈ A, b n

theorem unsignedIndicatorSum_def (A : Finset ℕ) : b.unsignedIndicatorSum A = ∑ n ∈ A, b n := (rfl)

@[simp, grind =] theorem unsignedIndicatorSum_empty : b.unsignedIndicatorSum ∅ = 0 := by
  simp [unsignedIndicatorSum_def]

theorem indicatorSum_const_one (A : Finset ℕ) :
    b.indicatorSum (fun _ ↦ 1) A = b.unsignedIndicatorSum A := by
  simp [indicatorSum_def, unsignedIndicatorSum_def]

@[simp, grind =] theorem coord_unsignedIndicatorSum (A : Finset ℕ) (i : ℕ) [Decidable (i ∈ A)] :
    b.coord i (b.unsignedIndicatorSum A) = if i ∈ A then 1 else 0 := by
  rw [← b.indicatorSum_const_one, b.coord_indicatorSum]

/-- Coordinate support `supp(x) = {n : ℕ | coord n x ≠ 0}`. -/
def support (x : X) : Set ℕ := {n : ℕ | b.coord n x ≠ 0}

theorem support_def (x : X) : b.support x = {n : ℕ | b.coord n x ≠ 0} := (rfl)

@[simp, grind =] theorem mem_support {x : X} {n : ℕ} : n ∈ b.support x ↔ b.coord n x ≠ 0 := Iff.rfl

/-- The coordinate supremum semi-norm `‖x‖_∞ = ⨆ n, ‖coord n x‖` associated to `b`. -/
noncomputable def coordSupNorm (x : X) : ℝ := ⨆ n : ℕ, ‖b.coord n x‖

theorem coordSupNorm_def (x : X) : b.coordSupNorm x = ⨆ n : ℕ, ‖b.coord n x‖ := (rfl)

theorem bddAbove_range_norm_coord (x : X) : BddAbove (Set.range fun n : ℕ ↦ ‖b.coord n x‖) := by
  obtain ⟨_, c₂, _, _, hcn⟩ := b.seminormalized
  exact ⟨c₂ * ‖x‖, by rintro _ ⟨n, rfl⟩; exact
    ((b.coord n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hcn n).2 (norm_nonneg x))⟩

theorem coordSupNorm_nonneg (x : X) : 0 ≤ b.coordSupNorm x := Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_coord_le_coordSupNorm (x : X) (n : ℕ) : ‖b.coord n x‖ ≤ b.coordSupNorm x :=
  le_ciSup (b.bddAbove_range_norm_coord x) n

theorem coordSupNorm_le_iff {x : X} {r : ℝ} :
    b.coordSupNorm x ≤ r ↔ ∀ n : ℕ, ‖b.coord n x‖ ≤ r :=
  ⟨fun h n ↦ (b.norm_coord_le_coordSupNorm x n).trans h, fun h ↦ ciSup_le h⟩

@[simp, grind =] theorem coordSupNorm_zero : b.coordSupNorm 0 = 0 := by simp [coordSupNorm_def]

@[simp, grind =] theorem coordSupNorm_neg (x : X) : b.coordSupNorm (-x) = b.coordSupNorm x := by
  simp [coordSupNorm_def]

@[simp, grind =] theorem coordSupNorm_smul (c : 𝕜) (x : X) :
    b.coordSupNorm (c • x) = ‖c‖ * b.coordSupNorm x := by
  rw [coordSupNorm_def, coordSupNorm_def]; simp_rw [map_smul, norm_smul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c) (fun n ↦ ‖b.coord n x‖)).symm

theorem coordSupNorm_add_le (x y : X) :
    b.coordSupNorm (x + y) ≤ b.coordSupNorm x + b.coordSupNorm y :=
  b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans
      (add_le_add (b.norm_coord_le_coordSupNorm x n) (b.norm_coord_le_coordSupNorm y n))

theorem coordSupNorm_le_const_mul_norm {c₂ : ℝ} (hcn : ∀ n : ℕ, ‖b.coord n‖ ≤ c₂) (x : X) :
    b.coordSupNorm x ≤ c₂ * ‖x‖ :=
  b.coordSupNorm_le_iff.mpr fun n ↦
    ((b.coord n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hcn n) (norm_nonneg x))

theorem coordSupNorm_proj_le (A : Finset ℕ) (x : X) :
    b.coordSupNorm (b.proj A x) ≤ b.coordSupNorm x := b.coordSupNorm_le_iff.mpr fun n ↦ by
  classical rw [b.coord_proj]; split_ifs
  · exact b.norm_coord_le_coordSupNorm x n
  · rw [norm_zero]; exact b.coordSupNorm_nonneg x

theorem coordSupNorm_sub_proj_le (A : Finset ℕ) (x : X) :
    b.coordSupNorm (x - b.proj A x) ≤ b.coordSupNorm x := b.coordSupNorm_le_iff.mpr fun n ↦ by
  classical rw [b.coord_sub_proj]; split_ifs
  · rw [norm_zero]; exact b.coordSupNorm_nonneg x
  · exact b.norm_coord_le_coordSupNorm x n

theorem coordSupNorm_indicatorSum_le {ε : ℕ → 𝕜} {A : Finset ℕ} (hε : IsUnitSignOn ε A) :
    b.coordSupNorm (b.indicatorSum ε A) ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
  classical rw [b.coord_indicatorSum]; split_ifs with hn
  · exact ((isUnitSignOn_iff ε A).mp hε n hn).le
  · rw [norm_zero]; exact zero_le_one

@[simp, grind =] theorem disjoint_coe_support_iff {A : Finset ℕ} {x : X} :
    Disjoint (A : Set ℕ) (b.support x) ↔ ∀ n ∈ A, b.coord n x = 0 := by
  simp [Set.disjoint_left, b.mem_support]

/-- If `A` is disjoint from `b.support x`, then `b.proj A x = 0`. -/
theorem proj_eq_zero_of_disjoint_support {A : Finset ℕ} {x : X}
    (h : Disjoint (A : Set ℕ) (b.support x)) : b.proj A x = 0 :=
  b.proj_def A x ▸ Finset.sum_eq_zero fun n hn ↦ by
    rw [b.disjoint_coe_support_iff.mp h n hn, zero_smul]

@[simp, grind =] theorem support_sub_proj_eq (A : Finset ℕ) (x : X) :
    b.support (x - b.proj A x) = b.support x \ (A : Set ℕ) := by
  classical ext n; simp only [b.mem_support, Set.mem_sdiff, Finset.mem_coe, b.coord_sub_proj]
  split_ifs with hn <;> simp [hn]

@[simp, grind =] theorem proj_proj (A B : Finset ℕ) (x : X) :
    b.proj A (b.proj B x) = b.proj (A ∩ B) x := by
  classical rw [proj_def, proj_def, proj_def]
  simp only [b.coord_sum, ite_smul, zero_smul, Finset.sum_ite_mem]

/-- If `A ⊆ B`, then `P_A (P_B x) = P_A x`. -/
theorem proj_proj_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) (x : X) :
    b.proj A (b.proj B x) = b.proj A x := by rw [b.proj_proj, Finset.inter_eq_left.mpr hAB]

/-- Projection difference identity: if `B ⊆ A`, then `P_A x - P_B x = P_{A \ B} x`. -/
theorem proj_sub_proj {A B : Finset ℕ} (hBA : B ⊆ A) (x : X) :
    b.proj A x - b.proj B x = b.proj (A \ B) x := by
  rw [proj_def, proj_def, proj_def, ← Finset.sum_sdiff hBA, add_sub_cancel_right]

/-- Projection of a residual: `P_A (x - P_B x) = P_{A \ B} x`. -/
@[grind =] theorem proj_sub_proj_apply (A B : Finset ℕ) (x : X) :
    b.proj A (x - b.proj B x) = b.proj (A \ B) x := by
  rw [b.proj_sub, b.proj_proj, b.proj_sub_proj Finset.inter_subset_left]
  congr 1; ext n; simp [Finset.mem_sdiff]

/-- **Finite-support approximation avoiding `F`**: if `coord n x = 0` on `F`, then `x` is
approximated in norm and coordinate sup-norm by finitely supported vectors off `F`. -/
theorem exists_tendsto_finiteSupport_disjoint (F : Finset ℕ) (x : X)
    (hFx : ∀ n ∈ F, b.coord n x = 0) :
    ∃ (u : ℕ → X) (S : ℕ → Finset ℕ),
      (∀ r, Disjoint (S r) F) ∧ (∀ r, u r = ∑ n ∈ S r, b.coord n (u r) • b n) ∧
      (∀ r, ∀ n ∉ S r, b.coord n (u r) = 0) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun r ↦ b.coordSupNorm (u r - x)) atTop (𝓝 0) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  have hex : ∀ r : ℕ, ∃ f : ℕ →₀ 𝕜, ‖(f.sum fun i a ↦ a • b i) - x‖ < ((r : ℝ) + 1)⁻¹ :=
    fun r ↦ b.exists_span_approx x (by positivity)
  let f : ℕ → (ℕ →₀ 𝕜) := fun r ↦ Classical.choose (hex r)
  let S : ℕ → Finset ℕ := fun r ↦ (f r).support \ F
  let u : ℕ → X := fun r ↦ ∑ n ∈ S r, f r n • b n
  have hu_coord : ∀ r n, b.coord n (u r) = if n ∈ S r then f r n else 0 :=
    fun r n ↦ b.coord_sum (f r) (S r) n
  have hu_eq : ∀ r, u r = ((f r).sum fun i a ↦ a • b i) -
      b.proj F ((f r).sum fun i a ↦ a • b i) := fun r ↦ by
    rw [Finsupp.sum, b.proj_def]
    have hprojF : ∑ n ∈ F, b.coord n (∑ i ∈ (f r).support, f r i • b i) • b n =
        ∑ n ∈ (f r).support ∩ F, f r n • b n := by
      have h1 : ∀ n ∈ F, b.coord n (∑ i ∈ (f r).support, f r i • b i) • b n =
          if n ∈ (f r).support then f r n • b n else 0 := fun n _ ↦ by
        rw [b.coord_sum]; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_comm]
    rw [hprojF]; have hpart := Finset.sum_sdiff (s₁ := (f r).support ∩ F)
      (s₂ := (f r).support) Finset.inter_subset_left (f := fun n ↦ f r n • b n)
    rw [show (f r).support \ ((f r).support ∩ F) = S r by ext n; simp [S]] at hpart
    exact eq_sub_of_add_eq hpart
  have hprojF_x : b.proj F x = 0 :=
    b.proj_eq_zero_of_disjoint_support (b.disjoint_coe_support_iff.mpr hFx)
  set M : ℝ := 1 + F.card * (c₂ * c₂)
  have hnorm_le : ∀ r : ℕ, ‖u r - x‖ ≤ M * ((r : ℝ) + 1)⁻¹ := fun r ↦ by
    set y : X := (f r).sum fun i a ↦ a • b i
    have hdiff : u r - x = (y - x) - b.proj F (y - x) := by
      rw [hu_eq r, b.proj_sub, hprojF_x, sub_zero]; abel
    have hproj_le : ‖b.proj F (y - x)‖ ≤ F.card * (c₂ * c₂) * ‖y - x‖ := by
      rw [b.proj_def]
      calc ‖∑ n ∈ F, b.coord n (y - x) • b n‖
          ≤ ∑ n ∈ F, ‖b.coord n (y - x) • b n‖ := norm_sum_le F _
        _ ≤ ∑ _n ∈ F, (c₂ * ‖y - x‖ * c₂) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_smul]; exact mul_le_mul (((b.coord n).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hcn n).2 (norm_nonneg _)))
              (hbn n).2 (norm_nonneg _) (mul_nonneg hc₂.le (norm_nonneg _))
        _ = F.card * (c₂ * c₂) * ‖y - x‖ := by simp; ring
    calc ‖u r - x‖ = ‖(y - x) - b.proj F (y - x)‖ := by rw [hdiff]
      _ ≤ ‖y - x‖ + ‖b.proj F (y - x)‖ := norm_sub_le _ _
      _ ≤ M * ‖y - x‖ := by dsimp only [M]; linarith
      _ ≤ M * ((r : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (Classical.choose_spec (hex r)).le (by positivity)
  have hnorm_tend : Tendsto (fun r ↦ ‖u r - x‖) atTop (𝓝 0) :=
    squeeze_zero (fun r ↦ norm_nonneg _) hnorm_le (by simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun r ↦ by rw [one_div]).const_mul M)
  refine ⟨u, S, fun _ ↦ Finset.sdiff_disjoint,
    fun r ↦ Finset.sum_congr rfl fun n hn ↦ by rw [hu_coord r n, ite_eq_left hn],
    fun r n hn ↦ by rw [hu_coord r n, ite_eq_right hn],
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend,
    squeeze_zero (fun r ↦ b.coordSupNorm_nonneg _)
      (fun r ↦ b.coordSupNorm_le_const_mul_norm (fun n ↦ (hcn n).2) (u r - x))
      (by simpa only [mul_zero] using hnorm_tend.const_mul c₂)⟩

private lemma norm_add_smul_le_exists_unitSign (z v : X) {α : ℝ} (hα : 0 ≤ α)
    {c : 𝕜} (hc : ‖c‖ ≤ α) :
    ∃ δ : 𝕜, ‖δ‖ = 1 ∧ ‖z + c • v‖ ≤ ‖z + (α : 𝕜) • (δ • v)‖ := by
  by_cases hα0 : α = 0
  · subst hα0; exact ⟨1, norm_one, by simp [norm_le_zero_iff.mp hc]⟩
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    let u : 𝕜 := unitSign c; have hu : ‖u‖ = 1 := norm_unitSign c
    set t : ℝ := (α + ‖c‖) / (2 * α)
    have ht0 : 0 ≤ t := div_nonneg (add_nonneg hα (norm_nonneg c)) (by positivity)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hcomb : z + c • v =
        (t : 𝕜) • (z + (α : 𝕜) • (u • v)) + ((1 - t : ℝ) : 𝕜) • (z + (α : 𝕜) • ((-u) • v)) := by
      have hsc1 : (t : 𝕜) + ((1 - t : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_add, add_sub_cancel, RCLike.ofReal_one]
      have hsc2 : ((t : 𝕜) - ((1 - t : ℝ) : 𝕜)) * (α : 𝕜) = (‖c‖ : 𝕜) := by
        rw [← RCLike.ofReal_sub, ← RCLike.ofReal_mul]; congr 1
        dsimp only [t]; field_simp [hαpos.ne']; ring
      simp only [smul_add, smul_smul, neg_smul, smul_neg, ← mul_assoc]
      rw [show (t : 𝕜) • z + ((t : 𝕜) * (α : 𝕜) * u) • v +
            (((1 - t : ℝ) : 𝕜) • z + -((((1 - t : ℝ) : 𝕜) * (α : 𝕜) * u) • v)) =
          ((t : 𝕜) + ((1 - t : ℝ) : 𝕜)) • z +
            (((t : 𝕜) - ((1 - t : ℝ) : 𝕜)) * (α : 𝕜) * u) • v by
          rw [add_smul, sub_mul, sub_mul, sub_smul]; abel,
        hsc1, one_smul, hsc2, norm_mul_unitSign c]
    have htri : ‖z + c • v‖ ≤
        t * ‖z + (α : 𝕜) • (u • v)‖ + (1 - t) * ‖z + (α : 𝕜) • ((-u) • v)‖ := by
      rw [hcomb]; exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg ht0, abs_of_nonneg h1t])
    rcases le_total ‖z + (α : 𝕜) • (u • v)‖ ‖z + (α : 𝕜) • ((-u) • v)‖ with hle | hle
    · exact ⟨-u, by simp [hu], htri.trans (by nlinarith)⟩
    · exact ⟨u, hu, htri.trans (by nlinarith)⟩

/-- **Extreme-point unit-sign convexity**: in a normed space over `𝕜 ∈ {ℝ, ℂ}`, any finite
linear combination `y + ∑ n ∈ A, c n • b n` with `‖c n‖ ≤ α` has norm dominated by
`‖y + α • 1_{ε A}‖` for some unit sign `ε` on `A`. -/
theorem norm_add_sum_le_exists_unitSign (y : X) {α : ℝ} (hα : 0 ≤ α) (A : Finset ℕ)
    (c : ℕ → 𝕜) (hc : ∀ n ∈ A, ‖c n‖ ≤ α) :
    ∃ ε : ℕ → 𝕜, IsUnitSignOn ε A ∧
      ‖y + ∑ n ∈ A, c n • b n‖ ≤ ‖y + (α : 𝕜) • b.indicatorSum ε A‖ := by
  classical
  induction A using Finset.induction_on generalizing y with
  | empty => exact ⟨fun _ ↦ 1, isUnitSign_const_one.isUnitSignOn ∅, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hstep⟩ := norm_add_smul_le_exists_unitSign
      (y + ∑ n ∈ s, c n • b n) (b a) hα (hc a (Finset.mem_insert_self a s))
    obtain ⟨ε₀, hε₀, hih⟩ :=
      ih (y + (α : 𝕜) • (δ • b a)) fun n hn ↦ hc n (Finset.mem_insert_of_mem hn)
    let ε : ℕ → 𝕜 := fun n ↦ if n = a then δ else ε₀ n
    have hε : IsUnitSignOn ε (insert a s) := (isUnitSignOn_iff ε (insert a s)).mpr fun n hn ↦ by
      rcases Finset.mem_insert.mp hn with rfl | hns
      · simp [ε, hδ]
      · simp [ε, show n ≠ a from fun h ↦ ha (h ▸ hns), (isUnitSignOn_iff ε₀ s).mp hε₀ n hns]
    have hind : b.indicatorSum ε (insert a s) = δ • b a + b.indicatorSum ε₀ s := by
      rw [b.indicatorSum_def, Finset.sum_insert ha, b.indicatorSum_def]
      congr 1; · simp [ε]
      · exact Finset.sum_congr rfl fun n hns ↦ by
          simp [ε, show n ≠ a from fun h ↦ ha (h ▸ hns)]
    refine ⟨ε, hε, ?_⟩
    calc ‖y + ∑ n ∈ insert a s, c n • b n‖
        = ‖(y + ∑ n ∈ s, c n • b n) + c a • b a‖ := by rw [Finset.sum_insert ha]; abel_nf
      _ ≤ ‖(y + ∑ n ∈ s, c n • b n) + (α : 𝕜) • (δ • b a)‖ := hstep
      _ = ‖(y + (α : 𝕜) • (δ • b a)) + ∑ n ∈ s, c n • b n‖ := by abel_nf
      _ ≤ ‖(y + (α : 𝕜) • (δ • b a)) + (α : 𝕜) • b.indicatorSum ε₀ s‖ := hih
      _ = ‖y + (α : 𝕜) • b.indicatorSum ε (insert a s)‖ := by rw [hind, smul_add, add_assoc]

/-- Projection specialization of `norm_add_sum_le_exists_unitSign`. -/
theorem norm_add_proj_le_exists_unitSign (y x : X) {α : ℝ} (hα : 0 ≤ α) (A : Finset ℕ)
    (hc : ∀ n ∈ A, ‖b.coord n x‖ ≤ α) :
    ∃ ε : ℕ → 𝕜, IsUnitSignOn ε A ∧
      ‖y + b.proj A x‖ ≤ ‖y + (α : 𝕜) • b.indicatorSum ε A‖ :=
  b.proj_def A x ▸ b.norm_add_sum_le_exists_unitSign y hα A (fun n ↦ b.coord n x) hc

/-- `A ⊆ ℕ` is a greedy set for `x` if `‖coord k x‖ ≤ ‖coord n x‖` for `n ∈ A`, `k ∉ A`. -/
def IsGreedySet (x : X) (A : Finset ℕ) : Prop := ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖

@[simp, grind =] theorem isGreedySet_iff (x : X) (A : Finset ℕ) :
    b.IsGreedySet x A ↔ ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖ := Iff.rfl

theorem isGreedySet_empty (x : X) : b.IsGreedySet x ∅ := fun _ h ↦ by simp at h

private lemma exists_max_outside_finset {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hlim : Tendsto f atTop (𝓝 0)) (A : Finset ℕ) : ∃ k ∉ A, ∀ j ∉ A, f j ≤ f k := by
  classical
  by_cases hall : ∀ j ∉ A, f j = 0
  · obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset A
    exact ⟨k, hk, fun j hj ↦ by rw [hall j hj, hall k hk]⟩
  · push Not at hall; obtain ⟨j₀, hj₀A, hj₀ne⟩ := hall
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (f j₀)
      (lt_of_le_of_ne (hf0 j₀) (Ne.symm hj₀ne))
    let C : Finset ℕ := (Finset.range (max N (j₀ + 1))) \ A
    have hj₀C : j₀ ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hj₀A⟩
    obtain ⟨k, hkC, hkmax⟩ := Finset.exists_max_image C f ⟨j₀, hj₀C⟩
    refine ⟨k, (Finset.mem_sdiff.mp hkC).2, fun j hjA ↦ ?_⟩
    by_cases hjM : j < max N (j₀ + 1)
    · exact hkmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjM, hjA⟩)
    · have hlt := hN j (by omega); rw [Real.dist_0_eq_abs, abs_of_nonneg (hf0 j)] at hlt
      exact hlt.le.trans (hkmax j₀ hj₀C)

/-- Every vector `x : X` admits a greedy set of every cardinality `m`. -/
theorem exists_isGreedySet_card (m : ℕ) (x : X) :
    ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A := by
  classical
  have hlim : Tendsto (fun n ↦ ‖b.coord n x‖) atTop (𝓝 0) := by
    simpa using (b.tendsto_coord_zero x).norm
  induction m with
  | zero => exact ⟨∅, Finset.card_empty, b.isGreedySet_empty x⟩
  | succ m ih =>
    obtain ⟨A, hcard, hA⟩ := ih
    obtain ⟨k, hkA, hkmax⟩ := exists_max_outside_finset (fun n ↦ norm_nonneg _) hlim A
    refine ⟨insert k A, by rw [Finset.card_insert_of_notMem hkA, hcard], fun n hn j hj ↦ ?_⟩
    have hjA : j ∉ A := fun h ↦ hj (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hn with rfl | hnA
    · exact hkmax j hjA
    · exact hA n hnA j hjA

/-- If `A` is a greedy set of `x`, then `A \ B` is a greedy set of `x - b.proj B x`. -/
theorem isGreedySet_sub_proj_sdiff {x : X} {A : Finset ℕ} (hA : b.IsGreedySet x A)
    (B : Finset ℕ) : b.IsGreedySet (x - b.proj B x) (A \ B) := by
  classical refine (b.isGreedySet_iff _ _).mpr fun n hn k hk ↦ ?_
  have hnA : n ∈ A := (Finset.mem_sdiff.mp hn).1
  simp only [b.coord_sub_proj, ite_eq_right (Finset.mem_sdiff.mp hn).2]
  split_ifs with hkB; · rw [norm_zero]; exact norm_nonneg _
  · exact (b.isGreedySet_iff x A).mp hA n hnA k fun hkA ↦ hk (Finset.mem_sdiff.mpr ⟨hkA, hkB⟩)

private lemma isGreedySet_erase_min {x : X} {A : Finset ℕ} (hA : b.IsGreedySet x A)
    {a : ℕ} (haA : a ∈ A) (hamin : ∀ n ∈ A, ‖b.coord a x‖ ≤ ‖b.coord n x‖) :
    b.IsGreedySet x (A.erase a) := by
  classical refine (b.isGreedySet_iff x _).mpr fun n hn k hk ↦ ?_
  have hnA : n ∈ A := (Finset.mem_erase.mp hn).2
  by_cases hka : k = a; · subst hka; exact hamin n hnA
  · exact (b.isGreedySet_iff x A).mp hA n hnA k fun hkA ↦ hk (Finset.mem_erase.mpr ⟨hka, hkA⟩)

private lemma exists_greedy_subset_card {x : X} {A : Finset ℕ} (hA : b.IsGreedySet x A)
    {k : ℕ} (hk : k ≤ A.card) : ∃ B : Finset ℕ, B ⊆ A ∧ B.card = k ∧ b.IsGreedySet x B := by
  classical
  have key : ∀ d (S : Finset ℕ), b.IsGreedySet x S → S.card = k + d →
      ∃ B : Finset ℕ, B ⊆ S ∧ B.card = k ∧ b.IsGreedySet x B := fun d ↦ by
    induction d with
    | zero => exact fun S hS hSc ↦ ⟨S, Finset.Subset.rfl, by omega, hS⟩
    | succ d ih =>
      intro S hS hSc; have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S (fun n ↦ ‖b.coord n x‖) hSne
      obtain ⟨B, hBS', hBc, hBg⟩ := ih (S.erase a) (b.isGreedySet_erase_min hS haS hamin)
        (by rw [Finset.card_erase_of_mem haS]; omega)
      exact ⟨B, hBS'.trans (Finset.erase_subset a S), hBc, hBg⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk; exact key d A hA hd

/-- `b` is a Schauder basis with basis constant at most `K_b`. -/
def IsSchauderWith (K_b : ℝ) : Prop :=
  0 < K_b ∧ ∀ (m : ℕ) (x : X), ‖b.partialSum m x‖ ≤ K_b * ‖x‖

@[simp, grind =] theorem isSchauderWith_iff (K_b : ℝ) :
    b.IsSchauderWith K_b ↔ 0 < K_b ∧ ∀ (m : ℕ) (x : X), ‖b.partialSum m x‖ ≤ K_b * ‖x‖ := Iff.rfl

/-- `b` is a Schauder basis. -/
def IsSchauder : Prop := ∃ K_b : ℝ, b.IsSchauderWith K_b

@[simp, grind =] theorem isSchauder_iff : b.IsSchauder ↔ ∃ K_b : ℝ, b.IsSchauderWith K_b := Iff.rfl

theorem IsSchauderWith.one_le {b : BiorthogonalBasis 𝕜 X} {K_b : ℝ} (h : b.IsSchauderWith K_b) :
    1 ≤ K_b := by
  have h0 : b.partialSum 1 (b 0) = b 0 := by simp [partialSum_def, Finset.range_one]
  have hle := h.2 1 (b 0); rw [h0] at hle; have hpos := b.norm_basis_pos 0; nlinarith

/-- `b` is an unconditional basis with suppression constant at most `K_u`. -/
def IsUnconditionalWith (K_u : ℝ) : Prop :=
  0 < K_u ∧ ∀ (A : Finset ℕ) (x : X), ‖b.proj A x‖ ≤ K_u * ‖x‖

@[simp, grind =] theorem isUnconditionalWith_iff (K_u : ℝ) :
    b.IsUnconditionalWith K_u ↔
      0 < K_u ∧ ∀ (A : Finset ℕ) (x : X), ‖b.proj A x‖ ≤ K_u * ‖x‖ := Iff.rfl

/-- `b` is an unconditional basis. -/
def IsUnconditional : Prop := ∃ K_u : ℝ, b.IsUnconditionalWith K_u

@[simp, grind =] theorem isUnconditional_iff :
    b.IsUnconditional ↔ ∃ K_u : ℝ, b.IsUnconditionalWith K_u := Iff.rfl

/-- Every `K_u`-unconditional biorthogonal basis is `K_u`-Schauder. -/
theorem IsUnconditionalWith.isSchauderWith {b : BiorthogonalBasis 𝕜 X} {K_u : ℝ}
    (h : b.IsUnconditionalWith K_u) : b.IsSchauderWith K_u :=
  ⟨h.1, fun m x ↦ h.2 (Finset.range m) x⟩

/-- Every unconditional biorthogonal basis is Schauder. -/
theorem IsUnconditional.isSchauder {b : BiorthogonalBasis 𝕜 X} (h : b.IsUnconditional) :
    b.IsSchauder := let ⟨K_u, hK⟩ := h; ⟨K_u, hK.isSchauderWith⟩

/-- `b` is projection `C`-quasi-greedy: `‖P_A x‖ ≤ C * ‖x‖` for every greedy set `A` of `x`. -/
def IsQuasiGreedyProjWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖b.proj A x‖ ≤ C * ‖x‖

@[simp, grind =] theorem isQuasiGreedyProjWith_iff (C : ℝ) :
    b.IsQuasiGreedyProjWith C ↔
      0 < C ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖b.proj A x‖ ≤ C * ‖x‖ := Iff.rfl

theorem isQuasiGreedyProjWith_iff_card (C : ℝ) :
    b.IsQuasiGreedyProjWith C ↔ 0 < C ∧ ∀ (m : ℕ) (x : X) (A : Finset ℕ),
      A.card = m → b.IsGreedySet x A → ‖b.proj A x‖ ≤ C * ‖x‖ :=
  ⟨fun ⟨hC, h⟩ ↦ ⟨hC, fun _ x A _ hA ↦ h x A hA⟩,
   fun ⟨hC, h⟩ ↦ ⟨hC, fun x A hA ↦ h A.card x A rfl hA⟩⟩

/-- `b` is projection quasi-greedy. -/
def IsQuasiGreedyProj : Prop := ∃ C : ℝ, b.IsQuasiGreedyProjWith C

@[simp, grind =] theorem isQuasiGreedyProj_iff :
    b.IsQuasiGreedyProj ↔ ∃ C : ℝ, b.IsQuasiGreedyProjWith C := Iff.rfl

/-- The optimal quasi-greedy projection constant `inf {C | b.IsQuasiGreedyProjWith C}`. -/
noncomputable def quasiGreedyProjConst : ℝ := sInf {C | b.IsQuasiGreedyProjWith C}

theorem quasiGreedyProjConst_def :
    b.quasiGreedyProjConst = sInf {C | b.IsQuasiGreedyProjWith C} := (rfl)

/-- `b` is suppression `C`-quasi-greedy: `‖x - P_A x‖ ≤ C * ‖x‖` for every greedy set `A`. -/
def IsSuppressionQuasiGreedyWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ C * ‖x‖

@[simp, grind =] theorem isSuppressionQuasiGreedyWith_iff (C : ℝ) :
    b.IsSuppressionQuasiGreedyWith C ↔
      0 < C ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ C * ‖x‖ := Iff.rfl

theorem isSuppressionQuasiGreedyWith_iff_card (C : ℝ) :
    b.IsSuppressionQuasiGreedyWith C ↔ 0 < C ∧ ∀ (m : ℕ) (x : X) (A : Finset ℕ),
      A.card = m → b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ C * ‖x‖ :=
  ⟨fun ⟨hC, h⟩ ↦ ⟨hC, fun _ x A _ hA ↦ h x A hA⟩,
   fun ⟨hC, h⟩ ↦ ⟨hC, fun x A hA ↦ h A.card x A rfl hA⟩⟩

/-- `b` is suppression quasi-greedy. -/
def IsSuppressionQuasiGreedy : Prop := ∃ C : ℝ, b.IsSuppressionQuasiGreedyWith C

@[simp, grind =] theorem isSuppressionQuasiGreedy_iff :
    b.IsSuppressionQuasiGreedy ↔ ∃ C : ℝ, b.IsSuppressionQuasiGreedyWith C := Iff.rfl

/-- The optimal suppression quasi-greedy constant `inf {C | b.IsSuppressionQuasiGreedyWith C}`. -/
noncomputable def suppressionQuasiGreedyConst : ℝ := sInf {C | b.IsSuppressionQuasiGreedyWith C}

theorem suppressionQuasiGreedyConst_def :
    b.suppressionQuasiGreedyConst = sInf {C | b.IsSuppressionQuasiGreedyWith C} := (rfl)

theorem IsUnconditionalWith.isQuasiGreedyProjWith {b : BiorthogonalBasis 𝕜 X} {K_u : ℝ}
    (h : b.IsUnconditionalWith K_u) : b.IsQuasiGreedyProjWith K_u := ⟨h.1, fun x A _ ↦ h.2 A x⟩

/-- Any projection quasi-greedy constant satisfies `1 ≤ C`. -/
theorem IsQuasiGreedyProjWith.one_le {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsQuasiGreedyProjWith C) : 1 ≤ C := by
  have hg : b.IsGreedySet (b 0) {0} := (b.isGreedySet_iff _ _).mpr fun n hn k hk ↦ by
    rw [Finset.mem_singleton.mp hn]
    simp [show k ≠ 0 from fun h0 ↦ hk (Finset.mem_singleton.mpr h0)]
  have hle := h.2 (b 0) {0} hg; rw [show b.proj {0} (b 0) = b 0 by simp [proj_def]] at hle
  have hpos := b.norm_basis_pos 0; nlinarith

/-- Any suppression quasi-greedy constant satisfies `1 ≤ C`. -/
theorem IsSuppressionQuasiGreedyWith.one_le {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuppressionQuasiGreedyWith C) : 1 ≤ C := by
  have hle := h.2 (b 0) ∅ (b.isGreedySet_empty (b 0)); rw [b.proj_empty, sub_zero] at hle
  have hpos := b.norm_basis_pos 0; nlinarith

private lemma sInf_greedy_const_spec {S : Set ℝ} {F : X → Finset ℕ → X}
    (hne : S.Nonempty) (h1 : ∀ C ∈ S, 1 ≤ C)
    (hbound : ∀ C ∈ S, ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖F x A‖ ≤ C * ‖x‖)
    (h0 : ∀ A : Finset ℕ, F 0 A = 0) :
    0 < sInf S ∧ ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖F x A‖ ≤ sInf S * ‖x‖ := by
  refine ⟨lt_of_lt_of_le zero_lt_one (le_csInf hne h1), fun x A hA ↦ ?_⟩
  by_cases hx : ‖x‖ = 0; · rw [norm_eq_zero.mp hx, h0 A, norm_zero, mul_zero]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    exact (div_le_iff₀ hxpos).mp (le_csInf hne fun C hC ↦
      (div_le_iff₀ hxpos).mpr (hbound C hC x A hA))

/-- Attainment of the optimal quasi-greedy projection constant `quasiGreedyProjConst`. -/
theorem isQuasiGreedyProjWith_quasiGreedyProjConst {b : BiorthogonalBasis 𝕜 X}
    (h : b.IsQuasiGreedyProj) : b.IsQuasiGreedyProjWith b.quasiGreedyProjConst :=
  b.sInf_greedy_const_spec h (fun _ hC ↦ hC.one_le) (fun _ hC ↦ hC.2) (fun A ↦ b.proj_zero A)

/-- Attainment of the optimal suppression quasi-greedy constant `suppressionQuasiGreedyConst`. -/
theorem isSuppressionQuasiGreedyWith_suppressionQuasiGreedyConst {b : BiorthogonalBasis 𝕜 X}
    (h : b.IsSuppressionQuasiGreedy) :
    b.IsSuppressionQuasiGreedyWith b.suppressionQuasiGreedyConst :=
  b.sInf_greedy_const_spec h (fun _ hC ↦ hC.one_le) (fun _ hC ↦ hC.2) (fun A ↦ by simp)

/-- Upper bound on `quasiGreedyProjConst` from any witness. -/
theorem quasiGreedyProjConst_le {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsQuasiGreedyProjWith C) : b.quasiGreedyProjConst ≤ C :=
  csInf_le ⟨1, fun _ hC ↦ hC.one_le⟩ h

/-- Upper bound on `suppressionQuasiGreedyConst` from any witness. -/
theorem suppressionQuasiGreedyConst_le {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuppressionQuasiGreedyWith C) : b.suppressionQuasiGreedyConst ≤ C :=
  csInf_le ⟨1, fun _ hC ↦ hC.one_le⟩ h

/-- Projection `C`-quasi-greediness implies suppression `(1 + C)`-quasi-greediness. -/
theorem IsQuasiGreedyProjWith.isSuppressionQuasiGreedyWith {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsQuasiGreedyProjWith C) : b.IsSuppressionQuasiGreedyWith (1 + C) :=
  ⟨by linarith [h.1], fun x A hA ↦ (norm_sub_le _ _).trans
    ((add_le_add le_rfl (h.2 x A hA)).trans_eq (by ring))⟩

/-- Suppression `C`-quasi-greediness implies projection `(1 + C)`-quasi-greediness. -/
theorem IsSuppressionQuasiGreedyWith.isQuasiGreedyProjWith {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuppressionQuasiGreedyWith C) : b.IsQuasiGreedyProjWith (1 + C) :=
  ⟨by linarith [h.1], fun x A hA ↦ by
    rw [show b.proj A x = x - (x - b.proj A x) by rw [sub_sub_cancel]]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (h.2 x A hA)).trans_eq (by ring))⟩

/-- Projection quasi-greediness is equivalent to suppression quasi-greediness. -/
theorem isQuasiGreedyProj_iff_isSuppressionQuasiGreedy :
    b.IsQuasiGreedyProj ↔ b.IsSuppressionQuasiGreedy :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨1 + C, hC.isSuppressionQuasiGreedyWith⟩,
   fun ⟨C, hC⟩ ↦ ⟨1 + C, hC.isQuasiGreedyProjWith⟩⟩

/-- **Automatic totality**: every suppression quasi-greedy biorthogonal basis has total
coordinate functionals. -/
theorem IsSuppressionQuasiGreedyWith.total {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuppressionQuasiGreedyWith C) : ∀ x : X, (∀ n : ℕ, b.coord n x = 0) → x = 0 := by
  intro x hx
  have hzero : ‖x‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨f, hf⟩ := b.exists_span_approx x (div_pos hε h.1)
    let y : X := f.sum fun i a ↦ a • b i; let z : X := y - x
    have hy_eq : y = ∑ i ∈ f.support, f i • b i := rfl
    have hS_greedy : b.IsGreedySet z f.support := (b.isGreedySet_iff z f.support).mpr
      fun _ _ k hk ↦ by
        rw [map_sub, hy_eq, b.coord_sum, ite_eq_right hk, hx k, sub_zero, norm_zero]
        exact norm_nonneg _
    have hproj_z : b.proj f.support z = y := by
      rw [b.proj_sub, b.proj_eq_zero_of_disjoint_support
        (b.disjoint_coe_support_iff.mpr fun n _ ↦ hx n), sub_zero, b.proj_def, hy_eq]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [b.coord_sum, ite_eq_left hn]
    have hbound := h.2 z f.support hS_greedy
    rw [show z - b.proj f.support z = -x by rw [hproj_z]; dsimp only [z]; abel, norm_neg] at hbound
    have hlt : ‖x‖ < ε := (hbound.trans_lt (mul_lt_mul_of_pos_left hf h.1)).trans_eq
      (mul_div_cancel₀ ε h.1.ne')
    linarith
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg x))

/-- Every projection quasi-greedy biorthogonal basis has total coordinate functionals. -/
theorem IsQuasiGreedyProjWith.total {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsQuasiGreedyProjWith C) : ∀ x : X, (∀ n : ℕ, b.coord n x = 0) → x = 0 :=
  h.isSuppressionQuasiGreedyWith.total

/-- Every suppression quasi-greedy `BiorthogonalBasis` upgrades to a `MarkushevichBasis`. -/
noncomputable def IsSuppressionQuasiGreedy.toMarkushevichBasis {b : BiorthogonalBasis 𝕜 X}
    (h : b.IsSuppressionQuasiGreedy) : MarkushevichBasis 𝕜 X :=
  b.toMarkushevichBasis (Classical.choose_spec h).total

end CoreAPI

/-! ### Section 3: Truncation and coefficient-adding without `total` -/

section TruncationAndCoeffAdding

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

/-- Level-`α` truncation operator `T_α(x, A)`. -/
noncomputable def levelTruncation (α : ℝ) (x : X) (A : Finset ℕ) : X :=
  (α : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A + (x - b.proj A x)

theorem levelTruncation_def (α : ℝ) (x : X) (A : Finset ℕ) : b.levelTruncation α x A =
    (α : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A + (x - b.proj A x) := (rfl)

@[simp, grind =] theorem levelTruncation_empty (α : ℝ) (x : X) : b.levelTruncation α x ∅ = x := by
  simp [levelTruncation_def]

@[simp, grind =] theorem coord_levelTruncation (α : ℝ) (x : X) (A : Finset ℕ) (i : ℕ)
    [Decidable (i ∈ A)] :
    b.coord i (b.levelTruncation α x A) =
      if i ∈ A then (α : 𝕜) * unitSign (b.coord i x) else b.coord i x := by
  classical rw [levelTruncation_def, map_add, map_smul, b.coord_indicatorSum,
    b.coord_sub_proj, smul_eq_mul]; split_ifs <;> simp

/-- For every `α > 0`, the strict super-level set `{n : ℕ | α < ‖coord n x‖}` is finite. -/
theorem finite_strictLevelSet {α : ℝ} (hα : 0 < α) (x : X) :
    {n : ℕ | α < ‖b.coord n x‖}.Finite := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (b.tendsto_coord_zero x) α hα
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  have hlt := hN n (not_lt.mp hge); rw [dist_zero_right] at hlt; exact not_lt.mpr hlt.le hn

/-- The finite strict super-level set `{n : ℕ | α < ‖coord n x‖}` for `α > 0`. -/
noncomputable def strictLevelSet (α : ℝ) (hα : 0 < α) (x : X) : Finset ℕ :=
  (b.finite_strictLevelSet hα x).toFinset

@[simp, grind =] theorem mem_strictLevelSet_iff {α : ℝ} (hα : 0 < α) (x : X) (n : ℕ) :
    n ∈ b.strictLevelSet α hα x ↔ α < ‖b.coord n x‖ := Set.Finite.mem_toFinset _

/-- Every strict super-level set `strictLevelSet α hα x` is a greedy set of `x`. -/
theorem strictLevelSet_isGreedySet {α : ℝ} (hα : 0 < α) (x : X) :
    b.IsGreedySet x (b.strictLevelSet α hα x) :=
  (b.isGreedySet_iff x _).mpr fun n hn k hk ↦
    (not_lt.mp ((b.mem_strictLevelSet_iff hα x k).not.mp hk)).trans
      ((b.mem_strictLevelSet_iff hα x n).mp hn).le

/-- Strict level-`α` truncation operator `T_α(x, {n | α < ‖coord n x‖})`. -/
noncomputable def truncationOp (α : ℝ) (hα : 0 < α) (x : X) : X :=
  b.levelTruncation α x (b.strictLevelSet α hα x)

theorem truncationOp_def (α : ℝ) (hα : 0 < α) (x : X) :
    b.truncationOp α hα x = b.levelTruncation α x (b.strictLevelSet α hα x) := (rfl)

/-- **Algebraic Banach level truncation bound (without `total`)**: for any
`C`-suppression-quasi-greedy biorthogonal basis, `0 ≤ α`, and greedy set `A` of `x` with
`α ≤ ‖coord n x‖` on `A`, `‖T_α(x, A)‖ ≤ C * ‖x‖`. -/
theorem IsSuppressionQuasiGreedyWith.norm_levelTruncation_le_of_isGreedySet
    {b : BiorthogonalBasis 𝕜 X} {C α : ℝ} (h : b.IsSuppressionQuasiGreedyWith C) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) (hαA : ∀ n ∈ A, α ≤ ‖b.coord n x‖) :
    ‖b.levelTruncation α x A‖ ≤ C * ‖x‖ := by
  classical
  have hC1 : 1 ≤ C := h.one_le
  induction A using Finset.strongInduction generalizing α with
  | H A ih =>
    by_cases hAne : A.Nonempty
    · by_cases hα0 : α = 0
      · subst hα0
        rw [show b.levelTruncation 0 x A = x - b.proj A x by
          rw [b.levelTruncation_def, RCLike.ofReal_zero, zero_smul, zero_add]]
        exact h.2 x A hA
      · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        obtain ⟨a, haA, hamin⟩ := Finset.exists_min_image A (fun n ↦ ‖b.coord n x‖) hAne
        set m : ℝ := ‖b.coord a x‖; have hαm : α ≤ m := hαA a haA
        have hmpos : 0 < m := hαpos.trans_le hαm; let A' : Finset ℕ := A.erase a
        have hTm_eq : b.levelTruncation m x A = b.levelTruncation m x A' := by
          rw [b.levelTruncation_def, b.levelTruncation_def]
          have hind : b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A =
              unitSign (b.coord a x) • b a +
                b.indicatorSum (fun n ↦ unitSign (b.coord n x)) A' := by
            rw [b.indicatorSum_def, b.indicatorSum_def, ← Finset.add_sum_erase A _ haA]
          have hproj : b.proj A x = b.coord a x • b a + b.proj A' x := by
            rw [b.proj_def, b.proj_def, ← Finset.add_sum_erase A _ haA]
          have hterm : (m : 𝕜) • (unitSign (b.coord a x) • b a) = b.coord a x • b a := by
            rw [smul_smul, show (m : 𝕜) = ((‖b.coord a x‖ : ℝ) : 𝕜) from rfl, norm_mul_unitSign]
          rw [hind, smul_add, hterm, hproj]; abel
        set θ : ℝ := α / m; have hθ0 : 0 ≤ θ := div_nonneg hα hmpos.le
        have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hmpos).mpr hαm)
        have hcomb : b.levelTruncation α x A =
            (θ : 𝕜) • b.levelTruncation m x A + ((1 - θ : ℝ) : 𝕜) • (x - b.proj A x) := by
          rw [b.levelTruncation_def, b.levelTruncation_def]
          have hsc1 : (θ : 𝕜) * (m : 𝕜) = (α : 𝕜) := by
            rw [← RCLike.ofReal_mul, div_mul_cancel₀ α hmpos.ne']
          have hsc2 : (θ : 𝕜) + ((1 - θ : ℝ) : 𝕜) = 1 := by
            rw [← RCLike.ofReal_add, add_sub_cancel, RCLike.ofReal_one]
          rw [smul_add, smul_smul, hsc1, add_assoc, ← add_smul, hsc2, one_smul]
        have hTm_le : ‖b.levelTruncation m x A‖ ≤ C * ‖x‖ := hTm_eq ▸
          ih A' (Finset.erase_ssubset haA) hmpos.le (b.isGreedySet_erase_min hA haA hamin)
            (fun n hn ↦ hamin n (Finset.mem_erase.mp hn).2)
        calc ‖b.levelTruncation α x A‖
            = ‖(θ : 𝕜) • b.levelTruncation m x A + ((1 - θ : ℝ) : 𝕜) • (x - b.proj A x)‖ := by
              rw [hcomb]
          _ ≤ θ * ‖b.levelTruncation m x A‖ + (1 - θ) * ‖x - b.proj A x‖ :=
              (norm_add_le _ _).trans (by
                rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                  abs_of_nonneg hθ0, abs_of_nonneg h1θ])
          _ ≤ θ * (C * ‖x‖) + (1 - θ) * (C * ‖x‖) := add_le_add
              (mul_le_mul_of_nonneg_left hTm_le hθ0) (mul_le_mul_of_nonneg_left (h.2 x A hA) h1θ)
          _ = C * ‖x‖ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.levelTruncation_empty]
      exact le_mul_of_one_le_left (norm_nonneg x) hC1

/-- **Level truncation bound** on any level set `A` with `α ≤ ‖coord n x‖` on `A` and
`‖coord k x‖ ≤ α` outside `A`. -/
theorem IsSuppressionQuasiGreedyWith.norm_levelTruncation_le
    {b : BiorthogonalBasis 𝕜 X} {C α : ℝ} (h : b.IsSuppressionQuasiGreedyWith C) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hge : ∀ n ∈ A, α ≤ ‖b.coord n x‖)
    (hle : ∀ k ∉ A, ‖b.coord k x‖ ≤ α) : ‖b.levelTruncation α x A‖ ≤ C * ‖x‖ :=
  h.norm_levelTruncation_le_of_isGreedySet hα x
    ((b.isGreedySet_iff x A).mpr fun n hn k hk ↦ (hle k hk).trans (hge n hn)) hge

/-- Strict level-set truncation bound: `‖truncationOp α hα x‖ ≤ C * ‖x‖`. -/
theorem IsSuppressionQuasiGreedyWith.norm_truncationOp_le
    {b : BiorthogonalBasis 𝕜 X} {C α : ℝ} (h : b.IsSuppressionQuasiGreedyWith C) (hα : 0 < α)
    (x : X) : ‖b.truncationOp α hα x‖ ≤ C * ‖x‖ :=
  b.truncationOp_def α hα x ▸ h.norm_levelTruncation_le hα.le x
    (fun n hn ↦ ((b.mem_strictLevelSet_iff hα x n).mp hn).le)
    (fun k hk ↦ not_lt.mp ((b.mem_strictLevelSet_iff hα x k).not.mp hk))

private lemma norm_sub_proj_le_of_finite_support
    (hadd : ∀ (x : X) (j : ℕ), b.coordSupNorm x ≤ 1 → (b.support x).Finite →
      j ∉ b.support x → ‖x‖ ≤ ‖x + b j‖)
    (A : Finset ℕ) (y : X) (hfin : (b.support y).Finite) (hAg : b.IsGreedySet y A) :
    ‖y - b.proj A y‖ ≤ ‖y‖ := by
  classical
  have hadd_smul : ∀ (w : X) (j : ℕ) (c : 𝕜),
      b.coordSupNorm w ≤ ‖c‖ → (b.support w).Finite → j ∉ b.support w →
        ‖w‖ ≤ ‖w + c • b j‖ := fun w j c hwc hwfin hj ↦ by
    by_cases hc0 : c = 0; · simp [hc0]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hsup : b.coordSupNorm (c⁻¹ • w) ≤ 1 := by
        rw [b.coordSupNorm_smul, norm_inv]
        exact (inv_mul_le_iff₀ hcpos).mpr (by simpa only [mul_one] using hwc)
      have hfin' : (b.support (c⁻¹ • w)).Finite := hwfin.subset fun n hn ↦ by
        rw [b.mem_support, map_smul, smul_eq_mul] at hn
        exact b.mem_support.mpr (right_ne_zero_of_mul hn)
      have hj' : j ∉ b.support (c⁻¹ • w) := fun h ↦ by
        rw [b.mem_support, map_smul, smul_eq_mul] at h
        exact hj (b.mem_support.mpr (right_ne_zero_of_mul h))
      have hmul := mul_le_mul_of_nonneg_left (hadd (c⁻¹ • w) j hsup hfin' hj') hcpos.le
      rwa [← norm_smul, ← norm_smul, smul_add, smul_inv_smul₀ hc0] at hmul
  induction A using Finset.strongInduction generalizing y with
  | H A ih =>
    by_cases hAne : A.Nonempty
    · obtain ⟨j, hjA, hjmax⟩ := Finset.exists_max_image A (fun n ↦ ‖b.coord n y‖) hAne
      let A' : Finset ℕ := A.erase j; let y' : X := y - b.coord j y • b j
      have hcy' : ∀ n, b.coord n y' = if n = j then 0 else b.coord n y := fun n ↦ by
        rw [map_sub, map_smul, smul_eq_mul, b.biorthogonal]; split_ifs with hnj <;> simp [hnj]
      have hfin' : (b.support y').Finite := hfin.subset fun n hn ↦ by
        rw [b.mem_support, hcy'] at hn; split_ifs at hn with hnj
        · exact False.elim (hn rfl)
        · exact b.mem_support.mpr hn
      have hAg' : b.IsGreedySet y' A' := (b.isGreedySet_iff y' A').mpr fun n hn k hk ↦ by
        have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
        have hnA : n ∈ A := (Finset.mem_erase.mp hn).2
        rw [hcy' n, ite_eq_right hnj, hcy' k]; split_ifs with hkj
        · rw [norm_zero]; exact norm_nonneg _
        · exact (b.isGreedySet_iff y A).mp hAg n hnA k
            (fun hkA ↦ hk (Finset.mem_erase.mpr ⟨hkj, hkA⟩))
      have hsub_eq : y' - b.proj A' y' = y - b.proj A y := by
        have hpA' : b.proj A' y' = b.proj A' y := b.proj_def A' y' ▸ b.proj_def A' y ▸
          Finset.sum_congr rfl fun n hn ↦ by rw [hcy' n, ite_eq_right (Finset.mem_erase.mp hn).1]
        have hpA : b.proj A y = b.coord j y • b j + b.proj A' y := by
          rw [b.proj_def, b.proj_def, ← Finset.add_sum_erase A _ hjA]
        rw [hpA', hpA]; dsimp only [y']; abel
      have hih := hsub_eq ▸ ih A' (Finset.erase_ssubset hjA) y' hfin' hAg'
      have hsup' : b.coordSupNorm y' ≤ ‖b.coord j y‖ := b.coordSupNorm_le_iff.mpr fun n ↦ by
        rw [hcy' n]; split_ifs with hnj; · rw [norm_zero]; exact norm_nonneg _
        · by_cases hnA : n ∈ A; · exact hjmax n hnA
          · exact (b.isGreedySet_iff y A).mp hAg j hjA n hnA
      have hstep := hadd_smul y' j (b.coord j y) hsup' hfin'
        (by rw [b.mem_support, hcy' j, ite_eq_left rfl]; exact not_not.mpr rfl)
      rw [sub_add_cancel] at hstep; exact hih.trans hstep
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.proj_empty, sub_zero]

/-- **Coefficient-adding criterion (without `total`)**: if adding any fresh basis vector `b j`
(`j ∉ supp(x)`) to any finitely supported vector `x` with `‖x‖_∞ ≤ 1` never decreases the norm,
then `b` is `1`-suppression-quasi-greedy. -/
theorem isSuppressionQuasiGreedyWith_one_of_norm_le_norm_add_basis
    (hadd : ∀ (x : X) (j : ℕ), b.coordSupNorm x ≤ 1 → (b.support x).Finite →
      j ∉ b.support x → ‖x‖ ≤ ‖x + b j‖) :
    b.IsSuppressionQuasiGreedyWith 1 := by
  classical
  refine ⟨one_pos, fun x A hAg ↦ ?_⟩; rw [one_mul]
  let A₀ : Finset ℕ := A.filter (fun n ↦ b.coord n x ≠ 0)
  have hproj_eq : b.proj A x = b.proj A₀ x := by
    rw [b.proj_def, b.proj_def,
      ← Finset.sum_filter_add_sum_filter_not A (fun n ↦ b.coord n x ≠ 0)]
    have hzero : ∑ n ∈ A.filter (fun n ↦ ¬ b.coord n x ≠ 0), b.coord n x • b n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [not_not.mp (Finset.mem_filter.mp hn).2, zero_smul]
    rw [hzero, add_zero]
  by_cases hA₀ne : A₀.Nonempty
  · let z : X := x - b.proj A x
    have hAz : ∀ n ∈ A, b.coord n z = 0 := fun n hn ↦ by rw [b.coord_sub_proj, ite_eq_left hn]
    set M₀ : ℝ := A₀.inf' hA₀ne (fun n ↦ ‖b.coord n x‖)
    have hM₀pos : 0 < M₀ := (Finset.lt_inf'_iff hA₀ne).mpr fun n hn ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp hn).2
    have hM₀_le : ∀ n ∈ A₀, M₀ ≤ ‖b.coord n x‖ := fun n hn ↦
      Finset.inf'_le (fun j ↦ ‖b.coord j x‖) hn
    have hz_le : b.coordSupNorm z ≤ M₀ := b.coordSupNorm_le_iff.mpr fun k ↦ by
      rw [b.coord_sub_proj]; split_ifs with hkA; · rw [norm_zero]; exact hM₀pos.le
      · obtain ⟨n₁, hn₁, hmin⟩ := Finset.exists_mem_eq_inf' hA₀ne (fun n ↦ ‖b.coord n x‖)
        exact ((b.isGreedySet_iff x A).mp hAg n₁ (Finset.mem_filter.mp hn₁).1 k hkA).trans_eq
          hmin.symm
    obtain ⟨u, S, hdisj, _, hu_out, hu_tend, hsup_tend⟩ :=
      b.exists_tendsto_finiteSupport_disjoint A z hAz
    let δ : ℕ → ℝ := fun r ↦ b.coordSupNorm (u r - z)
    let t : ℕ → ℝ := fun r ↦ M₀ / (M₀ + δ r)
    have ht_tend : Tendsto t atTop (𝓝 1) := by
      have hden : Tendsto (fun r ↦ M₀ + δ r) atTop (𝓝 M₀) := by
        simpa only [add_zero] using tendsto_const_nhds.add hsup_tend
      simpa only [div_self hM₀pos.ne'] using
        ((tendsto_const_nhds (x := M₀)).div hden hM₀pos.ne').congr (f₂ := t) fun _ ↦ rfl
    have hstep : ∀ r : ℕ, ‖(t r : 𝕜) • u r‖ ≤ ‖(t r : 𝕜) • u r + b.proj A x‖ := fun r ↦ by
      let y : X := (t r : 𝕜) • u r + b.proj A₀ x
      have hden_pos : 0 < M₀ + δ r := add_pos_of_pos_of_nonneg hM₀pos (b.coordSupNorm_nonneg _)
      have ht_nn : 0 ≤ t r := div_nonneg hM₀pos.le hden_pos.le
      have hfin_y : (b.support y).Finite := (S r ∪ A₀).finite_toSet.subset fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_union]; by_contra hnot; push Not at hnot
        rw [b.mem_support] at hn; apply hn
        have hnA₀ : n ∉ A₀ := hnot.2
        rw [map_add, map_smul, hu_out r n hnot.1, smul_zero, zero_add, b.proj_def,
          b.coord_sum, ite_eq_right hnA₀]
      have hcoord_y : ∀ n, b.coord n y =
          if n ∈ A₀ then b.coord n x else (t r : 𝕜) * b.coord n (u r) := fun n ↦ by
        rw [map_add, map_smul, smul_eq_mul, b.proj_def, b.coord_sum]
        split_ifs with hnA₀
        · rw [hu_out r n (Finset.disjoint_right.mp (hdisj r) (Finset.mem_filter.mp hnA₀).1),
            mul_zero, zero_add]
        · rw [add_zero]
      have hAg_y : b.IsGreedySet y A₀ := (b.isGreedySet_iff y A₀).mpr fun n hn k hk ↦ by
        rw [hcoord_y n, ite_eq_left hn, hcoord_y k, ite_eq_right hk, norm_mul,
          RCLike.norm_ofReal, abs_of_nonneg ht_nn]
        by_cases hkA : k ∈ A
        · rw [hu_out r k (Finset.disjoint_right.mp (hdisj r) hkA), norm_zero, mul_zero]
          exact norm_nonneg _
        · have hku : ‖b.coord k (u r)‖ ≤ M₀ + δ r := by
            rw [show b.coord k (u r) = b.coord k z + b.coord k (u r - z) by
              rw [← map_add, add_sub_cancel]]
            exact (norm_add_le _ _).trans (add_le_add
              ((b.norm_coord_le_coordSupNorm z k).trans hz_le)
              (b.norm_coord_le_coordSupNorm (u r - z) k))
          exact ((mul_le_mul_of_nonneg_left hku ht_nn).trans_eq
            (div_mul_cancel₀ _ hden_pos.ne')).trans (hM₀_le n hn)
      have hsub_y : y - b.proj A₀ y = (t r : 𝕜) • u r := by
        have hp : b.proj A₀ y = b.proj A₀ x := b.proj_def A₀ y ▸ b.proj_def A₀ x ▸
          Finset.sum_congr rfl fun n hn ↦ by rw [hcoord_y n, ite_eq_left hn]
        rw [hp]; dsimp only [y]; abel
      have hbound := b.norm_sub_proj_le_of_finite_support hadd A₀ y hfin_y hAg_y
      rwa [hsub_y, show y = (t r : 𝕜) • u r + b.proj A x by
        dsimp only [y]; rw [hproj_eq]] at hbound
    have htu_tend : Tendsto (fun r ↦ (t r : 𝕜) • u r) atTop (𝓝 z) := by
      have ht_cast : Tendsto (fun r ↦ (t r : 𝕜)) atTop (𝓝 (1 : 𝕜)) := by
        simpa only [Function.comp_def, RCLike.ofReal_one] using
          (RCLike.continuous_ofReal.tendsto 1).comp ht_tend
      simpa only [one_smul] using ht_cast.smul hu_tend
    exact le_of_tendsto_of_tendsto htu_tend.norm
      (by simpa only [z, sub_add_cancel] using (htu_tend.add_const (b.proj A x)).norm)
      (Eventually.of_forall hstep)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA₀ne, b.proj_empty] at hproj_eq
    rw [hproj_eq, sub_zero]

end TruncationAndCoeffAdding

/-! ### Section 4: UL property, sign-equivalence, and enlarged quasi-greediness -/

section ULProperty

private lemma norm_sum_ofReal_smul_le_two_mul {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : Finset ℕ) (v : ℕ → X) (f : ℕ → ℝ) (hf : ∀ n ∈ A, |f n| ≤ 1)
    {M : ℝ} (hM : ∀ F ⊆ A, ‖∑ n ∈ F, v n‖ ≤ M) :
    ‖∑ n ∈ A, ((f n : ℝ) : 𝕜) • v n‖ ≤ 2 * M := by
  have hsplit : ∑ n ∈ A, ((f n : ℝ) : 𝕜) • v n =
      (∑ n ∈ A, ((max (f n) 0 : ℝ) : 𝕜) • v n) -
        (∑ n ∈ A, ((max (-f n) 0 : ℝ) : 𝕜) • v n) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← sub_smul, ← RCLike.ofReal_sub]; congr 2
    rcases le_total 0 (f n) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hb : ∀ g : ℕ → ℝ, (∀ n ∈ A, 0 ≤ g n ∧ g n ≤ 1) →
      ‖∑ n ∈ A, ((g n : ℝ) : 𝕜) • v n‖ ≤ M := fun g hg ↦ by
    have h := (NormedSpace.isPSubadditiveNorm_one_ofNormedSpace X).norm_sum_smul_le_of_mem_Icc
      (NormedSpace.IsQuasiNorm.ofNormedSpace 𝕜 X) A v g hg hM
    rwa [NormedSpace.pConvexityConst_one, one_mul] at h
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by
    linarith [hb (fun n ↦ max (f n) 0) fun n hn ↦
        ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf n hn)) zero_le_one⟩,
      hb (fun n ↦ max (-f n) 0) fun n hn ↦
        ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf n hn)) zero_le_one⟩])

private lemma norm_sum_smul_le_four_mul {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : Finset ℕ) (v : ℕ → X) (d : ℕ → 𝕜) (hd : ∀ n ∈ A, ‖d n‖ ≤ 1)
    {M : ℝ} (hM : ∀ F ⊆ A, ‖∑ n ∈ F, v n‖ ≤ M) :
    ‖∑ n ∈ A, d n • v n‖ ≤ 4 * M := by
  have hsplit : ∑ n ∈ A, d n • v n =
      (∑ n ∈ A, ((RCLike.re (d n) : ℝ) : 𝕜) • v n) +
        (RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (d n) : ℝ) : 𝕜) • v n) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [smul_smul, ← add_smul, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  have hre := norm_sum_ofReal_smul_le_two_mul (𝕜 := 𝕜) A v (fun n ↦ RCLike.re (d n))
    (fun n hn ↦ (RCLike.abs_re_le_norm _).trans (hd n hn)) hM
  have him0 := norm_sum_ofReal_smul_le_two_mul (𝕜 := 𝕜) A v (fun n ↦ RCLike.im (d n))
    (fun n hn ↦ (RCLike.abs_im_le_norm _).trans (hd n hn)) hM
  have him : ‖(RCLike.I : 𝕜) • ∑ n ∈ A, ((RCLike.im (d n) : ℝ) : 𝕜) • v n‖ ≤ 2 * M := by
    rw [norm_smul]
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    exact (mul_le_mul hI him0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

private lemma norm_sub_indicatorSum_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {b : BiorthogonalBasis 𝕜 X} {C_q : ℝ}
    (h : b.IsQuasiGreedyProjWith C_q) {A F : Finset ℕ} (hFA : F ⊆ A) {ε : ℕ → 𝕜}
    (hε : IsUnitSignOn ε A) : ‖∑ n ∈ F, ε n • b n‖ ≤ C_q * ‖b.indicatorSum ε A‖ := by
  classical
  have hproj : ∑ n ∈ F, ε n • b n = b.proj F (b.indicatorSum ε A) := by
    rw [b.proj_indicatorSum, Finset.inter_eq_left.mpr hFA, b.indicatorSum_def]
  have hFg : b.IsGreedySet (b.indicatorSum ε A) F := (b.isGreedySet_iff _ F).mpr fun n hn k _ ↦ by
    rw [b.coord_indicatorSum, b.coord_indicatorSum, ite_eq_left (hFA hn),
      (isUnitSignOn_iff ε A).mp hε n (hFA hn)]
    split_ifs with hkA; · rw [(isUnitSignOn_iff ε A).mp hε k hkA]
    · simp
  exact hproj ▸ h.2 (b.indicatorSum ε A) F hFg

private lemma norm_sum_le_of_unit_bound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {b : BiorthogonalBasis 𝕜 X} {K₀ C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    (hunit : ∀ (A : Finset ℕ) (d : ℕ → 𝕜), (∀ n ∈ A, ‖d n‖ ≤ 1) →
      (∀ F ⊆ A, ‖∑ n ∈ F, b n‖ ≤ C_q * ‖b.unsignedIndicatorSum A‖) →
      ‖∑ n ∈ A, d n • b n‖ ≤ K₀ * (C_q * ‖b.unsignedIndicatorSum A‖))
    {A : Finset ℕ} {a : ℕ → 𝕜} {M : ℝ} (ha : ∀ n ∈ A, ‖a n‖ ≤ M) :
    ‖∑ n ∈ A, a n • b n‖ ≤ K₀ * C_q * M * ‖b.unsignedIndicatorSum A‖ := by
  by_cases hAne : A.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hAne
    have hM0 : 0 ≤ M := (norm_nonneg (a n₀)).trans (ha n₀ hn₀)
    rcases eq_or_lt_of_le hM0 with rfl | hMpos
    · have ha0 : ∀ n ∈ A, a n = 0 := fun n hn ↦ norm_le_zero_iff.mp (ha n hn)
      have hsum : ∑ n ∈ A, a n • b n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by rw [ha0 n hn, zero_smul]
      rw [hsum, norm_zero, mul_zero, zero_mul]
    · have hrew : ∑ n ∈ A, a n • b n = (M : 𝕜) • ∑ n ∈ A, (a n / (M : 𝕜)) • b n := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
          rw [smul_smul, mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hMpos.ne')]
      have hbound := hunit A (fun n ↦ a n / (M : 𝕜))
        (fun n hn ↦ by
          rw [norm_div, RCLike.norm_ofReal, abs_of_pos hMpos]
          exact (div_le_one hMpos).mpr (ha n hn))
        fun F hFA ↦ by simpa only [one_smul, b.indicatorSum_const_one] using
          norm_sub_indicatorSum_le h hFA (isUnitSign_const_one.isUnitSignOn A)
      rw [hrew, norm_smul, RCLike.norm_ofReal, abs_of_pos hMpos]
      exact (mul_le_mul_of_nonneg_left hbound hMpos.le).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.sum_empty, b.unsignedIndicatorSum_empty,
      norm_zero, mul_zero]

private lemma norm_indicatorSum_le_of_unit_bound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {b : BiorthogonalBasis 𝕜 X} {K₀ C_q : ℝ}
    (h : b.IsQuasiGreedyProjWith C_q) {A : Finset ℕ} {ε δ : ℕ → 𝕜}
    (hε : IsUnitSignOn ε A) (hδ : IsUnitSignOn δ A)
    (hunit : ∀ d : ℕ → 𝕜, (∀ n ∈ A, ‖d n‖ ≤ 1) →
      (∀ F ⊆ A, ‖∑ n ∈ F, δ n • b n‖ ≤ C_q * ‖b.indicatorSum δ A‖) →
      ‖∑ n ∈ A, d n • (δ n • b n)‖ ≤ K₀ * (C_q * ‖b.indicatorSum δ A‖)) :
    ‖b.indicatorSum ε A‖ ≤ K₀ * C_q * ‖b.indicatorSum δ A‖ := by
  have hrew : b.indicatorSum ε A = ∑ n ∈ A, (ε n * (δ n)⁻¹) • (δ n • b n) := by
    rw [b.indicatorSum_def]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hne : δ n ≠ 0 := norm_ne_zero_iff.mp (by rw [(isUnitSignOn_iff δ A).mp hδ n hn]; norm_num)
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hd : ∀ n ∈ A, ‖ε n * (δ n)⁻¹‖ ≤ 1 := fun n hn ↦ by
    rw [norm_mul, norm_inv, (isUnitSignOn_iff ε A).mp hε n hn,
      (isUnitSignOn_iff δ A).mp hδ n hn, inv_one, mul_one]
  rw [hrew]; exact (hunit _ hd (fun F hFA ↦ norm_sub_indicatorSum_le h hFA hδ)).trans_eq (by ring)

section RealUL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Upper UL bound over `ℝ`**: `‖∑ n ∈ A, a n • b n‖ ≤ 2 * C_q * M * ‖1_A‖`. -/
theorem IsQuasiGreedyProjWith.norm_sum_le_two_mul_of_real {b : BiorthogonalBasis ℝ X} {C_q : ℝ}
    (h : b.IsQuasiGreedyProjWith C_q) {A : Finset ℕ} {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n ∈ A, |a n| ≤ M) :
    ‖∑ n ∈ A, a n • b n‖ ≤ 2 * C_q * M * ‖b.unsignedIndicatorSum A‖ :=
  norm_sum_le_of_unit_bound h (fun A d hd hF ↦ norm_sum_ofReal_smul_le_two_mul (𝕜 := ℝ) A
    (fun n ↦ b n) d (fun n hn ↦ by simpa [Real.norm_eq_abs] using hd n hn) hF)
    (fun n hn ↦ by simpa [Real.norm_eq_abs] using ha n hn)

/-- **Sign-equivalence (general unit signs) over `ℝ`**: `‖1_{ε A}‖ ≤ 2 * C_q * ‖1_{δ A}‖`. -/
theorem IsQuasiGreedyProjWith.norm_indicatorSum_le_two_mul_of_real
    {b : BiorthogonalBasis ℝ X} {C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    {A : Finset ℕ} {ε δ : ℕ → ℝ} (hε : IsUnitSignOn ε A) (hδ : IsUnitSignOn δ A) :
    ‖b.indicatorSum ε A‖ ≤ 2 * C_q * ‖b.indicatorSum δ A‖ :=
  norm_indicatorSum_le_of_unit_bound h hε hδ fun d hd hF ↦ norm_sum_ofReal_smul_le_two_mul
    (𝕜 := ℝ) A (fun n ↦ δ n • b n) d (fun n hn ↦ by simpa [Real.norm_eq_abs] using hd n hn) hF

/-- **Sign-equivalence (unsigned-to-signed) over `ℝ`**: `‖1_A‖ ≤ 2 * C_q * ‖1_{ε A}‖`. -/
theorem IsQuasiGreedyProjWith.norm_unsigned_le_two_mul_indicatorSum_of_real
    {b : BiorthogonalBasis ℝ X} {C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    {A : Finset ℕ} {ε : ℕ → ℝ} (hε : IsUnitSignOn ε A) :
    ‖b.unsignedIndicatorSum A‖ ≤ 2 * C_q * ‖b.indicatorSum ε A‖ :=
  b.indicatorSum_const_one A ▸
    h.norm_indicatorSum_le_two_mul_of_real (isUnitSign_const_one.isUnitSignOn A) hε

end RealUL

section GeneralUL

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Upper UL bound over `𝕜 ∈ {ℝ, ℂ}`**: `‖∑ n ∈ A, a n • b n‖ ≤ 4 * C_q * M * ‖1_A‖`. -/
theorem IsQuasiGreedyProjWith.norm_sum_le_four_mul {b : BiorthogonalBasis 𝕜 X} {C_q : ℝ}
    (h : b.IsQuasiGreedyProjWith C_q) {A : Finset ℕ} {a : ℕ → 𝕜} {M : ℝ}
    (ha : ∀ n ∈ A, ‖a n‖ ≤ M) :
    ‖∑ n ∈ A, a n • b n‖ ≤ 4 * C_q * M * ‖b.unsignedIndicatorSum A‖ :=
  norm_sum_le_of_unit_bound h (fun A d hd hF ↦ norm_sum_smul_le_four_mul A (fun n ↦ b n) d hd hF)
    ha

/-- **Sign-equivalence (general unit signs) over `𝕜 ∈ {ℝ, ℂ}`**:
`‖1_{ε A}‖ ≤ 4 * C_q * ‖1_{δ A}‖`. -/
theorem IsQuasiGreedyProjWith.norm_indicatorSum_le_four_mul
    {b : BiorthogonalBasis 𝕜 X} {C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    {A : Finset ℕ} {ε δ : ℕ → 𝕜} (hε : IsUnitSignOn ε A) (hδ : IsUnitSignOn δ A) :
    ‖b.indicatorSum ε A‖ ≤ 4 * C_q * ‖b.indicatorSum δ A‖ :=
  norm_indicatorSum_le_of_unit_bound h hε hδ fun d hd hF ↦
    norm_sum_smul_le_four_mul A (fun n ↦ δ n • b n) d hd hF

/-- **Sign-equivalence (unsigned-to-signed) over `𝕜 ∈ {ℝ, ℂ}`**:
`‖1_A‖ ≤ 4 * C_q * ‖1_{ε A}‖`. -/
theorem IsQuasiGreedyProjWith.norm_unsigned_le_four_mul_indicatorSum
    {b : BiorthogonalBasis 𝕜 X} {C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    {A : Finset ℕ} {ε : ℕ → 𝕜} (hε : IsUnitSignOn ε A) :
    ‖b.unsignedIndicatorSum A‖ ≤ 4 * C_q * ‖b.indicatorSum ε A‖ :=
  b.indicatorSum_const_one A ▸
    h.norm_indicatorSum_le_four_mul (isUnitSign_const_one.isUnitSignOn A) hε

private lemma mul_norm_unsigned_le_of_sign_equiv
    {b : BiorthogonalBasis 𝕜 X} {K₀ C_q C_ℓ : ℝ} (hK₀ : 0 ≤ K₀) (hCq : 0 ≤ C_q)
    (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ)
    (hsign : ∀ (A : Finset ℕ) (ε : ℕ → 𝕜), IsUnitSignOn ε A →
      ‖b.unsignedIndicatorSum A‖ ≤ K₀ * C_q * ‖b.indicatorSum ε A‖)
    {A : Finset ℕ} {a : ℕ → 𝕜} {m : ℝ} (hm : ∀ n ∈ A, m ≤ ‖a n‖) :
    m * ‖b.unsignedIndicatorSum A‖ ≤ K₀ * C_q * C_ℓ * ‖∑ n ∈ A, a n • b n‖ := by
  classical
  rcases le_or_gt m 0 with hm0 | hmpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hm0 (norm_nonneg _)).trans
      (mul_nonneg (mul_nonneg (mul_nonneg hK₀ hCq) hℓ.1.le) (norm_nonneg _))
  · let x : X := ∑ n ∈ A, a n • b n; let ε : ℕ → 𝕜 := fun n ↦ unitSign (b.coord n x)
    have hε : IsUnitSignOn ε A := (isUnitSignOn_iff ε A).mpr fun n _ ↦ norm_unitSign _
    have hAg : b.IsGreedySet x A := (b.isGreedySet_iff x A).mpr fun n _ k hk ↦ by
      rw [b.coord_sum, ite_eq_right hk, norm_zero]; exact norm_nonneg _
    have hmx : ∀ n ∈ A, m ≤ ‖b.coord n x‖ := fun n hn ↦ by
      rw [b.coord_sum, ite_eq_left hn]; exact hm n hn
    have hproj : b.proj A x = x := b.proj_def A x ▸
      Finset.sum_congr rfl fun n hn ↦ by rw [b.coord_sum, ite_eq_left hn]
    have hT : b.levelTruncation m x A = (m : 𝕜) • b.indicatorSum ε A := by
      rw [b.levelTruncation_def, hproj, sub_self, add_zero]
    have hlow := hℓ.norm_levelTruncation_le_of_isGreedySet hmpos.le x hAg hmx
    rw [hT, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hmpos.le] at hlow
    calc m * ‖b.unsignedIndicatorSum A‖
        ≤ m * (K₀ * C_q * ‖b.indicatorSum ε A‖) :=
          mul_le_mul_of_nonneg_left (hsign A ε hε) hmpos.le
      _ = K₀ * C_q * (m * ‖b.indicatorSum ε A‖) := by ring
      _ ≤ K₀ * C_q * (C_ℓ * ‖x‖) := mul_le_mul_of_nonneg_left hlow (mul_nonneg hK₀ hCq)
      _ = K₀ * C_q * C_ℓ * ‖∑ n ∈ A, a n • b n‖ := by ring

/-- **Lower UL bound over `𝕜 ∈ {ℝ, ℂ}`**: if `‖a n‖ ≥ m` on `A`, then
`m * ‖1_A‖ ≤ 4 * C_q * C_ℓ * ‖∑ n ∈ A, a n • b n‖`. -/
theorem IsQuasiGreedyProjWith.mul_norm_unsigned_le_of_isSuppression
    {b : BiorthogonalBasis 𝕜 X} {C_q C_ℓ : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ) {A : Finset ℕ} {a : ℕ → 𝕜} {m : ℝ}
    (hm : ∀ n ∈ A, m ≤ ‖a n‖) :
    m * ‖b.unsignedIndicatorSum A‖ ≤ 4 * C_q * C_ℓ * ‖∑ n ∈ A, a n • b n‖ :=
  mul_norm_unsigned_le_of_sign_equiv (by norm_num) h.1.le hℓ
    (fun _ _ hε ↦ h.norm_unsigned_le_four_mul_indicatorSum hε) hm

/-- **Lower UL bound over `𝕜 ∈ {ℝ, ℂ}`** using `C_ℓ = 1 + C_q`. -/
theorem IsQuasiGreedyProjWith.mul_norm_unsigned_le_norm_sum
    {b : BiorthogonalBasis 𝕜 X} {C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    {A : Finset ℕ} {a : ℕ → 𝕜} {m : ℝ} (hm : ∀ n ∈ A, m ≤ ‖a n‖) :
    m * ‖b.unsignedIndicatorSum A‖ ≤ 4 * C_q * (1 + C_q) * ‖∑ n ∈ A, a n • b n‖ :=
  h.mul_norm_unsigned_le_of_isSuppression h.isSuppressionQuasiGreedyWith hm

end GeneralUL

section RealLowerUL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Lower UL bound over `ℝ`**: if `|a n| ≥ m` on `A`, then
`m * ‖1_A‖ ≤ 2 * C_q * C_ℓ * ‖∑ n ∈ A, a n • b n‖`. -/
theorem IsQuasiGreedyProjWith.mul_norm_unsigned_le_of_isSuppression_of_real
    {b : BiorthogonalBasis ℝ X} {C_q C_ℓ : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ) {A : Finset ℕ} {a : ℕ → ℝ} {m : ℝ}
    (hm : ∀ n ∈ A, m ≤ |a n|) :
    m * ‖b.unsignedIndicatorSum A‖ ≤ 2 * C_q * C_ℓ * ‖∑ n ∈ A, a n • b n‖ :=
  mul_norm_unsigned_le_of_sign_equiv zero_le_two h.1.le hℓ
    (fun _ _ hε ↦ h.norm_unsigned_le_two_mul_indicatorSum_of_real hε)
    (fun n hn ↦ by simpa [Real.norm_eq_abs] using hm n hn)

/-- **Lower UL bound over `ℝ`** using `C_ℓ = 1 + C_q`. -/
theorem IsQuasiGreedyProjWith.mul_norm_unsigned_le_norm_sum_of_real
    {b : BiorthogonalBasis ℝ X} {C_q : ℝ} (h : b.IsQuasiGreedyProjWith C_q)
    {A : Finset ℕ} {a : ℕ → ℝ} {m : ℝ} (hm : ∀ n ∈ A, m ≤ |a n|) :
    m * ‖b.unsignedIndicatorSum A‖ ≤ 2 * C_q * (1 + C_q) * ‖∑ n ∈ A, a n • b n‖ :=
  h.mul_norm_unsigned_le_of_isSuppression_of_real h.isSuppressionQuasiGreedyWith hm

end RealLowerUL

section EnlargedQuasiGreedy

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

/-- **Enlarged quasi-greediness**: if for some `λ ≥ 1` and `C > 0` every greedy set `Λ` of `x`
of cardinality `⌈λ * m⌉₊` satisfies `‖x - P_Λ x‖ ≤ C * ‖x‖`, then `b` is suppression
quasi-greedy. -/
theorem isSuppressionQuasiGreedy_of_enlarged_ceilMul {lam C : ℝ} (hlam : 1 ≤ lam) (hC : 0 < C)
    (h : ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
      Λ.card = Nat.ceil (lam * m) → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * ‖x‖) :
    b.IsSuppressionQuasiGreedy := by
  classical
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 ≤ c₂ := (hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)).le
  refine ⟨C + lam * c₂ ^ 2, by positivity, fun x A hA ↦ ?_⟩
  let m : ℕ := A.card
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun n ↦ Nat.ceil (lam * n) ≤ m)
  have hSne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by simp⟩⟩
  let n₀ : ℕ := S.max' hSne; have hn₀_mem : n₀ ∈ S := Finset.max'_mem S hSne
  have hk_le : Nat.ceil (lam * n₀) ≤ m := (Finset.mem_filter.mp hn₀_mem).2
  have hn₀_le_m : n₀ ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn₀_mem).1)
  have hm_lt_succ : m < Nat.ceil (lam * ((n₀ + 1 : ℕ) : ℝ)) := by
    by_cases hlt : n₀ + 1 < m + 1
    · have hnot : n₀ + 1 ∉ S := fun hmem ↦ by
        have := Finset.le_max' S (n₀ + 1) hmem; omega
      rw [Finset.mem_filter, Finset.mem_range] at hnot; exact lt_of_not_ge fun hle ↦ hnot ⟨hlt, hle⟩
    · have heq : n₀ = m := by omega
      rw [heq]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ lam * ((m + 1 : ℕ) : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) hlam
      have hceil : m + 1 ≤ Nat.ceil (lam * ((m + 1 : ℕ) : ℝ)) :=
        Nat.cast_le.mp (hm1.trans (Nat.le_ceil _))
      omega
  obtain ⟨B, hBA, hBc, hBg⟩ := b.exists_greedy_subset_card hA hk_le
  have hm_lt_real : (m : ℝ) < lam * ((n₀ : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_ceil.mp hm_lt_succ
  have hk_ge_real : lam * (n₀ : ℝ) ≤ (B.card : ℝ) := hBc ▸ Nat.le_ceil _
  have hcard_diff : ((A \ B).card : ℝ) ≤ lam := by
    rw [Finset.card_sdiff_of_subset hBA, Nat.cast_sub (hBc ▸ hk_le)]; linarith
  have hdiff_bound : ‖b.proj (A \ B) x‖ ≤ lam * c₂ ^ 2 * ‖x‖ := by
    rw [b.proj_def]
    calc ‖∑ n ∈ A \ B, b.coord n x • b n‖ ≤ ∑ n ∈ A \ B, ‖b.coord n x • b n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ A \ B, c₂ ^ 2 * ‖x‖ := Finset.sum_le_sum fun n _ ↦ by
          rw [norm_smul]
          have h1 := ((b.coord n).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hcn n).2 (norm_nonneg x))
          calc ‖b.coord n x‖ * ‖b n‖ ≤ (c₂ * ‖x‖) * c₂ :=
                mul_le_mul h1 (hbn n).2 (norm_nonneg _) (mul_nonneg hc₂ (norm_nonneg x))
            _ = c₂ ^ 2 * ‖x‖ := by ring
      _ = ((A \ B).card : ℝ) * (c₂ ^ 2 * ‖x‖) := by simp
      _ ≤ lam * c₂ ^ 2 * ‖x‖ :=
          (mul_le_mul_of_nonneg_right hcard_diff
            (mul_nonneg (sq_nonneg c₂) (norm_nonneg x))).trans_eq (by ring)
  rw [show x - b.proj A x = (x - b.proj B x) - b.proj (A \ B) x by
    rw [← b.proj_sub_proj hBA x]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (h x n₀ B hBc hBg) hdiff_bound).trans_eq (by ring))

end EnlargedQuasiGreedy

end ULProperty

end BiorthogonalBasis

end GreedyBasis

/-! ### Section 5: Concrete witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- The canonical unit coordinate basis of `C₀(ℕ, ℝ)` as a `GreedyBasis.BiorthogonalBasis`. -/
noncomputable def biorthogonalBasis : GreedyBasis.BiorthogonalBasis ℝ C₀(ℕ, ℝ) :=
  markushevichBasis.toBiorthogonalBasis

@[simp, grind =] theorem biorthogonalBasis_apply (n : ℕ) :
    biorthogonalBasis n = single n (1 : ℝ) := by simp [biorthogonalBasis, markushevichBasis_apply]

@[simp, grind =] theorem biorthogonalBasis_coord (n : ℕ) :
    biorthogonalBasis.coord n = evalCLM ℝ n := by simp [biorthogonalBasis, markushevichBasis_coord]

theorem biorthogonalBasis_proj_apply (A : Finset ℕ) (x : C₀(ℕ, ℝ)) (i : ℕ) :
    biorthogonalBasis.proj A x i = if i ∈ A then x i else 0 := by
  have heq : biorthogonalBasis.proj A x = markushevichBasis.proj A x := by
    rw [GreedyBasis.BiorthogonalBasis.proj_def, GreedyBasis.MarkushevichBasis.proj_def]
    simp [biorthogonalBasis]
  rw [heq, markushevichBasis_proj_apply]

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is `1`-unconditional. -/
theorem biorthogonalBasis_isUnconditionalWith_one : biorthogonalBasis.IsUnconditionalWith 1 := by
  refine ⟨one_pos, fun A x ↦ ?_⟩; rw [one_mul]
  refine (norm_le (norm_nonneg x)).2 fun i ↦ ?_; rw [biorthogonalBasis_proj_apply]
  split_ifs; · exact norm_coe_le_norm x i
  · simp

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is projection `1`-quasi-greedy. -/
theorem biorthogonalBasis_isQuasiGreedyProjWith_one : biorthogonalBasis.IsQuasiGreedyProjWith 1 :=
  biorthogonalBasis_isUnconditionalWith_one.isQuasiGreedyProjWith

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is suppression
`1`-quasi-greedy. -/
theorem biorthogonalBasis_isSuppressionQuasiGreedyWith_one :
    biorthogonalBasis.IsSuppressionQuasiGreedyWith 1 := by
  refine ⟨one_pos, fun x A _ ↦ ?_⟩; rw [one_mul]
  refine (norm_le (norm_nonneg x)).2 fun i ↦ ?_
  change ‖x i - biorthogonalBasis.proj A x i‖ ≤ ‖x‖
  rw [biorthogonalBasis_proj_apply]; split_ifs
  · simp
  · simpa only [sub_zero] using norm_coe_le_norm x i

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is not projection
`(1 / 2)`-quasi-greedy. -/
theorem not_biorthogonalBasis_isQuasiGreedyProjWith_half :
    ¬ biorthogonalBasis.IsQuasiGreedyProjWith (1 / 2) := fun h ↦ by linarith [h.one_le]

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is not suppression
`(1 / 2)`-quasi-greedy. -/
theorem not_biorthogonalBasis_isSuppressionQuasiGreedyWith_half :
    ¬ biorthogonalBasis.IsSuppressionQuasiGreedyWith (1 / 2) := fun h ↦ by linarith [h.one_le]

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is not `(1 / 2)`-unconditional. -/
theorem not_biorthogonalBasis_isUnconditionalWith_half :
    ¬ biorthogonalBasis.IsUnconditionalWith (1 / 2) := fun h ↦ by
  linarith [h.isSchauderWith.one_le]

end ZeroAtInftyContinuousMap
