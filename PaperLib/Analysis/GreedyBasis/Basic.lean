module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

/-!
# Markushevich Bases, Greedy Sets, Approximation Errors, and Democracy Functions

Foundations of greedy approximation theory for semi-normalized Markushevich bases in quasi-normed
spaces over `𝕜 ∈ {ℝ, ℂ}` (`0`-indexed `ℕ`), reusing `NormedSpace.IsQuasiNormedSpace`,
`NormedSpace.IsPSubadditiveNorm`, `SchauderBasis`, and `UnconditionalSchauderBasis`.

## Main declarations

- `GreedyBasis.MarkushevichBasis`, `GreedyBasis.dualQuasiNorm`,
  `GreedyBasis.MarkushevichBasis.tendsto_coord_zero`,
  `GreedyBasis.MarkushevichBasis.dualQuasiNorm_coord_bounds`,
  `SchauderBasis.toMarkushevichBasis`, `UnconditionalSchauderBasis.toMarkushevichBasis`
- `GreedyBasis.FinsetLt`, `GreedyBasis.IsUnitSignOn`, `GreedyBasis.IsUnitSign`,
  `GreedyBasis.MarkushevichBasis.proj`, `GreedyBasis.MarkushevichBasis.projCLM`,
  `GreedyBasis.MarkushevichBasis.partialSum`, `GreedyBasis.MarkushevichBasis.indicatorSum`,
  `GreedyBasis.MarkushevichBasis.unsignedIndicatorSum`, `GreedyBasis.MarkushevichBasis.support`,
  `GreedyBasis.MarkushevichBasis.IsSchauderWith`, `GreedyBasis.MarkushevichBasis.IsSchauder`,
  `GreedyBasis.MarkushevichBasis.IsUnconditionalWith`,
  `GreedyBasis.MarkushevichBasis.IsUnconditional`
- `GreedyBasis.MarkushevichBasis.IsGreedySet`, `GreedyBasis.MarkushevichBasis.IsGreedyOrdering`,
  `GreedyBasis.MarkushevichBasis.exists_isGreedySet_card`,
  `GreedyBasis.MarkushevichBasis.isGreedySet_iff_exists_isGreedyOrdering`,
  `GreedyBasis.MarkushevichBasis.distToSpan`, `GreedyBasis.MarkushevichBasis.sigmaError`,
  `GreedyBasis.MarkushevichBasis.gammaError`, `GreedyBasis.MarkushevichBasis.thetaError`,
  `GreedyBasis.MarkushevichBasis.betaError`
- `GreedyBasis.MarkushevichBasis.IsGreedyWith`, `GreedyBasis.MarkushevichBasis.IsSemiGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsPartiallyGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsSuperDemocraticWith`,
  `GreedyBasis.MarkushevichBasis.IsDemocraticWith`,
  `GreedyBasis.MarkushevichBasis.IsSuperConservativeWith`,
  `GreedyBasis.MarkushevichBasis.IsConservativeWith`
- `GreedyBasis.MarkushevichBasis.rightDemocracy`,
  `GreedyBasis.MarkushevichBasis.exactRightDemocracy`,
  `GreedyBasis.MarkushevichBasis.leftDemocracy`,
  `GreedyBasis.MarkushevichBasis.exactLeftDemocracy`,
  `GreedyBasis.MarkushevichBasis.leftRestrictedDemocracy`,
  `GreedyBasis.MarkushevichBasis.rightRestrictedDemocracy`,
  `GreedyBasis.MarkushevichBasis.unsignedLeftRestrictedDemocracy`,
  `GreedyBasis.MarkushevichBasis.isSuperDemocratic_iff_bddAbove_ratio`,
  `GreedyBasis.MarkushevichBasis.card_eq_superConservative_iff_bddAbove_restricted_ratio`,
  `GreedyBasis.MarkushevichBasis.IsSchauder.isSuperConservative_iff`,
  `GreedyBasis.MarkushevichBasis.IsSchauder.isSuperConservative_iff_card_eq`
- `ZeroAtInftyContinuousMap.markushevichBasis`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isUnconditionalWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isSchauderWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isSuperDemocraticWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isGreedyWith_one`
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis

/-! ### Section 1: Semi-normalized Markushevich bases, dual quasi-norm, and sign/order predicates -/

/-- A semi-normalized Markushevich basis `(basis, coord)` of a quasi-normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` indexed by `ℕ`. -/
@[ext]
structure MarkushevichBasis (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [UniformSpace X] [Bornology X] where
  /-- The sequence of basis vectors. -/
  basis : ℕ → X
  /-- The sequence of continuous biorthogonal coordinate functionals. -/
  coord : ℕ → (X →L[𝕜] 𝕜)
  /-- Biorthogonality: `coord i (basis j) = δ_{i,j}`. -/
  biorthogonal : ∀ i j : ℕ, coord i (basis j) = if i = j then 1 else 0
  /-- The linear span of the basis vectors is dense in `X`. -/
  dense_span : Dense (Submodule.span 𝕜 (Set.range basis) : Set X)
  /-- The coordinate functionals separate points of `X`. -/
  total : ∀ x : X, (∀ n : ℕ, coord n x = 0) → x = 0
  /-- Semi-normalization: `0 < c₁ ≤ ‖basis n‖ ≤ c₂` and `‖coord n x‖ ≤ c₂ * ‖x‖`. -/
  seminormalized : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧
    (∀ n : ℕ, c₁ ≤ ‖basis n‖ ∧ ‖basis n‖ ≤ c₂) ∧
    (∀ (n : ℕ) (x : X), ‖coord n x‖ ≤ c₂ * ‖x‖)

/-- Coercion from a `MarkushevichBasis` to its underlying sequence of basis vectors. -/
instance instCoeFunMarkushevichBasis {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] :
    CoeFun (MarkushevichBasis 𝕜 X) (fun _ ↦ ℕ → X) where
  coe b := b.basis

attribute [coe] MarkushevichBasis.basis

/-- The dual quasi-norm `‖f‖_* = sup {‖f x‖ : ‖x‖ ≤ 1}` of `f : X →L[𝕜] 𝕜`. -/
noncomputable def dualQuasiNorm {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] (f : X →L[𝕜] 𝕜) : ℝ :=
  sSup {r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ r = ‖f x‖}

theorem dualQuasiNorm_def {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] (f : X →L[𝕜] 𝕜) :
    dualQuasiNorm f = sSup {r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ r = ‖f x‖} := (rfl)

/-- Strict ordering `A < B` on finite subsets of `ℕ`: `∀ a ∈ A, ∀ b ∈ B, a < b`. -/
def FinsetLt (A B : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

theorem finsetLt_def (A B : Finset ℕ) : FinsetLt A B ↔ ∀ a ∈ A, ∀ b ∈ B, a < b := Iff.rfl

@[simp, grind =] theorem finsetLt_iff (A B : Finset ℕ) :
    FinsetLt A B ↔ ∀ a ∈ A, ∀ b ∈ B, a < b := Iff.rfl

/-- Predicate asserting that `ε : ℕ → 𝕜` has unit modulus on all indices in `A`. -/
def IsUnitSignOn {𝕜 : Type*} [Norm 𝕜] (ε : ℕ → 𝕜) (A : Finset ℕ) : Prop := ∀ n ∈ A, ‖ε n‖ = 1

@[simp, grind =] theorem isUnitSignOn_iff {𝕜 : Type*} [Norm 𝕜] (ε : ℕ → 𝕜) (A : Finset ℕ) :
    IsUnitSignOn ε A ↔ ∀ n ∈ A, ‖ε n‖ = 1 := Iff.rfl

/-- Predicate asserting that `ε : ℕ → 𝕜` has unit modulus at every `n : ℕ`. -/
def IsUnitSign {𝕜 : Type*} [Norm 𝕜] (ε : ℕ → 𝕜) : Prop := ∀ n : ℕ, ‖ε n‖ = 1

@[simp, grind =] theorem isUnitSign_iff {𝕜 : Type*} [Norm 𝕜] (ε : ℕ → 𝕜) :
    IsUnitSign ε ↔ ∀ n : ℕ, ‖ε n‖ = 1 := Iff.rfl

theorem IsUnitSign.isUnitSignOn {𝕜 : Type*} [Norm 𝕜] {ε : ℕ → 𝕜} (hε : IsUnitSign ε)
    (A : Finset ℕ) : IsUnitSignOn ε A := fun n _ ↦ hε n

theorem isUnitSign_const_one {𝕜 : Type*} [NormedField 𝕜] :
    IsUnitSign (fun _ : ℕ ↦ (1 : 𝕜)) := fun _ ↦ norm_one

namespace MarkushevichBasis

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

/-! ### Section 2: Biorthogonality, coordinate decay, projections, Schauder/unconditional bases -/

@[simp, grind =] theorem biorthogonal_self (n : ℕ) : b.coord n (b n) = 1 := by
  simpa using b.biorthogonal n n

@[simp] theorem biorthogonal_ne {i j : ℕ} (h : i ≠ j) : b.coord i (b j) = 0 := by
  simpa [h] using b.biorthogonal i j

@[simp 1100] theorem coord_sum (c : ℕ → 𝕜) (A : Finset ℕ) (i : ℕ) :
    b.coord i (∑ n ∈ A, c n • b n) = if i ∈ A then c i else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, b.biorthogonal, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- Every basis vector of a Markushevich basis is nonzero. -/
theorem basis_ne_zero (n : ℕ) : b n ≠ 0 := fun h ↦ by
  have h1 := b.biorthogonal_self n; rw [h, map_zero] at h1; exact zero_ne_one h1

/-- Every basis vector of a semi-normalized Markushevich basis has strictly positive quasi-norm. -/
theorem norm_basis_pos (n : ℕ) : 0 < ‖b n‖ := by
  obtain ⟨c₁, _, hc₁, hbn, _⟩ := b.seminormalized; exact hc₁.trans_le (hbn n).1

private lemma exists_span_approx {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (x : X) {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℕ →₀ 𝕜, ‖(f.sum fun i a ↦ a • b i) - x‖ < δ := by
  have hmem : x ∈ closure (Submodule.span 𝕜 (Set.range b) : Set X) := b.dense_span x
  rw [mem_closure_iff_nhds_basis (hX.nhds_hasBasis x)] at hmem
  obtain ⟨y, hy_span, hy_dist⟩ := hmem δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨f, rfl⟩ := hy_span; exact ⟨f, hy_dist⟩

/-- Coordinate functionals of a semi-normalized Markushevich basis tend to `0` pointwise. -/
theorem tendsto_coord_zero {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (x : X) :
    Tendsto (fun n ↦ b.coord n x) atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨f, hf⟩ := b.exists_span_approx hX x (div_pos hε hc₂)
  refine ⟨f.support.sup id + 1, fun n hn ↦ ?_⟩
  have hyn : b.coord n (f.sum fun i a ↦ a • b i) = 0 := by
    rw [Finsupp.sum, b.coord_sum]
    have hnot : n ∉ f.support := fun h ↦ by
      have hle : n ≤ f.support.sup id := Finset.le_sup (f := id) h; omega
    simp [hnot]
  rw [dist_zero_right, show b.coord n x = b.coord n (x - f.sum fun i a ↦ a • b i) by
    rw [map_sub, hyn, sub_zero]]
  have hlt : ‖x - f.sum fun i a ↦ a • b i‖ < ε / c₂ := by rwa [← neg_sub, hX.norm_neg]
  calc ‖b.coord n (x - f.sum fun i a ↦ a • b i)‖ ≤ c₂ * ‖x - f.sum fun i a ↦ a • b i‖ := hcn n _
    _ < c₂ * (ε / c₂) := mul_lt_mul_of_pos_left hlt hc₂
    _ = ε := mul_div_cancel₀ ε hc₂.ne'

/-- Two-sided dual quasi-norm bounds: `1 / c₂ ≤ dualQuasiNorm (b.coord n) ≤ c₂`. -/
theorem dualQuasiNorm_coord_bounds {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hbn : ∀ n : ℕ, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂)
    (hcn : ∀ (n : ℕ) (x : X), ‖b.coord n x‖ ≤ c₂ * ‖x‖) (n : ℕ) :
    1 / c₂ ≤ dualQuasiNorm (b.coord n) ∧ dualQuasiNorm (b.coord n) ≤ c₂ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  have hpos : 0 < ‖b n‖ := hc₁.trans_le (hbn n).1
  have hbdd : BddAbove {r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ r = ‖b.coord n x‖} :=
    ⟨c₂, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (hcn n x).trans (by nlinarith)⟩
  have hne : {r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ r = ‖b.coord n x‖}.Nonempty :=
    ⟨0, 0, by rw [hX.norm_zero]; exact zero_le_one, by simp⟩
  refine ⟨?_, csSup_le hne fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (hcn n x).trans (by nlinarith)⟩
  let u : X := ((‖b n‖ : 𝕜))⁻¹ • b n
  have hu : ‖u‖ ≤ 1 := by
    rw [hX.norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hval : ‖b.coord n u‖ = 1 / ‖b n‖ := by
    rw [map_smul, norm_smul, b.biorthogonal_self, norm_one, mul_one, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hpos, one_div]
  exact (one_div_le_one_div_of_le hpos (hbn n).2).trans (le_csSup hbdd ⟨u, hu, hval.symm⟩)

/-- Coordinate projection `P_A(x) = ∑ n ∈ A, coord n x • b n`. -/
def proj (A : Finset ℕ) (x : X) : X := ∑ n ∈ A, b.coord n x • b n

theorem proj_def (A : Finset ℕ) (x : X) : b.proj A x = ∑ n ∈ A, b.coord n x • b n := (rfl)

@[simp, grind =] theorem proj_empty (x : X) : b.proj ∅ x = 0 := by simp [proj_def]

@[simp, grind =] theorem proj_add (A : Finset ℕ) (x y : X) :
    b.proj A (x + y) = b.proj A x + b.proj A y := by
  simp [proj_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem proj_sub (A : Finset ℕ) (x y : X) :
    b.proj A (x - y) = b.proj A x - b.proj A y := by
  simp [proj_def, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =] theorem proj_smul (A : Finset ℕ) (c : 𝕜) (x : X) :
    b.proj A (c • x) = c • b.proj A x := by simp [proj_def, Finset.smul_sum, smul_smul]

/-- Coordinate projection `P_A` bundled as a continuous linear map `X →L[𝕜] X`. -/
def projCLM [ContinuousAdd X] [ContinuousSMul 𝕜 X] (A : Finset ℕ) : X →L[𝕜] X :=
  ∑ n ∈ A, (b.coord n).smulRight (b n)

@[simp, grind =] theorem projCLM_apply [ContinuousAdd X] [ContinuousSMul 𝕜 X] (A : Finset ℕ)
    (x : X) : b.projCLM A x = b.proj A x := by
  simp [projCLM, proj_def, ContinuousLinearMap.smulRight_apply]

/-- The `m`-th partial sum `S_m(x) = P_{range m}(x)`. -/
def partialSum (m : ℕ) (x : X) : X := b.proj (Finset.range m) x

theorem partialSum_def (m : ℕ) (x : X) :
    b.partialSum m x = ∑ n ∈ Finset.range m, b.coord n x • b n := (rfl)

@[simp, grind =] theorem partialSum_zero (x : X) : b.partialSum 0 x = 0 := by simp [partialSum_def]

/-- Signed indicator sum `1_{ε A} = ∑ n ∈ A, ε n • b n`. -/
def indicatorSum (ε : ℕ → 𝕜) (A : Finset ℕ) : X := ∑ n ∈ A, ε n • b n

theorem indicatorSum_def (ε : ℕ → 𝕜) (A : Finset ℕ) :
    b.indicatorSum ε A = ∑ n ∈ A, ε n • b n := (rfl)

@[simp, grind =] theorem indicatorSum_empty (ε : ℕ → 𝕜) : b.indicatorSum ε ∅ = 0 := by
  simp [indicatorSum_def]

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

/-- Coordinate support `supp(x) = {n : ℕ | coord n x ≠ 0}`. -/
def support (x : X) : Set ℕ := {n : ℕ | b.coord n x ≠ 0}

@[simp, grind =] theorem mem_support {x : X} {n : ℕ} : n ∈ b.support x ↔ b.coord n x ≠ 0 := Iff.rfl

/-- Block-difference identity: `S_{m₂}(x) - S_{m₁}(x) = P_{[m₁, m₂)}(x)` for `m₁ ≤ m₂`. -/
theorem partialSum_sub_partialSum {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : X) :
    b.partialSum m₂ x - b.partialSum m₁ x = b.proj (Finset.Ico m₁ m₂) x := by
  simp only [partialSum_def, proj_def]
  have hunion : Finset.range m₁ ∪ Finset.Ico m₁ m₂ = Finset.range m₂ := by
    ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m₁) (Finset.Ico m₁ m₂) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- `b` is a Schauder basis with basis constant at most `K_b`. -/
def IsSchauderWith (K_b : ℝ) : Prop := 0 < K_b ∧ ∀ (m : ℕ) (x : X), ‖b.partialSum m x‖ ≤ K_b * ‖x‖

@[simp, grind =] theorem isSchauderWith_iff (K_b : ℝ) :
    b.IsSchauderWith K_b ↔ 0 < K_b ∧ ∀ (m : ℕ) (x : X), ‖b.partialSum m x‖ ≤ K_b * ‖x‖ := Iff.rfl

/-- `b` is a Schauder basis. -/
def IsSchauder : Prop := ∃ K_b : ℝ, b.IsSchauderWith K_b

@[simp, grind =] theorem isSchauder_iff : b.IsSchauder ↔ ∃ K_b : ℝ, b.IsSchauderWith K_b := Iff.rfl

/-- `b` is an unconditional basis with suppression constant at most `K_u`. -/
def IsUnconditionalWith (K_u : ℝ) : Prop :=
  0 < K_u ∧ ∀ (A : Finset ℕ) (x : X), ‖b.proj A x‖ ≤ K_u * ‖x‖

@[simp, grind =] theorem isUnconditionalWith_iff (K_u : ℝ) :
    b.IsUnconditionalWith K_u ↔ 0 < K_u ∧ ∀ (A : Finset ℕ) (x : X), ‖b.proj A x‖ ≤ K_u * ‖x‖ :=
  Iff.rfl

/-- `b` is an unconditional basis. -/
def IsUnconditional : Prop := ∃ K_u : ℝ, b.IsUnconditionalWith K_u

@[simp, grind =] theorem isUnconditional_iff :
    b.IsUnconditional ↔ ∃ K_u : ℝ, b.IsUnconditionalWith K_u := Iff.rfl

/-- Every `K_u`-unconditional basis is `K_u`-Schauder. -/
theorem IsUnconditionalWith.isSchauderWith {b : MarkushevichBasis 𝕜 X} {K_u : ℝ}
    (h : b.IsUnconditionalWith K_u) : b.IsSchauderWith K_u :=
  ⟨h.1, fun m x ↦ h.2 (Finset.range m) x⟩

/-- Every unconditional basis is Schauder. -/
theorem IsUnconditional.isSchauder {b : MarkushevichBasis 𝕜 X} (h : b.IsUnconditional) :
    b.IsSchauder := let ⟨K_u, hK⟩ := h; ⟨K_u, hK.isSchauderWith⟩

/-- Any Schauder basis constant satisfies `1 ≤ K_b`. -/
theorem IsSchauderWith.one_le {b : MarkushevichBasis 𝕜 X} {K_b : ℝ}
    (h : b.IsSchauderWith K_b) : 1 ≤ K_b := by
  have h0 : b.partialSum 1 (b 0) = b 0 := by simp [partialSum_def, Finset.range_one]
  have hle := h.2 1 (b 0); rw [h0] at hle; have hpos := b.norm_basis_pos 0; nlinarith

/-- For a Schauder basis in a quasi-normed space, the partial sums `S_m(x)` converge to `x`. -/
theorem IsSchauderWith.tendsto_partialSum {b : MarkushevichBasis 𝕜 X} {K K_b : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hb : b.IsSchauderWith K_b) (x : X) :
    Tendsto (fun m ↦ b.partialSum m x) atTop (𝓝 x) := by
  rw [hX.tendsto_iff_norm_sub_tendsto, Metric.tendsto_atTop]; intro ε hε
  have hK : 0 < K := zero_lt_one.trans_le hX.one_le
  have hCpos : 0 < K * (1 + K_b) := mul_pos hK (by linarith [hb.1])
  obtain ⟨f, hf⟩ := b.exists_span_approx hX x (div_pos hε hCpos)
  refine ⟨f.support.sup id + 1, fun m hm ↦ ?_⟩
  have hym : b.partialSum m (f.sum fun i a ↦ a • b i) = f.sum fun i a ↦ a • b i := by
    rw [partialSum_def, Finsupp.sum]
    have hsub : f.support ⊆ Finset.range m := fun i hi ↦ by
      rw [Finset.mem_range]; have hle : i ≤ f.support.sup id := Finset.le_sup (f := id) hi; omega
    have h1 : ∀ n ∈ Finset.range m, b.coord n (∑ i ∈ f.support, f i • b i) • b n =
        if n ∈ f.support then f n • b n else 0 := fun n _ ↦ by rw [b.coord_sum]; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  have hdiff : b.partialSum m x - x =
      b.partialSum m (x - f.sum fun i a ↦ a • b i) + ((f.sum fun i a ↦ a • b i) - x) := by
    have hlin : b.partialSum m (x - f.sum fun i a ↦ a • b i) =
        b.partialSum m x - b.partialSum m (f.sum fun i a ↦ a • b i) := b.proj_sub _ _ _
    rw [hlin, hym]; abel
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hX.norm_nonneg _), hdiff]
  have hsymm : ‖x - f.sum fun i a ↦ a • b i‖ = ‖(f.sum fun i a ↦ a • b i) - x‖ := by
    rw [← neg_sub, hX.norm_neg]
  calc ‖b.partialSum m (x - f.sum fun i a ↦ a • b i) + ((f.sum fun i a ↦ a • b i) - x)‖
      ≤ K * (‖b.partialSum m (x - f.sum fun i a ↦ a • b i)‖ +
          ‖(f.sum fun i a ↦ a • b i) - x‖) := hX.norm_add_le _ _
    _ ≤ K * (K_b * ‖x - f.sum fun i a ↦ a • b i‖ + ‖(f.sum fun i a ↦ a • b i) - x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hb.2 m _) _) hK.le
    _ = K * (1 + K_b) * ‖(f.sum fun i a ↦ a • b i) - x‖ := by rw [hsymm]; ring
    _ < K * (1 + K_b) * (ε / (K * (1 + K_b))) := mul_lt_mul_of_pos_left hf hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- Tail norm estimate in a `p`-subadditive quasi-normed space for a `K_b`-Schauder basis:
`‖x - S_m(x)‖ ≤ (1 + K_b ^ p) ^ (1 / p) * ‖x‖`. -/
theorem IsSchauderWith.norm_sub_partialSum_le_of_isPSubadditiveNorm
    {b : MarkushevichBasis 𝕜 X} {K p K_b : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hb : b.IsSchauderWith K_b) (m : ℕ) (x : X) :
    ‖x - b.partialSum m x‖ ≤ (1 + K_b ^ p) ^ (1 / p) * ‖x‖ := by
  obtain ⟨hp0, _, hnn, hsub⟩ := (NormedSpace.isPSubadditiveNorm_iff X p).mp hp
  have h1 : ‖x - b.partialSum m x‖ ^ p ≤ ‖x‖ ^ p + ‖b.partialSum m x‖ ^ p := by
    rw [sub_eq_add_neg]; exact (hsub x (-b.partialSum m x)).trans_eq (by rw [hX.norm_neg])
  have h2 : ‖b.partialSum m x‖ ^ p ≤ K_b ^ p * ‖x‖ ^ p := by
    rw [← Real.mul_rpow hb.1.le (hnn x)]; exact Real.rpow_le_rpow (hnn _) (hb.2 m x) hp0.le
  have h1K : 0 ≤ 1 + K_b ^ p := add_nonneg zero_le_one (Real.rpow_nonneg hb.1.le p)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hnn _) p) (show ‖x - b.partialSum m x‖ ^ p ≤
    (1 + K_b ^ p) * ‖x‖ ^ p by linarith) (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (hnn _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow h1K (Real.rpow_nonneg (hnn x) p),
    ← Real.rpow_mul (hnn x), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

/-! ### Section 3: Greedy sets, greedy orderings, and approximation errors -/

/-- `A ⊆ ℕ` is a greedy set for `x` if `‖coord k x‖ ≤ ‖coord n x‖` for `n ∈ A`, `k ∉ A`. -/
def IsGreedySet (x : X) (A : Finset ℕ) : Prop := ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖

@[simp, grind =] theorem isGreedySet_iff (x : X) (A : Finset ℕ) :
    b.IsGreedySet x A ↔ ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖ := Iff.rfl

theorem isGreedySet_empty (x : X) : b.IsGreedySet x ∅ := fun _ h ↦ by simp at h

/-- `π : ℕ → ℕ` is a greedy ordering of `x` if `π` is injective, `supp(x) ⊆ range π`, and
`i ↦ ‖coord (π i) x‖` is antitone. -/
def IsGreedyOrdering (x : X) (π : ℕ → ℕ) : Prop :=
  Injective π ∧ b.support x ⊆ Set.range π ∧ ∀ i j : ℕ, i ≤ j → ‖b.coord (π j) x‖ ≤ ‖b.coord (π i) x‖

@[simp, grind =] theorem isGreedyOrdering_iff (x : X) (π : ℕ → ℕ) :
    b.IsGreedyOrdering x π ↔ Injective π ∧ b.support x ⊆ Set.range π ∧
      ∀ i j : ℕ, i ≤ j → ‖b.coord (π j) x‖ ≤ ‖b.coord (π i) x‖ := Iff.rfl

private lemma exists_max_outside_finset {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hlim : Tendsto f atTop (𝓝 0)) (A : Finset ℕ) : ∃ k ∉ A, ∀ j ∉ A, f j ≤ f k := by
  classical
  by_cases hall : ∀ j ∉ A, f j = 0
  · obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset A
    exact ⟨k, hk, fun j hj ↦ by rw [hall j hj, hall k hk]⟩
  · push Not at hall; obtain ⟨j₀, hj₀A, hj₀ne⟩ := hall
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (f j₀) (lt_of_le_of_ne (hf0 j₀) (Ne.symm hj₀ne))
    let C : Finset ℕ := (Finset.range (max N (j₀ + 1))) \ A
    have hj₀C : j₀ ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hj₀A⟩
    obtain ⟨k, hkC, hkmax⟩ := Finset.exists_max_image C f ⟨j₀, hj₀C⟩
    refine ⟨k, (Finset.mem_sdiff.mp hkC).2, fun j hjA ↦ ?_⟩
    by_cases hjM : j < max N (j₀ + 1)
    · exact hkmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjM, hjA⟩)
    · have hlt := hN j (by omega); rw [Real.dist_0_eq_abs, abs_of_nonneg (hf0 j)] at hlt
      exact hlt.le.trans (hkmax j₀ hj₀C)

/-- Every vector `x` in a quasi-normed space admits a greedy set of every cardinality `m`. -/
theorem exists_isGreedySet_card {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A := by
  classical
  have hlim : Tendsto (fun n ↦ ‖b.coord n x‖) atTop (𝓝 0) := by
    simpa using (b.tendsto_coord_zero hX x).norm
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

private lemma exists_sorted_list_of_finset (f : ℕ → ℝ) (A : Finset ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.length = A.card ∧ (∀ n, n ∈ L ↔ n ∈ A) ∧
      L.Pairwise (fun i j ↦ f j ≤ f i) := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hne : A.Nonempty
    · obtain ⟨m, hmA, hmmax⟩ := Finset.exists_max_image A f hne
      obtain ⟨L, hnodup, hlen, hmem, hpair⟩ := ih (A.erase m) (Finset.erase_ssubset hmA)
      refine ⟨m :: L, List.nodup_cons.mpr ⟨fun h ↦ (Finset.mem_erase.mp ((hmem m).mp h)).1 rfl,
        hnodup⟩, by simp [hlen, Finset.card_erase_of_mem hmA, Nat.sub_add_cancel
          (Finset.card_pos.mpr hne)], fun n ↦ by simp [hmem, Finset.mem_erase]; grind,
        List.pairwise_cons.mpr ⟨fun j hj ↦ hmmax j (Finset.mem_erase.mp ((hmem j).mp hj)).2,
          hpair⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨[], List.nodup_nil, rfl, fun _ ↦ by simp, List.Pairwise.nil⟩

private lemma exists_greedyOrdering_extending {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) :
    ∃ π : ℕ → ℕ, b.IsGreedyOrdering x π ∧ (Finset.range A.card).image π = A := by
  classical
  have hlim : Tendsto (fun n ↦ ‖b.coord n x‖) atTop (𝓝 0) := by
    simpa using (b.tendsto_coord_zero hX x).norm
  obtain ⟨L, hL_nodup, hL_len, hL_mem, hL_sorted⟩ :=
    exists_sorted_list_of_finset (fun n ↦ ‖b.coord n x‖) A
  let pickNext (S : Finset ℕ) : ℕ :=
    Classical.choose (exists_max_outside_finset (fun n ↦ norm_nonneg _) hlim S)
  have hpick_spec (S : Finset ℕ) :
      pickNext S ∉ S ∧ ∀ j ∉ S, ‖b.coord j x‖ ≤ ‖b.coord (pickNext S) x‖ :=
    Classical.choose_spec (exists_max_outside_finset (fun n ↦ norm_nonneg _) hlim S)
  let step : ℕ → Finset ℕ := Nat.rec A (fun _ S ↦ insert (pickNext S) S)
  let tail (t : ℕ) : ℕ := pickNext (step t)
  have hstep_mono : ∀ t₁ t₂, t₁ ≤ t₂ → step t₁ ⊆ step t₂ := fun t₁ t₂ hle ↦ by
    induction hle with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (Finset.subset_insert _ _)
  have htail_notMem : ∀ t, tail t ∉ step t := fun t ↦ (hpick_spec (step t)).1
  have htail_notMem_A : ∀ t, tail t ∉ A := fun t ht ↦
    htail_notMem t (hstep_mono 0 t (Nat.zero_le t) ht)
  have htail_inj : Injective tail := fun t₁ t₂ heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact htail_notMem t₂ (heq ▸ hstep_mono (t₁ + 1) t₂ hlt (Finset.mem_insert_self _ _))
    · exact htail_notMem t₁ (heq.symm ▸ hstep_mono (t₂ + 1) t₁ hgt (Finset.mem_insert_self _ _))
  have htail_anti : ∀ t₁ t₂, t₁ ≤ t₂ → ‖b.coord (tail t₂) x‖ ≤ ‖b.coord (tail t₁) x‖ :=
    fun t₁ t₂ hle ↦ (hpick_spec (step t₁)).2 (tail t₂)
      (fun h ↦ htail_notMem t₂ (hstep_mono t₁ t₂ hle h))
  let π : ℕ → ℕ := fun i ↦ if h : i < A.card then L[i]'(hL_len ▸ h) else tail (i - A.card)
  refine ⟨π, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij; by_cases hi : i < A.card <;> by_cases hj : j < A.card
    · simp only [π, hi, hj, ↓reduceDIte] at hij; exact (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    · simp only [π, hi, hj, ↓reduceDIte] at hij
      exact False.elim (htail_notMem_A (j - A.card) (hij ▸ (hL_mem _).mp (List.getElem_mem _)))
    · simp only [π, hi, hj, ↓reduceDIte] at hij
      exact False.elim (htail_notMem_A (i - A.card) (hij.symm ▸ (hL_mem _).mp (List.getElem_mem _)))
    · simp only [π, hi, hj, ↓reduceDIte] at hij; have := htail_inj hij; omega
  · intro k hk; by_cases hkA : k ∈ A
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem k).mpr hkA)
      exact ⟨i, by simp [π, hL_len ▸ hi]⟩
    · rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim ‖b.coord k x‖ (norm_pos_iff.mpr hk); by_contra hnot
      have hk_not_step : ∀ t, k ∉ step t := fun t ↦ by
        induction t with
        | zero => exact hkA
        | succ t ih =>
          intro hmem; rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hnot ⟨A.card + t, by simp [π, tail, step]⟩
          · exact ih hmem'
      have htail_lt : ∀ t, tail t < N := fun t ↦ by
        by_contra hge; have hlt := hN (tail t) (by omega)
        rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hlt
        linarith [(hpick_spec (step t)).2 k (hk_not_step t)]
      have hcard_le : (Finset.range (N + 1)).card ≤ (Finset.range N).card := by
        calc (Finset.range (N + 1)).card = ((Finset.range (N + 1)).image tail).card :=
              (Finset.card_image_of_injective _ htail_inj).symm
          _ ≤ (Finset.range N).card := Finset.card_le_card fun y hy ↦ by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_range.mpr (htail_lt t)
      simp at hcard_le
  · intro i j hij; by_cases hi : i < A.card <;> by_cases hj : j < A.card
    · simp only [π, hi, hj, ↓reduceDIte]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted i j (hL_len ▸ hi) (hL_len ▸ hj) hlt
    · simp only [π, hi, hj, ↓reduceDIte]
      exact hA _ ((hL_mem _).mp (List.getElem_mem _)) _ (htail_notMem_A _)
    · omega
    · simp only [π, hi, hj, ↓reduceDIte]; exact htail_anti (i - A.card) (j - A.card) (by omega)
  · ext k; simp only [Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨i, hi, rfl⟩; simp only [π, hi, ↓reduceDIte]; exact (hL_mem _).mp (List.getElem_mem _)
    · intro hkA; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem k).mpr hkA)
      exact ⟨i, hL_len ▸ hi, by simp [π, hL_len ▸ hi]⟩

/-- A finite set `A` of cardinality `m` is a greedy set of `x` iff it is the initial segment
`(Finset.range m).image π` of some greedy ordering `π` of `x`. -/
theorem isGreedySet_iff_exists_isGreedyOrdering {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (x : X) (m : ℕ) (A : Finset ℕ) :
    (A.card = m ∧ b.IsGreedySet x A) ↔
      ∃ π : ℕ → ℕ, b.IsGreedyOrdering x π ∧ (Finset.range m).image π = A := by
  refine ⟨fun ⟨hcard, hA⟩ ↦ hcard ▸ b.exists_greedyOrdering_extending hX x hA, ?_⟩
  rintro ⟨π, ⟨hinj, hsupp, hanti⟩, rfl⟩
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_range], fun n hn k hk ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn; rw [Finset.mem_range] at hi
  by_cases hkz : b.coord k x = 0
  · simp [hkz]
  · obtain ⟨j, rfl⟩ := hsupp hkz
    have hjm : m ≤ j := by
      by_contra hlt; exact hk (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    exact hanti i j (by omega)

/-- Distance from `x` to the finite span of `{b n : n ∈ A}`. -/
noncomputable def distToSpan (A : Finset ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ c : ℕ → 𝕜, r = ‖x - ∑ n ∈ A, c n • b n‖}

theorem distToSpan_def (A : Finset ℕ) (x : X) :
    b.distToSpan A x = sInf {r : ℝ | ∃ c : ℕ → 𝕜, r = ‖x - ∑ n ∈ A, c n • b n‖} := (rfl)

/-- Best `m`-term approximation error `σ_m(x)`. -/
noncomputable def sigmaError (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (c : ℕ → 𝕜), A.card = m ∧ r = ‖x - ∑ n ∈ A, c n • b n‖}

theorem sigmaError_def (m : ℕ) (x : X) : b.sigmaError m x =
    sInf {r : ℝ | ∃ (A : Finset ℕ) (c : ℕ → 𝕜), A.card = m ∧ r = ‖x - ∑ n ∈ A, c n • b n‖} := (rfl)

/-- The `m`-th greedy error `γ_m(x) = sup_{A greedy, |A|=m} ‖x - P_A x‖`. -/
noncomputable def gammaError (m : ℕ) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = ‖x - b.proj A x‖}

theorem gammaError_def (m : ℕ) (x : X) : b.gammaError m x =
    sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = ‖x - b.proj A x‖} := (rfl)

/-- The `m`-th Chebyshev-greedy error `ϑ_m(x) = sup_{A greedy, |A|=m} dist(x, span A)`. -/
noncomputable def thetaError (m : ℕ) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = b.distToSpan A x}

theorem thetaError_def (m : ℕ) (x : X) : b.thetaError m x =
    sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = b.distToSpan A x} := (rfl)

/-- The `m`-th partial-sum error `β_m(x) = ‖x - S_m(x)‖`. -/
def betaError (m : ℕ) (x : X) : ℝ := ‖x - b.partialSum m x‖

theorem betaError_def (m : ℕ) (x : X) : b.betaError m x = ‖x - b.partialSum m x‖ := (rfl)

private lemma norm_finset_sum_le_pow {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {ι : Type*} (s : Finset ι) (f : ι → X) : ‖∑ i ∈ s, f i‖ ≤ K ^ s.card * ∑ i ∈ s, ‖f i‖ := by
  classical
  have hK1 : 1 ≤ K := hX.one_le
  induction s using Finset.induction_on with
  | empty => simp [hX.norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_succ]
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    calc ‖f a + ∑ i ∈ s, f i‖ ≤ K * (‖f a‖ + ‖∑ i ∈ s, f i‖) := hX.norm_add_le _ _
      _ ≤ K * (K ^ s.card * ‖f a‖ + K ^ s.card * ∑ i ∈ s, ‖f i‖) := by
          gcongr; exact le_mul_of_one_le_left (hX.norm_nonneg _) (one_le_pow₀ hK1)
      _ = K ^ s.card * K * (‖f a‖ + ∑ i ∈ s, ‖f i‖) := by ring

/-- The set defining `gammaError m x` is bounded above in any quasi-normed space. -/
theorem bddAbove_gammaError_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) :
    BddAbove {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = ‖x - b.proj A x‖} := by
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 ≤ c₂ := (hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)).le
  have hK0 : 0 ≤ K := zero_le_one.trans hX.one_le
  refine ⟨K * (‖x‖ + K ^ m * (m * (c₂ * ‖x‖ * c₂))), ?_⟩
  rintro _ ⟨A, hcard, _, rfl⟩
  have hproj : ‖b.proj A x‖ ≤ K ^ m * (m * (c₂ * ‖x‖ * c₂)) := by
    rw [proj_def]
    calc ‖∑ n ∈ A, b.coord n x • b n‖
        ≤ K ^ A.card * ∑ n ∈ A, ‖b.coord n x • b n‖ := norm_finset_sum_le_pow hX A _
      _ ≤ K ^ m * ∑ _n ∈ A, (c₂ * ‖x‖ * c₂) := by
          rw [hcard]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ by
            rw [hX.norm_smul]; exact mul_le_mul (hcn n x) (hbn n).2 (hX.norm_nonneg _)
              (mul_nonneg hc₂ (hX.norm_nonneg x))) (pow_nonneg hK0 m)
      _ = K ^ m * (m * (c₂ * ‖x‖ * c₂)) := by simp [hcard]
  rw [sub_eq_add_neg]
  calc ‖x + -b.proj A x‖ ≤ K * (‖x‖ + ‖-b.proj A x‖) := hX.norm_add_le _ _
    _ = K * (‖x‖ + ‖b.proj A x‖) := by rw [hX.norm_neg]
    _ ≤ K * (‖x‖ + K ^ m * (m * (c₂ * ‖x‖ * c₂))) := by gcongr

theorem distToSpan_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (A : Finset ℕ) (x : X) : 0 ≤ b.distToSpan A x :=
  Real.sInf_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ hX.norm_nonneg _

theorem distToSpan_le_norm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (A : Finset ℕ) (x : X) : b.distToSpan A x ≤ ‖x‖ :=
  csInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨fun _ ↦ 0, by simp⟩

theorem distToSpan_le_norm_sub_proj {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (A : Finset ℕ) (x : X) : b.distToSpan A x ≤ ‖x - b.proj A x‖ :=
  csInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨fun n ↦ b.coord n x, rfl⟩

theorem bddAbove_thetaError_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) :
    BddAbove {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = b.distToSpan A x} :=
  ⟨‖x‖, fun _ ⟨A, _, _, hr⟩ ↦ hr ▸ b.distToSpan_le_norm hX A x⟩

theorem sigmaError_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : 0 ≤ b.sigmaError m x :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _

theorem sigmaError_le_distToSpan {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {A : Finset ℕ} {m : ℕ} (hcard : A.card = m) (x : X) : b.sigmaError m x ≤ b.distToSpan A x :=
  le_csInf ⟨‖x‖, fun _ ↦ 0, by simp⟩ fun _ ⟨c, hr⟩ ↦
    hr ▸ csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ hX.norm_nonneg _⟩ ⟨A, c, hcard, rfl⟩

theorem sigmaError_le_norm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.sigmaError m x ≤ ‖x‖ :=
  (b.sigmaError_le_distToSpan hX (Finset.card_range m) x).trans (b.distToSpan_le_norm hX _ x)

theorem thetaError_le_norm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.thetaError m x ≤ ‖x‖ := by
  obtain ⟨A, hcard, hA⟩ := b.exists_isGreedySet_card hX m x
  exact csSup_le ⟨b.distToSpan A x, A, hcard, hA, rfl⟩ fun _ ⟨B, _, _, hr⟩ ↦
    hr ▸ b.distToSpan_le_norm hX B x

/-- Ordering of approximation errors: `σ_m(x) ≤ ϑ_m(x)`. -/
theorem sigmaError_le_thetaError {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.sigmaError m x ≤ b.thetaError m x := by
  obtain ⟨A, hcard, hA⟩ := b.exists_isGreedySet_card hX m x
  exact (b.sigmaError_le_distToSpan hX hcard x).trans
    (le_csSup (b.bddAbove_thetaError_set hX m x) ⟨A, hcard, hA, rfl⟩)

/-- Ordering of approximation errors: `ϑ_m(x) ≤ γ_m(x)`. -/
theorem thetaError_le_gammaError {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.thetaError m x ≤ b.gammaError m x := by
  obtain ⟨A, hcard, hA⟩ := b.exists_isGreedySet_card hX m x
  exact csSup_le ⟨b.distToSpan A x, A, hcard, hA, rfl⟩ fun _ ⟨B, hBc, hBg, hr⟩ ↦
    hr ▸ (b.distToSpan_le_norm_sub_proj hX B x).trans
      (le_csSup (b.bddAbove_gammaError_set hX m x) ⟨B, hBc, hBg, rfl⟩)

private lemma exists_superset_card {A : Finset ℕ} {m : ℕ} (hle : A.card ≤ m) :
    ∃ B : Finset ℕ, A ⊆ B ∧ B.card = m := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction k with
  | zero => exact ⟨A, Finset.Subset.rfl, by simp⟩
  | succ k ih =>
    obtain ⟨B, hAB, hBcard⟩ := ih; obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset B
    exact ⟨insert a B, hAB.trans (Finset.subset_insert _ _), by
      rw [Finset.card_insert_of_notMem ha, hBcard]; omega⟩

/-- The `m`-term approximation error `σ_m(x)` is antitone in `m`. -/
theorem sigmaError_antitone {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (x : X) :
    Antitone (fun m ↦ b.sigmaError m x) := by
  classical
  intro m₁ m₂ hle; change b.sigmaError m₂ x ≤ b.sigmaError m₁ x; rw [sigmaError_def, sigmaError_def]
  refine le_csInf ⟨‖x‖, Finset.range m₁, fun _ ↦ 0, Finset.card_range m₁, by simp⟩ ?_
  rintro _ ⟨A, c, hcard, rfl⟩; obtain ⟨B, hAB, hBcard⟩ := exists_superset_card (hcard.symm ▸ hle)
  let c' : ℕ → 𝕜 := fun n ↦ if n ∈ A then c n else 0
  have hsum : ∑ n ∈ B, c' n • b n = ∑ n ∈ A, c n • b n := by
    simp only [c', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAB]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨B, c', hBcard, by rw [hsum]⟩

/-- For any finite linear combination of at most `m` basis vectors, `σ_m` vanishes. -/
theorem sigmaError_eq_zero_of_card_le {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {S : Finset ℕ} {m : ℕ} (hSm : S.card ≤ m) (c : ℕ → 𝕜) :
    b.sigmaError m (∑ n ∈ S, c n • b n) = 0 := by
  classical
  refine le_antisymm ?_ (b.sigmaError_nonneg hX m _)
  obtain ⟨B, hSB, hBcard⟩ := exists_superset_card hSm
  let c' : ℕ → 𝕜 := fun n ↦ if n ∈ S then c n else 0
  have hsum : ∑ n ∈ B, c' n • b n = ∑ n ∈ S, c n • b n := by
    simp only [c', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSB]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩
    ⟨B, c', hBcard, by rw [hsum, sub_self, hX.norm_zero]⟩

private lemma sSup_greedySet_eq_greedyOrdering {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) (F : Finset ℕ → ℝ) :
    sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ b.IsGreedySet x A ∧ r = F A} =
      sSup {r : ℝ | ∃ π : ℕ → ℕ, b.IsGreedyOrdering x π ∧ r = F ((Finset.range m).image π)} := by
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨A, hcard, hA, hr⟩ ↦ ?_, fun ⟨π, hπ, hr⟩ ↦ ?_⟩
  · obtain ⟨π, hπ, rfl⟩ := (b.isGreedySet_iff_exists_isGreedyOrdering hX x m A).mp ⟨hcard, hA⟩
    exact ⟨π, hπ, hr⟩
  · have h := (b.isGreedySet_iff_exists_isGreedyOrdering hX x m ((Finset.range m).image π)).mpr
      ⟨π, hπ, rfl⟩
    exact ⟨_, h.1, h.2, hr⟩

/-- `gammaError m x` equals the supremum over greedy orderings `π` of `‖x - P_{π[0..m)}(x)‖`. -/
theorem gammaError_eq_sSup_greedyOrdering {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) :
    b.gammaError m x = sSup {r : ℝ | ∃ π : ℕ → ℕ, b.IsGreedyOrdering x π ∧
      r = ‖x - b.proj ((Finset.range m).image π) x‖} :=
  b.sSup_greedySet_eq_greedyOrdering hX m x (fun A ↦ ‖x - b.proj A x‖)

/-- `thetaError m x` equals the supremum over greedy orderings `π` of
`distToSpan ((Finset.range m).image π) x`. -/
theorem thetaError_eq_sSup_greedyOrdering {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) :
    b.thetaError m x = sSup {r : ℝ | ∃ π : ℕ → ℕ, b.IsGreedyOrdering x π ∧
      r = b.distToSpan ((Finset.range m).image π) x} :=
  b.sSup_greedySet_eq_greedyOrdering hX m x (fun A ↦ b.distToSpan A x)

/-! ### Section 4: Greedy-type basis predicates -/

/-- `b` is `C`-greedy (`γ_m(x) ≤ C * σ_m(x)`). -/
def IsGreedyWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.sigmaError m x

@[simp, grind =] theorem isGreedyWith_iff (C : ℝ) :
    b.IsGreedyWith C ↔ 0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.sigmaError m x := Iff.rfl

/-- `b` is greedy. -/
def IsGreedy : Prop := ∃ C : ℝ, b.IsGreedyWith C

@[simp, grind =] theorem isGreedy_iff : b.IsGreedy ↔ ∃ C : ℝ, b.IsGreedyWith C := Iff.rfl

/-- `b` is `C`-semi-greedy (`ϑ_m(x) ≤ C * σ_m(x)`). -/
def IsSemiGreedyWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (x : X), b.thetaError m x ≤ C * b.sigmaError m x

@[simp, grind =] theorem isSemiGreedyWith_iff (C : ℝ) :
    b.IsSemiGreedyWith C ↔
      0 < C ∧ ∀ (m : ℕ) (x : X), b.thetaError m x ≤ C * b.sigmaError m x := Iff.rfl

/-- `b` is semi-greedy. -/
def IsSemiGreedy : Prop := ∃ C : ℝ, b.IsSemiGreedyWith C

@[simp, grind =] theorem isSemiGreedy_iff :
    b.IsSemiGreedy ↔ ∃ C : ℝ, b.IsSemiGreedyWith C := Iff.rfl

/-- `b` is `C`-quasi-greedy (`γ_m(x) ≤ C * ‖x‖`). -/
def IsQuasiGreedyWith (C : ℝ) : Prop := 0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * ‖x‖

@[simp, grind =] theorem isQuasiGreedyWith_iff (C : ℝ) :
    b.IsQuasiGreedyWith C ↔ 0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * ‖x‖ := Iff.rfl

/-- `b` is quasi-greedy. -/
def IsQuasiGreedy : Prop := ∃ C : ℝ, b.IsQuasiGreedyWith C

@[simp, grind =] theorem isQuasiGreedy_iff :
    b.IsQuasiGreedy ↔ ∃ C : ℝ, b.IsQuasiGreedyWith C := Iff.rfl

/-- `b` is `C`-partially greedy (`γ_m(x) ≤ C * β_m(x)`). -/
def IsPartiallyGreedyWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.betaError m x

@[simp, grind =] theorem isPartiallyGreedyWith_iff (C : ℝ) :
    b.IsPartiallyGreedyWith C ↔
      0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.betaError m x := Iff.rfl

/-- `b` is partially greedy. -/
def IsPartiallyGreedy : Prop := ∃ C : ℝ, b.IsPartiallyGreedyWith C

@[simp, grind =] theorem isPartiallyGreedy_iff :
    b.IsPartiallyGreedy ↔ ∃ C : ℝ, b.IsPartiallyGreedyWith C := Iff.rfl

/-- `b` is `C`-super-democratic (`‖1_{ε A}‖ ≤ C * ‖1_{δ B}‖` for `|A| ≤ |B|`). -/
def IsSuperDemocraticWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card →
    IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖

@[simp, grind =] theorem isSuperDemocraticWith_iff (C : ℝ) :
    b.IsSuperDemocraticWith C ↔
      0 < C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card →
        IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖ :=
  Iff.rfl

/-- `b` is super-democratic. -/
def IsSuperDemocratic : Prop := ∃ C : ℝ, b.IsSuperDemocraticWith C

@[simp, grind =] theorem isSuperDemocratic_iff :
    b.IsSuperDemocratic ↔ ∃ C : ℝ, b.IsSuperDemocraticWith C := Iff.rfl

/-- `b` is `C`-democratic (`‖1_A‖ ≤ C * ‖1_B‖` for `|A| ≤ |B|`). -/
def IsDemocraticWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card →
    ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

@[simp, grind =] theorem isDemocraticWith_iff (C : ℝ) :
    b.IsDemocraticWith C ↔ 0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is democratic. -/
def IsDemocratic : Prop := ∃ C : ℝ, b.IsDemocraticWith C

@[simp, grind =] theorem isDemocratic_iff :
    b.IsDemocratic ↔ ∃ C : ℝ, b.IsDemocraticWith C := Iff.rfl

/-- `b` is `C`-super-conservative (`‖1_{ε A}‖ ≤ C * ‖1_{δ B}‖` for `|A| ≤ |B|`, `A < B`). -/
def IsSuperConservativeWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card → FinsetLt A B →
    IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖

@[simp, grind =] theorem isSuperConservativeWith_iff (C : ℝ) :
    b.IsSuperConservativeWith C ↔
      0 < C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card → FinsetLt A B →
        IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖ :=
  Iff.rfl

/-- `b` is super-conservative. -/
def IsSuperConservative : Prop := ∃ C : ℝ, b.IsSuperConservativeWith C

@[simp, grind =] theorem isSuperConservative_iff :
    b.IsSuperConservative ↔ ∃ C : ℝ, b.IsSuperConservativeWith C := Iff.rfl

/-- `b` is `C`-conservative (`‖1_A‖ ≤ C * ‖1_B‖` for `|A| ≤ |B|`, `A < B`). -/
def IsConservativeWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt A B →
    ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

@[simp, grind =] theorem isConservativeWith_iff (C : ℝ) :
    b.IsConservativeWith C ↔ 0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt A B →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is conservative. -/
def IsConservative : Prop := ∃ C : ℝ, b.IsConservativeWith C

@[simp, grind =] theorem isConservative_iff :
    b.IsConservative ↔ ∃ C : ℝ, b.IsConservativeWith C := Iff.rfl

theorem IsGreedyWith.isSemiGreedyWith {b : MarkushevichBasis 𝕜 X} {K C : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (h : b.IsGreedyWith C) : b.IsSemiGreedyWith C :=
  ⟨h.1, fun m x ↦ (b.thetaError_le_gammaError hX m x).trans (h.2 m x)⟩

theorem IsGreedyWith.isQuasiGreedyWith {b : MarkushevichBasis 𝕜 X} {K C : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (h : b.IsGreedyWith C) : b.IsQuasiGreedyWith C :=
  ⟨h.1, fun m x ↦ (h.2 m x).trans
    (mul_le_mul_of_nonneg_left (b.sigmaError_le_norm hX m x) h.1.le)⟩

theorem IsGreedyWith.isPartiallyGreedyWith {b : MarkushevichBasis 𝕜 X} {K C : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (h : b.IsGreedyWith C) :
    b.IsPartiallyGreedyWith C :=
  ⟨h.1, fun m x ↦ (h.2 m x).trans <| mul_le_mul_of_nonneg_left
    ((b.sigmaError_le_distToSpan hX (Finset.card_range m) x).trans
      (b.distToSpan_le_norm_sub_proj hX (Finset.range m) x)) h.1.le⟩

theorem IsSuperDemocraticWith.isDemocraticWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuperDemocraticWith C) : b.IsDemocraticWith C :=
  ⟨h.1, fun A B hAB ↦ by
    simpa only [indicatorSum_const_one] using h.2 A B (fun _ ↦ 1) (fun _ ↦ 1) hAB
      (isUnitSign_const_one.isUnitSignOn A) (isUnitSign_const_one.isUnitSignOn B)⟩

theorem IsSuperDemocraticWith.isSuperConservativeWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuperDemocraticWith C) : b.IsSuperConservativeWith C :=
  ⟨h.1, fun A B ε δ hAB _ hε hδ ↦ h.2 A B ε δ hAB hε hδ⟩

theorem IsSuperConservativeWith.isConservativeWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsSuperConservativeWith C) : b.IsConservativeWith C :=
  ⟨h.1, fun A B hAB hlt ↦ by
    simpa only [indicatorSum_const_one] using h.2 A B (fun _ ↦ 1) (fun _ ↦ 1) hAB hlt
      (isUnitSign_const_one.isUnitSignOn A) (isUnitSign_const_one.isUnitSignOn B)⟩

theorem IsDemocraticWith.isConservativeWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsDemocraticWith C) : b.IsConservativeWith C :=
  ⟨h.1, fun A B hAB _ ↦ h.2 A B hAB⟩

/-! ### Section 5: Democracy functions and ratio characterizations -/

/-- Upper (right) democracy function `h_r(m) = sup_{|A| ≤ m, |ε| = 1} ‖1_{ε A}‖`. -/
noncomputable def rightDemocracy (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
    A.card ≤ m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖}

theorem rightDemocracy_def (m : ℕ) : b.rightDemocracy m =
    sSup {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card ≤ m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := (rfl)

/-- Exact-cardinality upper democracy function `\mathbf{h}_r(m)`. -/
noncomputable def exactRightDemocracy (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
    A.card = m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖}

theorem exactRightDemocracy_def (m : ℕ) : b.exactRightDemocracy m =
    sSup {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := (rfl)

/-- Lower (left) democracy function `h_l(m) = inf_{|A| ≥ m, |ε| = 1} ‖1_{ε A}‖`. -/
noncomputable def leftDemocracy (m : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
    m ≤ A.card ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖}

theorem leftDemocracy_def (m : ℕ) : b.leftDemocracy m =
    sInf {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      m ≤ A.card ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := (rfl)

/-- Exact-cardinality lower democracy function `\mathbf{h}_l(m)`. -/
noncomputable def exactLeftDemocracy (m : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
    A.card = m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖}

theorem exactLeftDemocracy_def (m : ℕ) : b.exactLeftDemocracy m =
    sInf {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := (rfl)

/-- Left restricted democracy `h_{R,l}(m, u) = sup_{|A|=m, A ⊆ [0, u), |ε|=1} ‖1_{ε A}‖`. -/
noncomputable def leftRestrictedDemocracy (m u : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
    A.card = m ∧ (∀ a ∈ A, a < u) ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖}

theorem leftRestrictedDemocracy_def (m u : ℕ) : b.leftRestrictedDemocracy m u =
    sSup {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ (∀ a ∈ A, a < u) ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := (rfl)

/-- Right restricted democracy `h_{R,r}(m, u) = inf_{|A|=m, A ⊆ [u, ∞), |ε|=1} ‖1_{ε A}‖`. -/
noncomputable def rightRestrictedDemocracy (m u : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
    A.card = m ∧ (∀ a ∈ A, u ≤ a) ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖}

theorem rightRestrictedDemocracy_def (m u : ℕ) : b.rightRestrictedDemocracy m u =
    sInf {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ (∀ a ∈ A, u ≤ a) ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := (rfl)

/-- Unsigned left restricted democracy function `h_{R,l}^+(m, u)`. -/
noncomputable def unsignedLeftRestrictedDemocracy (m u : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ (∀ a ∈ A, a < u) ∧ r = ‖b.unsignedIndicatorSum A‖}

theorem unsignedLeftRestrictedDemocracy_def (m u : ℕ) : b.unsignedLeftRestrictedDemocracy m u =
    sSup {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ (∀ a ∈ A, a < u) ∧
      r = ‖b.unsignedIndicatorSum A‖} := (rfl)

private lemma norm_indicatorSum_le {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hbn : ∀ n, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂)
    {A : Finset ℕ} {m : ℕ} (hAm : A.card ≤ m) {ε : ℕ → 𝕜} (hε : IsUnitSignOn ε A) :
    ‖b.indicatorSum ε A‖ ≤ K ^ m * (m * c₂) := by
  have hK1 : 1 ≤ K := hX.one_le
  have hc₂ : 0 ≤ c₂ := (hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)).le
  rw [b.indicatorSum_def]
  calc ‖∑ n ∈ A, ε n • b n‖ ≤ K ^ A.card * ∑ n ∈ A, ‖ε n • b n‖ := norm_finset_sum_le_pow hX A _
    _ ≤ K ^ m * ∑ _n ∈ A, c₂ := mul_le_mul (pow_le_pow_right₀ hK1 hAm)
        (Finset.sum_le_sum fun n hn ↦ by rw [hX.norm_smul, hε n hn, one_mul]; exact (hbn n).2)
        (Finset.sum_nonneg fun _ _ ↦ hX.norm_nonneg _) (pow_nonneg (zero_le_one.trans hK1) _)
    _ = K ^ m * (A.card * c₂) := by simp
    _ ≤ K ^ m * (m * c₂) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAm) hc₂)
        (pow_nonneg (zero_le_one.trans hK1) m)

theorem bddAbove_rightDemocracy_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (m : ℕ) :
    BddAbove {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card ≤ m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := by
  obtain ⟨c₁, c₂, hc₁, hbn, _⟩ := b.seminormalized
  exact ⟨K ^ m * (m * c₂), fun _ ⟨_, _, hAm, hε, hr⟩ ↦
    hr ▸ b.norm_indicatorSum_le hX hc₁ hbn hAm hε⟩

theorem bddAbove_exactRightDemocracy_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) : BddAbove {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := by
  obtain ⟨c₁, c₂, hc₁, hbn, _⟩ := b.seminormalized
  exact ⟨K ^ m * (m * c₂), fun _ ⟨_, _, hAm, hε, hr⟩ ↦
    hr ▸ b.norm_indicatorSum_le hX hc₁ hbn hAm.le hε⟩

theorem bddAbove_leftRestrictedDemocracy_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m u : ℕ) : BddAbove {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ (∀ a ∈ A, a < u) ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} := by
  obtain ⟨c₁, c₂, hc₁, hbn, _⟩ := b.seminormalized
  exact ⟨K ^ m * (m * c₂), fun _ ⟨_, _, hAm, _, hε, hr⟩ ↦
    hr ▸ b.norm_indicatorSum_le hX hc₁ hbn hAm.le hε⟩

theorem bddAbove_unsignedLeftRestrictedDemocracy_set {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (m u : ℕ) :
    BddAbove {r : ℝ | ∃ A : Finset ℕ,
      A.card = m ∧ (∀ a ∈ A, a < u) ∧ r = ‖b.unsignedIndicatorSum A‖} := by
  obtain ⟨c₁, c₂, hc₁, hbn, _⟩ := b.seminormalized
  refine ⟨K ^ m * (m * c₂), fun _ ⟨A, hAm, _, hr⟩ ↦ ?_⟩
  rw [hr, ← b.indicatorSum_const_one A]
  exact b.norm_indicatorSum_le hX hc₁ hbn hAm.le (isUnitSign_const_one.isUnitSignOn A)

theorem bddBelow_leftDemocracy_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (m : ℕ) :
    BddBelow {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      m ≤ A.card ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} :=
  ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩

theorem bddBelow_exactLeftDemocracy_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) : BddBelow {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} :=
  ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩

theorem bddBelow_rightRestrictedDemocracy_set {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m u : ℕ) : BddBelow {r : ℝ | ∃ (A : Finset ℕ) (ε : ℕ → 𝕜),
      A.card = m ∧ (∀ a ∈ A, u ≤ a) ∧ IsUnitSignOn ε A ∧ r = ‖b.indicatorSum ε A‖} :=
  ⟨0, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩

/-- Exact-cardinality upper democracy satisfies `\mathbf{h}_r(m) ≤ h_r(m)`. -/
theorem exactRightDemocracy_le_rightDemocracy {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) : b.exactRightDemocracy m ≤ b.rightDemocracy m :=
  csSup_le_csSup (b.bddAbove_rightDemocracy_set hX m)
    ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
      Finset.card_range m, isUnitSign_const_one.isUnitSignOn _, rfl⟩
    fun _ ⟨A, ε, hcard, hε, hr⟩ ↦ ⟨A, ε, hcard.le, hε, hr⟩

/-- Under `IsPSubadditiveNorm X p`, `2 ^ (1 - 1 / p) * h_r(m) ≤ \mathbf{h}_r(m)`. -/
theorem two_rpow_mul_rightDemocracy_le_exactRightDemocracy {K p : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p) (m : ℕ) :
    (2 : ℝ) ^ (1 - 1 / p) * b.rightDemocracy m ≤ b.exactRightDemocracy m := by
  classical
  obtain ⟨hp0, _, hnn, hsub⟩ := (NormedSpace.isPSubadditiveNorm_iff X p).mp hp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 - 1 / p) := by positivity
  rw [show (2 : ℝ) ^ (1 - 1 / p) * b.rightDemocracy m ≤ b.exactRightDemocracy m ↔
      b.rightDemocracy m ≤ b.exactRightDemocracy m / (2 : ℝ) ^ (1 - 1 / p) from
    (le_div_iff₀' h2pos).symm, rightDemocracy_def]
  refine csSup_le ⟨‖b.indicatorSum (fun _ ↦ 1) ∅‖, ∅, fun _ ↦ 1, Nat.zero_le m,
    isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
  rintro _ ⟨A, ε, hAm, hε, rfl⟩; obtain ⟨B, hAB, hBcard⟩ := exists_superset_card hAm
  let ε₁ : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else 1
  let ε₂ : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else -1
  have hε₁ : IsUnitSignOn ε₁ B := fun n _ ↦ by
    dsimp [ε₁]; split_ifs with hn; · exact hε n hn
    · exact norm_one
  have hε₂ : IsUnitSignOn ε₂ B := fun n _ ↦ by
    dsimp [ε₂]; split_ifs with hn; · exact hε n hn
    · simp
  have hsplit : b.indicatorSum ε A =
      ((1 / 2 : ℝ) : 𝕜) • b.indicatorSum ε₁ B + ((1 / 2 : ℝ) : 𝕜) • b.indicatorSum ε₂ B := by
    rw [indicatorSum_def, indicatorSum_def, indicatorSum_def, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    have hterm : ∀ n ∈ B, ((1 / 2 : ℝ) : 𝕜) • (ε₁ n • b n) + ((1 / 2 : ℝ) : 𝕜) • (ε₂ n • b n) =
        if n ∈ A then ε n • b n else 0 := fun n _ ↦ by
      dsimp [ε₁, ε₂]; split_ifs with hn
      · rw [smul_smul, ← add_smul, ← add_mul, ← map_add]
        have hhalf : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
        rw [hhalf, map_one, one_mul]
      · rw [smul_smul, smul_smul, ← add_smul]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAB]
  have hle₁ : ‖b.indicatorSum ε₁ B‖ ≤ b.exactRightDemocracy m :=
    le_csSup (b.bddAbove_exactRightDemocracy_set hX m) ⟨B, ε₁, hBcard, hε₁, rfl⟩
  have hle₂ : ‖b.indicatorSum ε₂ B‖ ≤ b.exactRightDemocracy m :=
    le_csSup (b.bddAbove_exactRightDemocracy_set hX m) ⟨B, ε₂, hBcard, hε₂, rfl⟩
  have hr_nn : 0 ≤ b.exactRightDemocracy m := (hX.norm_nonneg _).trans hle₁
  have hpow : ‖b.indicatorSum ε A‖ ^ p ≤ (2 : ℝ) ^ (1 - p) * (b.exactRightDemocracy m) ^ p := by
    rw [hsplit]
    have h1 := hsub (((1 / 2 : ℝ) : 𝕜) • b.indicatorSum ε₁ B)
      (((1 / 2 : ℝ) : 𝕜) • b.indicatorSum ε₂ B)
    have hhalf : ‖((1 / 2 : ℝ) : 𝕜)‖ = 1 / 2 := by
      rw [RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hX.norm_smul, hX.norm_smul, hhalf, Real.mul_rpow (by norm_num) (hnn _),
      Real.mul_rpow (by norm_num) (hnn _)] at h1
    have h1p := Real.rpow_le_rpow (hnn _) hle₁ hp0.le
    have h2p := Real.rpow_le_rpow (hnn _) hle₂ hp0.le
    calc ‖((1 / 2 : ℝ) : 𝕜) • b.indicatorSum ε₁ B + ((1 / 2 : ℝ) : 𝕜) • b.indicatorSum ε₂ B‖ ^ p
        ≤ (1 / 2 : ℝ) ^ p * ‖b.indicatorSum ε₁ B‖ ^ p +
            (1 / 2 : ℝ) ^ p * ‖b.indicatorSum ε₂ B‖ ^ p := h1
      _ ≤ (1 / 2 : ℝ) ^ p * (b.exactRightDemocracy m) ^ p +
            (1 / 2 : ℝ) ^ p * (b.exactRightDemocracy m) ^ p := by gcongr
      _ = (2 * (1 / 2 : ℝ) ^ p) * (b.exactRightDemocracy m) ^ p := by ring
      _ = (2 : ℝ) ^ (1 - p) * (b.exactRightDemocracy m) ^ p := by
          congr 1; rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_sub two_pos,
            Real.rpow_one, div_eq_mul_inv]
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnn _) p) hpow (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (hnn _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hr_nn _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hr_nn, mul_one_div_cancel hp0.ne',
    Real.rpow_one, show (1 - p) * (1 / p) = -(1 - 1 / p) by field_simp [hp0.ne']; ring,
    Real.rpow_neg zero_le_two, inv_mul_eq_div] at hroot

/-- Cumulative lower democracy satisfies `h_l(m) ≤ \mathbf{h}_l(m)`. -/
theorem leftDemocracy_le_exactLeftDemocracy {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) : b.leftDemocracy m ≤ b.exactLeftDemocracy m :=
  csInf_le_csInf (b.bddBelow_leftDemocracy_set hX m)
    ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
      Finset.card_range m, isUnitSign_const_one.isUnitSignOn _, rfl⟩
    fun _ ⟨A, ε, hcard, hε, hr⟩ ↦ ⟨A, ε, hcard.ge, hε, hr⟩

private lemma exists_initial_subset_range {A : Finset ℕ} {m : ℕ} (hm : m ≤ A.card) :
    ∃ (B : Finset ℕ) (N : ℕ), B ⊆ A ∧ B.card = m ∧ Finset.range N ∩ A = B := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  induction k generalizing m with
  | zero =>
    exact ⟨A, A.sup id + 1, Finset.Subset.rfl, by omega, Finset.inter_eq_right.mpr fun a ha ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))⟩
  | succ k ih =>
    obtain ⟨B, N, hBA, hBcard, hBN⟩ := ih (m := m + 1) (by omega) (by omega)
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℕ := B.max' hne; have hMB : M ∈ B := Finset.max'_mem B hne
    refine ⟨B.erase M, M, (Finset.erase_subset M B).trans hBA,
      by rw [Finset.card_erase_of_mem hMB, hBcard]; omega, ?_⟩
    ext a; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_erase]
    refine ⟨fun ⟨haM, haA⟩ ↦ ?_, fun ⟨hane, haB⟩ ↦
      ⟨lt_of_le_of_ne (Finset.le_max' B a haB) hane, hBA haB⟩⟩
    have hMN : M < N := Finset.mem_range.mp (Finset.mem_inter.mp (hBN ▸ hMB)).1
    exact ⟨haM.ne, hBN ▸ Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (haM.trans hMN), haA⟩⟩

/-- For a `K_b`-Schauder basis, `\mathbf{h}_l(m) ≤ K_b * h_l(m)`. -/
theorem IsSchauderWith.exactLeftDemocracy_le_mul_leftDemocracy {b : MarkushevichBasis 𝕜 X}
    {K K_b : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hb : b.IsSchauderWith K_b) (m : ℕ) :
    b.exactLeftDemocracy m ≤ K_b * b.leftDemocracy m := by
  rw [← div_le_iff₀' hb.1, leftDemocracy_def]
  refine le_csInf ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
    (Finset.card_range m).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
  rintro _ ⟨A, ε, hmA, hε, rfl⟩; rw [div_le_iff₀' hb.1]
  obtain ⟨B, N, hBA, hBcard, hBN⟩ := exists_initial_subset_range hmA
  have hproj : b.partialSum N (b.indicatorSum ε A) = b.indicatorSum ε B := by
    rw [partialSum, b.proj_indicatorSum, hBN]
  calc b.exactLeftDemocracy m
      ≤ ‖b.indicatorSum ε B‖ := csInf_le (b.bddBelow_exactLeftDemocracy_set hX m)
        ⟨B, ε, hBcard, fun n hn ↦ hε n (hBA hn), rfl⟩
    _ = ‖b.partialSum N (b.indicatorSum ε A)‖ := by rw [hproj]
    _ ≤ K_b * ‖b.indicatorSum ε A‖ := hb.2 N _

/-- For a `K_b`-Schauder basis and `m ≥ 1`, `0 < c₁ / K_b ≤ h_l(m)`. -/
theorem IsSchauderWith.pos_le_leftDemocracy {b : MarkushevichBasis 𝕜 X} {K K_b c₁ c₂ : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hb : b.IsSchauderWith K_b)
    (hc₁ : 0 < c₁) (hbn : ∀ n, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂) {m : ℕ} (hm : 1 ≤ m) :
    0 < c₁ / K_b ∧ c₁ / K_b ≤ b.leftDemocracy m := by
  refine ⟨div_pos hc₁ hb.1, ?_⟩; rw [leftDemocracy_def]
  refine le_csInf ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
    (Finset.card_range m).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
  rintro _ ⟨A, ε, hmA, hε, rfl⟩; rw [div_le_iff₀' hb.1]
  obtain ⟨B, N, hBA, hBcard, hBN⟩ := exists_initial_subset_range (hm.trans hmA)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hBcard
  have haA : a ∈ A := hBA (Finset.mem_singleton_self a)
  have hproj : b.partialSum N (b.indicatorSum ε A) = ε a • b a := by
    rw [partialSum, b.proj_indicatorSum, hBN, indicatorSum_def, Finset.sum_singleton]
  calc c₁ ≤ ‖b a‖ := (hbn a).1
    _ = ‖ε a • b a‖ := by rw [hX.norm_smul, hε a haA, one_mul]
    _ = ‖b.partialSum N (b.indicatorSum ε A)‖ := by rw [hproj]
    _ ≤ K_b * ‖b.indicatorSum ε A‖ := hb.2 N _

/-- Exact-cardinality lower democracy bounds right restricted democracy:
`\mathbf{h}_l(m) ≤ h_{R,r}(m, u)`. -/
theorem exactLeftDemocracy_le_rightRestrictedDemocracy {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (m u : ℕ) :
    b.exactLeftDemocracy m ≤ b.rightRestrictedDemocracy m u :=
  csInf_le_csInf (b.bddBelow_exactLeftDemocracy_set hX m)
    ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.Ico u (u + m))‖, Finset.Ico u (u + m), fun _ ↦ 1,
      by simp, fun a ha ↦ (Finset.mem_Ico.mp ha).1, isUnitSign_const_one.isUnitSignOn _, rfl⟩
    fun _ ⟨A, ε, hcard, _, hε, hr⟩ ↦ ⟨A, ε, hcard, hε, hr⟩

/-- Positivity of `h_{R,r}(m, u)` for a `K_b`-Schauder basis when `m ≥ 1`. -/
theorem IsSchauderWith.pos_le_rightRestrictedDemocracy {b : MarkushevichBasis 𝕜 X}
    {K K_b c₁ c₂ : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hb : b.IsSchauderWith K_b)
    (hc₁ : 0 < c₁) (hbn : ∀ n, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂) {m : ℕ} (hm : 1 ≤ m) (u : ℕ) :
    0 < c₁ / K_b ∧ c₁ / K_b ≤ b.rightRestrictedDemocracy m u := by
  obtain ⟨hpos, hle⟩ := hb.pos_le_leftDemocracy hX hc₁ hbn hm
  exact ⟨hpos, hle.trans ((b.leftDemocracy_le_exactLeftDemocracy hX m).trans
    (b.exactLeftDemocracy_le_rightRestrictedDemocracy hX m u))⟩

/-- Ratio characterization of super-democracy: `b` is super-democratic iff there exists `C > 0`
such that `h_r(m) ≤ C * h_l(m)` for all `m ≥ 1`. -/
theorem isSuperDemocratic_iff_bddAbove_ratio {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    b.IsSuperDemocratic ↔
      ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → b.rightDemocracy m ≤ C * b.leftDemocracy m := by
  constructor
  · rintro ⟨C, hC, hsd⟩; refine ⟨C, hC, fun m _ ↦ ?_⟩; rw [rightDemocracy_def]
    refine csSup_le ⟨‖b.indicatorSum (fun _ ↦ 1) ∅‖, ∅, fun _ ↦ 1, Nat.zero_le m,
      isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
    rintro _ ⟨A, ε, hAm, hε, rfl⟩; rw [← div_le_iff₀' hC, leftDemocracy_def]
    refine le_csInf ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
      (Finset.card_range m).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
    rintro _ ⟨B, δ, hmB, hδ, rfl⟩; rw [div_le_iff₀' hC]; exact hsd A B ε δ (hAm.trans hmB) hε hδ
  · rintro ⟨C, hC, hratio⟩; refine ⟨C, hC, fun A B ε δ hAB hε hδ ↦ ?_⟩
    by_cases hA0 : A.card = 0
    · rw [Finset.card_eq_zero.mp hA0, indicatorSum_empty, hX.norm_zero]
      exact mul_nonneg hC.le (hX.norm_nonneg _)
    · calc ‖b.indicatorSum ε A‖
          ≤ b.rightDemocracy A.card :=
            le_csSup (b.bddAbove_rightDemocracy_set hX A.card) ⟨A, ε, le_rfl, hε, rfl⟩
        _ ≤ C * b.leftDemocracy A.card := hratio A.card (Nat.pos_of_ne_zero hA0)
        _ ≤ C * ‖b.indicatorSum δ B‖ := mul_le_mul_of_nonneg_left
            (csInf_le (b.bddBelow_leftDemocracy_set hX A.card) ⟨B, δ, hAB, hδ, rfl⟩) hC.le

private lemma leftRestricted_le_of_card_eq {C : ℝ} (hC : 0 < C)
    (hEq : ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card = B.card → FinsetLt A B →
      IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖)
    {m u : ℕ} (hmu : m ≤ u) :
    b.leftRestrictedDemocracy m u ≤ C * b.rightRestrictedDemocracy m u := by
  rw [leftRestrictedDemocracy_def]
  refine csSup_le ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
    Finset.card_range m, fun a ha ↦ (Finset.mem_range.mp ha).trans_le hmu,
    isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
  rintro _ ⟨A, ε, hAm, hAu, hε, rfl⟩; rw [← div_le_iff₀' hC, rightRestrictedDemocracy_def]
  refine le_csInf ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.Ico u (u + m))‖, Finset.Ico u (u + m),
    fun _ ↦ 1, by simp, fun a ha ↦ (Finset.mem_Ico.mp ha).1,
    isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
  rintro _ ⟨B, δ, hBm, hBu, hδ, rfl⟩; rw [div_le_iff₀' hC]
  exact hEq A B ε δ (hAm.trans hBm.symm) (fun a ha c hc ↦ (hAu a ha).trans_le (hBu c hc)) hε hδ

/-- Unconditional equivalence between equal-cardinality super-conservativeness and uniform
boundedness of `h_{R,l}(m, u) / h_{R,r}(m, u)` for an arbitrary Markushevich basis (with no
Schauder hypothesis). -/
theorem card_eq_superConservative_iff_bddAbove_restricted_ratio {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    (∃ C > (0 : ℝ), ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card = B.card → FinsetLt A B →
      IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖) ↔
      ∃ C > (0 : ℝ), ∀ m u : ℕ, 1 ≤ m → m ≤ u →
        b.leftRestrictedDemocracy m u ≤ C * b.rightRestrictedDemocracy m u := by
  refine ⟨fun ⟨C, hC, hEq⟩ ↦ ⟨C, hC, fun _ _ _ hmu ↦ b.leftRestricted_le_of_card_eq hC hEq hmu⟩,
    ?_⟩
  rintro ⟨C, hC, hratio⟩
  refine ⟨C, hC, fun A B ε δ hAB hlt hε hδ ↦ ?_⟩
  by_cases hA0 : A.card = 0
  · rw [Finset.card_eq_zero.mp hA0, indicatorSum_empty, hX.norm_zero]
    exact mul_nonneg hC.le (hX.norm_nonneg _)
  · have hAne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
    let m : ℕ := A.card; let u : ℕ := A.max' hAne + 1
    have hAu : ∀ a ∈ A, a < u := fun a ha ↦ Nat.lt_succ_of_le (Finset.le_max' A a ha)
    have hmu : m ≤ u :=
      (Finset.card_le_card fun a ha ↦ Finset.mem_range.mpr (hAu a ha)).trans_eq
        (Finset.card_range u)
    have hBu : ∀ c ∈ B, u ≤ c := fun c hc ↦ hlt (A.max' hAne) (Finset.max'_mem A hAne) c hc
    calc ‖b.indicatorSum ε A‖
        ≤ b.leftRestrictedDemocracy m u :=
          le_csSup (b.bddAbove_leftRestrictedDemocracy_set hX m u) ⟨A, ε, rfl, hAu, hε, rfl⟩
      _ ≤ C * b.rightRestrictedDemocracy m u := hratio m u (Nat.pos_of_ne_zero hA0) hmu
      _ ≤ C * ‖b.indicatorSum δ B‖ := mul_le_mul_of_nonneg_left
          (csInf_le (b.bddBelow_rightRestrictedDemocracy_set hX m u)
            ⟨B, δ, hAB.symm, hBu, hδ, rfl⟩) hC.le

/-- Characterization of super-conservative Schauder bases via restricted democracy functions:
`b.IsSuperConservative` holds iff `∃ C > 0` such that
`h_{R,l}(m, u) ≤ C * h_{R,r}(m, u)` for all `1 ≤ m ≤ u`. -/
theorem IsSchauder.isSuperConservative_iff {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hS : b.IsSchauder) :
    b.IsSuperConservative ↔
      ∃ C > (0 : ℝ), ∀ m u : ℕ, 1 ≤ m → m ≤ u →
        b.leftRestrictedDemocracy m u ≤ C * b.rightRestrictedDemocracy m u := by
  obtain ⟨K_b, hb⟩ := hS
  refine ⟨fun ⟨C, hC, hsc⟩ ↦ ⟨C, hC, fun m u _ hmu ↦
    b.leftRestricted_le_of_card_eq hC (fun A B ε δ hEq ↦ hsc A B ε δ hEq.le) hmu⟩, ?_⟩
  rintro ⟨C, hC, hratio⟩
  refine ⟨C * K_b, mul_pos hC hb.1, fun A B ε δ hAB hlt hε hδ ↦ ?_⟩
  by_cases hA0 : A.card = 0
  · rw [Finset.card_eq_zero.mp hA0, indicatorSum_empty, hX.norm_zero]
    exact mul_nonneg (mul_pos hC hb.1).le (hX.norm_nonneg _)
  · have hAne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
    let m : ℕ := A.card; let u : ℕ := A.max' hAne + 1
    have hAu : ∀ a ∈ A, a < u := fun a ha ↦ Nat.lt_succ_of_le (Finset.le_max' A a ha)
    have hmu : m ≤ u :=
      (Finset.card_le_card fun a ha ↦ Finset.mem_range.mpr (hAu a ha)).trans_eq
        (Finset.card_range u)
    have hBu : ∀ c ∈ B, u ≤ c := fun c hc ↦ hlt (A.max' hAne) (Finset.max'_mem A hAne) c hc
    obtain ⟨B', N, hB'B, hB'card, hB'N⟩ := exists_initial_subset_range hAB
    have hproj : b.partialSum N (b.indicatorSum δ B) = b.indicatorSum δ B' := by
      rw [partialSum, b.proj_indicatorSum, hB'N]
    calc ‖b.indicatorSum ε A‖
        ≤ b.leftRestrictedDemocracy m u :=
          le_csSup (b.bddAbove_leftRestrictedDemocracy_set hX m u) ⟨A, ε, rfl, hAu, hε, rfl⟩
      _ ≤ C * b.rightRestrictedDemocracy m u := hratio m u (Nat.pos_of_ne_zero hA0) hmu
      _ ≤ C * ‖b.indicatorSum δ B'‖ := mul_le_mul_of_nonneg_left
          (csInf_le (b.bddBelow_rightRestrictedDemocracy_set hX m u)
            ⟨B', δ, hB'card, fun c hc ↦ hBu c (hB'B hc), fun c hc ↦ hδ c (hB'B hc), rfl⟩) hC.le
      _ = C * ‖b.partialSum N (b.indicatorSum δ B)‖ := by rw [hproj]
      _ ≤ C * (K_b * ‖b.indicatorSum δ B‖) := mul_le_mul_of_nonneg_left (hb.2 N _) hC.le
      _ = (C * K_b) * ‖b.indicatorSum δ B‖ := by ring

/-- Equal-cardinality characterization of super-conservativeness for a Schauder basis. -/
theorem IsSchauder.isSuperConservative_iff_card_eq {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hS : b.IsSchauder) :
    b.IsSuperConservative ↔
      ∃ C > (0 : ℝ), ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card = B.card → FinsetLt A B →
        IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖ :=
  (hS.isSuperConservative_iff hX).trans
    (b.card_eq_superConservative_iff_bddAbove_restricted_ratio hX).symm

end MarkushevichBasis

end GreedyBasis

/-! ### Section 6: Banach bridges and concrete `C₀(ℕ, ℝ)` witnesses -/

section BanachBridges

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every semi-normalized classical `SchauderBasis` of a normed space induces a
`GreedyBasis.MarkushevichBasis`. -/
def SchauderBasis.toMarkushevichBasis (b : SchauderBasis 𝕜 X)
    (hsemi : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ (∀ n : ℕ, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂) ∧
      (∀ (n : ℕ) (x : X), ‖b.coord n x‖ ≤ c₂ * ‖x‖)) :
    GreedyBasis.MarkushevichBasis 𝕜 X where
  basis := b
  coord := b.coord
  biorthogonal i j := by by_cases hij : i = j <;> simp [b.ortho, hij]
  dense_span := b.dense_span
  total x hx := by
    have h0 : Tendsto (fun n ↦ b.proj n x) atTop (𝓝 0) := by
      have : (fun n ↦ b.proj n x) = fun _ ↦ (0 : X) := by ext n; simp [SchauderBasis.proj_apply, hx]
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (b.tendsto_proj x) h0
  seminormalized := hsemi

@[simp, grind =] theorem SchauderBasis.coe_toMarkushevichBasis (b : SchauderBasis 𝕜 X) (hsemi) :
    ⇑(b.toMarkushevichBasis hsemi) = ⇑b := (rfl)

@[simp, grind =] theorem SchauderBasis.toMarkushevichBasis_coord (b : SchauderBasis 𝕜 X) (hsemi) :
    (b.toMarkushevichBasis hsemi).coord = b.coord := (rfl)

/-- Every semi-normalized `ℕ`-indexed `UnconditionalSchauderBasis` of a normed space induces a
`GreedyBasis.MarkushevichBasis`. -/
def UnconditionalSchauderBasis.toMarkushevichBasis (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hsemi : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ (∀ n : ℕ, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂) ∧
      (∀ (n : ℕ) (x : X), ‖b.coord n x‖ ≤ c₂ * ‖x‖)) :
    GreedyBasis.MarkushevichBasis 𝕜 X :=
  b.toSchauderBasis.toMarkushevichBasis (by
    simpa [UnconditionalSchauderBasis.coe_toSchauderBasis,
      UnconditionalSchauderBasis.toSchauderBasis_coord] using hsemi)

@[simp, grind =] theorem UnconditionalSchauderBasis.coe_toMarkushevichBasis
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hsemi) : ⇑(b.toMarkushevichBasis hsemi) = ⇑b :=
  UnconditionalSchauderBasis.coe_toSchauderBasis b

@[simp, grind =] theorem UnconditionalSchauderBasis.toMarkushevichBasis_coord
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hsemi) :
    (b.toMarkushevichBasis hsemi).coord = b.coord :=
  UnconditionalSchauderBasis.toSchauderBasis_coord b

end BanachBridges

namespace ZeroAtInftyContinuousMap

/-- The canonical unit coordinate basis of `C₀(ℕ, ℝ)` as a `GreedyBasis.MarkushevichBasis`. -/
noncomputable def markushevichBasis : GreedyBasis.MarkushevichBasis ℝ C₀(ℕ, ℝ) :=
  (unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).toMarkushevichBasis ⟨1, 1, one_pos,
    fun n ↦ by simp [unconditionalBasis_apply, norm_single],
    fun n x ↦ by
      simp only [unconditionalBasis_coord, evalCLM_apply, one_mul]
      exact norm_coe_le_norm x n⟩

@[simp, grind =] theorem markushevichBasis_apply (n : ℕ) :
    markushevichBasis n = single n (1 : ℝ) := by simp [markushevichBasis, unconditionalBasis_apply]

@[simp, grind =] theorem markushevichBasis_coord (n : ℕ) :
    markushevichBasis.coord n = evalCLM ℝ n := by simp [markushevichBasis, unconditionalBasis_coord]

theorem markushevichBasis_proj_apply (A : Finset ℕ) (x : C₀(ℕ, ℝ)) (i : ℕ) :
    markushevichBasis.proj A x i = if i ∈ A then x i else 0 := by
  simpa [GreedyBasis.MarkushevichBasis.proj_def, GeneralSchauderBasis.proj_apply] using
    unconditionalBasis_proj_apply (ι := ℕ) (𝕜 := ℝ) A x i

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-unconditional. -/
theorem markushevichBasis_isUnconditionalWith_one : markushevichBasis.IsUnconditionalWith 1 := by
  refine ⟨one_pos, fun A x ↦ ?_⟩
  rw [one_mul]; refine (norm_le (norm_nonneg x)).2 fun i ↦ ?_
  rw [markushevichBasis_proj_apply]; split_ifs
  · exact norm_coe_le_norm x i
  · simp

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-Schauder. -/
theorem markushevichBasis_isSchauderWith_one : markushevichBasis.IsSchauderWith 1 :=
  markushevichBasis_isUnconditionalWith_one.isSchauderWith

private lemma markushevichBasis_sum_apply (S : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    (∑ n ∈ S, c n • markushevichBasis n) i = if i ∈ S then c i else 0 := by
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ n ∈ S, (c n • markushevichBasis n) i = if n = i then c n else 0 := fun n _ ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, markushevichBasis_apply, single_apply]
    by_cases h : n = i
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma norm_markushevichBasis_indicatorSum {A : Finset ℕ} {ε : ℕ → ℝ}
    (hε : GreedyBasis.IsUnitSignOn ε A) :
    ‖markushevichBasis.indicatorSum ε A‖ = if A.Nonempty then 1 else 0 := by
  split_ifs with hne
  · refine le_antisymm ((norm_le zero_le_one).2 fun i ↦ ?_) ?_
    · rw [GreedyBasis.MarkushevichBasis.indicatorSum_def, markushevichBasis_sum_apply]
      split_ifs with hi; · exact (hε i hi).le
      · simp
    · obtain ⟨a, ha⟩ := hne
      calc (1 : ℝ) = ‖ε a‖ := (hε a ha).symm
        _ = ‖markushevichBasis.indicatorSum ε A a‖ := by
            rw [GreedyBasis.MarkushevichBasis.indicatorSum_def, markushevichBasis_sum_apply,
              ite_eq_left ha]
        _ ≤ ‖markushevichBasis.indicatorSum ε A‖ := norm_coe_le_norm _ a
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,
      GreedyBasis.MarkushevichBasis.indicatorSum_empty, norm_zero]

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-super-democratic. -/
theorem markushevichBasis_isSuperDemocraticWith_one :
    markushevichBasis.IsSuperDemocraticWith 1 := by
  refine ⟨one_pos, fun A B ε δ hAB hε hδ ↦ ?_⟩
  rw [one_mul, norm_markushevichBasis_indicatorSum hε, norm_markushevichBasis_indicatorSum hδ]
  split_ifs with hA hB hB
  · exact le_rfl
  · exfalso; rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty] at hAB
    exact hA.ne_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp hAB))
  · exact zero_le_one
  · exact le_rfl

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-greedy. -/
theorem markushevichBasis_isGreedyWith_one : markushevichBasis.IsGreedyWith 1 := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)
  refine ⟨one_pos, fun m x ↦ ?_⟩; rw [one_mul]
  obtain ⟨A₀, hA₀c, hA₀g⟩ := markushevichBasis.exists_isGreedySet_card hX m x
  rw [GreedyBasis.MarkushevichBasis.gammaError_def]
  refine csSup_le ⟨‖x - markushevichBasis.proj A₀ x‖, A₀, hA₀c, hA₀g, rfl⟩ ?_
  rintro _ ⟨A, hAc, hAg, rfl⟩; rw [GreedyBasis.MarkushevichBasis.sigmaError_def]
  refine le_csInf ⟨‖x‖, Finset.range m, fun _ ↦ 0, Finset.card_range m, by simp⟩ ?_
  rintro _ ⟨B, c, hBc, rfl⟩; refine (norm_le (norm_nonneg _)).2 fun k ↦ ?_
  have hsub_eval : ∀ (i : ℕ),
      (x - ∑ n ∈ B, c n • markushevichBasis n) i = if i ∈ B then x i - c i else x i := fun i ↦ by
    rw [FunLike.coe_sub, Pi.sub_apply, markushevichBasis_sum_apply]; split_ifs <;> ring
  rw [FunLike.coe_sub, Pi.sub_apply, markushevichBasis_proj_apply]
  by_cases hkA : k ∈ A
  · simp [hkA]
  · rw [ite_eq_right hkA, sub_zero]
    by_cases hkB : k ∈ B
    · have hnotSub : ¬ A ⊆ B := fun hsub ↦
        hkA ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hkB)
      obtain ⟨j, hjA, hjB⟩ := Finset.not_subset.mp hnotSub
      calc ‖x k‖ ≤ ‖x j‖ := by simpa using hAg j hjA k hkA
        _ = ‖(x - ∑ n ∈ B, c n • markushevichBasis n) j‖ := by rw [hsub_eval j, ite_eq_right hjB]
        _ ≤ ‖x - ∑ n ∈ B, c n • markushevichBasis n‖ := norm_coe_le_norm _ j
    · calc ‖x k‖ = ‖(x - ∑ n ∈ B, c n • markushevichBasis n) k‖ := by
            rw [hsub_eval k, ite_eq_right hkB]
        _ ≤ ‖x - ∑ n ∈ B, c n • markushevichBasis n‖ := norm_coe_le_norm _ k

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical basis is not `(1 / 2)`-Schauder. -/
theorem not_markushevichBasis_isSchauderWith_half :
    ¬ markushevichBasis.IsSchauderWith (1 / 2) := fun h ↦ by linarith [h.one_le]

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical basis is not `(1 / 2)`-super-democratic. -/
theorem not_markushevichBasis_isSuperDemocraticWith_half :
    ¬ markushevichBasis.IsSuperDemocraticWith (1 / 2) := fun ⟨_, h⟩ ↦ by
  have h1 := h {0} {0} (fun _ ↦ 1) (fun _ ↦ 1) le_rfl
    (GreedyBasis.isUnitSign_const_one.isUnitSignOn _)
    (GreedyBasis.isUnitSign_const_one.isUnitSignOn _)
  rw [norm_markushevichBasis_indicatorSum (GreedyBasis.isUnitSign_const_one.isUnitSignOn _)] at h1
  simp at h1; linarith

end ZeroAtInftyContinuousMap
