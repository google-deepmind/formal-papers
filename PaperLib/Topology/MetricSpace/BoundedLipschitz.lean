module

public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Bounded Lipschitz Function Spaces, Approximate Extensions, and Separable Isometry Groups

This module develops real-valued bounded Lipschitz function sets on pseudometric spaces,
approximate McShane--Whitney extension along arbitrary maps, Pachl's uniform approximation of
bounded uniformly equicontinuous families and uniform density in bounded uniformly continuous
functions, and the second-countability and continuous action theory of isometry groups.

## Main declarations

* `Metric.lipschitzSet`, `Metric.lipschitzBoundedSet`, `Metric.lipschitzBoundedBySet`,
  `Metric.lipschitzUnitSet`, `Metric.lipschitzUnionSet`: bounded and unbounded real Lipschitz sets.
* `Metric.convex_lipschitzBoundedBySet`, `Metric.isClosed_lipschitzBoundedBySet`,
  `Metric.isCompact_lipschitzBoundedBySet`,
  `Metric.lipschitzBoundedSet_subset_span_lipschitzUnitSet`,
  `Metric.span_lipschitzUnionSet_eq_span_lipschitzUnitSet`: convexity, Tychonoff compactness, and
  algebraic span of $\mathrm{Lip}_1^1(X)$.
* `Metric.mcShaneApprox`, `Metric.mcShaneApprox_mem_lipschitzBoundedBySet`,
  `Metric.abs_sub_mcShaneApprox_comp_le`, `Metric.exists_lipschitzBoundedBySet_approx`,
  `Metric.exists_lipschitzBoundedSet_approx`: approximate McShane--Whitney extension along maps.
* `Metric.exists_lipschitzBoundedBySet_uniform_approx_of_equicontinuous`,
  `Metric.exists_pos_smul_lipschitzUnitSet_uniform_approx_of_equicontinuous`,
  `Metric.closure_span_lipschitzUnitSet_eq_uniformContinuousSubmodule`,
  `Metric.dense_span_lipschitzUnitSet_uniformContinuousSubmodule`: Pachl uniform approximation and
  density of $\mathrm{span}_{\mathbb{R}}(\mathrm{Lip}_1^1(X))$ in $\mathrm{UCB}(X, \mathbb{R})$.
* `IsometryEquiv.isInducing_restrict_of_dense`, `IsometryEquiv.isEmbedding_restrict_of_dense`,
  `IsometryEquiv.instSecondCountableTopology`,
  `IsometryEquiv.secondCountableTopology_of_separableSpace`: dense restriction and
  second-countability of `X ≃ᵢ X`.
* `IsometryEquiv.applyMulAction`, `IsometryEquiv.instIsIsometricSMul`,
  `IsometryEquiv.instContinuousSMul`, `IsIsometricSMul.toIsometryEquivHom`,
  `IsIsometricSMul.continuous_toIsometryEquivHom_iff_continuousSMul`,
  `IsIsometricSMul.continuousSMul_iff_forall_continuous_smul_right`, `IsIsometricSMul.pi`,
  `IsIsometricSMul.fin`: isometric group action bridges and finite supremum-metric powers.
* `Metric.exists_nonconst_mem_lipschitzUnitSet`, `Metric.clampedIdReal`, `Metric.cappedSqrtReal`,
  `Metric.coe_cappedSqrtReal_notMem_span_lipschitzUnitSet`, `IsometryEquiv.instNontrivialReal`:
  nontrivial positive and negative witnesses.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Metric

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  have h := le_abs_self (a - b); have h' := neg_abs_le (a - b)
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_le]; constructor <;> linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_le]; constructor <;> linarith
  · simp [min_eq_right hca, min_eq_right hcb]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h := le_abs_self (a - b); have h' := neg_abs_le (a - b)
  rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
  · simp [max_eq_right hca, max_eq_right hcb]
  · rw [max_eq_right hca, max_eq_left hbc, abs_le]; constructor <;> linarith
  · rw [max_eq_left hac, max_eq_right hcb, abs_le]; constructor <;> linarith
  · simp [max_eq_left hac, max_eq_left hbc]

/-! ### Bounded Lipschitz Function Sets, Compactness, Convexity, and Linear Span -/

section BoundedLipschitzSets
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

section Defs
variable (X)

/-- The set $\mathrm{Lip}_\ell(X)$ of functions `f : X → ℝ` with `|f x - f y| ≤ ℓ * dist x y`. -/
def lipschitzSet (ℓ : ℝ) : Set (X → ℝ) := {f | ∀ x y, |f x - f y| ≤ ℓ * dist x y}

lemma lipschitzSet_def (ℓ : ℝ) :
    lipschitzSet X ℓ = {f | ∀ x y, |f x - f y| ≤ ℓ * dist x y} := rfl

/-- The set $\mathrm{Lip}_\ell^\infty(X)$ of bounded $\ell$-Lipschitz functions `X → ℝ`. -/
def lipschitzBoundedSet (ℓ : ℝ) : Set (X → ℝ) :=
  {f | BddAbove (Set.range fun x ↦ |f x|) ∧ ∀ x y, |f x - f y| ≤ ℓ * dist x y}

lemma lipschitzBoundedSet_def (ℓ : ℝ) :
    lipschitzBoundedSet X ℓ =
      {f | BddAbove (Set.range fun x ↦ |f x|) ∧ ∀ x y, |f x - f y| ≤ ℓ * dist x y} := rfl

/-- The set $\mathrm{Lip}_\ell^r(X)$ of $\ell$-Lipschitz functions `X → ℝ` bounded by `r`. -/
def lipschitzBoundedBySet (ℓ r : ℝ) : Set (X → ℝ) :=
  {f | (∀ x, |f x| ≤ r) ∧ ∀ x y, |f x - f y| ≤ ℓ * dist x y}

lemma lipschitzBoundedBySet_def (ℓ r : ℝ) :
    lipschitzBoundedBySet X ℓ r = {f | (∀ x, |f x| ≤ r) ∧ ∀ x y, |f x - f y| ≤ ℓ * dist x y} := rfl

/-- The unit bounded Lipschitz ball $\mathrm{Lip}_1^1(X)$. -/
def lipschitzUnitSet : Set (X → ℝ) := lipschitzBoundedBySet X 1 1

lemma lipschitzUnitSet_def : lipschitzUnitSet X = lipschitzBoundedBySet X 1 1 := rfl

/-- The union $\mathrm{Lip}^\infty(X) := \bigcup_{\ell \ge 0} \mathrm{Lip}_\ell^\infty(X)$ of all
bounded Lipschitz real-valued functions on `X`. -/
def lipschitzUnionSet : Set (X → ℝ) := {f | ∃ ℓ : ℝ, 0 ≤ ℓ ∧ f ∈ lipschitzBoundedSet X ℓ}

lemma lipschitzUnionSet_def :
    lipschitzUnionSet X = {f | ∃ ℓ : ℝ, 0 ≤ ℓ ∧ f ∈ lipschitzBoundedSet X ℓ} := rfl

end Defs

@[simp, grind =] lemma mem_lipschitzSet_iff {ℓ : ℝ} {f : X → ℝ} :
    f ∈ lipschitzSet X ℓ ↔ ∀ x y, |f x - f y| ≤ ℓ * dist x y := Iff.rfl

@[simp, grind =] lemma mem_lipschitzBoundedSet_iff {ℓ : ℝ} {f : X → ℝ} :
    f ∈ lipschitzBoundedSet X ℓ ↔
      BddAbove (Set.range fun x ↦ |f x|) ∧ ∀ x y, |f x - f y| ≤ ℓ * dist x y := Iff.rfl

@[simp, grind =] lemma mem_lipschitzBoundedBySet_iff {ℓ r : ℝ} {f : X → ℝ} :
    f ∈ lipschitzBoundedBySet X ℓ r ↔ (∀ x, |f x| ≤ r) ∧ ∀ x y, |f x - f y| ≤ ℓ * dist x y :=
  Iff.rfl

@[simp, grind =] lemma mem_lipschitzUnitSet_iff {f : X → ℝ} :
    f ∈ lipschitzUnitSet X ↔ (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f x - f y| ≤ dist x y := by
  simp [lipschitzUnitSet_def]

@[simp, grind =] lemma mem_lipschitzUnionSet_iff {f : X → ℝ} :
    f ∈ lipschitzUnionSet X ↔ ∃ ℓ : ℝ, 0 ≤ ℓ ∧ f ∈ lipschitzBoundedSet X ℓ := Iff.rfl

variable (X) in
/-- Explicit indexed-union representation of `Metric.lipschitzUnionSet`. -/
theorem lipschitzUnionSet_eq_biUnion :
    lipschitzUnionSet X = ⋃ (ℓ : ℝ) (_ : 0 ≤ ℓ), lipschitzBoundedSet X ℓ := by
  ext f; simp only [mem_lipschitzUnionSet_iff, mem_iUnion, exists_prop]

/-- Every `f ∈ lipschitzSet X ℓ` is `LipschitzWith (Real.toNNReal ℓ)`, uniformly continuous, and
continuous. -/
theorem lipschitzWith_of_mem_lipschitzSet {ℓ : ℝ} {f : X → ℝ} (hf : f ∈ lipschitzSet X ℓ) :
    LipschitzWith (Real.toNNReal ℓ) f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    exact (hf x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal ℓ) dist_nonneg)

theorem uniformContinuous_of_mem_lipschitzSet {ℓ : ℝ} {f : X → ℝ} (hf : f ∈ lipschitzSet X ℓ) :
    UniformContinuous f := (lipschitzWith_of_mem_lipschitzSet hf).uniformContinuous

theorem continuous_of_mem_lipschitzSet {ℓ : ℝ} {f : X → ℝ} (hf : f ∈ lipschitzSet X ℓ) :
    Continuous f := (uniformContinuous_of_mem_lipschitzSet hf).continuous

theorem lipschitzWith_of_mem_lipschitzBoundedBySet {ℓ r : ℝ} {f : X → ℝ}
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) : LipschitzWith (Real.toNNReal ℓ) f :=
  lipschitzWith_of_mem_lipschitzSet hf.2

theorem lipschitzWith_of_mem_lipschitzUnitSet {f : X → ℝ} (hf : f ∈ lipschitzUnitSet X) :
    LipschitzWith 1 f := by
  simpa using lipschitzWith_of_mem_lipschitzBoundedBySet (ℓ := 1) (r := 1)
    (lipschitzUnitSet_def X ▸ hf)

/-- Inclusion chain $\mathrm{Lip}_1^1(X) \subseteq \mathrm{Lip}_\ell^r(X) \subseteq
\mathrm{Lip}_\ell^\infty(X) \subseteq \mathrm{Lip}_\ell(X), \mathrm{Lip}^\infty(X)$. -/
theorem lipschitzBoundedBySet_subset_lipschitzBoundedSet (ℓ r : ℝ) :
    lipschitzBoundedBySet X ℓ r ⊆ lipschitzBoundedSet X ℓ :=
  fun _ hf ↦ ⟨⟨r, by rintro _ ⟨x, rfl⟩; exact hf.1 x⟩, hf.2⟩

theorem lipschitzBoundedSet_subset_lipschitzSet (ℓ : ℝ) :
    lipschitzBoundedSet X ℓ ⊆ lipschitzSet X ℓ := fun _ hf ↦ hf.2

theorem lipschitzBoundedSet_subset_lipschitzUnionSet {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    lipschitzBoundedSet X ℓ ⊆ lipschitzUnionSet X := fun _ hf ↦ ⟨ℓ, hℓ, hf⟩

theorem lipschitzUnitSet_subset_lipschitzUnionSet :
    lipschitzUnitSet X ⊆ lipschitzUnionSet X :=
  (lipschitzBoundedBySet_subset_lipschitzBoundedSet 1 1).trans
    (lipschitzBoundedSet_subset_lipschitzUnionSet zero_le_one)

/-- Monotonicity of `Metric.lipschitzSet`, `lipschitzBoundedSet`, and `lipschitzBoundedBySet`. -/
theorem lipschitzSet_mono {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    lipschitzSet X ℓ₁ ⊆ lipschitzSet X ℓ₂ :=
  fun _ hf x y ↦ (hf x y).trans (mul_le_mul_of_nonneg_right hℓ dist_nonneg)

theorem lipschitzBoundedSet_mono {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    lipschitzBoundedSet X ℓ₁ ⊆ lipschitzBoundedSet X ℓ₂ :=
  fun _ hf ↦ ⟨hf.1, lipschitzSet_mono hℓ hf.2⟩

theorem lipschitzBoundedBySet_mono {ℓ₁ ℓ₂ r₁ r₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) (hr : r₁ ≤ r₂) :
    lipschitzBoundedBySet X ℓ₁ r₁ ⊆ lipschitzBoundedBySet X ℓ₂ r₂ :=
  fun _ hf ↦ ⟨fun x ↦ (hf.1 x).trans hr, lipschitzSet_mono hℓ hf.2⟩

/-- Constant maps with `|c| ≤ r` belong to `Metric.lipschitzBoundedBySet X ℓ r` for `0 ≤ ℓ`. -/
theorem const_mem_lipschitzBoundedBySet {c ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hc : |c| ≤ r) :
    (fun _ : X ↦ c) ∈ lipschitzBoundedBySet X ℓ r :=
  ⟨fun _ ↦ hc, fun _ _ ↦ by simp [mul_nonneg hℓ dist_nonneg]⟩

theorem zero_mem_lipschitzBoundedBySet {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    (0 : X → ℝ) ∈ lipschitzBoundedBySet X ℓ r :=
  ⟨fun _ ↦ by simpa using hr, fun _ _ ↦ by simp [mul_nonneg hℓ dist_nonneg]⟩

theorem zero_mem_lipschitzUnitSet : (0 : X → ℝ) ∈ lipschitzUnitSet X :=
  zero_mem_lipschitzBoundedBySet zero_le_one zero_le_one

/-- Negation and scalar multiplication on `Metric.lipschitzBoundedBySet`. -/
theorem neg_mem_lipschitzBoundedBySet {ℓ r : ℝ} {f : X → ℝ}
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) : -f ∈ lipschitzBoundedBySet X ℓ r := by
  refine ⟨fun x ↦ by simpa using hf.1 x, fun x y ↦ ?_⟩
  rw [show (-f) x - (-f) y = -(f x - f y) by simp [sub_eq_add_neg, add_comm], abs_neg]
  exact hf.2 x y

theorem smul_mem_lipschitzBoundedBySet {ℓ r : ℝ} {f : X → ℝ} (c : ℝ)
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) :
    c • f ∈ lipschitzBoundedBySet X (|c| * ℓ) (|c| * r) := by
  refine ⟨fun x ↦ by simpa [abs_mul] using mul_le_mul_of_nonneg_left (hf.1 x) (abs_nonneg c),
    fun x y ↦ ?_⟩
  calc |c * f x - c * f y| = |c| * |f x - f y| := by rw [← mul_sub, abs_mul]
    _ ≤ (|c| * ℓ) * dist x y := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.2 x y) (abs_nonneg c)

/-- Precomposition with an isometry preserves `Metric.lipschitzBoundedBySet` and `lipschitzUnitSet`.
-/
theorem comp_isometry_mem_lipschitzBoundedBySet {ℓ r : ℝ} {f : X → ℝ} {ι : Y → X}
    (hι : Isometry ι) (hf : f ∈ lipschitzBoundedBySet X ℓ r) :
    f ∘ ι ∈ lipschitzBoundedBySet Y ℓ r :=
  ⟨fun y ↦ hf.1 (ι y), fun y₁ y₂ ↦ by simpa [hι.dist_eq] using hf.2 (ι y₁) (ι y₂)⟩

theorem comp_isometry_mem_lipschitzUnitSet {f : X → ℝ} {ι : Y → X} (hι : Isometry ι)
    (hf : f ∈ lipschitzUnitSet X) : f ∘ ι ∈ lipschitzUnitSet Y := by
  rw [lipschitzUnitSet_def] at hf ⊢; exact comp_isometry_mem_lipschitzBoundedBySet hι hf

/-- Uniform equicontinuity of `lipschitzSet`, `lipschitzBoundedBySet`, and `lipschitzUnitSet`. -/
theorem uniformEquicontinuous_lipschitzSet (ℓ : ℝ) :
    UniformEquicontinuous ((↑) : lipschitzSet X ℓ → X → ℝ) :=
  uniformEquicontinuous_of_continuity_modulus (fun t ↦ (Real.toNNReal ℓ : ℝ) * t)
    (by simpa using (tendsto_id.const_mul (Real.toNNReal ℓ : ℝ) :
      Tendsto (fun t : ℝ ↦ (Real.toNNReal ℓ : ℝ) * t) (𝓝 0) (𝓝 ((Real.toNNReal ℓ : ℝ) * 0)))) _
    fun x y f ↦ (lipschitzWith_of_mem_lipschitzSet f.property).dist_le_mul x y

theorem uniformEquicontinuous_lipschitzBoundedBySet (ℓ r : ℝ) :
    UniformEquicontinuous ((↑) : lipschitzBoundedBySet X ℓ r → X → ℝ) :=
  (uniformEquicontinuous_lipschitzSet (X := X) ℓ).comp
    fun (f : lipschitzBoundedBySet X ℓ r) ↦ ⟨f.val, f.property.2⟩

theorem uniformEquicontinuous_lipschitzUnitSet :
    UniformEquicontinuous ((↑) : lipschitzUnitSet X → X → ℝ) :=
  uniformEquicontinuous_lipschitzBoundedBySet 1 1

section ConvexCompactSpan
variable (X)

/-- Convexity of $\mathrm{Lip}_\ell(X)$, $\mathrm{Lip}_\ell^\infty(X)$, $\mathrm{Lip}_\ell^r(X)$,
and $\mathrm{Lip}_1^1(X)$ in `X → ℝ`. -/
theorem convex_lipschitzSet (ℓ : ℝ) : Convex ℝ (lipschitzSet X ℓ) := by
  intro f hf g hg a b ha hb hab x y
  calc |(a * f x + b * g x) - (a * f y + b * g y)|
      = |a * (f x - f y) + b * (g x - g y)| := by ring_nf
    _ ≤ a * |f x - f y| + b * |g x - g y| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a * (f x - f y)) (b * (g x - g y))
    _ ≤ a * (ℓ * dist x y) + b * (ℓ * dist x y) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf x y) ha) (mul_le_mul_of_nonneg_left (hg x y) hb)
    _ = ℓ * dist x y := by linear_combination ℓ * dist x y * hab

theorem convex_lipschitzBoundedSet (ℓ : ℝ) : Convex ℝ (lipschitzBoundedSet X ℓ) := by
  rintro f ⟨⟨Mf, hMf⟩, hfL⟩ g ⟨⟨Mg, hMg⟩, hgL⟩ a b ha hb hab
  refine ⟨⟨a * Mf + b * Mg, ?_⟩, convex_lipschitzSet X ℓ hfL hgL ha hb hab⟩
  rintro _ ⟨x, rfl⟩
  calc |a * f x + b * g x| ≤ a * |f x| + b * |g x| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * f x) (b * g x)
    _ ≤ a * Mf + b * Mg := add_le_add (mul_le_mul_of_nonneg_left (hMf ⟨x, rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (hMg ⟨x, rfl⟩) hb)

theorem convex_lipschitzBoundedBySet (ℓ r : ℝ) : Convex ℝ (lipschitzBoundedBySet X ℓ r) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x ↦ ?_, convex_lipschitzSet X ℓ hf.2 hg.2 ha hb hab⟩
  calc |a * f x + b * g x| ≤ a * |f x| + b * |g x| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * f x) (b * g x)
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.1 x) ha) (mul_le_mul_of_nonneg_left (hg.1 x) hb)
    _ = r := by linear_combination r * hab

theorem convex_lipschitzUnitSet : Convex ℝ (lipschitzUnitSet X) :=
  convex_lipschitzBoundedBySet X 1 1

/-- Pointwise closedness of $\mathrm{Lip}_\ell(X)$, $\mathrm{Lip}_\ell^r(X)$, and
$\mathrm{Lip}_1^1(X)$ in the product topology on `X → ℝ`. -/
theorem isClosed_lipschitzSet (ℓ : ℝ) : IsClosed (lipschitzSet X ℓ) := by
  rw [show lipschitzSet X ℓ = ⋂ (x : X) (y : X), {f : X → ℝ | |f x - f y| ≤ ℓ * dist x y} by
    ext; simp]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_le (((continuous_apply x).sub (continuous_apply y)).abs) continuous_const

theorem isClosed_lipschitzBoundedBySet (ℓ r : ℝ) : IsClosed (lipschitzBoundedBySet X ℓ r) := by
  rw [show lipschitzBoundedBySet X ℓ r =
      (⋂ x : X, {f : X → ℝ | |f x| ≤ r}) ∩ lipschitzSet X ℓ by ext; simp]
  exact (isClosed_iInter fun x ↦ isClosed_le (continuous_apply x).abs continuous_const).inter
    (isClosed_lipschitzSet X ℓ)

theorem isClosed_lipschitzUnitSet : IsClosed (lipschitzUnitSet X) :=
  isClosed_lipschitzBoundedBySet X 1 1

/-- Tychonoff compactness of $\mathrm{Lip}_\ell^r(X)$ and $\mathrm{Lip}_1^1(X)$ in the topology of
pointwise convergence. -/
theorem isCompact_lipschitzBoundedBySet (ℓ r : ℝ) : IsCompact (lipschitzBoundedBySet X ℓ r) :=
  (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := -r) (b := r)).of_isClosed_subset
    (isClosed_lipschitzBoundedBySet X ℓ r) fun _ hf x _ ↦ abs_le.mp (hf.1 x)

theorem isCompact_lipschitzUnitSet : IsCompact (lipschitzUnitSet X) :=
  isCompact_lipschitzBoundedBySet X 1 1

end ConvexCompactSpan

/-- Every function in $\mathrm{Lip}_\ell^\infty(X)$ is a positive real multiple of an element of
$\mathrm{Lip}_1^1(X)$. -/
theorem exists_pos_smul_mem_lipschitzUnitSet_of_mem_lipschitzBoundedSet {ℓ : ℝ} {f : X → ℝ}
    (hf : f ∈ lipschitzBoundedSet X ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∃ g ∈ lipschitzUnitSet X, f = c • g := by
  obtain ⟨⟨M, hM⟩, hfL⟩ := hf
  let c : ℝ := max 1 (max M ℓ)
  have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_left 1 _)
  have hMc : M ≤ c := (le_max_left M ℓ).trans (le_max_right 1 _)
  have hℓc : ℓ ≤ c := (le_max_right M ℓ).trans (le_max_right 1 _)
  refine ⟨c, hc_pos, c⁻¹ • f, mem_lipschitzUnitSet_iff.mpr ⟨fun x ↦ ?_, fun x y ↦ ?_⟩,
    (smul_inv_smul₀ hc_pos.ne' f).symm⟩
  · simpa [abs_mul, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne'] using
      mul_le_mul_of_nonneg_left ((hM ⟨x, rfl⟩).trans hMc) (inv_nonneg.mpr hc_pos.le)
  · have hfxy := (hfL x y).trans (mul_le_mul_of_nonneg_right hℓc dist_nonneg)
    calc |c⁻¹ * f x - c⁻¹ * f y|
        = c⁻¹ * |f x - f y| := by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      _ ≤ c⁻¹ * (c * dist x y) := mul_le_mul_of_nonneg_left hfxy (inv_nonneg.mpr hc_pos.le)
      _ = dist x y := inv_mul_cancel_left₀ hc_pos.ne' _

section Span
variable (X)

/-- Every bounded Lipschitz function belongs to `Submodule.span ℝ (lipschitzUnitSet X)`. -/
theorem lipschitzBoundedSet_subset_span_lipschitzUnitSet (ℓ : ℝ) :
    lipschitzBoundedSet X ℓ ⊆ (Submodule.span ℝ (lipschitzUnitSet X) : Set (X → ℝ)) := by
  intro f hf
  obtain ⟨c, -, g, hg, rfl⟩ := exists_pos_smul_mem_lipschitzUnitSet_of_mem_lipschitzBoundedSet hf
  exact (Submodule.span ℝ (lipschitzUnitSet X)).smul_mem c (Submodule.subset_span hg)

theorem lipschitzUnionSet_subset_span_lipschitzUnitSet :
    lipschitzUnionSet X ⊆ (Submodule.span ℝ (lipschitzUnitSet X) : Set (X → ℝ)) := by
  rintro f ⟨ℓ, -, hf⟩; exact lipschitzBoundedSet_subset_span_lipschitzUnitSet X ℓ hf

/-- Algebraic span identity $\mathrm{span}_{\mathbb{R}}(\mathrm{Lip}^\infty(X)) =
\mathrm{span}_{\mathbb{R}}(\mathrm{Lip}_1^1(X))$. -/
theorem span_lipschitzUnionSet_eq_span_lipschitzUnitSet :
    Submodule.span ℝ (lipschitzUnionSet X) = Submodule.span ℝ (lipschitzUnitSet X) :=
  le_antisymm (Submodule.span_le.mpr (lipschitzUnionSet_subset_span_lipschitzUnitSet X))
    (Submodule.span_mono lipschitzUnitSet_subset_lipschitzUnionSet)

/-- The real linear span of $\mathrm{Lip}_1^1(X)$ is contained in $\mathrm{Lip}^\infty(X)$. -/
theorem span_lipschitzUnitSet_subset_lipschitzUnionSet :
    (Submodule.span ℝ (lipschitzUnitSet X) : Set (X → ℝ)) ⊆ lipschitzUnionSet X := by
  intro f hf
  refine Submodule.span_induction (p := fun g _ ↦ g ∈ lipschitzUnionSet X)
    (fun _ hg ↦ lipschitzUnitSet_subset_lipschitzUnionSet hg)
    ⟨0, le_rfl, lipschitzBoundedBySet_subset_lipschitzBoundedSet 0 0
      (zero_mem_lipschitzBoundedBySet le_rfl le_rfl)⟩ ?_ ?_ hf
  · rintro g₁ g₂ - - ⟨ℓ₁, hℓ₁, ⟨⟨M₁, hM₁⟩, hg₁⟩⟩ ⟨ℓ₂, hℓ₂, ⟨⟨M₂, hM₂⟩, hg₂⟩⟩
    refine ⟨ℓ₁ + ℓ₂, add_nonneg hℓ₁ hℓ₂, ⟨⟨M₁ + M₂, ?_⟩, fun x y ↦ ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact (abs_add_le (g₁ x) (g₂ x)).trans (add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩))
    · calc |(g₁ x + g₂ x) - (g₁ y + g₂ y)|
          ≤ |g₁ x - g₁ y| + |g₂ x - g₂ y| := by
            simpa [add_sub_add_comm] using abs_add_le (g₁ x - g₁ y) (g₂ x - g₂ y)
        _ ≤ (ℓ₁ + ℓ₂) * dist x y := by linarith [hg₁ x y, hg₂ x y]
  · rintro c g - ⟨ℓ, hℓ, ⟨⟨M, hM⟩, hg⟩⟩
    refine ⟨|c| * ℓ, mul_nonneg (abs_nonneg c) hℓ, ⟨⟨|c| * M, ?_⟩, fun x y ↦ ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) (abs_nonneg c)
    · calc |c * g x - c * g y| = |c| * |g x - g y| := by rw [← mul_sub, abs_mul]
        _ ≤ (|c| * ℓ) * dist x y := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hg x y) (abs_nonneg c)

end Span
end BoundedLipschitzSets

/-! ### Approximate McShane--Whitney Extension Along a Map -/

section McShaneApprox
variable {S X : Type*} [PseudoMetricSpace X]

/-- Truncated McShane--Whitney infimal convolution of `f : S → ℝ` along `φ : S → X` with slope `ℓ`
and upper cap `r`. Evaluates to `min (sInf (Set.range fun s ↦ f s + ℓ * dist (φ s) x)) r` when
`Nonempty S`, and to `0` when `S` is empty (avoiding empty-set `sInf` defaults). -/
noncomputable def mcShaneApprox (φ : S → X) (ℓ r : ℝ) (f : S → ℝ) (x : X) : ℝ :=
  @ite ℝ (Nonempty S) (Classical.propDecidable (Nonempty S))
    (min (sInf (Set.range fun s ↦ f s + ℓ * dist (φ s) x)) r) 0

lemma mcShaneApprox_def (φ : S → X) (ℓ r : ℝ) (f : S → ℝ) (x : X) :
    mcShaneApprox φ ℓ r f x =
      @ite ℝ (Nonempty S) (Classical.propDecidable (Nonempty S))
        (min (sInf (Set.range fun s ↦ f s + ℓ * dist (φ s) x)) r) 0 := rfl

@[simp] theorem mcShaneApprox_of_isEmpty [IsEmpty S] (φ : S → X) (ℓ r : ℝ) (f : S → ℝ) (x : X) :
    mcShaneApprox φ ℓ r f x = 0 := ite_eq_right (not_nonempty_iff.mpr ‹IsEmpty S›)

theorem mcShaneApprox_of_nonempty [Nonempty S] (φ : S → X) (ℓ r : ℝ) (f : S → ℝ) (x : X) :
    mcShaneApprox φ ℓ r f x = min (sInf (Set.range fun s ↦ f s + ℓ * dist (φ s) x)) r :=
  ite_eq_left ‹Nonempty S›

private lemma bddBelow_mcShaneRange (φ : S → X) {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) {f : S → ℝ}
    (hf : ∀ s, |f s| ≤ r) (x : X) : BddBelow (Set.range fun s ↦ f s + ℓ * dist (φ s) x) :=
  ⟨-r, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.mp (hf s)).1,
    mul_nonneg hℓ (dist_nonneg (x := φ s) (y := x))]⟩

/-- Whenever `0 ≤ ℓ`, `0 ≤ r`, and `∀ s, |f s| ≤ r`, `Metric.mcShaneApprox φ ℓ r f` belongs to
`Metric.lipschitzBoundedBySet X ℓ r`. -/
theorem mcShaneApprox_mem_lipschitzBoundedBySet (φ : S → X) {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r)
    {f : S → ℝ} (hf : ∀ s, |f s| ≤ r) :
    mcShaneApprox φ ℓ r f ∈ lipschitzBoundedBySet X ℓ r := by
  by_cases hS : Nonempty S
  · refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [mcShaneApprox_of_nonempty]
      have h_ge : -r ≤ sInf (Set.range fun s ↦ f s + ℓ * dist (φ s) x) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨s, rfl⟩
        linarith [(abs_le.mp (hf s)).1, mul_nonneg hℓ (dist_nonneg (x := φ s) (y := x))]
      exact abs_le.mpr ⟨le_min h_ge (by linarith), min_le_right _ r⟩
    · rw [mcShaneApprox_of_nonempty, mcShaneApprox_of_nonempty]
      let I : X → ℝ := fun z ↦ sInf (Set.range fun s ↦ f s + ℓ * dist (φ s) z)
      have hI_sub : ∀ a b : X, I a - I b ≤ ℓ * dist a b := fun a b ↦ by
        suffices h : I a - ℓ * dist a b ≤ I b by linarith
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨s, rfl⟩
        have hIa := csInf_le (bddBelow_mcShaneRange φ hℓ hf a) ⟨s, rfl⟩
        have htri : ℓ * dist (φ s) a ≤ ℓ * dist (φ s) b + ℓ * dist a b := by
          rw [← mul_add, dist_comm a b]; exact mul_le_mul_of_nonneg_left (dist_triangle _ b a) hℓ
        linarith
      exact (abs_min_sub_min_le (I x) (I y) r).trans
        (abs_sub_le_iff.mpr ⟨hI_sub x y, by simpa [dist_comm] using hI_sub y x⟩)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    rw [show mcShaneApprox φ ℓ r f = 0 from funext fun x ↦ mcShaneApprox_of_isEmpty φ ℓ r f x]
    exact zero_mem_lipschitzBoundedBySet hℓ hr

/-- Upper, lower, and pointwise error bounds for `Metric.mcShaneApprox` along `φ`. -/
theorem mcShaneApprox_comp_le (φ : S → X) {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) {f : S → ℝ}
    (hf : ∀ s, |f s| ≤ r) (s : S) : mcShaneApprox φ ℓ r f (φ s) ≤ f s := by
  have : Nonempty S := ⟨s⟩; rw [mcShaneApprox_of_nonempty]
  exact (min_le_left _ r).trans (by
    simpa using csInf_le (bddBelow_mcShaneRange φ hℓ hf (φ s)) ⟨s, rfl⟩)

theorem sub_le_mcShaneApprox_comp (φ : S → X) {ℓ r ε : ℝ} (hε : 0 ≤ ε) {f : S → ℝ}
    (hf : ∀ s, |f s| ≤ r) (hf_lip : ∀ s t, |f s - f t| ≤ ℓ * dist (φ s) (φ t) + ε) (s : S) :
    f s - ε ≤ mcShaneApprox φ ℓ r f (φ s) := by
  have : Nonempty S := ⟨s⟩; rw [mcShaneApprox_of_nonempty]
  refine le_min (le_csInf (Set.range_nonempty _) ?_) (by linarith [(abs_le.mp (hf s)).2])
  rintro _ ⟨t, rfl⟩; dsimp only
  have hst : f s - f t ≤ ℓ * dist (φ s) (φ t) + ε := (le_abs_self _).trans (hf_lip s t)
  rw [dist_comm (φ t) (φ s)]; linarith

theorem abs_sub_mcShaneApprox_comp_le (φ : S → X) {ℓ r ε : ℝ} (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε)
    {f : S → ℝ} (hf : ∀ s, |f s| ≤ r)
    (hf_lip : ∀ s t, |f s - f t| ≤ ℓ * dist (φ s) (φ t) + ε) (s : S) :
    |f s - mcShaneApprox φ ℓ r f (φ s)| ≤ ε :=
  abs_sub_le_iff.mpr ⟨by linarith [sub_le_mcShaneApprox_comp φ hε hf hf_lip s],
    by linarith [mcShaneApprox_comp_le φ hℓ hf s]⟩

/-- Approximate McShane--Whitney extension along `φ : S → X` with explicit amplitude `r ≥ 0`. -/
theorem exists_lipschitzBoundedBySet_approx_of_abs_le (φ : S → X) {ℓ r ε : ℝ} (hℓ : 0 ≤ ℓ)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) {f : S → ℝ} (hf : ∀ s, |f s| ≤ r)
    (hf_lip : ∀ s t, |f s - f t| ≤ ℓ * dist (φ s) (φ t) + ε) :
    ∃ F ∈ lipschitzBoundedBySet X ℓ r, ∀ s, |f s - F (φ s)| ≤ ε :=
  ⟨mcShaneApprox φ ℓ r f, mcShaneApprox_mem_lipschitzBoundedBySet φ hℓ hr hf,
    abs_sub_mcShaneApprox_comp_le φ hℓ hε hf hf_lip⟩

/-- Approximate McShane--Whitney extension along `φ : S → X` with sharp amplitude bound
`r = sSup (Set.range fun s ↦ |f s|)` (equal to `0` when `S` is empty). -/
theorem exists_lipschitzBoundedBySet_approx (φ : S → X) {ℓ ε : ℝ} (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε)
    {f : S → ℝ} (hf_bdd : BddAbove (Set.range fun s ↦ |f s|))
    (hf_lip : ∀ s t, |f s - f t| ≤ ℓ * dist (φ s) (φ t) + ε) :
    ∃ F ∈ lipschitzBoundedBySet X ℓ (sSup (Set.range fun s ↦ |f s|)),
      ∀ s, |f s - F (φ s)| ≤ ε :=
  exists_lipschitzBoundedBySet_approx_of_abs_le φ hℓ
    (Real.sSup_nonneg (by rintro _ ⟨s, rfl⟩; exact abs_nonneg (f s))) hε
    (fun s ↦ le_csSup hf_bdd ⟨s, rfl⟩) hf_lip

/-- Approximate McShane--Whitney extension into $\mathrm{Lip}_\ell^\infty(X)$. -/
theorem exists_lipschitzBoundedSet_approx (φ : S → X) {ℓ ε : ℝ} (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε)
    {f : S → ℝ} (hf_bdd : BddAbove (Set.range fun s ↦ |f s|))
    (hf_lip : ∀ s t, |f s - f t| ≤ ℓ * dist (φ s) (φ t) + ε) :
    ∃ F ∈ lipschitzBoundedSet X ℓ, ∀ s, |f s - F (φ s)| ≤ ε := by
  obtain ⟨F, hF, happrox⟩ := exists_lipschitzBoundedBySet_approx φ hℓ hε hf_bdd hf_lip
  exact ⟨F, lipschitzBoundedBySet_subset_lipschitzBoundedSet _ _ hF, happrox⟩

end McShaneApprox

/-! ### Pachl Uniform Approximation and Density in Bounded Uniformly Continuous Functions -/

section UniformApproximation
variable {X : Type*} [PseudoMetricSpace X]

/-- **Pachl's uniform Lipschitz approximation theorem.** If `H : Set (X → ℝ)` is uniformly bounded
by `M` and uniformly equicontinuous on `X`, then for every `ε > 0` there exists `r > 0` such that
every `f ∈ H` is uniformly within `ε` of some `F ∈ lipschitzBoundedBySet X r M`. -/
theorem exists_lipschitzBoundedBySet_uniform_approx_of_equicontinuous {H : Set (X → ℝ)} {M : ℝ}
    (hbdd : ∀ f ∈ H, ∀ x, |f x| ≤ M) (hequi : UniformEquicontinuous ((↑) : H → X → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ H, ∃ F ∈ lipschitzBoundedBySet X r M, ∀ x, |f x - F x| ≤ ε := by
  by_cases hH : H.Nonempty
  · by_cases hX : Nonempty X
    · obtain ⟨f₀, hf₀⟩ := hH; obtain ⟨x₀⟩ := hX
      have hM : 0 ≤ M := (abs_nonneg (f₀ x₀)).trans (hbdd f₀ hf₀ x₀)
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp hequi ε hε
      let r : ℝ := max 1 (2 * M / δ)
      have hr_pos : 0 < r := zero_lt_one.trans_le (le_max_left 1 _)
      refine ⟨r, hr_pos, fun f hf ↦ exists_lipschitzBoundedBySet_approx_of_abs_le (φ := id)
        hr_pos.le hM hε.le (hbdd f hf) fun x y ↦ ?_⟩
      change |f x - f y| ≤ r * dist x y + ε
      by_cases hxy : dist x y < δ
      · have hlt : |f x - f y| < ε := by simpa [Real.dist_eq] using hmod x y hxy ⟨f, hf⟩
        linarith [mul_nonneg hr_pos.le (dist_nonneg (x := x) (y := y))]
      · push Not at hxy
        have hsum : |f x - f y| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hbdd f hf x, hbdd f hf y])
        have hmul : 2 * M ≤ r * dist x y :=
          calc 2 * M = (2 * M / δ) * δ := (div_mul_cancel₀ (2 * M) hδ.ne').symm
            _ ≤ r * δ := mul_le_mul_of_nonneg_right (le_max_right 1 _) hδ.le
            _ ≤ r * dist x y := mul_le_mul_of_nonneg_left hxy hr_pos.le
        linarith
    · have : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨1, zero_lt_one, fun _ _ ↦
        ⟨0, ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hH; subst hH
    exact ⟨1, zero_lt_one, fun _ hf ↦ False.elim hf⟩

/-- Rescaled form of `exists_lipschitzBoundedBySet_uniform_approx_of_equicontinuous` using a single
positive multiple `r • lipschitzUnitSet X`. -/
theorem exists_pos_smul_lipschitzUnitSet_uniform_approx_of_equicontinuous {H : Set (X → ℝ)}
    {M : ℝ} (hbdd : ∀ f ∈ H, ∀ x, |f x| ≤ M)
    (hequi : UniformEquicontinuous ((↑) : H → X → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ H, ∃ g ∈ lipschitzUnitSet X, ∀ x, |f x - r * g x| ≤ ε := by
  obtain ⟨r₀, hr₀, happrox⟩ :=
    exists_lipschitzBoundedBySet_uniform_approx_of_equicontinuous hbdd hequi hε
  let r : ℝ := max r₀ M
  have hr_pos : 0 < r := hr₀.trans_le (le_max_left r₀ M)
  refine ⟨r, hr_pos, fun f hf ↦ ?_⟩
  obtain ⟨F, hF, hF_err⟩ := happrox f hf
  refine ⟨r⁻¹ • F, mem_lipschitzUnitSet_iff.mpr ⟨fun x ↦ ?_, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · have hFx : |F x| ≤ r := (hF.1 x).trans (le_max_right r₀ M)
    simpa [abs_mul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne'] using
      mul_le_mul_of_nonneg_left hFx (inv_nonneg.mpr hr_pos.le)
  · have hFxy := (hF.2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left r₀ M) dist_nonneg)
    calc |r⁻¹ * F x - r⁻¹ * F y|
        = r⁻¹ * |F x - F y| := by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      _ ≤ r⁻¹ * (r * dist x y) := mul_le_mul_of_nonneg_left hFxy (inv_nonneg.mpr hr_pos.le)
      _ = dist x y := inv_mul_cancel_left₀ hr_pos.ne' _
  · simpa [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr_pos.ne'] using hF_err x

/-- Bundle `f ∈ lipschitzBoundedBySet X ℓ r` as an element of `X →ᵇ ℝ`. -/
noncomputable def ofLipschitzBoundedBy {ℓ r : ℝ} (f : X → ℝ)
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f (continuous_of_mem_lipschitzSet hf.2)
    (max r 0) fun x ↦ (hf.1 x).trans (le_max_left r 0)

lemma ofLipschitzBoundedBy_def {ℓ r : ℝ} (f : X → ℝ) (hf : f ∈ lipschitzBoundedBySet X ℓ r) :
    ofLipschitzBoundedBy f hf =
      BoundedContinuousFunction.ofNormedAddCommGroup f (continuous_of_mem_lipschitzSet hf.2)
        (max r 0) (fun x ↦ (hf.1 x).trans (le_max_left r 0)) := rfl

@[simp, grind =] theorem coe_ofLipschitzBoundedBy {ℓ r : ℝ} (f : X → ℝ)
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) : (ofLipschitzBoundedBy f hf : X → ℝ) = f := rfl

@[simp, grind =] theorem ofLipschitzBoundedBy_apply {ℓ r : ℝ} (f : X → ℝ)
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) (x : X) : ofLipschitzBoundedBy f hf x = f x := rfl

/-- Every bundled `ofLipschitzBoundedBy f hf` belongs to `uniformContinuousSubmodule ℝ X ℝ`. -/
theorem ofLipschitzBoundedBy_mem_uniformContinuousSubmodule {ℓ r : ℝ} (f : X → ℝ)
    (hf : f ∈ lipschitzBoundedBySet X ℓ r) :
    ofLipschitzBoundedBy f hf ∈ BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr
    (uniformContinuous_of_mem_lipschitzSet hf.2)

variable (X) in
/-- Supremum-norm closure in `X →ᵇ ℝ` of the real linear span of $\mathrm{Lip}_1^1(X)$ equals
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
theorem closure_span_lipschitzUnitSet_eq_uniformContinuousSubmodule :
    closure (Submodule.span ℝ {f : X →ᵇ ℝ | (f : X → ℝ) ∈ lipschitzUnitSet X} : Set (X →ᵇ ℝ)) =
      (BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ : Set (X →ᵇ ℝ)) := by
  let U := BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ
  let S : Set (X →ᵇ ℝ) := {f : X →ᵇ ℝ | (f : X → ℝ) ∈ lipschitzUnitSet X}
  refine Subset.antisymm (closure_minimal (Submodule.span_le.mpr fun f hf ↦
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule f).mpr
      (lipschitzWith_of_mem_lipschitzUnitSet hf).uniformContinuous) U.isClosed) fun f hf ↦ ?_
  have hf_uc := (BoundedContinuousFunction.mem_uniformContinuousSubmodule f).mp hf
  rw [Metric.mem_closure_iff]; intro ε hε
  have hequi : UniformEquicontinuous ((↑) : ({(f : X → ℝ)} : Set (X → ℝ)) → X → ℝ) :=
    Metric.uniformEquicontinuous_iff.mpr fun η hη ↦
      let ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη
      ⟨δ, hδ, fun _ _ hxy ⟨_, hg⟩ ↦ hg ▸ hmod hxy⟩
  have hbdd : ∀ g ∈ ({(f : X → ℝ)} : Set (X → ℝ)), ∀ x, |g x| ≤ ‖f‖ := by
    rintro g rfl x; exact f.norm_coe_le_norm x
  obtain ⟨r, -, happrox⟩ := exists_pos_smul_lipschitzUnitSet_uniform_approx_of_equicontinuous
    hbdd hequi (half_pos hε)
  obtain ⟨g, hg, hg_err⟩ := happrox f rfl
  let g_bcf : X →ᵇ ℝ := ofLipschitzBoundedBy g (lipschitzUnitSet_def X ▸ hg)
  refine ⟨r • g_bcf, (Submodule.span ℝ S).smul_mem r (Submodule.subset_span hg),
    lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
      (half_lt_self hε)⟩
  simpa [Real.dist_eq, g_bcf] using hg_err x

variable (X) in
/-- The real linear span of $\mathrm{Lip}_1^1(X)$ inside
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ` is uniformly dense. -/
theorem dense_span_lipschitzUnitSet_uniformContinuousSubmodule :
    Dense (Submodule.span ℝ
      {f : BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ |
        ((f : X →ᵇ ℝ) : X → ℝ) ∈ lipschitzUnitSet X} :
      Set (BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ)) := by
  let U := BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ
  let S₀ : Set U := {f : U | ((f : X →ᵇ ℝ) : X → ℝ) ∈ lipschitzUnitSet X}
  let S₁ : Set (X →ᵇ ℝ) := {h : X →ᵇ ℝ | (h : X → ℝ) ∈ lipschitzUnitSet X}
  intro f; rw [Metric.mem_closure_iff]; intro ε hε
  have hf_mem : (f : X →ᵇ ℝ) ∈ closure (Submodule.span ℝ S₁ : Set (X →ᵇ ℝ)) := by
    rw [closure_span_lipschitzUnitSet_eq_uniformContinuousSubmodule]; exact f.property
  obtain ⟨h, hh_span, hh_dist⟩ := Metric.mem_closure_iff.mp hf_mem ε hε
  obtain ⟨u, hu_mem, hu_coe⟩ : ∃ u ∈ Submodule.span ℝ S₀, (u : X →ᵇ ℝ) = h := by
    refine Submodule.span_induction
      (p := fun k _ ↦ ∃ u ∈ Submodule.span ℝ S₀, (u : X →ᵇ ℝ) = k) ?_
      ⟨0, Submodule.zero_mem _, rfl⟩ ?_ ?_ hh_span
    · exact fun k hk ↦ ⟨⟨k, (BoundedContinuousFunction.mem_uniformContinuousSubmodule k).mpr
        (lipschitzWith_of_mem_lipschitzUnitSet hk).uniformContinuous⟩,
        Submodule.subset_span hk, rfl⟩
    · rintro _ _ - - ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, rfl⟩
    · rintro c _ - ⟨u, hu, rfl⟩
      exact ⟨c • u, (Submodule.span ℝ S₀).smul_mem c hu, rfl⟩
  exact ⟨u, hu_mem, by simpa [Subtype.dist_eq, hu_coe] using hh_dist⟩

end UniformApproximation
end Metric

/-! ### Separable Isometry Groups and Continuous Isometric Group Actions -/

namespace IsometryEquiv
section DenseRestriction

/-- Restricting isometric equivalences `α ≃ᵢ β` to a dense subset `S : Set α` is a topological
inducing map into the product space `S → β` of pointwise convergence. -/
theorem isInducing_restrict_of_dense {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {S : Set α} (hS : Dense S) : IsInducing (fun (e : α ≃ᵢ β) (s : S) ↦ e s.val) := by
  let res : (α ≃ᵢ β) → S → β := fun e s ↦ e s.val
  have hcont : Continuous res := continuous_pi_iff.mpr fun s ↦ continuous_iff.mp continuous_id s.val
  rw [isInducing_iff_nhds]; intro e₀
  refine le_antisymm (tendsto_iff_comap.mp (hcont.tendsto e₀)) ?_
  change Tendsto id (comap res (𝓝 (res e₀))) (𝓝 e₀)
  rw [tendsto_nhds_iff]; intro x; rw [EMetric.tendsto_nhds]; intro ε hε
  let δ : ℝ≥0∞ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) one_pos
  have h3δ : δ + δ + δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | _
    · exact le_top
    · have hle : δ ≤ ε / 3 := min_le_left _ _
      calc δ + δ + δ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hle hle) hle
        _ = 3 * (ε / 3) := by ring
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  obtain ⟨s, hs_ball, hsS⟩ :=
    hS.inter_open_nonempty (Metric.eball x δ) Metric.isOpen_eball ⟨x, Metric.mem_eball_self hδ_pos⟩
  have hsx : edist s x < δ := Metric.mem_eball.mp hs_ball
  let s' : S := ⟨s, hsS⟩
  have h_ev : (fun g : S → β ↦ g s') ⁻¹' Metric.eball (res e₀ s') δ ∈ 𝓝 (res e₀) :=
    (continuous_apply s').continuousAt.preimage_mem_nhds
      (Metric.eball_mem_nhds (res e₀ s') hδ_pos)
  filter_upwards [preimage_mem_comap h_ev] with e he
  have hes : edist (e s) (e₀ s) < δ := Metric.mem_eball.mp he
  calc edist (e x) (e₀ x)
      ≤ edist (e x) (e s) + edist (e s) (e₀ s) + edist (e₀ s) (e₀ x) := edist_triangle4 _ _ _ _
    _ = edist s x + edist (e s) (e₀ s) + edist s x := by
        rw [e.edist_eq, e₀.edist_eq, edist_comm x s]
    _ < δ + δ + δ := ENNReal.add_lt_add (ENNReal.add_lt_add hsx hes) hsx
    _ ≤ ε := h3δ

/-- When `β` is an extended metric space, restricting `α ≃ᵢ β` to a dense subset `S : Set α` is a
topological embedding into `S → β`. -/
theorem isEmbedding_restrict_of_dense {α β : Type*} [PseudoEMetricSpace α] [EMetricSpace β]
    {S : Set α} (hS : Dense S) : IsEmbedding (fun (e : α ≃ᵢ β) (s : S) ↦ e s.val) :=
  ⟨isInducing_restrict_of_dense hS, fun e₁ e₂ h ↦ ext fun x ↦
    (isClosed_eq e₁.continuous e₂.continuous).closure_subset_iff.mpr
      (fun s hs ↦ congrFun h ⟨s, hs⟩) (hS x)⟩

/-- If `α` is separable and `β` is second-countable, `α ≃ᵢ β` with the compact-open (= pointwise)
topology is second-countable. -/
instance instSecondCountableTopology {α β : Type*} [PseudoEMetricSpace α] [SeparableSpace α]
    [PseudoEMetricSpace β] [SecondCountableTopology β] : SecondCountableTopology (α ≃ᵢ β) := by
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense α
  have : Countable S := hS_cnt.to_subtype
  exact (isInducing_restrict_of_dense hS_dense).secondCountableTopology

/-- The isometry group `X ≃ᵢ X` of any separable pseudometric space `X` is second-countable. -/
theorem secondCountableTopology_of_separableSpace (X : Type*) [PseudoMetricSpace X]
    [SeparableSpace X] : SecondCountableTopology (X ≃ᵢ X) := inferInstance

end DenseRestriction

section EvaluationAction
variable {α : Type*} [PseudoEMetricSpace α]

/-- The evaluation action of `α ≃ᵢ α` on `α` is faithful, isometric, and jointly continuous. -/
instance applyMulAction : MulAction (α ≃ᵢ α) α where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =] theorem smul_def (e : α ≃ᵢ α) (x : α) : e • x = e x := rfl

instance applyFaithfulSMul : FaithfulSMul (α ≃ᵢ α) α := ⟨fun h ↦ ext h⟩

instance instIsIsometricSMul : IsIsometricSMul (α ≃ᵢ α) α := ⟨fun e ↦ e.isometry⟩

instance instContinuousSMul : ContinuousSMul (α ≃ᵢ α) α := ⟨continuous_eval⟩

end EvaluationAction
end IsometryEquiv

namespace IsIsometricSMul
section GroupHom

/-- Canonical group homomorphism `G →* (X ≃ᵢ X)` sending `g : G` to `IsometryEquiv.constSMul g`. -/
def toIsometryEquivHom (G X : Type*) [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] : G →* (X ≃ᵢ X) where
  toFun := IsometryEquiv.constSMul
  map_one' := IsometryEquiv.ext fun x ↦ one_smul G x
  map_mul' g h := IsometryEquiv.ext fun x ↦ mul_smul g h x

lemma toIsometryEquivHom_def (G X : Type*) [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] :
    toIsometryEquivHom G X =
      { toFun := IsometryEquiv.constSMul
        map_one' := IsometryEquiv.ext fun x ↦ one_smul G x
        map_mul' := fun g h ↦ IsometryEquiv.ext fun x ↦ mul_smul g h x } := rfl

variable {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

@[simp, grind =] theorem toIsometryEquivHom_apply (g : G) :
    toIsometryEquivHom G X g = IsometryEquiv.constSMul g := rfl

theorem toIsometryEquivHom_apply_apply (g : G) (x : X) :
    toIsometryEquivHom G X g x = g • x := rfl

/-- `IsIsometricSMul.toIsometryEquivHom G X` is injective if and only if `FaithfulSMul G X`. -/
theorem injective_toIsometryEquivHom_iff_faithfulSMul :
    Injective (toIsometryEquivHom G X) ↔ FaithfulSMul G X :=
  ⟨fun hinj ↦ ⟨fun h ↦ hinj (IsometryEquiv.ext h)⟩,
    fun hfaith _ _ h ↦ hfaith.eq_of_smul_eq_smul fun x ↦ congr($h x)⟩

theorem toIsometryEquivHom_injective [FaithfulSMul G X] : Injective (toIsometryEquivHom G X) :=
  injective_toIsometryEquivHom_iff_faithfulSMul.mpr inferInstance

variable (X) in
@[simp] theorem toIsometryEquivHom_self :
    toIsometryEquivHom (X ≃ᵢ X) X = MonoidHom.id (X ≃ᵢ X) :=
  MonoidHom.ext fun _ ↦ IsometryEquiv.ext fun _ ↦ rfl

@[simp] theorem toIsometryEquivHom_subgroup (H : Subgroup (X ≃ᵢ X)) :
    toIsometryEquivHom H X = H.subtype :=
  MonoidHom.ext fun _ ↦ IsometryEquiv.ext fun _ ↦ rfl

/-- Given a topology on `G`, `IsIsometricSMul.toIsometryEquivHom G X` is continuous if and only if
`ContinuousSMul G X`, which in turn is equivalent to separate continuity in `G`. -/
theorem continuous_toIsometryEquivHom_iff_continuousSMul [TopologicalSpace G] :
    Continuous (toIsometryEquivHom G X) ↔ ContinuousSMul G X :=
  ⟨fun hc ↦ ⟨(hc.comp continuous_fst).eval continuous_snd⟩,
    fun _ ↦ IsometryEquiv.continuous_iff.mpr fun _ ↦ continuous_id.smul continuous_const⟩

theorem continuous_toIsometryEquivHom [TopologicalSpace G] [ContinuousSMul G X] :
    Continuous (toIsometryEquivHom G X) :=
  continuous_toIsometryEquivHom_iff_continuousSMul.mpr inferInstance

theorem continuousSMul_iff_forall_continuous_smul_right [TopologicalSpace G] :
    ContinuousSMul G X ↔ ∀ x : X, Continuous (fun g : G ↦ g • x) := by
  rw [← continuous_toIsometryEquivHom_iff_continuousSMul, IsometryEquiv.continuous_iff]; rfl

end GroupHom

section FiniteProducts

/-- Coordinatewise action on a finite dependent product `∀ i, X i` with the supremum extended
pseudometric is isometric whenever each factor action is isometric. -/
protected theorem pi {M ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, PseudoEMetricSpace (X i)]
    [∀ i, SMul M (X i)] [∀ i, IsIsometricSMul M (X i)] : IsIsometricSMul M (∀ i, X i) :=
  inferInstance

/-- Coordinatewise action on `Fin n → X` with the supremum extended pseudometric is isometric
whenever `M` acts by isometries on `X`. -/
protected theorem fin {M X : Type*} (n : ℕ) [PseudoEMetricSpace X] [SMul M X]
    [IsIsometricSMul M X] : IsIsometricSMul M (Fin n → X) := inferInstance

/-- Continuity of the induced homomorphism `G →* ((Fin n → X) ≃ᵢ (Fin n → X))` for any continuous
isometric action of `G` on `X`. -/
theorem continuous_toIsometryEquivHom_fin {G X : Type*} (n : ℕ) [Group G] [TopologicalSpace G]
    [PseudoEMetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X] :
    Continuous (toIsometryEquivHom G (Fin n → X)) := continuous_toIsometryEquivHom

end FiniteProducts
end IsIsometricSMul

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

namespace Metric
section Witnesses

/-- On every nontrivial metric space `X`, `lipschitzUnitSet X` contains a nonconstant function. -/
theorem exists_nonconst_mem_lipschitzUnitSet (X : Type*) [MetricSpace X] [Nontrivial X] :
    ∃ f ∈ lipschitzUnitSet X, ∃ x y : X, f x ≠ f y := by
  obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne X
  let f : X → ℝ := fun x ↦ min 1 (dist x x₀)
  refine ⟨f, mem_lipschitzUnitSet_iff.mpr ⟨fun x ↦ ?_, fun x y ↦ ?_⟩, x₀, y₀, ?_⟩
  · exact abs_le.mpr ⟨by linarith [le_min zero_le_one (dist_nonneg (x := x) (y := x₀))],
      min_le_left 1 _⟩
  · calc |min 1 (dist x x₀) - min 1 (dist y x₀)|
        = |min (dist x x₀) 1 - min (dist y x₀) 1| := by rw [min_comm 1, min_comm 1]
      _ ≤ dist x y := (abs_min_sub_min_le _ _ 1).trans (abs_dist_sub_le x y x₀)
  · have hfx₀ : f x₀ = 0 := by simp [f]
    exact (hfx₀ ▸ lt_min zero_lt_one (dist_pos.mpr hne.symm)).ne

/-- Clamped identity `x ↦ max (-1) (min 1 x)` on `ℝ`. -/
def clampedIdReal (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma clampedIdReal_def (x : ℝ) : clampedIdReal x = max (-1) (min 1 x) := rfl

@[simp, grind =] theorem clampedIdReal_neg_one : clampedIdReal (-1) = -1 := by
  norm_num [clampedIdReal_def]

@[simp, grind =] theorem clampedIdReal_one : clampedIdReal 1 = 1 := by
  norm_num [clampedIdReal_def]

/-- `Metric.clampedIdReal` is a nonconstant member of `lipschitzUnitSet ℝ`. -/
theorem clampedIdReal_mem_lipschitzUnitSet : clampedIdReal ∈ lipschitzUnitSet ℝ := by
  rw [mem_lipschitzUnitSet_iff]
  refine ⟨fun x ↦ abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 x)⟩,
    fun x y ↦ ?_⟩
  calc |clampedIdReal x - clampedIdReal y|
      ≤ |min 1 x - min 1 y| := abs_max_sub_max_le (min 1 x) (min 1 y) (-1)
    _ = |min x 1 - min y 1| := by rw [min_comm 1, min_comm 1]
    _ ≤ dist x y := (Real.dist_eq x y) ▸ abs_min_sub_min_le x y 1

/-- Scaling `Metric.clampedIdReal` by `2` does not belong to `lipschitzUnitSet ℝ`. -/
theorem two_smul_clampedIdReal_notMem_lipschitzUnitSet :
    (2 : ℝ) • clampedIdReal ∉ lipschitzUnitSet ℝ := fun h ↦ by
  have h1 := (mem_lipschitzUnitSet_iff.mp h).1 1
  simp only [Pi.smul_apply, smul_eq_mul, clampedIdReal_one, mul_one] at h1; norm_num at h1

/-- The identity on `ℝ` belongs to `lipschitzSet ℝ 1` but not to `lipschitzUnionSet ℝ`. -/
theorem id_notMem_lipschitzUnionSet : (id : ℝ → ℝ) ∉ lipschitzUnionSet ℝ := by
  rintro ⟨_, -, ⟨M, hM⟩, -⟩
  have hpos : 0 < max 0 M + 1 := by positivity
  have hlt : M < |id (max 0 M + 1)| := by
    rw [id_eq, abs_of_pos hpos]; linarith [le_max_right (0 : ℝ) M]
  exact hlt.not_ge (hM ⟨max 0 M + 1, rfl⟩)

private lemma abs_sqrt_sub_sqrt_le_sqrt_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
  refine Real.le_sqrt_of_sq_le ?_
  have hmul : b ≤ Real.sqrt a * Real.sqrt b :=
    (Real.mul_self_sqrt hb).symm.le.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b))
  calc (Real.sqrt a - Real.sqrt b) ^ 2
      = Real.sqrt a * Real.sqrt a + Real.sqrt b * Real.sqrt b - 2 * (Real.sqrt a * Real.sqrt b) :=
        by ring
    _ = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
        rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    _ ≤ a - b := by linarith

/-- The bounded $1/2$-Hölder function `x ↦ √(min 1 |x|)` on `ℝ`, bundled in `ℝ →ᵇ ℝ`. -/
noncomputable def cappedSqrtReal : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ Real.sqrt (min 1 |x|))
    (Real.continuous_sqrt.comp (continuous_const.min continuous_abs)) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (min_le_left 1 |x|)

@[simp, grind =] theorem cappedSqrtReal_apply (x : ℝ) :
    cappedSqrtReal x = Real.sqrt (min 1 |x|) := rfl

/-- `Metric.cappedSqrtReal` belongs to `BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ`.
-/
theorem cappedSqrtReal_mem_uniformContinuousSubmodule :
    cappedSqrtReal ∈ BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ := by
  rw [BoundedContinuousFunction.mem_uniformContinuousSubmodule, Metric.uniformContinuous_iff]
  intro ε hε; refine ⟨ε ^ 2, sq_pos_of_pos hε, fun {x y} hxy ↦ ?_⟩
  rw [Real.dist_eq, cappedSqrtReal_apply, cappedSqrtReal_apply]
  have h1 := abs_sqrt_sub_sqrt_le_sqrt_abs (le_min zero_le_one (abs_nonneg x))
    (le_min zero_le_one (abs_nonneg y))
  have h2 : |min 1 |x| - min 1 (|y|)| ≤ |x - y| :=
    calc |min 1 |x| - min 1 (|y|)| = |min |x| 1 - min |y| 1| := by rw [min_comm 1, min_comm 1]
      _ ≤ |(|x| - |y|)| := abs_min_sub_min_le |x| |y| 1
      _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  calc |Real.sqrt (min 1 |x|) - Real.sqrt (min 1 |y|)|
      ≤ Real.sqrt |x - y| := h1.trans (Real.sqrt_le_sqrt h2)
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) (by simpa [Real.dist_eq] using hxy)
    _ = ε := Real.sqrt_sq hε.le

/-- `Metric.cappedSqrtReal` does not belong to `Submodule.span ℝ (lipschitzUnitSet ℝ)`, witnessing
that $\mathrm{span}_{\mathbb{R}}(\mathrm{Lip}_1^1(\mathbb{R})) \subsetneq
\mathrm{UCB}(\mathbb{R}, \mathbb{R})$. -/
theorem coe_cappedSqrtReal_notMem_span_lipschitzUnitSet :
    (cappedSqrtReal : ℝ → ℝ) ∉ Submodule.span ℝ (lipschitzUnitSet ℝ) := by
  intro hmem
  obtain ⟨ℓ, hℓ, -, hlip⟩ := span_lipschitzUnitSet_subset_lipschitzUnionSet ℝ hmem
  have hpos : 0 < ℓ + 1 := by linarith
  have hinv_le : (ℓ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let x : ℝ := (ℓ + 1)⁻¹ ^ 2
  have hx_pos : 0 < x := by positivity
  have hx_le_one : x ≤ 1 := by nlinarith [inv_nonneg.mpr hpos.le]
  have hval : cappedSqrtReal x = (ℓ + 1)⁻¹ := by
    rw [cappedSqrtReal_apply, abs_of_pos hx_pos, min_eq_right hx_le_one,
      Real.sqrt_sq (inv_nonneg.mpr hpos.le)]
  have hbound := hlip x 0
  rw [hval, show cappedSqrtReal 0 = 0 by simp, sub_zero, Real.dist_eq, sub_zero,
    abs_of_pos (inv_pos.mpr hpos), abs_of_pos hx_pos] at hbound
  have hstrict : ℓ * x < (ℓ + 1)⁻¹ :=
    calc ℓ * ((ℓ + 1)⁻¹ ^ 2)
        < (ℓ + 1) * ((ℓ + 1)⁻¹ ^ 2) := mul_lt_mul_of_pos_right (by linarith) hx_pos
      _ = (ℓ + 1)⁻¹ := by field_simp [hpos.ne']
  exact hstrict.not_ge hbound

end Witnesses
end Metric

namespace IsometryEquiv

/-- The isometry group `ℝ ≃ᵢ ℝ` of the real line is nontrivial. -/
instance instNontrivialReal : Nontrivial (ℝ ≃ᵢ ℝ) :=
  ⟨⟨IsometryEquiv.refl ℝ, IsometryEquiv.neg ℝ, fun h ↦ by
    have h1 : (IsometryEquiv.refl ℝ) (1 : ℝ) = (IsometryEquiv.neg ℝ) (1 : ℝ) := congr($h 1)
    change (1 : ℝ) = -1 at h1; norm_num at h1⟩⟩

end IsometryEquiv
