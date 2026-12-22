module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Coordinatewise Unbiased Stochastic Sparsification

Foundational probability and encoding theory for coordinatewise unbiased stochastic sparsification
(Wangni et al., NeurIPS 2018) on `EuclideanSpace ℝ ι` over a finite index type `ι`:

- **Product Bernoulli mask law (`Optimization.bernoulliMaskLaw`)**: product probability measure on
  `ι → ℝ` whose coordinates are independent Bernoulli variables `Ber(1, 0, p i)` (clamped to
  `[0, 1]`), with exact coordinate expectation `p i`, variance `p i * (1 - p i)`, and mutual /
  pairwise coordinate independence.
- **Unbiased stochastic sparsifier (`Optimization.stochasticSparsify`)**: coordinatewise rescaled
  masking `WithLp.toLp 2 (fun i ↦ ω i * (g i / p i))`, together with measurability
  `Optimization.measurable_stochasticSparsify`, integrability
  `Optimization.integrable_stochasticSparsify`, exact unbiasedness
  `Optimization.integral_stochasticSparsify`, exact variance
  `Optimization.integral_norm_sq_stochasticSparsify_sub`, and second-moment decomposition
  `Optimization.integral_norm_sq_stochasticSparsify`.
- **Sparse index-value encoding (`Optimization.sparseEncode`, `Optimization.sparseDecode`)**:
  lossless round-trip reconstruction `Optimization.sparseDecode_sparseEncode`, exact $\ell_0$
  support cardinality `Optimization.card_sparseEncode_eq_l0Norm`, and expected support cardinality
  `Optimization.integral_card_sparseEncode_stochasticSparsify`.

## Main declarations

- `Optimization.bernoulliMaskLaw`, `Optimization.bernoulliMaskLaw_def`,
  `Optimization.isProbabilityMeasure_bernoulliMaskLaw`,
  `Optimization.integral_eval_bernoulliMaskLaw`, `Optimization.variance_eval_bernoulliMaskLaw`,
  `Optimization.iIndepFun_eval_bernoulliMaskLaw`, `Optimization.indepFun_eval_bernoulliMaskLaw`.
- `Optimization.stochasticSparsify`, `Optimization.stochasticSparsify_def`,
  `Optimization.stochasticSparsify_apply`, `Optimization.stochasticSparsify_zero_left`,
  `Optimization.stochasticSparsify_one`,
  `Optimization.stochasticSparsify_eq_self_of_prob_eq_one`,
  `Optimization.stochasticSparsify_prob_one`, `Optimization.measurable_stochasticSparsify`,
  `Optimization.integrable_stochasticSparsify`, `Optimization.integral_stochasticSparsify`,
  `Optimization.integral_norm_sq_stochasticSparsify_sub`,
  `Optimization.integral_norm_sq_stochasticSparsify`.
- `Optimization.sparseEncode`, `Optimization.sparseEncode_def`,
  `Optimization.mem_sparseEncode_iff`, `Optimization.sparseDecode`,
  `Optimization.sparseDecode_def`, `Optimization.sparseDecode_apply`,
  `Optimization.sparseDecode_sparseEncode`, `Optimization.card_sparseEncode_eq_l0Norm`,
  `Optimization.integral_card_sparseEncode_stochasticSparsify`.

## References

* Maojun Zhang, Yang Li, Dongzhu Liu, Richeng Jin, Guangxu Zhu, et al., *Joint Compression and
  Deadline Optimization for Wireless Federated Learning*, arXiv:2305.03969 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval

namespace Optimization

/-! ### 1. Product Bernoulli Mask Law -/

section BernoulliMask

variable {ι : Type*} [Fintype ι]

/-- Product Bernoulli mask probability measure on `ι → ℝ` with coordinate success probabilities
`min (max (p i) 0) 1`. -/
noncomputable def bernoulliMaskLaw (p : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0
      ⟨min (max (p i) 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- Definitional equality for `Optimization.bernoulliMaskLaw`. -/
theorem bernoulliMaskLaw_def (p : ι → ℝ) :
    bernoulliMaskLaw p = Measure.pi fun i ↦
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0
        ⟨min (max (p i) 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩ := by
  unfold bernoulliMaskLaw
  rfl

/-- `Optimization.bernoulliMaskLaw p` is a probability measure for every `p : ι → ℝ`. -/
instance isProbabilityMeasure_bernoulliMaskLaw (p : ι → ℝ) :
    IsProbabilityMeasure (bernoulliMaskLaw p) := by
  rw [bernoulliMaskLaw_def]
  infer_instance

private lemma measurePreserving_eval_bernoulliMaskLaw (p : ι → ℝ) (i : ι) :
    MeasurePreserving (Function.eval i) (bernoulliMaskLaw p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0
        ⟨min (max (p i) 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩) :=
  measurePreserving_eval (fun j ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0
    ⟨min (max (p j) 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩) i

private lemma measurePreserving_eval_bernoulliMaskLaw_of_mem {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (i : ι) :
    MeasurePreserving (Function.eval i) (bernoulliMaskLaw p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p i, hp0 i, hp1 i⟩) := by
  convert measurePreserving_eval_bernoulliMaskLaw p i using 2
  ext
  simp [max_eq_left (hp0 i), min_eq_left (hp1 i)]

private lemma integrable_comp_eval_bernoulliMaskLaw (p : ι → ℝ) (i : ι) {f : ℝ → ℝ}
    (hf : Measurable f) :
    Integrable (fun ω : ι → ℝ ↦ f (ω i)) (bernoulliMaskLaw p) := by
  have hmp := measurePreserving_eval_bernoulliMaskLaw p i
  have hint_map : Integrable f (Measure.map (Function.eval i) (bernoulliMaskLaw p)) := by
    rw [hmp.map_eq]
    exact integrable_bernoulliMeasure (1 : ℝ) 0 _ f
  exact (integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable).mp hint_map

private lemma integral_comp_eval_bernoulliMaskLaw {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (i : ι) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω : ι → ℝ, f (ω i) ∂(bernoulliMaskLaw p) = p i * f 1 + (1 - p i) * f 0 := by
  have hmp := measurePreserving_eval_bernoulliMaskLaw_of_mem hp0 hp1 i
  have hint_eq : ∫ ω : ι → ℝ, f (ω i) ∂(bernoulliMaskLaw p) =
      ∫ x : ℝ, f x ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p i, hp0 i, hp1 i⟩) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm
  rw [hint_eq, integral_bernoulliMeasure]
  rfl

/-- Coordinate expectation under `Optimization.bernoulliMaskLaw`: for `p : ι → [0, 1]`,
`∫ ω, ω i ∂(bernoulliMaskLaw p) = p i`. -/
@[simp]
theorem integral_eval_bernoulliMaskLaw {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (i : ι) :
    ∫ ω : ι → ℝ, ω i ∂(bernoulliMaskLaw p) = p i := by
  simpa using integral_comp_eval_bernoulliMaskLaw hp0 hp1 i measurable_id

/-- Coordinate variance under `Optimization.bernoulliMaskLaw`: for `p : ι → [0, 1]`,
`Var[fun ω ↦ ω i; bernoulliMaskLaw p] = p i * (1 - p i)`. -/
@[simp]
theorem variance_eval_bernoulliMaskLaw {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (i : ι) :
    Var[fun ω : ι → ℝ ↦ ω i; bernoulliMaskLaw p] = p i * (1 - p i) := by
  have hmp := measurePreserving_eval_bernoulliMaskLaw_of_mem hp0 hp1 i
  change Var[fun ω : ι → ℝ ↦ id (Function.eval i ω); bernoulliMaskLaw p] = p i * (1 - p i)
  rw [hmp.variance_fun_comp measurable_id.aemeasurable,
    TauCeti.Probability.variance_id_bernoulliMeasure]

/-- Mutual independence of coordinate projections under `Optimization.bernoulliMaskLaw`. -/
theorem iIndepFun_eval_bernoulliMaskLaw (p : ι → ℝ) :
    iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (bernoulliMaskLaw p) := by
  rw [bernoulliMaskLaw_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Pairwise independence of distinct coordinate projections `ω i` and `ω j` (`i ≠ j`) under
`Optimization.bernoulliMaskLaw`. -/
theorem indepFun_eval_bernoulliMaskLaw (p : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω : ι → ℝ ↦ ω i) (fun ω : ι → ℝ ↦ ω j) (bernoulliMaskLaw p) :=
  (iIndepFun_eval_bernoulliMaskLaw p).indepFun hij

end BernoulliMask

/-! ### 2. Unbiased Stochastic Sparsification Operator and Moments -/

section StochasticSparsify

variable {ι : Type*}

/-- Coordinatewise unbiased stochastic sparsifier on `EuclideanSpace ℝ ι`:
scales coordinate `i` by `ω i / p i`. -/
noncomputable def stochasticSparsify (g : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (ω : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ ω i * (g i / p i))

/-- Definitional equality for `Optimization.stochasticSparsify`. -/
theorem stochasticSparsify_def (g : EuclideanSpace ℝ ι) (p : ι → ℝ) (ω : ι → ℝ) :
    stochasticSparsify g p ω = WithLp.toLp 2 (fun i ↦ ω i * (g i / p i)) := by
  unfold stochasticSparsify
  rfl

/-- Coordinate evaluation of `Optimization.stochasticSparsify`. -/
@[simp, grind =]
theorem stochasticSparsify_apply (g : EuclideanSpace ℝ ι) (p : ι → ℝ) (ω : ι → ℝ) (i : ι) :
    stochasticSparsify g p ω i = ω i * (g i / p i) := by
  unfold stochasticSparsify
  rfl

/-- Sparsifying the zero vector yields zero for any probabilities and mask. -/
@[simp]
theorem stochasticSparsify_zero_left (p : ι → ℝ) (ω : ι → ℝ) :
    stochasticSparsify (0 : EuclideanSpace ℝ ι) p ω = 0 := by
  ext i
  simp

/-- Sparsifying with unit probabilities and all-ones mask returns `g` unchanged. -/
@[simp]
theorem stochasticSparsify_one (g : EuclideanSpace ℝ ι) :
    stochasticSparsify g (fun _ ↦ 1) (fun _ ↦ 1) = g := by
  ext i
  simp

/-- Sparsifying with unit probabilities on the support of `g` and all-ones mask returns `g`. -/
theorem stochasticSparsify_eq_self_of_prob_eq_one {g : EuclideanSpace ℝ ι} {p : ι → ℝ}
    (hp : ∀ i, g i ≠ 0 → p i = 1) :
    stochasticSparsify g p (fun _ ↦ 1) = g := by
  ext i
  by_cases hgi : g i = 0
  · simp [hgi]
  · simp [hp i hgi]

/-- Sparsifying with unit probabilities reduces to coordinatewise masking. -/
theorem stochasticSparsify_prob_one (g : EuclideanSpace ℝ ι) (ω : ι → ℝ) :
    stochasticSparsify g (fun _ ↦ 1) ω = WithLp.toLp 2 (fun i ↦ ω i * g i) := by
  ext i
  simp

/-- Measurability of `Optimization.stochasticSparsify g p` on `ι → ℝ`. -/
theorem measurable_stochasticSparsify [Finite ι] (g : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    Measurable (stochasticSparsify g p) := by
  classical
  cases nonempty_fintype ι
  have heq : stochasticSparsify g p =
      fun ω ↦ ∑ i : ι, (ω i * (g i / p i)) • EuclideanSpace.single i (1 : ℝ) := by
    ext ω i
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  fun_prop

variable [Fintype ι]

/-- Integrability of `Optimization.stochasticSparsify g p` under
`Optimization.bernoulliMaskLaw p`. -/
theorem integrable_stochasticSparsify (g : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    Integrable (stochasticSparsify g p) (bernoulliMaskLaw p) := by
  classical
  have heq : stochasticSparsify g p =
      fun ω ↦ ∑ i : ι, (ω i * (g i / p i)) • EuclideanSpace.single i (1 : ℝ) := by
    ext ω i
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((integrable_comp_eval_bernoulliMaskLaw p i measurable_id).mul_const (g i / p i)).smul_const
    (EuclideanSpace.single i (1 : ℝ))

/-- **Unbiasedness of stochastic sparsification**: if `p i ∈ [0, 1]` for all `i` and `0 < p i`
whenever `g i ≠ 0`, then `𝔼[stochasticSparsify g p ω] = g`. -/
theorem integral_stochasticSparsify (g : EuclideanSpace ℝ ι) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) :
    ∫ ω, stochasticSparsify g p ω ∂(bernoulliMaskLaw p) = g := by
  have hint : Integrable (stochasticSparsify g p) (bernoulliMaskLaw p) :=
    integrable_stochasticSparsify g p
  ext i
  have hcomm : (EuclideanSpace.proj i) (∫ ω, stochasticSparsify g p ω ∂(bernoulliMaskLaw p)) =
      ∫ ω, (EuclideanSpace.proj i) (stochasticSparsify g p ω) ∂(bernoulliMaskLaw p) :=
    ((EuclideanSpace.proj i).integral_comp_comm hint).symm
  change (EuclideanSpace.proj i) (∫ ω, stochasticSparsify g p ω ∂(bernoulliMaskLaw p)) = g i
  rw [hcomm]
  simp only [EuclideanSpace.coe_proj, stochasticSparsify_apply]
  rw [integral_mul_const, integral_eval_bernoulliMaskLaw hp0 hp1 i]
  by_cases hgi : g i = 0
  · simp [hgi]
  · exact mul_div_cancel₀ (g i) (hp_pos i hgi).ne'

/-- **Exact variance of stochastic sparsification**: under `p i ∈ [0, 1]` and `g i ≠ 0 → 0 < p i`,
`𝔼[‖stochasticSparsify g p ω - g‖²] = ∑ i ∈ supp(g), g i ^ 2 * ((p i)⁻¹ - 1)`. -/
theorem integral_norm_sq_stochasticSparsify_sub (g : EuclideanSpace ℝ ι)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) :
    ∫ ω, ‖stochasticSparsify g p ω - g‖ ^ 2 ∂(bernoulliMaskLaw p) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), g i ^ 2 * ((p i)⁻¹ - 1) := by
  classical
  have hnorm : (fun ω ↦ ‖stochasticSparsify g p ω - g‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (ω i * (g i / p i) - g i) ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hnorm, integral_finsetSum]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0),
        ∫ ω, (ω i * (g i / p i) - g i) ^ 2 ∂(bernoulliMaskLaw p) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgi : g i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hgi]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpi : 0 < p i := hp_pos i hgi
    have hm : Measurable (fun x : ℝ ↦ (x * (g i / p i) - g i) ^ 2) := by fun_prop
    rw [integral_comp_eval_bernoulliMaskLaw hp0 hp1 i hm]
    field_simp [hpi.ne']
    ring
  · intro i _
    exact integrable_comp_eval_bernoulliMaskLaw p i
      (by fun_prop : Measurable (fun x : ℝ ↦ (x * (g i / p i) - g i) ^ 2))

/-- **Exact second moment of stochastic sparsification**:
`𝔼[‖stochasticSparsify g p ω‖²] = ‖g‖² + 𝔼[‖stochasticSparsify g p ω - g‖²]`. -/
theorem integral_norm_sq_stochasticSparsify (g : EuclideanSpace ℝ ι)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) :
    ∫ ω, ‖stochasticSparsify g p ω‖ ^ 2 ∂(bernoulliMaskLaw p) =
      ‖g‖ ^ 2 + ∫ ω, ‖stochasticSparsify g p ω - g‖ ^ 2 ∂(bernoulliMaskLaw p) := by
  classical
  rw [integral_norm_sq_stochasticSparsify_sub g hp0 hp1 hp_pos, EuclideanSpace.real_norm_sq_eq]
  have hnorm : (fun ω ↦ ‖stochasticSparsify g p ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (ω i * (g i / p i)) ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hnorm, integral_finsetSum]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
    have hzero₁ : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0),
        ∫ ω, (ω i * (g i / p i)) ^ 2 ∂(bernoulliMaskLaw p) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgi : g i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hgi]
    have hzero₂ : ∑ i : ι, g i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), g i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), g i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hgi : g i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        simp [hgi]
      rw [h0, add_zero]
    rw [hzero₁, add_zero, hzero₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpi : 0 < p i := hp_pos i hgi
    have hm : Measurable (fun x : ℝ ↦ (x * (g i / p i)) ^ 2) := by fun_prop
    rw [integral_comp_eval_bernoulliMaskLaw hp0 hp1 i hm]
    field_simp [hpi.ne']
    ring
  · intro i _
    exact integrable_comp_eval_bernoulliMaskLaw p i
      (by fun_prop : Measurable (fun x : ℝ ↦ (x * (g i / p i)) ^ 2))

end StochasticSparsify

/-! ### 3. Sparse Index-Value Encoding and Lossless Decoding -/

section SparseEncoding

variable {ι : Type*} [DecidableEq ι]

/-- Decoding a finite set of index-value pairs `S : Finset (ι × ℝ)` into `EuclideanSpace ℝ ι`
by summing values matching each coordinate index. -/
noncomputable def sparseDecode (S : Finset (ι × ℝ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ ∑ x ∈ S.filter (fun e ↦ e.1 = i), x.2)

/-- Definitional equality for `Optimization.sparseDecode`. -/
theorem sparseDecode_def (S : Finset (ι × ℝ)) :
    sparseDecode S = WithLp.toLp 2 (fun i ↦ ∑ x ∈ S.filter (fun e ↦ e.1 = i), x.2) := by
  unfold sparseDecode
  rfl

/-- Coordinate evaluation of `Optimization.sparseDecode`. -/
@[simp, grind =]
theorem sparseDecode_apply (S : Finset (ι × ℝ)) (i : ι) :
    sparseDecode S i = ∑ x ∈ S.filter (fun e ↦ e.1 = i), x.2 := by
  unfold sparseDecode
  rfl

variable [Fintype ι]

/-- Index-value sparse encoding of `v : EuclideanSpace ℝ ι` as the finite set of nonzero
coordinate pairs `(i, v i)`. -/
noncomputable def sparseEncode (v : EuclideanSpace ℝ ι) : Finset (ι × ℝ) :=
  (Finset.univ.filter (fun i ↦ v i ≠ 0)).image (fun i ↦ (i, v i))

/-- Definitional equality for `Optimization.sparseEncode`. -/
theorem sparseEncode_def (v : EuclideanSpace ℝ ι) :
    sparseEncode v = (Finset.univ.filter (fun i ↦ v i ≠ 0)).image (fun i ↦ (i, v i)) := by
  unfold sparseEncode
  rfl

/-- Membership characterization for `Optimization.sparseEncode`. -/
@[simp, grind =]
theorem mem_sparseEncode_iff (v : EuclideanSpace ℝ ι) (e : ι × ℝ) :
    e ∈ sparseEncode v ↔ v e.1 ≠ 0 ∧ e = (e.1, v e.1) := by
  simp only [sparseEncode_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, he⟩
    exact ⟨e.1, hi, he.symm⟩

/-- **Lossless round-trip reconstruction**: `sparseDecode (sparseEncode v) = v` for every
`v : EuclideanSpace ℝ ι`. -/
@[simp]
theorem sparseDecode_sparseEncode (v : EuclideanSpace ℝ ι) :
    sparseDecode (sparseEncode v) = v := by
  ext i
  rw [sparseDecode_apply, sparseEncode_def, Finset.filter_image, Finset.sum_image]
  · by_cases hvi : v i = 0
    · have hemp : ((Finset.univ.filter (fun j ↦ v j ≠ 0)).filter
          (fun j : ι ↦ (j, v j).1 = i)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        rintro hj rfl
        exact hj hvi
      rw [hemp, Finset.sum_empty, hvi]
    · have hsing : ((Finset.univ.filter (fun j ↦ v j ≠ 0)).filter
          (fun j : ι ↦ (j, v j).1 = i)) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩
          rfl
        · rintro rfl
          exact ⟨hvi, rfl⟩
      rw [hsing, Finset.sum_singleton]
  · intro a _ b _ hab
    exact (Prod.ext_iff.mp hab).1

/-- The cardinality of `sparseEncode v` equals the $\ell_0$ support cardinality of `v`. -/
theorem card_sparseEncode_eq_l0Norm (v : EuclideanSpace ℝ ι) :
    (sparseEncode v).card = (Finset.univ.filter (fun i ↦ v i ≠ 0)).card := by
  rw [sparseEncode_def, Finset.card_image_of_injective]
  intro a b hab
  exact (Prod.ext_iff.mp hab).1

/-- **Expected support cardinality of stochastic sparsification**: under `p i ∈ [0, 1]` and
`g i ≠ 0 → 0 < p i`, the expected cardinality of `sparseEncode (stochasticSparsify g p ω)` equals
`∑ i ∈ supp(g), p i`. -/
theorem integral_card_sparseEncode_stochasticSparsify (g : EuclideanSpace ℝ ι) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) :
    ∫ ω, ((sparseEncode (stochasticSparsify g p ω)).card : ℝ) ∂(bernoulliMaskLaw p) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), p i := by
  have hcard : (fun ω ↦ ((sparseEncode (stochasticSparsify g p ω)).card : ℝ)) =
      fun ω ↦ ∑ i : ι, if ω i * (g i / p i) ≠ 0 then (1 : ℝ) else 0 := by
    ext ω
    rw [card_sparseEncode_eq_l0Norm, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stochasticSparsify_apply]
  rw [hcard, integral_finsetSum]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0),
        ∫ ω, (if ω i * (g i / p i) ≠ 0 then (1 : ℝ) else 0) ∂(bernoulliMaskLaw p) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgi : g i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hgi]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpi : 0 < p i := hp_pos i hgi
    have hm : Measurable (fun x : ℝ ↦ if x * (g i / p i) ≠ 0 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const).compl
        measurable_const measurable_const
    rw [integral_comp_eval_bernoulliMaskLaw hp0 hp1 i hm]
    split_ifs with h1 h2
    · exfalso; exact h2 (by simp)
    · ring
    · exfalso; exact h1 (mul_ne_zero one_ne_zero (div_ne_zero hgi hpi.ne'))
    · exfalso; exact h1 (mul_ne_zero one_ne_zero (div_ne_zero hgi hpi.ne'))
  · intro i _
    exact integrable_comp_eval_bernoulliMaskLaw p i
      (f := fun x : ℝ ↦ if x * (g i / p i) ≠ 0 then (1 : ℝ) else 0)
      (Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const).compl
        measurable_const measurable_const)

end SparseEncoding

end Optimization
