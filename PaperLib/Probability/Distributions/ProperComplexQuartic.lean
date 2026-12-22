module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Quartic Moment Calculus for Proper Complex Gaussian Vectors

Universe-polymorphic finite-exponent $L^p$ polynomial closure (`HasAllLp`) and second- and
fourth-order moment identities for linear forms of standard proper complex Gaussian vectors
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$
(`TauCeti.Probability.properComplexGaussianMeasure 0 1`).

## Main declarations

- **Finite-exponent $L^p$ closure**: `ProbabilityTheory.HasAllLp`,
  `ProbabilityTheory.hasAllLp_coord_properComplexGaussian`,
  `ProbabilityTheory.hasAllLp_star_dotProduct_properComplexGaussian`,
  `ProbabilityTheory.hasAllLp_sum_norm_sq_properComplexGaussian`.
- **Coordinate and linear-form Wick moments**:
  `ProbabilityTheory.integral_eq_zero_of_smul_neg_properComplexGaussian`,
  `ProbabilityTheory.integral_star_dotProduct_mul_dotProduct`,
  `ProbabilityTheory.integral_norm_sq_star_dotProduct_properComplexGaussian`,
  `ProbabilityTheory.integral_re_star_dotProduct_mul_re_properComplexGaussian`,
  `ProbabilityTheory.integral_four_star_dotProduct`,
  `ProbabilityTheory.integral_norm_sq_star_dotProduct_mul_norm_sq_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_pow_four_star_dotProduct_properComplexGaussian`,
  `ProbabilityTheory.integral_sum_norm_sq_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_star_dotProduct_mul_sum_norm_sq_properComplexGaussian`,
  `ProbabilityTheory.integral_sum_norm_sq_sq_properComplexGaussian`.
- **Concrete witnesses**: `ProbabilityTheory.witness_finTwo_quartic_properComplexGaussian`,
  `ProbabilityTheory.witness_empty_quartic_properComplexGaussian`.

## References

* Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi Wang, *Statistical CSI-based Design for Reconfigurable
  Intelligent Surface-aided Massive MIMO Systems with Direct Links*, arXiv:2012.07030 (2020)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Matrix TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Finite-Exponent $L^p$ Polynomial Closure (`HasAllLp`) -/

section HasAllLpClosure

/-- Predicate asserting that `f : Ω → F` belongs to $L^p(\mu)$ for every finite $p \in [0, \infty)$.
-/
def HasAllLp {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (f : Ω → F) (μ : Measure Ω) : Prop :=
  ∀ p : ℝ≥0, MemLp f (p : ℝ≥0∞) μ

theorem hasAllLp_iff {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (f : Ω → F) (μ : Measure Ω) :
    HasAllLp f μ ↔ ∀ p : ℝ≥0, MemLp f (p : ℝ≥0∞) μ := Iff.rfl

theorem HasAllLp.memLp {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (hf : HasAllLp f μ) (p : ℝ≥0) : MemLp f (p : ℝ≥0∞) μ := hf p

theorem HasAllLp.of_forall {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (h : ∀ p : ℝ≥0, MemLp f (p : ℝ≥0∞) μ) : HasAllLp f μ := h

/-- Any function satisfying `HasAllLp` is Bochner integrable. -/
theorem HasAllLp.integrable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (hf : HasAllLp f μ) : Integrable f μ :=
  memLp_one_iff_integrable.mp (hf.memLp 1)

/-- Constant functions belong to `HasAllLp` on any finite measure space. -/
theorem hasAllLp_const {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : F) : HasAllLp (fun _ : Ω ↦ c) μ :=
  HasAllLp.of_forall fun _ ↦ memLp_const c

/-- `HasAllLp` is closed under pointwise addition. -/
theorem HasAllLp.add {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f g : Ω → F} (hf : HasAllLp f μ) (hg : HasAllLp g μ) :
    HasAllLp (fun ω ↦ f ω + g ω) μ :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).add (hg.memLp p)

/-- `HasAllLp` is closed under pointwise subtraction. -/
theorem HasAllLp.sub {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f g : Ω → F} (hf : HasAllLp f μ) (hg : HasAllLp g μ) :
    HasAllLp (fun ω ↦ f ω - g ω) μ :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).sub (hg.memLp p)

/-- `HasAllLp` is closed under pointwise negation. -/
theorem HasAllLp.neg {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (hf : HasAllLp f μ) : HasAllLp (fun ω ↦ -f ω) μ :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).neg

/-- `HasAllLp` is closed under finite sums on a finite measure space. -/
theorem hasAllLp_finset_sum {Ω F ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → F}
    (hf : ∀ i ∈ s, HasAllLp (f i) μ) : HasAllLp (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasAllLp_const (0 : F)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `HasAllLp` is preserved by taking the norm. -/
theorem HasAllLp.norm {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (hf : HasAllLp f μ) : HasAllLp (fun ω ↦ ‖f ω‖) μ :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).norm

/-- `HasAllLp` is closed under pointwise multiplication in any normed ring. -/
theorem HasAllLp.mul {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {μ : Measure Ω} {f g : Ω → 𝕜} (hf : HasAllLp f μ) (hg : HasAllLp g μ) :
    HasAllLp (fun ω ↦ f ω * g ω) μ := by
  refine HasAllLp.of_forall fun p ↦ ?_
  have : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
    refine ⟨?_⟩
    rcases eq_or_ne p 0 with rfl | _
    · simp
    push_cast
    rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (hf.memLp (2 * p)).fun_mul (hg.memLp (2 * p))

/-- `HasAllLp` is closed under natural-number powers in any normed commutative ring with unit
norm on a finite measure space. -/
theorem HasAllLp.pow {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedCommRing 𝕜] [NormOneClass 𝕜]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → 𝕜} (hf : HasAllLp f μ) :
    ∀ k : ℕ, HasAllLp (fun ω ↦ f ω ^ k) μ
  | 0 => by simpa only [pow_zero] using hasAllLp_const (1 : 𝕜)
  | k + 1 => by simpa only [pow_succ] using (hf.pow k).mul hf

/-- `HasAllLp` is preserved under composition with a continuous $\mathbb{R}$-linear map. -/
theorem HasAllLp.continuousLinearMap {Ω F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure Ω} {f : Ω → F} (L : F →L[ℝ] G) (hf : HasAllLp f μ) :
    HasAllLp (fun ω ↦ L (f ω)) μ :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).continuousLinearMap_comp L

/-- `HasAllLp` is preserved by taking the complex real part. -/
theorem HasAllLp.re {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : HasAllLp f μ) : HasAllLp (fun ω ↦ (f ω).re) μ :=
  hf.continuousLinearMap Complex.reCLM

/-- `HasAllLp` is preserved by taking the complex imaginary part. -/
theorem HasAllLp.im {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : HasAllLp f μ) : HasAllLp (fun ω ↦ (f ω).im) μ :=
  hf.continuousLinearMap Complex.imCLM

/-- `HasAllLp` is preserved by coercing real-valued functions to `ℂ`. -/
theorem HasAllLp.ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : HasAllLp f μ) : HasAllLp (fun ω ↦ (f ω : ℂ)) μ :=
  hf.continuousLinearMap Complex.ofRealCLM

/-- `HasAllLp` is preserved by complex conjugation. -/
theorem HasAllLp.star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : HasAllLp f μ) : HasAllLp (fun ω ↦ star (f ω)) μ :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).star

/-- Lifting a function along the first projection preserves `HasAllLp` under a product measure
with a probability measure on the second factor. -/
theorem HasAllLp.comp_fst {Ω₁ Ω₂ F : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup F] {μ : Measure Ω₁} (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {f : Ω₁ → F} (hf : HasAllLp f μ) : HasAllLp (fun p : Ω₁ × Ω₂ ↦ f p.1) (μ.prod ν) :=
  HasAllLp.of_forall fun p ↦ (hf.memLp p).comp_measurePreserving measurePreserving_fst

/-- Lifting a function along the second projection preserves `HasAllLp` under a product measure
with a probability measure on the first factor and an $s$-finite measure on the second. -/
theorem HasAllLp.comp_snd {Ω₁ Ω₂ F : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup F] (μ : Measure Ω₁) [IsProbabilityMeasure μ] {ν : Measure Ω₂}
    [SFinite ν] {g : Ω₂ → F} (hg : HasAllLp g ν) :
    HasAllLp (fun p : Ω₁ × Ω₂ ↦ g p.2) (μ.prod ν) :=
  HasAllLp.of_forall fun p ↦ (hg.memLp p).comp_measurePreserving measurePreserving_snd

/-- Every coordinate projection `z ↦ z a` belongs to `HasAllLp` under
`properComplexGaussianMeasure m C`. -/
theorem hasAllLp_coord_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (a : ι) :
    HasAllLp (fun z : ι → ℂ ↦ z a) (properComplexGaussianMeasure m C) :=
  HasAllLp.of_forall fun p ↦ memLp_apply_properComplexGaussianMeasure m C a p ENNReal.coe_ne_top

/-- Every Hermitian linear form `z ↦ star u ⬝ᵥ z` belongs to `HasAllLp` under
`properComplexGaussianMeasure m C`. -/
theorem hasAllLp_star_dotProduct_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m u : ι → ℂ) (C : Matrix ι ι ℂ) :
    HasAllLp (fun z : ι → ℂ ↦ star u ⬝ᵥ z) (properComplexGaussianMeasure m C) := by
  simp only [dotProduct, Pi.star_apply]
  exact hasAllLp_finset_sum Finset.univ fun a _ ↦
    (hasAllLp_const (star (u a))).mul (hasAllLp_coord_properComplexGaussian m C a)

/-- The squared Euclidean norm `z ↦ ∑ a, ‖z a‖ ^ 2` belongs to `HasAllLp` under
`properComplexGaussianMeasure m C`. -/
theorem hasAllLp_sum_norm_sq_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    HasAllLp (fun z : ι → ℂ ↦ ∑ a : ι, ‖z a‖ ^ 2) (properComplexGaussianMeasure m C) :=
  hasAllLp_finset_sum Finset.univ fun a _ ↦ (hasAllLp_coord_properComplexGaussian m C a).norm.pow 2

end HasAllLpClosure

private lemma integral_re_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) : (∫ ω, (f ω).re ∂μ) = (∫ ω, f ω ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

private lemma star_dotProduct_apply {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star u ⬝ᵥ v = ∑ a : ι, star (u a) * v a := rfl

private lemma star_dotProduct_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [star_dotProduct_apply, star_sum, star_mul, star_star, mul_comm]

private lemma star_dotProduct_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ a : ι, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [star_dotProduct_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma star_dotProduct_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (u z : ι → ℂ) :
    star u ⬝ᵥ (c • z) = c * (star u ⬝ᵥ z) := by
  simp only [star_dotProduct_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-! ### 2. Rotational Symmetry and Coordinate Moments of $\mathcal{CN}(0, I_\iota)$ -/

section CoordinateMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any function anti-invariant under a unit-modulus scalar rotation `z ↦ u • z` (`‖u‖ = 1`)
has zero Bochner integral under `properComplexGaussianMeasure 0 C`. -/
theorem integral_eq_zero_of_smul_neg_properComplexGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : Matrix ι ι ℂ) {u : ℂ} (hu : ‖u‖ = 1) {f : (ι → ℂ) → E}
    (hf : ∀ z : ι → ℂ, f (u • z) = -f z) :
    ∫ z, f z ∂(properComplexGaussianMeasure 0 C) = 0 := by
  by_cases hmeas : AEStronglyMeasurable f (properComplexGaussianMeasure 0 C)
  · have hmap := properComplexGaussianMeasure_centered_rotation C hu
    have h1 : ∫ z, f z ∂(properComplexGaussianMeasure 0 C) =
        ∫ z, f (u • z) ∂(properComplexGaussianMeasure 0 C) := by
      nth_rw 1 [← hmap]; exact integral_map (by fun_prop) (hmap.symm ▸ hmeas)
    simp_rw [hf] at h1
    rw [integral_neg] at h1
    have h2 : (2 : ℝ) • ∫ z, f z ∂(properComplexGaussianMeasure 0 C) = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg.mpr h1]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · exact integral_non_aestronglyMeasurable hmeas

/-- Any odd function `f (-z) = -f z` has zero Bochner integral under
`properComplexGaussianMeasure 0 C`. -/
theorem integral_eq_zero_of_neg_properComplexGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : Matrix ι ι ℂ) {f : (ι → ℂ) → E} (hf : ∀ z : ι → ℂ, f (-z) = -f z) :
    ∫ z, f z ∂(properComplexGaussianMeasure 0 C) = 0 :=
  integral_eq_zero_of_smul_neg_properComplexGaussian C (u := -1) (by simp)
    fun z ↦ by simpa using hf z

/-- First moment $\mathbb{E}[z_a] = 0$ under $z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$.
-/
theorem integral_coord_properComplexGaussian (a : ι) :
    ∫ z : ι → ℂ, z a ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) = 0 :=
  integral_eq_zero_of_neg_properComplexGaussian 1 fun _ ↦ rfl

/-- First conjugated moment $\mathbb{E}[\overline{z_a}] = 0$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_star_coord_properComplexGaussian (a : ι) :
    ∫ z : ι → ℂ, star (z a) ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) = 0 :=
  integral_eq_zero_of_neg_properComplexGaussian 1 fun z ↦ by simp

/-- Second covariance moment $\mathbb{E}[z_a \overline{z_b}] = \delta_{ab}$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_mul_star_coord_properComplexGaussian (a b : ι) :
    ∫ z : ι → ℂ, z a * star (z b) ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      if a = b then 1 else 0 := by
  have h := integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one a b
  simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply] using h

/-- Second covariance moment $\mathbb{E}[\overline{z_a} z_b] = \delta_{ab}$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_star_mul_coord_properComplexGaussian (a b : ι) :
    ∫ z : ι → ℂ, star (z a) * z b ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      if a = b then 1 else 0 := by
  simp_rw [mul_comm (star _)]
  rw [integral_mul_star_coord_properComplexGaussian]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- Second pseudocovariance moment $\mathbb{E}[z_a z_b] = 0$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_mul_coord_properComplexGaussian (a b : ι) :
    ∫ z : ι → ℂ, z a * z b ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) = 0 := by
  have h := integral_mul_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one a b
  simpa only [Pi.zero_apply, sub_zero] using h

/-- Fourth Wick mixed coordinate moment $\mathbb{E}[z_a \overline{z_b} z_c \overline{z_d}] =
\delta_{ab}\delta_{cd} + \delta_{ad}\delta_{cb}$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_four_coord_properComplexGaussian (a b c d : ι) :
    ∫ z : ι → ℂ, z a * star (z b) * z c * star (z d)
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = d then 1 else 0) * (if c = b then 1 else 0) := by
  have h := integral_sub_mul_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one
    ({()} : Finset Unit) (Finset.univ : Finset (Fin 2)) (fun _ ↦ c) ![b, d] a
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Fin.sum_univ_two, he0, he1] at h
  simp only [Finset.prod_singleton, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, sub_zero] at h
  have hcd := integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one c d
  have hcb := integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one c b
  simp only [Pi.zero_apply, sub_zero] at hcd hcb
  rw [hcd, hcb] at h
  simp only [Matrix.one_apply] at h
  calc ∫ z : ι → ℂ, z a * star (z b) * z c * star (z d)
          ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1)
      = ∫ z : ι → ℂ, z a * z c * (star (z b) * star (z d))
          ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = (if a = b then 1 else 0) * (if c = d then 1 else 0) +
          (if a = d then 1 else 0) * (if c = b then 1 else 0) := h

end CoordinateMoments

/-! ### 3. Sesquilinear and Quartic Wick Moments for `star u ⬝ᵥ z` -/

section LinearFormMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sesquilinear covariance $\mathbb{E}[\overline{(u^H z)}(v^H z)] = v^H u$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_star_dotProduct_mul_dotProduct (u v : ι → ℂ) :
    ∫ z : ι → ℂ, star (star u ⬝ᵥ z) * (star v ⬝ᵥ z)
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      star v ⬝ᵥ u := by
  have hexp : (fun z : ι → ℂ ↦ star (star u ⬝ᵥ z) * (star v ⬝ᵥ z)) =
      fun z ↦ ∑ a : ι, ∑ b : ι, (u a * star (v b)) * (star (z a) * z b) := by
    ext z
    simp only [star_dotProduct_apply, star_sum, star_mul, star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun a _ ↦
    (hasAllLp_finset_sum _ fun b _ ↦
      (hasAllLp_const _).mul ((hasAllLp_coord_properComplexGaussian 0 1 a).star.mul
        (hasAllLp_coord_properComplexGaussian 0 1 b))).integrable]
  simp_rw [integral_finsetSum _ fun b _ ↦
    ((hasAllLp_const _).mul ((hasAllLp_coord_properComplexGaussian 0 1 _).star.mul
      (hasAllLp_coord_properComplexGaussian 0 1 b))).integrable,
    integral_const_mul, integral_star_mul_coord_properComplexGaussian]
  simp [star_dotProduct_apply, mul_comm]

/-- Second moment $\mathbb{E}[\lvert u^H z \rvert^2] = \sum_a \lVert u_a \rVert^2$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_sq_star_dotProduct_properComplexGaussian (u : ι → ℂ) :
    ∫ z : ι → ℂ, ‖star u ⬝ᵥ z‖ ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ∑ a : ι, ‖u a‖ ^ 2 := by
  have hre : (fun z : ι → ℂ ↦ ‖star u ⬝ᵥ z‖ ^ 2) =
      fun z ↦ (star (star u ⬝ᵥ z) * (star u ⬝ᵥ z)).re := by
    ext z; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian 0 u 1).star.mul
    (hasAllLp_star_dotProduct_properComplexGaussian 0 u 1)).integrable
  rw [hre, integral_re_eq hint, integral_star_dotProduct_mul_dotProduct,
    star_dotProduct_self, Complex.ofReal_re]

/-- Linear-form pseudocovariance $\mathbb{E}[(u^H z)(v^H z)] = 0$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_star_dotProduct_mul_star_dotProduct_properComplexGaussian (u v : ι → ℂ) :
    ∫ z : ι → ℂ, (star u ⬝ᵥ z) * (star v ⬝ᵥ z)
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) = 0 := by
  refine integral_eq_zero_of_smul_neg_properComplexGaussian 1 (u := Complex.I)
    Complex.norm_I fun z ↦ ?_
  rw [star_dotProduct_smul_right, star_dotProduct_smul_right]
  calc (Complex.I * (star u ⬝ᵥ z)) * (Complex.I * (star v ⬝ᵥ z))
      = (Complex.I * Complex.I) * ((star u ⬝ᵥ z) * (star v ⬝ᵥ z)) := by ring
    _ = -((star u ⬝ᵥ z) * (star v ⬝ᵥ z)) := by rw [Complex.I_mul_I, neg_one_mul]

/-- Real-part covariance $\mathbb{E}[\mathrm{Re}(u^H z)\,\mathrm{Re}(v^H z)] =
\frac{1}{2}\mathrm{Re}(u^H v)$ under $z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_re_star_dotProduct_mul_re_properComplexGaussian (u v : ι → ℂ) :
    ∫ z : ι → ℂ, (star u ⬝ᵥ z).re * (star v ⬝ᵥ z).re
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (1 / 2 : ℝ) * (star u ⬝ᵥ v).re := by
  have hid (z : ι → ℂ) : (star u ⬝ᵥ z).re * (star v ⬝ᵥ z).re =
      (1 / 2 : ℝ) * (star (star u ⬝ᵥ z) * (star v ⬝ᵥ z)).re +
        (1 / 2 : ℝ) * ((star u ⬝ᵥ z) * (star v ⬝ᵥ z)).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hid]
  have hu := hasAllLp_star_dotProduct_properComplexGaussian 0 u 1
  have hv := hasAllLp_star_dotProduct_properComplexGaussian 0 v 1
  rw [integral_add ((hu.star.mul hv).re.integrable.const_mul (1 / 2 : ℝ))
      ((hu.mul hv).re.integrable.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul,
    integral_re_eq (hu.star.mul hv).integrable, integral_re_eq (hu.mul hv).integrable,
    integral_star_dotProduct_mul_dotProduct,
    integral_star_dotProduct_mul_star_dotProduct_properComplexGaussian,
    Complex.zero_re, mul_zero, add_zero, ← star_dotProduct_comm u v,
    Complex.star_def, Complex.conj_re]

/-- **Master Four-Factor Sesquilinear Wick Identity** under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_four_star_dotProduct (u₁ v₁ u₂ v₂ : ι → ℂ) :
    ∫ z : ι → ℂ,
        (star (star u₁ ⬝ᵥ z) * (star v₁ ⬝ᵥ z)) * (star (star u₂ ⬝ᵥ z) * (star v₂ ⬝ᵥ z))
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (star v₁ ⬝ᵥ u₁) * (star v₂ ⬝ᵥ u₂) + (star v₁ ⬝ᵥ u₂) * (star v₂ ⬝ᵥ u₁) := by
  let term (a b c d : ι) (z : ι → ℂ) : ℂ :=
    (u₁ a * star (v₁ b) * u₂ c * star (v₂ d)) * (z b * star (z a) * z d * star (z c))
  have hexp : (fun z : ι → ℂ ↦
      (star (star u₁ ⬝ᵥ z) * (star v₁ ⬝ᵥ z)) * (star (star u₂ ⬝ᵥ z) * (star v₂ ⬝ᵥ z))) =
      fun z ↦ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, term a b c d z := by
    ext z
    simp only [star_dotProduct_apply, star_sum, star_mul, star_star, term]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hterm (a b c d : ι) :
      HasAllLp (term a b c d) (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    (hasAllLp_const _).mul
      ((((hasAllLp_coord_properComplexGaussian 0 1 b).mul
        (hasAllLp_coord_properComplexGaussian 0 1 a).star).mul
          (hasAllLp_coord_properComplexGaussian 0 1 d)).mul
        (hasAllLp_coord_properComplexGaussian 0 1 c).star)
  have hsumD (a b c : ι) := hasAllLp_finset_sum Finset.univ fun d _ ↦ hterm a b c d
  have hsumC (a b : ι) := hasAllLp_finset_sum Finset.univ fun c _ ↦ hsumD a b c
  have hsumB (a : ι) := hasAllLp_finset_sum Finset.univ fun b _ ↦ hsumC a b
  rw [hexp, integral_finsetSum _ fun a _ ↦ (hsumB a).integrable]
  simp_rw [integral_finsetSum _ fun b _ ↦ (hsumC _ b).integrable,
    integral_finsetSum _ fun c _ ↦ (hsumD _ _ c).integrable,
    integral_finsetSum _ fun d _ ↦ (hterm _ _ _ d).integrable,
    term, integral_const_mul, integral_four_coord_properComplexGaussian, mul_add]
  simp only [Finset.sum_add_distrib]
  congr 1
  · rw [star_dotProduct_apply, star_dotProduct_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, sum_ite_irrel,
      sum_const_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · have h2 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        u₁ a * star (v₁ b) * u₂ c * star (v₂ d) *
          ((if b = c then (1 : ℂ) else 0) * if d = a then 1 else 0)) =
        (∑ a : ι, ∑ c : ι, (star (v₁ c) * u₂ c) * (star (v₂ a) * u₁ a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]; ring
    rw [h2, Finset.sum_comm, star_dotProduct_apply, star_dotProduct_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]

/-- Quartic linear-form product expectation
$\mathbb{E}[\lvert u^H z \rvert^2 \lvert v^H z \rvert^2] =
\lVert u \rVert^2 \lVert v \rVert^2 + \lvert u^H v \rvert^2$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_sq_star_dotProduct_mul_norm_sq_properComplexGaussian (u v : ι → ℂ) :
    ∫ z : ι → ℂ, ‖star u ⬝ᵥ z‖ ^ 2 * ‖star v ⬝ᵥ z‖ ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (∑ a : ι, ‖u a‖ ^ 2) * (∑ a : ι, ‖v a‖ ^ 2) + ‖star u ⬝ᵥ v‖ ^ 2 := by
  have hre : (fun z : ι → ℂ ↦ ‖star u ⬝ᵥ z‖ ^ 2 * ‖star v ⬝ᵥ z‖ ^ 2) =
      fun z ↦ ((star (star u ⬝ᵥ z) * (star u ⬝ᵥ z)) *
        (star (star v ⬝ᵥ z) * (star v ⬝ᵥ z))).re := by
    ext z
    rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hu := hasAllLp_star_dotProduct_properComplexGaussian 0 u 1
  have hv := hasAllLp_star_dotProduct_properComplexGaussian 0 v 1
  rw [hre, integral_re_eq ((hu.star.mul hu).mul (hv.star.mul hv)).integrable,
    integral_four_star_dotProduct, star_dotProduct_self, star_dotProduct_self,
    ← star_dotProduct_comm u v, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Fourth moment $\mathbb{E}[\lvert u^H z \rvert^4] = 2(\sum_a \lVert u_a \rVert^2)^2$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_pow_four_star_dotProduct_properComplexGaussian (u : ι → ℂ) :
    ∫ z : ι → ℂ, ‖star u ⬝ᵥ z‖ ^ 4 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      2 * (∑ a : ι, ‖u a‖ ^ 2) ^ 2 := by
  have h4 (z : ι → ℂ) : ‖star u ⬝ᵥ z‖ ^ 4 = ‖star u ⬝ᵥ z‖ ^ 2 * ‖star u ⬝ᵥ z‖ ^ 2 := by ring
  simp_rw [h4]
  rw [integral_norm_sq_star_dotProduct_mul_norm_sq_properComplexGaussian,
    star_dotProduct_self, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  ring

private lemma star_dotProduct_single_one (m : ι) (z : ι → ℂ) :
    star (Pi.single m (1 : ℂ)) ⬝ᵥ z = z m := by
  simp

private lemma sum_norm_sq_single_one (m : ι) :
    (∑ a : ι, ‖(Pi.single m (1 : ℂ) : ι → ℂ) a‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single m] <;> simp +contextual

/-- Expected squared Euclidean norm $\mathbb{E}[\sum_a \lVert z_a \rVert^2] = \lvert \iota \rvert$
under $z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_sum_norm_sq_properComplexGaussian :
    ∫ z : ι → ℂ, ∑ a : ι, ‖z a‖ ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (Fintype.card ι : ℝ) := by
  have hexp : (fun z : ι → ℂ ↦ ∑ a : ι, ‖z a‖ ^ 2) =
      fun z ↦ ∑ m : ι, ‖star (Pi.single m (1 : ℂ)) ⬝ᵥ z‖ ^ 2 := by
    ext z; simp only [star_dotProduct_single_one]
  rw [hexp, integral_finsetSum _ fun m _ ↦
    ((hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1).norm.pow 2).integrable]
  simp_rw [integral_norm_sq_star_dotProduct_properComplexGaussian, sum_norm_sq_single_one]
  simp

/-- Mixed quartic moment
$\mathbb{E}[\lvert u^H z \rvert^2 \sum_a \lVert z_a \rVert^2] =
(\lvert \iota \rvert + 1) \sum_a \lVert u_a \rVert^2$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_sq_star_dotProduct_mul_sum_norm_sq_properComplexGaussian (u : ι → ℂ) :
    ∫ z : ι → ℂ, ‖star u ⬝ᵥ z‖ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ((Fintype.card ι : ℝ) + 1) * ∑ a : ι, ‖u a‖ ^ 2 := by
  have hexp : (fun z : ι → ℂ ↦ ‖star u ⬝ᵥ z‖ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2) =
      fun z ↦ ∑ m : ι, ‖star u ⬝ᵥ z‖ ^ 2 * ‖star (Pi.single m (1 : ℂ)) ⬝ᵥ z‖ ^ 2 := by
    ext z; simp only [star_dotProduct_single_one, Finset.mul_sum]
  have hcomm (m : ι) : ‖star u ⬝ᵥ (Pi.single m (1 : ℂ))‖ = ‖u m‖ := by
    rw [← norm_star, star_dotProduct_comm, star_dotProduct_single_one]
  rw [hexp, integral_finsetSum _ fun m _ ↦
    (((hasAllLp_star_dotProduct_properComplexGaussian 0 u 1).norm.pow 2).mul
      ((hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1).norm.pow 2)).integrable]
  simp_rw [integral_norm_sq_star_dotProduct_mul_norm_sq_properComplexGaussian,
    sum_norm_sq_single_one, hcomm]
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Expected fourth power of Euclidean norm
$\mathbb{E}[(\sum_a \lVert z_a \rVert^2)^2] = \lvert \iota \rvert^2 + \lvert \iota \rvert$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_sum_norm_sq_sq_properComplexGaussian :
    ∫ z : ι → ℂ, (∑ a : ι, ‖z a‖ ^ 2) ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ) := by
  have hexp : (fun z : ι → ℂ ↦ (∑ a : ι, ‖z a‖ ^ 2) ^ 2) =
      fun z ↦ ∑ m : ι, ‖star (Pi.single m (1 : ℂ)) ⬝ᵥ z‖ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2 := by
    ext z; simp only [sq, star_dotProduct_single_one, Finset.sum_mul]
  rw [hexp, integral_finsetSum _ fun m _ ↦
    (((hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1).norm.pow 2).mul
      (hasAllLp_sum_norm_sq_properComplexGaussian 0 1)).integrable]
  simp_rw [integral_norm_sq_star_dotProduct_mul_sum_norm_sq_properComplexGaussian,
    sum_norm_sq_single_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end LinearFormMoments

/-! ### 4. Concrete `Fin 2` and Empty-Index Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness evaluating the orthogonal linear-form quartic expectation and
fourth moment under $\mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$. -/
theorem witness_finTwo_quartic_properComplexGaussian :
    let u : Fin 2 → ℂ := ![1, Complex.I]
    let v : Fin 2 → ℂ := ![1, -Complex.I]
    star u ⬝ᵥ v = 0 ∧
      ∫ z : Fin 2 → ℂ, ‖star u ⬝ᵥ z‖ ^ 2 * ‖star v ⬝ᵥ z‖ ^ 2
          ∂(properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) = 4 ∧
        ∫ z : Fin 2 → ℂ, ‖star u ⬝ᵥ z‖ ^ 4
            ∂(properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) = 8 := by
  dsimp only
  have hortho : star (![1, Complex.I] : Fin 2 → ℂ) ⬝ᵥ ![1, -Complex.I] = 0 := by
    simp only [star_dotProduct_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num [Complex.ext_iff]
  refine ⟨hortho, ?_, ?_⟩
  · rw [integral_norm_sq_star_dotProduct_mul_norm_sq_properComplexGaussian, hortho]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  · rw [integral_norm_pow_four_star_dotProduct_properComplexGaussian]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.sq_norm]
    norm_num [Complex.normSq_apply]

/-- Empty-index (`Fin 0`) edge-case witness for the fourth moment of the Euclidean norm under
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_0)$. -/
theorem witness_empty_quartic_properComplexGaussian :
    ∫ z : Fin 0 → ℂ, (∑ a : Fin 0, ‖z a‖ ^ 2) ^ 2
        ∂(properComplexGaussianMeasure (0 : Fin 0 → ℂ) 1) = 0 := by
  rw [integral_sum_norm_sq_sq_properComplexGaussian]
  simp

end Witnesses

end ProbabilityTheory
