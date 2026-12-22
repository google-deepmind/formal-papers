module

public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian-Divisible Ensembles, Matrix Ornstein--Uhlenbeck Flow, and Coordinate Moments

Constructs the variance-matched Gaussian-divisible matrix `H_t = √(1 - t) H_0 + √t G` associated
with an arbitrary complex Hermitian asymptotic generalized Wigner ensemble `H`, together with:

1. **Matrix Ornstein--Uhlenbeck mixture `matrixOUMix`**: preserves Hermitian symmetry, asymptotic
   generalized Wigner structure, complex Hermitian symmetry, and uniform moment bounds; satisfies
   the exact Gaussian semigroup law in distribution and leaves `GUE(N)` invariant.
2. **Variance-matched rescaled base `bulkDivBase` (`H_0`) and `gaussianDivisibleMatrix` (`H_t`)**:
   matches off-diagonal complex entries' real and imaginary parts exactly through order `2`, while
   controlling 3rd-moment differences by `O(t N^{-3/2})`, 4th-moment differences by `O(t N^{-2})`,
   and diagonal 2nd-moment differences by `O(t N^{-1})`.
3. **Full `Fin N × Fin N` real coordinate decomposition (`hermitianRealCoords`, `hermitianDir`)**:
   expands every `N × N` Hermitian matrix linearly into `N^2` real coordinates along rank-`≤ 2`
   elementary Hermitian matrices, with full joint independence (`iIndepFun`) for complex Hermitian
   asymptotic generalized Wigner ensembles.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Standard Gaussian coordinate moments on `gaussianMatrixMeasure N` -/

section GaussianCoordMoments

/-- Every coordinate of `gaussianMatrixMeasure N` is in `L^q` for all `q : ℕ`. -/
theorem memLp_eval_gaussianMatrixMeasure (N : ℕ) (p : Fin N × Fin N) (q : ℕ) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) q (gaussianMatrixMeasure N) :=
  (hasLaw_eval_gaussianMatrixMeasure N p).memLp
    (memLp_id_gaussianReal' (μ := 0) (v := 1) (q : ℝ≥0∞) (by simp))

/-- First moment of every coordinate under `gaussianMatrixMeasure N` is `0`. -/
@[simp] theorem integral_eval_gaussianMatrixMeasure (N : ℕ) (p : Fin N × Fin N) :
    ∫ g : Fin N × Fin N → ℝ, g p ∂gaussianMatrixMeasure N = 0 := by
  rw [(hasLaw_eval_gaussianMatrixMeasure N p).integral_eq, integral_id_gaussianReal]

/-- Second moment of every coordinate under `gaussianMatrixMeasure N` is `1`. -/
@[simp] theorem integral_eval_sq_gaussianMatrixMeasure (N : ℕ) (p : Fin N × Fin N) :
    ∫ g : Fin N × Fin N → ℝ, g p ^ 2 ∂gaussianMatrixMeasure N = 1 := by
  have h := (hasLaw_eval_gaussianMatrixMeasure N p).integral_comp
    (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
  simpa only [Function.comp_def, integral_sq_gaussianReal, NNReal.coe_one, zero_pow two_ne_zero,
    add_zero] using h

/-- Third moment of every coordinate under `gaussianMatrixMeasure N` is `0`. -/
@[simp] theorem integral_eval_cube_gaussianMatrixMeasure (N : ℕ) (p : Fin N × Fin N) :
    ∫ g : Fin N × Fin N → ℝ, g p ^ 3 ∂gaussianMatrixMeasure N = 0 := by
  have h := (hasLaw_eval_gaussianMatrixMeasure N p).integral_comp
    (f := fun x : ℝ ↦ x ^ 3) (measurable_id.pow_const 3).aestronglyMeasurable
  have h3 := centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] at h3
  simpa only [Function.comp_def] using h.trans h3

/-- Fourth moment of every coordinate under `gaussianMatrixMeasure N` is `3`. -/
@[simp] theorem integral_eval_pow_four_gaussianMatrixMeasure (N : ℕ) (p : Fin N × Fin N) :
    ∫ g : Fin N × Fin N → ℝ, g p ^ 4 ∂gaussianMatrixMeasure N = 3 := by
  have h := (hasLaw_eval_gaussianMatrixMeasure N p).integral_comp
    (f := fun x : ℝ ↦ x ^ 4) (measurable_id.pow_const 4).aestronglyMeasurable
  have h4 := integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
  simpa only [Function.comp_def] using h.trans h4

/-- `gaussianEnsemble 2 N` has a measurable entry map for every `(i, j)`. -/
theorem measurable_gaussianEnsemble_two_apply (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 2 N g i j := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 i
  · exact ((isGeneralizedWignerMatrix_def _ _ _ _).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N (Nat.pos_of_ne_zero hN))).2.2.2.1 i j

/-- Measurability of `gaussianEnsemble 2 N` as a matrix-valued map. -/
theorem measurable_gaussianEnsemble_two (N : ℕ) :
    Measurable (gaussianEnsemble 2 N) := by
  change Measurable (fun g i j ↦ gaussianEnsemble 2 N g i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  exact measurable_gaussianEnsemble_two_apply N i j

private lemma gaussianEnsemble_two_of_lt_split {N : ℕ} (g : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    gaussianEnsemble 2 N g i j =
      (((Real.sqrt N)⁻¹ / Real.sqrt 2 * g (i, j) : ℝ) : ℂ) +
        Complex.I * (((Real.sqrt N)⁻¹ / Real.sqrt 2 * g (j, i) : ℝ) : ℂ) := by
  rw [gaussianEnsemble_apply_of_lt_of_ne_one (β := 2) g (by decide) hij]; push_cast; ring

/-- Explicit entry formula for the real part of `gaussianEnsemble 2 N`. -/
theorem re_gaussianEnsemble_two_of_lt {N : ℕ} (g : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    (gaussianEnsemble 2 N g i j).re = ((Real.sqrt N)⁻¹ / Real.sqrt 2) * g (i, j) := by
  rw [gaussianEnsemble_two_of_lt_split g hij]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- Explicit entry formula for the imaginary part of `gaussianEnsemble 2 N`. -/
theorem im_gaussianEnsemble_two_of_lt {N : ℕ} (g : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    (gaussianEnsemble 2 N g i j).im = ((Real.sqrt N)⁻¹ / Real.sqrt 2) * g (j, i) := by
  rw [gaussianEnsemble_two_of_lt_split g hij]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- Explicit entry formula for the diagonal real part of `gaussianEnsemble 2 N`. -/
theorem re_gaussianEnsemble_two_self {N : ℕ} (g : Fin N × Fin N → ℝ) (i : Fin N) :
    (gaussianEnsemble 2 N g i i).re = (Real.sqrt N)⁻¹ * g (i, i) := by
  have hsq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos i))).ne'
  rw [gaussianEnsemble_apply_self_of_ne_one (β := 2) g (by decide) i]
  simp only [Complex.mul_re, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal, zero_mul, sub_zero, Complex.inv_im, neg_zero, zero_div]
  field_simp [hsq_ne]

end GaussianCoordMoments

/-! ### Section 2: Matrix Ornstein--Uhlenbeck mixture and semigroup law -/

section MatrixOUMix

/-- Matrix Ornstein--Uhlenbeck mixture `√(1 - s) • A + √s • GUE(N)` for `s ∈ [0, 1]`. -/
def matrixOUMix {N : ℕ} (s : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt (1 - s) : ℝ) : ℂ) • A + ((Real.sqrt s : ℝ) : ℂ) • gaussianEnsemble 2 N g

/-- Definitional expansion of `matrixOUMix`. -/
theorem matrixOUMix_def {N : ℕ} (s : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N × Fin N → ℝ) :
    matrixOUMix s A g =
      ((Real.sqrt (1 - s) : ℝ) : ℂ) • A + ((Real.sqrt s : ℝ) : ℂ) • gaussianEnsemble 2 N g :=
  (rfl)

@[simp] theorem matrixOUMix_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N × Fin N → ℝ) : matrixOUMix 0 A g = A := by simp [matrixOUMix_def]

@[simp] theorem matrixOUMix_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N × Fin N → ℝ) : matrixOUMix 1 A g = gaussianEnsemble 2 N g := by
  simp [matrixOUMix_def]

/-- `matrixOUMix s A g` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_matrixOUMix {N : ℕ} (s : ℝ) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (g : Fin N × Fin N → ℝ) : (matrixOUMix s A g).IsHermitian :=
  (hA.smul (Complex.conj_ofReal _)).add
    ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _))

/-- Entrywise expansion of `matrixOUMix`. -/
theorem matrixOUMix_apply {N : ℕ} (s : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    matrixOUMix s A g i j =
      ((Real.sqrt (1 - s) : ℝ) : ℂ) * A i j +
        ((Real.sqrt s : ℝ) : ℂ) * gaussianEnsemble 2 N g i j := (rfl)

private lemma integral_prod_fst {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω₁ → E} (hf : Integrable f μ) :
    ∫ p : Ω₁ × Ω₂, f p.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  rw [integral_prod _ (hf.comp_fst ν)]; simp

private lemma integral_prod_snd {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : Ω₂ → E} (hg : Integrable g ν) :
    ∫ p : Ω₁ × Ω₂, g p.2 ∂(μ.prod ν) = ∫ y, g y ∂ν := by
  rw [integral_prod _ (hg.comp_snd μ)]; simp

private lemma indepFun_fst_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have h1 : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (Ω₁ × Ω₂)) = s ×ˢ t := by ext ⟨a, b⟩; simp
  have h2 : (Prod.fst ⁻¹' s : Set (Ω₁ × Ω₂)) = s ×ˢ (Set.univ : Set Ω₂) := by ext ⟨a, b⟩; simp
  have h3 : (Prod.snd ⁻¹' t : Set (Ω₁ × Ω₂)) = (Set.univ : Set Ω₁) ×ˢ t := by ext ⟨a, b⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, one_mul]

private lemma indepFun_prod_of_indepFun {Ω₁ Ω₂ α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → α₁} {X₂ : Ω₁ → α₂} {Y₁ : Ω₂ → β₁} {Y₂ : Ω₂ → β₂}
    (φ₁ : α₁ → β₁ → γ₁) (φ₂ : α₂ → β₂ → γ₂)
    (hX : IndepFun X₁ X₂ P₁) (hY : IndepFun Y₁ Y₂ P₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hφ₁ : Measurable (Function.uncurry φ₁)) (hφ₂ : Measurable (Function.uncurry φ₂)) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ φ₁ (X₁ p.1) (Y₁ p.2))
      (fun p : Ω₁ × Ω₂ ↦ φ₂ (X₂ p.1) (Y₂ p.2)) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  have hf1 : Measurable (fun p : Ω₁ × Ω₂ ↦ φ₁ (X₁ p.1) (Y₁ p.2)) :=
    hφ₁.comp ((hX₁.comp measurable_fst).prodMk (hY₁.comp measurable_snd))
  have hf2 : Measurable (fun p : Ω₁ × Ω₂ ↦ φ₂ (X₂ p.1) (Y₂ p.2)) :=
    hφ₂.comp ((hX₂.comp measurable_fst).prodMk (hY₂.comp measurable_snd))
  rw [Measure.prod_apply ((hf1 hs).inter (hf2 ht)), Measure.prod_apply (hf1 hs),
    Measure.prod_apply (hf2 ht)]
  let g₁ : α₁ → ℝ≥0∞ := fun a ↦ P₂ (Y₁ ⁻¹' (φ₁ a ⁻¹' s))
  let g₂ : α₂ → ℝ≥0∞ := fun a ↦ P₂ (Y₂ ⁻¹' (φ₂ a ⁻¹' t))
  have hg₁ : Measurable g₁ :=
    measurable_measure_prodMk_left ((hφ₁.comp (measurable_id.prodMap hY₁)) hs)
  have hg₂ : Measurable g₂ :=
    measurable_measure_prodMk_left ((hφ₂.comp (measurable_id.prodMap hY₂)) ht)
  have hsec : ∀ x : Ω₁,
      P₂ (Prod.mk x ⁻¹' (((fun p : Ω₁ × Ω₂ ↦ φ₁ (X₁ p.1) (Y₁ p.2)) ⁻¹' s) ∩
        ((fun p : Ω₁ × Ω₂ ↦ φ₂ (X₂ p.1) (Y₂ p.2)) ⁻¹' t))) = g₁ (X₁ x) * g₂ (X₂ x) := fun x ↦ by
    have heq : Prod.mk x ⁻¹' (((fun p : Ω₁ × Ω₂ ↦ φ₁ (X₁ p.1) (Y₁ p.2)) ⁻¹' s) ∩
        ((fun p : Ω₁ × Ω₂ ↦ φ₂ (X₂ p.1) (Y₂ p.2)) ⁻¹' t)) =
        (Y₁ ⁻¹' (φ₁ (X₁ x) ⁻¹' s)) ∩ (Y₂ ⁻¹' (φ₂ (X₂ x) ⁻¹' t)) := by ext y; simp
    rw [heq]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp hY _ _
      ((hφ₁.comp (measurable_const.prodMk measurable_id)) hs)
      ((hφ₂.comp (measurable_const.prodMk measurable_id)) ht)
  simp_rw [hsec]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hg₁.comp hX₁).aemeasurable
    (hg₂.comp hX₂).aemeasurable (hX.comp hg₁ hg₂)

private lemma iIndepFun_prod_of_iIndepFun {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {α β γ : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSpace (γ i)]
    {X : ∀ i, Ω₁ → α i} {Y : ∀ i, Ω₂ → β i} (φ : ∀ i, α i → β i → γ i)
    (hX : iIndepFun X P₁) (hY : iIndepFun Y P₂)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hφ : ∀ i, Measurable (Function.uncurry (φ i))) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ φ i (X i p.1) (Y i p.2)) (P₁.prod P₂) := by
  classical
  have hpair : iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (X i p.1, Y i p.2)) (P₁.prod P₂) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hset_meas : MeasurableSet (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (X i p.1, Y i p.2)) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦
        (((hXm i).comp measurable_fst).prodMk ((hYm i).comp measurable_snd)) (hsets i hi)
    rw [Measure.prod_apply hset_meas]
    let g : ∀ i, α i → ℝ≥0∞ := fun i a ↦ P₂ (Y i ⁻¹' (Prod.mk a ⁻¹' sets i))
    have hsec : ∀ x : Ω₁,
        P₂ (Prod.mk x ⁻¹' (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (X i p.1, Y i p.2)) ⁻¹' sets i)) =
        ∏ i ∈ S, g i (X i x) := fun x ↦ by
      have heq : Prod.mk x ⁻¹' (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (X i p.1, Y i p.2)) ⁻¹' sets i) =
          ⋂ i ∈ S, Y i ⁻¹' (Prod.mk (X i x) ⁻¹' sets i) := by
        ext y; simp only [mem_preimage, mem_iInter]
      rw [heq]
      exact hY.measure_inter_preimage_eq_mul S fun i hi ↦ measurable_prodMk_left (hsets i hi)
    simp_rw [hsec]
    have hg_meas : ∀ i ∈ S, Measurable (g i) := fun i hi ↦
      measurable_measure_prodMk_left ((measurable_id.prodMap (hYm i)) (hsets i hi))
    have hprod_eq : ∫⁻ x, ∏ i ∈ S, g i (X i x) ∂P₁ = ∏ i ∈ S, ∫⁻ x, g i (X i x) ∂P₁ := by
      let g' : ∀ i, α i → ℝ≥0∞ := fun i ↦ if hi : i ∈ S then g i else fun _ ↦ 1
      have hg'_meas : ∀ i, Measurable (g' i) := fun i ↦ by
        dsimp only [g']; split_ifs with hi; exacts [hg_meas i hi, measurable_const]
      have hcongr : (fun x ↦ ∏ i ∈ S, g i (X i x)) = fun x ↦ ∏ i ∈ S, g' i (X i x) :=
        funext fun x ↦ Finset.prod_congr rfl fun i hi ↦ by simp only [g', hi, ↓reduceDIte]
      rw [hcongr, lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i x ↦ g' i (X i x))
        (hX.comp g' hg'_meas) (fun i ↦ (hg'_meas i).comp (hXm i))]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      congr 1; ext x; simp only [g', hi, ↓reduceDIte]
    rw [hprod_eq]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmi : Measurable (fun p : Ω₁ × Ω₂ ↦ (X i p.1, Y i p.2)) :=
      ((hXm i).comp measurable_fst).prodMk ((hYm i).comp measurable_snd)
    rw [Measure.prod_apply (hmi (hsets i hi))]; rfl
  exact hpair.comp (fun i ↦ Function.uncurry (φ i)) hφ

/-- Exact Gaussian linear combination law: if `g₁, g₂` are independent `gaussianMatrixMeasure N`
samples and `a² + b² = 1`, then `a • g₁ + b • g₂` has law `gaussianMatrixMeasure N`. -/
theorem map_linear_comb_gaussianMatrixMeasure {N : ℕ} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
      (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ fun q ↦ a * p.1 q + b * p.2 q) =
      gaussianMatrixMeasure N := by
  let P2 := (gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)
  let Z : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) → Fin N × Fin N → ℝ :=
    fun p q ↦ a * p.1 q + b * p.2 q
  have hZ_meas : Measurable Z := by rw [measurable_pi_iff]; intro q; fun_prop
  have hZ_indep : iIndepFun (fun q p ↦ Z p q) P2 :=
    iIndepFun_prod_of_iIndepFun (fun _ x y ↦ a * x + b * y)
      (iIndepFun_eval_gaussianMatrixMeasure N) (iIndepFun_eval_gaussianMatrixMeasure N)
      (fun q ↦ measurable_pi_apply q) (fun q ↦ measurable_pi_apply q) (fun _ ↦ by fun_prop)
  have hZ_law : ∀ q : Fin N × Fin N, P2.map (fun p ↦ Z p q) = gaussianReal 0 1 := fun q ↦ by
    have h1 : HasLaw (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ p.1 q)
        (gaussianReal 0 1) P2 := by
      refine ⟨((measurable_pi_apply q).comp measurable_fst).aemeasurable, ?_⟩
      change P2.map ((fun f : Fin N × Fin N → ℝ ↦ f q) ∘ Prod.fst) = gaussianReal 0 1
      rw [← Measure.map_map (measurable_pi_apply q) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact (hasLaw_eval_gaussianMatrixMeasure N q).map_eq
    have h2 : HasLaw (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ p.2 q)
        (gaussianReal 0 1) P2 := by
      refine ⟨((measurable_pi_apply q).comp measurable_snd).aemeasurable, ?_⟩
      change P2.map ((fun f : Fin N × Fin N → ℝ ↦ f q) ∘ Prod.snd) = gaussianReal 0 1
      rw [← Measure.map_map (measurable_pi_apply q) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      exact (hasLaw_eval_gaussianMatrixMeasure N q).map_eq
    have hind : IndepFun (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ a * p.1 q)
        (fun p ↦ b * p.2 q) P2 :=
      (indepFun_fst_snd_prod (μ := gaussianMatrixMeasure N) (ν := gaussianMatrixMeasure N)).comp
        (measurable_const.mul (measurable_pi_apply q))
        (measurable_const.mul (measurable_pi_apply q))
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind
      (gaussianReal_const_mul h1 a) (gaussianReal_const_mul h2 b)
    rw [mul_zero, mul_zero, add_zero, mul_one, mul_one] at hsum
    exact hsum.trans (congr_arg (gaussianReal 0) (NNReal.eq hab))
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ ((measurable_pi_apply q).comp hZ_meas
    ).aemeasurable)).mp hZ_indep
  change P2.map Z = gaussianMatrixMeasure N
  rw [gaussianMatrixMeasure_def]
  simpa only [Function.comp_def, hZ_law] using hpi

/-- **OU semigroup property in law**: applying `matrixOUMix t₁` and then `matrixOUMix t₂` with
independent GUE samples has the same law as a single `matrixOUMix (1 - (1 - t₁) * (1 - t₂))`. -/
theorem map_matrixOUMix_comp {N : ℕ} {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) (A : Matrix (Fin N) (Fin N) ℂ) :
    ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
      (fun p ↦ matrixOUMix t₂ (matrixOUMix t₁ A p.1) p.2) =
    (gaussianMatrixMeasure N).map
      (fun g ↦ matrixOUMix (1 - (1 - t₁) * (1 - t₂)) A g) := by
  set t : ℝ := 1 - (1 - t₁) * (1 - t₂)
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  by_cases ht_eq : t = 0
  · have ht₁_eq : t₁ = 0 := by nlinarith
    have ht₂_eq : t₂ = 0 := by nlinarith
    rw [ht_eq, ht₁_eq, ht₂_eq]
    simp only [matrixOUMix_zero, Measure.map_const, measure_univ, one_smul]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    set a : ℝ := Real.sqrt ((1 - t₂) * t₁ / t)
    set b : ℝ := Real.sqrt (t₂ / t)
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div,
        div_eq_one_iff_eq ht_pos.ne']; dsimp only [t]; ring
    have hfactor : ∀ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        matrixOUMix t₂ (matrixOUMix t₁ A p.1) p.2 =
          matrixOUMix t A (fun q ↦ a * p.1 q + b * p.2 q) := fun p ↦ by
      ext i j
      have hGlin : gaussianEnsemble 2 N (fun q ↦ a * p.1 q + b * p.2 q) i j =
          (a : ℂ) * gaussianEnsemble 2 N p.1 i j + (b : ℂ) * gaussianEnsemble 2 N p.2 i j := by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [gaussianEnsemble_apply_of_lt_of_ne_one (β := 2) _ (by decide) hij]
          push_cast; ring
        · simp only [gaussianEnsemble_apply_self_of_ne_one (β := 2) _ (by decide) i]
          push_cast; ring
        · simp only [gaussianEnsemble_apply_of_gt_of_ne_one (β := 2) _ (by decide) hji]
          push_cast; ring
      have hc0 : Real.sqrt (1 - t₂) * Real.sqrt (1 - t₁) = Real.sqrt (1 - t) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; dsimp only [t]; ring
      have hc1 : Real.sqrt t * a = Real.sqrt (1 - t₂) * Real.sqrt t₁ := by
        dsimp only [a]; rw [← Real.sqrt_mul ht0, ← Real.sqrt_mul (by linarith)]
        congr 1; field_simp [ht_pos.ne']
      have hc2 : Real.sqrt t * b = Real.sqrt t₂ := by
        dsimp only [b]; rw [← Real.sqrt_mul ht0]; congr 1; field_simp [ht_pos.ne']
      simp only [matrixOUMix_apply, hGlin, mul_add, ← mul_assoc, ← Complex.ofReal_mul,
        hc0, hc1, hc2]; ring
    have hm1 : Measurable fun g : Fin N × Fin N → ℝ ↦ matrixOUMix t A g := by
      change Measurable fun g i j ↦ matrixOUMix t A g i j
      rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
      exact measurable_const.add
        (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
    have hm2 : Measurable fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        fun q ↦ a * p.1 q + b * p.2 q := by
      rw [measurable_pi_iff]; intro q; fun_prop
    rw [show (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
          matrixOUMix t₂ (matrixOUMix t₁ A p.1) p.2) =
        (fun g ↦ matrixOUMix t A g) ∘ (fun p q ↦ a * p.1 q + b * p.2 q) from funext hfactor,
      ← Measure.map_map hm1 hm2, map_linear_comb_gaussianMatrixMeasure hab]

/-- **GUE stationarity under `matrixOUMix`**: mixing two independent `GUE(N)` matrices with
weights `√(1 - s)` and `√s` (`s ∈ [0, 1]`) reproduces the exact `GUE(N)` distribution. -/
theorem map_matrixOUMix_gaussianEnsemble_two {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
      (fun p ↦ matrixOUMix s (gaussianEnsemble 2 N p.1) p.2) =
    (gaussianMatrixMeasure N).map (gaussianEnsemble 2 N) := by
  have h1 := map_matrixOUMix_comp (N := N) (t₁ := 1) (t₂ := s) zero_le_one le_rfl hs0 hs1 0
  simpa only [matrixOUMix_one, sub_self, zero_mul, sub_zero] using h1

/-- `matrixOUMix s` preserves `IsAsymptoticWignerMatrix` with bounds `(min a₁ 1, max a₂ 1, a₃)`. -/
theorem isAsymptoticWignerMatrix_matrixOUMix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {a₁ a₂ a₃ s : ℝ}
    (hW : IsAsymptoticWignerMatrix H P a₁ a₂ a₃) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsAsymptoticWignerMatrix (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ matrixOUMix s (H ωg.1) ωg.2)
      (P.prod (gaussianMatrixMeasure N)) (min a₁ 1) (max a₂ 1) a₃ := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨ha₁, ha₁₂, ha₃, hH_herm, hH_meas, hH_ind, hH_lp, hH_mean, hH_row, hH_lo, hH_hi⟩
  rcases (isGeneralizedWignerMatrix_def _ _ _ _).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN) with
    ⟨_, _, _, hG_meas, hG_ind, hG_lp, hG_mean, _, hG_lo, hG_hi⟩
  set P2 := P.prod (gaussianMatrixMeasure N)
  set cA : ℂ := ((Real.sqrt (1 - s) : ℝ) : ℂ)
  set cG : ℂ := ((Real.sqrt s : ℝ) : ℂ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG_var (i j : Fin N) :
      ∫ g, ‖gaussianEnsemble 2 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N = 1 / (N : ℝ) := by
    by_cases hij : i = j
    · subst hij
      rw [show (fun g ↦ ‖gaussianEnsemble 2 N g i i‖ ^ 2) = fun g ↦ (N : ℝ)⁻¹ * g (i, i) ^ 2 from
        funext fun g ↦ by
          rw [gaussianEnsemble_apply_self_of_ne_one (β := 2) g (by decide) i, norm_mul, mul_pow,
            norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hN_pos.le, sq_abs],
        integral_const_mul, integral_eval_sq_gaussianMatrixMeasure, mul_one, one_div]
    · exact le_antisymm (hG_hi i j) (hG_lo i j hij)
  have hA_lp2 (i j : Fin N) : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ H ωg.1 i j) 2 P2 :=
    (hH_lp i j).comp_measurePreserving measurePreserving_fst
  have hG_lp2 (i j : Fin N) :
      MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ gaussianEnsemble 2 N ωg.2 i j) 2 P2 :=
    (hG_lp i j).comp_measurePreserving measurePreserving_snd
  have hmean (i j : Fin N) : ∫ ωg, matrixOUMix s (H ωg.1) ωg.2 i j ∂P2 = 0 := by
    simp_rw [matrixOUMix_apply]
    rw [integral_add (((hA_lp2 i j).integrable one_le_two).const_mul cA)
        (((hG_lp2 i j).integrable one_le_two).const_mul cG),
      integral_const_mul, integral_const_mul,
      integral_prod_fst ((hH_lp i j).integrable one_le_two),
      integral_prod_snd ((hG_lp i j).integrable one_le_two),
      hH_mean i j, hG_mean i j, mul_zero, mul_zero, add_zero]
  have hvar (i j : Fin N) :
      ∫ ωg, ‖matrixOUMix s (H ωg.1) ωg.2 i j‖ ^ 2 ∂P2 =
        (1 - s) * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) + s * (1 / (N : ℝ)) := by
    have hexp : ∀ ωg : Ω × (Fin N × Fin N → ℝ),
        ‖matrixOUMix s (H ωg.1) ωg.2 i j‖ ^ 2 =
          (1 - s) * ‖H ωg.1 i j‖ ^ 2 + s * ‖gaussianEnsemble 2 N ωg.2 i j‖ ^ 2 +
            2 * (Real.sqrt (1 - s) * Real.sqrt s) *
              (H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)).re := fun ωg ↦ by
      rw [matrixOUMix_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      have h1 : Complex.normSq (cA * H ωg.1 i j) = (1 - s) * ‖H ωg.1 i j‖ ^ 2 := by
        rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith),
          Complex.normSq_eq_norm_sq]
      have h2 : Complex.normSq (cG * gaussianEnsemble 2 N ωg.2 i j) =
          s * ‖gaussianEnsemble 2 N ωg.2 i j‖ ^ 2 := by
        rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hs0, Complex.normSq_eq_norm_sq]
      have h3 : (cA * H ωg.1 i j * starRingEnd ℂ (cG * gaussianEnsemble 2 N ωg.2 i j)).re =
          (Real.sqrt (1 - s) * Real.sqrt s) *
            (H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)).re := by
        rw [map_mul, Complex.conj_ofReal,
          show cA * H ωg.1 i j * (cG * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)) =
              ((Real.sqrt (1 - s) * Real.sqrt s : ℝ) : ℂ) *
                (H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)) by push_cast; ring,
          Complex.re_ofReal_mul]
      rw [h1, h2]; linarith [h3]
    simp_rw [hexp]
    have hi1 := (hA_lp2 i j).norm.integrable_sq.const_mul (1 - s)
    have hi2 := (hG_lp2 i j).norm.integrable_sq.const_mul s
    have hi12 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (1 - s) * ‖H ωg.1 i j‖ ^ 2 + s * ‖gaussianEnsemble 2 N ωg.2 i j‖ ^ 2) P2 := hi1.add hi2
    have hcross_int : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)) P2 :=
      ((hH_lp i j).integrable one_le_two).mul_prod
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp ((hG_lp i j).integrable one_le_two))
    have hi3 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        2 * (Real.sqrt (1 - s) * Real.sqrt s) *
          (H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)).re) P2 :=
      (Complex.reCLM.integrable_comp hcross_int).const_mul _
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_prod_fst (hH_lp i j).norm.integrable_sq,
      integral_prod_snd (hG_lp i j).norm.integrable_sq, hG_var i j,
      show (∫ ωg, (H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j)).re ∂P2) =
          (∫ ωg, H ωg.1 i j * starRingEnd ℂ (gaussianEnsemble 2 N ωg.2 i j) ∂P2).re from
        Complex.reCLM.integral_comp_comm hcross_int,
      integral_prod_mul (f := fun ω ↦ H ω i j)
        (g := fun g ↦ starRingEnd ℂ (gaussianEnsemble 2 N g i j)),
      hH_mean i j, zero_mul, Complex.zero_re, mul_zero, add_zero]
  refine (isAsymptoticWignerMatrix_def _ _ _ _ _).mpr ⟨lt_min ha₁ zero_lt_one,
    (min_le_left _ _).trans (ha₁₂.trans (le_max_left _ _)), ha₃,
    fun ωg ↦ isHermitian_matrixOUMix s (hH_herm ωg.1) ωg.2,
    fun i j ↦ (measurable_const.mul ((hH_meas i j).comp measurable_fst)).add
      (measurable_const.mul ((hG_meas i j).comp measurable_snd)),
    iIndepFun_prod_of_iIndepFun (fun _ x y ↦ cA * x + cG * y) hH_ind hG_ind
      (fun p ↦ hH_meas p.val.1 p.val.2) (fun p ↦ hG_meas p.val.1 p.val.2) (fun _ ↦ by fun_prop),
    fun i j ↦ ((hA_lp2 i j).const_mul cA).add ((hG_lp2 i j).const_mul cG),
    hmean, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · simp_rw [hvar i _]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul,
      show (N : ℝ) * (s * (1 / (N : ℝ))) = s by field_simp [hN_pos.ne'],
      show (1 - s) * (∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) + s - 1 =
        (1 - s) * ((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1) by ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hH_row i)
  · rw [hvar i j]
    nlinarith [hH_lo i j hij, div_le_div_of_nonneg_right (min_le_left a₁ 1) hN_pos.le,
      div_le_div_of_nonneg_right (min_le_right a₁ 1) hN_pos.le]
  · rw [hvar i j]
    nlinarith [hH_hi i j, div_le_div_of_nonneg_right (le_max_left a₂ 1) hN_pos.le,
      div_le_div_of_nonneg_right (le_max_right a₂ 1) hN_pos.le]

/-- `matrixOUMix s` preserves `IsComplexHermitianEnsemble`. -/
theorem isComplexHermitianEnsemble_matrixOUMix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {a₁ a₂ a₃ s : ℝ}
    (hW : IsAsymptoticWignerMatrix H P a₁ a₂ a₃) (hC : IsComplexHermitianEnsemble H P) :
    IsComplexHermitianEnsemble
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ matrixOUMix s (H ωg.1) ωg.2)
      (P.prod (gaussianMatrixMeasure N)) := by
  rw [isComplexHermitianEnsemble_def]; intro i j hij
  have hC_ij := (isComplexHermitianEnsemble_def _ _).mp hC i j hij
  have hG_ij := (isComplexHermitianEnsemble_def _ _).mp
    (isComplexHermitianEnsemble_gaussianEnsemble_two N) i j hij
  set P2 := P.prod (gaussianMatrixMeasure N)
  set α : ℝ := Real.sqrt (1 - s)
  set β : ℝ := Real.sqrt s
  have hH_meas := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.1 i j
  have hH_lp := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.2.2.1 i j
  have hH_mean := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.2.2.2.1 i j
  have hG_meas := measurable_gaussianEnsemble_two_apply N i j
  have hre (ωg : Ω × (Fin N × Fin N → ℝ)) :
      (matrixOUMix s (H ωg.1) ωg.2 i j).re =
        α * (H ωg.1 i j).re + β * (gaussianEnsemble 2 N ωg.2 i j).re := by
    simp [matrixOUMix_apply, α, β]
  have him (ωg : Ω × (Fin N × Fin N → ℝ)) :
      (matrixOUMix s (H ωg.1) ωg.2 i j).im =
        α * (H ωg.1 i j).im + β * (gaussianEnsemble 2 N ωg.2 i j).im := by
    simp [matrixOUMix_apply, α, β]
  simp_rw [hre, him]
  refine ⟨indepFun_prod_of_indepFun (fun x y ↦ α * x + β * y) (fun x y ↦ α * x + β * y)
      hC_ij.1 hG_ij.1 (Complex.measurable_re.comp hH_meas) (Complex.measurable_im.comp hH_meas)
      (Complex.measurable_re.comp hG_meas) (Complex.measurable_im.comp hG_meas)
      (by fun_prop) (by fun_prop), ?_⟩
  have hre_mean : ∫ ω, (H ω i j).re ∂P = 0 := by
    rw [show (∫ ω, (H ω i j).re ∂P) = (∫ ω, H ω i j ∂P).re from
      Complex.reCLM.integral_comp_comm (hH_lp.integrable one_le_two), hH_mean, Complex.zero_re]
  have him_mean : ∫ ω, (H ω i j).im ∂P = 0 := by
    rw [show (∫ ω, (H ω i j).im ∂P) = (∫ ω, H ω i j ∂P).im from
      Complex.imCLM.integral_comp_comm (hH_lp.integrable one_le_two), hH_mean, Complex.zero_im]
  have hsq_split (X : Ω → ℝ) (Y : (Fin N × Fin N → ℝ) → ℝ)
      (hX_lp : MemLp X 2 P) (hY_lp : MemLp Y 2 (gaussianMatrixMeasure N))
      (hX0 : ∫ ω, X ω ∂P = 0) :
      ∫ ωg, (α * X ωg.1 + β * Y ωg.2) ^ 2 ∂P2 =
        α ^ 2 * (∫ ω, X ω ^ 2 ∂P) + β ^ 2 * (∫ g, Y g ^ 2 ∂gaussianMatrixMeasure N) := by
    simp_rw [show ∀ ωg : Ω × (Fin N × Fin N → ℝ), (α * X ωg.1 + β * Y ωg.2) ^ 2 =
        α ^ 2 * X ωg.1 ^ 2 + β ^ 2 * Y ωg.2 ^ 2 + (2 * α * β) * (X ωg.1 * Y ωg.2) from
      fun _ ↦ by ring]
    have hX2 : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ X ωg.1) 2 P2 :=
      hX_lp.comp_measurePreserving measurePreserving_fst
    have hY2 : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ Y ωg.2) 2 P2 :=
      hY_lp.comp_measurePreserving measurePreserving_snd
    have h1 := hX2.integrable_sq.const_mul (α ^ 2)
    have h2 := hY2.integrable_sq.const_mul (β ^ 2)
    have h12 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        α ^ 2 * X ωg.1 ^ 2 + β ^ 2 * Y ωg.2 ^ 2) P2 := h1.add h2
    have h3 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (2 * α * β) * (X ωg.1 * Y ωg.2)) P2 :=
      ((hX_lp.integrable one_le_two).mul_prod (hY_lp.integrable one_le_two)).const_mul (2 * α * β)
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_prod_fst hX_lp.integrable_sq,
      integral_prod_snd hY_lp.integrable_sq, integral_prod_mul, hX0, zero_mul, mul_zero,
      add_zero]
  have hG_lp := ((isGeneralizedWignerMatrix_def _ _ _ _).mp
    (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN)).2.2.2.2.2.1 i j
  have hH_re : MemLp (fun ω ↦ (H ω i j).re) 2 P := Complex.reCLM.comp_memLp' hH_lp
  have hH_im : MemLp (fun ω ↦ (H ω i j).im) 2 P := Complex.imCLM.comp_memLp' hH_lp
  have hG_re : MemLp (fun g ↦ (gaussianEnsemble 2 N g i j).re) 2 (gaussianMatrixMeasure N) :=
    Complex.reCLM.comp_memLp' hG_lp
  have hG_im : MemLp (fun g ↦ (gaussianEnsemble 2 N g i j).im) 2 (gaussianMatrixMeasure N) :=
    Complex.imCLM.comp_memLp' hG_lp
  rw [hsq_split _ _ hH_re hG_re hre_mean, hsq_split _ _ hH_im hG_im him_mean, hC_ij.2, hG_ij.2]

/-- Explicit uniform moment bound function for `matrixOUMix` and `gaussianDivisibleMatrix`. -/
@[expose] def divisibleMomentBound (μ : ℕ → ℝ) (p : ℕ) : ℝ :=
  2 ^ p * (2 ^ p * μ p + 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1))

/-- `divisibleMomentBound μ p` is strictly positive whenever `μ p > 0`. -/
theorem divisibleMomentBound_pos {μ : ℕ → ℝ} (hμ : ∀ p, 1 ≤ p → 0 < μ p) {p : ℕ} (hp : 1 ≤ p) :
    0 < divisibleMomentBound μ p := by
  have h1 : 0 < μ p := hμ p hp
  have h2 : 0 < Real.Gamma ((p : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  unfold divisibleMomentBound; positivity

/-- Uniform `p`-th moment bound for `matrixOUMix s`. -/
theorem uniformMoments_matrixOUMix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {μ_H : ℕ → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hMom : ∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_H p)
    (p : ℕ) (hp : 1 ≤ p) (i j : Fin N) :
    MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j) p
        (P.prod (gaussianMatrixMeasure N)) ∧
    ∫ ωg : Ω × (Fin N × Fin N → ℝ),
        ‖((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j‖ ^ p
        ∂(P.prod (gaussianMatrixMeasure N)) ≤
      2 ^ p * (μ_H p + 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1)) := by
  set P2 := P.prod (gaussianMatrixMeasure N)
  set cA : ℂ := ((Real.sqrt (1 - s) : ℝ) : ℂ)
  set cG : ℂ := ((Real.sqrt s : ℝ) : ℂ)
  have hG_mom := ((hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_two p hp).2
    N hN i j
  have hA_lp : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      ((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j) p P2 :=
    (hMom p hp i j).1.comp_measurePreserving measurePreserving_fst
  have hG_lp : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j) p P2 :=
    hG_mom.1.comp_measurePreserving measurePreserving_snd
  have hrew : (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      ((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j) =
      fun ωg ↦ cA * (((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j) +
        cG * (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j) := by
    ext ωg; simp only [matrixOUMix_apply, cA, cG]; ring
  have hlp : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      ((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j) p P2 :=
    hrew ▸ (hA_lp.const_mul cA).add (hG_lp.const_mul cG)
  refine ⟨hlp, ?_⟩
  have hpt : ∀ ωg : Ω × (Fin N × Fin N → ℝ),
      ‖((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j‖ ^ p ≤
        2 ^ p * (‖((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j‖ ^ p +
          ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j‖ ^ p) := fun ωg ↦ by
    set u := ‖((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j‖
    set v := ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j‖
    have hnorm : ‖((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j‖ ≤ u + v := by
      rw [congr_fun hrew ωg]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hs1)
    calc ‖((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j‖ ^ p
        ≤ (u + v) ^ p := pow_le_pow_left₀ (norm_nonneg _) hnorm p
      _ ≤ (2 * max u v) ^ p := pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left u v, le_max_right u v]) p
      _ = 2 ^ p * (max u v) ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (u ^ p + v ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total u v with huv | hvu
          · rw [max_eq_right huv]; linarith [pow_nonneg (norm_nonneg
              (((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j)) p]
          · rw [max_eq_left hvu]; linarith [pow_nonneg (norm_nonneg
              (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j)) p]
  have hint_A := hA_lp.integrable_norm_pow (by omega)
  have hint_G := hG_lp.integrable_norm_pow (by omega)
  calc ∫ ωg, ‖((Real.sqrt N : ℝ) : ℂ) * matrixOUMix s (H ωg.1) ωg.2 i j‖ ^ p ∂P2
      ≤ ∫ ωg, 2 ^ p * (‖((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j‖ ^ p +
          ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j‖ ^ p) ∂P2 :=
        integral_mono (hlp.integrable_norm_pow (by omega)) ((hint_A.add hint_G).const_mul _) hpt
    _ = 2 ^ p * ((∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P) +
          (∫ g, ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N g i j‖ ^ p
            ∂gaussianMatrixMeasure N)) := by
        rw [integral_const_mul, integral_add hint_A hint_G,
          integral_prod_fst ((hMom p hp i j).1.integrable_norm_pow (by omega)),
          integral_prod_snd (hG_mom.1.integrable_norm_pow (by omega))]
    _ ≤ 2 ^ p * (μ_H p + 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hMom p hp i j).2 hG_mom.2) (by positivity)

end MatrixOUMix

/-! ### Section 3: Variance-matched Gaussian-divisible construction `H_0` and `H_t` -/

section GaussianDivisibleConstruction

/-- Entry second moment `S_{ij} = E[‖H_{ij}‖^2]`. -/
def entryVariance {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (i j : Fin N) : ℝ :=
  ∫ ω, ‖H ω i j‖ ^ 2 ∂P

/-- Variance-matching entrywise scaling factor `α_{ij}` for `H_0`: `1` on the diagonal and
`√((S_{ij} - t/N) / ((1 - t) S_{ij}))` off the diagonal. -/
def divisibleScale {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ) (i j : Fin N) : ℝ :=
  if i = j then 1
  else Real.sqrt ((entryVariance H P i j - t / (N : ℝ)) / ((1 - t) * entryVariance H P i j))

/-- Rescaled base matrix `H_0` with `(H_0)_{ij} = α_{ij} H_{ij}`. -/
def bulkDivBase {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ((divisibleScale H P t i j : ℝ) : ℂ) * H ω i j

/-- Variance-matched Gaussian-divisible matrix `H_t = √(1 - t) H_0 + √t G`. -/
@[expose] def gaussianDivisibleMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ)
    (ωg : Ω × (Fin N × Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℂ :=
  matrixOUMix t (bulkDivBase H P t ωg.1) ωg.2

@[simp] theorem divisibleScale_self {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ) (i : Fin N) :
    divisibleScale H P t i i = 1 := by simp [divisibleScale]

/-- Symmetry of `entryVariance` for Hermitian matrices. -/
theorem entryVariance_symm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (i j : Fin N) :
    entryVariance H P i j = entryVariance H P j i := by
  unfold entryVariance; congr 1; ext ω
  have hst : star (H ω i j) = H ω j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hH ω) j) i
  rw [← norm_star, hst]

/-- Symmetry of `divisibleScale` for Hermitian matrices. -/
theorem divisibleScale_symm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (t : ℝ) (i j : Fin N) :
    divisibleScale H P t i j = divisibleScale H P t j i := by
  unfold divisibleScale; by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, entryVariance_symm hH P i j]

/-- `bulkDivBase` is Hermitian whenever `H` is Hermitian. -/
theorem bulk_isHerm_divBase {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (t : ℝ) (ω : Ω) : (bulkDivBase H P t ω).IsHermitian := by
  ext i j
  simp only [bulkDivBase, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, divisibleScale_symm hH P t j i]
  have hst : star (H ω j i) = H ω i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hH ω) i) j
  rw [← Complex.star_def, hst, mul_comm]

/-- `gaussianDivisibleMatrix` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_gaussianDivisibleMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (t : ℝ) (ωg : Ω × (Fin N × Fin N → ℝ)) :
    (gaussianDivisibleMatrix H P t ωg).IsHermitian :=
  isHermitian_matrixOUMix t (bulk_isHerm_divBase hH P t ωg.1) ωg.2

/-- Exact variance-matching identity off the diagonal:
`(1 - t) * divisibleScale^2 * S_{ij} = S_{ij} - t / N`. -/
theorem divisibleScale_sq_mul_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    {i j : Fin N} (hij : i ≠ j) :
    (1 - t) * divisibleScale H P t i j ^ 2 * entryVariance H P i j =
      entryVariance H P i j - t / (N : ℝ) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₁ : 0 < c₁ := hWd.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_ge : c₁ / (N : ℝ) ≤ entryVariance H P i j := hWd.2.2.2.2.2.2.2.2.2.1 i j hij
  have hS_pos : 0 < entryVariance H P i j := lt_of_lt_of_le (by positivity) hS_ge
  have ht_c : t ≤ c₁ / 2 := ht1.trans (min_le_left _ _)
  have ht_h : t ≤ 1 / 2 := ht1.trans (min_le_right _ _)
  have hnum_nn : 0 ≤ entryVariance H P i j - t / (N : ℝ) := by
    linarith [div_le_div_of_nonneg_right (by linarith : t ≤ c₁) hN_pos.le]
  have hden_pos : 0 < (1 - t) * entryVariance H P i j := mul_pos (by linarith) hS_pos
  simp only [divisibleScale, hij, ↓reduceIte]
  rw [Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le)]
  field_simp [(by linarith : (1 - t) ≠ 0), hS_pos.ne']

/-- Uniform bounds on `divisibleScale` when `0 ≤ t ≤ min (c₁ / 2) (1 / 2)`:
`divisibleScale^2 ∈ [1/2, 2]` and `divisibleScale ∈ [0, 2]`. -/
theorem divisibleScale_bounds {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (i j : Fin N) :
    1 / 2 ≤ divisibleScale H P t i j ^ 2 ∧ divisibleScale H P t i j ^ 2 ≤ 2 ∧
      0 ≤ divisibleScale H P t i j ∧ divisibleScale H P t i j ≤ 2 := by
  by_cases hij : i = j
  · subst hij; simp only [divisibleScale_self, one_pow]; norm_num
  · have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
    have hc₁ : 0 < c₁ := hWd.1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hS_ge : c₁ / (N : ℝ) ≤ entryVariance H P i j := hWd.2.2.2.2.2.2.2.2.2.1 i j hij
    have hS_pos : 0 < entryVariance H P i j := lt_of_lt_of_le (by positivity) hS_ge
    have ht_c : t ≤ c₁ / 2 := ht1.trans (min_le_left _ _)
    have ht_h : t ≤ 1 / 2 := ht1.trans (min_le_right _ _)
    have htN_le : t / (N : ℝ) ≤ entryVariance H P i j / 2 := by
      have h1 : t / (N : ℝ) ≤ (c₁ / 2) / (N : ℝ) := div_le_div_of_nonneg_right ht_c hN_pos.le
      linarith [show (c₁ / 2) / (N : ℝ) = (c₁ / (N : ℝ)) / 2 by ring]
    have hden_pos : 0 < (1 - t) * entryVariance H P i j := mul_pos (by linarith) hS_pos
    have hsq_eq : divisibleScale H P t i j ^ 2 =
        (entryVariance H P i j - t / (N : ℝ)) / ((1 - t) * entryVariance H P i j) := by
      simp only [divisibleScale, hij, ↓reduceIte]
      exact Real.sq_sqrt (div_nonneg (by linarith) hden_pos.le)
    have hlo : 1 / 2 ≤ divisibleScale H P t i j ^ 2 := by
      rw [hsq_eq, le_div_iff₀ hden_pos]; nlinarith
    have hhi : divisibleScale H P t i j ^ 2 ≤ 2 := by
      rw [hsq_eq, div_le_iff₀ hden_pos]
      nlinarith [show (0 : ℝ) ≤ t / (N : ℝ) by positivity]
    have hnn : 0 ≤ divisibleScale H P t i j := by
      simp only [divisibleScale, hij, ↓reduceIte]; exact Real.sqrt_nonneg _
    exact ⟨hlo, hhi, hnn, by nlinarith⟩

/-- `bulkDivBase H P t` is an `IsAsymptoticWignerMatrix` with parameters
`(c₁ / 2, 2 * c₂, 2 * (c₃ + c₂ + 1))`. -/
theorem isAsymptoticWignerMatrix_divisibleBase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2)) :
    IsAsymptoticWignerMatrix (bulkDivBase H P t) P (c₁ / 2) (2 * c₂) (2 * (c₃ + c₂ + 1)) := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨hc₁, hc₁₂, hc₃, hH_herm, hH_meas, hH_ind, hH_lp, hH_mean, hH_row, hH_lo, hH_hi⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht_h : t ≤ 1 / 2 := ht1.trans (min_le_right _ _)
  have hvar (i j : Fin N) :
      ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P =
        divisibleScale H P t i j ^ 2 * entryVariance H P i j := by
    rw [show (fun ω ↦ ‖bulkDivBase H P t ω i j‖ ^ 2) =
        fun ω ↦ divisibleScale H P t i j ^ 2 * ‖H ω i j‖ ^ 2 from funext fun ω ↦ by
      simp only [bulkDivBase, Matrix.of_apply, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs], integral_const_mul]; rfl
  refine (isAsymptoticWignerMatrix_def _ _ _ _ _).mpr ⟨by linarith, by linarith, by linarith,
    bulk_isHerm_divBase hH_herm P t, fun i j ↦ measurable_const.mul (hH_meas i j),
    by simpa only [Function.comp_def, bulkDivBase, Matrix.of_apply] using
      hH_ind.comp (fun p x ↦ ((divisibleScale H P t p.val.1 p.val.2 : ℝ) : ℂ) * x)
        (fun _ ↦ measurable_const.mul measurable_id),
    fun i j ↦ (hH_lp i j).const_mul _,
    fun i j ↦ by simp only [bulkDivBase, Matrix.of_apply, integral_const_mul, hH_mean i j,
      mul_zero],
    fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have h1mt : 0 < 1 - t := by linarith
    have hsum_mul : (1 - t) * (∑ j : Fin N, ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P - 1) =
        (∑ j : Fin N, entryVariance H P i j - 1) + t * (1 / (N : ℝ) - entryVariance H P i i) := by
      have hterm : ∀ j : Fin N,
          (1 - t) * ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P =
            if j = i then (1 - t) * entryVariance H P i i
            else entryVariance H P i j - t / (N : ℝ) := fun j ↦ by
        rw [hvar i j]; split_ifs with hji
        · subst hji; rw [divisibleScale_self, one_pow, one_mul]
        · rw [← mul_assoc]; exact divisibleScale_sq_mul_eq hN hW ht1 (Ne.symm hji)
      rw [mul_sub, mul_one, Finset.mul_sum]; simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl (g := fun j ↦ entryVariance H P i j - t / (N : ℝ))
          (fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      have hfull := Finset.add_sum_erase _ (fun j ↦ entryVariance H P i j) (Finset.mem_univ i)
      have hNcancel : ((N : ℝ) - 1) * (t / (N : ℝ)) = t - t / (N : ℝ) := by
        field_simp [hN_pos.ne']
      rw [hNcancel]; linarith [hfull, show t * (1 / (N : ℝ)) = t / (N : ℝ) by ring]
    have hSii_nn : 0 ≤ entryVariance H P i i := integral_nonneg fun _ ↦ sq_nonneg _
    have hSii_le : entryVariance H P i i ≤ c₂ / (N : ℝ) := hH_hi i i
    have hrow_i : |∑ j : Fin N, entryVariance H P i j - 1| ≤ c₃ / (N : ℝ) := hH_row i
    have habs_diff : |1 / (N : ℝ) - entryVariance H P i i| ≤ (c₂ + 1) / (N : ℝ) := by
      rw [abs_le, show (c₂ + 1) / (N : ℝ) = c₂ / (N : ℝ) + 1 / (N : ℝ) by ring]
      exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity], by linarith⟩
    have habs_rhs : (1 - t) * |∑ j : Fin N, ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P - 1| ≤
        (c₃ + c₂ + 1) / (N : ℝ) := by
      rw [← abs_of_pos h1mt, ← abs_mul, hsum_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have h2 := (mul_le_of_le_one_left (abs_nonneg _) (by linarith : t ≤ 1)).trans habs_diff
      linarith [show c₃ / (N : ℝ) + (c₂ + 1) / (N : ℝ) = (c₃ + c₂ + 1) / (N : ℝ) by ring]
    calc |∑ j : Fin N, ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P - 1|
        ≤ 2 * ((1 - t) * |∑ j : Fin N, ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P - 1|) := by
          nlinarith [abs_nonneg (∑ j : Fin N, ∫ ω, ‖bulkDivBase H P t ω i j‖ ^ 2 ∂P - 1)]
      _ ≤ 2 * ((c₃ + c₂ + 1) / (N : ℝ)) := mul_le_mul_of_nonneg_left habs_rhs zero_le_two
      _ = 2 * (c₃ + c₂ + 1) / (N : ℝ) := by ring
  · rw [hvar i j]
    calc c₁ / 2 / (N : ℝ) = (1 / 2) * (c₁ / (N : ℝ)) := by ring
      _ ≤ divisibleScale H P t i j ^ 2 * entryVariance H P i j :=
        mul_le_mul (divisibleScale_bounds hN hW ht0 ht1 i j).1 (hH_lo i j hij)
          (by positivity) (sq_nonneg _)
  · rw [hvar i j]
    calc divisibleScale H P t i j ^ 2 * entryVariance H P i j
        ≤ 2 * (c₂ / (N : ℝ)) := mul_le_mul (divisibleScale_bounds hN hW ht0 ht1 i j).2.1
          (hH_hi i j) (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_two
      _ = 2 * c₂ / (N : ℝ) := by ring

/-- `bulkDivBase H P t` preserves `IsComplexHermitianEnsemble`. -/
theorem isComplexHermitianEnsemble_divisibleBase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} (t : ℝ)
    (hC : IsComplexHermitianEnsemble H P) :
    IsComplexHermitianEnsemble (bulkDivBase H P t) P := by
  rw [isComplexHermitianEnsemble_def]; intro i j hij
  have hC_ij := (isComplexHermitianEnsemble_def _ _).mp hC i j hij
  set α := divisibleScale H P t i j
  have hre : ∀ ω, (bulkDivBase H P t ω i j).re = α * (H ω i j).re := fun ω ↦ by
    simp [bulkDivBase, α]
  have him : ∀ ω, (bulkDivBase H P t ω i j).im = α * (H ω i j).im := fun ω ↦ by
    simp [bulkDivBase, α]
  simp_rw [hre, him]
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def] using hC_ij.1.comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  · simp_rw [mul_pow]; rw [integral_const_mul, integral_const_mul, hC_ij.2]

/-- Uniform `p`-th moments for `bulkDivBase H P t`. -/
theorem uniformMoments_divisibleBase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ p)
    (p : ℕ) (hp : 1 ≤ p) (i j : Fin N) :
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * bulkDivBase H P t ω i j) p P ∧
    ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * bulkDivBase H P t ω i j‖ ^ p ∂P ≤ 2 ^ p * μ p := by
  set α := divisibleScale H P t i j
  have hα := divisibleScale_bounds hN hW ht0 ht1 i j
  have hrew : ∀ ω, ((Real.sqrt N : ℝ) : ℂ) * bulkDivBase H P t ω i j =
      (α : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * H ω i j) := fun ω ↦ by
    simp only [bulkDivBase, Matrix.of_apply, α]; ring
  have hlp : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * bulkDivBase H P t ω i j) p P :=
    (funext hrew) ▸ (hMom p hp i j).1.const_mul (α : ℂ)
  refine ⟨hlp, ?_⟩
  have hpt : (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * bulkDivBase H P t ω i j‖ ^ p) =
      fun ω ↦ α ^ p * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p := funext fun ω ↦ by
    rw [hrew ω, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.2.2.1]
  rw [hpt, integral_const_mul]
  exact mul_le_mul (pow_le_pow_left₀ hα.2.2.1 hα.2.2.2 p) (hMom p hp i j).2
    (integral_nonneg fun _ ↦ by positivity) (by positivity)

/-- `gaussianDivisibleMatrix H P t` is an `IsAsymptoticWignerMatrix` with bounds
`(min (c₁ / 2) 1, max (2 * c₂) 1, 2 * (c₃ + c₂ + 1))`. -/
theorem isAsymptoticWignerMatrix_gaussianDivisibleMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2)) :
    IsAsymptoticWignerMatrix (gaussianDivisibleMatrix H P t)
      (P.prod (gaussianMatrixMeasure N)) (min (c₁ / 2) 1) (max (2 * c₂) 1)
      (2 * (c₃ + c₂ + 1)) :=
  isAsymptoticWignerMatrix_matrixOUMix hN
    (isAsymptoticWignerMatrix_divisibleBase hN hW ht0 ht1) ht0
    ((ht1.trans (min_le_right _ _)).trans (by norm_num))

/-- `gaussianDivisibleMatrix H P t` preserves `IsComplexHermitianEnsemble`. -/
theorem isComplexHermitianEnsemble_gaussianDivisibleMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2)) :
    IsComplexHermitianEnsemble (gaussianDivisibleMatrix H P t)
      (P.prod (gaussianMatrixMeasure N)) :=
  isComplexHermitianEnsemble_matrixOUMix hN
    (isAsymptoticWignerMatrix_divisibleBase hN hW ht0 ht1)
    (isComplexHermitianEnsemble_divisibleBase t hC)

/-- Uniform `p`-th moment bound `divisibleMomentBound μ p` for `gaussianDivisibleMatrix H P t`. -/
theorem uniformMoments_gaussianDivisibleMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ p)
    (p : ℕ) (hp : 1 ≤ p) (i j : Fin N) :
    MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ((Real.sqrt N : ℝ) : ℂ) * gaussianDivisibleMatrix H P t ωg i j) p
        (P.prod (gaussianMatrixMeasure N)) ∧
    ∫ ωg : Ω × (Fin N × Fin N → ℝ),
        ‖((Real.sqrt N : ℝ) : ℂ) * gaussianDivisibleMatrix H P t ωg i j‖ ^ p
        ∂(P.prod (gaussianMatrixMeasure N)) ≤ divisibleMomentBound μ p :=
  uniformMoments_matrixOUMix hN ht0 ((ht1.trans (min_le_right _ _)).trans (by norm_num))
    (uniformMoments_divisibleBase hN hW ht0 ht1 hMom) p hp i j

end GaussianDivisibleConstruction

/-! ### Section 4: `Fin N × Fin N` Hermitian real coordinate decomposition and moment matching -/

section HermitianRealCoords

/-- `N^2` real coordinates of an `N × N` Hermitian matrix indexed by `Fin N × Fin N`:
diagonal `(i, i) ↦ Re(A_{ii})`, upper triangle `(i < j) ↦ Re(A_{ij})`,
lower triangle `(j < i) ↦ Im(A_{ji})`. -/
def hermitianRealCoords {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im

/-- Corresponding rank-`≤ 2` Hermitian direction matrix for each `p : Fin N × Fin N`. -/
def hermitianDir {N : ℕ} (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if p.1 ≤ p.2 then Matrix.symmElementary p.1 p.2 else Matrix.skewHermitianElementary p.2 p.1

@[simp] theorem hermitianRealCoords_of_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {i j : Fin N} (h : i ≤ j) : hermitianRealCoords A (i, j) = (A i j).re := by
  simp [hermitianRealCoords, h]

@[simp] theorem hermitianRealCoords_of_gt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {i j : Fin N} (h : j < i) : hermitianRealCoords A (i, j) = (A j i).im := by
  simp [hermitianRealCoords, not_le.mpr h]

/-- Every `hermitianDir p` is Hermitian. -/
theorem isHermitian_hermitianDir {N : ℕ} (p : Fin N × Fin N) :
    (hermitianDir p).IsHermitian := by
  unfold hermitianDir; split_ifs
  · exact Matrix.isHermitian_symmElementary p.1 p.2
  · exact Matrix.isHermitian_skewHermitianElementary p.2 p.1

/-- `hermitianDir p` vanishes outside `{(p.1, p.2), (p.2, p.1)}`. -/
theorem hermitianDir_apply_eq_zero_of_ne {N : ℕ} (p : Fin N × Fin N) {u v : Fin N}
    (h1 : (u, v) ≠ (p.1, p.2)) (h2 : (u, v) ≠ (p.2, p.1)) :
    hermitianDir p u v = 0 := by
  rcases p with ⟨i, j⟩
  have ha : ¬ (i = u ∧ j = v) := fun h ↦ h1 (Prod.ext h.1.symm h.2.symm)
  have hb : ¬ (j = u ∧ i = v) := fun h ↦ h2 (Prod.ext h.1.symm h.2.symm)
  unfold hermitianDir; dsimp only; split_ifs with hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [Matrix.symmElementary_self]; simp [Matrix.single, ha]
    · rw [Matrix.symmElementary_of_ne hlt.ne]; simp [Matrix.single, ha, hb]
  · have hgt : j < i := not_le.mp hle
    rw [Matrix.skewHermitianElementary_of_ne hgt.ne]; simp [Matrix.single, ha, hb]

/-- Every entry of `hermitianDir p` has norm at most `1`. -/
theorem norm_hermitianDir_apply_le_one {N : ℕ} (p : Fin N × Fin N) (u v : Fin N) :
    ‖hermitianDir p u v‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  refine (Matrix.norm_apply_le_l2_opNorm (hermitianDir p) u v).trans ?_
  unfold hermitianDir; split_ifs
  · exact Matrix.l2_opNorm_symmElementary_le_one p.1 p.2
  · exact Matrix.l2_opNorm_skewHermitianElementary_le_one p.2 p.1

/-- Exact linear reconstruction: every Hermitian matrix equals
`∑ p : Fin N × Fin N, hermitianRealCoords A p • hermitianDir p`. -/
theorem linearMatrixEnsemble_hermitianRealCoords {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    Matrix.linearMatrixEnsemble (0 : Matrix (Fin N) (Fin N) ℂ) hermitianDir
      (hermitianRealCoords A) = A := by
  rw [Matrix.linearMatrixEnsemble_def, zero_add]; ext a b; rw [Matrix.sum_apply]
  have hsupp : ∀ p : Fin N × Fin N, p ≠ (a, b) → p ≠ (b, a) →
      (hermitianRealCoords A p • hermitianDir p) a b = 0 := fun p h1 h2 ↦ by
    simp only [Matrix.smul_apply, Complex.real_smul]
    rw [hermitianDir_apply_eq_zero_of_ne p (fun h ↦ h1 h.symm)
      (fun h ↦ h2 (Prod.ext (congr_arg Prod.snd h).symm (congr_arg Prod.fst h).symm)), mul_zero]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Finset.sum_eq_add (a, b) (b, a) (by simp [hab.ne])
      (fun p _ hp ↦ hsupp p hp.1 hp.2) (fun h ↦ (h (Finset.mem_univ _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Matrix.smul_apply, Complex.real_smul, hermitianRealCoords_of_le A hab.le,
      hermitianRealCoords_of_gt A hab, hermitianDir, hab.le, not_le.mpr hab, ↓reduceIte,
      Matrix.symmElementary_of_ne hab.ne, Matrix.skewHermitianElementary_of_ne hab.ne,
      Matrix.add_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      and_self, hab.ne', false_and, add_zero, sub_zero, mul_one]
    exact (Complex.re_add_im (A a b)).trans (by ring)
  · rw [Finset.sum_eq_single (a, a) (fun p _ hp ↦ hsupp p hp hp)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Matrix.smul_apply, Complex.real_smul, hermitianRealCoords_of_le A le_rfl,
      hermitianDir, le_refl, ↓reduceIte, Matrix.symmElementary_self, Matrix.single,
      Matrix.of_apply, and_self, mul_one]
    have him0 : (A a a).im = 0 := by
      have hst : star (A a a) = A a a := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA a) a
      have := congr_arg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at this; linarith
    exact Complex.ext (by simp) (by simp [him0])
  · rw [Finset.sum_eq_add (b, a) (a, b) (by simp [hba.ne])
      (fun p _ hp ↦ hsupp p hp.2 hp.1) (fun h ↦ (h (Finset.mem_univ _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Matrix.smul_apply, Complex.real_smul, hermitianRealCoords_of_le A hba.le,
      hermitianRealCoords_of_gt A hba, hermitianDir, hba.le, not_le.mpr hba, ↓reduceIte,
      Matrix.symmElementary_of_ne hba.ne, Matrix.skewHermitianElementary_of_ne hba.ne,
      Matrix.add_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      and_self, hba.ne']
    have hst : star (A b a) = A a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA a) b
    rw [← hst]; apply Complex.ext <;> simp

/-- **Full `N^2` real coordinate independence**: for any complex Hermitian asymptotic generalized
Wigner matrix, all `N^2` real coordinates `hermitianRealCoords (H ω) p` (`p : Fin N × Fin N`) are
mutually independent (`iIndepFun`). -/
theorem iIndepFun_hermitianRealCoords {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ hermitianRealCoords (H ω) p) P := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with ⟨_, _, _, _, _, hH_ind, _, _, _, _, _⟩
  have hC' := (isComplexHermitianEnsemble_def _ _).mp hC
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let rep : Fin N × Fin N → U := fun p ↦
    if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(p.2, p.1), (not_le.mp h).le⟩
  let S_U : Finset U := S.image rep
  let blockSet : U → Set ℂ := fun u ↦
    (if (u.val.1, u.val.2) ∈ S then {z : ℂ | z.re ∈ sets (u.val.1, u.val.2)} else Set.univ) ∩
    (if u.val.1 < u.val.2 ∧ (u.val.2, u.val.1) ∈ S then {z : ℂ | z.im ∈ sets (u.val.2, u.val.1)}
      else Set.univ)
  have hrep_eq : ∀ (u : U) (p : Fin N × Fin N),
      rep p = u ↔ p = (u.val.1, u.val.2) ∨ (u.val.1 < u.val.2 ∧ p = (u.val.2, u.val.1)) :=
          fun u p ↦ by
    rcases p with ⟨a, b⟩; rcases u with ⟨⟨i, j⟩, hij⟩; dsimp only [rep]
    constructor
    · intro h; split_ifs at h with hab
      · exact Or.inl (congr_arg Subtype.val h)
      · have hv := congr_arg Subtype.val h
        have h1 : b = i := congr_arg Prod.fst hv
        have h2 : a = j := congr_arg Prod.snd hv
        exact Or.inr ⟨h1 ▸ h2 ▸ not_le.mp hab, Prod.ext h2 h1⟩
    · rintro (h | ⟨hlt, h⟩) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · simp [hij]
      · simp [not_le.mpr hlt]
  have hblock_meas : ∀ u ∈ S_U, MeasurableSet (blockSet u) := fun u _ ↦
    MeasurableSet.inter
      (by split_ifs with h1; exacts [Complex.measurable_re (hsets _ h1), MeasurableSet.univ])
      (by split_ifs with h2; exacts [Complex.measurable_im (hsets _ h2.2), MeasurableSet.univ])
  have hinter : (⋂ p ∈ S, (fun ω ↦ hermitianRealCoords (H ω) p) ⁻¹' sets p) =
      ⋂ u ∈ S_U, (fun ω ↦ H ω u.val.1 u.val.2) ⁻¹' blockSet u := by
    ext ω; simp only [mem_iInter, mem_preimage, blockSet, mem_inter_iff]
    constructor
    · intro h u _
      refine ⟨?_, ?_⟩
      · split_ifs with h1
        · simpa only [Set.mem_ofPred_eq, hermitianRealCoords_of_le _ u.property] using h
            (u.val.1, u.val.2) h1
        · trivial
      · split_ifs with h2
        · simpa only [Set.mem_ofPred_eq, hermitianRealCoords_of_gt _ h2.1] using
            h (u.val.2, u.val.1) h2.2
        · trivial
    · rintro h ⟨a, b⟩ hp
      have hu := h (rep (a, b)) (Finset.mem_image_of_mem rep hp)
      by_cases hle : a ≤ b
      · have hr : rep (a, b) = ⟨(a, b), hle⟩ := by simp only [rep, hle, ↓reduceDIte]
        rw [hr] at hu
        have h1 := hu.1; simp only [hp, ↓reduceIte] at h1
        exact (hermitianRealCoords_of_le (H ω) hle).symm ▸ h1
      · have hlt : b < a := not_le.mp hle
        have hr : rep (a, b) = ⟨(b, a), hlt.le⟩ := by simp only [rep, hle, ↓reduceDIte]
        rw [hr] at hu
        have h2 := hu.2; simp only [hlt, hp, and_self, ↓reduceIte] at h2
        exact (hermitianRealCoords_of_gt (H ω) hlt).symm ▸ h2
  rw [hinter, hH_ind.measure_inter_preimage_eq_mul S_U hblock_meas]
  have hfactor : ∀ u ∈ S_U,
      P ((fun ω ↦ H ω u.val.1 u.val.2) ⁻¹' blockSet u) =
      ∏ p ∈ S.filter (fun p ↦ rep p = u),
        P ((fun ω ↦ hermitianRealCoords (H ω) p) ⁻¹' sets p) := fun u _ ↦ by
    rcases eq_or_lt_of_le u.property with heq | hlt
    · have hfilt : S.filter (fun p ↦ rep p = u) =
          if (u.val.1, u.val.2) ∈ S then {(u.val.1, u.val.2)} else ∅ := by
        ext p; simp only [Finset.mem_filter, hrep_eq u p, heq, lt_self_iff_false, false_and,
          or_false]
        by_cases hm : (u.val.2, u.val.2) ∈ S <;> simp only [hm, ↓reduceIte, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        · exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm, h⟩⟩
        · rintro ⟨hp, rfl⟩; exact hm hp
      rw [hfilt]; simp only [blockSet, heq, lt_self_iff_false, false_and, ↓reduceIte, inter_univ]
      split_ifs with hm
      · rw [Finset.prod_singleton]; congr 1; ext ω; simp
      · simp
    · have hne : (u.val.1, u.val.2) ≠ (u.val.2, u.val.1) := fun h ↦ hlt.ne (congr_arg Prod.fst h)
      have hfilt : S.filter (fun p ↦ rep p = u) =
          (if (u.val.1, u.val.2) ∈ S then {(u.val.1, u.val.2)} else ∅) ∪
          (if (u.val.2, u.val.1) ∈ S then {(u.val.2, u.val.1)} else ∅) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union, hrep_eq u p, hlt, true_and]
        by_cases hm1 : (u.val.1, u.val.2) ∈ S <;> by_cases hm2 : (u.val.2, u.val.1) ∈ S <;>
          simp only [hm1, hm2, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false,
            false_or]
        · exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun e ↦ ⟨e ▸ hm1, Or.inl e⟩)
            (fun e ↦ ⟨e ▸ hm2, Or.inr e⟩)⟩
        · exact ⟨fun h ↦ h.2.elim id (fun e ↦ absurd (e ▸ h.1) hm2), fun e ↦ ⟨e ▸ hm1, Or.inl e⟩⟩
        · exact ⟨fun h ↦ h.2.elim (fun e ↦ absurd (e ▸ h.1) hm1) id, fun e ↦ ⟨e ▸ hm2, Or.inr e⟩⟩
        · simp only [iff_false]; rintro ⟨hp, rfl | rfl⟩ <;> [exact hm1 hp; exact hm2 hp]
      rw [hfilt, Finset.prod_union (by
        rw [Finset.disjoint_left]; intro p hp1 hp2; split_ifs at hp1 hp2 <;> simp_all)]
      by_cases hm1 : (u.val.1, u.val.2) ∈ S <;> by_cases hm2 : (u.val.2, u.val.1) ∈ S
      · simp only [blockSet, hm1, hm2, hlt, and_self, ↓reduceIte, Finset.prod_singleton]
        have hpre : (fun ω ↦ H ω u.val.1 u.val.2) ⁻¹'
            ({z : ℂ | z.re ∈ sets (u.val.1, u.val.2)} ∩ {z : ℂ | z.im ∈ sets (u.val.2, u.val.1)}) =
            ((fun ω ↦ (H ω u.val.1 u.val.2).re) ⁻¹' sets (u.val.1, u.val.2)) ∩
            ((fun ω ↦ (H ω u.val.1 u.val.2).im) ⁻¹' sets (u.val.2, u.val.1)) := rfl
        rw [hpre, indepFun_iff_measure_inter_preimage_eq_mul.mp (hC' u.val.1 u.val.2 hlt).1 _ _
          (hsets _ hm1) (hsets _ hm2)]
        congr 1 <;> [congr 1; congr 1] <;> ext ω
        · simp [hermitianRealCoords_of_le _ hlt.le]
        · simp [hermitianRealCoords_of_gt _ hlt]
      · simp only [blockSet, hm1, hm2, hlt, and_false, ↓reduceIte, inter_univ,
          Finset.prod_singleton, Finset.prod_empty, mul_one]
        congr 1; ext ω; simp [hermitianRealCoords_of_le _ hlt.le]
      · simp only [blockSet, hm1, hm2, hlt, and_self, ↓reduceIte, univ_inter,
          Finset.prod_empty, Finset.prod_singleton, one_mul]
        congr 1; ext ω; simp [hermitianRealCoords_of_gt _ hlt]
      · simp [blockSet, hm1, hm2]
  rw [Finset.prod_congr rfl hfactor, ← Finset.prod_fiberwise_of_maps_to
    (fun p hp ↦ Finset.mem_image_of_mem rep hp)]

/-- Every real coordinate of an asymptotic Wigner matrix has mean `0`. -/
theorem integral_hermitianRealCoords_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : Fin N × Fin N) :
    ∫ ω, hermitianRealCoords (H ω) p ∂P = 0 := by
  have hlp := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.2.2.1
  have h0 := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.2.2.2.1
  unfold hermitianRealCoords; split_ifs
  · rw [show (∫ ω, (H ω p.1 p.2).re ∂P) = (∫ ω, H ω p.1 p.2 ∂P).re from
      Complex.reCLM.integral_comp_comm ((hlp p.1 p.2).integrable one_le_two),
      h0 p.1 p.2, Complex.zero_re]
  · rw [show (∫ ω, (H ω p.2 p.1).im ∂P) = (∫ ω, H ω p.2 p.1 ∂P).im from
      Complex.imCLM.integral_comp_comm ((hlp p.2 p.1).integrable one_le_two),
      h0 p.2 p.1, Complex.zero_im]

/-- Uniform `q`-th absolute moment bound for `hermitianRealCoords (H ω) p`. -/
theorem integral_abs_hermitianRealCoords_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {μ : ℕ → ℝ}
    (hMom : ∀ q : ℕ, 1 ≤ q → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) q P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q ∂P ≤ μ q)
    (p : Fin N × Fin N) (q : ℕ) (hq : 1 ≤ q) :
    MemLp (fun ω ↦ hermitianRealCoords (H ω) p) q P ∧
    ∫ ω, |hermitianRealCoords (H ω) p| ^ q ∂P ≤ μ q * (N : ℝ) ^ (-(q : ℝ) / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hbase (i j : Fin N) :
      MemLp (fun ω ↦ H ω i j) q P ∧
      ∫ ω, ‖H ω i j‖ ^ q ∂P ≤ μ q * (N : ℝ) ^ (-(q : ℝ) / 2) := by
    have hm := hMom q hq i j
    have hrew : (fun ω ↦ H ω i j) =
        fun ω ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * H ω i j) :=
      funext fun ω ↦ by
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsq_pos.ne', Complex.ofReal_one,
          one_mul]
    refine ⟨hrew ▸ hm.1.const_mul _, ?_⟩
    have hpow_eq : ((Real.sqrt N)⁻¹) ^ q = (N : ℝ) ^ (-(q : ℝ) / 2) := by
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_neg hN_pos.le]; congr 1; ring
    have hpt : (fun ω ↦ ‖H ω i j‖ ^ q) =
        fun ω ↦ ((Real.sqrt N)⁻¹) ^ q * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q :=
      funext fun ω ↦ by
        conv_lhs => rw [congr_fun hrew ω]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
    rw [hpt, integral_const_mul, hpow_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hm.2 (by positivity)
  unfold hermitianRealCoords; split_ifs
  · have hb := hbase p.1 p.2
    have hlp : MemLp (fun ω ↦ (H ω p.1 p.2).re) q P := Complex.reCLM.comp_memLp' hb.1
    refine ⟨hlp, le_trans ?_ hb.2⟩
    refine integral_mono (by simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow (by omega))
      (hb.1.integrable_norm_pow (by omega)) fun ω ↦
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) q
  · have hb := hbase p.2 p.1
    have hlp : MemLp (fun ω ↦ (H ω p.2 p.1).im) q P := Complex.imCLM.comp_memLp' hb.1
    refine ⟨hlp, le_trans ?_ hb.2⟩
    refine integral_mono (by simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow (by omega))
      (hb.1.integrable_norm_pow (by omega)) fun ω ↦
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) q

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hX : MemLp X m P) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have hm := hX.mono_exponent (Nat.cast_le.mpr hkm)
  change Integrable (X ^ k) P
  refine (integrable_norm_iff (hm.aestronglyMeasurable.pow k)).mp ?_
  simpa only [Pi.pow_apply, norm_pow] using hm.integrable_norm_pow (by omega)

private lemma moments_add_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (X : Ω → ℝ) (qZ : Fin N × Fin N) (a b : ℝ) (hX_lp : MemLp X 4 P) (hX0 : ∫ ω, X ω ∂P = 0) :
    (∫ ωg : Ω × (Fin N × Fin N → ℝ), (a * X ωg.1 + b * ωg.2 qZ) ^ 2
        ∂(P.prod (gaussianMatrixMeasure N)) = a ^ 2 * (∫ ω, X ω ^ 2 ∂P) + b ^ 2) ∧
    (∫ ωg : Ω × (Fin N × Fin N → ℝ), (a * X ωg.1 + b * ωg.2 qZ) ^ 3
        ∂(P.prod (gaussianMatrixMeasure N)) = a ^ 3 * (∫ ω, X ω ^ 3 ∂P)) ∧
    (∫ ωg : Ω × (Fin N × Fin N → ℝ), (a * X ωg.1 + b * ωg.2 qZ) ^ 4
        ∂(P.prod (gaussianMatrixMeasure N)) =
      a ^ 4 * (∫ ω, X ω ^ 4 ∂P) + 6 * a ^ 2 * b ^ 2 * (∫ ω, X ω ^ 2 ∂P) + 3 * b ^ 4) := by
  set P2 := P.prod (gaussianMatrixMeasure N)
  have hX (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) := integrable_pow_of_memLp hk1 hk4 hX_lp
  have hZ (k : ℕ) (hk1 : 1 ≤ k) :=
    integrable_pow_of_memLp hk1 le_rfl (memLp_eval_gaussianMatrixMeasure N qZ k)
  have hX1 : Integrable X P := hX_lp.integrable (by norm_num)
  have hZ1 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g qZ) (gaussianMatrixMeasure N) :=
    (memLp_eval_gaussianMatrixMeasure N qZ 1).integrable (by simp)
  have hpt (c : ℝ) (f1 : Ω → ℝ) (f2 : (Fin N × Fin N → ℝ) → ℝ)
      (hf1 : Integrable f1 P) (hf2 : Integrable f2 (gaussianMatrixMeasure N)) :
      Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ c * (f1 ωg.1 * f2 ωg.2)) P2 ∧
      ∫ ωg : Ω × (Fin N × Fin N → ℝ), c * (f1 ωg.1 * f2 ωg.2) ∂P2 =
        c * ((∫ ω, f1 ω ∂P) * (∫ g, f2 g ∂gaussianMatrixMeasure N)) :=
    ⟨(hf1.mul_prod hf2).const_mul c, by rw [integral_const_mul, integral_prod_mul]⟩
  have hadd {f g : Ω × (Fin N × Fin N → ℝ) → ℝ} (hf : Integrable f P2) (hg : Integrable g P2) :
      Integrable (fun ωg ↦ f ωg + g ωg) P2 ∧
      ∫ ωg, (f ωg + g ωg) ∂P2 = (∫ ωg, f ωg ∂P2) + (∫ ωg, g ωg ∂P2) :=
    ⟨hf.add hg, integral_add hf hg⟩
  have hcP := integrable_const (1 : ℝ) (μ := P)
  have hcG := integrable_const (1 : ℝ) (μ := gaussianMatrixMeasure N)
  refine ⟨?_, ?_, ?_⟩
  · have t1 := hpt (a ^ 2) _ _ (hX 2 (by omega) (by omega)) hcG
    have t2 := hpt (b ^ 2) _ _ hcP (hZ 2 (by omega))
    have t3 := hpt (2 * a * b) _ _ hX1 hZ1
    have s12 := hadd t1.1 t2.1; have s123 := hadd s12.1 t3.1
    rw [show (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (a * X ωg.1 + b * ωg.2 qZ) ^ 2) =
        fun ωg ↦ (a ^ 2 * (X ωg.1 ^ 2 * 1) + b ^ 2 * (1 * ωg.2 qZ ^ 2)) +
          (2 * a * b) * (X ωg.1 * ωg.2 qZ) from funext fun _ ↦ by ring,
      s123.2, s12.2, t1.2, t2.2, t3.2]; simp [hX0]
  · have t1 := hpt (a ^ 3) _ _ (hX 3 (by omega) (by omega)) hcG
    have t2 := hpt (3 * a ^ 2 * b) _ _ (hX 2 (by omega) (by omega)) hZ1
    have t3 := hpt (3 * a * b ^ 2) _ _ hX1 (hZ 2 (by omega))
    have t4 := hpt (b ^ 3) _ _ hcP (hZ 3 (by omega))
    have s12 := hadd t1.1 t2.1; have s123 := hadd s12.1 t3.1; have s1234 := hadd s123.1 t4.1
    rw [show (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (a * X ωg.1 + b * ωg.2 qZ) ^ 3) =
        fun ωg ↦ ((a ^ 3 * (X ωg.1 ^ 3 * 1) + (3 * a ^ 2 * b) * (X ωg.1 ^ 2 * ωg.2 qZ)) +
          (3 * a * b ^ 2) * (X ωg.1 * ωg.2 qZ ^ 2)) + b ^ 3 * (1 * ωg.2 qZ ^ 3)
        from funext fun _ ↦ by ring,
      s1234.2, s123.2, s12.2, t1.2, t2.2, t3.2, t4.2]; simp [hX0]
  · have t1 := hpt (a ^ 4) _ _ (hX 4 (by omega) le_rfl) hcG
    have t2 := hpt (4 * a ^ 3 * b) _ _ (hX 3 (by omega) (by omega)) hZ1
    have t3 := hpt (6 * a ^ 2 * b ^ 2) _ _ (hX 2 (by omega) (by omega)) (hZ 2 (by omega))
    have t4 := hpt (4 * a * b ^ 3) _ _ hX1 (hZ 3 (by omega))
    have t5 := hpt (b ^ 4) _ _ hcP (hZ 4 (by omega))
    have s12 := hadd t1.1 t2.1; have s123 := hadd s12.1 t3.1
    have s1234 := hadd s123.1 t4.1; have s12345 := hadd s1234.1 t5.1
    rw [show (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (a * X ωg.1 + b * ωg.2 qZ) ^ 4) =
        fun ωg ↦ (((a ^ 4 * (X ωg.1 ^ 4 * 1) + (4 * a ^ 3 * b) * (X ωg.1 ^ 3 * ωg.2 qZ)) +
          (6 * a ^ 2 * b ^ 2) * (X ωg.1 ^ 2 * ωg.2 qZ ^ 2)) +
          (4 * a * b ^ 3) * (X ωg.1 * ωg.2 qZ ^ 3)) + b ^ 4 * (1 * ωg.2 qZ ^ 4)
        from funext fun _ ↦ by ring,
      s12345.2, s1234.2, s123.2, s12.2, t1.2, t2.2, t3.2, t4.2, t5.2]; simp [hX0]; ring

private lemma offDiag_fourth_moment_bound {c₁ c₂ t N S a b μ4 EX2 EX4 : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hN : 0 < N)
    (ha2 : a ^ 2 ≤ 1) (h1ma : 1 - a ^ 2 ≤ t / c₁) (hS_le : S ≤ c₂ / N)
    (hS_nn : 0 ≤ S) (hEX2 : EX2 = S / 2) (hb2 : b ^ 2 = t / (2 * N))
    (hEX4 : |EX4| ≤ μ4 * N ^ (-2 : ℝ)) :
    |a ^ 4 * EX4 + 6 * a ^ 2 * b ^ 2 * EX2 + 3 * b ^ 4 - EX4| ≤
      (4 * μ4 / c₁ + 2 * c₂ + 1) * t * N ^ (-2 : ℝ) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  rw [show a ^ 4 * EX4 + 6 * a ^ 2 * b ^ 2 * EX2 + 3 * b ^ 4 - EX4 =
      -(1 - a ^ 4) * EX4 + (6 * a ^ 2 * b ^ 2 * EX2 + 3 * b ^ 4) by ring]
  refine (abs_add_le _ _).trans ?_
  have h1a4_nn : 0 ≤ 1 - a ^ 4 := by nlinarith [show 1 - a ^ 4 = (1 - a ^ 2) * (1 + a ^ 2) by ring]
  have h1a4 : 1 - a ^ 4 ≤ 4 * (t / c₁) := by
    have : 1 - a ^ 4 = (1 - a ^ 2) * (1 + a ^ 2) := by ring
    nlinarith [show 0 ≤ t / c₁ by positivity]
  have hN_m2 : N ^ (-2 : ℝ) = (N ^ 2)⁻¹ := by
    rw [Real.rpow_neg hN.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hterm1 : |-(1 - a ^ 4) * EX4| ≤ (4 * μ4 / c₁) * t * N ^ (-2 : ℝ) := by
    rw [abs_mul, abs_neg, abs_of_nonneg h1a4_nn]
    calc (1 - a ^ 4) * |EX4| ≤ (4 * (t / c₁)) * (μ4 * N ^ (-2 : ℝ)) :=
          mul_le_mul h1a4 hEX4 (abs_nonneg _) (by positivity)
      _ = (4 * μ4 / c₁) * t * N ^ (-2 : ℝ) := by ring
  have hterm2 : |6 * a ^ 2 * b ^ 2 * EX2 + 3 * b ^ 4| ≤ (2 * c₂ + 1) * t * N ^ (-2 : ℝ) := by
    rw [hEX2, show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2, hN_m2, abs_of_nonneg (by positivity)]
    have h1 : 6 * a ^ 2 * (t / (2 * N)) * (S / 2) ≤ 2 * c₂ * t * (N ^ 2)⁻¹ := by
      have hs1 : 6 * a ^ 2 * (t / (2 * N)) * (S / 2) ≤ 6 * 1 * (t / (2 * N)) * ((c₂ / N) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha2 (by norm_num)) (by positivity))
          (by linarith) (by linarith) (by positivity)
      have hs2 : 6 * 1 * (t / (2 * N)) * ((c₂ / N) / 2) = (3 / 2) * c₂ * t * (N ^ 2)⁻¹ := by
        field_simp [hN.ne']; ring
      linarith [show (0 : ℝ) ≤ c₂ * t * (N ^ 2)⁻¹ by positivity]
    have h2 : 3 * (t / (2 * N)) ^ 2 ≤ 1 * t * (N ^ 2)⁻¹ := by
      have ht_sq : t ^ 2 ≤ t := by nlinarith
      calc 3 * (t / (2 * N)) ^ 2 = (3 / 4) * t ^ 2 * (N ^ 2)⁻¹ := by field_simp [hN.ne']; ring
        _ ≤ 1 * t * (N ^ 2)⁻¹ := by nlinarith [show (0 : ℝ) ≤ (N ^ 2)⁻¹ by positivity]
    linarith
  linarith [show (4 * μ4 / c₁) * t * N ^ (-2 : ℝ) + (2 * c₂ + 1) * t * N ^ (-2 : ℝ) =
      (4 * μ4 / c₁ + 2 * c₂ + 1) * t * N ^ (-2 : ℝ) by ring]

/-- **Moment comparison between `H` and `gaussianDivisibleMatrix H P t` (`k = 2, 3, 4`)**:
for off-diagonal coordinates (`p.1 ≠ p.2`), 2nd moments match **EXACTLY**, 3rd moments differ by
`≤ (3 μ 3 / c₁) * t * N^{-3/2}`, and 4th moments differ by
`≤ (4 μ 4 / c₁ + 2 c₂ + 1) * t * N^{-2}`; for diagonal coordinates (`p.1 = p.2`), 2nd moments
differ by `≤ (c₂ + 1) * t / N`. -/
theorem hermitianRealCoords_moment_comparison {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ q : ℕ, 1 ≤ q → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) q P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q ∂P ≤ μ q)
    (p : Fin N × Fin N) :
    (p.1 ≠ p.2 →
      ∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 2
          ∂(P.prod (gaussianMatrixMeasure N)) =
        ∫ ω, hermitianRealCoords (H ω) p ^ 2 ∂P) ∧
    (p.1 = p.2 →
      |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 2
          ∂(P.prod (gaussianMatrixMeasure N)) -
        ∫ ω, hermitianRealCoords (H ω) p ^ 2 ∂P| ≤ (c₂ + 1) * t / (N : ℝ)) ∧
    (p.1 ≠ p.2 →
      |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 3
          ∂(P.prod (gaussianMatrixMeasure N)) -
        ∫ ω, hermitianRealCoords (H ω) p ^ 3 ∂P| ≤
        (3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2)) ∧
    (p.1 ≠ p.2 →
      |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 4
          ∂(P.prod (gaussianMatrixMeasure N)) -
        ∫ ω, hermitianRealCoords (H ω) p ^ 4 ∂P| ≤
        (4 * μ 4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ)) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hC' := (isComplexHermitianEnsemble_def _ _).mp hC
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let X : Ω → ℝ := fun ω ↦ hermitianRealCoords (H ω) p
  have hX_lp4 : MemLp X 4 P := (integral_abs_hermitianRealCoords_pow_le hN hMom p 4 (by omega)).1
  have hX0 : ∫ ω, X ω ∂P = 0 := integral_hermitianRealCoords_eq_zero hW p
  have hoff (hne : p.1 ≠ p.2) :
      (∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 2
          ∂(P.prod (gaussianMatrixMeasure N)) = ∫ ω, X ω ^ 2 ∂P) ∧
      |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 3
          ∂(P.prod (gaussianMatrixMeasure N)) - ∫ ω, X ω ^ 3 ∂P| ≤
        (3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2) ∧
      |∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 4
          ∂(P.prod (gaussianMatrixMeasure N)) - ∫ ω, X ω ^ 4 ∂P| ≤
        (4 * μ 4 / c₁ + 2 * c₂ + 1) * t * (N : ℝ) ^ (-2 : ℝ) := by
    set S : ℝ := entryVariance H P p.1 p.2
    have hS_ge : c₁ / (N : ℝ) ≤ S := hWd.2.2.2.2.2.2.2.2.2.1 p.1 p.2 hne
    have hS_le : S ≤ c₂ / (N : ℝ) := hWd.2.2.2.2.2.2.2.2.2.2 p.1 p.2
    have hS_pos : 0 < S := lt_of_lt_of_le (by have := hWd.1; positivity) hS_ge
    set a : ℝ := Real.sqrt (1 - t) * divisibleScale H P t p.1 p.2
    set b : ℝ := Real.sqrt t * ((Real.sqrt N)⁻¹ / Real.sqrt 2)
    have ha_sq : a ^ 2 = 1 - t / ((N : ℝ) * S) := by
      have hsc := divisibleScale_sq_mul_eq hN hW ht1 hne
      have hsc' : (1 - t) * divisibleScale H P t p.1 p.2 ^ 2 * ((N : ℝ) * S) = (N : ℝ) * S - t := by
        dsimp only [S]
        have := congr_arg ((N : ℝ) * ·) hsc; field_simp [hN_pos.ne'] at this ⊢; linarith
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by linarith [ht1.trans (min_le_right _ _)])]
      field_simp [hN_pos.ne', hS_pos.ne']; linarith [hsc']
    have ha_nn : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _)
      (divisibleScale_bounds hN hW ht0 ht1 p.1 p.2).2.2.1
    have ha2_le1 : a ^ 2 ≤ 1 := by
      rw [ha_sq]; linarith [show (0 : ℝ) ≤ t / ((N : ℝ) * S) by positivity]
    have h1ma_sq : 1 - a ^ 2 ≤ t / c₁ := by
      rw [ha_sq, sub_sub_cancel]
      exact div_le_div_of_nonneg_left ht0 hWd.1 ((div_le_iff₀' hN_pos).mp hS_ge)
    have hb_sq : b ^ 2 = t / (2 * (N : ℝ)) := by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt ht0, div_pow, inv_pow, Real.sq_sqrt hN_pos.le,
        Real.sq_sqrt zero_le_two]; field_simp [hN_pos.ne']
    have hX_sq : ∫ ω, X ω ^ 2 ∂P = S / 2 := by
      have hsum_sq (u v : Fin N) (huv : u < v) :
          (∫ ω, (H ω u v).re ^ 2 ∂P) = entryVariance H P u v / 2 ∧
          (∫ ω, (H ω u v).im ^ 2 ∂P) = entryVariance H P u v / 2 := by
        have hlp2 := hWd.2.2.2.2.2.2.1 u v
        have hsum : entryVariance H P u v =
            (∫ ω, (H ω u v).re ^ 2 ∂P) + (∫ ω, (H ω u v).im ^ 2 ∂P) := by
          unfold entryVariance; simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq]
          exact integral_add (Complex.reCLM.comp_memLp' hlp2).integrable_sq
            (Complex.imCLM.comp_memLp' hlp2).integrable_sq
        have heq := (hC' u v huv).2; constructor <;> linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa only [X, hermitianRealCoords_of_le _ hlt.le, S] using (hsum_sq p.1 p.2 hlt).1
      · simpa only [X, hermitianRealCoords_of_gt _ hgt, S,
          entryVariance_symm hWd.2.2.2.1 P p.1 p.2] using (hsum_sq p.2 p.1 hgt).2
    have hcoord_eq : ∀ ωg : Ω × (Fin N × Fin N → ℝ),
        hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p =
          a * X ωg.1 + b * ωg.2 (p.1, p.2) := fun ωg ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hermitianRealCoords_of_le _ hlt.le, gaussianDivisibleMatrix, matrixOUMix_apply,
          bulkDivBase, Matrix.of_apply, Complex.add_re, Complex.re_ofReal_mul,
          re_gaussianEnsemble_two_of_lt _ hlt, X, a, b]; ring
      · simp only [hermitianRealCoords_of_gt _ hgt, gaussianDivisibleMatrix, matrixOUMix_apply,
          bulkDivBase, Matrix.of_apply, Complex.add_im, Complex.im_ofReal_mul,
          im_gaussianEnsemble_two_of_lt _ hgt, divisibleScale_symm hWd.2.2.2.1 P t p.2 p.1,
          X, a, b]; ring
    simp_rw [hcoord_eq]
    have hm := moments_add_stdGaussian X (p.1, p.2) a b hX_lp4 hX0
    refine ⟨by rw [hm.1, hX_sq, ha_sq, hb_sq]; field_simp [hN_pos.ne', hS_pos.ne']; ring, ?_, ?_⟩
    · rw [hm.2.1, show a ^ 3 * (∫ ω, X ω ^ 3 ∂P) - ∫ ω, X ω ^ 3 ∂P =
          -(1 - a ^ 3) * (∫ ω, X ω ^ 3 ∂P) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by nlinarith [sq_nonneg a] : 0 ≤ 1 - a ^ 3)]
      have h1a3 : 1 - a ^ 3 ≤ 3 * (t / c₁) := by
        have : 1 - a ^ 3 = (1 - a) * (1 + a + a ^ 2) := by ring
        nlinarith [show a ≤ 1 by nlinarith]
      have hX3 : |∫ ω, X ω ^ 3 ∂P| ≤ μ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) :=
        abs_integral_le_integral_abs.trans <|
          (by congr 1; ext ω; exact abs_pow (X ω) 3 :
            (∫ ω, |X ω ^ 3| ∂P) = ∫ ω, |X ω| ^ 3 ∂P) ▸
          (integral_abs_hermitianRealCoords_pow_le hN hMom p 3 (by omega)).2
      calc (1 - a ^ 3) * |∫ ω, X ω ^ 3 ∂P|
          ≤ (3 * (t / c₁)) * (μ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul h1a3 hX3 (abs_nonneg _) (by have := hWd.1; positivity)
        _ = (3 * μ 3 / c₁) * t * (N : ℝ) ^ (-(3 : ℝ) / 2) := by ring
    · rw [hm.2.2]
      have hX4 : |∫ ω, X ω ^ 4 ∂P| ≤ μ 4 * (N : ℝ) ^ (-2 : ℝ) := by
        have h4 := (integral_abs_hermitianRealCoords_pow_le hN hMom p 4 (by omega)).2
        rw [show (-((4 : ℕ) : ℝ) / 2 : ℝ) = (-2 : ℝ) by norm_num] at h4
        exact abs_integral_le_integral_abs.trans <|
          (by congr 1; ext ω; exact abs_pow (X ω) 4 :
            (∫ ω, |X ω ^ 4| ∂P) = ∫ ω, |X ω| ^ 4 ∂P) ▸ h4
      exact offDiag_fourth_moment_bound hWd.1 hWd.2.1 ht0
        ((ht1.trans (min_le_right _ _)).trans (by norm_num)) hN_pos ha2_le1 h1ma_sq
        hS_le hS_pos.le hX_sq hb_sq hX4
  refine ⟨fun hne ↦ (hoff hne).1, fun heq ↦ ?_, fun hne ↦ (hoff hne).2.1,
    fun hne ↦ (hoff hne).2.2⟩
  have hdiag : ∀ ωg : Ω × (Fin N × Fin N → ℝ),
      hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p =
        Real.sqrt (1 - t) * X ωg.1 + (Real.sqrt t * (Real.sqrt N)⁻¹) * ωg.2 (p.1, p.1) := by
    intro ωg; have hp2 : p.2 = p.1 := heq.symm
    rcases p with ⟨i, j⟩; dsimp only at heq hp2; subst hp2
    simp only [hermitianRealCoords_of_le _ le_rfl, gaussianDivisibleMatrix, matrixOUMix_apply,
      bulkDivBase, Matrix.of_apply, divisibleScale_self, Complex.ofReal_one, one_mul,
      Complex.add_re, Complex.re_ofReal_mul, re_gaussianEnsemble_two_self, X]; ring
  simp_rw [hdiag]
  have hm := (moments_add_stdGaussian X (p.1, p.1)
    (Real.sqrt (1 - t)) (Real.sqrt t * (Real.sqrt N)⁻¹) hX_lp4 hX0).1
  rw [hm, Real.sq_sqrt (by linarith [ht1.trans (min_le_right _ _)]), mul_pow, Real.sq_sqrt ht0,
    inv_pow, Real.sq_sqrt hN_pos.le,
    show (1 - t) * (∫ ω, X ω ^ 2 ∂P) + t * (N : ℝ)⁻¹ - ∫ ω, X ω ^ 2 ∂P =
      t * ((N : ℝ)⁻¹ - ∫ ω, X ω ^ 2 ∂P) by ring, abs_mul, abs_of_nonneg ht0]
  have hX2_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hX2_le : ∫ ω, X ω ^ 2 ∂P ≤ c₂ / (N : ℝ) := by
    calc ∫ ω, X ω ^ 2 ∂P ≤ ∫ ω, ‖H ω p.1 p.2‖ ^ 2 ∂P := by
          refine integral_mono (hX_lp4.mono_exponent (by norm_num)).integrable_sq
            (hWd.2.2.2.2.2.2.1 p.1 p.2).norm.integrable_sq fun ω ↦ ?_
          simp only [X, hermitianRealCoords_of_le _ heq.le]
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ ≤ c₂ / (N : ℝ) := hWd.2.2.2.2.2.2.2.2.2.2 p.1 p.2
  have habs : |(N : ℝ)⁻¹ - ∫ ω, X ω ^ 2 ∂P| ≤ (c₂ + 1) / (N : ℝ) := by
    rw [abs_le, ← one_div, show (c₂ + 1) / (N : ℝ) = c₂ / (N : ℝ) + 1 / (N : ℝ) by ring]
    exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity], by linarith⟩
  calc t * |(N : ℝ)⁻¹ - ∫ ω, X ω ^ 2 ∂P|
      ≤ t * ((c₂ + 1) / (N : ℝ)) := mul_le_mul_of_nonneg_left habs ht0
    _ = (c₂ + 1) * t / (N : ℝ) := by ring

end HermitianRealCoords

end ProbabilityTheory

end
