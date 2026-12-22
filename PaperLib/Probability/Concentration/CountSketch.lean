module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.UniformSampling

/-!
# CountSketch Subspace Embeddings and Approximate Matrix Multiplication

Measure-theoretic construction and second-moment concentration theory of the sparse CountSketch
random projection `S : Matrix (Fin s) (Fin m) ℝ` (Clarkson–Woodruff 2013):

1. **CountSketch operator and probability distributions**: `Matrix.countSketchMatrix h σ` placing
   `σ i` in row `h i` of column `i`, its Gram formula
   `Matrix.transpose_countSketchMatrix_mul_self_apply`, and probability laws
   `Matrix.countSketchHashMeasure`, `Matrix.countSketchSignMeasure`,
   `Matrix.countSketchProdMeasure`, and `Matrix.countSketchMatrixMeasure`.
2. **Exact second-moment approximate matrix multiplication (AMM)**: Fubini decoupling, Rademacher
   four-factor orthogonality, and hash collision probability `1 / s` give
   `∫ S, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2 ≤ (2 / s) * ‖A‖ ^ 2 * ‖B‖ ^ 2` and Chebyshev `(ε, δ)`
   sample complexity at `s ≥ 2 / (ε ^ 2 * δ)`.
3. **Frobenius norm preservation**: `∫ S, (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2 ≤ (2 / s) * ‖A‖ ^ 4` and
   `(1 ± ε)` two-sided Frobenius norm preservation at `s ≥ 2 / (ε ^ 2 * δ)`.
4. **Oblivious subspace embedding (`s ≥ 2 * d ^ 2 / (ε ^ 2 * δ)`)**: via
   `Matrix.exists_orderedThinSVD` (`Uᵀ * U = 1`, `‖U‖_F ^ 2 = A.rank ≤ d`) and
   `Matrix.l2_opNorm_le_frobenius`, CountSketch embeds `LinearMap.range A.toEuclideanLin`.
5. **Non-vacuity `Fin 2` witnesses**: positive subspace-embedding witness on `I₂` at `s = 64,
   ε = 1 / 2`, and negative rank-1 collapse witness on `I₂` at `s = 1`.

## Main declarations
- `Matrix.countSketchMatrix`, `Matrix.countSketchMatrix_def`, `Matrix.countSketchMatrix_apply`,
  `Matrix.countSketchMatrix_zero_sign`, `Matrix.transpose_countSketchMatrix_mul_self_apply`
- `Matrix.countSketchHashMeasure`, `Matrix.countSketchSignMeasure`,
  `Matrix.countSketchProdMeasure`, `Matrix.countSketchMatrixOf`, `Matrix.countSketchMatrixMeasure`
- `Matrix.integrable_frobenius_norm_sq_countSketch_amm`,
  `Matrix.integral_frobenius_norm_sq_countSketch_amm_le`, `Matrix.probReal_countSketch_amm_gt_le`,
  `Matrix.probReal_countSketch_amm_ge_le`, `Matrix.probReal_countSketch_amm_le_ge`,
  `Matrix.probReal_countSketch_amm_lt_ge`
- `Matrix.integral_sq_frobenius_norm_sq_countSketch_sub_le`,
  `Matrix.probReal_countSketch_frobenius_norm_sq_ge`,
  `Matrix.probReal_countSketch_subspaceEmbedding`
- `Matrix.countSketch_subspaceEmbedding_witness_fin_two`,
  `Matrix.countSketch_rankOne_collapse_witness_fin_two`

## References

* Haishan Ye, Qiaoming Ye, Zhihua Zhang, *Tighter bound of Sketched Generalized Matrix
  Approximation*, arXiv:1609.02258 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. CountSketch matrix operator and probability distributions -/

section OperatorAndDistributions

/-- The `s × m` CountSketch matrix determined by hash map `h : Fin m → Fin s` and sign vector
`σ : Fin m → ℝ`, placing `σ i` at entry `(h i, i)` and `0` elsewhere. -/
def countSketchMatrix {s m : ℕ} (h : Fin m → Fin s) (σ : Fin m → ℝ) : Matrix (Fin s) (Fin m) ℝ :=
  Matrix.of fun r i ↦ if h i = r then σ i else 0

/-- Definitional expansion of `Matrix.countSketchMatrix`. -/
theorem countSketchMatrix_def {s m : ℕ} (h : Fin m → Fin s) (σ : Fin m → ℝ) :
    countSketchMatrix h σ = Matrix.of fun r i ↦ if h i = r then σ i else 0 := rfl

@[simp, grind =] theorem countSketchMatrix_apply {s m : ℕ} (h : Fin m → Fin s) (σ : Fin m → ℝ)
    (r : Fin s) (i : Fin m) : countSketchMatrix h σ r i = if h i = r then σ i else 0 := rfl

/-- Evaluating `Matrix.countSketchMatrix` with the zero sign vector produces the zero matrix. -/
@[simp, grind =] theorem countSketchMatrix_zero_sign {s m : ℕ} (h : Fin m → Fin s) :
    countSketchMatrix h 0 = 0 := by ext r i; simp

/-- Entry formula for the CountSketch Gram matrix `Sᵀ * S`: `(Sᵀ * S) i j` equals `σ i * σ j`
when `h i = h j` and `0` otherwise. -/
theorem transpose_countSketchMatrix_mul_self_apply {s m : ℕ} (h : Fin m → Fin s)
    (σ : Fin m → ℝ) (i j : Fin m) :
    ((countSketchMatrix h σ)ᵀ * countSketchMatrix h σ) i j =
      if h i = h j then σ i * σ j else 0 := by
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, countSketchMatrix_apply]
  rw [Finset.sum_eq_single (h i)]
  · by_cases hij : h i = h j <;> simp [hij, Ne.symm]
  · intro r _ hr; simp [Ne.symm hr]
  · intro hmem; exact absurd (Finset.mem_univ (h i)) hmem

/-- Product uniform probability measure on hash maps `Fin m → Fin s` for `0 < s`. -/
noncomputable def countSketchHashMeasure (s m : ℕ) (_hs : 0 < s) : Measure (Fin m → Fin s) :=
  Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin s))

theorem countSketchHashMeasure_def (s m : ℕ) (hs : 0 < s) :
    countSketchHashMeasure s m hs =
      Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin s)) := rfl

/-- `Matrix.countSketchHashMeasure s m hs` is a probability measure. -/
instance instIsProbabilityMeasureCountSketchHashMeasure (s m : ℕ) (hs : 0 < s) :
    IsProbabilityMeasure (countSketchHashMeasure s m hs) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  rw [countSketchHashMeasure_def]; infer_instance

/-- Product Rademacher probability measure on sign vectors `Fin m → ℝ`. -/
noncomputable def countSketchSignMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure

theorem countSketchSignMeasure_def (m : ℕ) :
    countSketchSignMeasure m =
      Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure := rfl

/-- `Matrix.countSketchSignMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureCountSketchSignMeasure (m : ℕ) :
    IsProbabilityMeasure (countSketchSignMeasure m) := by
  rw [countSketchSignMeasure_def]; infer_instance

/-- Joint product probability measure on pairs `(h, σ)` of independent uniform hashes and
independent Rademacher signs. -/
noncomputable def countSketchProdMeasure (s m : ℕ) (hs : 0 < s) :
    Measure ((Fin m → Fin s) × (Fin m → ℝ)) :=
  (countSketchHashMeasure s m hs).prod (countSketchSignMeasure m)

theorem countSketchProdMeasure_def (s m : ℕ) (hs : 0 < s) :
    countSketchProdMeasure s m hs =
      (countSketchHashMeasure s m hs).prod (countSketchSignMeasure m) := rfl

/-- `Matrix.countSketchProdMeasure s m hs` is a probability measure. -/
instance instIsProbabilityMeasureCountSketchProdMeasure (s m : ℕ) (hs : 0 < s) :
    IsProbabilityMeasure (countSketchProdMeasure s m hs) := by
  rw [countSketchProdMeasure_def]; infer_instance

/-- Realization map sending a hash-sign pair `ω = (h, σ)` to `countSketchMatrix ω.1 ω.2`. -/
def countSketchMatrixOf {s m : ℕ} (ω : (Fin m → Fin s) × (Fin m → ℝ)) :
    Matrix (Fin s) (Fin m) ℝ := countSketchMatrix ω.1 ω.2

theorem countSketchMatrixOf_def {s m : ℕ} (ω : (Fin m → Fin s) × (Fin m → ℝ)) :
    countSketchMatrixOf ω = countSketchMatrix ω.1 ω.2 := rfl

@[simp, grind =] theorem countSketchMatrixOf_apply {s m : ℕ} (ω : (Fin m → Fin s) × (Fin m → ℝ))
    (r : Fin s) (i : Fin m) : countSketchMatrixOf ω r i = if ω.1 i = r then ω.2 i else 0 := rfl

/-- `Matrix.countSketchMatrixOf` is measurable with respect to the product and matrix Borel
`σ`-algebras. -/
theorem measurable_countSketchMatrixOf {s m : ℕ} :
    Measurable (countSketchMatrixOf (s := s) (m := m)) :=
  Measurable.of_eval_matrix _ fun r i ↦ Measurable.ite
    ((measurableSet_singleton r).preimage ((measurable_pi_apply i).comp measurable_fst))
    ((measurable_pi_apply i).comp measurable_snd) measurable_const

/-- Pushforward CountSketch probability measure on `Matrix (Fin s) (Fin m) ℝ`. -/
noncomputable def countSketchMatrixMeasure (s m : ℕ) (hs : 0 < s) :
    Measure (Matrix (Fin s) (Fin m) ℝ) :=
  (countSketchProdMeasure s m hs).map countSketchMatrixOf

theorem countSketchMatrixMeasure_def (s m : ℕ) (hs : 0 < s) :
    countSketchMatrixMeasure s m hs =
      (countSketchProdMeasure s m hs).map countSketchMatrixOf := rfl

/-- `Matrix.countSketchMatrixMeasure s m hs` is a probability measure. -/
instance instIsProbabilityMeasureCountSketchMatrixMeasure (s m : ℕ) (hs : 0 < s) :
    IsProbabilityMeasure (countSketchMatrixMeasure s m hs) := by
  rw [countSketchMatrixMeasure_def]; infer_instance

end OperatorAndDistributions

/-! ### 2. Internal Fubini, Rademacher four-factor, and hash-collision helpers -/

section SecondMomentHelpers

private lemma frobenius_norm_sq_eq_sum_sq {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) = ∑ i : a, ∑ j : b, M i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  simp [Matrix.frobenius_norm_sq_eq_sum_norm_sq]

private lemma hasKWiseIndepSigns_countSketchSignMeasure (m k : ℕ) :
    TauCeti.Probability.HasKWiseIndepSigns (countSketchSignMeasure m) id k where
  hasLaw j := by
    rw [countSketchSignMeasure_def]
    exact ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  iIndepFun s _ := by
    rw [countSketchSignMeasure_def]
    exact (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ))
      fun _ ↦ aemeasurable_id).precomp Subtype.val_injective

private lemma rademacher_four_factor_integral {m : ℕ} {i j i' j' : Fin m} (hij : i ≠ j) :
    ∫ σ : Fin m → ℝ, (σ i * σ j) * (σ i' * σ j') ∂(countSketchSignMeasure m) =
      if (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') then 1 else 0 := by
  have h := (hasKWiseIndepSigns_countSketchSignMeasure m 4).integral_multiset_prod
    (M := {i, j, i', j'}) (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, id_eq] at h
  simp only [mul_assoc]
  rw [h]
  by_cases hii' : i = i' <;> by_cases hij' : i = j' <;> by_cases hji' : j = i' <;>
    by_cases hjj' : j = j'
  all_goals subst_vars; simp_all [Multiset.count_cons]

private lemma ae_sign_eq_one_or_neg_one (m : ℕ) :
    ∀ᵐ σ ∂(countSketchSignMeasure m), ∀ k : Fin m, σ k = 1 ∨ σ k = -1 :=
  ae_all_iff.mpr fun k ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (by rw [countSketchSignMeasure_def]; exact (measurePreserving_eval _ k).map_eq)

private lemma ae_prod_sign_eq_one_or_neg_one {s m : ℕ} (hs : 0 < s) :
    ∀ᵐ ω ∂(countSketchProdMeasure s m hs), ∀ k : Fin m, ω.2 k = 1 ∨ ω.2 k = -1 := by
  rw [countSketchProdMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_sign_eq_one_or_neg_one m)

private lemma integral_hash_eq_indicator {s m : ℕ} (hs : 0 < s) {i j : Fin m} (hij : i ≠ j) :
    ∫ h : Fin m → Fin s, (if h i = h j then (1 : ℝ) else 0) ∂(countSketchHashMeasure s m hs) =
      (s : ℝ)⁻¹ := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hind_eq : (fun h : Fin m → Fin s ↦ if h i = h j then (1 : ℝ) else 0) =
      Set.indicator {h : Fin m → Fin s | h i = h j} 1 := by ext h; simp [Set.indicator]
  rw [hind_eq, integral_indicator_one .of_discrete, measureReal_def, countSketchHashMeasure_def,
    ← TauCeti.Probability.uniformOn_univ_pi,
    TauCeti.Probability.uniformOn_apply_eq_apply i j hij]
  simp

private lemma integrable_and_integral_sq_offDiag_countSketchProdMeasure {s m : ℕ} (hs : 0 < s)
    (c : Fin m → Fin m → ℝ) :
    let Z : (Fin m → Fin s) × (Fin m → ℝ) → ℝ := fun ω ↦
      ∑ i : Fin m, ∑ j : Fin m, if i ≠ j ∧ ω.1 i = ω.1 j then c i j * ω.2 i * ω.2 j else 0
    Integrable (fun ω ↦ Z ω ^ 2) (countSketchProdMeasure s m hs) ∧
      ∫ ω, Z ω ^ 2 ∂(countSketchProdMeasure s m hs) =
        (s : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then c i j * (c i j + c j i) else 0 := by
  intro Z
  have hZ_meas : Measurable Z := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hset : MeasurableSet {ω : (Fin m → Fin s) × (Fin m → ℝ) | i ≠ j ∧ ω.1 i = ω.1 j} := by
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_fst)
    exact Measurable.ite hset
      ((measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)).mul
        ((measurable_pi_apply j).comp measurable_snd)) measurable_const
  have hZ_int : Integrable (fun ω ↦ Z ω ^ 2) (countSketchProdMeasure s m hs) := by
    refine Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable
      ((∑ i : Fin m, ∑ j : Fin m, |c i j|) ^ 2) ?_
    filter_upwards [ae_prod_sign_eq_one_or_neg_one hs] with ω hω
    have habs (k : Fin m) : |ω.2 k| = 1 := by rcases hω k with h | h <;> simp [h]
    have hZ_le : |Z ω| ≤ ∑ i : Fin m, ∑ j : Fin m, |c i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          split_ifs <;> simp [abs_mul, habs]))
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs (Z ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hZ_le 2
  refine ⟨hZ_int, ?_⟩
  rw [countSketchProdMeasure_def,
    integral_prod _ (by simpa [countSketchProdMeasure_def] using hZ_int)]
  have hae_sign := ae_sign_eq_one_or_neg_one m
  have hinner (h : Fin m → Fin s) :
      ∫ σ : Fin m → ℝ, Z (h, σ) ^ 2 ∂(countSketchSignMeasure m) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j ∧ h i = h j then c i j * (c i j + c j i) else 0 := by
    let w : Fin m × Fin m → ℝ := fun p ↦ if p.1 ≠ p.2 ∧ h p.1 = h p.2 then c p.1 p.2 else 0
    have hexpand (σ : Fin m → ℝ) :
        Z (h, σ) ^ 2 = ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
          (w p * w q) * ((σ p.1 * σ p.2) * (σ q.1 * σ q.2)) := by
      have hZ_eq : Z (h, σ) = ∑ p : Fin m × Fin m, w p * (σ p.1 * σ p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w]; split_ifs <;> ring
      rw [hZ_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hint_pq (p q : Fin m × Fin m) :
        Integrable (fun σ : Fin m → ℝ ↦ (w p * w q) * ((σ p.1 * σ p.2) * (σ q.1 * σ q.2)))
          (countSketchSignMeasure m) := by
      have hm_σ (k : Fin m) : AEMeasurable (fun σ : Fin m → ℝ ↦ σ k) (countSketchSignMeasure m) :=
        (measurable_pi_apply k).aemeasurable
      refine Integrable.of_bound ((((((hm_σ p.1).mul (hm_σ p.2)).mul
          ((hm_σ q.1).mul (hm_σ q.2))).const_mul _)).aestronglyMeasurable) |w p * w q| ?_
      filter_upwards [hae_sign] with σ hσ
      have habs (k : Fin m) : |σ k| = 1 := by rcases hσ k with h | h <;> simp [h]
      simp [Real.norm_eq_abs, abs_mul, habs]
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q _ ↦ hint_pq (i, j) q]
    by_cases hcond : i ≠ j ∧ h i = h j
    · obtain ⟨hij, hhi⟩ := hcond
      simp_rw [integral_const_mul, rademacher_four_factor_integral hij]
      rw [Finset.sum_eq_add (i, j) (j, i) (fun h ↦ hij (Prod.mk.inj h).1)
        (fun ⟨q₁, q₂⟩ _ ⟨hq₁, hq₂⟩ ↦ by
          have hne : ¬((i = q₁ ∧ j = q₂) ∨ (i = q₂ ∧ j = q₁)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hq₁ rfl, hq₂ rfl]
          simp [hne])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      have hw1 : w (i, j) = c i j := by simp [w, hij, hhi]
      have hw2 : w (j, i) = c j i := by simp [w, hij.symm, hhi.symm]
      rw [hw1, hw2]
      simp only [hij, hij.symm, hhi, ne_eq, not_false_eq_true, and_self, false_or, or_false,
        ↓reduceIte, mul_one]
      ring
    · have hw0 : w (i, j) = 0 := by simp [w, hcond]
      simp [hw0, hcond]
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · have hrewrite :
        (fun h : Fin m → Fin s ↦ if i ≠ j ∧ h i = h j then c i j * (c i j + c j i) else 0) =
          fun h ↦ (c i j * (c i j + c j i)) * (if h i = h j then (1 : ℝ) else 0) := by
      funext h; simp [hij]
    rw [hrewrite, integral_const_mul, integral_hash_eq_indicator hs hij]
    simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]; ring

private lemma continuous_frobenius_norm_countSketch_amm {s m p q : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) :
    Continuous fun S : Matrix (Fin s) (Fin m) ℝ ↦
      (open scoped Matrix.Norms.Frobenius in ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖) := by
  open scoped Matrix.Norms.Frobenius in
  refine continuous_norm.comp (continuous_matrix fun a b ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop

private lemma measurable_frobenius_norm_sq_mul {s m p q : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) :
    Measurable fun S : Matrix (Fin s) (Fin m) ℝ ↦
      (open scoped Matrix.Norms.Frobenius in ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2) :=
  ((continuous_frobenius_norm_countSketch_amm A B).pow 2).measurable

private lemma two_div_mul_sq_le_of_div_le {s : ℕ} (hs : 0 < s) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    2 / ((s : ℝ) * ε ^ 2) ≤ δ := by
  have hmul := (div_le_iff₀ (mul_pos (sq_pos_of_pos hε) hδ)).mp hs_ge
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hs) (sq_pos_of_pos hε))]; linarith

private lemma measurable_frobenius_norm_sq_left_mul {s m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    Measurable fun S : Matrix (Fin s) (Fin m) ℝ ↦
      (open scoped Matrix.Norms.Frobenius in (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  refine ((((continuous_norm.comp (continuous_matrix fun r a ↦ ?_)).pow 2).sub
    continuous_const).pow 2).measurable
  simp only [Matrix.mul_apply]; fun_prop

private lemma countSketch_amm_entry_of_sign {s m p q : ℕ} {ω : (Fin m → Fin s) × (Fin m → ℝ)}
    (hω : ∀ k : Fin m, ω.2 k = 1 ∨ ω.2 k = -1)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) (a : Fin p) (b : Fin q) :
    (Aᵀ * (countSketchMatrixOf ω)ᵀ * countSketchMatrixOf ω * B - Aᵀ * B) a b =
      ∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j ∧ ω.1 i = ω.1 j then (A i a * B j b) * ω.2 i * ω.2 j else 0 := by
  let G := (countSketchMatrix ω.1 ω.2)ᵀ * countSketchMatrix ω.1 ω.2
  have hM : Aᵀ * (countSketchMatrixOf ω)ᵀ * countSketchMatrixOf ω * B = Aᵀ * (G * B) := by
    simp only [G, countSketchMatrixOf_def, Matrix.mul_assoc]
  rw [hM, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply (M := Aᵀ) (N := B)]
  simp only [Matrix.transpose_apply]
  simp_rw [Matrix.mul_apply (M := G) (N := B), G, transpose_countSketchMatrix_mul_self_apply]
  have hdiag : (∑ i : Fin m, A i a * B i b) =
      ∑ i : Fin m, ∑ j : Fin m, if i = j then A i a * B j b else 0 := by simp
  have hsum1 :
      (∑ i : Fin m, A i a * ∑ j : Fin m,
          (if ω.1 i = ω.1 j then ω.2 i * ω.2 j else 0) * B j b) =
        ∑ i : Fin m, ∑ j : Fin m,
          if ω.1 i = ω.1 j then A i a * B j b * ω.2 i * ω.2 j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsum1, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hsq : ω.2 i * ω.2 i = 1 := by rcases hω i with h | h <;> simp [h]
    simp [show A i a * B i b * ω.2 i * ω.2 i = A i a * B i b * (ω.2 i * ω.2 i) by ring, hsq]
  · simp [hij]

private lemma ae_countSketch_amm_frobenius_sq {s m p q : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) :
    (fun ω : (Fin m → Fin s) × (Fin m → ℝ) ↦
        (open scoped Matrix.Norms.Frobenius in
          ‖Aᵀ * (countSketchMatrixOf ω)ᵀ * countSketchMatrixOf ω * B - Aᵀ * B‖ ^ 2)) =ᵐ[
        countSketchProdMeasure s m hs]
      fun ω ↦ ∑ a : Fin p, ∑ b : Fin q,
        (∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j ∧ ω.1 i = ω.1 j then (A i a * B j b) * ω.2 i * ω.2 j else 0) ^ 2 := by
  filter_upwards [ae_prod_sign_eq_one_or_neg_one hs] with ω hω
  rw [frobenius_norm_sq_eq_sum_sq]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [countSketch_amm_entry_of_sign hω A B a b]

private lemma ae_countSketch_frobenius_mul_sub_sq {s m p : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) :
    (fun ω : (Fin m → Fin s) × (Fin m → ℝ) ↦
        (open scoped Matrix.Norms.Frobenius in (‖countSketchMatrixOf ω * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2)) =ᵐ[
        countSketchProdMeasure s m hs]
      fun ω ↦ (∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j ∧ ω.1 i = ω.1 j then (∑ a : Fin p, A i a * A j a) * ω.2 i * ω.2 j else 0) ^ 2 := by
  filter_upwards [ae_prod_sign_eq_one_or_neg_one hs] with ω hω
  congr 1
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self (countSketchMatrixOf ω * A),
    frobenius_norm_sq_eq_trace_transpose_mul_self A, Matrix.transpose_mul,
    show Aᵀ * (countSketchMatrixOf ω)ᵀ * (countSketchMatrixOf ω * A) =
      Aᵀ * (countSketchMatrixOf ω)ᵀ * countSketchMatrixOf ω * A by simp only [Matrix.mul_assoc],
    ← Matrix.trace_sub, Matrix.trace]
  simp_rw [Matrix.diag_apply, countSketch_amm_entry_of_sign hω A A]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hcond : i ≠ j ∧ ω.1 i = ω.1 j
  · obtain ⟨hij, hhi⟩ := hcond
    simp only [hij, hhi, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Finset.sum_mul]
  · simp [hcond]

end SecondMomentHelpers

/-! ### 3. Approximate matrix multiplication (AMM) -/

section AMM

open scoped Matrix.Norms.Frobenius

/-- Integrability of `‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2` under `Matrix.countSketchMatrixMeasure`. -/
theorem integrable_frobenius_norm_sq_countSketch_amm {s m p q : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) :
    Integrable (fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2)
      (countSketchMatrixMeasure s m hs) := by
  rw [countSketchMatrixMeasure_def, integrable_map_measure
    (measurable_frobenius_norm_sq_mul A B).aestronglyMeasurable
    measurable_countSketchMatrixOf.aemeasurable]
  exact (integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    (integrable_and_integral_sq_offDiag_countSketchProdMeasure hs
      (fun i j ↦ A i a * B j b)).1).congr (ae_countSketch_amm_frobenius_sq hs A B).symm

/-- **Second-moment approximate matrix multiplication (AMM) bound for CountSketch.** For any
matrices `A : Matrix (Fin m) (Fin p) ℝ`, `B : Matrix (Fin m) (Fin q) ℝ`, and bucket count `0 < s`,
`∫ S, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2 ∂(countSketchMatrixMeasure s m hs)` is at most
`(2 / (s : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem integral_frobenius_norm_sq_countSketch_amm_le {s m p q : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) :
    ∫ S, ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ^ 2 ∂(countSketchMatrixMeasure s m hs) ≤
      (2 / (s : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [countSketchMatrixMeasure_def, integral_map measurable_countSketchMatrixOf.aemeasurable
    (measurable_frobenius_norm_sq_mul A B).aestronglyMeasurable]
  let Z : Fin p → Fin q → (Fin m → Fin s) × (Fin m → ℝ) → ℝ := fun a b ω ↦
    ∑ i : Fin m, ∑ j : Fin m,
      if i ≠ j ∧ ω.1 i = ω.1 j then (A i a * B j b) * ω.2 i * ω.2 j else 0
  have hZ (a : Fin p) (b : Fin q) :=
    integrable_and_integral_sq_offDiag_countSketchProdMeasure hs (fun i j ↦ A i a * B j b)
  rw [integral_congr_ae (ae_countSketch_amm_frobenius_sq hs A B),
    integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ (hZ a b).1]
  have hsum_ab :
      (∑ a : Fin p, ∫ ω, ∑ b : Fin q, Z a b ω ^ 2 ∂(countSketchProdMeasure s m hs)) =
        (s : ℝ)⁻¹ * ∑ a : Fin p, ∑ b : Fin q, ∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j then (A i a * B j b) * (A i a * B j b + A j a * B i b) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hZ a b).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (hZ a b).2
  rw [hsum_ab]
  have hbound_ab (a : Fin p) (b : Fin q) :
      (∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j then (A i a * B j b) * (A i a * B j b + A j a * B i b) else 0) ≤
        2 * ((∑ i : Fin m, A i a ^ 2) * (∑ j : Fin m, B j b ^ 2)) := by
    have hsplit : (∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j then (A i a * B j b) * (A i a * B j b + A j a * B i b) else 0) =
        (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (A i a * B j b) ^ 2 else 0) +
          ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then A i a * B j b * (A j a * B i b) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have h2 : 2 * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then A i a * B j b * (A j a * B i b) else 0) ≤
        (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (A i a * B j b) ^ 2 else 0) +
          ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (A j a * B i b) ^ 2 else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · rw [← mul_assoc]; exact two_mul_le_add_sq (A i a * B j b) (A j a * B i b)
      · simp
    have hswap : (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (A j a * B i b) ^ 2 else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (A i a * B j b) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [ne_comm]
    have hsq_le : (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (A i a * B j b) ^ 2 else 0) ≤
        (∑ i : Fin m, A i a ^ 2) * (∑ j : Fin m, B j b ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_of_eq (mul_pow _ _ 2)
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hsum_le :
      (∑ a : Fin p, ∑ b : Fin q, ∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j then (A i a * B j b) * (A i a * B j b + A j a * B i b) else 0) ≤
        2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    calc (∑ a : Fin p, ∑ b : Fin q, ∑ i : Fin m, ∑ j : Fin m,
            if i ≠ j then (A i a * B j b) * (A i a * B j b + A j a * B i b) else 0)
        ≤ ∑ a : Fin p, ∑ b : Fin q, 2 * ((∑ i : Fin m, A i a ^ 2) * (∑ j : Fin m, B j b ^ 2)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hbound_ab a b
      _ = 2 * ((∑ a : Fin p, ∑ i : Fin m, A i a ^ 2) * (∑ b : Fin q, ∑ j : Fin m, B j b ^ 2)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_sq A, frobenius_norm_sq_eq_sum_sq B,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i a ↦ A i a ^ 2),
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j b ↦ B j b ^ 2)]
          ring
  calc (s : ℝ)⁻¹ * (∑ a : Fin p, ∑ b : Fin q, ∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j then (A i a * B j b) * (A i a * B j b + A j a * B i b) else 0)
      ≤ (s : ℝ)⁻¹ * (2 * ‖A‖ ^ 2 * ‖B‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg s))
    _ = (2 / (s : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by ring

/-- **Weak Chebyshev tail bound for CountSketch AMM** (for nonzero `A, B`): for `A ≠ 0`, `B ≠ 0`,
and `0 < ε`,
`(countSketchMatrixMeasure s m hs).real {S | ε * ‖A‖ * ‖B‖ ≤ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖}` is at
most `2 / ((s : ℝ) * ε ^ 2)`. -/
theorem probReal_countSketch_amm_ge_le {s m p q : ℕ} (hs : 0 < s)
    {A : Matrix (Fin m) (Fin p) ℝ} {B : Matrix (Fin m) (Fin q) ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (countSketchMatrixMeasure s m hs).real
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ ≤ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} ≤
      2 / ((s : ℝ) * ε ^ 2) := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hcheb := TauCeti.meas_ge_le_integral_sq_div_sq
    (integrable_frobenius_norm_sq_countSketch_amm hs A B) (by positivity : 0 < ε * ‖A‖ * ‖B‖)
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  refine (div_le_div_of_nonneg_right (integral_frobenius_norm_sq_countSketch_amm_le hs A B)
    (sq_nonneg _)).trans_eq ?_
  field_simp [hs0, hε.ne', hA_pos.ne', hB_pos.ne']

/-- **Strict Chebyshev tail bound for CountSketch AMM** (unconditional in `A, B`): for `0 < ε`,
`(countSketchMatrixMeasure s m hs).real {S | ε * ‖A‖ * ‖B‖ < ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖}` is at
most `2 / ((s : ℝ) * ε ^ 2)`. -/
theorem probReal_countSketch_amm_gt_le {s m p q : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (countSketchMatrixMeasure s m hs).real
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ < ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} ≤
      2 / ((s : ℝ) * ε ^ 2) := by
  by_cases hA : A = 0
  · subst hA
    rw [show {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖(0 : Matrix (Fin m) (Fin p) ℝ)‖ * ‖B‖ <
      ‖(0 : Matrix (Fin m) (Fin p) ℝ)ᵀ * Sᵀ * S * B -
        (0 : Matrix (Fin m) (Fin p) ℝ)ᵀ * B‖} = ∅ by ext S; simp, measureReal_empty]
    positivity
  by_cases hB : B = 0
  · subst hB
    rw [show {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖(0 : Matrix (Fin m) (Fin q) ℝ)‖ <
      ‖Aᵀ * Sᵀ * S * (0 : Matrix (Fin m) (Fin q) ℝ) -
        Aᵀ * (0 : Matrix (Fin m) (Fin q) ℝ)‖} = ∅ by ext S; simp, measureReal_empty]
    positivity
  have hsub :
      {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ < ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} ⊆
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ ≤ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} :=
    fun _ (hS : _ < _) ↦ hS.le
  exact (measureReal_mono hsub).trans (probReal_countSketch_amm_ge_le hs hA hB hε)

/-- **High-probability CountSketch AMM bound**: for `0 < ε`, `0 < δ`, and
`2 / (ε ^ 2 * δ) ≤ s`, `‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ≤ ε * ‖A‖ * ‖B‖` holds with probability at
least `1 - δ`. -/
theorem probReal_countSketch_amm_le_ge {s m p q : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin m) (Fin q) ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs).real
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ≤ ε * ‖A‖ * ‖B‖} := by
  have hmeas_bad : MeasurableSet
      {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ < ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} :=
    (isOpen_lt continuous_const (continuous_frobenius_norm_countSketch_amm A B)).measurableSet
  have hcompl :
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ ≤ ε * ‖A‖ * ‖B‖} =
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ < ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖}ᶜ := by
    ext S; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hmeas_bad]
  linarith [probReal_countSketch_amm_gt_le hs A B hε, two_div_mul_sq_le_of_div_le hs hε hδ hs_ge]

/-- **Strict high-probability CountSketch AMM bound**: when `A ≠ 0`, `B ≠ 0`, `0 < ε`, `0 < δ`,
and `2 / (ε ^ 2 * δ) ≤ s`, `‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ < ε * ‖A‖ * ‖B‖` holds with probability
at least `1 - δ`. -/
theorem probReal_countSketch_amm_lt_ge {s m p q : ℕ} (hs : 0 < s)
    {A : Matrix (Fin m) (Fin p) ℝ} {B : Matrix (Fin m) (Fin q) ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs).real
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ < ε * ‖A‖ * ‖B‖} := by
  have hmeas_bad : MeasurableSet
      {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ ≤ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖} :=
    (isClosed_le continuous_const (continuous_frobenius_norm_countSketch_amm A B)).measurableSet
  have hcompl :
      {S : Matrix (Fin s) (Fin m) ℝ | ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖ < ε * ‖A‖ * ‖B‖} =
        {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ * ‖B‖ ≤ ‖Aᵀ * Sᵀ * S * B - Aᵀ * B‖}ᶜ := by
    ext S; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas_bad]
  linarith [probReal_countSketch_amm_ge_le hs hA hB hε, two_div_mul_sq_le_of_div_le hs hε hδ hs_ge]

end AMM

/-! ### 4. Frobenius norm preservation (`‖S * A‖_F ^ 2 = (1 ± ε) * ‖A‖_F ^ 2`) -/

section FrobeniusPreservation

open scoped Matrix.Norms.Frobenius

private lemma integrable_sq_frobenius_norm_sq_countSketch_sub {s m p : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) :
    Integrable (fun S : Matrix (Fin s) (Fin m) ℝ ↦ (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2)
      (countSketchMatrixMeasure s m hs) := by
  rw [countSketchMatrixMeasure_def, integrable_map_measure
    (measurable_frobenius_norm_sq_left_mul A).aestronglyMeasurable
    measurable_countSketchMatrixOf.aemeasurable]
  exact (integrable_and_integral_sq_offDiag_countSketchProdMeasure hs
    (fun i j ↦ ∑ a : Fin p, A i a * A j a)).1.congr (ae_countSketch_frobenius_mul_sub_sq hs A).symm

/-- **Frobenius squared-norm second-moment bound for CountSketch.** For any matrix
`A : Matrix (Fin m) (Fin p) ℝ` and `0 < s`,
`∫ S, (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2 ∂(countSketchMatrixMeasure s m hs) ≤ (2 / s) * ‖A‖ ^ 4`. -/
theorem integral_sq_frobenius_norm_sq_countSketch_sub_le {s m p : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) :
    ∫ S, (‖S * A‖ ^ 2 - ‖A‖ ^ 2) ^ 2 ∂(countSketchMatrixMeasure s m hs) ≤
      (2 / (s : ℝ)) * ‖A‖ ^ 4 := by
  rw [countSketchMatrixMeasure_def, integral_map measurable_countSketchMatrixOf.aemeasurable
    (measurable_frobenius_norm_sq_left_mul A).aestronglyMeasurable]
  let c : Fin m → Fin m → ℝ := fun i j ↦ ∑ a : Fin p, A i a * A j a
  have hc := integrable_and_integral_sq_offDiag_countSketchProdMeasure hs c
  rw [integral_congr_ae (ae_countSketch_frobenius_mul_sub_sq hs A), hc.2]
  have hc_symm (i j : Fin m) : c j i = c i j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum_eq :
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then c i j * (c i j + c j i) else 0) =
        2 * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then c i j ^ 2 else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [rw [hc_symm]; skip] <;> ring
  have hcs (i j : Fin m) :
      (if i ≠ j then c i j ^ 2 else 0) ≤
        (∑ a : Fin p, A i a ^ 2) * (∑ a : Fin p, A j a ^ 2) := by
    split_ifs
    · exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ A i a) (fun a ↦ A j a)
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_le :
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then c i j ^ 2 else 0) ≤ ‖A‖ ^ 4 := by
    calc (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then c i j ^ 2 else 0)
        ≤ ∑ i : Fin m, ∑ j : Fin m, (∑ a : Fin p, A i a ^ 2) * (∑ a : Fin p, A j a ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
      _ = (∑ i : Fin m, ∑ a : Fin p, A i a ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ‖A‖ ^ 4 := by rw [show ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 by ring, frobenius_norm_sq_eq_sum_sq A]
  rw [hsum_eq]
  calc (s : ℝ)⁻¹ * (2 * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then c i j ^ 2 else 0)
      ≤ (s : ℝ)⁻¹ * (2 * ‖A‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le zero_le_two)
          (inv_nonneg.mpr (Nat.cast_nonneg s))
    _ = (2 / (s : ℝ)) * ‖A‖ ^ 4 := by ring

/-- **Frobenius norm preservation for CountSketch.** For any `A : Matrix (Fin m) (Fin p) ℝ`,
`0 < ε`, `0 < δ`, and `2 / (ε ^ 2 * δ) ≤ s`,
`(1 - ε) * ‖A‖ ^ 2 ≤ ‖S * A‖ ^ 2 ≤ (1 + ε) * ‖A‖ ^ 2` holds with probability at least `1 - δ`. -/
theorem probReal_countSketch_frobenius_norm_sq_ge {s m p : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin p) ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs_ge : 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs).real
      {S : Matrix (Fin s) (Fin m) ℝ |
        (1 - ε) * ‖A‖ ^ 2 ≤ ‖S * A‖ ^ 2 ∧ ‖S * A‖ ^ 2 ≤ (1 + ε) * ‖A‖ ^ 2} := by
  by_cases hA : A = 0
  · subst hA
    rw [show {S : Matrix (Fin s) (Fin m) ℝ |
      (1 - ε) * ‖(0 : Matrix (Fin m) (Fin p) ℝ)‖ ^ 2 ≤ ‖S * (0 : Matrix (Fin m) (Fin p) ℝ)‖ ^ 2 ∧
      ‖S * (0 : Matrix (Fin m) (Fin p) ℝ)‖ ^ 2 ≤
        (1 + ε) * ‖(0 : Matrix (Fin m) (Fin p) ℝ)‖ ^ 2} = Set.univ by ext S; simp, probReal_univ]
    linarith
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hint_norm : Integrable (fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖‖S * A‖ ^ 2 - ‖A‖ ^ 2‖ ^ 2)
      (countSketchMatrixMeasure s m hs) := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_sq_frobenius_norm_sq_countSketch_sub hs A
  have hcheb := TauCeti.meas_ge_le_integral_sq_div_sq hint_norm
    (mul_pos hε (sq_pos_of_pos hA_pos))
  have hreal :
      (countSketchMatrixMeasure s m hs).real
          {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ ^ 2 ≤ ‖‖S * A‖ ^ 2 - ‖A‖ ^ 2‖} ≤
        2 / ((s : ℝ) * ε ^ 2) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
    simp only [Real.norm_eq_abs, sq_abs]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    refine (div_le_div_of_nonneg_right (integral_sq_frobenius_norm_sq_countSketch_sub_le hs A)
      (sq_nonneg _)).trans_eq ?_
    field_simp [hs0, hε.ne', hA_pos.ne']
  have hcont_norm : Continuous fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖S * A‖ ^ 2 :=
    (continuous_norm.comp (continuous_matrix fun r a ↦ by
      simp only [Matrix.mul_apply]; fun_prop)).pow 2
  let E : Set (Matrix (Fin s) (Fin m) ℝ) :=
    {S | (1 - ε) * ‖A‖ ^ 2 ≤ ‖S * A‖ ^ 2 ∧ ‖S * A‖ ^ 2 ≤ (1 + ε) * ‖A‖ ^ 2}
  have hmeas_good : MeasurableSet E :=
    ((isClosed_le continuous_const hcont_norm).inter
      (isClosed_le hcont_norm continuous_const)).measurableSet
  have hcompl_sub :
      Eᶜ ⊆ {S : Matrix (Fin s) (Fin m) ℝ | ε * ‖A‖ ^ 2 ≤ ‖‖S * A‖ ^ 2 - ‖A‖ ^ 2‖} := fun S hS ↦ by
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hS
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
    rcases hS with hlt | hgt
    · exact le_trans (by nlinarith) (neg_le_abs _)
    · exact le_trans (by nlinarith) (le_abs_self _)
  have hbad_le : (countSketchMatrixMeasure s m hs).real Eᶜ ≤ δ :=
    (measureReal_mono hcompl_sub).trans (hreal.trans (two_div_mul_sq_le_of_div_le hs hε hδ hs_ge))
  linarith [probReal_compl_eq_one_sub (μ := countSketchMatrixMeasure s m hs) hmeas_good]

end FrobeniusPreservation

/-! ### 5. Subspace embedding (`s ≥ 2 * d ^ 2 / (ε ^ 2 * δ)`) -/

section SubspaceEmbedding

open scoped Matrix.Norms.L2Operator in
private lemma abs_inner_toEuclideanLin_le_frobenius {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    |⟪x, M.toEuclideanLin x⟫| ≤ (open scoped Matrix.Norms.Frobenius in ‖M‖) * ‖x‖ ^ 2 := by
  calc |⟪x, M.toEuclideanLin x⟫|
      ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec x) (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    _ ≤ (open scoped Matrix.Norms.Frobenius in ‖M‖) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_frobenius M) (sq_nonneg _)

private lemma isSubspaceEmbedding_of_frobenius_gram_sub_le {s m r : ℕ}
    {S : Matrix (Fin s) (Fin m) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hfrob : (open scoped Matrix.Norms.Frobenius in ‖Uᵀ * Sᵀ * S * U - Uᵀ * U‖) ≤ ε) :
    S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε := by
  refine ⟨hε0, hε1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hUx : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) x
    simp only [Matrix.mul_one, toEuclideanLin, toLpLin_one, LinearMap.id_apply, hU,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hinner
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  have hSUx : ‖S.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 =
      ⟪x, (Uᵀ * Sᵀ * S * U).toEuclideanLin x⟫ := by
    have hcomp : S.toEuclideanLin (U.toEuclideanLin x) = (S * U).toEuclideanLin x := by
      simp [toEuclideanLin, toLpLin_mul_same]
    have hinner := (S * U).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin s) (Fin s) ℝ) x
    simp only [Matrix.mul_one, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc] at hinner
    rw [hcomp, ← real_inner_self_eq_norm_sq, hinner]; simp only [toEuclideanLin, Matrix.mul_assoc]
  have hdiff :
      ‖S.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 - ‖U.toEuclideanLin x‖ ^ 2 =
        ⟪x, (Uᵀ * Sᵀ * S * U - Uᵀ * U).toEuclideanLin x⟫ := by
    rw [hSUx, hUx, ← real_inner_self_eq_norm_sq x,
      show (Uᵀ * Sᵀ * S * U - Uᵀ * U).toEuclideanLin x =
        (Uᵀ * Sᵀ * S * U).toEuclideanLin x - x by simp [toEuclideanLin, map_sub, hU, toLpLin_one],
      inner_sub_right]
  have hbound :
      |‖S.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 - ‖U.toEuclideanLin x‖ ^ 2| ≤
        ε * ‖U.toEuclideanLin x‖ ^ 2 := by
    rw [hdiff, hUx]
    exact (abs_inner_toEuclideanLin_le_frobenius (Uᵀ * Sᵀ * S * U - Uᵀ * U) x).trans
      (mul_le_mul_of_nonneg_right hfrob (sq_nonneg _))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  exact ⟨by linarith, by linarith⟩

/-- **CountSketch oblivious subspace embedding theorem.** For any matrix
`A : Matrix (Fin m) (Fin d) ℝ`, distortion `0 < ε < 1`, failure probability `0 < δ`, and sketch
dimension `2 * d ^ 2 / (ε ^ 2 * δ) ≤ s` (`0 < s`), `countSketchMatrixMeasure s m hs` produces an
`ε`-subspace embedding of `LinearMap.range A.toEuclideanLin` with probability at least `1 - δ`. -/
theorem probReal_countSketch_subspaceEmbedding {s m d : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin d) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hs_ge : 2 * (d : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs).real
      {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} := by
  by_cases hr0 : A.rank = 0
  · have hbot : LinearMap.range A.toEuclideanLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (A.rank_eq_finrank_range_toEuclideanLin.symm.trans hr0)
    rw [show {S : Matrix (Fin s) (Fin m) ℝ |
      S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} = Set.univ by
        ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hbot]
        exact ⟨hε0.le, hε1, fun y hy ↦ by rw [Submodule.mem_bot] at hy; simp [hy]⟩, probReal_univ]
    linarith
  have hr_pos : 0 < A.rank := Nat.pos_of_ne_zero hr0
  have hr_le_d : A.rank ≤ d := by simpa only [Fintype.card_fin] using A.rank_le_card_width
  have hr : A.rank ≤ min m d :=
    le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height) hr_le_d
  obtain ⟨D, hD⟩ := exists_orderedThinSVD A
  let U : Matrix (Fin m) (Fin A.rank) ℝ := D.U.submatrix id (Fin.castLE hr)
  have hU_ortho : Uᵀ * U = 1 := by
    have hDU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
    ext a b; have hab := congrFun (congrFun hDU (Fin.castLE hr a)) (Fin.castLE hr b)
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hr).eq_iff] using hab
  open scoped Matrix.Norms.Frobenius in
  have hU_frob : ‖U‖ ^ 2 = (A.rank : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self U, hU_ortho, Matrix.trace_one,
      Fintype.card_fin]
  let B₀ : Matrix (Fin A.rank) (Fin d) ℝ :=
    Matrix.diagonal (fun k : Fin A.rank ↦ D.s (Fin.castLE hr k)) *
      (D.V.submatrix id (Fin.castLE hr))ᵀ
  have hAB : A = U * B₀ := by
    ext i j; conv_lhs => rw [hD.1.2.2.2]
    rw [CompactSVD.eval_apply, Matrix.mul_apply]
    have hB₀ (k : Fin A.rank) : B₀ k j = D.s (Fin.castLE hr k) * D.V j (Fin.castLE hr k) := by
      simp [B₀, Matrix.diagonal_mul]
    simp_rw [hB₀, U, Matrix.submatrix_apply, id_eq, mul_assoc]; symm
    change ∑ k : Fin A.rank, D.U i (Fin.castLEEmb hr k) *
        (D.s (Fin.castLEEmb hr k) * D.V j (Fin.castLEEmb hr k)) =
      ∑ k : Fin (min m d), D.U i k * (D.s k * D.V j k)
    rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hr)
      (fun k : Fin (min m d) ↦ D.U i k * (D.s k * D.V j k)),
      Finset.sum_subset (Finset.subset_univ _)]
    intro k _ hk
    have hk_ge : ¬ (k : ℕ) < A.rank := fun hlt ↦
      hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hsk0 : D.s k = 0 := le_antisymm
      (not_lt.mp fun hpos ↦ hk_ge ((hD.singularValues_pos_iff_lt_rank k).mp hpos)) (hD.1.2.2.1 k)
    simp [hsk0]
  have hrange : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩; refine ⟨B₀.toEuclideanLin x, ?_⟩
    rw [show A.toEuclideanLin = (U * B₀).toEuclideanLin from congrArg toEuclideanLin hAB]
    simp [toEuclideanLin, toLpLin_mul_same]
  let ε' : ℝ := ε / (A.rank : ℝ)
  have hr_real_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr hr_pos
  have hs_ge' : 2 / (ε' ^ 2 * δ) ≤ (s : ℝ) := by
    have hrank_sq : (A.rank : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr_le_d) 2
    refine (?_ : 2 / (ε' ^ 2 * δ) ≤ 2 * (d : ℝ) ^ 2 / (ε ^ 2 * δ)).trans hs_ge
    rw [show 2 / (ε' ^ 2 * δ) = 2 * (A.rank : ℝ) ^ 2 / (ε ^ 2 * δ) by
      dsimp [ε']; field_simp [hε0.ne', hδ0.ne', hr_real_pos.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrank_sq zero_le_two)
      (by positivity)
  open scoped Matrix.Norms.Frobenius in
  exact (probReal_countSketch_amm_le_ge hs U U (div_pos hε0 hr_real_pos) hδ0 hs_ge').trans
    (measureReal_mono fun S hS ↦ (isSubspaceEmbedding_of_frobenius_gram_sub_le hU_ortho hε0.le hε1
      (by
        rw [Set.mem_ofPred_eq, show ε' * ‖U‖ * ‖U‖ = ε by
          rw [show ε' * ‖U‖ * ‖U‖ = ε' * ‖U‖ ^ 2 by ring, hU_frob]
          dsimp [ε']; field_simp [hr_real_pos.ne']] at hS
        exact hS)).mono hrange)

end SubspaceEmbedding

/-! ### 6. Concrete `Fin 2` non-vacuity and rank-1 collapse witnesses -/

section Witnesses

/-- Positive `Fin 2` non-vacuity witness: for `I₂ : Matrix (Fin 2) (Fin 2) ℝ` at `s = 64` and
`ε = 1 / 2`, CountSketch produces a `(1 / 2)`-subspace embedding of `range I₂` with probability at
least `1 / 2 > 0`. -/
theorem countSketch_subspaceEmbedding_witness_fin_two :
    0 < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (countSketchMatrixMeasure 64 2 (by decide)).real
        {S : Matrix (Fin 64) (Fin 2) ℝ |
          S.IsSubspaceEmbedding (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)
            (1 / 2)} := by
  refine ⟨by norm_num, ?_⟩
  have h := probReal_countSketch_subspaceEmbedding (m := 2) (d := 2) (s := 64) (by decide)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (ε := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Negative `Fin 2` rank-1 collapse witness (`s = 1`): for `I₂ : Matrix (Fin 2) (Fin 2) ℝ`,
every `1 × 2` realization has rank at most `1` and fails to be an `ε`-subspace embedding of
`range I₂` for all `ε : ℝ` (failure probability `1 > 0`), and the concrete all-zero-hash atom
`S₀ = countSketchMatrix (fun _ ↦ 0) (fun _ ↦ 1)` has `rank S₀ ≤ 1`, annihilates `(1, -1)`, and
carries mass at least `1 / 4 > 0`. -/
theorem countSketch_rankOne_collapse_witness_fin_two (ε : ℝ) :
    let h₀ : Fin 2 → Fin 1 := fun _ ↦ 0; let σ₀ : Fin 2 → ℝ := fun _ ↦ 1
    let S₀ : Matrix (Fin 1) (Fin 2) ℝ := countSketchMatrix h₀ σ₀
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    v₀ ≠ 0 ∧ S₀.toEuclideanLin v₀ = 0 ∧ S₀.rank ≤ 1 ∧
      ¬ S₀.IsSubspaceEmbedding (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) ε ∧
      (1 / 4 : ℝ) ≤ (countSketchMatrixMeasure 1 2 (by decide)).real {S₀} ∧
      (countSketchMatrixMeasure 1 2 (by decide)).real
        {S : Matrix (Fin 1) (Fin 2) ℝ | S.rank ≤ 1 ∧ ¬ S.IsSubspaceEmbedding
          (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) ε} = 1 := by
  intro h₀ σ₀ S₀ v₀
  have hv₀ : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrArg (fun v ↦ v.ofLp 0) h
  have hS₀v₀ : S₀.toEuclideanLin v₀ = 0 := by
    ext r; fin_cases r
    simp [S₀, h₀, σ₀, v₀, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hrank_le (S : Matrix (Fin 1) (Fin 2) ℝ) : S.rank ≤ 1 := by
    simpa only [Fintype.card_fin] using S.rank_le_card_height
  have hnot_emb (S : Matrix (Fin 1) (Fin 2) ℝ) : ¬ S.IsSubspaceEmbedding
      (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) ε := fun hS ↦ by
    let w : EuclideanSpace ℝ (Fin 2) :=
      if S 0 0 = 0 ∧ S 0 1 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![S 0 1, -(S 0 0)]
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      by_cases h00 : S 0 0 = 0 ∧ S 0 1 = 0
      · simpa [w, h00] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw0
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw0
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw0
        simp only [w, h00, ↓reduceIte, PiLp.zero_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0 h1
        exact h00 ⟨by linarith, h0⟩
    have hSw : S.toEuclideanLin w = 0 := by
      ext r; fin_cases r
      by_cases h00 : S 0 0 = 0 ∧ S 0 1 = 0 <;>
        simp [w, h00, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    exact hw_ne (hS.eq_zero_of_apply_eq_zero ⟨w, by simp [toEuclideanLin, toLpLin_one]⟩ hSw)
  have hsing : (1 / 4 : ℝ) ≤ (countSketchMatrixMeasure 1 2 (by decide)).real {S₀} := by
    have hprod_sing : (countSketchProdMeasure 1 2 (by decide)).real {(h₀, σ₀)} = (1 / 4 : ℝ) := by
      rw [measureReal_def, countSketchProdMeasure_def, ← Set.singleton_prod_singleton,
        Measure.prod_prod]
      have hh : countSketchHashMeasure 1 2 (by decide) {h₀} = 1 := by
        rw [countSketchHashMeasure_def, Measure.pi_singleton]
        have h1 (k : Fin 2) : uniformOn (Set.univ : Set (Fin 1)) {h₀ k} = 1 := by
          rw [uniformOn_univ, Measure.count_singleton]; norm_num
        simp [h1]
      have hσ : countSketchSignMeasure 2 {σ₀} = (2⁻¹ : ℝ≥0∞) * 2⁻¹ := by
        rw [countSketchSignMeasure_def, Measure.pi_singleton, Fin.prod_univ_two]
        simp [σ₀, one_div]
      rw [hh, hσ, one_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    rw [← hprod_sing, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [countSketchMatrixMeasure_def,
      Measure.map_apply measurable_countSketchMatrixOf (measurableSet_singleton S₀)]
    exact measure_mono fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω]; rfl
  refine ⟨hv₀, hS₀v₀, hrank_le S₀, hnot_emb S₀, hsing, ?_⟩
  rw [show {S : Matrix (Fin 1) (Fin 2) ℝ | S.rank ≤ 1 ∧
    ¬ S.IsSubspaceEmbedding (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) ε} =
    Set.univ from Set.ext fun S ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨hrank_le S, hnot_emb S⟩⟩,
    probReal_univ]

end Witnesses

end Matrix
