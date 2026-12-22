module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Matrix.Basic
import TauCeti.MeasureTheory.Measure.Matrix.CharpolyDiscriminant
import TauCeti.MeasureTheory.Measure.Matrix.Schur
import TauCeti.Probability.Distributions.MatrixNormal.Rank

/-!
# Subspace Sensing, Random Matrix Chains, Real Phase Retrieval, and ReLU Cone Concentration

Reusable random-matrix and geometric infrastructure for linear and phaseless sensing on
low-dimensional subspaces and finite unions of subspaces arising from ReLU generative networks.

## Main declarations

* **Random matrix chains**: `TauCeti.Probability.matrixChainProd`,
  `TauCeti.Probability.rank_matrixChainProd_le`, `TauCeti.Probability.matrixChainMeasure`,
  `TauCeti.Probability.ae_rank_mul_eq_min_scaledGaussianMatrix`,
  `TauCeti.Probability.ae_rank_matrixChainProd_eq_min`.
* **Deterministic impossibility**:
  `TauCeti.Probability.exists_ne_zero_mem_and_mulVec_eq_zero_of_lt_finrank`,
  `TauCeti.Probability.exists_phaseRetrieval_nonunique_of_finrank_eq_two`.
* **Almost-sure subspace injectivity & real phase retrieval**:
  `TauCeti.Probability.ae_injOn_mulVec_of_finrank_le`,
  `TauCeti.Probability.ae_phaseRetrieval_unique_of_finrank_lt`,
  `TauCeti.Probability.ae_phaseRetrieval_unique_of_finrank_eq_one_of_pos`,
  `TauCeti.Probability.ae_phaseRetrieval_unique_biUnion_of_finrank_lt`.
* **ReLU cone decomposition & active-support concentration**:
  `TauCeti.Probability.relu`, `TauCeti.Probability.reluVec`, `TauCeti.Probability.reluMask`,
  `TauCeti.Probability.reluVec_eq_reluMask_mulVec`, `TauCeti.Probability.reluNet`,
  `TauCeti.Probability.exists_finset_subspaces_reluNet`,
  `TauCeti.Probability.activeSupportCard`,
  `TauCeti.Probability.integral_activeSupportCard_pi_gaussianReal`,
  `TauCeti.Probability.measureReal_abs_activeSupportCard_div_sub_half_ge_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal

namespace TauCeti.Probability

/-! ### 1. Random matrix chains -/

section RandomMatrixChain

/-- Recursive product `W_{L-1} * ... * W_0` of a chain of `L` real matrices with layer dimensions
`dims 0, dims 1, ..., dims L`. -/
def matrixChainProd : {L : ℕ} → (dims : Fin (L + 1) → ℕ) →
    ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) →
    Matrix (Fin (dims (Fin.last L))) (Fin (dims 0)) ℝ
  | 0, dims, _ => (1 : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
  | _ + 1, dims, W =>
      W (Fin.last _) * matrixChainProd (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc)

/-- A length-`0` matrix chain product is the identity matrix. -/
@[simp] theorem matrixChainProd_zero (dims : Fin 1 → ℕ)
    (W : (l : Fin 0) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    matrixChainProd dims W = (1 : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) := by rfl

/-- Unfolding one layer of `matrixChainProd`. -/
@[simp] theorem matrixChainProd_succ {L : ℕ} (dims : Fin (L + 2) → ℕ)
    (W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    matrixChainProd dims W =
      W (Fin.last L) * matrixChainProd (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) := by rfl

/-- The rank of a matrix chain product is bounded above by every layer dimension `dims j`. -/
theorem rank_matrixChainProd_le : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) (j : Fin (L + 1)),
    (matrixChainProd dims W).rank ≤ dims j
  | 0, dims, W, j => by rw [Fin.eq_zero j, matrixChainProd_zero]; simp
  | L + 1, dims, W, j => by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [matrixChainProd_succ]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa using (W (Fin.last L)).rank_le_card_height)
    · rw [matrixChainProd_succ]
      exact (Matrix.rank_mul_le_right _ _).trans
        (rank_matrixChainProd_le (fun i ↦ dims i.castSucc) (fun l ↦ W l.castSucc) k)

/-- Product probability law of independent scaled Gaussian matrices along a layer chain. -/
def matrixChainMeasure {L : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) :
    Measure ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :=
  Measure.pi fun l ↦ scaledGaussianMatrix (dims l.succ) (dims l.castSucc) (σ l)

/-- Definitional unfolding of `matrixChainMeasure`. -/
theorem matrixChainMeasure_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) :
    matrixChainMeasure dims σ =
      Measure.pi fun l ↦ scaledGaussianMatrix (dims l.succ) (dims l.castSucc) (σ l) := by rfl

/-- Every `matrixChainMeasure` is a probability measure. -/
instance isProbabilityMeasure_matrixChainMeasure {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (σ : Fin L → ℝ) : IsProbabilityMeasure (matrixChainMeasure dims σ) := by
  rw [matrixChainMeasure_def]; infer_instance

private lemma measurable_matrix_mul {a b c : ℕ} :
    Measurable (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) := by
  change Measurable (Matrix.ofMeasurableEquiv (Fin a) (Fin c) ℝ ∘
    fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦
      fun i j ↦ ∑ k : Fin b, p.1 i k * p.2 k j)
  exact (Matrix.ofMeasurableEquiv (Fin a) (Fin c) ℝ).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum Finset.univ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd))

private lemma measurable_matrixChainProd : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ),
    Measurable (matrixChainProd (L := L) dims)
  | 0, _ => measurable_const
  | L + 1, dims => by
    change Measurable ((fun p : Matrix (Fin (dims (Fin.last L).succ))
        (Fin (dims (Fin.last L).castSucc)) ℝ ×
        Matrix (Fin (dims (Fin.last L).castSucc)) (Fin (dims 0)) ℝ ↦ p.1 * p.2) ∘
      fun W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ ↦
        (W (Fin.last L), matrixChainProd (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc)))
    exact measurable_matrix_mul.comp <| (measurable_pi_apply (Fin.last L)).prodMk <|
      (measurable_matrixChainProd (fun j ↦ dims j.castSucc)).comp
        (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc)

private lemma scaledGaussianMatrix_absolutelyContinuous_volume {m n : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    scaledGaussianMatrix m n σ ≪ volume := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure,
    matrixNormalMeasure_eq_withDensity 0
      (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) Matrix.PosDef.one]
  exact withDensity_absolutelyContinuous volume _

/-- Left multiplication of any fixed real matrix `P` by a nondegenerate scaled Gaussian matrix
`M ~ scaledGaussianMatrix m k σ` has rank `min m P.rank` almost surely. -/
theorem ae_rank_mul_eq_min_scaledGaussianMatrix {m k p : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (P : Matrix (Fin k) (Fin p) ℝ) :
    ∀ᵐ M ∂scaledGaussianMatrix m k σ, (M * P).rank = min m P.rank := by
  obtain ⟨L, R, hfac⟩ := P.exists_eq_mul_fin_rank
  have hL : L.rank = Fintype.card (Fin P.rank) := Matrix.rank_left_factor_eq (by simp) hfac
  have hR : R.rank = Fintype.card (Fin P.rank) :=
    le_antisymm (by simpa using R.rank_le_card_height)
      ((by rw [← hfac, Fintype.card_fin] : Fintype.card (Fin P.rank) = (L * R).rank).trans_le
        (Matrix.rank_mul_le_right L R))
  have hLL : (Lᵀ * L).PosDef := by
    simpa [Matrix.mul_one] using
      ((Matrix.PosDef.one.mul_mul_transpose_same_iff_rank_eq_card Lᵀ).2
        (by simpa [Matrix.rank_transpose] using hL))
  have hU : ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  have hmap : (scaledGaussianMatrix m k σ).map (fun M ↦ M * L) =
      matrixNormalMeasure 0 ((σ ^ 2) • 1) (Lᵀ * L) := by
    rw [scaledGaussianMatrix_eq_matrixNormalMeasure,
      show (fun M : Matrix (Fin m) (Fin k) ℝ ↦ M * L) =
        fun M ↦ (1 : Matrix (Fin m) (Fin m) ℝ) * M * L + 0 by funext M; simp,
      map_mul_mul_add_matrixNormalMeasure 0 hU.posSemidef Matrix.PosSemidef.one 1 L 0]
    simp
  have hmul : ∀ᵐ M ∂scaledGaussianMatrix m k σ, (M * L).rank = min m P.rank := by
    have hmeas : Measurable (fun M : Matrix (Fin m) (Fin k) ℝ ↦ M * L) :=
      (continuous_id.matrix_mul continuous_const).measurable
    refine (ae_map_iff hmeas.aemeasurable (Matrix.measurableSet_setOfPred_rank_eq _)).1 ?_
    rw [hmap]
    simpa only [Fintype.card_fin] using ae_rank_eq_min_matrixNormalMeasure_of_posDef 0 hU hLL
  filter_upwards [hmul] with M hM
  conv_lhs => rw [hfac]
  rw [← Matrix.mul_assoc, ← Matrix.rank_transpose, Matrix.transpose_mul,
    Matrix.rank_mul_eq_right_of_rank_eq_card Rᵀ (M * L)ᵀ
      (by simpa [Matrix.rank_transpose] using hR), Matrix.rank_transpose, hM]

private lemma inf'_fin_succ {L : ℕ} (dims : Fin (L + 2) → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty dims =
      min (dims (Fin.last (L + 1)))
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (L + 1) ↦ dims j.castSucc) :=
  le_antisymm
    (le_min (Finset.inf'_le _ (Finset.mem_univ _))
      (Finset.le_inf' _ _ fun _ _ ↦ Finset.inf'_le _ (Finset.mem_univ _)))
    (Finset.le_inf' _ _ fun j _ ↦ Fin.lastCases (min_le_left _ _)
      (fun k ↦ (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))) j)

private lemma measurePreserving_snoc_pi {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : (l : Fin (L + 1)) → Measure (α l))
    [∀ l, IsProbabilityMeasure (μ l)] :
    MeasurePreserving
      (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦ Fin.snoc p.1 p.2)
      ((Measure.pi fun l : Fin L ↦ μ l.castSucc).prod (μ (Fin.last L))) (Measure.pi μ) := by
  let ψ : ((l : Fin L) → α l.castSucc) × α (Fin.last L) → ((l : Fin (L + 1)) → α l) :=
    fun p ↦ Fin.snoc p.1 p.2
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun l ↦ Fin.lastCases
    (by simpa [ψ] using measurable_snd)
    (fun k ↦ by
      have h : (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦ ψ p k.castSucc) =
          (fun f ↦ f k) ∘ Prod.fst := funext fun p ↦ by simp [ψ]
      rw [h]; exact (measurable_pi_apply k).comp measurable_fst) l
  refine ⟨hψ, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : ψ ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun l : Fin L ↦ s l.castSucc) ×ˢ s (Fin.last L) := by
    ext ⟨f, x⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ψ]
    exact ⟨fun h ↦ ⟨fun l ↦ by simpa using h l.castSucc, by simpa using h (Fin.last L)⟩,
      fun ⟨hf, hx⟩ l ↦ Fin.lastCases (by simpa using hx) (fun k ↦ by simpa using hf k) l⟩
  rw [Measure.map_apply hψ (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_castSucc]

/-- **Almost-sure bottleneck rank of a random Gaussian matrix chain.** If every scale `σ l` is
nonzero, then the product of `L` independent scaled Gaussian matrices has rank equal to the minimum
layer dimension almost surely. -/
theorem ae_rank_matrixChainProd_eq_min : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ),
    (∀ l, σ l ≠ 0) →
    ∀ᵐ W ∂matrixChainMeasure dims σ,
      (matrixChainProd dims W).rank = Finset.univ.inf' Finset.univ_nonempty dims
  | 0, dims, _, _ => ae_of_all _ fun _ ↦ by
    rw [matrixChainProd_zero, Matrix.rank_one, Fintype.card_fin]
    exact (le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun j _ ↦ by rw [Fin.eq_zero j])).symm
  | L + 1, dims, σ, hσ => by
    let μl : (l : Fin (L + 1)) → Measure (Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :=
      fun l ↦ scaledGaussianMatrix (dims l.succ) (dims l.castSucc) (σ l)
    let dims' : Fin (L + 1) → ℕ := fun j ↦ dims j.castSucc
    have hmp := measurePreserving_snoc_pi μl
    let S : Set ((l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :=
      {W | (matrixChainProd dims W).rank = Finset.univ.inf' Finset.univ_nonempty dims}
    have hmeas : MeasurableSet S :=
      (measurable_matrixChainProd dims) (Matrix.measurableSet_setOfPred_rank_eq _)
    have hprod_S :
        ∀ᵐ p ∂(Measure.pi fun l : Fin L ↦ μl l.castSucc).prod (μl (Fin.last L)),
          Fin.snoc p.1 p.2 ∈ S := by
      rw [Measure.ae_prod_iff_ae_ae (hmp.measurable hmeas)]
      filter_upwards [ae_rank_matrixChainProd_eq_min dims' (fun l ↦ σ l.castSucc)
          (fun l ↦ hσ l.castSucc)] with W' hW'
      filter_upwards [ae_rank_mul_eq_min_scaledGaussianMatrix (hσ (Fin.last L))
          (matrixChainProd dims' W')] with M hM
      change (matrixChainProd dims (Fin.snoc W' M)).rank =
        Finset.univ.inf' Finset.univ_nonempty dims
      have hchain : matrixChainProd dims (Fin.snoc W' M) = M * matrixChainProd dims' W' := by
        rw [matrixChainProd_succ]; simp [dims']
      rw [hchain]
      exact hM.trans (by rw [hW', inf'_fin_succ]; rfl)
    rw [matrixChainMeasure_def, ← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable hmeas).2 hprod_S

end RandomMatrixChain

/-! ### 2. Deterministic subspace sensing impossibility and `n = r = 2` counterexample -/

section DeterministicImpossibility

/-- **Linear subspace sensing impossibility.** If the number of linear measurements `n` is strictly
smaller than `finrank ℝ V`, then `A.mulVec` has a nonzero kernel vector in `V`. -/
theorem exists_ne_zero_mem_and_mulVec_eq_zero_of_lt_finrank {n d : ℕ}
    (V : Submodule ℝ (Fin d → ℝ)) (A : Matrix (Fin n) (Fin d) ℝ)
    (hlt : n < Module.finrank ℝ V) :
    ∃ v ∈ V, v ≠ 0 ∧ A.mulVec v = 0 := by
  let f : V →ₗ[ℝ] (Fin n → ℝ) := A.mulVecLin.domRestrict V
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ n :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have hV : Module.finrank ℝ V ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le V
    omega
  obtain ⟨w, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  exact ⟨w.val.val, w.val.property, fun h ↦ hw_ne (Subtype.ext (Subtype.ext h)), w.property⟩

/-- **Sharp `n = r = 2` counterexample for real phase retrieval.** For any invertible `2 × 2` real
matrix `A` and any signal `x₀ ∈ ℝ²` with both measurements nonzero, flipping the sign of the second
measurement yields a signal `x ∉ {x₀, -x₀}` with identical phaseless measurements. -/
theorem exists_phaseRetrieval_nonunique_of_finrank_eq_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det ≠ 0) (x₀ : Fin 2 → ℝ) (hx₀ : A.mulVec x₀ 0 ≠ 0 ∧ A.mulVec x₀ 1 ≠ 0) :
    ∃ x : Fin 2 → ℝ, x ≠ x₀ ∧ x ≠ -x₀ ∧ ∀ i, |A.mulVec x i| = |A.mulVec x₀ i| := by
  let y : Fin 2 → ℝ := ![A.mulVec x₀ 0, -A.mulVec x₀ 1]
  let x : Fin 2 → ℝ := A⁻¹.mulVec y
  have hAx : A.mulVec x = y := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine ⟨x, fun heq ↦ ?_, fun heq ↦ ?_, fun i ↦ ?_⟩
  · have h1 : y 1 = A.mulVec x₀ 1 := by rw [← hAx, heq]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact hx₀.2 (by linarith)
  · have h0 : y 0 = -A.mulVec x₀ 0 := by
      rw [← hAx, heq, Matrix.mulVec_neg, Pi.neg_apply]
    simp only [y, Matrix.cons_val_zero] at h0
    exact hx₀.1 (by linarith)
  · rw [hAx]; fin_cases i <;> simp [y]

end DeterministicImpossibility

/-! ### 3. Almost-sure subspace injectivity and sharp fixed-signal real phase retrieval -/

section SubspaceSensing

/-- **Almost-sure linear injectivity on a subspace.** If `finrank ℝ V ≤ n` and `σ ≠ 0`, then
`A.mulVec` is injective on `V` for `scaledGaussianMatrix n d σ`-almost every `A`. -/
theorem ae_injOn_mulVec_of_finrank_le {n d : ℕ} (V : Submodule ℝ (Fin d → ℝ))
    (hle : Module.finrank ℝ V ≤ n) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ A ∂scaledGaussianMatrix n d σ, Set.InjOn A.mulVec (V : Set (Fin d → ℝ)) := by
  let b := Module.finBasis ℝ V
  let B : Matrix (Fin d) (Fin (Module.finrank ℝ V)) ℝ := Matrix.of fun i j ↦ (b j : Fin d → ℝ) i
  have hB_mulVec (c : Fin (Module.finrank ℝ V) → ℝ) :
      B.mulVec c = ∑ j, c j • (b j : Fin d → ℝ) := by
    ext i; simp [B, Matrix.mulVec, dotProduct, mul_comm]
  have hB_inj : Function.Injective B.mulVec := fun c₁ c₂ h ↦ by
    have h' : (∑ j, (c₁ j - c₂ j) • b j : V) = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp only [sub_smul, Submodule.coe_sub, Submodule.coe_smul_of_tower, Finset.sum_sub_distrib,
        sub_eq_zero]
      rw [← hB_mulVec, ← hB_mulVec, h]
    ext j; have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ c₁ j - c₂ j) h' j
    linarith
  have hB_rank : B.rank = Module.finrank ℝ V := by
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective B).2 hB_inj
  filter_upwards [ae_rank_mul_eq_min_scaledGaussianMatrix hσ B] with A hA x hx y hy hxy
  have hAB_inj : Function.Injective (A * B).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (A * B)).1
      (by rw [hA, hB_rank, min_eq_right hle, Fintype.card_fin])
  have hrep (v) (hv : v ∈ V) : B.mulVec (b.equivFun ⟨v, hv⟩) = v := by
    rw [hB_mulVec]
    have hsum := congrArg Subtype.val (b.sum_equivFun ⟨v, hv⟩); rwa [Submodule.coe_sum] at hsum
  have hceq : b.equivFun ⟨x, hx⟩ = b.equivFun ⟨y, hy⟩ := hAB_inj <| by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrep x hx, hrep y hy, hxy]
  exact congrArg Subtype.val (b.equivFun.injective hceq)

private lemma ae_eval_ne_zero_scaledGaussianMatrix {n d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (P : MvPolynomial (Σ _ : Fin n, Fin d) ℝ)
    (hnonzero : ∃ A₀ : Matrix (Fin n) (Fin d) ℝ, MvPolynomial.eval (Sigma.uncurry A₀) P ≠ 0) :
    ∀ᵐ A ∂scaledGaussianMatrix n d σ, MvPolynomial.eval (Sigma.uncurry A) P ≠ 0 := by
  obtain ⟨A₀, hA₀⟩ := hnonzero
  have hnull := compl_mem_ae_iff.mpr (P.volume_setOfPred_eval_eq_zero fun h ↦ hA₀ (by simp [h]))
  have hcurry := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin n ↦ fun _ : Fin d ↦ (volume : Measure ℝ))).symm.quasiMeasurePreserving.ae hnull
  have hmat := ((Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin d) ℝ).symm
    (Matrix.ofMeasurableEquiv (Fin n) (Fin d) ℝ)).quasiMeasurePreserving.ae
      (hcurry.mono fun f hf ↦ by simpa only [MeasurableEquiv.coe_piCurry_symm] using hf)
  exact (scaledGaussianMatrix_absolutelyContinuous_volume hσ).ae_le hmat

private lemma exists_matrix_mulVec_eq_of_linearIndependent {n d k : ℕ}
    {v : Fin k → (Fin d → ℝ)} (hv : LinearIndependent ℝ v) (w : Fin k → (Fin n → ℝ)) :
    ∃ A : Matrix (Fin n) (Fin d) ℝ, ∀ j, A.mulVec (v j) = w j := by
  let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range v)
  let bW : Module.Basis (Fin k) ℝ W := Module.Basis.span hv
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let proj : (Fin d → ℝ) →ₗ[ℝ] W :=
    (LinearMap.fst ℝ W W').comp (Submodule.prodEquivOfIsCompl W W' hcompl).symm.toLinearMap
  refine ⟨LinearMap.toMatrix' ((bW.constr ℝ w).comp proj), fun j ↦ ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  have hmem : v j ∈ W := Submodule.subset_span ⟨j, rfl⟩
  have hproj : proj (v j) = ⟨v j, hmem⟩ := by
    change ((Submodule.prodEquivOfIsCompl W W' hcompl).symm (⟨v j, hmem⟩ : W)).1 = ⟨v j, hmem⟩
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  have hbW : bW j = ⟨v j, hmem⟩ := Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hv j))
  rw [hproj, ← hbW, Module.Basis.constr_basis]

private lemma ae_not_exists_mem_mulVec_eq_sign_mul {n d r : ℕ}
    {V : Submodule ℝ (Fin d → ℝ)} (hr : Module.finrank ℝ V = r) (hrn : r + 1 ≤ n)
    (x₀ : Fin d → ℝ) (hx₀ : x₀ ≠ 0) {σ : ℝ} (hσ : σ ≠ 0)
    (s : Fin n → Bool) (hs_true : ∃ i₀, s i₀ = true) (hs_false : ∃ i₁, s i₁ = false) :
    ∀ᵐ A ∂scaledGaussianMatrix n d σ,
      ¬ ∃ x ∈ V, ∀ i, A.mulVec x i = (if s i then (1 : ℝ) else -1) * A.mulVec x₀ i := by
  classical
  let ε : Fin n → ℝ := fun i ↦ if s i then 1 else -1
  have hε_ne (i : Fin n) : ε i ≠ 0 := by cases hs : s i <;> simp [ε, hs]
  have hdet_reduce : ∀ (v : Fin r → (Fin d → ℝ))
      (hv_span : ∀ x ∈ V, ∃ c : Fin r → ℝ, x = ∑ j, c j • v j) (I : Fin (r + 1) ↪ Fin n)
      (A₀ : Matrix (Fin n) (Fin d) ℝ)
      (hA₀ : (Matrix.of fun a (k : Fin (r + 1)) ↦
        Fin.lastCases (motive := fun _ ↦ ℝ) (ε (I a) * A₀.mulVec x₀ (I a))
          (fun j ↦ A₀.mulVec (v j) (I a)) k).det ≠ 0),
      ∀ᵐ A ∂scaledGaussianMatrix n d σ,
        ¬ ∃ x ∈ V, ∀ i, A.mulVec x i = ε i * A.mulVec x₀ i := by
    intro v hv_span I A₀ hA₀
    let P : MvPolynomial (Σ _ : Fin n, Fin d) ℝ :=
      (Matrix.of fun a (k : Fin (r + 1)) ↦
        Fin.lastCases (motive := fun _ ↦ MvPolynomial (Σ _ : Fin n, Fin d) ℝ)
          (∑ l : Fin d, MvPolynomial.C (ε (I a) * x₀ l) * MvPolynomial.X ⟨I a, l⟩)
          (fun j ↦ ∑ l : Fin d, MvPolynomial.C (v j l) * MvPolynomial.X ⟨I a, l⟩) k).det
    have heval (A : Matrix (Fin n) (Fin d) ℝ) :
        MvPolynomial.eval (Sigma.uncurry A) P =
          (Matrix.of fun a (k : Fin (r + 1)) ↦
            Fin.lastCases (motive := fun _ ↦ ℝ) (ε (I a) * A.mulVec x₀ (I a))
              (fun j ↦ A.mulVec (v j) (I a)) k).det := by
      rw [RingHom.map_det]; congr 1; ext a k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k <;>
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Sigma.uncurry, Matrix.mulVec, dotProduct, Finset.mul_sum] <;>
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    filter_upwards [ae_eval_ne_zero_scaledGaussianMatrix hσ P ⟨A₀, by rw [heval]; exact hA₀⟩]
      with A hA
    rintro ⟨x, hxV, hx_eq⟩
    obtain ⟨c, rfl⟩ := hv_span x hxV
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun a k ↦
      Fin.lastCases (motive := fun _ ↦ ℝ) (ε (I a) * A.mulVec x₀ (I a))
        (fun j ↦ A.mulVec (v j) (I a)) k
    let cExt : Fin (r + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) c (-1 : ℝ)
    have hM_zero : M.mulVec cExt = 0 := by
      ext a
      have hlin : ∑ j : Fin r, A.mulVec (v j) (I a) * c j =
          A.mulVec (∑ j : Fin r, c j • v j) (I a) := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hcalc : (M.mulVec cExt) a =
          (∑ j : Fin r, A.mulVec (v j) (I a) * c j) + ε (I a) * A.mulVec x₀ (I a) * (-1) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp [M, cExt]
      rw [hcalc, hlin, hx_eq (I a), Pi.zero_apply]; ring
    exact hA <| by
      rw [heval]
      exact Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨cExt, fun h ↦ by simpa [cExt] using congrFun h (Fin.last r), hM_zero⟩
  by_cases hx₀V : x₀ ∈ V
  · -- Case `x₀ ∈ V`: extend `x₀` to a basis of `V` and permute `Fin n` so `I 0 = i₀, I last = i₁`.
    obtain ⟨i₀, hi₀⟩ := hs_true
    obtain ⟨i₁, hi₁⟩ := hs_false
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by rw [h, hi₁] at hi₀; cases hi₀
    have hr_pos : 1 ≤ r := by
      have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨x₀, hx₀V⟩, fun h ↦ hx₀ (congrArg Subtype.val h)⟩
      omega
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    let L₀ : Submodule ℝ V := ℝ ∙ (⟨x₀, hx₀V⟩ : V)
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl L₀
    have hfinU : Module.finrank ℝ U = r' := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₀ U
      have hfinL₀ : Module.finrank ℝ L₀ = 1 :=
        finrank_span_singleton (fun h ↦ hx₀ (congrArg Subtype.val h))
      rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinL₀, hr] at hsum
      omega
    let bU : Module.Basis (Fin r') ℝ U := (Module.finBasis ℝ U).reindex (finCongr hfinU)
    let v : Fin (r' + 1) → (Fin d → ℝ) := Fin.cons x₀ (fun j ↦ ((bU j : V) : Fin d → ℝ))
    have hv_span : ∀ x ∈ V, ∃ c : Fin (r' + 1) → ℝ, x = ∑ j, c j • v j := fun x hxV ↦ by
      obtain ⟨_, huL₀, w, hwU, huw⟩ := Submodule.mem_sup.mp (show (⟨x, hxV⟩ : V) ∈ L₀ ⊔ U by
        rw [hU.sup_eq_top]; trivial)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp huL₀
      refine ⟨Fin.cons a (bU.equivFun ⟨w, hwU⟩), ?_⟩
      have hw_eq := congrArg Subtype.val (bU.sum_equivFun ⟨w, hwU⟩)
      rw [Submodule.coe_sum] at hw_eq
      have hval : a • x₀ + (w : Fin d → ℝ) = x := by
        simpa [Submodule.coe_add, Submodule.coe_smul_of_tower] using congrArg Subtype.val huw
      rw [Fin.sum_univ_succ]; simp only [v, Fin.cons_zero, Fin.cons_succ]; rw [← hval]
      congr 1; exact (congrArg Subtype.val hw_eq).symm.trans (by simp)
    have hv_li : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have hsumV : (g 0 • (⟨x₀, hx₀V⟩ : V)) + ∑ j : Fin r', g j.succ • (bU j : V) = 0 :=
        Subtype.ext (by simpa [v, Fin.sum_univ_succ] using hg)
      have h1 : g 0 • (⟨x₀, hx₀V⟩ : V) = 0 :=
        (Submodule.mem_bot ℝ).mp <| Submodule.disjoint_def.mp hU.disjoint _
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
          (eq_neg_of_add_eq_zero_left hsumV ▸
            U.neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bU j).property))
      have h2 : ∑ j : Fin r', g j.succ • (bU j : V) = 0 := by rwa [h1, zero_add] at hsumV
      exact fun j ↦ Fin.cases ((smul_eq_zero.mp (congrArg Subtype.val h1)).resolve_right hx₀)
        (fun k ↦ Fintype.linearIndependent_iff.mp bU.linearIndependent (fun j ↦ g j.succ)
          (Subtype.ext (by simpa using h2)) k) j
    let p₀ : Fin n := Fin.castLE hrn 0
    let p₁ : Fin n := Fin.castLE hrn (Fin.last (r' + 1))
    have hp₀₁ : p₀ ≠ p₁ := fun e ↦ by have := congrArg Fin.val e; simp [p₀, p₁] at this
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap p₀ i₀
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ p₁) i₁
    let I : Fin (r' + 2) ↪ Fin n := (Fin.castLEEmb hrn).trans (σ₁.trans σ₂).toEmbedding
    have hσ₁p₁ : σ₁ p₁ ≠ i₀ := fun h ↦ hp₀₁ (σ₁.injective (by simpa [σ₁] using h.symm))
    have hI0 : I 0 = i₀ := by
      simp only [I, Function.Embedding.trans_apply, Fin.castLEEmb_apply, Equiv.coe_toEmbedding,
        Equiv.trans_apply, show Fin.castLE hrn 0 = p₀ from rfl, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hσ₁p₁.symm hi₀₁
    have hIlast : I (Fin.last (r' + 1)) = i₁ := by simp [I, p₁, σ₂]
    let w : Fin (r' + 1) → (Fin n → ℝ) :=
      Fin.cons (Pi.single i₀ 1 + Pi.single i₁ 1) (fun j ↦ Pi.single (I j.succ.castSucc) 1)
    obtain ⟨A₀, hA₀_map⟩ := exists_matrix_mulVec_eq_of_linearIndependent hv_li w
    refine hdet_reduce v hv_span I A₀ fun hdet0 ↦ ?_
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hrow (a : Fin (r' + 2)) :
        (∑ j : Fin (r' + 1), w j (I a) * c j.castSucc) +
          ε (I a) * w 0 (I a) * c (Fin.last (r' + 1)) = 0 := by
      have ha := congrFun hc0 a
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply] at ha
      have h0 : A₀.mulVec x₀ (I a) = w 0 (I a) := by simpa [v] using congrFun (hA₀_map 0) (I a)
      simpa only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, hA₀_map, h0] using ha
    have hrow0 : c 0 + c (Fin.last (r' + 1)) = 0 := by
      have h := hrow 0; rw [Fin.sum_univ_succ] at h
      have hm : ∑ j : Fin r', w j.succ (I 0) * c j.succ.castSucc = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [w, Fin.ext_iff]
      rw [hm, add_zero, hI0] at h; simp [w, hi₀₁, ε, hi₀] at h; linarith
    have hrowL : c 0 - c (Fin.last (r' + 1)) = 0 := by
      have h := hrow (Fin.last (r' + 1)); rw [Fin.sum_univ_succ] at h
      have hm : ∑ j : Fin r', w j.succ (I (Fin.last (r' + 1))) * c j.succ.castSucc = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [w, Fin.ext_iff, Nat.ne_of_lt j.isLt]
      rw [hm, add_zero, hIlast] at h; simp [w, hi₀₁.symm, ε, hi₁] at h; linarith
    refine hc_ne <| funext fun k ↦ ?_; simp only [Pi.zero_apply]
    refine Fin.lastCases (by linarith) (fun k' ↦
      Fin.cases (by rw [Fin.castSucc_zero]; linarith) (fun j ↦ ?_) k') k
    have h := hrow j.succ.castSucc; rw [Fin.sum_univ_succ] at h
    have h0ne : I j.castSucc.succ ≠ i₀ := by
      rw [← hI0]; intro e; have := congrArg Fin.val (I.injective e); simp at this
    have h1ne : I j.castSucc.succ ≠ i₁ := by
      rw [← hIlast]; intro e; have := congrArg Fin.val (I.injective e); simp at this; omega
    have hsum : ∑ l : Fin r', w l.succ (I j.succ.castSucc) * c l.succ.castSucc =
        c j.succ.castSucc := by
      rw [Finset.sum_eq_single j]
      · simp [w]
      · intro l _ hlj; simp [w, hlj.symm]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hsum] at h; simpa [w, h0ne, h1ne] using h
  · -- Case `x₀ ∉ V`: `v 0, ..., v (r-1), x₀` are linearly independent; map them to `e_{I k}`.
    let bV : Module.Basis (Fin r) ℝ V := (Module.finBasis ℝ V).reindex (finCongr hr)
    let v : Fin r → (Fin d → ℝ) := fun j ↦ (bV j : Fin d → ℝ)
    have hv_span : ∀ x ∈ V, ∃ c : Fin r → ℝ, x = ∑ j, c j • v j := fun x hxV ↦
      ⟨bV.equivFun ⟨x, hxV⟩, by
        have h := congrArg Subtype.val (bV.sum_equivFun ⟨x, hxV⟩)
        rw [Submodule.coe_sum] at h; exact h.symm⟩
    let vExt : Fin (r + 1) → (Fin d → ℝ) := Fin.snoc v x₀
    have hvExt_li : LinearIndependent ℝ vExt := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      rw [Fin.sum_univ_castSucc] at hg; simp only [vExt, Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hlast : g (Fin.last r) = 0 := by
        by_contra hne
        have hmem : g (Fin.last r) • x₀ ∈ V := eq_neg_of_add_eq_zero_right hg ▸
          V.neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bV j).property)
        exact hx₀V (by simpa [hne] using V.smul_mem (g (Fin.last r))⁻¹ hmem)
      rw [hlast, zero_smul, add_zero] at hg
      exact fun k ↦ Fin.lastCases hlast (fun j ↦ Fintype.linearIndependent_iff.mp
        bV.linearIndependent (fun j ↦ g j.castSucc) (Subtype.ext (by simpa [v] using hg)) j) k
    let I : Fin (r + 1) ↪ Fin n := Fin.castLEEmb hrn
    obtain ⟨A₀, hA₀_map⟩ := exists_matrix_mulVec_eq_of_linearIndependent hvExt_li
      (fun k ↦ Pi.single (M := fun _ ↦ ℝ) (I k) (1 : ℝ))
    refine hdet_reduce v hv_span I A₀ ?_
    let dDiag : Fin (r + 1) → ℝ := Fin.snoc (fun _ : Fin r ↦ (1 : ℝ)) (ε (I (Fin.last r)))
    have hmat_eq : (Matrix.of fun a (k : Fin (r + 1)) ↦
        Fin.lastCases (motive := fun _ ↦ ℝ) (ε (I a) * A₀.mulVec x₀ (I a))
          (fun j ↦ A₀.mulVec (v j) (I a)) k) = Matrix.diagonal dDiag := by
      ext a k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hx : A₀.mulVec x₀ (I a) = Pi.single (M := fun _ ↦ ℝ) (I (Fin.last r)) 1 (I a) := by
          simpa [vExt] using congrFun (hA₀_map (Fin.last r)) (I a)
        by_cases h : a = Fin.last r
        · subst h; simp [Matrix.diagonal, dDiag, hx]
        · simp [Matrix.diagonal, h, hx]
      · have hv : A₀.mulVec (v j) (I a) = Pi.single (M := fun _ ↦ ℝ) (I j.castSucc) 1 (I a) := by
          simpa [vExt] using congrFun (hA₀_map j.castSucc) (I a)
        by_cases h : a = j.castSucc
        · subst h; simp [Matrix.diagonal, dDiag, hv]
        · simp [Matrix.diagonal, h, hv]
    rw [hmat_eq, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
      Fin.lastCases (by simpa [dDiag] using hε_ne _) (fun j ↦ by simp [dDiag]) k

/-- **Sharp fixed-signal real phase retrieval uniqueness on a subspace.** If `finrank ℝ V < n`,
`x₀ : Fin d → ℝ` is fixed, and `σ ≠ 0`, then for `scaledGaussianMatrix n d σ`-almost every `A`,
every `x ∈ V` with `|A x| = |A x₀|` satisfies `x = x₀` or `x = -x₀`. -/
theorem ae_phaseRetrieval_unique_of_finrank_lt {n d : ℕ} (V : Submodule ℝ (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (hlt : Module.finrank ℝ V < n) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ A ∂scaledGaussianMatrix n d σ,
      ∀ x ∈ V, (∀ i, |A.mulVec x i| = |A.mulVec x₀ i|) → x = x₀ ∨ x = -x₀ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    filter_upwards [ae_injOn_mulVec_of_finrank_le V hlt.le hσ] with A hA x hx hmag
    exact Or.inl (hA hx V.zero_mem (funext fun i ↦ by simpa using hmag i))
  · let V' : Submodule ℝ (Fin d → ℝ) := V ⊔ (ℝ ∙ x₀)
    have hV'_le : Module.finrank ℝ V' ≤ n := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ x₀)
      have h2 : Module.finrank ℝ (ℝ ∙ x₀) = 1 := finrank_span_singleton hx₀
      dsimp only [V']; omega
    let nonConst : Finset (Fin n → Bool) :=
      Finset.univ.filter fun s ↦ (∃ i₀, s i₀ = true) ∧ (∃ i₁, s i₁ = false)
    have hbad : ∀ᵐ A ∂scaledGaussianMatrix n d σ, ∀ s ∈ nonConst,
        ¬ ∃ x ∈ V, ∀ i, A.mulVec x i = (if s i then (1 : ℝ) else -1) * A.mulVec x₀ i := by
      rw [Filter.eventually_all_finset]
      exact fun s hs ↦ have hs' := (Finset.mem_filter.mp hs).2
        ae_not_exists_mem_mulVec_eq_sign_mul rfl hlt x₀ hx₀ hσ s hs'.1 hs'.2
    filter_upwards [ae_injOn_mulVec_of_finrank_le V' hV'_le hσ, hbad] with A hA_inj hA_bad x hxV
      hmag
    let s : Fin n → Bool := fun i ↦ decide (A.mulVec x i = A.mulVec x₀ i)
    have hs_eq (i : Fin n) : A.mulVec x i = (if s i then (1 : ℝ) else -1) * A.mulVec x₀ i := by
      rcases abs_eq_abs.mp (hmag i) with h | h
      · simp [s, h]
      · by_cases heq : A.mulVec x i = A.mulVec x₀ i <;> simp [s, heq, h]
    by_cases ht : ∀ i, s i = true
    · exact Or.inl <| hA_inj (Submodule.mem_sup_left hxV)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀))
        (funext fun i ↦ by simpa [ht i] using hs_eq i)
    · by_cases hf : ∀ i, s i = false
      · exact Or.inr <| hA_inj (Submodule.mem_sup_left hxV)
          (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.mem_span_singleton_self x₀)))
          (funext fun i ↦ by simp [Matrix.mulVec_neg, hf i, hs_eq i])
      · exfalso; push Not at ht hf; obtain ⟨i₁, hi₁⟩ := ht; obtain ⟨i₀, hi₀⟩ := hf
        exact hA_bad s (Finset.mem_filter.mpr ⟨Finset.mem_univ s,
          ⟨i₀, Bool.eq_true_of_not_eq_false hi₀⟩, ⟨i₁, Bool.eq_false_of_not_eq_true hi₁⟩⟩)
          ⟨x, hxV, hs_eq⟩

/-- **Sharp `r = 1, n ≥ 1` real phase retrieval uniqueness.** On a 1-dimensional subspace containing
`x₀`, a single nondegenerate Gaussian measurement suffices to determine `x₀` up to global sign. -/
theorem ae_phaseRetrieval_unique_of_finrank_eq_one_of_pos {n d : ℕ}
    (V : Submodule ℝ (Fin d → ℝ)) (hV : Module.finrank ℝ V = 1) (hn : 1 ≤ n)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ V) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ A ∂scaledGaussianMatrix n d σ,
      ∀ x ∈ V, (∀ i, |A.mulVec x i| = |A.mulVec x₀ i|) → x = x₀ ∨ x = -x₀ := by
  filter_upwards [ae_injOn_mulVec_of_finrank_le V (hV ▸ hn) hσ] with A hA x hx hmag
  by_cases hz : x₀ = 0
  · subst hz; exact Or.inl (hA hx V.zero_mem (funext fun i ↦ by simpa using hmag i))
  · have hspan : ℝ ∙ x₀ = V := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀))
      (by rw [finrank_span_singleton hz, hV])
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx)
    obtain ⟨i, hi⟩ : ∃ i, A.mulVec x₀ i ≠ 0 :=
      Function.ne_iff.mp fun h0 ↦ hz (hA hx₀ V.zero_mem (by rw [h0, Matrix.mulVec_zero]; rfl))
    have hci := hmag i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul] at hci
    have hc1 : |c| = 1 :=
      mul_right_cancel₀ (abs_ne_zero.mpr hi) (by simpa only [one_mul] using hci)
    rcases eq_or_eq_neg_of_abs_eq hc1 with rfl | rfl
    · exact Or.inl (one_smul ℝ x₀)
    · exact Or.inr (neg_one_smul ℝ x₀)

/-- **Finite-union real phase retrieval uniqueness.** If `S` is a finite collection of subspaces
each of dimension strictly less than `n`, then almost every nondegenerate scaled Gaussian `n × d`
matrix identifies any fixed `x₀` up to global sign across `⋃ V ∈ S, V`. -/
theorem ae_phaseRetrieval_unique_biUnion_of_finrank_lt {n d : ℕ}
    (S : Finset (Submodule ℝ (Fin d → ℝ))) (hlt : ∀ V ∈ S, Module.finrank ℝ V < n)
    (x₀ : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ A ∂scaledGaussianMatrix n d σ,
      ∀ V ∈ S, ∀ x ∈ V, (∀ i, |A.mulVec x i| = |A.mulVec x₀ i|) → x = x₀ ∨ x = -x₀ := by
  rw [Filter.eventually_all_finset]
  exact fun V hV ↦ ae_phaseRetrieval_unique_of_finrank_lt V x₀ (hlt V hV) hσ

end SubspaceSensing

/-! ### 4. ReLU cone decomposition and active-support concentration -/

section ReLUCone

/-- Scalar rectified linear unit `t ↦ max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Definitional unfolding of `relu`. -/
theorem relu_def (t : ℝ) : relu t = max t 0 := by rfl

/-- `relu t` is always nonnegative. -/
@[simp] theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0

/-- `relu 0 = 0`. -/
@[simp] theorem relu_zero : relu 0 = 0 := max_self 0

/-- `relu t = t` for `0 ≤ t`. -/
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_left ht

/-- `relu t = 0` for `t ≤ 0`. -/
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_right ht

/-- Coordinatewise ReLU nonlinearity on `ℝ^m`. -/
def reluVec {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ := fun i ↦ relu (x i)

/-- Definitional unfolding of `reluVec`. -/
theorem reluVec_def {m : ℕ} (x : Fin m → ℝ) : reluVec x = fun i ↦ relu (x i) := by rfl

/-- Entry evaluation of `reluVec`. -/
@[simp] theorem reluVec_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    reluVec x i = relu (x i) := by rfl

/-- Diagonal `0/1` activation mask matrix corresponding to an active-coordinate pattern `s`. -/
def reluMask {m : ℕ} (s : Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ if s i then 1 else 0

/-- Definitional unfolding of `reluMask`. -/
theorem reluMask_def {m : ℕ} (s : Fin m → Bool) :
    reluMask s = Matrix.diagonal fun i ↦ if s i then 1 else 0 := by rfl

/-- Action of `reluMask s` on a vector. -/
@[simp] theorem reluMask_mulVec {m : ℕ} (s : Fin m → Bool) (x : Fin m → ℝ) (i : Fin m) :
    (reluMask s).mulVec x i = (if s i then 1 else 0) * x i := by
  simp [reluMask, Matrix.mulVec_diagonal]

/-- `reluVec x` equals the diagonal activation mask at `decide (0 ≤ x ·)` applied to `x`. -/
theorem reluVec_eq_reluMask_mulVec {m : ℕ} (x : Fin m → ℝ) :
    reluVec x = (reluMask fun i ↦ decide (0 ≤ x i)).mulVec x := by
  ext i
  by_cases h : 0 ≤ x i
  · simp [relu_of_nonneg h, h]
  · simp [relu_of_nonpos (le_of_not_ge h), h]

/-- Recursive `L`-layer ReLU neural network `z ↦ ReLU(W_{L-1} ... ReLU(W_0 z))`. -/
def reluNet : {L : ℕ} → (dims : Fin (L + 1) → ℕ) →
    ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) →
    (Fin (dims 0) → ℝ) → (Fin (dims (Fin.last L)) → ℝ)
  | 0, _, _, z => z
  | _ + 1, dims, W, z =>
      reluVec ((W (Fin.last _)).mulVec
        (reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) z))

/-- A depth-`0` ReLU network is the identity map. -/
@[simp] theorem reluNet_zero (dims : Fin 1 → ℕ)
    (W : (l : Fin 0) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (z : Fin (dims 0) → ℝ) :
    reluNet dims W z = z := by rfl

/-- Unfolding one layer of `reluNet`. -/
@[simp] theorem reluNet_succ {L : ℕ} (dims : Fin (L + 2) → ℕ)
    (W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (z : Fin (dims 0) → ℝ) :
    reluNet dims W z = reluVec ((W (Fin.last L)).mulVec
      (reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) z)) := by rfl

/-- **Finite-subspace covering of a ReLU network range.** The image of an `L`-layer ReLU network
lies in a finite union of linear subspaces, each of dimension at most the bottleneck width
`min_j dims j`. -/
theorem exists_finset_subspaces_reluNet : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ),
    ∃ S : Finset (Submodule ℝ (Fin (dims (Fin.last L)) → ℝ)),
      Set.range (reluNet dims W) ⊆ ⋃ V ∈ S, (V : Set (Fin (dims (Fin.last L)) → ℝ)) ∧
      ∀ V ∈ S, Module.finrank ℝ V ≤ Finset.univ.inf' Finset.univ_nonempty dims
  | 0, dims, _ => by
    refine ⟨{⊤}, fun _ _ ↦ Set.mem_iUnion₂.mpr ⟨⊤, Finset.mem_singleton_self ⊤, trivial⟩, ?_⟩
    intro V hV; rw [Finset.mem_singleton.mp hV, finrank_top, Module.finrank_fin_fun]
    exact Finset.le_inf' _ _ fun j _ ↦ by rw [Fin.eq_zero j]; exact le_rfl
  | L + 1, dims, W => by
    classical
    obtain ⟨S', hS'_cov, hS'_dim⟩ :=
      exists_finset_subspaces_reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc)
    let S : Finset (Submodule ℝ (Fin (dims (Fin.last L).succ) → ℝ)) :=
      (Finset.univ : Finset (Fin (dims (Fin.last L).succ) → Bool)).biUnion fun s ↦
        S'.image fun V' ↦ V'.map (reluMask s * W (Fin.last L)).mulVecLin
    refine ⟨S, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      let u := reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) z
      obtain ⟨V', hV'S, huV'⟩ := Set.mem_iUnion₂.mp (hS'_cov ⟨z, rfl⟩)
      let s : Fin (dims (Fin.last L).succ) → Bool :=
        fun i ↦ decide (0 ≤ (W (Fin.last L)).mulVec u i)
      refine Set.mem_iUnion₂.mpr ⟨V'.map (reluMask s * W (Fin.last L)).mulVecLin,
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_image_of_mem _ hV'S⟩, u, huV', ?_⟩
      rw [reluNet_succ, reluVec_eq_reluMask_mulVec, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    · intro V hV
      obtain ⟨s, _, hVs⟩ := Finset.mem_biUnion.mp hV
      obtain ⟨V', hV'S, rfl⟩ := Finset.mem_image.mp hVs
      rw [inf'_fin_succ]
      exact le_min ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
        ((Submodule.finrank_map_le _ _).trans (hS'_dim V' hV'S))

/-- Number of strictly positive coordinates of a vector `x ∈ ℝ^m`. -/
def activeSupportCard {m : ℕ} (x : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ 0 < x i).card

/-- Definitional unfolding of `activeSupportCard`. -/
theorem activeSupportCard_def {m : ℕ} (x : Fin m → ℝ) :
    activeSupportCard x = (Finset.univ.filter fun i : Fin m ↦ 0 < x i).card := by rfl

private lemma activeSupportCard_cast_eq_sum {m : ℕ} (x : Fin m → ℝ) :
    (activeSupportCard x : ℝ) =
      ∑ i : Fin m, (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
  rw [activeSupportCard_def, Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : 0 < x i <;> simp [Set.indicator, h]

private lemma gaussianReal_real_Ioi_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  have hneg_eq : (gaussianReal 0 v).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 v).real (Set.Ioi (0 : ℝ)) := by
    have hmap : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
    simpa [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre] using
      congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi (0 : ℝ))) hmap
  have hzero : (gaussianReal 0 v).real ({0} : Set ℝ) = 0 := by
    simp [Measure.real, (gaussianReal_absolutelyContinuous 0 hv) Real.volume_singleton]
  have hunion : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    exact (lt_trichotomy t 0).elim (Or.inl ∘ Or.inl) (fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr)
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := Set.disjoint_singleton_right.mpr (by simp)
  have hd2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h2 h1,
      Set.disjoint_singleton_left.mpr (by simp)⟩
  have htot : (gaussianReal 0 v).real (Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ)) = 1 := by
    rw [hunion]; simp [Measure.real]
  rw [measureReal_union hd2 measurableSet_Ioi,
    measureReal_union hd1 (measurableSet_singleton 0), hneg_eq, hzero, add_zero] at htot
  linarith

private lemma integral_indicator_Ioi_eval_pi_gaussianReal {m : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin m) :
    ∫ x : Fin m → ℝ, (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x i)
      ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 v) = 1 / 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 v) i
  have h1 : ∫ t, (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t ∂gaussianReal 0 v = 1 / 2 := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      gaussianReal_real_Ioi_zero hv]
  rw [← h1]; conv_rhs => rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable).symm

/-- **Expected active support of a centered i.i.d. Gaussian vector.** Under
`μ = Measure.pi (fun _ : Fin m ↦ gaussianReal 0 v)` with `v ≠ 0`, the expected number of strictly
positive coordinates is `m / 2`. -/
theorem integral_activeSupportCard_pi_gaussianReal (m : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (activeSupportCard x : ℝ) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 v) =
      (m : ℝ) / 2 := by
  set μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 v
  let ind : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hterm_int (i : Fin m) : Integrable (fun x : Fin m → ℝ ↦ ind (x i)) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator measurableSet_Ioi).comp
        (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by by_cases h : 0 < x i <;> simp [ind, h])
  simp_rw [activeSupportCard_cast_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hval (i : Fin m) : ∫ x, ind (x i) ∂μ = 1 / 2 :=
    integral_indicator_Ioi_eval_pi_gaussianReal hv i
  simp [hval, div_eq_mul_inv]

/-- **Hoeffding concentration for Gaussian active support.** For `1 ≤ m`, `v ≠ 0`, and `0 ≤ ε`, the
fraction of strictly positive coordinates of `x ~ N(0, v I_m)` deviates from `1 / 2` by at least `ε`
with probability at most `2 * exp (-2 * ε ^ 2 * m)`. -/
theorem measureReal_abs_activeSupportCard_div_sub_half_ge_le {m : ℕ} (hm : 1 ≤ m) {v : ℝ≥0}
    (hv : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v).real
        {x | |(activeSupportCard x : ℝ) / m - 1 / 2| ≥ ε} ≤
      2 * Real.exp (-2 * ε ^ 2 * m) := by
  set μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 v
  let ind : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ioi
  let Y : Fin m → (Fin m → ℝ) → ℝ := fun i x ↦ ind (x i) - 1 / 2
  have hY_subG (i : Fin m) : HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    have hmean : ∫ x, ind (x i) ∂μ = 1 / 2 := integral_indicator_Ioi_eval_pi_gaussianReal hv i
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun x : Fin m → ℝ ↦ ind (x i)) (a := 0)
      (b := 1) (hind_meas.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun x ↦ by by_cases h0 : 0 < x i <;> simp [ind, h0])
    simpa only [Y, hmean] using h
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_pi (X := fun _ (t : ℝ) ↦ ind t - 1 / 2)
      (fun _ ↦ (hind_meas.sub measurable_const).aemeasurable)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsumY (x : Fin m → ℝ) : ∑ i : Fin m, Y i x = (activeSupportCard x : ℝ) - (m : ℝ) / 2 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, activeSupportCard_cast_eq_sum]; ring
  have hsub : {x : Fin m → ℝ | |(activeSupportCard x : ℝ) / m - 1 / 2| ≥ ε} ⊆
      {x | (m : ℝ) * ε ≤ ∑ i : Fin m, Y i x} ∪ {x | (m : ℝ) * ε ≤ ∑ i : Fin m, -Y i x} := by
    intro x hx; simp only [Set.mem_ofPred_eq, ge_iff_le] at hx
    have hrewrite : (activeSupportCard x : ℝ) / m - 1 / 2 =
        ((activeSupportCard x : ℝ) - (m : ℝ) / 2) / m := by field_simp [hm_pos.ne']
    rw [hrewrite, abs_div, abs_of_pos hm_pos, le_div_iff₀ hm_pos] at hx
    rcases le_abs.mp (by linarith : (m : ℝ) * ε ≤ |(activeSupportCard x : ℝ) - (m : ℝ) / 2|) with
      hpos | hneg
    · exact Or.inl (by change (m : ℝ) * ε ≤ _; rw [hsumY]; exact hpos)
    · exact Or.inr (by change (m : ℝ) * ε ≤ _; rw [Finset.sum_neg_distrib, hsumY]; linarith)
  have htail (F : Fin m → (Fin m → ℝ) → ℝ) (hF_indep : iIndepFun F μ)
      (hF_subG : ∀ i, HasSubgaussianMGF (F i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ) :
      μ.real {x | (m : ℝ) * ε ≤ ∑ i : Fin m, F i x} ≤ Real.exp (-2 * ε ^ 2 * m) := by
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hF_indep (s := Finset.univ)
      (fun i _ ↦ hF_subG i) (mul_nonneg hm_pos.le hε)).trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      sub_zero, nnNorm_one, NNReal.coe_one]
    field_simp [hm_pos.ne']
  calc μ.real {x | |(activeSupportCard x : ℝ) / m - 1 / 2| ≥ ε}
      ≤ μ.real ({x | (m : ℝ) * ε ≤ ∑ i : Fin m, Y i x} ∪
          {x | (m : ℝ) * ε ≤ ∑ i : Fin m, -Y i x}) := measureReal_mono hsub
    _ ≤ μ.real {x | (m : ℝ) * ε ≤ ∑ i : Fin m, Y i x} +
          μ.real {x | (m : ℝ) * ε ≤ ∑ i : Fin m, -Y i x} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * ε ^ 2 * m) + Real.exp (-2 * ε ^ 2 * m) :=
          add_le_add (htail Y hY_indep hY_subG)
            (htail (fun i x ↦ -Y i x) (hY_indep.comp (fun _ t ↦ -t) fun _ ↦ measurable_neg)
              fun i ↦ (hY_subG i).neg)
    _ = 2 * Real.exp (-2 * ε ^ 2 * m) := by ring

end ReLUCone

end TauCeti.Probability
