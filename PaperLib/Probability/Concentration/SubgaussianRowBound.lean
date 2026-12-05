module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Probability.Concentration.Quadratic.HansonWrightBound
public import PaperLib.Probability.Concentration.SubGaussianInterop.ScalarSubgaussianEquiv
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Sub-Gaussian Vector-Matrix Row Norm Concentration Bounds

Reusable finite-sample concentration inequalities for Euclidean norms of random vector-matrix
products and spectral norms of row-slice matrix products with independent sub-Gaussian or
exponential Orlicz $\psi_2$ entries, together with an Fubini independence tail-transfer lemma:

1. **Orlicz $\psi_2$ to sub-Gaussian bridges**:
   * `ProbabilityTheory.hasSubgaussianTail_of_memOrliczPsi_two`: every a.e.-strongly-measurable
     random variable $X \in L^{\psi_2}(\mu)$ on a probability space with $\|X\|_{\psi_2} \le \sigma$
     satisfies `SubgaussianInterop.HasSubgaussianTail X σ μ`.
   * `ProbabilityTheory.hasSubgaussianMGF_of_centered_memOrliczPsi_two`: adding
     $\int X\,d\mu = 0$ yields `HasSubgaussianMGF X ⟨128 * σ ^ 2, _⟩ μ`.
2. **Independence / Fubini tail-transfer**:
   * `ProbabilityTheory.measureReal_indepFun_le_of_forall_det`: if $X \perp\!\!\!\perp_\mu Y$ are
     measurable and $\mu_{\mathbb{R}}\{P(X, y)\} \le \delta$ for every deterministic $y$, then
     $\mu_{\mathbb{R}}\{P(X, Y)\} \le \delta$.
3. **Sub-Gaussian vector-matrix row norm and matrix slice-product bounds**:
   * `ProbabilityTheory.rowVecMulMatrix_sq_eq_quadFormVec`: algebraic identification
     $\sum_j (\sum_i x_i A_{ij})^2 = x^\top (A A^\top) x$.
   * `ProbabilityTheory.measureReal_rowVecMulMatrix_norm_gt_le_of_hasSubgaussianMGF`: Hanson–Wright
     row-norm concentration bound for independent $K$-sub-Gaussian coordinates with constant
     $\sqrt{2 + 2048 \alpha}$.
   * `ProbabilityTheory.measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi`,
     `ProbabilityTheory.measureReal_spectralNorm_replicateRow_mul_gt_le_of_memOrliczPsi`, and
     `ProbabilityTheory.measureReal_indepFun_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi`:
     centered $\psi_2$ specializations, $1 \times s$ spectral-norm form, and random independent
     matrix form with constant $\sqrt{128(2 + 2048 \alpha)}$.
   * `ProbabilityTheory.measureReal_spectralNorm_sliceMul_det_gt_le_of_memOrliczPsi` and
     `ProbabilityTheory.measureReal_spectralNorm_sliceMul_gt_le_of_memOrliczPsi`: spectral-norm
     concentration for products $D(\omega) A(\omega)$ supported on row-slice $R \times S$ with
     independent centered $\psi_2$ entries in each row and independent $A(\omega)$.
4. **Non-degenerate positivity and necessity examples**:
   * `ProbabilityTheory.exists_nontrivial_rowVecMulMatrix_witness`: joint Rademacher witness on
     $\mathrm{Fin}\ 2 \to \mathrm{Bool}$.
   * `ProbabilityTheory.exists_nontrivial_rowVecMulMatrix_counterexample_of_sigma_zero` and
     `ProbabilityTheory.exists_nontrivial_rowVecMulMatrix_counterexample_uncentered`:
     counterexamples showing the necessity of both $\|X_i\|_{\psi_2} \le \sigma$ and the
     zero-mean condition.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology Matrix

namespace ProbabilityTheory

/-! ### 1. Orlicz $\psi_2$ to Sub-Gaussian Bridges -/

section OrliczPsiTwoBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An a.e.-strongly-measurable random variable $X \in L^{\psi_2}(\mu)$ on a probability space
with $\|X\|_{\psi_2} \le \sigma$ satisfies `SubgaussianInterop.HasSubgaussianTail X σ μ`. -/
theorem hasSubgaussianTail_of_memOrliczPsi_two {X : Ω → ℝ} {σ : ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hle : psiOrliczNorm 2 X μ ≤ σ) :
    SubgaussianInterop.HasSubgaussianTail X σ μ := by
  set s : ℝ := psiOrliczNorm 2 X μ
  have hs0 : 0 ≤ s := psiOrliczNorm_nonneg 2 X μ
  have hself : SubgaussianInterop.HasSubgaussianTail X s μ := by
    rw [SubgaussianInterop.hasSubgaussianTail_iff]
    refine ⟨hs0, hX, fun hs_eq ↦ ?_, fun t ht hs_pos ↦ ?_⟩
    · have he0 : eOrliczPsiNorm 2 X μ = 0 :=
        ((ENNReal.toReal_eq_zero_iff (eOrliczPsiNorm 2 X μ)).mp hs_eq).resolve_right hmem
      exact (eOrliczPsiNorm_eq_zero_iff two_pos hX).mp he0
    · have hreal := measureReal_abs_ge_le_of_memOrliczPsi two_pos hX hmem hs_pos ht
      have hrpow : (t / s) ^ (2 : ℝ) = t ^ 2 / s ^ 2 := by
        rw [Real.rpow_two, div_pow]
      rw [hrpow, ← neg_div] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hreal
  exact hself.mono hle

/-- Adding the zero-mean hypothesis $\int X\,d\mu = 0$ to `hasSubgaussianTail_of_memOrliczPsi_two`
yields `HasSubgaussianMGF X ⟨128 * σ ^ 2, _⟩ μ`. -/
theorem hasSubgaussianMGF_of_centered_memOrliczPsi_two {X : Ω → ℝ} {σ : ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hle : psiOrliczNorm 2 X μ ≤ σ) (hmean : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X ⟨128 * σ ^ 2, by positivity⟩ μ :=
  SubgaussianInterop.hasSubgaussianMGF_of_centered_chernoffTail
    (hasSubgaussianTail_of_memOrliczPsi_two hX hmem hle) hmean

end OrliczPsiTwoBridge

/-! ### 2. Independence / Fubini Tail-Transfer Lemma -/

section IndepTailTransfer

/-- **Independence / Fubini tail-transfer lemma**: if $X : \Omega \to E_1$ and
$Y : \Omega \to E_2$ are measurable and independent under a probability measure $\mu$, and
$\mu_{\mathbb{R}}\{P(X, y)\} \le \delta$ for every deterministic $y \in E_2$ ($\delta \ge 0$),
then $\mu_{\mathbb{R}}\{P(X, Y)\} \le \delta$. Conditioning on any $Y$-measurable event $Q(Y)$
follows immediately by replacing $P(x, y)$ with $P(x, y) \wedge Q(y)$. -/
theorem measureReal_indepFun_le_of_forall_det
    {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E₁} {Y : Ω → E₂}
    (hX : Measurable X) (hY : Measurable Y) (hindep : IndepFun X Y μ)
    {P : E₁ → E₂ → Prop} (hP : MeasurableSet {p : E₁ × E₂ | P p.1 p.2})
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ y : E₂, μ.real {ω | P (X ω) y} ≤ δ) :
    μ.real {ω | P (X ω) (Y ω)} ≤ δ := by
  set S : Set (E₁ × E₂) := {p : E₁ × E₂ | P p.1 p.2}
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hprod : Measure.map (fun ω ↦ (X ω, Y ω)) μ = (Measure.map X μ).prod (Measure.map Y μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  have hprobX : IsProbabilityMeasure (Measure.map X μ) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hprobY : IsProbabilityMeasure (Measure.map Y μ) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hmeas_eq : μ {ω | P (X ω) (Y ω)} =
      ∫⁻ y : E₂, (Measure.map X μ) ((fun x ↦ (x, y)) ⁻¹' S) ∂(Measure.map Y μ) := by
    rw [show {ω | P (X ω) (Y ω)} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S from rfl,
      ← Measure.map_apply hXY hP, hprod, Measure.prod_apply_symm hP]
  have hpt : ∀ y : E₂, (Measure.map X μ) ((fun x ↦ (x, y)) ⁻¹' S) ≤ ENNReal.ofReal δ :=
    fun y ↦ by
      have hSy : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' S) :=
        hP.preimage (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hX hSy,
        show X ⁻¹' ((fun x ↦ (x, y)) ⁻¹' S) = {ω | P (X ω) y} from rfl,
        ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hbound y)
  have hle : μ {ω | P (X ω) (Y ω)} ≤ ENNReal.ofReal δ := by
    rw [hmeas_eq]
    calc ∫⁻ y : E₂, (Measure.map X μ) ((fun x ↦ (x, y)) ⁻¹' S) ∂(Measure.map Y μ)
        ≤ ∫⁻ _y : E₂, ENNReal.ofReal δ ∂(Measure.map Y μ) := lintegral_mono hpt
      _ = ENNReal.ofReal δ * (Measure.map Y μ) Set.univ := lintegral_const _
      _ = ENNReal.ofReal δ := by rw [measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hδ hle

end IndepTailTransfer

/-! ### 3. Sub-Gaussian Vector-Matrix Row Norm and Matrix Slice-Product Bounds -/

section MatrixRowBounds

/-- Algebraic identity equating the squared Euclidean norm of a vector-matrix row product
$x^\top A$ to the quadratic form $x^\top (A A^\top) x$. -/
theorem rowVecMulMatrix_sq_eq_quadFormVec {n : ℕ} {s : Type*} [Fintype s]
    (A : Matrix (Fin n) s ℝ) (x : Fin n → ℝ) :
    ∑ j : s, (∑ i : Fin n, x i * A i j) ^ 2 = QuadraticConc.quadFormVec (A * Aᵀ) x := by
  rw [QuadraticConc.quadFormVec_eq_sum]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hlt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hlt
    linarith
  exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp

private lemma abs_mul_transpose_entry_le {n : ℕ} {s : Type*} [Fintype s]
    (A : Matrix (Fin n) s ℝ) (i₁ i₂ : Fin n) :
    |(A * Aᵀ) i₁ i₂| ≤ A.maxRowEuclideanNorm ^ 2 := by
  rw [Matrix.mul_apply]
  have hcs : ∑ j : s, |A i₁ j| * |A i₂ j| ≤
      Real.sqrt (∑ j : s, |A i₁ j| ^ 2) * Real.sqrt (∑ j : s, |A i₂ j| ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |A i₁ j|) (fun j ↦ |A i₂ j|)
  simp_rw [sq_abs, ← Matrix.rowL2Norm_def] at hcs
  calc |∑ j : s, A i₁ j * A i₂ j|
      ≤ ∑ j : s, |A i₁ j * A i₂ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : s, |A i₁ j| * |A i₂ j| := by simp_rw [abs_mul]
    _ ≤ A.rowL2Norm i₁ * A.rowL2Norm i₂ := hcs
    _ ≤ A.maxRowEuclideanNorm * A.maxRowEuclideanNorm :=
        mul_le_mul (A.rowL2Norm_le_maxRowEuclideanNorm i₁)
          (A.rowL2Norm_le_maxRowEuclideanNorm i₂) (A.rowL2Norm_nonneg i₂)
          (le_trans (A.rowL2Norm_nonneg i₁) (A.rowL2Norm_le_maxRowEuclideanNorm i₁))
    _ = A.maxRowEuclideanNorm ^ 2 := (sq _).symm

private lemma frobeniusNorm_mul_transpose_le {n : ℕ} {s : Type*} [Fintype s]
    (A : Matrix (Fin n) s ℝ) :
    QuadraticConc.frobeniusNorm (A * Aᵀ) ≤ (n : ℝ) * A.maxRowEuclideanNorm ^ 2 := by
  rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
  have hRA : 0 ≤ A.maxRowEuclideanNorm := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      exact (A.rowL2Norm_nonneg i).trans (A.rowL2Norm_le_maxRowEuclideanNorm i)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hn ⟨⟨0, hpos⟩⟩
      subst hn0
      rw [Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm]
      exact NNReal.coe_nonneg _
  have hsum : ∑ i₁ : Fin n, ∑ i₂ : Fin n, (A * Aᵀ) i₁ i₂ ^ 2 ≤
      ((n : ℝ) * A.maxRowEuclideanNorm ^ 2) ^ 2 := by
    calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, (A * Aᵀ) i₁ i₂ ^ 2
        ≤ ∑ _i₁ : Fin n, ∑ _i₂ : Fin n, (A.maxRowEuclideanNorm ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ ?_
          rw [← sq_abs]
          have h1 := abs_nonneg ((A * Aᵀ) i₁ i₂)
          have h2 := sq_nonneg A.maxRowEuclideanNorm
          exact sq_le_sq' (by linarith) (abs_mul_transpose_entry_le A i₁ i₂)
      _ = ((n : ℝ) * A.maxRowEuclideanNorm ^ 2) ^ 2 := by
          simp [Finset.card_univ, Fintype.card_fin]
          ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

open scoped Matrix.Norms.L2Operator in
private lemma measureReal_rowVecMulMatrix_norm_gt_le_of_hasSubgaussianMGF_aux
    {n : ℕ} {s : Type*} [Fintype s] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (z : Ω → Fin n → ℝ)
    (hindep : iIndepFun (fun i ω ↦ z ω i) μ) {K : ℝ≥0}
    (hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ z ω i) (K ^ 2) μ)
    (A : Matrix (Fin n) s ℝ) {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (2 + 2048 * α) * (K : ℝ) * Real.sqrt ((n : ℝ) * Real.log m) *
        A.maxRowEuclideanNorm < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)} ≤
      (m : ℝ) ^ (-α) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_gt : (1 / 2 : ℝ) < Real.log m :=
    lt_of_lt_of_le one_half_lt_log_two (Real.log_le_log zero_lt_two hm_ge2)
  have hlogm_pos : 0 < Real.log m := by linarith
  have hrhs_nonneg : 0 ≤ (m : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  set M : Matrix (Fin n) (Fin n) ℝ := A * Aᵀ
  set R_A : ℝ := A.maxRowEuclideanNorm
  have hRA_nonneg : 0 ≤ R_A := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      exact (A.rowL2Norm_nonneg i).trans (A.rowL2Norm_le_maxRowEuclideanNorm i)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hn ⟨⟨0, hpos⟩⟩
      subst hn0
      dsimp [R_A]
      rw [Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm]
      exact NNReal.coe_nonneg _
  set thresh : ℝ := Real.sqrt (2 + 2048 * α) * (K : ℝ) * Real.sqrt ((n : ℝ) * Real.log m) * R_A
  have hthresh_nonneg : 0 ≤ thresh := by positivity
  rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
  · have hK_eq0 : K = 0 := NNReal.coe_eq_zero.mp hK0.symm
    have hsub0 : ∀ i, HasSubgaussianMGF (fun ω ↦ z ω i) 0 μ := fun i ↦ by
      simpa [hK_eq0] using hsub i
    have hae0 : ∀ᵐ ω ∂μ, ∀ i : Fin n, z ω i = 0 :=
      ae_all_iff.mpr fun i ↦ (hsub0 i).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : μ {ω | thresh < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae0)
      intro hz
      rw [Set.mem_ofPred_eq] at hω
      have h0 : Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2) = 0 := by
        simp [hz]
      linarith [hthresh_nonneg]
    simp [Measure.real, hnull, hrhs_nonneg]
  rcases eq_or_ne M 0 with hM0 | hMne
  · have hnull : μ {ω | thresh < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)} = 0 := by
      have hempty : {ω | thresh < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [rowVecMulMatrix_sq_eq_quadFormVec, show A * Aᵀ = M from rfl, hM0,
          QuadraticConc.quadFormVec_zero_matrix, Real.sqrt_zero]
        exact hthresh_nonneg
      rw [hempty, measure_empty]
    simp [Measure.real, hnull, hrhs_nonneg]
  have hn_pos : (0 : ℝ) < n := by
    by_contra hn0
    have hn_eq0 : n = 0 := Nat.eq_zero_of_not_pos (by exact_mod_cast hn0)
    apply hMne
    ext i₁ i₂
    exact Fin.elim0 (hn_eq0 ▸ i₁)
  have hRA_pos : 0 < R_A := by
    refine lt_of_le_of_ne hRA_nonneg (fun hRA0 ↦ hMne ?_)
    have hrow0 : ∀ i : Fin n, A i = 0 := fun i ↦ by
      rw [← A.rowL2Norm_eq_zero_iff]
      exact le_antisymm ((A.rowL2Norm_le_maxRowEuclideanNorm i).trans hRA0.symm.le)
        (A.rowL2Norm_nonneg i)
    ext i₁ i₂
    simp [M, Matrix.mul_apply, hrow0 i₁]
  set E_quad : ℝ := ∫ ω, QuadraticConc.quadFormVec M (z ω) ∂μ
  have hE_quad_le : E_quad ≤ (K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2 := by
    have hdiag : E_quad = ∑ i : Fin n, M i i * ∫ ω, z ω i ^ 2 ∂μ := by
      dsimp [E_quad]
      simp_rw [QuadraticConc.quadFormVec_eq_quadForm]
      exact ProbabilityTheory.integral_quadForm_eq_sum_diag M hindep
        (fun i ↦ (hsub i).integrable) (fun i ↦ ((hsub i).memLp 2).integrable_sq)
        (fun i ↦ SubgaussianInterop.integral_eq_zero_of_hasSubgaussianMGF (hsub i))
    rw [hdiag]
    calc ∑ i : Fin n, M i i * ∫ ω, z ω i ^ 2 ∂μ
        ≤ ∑ _i : Fin n, R_A ^ 2 * (K : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hMii_nonneg : 0 ≤ M i i := by
            dsimp [M]
            rw [Matrix.mul_apply]
            exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)
          have hMii_le : M i i ≤ R_A ^ 2 := by
            have h1 := abs_mul_transpose_entry_le A i i
            rwa [abs_of_nonneg hMii_nonneg] at h1
          have hsq_nonneg : 0 ≤ ∫ ω, z ω i ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
          have hsq_le : ∫ ω, z ω i ^ 2 ∂μ ≤ (K : ℝ) ^ 2 := by
            have h2 := SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF (hsub i)
            simpa using h2
          exact mul_le_mul hMii_le hsq_le hsq_nonneg (sq_nonneg R_A)
      _ = (K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2 := by
          simp [Finset.card_univ, Fintype.card_fin]
          ring
  set t : ℝ := 2048 * α * Real.log m * (K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2
  have ht_nonneg : 0 ≤ t := by positivity
  have hsub_event : {ω | thresh < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)} ⊆
      {ω | t ≤ QuadraticConc.quadFormVec M (z ω) - E_quad} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsqrt_pos : 0 < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2) :=
      lt_of_le_of_lt hthresh_nonneg hω
    have hsum_pos : 0 < ∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2 :=
      Real.sqrt_pos.mp hsqrt_pos
    have hsq_lt : thresh ^ 2 < QuadraticConc.quadFormVec M (z ω) := by
      rw [← rowVecMulMatrix_sq_eq_quadFormVec]
      calc thresh ^ 2 < (Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)) ^ 2 :=
            sq_lt_sq' (by linarith) hω
        _ = ∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2 := Real.sq_sqrt hsum_pos.le
    have hthresh_sq : thresh ^ 2 =
        (2 * Real.log m) * ((K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2) + t := by
      dsimp [thresh, t]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have h1_le_2logm : 1 ≤ 2 * Real.log m := by linarith
    have hE_le_scaled : E_quad ≤ (2 * Real.log m) * ((K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2) := by
      calc E_quad ≤ 1 * ((K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2) := by simpa using hE_quad_le
        _ ≤ (2 * Real.log m) * ((K : ℝ) ^ 2 * (n : ℝ) * R_A ^ 2) :=
            mul_le_mul_of_nonneg_right h1_le_2logm (by positivity)
    linarith
  have hhw := QuadraticConc.hanson_wright_ge hindep hsub hKpos hMne ht_nonneg
  have hfrob_le : QuadraticConc.frobeniusNorm M ≤ (n : ℝ) * R_A ^ 2 :=
    frobeniusNorm_mul_transpose_le A
  have hop_le : ‖M‖ ≤ (n : ℝ) * R_A ^ 2 :=
    (QuadraticConc.opNorm_le_frobeniusNorm M).trans hfrob_le
  have hfrob_pos : 0 < QuadraticConc.frobeniusNorm M :=
    (QuadraticConc.frobeniusNorm_pos_iff M).mpr hMne
  have hop_pos : 0 < ‖M‖ := norm_pos_iff.mpr hMne
  set u : ℝ := 2048 * α * Real.log m
  have hu_ge1 : 1 ≤ u := by
    have h2 : (2048 : ℝ) * (1 / 2) ≤ 2048 * Real.log m :=
      mul_le_mul_of_nonneg_left hlogm_gt.le (by norm_num)
    have h3 : 2048 * Real.log m ≤ 2048 * α * Real.log m := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlogm_pos.le hα) (by norm_num)
    dsimp [u]
    linarith
  have hu_le_sq : u ≤ u ^ 2 := by nlinarith
  have hterm1 : u ≤ t ^ 2 / ((K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2) := by
    have hden_pos : 0 < (K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2 := by positivity
    have hden_le : (K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2 ≤
        (K : ℝ) ^ 4 * ((n : ℝ) * R_A ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hfrob_pos]) hfrob_le) (by positivity)
    have ht_sq : t ^ 2 = u ^ 2 * ((K : ℝ) ^ 4 * ((n : ℝ) * R_A ^ 2) ^ 2) := by
      dsimp [t, u]
      ring
    calc u ≤ u ^ 2 := hu_le_sq
      _ = t ^ 2 / ((K : ℝ) ^ 4 * ((n : ℝ) * R_A ^ 2) ^ 2) := by
          rw [ht_sq, mul_div_cancel_right₀ _ (by positivity)]
      _ ≤ t ^ 2 / ((K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
  have hterm2 : u ≤ t / ((K : ℝ) ^ 2 * ‖M‖) := by
    have hden_pos : 0 < (K : ℝ) ^ 2 * ‖M‖ := by positivity
    have hden_le : (K : ℝ) ^ 2 * ‖M‖ ≤ (K : ℝ) ^ 2 * ((n : ℝ) * R_A ^ 2) :=
      mul_le_mul_of_nonneg_left hop_le (by positivity)
    have ht_eq : t = u * ((K : ℝ) ^ 2 * ((n : ℝ) * R_A ^ 2)) := by
      dsimp [t, u]
      ring
    calc u = t / ((K : ℝ) ^ 2 * ((n : ℝ) * R_A ^ 2)) := by
          rw [ht_eq, mul_div_cancel_right₀ _ (by positivity)]
      _ ≤ t / ((K : ℝ) ^ 2 * ‖M‖) :=
          div_le_div_of_nonneg_left ht_nonneg hden_pos hden_le
  have hmin : u ≤ min (t ^ 2 / ((K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2))
      (t / ((K : ℝ) ^ 2 * ‖M‖)) := le_min hterm1 hterm2
  have hexp_le : Real.exp (-QuadraticConc.hansonWrightConst *
      min (t ^ 2 / ((K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2))
        (t / ((K : ℝ) ^ 2 * ‖M‖))) ≤ (m : ℝ) ^ (-α) := by
    rw [QuadraticConc.hansonWrightConst_def, Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(1 / 2048 : ℝ) * min (t ^ 2 / ((K : ℝ) ^ 4 * QuadraticConc.frobeniusNorm M ^ 2))
        (t / ((K : ℝ) ^ 2 * ‖M‖)) ≤ -(1 / 2048 : ℝ) * u :=
      mul_le_mul_of_nonpos_left hmin (by norm_num)
    have h2 : -(1 / 2048 : ℝ) * u = Real.log m * (-α) := by
      dsimp [u]
      ring
    linarith
  exact ((measureReal_mono hsub_event (measure_ne_top μ _)).trans hhw).trans hexp_le

/-- **Sub-Gaussian vector-matrix row norm concentration bound**: if $z : \Omega \to \mathbb{R}^n$
has independent coordinates satisfying `HasSubgaussianMGF (fun ω ↦ z ω i) (K ^ 2) μ` on a
probability space, then for any $A \in \mathbb{R}^{n \times s}$, $m \ge 2$, and $\alpha \ge 1$,
$$\mu_{\mathbb{R}}\bigl\{\|z^\top A\|_2 > \sqrt{2 + 2048\alpha}\, K \sqrt{n \log m}\,
\|A\|_{2,\infty}\bigr\} \le m^{-\alpha}.$$ -/
theorem measureReal_rowVecMulMatrix_norm_gt_le_of_hasSubgaussianMGF
    {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : Ω → Fin n → ℝ) (hindep : iIndepFun (fun i ω ↦ z ω i) μ) {K : ℝ≥0}
    (hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ z ω i) (K ^ 2) μ)
    (A : Matrix (Fin n) (Fin s) ℝ) {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (2 + 2048 * α) * (K : ℝ) * Real.sqrt ((n : ℝ) * Real.log m) *
        A.maxRowEuclideanNorm <
        Real.sqrt (∑ j : Fin s, (∑ i : Fin n, z ω i * A i j) ^ 2)} ≤
      (m : ℝ) ^ (-α) :=
  measureReal_rowVecMulMatrix_norm_gt_le_of_hasSubgaussianMGF_aux z hindep hsub A hm hα

private lemma measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi_aux
    {n : ℕ} {s : Type*} [Fintype s] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (z : Ω → Fin n → ℝ)
    (hindep : iIndepFun (fun i ω ↦ z ω i) μ)
    (hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ z ω i) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ i, MemOrliczPsi 2 (fun ω ↦ z ω i) μ)
    (hle : ∀ i, psiOrliczNorm 2 (fun ω ↦ z ω i) μ ≤ σ)
    (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0)
    (A : Matrix (Fin n) s ℝ) {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (128 * (2 + 2048 * α)) * σ * Real.sqrt ((n : ℝ) * Real.log m) *
        A.maxRowEuclideanNorm < Real.sqrt (∑ j : s, (∑ i : Fin n, z ω i * A i j) ^ 2)} ≤
      (m : ℝ) ^ (-α) := by
  let K : ℝ≥0 := ⟨Real.sqrt 128 * σ, by positivity⟩
  have hKsq : (⟨128 * σ ^ 2, by positivity⟩ : ℝ≥0) = K ^ 2 :=
    Subtype.ext (by
      change 128 * σ ^ 2 = (Real.sqrt 128 * σ) ^ 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)])
  have hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ z ω i) (K ^ 2) μ := fun i ↦
    hKsq ▸ hasSubgaussianMGF_of_centered_memOrliczPsi_two (hmeas i) (hmem i) (hle i) (hmean i)
  have hconst : Real.sqrt (128 * (2 + 2048 * α)) * σ = Real.sqrt (2 + 2048 * α) * (K : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    change Real.sqrt 128 * Real.sqrt (2 + 2048 * α) * σ =
      Real.sqrt (2 + 2048 * α) * (Real.sqrt 128 * σ)
    ring
  simp_rw [hconst]
  exact measureReal_rowVecMulMatrix_norm_gt_le_of_hasSubgaussianMGF_aux z hindep hsub A hm hα

/-- **Orlicz $\psi_2$ vector-matrix row norm concentration bound**: if $z : \Omega \to \mathbb{R}^n$
has independent centered coordinates in $L^{\psi_2}(\mu)$ with $\|z_i\|_{\psi_2} \le \sigma$, then
$$\mu_{\mathbb{R}}\bigl\{\|z^\top A\|_2 > \sqrt{128(2 + 2048\alpha)}\, \sigma
\sqrt{n \log m}\, \|A\|_{2,\infty}\bigr\} \le m^{-\alpha}.$$ -/
theorem measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi
    {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : Ω → Fin n → ℝ) (hindep : iIndepFun (fun i ω ↦ z ω i) μ)
    (hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ z ω i) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ i, MemOrliczPsi 2 (fun ω ↦ z ω i) μ)
    (hle : ∀ i, psiOrliczNorm 2 (fun ω ↦ z ω i) μ ≤ σ)
    (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0)
    (A : Matrix (Fin n) (Fin s) ℝ) {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (128 * (2 + 2048 * α)) * σ * Real.sqrt ((n : ℝ) * Real.log m) *
        A.maxRowEuclideanNorm <
        Real.sqrt (∑ j : Fin s, (∑ i : Fin n, z ω i * A i j) ^ 2)} ≤
      (m : ℝ) ^ (-α) :=
  measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi_aux
    z hindep hmeas hσ hmem hle hmean A hm hα

/-- Exact identification of the spectral norm of a $1 \times s$ real row matrix with the
Euclidean norm of its unique row. -/
theorem spectralNorm_finOne_eq_rowL2Norm {s : Type*} [Fintype s] [DecidableEq s]
    (R : Matrix (Fin 1) s ℝ) :
    Matrix.spectralNorm R = R.rowL2Norm 0 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (R.rowL2Norm_nonneg 0)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (R.rowL2Norm_nonneg 0) (norm_nonneg x))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      mul_pow, R.rowL2Norm_sq 0, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ R 0 j) (fun j ↦ x.ofLp j)
  · rcases eq_or_lt_of_le (R.rowL2Norm_nonneg 0) with h0 | hpos
    · rw [← h0]
      exact Matrix.spectralNorm_nonneg R
    · set v : EuclideanSpace ℝ s := WithLp.toLp 2 (R 0)
      have hv_norm : ‖v‖ = R.rowL2Norm 0 := (R.rowL2Norm_eq_norm_toLp 0).symm
      have hlin_norm : ‖R.toEuclideanLin v‖ = R.rowL2Norm 0 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        have hcoord : (R.toEuclideanLin v).ofLp 0 = R.rowL2Norm 0 ^ 2 := by
          rw [R.rowL2Norm_sq 0]
          change ∑ j : s, R 0 j * R 0 j = ∑ j : s, R 0 j ^ 2
          simp_rw [sq]
        rw [hcoord, Real.sqrt_sq (sq_nonneg _)]
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm R v
      rw [hlin_norm, hv_norm, sq] at hle
      exact le_of_mul_le_mul_right hle hpos

/-- Spectral norm of `Matrix.replicateRow (Fin 1) x * A` equals the Euclidean norm
$\sqrt{\sum_j (\sum_i x_i A_{ij})^2}$. -/
theorem spectralNorm_replicateRow_mul {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (x : Fin n → ℝ) (A : Matrix (Fin n) s ℝ) :
    Matrix.spectralNorm (Matrix.replicateRow (Fin 1) x * A) =
      Real.sqrt (∑ j : s, (∑ i : Fin n, x i * A i j) ^ 2) := by
  rw [spectralNorm_finOne_eq_rowL2Norm, Matrix.rowL2Norm_def]
  simp [Matrix.mul_apply]

/-- **$1 \times s$ spectral-norm specialization** of
`measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi`. -/
theorem measureReal_spectralNorm_replicateRow_mul_gt_le_of_memOrliczPsi
    {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : Ω → Fin n → ℝ) (hindep : iIndepFun (fun i ω ↦ z ω i) μ)
    (hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ z ω i) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ i, MemOrliczPsi 2 (fun ω ↦ z ω i) μ)
    (hle : ∀ i, psiOrliczNorm 2 (fun ω ↦ z ω i) μ ≤ σ)
    (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0)
    (A : Matrix (Fin n) (Fin s) ℝ) {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (128 * (2 + 2048 * α)) * σ * Real.sqrt ((n : ℝ) * Real.log m) *
        A.maxRowEuclideanNorm < Matrix.spectralNorm (Matrix.replicateRow (Fin 1) (z ω) * A)} ≤
      (m : ℝ) ^ (-α) := by
  simp_rw [spectralNorm_replicateRow_mul]
  exact measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi
    z hindep hmeas hσ hmem hle hmean A hm hα

private lemma measurable_matrix_entry {m n : Type*} (i : m) (j : n) :
    Measurable fun A : Matrix m n ℝ ↦ A i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i : Measurable fun A : Matrix m n ℝ ↦ A i)

private lemma measurable_finset_sup {ι α β : Type*} [LinearOrder β] [OrderBot β]
    [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace β] [SecondCountableTopology β] [OrderClosedTopology β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup (f · x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
      simp_rw [Finset.sup_insert]
      exact (hf a (Finset.mem_insert_self _ _)).max
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_rowL2Norm {m n : Type*} [Fintype n] (i : m) :
    Measurable fun A : Matrix m n ℝ ↦ A.rowL2Norm i := by
  simp_rw [Matrix.rowL2Norm_def]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_matrix_entry i j).pow_const 2).sqrt

private lemma measurable_maxRowEuclideanNorm {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.maxRowEuclideanNorm : Matrix m n ℝ → ℝ) := by
  have heq : (Matrix.maxRowEuclideanNorm : Matrix m n ℝ → ℝ) =
      fun A ↦ ↑(Finset.univ.sup fun i : m ↦ Real.toNNReal (A.rowL2Norm i)) :=
    funext Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm
  rw [heq]
  refine measurable_coe_nnreal_real.comp (measurable_finset_sup Finset.univ _ fun i _ ↦ ?_)
  exact continuous_real_toNNReal.measurable.comp (measurable_rowL2Norm i)

private lemma measurable_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Measurable (Matrix.spectralNorm : Matrix m n ℝ → ℝ) := by
  classical
  let E : m → n → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) := fun i j ↦
    LinearMap.toContinuousLinearMap (Matrix.single i j (1 : ℝ)).toEuclideanLin
  have hrep : ∀ A : Matrix m n ℝ,
      LinearMap.toContinuousLinearMap A.toEuclideanLin = ∑ i : m, ∑ j : n, A i j • E i j := by
    intro A
    ext x i₀
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, E]
    change (A *ᵥ x.ofLp) i₀ =
      ∑ i : m, ∑ j : n, A i j * ((Matrix.single i j (1 : ℝ)) *ᵥ x.ofLp) i₀
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.mulVec, dotProduct]
    have hsingle : ∀ (i : m) (j : n),
        (∑ k : n, Matrix.single i j (1 : ℝ) i₀ k * x.ofLp k) =
          (if i₀ = i then 1 else 0) * x.ofLp j := fun i j ↦ by
      rw [Finset.sum_eq_single j
        (fun k _ hk ↦ by
          by_cases hi : i₀ = i
          · subst hi; simp [hk.symm]
          · simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      by_cases hi : i₀ = i
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    simp_rw [hsingle]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [hi.symm])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp
  have hmeas_clm : Measurable fun A : Matrix m n ℝ ↦
      LinearMap.toContinuousLinearMap A.toEuclideanLin := by
    simp_rw [hrep]
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (measurable_matrix_entry i j).smul_const (E i j)
  change Measurable fun A : Matrix m n ℝ ↦ ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖
  exact continuous_norm.measurable.comp hmeas_clm

private lemma measurable_matrix_mul_prod {ι κ τ : Type*} [Fintype κ] :
    Measurable fun p : Matrix ι κ ℝ × Matrix κ τ ℝ ↦ p.1 * p.2 := by
  have h : Measurable fun p : Matrix ι κ ℝ × Matrix κ τ ℝ ↦
      (fun i j ↦ (p.1 * p.2) i j) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_matrix_entry i l).comp measurable_fst).mul
        ((measurable_matrix_entry l j).comp measurable_snd)
  exact (Matrix.measurable_of ι τ ℝ).comp h

/-- **Random independent matrix version** of
`measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi`, obtained via Fubini tail-transfer
`measureReal_indepFun_le_of_forall_det`. -/
theorem measureReal_indepFun_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi
    {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : Ω → Fin n → ℝ) (hz_meas : Measurable z)
    (hindep_z : iIndepFun (fun i ω ↦ z ω i) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ i, MemOrliczPsi 2 (fun ω ↦ z ω i) μ)
    (hle : ∀ i, psiOrliczNorm 2 (fun ω ↦ z ω i) μ ≤ σ)
    (hmean : ∀ i, ∫ ω, z ω i ∂μ = 0)
    (A : Ω → Matrix (Fin n) (Fin s) ℝ) (hA_meas : Measurable A)
    (hindep_zA : IndepFun z A μ)
    {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (128 * (2 + 2048 * α)) * σ * Real.sqrt ((n : ℝ) * Real.log m) *
        (A ω).maxRowEuclideanNorm <
        Real.sqrt (∑ j : Fin s, (∑ i : Fin n, z ω i * A ω i j) ^ 2)} ≤
      (m : ℝ) ^ (-α) := by
  let P : (Fin n → ℝ) → Matrix (Fin n) (Fin s) ℝ → Prop := fun x M ↦
    Real.sqrt (128 * (2 + 2048 * α)) * σ * Real.sqrt ((n : ℝ) * Real.log m) *
      M.maxRowEuclideanNorm < Real.sqrt (∑ j : Fin s, (∑ i : Fin n, x i * M i j) ^ 2)
  have hf₁ : Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin s) ℝ ↦
      Real.sqrt (128 * (2 + 2048 * α)) * σ * Real.sqrt ((n : ℝ) * Real.log m) *
        p.2.maxRowEuclideanNorm :=
    measurable_const.mul (measurable_maxRowEuclideanNorm.comp measurable_snd)
  have hf₂ : Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin s) ℝ ↦
      Real.sqrt (∑ j : Fin s, (∑ i : Fin n, p.1 i * p.2 i j) ^ 2) := by
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).sqrt
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_matrix_entry i j).comp measurable_snd)).pow_const 2
  have hP : MeasurableSet {p : (Fin n → ℝ) × Matrix (Fin n) (Fin s) ℝ | P p.1 p.2} :=
    measurableSet_lt hf₁ hf₂
  refine measureReal_indepFun_le_of_forall_det hz_meas hA_meas hindep_zA
    hP (Real.rpow_nonneg (Nat.cast_nonneg m) _) fun M ↦ ?_
  exact measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi
    z hindep_z (fun i ↦ ((measurable_pi_apply i).comp hz_meas).aestronglyMeasurable)
    hσ hmem hle hmean M hm hα

open scoped Matrix.Norms.Frobenius in
private lemma spectralNorm_le_sqrt_card_mul_of_row_support
    {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (B : Matrix ι τ ℝ) (R : Finset ι)
    (hsupp : ∀ i ∉ R, ∀ j : τ, B i j = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ R, B.rowL2Norm i ≤ M) :
    Matrix.spectralNorm B ≤ Real.sqrt (R.card : ℝ) * M := by
  classical
  have hspec : Matrix.spectralNorm B ≤ ‖B‖ := Matrix.spectralNorm_le_frobenius_norm B
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at hspec
  simp_rw [Real.rpow_two] at hspec
  have hsum_eq : ∑ i : ι, ∑ j : τ, ‖B i j‖ ^ 2 = ∑ i ∈ R, B.rowL2Norm i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ R)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ R), ∑ j : τ, ‖B i j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(Finset.mem_filter.mp hi).2 |> fun hi' ↦ hsupp i hi' j, norm_zero, sq_eq_zero_iff]
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ R) = R := by
      ext i
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.rowL2Norm_sq i]
    simp_rw [Real.norm_eq_abs, sq_abs]
  have hsum_le : ∑ i : ι, ∑ j : τ, ‖B i j‖ ^ 2 ≤ (Real.sqrt (R.card : ℝ) * M) ^ 2 := by
    rw [hsum_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg R.card)]
    calc ∑ i ∈ R, B.rowL2Norm i ^ 2
        ≤ ∑ _i ∈ R, M ^ 2 := Finset.sum_le_sum fun i hi ↦
          sq_le_sq' (by linarith [B.rowL2Norm_nonneg i]) (hM i hi)
      _ = (R.card : ℝ) * M ^ 2 := by simp [nsmul_eq_mul]
  exact hspec.trans (Real.sqrt_le_iff.mpr ⟨by positivity, hsum_le⟩)

/-- **Deterministic-$A$ sub-Gaussian matrix row-slice product bound**: if $D(\omega)$ is supported
on $R \times S$ and has independent centered $L^{\psi_2}(\mu)$ entries with $\|D_{il}\|_{\psi_2}
\le \sigma$ in each row $i \in R$, then for any deterministic $A \in \mathbb{R}^{\kappa \times
\tau}$,
$m \ge 2$, and $\alpha \ge 1$,
$$\mu_{\mathbb{R}}\bigl\{\|D(\omega) A\|_2 > \sqrt{128(2 + 2048\alpha)}\, \sigma
\sqrt{|R|\,|S| \log m}\, \|A\|_{2,\infty}\bigr\} \le |R|\, m^{-\alpha}.$$ -/
theorem measureReal_spectralNorm_sliceMul_det_gt_le_of_memOrliczPsi
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : Ω → Matrix ι κ ℝ) (R : Finset ι) (S : Finset κ)
    (hD_supp : ∀ ω i l, i ∉ R ∨ l ∉ S → D ω i l = 0)
    (hindep : ∀ i ∈ R, iIndepFun (fun (l : S) ω ↦ D ω i l.1) μ)
    (hmeas : ∀ i ∈ R, ∀ l ∈ S, AEStronglyMeasurable (fun ω ↦ D ω i l) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ i ∈ R, ∀ l ∈ S, MemOrliczPsi 2 (fun ω ↦ D ω i l) μ)
    (hle : ∀ i ∈ R, ∀ l ∈ S, psiOrliczNorm 2 (fun ω ↦ D ω i l) μ ≤ σ)
    (hmean : ∀ i ∈ R, ∀ l ∈ S, ∫ ω, D ω i l ∂μ = 0)
    (A : Matrix κ τ ℝ) {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (128 * (2 + 2048 * α)) * σ *
        Real.sqrt ((R.card : ℝ) * (S.card : ℝ) * Real.log m) * A.maxRowEuclideanNorm <
        Matrix.spectralNorm (D ω * A)} ≤
      (R.card : ℝ) * (m : ℝ) ^ (-α) := by
  classical
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  set C : ℝ := Real.sqrt (128 * (2 + 2048 * α))
  set RA : ℝ := A.maxRowEuclideanNorm
  have hRA_nonneg : 0 ≤ RA := by
    by_cases hκ : Nonempty κ
    · obtain ⟨l⟩ := hκ
      exact (A.rowL2Norm_nonneg l).trans (A.rowL2Norm_le_maxRowEuclideanNorm l)
    · have hκ_empty : IsEmpty κ := not_nonempty_iff.mp hκ
      dsimp [RA]
      rw [Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm]
      exact NNReal.coe_nonneg _
  set T_row : ℝ := C * σ * Real.sqrt ((S.card : ℝ) * Real.log m) * RA
  have hT_row_nonneg : 0 ≤ T_row := by positivity
  set T_full : ℝ := C * σ * Real.sqrt ((R.card : ℝ) * (S.card : ℝ) * Real.log m) * RA
  have hT_full_eq : T_full = Real.sqrt (R.card : ℝ) * T_row := by
    dsimp [T_full, T_row]
    rw [mul_assoc (R.card : ℝ), Real.sqrt_mul (Nat.cast_nonneg R.card)]
    ring
  have hsub_union : {ω | T_full < Matrix.spectralNorm (D ω * A)} ⊆
      ⋃ i ∈ R, {ω | T_row < (D ω * A).rowL2Norm i} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra! hnot
    have hrow_supp : ∀ i ∉ R, ∀ j : τ, (D ω * A) i j = 0 := fun i hi j ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hD_supp ω i l (Or.inl hi), zero_mul]
    have hspec_le := spectralNorm_le_sqrt_card_mul_of_row_support
      (D ω * A) R hrow_supp hT_row_nonneg hnot
    linarith [hT_full_eq]
  have hrow_bound : ∀ i ∈ R, μ.real {ω | T_row < (D ω * A).rowL2Norm i} ≤ (m : ℝ) ^ (-α) := by
    intro i hi
    let e : Fin S.card ≃ S := S.equivFin.symm
    let z_i : Ω → Fin S.card → ℝ := fun ω k ↦ D ω i (e k).1
    let A_S : Matrix (Fin S.card) τ ℝ := Matrix.of fun k j ↦ A (e k).1 j
    have hindep_i : iIndepFun (fun k ω ↦ z_i ω k) μ := (hindep i hi).precomp e.injective
    have hmeas_i : ∀ k, AEStronglyMeasurable (fun ω ↦ z_i ω k) μ :=
      fun k ↦ hmeas i hi (e k).1 (e k).2
    have hmem_i : ∀ k, MemOrliczPsi 2 (fun ω ↦ z_i ω k) μ :=
      fun k ↦ hmem i hi (e k).1 (e k).2
    have hle_i : ∀ k, psiOrliczNorm 2 (fun ω ↦ z_i ω k) μ ≤ σ :=
      fun k ↦ hle i hi (e k).1 (e k).2
    have hmean_i : ∀ k, ∫ ω, z_i ω k ∂μ = 0 :=
      fun k ↦ hmean i hi (e k).1 (e k).2
    have hAS_le : A_S.maxRowEuclideanNorm ≤ RA := by
      refine (A_S.maxRowEuclideanNorm_le_iff_rowL2Norm hRA_nonneg).mpr fun k ↦ ?_
      have hrow_eq : A_S.rowL2Norm k = A.rowL2Norm (e k).1 := by
        simp [Matrix.rowL2Norm_def, A_S]
      rw [hrow_eq]
      exact A.rowL2Norm_le_maxRowEuclideanNorm (e k).1
    have hnorm_eq : ∀ ω, (D ω * A).rowL2Norm i =
        Real.sqrt (∑ j : τ, (∑ k : Fin S.card, z_i ω k * A_S k j) ^ 2) := fun ω ↦ by
      rw [Matrix.rowL2Norm_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : κ ↦ l ∈ S)]
      have hzero : ∑ l ∈ Finset.univ.filter (fun l : κ ↦ l ∉ S), D ω i l * A l j = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rw [hD_supp ω i l (Or.inr (Finset.mem_filter.mp hl).2), zero_mul]
      rw [hzero, add_zero]
      have hfilt : Finset.univ.filter (fun l : κ ↦ l ∈ S) = S := by
        ext l
        simp
      rw [hfilt, ← Finset.sum_coe_sort S]
      exact (Equiv.sum_comp e (fun l : S ↦ D ω i l.1 * A l.1 j)).symm
    have hsub_i : {ω | T_row < (D ω * A).rowL2Norm i} ⊆
        {ω | C * σ * Real.sqrt ((S.card : ℝ) * Real.log m) * A_S.maxRowEuclideanNorm <
          Real.sqrt (∑ j : τ, (∑ k : Fin S.card, z_i ω k * A_S k j) ^ 2)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← hnorm_eq ω]
      have hle_thresh : C * σ * Real.sqrt ((S.card : ℝ) * Real.log m) * A_S.maxRowEuclideanNorm ≤
          T_row := by
        dsimp [T_row]
        exact mul_le_mul_of_nonneg_left hAS_le (by positivity)
      exact lt_of_le_of_lt hle_thresh hω
    have hbound_i := measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi_aux
      z_i hindep_i hmeas_i hσ hmem_i hle_i hmean_i A_S hm hα
    exact (measureReal_mono hsub_i (measure_ne_top μ _)).trans hbound_i
  calc μ.real {ω | T_full < Matrix.spectralNorm (D ω * A)}
      ≤ μ.real (⋃ i ∈ R, {ω | T_row < (D ω * A).rowL2Norm i}) :=
        measureReal_mono hsub_union (measure_ne_top μ _)
    _ ≤ ∑ i ∈ R, μ.real {ω | T_row < (D ω * A).rowL2Norm i} :=
        measureReal_biUnion_finset_le R _
    _ ≤ ∑ _i ∈ R, (m : ℝ) ^ (-α) := Finset.sum_le_sum hrow_bound
    _ = (R.card : ℝ) * (m : ℝ) ^ (-α) := by simp [nsmul_eq_mul]

/-- **Sub-Gaussian matrix row-slice product bound**: if $D : \Omega \to \mathbb{R}^{\iota \times
\kappa}$ is measurable, supported on $R \times S$, and has independent centered $L^{\psi_2}(\mu)$
entries with $\|D_{il}\|_{\psi_2} \le \sigma$ in each row $i \in R$, and $A : \Omega \to
\mathbb{R}^{\kappa \times \tau}$ is measurable and independent of $D$, then for $m \ge 2$ and
$\alpha \ge 1$,
$$\mu_{\mathbb{R}}\bigl\{\|D(\omega) A(\omega)\|_2 > \sqrt{128(2 + 2048\alpha)}\, \sigma
\sqrt{|R|\,|S| \log m}\, \|A(\omega)\|_{2,\infty}\bigr\} \le |R|\, m^{-\alpha}.$$ -/
theorem measureReal_spectralNorm_sliceMul_gt_le_of_memOrliczPsi
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : Ω → Matrix ι κ ℝ) (hD_meas : Measurable D)
    (R : Finset ι) (S : Finset κ)
    (hD_supp : ∀ ω i l, i ∉ R ∨ l ∉ S → D ω i l = 0)
    (hindep : ∀ i ∈ R, iIndepFun (fun (l : S) ω ↦ D ω i l.1) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hmem : ∀ i ∈ R, ∀ l ∈ S, MemOrliczPsi 2 (fun ω ↦ D ω i l) μ)
    (hle : ∀ i ∈ R, ∀ l ∈ S, psiOrliczNorm 2 (fun ω ↦ D ω i l) μ ≤ σ)
    (hmean : ∀ i ∈ R, ∀ l ∈ S, ∫ ω, D ω i l ∂μ = 0)
    (A : Ω → Matrix κ τ ℝ) (hA_meas : Measurable A)
    (hindep_DA : IndepFun D A μ)
    {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    μ.real {ω | Real.sqrt (128 * (2 + 2048 * α)) * σ *
        Real.sqrt ((R.card : ℝ) * (S.card : ℝ) * Real.log m) * (A ω).maxRowEuclideanNorm <
        Matrix.spectralNorm (D ω * A ω)} ≤
      (R.card : ℝ) * (m : ℝ) ^ (-α) := by
  let P : Matrix ι κ ℝ → Matrix κ τ ℝ → Prop := fun M₁ M₂ ↦
    Real.sqrt (128 * (2 + 2048 * α)) * σ *
      Real.sqrt ((R.card : ℝ) * (S.card : ℝ) * Real.log m) * M₂.maxRowEuclideanNorm <
      Matrix.spectralNorm (M₁ * M₂)
  have hf₁ : Measurable fun p : Matrix ι κ ℝ × Matrix κ τ ℝ ↦
      Real.sqrt (128 * (2 + 2048 * α)) * σ *
        Real.sqrt ((R.card : ℝ) * (S.card : ℝ) * Real.log m) * p.2.maxRowEuclideanNorm :=
    measurable_const.mul (measurable_maxRowEuclideanNorm.comp measurable_snd)
  have hf₂ : Measurable fun p : Matrix ι κ ℝ × Matrix κ τ ℝ ↦
      Matrix.spectralNorm (p.1 * p.2) :=
    measurable_spectralNorm.comp measurable_matrix_mul_prod
  have hP : MeasurableSet {p : Matrix ι κ ℝ × Matrix κ τ ℝ | P p.1 p.2} :=
    measurableSet_lt hf₁ hf₂
  refine measureReal_indepFun_le_of_forall_det hD_meas hA_meas hindep_DA
    hP (by positivity) fun M₂ ↦ ?_
  exact measureReal_spectralNorm_sliceMul_det_gt_le_of_memOrliczPsi
    D R S hD_supp hindep
    (fun i _ l _ ↦
      ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hD_meas)).aestronglyMeasurable)
    hσ hmem hle hmean M₂ hm hα

end MatrixRowBounds

/-! ### 4. Positive & Negative Non-Degenerate Examples -/

section Witnesses

private lemma iIndepFun_const {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ι → E) :
    iIndepFun (fun i (_ : Ω) ↦ c i) μ := by
  classical
  rw [iIndepFun_iff]
  intro S sets hsets
  have huniv_or_empty : ∀ i ∈ S, sets i = Set.univ ∨ sets i = ∅ := by
    intro i hi
    obtain ⟨t, _, ht⟩ := hsets i hi
    by_cases hc : c i ∈ t
    · left
      rw [← ht]
      ext ω
      simp [hc]
    · right
      rw [← ht]
      ext ω
      simp [hc]
  by_cases h : ∀ i ∈ S, sets i = Set.univ
  · have hinter : (⋂ i ∈ S, sets i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      exact fun i hi ↦ (h i hi).symm ▸ Set.mem_univ ω
    have hprod : (∏ i ∈ S, μ (sets i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [h i hi, measure_univ]
    rw [hinter, measure_univ, hprod]
  · push Not at h
    obtain ⟨i₀, hi₀, hne⟩ := h
    have hempty : sets i₀ = ∅ := (huniv_or_empty i₀ hi₀).resolve_left hne
    have hinter : (⋂ i ∈ S, sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, by rw [hempty]; simp⟩
    have hprod : (∏ i ∈ S, μ (sets i)) = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hempty, measure_empty])
    rw [hinter, measure_empty, hprod]

/-- **Positive non-degenerate example**: on `Fin 2 → Bool` equipped with
`rademacherProductMeasure (Fin 2)`, the symmetric Rademacher vector
`z ω i = if ω i then 1 else -1` and the $2 \times 2$ identity matrix $A = I_2$ ($m = 2$,
$\alpha = 1$) satisfy all independence, zero-mean, $\psi_2$-Orlicz, and sub-Gaussian MGF
hypotheses together with both concentration bounds. -/
theorem exists_nontrivial_rowVecMulMatrix_witness :
    ∃ (z : (Fin 2 → Bool) → Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ),
      Nontrivial (Fin 2 → Bool) ∧
      IsProbabilityMeasure (rademacherProductMeasure (Fin 2)) ∧
      A = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      A ≠ 0 ∧
      A.maxRowEuclideanNorm = 1 ∧
      0 < σ ∧
      iIndepFun (fun i ω ↦ z ω i) (rademacherProductMeasure (Fin 2)) ∧
      (∀ i : Fin 2, Measurable (fun ω ↦ z ω i)) ∧
      (∀ i : Fin 2, ∫ ω, z ω i ∂(rademacherProductMeasure (Fin 2)) = 0) ∧
      (∀ i : Fin 2, MemOrliczPsi 2 (fun ω ↦ z ω i) (rademacherProductMeasure (Fin 2)) ∧
        psiOrliczNorm 2 (fun ω ↦ z ω i) (rademacherProductMeasure (Fin 2)) = σ) ∧
      (∀ i : Fin 2, HasSubgaussianMGF (fun ω ↦ z ω i) ((1 : ℝ≥0) ^ 2)
        (rademacherProductMeasure (Fin 2))) ∧
      (rademacherProductMeasure (Fin 2)).real
          {ω | Real.sqrt (2 + 2048 * (1 : ℝ)) * (1 : ℝ) *
              Real.sqrt ((2 : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
            Real.sqrt (∑ j : Fin 2, (∑ i : Fin 2, z ω i * A i j) ^ 2)} ≤
          ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) ∧
      (rademacherProductMeasure (Fin 2)).real
          {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * σ *
              Real.sqrt ((2 : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
            Real.sqrt (∑ j : Fin 2, (∑ i : Fin 2, z ω i * A i j) ^ 2)} ≤
          ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
  let μ := rademacherProductMeasure (Fin 2)
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let z : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω i ↦ φ (ω i)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let σ : ℝ := 1 / Real.sqrt (Real.log 2)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hA0 : A ≠ 0 := one_ne_zero
  have hA_norm : A.maxRowEuclideanNorm = 1 := by
    have hle : A.maxRowEuclideanNorm ≤ 1 :=
      (A.maxRowEuclideanNorm_le_iff_rowL2Norm zero_le_one).mpr fun i ↦ by
        rw [Matrix.rowL2Norm_def, Fin.sum_univ_two]
        fin_cases i <;> norm_num [A]
    have hge : 1 ≤ A.maxRowEuclideanNorm := by
      have h0 := A.rowL2Norm_le_maxRowEuclideanNorm 0
      have hr0 : A.rowL2Norm 0 = 1 := by
        rw [Matrix.rowL2Norm_def, Fin.sum_univ_two]
        norm_num [A]
      linarith
    exact le_antisymm hle hge
  have hσ_pos : 0 < σ := div_pos zero_lt_one (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
  have hindep : iIndepFun (fun i ω ↦ z ω i) μ := by
    dsimp [μ]
    rw [rademacherProductMeasure_def]
    exact iIndepFun_pi fun _ ↦ hφ_meas.aemeasurable
  have hz_meas : ∀ i : Fin 2, Measurable (fun ω ↦ z ω i) :=
    fun i ↦ hφ_meas.comp (measurable_pi_apply i)
  have hz_mean : ∀ i : Fin 2, ∫ ω, z ω i ∂μ = 0 := fun i ↦ by
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    have hint : ∫ ω : Fin 2 → Bool, φ (ω i) ∂Measure.pi (fun _ : Fin 2 ↦ μ₀) =
        ∫ b, φ b ∂μ₀ := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable).symm
    dsimp [z, μ]
    rw [rademacherProductMeasure_def, hint]
    dsimp [μ₀, φ]
    rw [integral_bernoulliMeasure]
    norm_num
  have hz_abs : ∀ i : Fin 2, (fun ω ↦ |z ω i|) = fun _ ↦ (1 : ℝ) := fun i ↦ by
    ext ω
    dsimp [z, φ]
    cases ω i <;> norm_num
  have hz_psi : ∀ i : Fin 2,
      MemOrliczPsi 2 (fun ω ↦ z ω i) μ ∧ psiOrliczNorm 2 (fun ω ↦ z ω i) μ = σ :=
    fun i ↦ by
      have heq : eOrliczPsiNorm 2 (fun ω ↦ z ω i) μ = eOrliczPsiNorm 2 (fun _ ↦ (1 : ℝ)) μ := by
        rw [← eOrliczPsiNorm_abs 2 (fun ω ↦ z ω i) μ, hz_abs i]
      refine ⟨?_, ?_⟩
      · rw [memOrliczPsi_iff, heq, eOrliczPsiNorm_const two_pos]
        exact ENNReal.ofReal_ne_top
      · rw [psiOrliczNorm_def, heq, ← psiOrliczNorm_def, psiOrliczNorm_const two_pos, abs_one]
        dsimp [σ]
        rw [Real.sqrt_eq_rpow]
  have hz_sub : ∀ i : Fin 2, HasSubgaussianMGF (fun ω ↦ z ω i) ((1 : ℝ≥0) ^ 2) μ := fun i ↦ by
    rw [one_pow]
    exact hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero
      (hz_meas i).aemeasurable (ae_of_all _ fun ω ↦ by rw [congr_fun (hz_abs i) ω]) (hz_mean i)
  refine ⟨z, A, σ, inferInstance, inferInstance, rfl, hA0, hA_norm, hσ_pos, hindep, hz_meas,
    hz_mean, hz_psi, hz_sub, ?_, ?_⟩
  · exact measureReal_rowVecMulMatrix_norm_gt_le_of_hasSubgaussianMGF
      z hindep hz_sub A le_rfl le_rfl
  · exact measureReal_rowVecMulMatrix_norm_gt_le_of_memOrliczPsi
      z hindep (fun i ↦ (hz_meas i).aestronglyMeasurable) hσ_pos.le
      (fun i ↦ (hz_psi i).1) (fun i ↦ (hz_psi i).2.le) hz_mean A le_rfl le_rfl

/-- **Negative scale-necessity counterexample**: for the nonzero deterministic vector
$z(\omega) = (1, 0)$ and $A = I_2$, the Orlicz $\psi_2$ norm of $z_0$ is strictly positive, so the
concentration inequality fails when $\sigma = 0$. -/
theorem exists_nontrivial_rowVecMulMatrix_counterexample_of_sigma_zero :
    ∃ (z : (Fin 2 → Bool) → Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      iIndepFun (fun i ω ↦ z ω i) (rademacherProductMeasure (Fin 2)) ∧
      (∀ i : Fin 2, MemOrliczPsi 2 (fun ω ↦ z ω i) (rademacherProductMeasure (Fin 2))) ∧
      ¬ (∀ i : Fin 2, psiOrliczNorm 2 (fun ω ↦ z ω i) (rademacherProductMeasure (Fin 2)) ≤ 0) ∧
      ¬ ((rademacherProductMeasure (Fin 2)).real
          {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * (0 : ℝ) *
              Real.sqrt ((2 : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
            Real.sqrt (∑ j : Fin 2, (∑ i : Fin 2, z ω i * A i j) ^ 2)} ≤
          ((2 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
  let μ := rademacherProductMeasure (Fin 2)
  let z : (Fin 2 → Bool) → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hindep : iIndepFun (fun i ω ↦ z ω i) μ := iIndepFun_const _
  have hmem : ∀ i : Fin 2, MemOrliczPsi 2 (fun ω ↦ z ω i) μ := fun i ↦ by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const two_pos]
    exact ENNReal.ofReal_ne_top
  have hnot_le : ¬ (∀ i : Fin 2, psiOrliczNorm 2 (fun ω ↦ z ω i) μ ≤ 0) := by
    intro hle
    have h0 := hle 0
    have hnorm : psiOrliczNorm 2 (fun _ : Fin 2 → Bool ↦ (1 : ℝ)) μ =
        1 / (Real.log 2) ^ (1 / (2 : ℝ)) := by
      rw [psiOrliczNorm_const two_pos, abs_one]
    have hpos : 0 < psiOrliczNorm 2 (fun ω ↦ z ω 0) μ := by
      change 0 < psiOrliczNorm 2 (fun _ : Fin 2 → Bool ↦ (1 : ℝ)) μ
      rw [hnorm]
      exact div_pos zero_lt_one (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
    linarith
  have hfail : ¬ (μ.real {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * (0 : ℝ) *
      Real.sqrt ((2 : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
      Real.sqrt (∑ j : Fin 2, (∑ i : Fin 2, z ω i * A i j) ^ 2)} ≤
      ((2 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
    have huniv : {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * (0 : ℝ) *
        Real.sqrt ((2 : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
        Real.sqrt (∑ j : Fin 2, (∑ i : Fin 2, z ω i * A i j) ^ 2)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mul_zero, zero_mul]
      rw [Fin.sum_univ_two]
      norm_num [z, A]
    rw [huniv, probReal_univ]
    norm_num
  exact ⟨z, A, hindep, hmem, hnot_le, hfail⟩

/-- **Negative zero-mean necessity counterexample**: when coordinates are independent and in
$L^{\psi_2}(\mu)$ with $\|z_i\|_{\psi_2} \le \sigma$, dropping the zero-mean hypothesis
$\int z_i\,d\mu = 0$ invalidates the concentration bound for large dimension $n$ (with the
$n \times 1$ all-ones matrix $A$ having $\|A\|_{2,\infty} = 1$). -/
theorem exists_nontrivial_rowVecMulMatrix_counterexample_uncentered :
    ∃ (n : ℕ) (z : (Fin n → Bool) → Fin n → ℝ) (A : Matrix (Fin n) (Fin 1) ℝ) (σ : ℝ),
      0 < n ∧
      0 < σ ∧
      A.maxRowEuclideanNorm = 1 ∧
      iIndepFun (fun i ω ↦ z ω i) (rademacherProductMeasure (Fin n)) ∧
      (∀ i : Fin n, MemOrliczPsi 2 (fun ω ↦ z ω i) (rademacherProductMeasure (Fin n)) ∧
        psiOrliczNorm 2 (fun ω ↦ z ω i) (rademacherProductMeasure (Fin n)) ≤ σ) ∧
      (∀ i : Fin n, ∫ ω, z ω i ∂(rademacherProductMeasure (Fin n)) ≠ 0) ∧
      ¬ ((rademacherProductMeasure (Fin n)).real
          {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * σ *
              Real.sqrt ((n : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
            Real.sqrt (∑ j : Fin 1, (∑ i : Fin n, z ω i * A i j) ^ 2)} ≤
          ((2 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
  let n : ℕ := 262401
  let μ := rademacherProductMeasure (Fin n)
  let z : (Fin n → Bool) → Fin n → ℝ := fun _ _ ↦ 1
  let A : Matrix (Fin n) (Fin 1) ℝ := fun _ _ ↦ 1
  let σ : ℝ := 1 / Real.sqrt (Real.log 2)
  have hn_pos : 0 < n := by decide
  have hσ_pos : 0 < σ := div_pos zero_lt_one (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
  have hA_norm : A.maxRowEuclideanNorm = 1 := by
    have hle : A.maxRowEuclideanNorm ≤ 1 :=
      (A.maxRowEuclideanNorm_le_iff_rowL2Norm zero_le_one).mpr fun i ↦ by
        rw [Matrix.rowL2Norm_def, Fin.sum_univ_one]
        norm_num [A]
    have hge : 1 ≤ A.maxRowEuclideanNorm := by
      have h0 := A.rowL2Norm_le_maxRowEuclideanNorm ⟨0, hn_pos⟩
      have hr0 : A.rowL2Norm ⟨0, hn_pos⟩ = 1 := by
        rw [Matrix.rowL2Norm_def, Fin.sum_univ_one]
        norm_num [A]
      linarith
    exact le_antisymm hle hge
  have hindep : iIndepFun (fun i ω ↦ z ω i) μ := iIndepFun_const _
  have hpsi : ∀ i : Fin n, MemOrliczPsi 2 (fun ω ↦ z ω i) μ ∧
      psiOrliczNorm 2 (fun ω ↦ z ω i) μ ≤ σ := fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [memOrliczPsi_iff, eOrliczPsiNorm_const two_pos]
      exact ENNReal.ofReal_ne_top
    · rw [psiOrliczNorm_const two_pos, abs_one]
      dsimp [σ]
      rw [Real.sqrt_eq_rpow]
  have hmean : ∀ i : Fin n, ∫ ω, z ω i ∂μ ≠ 0 := fun i ↦ by
    simp [z]
  have hfail : ¬ (μ.real {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * σ *
      Real.sqrt ((n : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
      Real.sqrt (∑ j : Fin 1, (∑ i : Fin n, z ω i * A i j) ^ 2)} ≤
      ((2 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
    have hthresh_lt : Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * σ *
        Real.sqrt ((n : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm < (n : ℝ) := by
      rw [hA_norm, mul_one, Real.sqrt_mul (Nat.cast_nonneg n)]
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hcancel : σ * (Real.sqrt n * Real.sqrt (Real.log 2)) = Real.sqrt n := by
        dsimp [σ]
        field_simp [(Real.sqrt_pos.mpr hlog_pos).ne']
      have hassoc : Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * σ *
          (Real.sqrt n * Real.sqrt (Real.log (2 : ℕ))) =
          Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) *
            (σ * (Real.sqrt n * Real.sqrt (Real.log 2))) := by
        norm_num
        ring
      rw [hassoc, hcancel]
      have h1 : Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) < Real.sqrt n := by
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        norm_num [n]
      have h2 : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
      calc Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * Real.sqrt n
          < Real.sqrt n * Real.sqrt n := mul_lt_mul_of_pos_right h1 hsqrt_pos
        _ = (n : ℝ) := h2
    have huniv : {ω | Real.sqrt (128 * (2 + 2048 * (1 : ℝ))) * σ *
        Real.sqrt ((n : ℝ) * Real.log (2 : ℕ)) * A.maxRowEuclideanNorm <
        Real.sqrt (∑ j : Fin 1, (∑ i : Fin n, z ω i * A i j) ^ 2)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.sum_univ_one]
      have hrhs : Real.sqrt ((∑ i : Fin n, z ω i * A i 0) ^ 2) = (n : ℝ) := by
        simp [z, A, Real.sqrt_sq (Nat.cast_nonneg n)]
      rwa [hrhs]
    rw [huniv, probReal_univ]
    norm_num
  exact ⟨n, z, A, σ, hn_pos, hσ_pos, hA_norm, hindep, hpsi, hmean, hfail⟩

end Witnesses

end ProbabilityTheory

end
