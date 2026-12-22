module

public import PaperLib.Optimization.Control.PurifiedOutputCost
public import PaperLib.Optimization.FirstOrder.FrankWolfeVanishing

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Purified-Output GainNorm, Joint Lipschitz Regularity, and Strong Convexity

Euclidean Frobenius norm isomorphism, joint continuity, bounded-domain `LipschitzOnWith`
regularity, and uniform strong convexity for `Optimization.purifiedLinearCost`
(`PaperLib.Optimization.Control.PurifiedOutputCost`):

1. **Euclidean gain isomorphism**: `gainToEuclidean` (`Matrix (Fin T × m) (Fin T × p) ℝ ≃L[ℝ]
   EuclideanSpace ℝ ((Fin T × m) × (Fin T × p))`), proving `‖gainToEuclidean T m p K‖ ^ 2 =
   (Kᵀ * K).trace` and `‖K‖ ≤ ‖gainToEuclidean T m p K‖`.
2. **Continuity and bounded-domain Lipschitz bounds**: `continuous_purifiedLinearCost`,
   `exists_lipschitzOnWith_purifiedCostMats`, and `exists_lipschitzOnWith_purifiedLinearCost` on
   bounded subsets `X ×ˢ Y`.
3. **Concavity, convexity, and strong convexity**: `concaveOn_purifiedLinearCost_cov`,
   `convexOn_purifiedLinearCost_gain`, `posDef_forall_exists_algebraMap_le`, and
   `strongConvexOn_purifiedLinearCost_euclidean` with modulus `2 * μR * μw` when `R t ≥ μR • 1`
   and `Sw ≥ μw • 1`, plus a concrete `Fin 1` strong-convexity witness.

## Main declarations

- `Optimization.gainToEuclidean`, `Optimization.norm_gainToEuclidean_sq`,
  `Optimization.norm_le_norm_gainToEuclidean`, `Optimization.abs_trace_mul_le_card_sq`
- `Optimization.continuous_purifiedLinearCost`,
  `Optimization.exists_lipschitzOnWith_purifiedCostMats`,
  `Optimization.exists_lipschitzOnWith_purifiedLinearCost`
- `Optimization.concaveOn_purifiedLinearCost_cov`,
  `Optimization.convexOn_purifiedLinearCost_gain`,
  `Optimization.posDef_forall_exists_algebraMap_le`,
  `Optimization.strongConvexOn_purifiedLinearCost_euclidean`,
  `Optimization.exists_strongConvexOn_purifiedLinearCost_fin_one_witness`

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise MatrixOrder NNReal

namespace Optimization

variable {T : ℕ} {n m p : Type*}

/-- Continuous linear isomorphism flattening `K : Matrix (Fin T × m) (Fin T × p) ℝ` into the
Frobenius space `EuclideanSpace ℝ ((Fin T × m) × (Fin T × p))`. -/
def gainToEuclidean (T : ℕ) (m p : Type*) [Fintype m] [Fintype p] :
    Matrix (Fin T × m) (Fin T × p) ℝ ≃L[ℝ] EuclideanSpace ℝ ((Fin T × m) × (Fin T × p)) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LinearMap.mkContinuous
      { toFun := fun K ↦ toLp 2 fun q : (Fin T × m) × (Fin T × p) ↦ K q.1 q.2
        map_add' := fun _ _ ↦ by ext q; rfl
        map_smul' := fun _ _ ↦ by ext q; rfl }
      (Real.sqrt (Fintype.card ((Fin T × m) × (Fin T × p))))
      fun K ↦ by
        have hsq : ‖(toLp 2 fun q : (Fin T × m) × (Fin T × p) ↦ K q.1 q.2 :
            EuclideanSpace ℝ ((Fin T × m) × (Fin T × p)))‖ ^ 2 ≤
            (Fintype.card ((Fin T × m) × (Fin T × p)) : ℝ) * ‖K‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          calc ∑ q : (Fin T × m) × (Fin T × p),
                ((toLp 2 fun r : (Fin T × m) × (Fin T × p) ↦ K r.1 r.2).ofLp q) ^ 2
              = ∑ q : (Fin T × m) × (Fin T × p), ‖K q.1 q.2‖ ^ 2 :=
                Finset.sum_congr rfl fun q _ ↦ by
                  change (K q.1 q.2) ^ 2 = ‖K q.1 q.2‖ ^ 2
                  rw [Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ _ : (Fin T × m) × (Fin T × p), ‖K‖ ^ 2 :=
                Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                  (Matrix.norm_apply_le_norm K (i := q.1) (j := q.2)) 2
            _ = (Fintype.card ((Fin T × m) × (Fin T × p)) : ℝ) * ‖K‖ ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hrhs : (Fintype.card ((Fin T × m) × (Fin T × p)) : ℝ) * ‖K‖ ^ 2 =
            (Real.sqrt (Fintype.card ((Fin T × m) × (Fin T × p))) * ‖K‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
          (hsq.trans_eq hrhs))
    (LinearMap.mkContinuous
      { toFun := fun z a b ↦ z.ofLp (a, b)
        map_add' := fun _ _ ↦ by ext a b; rfl
        map_smul' := fun _ _ ↦ by ext a b; rfl }
      1
      fun z ↦ by
        rw [one_mul]
        refine (Matrix.norm_le_iff (norm_nonneg z)).mpr fun a b ↦ ?_
        have hle : ‖z.ofLp (a, b)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]
          exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (z.ofLp q)) (Finset.mem_univ (a, b))
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg z) two_ne_zero).mp hle)
    (by ext z q; rfl)
    (by ext K a b; rfl)

/-- Coordinate evaluation of `gainToEuclidean`. -/
@[simp, grind =] lemma gainToEuclidean_apply [Fintype m] [Fintype p]
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) (q : (Fin T × m) × (Fin T × p)) :
    (gainToEuclidean T m p K).ofLp q = K q.1 q.2 := by
  rw [gainToEuclidean]; rfl

/-- Coordinate evaluation of `(gainToEuclidean T m p).symm`. -/
@[simp, grind =] lemma gainToEuclidean_symm_apply [Fintype m] [Fintype p]
    (z : EuclideanSpace ℝ ((Fin T × m) × (Fin T × p))) (a : Fin T × m) (b : Fin T × p) :
    (gainToEuclidean T m p).symm z a b = z.ofLp (a, b) := by
  rw [gainToEuclidean]; rfl

/-- Squared Euclidean norm of `gainToEuclidean T m p K` equals `(Kᵀ * K).trace`. -/
lemma norm_gainToEuclidean_sq [Fintype m] [Fintype p]
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    ‖gainToEuclidean T m p K‖ ^ 2 = (Kᵀ * K).trace := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [gainToEuclidean_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Elementwise norm of `K` is bounded by its Frobenius norm `‖gainToEuclidean T m p K‖`. -/
lemma norm_le_norm_gainToEuclidean [Fintype m] [Fintype p]
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    ‖K‖ ≤ ‖gainToEuclidean T m p K‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun a b ↦ ?_
  have hle : ‖K a b‖ ^ 2 ≤ ‖gainToEuclidean T m p K‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simpa only [gainToEuclidean_apply] using
      Finset.single_le_sum (fun q _ ↦ sq_nonneg ((gainToEuclidean T m p K).ofLp q))
        (Finset.mem_univ (a, b))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle

private lemma norm_matrix_le_iff {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℝ} {c : ℝ}
    (hc : 0 ≤ c) : ‖M‖ ≤ c ↔ ∀ i j, |M i j| ≤ c := by
  rw [Matrix.norm_le_iff hc]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [Real.norm_eq_abs]

private lemma norm_matrix_transpose_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖Mᵀ‖ ≤ ‖M‖ :=
  (norm_matrix_le_iff (norm_nonneg M)).mpr fun i j ↦ by
    simpa only [Matrix.transpose_apply, Real.norm_eq_abs] using
      Matrix.norm_apply_le_norm M (i := j) (j := i)

private lemma norm_matrix_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    ‖M * N‖ ≤ (Fintype.card β : ℝ) * ‖M‖ * ‖N‖ := by
  refine (norm_matrix_le_iff (by positivity)).mpr fun i j ↦ ?_
  rw [Matrix.mul_apply]
  calc |∑ k : β, M i k * N k j|
      ≤ ∑ k : β, |M i k * N k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : β, ‖M‖ * ‖N‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M)
          (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm N)
          (abs_nonneg _) (norm_nonneg M)
    _ = (Fintype.card β : ℝ) * ‖M‖ * ‖N‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Entrywise trace-product bound `|(M * N).trace| ≤ (card α)^2 * ‖M‖ * ‖N‖`. -/
lemma abs_trace_mul_le_card_sq {α : Type*} [Fintype α] (M N : Matrix α α ℝ) :
    |(M * N).trace| ≤ (Fintype.card α : ℝ) ^ 2 * ‖M‖ * ‖N‖ := by
  rw [Matrix.trace]
  calc |∑ i : α, (M * N).diag i|
      ≤ ∑ i : α, |(M * N) i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : α, ‖M * N‖ := Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (M * N) (i := i) (j := i)
    _ = (Fintype.card α : ℝ) * ‖M * N‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * ‖M‖ * ‖N‖) :=
        mul_le_mul_of_nonneg_left (norm_matrix_mul_le M N) (Nat.cast_nonneg _)
    _ = (Fintype.card α : ℝ) ^ 2 * ‖M‖ * ‖N‖ := by ring

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hs : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_insert ha]
      exact (hf a).add ih
  exact hs Finset.univ

private lemma continuous_matrix_mul {α β γ : Type*} [Fintype β] :
    Continuous fun p : Matrix α β ℝ × Matrix β γ ℝ ↦ p.1 * p.2 :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_sum_univ fun k ↦ by
      have h1 : Continuous fun p : Matrix α β ℝ × Matrix β γ ℝ ↦ p.1 i k :=
        (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
      have h2 : Continuous fun p : Matrix α β ℝ × Matrix β γ ℝ ↦ p.2 k j :=
        (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
      exact h1.mul h2

private lemma continuous_matrix_trace {α : Type*} [Fintype α] :
    Continuous (Matrix.trace : Matrix α α ℝ → ℝ) :=
  continuous_sum_univ fun i ↦ (continuous_apply i).comp (continuous_apply i)

private lemma continuous_quadSandwich {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (L₁ : Matrix α β ℝ) (L₂ : Matrix γ δ ℝ) (M₀ : Matrix α δ ℝ) (Qbar : Matrix α α ℝ) :
    Continuous fun K : Matrix β γ ℝ ↦ (L₁ * K * L₂ + M₀)ᵀ * Qbar * (L₁ * K * L₂ + M₀) := by
  have hAff : Continuous fun K : Matrix β γ ℝ ↦ L₁ * K * L₂ + M₀ :=
    ((continuous_matrix_mul.comp ((continuous_matrix_mul.comp
      (continuous_const.prodMk continuous_id)).prodMk continuous_const)).add continuous_const)
  exact continuous_matrix_mul.comp
    ((continuous_matrix_mul.comp (hAff.matrix_transpose.prodMk continuous_const)).prodMk hAff)

/-- Joint continuity of `purifiedLinearCost` in `(K, Sx, Sv, Sw)`. -/
theorem continuous_purifiedLinearCost [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ) :
    Continuous fun q : Matrix (Fin T × m) (Fin T × p) ℝ ×
        (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) ↦
      purifiedLinearCost P Q R A B C q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  classical
  let Im : Matrix (Fin T × m) (Fin T × m) ℝ := 1
  let Ip : Matrix (Fin T × p) (Fin T × p) ℝ := 1
  have hPx : Continuous (purifiedInitStateCostMat P Q R A B C) := by
    have heq : purifiedInitStateCostMat P Q R A B C = fun K ↦
        (Im * K * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ * batchInputCostMatrix R *
          (Im * K * (batchObsMatrix C * batchStateMatrix A) + 0) +
        (batchInputMatrix A B * K * (batchObsMatrix C * batchStateMatrix A) +
          batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * K * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A) := by
      funext K; rw [purifiedInitStateCostMat_def]
      simp only [Im, Matrix.one_mul, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_assoc]
    rw [heq]; exact (continuous_quadSandwich _ _ _ _).add (continuous_quadSandwich _ _ _ _)
  have hPV : Continuous (purifiedProcessTrajectoryCostMat P Q R A B C) := by
    have heq : purifiedProcessTrajectoryCostMat P Q R A B C = fun K ↦
        (Im * K * (batchObsMatrix C * batchProcessMatrix A) + 0)ᵀ * batchInputCostMatrix R *
          (Im * K * (batchObsMatrix C * batchProcessMatrix A) + 0) +
        (batchInputMatrix A B * K * (batchObsMatrix C * batchProcessMatrix A) +
          batchProcessMatrix A)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * K * (batchObsMatrix C * batchProcessMatrix A) +
            batchProcessMatrix A) := by
      funext K; rw [purifiedProcessTrajectoryCostMat_def]
      simp only [Im, Matrix.one_mul, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_assoc]
    rw [heq]; exact (continuous_quadSandwich _ _ _ _).add (continuous_quadSandwich _ _ _ _)
  have hPW : Continuous (purifiedMeasTrajectoryCostMat P Q R A B :
      Matrix (Fin T × m) (Fin T × p) ℝ → Matrix (Fin T × p) (Fin T × p) ℝ) := by
    have heq : (purifiedMeasTrajectoryCostMat P Q R A B :
        Matrix (Fin T × m) (Fin T × p) ℝ → Matrix (Fin T × p) (Fin T × p) ℝ) = fun K ↦
        (Im * K * Ip + 0)ᵀ * batchInputCostMatrix R * (Im * K * Ip + 0) +
        (batchInputMatrix A B * K * Ip + 0)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * K * Ip + 0) := by
      funext K; rw [purifiedMeasTrajectoryCostMat_def]
      simp only [Im, Ip, Matrix.one_mul, Matrix.mul_one, add_zero]
    rw [heq]; exact (continuous_quadSandwich _ _ _ _).add (continuous_quadSandwich _ _ _ _)
  have hPv : Continuous (purifiedProcessCostMat P Q R A B C) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [purifiedProcessCostMat_apply]
      exact continuous_sum_univ fun t ↦
        (continuous_apply (t, j)).comp ((continuous_apply (t, i)).comp hPV)
  have hPw : Continuous (purifiedMeasCostMat P Q R A B :
      Matrix (Fin T × m) (Fin T × p) ℝ → Matrix p p ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [purifiedMeasCostMat_apply]
      exact continuous_sum_univ fun t ↦
        (continuous_apply (t, j)).comp ((continuous_apply (t, i)).comp hPW)
  have heq : (fun q : Matrix (Fin T × m) (Fin T × p) ℝ ×
        (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) ↦
      purifiedLinearCost P Q R A B C q.1 q.2.1 q.2.2.1 q.2.2.2) = fun q ↦
      (purifiedInitStateCostMat P Q R A B C q.1 * q.2.1).trace +
        (purifiedProcessCostMat P Q R A B C q.1 * q.2.2.1).trace +
        (purifiedMeasCostMat P Q R A B q.1 * q.2.2.2).trace :=
    funext fun q ↦ purifiedLinearCost_def P Q R A B C q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [heq]
  exact (((continuous_matrix_trace.comp (continuous_matrix_mul.comp
      ((hPx.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))).add
    (continuous_matrix_trace.comp (continuous_matrix_mul.comp
      ((hPv.comp continuous_fst).prodMk (continuous_fst.comp (continuous_snd.comp
        continuous_snd)))))).add
    (continuous_matrix_trace.comp (continuous_matrix_mul.comp
      ((hPw.comp continuous_fst).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))))

private lemma exists_lipschitzOnWith_quadSandwich {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (L₁ : Matrix α β ℝ) (L₂ : Matrix γ δ ℝ) (M₀ : Matrix α δ ℝ) (Qbar : Matrix α α ℝ)
    {X : Set (Matrix β γ ℝ)} (hX : Bornology.IsBounded X) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun K : Matrix β γ ℝ ↦ (L₁ * K * L₂ + M₀)ᵀ * Qbar * (L₁ * K * L₂ + M₀)) X := by
  obtain ⟨RK, hRK_sub⟩ := hX.subset_closedBall 0
  let RK' : ℝ := max RK 0
  have hRK : ∀ K ∈ X, ‖K‖ ≤ RK' := fun K hK ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hRK_sub hK : ‖K‖ ≤ RK).trans
      (le_max_left _ _)
  let cL : ℝ := (Fintype.card γ : ℝ) * ((Fintype.card β : ℝ) * ‖L₁‖) * ‖L₂‖
  let cX : ℝ := cL * RK' + ‖M₀‖
  let Lval : ℝ := 2 * ((Fintype.card α : ℝ) ^ 2 * cX * ‖Qbar‖ * cL)
  let Lnn : ℝ≥0 := ⟨Lval, by positivity⟩
  refine ⟨Lnn, lipschitzOnWith_iff_norm_sub_le.mpr fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
  let X₁ := L₁ * K₁ * L₂ + M₀
  let X₂ := L₁ * K₂ * L₂ + M₀
  have haff_bd : ∀ K, ‖K‖ ≤ RK' → ‖L₁ * K * L₂ + M₀‖ ≤ cX := fun K hKn ↦ by
    calc ‖L₁ * K * L₂ + M₀‖
        ≤ ‖L₁ * K * L₂‖ + ‖M₀‖ := norm_add_le _ _
      _ ≤ (Fintype.card γ : ℝ) * ‖L₁ * K‖ * ‖L₂‖ + ‖M₀‖ :=
          add_le_add_left (norm_matrix_mul_le _ _) _
      _ ≤ (Fintype.card γ : ℝ) * ((Fintype.card β : ℝ) * ‖L₁‖ * ‖K‖) * ‖L₂‖ + ‖M₀‖ := by
          gcongr; exact norm_matrix_mul_le L₁ K
      _ ≤ cL * RK' + ‖M₀‖ := by
          have : (Fintype.card γ : ℝ) * ((Fintype.card β : ℝ) * ‖L₁‖ * ‖K‖) * ‖L₂‖ =
              cL * ‖K‖ := by dsimp only [cL]; ring
          rw [this]; gcongr
  have hX₁ : ‖X₁‖ ≤ cX := haff_bd K₁ (hRK K₁ hK₁)
  have hX₂ : ‖X₂‖ ≤ cX := haff_bd K₂ (hRK K₂ hK₂)
  have hdX : ‖X₁ - X₂‖ ≤ cL * ‖K₁ - K₂‖ := by
    have heq : X₁ - X₂ = L₁ * (K₁ - K₂) * L₂ := by
      dsimp only [X₁, X₂]; rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [heq]
    calc ‖L₁ * (K₁ - K₂) * L₂‖
        ≤ (Fintype.card γ : ℝ) * ‖L₁ * (K₁ - K₂)‖ * ‖L₂‖ := norm_matrix_mul_le _ _
      _ ≤ (Fintype.card γ : ℝ) * ((Fintype.card β : ℝ) * ‖L₁‖ * ‖K₁ - K₂‖) * ‖L₂‖ := by
          gcongr; exact norm_matrix_mul_le L₁ (K₁ - K₂)
      _ = cL * ‖K₁ - K₂‖ := by dsimp only [cL]; ring
  have hdiff : X₁ᵀ * Qbar * X₁ - X₂ᵀ * Qbar * X₂ =
      (X₁ - X₂)ᵀ * Qbar * X₁ + X₂ᵀ * Qbar * (X₁ - X₂) := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hterm1 : ‖(X₁ - X₂)ᵀ * Qbar * X₁‖ ≤
      (Fintype.card α : ℝ) ^ 2 * cX * ‖Qbar‖ * (cL * ‖K₁ - K₂‖) := by
    calc ‖(X₁ - X₂)ᵀ * Qbar * X₁‖
        ≤ (Fintype.card α : ℝ) * ‖(X₁ - X₂)ᵀ * Qbar‖ * ‖X₁‖ := norm_matrix_mul_le _ _
      _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * ‖(X₁ - X₂)ᵀ‖ * ‖Qbar‖) * cX := by
          gcongr; exact norm_matrix_mul_le _ _
      _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * (cL * ‖K₁ - K₂‖) * ‖Qbar‖) * cX := by
          have hcX_nn : 0 ≤ cX := (norm_nonneg X₁).trans hX₁
          gcongr
          exact (norm_matrix_transpose_le _).trans hdX
      _ = (Fintype.card α : ℝ) ^ 2 * cX * ‖Qbar‖ * (cL * ‖K₁ - K₂‖) := by ring
  have hterm2 : ‖X₂ᵀ * Qbar * (X₁ - X₂)‖ ≤
      (Fintype.card α : ℝ) ^ 2 * cX * ‖Qbar‖ * (cL * ‖K₁ - K₂‖) := by
    calc ‖X₂ᵀ * Qbar * (X₁ - X₂)‖
        ≤ (Fintype.card α : ℝ) * ‖X₂ᵀ * Qbar‖ * ‖X₁ - X₂‖ := norm_matrix_mul_le _ _
      _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * ‖X₂ᵀ‖ * ‖Qbar‖) *
          (cL * ‖K₁ - K₂‖) := by
          have hcL_nn : 0 ≤ cL * ‖K₁ - K₂‖ := (norm_nonneg _).trans hdX
          gcongr; exact norm_matrix_mul_le _ _
      _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * cX * ‖Qbar‖) *
          (cL * ‖K₁ - K₂‖) := by
          have hcL_nn : 0 ≤ cL * ‖K₁ - K₂‖ := (norm_nonneg _).trans hdX
          gcongr
          exact (norm_matrix_transpose_le _).trans hX₂
      _ = (Fintype.card α : ℝ) ^ 2 * cX * ‖Qbar‖ * (cL * ‖K₁ - K₂‖) := by ring
  change ‖X₁ᵀ * Qbar * X₁ - X₂ᵀ * Qbar * X₂‖ ≤ Lval * ‖K₁ - K₂‖
  rw [hdiff]
  calc ‖(X₁ - X₂)ᵀ * Qbar * X₁ + X₂ᵀ * Qbar * (X₁ - X₂)‖
      ≤ ‖(X₁ - X₂)ᵀ * Qbar * X₁‖ + ‖X₂ᵀ * Qbar * (X₁ - X₂)‖ := norm_add_le _ _
    _ ≤ Lval * ‖K₁ - K₂‖ := by dsimp only [Lval]; linarith

/-- Uniform `LipschitzOnWith` bound for all three purified cost matrices on any bounded gain set
`X`. -/
theorem exists_lipschitzOnWith_purifiedCostMats [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)} (hX : Bornology.IsBounded X) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (purifiedInitStateCostMat P Q R A B C) X ∧
      LipschitzOnWith L (purifiedProcessCostMat P Q R A B C) X ∧
      LipschitzOnWith L (purifiedMeasCostMat P Q R A B :
        Matrix (Fin T × m) (Fin T × p) ℝ → Matrix p p ℝ) X := by
  classical
  let Im : Matrix (Fin T × m) (Fin T × m) ℝ := 1
  let Ip : Matrix (Fin T × p) (Fin T × p) ℝ := 1
  obtain ⟨Lx₁, hLx₁⟩ := exists_lipschitzOnWith_quadSandwich
    Im (batchObsMatrix C * batchStateMatrix A) 0 (batchInputCostMatrix R) hX
  obtain ⟨Lx₂, hLx₂⟩ := exists_lipschitzOnWith_quadSandwich (batchInputMatrix A B)
    (batchObsMatrix C * batchStateMatrix A) (batchStateMatrix A) (batchStateCostMatrix P Q) hX
  obtain ⟨Lv₁, hLv₁⟩ := exists_lipschitzOnWith_quadSandwich
    Im (batchObsMatrix C * batchProcessMatrix A) 0 (batchInputCostMatrix R) hX
  obtain ⟨Lv₂, hLv₂⟩ := exists_lipschitzOnWith_quadSandwich (batchInputMatrix A B)
    (batchObsMatrix C * batchProcessMatrix A) (batchProcessMatrix A) (batchStateCostMatrix P Q) hX
  obtain ⟨Lw₁, hLw₁⟩ := exists_lipschitzOnWith_quadSandwich
    Im Ip 0 (batchInputCostMatrix R) hX
  obtain ⟨Lw₂, hLw₂⟩ := exists_lipschitzOnWith_quadSandwich (batchInputMatrix A B)
    Ip 0 (batchStateCostMatrix P Q) hX
  have hPx : LipschitzOnWith (Lx₁ + Lx₂) (purifiedInitStateCostMat P Q R A B C) X := by
    have heq : purifiedInitStateCostMat P Q R A B C = fun K ↦
        (Im * K * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ * batchInputCostMatrix R *
          (Im * K * (batchObsMatrix C * batchStateMatrix A) + 0) +
        (batchInputMatrix A B * K * (batchObsMatrix C * batchStateMatrix A) +
          batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * K * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A) := by
      funext K; rw [purifiedInitStateCostMat_def]
      simp only [Im, Matrix.one_mul, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_assoc]
    rw [heq]; exact hLx₁.add hLx₂
  have hPV : LipschitzOnWith (Lv₁ + Lv₂) (purifiedProcessTrajectoryCostMat P Q R A B C) X := by
    have heq : purifiedProcessTrajectoryCostMat P Q R A B C = fun K ↦
        (Im * K * (batchObsMatrix C * batchProcessMatrix A) + 0)ᵀ * batchInputCostMatrix R *
          (Im * K * (batchObsMatrix C * batchProcessMatrix A) + 0) +
        (batchInputMatrix A B * K * (batchObsMatrix C * batchProcessMatrix A) +
          batchProcessMatrix A)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * K * (batchObsMatrix C * batchProcessMatrix A) +
            batchProcessMatrix A) := by
      funext K; rw [purifiedProcessTrajectoryCostMat_def]
      simp only [Im, Matrix.one_mul, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_assoc]
    rw [heq]; exact hLv₁.add hLv₂
  have hPW : LipschitzOnWith (Lw₁ + Lw₂) (purifiedMeasTrajectoryCostMat P Q R A B :
      Matrix (Fin T × m) (Fin T × p) ℝ → Matrix (Fin T × p) (Fin T × p) ℝ) X := by
    have heq : (purifiedMeasTrajectoryCostMat P Q R A B :
        Matrix (Fin T × m) (Fin T × p) ℝ → Matrix (Fin T × p) (Fin T × p) ℝ) = fun K ↦
        (Im * K * Ip + 0)ᵀ * batchInputCostMatrix R * (Im * K * Ip + 0) +
        (batchInputMatrix A B * K * Ip + 0)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * K * Ip + 0) := by
      funext K; rw [purifiedMeasTrajectoryCostMat_def]
      simp only [Im, Ip, Matrix.one_mul, Matrix.mul_one, add_zero]
    rw [heq]; exact hLw₁.add hLw₂
  have hPv : LipschitzOnWith ((T : ℝ≥0) * (Lv₁ + Lv₂)) (purifiedProcessCostMat P Q R A B C) X := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro K₁ hK₁ K₂ hK₂
    refine (norm_matrix_le_iff (by positivity)).mpr fun i j ↦ ?_
    rw [Matrix.sub_apply, purifiedProcessCostMat_apply, purifiedProcessCostMat_apply,
      ← Finset.sum_sub_distrib]
    calc |∑ t : Fin T, (purifiedProcessTrajectoryCostMat P Q R A B C K₁ (t, i) (t, j) -
            purifiedProcessTrajectoryCostMat P Q R A B C K₂ (t, i) (t, j))|
        ≤ ∑ t : Fin T, |purifiedProcessTrajectoryCostMat P Q R A B C K₁ (t, i) (t, j) -
            purifiedProcessTrajectoryCostMat P Q R A B C K₂ (t, i) (t, j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin T, ‖purifiedProcessTrajectoryCostMat P Q R A B C K₁ -
            purifiedProcessTrajectoryCostMat P Q R A B C K₂‖ :=
          Finset.sum_le_sum fun t _ ↦ by
            simpa [Matrix.sub_apply, Real.norm_eq_abs] using Matrix.norm_apply_le_norm
              (purifiedProcessTrajectoryCostMat P Q R A B C K₁ -
                purifiedProcessTrajectoryCostMat P Q R A B C K₂) (i := (t, i)) (j := (t, j))
      _ ≤ ∑ _ : Fin T, ((Lv₁ + Lv₂ : ℝ≥0) : ℝ) * ‖K₁ - K₂‖ :=
          Finset.sum_le_sum fun _ _ ↦ hPV.norm_sub_le hK₁ hK₂
      _ = (((T : ℝ≥0) * (Lv₁ + Lv₂) : ℝ≥0) : ℝ) * ‖K₁ - K₂‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hPw : LipschitzOnWith ((T : ℝ≥0) * (Lw₁ + Lw₂)) (purifiedMeasCostMat P Q R A B :
      Matrix (Fin T × m) (Fin T × p) ℝ → Matrix p p ℝ) X := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro K₁ hK₁ K₂ hK₂
    refine (norm_matrix_le_iff (by positivity)).mpr fun i j ↦ ?_
    rw [Matrix.sub_apply, purifiedMeasCostMat_apply, purifiedMeasCostMat_apply,
      ← Finset.sum_sub_distrib]
    calc |∑ t : Fin T, (purifiedMeasTrajectoryCostMat P Q R A B K₁ (t, i) (t, j) -
            purifiedMeasTrajectoryCostMat P Q R A B K₂ (t, i) (t, j))|
        ≤ ∑ t : Fin T, |purifiedMeasTrajectoryCostMat P Q R A B K₁ (t, i) (t, j) -
            purifiedMeasTrajectoryCostMat P Q R A B K₂ (t, i) (t, j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin T, ‖purifiedMeasTrajectoryCostMat P Q R A B K₁ -
            purifiedMeasTrajectoryCostMat P Q R A B K₂‖ :=
          Finset.sum_le_sum fun t _ ↦ by
            simpa [Matrix.sub_apply, Real.norm_eq_abs] using Matrix.norm_apply_le_norm
              (purifiedMeasTrajectoryCostMat P Q R A B K₁ -
                purifiedMeasTrajectoryCostMat P Q R A B K₂) (i := (t, i)) (j := (t, j))
      _ ≤ ∑ _ : Fin T, ((Lw₁ + Lw₂ : ℝ≥0) : ℝ) * ‖K₁ - K₂‖ :=
          Finset.sum_le_sum fun _ _ ↦ hPW.norm_sub_le hK₁ hK₂
      _ = (((T : ℝ≥0) * (Lw₁ + Lw₂) : ℝ≥0) : ℝ) * ‖K₁ - K₂‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  let L := max (Lx₁ + Lx₂) (max ((T : ℝ≥0) * (Lv₁ + Lv₂)) ((T : ℝ≥0) * (Lw₁ + Lw₂)))
  exact ⟨L, hPx.weaken (le_max_left _ _),
    hPv.weaken ((le_max_left _ _).trans (le_max_right _ _)),
    hPw.weaken ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma abs_trace_mul_sub_le {α : Type*} [Fintype α]
    (M₁ M₂ S₁ S₂ : Matrix α α ℝ) {LM RY' BM d : ℝ}
    (hLM_nn : 0 ≤ LM) (hd_nn : 0 ≤ d) (hBM_nn : 0 ≤ BM)
    (hdM : ‖M₁ - M₂‖ ≤ LM * d) (hS₁ : ‖S₁‖ ≤ RY') (hM₂ : ‖M₂‖ ≤ BM) (hdS : ‖S₁ - S₂‖ ≤ d) :
    |(M₁ * S₁).trace - (M₂ * S₂).trace| ≤
      (Fintype.card α : ℝ) ^ 2 * (LM * RY' + BM) * d := by
  have heq : (M₁ * S₁).trace - (M₂ * S₂).trace =
      ((M₁ - M₂) * S₁).trace + (M₂ * (S₁ - S₂)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
  rw [heq]
  have t1 : |((M₁ - M₂) * S₁).trace| ≤ (Fintype.card α : ℝ) ^ 2 * (LM * d) * RY' :=
    (abs_trace_mul_le_card_sq _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hdM (sq_nonneg _)) hS₁ (norm_nonneg _)
        (by positivity))
  have t2 : |(M₂ * (S₁ - S₂)).trace| ≤ (Fintype.card α : ℝ) ^ 2 * BM * d :=
    (abs_trace_mul_le_card_sq _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hM₂ (sq_nonneg _)) hdS (norm_nonneg _)
        (by positivity))
  calc |((M₁ - M₂) * S₁).trace + (M₂ * (S₁ - S₂)).trace|
      ≤ |((M₁ - M₂) * S₁).trace| + |(M₂ * (S₁ - S₂)).trace| := abs_add_le _ _
    _ ≤ (Fintype.card α : ℝ) ^ 2 * (LM * RY' + BM) * d := by linarith

/-- Joint `LipschitzOnWith` regularity of `purifiedLinearCost` on any bounded product `X ×ˢ Y`. -/
theorem exists_lipschitzOnWith_purifiedLinearCost [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)}
    {Y : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (Function.uncurry fun K (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) ↦
        purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2) (X ×ˢ Y) := by
  obtain ⟨LM, hLx, hPv, hPw⟩ := exists_lipschitzOnWith_purifiedCostMats P Q R A B C hX
  obtain ⟨RY, hRY_sub⟩ := hY.subset_closedBall 0
  have ⟨RY', _, hRY⟩ : ∃ RY' ≥ 0, ∀ sig ∈ Y, ‖sig‖ ≤ RY' :=
    ⟨max RY 0, le_max_right _ _, fun sig hsig ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hRY_sub hsig : ‖sig‖ ≤ RY).trans
        (le_max_left _ _)⟩
  obtain ⟨RX, hRX_sub⟩ := hX.subset_closedBall 0
  obtain ⟨LM₀, hLx₀, hPv₀, hPw₀⟩ := exists_lipschitzOnWith_purifiedCostMats P Q R A B C
    (hX.union (Bornology.isBounded_singleton (x := 0)))
  have ⟨BM, hBM_nn, hBM⟩ : ∃ BM ≥ 0, ∀ K ∈ X,
      ‖purifiedInitStateCostMat P Q R A B C K‖ ≤ BM ∧
      ‖purifiedProcessCostMat P Q R A B C K‖ ≤ BM ∧
      ‖purifiedMeasCostMat P Q R A B K‖ ≤ BM := by
    let RX' : ℝ := max RX 0
    let M₀ : ℝ := max ‖purifiedInitStateCostMat P Q R A B C 0‖
        (max ‖purifiedProcessCostMat P Q R A B C 0‖
          ‖purifiedMeasCostMat P Q R A B (0 : Matrix (Fin T × m) (Fin T × p) ℝ)‖)
    refine ⟨M₀ + (LM₀ : ℝ) * RX', by positivity, fun K hK ↦ ?_⟩
    have hKn : ‖K - 0‖ ≤ RX' := by
      rw [sub_zero]
      exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hRX_sub hK : ‖K‖ ≤ RX).trans
        (le_max_left _ _)
    have h1 : ‖purifiedInitStateCostMat P Q R A B C K‖ ≤ M₀ + (LM₀ : ℝ) * RX' := by
      calc ‖purifiedInitStateCostMat P Q R A B C K‖
          ≤ ‖purifiedInitStateCostMat P Q R A B C 0‖ +
              ‖purifiedInitStateCostMat P Q R A B C K -
                purifiedInitStateCostMat P Q R A B C 0‖ := norm_le_insert' _ _
        _ ≤ M₀ + (LM₀ : ℝ) * ‖K - 0‖ :=
            add_le_add (le_max_left _ _) (hLx₀.norm_sub_le (Or.inl hK) (Or.inr rfl))
        _ ≤ M₀ + (LM₀ : ℝ) * RX' :=
            add_le_add_right (mul_le_mul_of_nonneg_left hKn LM₀.coe_nonneg) _
    have h2 : ‖purifiedProcessCostMat P Q R A B C K‖ ≤ M₀ + (LM₀ : ℝ) * RX' := by
      calc ‖purifiedProcessCostMat P Q R A B C K‖
          ≤ ‖purifiedProcessCostMat P Q R A B C 0‖ +
              ‖purifiedProcessCostMat P Q R A B C K -
                purifiedProcessCostMat P Q R A B C 0‖ := norm_le_insert' _ _
        _ ≤ M₀ + (LM₀ : ℝ) * ‖K - 0‖ :=
            add_le_add ((le_max_left _ _).trans (le_max_right _ _))
              (hPv₀.norm_sub_le (Or.inl hK) (Or.inr rfl))
        _ ≤ M₀ + (LM₀ : ℝ) * RX' :=
            add_le_add_right (mul_le_mul_of_nonneg_left hKn LM₀.coe_nonneg) _
    have h3 : ‖purifiedMeasCostMat P Q R A B K‖ ≤ M₀ + (LM₀ : ℝ) * RX' := by
      calc ‖purifiedMeasCostMat P Q R A B K‖
          ≤ ‖purifiedMeasCostMat P Q R A B (0 : Matrix (Fin T × m) (Fin T × p) ℝ)‖ +
              ‖purifiedMeasCostMat P Q R A B K -
                purifiedMeasCostMat P Q R A B 0‖ := norm_le_insert' _ _
        _ ≤ M₀ + (LM₀ : ℝ) * ‖K - 0‖ :=
            add_le_add ((le_max_right _ _).trans (le_max_right _ _))
              (hPw₀.norm_sub_le (Or.inl hK) (Or.inr rfl))
        _ ≤ M₀ + (LM₀ : ℝ) * RX' :=
            add_le_add_right (mul_le_mul_of_nonneg_left hKn LM₀.coe_nonneg) _
    exact ⟨h1, h2, h3⟩
  let cn : ℝ := (Fintype.card n : ℝ) ^ 2
  let cp : ℝ := (Fintype.card p : ℝ) ^ 2
  let Lval : ℝ := (2 * cn + cp) * ((LM : ℝ) * RY' + BM)
  let Lnn : ℝ≥0 := ⟨Lval, by positivity⟩
  refine ⟨Lnn, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  rintro ⟨K₁, sig₁⟩ ⟨hK₁, hsig₁⟩ ⟨K₂, sig₂⟩ ⟨hK₂, hsig₂⟩
  have hsig₁_n := hRY sig₁ hsig₁
  have ⟨hM₂x, hM₂v, hM₂w⟩ := hBM K₂ hK₂
  let d := ‖(K₁, sig₁) - (K₂, sig₂)‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hdK : ‖K₁ - K₂‖ ≤ d := le_max_left _ _
  have hdsig : ‖sig₁ - sig₂‖ ≤ d := le_max_right _ _
  have hbx := abs_trace_mul_sub_le (purifiedInitStateCostMat P Q R A B C K₁)
    (purifiedInitStateCostMat P Q R A B C K₂) sig₁.1 sig₂.1 LM.coe_nonneg hd_nn hBM_nn
    ((hLx.norm_sub_le hK₁ hK₂).trans (mul_le_mul_of_nonneg_left hdK LM.coe_nonneg))
    ((le_max_left _ _).trans hsig₁_n) hM₂x
    (show ‖sig₁.1 - sig₂.1‖ ≤ d from (le_max_left _ _).trans hdsig)
  have hbv := abs_trace_mul_sub_le (purifiedProcessCostMat P Q R A B C K₁)
    (purifiedProcessCostMat P Q R A B C K₂) sig₁.2.1 sig₂.2.1 LM.coe_nonneg hd_nn hBM_nn
    ((hPv.norm_sub_le hK₁ hK₂).trans (mul_le_mul_of_nonneg_left hdK LM.coe_nonneg))
    (((le_max_left _ _).trans (le_max_right _ _)).trans hsig₁_n) hM₂v
    (show ‖sig₁.2.1 - sig₂.2.1‖ ≤ d from
      ((le_max_left _ _).trans (le_max_right _ _)).trans hdsig)
  have hbw := abs_trace_mul_sub_le (purifiedMeasCostMat P Q R A B K₁)
    (purifiedMeasCostMat P Q R A B K₂) sig₁.2.2 sig₂.2.2 LM.coe_nonneg hd_nn hBM_nn
    ((hPw.norm_sub_le hK₁ hK₂).trans (mul_le_mul_of_nonneg_left hdK LM.coe_nonneg))
    (((le_max_right _ _).trans (le_max_right _ _)).trans hsig₁_n) hM₂w
    (show ‖sig₁.2.2 - sig₂.2.2‖ ≤ d from
      ((le_max_right _ _).trans (le_max_right _ _)).trans hdsig)
  change |purifiedLinearCost P Q R A B C K₁ sig₁.1 sig₁.2.1 sig₁.2.2 -
    purifiedLinearCost P Q R A B C K₂ sig₂.1 sig₂.2.1 sig₂.2.2| ≤ Lval * d
  rw [purifiedLinearCost_def, purifiedLinearCost_def]
  have hsplit : ((purifiedInitStateCostMat P Q R A B C K₁ * sig₁.1).trace +
        (purifiedProcessCostMat P Q R A B C K₁ * sig₁.2.1).trace +
        (purifiedMeasCostMat P Q R A B K₁ * sig₁.2.2).trace) -
      ((purifiedInitStateCostMat P Q R A B C K₂ * sig₂.1).trace +
        (purifiedProcessCostMat P Q R A B C K₂ * sig₂.2.1).trace +
        (purifiedMeasCostMat P Q R A B K₂ * sig₂.2.2).trace) =
      ((purifiedInitStateCostMat P Q R A B C K₁ * sig₁.1).trace -
        (purifiedInitStateCostMat P Q R A B C K₂ * sig₂.1).trace) +
      ((purifiedProcessCostMat P Q R A B C K₁ * sig₁.2.1).trace -
        (purifiedProcessCostMat P Q R A B C K₂ * sig₂.2.1).trace) +
      ((purifiedMeasCostMat P Q R A B K₁ * sig₁.2.2).trace -
        (purifiedMeasCostMat P Q R A B K₂ * sig₂.2.2).trace) := by ring
  rw [hsplit]
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Lval * d := by
        have hsum : (cn * ((LM : ℝ) * RY' + BM) * d + cn * ((LM : ℝ) * RY' + BM) * d) +
            cp * ((LM : ℝ) * RY' + BM) * d = Lval * d := by dsimp only [Lval]; ring
        dsimp only [cn, cp] at hsum; linarith

/-- Concavity (by linearity) of `purifiedLinearCost` in the covariance triple `(Sx, Sv, Sw)` on any
convex set `Y`. -/
theorem concaveOn_purifiedLinearCost_cov [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    {Y : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)} (hY : Convex ℝ Y) :
    ConcaveOn ℝ Y (fun sig ↦ purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2) := by
  refine ⟨hY, fun u _ v _ a b _ _ _ ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [purifiedLinearCost_add_cov, purifiedLinearCost_smul_cov, purifiedLinearCost_smul_cov]

private lemma quadSandwich_jensen_eq {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (L₁ : Matrix α β ℝ) (L₂ : Matrix γ δ ℝ) (M₀ : Matrix α δ ℝ) (Qbar : Matrix α α ℝ)
    (K₁ K₂ : Matrix β γ ℝ) {a b : ℝ} (hab : a + b = 1) :
    a • ((L₁ * K₁ * L₂ + M₀)ᵀ * Qbar * (L₁ * K₁ * L₂ + M₀)) +
        b • ((L₁ * K₂ * L₂ + M₀)ᵀ * Qbar * (L₁ * K₂ * L₂ + M₀)) -
        (L₁ * (a • K₁ + b • K₂) * L₂ + M₀)ᵀ * Qbar * (L₁ * (a • K₁ + b • K₂) * L₂ + M₀) =
      (a * b) • ((L₁ * (K₁ - K₂) * L₂)ᵀ * Qbar * (L₁ * (K₁ - K₂) * L₂)) := by
  have hcomb : L₁ * (a • K₁ + b • K₂) * L₂ + M₀ =
      a • (L₁ * K₁ * L₂ + M₀) + b • (L₁ * K₂ * L₂ + M₀) := by
    conv_lhs => rw [← one_smul ℝ M₀, ← hab, add_smul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, smul_add]
    abel
  have hsub : L₁ * (K₁ - K₂) * L₂ = (L₁ * K₁ * L₂ + M₀) - (L₁ * K₂ * L₂ + M₀) := by
    rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hcomb, hsub]
  set X₁ : Matrix α δ ℝ := L₁ * K₁ * L₂ + M₀
  set X₂ : Matrix α δ ℝ := L₁ * K₂ * L₂ + M₀
  have hb' : b = 1 - a := by linarith
  subst hb'
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma trace_posSemidef_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B
  have hRh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hpsd : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hRh] using hA.mul_mul_conjTranspose_same (CFC.sqrt B)
  calc 0 ≤ (CFC.sqrt B * A * CFC.sqrt B).trace := hpsd.trace_nonneg
    _ = (A * CFC.sqrt B * CFC.sqrt B).trace :=
        (Matrix.trace_mul_cycle A (CFC.sqrt B) (CFC.sqrt B)).symm
    _ = (A * B).trace := by rw [Matrix.mul_assoc, hsq]

private lemma purifiedLinearCost_jensen_gap [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {Sx Sv : Matrix n n ℝ} (Sw : Matrix p p ℝ)
    (hSx : Sx.PosSemidef) (hSv : Sv.PosSemidef)
    (K₁ K₂ : Matrix (Fin T × m) (Fin T × p) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    purifiedLinearCost P Q R A B C (a • K₁ + b • K₂) Sx Sv Sw +
        a * b * (purifiedMeasCostMat P Q R A B (K₁ - K₂) * Sw).trace ≤
      a * purifiedLinearCost P Q R A B C K₁ Sx Sv Sw +
        b * purifiedLinearCost P Q R A B C K₂ Sx Sv Sw := by
  classical
  let Im : Matrix (Fin T × m) (Fin T × m) ℝ := 1
  let Ip : Matrix (Fin T × p) (Fin T × p) ℝ := 1
  have hQbar := posSemidef_batchStateCostMatrix hP hQ
  have hRbar := posSemidef_batchInputCostMatrix hR
  let Dx := (Im * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A))ᵀ * batchInputCostMatrix R *
      (Im * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A)) +
    (batchInputMatrix A B * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A))ᵀ *
      batchStateCostMatrix P Q *
      (batchInputMatrix A B * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A))
  have hPx_eq : a • purifiedInitStateCostMat P Q R A B C K₁ +
      b • purifiedInitStateCostMat P Q R A B C K₂ -
      purifiedInitStateCostMat P Q R A B C (a • K₁ + b • K₂) = (a * b) • Dx := by
    have h1 := quadSandwich_jensen_eq Im
      (batchObsMatrix C * batchStateMatrix A) 0 (batchInputCostMatrix R) K₁ K₂ hab
    have h2 := quadSandwich_jensen_eq (batchInputMatrix A B)
      (batchObsMatrix C * batchStateMatrix A) (batchStateMatrix A) (batchStateCostMatrix P Q)
      K₁ K₂ hab
    have hrw : ∀ U, purifiedInitStateCostMat P Q R A B C U =
        (Im * U * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ * batchInputCostMatrix R *
          (Im * U * (batchObsMatrix C * batchStateMatrix A) + 0) +
        (batchInputMatrix A B * U * (batchObsMatrix C * batchStateMatrix A) +
          batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * U * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A) := fun U ↦ by
      rw [purifiedInitStateCostMat_def]
      simp only [Im, Matrix.one_mul, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_assoc]
    rw [hrw K₁, hrw K₂, hrw (a • K₁ + b • K₂)]
    have hsplit : a • ((Im * K₁ * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ *
            batchInputCostMatrix R * (Im * K₁ * (batchObsMatrix C * batchStateMatrix A) + 0) +
          (batchInputMatrix A B * K₁ * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
            (batchInputMatrix A B * K₁ * (batchObsMatrix C * batchStateMatrix A) +
              batchStateMatrix A)) +
        b • ((Im * K₂ * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ *
            batchInputCostMatrix R * (Im * K₂ * (batchObsMatrix C * batchStateMatrix A) + 0) +
          (batchInputMatrix A B * K₂ * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
            (batchInputMatrix A B * K₂ * (batchObsMatrix C * batchStateMatrix A) +
              batchStateMatrix A)) -
        ((Im * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ *
            batchInputCostMatrix R *
            (Im * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) + 0) +
          (batchInputMatrix A B * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
            (batchInputMatrix A B * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) +
              batchStateMatrix A)) =
        (a • ((Im * K₁ * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ * batchInputCostMatrix R *
            (Im * K₁ * (batchObsMatrix C * batchStateMatrix A) + 0)) +
          b • ((Im * K₂ * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ * batchInputCostMatrix R *
            (Im * K₂ * (batchObsMatrix C * batchStateMatrix A) + 0)) -
          (Im * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) + 0)ᵀ *
            batchInputCostMatrix R *
            (Im * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) + 0)) +
        (a • ((batchInputMatrix A B * K₁ * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
            (batchInputMatrix A B * K₁ * (batchObsMatrix C * batchStateMatrix A) +
              batchStateMatrix A)) +
          b • ((batchInputMatrix A B * K₂ * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
            (batchInputMatrix A B * K₂ * (batchObsMatrix C * batchStateMatrix A) +
              batchStateMatrix A)) -
          (batchInputMatrix A B * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) +
            batchStateMatrix A)ᵀ * batchStateCostMatrix P Q *
            (batchInputMatrix A B * (a • K₁ + b • K₂) * (batchObsMatrix C * batchStateMatrix A) +
              batchStateMatrix A)) := by
      rw [smul_add, smul_add]; abel
    rw [hsplit, h1, h2, ← smul_add]
  have hDx_psd : Dx.PosSemidef := by
    have hA1 : ((Im * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A))ᵀ *
        batchInputCostMatrix R *
        (Im * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A))).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hRbar.conjTranspose_mul_mul_same _
    have hA2 : ((batchInputMatrix A B * (K₁ - K₂) * (batchObsMatrix C * batchStateMatrix A))ᵀ *
        batchStateCostMatrix P Q *
        (batchInputMatrix A B * (K₁ - K₂) *
          (batchObsMatrix C * batchStateMatrix A))).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQbar.conjTranspose_mul_mul_same _
    exact hA1.add hA2
  have hx_nn : 0 ≤ a * (purifiedInitStateCostMat P Q R A B C K₁ * Sx).trace +
      b * (purifiedInitStateCostMat P Q R A B C K₂ * Sx).trace -
      (purifiedInitStateCostMat P Q R A B C (a • K₁ + b • K₂) * Sx).trace := by
    have heq : a * (purifiedInitStateCostMat P Q R A B C K₁ * Sx).trace +
        b * (purifiedInitStateCostMat P Q R A B C K₂ * Sx).trace -
        (purifiedInitStateCostMat P Q R A B C (a • K₁ + b • K₂) * Sx).trace =
        (a * b) * (Dx * Sx).trace := by
      calc _ = ((a • purifiedInitStateCostMat P Q R A B C K₁ +
              b • purifiedInitStateCostMat P Q R A B C K₂ -
              purifiedInitStateCostMat P Q R A B C (a • K₁ + b • K₂)) * Sx).trace := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub,
              Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        _ = (a * b) * (Dx * Sx).trace := by
            rw [hPx_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [heq]; exact mul_nonneg (mul_nonneg ha hb) (trace_posSemidef_mul_nonneg hDx_psd hSx)
  let Dv := (Im * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A))ᵀ * batchInputCostMatrix R *
      (Im * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A)) +
    (batchInputMatrix A B * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A))ᵀ *
      batchStateCostMatrix P Q *
      (batchInputMatrix A B * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A))
  have hPV_eq : a • purifiedProcessTrajectoryCostMat P Q R A B C K₁ +
      b • purifiedProcessTrajectoryCostMat P Q R A B C K₂ -
      purifiedProcessTrajectoryCostMat P Q R A B C (a • K₁ + b • K₂) = (a * b) • Dv := by
    have h1 := quadSandwich_jensen_eq Im
      (batchObsMatrix C * batchProcessMatrix A) 0 (batchInputCostMatrix R) K₁ K₂ hab
    have h2 := quadSandwich_jensen_eq (batchInputMatrix A B)
      (batchObsMatrix C * batchProcessMatrix A) (batchProcessMatrix A) (batchStateCostMatrix P Q)
      K₁ K₂ hab
    have hrw : ∀ U, purifiedProcessTrajectoryCostMat P Q R A B C U =
        (Im * U * (batchObsMatrix C * batchProcessMatrix A) + 0)ᵀ * batchInputCostMatrix R *
          (Im * U * (batchObsMatrix C * batchProcessMatrix A) + 0) +
        (batchInputMatrix A B * U * (batchObsMatrix C * batchProcessMatrix A) +
          batchProcessMatrix A)ᵀ * batchStateCostMatrix P Q *
          (batchInputMatrix A B * U * (batchObsMatrix C * batchProcessMatrix A) +
            batchProcessMatrix A) := fun U ↦ by
      rw [purifiedProcessTrajectoryCostMat_def]
      simp only [Im, Matrix.one_mul, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_assoc]
    rw [hrw K₁, hrw K₂, hrw (a • K₁ + b • K₂), smul_add, smul_add]
    have hlin : ∀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : Matrix (Fin T × n) (Fin T × n) ℝ,
        (X₁ + Y₁) + (X₂ + Y₂) - (X₃ + Y₃) = (X₁ + X₂ - X₃) + (Y₁ + Y₂ - Y₃) := by
      intros; abel
    rw [hlin, h1, h2, ← smul_add]
  let DvSum : Matrix n n ℝ := ∑ t : Fin T, Matrix.of fun i j ↦ Dv (t, i) (t, j)
  have hPv_eq : a • purifiedProcessCostMat P Q R A B C K₁ +
      b • purifiedProcessCostMat P Q R A B C K₂ -
      purifiedProcessCostMat P Q R A B C (a • K₁ + b • K₂) = (a * b) • DvSum := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      purifiedProcessCostMat_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, DvSum, Matrix.sum_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun hPV_eq (t, i)) (t, j)
  have hDvSum_psd : DvSum.PosSemidef := by
    have hDv_psd : Dv.PosSemidef := by
      have hB1 : ((Im * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A))ᵀ *
          batchInputCostMatrix R *
          (Im * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A))).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hRbar.conjTranspose_mul_mul_same _
      have hB2 : ((batchInputMatrix A B * (K₁ - K₂) * (batchObsMatrix C * batchProcessMatrix A))ᵀ *
          batchStateCostMatrix P Q *
          (batchInputMatrix A B * (K₁ - K₂) *
            (batchObsMatrix C * batchProcessMatrix A))).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hQbar.conjTranspose_mul_mul_same _
      exact hB1.add hB2
    exact Matrix.posSemidef_sum Finset.univ fun t _ ↦ hDv_psd.submatrix (Prod.mk t)
  have hv_nn : 0 ≤ a * (purifiedProcessCostMat P Q R A B C K₁ * Sv).trace +
      b * (purifiedProcessCostMat P Q R A B C K₂ * Sv).trace -
      (purifiedProcessCostMat P Q R A B C (a • K₁ + b • K₂) * Sv).trace := by
    have heq : a * (purifiedProcessCostMat P Q R A B C K₁ * Sv).trace +
        b * (purifiedProcessCostMat P Q R A B C K₂ * Sv).trace -
        (purifiedProcessCostMat P Q R A B C (a • K₁ + b • K₂) * Sv).trace =
        (a * b) * (DvSum * Sv).trace := by
      calc _ = ((a • purifiedProcessCostMat P Q R A B C K₁ +
              b • purifiedProcessCostMat P Q R A B C K₂ -
              purifiedProcessCostMat P Q R A B C (a • K₁ + b • K₂)) * Sv).trace := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub,
              Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        _ = (a * b) * (DvSum * Sv).trace := by
            rw [hPv_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [heq]; exact mul_nonneg (mul_nonneg ha hb) (trace_posSemidef_mul_nonneg hDvSum_psd hSv)
  have hPW_eq : a • purifiedMeasTrajectoryCostMat P Q R A B K₁ +
      b • purifiedMeasTrajectoryCostMat P Q R A B K₂ -
      purifiedMeasTrajectoryCostMat P Q R A B (a • K₁ + b • K₂) =
      (a * b) • purifiedMeasTrajectoryCostMat P Q R A B (K₁ - K₂) := by
    have h1 := quadSandwich_jensen_eq Im Ip 0 (batchInputCostMatrix R) K₁ K₂ hab
    have h2 := quadSandwich_jensen_eq (batchInputMatrix A B)
      Ip 0 (batchStateCostMatrix P Q) K₁ K₂ hab
    simp only [Im, Ip, Matrix.one_mul, Matrix.mul_one, add_zero] at h1 h2
    rw [purifiedMeasTrajectoryCostMat_def, purifiedMeasTrajectoryCostMat_def,
      purifiedMeasTrajectoryCostMat_def, purifiedMeasTrajectoryCostMat_def, smul_add, smul_add]
    have hlin : ∀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : Matrix (Fin T × p) (Fin T × p) ℝ,
        (X₁ + Y₁) + (X₂ + Y₂) - (X₃ + Y₃) = (X₁ + X₂ - X₃) + (Y₁ + Y₂ - Y₃) := by
      intros; abel
    rw [hlin, h1, h2, ← smul_add]
  have hPw_eq : a • purifiedMeasCostMat P Q R A B K₁ +
      b • purifiedMeasCostMat P Q R A B K₂ -
      purifiedMeasCostMat P Q R A B (a • K₁ + b • K₂) =
      (a * b) • purifiedMeasCostMat P Q R A B (K₁ - K₂) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      purifiedMeasCostMat_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun hPW_eq (t, i)) (t, j)
  have hw_eq : a * (purifiedMeasCostMat P Q R A B K₁ * Sw).trace +
      b * (purifiedMeasCostMat P Q R A B K₂ * Sw).trace -
      (purifiedMeasCostMat P Q R A B (a • K₁ + b • K₂) * Sw).trace =
      (a * b) * (purifiedMeasCostMat P Q R A B (K₁ - K₂) * Sw).trace := by
    calc _ = ((a • purifiedMeasCostMat P Q R A B K₁ +
            b • purifiedMeasCostMat P Q R A B K₂ -
            purifiedMeasCostMat P Q R A B (a • K₁ + b • K₂)) * Sw).trace := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by rw [hPw_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [purifiedLinearCost_def]
  linarith

/-- Convexity of `purifiedLinearCost` in `K` on any convex set `X` when `P, Q t, R t` and
`Sx, Sv, Sw` are positive semidefinite. -/
theorem convexOn_purifiedLinearCost_gain [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {Sx Sv : Matrix n n ℝ} {Sw : Matrix p p ℝ}
    (hSx : Sx.PosSemidef) (hSv : Sv.PosSemidef) (hSw : Sw.PosSemidef)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)} (hX : Convex ℝ X) :
    ConvexOn ℝ X (fun K ↦ purifiedLinearCost P Q R A B C K Sx Sv Sw) := by
  refine ⟨hX, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hgap := purifiedLinearCost_jensen_gap hP hQ hR A B C Sw hSx hSv K₁ K₂ ha hb hab
  have hmeas_nn : 0 ≤ a * b * (purifiedMeasCostMat P Q R A B (K₁ - K₂) * Sw).trace :=
    mul_nonneg (mul_nonneg ha hb)
      (trace_posSemidef_mul_nonneg (posSemidef_purifiedMeasCostMat hP hQ hR A B (K₁ - K₂)) hSw)
  linarith

/-- Uniform positive eigenvalue lower bound for any finite horizon of positive definite matrices
`R t`. -/
theorem posDef_forall_exists_algebraMap_le [Fintype m] [DecidableEq m]
    {R : Fin T → Matrix m m ℝ} (hR : ∀ t, (R t).PosDef) :
    ∃ μR > 0, ∀ t : Fin T, algebraMap ℝ (Matrix m m ℝ) μR ≤ R t := by
  have hex : ∀ t : Fin T, ∃ μ > 0, algebraMap ℝ (Matrix m m ℝ) μ ≤ R t :=
    fun t ↦ posDef_exists_pos_algebraMap_le (hR t)
  choose μf hμf_pos hμf_le using hex
  rcases isEmpty_or_nonempty (Fin T) with hE | hNe
  · exact ⟨1, zero_lt_one, fun t ↦ hE.elim t⟩
  · let μR := Finset.univ.inf' Finset.univ_nonempty μf
    refine ⟨μR, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun t _ ↦ hμf_pos t, fun t ↦ ?_⟩
    have hle : μR ≤ μf t := Finset.inf'_le μf (Finset.mem_univ t)
    have hmon : algebraMap ℝ (Matrix m m ℝ) μR ≤ algebraMap ℝ (Matrix m m ℝ) (μf t) := by
      rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle)
    exact hmon.trans (hμf_le t)

private lemma trace_purifiedMeasCostMat_mul_ge
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef)
    {μR : ℝ} (hμR_nn : 0 ≤ μR) (hμR : ∀ t, algebraMap ℝ (Matrix m m ℝ) μR ≤ R t)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    {Sw : Matrix p p ℝ} {μw : ℝ} (hμw_nn : 0 ≤ μw)
    (hμw : algebraMap ℝ (Matrix p p ℝ) μw ≤ Sw)
    (D : Matrix (Fin T × m) (Fin T × p) ℝ) :
    μR * μw * ‖gainToEuclidean T m p D‖ ^ 2 ≤
      (purifiedMeasCostMat P Q R A B D * Sw).trace := by
  have hR_psd : ∀ t, (R t).PosSemidef := fun t ↦ by
    have halg : (algebraMap ℝ (Matrix m m ℝ) μR).PosSemidef := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Matrix.PosSemidef.one.smul hμR_nn
    simpa only [add_sub_cancel] using halg.add (Matrix.le_iff.mp (hμR t))
  have hPw_psd := posSemidef_purifiedMeasCostMat hP hQ hR_psd A B D
  have hSw_sub : (Sw - algebraMap ℝ (Matrix p p ℝ) μw).PosSemidef := Matrix.le_iff.mp hμw
  have hstep1 : μw * (purifiedMeasCostMat P Q R A B D).trace ≤
      (purifiedMeasCostMat P Q R A B D * Sw).trace := by
    have hnn := trace_posSemidef_mul_nonneg hPw_psd hSw_sub
    rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hnn
    linarith
  have htr_eq : (purifiedMeasCostMat P Q R A B D).trace =
      (purifiedMeasTrajectoryCostMat P Q R A B D).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, purifiedMeasCostMat_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hRbar_sub : (batchInputCostMatrix R -
      algebraMap ℝ (Matrix (Fin T × m) (Fin T × m) ℝ) μR).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((isSymm_batchInputCostMatrix
      fun t ↦ (hR_psd t).isHermitian.isSymm).sub
      (by rw [Matrix.algebraMap_eq_diagonal]; exact Matrix.isSymm_diagonal _)), fun x ↦ ?_⟩
    have h1 : star x ⬝ᵥ (batchInputCostMatrix R *ᵥ x) =
        ∑ t : Fin T, (fun i ↦ x (t, i)) ⬝ᵥ (R t *ᵥ fun i ↦ x (t, i)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, batchInputCostMatrix_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single t (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have h2 : star x ⬝ᵥ (algebraMap ℝ (Matrix (Fin T × m) (Fin T × m) ℝ) μR *ᵥ x) =
        ∑ t : Fin T, (fun i ↦ x (t, i)) ⬝ᵥ
          (algebraMap ℝ (Matrix m m ℝ) μR *ᵥ fun i ↦ x (t, i)) := by
      simp only [star_trivial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    simpa only [star_trivial] using (Matrix.le_iff.mp (hμR t)).dotProduct_mulVec_nonneg _
  have hDRD : μR * (Dᵀ * D).trace ≤ (Dᵀ * batchInputCostMatrix R * D).trace := by
    have hpsd : (Dᵀ * (batchInputCostMatrix R -
        algebraMap ℝ (Matrix (Fin T × m) (Fin T × m) ℝ) μR) * D).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hRbar_sub.conjTranspose_mul_mul_same D
    have hnn := hpsd.trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hnn
    linarith
  have hQ_nn : 0 ≤ ((batchInputMatrix A B * D)ᵀ * batchStateCostMatrix P Q *
      (batchInputMatrix A B * D)).trace := by
    have hpsd : ((batchInputMatrix A B * D)ᵀ * batchStateCostMatrix P Q *
        (batchInputMatrix A B * D)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_batchStateCostMatrix hP hQ).conjTranspose_mul_mul_same _
    exact hpsd.trace_nonneg
  have hstep2 : μR * ‖gainToEuclidean T m p D‖ ^ 2 ≤
      (purifiedMeasCostMat P Q R A B D).trace := by
    rw [htr_eq, purifiedMeasTrajectoryCostMat_def, Matrix.trace_add, norm_gainToEuclidean_sq]
    linarith
  calc μR * μw * ‖gainToEuclidean T m p D‖ ^ 2
      = μw * (μR * ‖gainToEuclidean T m p D‖ ^ 2) := by ring
    _ ≤ μw * (purifiedMeasCostMat P Q R A B D).trace :=
        mul_le_mul_of_nonneg_left hstep2 hμw_nn
    _ ≤ (purifiedMeasCostMat P Q R A B D * Sw).trace := hstep1

/-- Uniform `(2 * μR * μw)`-strong convexity of `purifiedLinearCost` on `EuclideanSpace` whenever
`R t ≥ μR • 1` and `Sw ≥ μw • 1` (`0 ≤ μR`, `0 ≤ μw`). -/
theorem strongConvexOn_purifiedLinearCost_euclidean
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef)
    {μR : ℝ} (hμR_nn : 0 ≤ μR) (hμR : ∀ t, algebraMap ℝ (Matrix m m ℝ) μR ≤ R t)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {Sx Sv : Matrix n n ℝ} {Sw : Matrix p p ℝ}
    (hSx : Sx.PosSemidef) (hSv : Sv.PosSemidef)
    {μw : ℝ} (hμw_nn : 0 ≤ μw) (hμw : algebraMap ℝ (Matrix p p ℝ) μw ≤ Sw)
    {U : Set (EuclideanSpace ℝ ((Fin T × m) × (Fin T × p)))} (hU : Convex ℝ U) :
    StrongConvexOn U (2 * μR * μw)
      (fun z ↦ purifiedLinearCost P Q R A B C ((gainToEuclidean T m p).symm z) Sx Sv Sw) := by
  have hR_psd : ∀ t, (R t).PosSemidef := fun t ↦ by
    have halg : (algebraMap ℝ (Matrix m m ℝ) μR).PosSemidef := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Matrix.PosSemidef.one.smul hμR_nn
    simpa only [add_sub_cancel] using halg.add (Matrix.le_iff.mp (hμR t))
  rw [← neg_neg (fun z ↦ purifiedLinearCost P Q R A B C
      ((gainToEuclidean T m p).symm z) Sx Sv Sw),
    ← strongConcaveOn_iff_strongConvexOn_neg, strongConcaveOn_iff_convex]
  refine ⟨hU, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.neg_apply, smul_eq_mul]
  have hsymm_lin : (gainToEuclidean T m p).symm (a • z₁ + b • z₂) =
      a • (gainToEuclidean T m p).symm z₁ + b • (gainToEuclidean T m p).symm z₂ := by
    rw [map_add, map_smul, map_smul]
  rw [hsymm_lin]
  set K₁ := (gainToEuclidean T m p).symm z₁
  set K₂ := (gainToEuclidean T m p).symm z₂
  have hsymm_sub : gainToEuclidean T m p (K₁ - K₂) = z₁ - z₂ := by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hgap := purifiedLinearCost_jensen_gap hP hQ hR_psd A B C Sw hSx hSv K₁ K₂ ha hb hab
  have hmeas := trace_purifiedMeasCostMat_mul_ge hP hQ hμR_nn hμR A B hμw_nn hμw (K₁ - K₂)
  rw [hsymm_sub] at hmeas
  have hnorm_jensen : ‖a • z₁ + b • z₂‖ ^ 2 + a * b * ‖z₁ - z₂‖ ^ 2 =
      a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have hmul_meas := mul_le_mul_of_nonneg_left hmeas hab_nn
  have hdiv : 2 * μR * μw / 2 = μR * μw := by ring
  rw [hdiv]
  have hnorm_scaled : μR * μw * ‖a • z₁ + b • z₂‖ ^ 2 + a * b * (μR * μw * ‖z₁ - z₂‖ ^ 2) =
      a * (μR * μw * ‖z₁‖ ^ 2) + b * (μR * μw * ‖z₂‖ ^ 2) := by
    calc μR * μw * ‖a • z₁ + b • z₂‖ ^ 2 + a * b * (μR * μw * ‖z₁ - z₂‖ ^ 2)
        = μR * μw * (‖a • z₁ + b • z₂‖ ^ 2 + a * b * ‖z₁ - z₂‖ ^ 2) := by ring
      _ = μR * μw * (a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2) := by rw [hnorm_jensen]
      _ = a * (μR * μw * ‖z₁‖ ^ 2) + b * (μR * μw * ‖z₂‖ ^ 2) := by ring
  linarith

/-- Concrete `T = 1, n = m = p = Fin 1` non-vacuity witness for `2`-strong convexity of
`purifiedLinearCost` on `EuclideanSpace`. -/
theorem exists_strongConvexOn_purifiedLinearCost_fin_one_witness :
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    StrongConvexOn Set.univ 2 (fun z : EuclideanSpace ℝ ((Fin 1 × Fin 1) × (Fin 1 × Fin 1)) ↦
      purifiedLinearCost I1 (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
        ((gainToEuclidean 1 (Fin 1) (Fin 1)).symm z) I1 I1 I1) := by
  intro I1
  have halg : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) 1 ≤ I1 := by
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, one_smul]
    simp only [I1, sub_self]; exact Matrix.PosSemidef.zero
  simpa using strongConvexOn_purifiedLinearCost_euclidean (T := 1) Matrix.PosSemidef.one
    (fun _ ↦ Matrix.PosSemidef.one) zero_le_one (fun _ ↦ halg) (fun _ ↦ I1) (fun _ ↦ I1)
    (fun _ ↦ I1) Matrix.PosSemidef.one Matrix.PosSemidef.one zero_le_one halg convex_univ

end Optimization

end
