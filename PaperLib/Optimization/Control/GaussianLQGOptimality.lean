module

public import PaperLib.Optimization.Control.GaussianLQGSeparation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic

/-!
# Optimality of Linear Causal Policies for Time-Varying Gaussian LQG Control

Building on `PaperLib.Optimization.Control.GaussianLQGSeparation`, we synthesize the optimal
purified-output causal feedback gain via a finite Neumann series for the strictly block
lower-triangular feedback loop and prove that the resulting linear causal output-feedback policy
globally minimizes the extended Lebesgue expected quadratic cost over ALL Borel-measurable causal
output-feedback policies under arbitrary positive semidefinite Gaussian covariances.

## Main declarations

- `Optimization.LinearOutputGain.measurable_toPolicy`.
- `Optimization.gaussianLQGPurifiedOptimalGain`,
  `Optimization.gaussianLQGPurifiedOptimalGain_mem_causalGainSet`.
- `Optimization.exists_linearOutputGain_isMin_expectedQuadraticCostENNReal`,
  `Optimization.exists_gaussianLQG_optimality_fin_one_witness`.

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Optimization

/-- Every linear causal output-feedback gain induces a measurable policy at each step `t`. -/
theorem LinearOutputGain.measurable_toPolicy {T : ℕ} {m p : Type*} [Fintype p]
    (G : LinearOutputGain T m p) (t : Fin T) :
    Measurable (G.toPolicy t) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [LinearOutputGain.toPolicy_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun τ _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply τ))

private noncomputable def lqgGainBlockDiag {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix (Fin T × m) (Fin T × n) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then lqgStateFeedbackGain A B Q R P r.1 r.2 c.2 else 0

private def batchInputTrunc {T : ℕ} {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) :
    Matrix (Fin T × n) (Fin T × m) ℝ :=
  Matrix.of fun r c ↦ batchInputMatrix A B (r.1.castSucc, r.2) c

private def batchEstMatrix {T : ℕ} {n p : Type*}
    (L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ) :
    Matrix (Fin T × n) (Fin T × p) ℝ :=
  Matrix.of fun r c ↦
    if h : c.1.val ≤ r.1.val then L_est r.1 r.2 (⟨c.1.val, Nat.lt_succ_of_le h⟩, c.2) else 0

private def stepNeumannInv {T : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (N : Matrix (Fin T × m) (Fin T × m) ℝ) : Matrix (Fin T × m) (Fin T × m) ℝ :=
  ∑ k ∈ Finset.range T, (-1 : ℝ) ^ k • N ^ k

/-- Optimal purified-output feedback gain $K^\star \in \mathrm{causalGainSet}\,T\,m\,p$ synthesized
from the backward LQR gains and causal orthogonal state estimator $L_{\mathrm{est}}$. -/
noncomputable def gaussianLQGPurifiedOptimalGain {T : ℕ} {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ)
    (L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ) :
    Matrix (Fin T × m) (Fin T × p) ℝ :=
  -(stepNeumannInv (lqgGainBlockDiag A B Q R P * batchInputTrunc A B) *
    (lqgGainBlockDiag A B Q R P * batchEstMatrix L_est))

private lemma isBlockLowerTriangular_mul {T : ℕ} {α β γ : Type*} [Fintype β]
    {M₁ : Matrix (Fin T × α) (Fin T × β) ℝ} {M₂ : Matrix (Fin T × β) (Fin T × γ) ℝ}
    (h₁ : IsBlockLowerTriangular M₁) (h₂ : IsBlockLowerTriangular M₂) :
    IsBlockLowerTriangular (M₁ * M₂) := by
  rw [isBlockLowerTriangular_iff] at h₁ h₂ ⊢
  intro t s hts i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases htr : t < r
  · rw [h₁ htr i b, zero_mul]
  · have hrs : r < s := lt_of_le_of_lt (not_lt.mp htr) hts
    rw [h₂ hrs b j, mul_zero]

private lemma feedbackLoop_strict_vanish {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) :
    ∀ (k : ℕ) ⦃t s : Fin T⦄, t.val < s.val + k → ∀ i j,
      ((lqgGainBlockDiag A B Q R P * batchInputTrunc A B) ^ k) (t, i) (s, j) = 0 := by
  have h1 : ∀ ⦃t s : Fin T⦄, t.val < s.val + 1 → ∀ i j,
      (lqgGainBlockDiag A B Q R P * batchInputTrunc A B) (t, i) (s, j) = 0 := by
    intro t s hts i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, lqgGainBlockDiag, batchInputTrunc,
      Matrix.of_apply, batchInputMatrix_def, batchProcessMatrix_apply, batchInputBlockMatrix_apply]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases htr : t = r
    · subst htr
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      suffices hz : (∑ q : Fin T, ∑ b : n,
          (if q.val < t.castSucc.val then stateTransitionProd A (q.val +
              1) t.castSucc.val a b else 0) *
            if q = s then B q b j else 0) = 0 by rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hqs : q = s
      · subst hqs
        have hnot : ¬(q.val < t.castSucc.val) := by simp only [Fin.val_castSucc]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqs, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr, zero_mul]
  intro k
  induction k with
  | zero =>
      intro t s hts i j
      have hne : (t, i) ≠ (s, j) := fun h ↦ by cases h; omega
      simp [hne]
  | succ k ih =>
      intro t s hts i j
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases htr : t.val < r.val + k
      · rw [ih htr i b, zero_mul]
      · rw [h1 (by omega) b j, mul_zero]

/-- `gaussianLQGPurifiedOptimalGain` belongs to `causalGainSet T m p`. -/
theorem gaussianLQGPurifiedOptimalGain_mem_causalGainSet {T : ℕ} {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ)
    (L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ) :
    gaussianLQGPurifiedOptimalGain A B Q R P L_est ∈ causalGainSet T m p := by
  rw [mem_causalGainSet_iff]
  have hneu : IsBlockLowerTriangular
      (stepNeumannInv (lqgGainBlockDiag A B Q R P * batchInputTrunc A B)) := by
    rw [isBlockLowerTriangular_iff]
    intro t s hts i j
    simp only [stepNeumannInv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [feedbackLoop_strict_vanish A B Q R P k (by have := Fin.lt_def.mp hts; omega) i j, mul_zero]
  have hKdiag : IsBlockLowerTriangular (lqgGainBlockDiag A B Q R P) := by
    rw [isBlockLowerTriangular_iff]
    intro t s hts i j; simp [lqgGainBlockDiag, ne_of_lt hts]
  have hLest : IsBlockLowerTriangular (batchEstMatrix L_est) := by
    rw [isBlockLowerTriangular_iff]
    intro t s hts i j
    simp only [batchEstMatrix, Matrix.of_apply]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Fin.lt_def.mp hts))
  have hprod := isBlockLowerTriangular_mul hneu (isBlockLowerTriangular_mul hKdiag hLest)
  rw [isBlockLowerTriangular_iff] at hprod ⊢
  intro t s hts i j
  rw [gaussianLQGPurifiedOptimalGain, Matrix.neg_apply, hprod hts i j, neg_zero]

private lemma gaussianLQGPurifiedOptimalGain_cancels {T : ℕ} {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ)
    (L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) (t : Fin T) :
    let K_opt := gaussianLQGPurifiedOptimalGain A B Q R P L_est
    let traj := closedLoopTraj A B C (purifiedToOutputPolicy A B C K_opt) x₀ v w
    let xhat_t := tvStateRollout A B 0 traj.2.1 0 t.castSucc +
      L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C x₀ v w)
    traj.2.1 t + lqgStateFeedbackGain A B Q R P t *ᵥ xhat_t = 0 := by
  dsimp only
  set K_opt := gaussianLQGPurifiedOptimalGain A B Q R P L_est
  set traj := closedLoopTraj A B C (purifiedToOutputPolicy A B C K_opt) x₀ v w
  set η := lqgNoiseObs A C x₀ v w
  have hK_mem := gaussianLQGPurifiedOptimalGain_mem_causalGainSet A B Q R P L_est
  obtain ⟨hu_traj, _⟩ := purifiedToOutputPolicy_traj_eq A B C hK_mem x₀ v w
  have hu_traj' : ∀ s i, traj.2.1 s i = (K_opt *ᵥ η) (s, i) := fun s i ↦ by
    simpa only [traj, K_opt, η, lqgNoiseObs_def, lqgNoiseState_def] using hu_traj s i
  have hu_pack : packStepVec traj.2.1 = K_opt *ᵥ η := funext fun ⟨s, i⟩ ↦ hu_traj' s i
  set N := lqgGainBlockDiag A B Q R P * batchInputTrunc A B
  have hNT : N ^ T = 0 := by
    ext ⟨r, i⟩ ⟨s, j⟩; exact feedbackLoop_strict_vanish A B Q R P T (by omega) i j
  have hinv : (1 + N) * stepNeumannInv N = 1 := by
    have hsum : (1 + N) * stepNeumannInv N =
        ∑ k ∈ Finset.range T, ((-1 : ℝ) ^ k • N ^ k - (-1 : ℝ) ^ (k + 1) • N ^ (k + 1)) := by
      simp only [stepNeumannInv, add_mul, one_mul, Finset.mul_sum, Matrix.mul_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, mul_comm ((-1 : ℝ) ^ k) (-1), neg_one_mul, neg_smul, sub_neg_eq_add,
        pow_succ']
    rw [hsum, Finset.sum_range_sub' (fun k ↦ (-1 : ℝ) ^ k • N ^ k) T]
    simp [hNT]
  have hK_eq : (1 + N) * K_opt + lqgGainBlockDiag A B Q R P * batchEstMatrix L_est = 0 := by
    dsimp only [K_opt, gaussianLQGPurifiedOptimalGain, N]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc (1 + _) (stepNeumannInv _), hinv, Matrix.one_mul,
      neg_add_cancel]
  have hctrl_batch : tvStateRollout A B 0 traj.2.1 0 t.castSucc =
      fun a ↦ (batchInputTrunc A B *ᵥ (K_opt *ᵥ η)) (t, a) := by
    funext a
    rw [tvStateRollout_ctrl_eq_batch A B traj.2.1 t.castSucc a, hu_pack]
    rfl
  have hest_batch : L_est t *ᵥ lqgNoiseObsPrefix t η =
      fun a ↦ (batchEstMatrix L_est *ᵥ η) (t, a) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchEstMatrix, Matrix.of_apply,
      lqgNoiseObsPrefix_apply]
    have hsplit : ∀ s : Fin T,
        (∑ j : p, (if h : s.val ≤ t.val then L_est t a (⟨s.val, Nat.lt_succ_of_le h⟩, j) else 0) *
          η (s, j)) =
        if h : s.val ≤ t.val then ∑ j : p, L_est t a (⟨s.val, Nat.lt_succ_of_le h⟩, j) * η (s, j)
        else 0 := fun s ↦ by by_cases hs : s.val ≤ t.val <;> simp [hs]
    symm
    simp_rw [hsplit]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s.val ≤ t.val)]
    have hz_not : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬s.val ≤ t.val),
        (if h : s.val ≤ t.val then ∑ j : p, L_est t a (⟨s.val, Nat.lt_succ_of_le h⟩, j) * η (s, j)
         else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦
        dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hs).2
    rw [hz_not, add_zero]
    symm
    refine Finset.sum_bij (fun (τ : Fin (t + 1)) _ ↦ (⟨τ.val, by omega⟩ : Fin T))
      (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ τ.isLt⟩)
      (fun τ₁ _ τ₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s hs ↦ ⟨⟨s.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun τ _ ↦ ?_)
    have hle : τ.val ≤ t.val := Nat.le_of_lt_succ τ.isLt
    simp [hle]
  have hgain_diag : ∀ wv : Fin T × n → ℝ,
      lqgStateFeedbackGain A B Q R P t *ᵥ (fun a ↦ wv (t, a)) =
        fun i ↦ (lqgGainBlockDiag A B Q R P *ᵥ wv) (t, i) := by
    intro wv; funext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lqgGainBlockDiag, Matrix.of_apply]
    symm
    rw [Finset.sum_eq_single t
      (fun s _ hst ↦ Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hst])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  funext i
  rw [Pi.add_apply, hu_traj' t i, hctrl_batch, hest_batch]
  have hsum_fn : (fun a ↦ (batchInputTrunc A B *ᵥ (K_opt *ᵥ η)) (t, a)) +
      (fun a ↦ (batchEstMatrix L_est *ᵥ η) (t, a)) =
      fun a ↦ (batchInputTrunc A B *ᵥ (K_opt *ᵥ η) + batchEstMatrix L_est *ᵥ η) (t, a) := rfl
  rw [hsum_fn, hgain_diag]
  dsimp only
  have hlhs : (K_opt *ᵥ η) (t, i) +
      (lqgGainBlockDiag A B Q R P *ᵥ
        (batchInputTrunc A B *ᵥ (K_opt *ᵥ η) + batchEstMatrix L_est *ᵥ η)) (t, i) =
      (((1 + N) * K_opt + lqgGainBlockDiag A B Q R P * batchEstMatrix L_est) *ᵥ η) (t, i) := by
    simp only [N, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_assoc, Pi.add_apply]
    ring
  rw [hlhs, hK_eq, Matrix.zero_mulVec]
  rfl

private noncomputable def coordCLM {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap

private lemma memLp_coord_gauss {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X μ) (i : ι) :
    MemLp (fun ω ↦ (X ω).ofLp i) 2 μ :=
  have := Fintype.ofFinite ι
  (coordCLM i).comp_memLp' hX.memLp_two

private lemma memLp_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [show (fun ω ↦ ∑ j ∈ insert i s, f j ω) = f i + fun ω ↦ ∑ j ∈ s, f j ω from
        funext fun ω ↦ Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma memLp_mulVec_entry {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} (M : Matrix ι κ ℝ) {f : Ω → κ → ℝ}
    (hf : ∀ j, MemLp (fun ω ↦ f ω j) 2 μ) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ f ω) i) 2 μ := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_sum_fun fun j _ ↦ (hf j).const_mul _

private lemma integrable_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [show (fun ω ↦ ∑ j ∈ insert i s, f j ω) = fun ω ↦ f i ω + ∑ j ∈ s, f j ω from
        funext fun ω ↦ Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_quadForm_memLp {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} (M : Matrix ι κ ℝ)
    {f : Ω → ι → ℝ} {g : Ω → κ → ℝ}
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) μ := by
  rw [show (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) = fun ω ↦ ∑ i : ι, f ω i * (M *ᵥ g ω) i from
    funext fun _ ↦ by simp [dotProduct]]
  exact integrable_sum_fun Finset.univ
    (f := fun i ω ↦ f ω i * (M *ᵥ g ω) i)
    fun i _ ↦ (hf i).integrable_mul (memLp_mulVec_entry M hg i)

private lemma integrable_quadraticTrajectoryCost_purifiedToOutputPolicy
    {T : ℕ} {n m p Ω : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p] [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ) :
    Integrable (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).1
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1) μ := by
  have hx_noise : ∀ k : Fin (T + 1) × n,
      MemLp (fun ω ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k) 2 μ := fun k ↦ by
    have hfn : (fun ω ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k) =
        fun ω ↦ (batchStateMatrix A *ᵥ (x₀ ω).ofLp) k +
          (batchProcessMatrix A *ᵥ fun c : Fin T × n ↦ (v c.1 ω).ofLp c.2) k := by
      funext ω; rw [lqgNoiseState_def]; rfl
    rw [hfn]
    exact (memLp_mulVec_entry (batchStateMatrix A) (memLp_coord_gauss hx₀g) k).add
      (memLp_mulVec_entry (batchProcessMatrix A)
        (f := fun ω (c : Fin T × n) ↦ (v c.1 ω).ofLp c.2)
        (fun c ↦ memLp_coord_gauss (hvg c.1) c.2) k)
  have hw_lp : ∀ r : Fin T × p, MemLp (fun ω ↦ (w r.1 ω).ofLp r.2) 2 μ :=
    fun r ↦ memLp_coord_gauss (hwg r.1) r.2
  have hη_lp : ∀ r : Fin T × p, MemLp (fun ω ↦ lqgNoiseObs A C
      (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp) r) 2 μ := fun r ↦ by
    have hfn : (fun ω ↦ lqgNoiseObs A C (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)
        (fun s ↦ (w s ω).ofLp) r) =
        fun ω ↦ (batchObsMatrix C *ᵥ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)) r +
          (w r.1 ω).ofLp r.2 := by
      funext ω; rw [lqgNoiseObs_def]; rfl
    rw [hfn]
    exact (memLp_mulVec_entry (batchObsMatrix C) hx_noise r).add (hw_lp r)
  let X : Ω → Fin (T + 1) × n → ℝ := fun ω ↦
    (batchInputMatrix A B * K * batchObsMatrix C +
        (1 : Matrix (Fin (T + 1) × n) (Fin (T + 1) × n) ℝ)) *ᵥ
      lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) +
    (batchInputMatrix A B * K) *ᵥ fun r ↦ (w r.1 ω).ofLp r.2
  have hX_lp : ∀ k, MemLp (fun ω ↦ X ω k) 2 μ := fun k ↦
    (memLp_mulVec_entry _ hx_noise k).add (memLp_mulVec_entry _ hw_lp k)
  have hKη_lp : ∀ r, MemLp (fun ω ↦ (K *ᵥ lqgNoiseObs A C
      (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)) r) 2 μ :=
    fun r ↦ memLp_mulVec_entry K hη_lp r
  have hcost_eq : (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).1
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1) =
      fun ω ↦ X ω ⬝ᵥ (batchStateCostMatrix P Q *ᵥ X ω) +
        (K *ᵥ lqgNoiseObs A C (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)) ⬝ᵥ
          (batchInputCostMatrix R *ᵥ
            (K *ᵥ lqgNoiseObs A C (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))) := by
    funext ω
    dsimp only [X]
    simpa only [lqgNoiseState_def, lqgNoiseObs_def] using
      purifiedToOutputPolicy_cost_eq P Q R A B C hK
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)
  rw [hcost_eq]
  exact (integrable_quadForm_memLp _ hX_lp hX_lp).add
    (integrable_quadForm_memLp _ hKη_lp hKη_lp)

/-- **Optimality of Linear Causal Output-Feedback Policies for Time-Varying Gaussian LQG Control**:
for independent zero-mean Gaussian initial state and process/measurement noise sequences with
arbitrary positive semidefinite covariances, there exists a linear causal output-feedback gain
`G_opt` achieving finite expected quadratic cost and minimizing `expectedQuadraticCostENNReal`
over ALL Borel-measurable causal output-feedback policies `π`. -/
theorem exists_linearOutputGain_isMin_expectedQuadraticCostENNReal
    {T : ℕ} {n m p Ω : Type*} [Fintype n] [Fintype m] [Fintype p]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀m : Measurable x₀) (hvm : ∀ t, Measurable (v t)) (hwm : ∀ t, Measurable (w t))
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ)
    (hx₀0 : ∫ ω, x₀ ω ∂μ = 0) (hv0 : ∀ t, ∫ ω, v t ω ∂μ = 0) (hw0 : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hind_xv : iIndepFun (Option.elim · x₀ v) μ)
    (hind_w : iIndepFun w μ)
    (hind_xvw : (fun ω ↦ (x₀ ω, fun t ↦ v t ω)) ⟂ᵢ[μ] (fun ω t ↦ w t ω)) :
    ∃ G_opt : LinearOutputGain T m p,
      expectedQuadraticCostENNReal μ P Q R A B C G_opt.toPolicy
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
      ENNReal.ofReal (expectedQuadraticCost μ P Q R A B C G_opt.toPolicy
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp)) ∧
      ∀ π : CausalOutputPolicy T m p, (∀ t, Measurable (π t)) →
        expectedQuadraticCostENNReal μ P Q R A B C G_opt.toPolicy
          (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≤
        expectedQuadraticCostENNReal μ P Q R A B C π
          (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) := by
  classical
  have hofLp_n : Measurable (fun x : EuclideanSpace ℝ n ↦ x.ofLp) :=
    measurable_pi_iff.mpr fun i ↦ (coordCLM i).continuous.measurable
  have hofLp_p : Measurable (fun x : EuclideanSpace ℝ p ↦ x.ofLp) :=
    measurable_pi_iff.mpr fun j ↦ (coordCLM j).continuous.measurable
  obtain ⟨L_est, hL_est⟩ := exists_kalmanEstimator_of_gaussian A C hx₀g hvg hwg
    hx₀0 hv0 hw0 hind_xv hind_w hind_xvw
  set K_opt := gaussianLQGPurifiedOptimalGain A B Q R P L_est
  have hK_mem := gaussianLQGPurifiedOptimalGain_mem_causalGainSet A B Q R P L_est
  let G_opt : LinearOutputGain T m p :=
    linearGainOfBlock (K_opt * (1 + batchObsMatrix C * batchInputMatrix A B * K_opt)⁻¹)
  have hG_pol : G_opt.toPolicy = purifiedToOutputPolicy A B C K_opt :=
    (purifiedToOutputPolicy_def A B C K_opt).symm
  have hR_psd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  have hint_opt : Integrable (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C G_opt.toPolicy
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).1
      (closedLoopTraj A B C G_opt.toPolicy
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1) μ := by
    rw [hG_pol]
    exact integrable_quadraticTrajectoryCost_purifiedToOutputPolicy P Q R A B C hK_mem hx₀g hvg hwg
  have henn_opt : expectedQuadraticCostENNReal μ P Q R A B C G_opt.toPolicy
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
      ENNReal.ofReal (expectedQuadraticCost μ P Q R A B C G_opt.toPolicy
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp)) :=
    expectedQuadraticCostENNReal_eq_ofReal A B C G_opt.toPolicy
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp)
      hP hQ hR_psd hint_opt
  have hfin_opt : expectedQuadraticCostENNReal μ P Q R A B C G_opt.toPolicy
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≠ ⊤ := by
    rw [henn_opt]; exact ENNReal.ofReal_ne_top
  have hval_opt : expectedQuadraticCost μ P Q R A B C G_opt.toPolicy
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
      lqgBaselineCost μ P Q R A B C x₀ v w L_est := by
    have hdecomp := expectedQuadraticCost_eq_baseline_add_feedback A B C
      G_opt.measurable_toPolicy hP hQ hR hx₀m hvm hwm hx₀g hvg hwg hv0 hind_xv hind_xvw
      L_est hL_est hfin_opt
    dsimp only at hdecomp
    have hz_zero : ∀ t ω,
        (closedLoopTraj A B C G_opt.toPolicy (x₀ ω).ofLp
          (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1 t +
        lqgStateFeedbackGain A B Q R P t *ᵥ
          (tvStateRollout A B 0
            (closedLoopTraj A B C G_opt.toPolicy (x₀ ω).ofLp
              (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1 0 t.castSucc +
            L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
              (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))) = 0 := by
      intro t ω
      rw [hG_pol]
      exact gaussianLQGPurifiedOptimalGain_cancels A B C Q R P L_est
        (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp) t
    rw [hdecomp]
    simp_rw [hz_zero, zero_dotProduct, integral_zero, Finset.sum_const_zero, add_zero]
  refine ⟨G_opt, henn_opt, fun π hπ ↦ ?_⟩
  by_cases hfin : expectedQuadraticCostENNReal μ P Q R A B C π
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) = ⊤
  · rw [hfin]; exact le_top
  · have hint_π := integrable_quadraticTrajectoryCost_of_expectedQuadraticCostENNReal_ne_top
      A B C hπ (x₀ := fun ω ↦ (x₀ ω).ofLp) (v := fun t ω ↦ (v t ω).ofLp)
      (w := fun t ω ↦ (w t ω).ofLp)
      (hofLp_n.comp hx₀m) (fun t ↦ hofLp_n.comp (hvm t)) (fun t ↦ hofLp_p.comp (hwm t))
      hP hQ hR_psd hfin
    have henn_π : expectedQuadraticCostENNReal μ P Q R A B C π
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
        ENNReal.ofReal (expectedQuadraticCost μ P Q R A B C π
          (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp)) :=
      expectedQuadraticCostENNReal_eq_ofReal A B C π
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp)
        hP hQ hR_psd hint_π
    have hdecomp_π := expectedQuadraticCost_eq_baseline_add_feedback A B C
      hπ hP hQ hR hx₀m hvm hwm hx₀g hvg hwg hv0 hind_xv hind_xvw L_est hL_est hfin
    dsimp only at hdecomp_π
    have hsum_nn : 0 ≤ ∑ t : Fin T, ∫ ω,
        ((closedLoopTraj A B C π (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1 t +
          lqgStateFeedbackGain A B Q R P t *ᵥ
            (tvStateRollout A B 0
              (closedLoopTraj A B C π (x₀ ω).ofLp
                (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1 0 t.castSucc +
              L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
                (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)))) ⬝ᵥ
        (lqgControlHessian A B Q R P t *ᵥ
          ((closedLoopTraj A B C π (x₀ ω).ofLp
              (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1 t +
            lqgStateFeedbackGain A B Q R P t *ᵥ
              (tvStateRollout A B 0
                (closedLoopTraj A B C π (x₀ ω).ofLp
                  (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)).2.1 0 t.castSucc +
                L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
                  (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))))) ∂μ := by
      refine Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ ?_
      rw [Pi.zero_apply]
      simpa only [star_trivial] using
        (posDef_lqgControlHessian A B hP hQ hR t).posSemidef.dotProduct_mulVec_nonneg _
    rw [henn_opt, henn_π]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Concrete non-degenerate standard-Gaussian witness on `T = 1, n = m = p = Fin 1` exhibiting
global optimality of `G_opt.toPolicy` over all measurable causal output-feedback policies. -/
theorem exists_gaussianLQG_optimality_fin_one_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1))
      (v w : Fin 1 → Ω → EuclideanSpace ℝ (Fin 1))
      (G_opt : LinearOutputGain 1 (Fin 1) (Fin 1)),
      HasGaussianLaw x₀ μ ∧ (∀ t, HasGaussianLaw (v t) μ) ∧ (∀ t, HasGaussianLaw (w t) μ) ∧
      expectedQuadraticCostENNReal μ (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) G_opt.toPolicy
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≠ ⊤ ∧
      ∀ π : CausalOutputPolicy 1 (Fin 1) (Fin 1), (∀ t, Measurable (π t)) →
        expectedQuadraticCostENNReal μ (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) G_opt.toPolicy
          (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≤
        expectedQuadraticCostENNReal μ (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) π
          (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) := by
  let I := Option (Fin 1) ⊕ Fin 1
  let E := EuclideanSpace ℝ (Fin 1)
  let g1 : Measure E := multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Ω := I → E
  let μ : Measure Ω := Measure.pi (fun _ : I ↦ g1)
  let x₀ : Ω → E := fun ω ↦ ω (Sum.inl none)
  let v : Fin 1 → Ω → E := fun t ω ↦ ω (Sum.inl (some t))
  let w : Fin 1 → Ω → E := fun t ω ↦ ω (Sum.inr t)
  have hlaw : ∀ i : I, HasLaw (fun ω : Ω ↦ ω i) g1 μ := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval (μ := fun _ : I ↦ g1) i).map_eq }
  have hgauss : ∀ i : I, HasGaussianLaw (fun ω : Ω ↦ ω i) μ := fun i ↦ (hlaw i).hasGaussianLaw
  have hzero : ∀ i : I, ∫ ω, ω i ∂μ = 0 := fun i ↦ by
    rw [(hlaw i).integral_eq, integral_id_multivariateGaussian]
  have hind_all : iIndepFun (fun i (ω : Ω) ↦ ω i) μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_xv : iIndepFun (Option.elim · x₀ v) μ := by
    have hpre := hind_all.precomp Sum.inl_injective
    convert hpre using 1; funext o ω; rcases o <;> rfl
  have hind_w : iIndepFun w μ := hind_all.precomp Sum.inr_injective
  have hind_xvw : (fun ω ↦ (x₀ ω, fun t ↦ v t ω)) ⟂ᵢ[μ] (fun ω t ↦ w t ω) := by
    let S₁ : Finset I := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset I := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂, Finset.disjoint_left]
    have hfin := hind_all.indepFun_finset S₁ S₂ hdisj (fun i ↦ measurable_pi_apply i)
    let f₁ : (S₁ → E) → E × (Fin 1 → E) := fun q ↦
      (q ⟨Sum.inl none, Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩,
       fun t ↦ q ⟨Sum.inl (some t), Finset.mem_map.mpr ⟨some t, Finset.mem_univ _, rfl⟩⟩)
    let f₂ : (S₂ → E) → (Fin 1 → E) := fun q t ↦
      q ⟨Sum.inr t, Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
    have hf₁ : Measurable f₁ :=
      (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hfin.comp hf₁ hf₂
  obtain ⟨G_opt, henn, hmin⟩ := exists_linearOutputGain_isMin_expectedQuadraticCostENNReal
    (P := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (Q := fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (R := fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (x₀ := x₀) (v := v) (w := w)
    (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.PosDef.one)
    (measurable_pi_apply (Sum.inl none))
    (fun t ↦ measurable_pi_apply (Sum.inl (some t)))
    (fun t ↦ measurable_pi_apply (Sum.inr t))
    (hgauss (Sum.inl none))
    (fun t ↦ hgauss (Sum.inl (some t)))
    (fun t ↦ hgauss (Sum.inr t))
    (hzero (Sum.inl none))
    (fun t ↦ hzero (Sum.inl (some t)))
    (fun t ↦ hzero (Sum.inr t))
    hind_xv hind_w hind_xvw
  refine ⟨Ω, inferInstance, μ, inferInstance, x₀, v, w, G_opt, hgauss _, fun _ ↦ hgauss _,
    fun _ ↦ hgauss _, ?_, hmin⟩
  rw [henn]; exact ENNReal.ofReal_ne_top

end Optimization
