module

public import PaperLib.Probability.RandomMatrixUniversality.RealGaussianNorm

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Macroscopic Operator-Norm Bounds for Non-Symmetric Real Gaussian Variance-Profile Matrices

Under standard Lean axioms, this module establishes superpolynomial macroscopic Euclidean
operator-norm upper tail bounds and Borel--Cantelli almost-sure asymptotic upper bounds for
non-symmetric real Gaussian random matrices with independent entries and general variance profiles,
via the Hermitian/symmetric block dilation `[[0, M], [Mᵀ, 0]]`:

1. **Symmetric block dilation (`symmDilationMatrix`)**:
   embeds any `N × N` real matrix `M` into a `2N × 2N` real symmetric matrix preserving the
   Euclidean operator norm identically (`l2_opNorm_symmDilationMatrix :
   ‖symmDilationMatrix M‖ = ‖M‖`).
2. **Superpolynomial upper tail and Borel--Cantelli bounds**:
   for independent centered Gaussian entries `M N ω i j` of variances `v N i j ≥ 0` satisfying
   `v N i j ≤ c₂ / N` and both row and column variance sums `≤ ρ + c₃ / N`, reducing to
   `measure_l2_opNorm_gt_le_inv_pow_realGaussianProfileMatrix` on `symmDilationMatrix (M N ω)`
   yields `P(2 √ρ + δ < ‖M N ω‖) ≤ N⁻ᴰ` eventually
   (`measure_l2_opNorm_gt_le_inv_pow_rectGaussianProfile`) and almost-sure asymptotic boundedness
   (`ae_eventually_l2_opNorm_le_rectGaussianProfile`).
3. **Base cases and non-degeneracy**:
   almost-sure vanishing under zero variances (`ae_l2_opNorm_eq_zero_of_hasLaw_gaussianReal_zero`)
   and strictly positive upper-tail mass for `1 × 1` Gaussian matrices of positive variance
   (`exists_pos_measure_l2_opNorm_gt_rect_one_by_one`).

## Main declarations

* `ProbabilityTheory.symmDilationMatrix`, `symmDilationMatrix_def`,
  `isSymm_symmDilationMatrix`, `symmDilationMatrix_zero`, `l2_opNorm_symmDilationMatrix`.
* `ProbabilityTheory.measure_l2_opNorm_gt_le_inv_pow_rectGaussianProfile`,
  `ProbabilityTheory.ae_eventually_l2_opNorm_le_rectGaussianProfile`.
* `ProbabilityTheory.ae_l2_opNorm_eq_zero_of_hasLaw_gaussianReal_zero`,
  `ProbabilityTheory.exists_pos_measure_l2_opNorm_gt_rect_one_by_one`.

## References

* Maxime Clenet, François Massol, Jamal Najim, *Impact of a block structure on the
  Lotka-Volterra model*, arXiv:2311.09470 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Symmetric `2N × 2N` block dilation and exact operator-norm isometry -/

section SymmDilation

private def dilEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  (finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm)

private lemma l2_opNorm_reindex_le {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    ‖A.reindex e₁ e₂‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ x.ofLp (e₂ j))
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl
  have hmul : ‖(A.reindex e₁ e₂).toEuclideanLin x‖ = ‖A.toEuclideanLin y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine (Fintype.sum_equiv e₁ _ _ fun i ↦ ?_).symm
    congr 2
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, y]
    exact Fintype.sum_equiv e₂ (fun j ↦ A i j * x.ofLp (e₂ j))
      (fun k ↦ A i (e₂.symm k) * x.ofLp k) (fun j ↦ by simp)
  calc ‖((A.reindex e₁ e₂).toEuclideanLin.toContinuousLinearMap) x‖
      = ‖A.toEuclideanLin y‖ := hmul
    _ ≤ ‖A‖ * ‖y‖ := A.l2_opNorm_mulVec y
    _ = ‖A‖ * ‖x‖ := by rw [hy_norm]

private lemma l2_opNorm_reindex {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    ‖A.reindex e₁ e₂‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e₁ e₂ A) ?_
  simpa using l2_opNorm_reindex_le e₁.symm e₂.symm (A.reindex e₁ e₂)

/-- The `2N × 2N` symmetric block dilation `[[0, M], [Mᵀ, 0]]` of a real `N × N` matrix `M`,
indexed on `Fin (2 * N)`. -/
def symmDilationMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) M Mᵀ 0).reindex
    ((finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm))
    ((finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm))

/-- Definitional expansion of `ProbabilityTheory.symmDilationMatrix`. -/
theorem symmDilationMatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    symmDilationMatrix M =
      (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) M Mᵀ 0).reindex
        ((finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm))
        ((finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm)) := (rfl)

/-- `symmDilationMatrix M` is symmetric for every real `N × N` matrix `M`. -/
theorem isSymm_symmDilationMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (symmDilationMatrix M).IsSymm := by
  have hblk : (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) M Mᵀ 0).IsSymm :=
    Matrix.IsSymm.fromBlocks Matrix.isSymm_zero rfl Matrix.isSymm_zero
  simpa [symmDilationMatrix_def] using hblk.submatrix _

/-- The symmetric dilation of the zero matrix is the zero matrix. -/
@[simp] theorem symmDilationMatrix_zero (N : ℕ) :
    symmDilationMatrix (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext u w
  simp only [symmDilationMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.zero_apply, transpose_zero]
  cases (((finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm)).symm u) <;>
    cases (((finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm)).symm w) <;>
    simp

/-- `symmDilationMatrix M` preserves the Euclidean operator norm identically. -/
@[simp] theorem l2_opNorm_symmDilationMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖symmDilationMatrix M‖ = ‖M‖ := by
  rw [symmDilationMatrix_def, l2_opNorm_reindex]
  let B := Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) M Mᵀ 0
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))
    have hz_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
    have hBz_sq : ‖B.toEuclideanLin z‖ ^ 2 =
        ‖M.toEuclideanLin v‖ ^ 2 + ‖Mᵀ.toEuclideanLin u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        simp [B, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        simp [B, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type]
    have htr_norm : ‖Mᵀ‖ = ‖M‖ := by
      have hstar : Mᵀ = star M := by ext i j; simp
      rw [hstar, norm_star]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg z))).mp ?_
    calc ‖(B.toEuclideanLin.toContinuousLinearMap) z‖ ^ 2
        = ‖M.toEuclideanLin v‖ ^ 2 + ‖Mᵀ.toEuclideanLin u‖ ^ 2 := hBz_sq
      _ ≤ (‖M‖ * ‖v‖) ^ 2 + (‖Mᵀ‖ * ‖u‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec v) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (Mᵀ.l2_opNorm_mulVec u) 2)
      _ = ‖M‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by rw [htr_norm]; ring
      _ = (‖M‖ * ‖z‖) ^ 2 := by rw [hz_sq, mul_pow]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    let xR : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun j ↦ x.ofLp j))
    have hxR_norm : ‖xR‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [xR]
    have hmul : ‖M.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin xR‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hL : ∑ i : Fin N, ‖(B.toEuclideanLin xR).ofLp (Sum.inl i)‖ ^ 2 =
          ∑ i : Fin N, ‖(M.toEuclideanLin x).ofLp i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        simp [B, xR, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type]
      rw [hL]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ‖(M.toEuclideanLin.toContinuousLinearMap) x‖
        ≤ ‖B.toEuclideanLin xR‖ := hmul
      _ ≤ ‖B‖ * ‖xR‖ := B.l2_opNorm_mulVec xR
      _ = ‖B‖ * ‖x‖ := by rw [hxR_norm]

end SymmDilation

/-! ### Section 2: Dilated variance profiles and main non-symmetric tail bounds -/

section RectGaussianTail

private def dilVar {N : ℕ} (v : Fin N → Fin N → ℝ) (u w : Fin (2 * N)) : ℝ :=
  match (dilEquiv N).symm u, (dilEquiv N).symm w with
  | Sum.inl i, Sum.inr j => v i j
  | Sum.inr j, Sum.inl i => v i j
  | _, _ => 0

@[simp] private lemma dilVar_inl_inl {N : ℕ} (v : Fin N → Fin N → ℝ) (i j : Fin N) :
    dilVar v (dilEquiv N (Sum.inl i)) (dilEquiv N (Sum.inl j)) = 0 := by
  simp [dilVar]

@[simp] private lemma dilVar_inl_inr {N : ℕ} (v : Fin N → Fin N → ℝ) (i j : Fin N) :
    dilVar v (dilEquiv N (Sum.inl i)) (dilEquiv N (Sum.inr j)) = v i j := by
  simp [dilVar]

@[simp] private lemma dilVar_inr_inl {N : ℕ} (v : Fin N → Fin N → ℝ) (j i : Fin N) :
    dilVar v (dilEquiv N (Sum.inr j)) (dilEquiv N (Sum.inl i)) = v i j := by
  simp [dilVar]

@[simp] private lemma dilVar_inr_inr {N : ℕ} (v : Fin N → Fin N → ℝ) (i j : Fin N) :
    dilVar v (dilEquiv N (Sum.inr i)) (dilEquiv N (Sum.inr j)) = 0 := by
  simp [dilVar]

private lemma dilVar_congr {N₁ N₂ : ℕ} (h : N₁ = N₂) (v : (N : ℕ) → Fin N → Fin N → ℝ)
    (u w : Fin (2 * N₁)) :
    dilVar (v N₂) (finCongr (by rw [h]) u) (finCongr (by rw [h]) w) = dilVar (v N₁) u w := by
  subst h; rfl

private lemma aemeasurable_matrix_of_entry_rect {α m n β : Type*} [MeasurableSpace α]
    [Countable m] [Countable n] [MeasurableSpace β] {μ : Measure α} {f : α → Matrix m n β}
    (hf : ∀ i j, AEMeasurable (fun x ↦ f x i j) μ) : AEMeasurable f μ :=
  (Matrix.measurable_iff.mpr fun i j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hf i j)

/-- **Superpolynomial macroscopic operator-norm tail bound** for non-symmetric real Gaussian
variance-profile matrices with independent entries, proved via `2N × 2N` symmetric dilation
`symmDilationMatrix`. -/
theorem measure_l2_opNorm_gt_le_inv_pow_rectGaussianProfile
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 ≤ ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (v : (N : ℕ) → Fin N → Fin N → ℝ)
    (hnn : ∀ N i j, 0 ≤ v N i j)
    (hrow : ∀ N i, ∑ j : Fin N, v N i j ≤ ρ + c₃ / (N : ℝ))
    (hcol : ∀ N j, ∑ i : Fin N, v N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, v N i j ≤ c₂ / (N : ℝ))
    (M : (N : ℕ) → Ω N → Matrix (Fin N) (Fin N) ℝ)
    (hind : ∀ N, iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ M N ω p.1 p.2) (P N))
    (hlaw : ∀ N (i j : Fin N),
      HasLaw (fun ω ↦ M N ω i j) (gaussianReal 0 (v N i j).toNNReal) (P N))
    (D : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      P N {ω | 2 * Real.sqrt ρ + δ < ‖M N ω‖} ≤ ENNReal.ofReal ((N : ℝ)⁻¹ ^ D) := by
  let a : (K : ℕ) → Fin K → Fin K → ℝ := fun K ↦
    if h : Even K then
      let hcast : K = 2 * (K / 2) := by rcases h with ⟨k, hk⟩; omega
      fun u w ↦ dilVar (v (K / 2)) (finCongr hcast u) (finCongr hcast w)
    else fun _ _ ↦ 0
  have hsym_a (K : ℕ) (u w : Fin K) : a K u w = a K w u := by
    dsimp only [a]; split_ifs with h
    · dsimp only [dilVar]
      cases (dilEquiv (K / 2)).symm (finCongr _ u) <;>
        cases (dilEquiv (K / 2)).symm (finCongr _ w) <;> rfl
    · rfl
  have hnn_a (K : ℕ) (u w : Fin K) : 0 ≤ a K u w := by
    dsimp only [a]; split_ifs with h
    · dsimp only [dilVar]
      cases (dilEquiv (K / 2)).symm (finCongr _ u) <;>
        cases (dilEquiv (K / 2)).symm (finCongr _ w)
      · exact le_rfl
      · exact hnn _ _ _
      · exact hnn _ _ _
      · exact le_rfl
    · exact le_rfl
  let c₃' : ℝ := max (2 * c₃) 0
  have hrow_a (K : ℕ) (u : Fin K) : ∑ w : Fin K, a K u w ≤ ρ + c₃' / (K : ℝ) := by
    dsimp only [a]; split_ifs with h
    · have hcast : K = 2 * (K / 2) := by rcases h with ⟨k, hk⟩; omega
      have hKcast : (K : ℝ) = 2 * ((K / 2 : ℕ) : ℝ) := by exact_mod_cast hcast
      have hsum : ∑ w : Fin K, dilVar (v (K / 2)) (finCongr hcast u) (finCongr hcast w) =
          ∑ s : Fin (K / 2) ⊕ Fin (K / 2),
            dilVar (v (K / 2)) (finCongr hcast u) (dilEquiv (K / 2) s) :=
        Fintype.sum_equiv ((finCongr hcast).trans (dilEquiv (K / 2)).symm) _ _ (fun w ↦ by simp)
      rw [hsum, Fintype.sum_sum_type]
      have hbound : c₃ / ((K / 2 : ℕ) : ℝ) ≤ c₃' / (K : ℝ) := by
        by_cases hK0 : K = 0
        · subst hK0; simp
        · have hpos : (0 : ℝ) < (K / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
          rw [hKcast]
          calc c₃ / ((K / 2 : ℕ) : ℝ) = (2 * c₃) / (2 * ((K / 2 : ℕ) : ℝ)) := by
                field_simp [hpos.ne']
            _ ≤ c₃' / (2 * ((K / 2 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      obtain ⟨su, hsu⟩ := (dilEquiv (K / 2)).surjective (finCongr hcast u)
      rw [← hsu]
      rcases su with i | j
      · simp only [dilVar_inl_inl, Finset.sum_const_zero, zero_add, dilVar_inl_inr]
        exact (hrow (K / 2) i).trans (by linarith)
      · simp only [dilVar_inr_inl, dilVar_inr_inr, Finset.sum_const_zero, add_zero]
        exact (hcol (K / 2) j).trans (by linarith)
    · simp only [Finset.sum_const_zero]
      have : 0 ≤ c₃' / (K : ℝ) := div_nonneg (le_max_right _ _) (Nat.cast_nonneg K)
      linarith
  have hmax_a (K : ℕ) (u w : Fin K) : a K u w ≤ (2 * c₂) / (K : ℝ) := by
    dsimp only [a]; split_ifs with h
    · have hcast : K = 2 * (K / 2) := by rcases h with ⟨k, hk⟩; omega
      have hKcast : (K : ℝ) = 2 * ((K / 2 : ℕ) : ℝ) := by exact_mod_cast hcast
      have hbd (i j : Fin (K / 2)) : v (K / 2) i j ≤ (2 * c₂) / (K : ℝ) := by
        by_cases hK0 : K = 0
        · exact Fin.elim0 (by subst hK0; exact i)
        · have hpos : (0 : ℝ) < (K / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
          rw [hKcast, show (2 * c₂) / (2 * ((K / 2 : ℕ) : ℝ)) = c₂ / ((K / 2 : ℕ) : ℝ) by
            field_simp [hpos.ne']]
          exact hmax (K / 2) i j
      dsimp only [dilVar]
      cases (dilEquiv (K / 2)).symm (finCongr hcast u) <;>
        cases (dilEquiv (K / 2)).symm (finCongr hcast w)
      · exact div_nonneg (by positivity) (Nat.cast_nonneg K)
      · exact hbd _ _
      · exact hbd _ _
      · exact div_nonneg (by positivity) (Nat.cast_nonneg K)
    · exact div_nonneg (by positivity) (Nat.cast_nonneg K)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (measure_l2_opNorm_gt_le_inv_pow_realGaussianProfileMatrix hρ (by positivity) hδ
      a hsym_a hnn_a hrow_a hmax_a (D + 1))
  filter_upwards [eventually_ge_atTop (max K₀ 1)] with N hN
  have hK₀_le : K₀ ≤ 2 * N := by have := (le_max_left K₀ 1).trans hN; omega
  have hN1 : 1 ≤ N := (le_max_right K₀ 1).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have ha_2N (u w : Fin (2 * N)) : a (2 * N) u w = dilVar (v N) u w := by
    have heven : Even (2 * N) := even_two_mul N
    simp only [a, heven, ↓reduceDIte]
    exact dilVar_congr (Nat.mul_div_cancel_left N zero_lt_two).symm v u w
  let U := {uw : Fin (2 * N) × Fin (2 * N) // uw.1 ≤ uw.2}
  have hlaw_dil : ∀ u w : Fin (2 * N), u ≤ w →
      HasLaw (fun ω ↦ symmDilationMatrix (M N ω) u w)
        (gaussianReal 0 (a (2 * N) u w).toNNReal) (P N) := by
    intro u w _
    rw [ha_2N u w]
    have hentry (ω : Ω N) : symmDilationMatrix (M N ω) u w =
        match (dilEquiv N).symm u, (dilEquiv N).symm w with
        | Sum.inl i, Sum.inr j => M N ω i j
        | Sum.inr j, Sum.inl i => M N ω i j
        | _, _ => 0 := by
      simp only [symmDilationMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) (M N ω) (M N ω)ᵀ 0
        ((dilEquiv N).symm u) ((dilEquiv N).symm w) = _
      cases (dilEquiv N).symm u <;> cases (dilEquiv N).symm w <;> simp
    simp_rw [hentry]; dsimp only [dilVar]
    cases (dilEquiv N).symm u <;> cases (dilEquiv N).symm w
    · exact ⟨aemeasurable_const, by simp [Measure.map_const, gaussianReal_zero_var]⟩
    · exact hlaw N _ _
    · exact hlaw N _ _
    · exact ⟨aemeasurable_const, by simp [Measure.map_const, gaussianReal_zero_var]⟩
  have hind_dil : iIndepFun
      (fun p : U ↦ fun ω ↦ symmDilationMatrix (M N ω) p.val.1 p.val.2) (P N) := by
    let ι₁ := {p : U // p.val.1.val < N ∧ N ≤ p.val.2.val}
    let emb : ι₁ → Fin N × Fin N := fun q ↦
      (⟨q.val.val.1.val, q.property.1⟩, ⟨q.val.val.2.val - N, by have := q.val.val.2.isLt; omega⟩)
    have hemb : Function.Injective emb := by
      rintro ⟨⟨⟨u₁, w₁⟩, _⟩, hu₁, hw₁⟩ ⟨⟨⟨u₂, w₂⟩, _⟩, hu₂, hw₂⟩ h
      change N ≤ w₁.val at hw₁; change N ≤ w₂.val at hw₂
      have h1 : u₁.val = u₂.val := congrArg (fun p ↦ p.1.val) h
      have h2 : w₁.val - N = w₂.val - N := congrArg (fun p ↦ p.2.val) h
      have hw_eq : w₁.val = w₂.val := by omega
      exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext hw_eq)))
    have heval_eq (q : ι₁) (ω : Ω N) :
        symmDilationMatrix (M N ω) q.val.val.1 q.val.val.2 = M N ω (emb q).1 (emb q).2 := by
      have hu : (dilEquiv N).symm q.val.val.1 = Sum.inl (emb q).1 := by
        apply (dilEquiv N).injective
        simp [dilEquiv, emb, finSumFinEquiv_apply_left]
      have hw : (dilEquiv N).symm q.val.val.2 = Sum.inr (emb q).2 := by
        apply (dilEquiv N).injective
        simp only [Equiv.apply_symm_apply, dilEquiv, Equiv.trans_apply,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.ext_iff, Fin.val_cast,
          Fin.val_natAdd, emb]
        have := q.property.2; omega
      simp only [symmDilationMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) (M N ω) (M N ω)ᵀ 0
        ((dilEquiv N).symm q.val.val.1) ((dilEquiv N).symm q.val.val.2) = _
      rw [hu, hw]; simp
    have hzero_outside (p : U) (hnot : ¬ (p.val.1.val < N ∧ N ≤ p.val.2.val)) (ω : Ω N) :
        symmDilationMatrix (M N ω) p.val.1 p.val.2 = 0 := by
      have hp_le : p.val.1.val ≤ p.val.2.val := p.property
      simp only [symmDilationMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) (M N ω) (M N ω)ᵀ 0
        ((dilEquiv N).symm p.val.1) ((dilEquiv N).symm p.val.2) = 0
      by_cases h1 : p.val.1.val < N
      · have h2 : p.val.2.val < N := by omega
        have hu : (dilEquiv N).symm p.val.1 = Sum.inl ⟨p.val.1.val, h1⟩ := by
          apply (dilEquiv N).injective; simp [dilEquiv, finSumFinEquiv_apply_left]
        have hw : (dilEquiv N).symm p.val.2 = Sum.inl ⟨p.val.2.val, h2⟩ := by
          apply (dilEquiv N).injective; simp [dilEquiv, finSumFinEquiv_apply_left]
        rw [hu, hw]; simp
      · have hu : (dilEquiv N).symm p.val.1 =
            Sum.inr ⟨p.val.1.val - N, by have := p.val.1.isLt; omega⟩ := by
          apply (dilEquiv N).injective
          simp only [Equiv.apply_symm_apply, dilEquiv, Equiv.trans_apply,
            finSumFinEquiv_apply_right, finCongr_apply, Fin.ext_iff, Fin.val_cast,
            Fin.val_natAdd]; omega
        have hw : (dilEquiv N).symm p.val.2 =
            Sum.inr ⟨p.val.2.val - N, by have := p.val.2.isLt; omega⟩ := by
          apply (dilEquiv N).injective
          simp only [Equiv.apply_symm_apply, dilEquiv, Equiv.trans_apply,
            finSumFinEquiv_apply_right, finCongr_apply, Fin.ext_iff, Fin.val_cast,
            Fin.val_natAdd]; omega
        rw [hu, hw]; simp
    have hind_inner : iIndepFun
        (fun q : ι₁ ↦ fun ω ↦ symmDilationMatrix (M N ω) q.val.val.1 q.val.val.2) (P N) :=
      ((hind N).precomp hemb).congr fun q ↦ Filter.Eventually.of_forall fun ω ↦ (heval_eq q ω).symm
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_inner ⊢
    intro S sets hsets
    classical
    let S₁ : Finset ι₁ := Finset.univ.filter fun q : ι₁ ↦ q.val ∈ S
    have h_outside : ∀ p ∈ S, ¬ (p.val.1.val < N ∧ N ≤ p.val.2.val) →
        (fun ω ↦ symmDilationMatrix (M N ω) p.val.1 p.val.2) ⁻¹' sets p =
          if (0 : ℝ) ∈ sets p then univ else ∅ := fun p _ hnot ↦ by
      ext ω; simp [hzero_outside p hnot ω]
    by_cases h0 : ∀ p ∈ S, ¬ (p.val.1.val < N ∧ N ≤ p.val.2.val) → (0 : ℝ) ∈ sets p
    · have hinter :
          (⋂ p ∈ S, (fun ω ↦ symmDilationMatrix (M N ω) p.val.1 p.val.2) ⁻¹' sets p) =
          ⋂ q ∈ S₁, (fun ω ↦ symmDilationMatrix
              (M N ω) q.val.val.1 q.val.val.2) ⁻¹' sets q.val := by
        ext ω; simp only [mem_iInter, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h q hq ↦ h q.val hq, fun h p hp ↦ ?_⟩
        by_cases hlt : p.val.1.val < N ∧ N ≤ p.val.2.val
        · exact h ⟨p, hlt⟩ hp
        · rw [h_outside p hp hlt]; simp [h0 p hp hlt]
      rw [hinter, hind_inner S₁ (fun q hq ↦ hsets q.val (Finset.mem_filter.mp hq).2),
        ← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p.val.1.val < N ∧ N ≤ p.val.2.val)]
      have h1 : ∏ p ∈ S.filter (fun p ↦ ¬ (p.val.1.val < N ∧ N ≤ p.val.2.val)),
          P N ((fun ω ↦ symmDilationMatrix (M N ω) p.val.1 p.val.2) ⁻¹' sets p) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          rw [Finset.mem_filter] at hp; rw [h_outside p hp.1 hp.2]; simp [h0 p hp.1 hp.2]
      rw [h1, mul_one]
      refine Finset.prod_bij (fun q _ ↦ q.val)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, q.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_filter] at hp
      exact ⟨⟨p, hp.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩
    · obtain ⟨p₀, h0⟩ := Classical.not_forall.mp h0
      obtain ⟨hp₀, h0⟩ := Classical.not_forall.mp h0
      obtain ⟨hnot₀, hzero_not⟩ := not_imp.mp h0
      have hempty : (fun ω ↦ symmDilationMatrix (M N ω) p₀.val.1 p₀.val.2) ⁻¹' sets p₀ = ∅ := by
        rw [h_outside p₀ hp₀ hnot₀]; simp [hzero_not]
      have hinter : (⋂ i ∈ S,
          (fun ω ↦ symmDilationMatrix (M N ω) i.val.1 i.val.2) ⁻¹' sets i) = ∅ :=
        Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp₀).trans hempty.subset)
      rw [hinter, measure_empty]
      exact (Finset.prod_eq_zero hp₀ (by rw [hempty, measure_empty])).symm
  have hmap := map_eq_map_realGaussianProfileMatrix (hsym_a (2 * N)) (hnn_a (2 * N))
    (fun ω ↦ isSymm_symmDilationMatrix (M N ω)) hind_dil hlaw_dil
  let S : Set (Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) := {A | 2 * Real.sqrt ρ + δ < ‖A‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hdil_ae : AEMeasurable (fun ω ↦ symmDilationMatrix (M N ω)) (P N) :=
    aemeasurable_matrix_of_entry_rect fun u w ↦ by
      rcases le_total u w with huw | hwu
      · exact (hlaw_dil u w huw).aemeasurable
      · have heq : (fun ω ↦ symmDilationMatrix (M N ω) u w) =
            fun ω ↦ symmDilationMatrix (M N ω) w u :=
          funext fun ω ↦ congr_fun (congr_fun (isSymm_symmDilationMatrix (M N ω)) w) u
        rw [heq]; exact (hlaw_dil w u hwu).aemeasurable
  have heq : P N {ω | 2 * Real.sqrt ρ + δ < ‖symmDilationMatrix (M N ω)‖} =
      gaussianMatrixMeasure (2 * N)
        {g | 2 * Real.sqrt ρ + δ < ‖realGaussianProfileMatrix (a (2 * N)) g‖} := by
    have h1 := congrArg (fun ν : Measure (Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) ↦ ν S) hmap
    rw [Measure.map_apply_of_aemeasurable hdil_ae hS,
      Measure.map_apply (measurable_realGaussianProfileMatrix (a (2 * N))) hS] at h1
    exact h1
  have hnum : ((2 * N : ℕ) : ℝ)⁻¹ ^ (D + 1) ≤ (N : ℝ)⁻¹ ^ D := by
    have h2NgeN : (N : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (show N ≤ 2 * N by omega)
    have h1 : ((2 * N : ℕ) : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hNpos h2NgeN
    have h2 : ((2 * N : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ 2 * N by omega))
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 D) h2
      (by positivity) (by positivity)).trans_eq (mul_one _)
  calc P N {ω | 2 * Real.sqrt ρ + δ < ‖M N ω‖}
      = P N {ω | 2 * Real.sqrt ρ + δ < ‖symmDilationMatrix (M N ω)‖} := by simp
    _ = gaussianMatrixMeasure (2 * N)
          {g | 2 * Real.sqrt ρ + δ < ‖realGaussianProfileMatrix (a (2 * N)) g‖} := heq
    _ ≤ ENNReal.ofReal (((2 * N : ℕ) : ℝ)⁻¹ ^ (D + 1)) := hK₀ (2 * N) hK₀_le
    _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ ^ D) := ENNReal.ofReal_le_ofReal hnum

/-- **Almost-sure macroscopic operator-norm upper bound** for a sequence of non-symmetric real
Gaussian variance-profile matrices on a common probability space `(Ω, P)`, via Borel--Cantelli. -/
theorem ae_eventually_l2_opNorm_le_rectGaussianProfile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 ≤ ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (v : (N : ℕ) → Fin N → Fin N → ℝ)
    (hnn : ∀ N i j, 0 ≤ v N i j)
    (hrow : ∀ N i, ∑ j : Fin N, v N i j ≤ ρ + c₃ / (N : ℝ))
    (hcol : ∀ N j, ∑ i : Fin N, v N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, v N i j ≤ c₂ / (N : ℝ))
    (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ)
    (hind : ∀ N, iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ M N ω p.1 p.2) P)
    (hlaw : ∀ N (i j : Fin N),
      HasLaw (fun ω ↦ M N ω i j) (gaussianReal 0 (v N i j).toNNReal) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ‖M N ω‖ ≤ 2 * Real.sqrt ρ + δ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (measure_l2_opNorm_gt_le_inv_pow_rectGaussianProfile
      (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hρ hc₂ hδ v hnn hrow hcol hmax M hind hlaw 2)
  let s : ℕ → Set Ω := fun N ↦ {ω | 2 * Real.sqrt ρ + δ < ‖M N ω‖}
  let f : ℕ → ℝ := fun N ↦ if N < N₀ then 1 else (N : ℝ)⁻¹ ^ 2
  have hf_sum : Summable f := by
    rw [← summable_nat_add_iff N₀]
    have hpow : Summable (fun N : ℕ ↦ (N : ℝ)⁻¹ ^ 2) := by simp [inv_pow]
    exact ((summable_nat_add_iff N₀).mpr hpow).congr fun k ↦ by simp [f]
  have hle_f : (fun N ↦ P (s N)) ≤ fun N ↦ ENNReal.ofReal (f N) := fun N ↦ by
    dsimp only [f]; split_ifs with hlt
    · rw [ENNReal.ofReal_one]; exact prob_le_one
    · exact hN₀ N (not_lt.mp hlt)
  have hsum_enn : (∑' N : ℕ, P (s N)) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle_f) hf_sum.tsum_ofReal_lt_top)
  filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
  filter_upwards [hω] with N hN
  exact not_lt.mp hN

end RectGaussianTail

/-! ### Section 3: Base cases and `1 × 1` upper-tail positivity -/

section BaseAndSharpness

/-- **Zero-variance base case**: if every entry of `M : Ω → Matrix (Fin N) (Fin N) ℝ` has law
`gaussianReal 0 0` under `P`, then `‖M ω‖ = 0` almost surely. -/
theorem ae_l2_opNorm_eq_zero_of_hasLaw_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hlaw : ∀ i j : Fin N, HasLaw (fun ω ↦ M ω i j) (gaussianReal 0 0) P) :
    ∀ᵐ ω ∂P, ‖M ω‖ = 0 := by
  have hentry (i j : Fin N) : ∀ᵐ ω ∂P, M ω i j = 0 := by
    have hmeas : MeasurableSet ({(0 : ℝ)}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
    have hzero : P ((fun ω ↦ M ω i j) ⁻¹' {(0 : ℝ)}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hlaw i j).aemeasurable hmeas,
        (hlaw i j).map_eq, gaussianReal_zero_var]
      simp
    exact ae_iff.mpr hzero
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin N, M ω i j = 0 :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hentry i j
  filter_upwards [hall] with ω hω
  have hM : M ω = 0 := by ext i j; exact hω i j
  simp [hM]

/-- **Non-degeneracy witness (`1 × 1` Gaussian upper tail)**: on any measure space `(Ω, P)`,
if `M : Ω → Matrix (Fin 1) (Fin 1) ℝ` has entry `M · 0 0` distributed as
`gaussianReal 0 v.toNNReal` with `v > 0`, then `P(t < ‖M ω‖) > 0` for every `t : ℝ`. -/
theorem exists_pos_measure_l2_opNorm_gt_rect_one_by_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℝ} (hv : 0 < v) (t : ℝ)
    {M : Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hlaw : HasLaw (fun ω ↦ M ω 0 0) (gaussianReal 0 v.toNNReal) P) :
    0 < P {ω | t < ‖M ω‖} := by
  have hsqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hnorm_eq (ω : Ω) : ‖M ω‖ = |M ω 0 0| := by
    have hdiag : M ω = Matrix.diagonal (fun _ : Fin 1 ↦ M ω 0 0) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    conv_lhs => rw [hdiag]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs]
  simp_rw [hnorm_eq]
  have hsub : (fun ω ↦ M ω 0 0) ⁻¹' Ioi (max t 0) ⊆ {ω | t < |M ω 0 0|} := fun ω hω ↦ by
    change max t 0 < M ω 0 0 at hω
    exact (le_max_left t 0).trans_lt (hω.trans_le (le_abs_self _))
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
  have hmap_std : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt v * x) =
      gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv.le, Real.coe_toNNReal v hv.le]
  rw [← hmap_std, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  let u : ℝ := max t 0 / Real.sqrt v
  have hpre : Ioi u ⊆ (fun x : ℝ ↦ Real.sqrt v * x) ⁻¹' Ioi (max t 0) := fun x hx ↦ by
    change u < x at hx
    change max t 0 < Real.sqrt v * x
    have hm := mul_lt_mul_of_pos_left hx hsqrt
    rwa [mul_div_cancel₀ _ hsqrt.ne'] at hm
  refine lt_of_lt_of_le ?_ (measure_mono hpre)
  have hq : 0 < (gaussianReal 0 1).real (Ioi u) := by
    rw [← gaussianQ_eq_measureReal_Ioi]; exact gaussianQ_pos u
  exact pos_iff_ne_zero.mpr fun hzero ↦ by
    rw [Measure.real_def, hzero, ENNReal.toReal_zero] at hq; exact lt_irrefl 0 hq

end BaseAndSharpness

end ProbabilityTheory
