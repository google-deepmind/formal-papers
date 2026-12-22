module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tensor-Train Sketching for Discrete Density Estimation

Linear sketch moment operators, SVD-projected Moore–Penrose gauge reconstruction, generalized
two-sided sketch-CUR recovery, exact population recovery, and universal `{0, 1}` coordinate
sketch existence for one-dimensional tensor-train sketching on discrete product state spaces,
under standard Lean axioms.

## Main declarations

* `TensorTrain.mul_sketch_eq_self_of_isInnerInverse`.
* `TensorTrain.PrefixIdx`, `TensorTrain.SuffixIdx`, `TensorTrain.ttSketchPopBond`,
  `TensorTrain.ttSketchPopCoreSlice`, `TensorTrain.ttSketchEmpiricalBond`,
  `TensorTrain.ttSketchEmpiricalCoreSlice`, `TensorTrain.ttSketchMomentCount`.
* `TensorTrain.ttSketchLeftBasis`, `TensorTrain.isTopLeftSingularBasis_ttSketchLeftBasis`,
  `TensorTrain.ttSketchRightFactor`, `TensorTrain.ttSketchBondPinv`,
  `TensorTrain.ttSketchFromMoments`, `TensorTrain.ttSketchEstimator`,
  `TensorTrain.ttSketchChainSuffix`, `TensorTrain.ttSketchFromMoments_eval_eq_chain`.
* `TensorTrain.ttSketchPopBlock`, `TensorTrain.ttSketchPopCoreSlice_submatrix_eq_popBlock`,
  `TensorTrain.ttSketchPopBlock_mul_pinv_block`, `TensorTrain.ttSketchBondPinv_pop_eq_pinv`,
  `TensorTrain.ttSketchChainSuffix_pop_eq_pinv_mul_block`,
  `TensorTrain.ttSketchFromMoments_pop_eval_eq`.
* `TensorTrain.exists_indicator_ttSketch_of_ne_zero`,
  `TensorTrain.ttSketchFromMoments_correlated_fin_two_eq`,
  `TensorTrain.ttSketchFromMoments_zero_sketch_fin_two_ne`.

## References

* Xun Tang, Yuehaw Khoo, Lexing Ying, *Initialization and training of matrix product state
  probabilistic models*, arXiv:2505.06419 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace TensorTrain

/-! ### 1. Generalized Two-Sided Sketch-CUR Recovery -/

/-- **Generalized two-sided linear sketch-CUR exact recovery.** Over any field `K`, if a
sketched core `Φ * M * Ψ` has the same rank as `M` and `G` is any inner `{1}`-inverse of
`Φ * M * Ψ`, then `(M * Ψ) * G * (Φ * M) = M`. -/
theorem mul_sketch_eq_self_of_isInnerInverse {K α β p q : Type*} [Field K]
    [Fintype α] [Fintype β] [Fintype p] [Fintype q]
    (M : Matrix α β K) (Φ : Matrix p α K) (Ψ : Matrix β q K) (G : Matrix q p K)
    (hG : Matrix.IsInnerInverse (Φ * M * Ψ) G) (hrank : (Φ * M * Ψ).rank = M.rank) :
    (M * Ψ) * G * (Φ * M) = M := by
  obtain ⟨L, R₀, hM⟩ := M.exists_eq_mul_fin_rank; let LI := Φ * L; let RJ := R₀ * Ψ
  have hS : Φ * M * Ψ = LI * RJ := by simp only [hM, LI, RJ, Matrix.mul_assoc]
  have hcard : (Φ * M * Ψ).rank = Fintype.card (Fin M.rank) := by rw [hrank, Fintype.card_fin]
  have hLI := (Matrix.rank_eq_card_iff_mulVec_injective LI).mp
    (Matrix.rank_left_factor_eq hcard hS)
  have hRJ := (Matrix.rank_eq_card_iff_vecMul_injective RJ).mp <| le_antisymm
    RJ.rank_le_card_height (hcard.symm.trans_le
      ((congrArg Matrix.rank hS).trans_le (Matrix.rank_mul_le_right LI RJ)))
  have hinner : LI * (RJ * G * LI * RJ) = LI * RJ := by
    calc LI * (RJ * G * LI * RJ) = (LI * RJ) * G * (LI * RJ) := by simp only [Matrix.mul_assoc]
      _ = LI * RJ := by rw [← hS, hG.mul_mul_eq_self, hS]
  have h1 : RJ * G * LI * RJ = RJ := by
    ext i j; refine congrFun (hLI (funext fun a ↦ ?_) :
      (fun r ↦ (RJ * G * LI * RJ) r j) = fun r ↦ RJ r j) i
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun X : Matrix p q K ↦ X a j) hinner
  have hmid : RJ * G * LI = 1 := by
    ext i j; refine congrFun (hRJ (funext fun b ↦ ?_) : (fun c ↦ (RJ * G * LI) i c) =
      fun c ↦ (1 : Matrix (Fin M.rank) (Fin M.rank) K) i c) j
    simpa only [Matrix.vecMul, dotProduct, Matrix.mul_apply] using
      congrArg (fun X : Matrix (Fin M.rank) q K ↦ X i b) (h1.trans (Matrix.one_mul RJ).symm)
  calc M * Ψ * G * (Φ * M) = L * (RJ * G * LI) * R₀ := by simp only [hM, LI, RJ, Matrix.mul_assoc]
    _ = M := by rw [hmid, Matrix.mul_one, ← hM]

/-! ### 2. Prefix/Suffix Index Spaces and Sketch Moment Operators -/

/-- Left-prefix multi-index space on modes `q < k` for mode dimensions `m : Fin d → ℕ`. -/
abbrev PrefixIdx {d : ℕ} (m : Fin d → ℕ) (k : ℕ) : Type :=
  (q : {q : Fin d // q.val < k}) → Fin (m q.val)

/-- Right-suffix multi-index space on modes `q ≥ k` for mode dimensions `m : Fin d → ℕ`. -/
abbrev SuffixIdx {d : ℕ} (m : Fin d → ℕ) (k : ℕ) : Type :=
  (q : {q : Fin d // k ≤ q.val}) → Fin (m q.val)

section Moments
variable {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ} (X : ((q : Fin d) → Fin (m q)) → ℝ)
  (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
  (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)

/-- Population bond moment matrix `Φ_k * prefixUnfolding X k * Ψ_k` at cut `k`. -/
@[expose] def ttSketchPopBond (k : Fin (d + 1)) : Matrix (Fin (L k)) (Fin (R k)) ℝ :=
  Φ k * prefixUnfolding X k.val * Ψ k

/-- Definitional expansion of `TensorTrain.ttSketchPopBond`. -/
theorem ttSketchPopBond_def (k : Fin (d + 1)) :
    ttSketchPopBond X Φ Ψ k = Φ k * prefixUnfolding X k.val * Ψ k := rfl

/-- Entrywise expansion of `ttSketchPopBond` as a population moment over full configurations. -/
@[simp, grind =] theorem ttSketchPopBond_apply (k : Fin (d + 1)) (a : Fin (L k)) (b : Fin (R k)) :
    ttSketchPopBond X Φ Ψ k a b =
      ∑ x : (q : Fin d) → Fin (m q), X x * Φ k a (fun q ↦ x q.val) * Ψ k (fun q ↦ x q.val) b := by
  rw [ttSketchPopBond_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, prefixUnfolding_apply, Finset.sum_mul]
  rw [← (spliceIdxEquiv d m k.val).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [spliceIdxEquiv_apply, show
      (fun q : {q : Fin d // q.val < k.val} ↦ spliceIdx k.val u v q.val) = u
      from funext fun q ↦ spliceIdx_of_lt u v q.property,
    show (fun q : {q : Fin d // k.val ≤ q.val} ↦ spliceIdx k.val u v q.val) = v from
      funext fun q ↦ spliceIdx_of_ge u v q.property]; ring

/-- Population 3-tensor core slice moment matrix at site `p` and state `s`. -/
@[expose] def ttSketchPopCoreSlice (p : Fin d) (s : Fin (m p)) :
    Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ := Matrix.of fun a b ↦
  ∑ x, if x p = s then X x * Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b else 0

/-- Definitional expansion of `TensorTrain.ttSketchPopCoreSlice`. -/
theorem ttSketchPopCoreSlice_def (p : Fin d) (s : Fin (m p)) :
    ttSketchPopCoreSlice X Φ Ψ p s = Matrix.of fun a b ↦ ∑ x : (q : Fin d) → Fin (m q),
      if x p = s then X x * Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b
      else 0 := rfl

/-- Entrywise evaluation of `TensorTrain.ttSketchPopCoreSlice`. -/
@[simp, grind =] theorem ttSketchPopCoreSlice_apply (p : Fin d) (s : Fin (m p))
    (a : Fin (L p.castSucc)) (b : Fin (R p.succ)) :
    ttSketchPopCoreSlice X Φ Ψ p s a b = ∑ x : (q : Fin d) → Fin (m q),
      if x p = s then X x * Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b
      else 0 := rfl

variable {Ω : Type*} {B : ℕ} (samples : Fin B → Ω → ((q : Fin d) → Fin (m q)))

/-- Empirical bond moment matrix formed directly as the sample average over `Fin B`. -/
@[expose] noncomputable def ttSketchEmpiricalBond (ω : Ω) (k : Fin (d + 1)) :
    Matrix (Fin (L k)) (Fin (R k)) ℝ := Matrix.of fun a b ↦ ProbabilityTheory.empiricalMean
  samples (fun x ↦ Φ k a (fun q ↦ x q.val) * Ψ k (fun q ↦ x q.val) b) ω

/-- Definitional expansion of `TensorTrain.ttSketchEmpiricalBond`. -/
theorem ttSketchEmpiricalBond_def (ω : Ω) (k : Fin (d + 1)) :
    ttSketchEmpiricalBond Φ Ψ samples ω k = Matrix.of fun a b ↦ ProbabilityTheory.empiricalMean
      samples (fun x ↦ Φ k a (fun q ↦ x q.val) * Ψ k (fun q ↦ x q.val) b) ω := rfl

/-- Entrywise evaluation of `TensorTrain.ttSketchEmpiricalBond`. -/
@[simp, grind =] theorem ttSketchEmpiricalBond_apply (ω : Ω) (k : Fin (d + 1))
    (a : Fin (L k)) (b : Fin (R k)) :
    ttSketchEmpiricalBond Φ Ψ samples ω k a b = ProbabilityTheory.empiricalMean samples
      (fun x ↦ Φ k a (fun q ↦ x q.val) * Ψ k (fun q ↦ x q.val) b) ω := rfl

/-- Empirical 3-tensor core slice moment matrix formed via `empiricalMean` over `Fin B`. -/
@[expose] noncomputable def ttSketchEmpiricalCoreSlice (ω : Ω) (p : Fin d) (s : Fin (m p)) :
    Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ :=
  Matrix.of fun a b ↦ ProbabilityTheory.empiricalMean samples (fun x ↦
    if x p = s then Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b else 0) ω

/-- Definitional expansion of `TensorTrain.ttSketchEmpiricalCoreSlice`. -/
theorem ttSketchEmpiricalCoreSlice_def (ω : Ω) (p : Fin d) (s : Fin (m p)) :
    ttSketchEmpiricalCoreSlice Φ Ψ samples ω p s = Matrix.of fun a b ↦
      ProbabilityTheory.empiricalMean samples (fun x ↦ if x p = s then
        Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b else 0) ω := rfl

/-- Entrywise evaluation of `TensorTrain.ttSketchEmpiricalCoreSlice`. -/
@[simp, grind =] theorem ttSketchEmpiricalCoreSlice_apply (ω : Ω) (p : Fin d) (s : Fin (m p))
    (a : Fin (L p.castSucc)) (b : Fin (R p.succ)) :
    ttSketchEmpiricalCoreSlice Φ Ψ samples ω p s a b = ProbabilityTheory.empiricalMean samples
      (fun x ↦ if x p = s then Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b
        else 0) ω := rfl

/-- Total scalar moment count across all bond matrices and 3-tensor core slices. -/
@[expose] def ttSketchMomentCount (d : ℕ) (m : Fin d → ℕ) (L R : Fin (d + 1) → ℕ) : ℕ :=
  (∑ k : Fin (d + 1), L k * R k) + ∑ p : Fin d, m p * L p.castSucc * R p.succ

/-- Definitional expansion of `TensorTrain.ttSketchMomentCount`. -/
theorem ttSketchMomentCount_def (d : ℕ) (m : Fin d → ℕ) (L R : Fin (d + 1) → ℕ) :
    ttSketchMomentCount d m L R =
      (∑ k : Fin (d + 1), L k * R k) + ∑ p : Fin d, m p * L p.castSucc * R p.succ := rfl

end Moments

/-! ### 3. TT-Sketch Reconstruction and Gauge-Invariant Chain Contraction -/

section Reconstruction
variable {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ} (r : Fin (d + 1) → ℕ)
  (hrL : ∀ k : Fin (d + 1), r k ≤ L k)
  (B_mat : (k : Fin (d + 1)) → Matrix (Fin (L k)) (Fin (R k)) ℝ)

/-- Left singular basis factor `U_k : Matrix (Fin (L k)) (Fin (r k)) ℝ` at cut `k`: selects a
top-`r_k` left singular basis of `B_mat k` at interior cuts `0 < k < d`, and the truncated
identity matrix at boundary cuts `k = 0` or `k = d`. -/
@[expose] noncomputable def ttSketchLeftBasis (k : Fin (d + 1)) :
    Matrix (Fin (L k)) (Fin (r k)) ℝ := if 0 < k.val ∧ k.val < d then
    (Matrix.exists_isTopLeftSingularBasis (B_mat k) (by simpa using hrL k)).choose
  else Matrix.of fun a b ↦ if a.val = b.val then 1 else 0

/-- Definitional expansion of `TensorTrain.ttSketchLeftBasis`. -/
theorem ttSketchLeftBasis_def (k : Fin (d + 1)) :
    ttSketchLeftBasis r hrL B_mat k = if 0 < k.val ∧ k.val < d then
      (Matrix.exists_isTopLeftSingularBasis (B_mat k) (by simpa using hrL k)).choose
    else Matrix.of fun a b ↦ if a.val = b.val then 1 else 0 := rfl

/-- At every interior cut `0 < k < d`, `ttSketchLeftBasis r hrL B_mat k` is a top-`r k` left
singular basis of `B_mat k`. -/
theorem isTopLeftSingularBasis_ttSketchLeftBasis {r : Fin (d + 1) → ℕ}
    (hrL : ∀ k : Fin (d + 1), r k ≤ L k)
    (B_mat : (k : Fin (d + 1)) → Matrix (Fin (L k)) (Fin (R k)) ℝ)
    {k : Fin (d + 1)} (hk0 : 0 < k.val) (hkd : k.val < d) :
    Matrix.IsTopLeftSingularBasis (B_mat k) (r k) (ttSketchLeftBasis r hrL B_mat k) := by
  rw [ttSketchLeftBasis_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk0, hkd⟩ h]
  exact (Matrix.exists_isTopLeftSingularBasis (B_mat k) (by simpa using hrL k)).choose_spec

/-- Right Moore–Penrose gauge factor `((U_k)ᵀ * B_mat k).pinv` for `k < d`, and the truncated
identity matrix at `k = d`. -/
@[expose] noncomputable def ttSketchRightFactor (k : Fin (d + 1)) :
    Matrix (Fin (R k)) (Fin (r k)) ℝ :=
  if k.val < d then ((ttSketchLeftBasis r hrL B_mat k)ᵀ * B_mat k).pinv
  else Matrix.of fun a b ↦ if a.val = b.val then 1 else 0

/-- Definitional expansion of `TensorTrain.ttSketchRightFactor`. -/
theorem ttSketchRightFactor_def (k : Fin (d + 1)) :
    ttSketchRightFactor r hrL B_mat k =
      if k.val < d then ((ttSketchLeftBasis r hrL B_mat k)ᵀ * B_mat k).pinv
      else Matrix.of fun a b ↦ if a.val = b.val then 1 else 0 := rfl

/-- SVD-projected bond pseudoinverse `((U_k * U_kᵀ) * B_mat k).pinv` at cut `k`. -/
@[expose] noncomputable def ttSketchBondPinv (k : Fin (d + 1)) :
    Matrix (Fin (R k)) (Fin (L k)) ℝ :=
  ((ttSketchLeftBasis r hrL B_mat k * (ttSketchLeftBasis r hrL B_mat k)ᵀ) * B_mat k).pinv

/-- Definitional expansion of `TensorTrain.ttSketchBondPinv`. -/
theorem ttSketchBondPinv_def (k : Fin (d + 1)) :
    ttSketchBondPinv r hrL B_mat k =
      ((ttSketchLeftBasis r hrL B_mat k * (ttSketchLeftBasis r hrL B_mat k)ᵀ) * B_mat k).pinv :=
  rfl

private lemma pinv_proj_mul_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] {U : Matrix α β ℝ} (hU : U.IsOrthonormalCols) (B : Matrix α γ ℝ) :
    ((U * Uᵀ) * B).pinv = (Uᵀ * B).pinv * Uᵀ := by
  symm; refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  set M := Uᵀ * B; have hTU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hMP := Matrix.isMoorePenroseInverse_pinv M
  have hUU : Uᵀ * (U * M) = M := by rw [← Matrix.mul_assoc, hTU, Matrix.one_mul]
  rw [Matrix.mul_assoc]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc (U * M), Matrix.mul_assoc M.pinv Uᵀ (U * M), hUU,
      Matrix.mul_assoc U M (M.pinv * M), ← Matrix.mul_assoc M M.pinv M, hMP.1]
  · rw [Matrix.mul_assoc M.pinv Uᵀ (U * M), hUU, ← Matrix.mul_assoc (M.pinv * M) M.pinv Uᵀ,
      hMP.2.1]
  · change (U * M * (M.pinv * Uᵀ))ᴴ = U * M * (M.pinv * Uᵀ)
    rw [Matrix.mul_assoc U M, ← Matrix.mul_assoc M M.pinv Uᵀ, ← Matrix.mul_assoc U (M * M.pinv),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMP.2.2.1.eq]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · change (M.pinv * Uᵀ * (U * M))ᴴ = M.pinv * Uᵀ * (U * M)
    rw [Matrix.mul_assoc M.pinv Uᵀ (U * M), hUU]; exact hMP.2.2.2

variable (C_slice : (p : Fin d) → Fin (m p) → Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ)

/-- **TT-Sketch moment-to-cores reconstruction.** Forms a `TTDecomposition d m r ℝ` from bond
matrices `B_mat` and 3-tensor core slices `C_slice` by contracting each core slice with left
SVD basis `U_p` and right pseudoinverse gauge factor `((U_{p+1})ᵀ * B_{p+1}).pinv`. -/
@[expose] noncomputable def ttSketchFromMoments : TTDecomposition d m r ℝ where
  cores p α s β := ((ttSketchLeftBasis r hrL B_mat p.castSucc)ᵀ * C_slice p s *
    ttSketchRightFactor r hrL B_mat p.succ) α β

/-- Entrywise core formula for `TensorTrain.ttSketchFromMoments`. -/
@[simp, grind =] theorem cores_ttSketchFromMoments (p : Fin d) (α : Fin (r p.castSucc))
    (s : Fin (m p)) (β : Fin (r p.succ)) :
    (ttSketchFromMoments r hrL B_mat C_slice).cores p α s β =
      ((ttSketchLeftBasis r hrL B_mat p.castSucc)ᵀ * C_slice p s *
        ttSketchRightFactor r hrL B_mat p.succ) α β := rfl

/-- **Empirical TT-Sketch density estimator** plugging `ttSketchEmpiricalBond` and
`ttSketchEmpiricalCoreSlice` into `ttSketchFromMoments`. -/
@[expose] noncomputable def ttSketchEstimator {Ω : Type*} {B : ℕ}
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (samples : Fin B → Ω → ((q : Fin d) → Fin (m q))) (ω : Ω) : TTDecomposition d m r ℝ :=
  ttSketchFromMoments r hrL (ttSketchEmpiricalBond Φ Ψ samples ω)
    (ttSketchEmpiricalCoreSlice Φ Ψ samples ω)

/-- Definitional expansion of `TensorTrain.ttSketchEstimator`. -/
theorem ttSketchEstimator_def {Ω : Type*} {B : ℕ}
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (samples : Fin B → Ω → ((q : Fin d) → Fin (m q))) (ω : Ω) :
    ttSketchEstimator r hrL Φ Ψ samples ω =
      ttSketchFromMoments r hrL (ttSketchEmpiricalBond Φ Ψ samples ω)
        (ttSketchEmpiricalCoreSlice Φ Ψ samples ω) := rfl

private abbrev coreSliceSub {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}
    (C_slice : (p : Fin d) → Fin (m p) → Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ)
    (k : ℕ) (hlt : k < d) (s : Fin (m ⟨k, hlt⟩)) :
    Matrix (Fin (L ⟨k, Nat.lt_succ_of_le hlt.le⟩)) (Fin (R ⟨k + 1, Nat.succ_lt_succ hlt⟩)) ℝ :=
  (C_slice ⟨k, hlt⟩ s).submatrix (Fin.cast rfl) (Fin.cast rfl)

private lemma slice_ttSketchFromMoments_eq (k : ℕ) (hlt : k < d) (s : Fin (m ⟨k, hlt⟩)) :
    (ttSketchFromMoments r hrL B_mat C_slice).slice ⟨k, hlt⟩ s =
      (ttSketchLeftBasis r hrL B_mat ⟨k, Nat.lt_succ_of_le hlt.le⟩)ᵀ *
        coreSliceSub C_slice k hlt s *
        ttSketchRightFactor r hrL B_mat ⟨k + 1, Nat.succ_lt_succ hlt⟩ := by
  ext α β; rw [TTDecomposition.slice_apply, cores_ttSketchFromMoments]; rfl

/-- Gauge-invariant right-to-left suffix matrix chain interlacing core slices `C_slice` with
interior SVD-projected bond pseudoinverses `ttSketchBondPinv`. -/
noncomputable def ttSketchChainSuffix (k : ℕ) (hk : k ≤ d) (x : (q : Fin d) → Fin (m q)) :
    Matrix (Fin (R ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r (Fin.last d))) ℝ :=
  if hlt : k < d then ttSketchBondPinv r hrL B_mat ⟨k, Nat.lt_succ_of_le hk⟩ *
      (coreSliceSub C_slice k hlt (x ⟨k, hlt⟩) * ttSketchChainSuffix (k + 1) hlt x)
  else Matrix.of fun a b ↦ if a.val = b.val then 1 else 0
termination_by d - k
decreasing_by omega

/-- Base case `k = d` of `TensorTrain.ttSketchChainSuffix`. -/
@[simp, grind =] theorem ttSketchChainSuffix_last (x : (q : Fin d) → Fin (m q)) :
    ttSketchChainSuffix r hrL B_mat C_slice d le_rfl x =
      Matrix.of fun a b ↦ if a.val = b.val then 1 else 0 := by rw [ttSketchChainSuffix]; simp

/-- Step equation of `TensorTrain.ttSketchChainSuffix` for `k < d`. -/
theorem ttSketchChainSuffix_eq_mul (k : ℕ) (hlt : k < d) (x : (q : Fin d) → Fin (m q)) :
    ttSketchChainSuffix r hrL B_mat C_slice k hlt.le x =
      ttSketchBondPinv r hrL B_mat ⟨k, Nat.lt_succ_of_le hlt.le⟩ *
        ((C_slice ⟨k, hlt⟩ (x ⟨k, hlt⟩)).submatrix
            (Fin.cast (rfl : L ⟨k, Nat.lt_succ_of_le hlt.le⟩ = L (⟨k, hlt⟩ : Fin d).castSucc))
            (Fin.cast (rfl : R ⟨k + 1, Nat.succ_lt_succ hlt⟩ = R (⟨k, hlt⟩ : Fin d).succ)) *
          ttSketchChainSuffix r hrL B_mat C_slice (k + 1) hlt x) := by
  rw [ttSketchChainSuffix]; simp only [hlt, ↓reduceDIte]

private lemma sum_fin_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f (Fin.cast hn.symm (0 : Fin 1)) :=
  Finset.sum_eq_single _ (fun a _ ha ↦ absurd (Fin.ext (by have := a.isLt; simp; omega)) ha)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma rightFactor_mul_suffixMat_eq_chain (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d)
    (x : (q : Fin d) → Fin (m q)) :
    ttSketchRightFactor r hrL B_mat ⟨k, Nat.lt_succ_of_le hk⟩ *
      (ttSketchFromMoments r hrL B_mat C_slice).suffixMat k hk x =
      ttSketchChainSuffix r hrL B_mat C_slice k hk x := by
  generalize hm : d - k = n; induction n generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    rw [TTDecomposition.suffixMat_last, Matrix.mul_one, ttSketchChainSuffix_last,
      ttSketchRightFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _)]; rfl
  | succ n ih =>
    have hlt : k < d := by omega
    have hrf : ttSketchRightFactor r hrL B_mat ⟨k, Nat.lt_succ_of_le hlt.le⟩ *
        (ttSketchLeftBasis r hrL B_mat ⟨k, Nat.lt_succ_of_le hlt.le⟩)ᵀ =
        ttSketchBondPinv r hrL B_mat ⟨k, Nat.lt_succ_of_le hlt.le⟩ := by
      rw [ttSketchRightFactor_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ttSketchBondPinv_def]
      exact (pinv_proj_mul_eq (isTopLeftSingularBasis_ttSketchLeftBasis hrL B_mat
        (k := ⟨k, Nat.lt_succ_of_le hlt.le⟩) hk1 hlt).1 _).symm
    rw [(ttSketchFromMoments r hrL B_mat C_slice).suffixMat_eq_slice_mul k hlt x,
      slice_ttSketchFromMoments_eq, ttSketchChainSuffix_eq_mul r hrL B_mat C_slice k hlt x,
      ← ih (k + 1) (by omega) hlt (by omega), ← hrf]; simp only [Matrix.mul_assoc]

/-- **Gauge-invariant chain contraction identity.** When `1 ≤ d` and `L 0 = 1`,
`(ttSketchFromMoments r hrL B_mat C_slice).eval x` equals the `(0, 0)` entry of the first core
slice multiplied by `ttSketchChainSuffix ... 1 hd x`. -/
theorem ttSketchFromMoments_eval_eq_chain (r : Fin (d + 1) → ℕ) [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (hrL : ∀ k : Fin (d + 1), r k ≤ L k) (hL0 : L 0 = 1)
    (B_mat : (k : Fin (d + 1)) → Matrix (Fin (L k)) (Fin (R k)) ℝ)
    (C_slice : (p : Fin d) → Fin (m p) → Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ)
    (hd : 1 ≤ d) (x : (q : Fin d) → Fin (m q)) :
    (ttSketchFromMoments r hrL B_mat C_slice).eval x =
      ((C_slice ⟨0, hd⟩ (x ⟨0, hd⟩)).submatrix
          (Fin.cast (rfl : L ⟨0, Nat.zero_lt_succ d⟩ = L (⟨0, hd⟩ : Fin d).castSucc))
          (Fin.cast (rfl : R ⟨1, Nat.succ_lt_succ hd⟩ = R (⟨0, hd⟩ : Fin d).succ)) *
        ttSketchChainSuffix r hrL B_mat C_slice 1 hd x)
        (Fin.cast (hL0.symm.trans (congrArg L (Fin.ext (by simp)))) (0 : Fin 1))
        ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  let T := ttSketchFromMoments r hrL B_mat C_slice
  rw [T.eval_eq_prefixMat_mul_suffixMat 0 (Nat.zero_le d) x, T.prefixMat_zero, Matrix.one_mul,
    T.suffixMat_eq_slice_mul 0 hd x, slice_ttSketchFromMoments_eq, Matrix.mul_assoc,
    Matrix.mul_assoc, rightFactor_mul_suffixMat_eq_chain r hrL B_mat C_slice 1 le_rfl hd x,
    Matrix.mul_apply, ttSketchLeftBasis_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by simp),
    sum_fin_eq_one ((congrArg L (Fin.ext (by simp))).trans hL0)]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
    one_mul]

end Reconstruction

/-! ### 4. Population Block Contractions and Exact Recovery -/

section ExactRecovery
variable {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}

/-- Population multi-step block moment `P_{k, j}(x) : Matrix (Fin (L k)) (Fin (R j)) ℝ` clamping
coordinates in `[k, j)` to `x` and sketching `< k` against `Φ k` and `≥ j` against `Ψ j`. -/
@[expose] def ttSketchPopBlock (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (k j : Fin (d + 1)) (x : (q : Fin d) → Fin (m q)) : Matrix (Fin (L k)) (Fin (R j)) ℝ :=
  Matrix.of fun a b ↦ ∑ y : (q : Fin d) → Fin (m q),
    if ∀ q : Fin d, k.val ≤ q.val → q.val < j.val → y q = x q then
      X y * Φ k a (fun q ↦ y q.val) * Ψ j (fun q ↦ y q.val) b else 0

/-- Definitional expansion of `TensorTrain.ttSketchPopBlock`. -/
theorem ttSketchPopBlock_def (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (k j : Fin (d + 1)) (x : (q : Fin d) → Fin (m q)) :
    ttSketchPopBlock X Φ Ψ k j x = Matrix.of fun a b ↦ ∑ y : (q : Fin d) → Fin (m q),
      if ∀ q : Fin d, k.val ≤ q.val → q.val < j.val → y q = x q then
        X y * Φ k a (fun q ↦ y q.val) * Ψ j (fun q ↦ y q.val) b else 0 := rfl

/-- Entrywise evaluation of `TensorTrain.ttSketchPopBlock`. -/
@[simp, grind =] theorem ttSketchPopBlock_apply (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (k j : Fin (d + 1)) (x : (q : Fin d) → Fin (m q)) (a : Fin (L k)) (b : Fin (R j)) :
    ttSketchPopBlock X Φ Ψ k j x a b = ∑ y : (q : Fin d) → Fin (m q),
      if ∀ q : Fin d, k.val ≤ q.val → q.val < j.val → y q = x q then
        X y * Φ k a (fun q ↦ y q.val) * Ψ j (fun q ↦ y q.val) b else 0 := rfl

/-- A reindexed population core slice at site `k` and state `x_k` equals the one-step population
block moment `ttSketchPopBlock X Φ Ψ k (k + 1) x`. -/
theorem ttSketchPopCoreSlice_submatrix_eq_popBlock {X : ((q : Fin d) → Fin (m q)) → ℝ}
    {Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ}
    {Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ}
    (k : ℕ) (hlt : k < d) (x : (q : Fin d) → Fin (m q)) :
    (ttSketchPopCoreSlice X Φ Ψ ⟨k, hlt⟩ (x ⟨k, hlt⟩)).submatrix
        (Fin.cast rfl) (Fin.cast rfl) =
      ttSketchPopBlock X Φ Ψ ⟨k, Nat.lt_succ_of_le hlt.le⟩
        ⟨k + 1, Nat.succ_lt_succ hlt⟩ x := by
  ext a b; simp only [Matrix.submatrix_apply, ttSketchPopCoreSlice_apply, ttSketchPopBlock_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [show (∀ q : Fin d, k ≤ q.val → q.val < k + 1 → y q = x q) ↔ y ⟨k, hlt⟩ = x ⟨k, hlt⟩
    from ⟨fun h ↦ h ⟨k, hlt⟩ le_rfl (Nat.lt_succ_self k), fun h q h1 h2 ↦
      (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1) : q = ⟨k, hlt⟩) ▸ h⟩]; rfl

private lemma splice_mul_eq_popBlock {X : ((q : Fin d) → Fin (m q)) → ℝ}
    {Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ}
    {Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ}
    {n k₁ j₁ : Fin (d + 1)} {x : (q : Fin d) → Fin (m q)}
    (A : Matrix (Fin (L k₁)) (PrefixIdx m n.val) ℝ) (B : Matrix (SuffixIdx m n.val) (Fin (R j₁)) ℝ)
    (hAB : ∀ a b u v, A a u * prefixUnfolding X n.val u v * B v b =
      if ∀ q : Fin d, k₁.val ≤ q.val → q.val < j₁.val → spliceIdx n.val u v q = x q then
        X (spliceIdx n.val u v) * Φ k₁ a (fun q ↦ spliceIdx n.val u v q.val) *
          Ψ j₁ (fun q ↦ spliceIdx n.val u v q.val) b else 0) :
    A * prefixUnfolding X n.val * B = ttSketchPopBlock X Φ Ψ k₁ j₁ x := by
  ext a b; rw [ttSketchPopBlock_apply, ← (spliceIdxEquiv d m n.val).sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    simpa only [spliceIdxEquiv_apply] using hAB a b u v

/-- Contraction of adjacent population block moments across an inner inverse `G` at a full-rank
sketch bond `n`. -/
theorem ttSketchPopBlock_mul_pinv_block (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (k n j : Fin (d + 1)) (hkn : k.val ≤ n.val) (hnj : n.val ≤ j.val)
    {G : Matrix (Fin (R n)) (Fin (L n)) ℝ}
    (hG : Matrix.IsInnerInverse (ttSketchPopBond X Φ Ψ n) G)
    (hrank : (ttSketchPopBond X Φ Ψ n).rank = (prefixUnfolding X n.val).rank)
    (x : (q : Fin d) → Fin (m q)) :
    ttSketchPopBlock X Φ Ψ k n x * G * ttSketchPopBlock X Φ Ψ n j x =
      ttSketchPopBlock X Φ Ψ k j x := by
  classical
  let M := prefixUnfolding X n.val
  let P_L (u : PrefixIdx m n.val) :=
      ∀ q : {i : Fin d // i.val < n.val}, k.val ≤ q.val.val → u q = x q.val
  let P_R (v : SuffixIdx m n.val) :=
      ∀ q : {i : Fin d // n.val ≤ i.val}, q.val.val < j.val → v q = x q.val
  let F_L : Matrix (Fin (L k)) (PrefixIdx m n.val) ℝ :=
    Matrix.of fun a u ↦ if P_L u then Φ k a
        (fun q ↦ u ⟨q.val, lt_of_lt_of_le q.property hkn⟩) else 0
  let E_R : Matrix (SuffixIdx m n.val) (Fin (R j)) ℝ :=
    Matrix.of fun v b ↦ if P_R v then Ψ j (fun q ↦ v ⟨q.val, le_trans hnj q.property⟩) b else 0
  have hsk {u : PrefixIdx m n.val} {v : SuffixIdx m n.val} :
      (fun q : {i : Fin d // i.val < k.val} ↦ spliceIdx n.val u v q.val) =
        fun q : {i : Fin d // i.val < k.val} ↦ u ⟨q.val, lt_of_lt_of_le q.property hkn⟩ :=
    funext fun q ↦ spliceIdx_of_lt u v (lt_of_lt_of_le q.property hkn)
  have hsj {u : PrefixIdx m n.val} {v : SuffixIdx m n.val} :
      (fun q : {i : Fin d // j.val ≤ i.val} ↦ spliceIdx n.val u v q.val) =
        fun q : {i : Fin d // j.val ≤ i.val} ↦ v ⟨q.val, le_trans hnj q.property⟩ :=
    funext fun q ↦ spliceIdx_of_ge u v (le_trans hnj q.property)
  have hcL {u v} : (∀ q : Fin d, k.val ≤ q.val → q.val < n.val → spliceIdx n.val u v q = x q) ↔
      P_L u :=
    ⟨fun h q hq ↦ (spliceIdx_of_lt u v q.property) ▸ h q.val hq q.property,
     fun h q h1 h2 ↦ (spliceIdx_of_lt u v h2).trans (h ⟨q, h2⟩ h1)⟩
  have hcR {u v} : (∀ q : Fin d, n.val ≤ q.val → q.val < j.val → spliceIdx n.val u v q = x q) ↔
      P_R v :=
    ⟨fun h q hq ↦ (spliceIdx_of_ge u v q.property) ▸ h q.val q.property hq,
     fun h q h1 h2 ↦ (spliceIdx_of_ge u v h1).trans (h ⟨q, h1⟩ h2)⟩
  have hL : F_L * (M * Ψ n) = ttSketchPopBlock X Φ Ψ k n x := by
    rw [← Matrix.mul_assoc]; refine splice_mul_eq_popBlock F_L (Ψ n) fun a b u v ↦ ?_
    simp only [F_L, Matrix.of_apply, prefixUnfolding_apply, hcL,
      show (fun q : {i : Fin d // n.val ≤ i.val} ↦ spliceIdx n.val u v q.val) = v from
        funext fun q ↦ spliceIdx_of_ge u v q.property]
    by_cases hLu : P_L u <;> simp only [hLu, ↓reduceIte, hsk, zero_mul]; ring
  have hR : (Φ n * M) * E_R = ttSketchPopBlock X Φ Ψ n j x := by
    refine splice_mul_eq_popBlock (Φ n) E_R fun a b u v ↦ ?_
    simp only [E_R, Matrix.of_apply, prefixUnfolding_apply, hcR,
      show (fun q : {i : Fin d // i.val < n.val} ↦ spliceIdx n.val u v q.val) = u from
        funext fun q ↦ spliceIdx_of_lt u v q.property]
    by_cases hRv : P_R v <;> simp only [hRv, ↓reduceIte, hsj, mul_zero]; ring
  rw [← hL, ← hR, show F_L * (M * Ψ n) * G * (Φ n * M * E_R) =
      F_L * ((M * Ψ n) * G * (Φ n * M)) * E_R by simp only [Matrix.mul_assoc],
    mul_sketch_eq_self_of_isInnerInverse M (Φ n) (Ψ n) G hG hrank]
  refine splice_mul_eq_popBlock F_L E_R fun a b u v ↦ ?_
  have hiff : (P_L u ∧ P_R v) ↔
      (∀ q : Fin d, k.val ≤ q.val → q.val < j.val → spliceIdx n.val u v q = x q) :=
    ⟨fun ⟨h1, h2⟩ q h1q h2q ↦ if hlt : q.val < n.val then
        (spliceIdx_of_lt u v hlt).trans (h1 ⟨q, hlt⟩ h1q)
      else (spliceIdx_of_ge u v (Nat.le_of_not_lt hlt)).trans (h2 ⟨q, _⟩ h2q),
     fun h ↦ ⟨fun q hq ↦ (spliceIdx_of_lt u v q.property) ▸ h q.val hq
         (lt_of_lt_of_le q.property hnj),
      fun q hq ↦ (spliceIdx_of_ge u v q.property) ▸ h q.val (le_trans hkn q.property) hq⟩⟩
  simp only [F_L, E_R, Matrix.of_apply, prefixUnfolding_apply, ← hiff]
  by_cases hLu : P_L u <;> by_cases hRv : P_R v <;>
    simp only [hLu, hRv, and_self, and_true, and_false, ↓reduceIte, hsk, hsj, zero_mul,
      mul_zero]; ring

/-- At any interior cut with `(ttSketchPopBond X Φ Ψ k).rank = r k`, the SVD-projected
pseudoinverse `ttSketchBondPinv` coincides with `(ttSketchPopBond X Φ Ψ k).pinv`. -/
theorem ttSketchBondPinv_pop_eq_pinv {r : Fin (d + 1) → ℕ} (hrL : ∀ k : Fin (d + 1), r k ≤ L k)
    (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    {k : Fin (d + 1)} (hk0 : 0 < k.val) (hkd : k.val < d)
    (hrank : (ttSketchPopBond X Φ Ψ k).rank = r k) :
    ttSketchBondPinv r hrL (ttSketchPopBond X Φ Ψ) k = (ttSketchPopBond X Φ Ψ k).pinv := by
  rw [ttSketchBondPinv_def, ((Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrank _).mp
    (isTopLeftSingularBasis_ttSketchLeftBasis hrL (ttSketchPopBond X Φ Ψ) hk0 hkd)).2]

/-- Exact population suffix chain collapse `V_k(x) = B_k(X)^+ P_{k, d}(x) V_d(x)` at cuts
`1 ≤ k < d`. -/
theorem ttSketchChainSuffix_pop_eq_pinv_mul_block {r : Fin (d + 1) → ℕ}
    (hrL : ∀ k : Fin (d + 1), r k ≤ L k) (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (h_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → r k = (prefixUnfolding X k.val).rank)
    (h_bond_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (ttSketchPopBond X Φ Ψ k).rank = r k)
    (k : ℕ) (hk1 : 1 ≤ k) (hlt : k < d) (x : (q : Fin d) → Fin (m q)) :
    ttSketchChainSuffix r hrL (ttSketchPopBond X Φ Ψ) (ttSketchPopCoreSlice X Φ Ψ) k hlt.le x =
      (ttSketchPopBond X Φ Ψ ⟨k, Nat.lt_succ_of_le hlt.le⟩).pinv *
        (ttSketchPopBlock X Φ Ψ ⟨k, Nat.lt_succ_of_le hlt.le⟩ ⟨d, Nat.lt_succ_self d⟩ x *
          ttSketchChainSuffix r hrL (ttSketchPopBond X Φ Ψ) (ttSketchPopCoreSlice X Φ Ψ) d
            le_rfl x) := by
  generalize hm : d - 1 - k = n; induction n generalizing k with
  | zero =>
    obtain rfl : d = k + 1 := by omega
    rw [ttSketchChainSuffix, dite_eq_left hlt]
    dsimp only [coreSliceSub]
    rw [ttSketchPopCoreSlice_submatrix_eq_popBlock,
      ttSketchBondPinv_pop_eq_pinv hrL X Φ Ψ (by omega : 0 < k) hlt
        (h_bond_rk _ (by omega : 0 < k) hlt)]
  | succ n ih =>
    have hlt1 : k + 1 < d := by omega
    let idx1 : Fin (d + 1) := ⟨k + 1, Nat.succ_lt_succ hlt⟩
    rw [ttSketchChainSuffix, dite_eq_left hlt]
    dsimp only [coreSliceSub]
    rw [ttSketchPopCoreSlice_submatrix_eq_popBlock,
      ih (k + 1) (by omega) hlt1 (by omega),
      ttSketchBondPinv_pop_eq_pinv hrL X Φ Ψ (by omega : 0 < k) hlt
        (h_bond_rk _ (by omega : 0 < k) hlt)]
    simpa only [← Matrix.mul_assoc] using congrArg ((ttSketchPopBond X Φ Ψ
      ⟨k, Nat.lt_succ_of_le hlt.le⟩).pinv * · * _)
      (ttSketchPopBlock_mul_pinv_block X Φ Ψ ⟨k, Nat.lt_succ_of_le hlt.le⟩ idx1
        ⟨d, Nat.lt_succ_self d⟩ (Nat.le_succ k) hlt1.le (Matrix.isMoorePenroseInverse_pinv _).1
        (by rw [h_bond_rk idx1 (by simp [idx1]) hlt1, h_rk idx1 (by simp [idx1]) hlt1]) x)

/-- **Exact Population Recovery Theorem for TT-Sketching.** When `1 ≤ d`, `r` matches the
interior prefix unfolding ranks of `X` with `r 0 = 1`, `r (Fin.last d) = 1`, `L 0 = 1`,
`R (Fin.last d) = 1`, boundary sketches `Φ 0` and `Ψ (Fin.last d)` are constant `1`, and every
interior population bond moment `ttSketchPopBond X Φ Ψ k` (`0 < k < d`) has full rank `r k`,
`ttSketchFromMoments` applied to the population moments recovers `X` identically. -/
theorem ttSketchFromMoments_pop_eval_eq (r : Fin (d + 1) → ℕ) [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (hrL : ∀ k : Fin (d + 1), r k ≤ L k)
    (hL0 : L 0 = 1) (hRd : R (Fin.last d) = 1) (hd : 1 ≤ d)
    (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨd : ∀ v b, Ψ (Fin.last d) v b = 1)
    (h_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → r k = (prefixUnfolding X k.val).rank)
    (h_bond_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (ttSketchPopBond X Φ Ψ k).rank = r k) :
    (ttSketchFromMoments r hrL (ttSketchPopBond X Φ Ψ) (ttSketchPopCoreSlice X Φ Ψ)).eval =
      X := by
  ext x; rw [ttSketchFromMoments_eval_eq_chain r hrL hL0 _ _ hd x]
  let idx0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  let idxd : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have hfull : coreSliceSub (ttSketchPopCoreSlice X Φ Ψ) 0 hd (x ⟨0, hd⟩) *
      ttSketchChainSuffix r hrL (ttSketchPopBond X Φ Ψ) (ttSketchPopCoreSlice X Φ Ψ) 1 hd x =
      ttSketchPopBlock X Φ Ψ idx0 idxd x * ttSketchChainSuffix r hrL
        (ttSketchPopBond X Φ Ψ) (ttSketchPopCoreSlice X Φ Ψ) d le_rfl x := by
    dsimp only [coreSliceSub]
    rw [ttSketchPopCoreSlice_submatrix_eq_popBlock]; rcases eq_or_lt_of_le hd with h1 | hgt1
    · cases h1; rfl
    · rw [ttSketchChainSuffix_pop_eq_pinv_mul_block hrL X Φ Ψ h_rk h_bond_rk 1 le_rfl hgt1 x]
      let idx1 : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
      simpa only [← Matrix.mul_assoc] using congrArg (· * _)
        (ttSketchPopBlock_mul_pinv_block X Φ Ψ idx0 idx1 idxd (Nat.zero_le 1) hgt1.le
          (Matrix.isMoorePenroseInverse_pinv _).1
          (by rw [h_bond_rk idx1 (by simp [idx1]) hgt1, h_rk idx1 (by simp [idx1]) hgt1]) x)
  rw [hfull, Matrix.mul_apply, sum_fin_eq_one ((congrArg R (Fin.ext (by simp [idxd]))).trans hRd),
    ttSketchChainSuffix_last]
  simp only [Matrix.of_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, mul_one,
    ttSketchPopBlock_apply]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ ite_eq_right_iff.mpr fun hall ↦
      absurd (funext fun q ↦ hall q (Nat.zero_le _) q.isLt) hyx)
    (fun h ↦ absurd (Finset.mem_univ _) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ _ ↦ rfl) h),
    show Φ idx0 (Fin.cast (hL0.symm.trans (congrArg L (Fin.ext (by simp [idx0])))) 0)
        (fun q ↦ x q.val) = 1 by cases (Fin.ext (by simp [idx0]) : idx0 = 0); exact hΦ0 _ _,
    show Ψ idxd (fun q ↦ x q.val) (Fin.cast (((congrArg R (Fin.ext
        (by simp [idxd]))).trans hRd).symm) 0) = 1 by
      cases (Fin.ext (by simp [idxd]) : idxd = Fin.last d); exact hΨd _ _]; ring

end ExactRecovery

/-! ### 5. Universal `{0, 1}` Indicator Sketches and Concrete Witnesses -/

section IndicatorAndWitnesses

/-- **Universal Existence of `{0, 1}`-Bounded Rank-Revealing Coordinate Sketches.** For any
nonzero tensor `X : ((q : Fin d) → Fin (m q)) → ℝ`, setting `r k := (prefixUnfolding X k.1).rank`,
there exist `{0, 1}`-valued sketch families `Φ` (`L = r`) and `Ψ` (`R = r`) with boundary sketches
constant `1` and every interior population bond matrix `ttSketchPopBond X Φ Ψ k` invertible
(hence of exact rank `r k` and smallest singular value `> 0`). -/
theorem exists_indicator_ttSketch_of_ne_zero {d : ℕ} {m : Fin d → ℕ}
    {X : ((q : Fin d) → Fin (m q)) → ℝ} (hX : X ≠ 0) :
    let r : Fin (d + 1) → ℕ := fun k ↦ (prefixUnfolding X k.val).rank
    ∃ (Φ : (k : Fin (d + 1)) → Matrix (Fin (r k)) (PrefixIdx m k.val) ℝ)
      (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (r k)) ℝ),
      (∀ k a u, Φ k a u = 0 ∨ Φ k a u = 1) ∧
      (∀ k v b, Ψ k v b = 0 ∨ Ψ k v b = 1) ∧
      (∀ a u, Φ 0 a u = 1) ∧
      (∀ v b, Ψ (Fin.last d) v b = 1) ∧
      (∀ k : Fin (d + 1), 0 < k.val → k.val < d →
        IsUnit (ttSketchPopBond X Φ Ψ k) ∧
        (ttSketchPopBond X Φ Ψ k).rank = r k ∧
        0 < (ttSketchPopBond X Φ Ψ k).singularValue (r k - 1)) := by
  classical
  let r : Fin (d + 1) → ℕ := fun k ↦ (prefixUnfolding X k.val).rank
  have hsub (k : Fin (d + 1)) : ∃ (rowEmb : Fin (r k) ↪ PrefixIdx m k.val)
      (colEmb : Fin (r k) ↪ SuffixIdx m k.val),
      ((prefixUnfolding X k.val).submatrix rowEmb colEmb).det ≠ 0 :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp le_rfl
  let Φ : (k : Fin (d + 1)) → Matrix (Fin (r k)) (PrefixIdx m k.val) ℝ := fun k ↦
    if 0 < k.val ∧ k.val < d then Matrix.of fun a u ↦ if u = (hsub k).choose a then 1 else 0
    else Matrix.of fun _ _ ↦ 1
  let Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (r k)) ℝ := fun k ↦
    if 0 < k.val ∧ k.val < d then
      Matrix.of fun v b ↦ if v = (hsub k).choose_spec.choose b then 1 else 0
    else Matrix.of fun _ _ ↦ 1
  refine ⟨Φ, Ψ, fun k a u ↦ ?_, fun k v b ↦ ?_,
    fun _ _ ↦ by simp [Φ]; rfl, fun _ _ ↦ by simp [Ψ], fun k hk0 hkd ↦ ?_⟩
  · dsimp only [Φ]; split_ifs <;>
      [by_cases h : u = (hsub k).choose a <;> simp [h]; exact Or.inr rfl]
  · dsimp only [Ψ]; split_ifs <;>
      [by_cases h : v = (hsub k).choose_spec.choose b <;> simp [h]; exact Or.inr rfl]
  · have hunit : IsUnit (ttSketchPopBond X Φ Ψ k) := by
      rw [show ttSketchPopBond X Φ Ψ k =
          (prefixUnfolding X k.val).submatrix (hsub k).choose (hsub k).choose_spec.choose by
        ext a b; rw [ttSketchPopBond_def, Matrix.mul_apply]
        simp only [Matrix.mul_apply, Φ, Ψ, hk0, hkd, and_self, ↓reduceIte, Matrix.of_apply,
          Matrix.submatrix_apply]
        rw [Finset.sum_eq_single ((hsub k).choose_spec.choose b) (fun _ _ hv ↦ by simp [hv])
          (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single ((hsub k).choose a)
          (fun _ _ hu ↦ by simp [hu]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact (hsub k).choose_spec.choose_spec
    exact ⟨hunit, (Matrix.rank_of_isUnit _ hunit).trans (Fintype.card_fin (r k)),
      Matrix.singularValue_pos_of_lt_rank (((Matrix.rank_of_isUnit _ hunit).trans
        (Fintype.card_fin _)) ▸ Nat.sub_lt (one_le_rank_prefixUnfolding_of_ne_zero hX k.val)
          Nat.one_pos)⟩

/-- **Positive Witness (`d = 2`, correlated rank-2 distribution):** The bivariate discrete density
`pStar x = if x 0 = x 1 then 1 / 2 else 0` is a genuine `IsProbDist` of exact TT rank `![1, 2, 1]`
and is recovered identically by `ttSketchFromMoments` under `{0, 1}` coordinate sketches. -/
theorem ttSketchFromMoments_correlated_fin_two_eq :
    let m : Fin 2 → ℕ := fun _ ↦ 2
    let pStar : (Fin 2 → Fin 2) → ℝ := fun x ↦ if x 0 = x 1 then (1 / 2 : ℝ) else 0
    let r : Fin 3 → ℕ := ![1, 2, 1]
    let Φ : (k : Fin 3) → Matrix (Fin (r k)) (PrefixIdx m k.val) ℝ := fun k ↦
      if hk : k.val = 1 then
        Matrix.of fun a u ↦ if a.val = (u ⟨⟨0, by decide⟩, by rw [hk]; decide⟩).val then 1 else 0
      else Matrix.of fun _ _ ↦ 1
    let Ψ : (k : Fin 3) → Matrix (SuffixIdx m k.val) (Fin (r k)) ℝ := fun k ↦
      if hk : k.val = 1 then
        Matrix.of fun v b ↦ if (v ⟨⟨1, by decide⟩, by rw [hk]⟩).val = b.val then 1 else 0
      else Matrix.of fun _ _ ↦ 1
    ProbabilityTheory.IsProbDist pStar ∧ HasTTRank r pStar ∧
      @TTDecomposition.eval 2 m r ℝ _ ⟨by decide⟩ ⟨by decide⟩
        (ttSketchFromMoments r (fun _ ↦ le_rfl)
          (ttSketchPopBond pStar Φ Ψ) (ttSketchPopCoreSlice pStar Φ Ψ)) = pStar := by
  intro m pStar r Φ Ψ
  have : NeZero (r 0) := ⟨by decide⟩; have : NeZero (r (Fin.last 2)) := ⟨by decide⟩
  have hp : ProbabilityTheory.IsProbDist pStar :=
    ⟨fun x ↦ by dsimp only [pStar]; split_ifs <;> norm_num, by
      rw [← (piFinTwoEquiv fun _ ↦ Fin 2).symm.sum_comp]
      simp [pStar, Fintype.sum_prod_type]⟩
  have hXne : pStar ≠ 0 := fun h ↦ by have h0 := congr_fun h (fun _ ↦ 0); simp [pStar] at h0
  have hhas : HasTTRank r pStar := by
    refine ⟨rfl, rfl, fun k ↦ ?_⟩; fin_cases k
    · exact rank_prefixUnfolding_zero_of_ne_zero hXne
    · have hhalf : pStar = (1 / 2 : ℝ) • fun i : Fin 2 → Fin 2 ↦ if i 0 = i 1 then 1 else 0 := by
        ext i; dsimp only [pStar]; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      have hhas1 := (hasTTRank_smul_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mpr
        mem_lowRankTTManifold_identity_fin_two
      rw [← hhalf] at hhas1; exact hhas1.2.2 1
    · exact rank_prefixUnfolding_last_of_ne_zero hXne
  have h_bond_rk : ∀ k : Fin 3, 0 < k.val → k.val < 2 →
      (ttSketchPopBond pStar Φ Ψ k).rank = r k := by
    intro k _ _; obtain rfl : k = 1 := Fin.ext (by omega)
    rw [show ttSketchPopBond pStar Φ Ψ 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin (r 1)) (Fin (r 1)) ℝ) by
        ext a b; rw [ttSketchPopBond_apply, ← (piFinTwoEquiv fun _ ↦ Fin 2).symm.sum_comp]
        simp only [pStar, Φ, Ψ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fintype.sum_prod_type, Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
        fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff],
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)),
      Matrix.rank_one, Fintype.card_fin]
  exact ⟨hp, hhas, ttSketchFromMoments_pop_eval_eq r (fun _ ↦ le_rfl) rfl rfl (by decide)
    pStar Φ Ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun k _ _ ↦ (hhas.2.2 k).symm) h_bond_rk⟩

/-- **Sharpness Witness:** On the same correlated rank-2 distribution, collapsing the interior
sketch `Φ 1 = 0` violates the full-rank bond condition and causes `ttSketchFromMoments` to fail
recovery. -/
theorem ttSketchFromMoments_zero_sketch_fin_two_ne :
    let m : Fin 2 → ℕ := fun _ ↦ 2
    let pStar : (Fin 2 → Fin 2) → ℝ := fun x ↦ if x 0 = x 1 then (1 / 2 : ℝ) else 0
    let r : Fin 3 → ℕ := ![1, 2, 1]
    let Φ₀ : (k : Fin 3) → Matrix (Fin (r k)) (PrefixIdx m k.val) ℝ := fun k ↦
      if k.val = 1 then 0 else Matrix.of fun _ _ ↦ 1
    let Ψ : (k : Fin 3) → Matrix (SuffixIdx m k.val) (Fin (r k)) ℝ := fun k ↦
      if hk : k.val = 1 then
        Matrix.of fun v b ↦ if (v ⟨⟨1, by decide⟩, by rw [hk]⟩).val = b.val then 1 else 0
      else Matrix.of fun _ _ ↦ 1
    @TTDecomposition.eval 2 m r ℝ _ ⟨by decide⟩ ⟨by decide⟩
      (ttSketchFromMoments r (fun _ ↦ le_rfl)
        (ttSketchPopBond pStar Φ₀ Ψ) (ttSketchPopCoreSlice pStar Φ₀ Ψ)) ≠ pStar := by
  intro m pStar r Φ₀ Ψ h_eq
  have : NeZero (r 0) := ⟨by decide⟩; have : NeZero (r (Fin.last 2)) := ⟨by decide⟩
  have h00 := congr_fun h_eq (fun _ ↦ 0)
  have heval0 : (ttSketchFromMoments r (fun _ ↦ le_rfl)
      (ttSketchPopBond pStar Φ₀ Ψ) (ttSketchPopCoreSlice pStar Φ₀ Ψ)).eval (fun _ ↦ 0) = 0 := by
    rw [TTDecomposition.eval_eq_sum_prefix_slice_suffix _ (1 : Fin 2)]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    have hzero : ttSketchPopCoreSlice (d := 2) (m := m) pStar Φ₀ Ψ (1 : Fin 2) 0 = 0 := by
      ext a b; simp [ttSketchPopCoreSlice_apply, Φ₀]
    rw [cores_ttSketchFromMoments, show ((ttSketchLeftBasis (d := 2) r (fun _ ↦ le_rfl)
          (ttSketchPopBond pStar Φ₀ Ψ) (1 : Fin 2).castSucc)ᵀ *
        ttSketchPopCoreSlice (d := 2) (m := m) pStar Φ₀ Ψ (1 : Fin 2) 0 *
        ttSketchRightFactor (d := 2) r (fun _ ↦ le_rfl)
          (ttSketchPopBond pStar Φ₀ Ψ) (1 : Fin 2).succ) α β = 0 by
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]; rfl, mul_zero, zero_mul]
  rw [heval0] at h00; simp [pStar] at h00

end IndicatorAndWitnesses

end TensorTrain
