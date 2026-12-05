/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.Probability.Concentration.SubGaussianInterop.ScalarSubgaussianEquiv
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Subgaussian Tensor Operator-Norm Concentration

Rank-constrained Kronecker projection operator-norm concentration for order-3 tensors with
independent subgaussian or $\psi_2$-Orlicz entries, proved under standard Lean axioms.

## Main declarations

* `Matrix.exists_isSymm_idempotent_eq_mul_transpose_of_rank_le`: thin factorization $P = Q Q^\top$
  with $\|Q\| \le 1$ and column dimension $\min(s, n)$ for symmetric idempotent $P$ of rank $\le s$.
* `Matrix.modePairProj`, `Matrix.tensorKronProjNormSet`, `Matrix.tensorKronProjNormSup`:
  mode-$k$ rank-constrained Kronecker projection operator-norm supremum
  $\sup \{\|Z_{(k)} (P_1 \otimes P_2)\| : P_i^\top = P_i = P_i^2,\, \mathrm{rank}(P_i) \le 2 r_i\}$.
* `ProbabilityTheory.measureReal_tensorKronProjNormSup_gt_le_of_hasSubgaussianMGF`:
  high-probability $\varepsilon$-net bound $16 K \sqrt{p_{\max} r_{\max}}$ with failure probability
  at most $\exp(-p_{\max})$ for independent subgaussian entries.
* `ProbabilityTheory.measureReal_tensorKronProjNormSup_gt_le_of_memOrliczPsi`,
  `ProbabilityTheory.measureReal_forall_tensorKronProjNormSup_gt_le_of_memOrliczPsi`:
  single-mode and simultaneous 3-mode $\psi_2$-Orlicz bounds
  $128\sqrt{2}\,\sigma \sqrt{p_{\max} r_{\max}}$ with failure probability at most $\exp(-p_{\max})$.
* `ProbabilityTheory.exists_nontrivial_tensorKronProjNormSup_concentration`,
  `ProbabilityTheory.not_hasSubgaussianMGF_const_tensor_entry`,
  `ProbabilityTheory.exists_const_tensor_violating_concentration`:
  non-degenerate Rademacher positive witness and deterministic constant-entry negative witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Matrix

namespace Matrix

/-! ### 1. Symmetric Idempotent Rank Factorization -/

section IdempotentFactorization

private lemma diag_zero_or_one_eq_mul_transpose {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, d i = 0 ∨ d i = 1) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = 1
    let B : Matrix (Fin n) I ℝ := Matrix.of fun a i ↦ if a = i.1 then 1 else 0
    Bᵀ * B = 1 ∧ diagonal d = B * Bᵀ := by
  intro I B; refine ⟨?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, B, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single i.1] <;> simp_all
    · simp only [hij, ↓reduceIte, B, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with h1 h2 <;> first | exact absurd (Subtype.ext (h1.symm.trans h2)) hij | simp
  · ext a b; rw [Matrix.diagonal_apply, Matrix.mul_apply]
    simp only [B, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      rcases hd a with ha0 | ha1
      · rw [ha0]; exact Eq.symm (Finset.sum_eq_zero fun i _ ↦ by
          have hi : d i.1 = 1 := (Finset.mem_filter.mp i.2).2
          simp [show a ≠ i.1 from fun h ↦ by rw [h, hi] at ha0; exact one_ne_zero ha0])
      · rw [ha1]; exact Eq.symm ((Finset.sum_eq_single ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, ha1⟩⟩ (fun i _ hi ↦ by
            simp [show a ≠ i.1 from fun h ↦ hi (Subtype.ext h.symm)])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)).trans (by simp))
    · simp only [hab, ↓reduceIte]; exact Eq.symm (Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) hab | simp)

private lemma rank_mul_transpose_self_of_transpose_mul_eq_one {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {A : Matrix (Fin n) ι ℝ} (hAtA : Aᵀ * A = 1) :
    (A * Aᵀ).rank = Fintype.card ι := by
  have hArank : A.rank = Fintype.card ι := (isOrthonormalCols_iff.mpr hAtA).rank_eq_card
  refine le_antisymm ((Matrix.rank_mul_le_left A Aᵀ).trans_eq hArank) ?_
  calc Fintype.card ι = A.rank := hArank.symm
    _ = ((A * Aᵀ) * A).rank := by rw [Matrix.mul_assoc, hAtA, Matrix.mul_one]
    _ ≤ (A * Aᵀ).rank := Matrix.rank_mul_le_left (A * Aᵀ) A

private lemma sum_fin_prefix {m n : ℕ} (hmn : m ≤ n) (f : Fin n → ℝ)
    (hf : ∀ b : Fin n, ¬ b.1 < m → f b = 0) :
    ∑ b : Fin n, f b = ∑ j : Fin m, f ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ :=
  Eq.symm (Fintype.sum_of_injective
    (fun j : Fin m ↦ (⟨j.1, lt_of_lt_of_le j.2 hmn⟩ : Fin n))
    (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)) _ f
    (fun b hb ↦ by
      by_cases hlt : b.1 < m
      · exact absurd ⟨⟨b.1, hlt⟩, Fin.ext rfl⟩ hb
      · exact hf b hlt)
    (fun _ ↦ rfl))

/-- Any real symmetric idempotent matrix `P : Matrix (Fin n) (Fin n) ℝ` of rank at most `s`
factors as `P = Q * Qᵀ` for some `Q : Matrix (Fin n) (Fin (min s n)) ℝ` with
`Matrix.spectralNorm Q ≤ 1`. -/
theorem exists_isSymm_idempotent_eq_mul_transpose_of_rank_le {n s : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hPsymm : Pᵀ = P) (hPidem : P * P = P)
    (hPrank : P.rank ≤ s) :
    ∃ Q : Matrix (Fin n) (Fin (min s n)) ℝ, P = Q * Qᵀ ∧ spectralNorm Q ≤ 1 := by
  have hP : P.IsHermitian := hPsymm
  let U : Matrix (Fin n) (Fin n) ℝ := (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hP.eigenvectorUnitary.2
  have hUU : U * Uᵀ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP.eigenvectorUnitary.2
  have hspec : P = U * diagonal hP.eigenvalues * Uᵀ := hP.spectral_theorem
  have hconj : Uᵀ * P * U = diagonal hP.eigenvalues := by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc, hUtU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hdiag_sq : diagonal hP.eigenvalues * diagonal hP.eigenvalues = diagonal hP.eigenvalues := by
    rw [← hconj]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hUU, Matrix.one_mul, ← Matrix.mul_assoc P, hPidem,
      ← Matrix.mul_assoc, hconj]
  have heig : ∀ i : Fin n, hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := fun i ↦ by
    have hii := congrFun (congrFun hdiag_sq i) i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hii
    exact (mul_eq_zero.mp (by linear_combination hii :
      hP.eigenvalues i * (hP.eigenvalues i - 1) = 0)).imp_right sub_eq_zero.mp
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ hP.eigenvalues i = 1
  obtain ⟨hBtB, hdiagB⟩ := diag_zero_or_one_eq_mul_transpose heig
  let B : Matrix (Fin n) I ℝ := Matrix.of fun a i ↦ if a = i.1 then 1 else 0
  let A : Matrix (Fin n) I ℝ := U * B
  have hAtA : Aᵀ * A = 1 := by
    simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul, hBtB]
  have hPAAt : P = A * Aᵀ := calc
    P = U * diagonal hP.eigenvalues * Uᵀ := hspec
    _ = U * (B * Bᵀ) * Uᵀ := by rw [hdiagB]
    _ = A * Aᵀ := by simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
  have hIr : I.card ≤ min s n := le_min
    ((by rw [hPAAt, rank_mul_transpose_self_of_transpose_mul_eq_one hAtA, Fintype.card_coe] :
      I.card = P.rank) ▸ hPrank) ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
  let e : I ≃ Fin I.card := I.equivFin
  let Q : Matrix (Fin n) (Fin (min s n)) ℝ :=
    Matrix.of fun a b ↦ if hb : b.1 < I.card then A a (e.symm ⟨b.1, hb⟩) else 0
  refine ⟨Q, ?_, ?_⟩
  · ext a₁ a₂; rw [hPAAt, Matrix.mul_apply, Matrix.mul_apply,
      sum_fin_prefix hIr _ (fun b hb ↦ by simp [Q, hb]),
      Fintype.sum_equiv e.symm _ (fun i ↦ A a₁ i * A a₂ i) (fun j ↦ by simp [Q, j.2])]
    simp [Matrix.transpose_apply]
  · refine (spectralNorm_le_iff zero_le_one).mpr fun v ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let w : I → ℝ := fun i ↦ v.ofLp ⟨(e i).1, lt_of_lt_of_le (e i).2 hIr⟩
    have hrow : ∀ a : Fin n, (Q.toEuclideanLin v).ofLp a = (A *ᵥ w) a := fun a ↦ by
      change (∑ b : Fin (min s n), Q a b * v.ofLp b) = ∑ i : I, A a i * w i
      rw [sum_fin_prefix hIr _ (fun b hb ↦ by simp [Q, hb]), ← Fintype.sum_equiv e _
        (fun j ↦ Q a ⟨j.1, lt_of_lt_of_le j.2 hIr⟩ * v.ofLp ⟨j.1, lt_of_lt_of_le j.2 hIr⟩)
        (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Q, (e i).2, w]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hrow]
    have hdot : ∑ a : Fin n, (A *ᵥ w) a ^ 2 = ∑ i : I, w i ^ 2 := by
      calc ∑ a : Fin n, (A *ᵥ w) a ^ 2
          = dotProduct (A *ᵥ w) (A *ᵥ w) := by simp only [dotProduct, sq]
        _ = w ⬝ᵥ (Aᵀ * A) *ᵥ w := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                dotProduct_comm]
        _ = ∑ i : I, w i ^ 2 := by simp [hAtA, dotProduct, sq]
    rw [hdot]
    let f : I ↪ Fin (min s n) :=
      ⟨fun i ↦ ⟨(e i).1, lt_of_lt_of_le (e i).2 hIr⟩,
        fun _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h))⟩
    exact (Finset.sum_map Finset.univ f (fun b ↦ v.ofLp b ^ 2)).symm.trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun b ↦ sq_nonneg (v.ofLp b))

end IdempotentFactorization

/-! ### 2. Mode-`k` Rank-Constrained Kronecker Projection Supremum & $\varepsilon$-Net Bound -/

section KroneckerProjectionSup

private lemma cyclicNext_ne (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide

private lemma cyclicPrev_ne (k : Fin 3) : k + 2 ≠ k := by fin_cases k <;> decide

private lemma cyclicNext_ne_prev (k : Fin 3) : k + 1 ≠ k + 2 := by fin_cases k <;> decide

private lemma mode_ne_next_eq_prev {k : Fin 3} (j : {j : Fin 3 // j ≠ k})
    (h : j.1 ≠ k + 1) : j.1 = k + 2 := by
  rcases j with ⟨j, hj⟩
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hj | exact absurd rfl h | exact rfl

private def otherModesEquiv (k : Fin 3) : Fin 2 ≃ {j : Fin 3 // j ≠ k} where
  toFun t := if t = 0 then ⟨k + 1, cyclicNext_ne k⟩ else ⟨k + 2, cyclicPrev_ne k⟩
  invFun j := if j.1 = k + 1 then 0 else 1
  left_inv t := by fin_cases k <;> fin_cases t <;> decide
  right_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases k <;> fin_cases j <;> first | exact absurd rfl hj | exact Subtype.ext rfl

/-- Mode-indexed projection factor on `{j : Fin 3 // j ≠ k}`, selecting `P₁` on `k + 1` and
`P₂` on `k + 2`. -/
def modePairProj {p : Fin 3 → ℕ} {k : Fin 3}
    (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ)
    (j : {j : Fin 3 // j ≠ k}) : Matrix (Fin (p j.1)) (Fin (p j.1)) ℝ :=
  if h : j.1 = k + 1 then
    P₁.submatrix (Fin.cast (congrArg p h)) (Fin.cast (congrArg p h))
  else
    have h2 : j.1 = k + 2 := by
      rcases j with ⟨j, hj⟩; fin_cases k <;> fin_cases j <;>
        first | exact absurd rfl hj | exact absurd rfl h | exact rfl
    P₂.submatrix (Fin.cast (congrArg p h2)) (Fin.cast (congrArg p h2))

/-- Definitional expansion of `Matrix.modePairProj`. -/
theorem modePairProj_def {p : Fin 3 → ℕ} {k : Fin 3}
    (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ)
    (j : {j : Fin 3 // j ≠ k}) :
    modePairProj P₁ P₂ j =
      if h : j.1 = k + 1 then
        P₁.submatrix (Fin.cast (congrArg p h)) (Fin.cast (congrArg p h))
      else
        have h2 : j.1 = k + 2 := by
          rcases j with ⟨j, hj⟩; fin_cases k <;> fin_cases j <;>
            first | exact absurd rfl hj | exact absurd rfl h | exact rfl
        P₂.submatrix (Fin.cast (congrArg p h2)) (Fin.cast (congrArg p h2)) := rfl

/-- Evaluation of `Matrix.modePairProj` at mode `k + 1`. -/
@[simp] theorem modePairProj_next {p : Fin 3 → ℕ} {k : Fin 3}
    (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ) :
    modePairProj P₁ P₂ ⟨k + 1, by fin_cases k <;> decide⟩ = P₁ := by
  rw [modePairProj_def]; split_ifs with h
  · ext i j; rfl
  · exact absurd rfl h

/-- Evaluation of `Matrix.modePairProj` at mode `k + 2`. -/
@[simp] theorem modePairProj_prev {p : Fin 3 → ℕ} {k : Fin 3}
    (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ) :
    modePairProj P₁ P₂ ⟨k + 2, by fin_cases k <;> decide⟩ = P₂ := by
  have hne : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  rw [modePairProj_def]; split_ifs with h
  · exact absurd h hne
  · ext i j; rfl

/-- Set of spectral norms defining the mode-`k` rank-constrained Kronecker projection supremum
of an order-3 tensor `Z` with rank bounds `2 * r (k + 1)` and `2 * r (k + 2)`. -/
def tensorKronProjNormSet {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (r : Fin 3 → ℕ) (k : Fin 3) : Set ℝ :=
  {x : ℝ | ∃ (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ),
    P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧ P₁.rank ≤ 2 * r (k + 1) ∧
    P₂ᵀ = P₂ ∧ P₂ * P₂ = P₂ ∧ P₂.rank ≤ 2 * r (k + 2) ∧
    x = spectralNorm (modeUnfold k Z *
      (Matrix.of fun rest₁ rest₂ ↦
        ∏ j : {j : Fin 3 // j ≠ k}, modePairProj P₁ P₂ j (rest₁ j) (rest₂ j) :
        Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
          ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ))}

/-- Definitional expansion of `Matrix.tensorKronProjNormSet`. -/
theorem tensorKronProjNormSet_def {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (r : Fin 3 → ℕ) (k : Fin 3) :
    tensorKronProjNormSet Z r k =
      {x : ℝ | ∃ (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
        (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ),
        P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧ P₁.rank ≤ 2 * r (k + 1) ∧
        P₂ᵀ = P₂ ∧ P₂ * P₂ = P₂ ∧ P₂.rank ≤ 2 * r (k + 2) ∧
        x = spectralNorm (modeUnfold k Z *
          (Matrix.of fun rest₁ rest₂ ↦
            ∏ j : {j : Fin 3 // j ≠ k}, modePairProj P₁ P₂ j (rest₁ j) (rest₂ j) :
            Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
              ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ))} := rfl

/-- Membership characterization for `Matrix.tensorKronProjNormSet`. -/
@[simp] theorem mem_tensorKronProjNormSet {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (r : Fin 3 → ℕ) (k : Fin 3) (x : ℝ) :
    x ∈ tensorKronProjNormSet Z r k ↔
      ∃ (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
        (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ),
        P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧ P₁.rank ≤ 2 * r (k + 1) ∧
        P₂ᵀ = P₂ ∧ P₂ * P₂ = P₂ ∧ P₂.rank ≤ 2 * r (k + 2) ∧
        x = spectralNorm (modeUnfold k Z *
          (Matrix.of fun rest₁ rest₂ ↦
            ∏ j : {j : Fin 3 // j ≠ k}, modePairProj P₁ P₂ j (rest₁ j) (rest₂ j) :
            Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
              ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ)) := Iff.rfl

/-- Mode-`k` rank-constrained Kronecker projection operator-norm supremum of an order-3 tensor
`Z` with rank bounds `r : Fin 3 → ℕ`. -/
noncomputable def tensorKronProjNormSup {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) : ℝ :=
  sSup (tensorKronProjNormSet Z r k)

/-- Definitional expansion of `Matrix.tensorKronProjNormSup`. -/
theorem tensorKronProjNormSup_def {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) :
    tensorKronProjNormSup Z r k = sSup (tensorKronProjNormSet Z r k) := rfl

private lemma zero_mem_tensorKronProjNormSet {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) :
    0 ∈ tensorKronProjNormSet Z r k := by
  refine ⟨0, 0, Matrix.transpose_zero, Matrix.mul_zero 0, by simp,
    Matrix.transpose_zero, Matrix.mul_zero 0, by simp, ?_⟩
  rw [show (Matrix.of fun rest₁ rest₂ ↦
      ∏ j : {j : Fin 3 // j ≠ k},
        modePairProj (0 : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
          (0 : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ) j (rest₁ j) (rest₂ j) :
      Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
        ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ) = 0 by
    ext rest₁ rest₂; rw [Matrix.of_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨k + 1, cyclicNext_ne k⟩)
      (by rw [modePairProj_next, Matrix.zero_apply]), Matrix.mul_zero, spectralNorm_zero]

/-- `Matrix.tensorKronProjNormSup Z r k` is always nonnegative. -/
theorem tensorKronProjNormSup_nonneg {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) :
    0 ≤ tensorKronProjNormSup Z r k := by
  rw [tensorKronProjNormSup_def]
  exact Real.sSup_nonneg fun x hx ↦ by
    rcases (mem_tensorKronProjNormSet Z r k x).mp hx with ⟨_, _, _, _, _, _, _, _, rfl⟩
    exact spectralNorm_nonneg _

/-- `Matrix.tensorKronProjNormSup` vanishes on the zero tensor. -/
@[simp] theorem tensorKronProjNormSup_zero {p r : Fin 3 → ℕ} (k : Fin 3) :
    tensorKronProjNormSup (0 : ((j : Fin 3) → Fin (p j)) → ℝ) r k = 0 := by
  refine le_antisymm ?_ (tensorKronProjNormSup_nonneg 0 r k)
  rw [tensorKronProjNormSup_def]
  refine csSup_le ⟨0, zero_mem_tensorKronProjNormSet 0 r k⟩ fun x hx ↦ ?_
  rcases (mem_tensorKronProjNormSet 0 r k x).mp hx with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [show modeUnfold k (0 : ((j : Fin 3) → Fin (p j)) → ℝ) = 0 from by
    ext; simp [modeUnfold_apply], Matrix.zero_mul, spectralNorm_zero]

private def pairModeIdx {p : Fin 3 → ℕ} (k : Fin 3)
    (b₁ : Fin (p (k + 1))) (b₂ : Fin (p (k + 2)))
    (j : {j : Fin 3 // j ≠ k}) : Fin (p j.1) :=
  if h : j.1 = k + 1 then Fin.cast (congrArg p h.symm) b₁
  else Fin.cast (congrArg p (mode_ne_next_eq_prev j h).symm) b₂

private def pairModeEquiv {p : Fin 3 → ℕ} (k : Fin 3) :
    Fin (p (k + 1)) × Fin (p (k + 2)) ≃ ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) where
  toFun x := pairModeIdx k x.1 x.2
  invFun rest := (rest ⟨k + 1, cyclicNext_ne k⟩, rest ⟨k + 2, cyclicPrev_ne k⟩)
  left_inv x := by
    rcases x with ⟨b₁, b₂⟩; ext <;> simp only [pairModeIdx]
    · split_ifs with h
      · simp
      · exact absurd trivial h
    · split_ifs with h
      · exact absurd h (cyclicNext_ne_prev k).symm
      · simp
  right_inv rest := by
    ext j; by_cases h : j.1 = k + 1
    · have hj : j = ⟨k + 1, cyclicNext_ne k⟩ := Subtype.ext h
      subst hj; simp [pairModeIdx]
    · have hj : j = ⟨k + 2, cyclicPrev_ne k⟩ := Subtype.ext (mode_ne_next_eq_prev j h)
      subst hj; simp [pairModeIdx, (cyclicNext_ne_prev k).symm]

private lemma pairModeEquiv_apply {p : Fin 3 → ℕ} (k : Fin 3)
    (b₁ : Fin (p (k + 1))) (b₂ : Fin (p (k + 2))) :
    pairModeEquiv k (b₁, b₂) = pairModeIdx k b₁ b₂ := rfl

private lemma kronFactor_pairModeIdx {p : Fin 3 → ℕ} (k : Fin 3)
    (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ)
    (b₁ b₁' : Fin (p (k + 1))) (b₂ b₂' : Fin (p (k + 2))) :
    (∏ j : {j : Fin 3 // j ≠ k},
      modePairProj P₁ P₂ j (pairModeIdx k b₁ b₂ j) (pairModeIdx k b₁' b₂' j)) =
      P₁ b₁ b₁' * P₂ b₂ b₂' := by
  have hne : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  rw [← Fintype.prod_equiv (otherModesEquiv k) _ _ (fun _ ↦ rfl), Fin.prod_univ_two]
  have h0 : otherModesEquiv k 0 = ⟨k + 1, cyclicNext_ne k⟩ :=
    Subtype.ext (by simp [otherModesEquiv])
  have h1 : otherModesEquiv k 1 = ⟨k + 2, cyclicPrev_ne k⟩ :=
    Subtype.ext (by simp [otherModesEquiv])
  rw [h0, h1, modePairProj_next, modePairProj_prev]
  simp [pairModeIdx, hne]

private lemma sum_sq_mul_mul_transpose_le_one {m₁ m₂ s₁ s₂ : ℕ}
    {Q₁ : Matrix (Fin m₁) (Fin s₁) ℝ} {G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)}
    {Q₂ : Matrix (Fin m₂) (Fin s₂) ℝ}
    (hQ₁ : spectralNorm Q₁ ≤ 1) (hG : ‖G‖ ≤ 1) (hQ₂ : spectralNorm Q₂ ≤ 1) :
    ∑ b₁ : Fin m₁, ∑ b₂ : Fin m₂,
      (Q₁ * (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) * Q₂ᵀ) b₁ b₂ ^ 2 ≤ 1 := by
  open scoped Matrix.Norms.Frobenius in
  have hfn : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ),
      ‖A‖ ^ 2 = ∑ i : Fin a, ∑ j : Fin b, A i j ^ 2 := fun A ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm
  let MG : Matrix (Fin s₁) (Fin s₂) ℝ := Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)
  have hMG_sq : ‖MG‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg MG)).mp (by
    rw [hfn MG, show ∑ j₁, ∑ j₂, MG j₁ j₂ ^ 2 = ‖G‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [MG, Real.norm_eq_abs, sq_abs]]
    nlinarith [norm_nonneg G])
  have h3 : ‖Q₁ * MG * Q₂ᵀ‖ ≤ 1 := calc
    ‖Q₁ * MG * Q₂ᵀ‖ ≤ ‖Q₁ * MG‖ * spectralNorm Q₂ := by
        simpa only [spectralNorm_transpose] using
          Matrix.frobenius_norm_mul_le_mul_spectralNorm (Q₁ * MG) Q₂ᵀ
    _ ≤ (spectralNorm Q₁ * ‖MG‖) * spectralNorm Q₂ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_spectralNorm_mul Q₁ MG)
          (spectralNorm_nonneg Q₂)
    _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hQ₁ hMG_sq (norm_nonneg MG) zero_le_one)
        hQ₂ (spectralNorm_nonneg Q₂) (mul_nonneg zero_le_one zero_le_one)
    _ = 1 := by norm_num
  rw [← hfn (Q₁ * MG * Q₂ᵀ)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (one_pow 2)

private def kronQuadForm {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (k : Fin 3) {s₁ s₂ : ℕ} (u : EuclideanSpace ℝ (Fin (p k)))
    (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ) (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂))
    (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ) : ℝ :=
  let MG : Matrix (Fin s₁) (Fin s₂) ℝ := Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)
  ∑ a : Fin (p k), ∑ b₁ : Fin (p (k + 1)), ∑ b₂ : Fin (p (k + 2)),
    modeUnfold k Z a (pairModeIdx k b₁ b₂) * u.ofLp a * (Q₁ * MG * Q₂ᵀ) b₁ b₂

private lemma kronQuadForm_smul {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (k : Fin 3) {s₁ s₂ : ℕ} (c₁ c₂ c₃ c₄ : ℝ)
    (u : EuclideanSpace ℝ (Fin (p k))) (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
    (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)) (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ) :
    kronQuadForm Z k (c₁ • u) (c₂ • Q₁) (c₃ • G) (c₄ • Q₂) =
      (c₁ * c₂ * c₃ * c₄) * kronQuadForm Z k u Q₁ G Q₂ := by
  dsimp only [kronQuadForm]
  rw [show (Matrix.of fun j₁ j₂ ↦ (c₃ • G).ofLp (j₁, j₂)) =
      c₃ • (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) by ext; simp]
  simp only [PiLp.smul_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_kronQuadForm_le_sum {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (k : Fin 3) {s₁ s₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin (p k))} {Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ}
    {G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)} {Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ}
    (hu : ‖u‖ ≤ 1) (hQ₁ : spectralNorm Q₁ ≤ 1) (hG : ‖G‖ ≤ 1) (hQ₂ : spectralNorm Q₂ ≤ 1) :
    |kronQuadForm Z k u Q₁ G Q₂| ≤
      ∑ a : Fin (p k), ∑ b₁ : Fin (p (k + 1)), ∑ b₂ : Fin (p (k + 2)),
        |modeUnfold k Z a (pairModeIdx k b₁ b₂)| := by
  let W : Matrix (Fin (p (k + 1))) (Fin (p (k + 2))) ℝ :=
    Q₁ * (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) * Q₂ᵀ
  have hW_sq := sum_sq_mul_mul_transpose_le_one hQ₁ hG hQ₂
  have hW_coord : ∀ b₁ b₂, |W b₁ b₂| ≤ 1 := fun b₁ b₂ ↦ abs_le.mpr (abs_le_of_sq_le_sq'
    ((Finset.single_le_sum (fun b₂' _ ↦ sq_nonneg _) (Finset.mem_univ b₂)).trans
      ((Finset.single_le_sum (fun b₁' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ b₁)).trans (hW_sq.trans_eq (by norm_num)))) zero_le_one)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₁ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₂ _ ↦ ?_)))
  rw [abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le u a).trans hu)
    (abs_nonneg _)) (hW_coord b₁ b₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private noncomputable def kronUnitBallSup {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3) (s₁ s₂ : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (u : EuclideanSpace ℝ (Fin (p k)))
    (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
    (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂))
    (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ),
    ‖u‖ ≤ 1 ∧ spectralNorm Q₁ ≤ 1 ∧ ‖G‖ ≤ 1 ∧ spectralNorm Q₂ ≤ 1 ∧
    x = |kronQuadForm Z k u Q₁ G Q₂|}

private lemma bddAbove_kronUnitBallSet {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3) (s₁ s₂ : ℕ) :
    BddAbove {x : ℝ | ∃ (u : EuclideanSpace ℝ (Fin (p k)))
      (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
      (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂))
      (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ),
      ‖u‖ ≤ 1 ∧ spectralNorm Q₁ ≤ 1 ∧ ‖G‖ ≤ 1 ∧ spectralNorm Q₂ ≤ 1 ∧
      x = |kronQuadForm Z k u Q₁ G Q₂|} :=
  ⟨_, fun _ ⟨u, Q₁, G, Q₂, hu, hQ₁, hG, hQ₂, hx⟩ ↦
    hx ▸ abs_kronQuadForm_le_sum Z k (u := u) (Q₁ := Q₁) (G := G) (Q₂ := Q₂) hu hQ₁ hG hQ₂⟩

private lemma kronUnitBallSup_nonneg {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3) (s₁ s₂ : ℕ) :
    0 ≤ kronUnitBallSup Z k s₁ s₂ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hx⟩ ↦ hx ▸ abs_nonneg _

private lemma abs_kronQuadForm_le_kronUnitBallSup {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3) {s₁ s₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin (p k))} {Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ}
    {G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)} {Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ}
    (hu : ‖u‖ ≤ 1) (hQ₁ : spectralNorm Q₁ ≤ 1) (hG : ‖G‖ ≤ 1) (hQ₂ : spectralNorm Q₂ ≤ 1) :
    |kronQuadForm Z k u Q₁ G Q₂| ≤ kronUnitBallSup Z k s₁ s₂ :=
  le_csSup (bddAbove_kronUnitBallSet Z k s₁ s₂) ⟨u, Q₁, G, Q₂, hu, hQ₁, hG, hQ₂, rfl⟩

private lemma spectralNorm_smul_inv_le_one {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (hQ : 0 < spectralNorm Q) : spectralNorm ((spectralNorm Q)⁻¹ • Q) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hQ),
    ← spectralNorm_eq_l2OpNorm, inv_mul_cancel₀ hQ.ne']

private lemma abs_kronQuadForm_le {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (k : Fin 3) {s₁ s₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin (p k))) (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
    (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)) (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ) :
    |kronQuadForm Z k u Q₁ G Q₂| ≤
      ‖u‖ * spectralNorm Q₁ * ‖G‖ * spectralNorm Q₂ * kronUnitBallSup Z k s₁ s₂ := by
  have hM : 0 ≤ kronUnitBallSup Z k s₁ s₂ := kronUnitBallSup_nonneg Z k s₁ s₂
  by_cases hu : u = 0; · subst hu; simp [kronQuadForm]
  by_cases hQ₁ : Q₁ = 0; · subst hQ₁; simp [kronQuadForm]
  by_cases hG : G = 0
  · subst hG
    rw [kronQuadForm, show (Matrix.of fun j₁ j₂ ↦
      (0 : EuclideanSpace ℝ (Fin s₁ × Fin s₂)).ofLp (j₁, j₂)) = 0 from by ext; rfl,
      Matrix.mul_zero, Matrix.zero_mul]; simp
  by_cases hQ₂ : Q₂ = 0; · subst hQ₂; simp [kronQuadForm]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hQ₁_pos : 0 < spectralNorm Q₁ :=
    lt_of_le_of_ne (spectralNorm_nonneg Q₁) (Ne.symm ((spectralNorm_eq_zero_iff Q₁).not.mpr hQ₁))
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hQ₂_pos : 0 < spectralNorm Q₂ :=
    lt_of_le_of_ne (spectralNorm_nonneg Q₂) (Ne.symm ((spectralNorm_eq_zero_iff Q₂).not.mpr hQ₂))
  have hu₀ : ‖(‖u‖⁻¹) • u‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hG₀ : ‖(‖G‖⁻¹) • G‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hG_pos.ne']
  have hscale := kronQuadForm_smul Z k ‖u‖ (spectralNorm Q₁) ‖G‖ (spectralNorm Q₂)
    ((‖u‖⁻¹) • u) ((spectralNorm Q₁)⁻¹ • Q₁) ((‖G‖⁻¹) • G) ((spectralNorm Q₂)⁻¹ • Q₂)
  rw [smul_inv_smul₀ hu_pos.ne', smul_inv_smul₀ hQ₁_pos.ne', smul_inv_smul₀ hG_pos.ne',
    smul_inv_smul₀ hQ₂_pos.ne'] at hscale
  rw [hscale, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_kronQuadForm_le_kronUnitBallSup Z k hu₀
    (spectralNorm_smul_inv_le_one Q₁ hQ₁_pos) hG₀ (spectralNorm_smul_inv_le_one Q₂ hQ₂_pos))
    (by positivity)

private lemma inner_modeKron_eq_kronQuadForm {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3) {s₁ s₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin (p k)))
    (v₀ : EuclideanSpace ℝ ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)))
    (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
    (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ)
    (Kmat : Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
      ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ)
    (hKmat : ∀ rest₁ rest₂, Kmat rest₁ rest₂ =
      ∏ j : {j : Fin 3 // j ≠ k}, modePairProj (Q₁ * Q₁ᵀ) (Q₂ * Q₂ᵀ) j (rest₁ j) (rest₂ j)) :
    inner ℝ u ((modeUnfold k Z * Kmat).toEuclideanLin v₀) =
      kronQuadForm Z k u Q₁
        (WithLp.toLp 2 fun q : Fin s₁ × Fin s₂ ↦
          (Q₁ᵀ * (Matrix.of fun b₁' b₂' ↦ v₀.ofLp (pairModeIdx k b₁' b₂')) * Q₂) q.1 q.2)
        Q₂ := by
  let V : Matrix (Fin (p (k + 1))) (Fin (p (k + 2))) ℝ :=
    Matrix.of fun b₁' b₂' ↦ v₀.ofLp (pairModeIdx k b₁' b₂')
  let MG : Matrix (Fin s₁) (Fin s₂) ℝ := Q₁ᵀ * V * Q₂
  let G : EuclideanSpace ℝ (Fin s₁ × Fin s₂) := WithLp.toLp 2 fun q ↦ MG q.1 q.2
  change inner ℝ u ((modeUnfold k Z * Kmat).toEuclideanLin v₀) = kronQuadForm Z k u Q₁ G Q₂
  rw [kronQuadForm, show (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) = MG from by ext; rfl,
    PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change ((modeUnfold k Z * Kmat) *ᵥ v₀.ofLp) a * u.ofLp a =
    ∑ b₁, ∑ b₂, modeUnfold k Z a (pairModeIdx k b₁ b₂) * u.ofLp a * (Q₁ * MG * Q₂ᵀ) b₁ b₂
  rw [Matrix.mulVec, dotProduct]
  have hrest : ∀ rest, (modeUnfold k Z * Kmat) a rest * v₀.ofLp rest =
      ∑ rest', modeUnfold k Z a rest' * (Kmat rest' rest * v₀.ofLp rest) := fun rest ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hrest]
  rw [Finset.sum_comm, Finset.sum_mul,
    ← Fintype.sum_equiv (pairModeEquiv k) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hinner : ∑ rest, Kmat (pairModeIdx k b₁ b₂) rest * v₀.ofLp rest = (Q₁ * MG * Q₂ᵀ) b₁ b₂ := by
    rw [← Fintype.sum_equiv (pairModeEquiv k) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [pairModeEquiv_apply]
    have hterm : ∀ b₁' b₂',
        Kmat (pairModeIdx k b₁ b₂) (pairModeIdx k b₁' b₂') * v₀.ofLp (pairModeIdx k b₁' b₂') =
        ∑ j₁ : Fin s₁, ∑ j₂ : Fin s₂,
          Q₁ b₁ j₁ * (Q₁ b₁' j₁ * V b₁' b₂' * Q₂ b₂' j₂) * Q₂ b₂ j₂ := fun b₁' b₂' ↦ by
      rw [hKmat, kronFactor_pairModeIdx, Matrix.mul_apply, Matrix.mul_apply]
      change (∑ j₁ : Fin s₁, Q₁ b₁ j₁ * Q₁ᵀ j₁ b₁') *
          (∑ j₂ : Fin s₂, Q₂ b₂ j₂ * Q₂ᵀ j₂ b₂') * V b₁' b₂' = _
      simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
    have h1 : (∑ b₁' : Fin (p (k + 1)), ∑ b₂' : Fin (p (k + 2)),
        Kmat (pairModeIdx k b₁ b₂) (pairModeIdx k b₁' b₂') * v₀.ofLp (pairModeIdx k b₁' b₂')) =
        ∑ b : Fin (p (k + 1)) × Fin (p (k + 2)), ∑ j : Fin s₁ × Fin s₂,
          Q₁ b₁ j.1 * (Q₁ b.1 j.1 * V b.1 b.2 * Q₂ b.2 j.2) * Q₂ b₂ j.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁' _ ↦ Finset.sum_congr rfl fun b₂' _ ↦ ?_
      rw [hterm b₁' b₂', Fintype.sum_prod_type]
    have h2 : (Q₁ * MG * Q₂ᵀ) b₁ b₂ =
        ∑ j : Fin s₁ × Fin s₂, ∑ b : Fin (p (k + 1)) × Fin (p (k + 2)),
          Q₁ b₁ j.1 * (Q₁ b.1 j.1 * V b.1 b.2 * Q₂ b.2 j.2) * Q₂ b₂ j.2 := by
      simp only [MG, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact h1.trans (Finset.sum_comm.trans h2.symm)
  rw [← Finset.mul_sum]
  change (modeUnfold k Z a (pairModeIdx k b₁ b₂) *
    ∑ rest, Kmat (pairModeIdx k b₁ b₂) rest * v₀.ofLp rest) * u.ofLp a = _
  rw [hinner]; ring

private lemma norm_kronInnerMatrix_le_one {p : Fin 3 → ℕ} (k : Fin 3) {s₁ s₂ : ℕ}
    {v₀ : EuclideanSpace ℝ ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))} (hv₀ : ‖v₀‖ = 1)
    {Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ} (hQ₁ : spectralNorm Q₁ ≤ 1)
    {Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ} (hQ₂ : spectralNorm Q₂ ≤ 1) :
    ‖(WithLp.toLp 2 fun q : Fin s₁ × Fin s₂ ↦
      (Q₁ᵀ * (Matrix.of fun b₁' b₂' ↦ v₀.ofLp (pairModeIdx k b₁' b₂')) * Q₂) q.1 q.2)‖ ≤ 1 := by
  let V : Matrix (Fin (p (k + 1))) (Fin (p (k + 2))) ℝ :=
    Matrix.of fun b₁' b₂' ↦ v₀.ofLp (pairModeIdx k b₁' b₂')
  let VG : EuclideanSpace ℝ (Fin (p (k + 1)) × Fin (p (k + 2))) :=
    WithLp.toLp 2 fun q ↦ V q.1 q.2
  have hVG : ‖VG‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg VG)).mp (le_of_eq (by
    calc ‖VG‖ ^ 2 = ∑ q, ‖VG.ofLp q‖ ^ 2 := EuclideanSpace.norm_sq_eq VG
      _ = ∑ q, ‖v₀.ofLp (pairModeEquiv k q)‖ ^ 2 :=
            Finset.sum_congr rfl fun q _ ↦ by simp [VG, V, pairModeEquiv]
      _ = ∑ rest, ‖v₀.ofLp rest‖ ^ 2 := Fintype.sum_equiv (pairModeEquiv k) _ _ (fun _ ↦ rfl)
      _ = ‖v₀‖ ^ 2 := (EuclideanSpace.norm_sq_eq v₀).symm
      _ = 1 := by rw [hv₀, one_pow]))
  let G : EuclideanSpace ℝ (Fin s₁ × Fin s₂) := WithLp.toLp 2 fun q ↦ (Q₁ᵀ * V * Q₂) q.1 q.2
  change ‖G‖ ≤ 1; refine (sq_le_one_iff₀ (norm_nonneg G)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp_rw [Real.norm_eq_abs, sq_abs]
  have hQ₁T : spectralNorm Q₁ᵀ ≤ 1 := by rwa [spectralNorm_transpose]
  have hQ₂T : spectralNorm Q₂ᵀ ≤ 1 := by rwa [spectralNorm_transpose]
  simpa [G, show (Matrix.of fun j₁ j₂ ↦ VG.ofLp (j₁, j₂)) = V from by ext; rfl] using
    sum_sq_mul_mul_transpose_le_one hQ₁T hVG hQ₂T

private lemma mem_tensorKronProjNormSet_le_kronUnitBallSup {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) {x : ℝ}
    (hx : x ∈ tensorKronProjNormSet Z r k) :
    x ≤ kronUnitBallSup Z k (min (2 * r (k + 1)) (p (k + 1)))
      (min (2 * r (k + 2)) (p (k + 2))) := by
  set s₁ := min (2 * r (k + 1)) (p (k + 1))
  set s₂ := min (2 * r (k + 2)) (p (k + 2))
  rcases (mem_tensorKronProjNormSet Z r k x).mp hx with
    ⟨P₁, P₂, hP₁s, hP₁i, hP₁r, hP₂s, hP₂i, hP₂r, rfl⟩
  obtain ⟨Q₁, hQ₁eq, hQ₁norm⟩ :=
    exists_isSymm_idempotent_eq_mul_transpose_of_rank_le hP₁s hP₁i hP₁r
  obtain ⟨Q₂, hQ₂eq, hQ₂norm⟩ :=
    exists_isSymm_idempotent_eq_mul_transpose_of_rank_le hP₂s hP₂i hP₂r
  refine (spectralNorm_le_iff (kronUnitBallSup_nonneg Z k s₁ s₂)).mpr fun v ↦ ?_
  by_cases hv : v = 0; · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let v₀ : EuclideanSpace ℝ ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) := (‖v‖⁻¹) • v
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  let Kmat : Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
      ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ :=
    Matrix.of fun rest₁ rest₂ ↦
      ∏ j : {j : Fin 3 // j ≠ k}, modePairProj (Q₁ * Q₁ᵀ) (Q₂ * Q₂ᵀ) j (rest₁ j) (rest₂ j)
  let A := modeUnfold k Z * Kmat
  have hAv : A.toEuclideanLin v = ‖v‖ • A.toEuclideanLin v₀ := by
    rw [← LinearMap.map_smul, smul_inv_smul₀ hv_pos.ne']
  rw [show modeUnfold k Z * (Matrix.of fun rest₁ rest₂ ↦
      ∏ j : {j : Fin 3 // j ≠ k}, modePairProj P₁ P₂ j (rest₁ j) (rest₂ j) :
      Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
        ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ) = A from by rw [hQ₁eq, hQ₂eq]]
  change ‖A.toEuclideanLin v‖ ≤ kronUnitBallSup Z k s₁ s₂ * ‖v‖
  rw [hAv, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm ‖v‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  let y : EuclideanSpace ℝ (Fin (p k)) := A.toEuclideanLin v₀
  by_cases hy : y = 0
  · change ‖y‖ ≤ kronUnitBallSup Z k s₁ s₂
    rw [hy, norm_zero]; exact kronUnitBallSup_nonneg Z k s₁ s₂
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u : EuclideanSpace ℝ (Fin (p k)) := (‖y‖⁻¹) • y
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
    have hy_eq : ‖y‖ = inner ℝ u y := by
      simp only [u, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        sq, ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
    rw [hy_eq]
    change inner ℝ u ((modeUnfold k Z * Kmat).toEuclideanLin v₀) ≤ kronUnitBallSup Z k s₁ s₂
    rw [inner_modeKron_eq_kronQuadForm Z k u v₀ Q₁ Q₂ Kmat (fun _ _ ↦ rfl)]
    exact (le_abs_self _).trans (abs_kronQuadForm_le_kronUnitBallSup Z k hu_norm hQ₁norm
      (norm_kronInnerMatrix_le_one k hv₀_norm hQ₁norm hQ₂norm) hQ₂norm)

private lemma bddAbove_tensorKronProjNormSet {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) :
    BddAbove (tensorKronProjNormSet Z r k) :=
  ⟨_, fun _ hx ↦ mem_tensorKronProjNormSet_le_kronUnitBallSup Z r k hx⟩

private lemma tensorKronProjNormSup_le_kronUnitBallSup {p : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (r : Fin 3 → ℕ) (k : Fin 3) :
    let s₁ := min (2 * r (k + 1)) (p (k + 1))
    let s₂ := min (2 * r (k + 2)) (p (k + 2))
    tensorKronProjNormSup Z r k ≤ kronUnitBallSup Z k s₁ s₂ := by
  rw [tensorKronProjNormSup_def]
  exact csSup_le ⟨0, zero_mem_tensorKronProjNormSet Z r k⟩
    fun _ hx ↦ mem_tensorKronProjNormSet_le_kronUnitBallSup Z r k hx

private lemma norm_sub_le_of_edist_le {E : Type*} [SeminormedAddCommGroup E] {x y : E}
    {r : ℝ≥0} (h : edist x y ≤ r) : ‖x - y‖ ≤ r := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  rw [← dist_eq_norm]; exact (ENNReal.ofReal_le_ofReal_iff r.coe_nonneg).mp h

private lemma mul4_le_eighth {a b c d M : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hM : 0 ≤ M) (ha : a ≤ 1 / 8) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    a * b * c * d * M ≤ (1 / 8) * M := by
  have h1 := (mul_le_mul_of_nonneg_right ha hb0).trans (mul_le_of_le_one_right (by norm_num) hb)
  have h2 := (mul_le_mul_of_nonneg_right h1 hc0).trans (mul_le_of_le_one_right (by norm_num) hc)
  have h3 := (mul_le_mul_of_nonneg_right h2 hd0).trans (mul_le_of_le_one_right (by norm_num) hd)
  exact mul_le_mul_of_nonneg_right h3 hM

private lemma kronQuadForm_net_step {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (k : Fin 3) (s₁ s₂ : ℕ) {u u' : EuclideanSpace ℝ (Fin (p k))}
    {Q₁ Q₁' : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ}
    {G G' : EuclideanSpace ℝ (Fin s₁ × Fin s₂)} {Q₂ Q₂' : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ}
    (hQ₁ : spectralNorm Q₁ ≤ 1) (hG : ‖G‖ ≤ 1) (hQ₂ : spectralNorm Q₂ ≤ 1)
    (hu' : ‖u'‖ ≤ 1) (hQ₁' : spectralNorm Q₁' ≤ 1) (hG' : ‖G'‖ ≤ 1)
    (du : ‖u - u'‖ ≤ 1 / 8) (dQ₁ : spectralNorm (Q₁ - Q₁') ≤ 1 / 8)
    (dG : ‖G - G'‖ ≤ 1 / 8) (dQ₂ : spectralNorm (Q₂ - Q₂') ≤ 1 / 8) :
    |kronQuadForm Z k u Q₁ G Q₂| ≤
      |kronQuadForm Z k u' Q₁' G' Q₂'| + (1 / 2) * kronUnitBallSup Z k s₁ s₂ := by
  set M := kronUnitBallSup Z k s₁ s₂
  have hM0 : 0 ≤ M := kronUnitBallSup_nonneg Z k s₁ s₂
  have ht1 := (abs_kronQuadForm_le Z k (u - u') Q₁ G Q₂).trans
    (mul4_le_eighth (spectralNorm_nonneg _) (norm_nonneg _) (spectralNorm_nonneg _) hM0
      du hQ₁ hG hQ₂)
  have ht2 := (abs_kronQuadForm_le Z k u' (Q₁ - Q₁') G Q₂).trans (by
    convert mul4_le_eighth (norm_nonneg _) (norm_nonneg _) (spectralNorm_nonneg _) hM0
      dQ₁ hu' hG hQ₂ using 1; ring)
  have ht3 := (abs_kronQuadForm_le Z k u' Q₁' (G - G') Q₂).trans (by
    convert mul4_le_eighth (norm_nonneg _) (spectralNorm_nonneg _) (spectralNorm_nonneg _) hM0
      dG hu' hQ₁' hQ₂ using 1; ring)
  have ht4 := (abs_kronQuadForm_le Z k u' Q₁' G' (Q₂ - Q₂')).trans (by
    convert mul4_le_eighth (norm_nonneg _) (spectralNorm_nonneg _) (norm_nonneg _) hM0
      dQ₂ hu' hQ₁' hG' using 1; ring)
  have hsplit : kronQuadForm Z k u Q₁ G Q₂ - kronQuadForm Z k u' Q₁' G' Q₂' =
      kronQuadForm Z k (u - u') Q₁ G Q₂ + kronQuadForm Z k u' (Q₁ - Q₁') G Q₂ +
      kronQuadForm Z k u' Q₁' (G - G') Q₂ + kronQuadForm Z k u' Q₁' G' (Q₂ - Q₂') := by
    dsimp only [kronQuadForm]
    rw [show (Matrix.of fun j₁ j₂ ↦ (G - G').ofLp (j₁, j₂)) =
      (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) -
        (Matrix.of fun j₁ j₂ ↦ G'.ofLp (j₁, j₂)) by ext; simp]
    simp only [PiLp.sub_apply, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
  rw [show kronQuadForm Z k u Q₁ G Q₂ = kronQuadForm Z k u' Q₁' G' Q₂' +
      (kronQuadForm Z k u Q₁ G Q₂ - kronQuadForm Z k u' Q₁' G' Q₂') by ring, hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma exists_unitBall_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : Finset E, (N : Set E) ⊆ Metric.closedBall 0 1 ∧
      Metric.IsCover (1 / 8 : ℝ≥0) (Metric.closedBall (0 : E) 1) N ∧
      N.Nonempty ∧ (N.card : ℝ) ≤ (17 : ℝ) ^ Module.finrank ℝ E := by
  obtain ⟨N, hsub, hcov, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := E) (x := 0) (r := 1) (by norm_num : (1 / 8 : ℝ≥0) ≠ 0) subset_rfl
  rw [show (1 + 2 * ((1 : ℝ≥0) : ℝ) / ((1 / 8 : ℝ≥0) : ℝ)) = 17 by norm_num] at hcard
  exact ⟨N, hsub, hcov, let ⟨y, hy, _⟩ := hcov (Metric.mem_closedBall_self zero_le_one); ⟨y, hy⟩,
    hcard⟩

private lemma exists_matrixUnitBall_net (m n : ℕ) :
    ∃ N : Finset (Matrix (Fin m) (Fin n) ℝ),
      (∀ Q ∈ N, spectralNorm Q ≤ 1) ∧
      (∀ Q : Matrix (Fin m) (Fin n) ℝ, spectralNorm Q ≤ 1 →
        ∃ Q' ∈ N, spectralNorm (Q - Q') ≤ 1 / 8) ∧
      N.Nonempty ∧ (N.card : ℝ) ≤ (17 : ℝ) ^ (m * n) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨N, hsub, hcov, hne, hcard⟩ := exists_unitBall_net (Matrix (Fin m) (Fin n) ℝ)
  have hdim : Module.finrank ℝ (Matrix (Fin m) (Fin n) ℝ) = m * n := by
    change Module.finrank ℝ (Fin m → Fin n → ℝ) = m * n
    rw [Module.finrank_pi_fintype]; simp [Module.finrank_fintype_fun_eq_card]
  refine ⟨N, fun Q hQ ↦ ?_, fun Q hQ ↦ ?_, hne, hdim ▸ hcard⟩
  · rw [spectralNorm_eq_l2OpNorm]; exact mem_closedBall_zero_iff.mp (hsub hQ)
  · obtain ⟨Q', hQ'N, hQ'd⟩ :=
      hcov (mem_closedBall_zero_iff.mpr (by rwa [← spectralNorm_eq_l2OpNorm]))
    exact ⟨Q', hQ'N, by
      rw [spectralNorm_eq_l2OpNorm]; exact (norm_sub_le_of_edist_le hQ'd).trans_eq (by norm_num)⟩

private structure KronNetPoint (p : Fin 3 → ℕ) (k : Fin 3) (s₁ s₂ : ℕ) where
  u : EuclideanSpace ℝ (Fin (p k))
  Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ
  G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)
  Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ

private lemma exists_net_cover_kronUnitBall (p : Fin 3 → ℕ) (k : Fin 3) (s₁ s₂ : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (pts : ι → KronNetPoint p k s₁ s₂),
      (∀ q, ‖(pts q).u‖ ≤ 1 ∧ spectralNorm (pts q).Q₁ ≤ 1 ∧
        ‖(pts q).G‖ ≤ 1 ∧ spectralNorm (pts q).Q₂ ≤ 1) ∧
      (Fintype.card ι : ℝ) ≤
        (17 : ℝ) ^ (p k + p (k + 1) * s₁ + s₁ * s₂ + p (k + 2) * s₂) ∧
      ∀ Z : ((j : Fin 3) → Fin (p j)) → ℝ,
        kronUnitBallSup Z k s₁ s₂ ≤
          2 * (Finset.univ.sup' Finset.univ_nonempty fun q : ι ↦
            |kronQuadForm Z k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|) := by
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_ne, hN₀_card⟩ :=
    exists_unitBall_net (EuclideanSpace ℝ (Fin (p k)))
  obtain ⟨N₁, hN₁_norm, hN₁_cov, hN₁_ne, hN₁_card⟩ := exists_matrixUnitBall_net (p (k + 1)) s₁
  obtain ⟨NG, hNG_sub, hNG_cov, hNG_ne, hNG_card⟩ :=
    exists_unitBall_net (EuclideanSpace ℝ (Fin s₁ × Fin s₂))
  obtain ⟨N₂, hN₂_norm, hN₂_cov, hN₂_ne, hN₂_card⟩ := exists_matrixUnitBall_net (p (k + 2)) s₂
  let ι := N₀ × N₁ × NG × N₂
  have hne : Nonempty ι := ⟨⟨⟨_, hN₀_ne.choose_spec⟩, ⟨_, hN₁_ne.choose_spec⟩,
    ⟨_, hNG_ne.choose_spec⟩, ⟨_, hN₂_ne.choose_spec⟩⟩⟩
  let pts : ι → KronNetPoint p k s₁ s₂ := fun q ↦
    { u := q.1.1, Q₁ := q.2.1.1, G := q.2.2.1.1, Q₂ := q.2.2.2.1 }
  refine ⟨ι, inferInstance, hne, pts, fun q ↦
    ⟨mem_closedBall_zero_iff.mp (hN₀_sub q.1.2), hN₁_norm _ q.2.1.2,
      mem_closedBall_zero_iff.mp (hNG_sub q.2.2.1.2), hN₂_norm _ q.2.2.2.2⟩, ?_, ?_⟩
  · rw [finrank_euclideanSpace_fin] at hN₀_card
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hNG_card
    calc (Fintype.card ι : ℝ)
        = (N₀.card : ℝ) * (N₁.card : ℝ) * (NG.card : ℝ) * (N₂.card : ℝ) := by
            simp only [ι, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]; ring
      _ ≤ (17 : ℝ) ^ (p k + p (k + 1) * s₁ + s₁ * s₂ + p (k + 2) * s₂) := by
            simp only [pow_add]; gcongr
  · intro Z
    set M : ℝ := kronUnitBallSup Z k s₁ s₂
    let fnet : ι → ℝ := fun q ↦ |kronQuadForm Z k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|
    have hle : M ≤ Finset.univ.sup' Finset.univ_nonempty fnet + (1 / 2) * M := by
      refine csSup_le ⟨0, ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp,
        by simp [kronQuadForm]⟩⟩ fun x ⟨u, Q₁, G, Q₂, hu, hQ₁, hG, hQ₂, hx⟩ ↦ ?_
      subst hx
      obtain ⟨u', hu'N, hu'd⟩ := hN₀_cov (mem_closedBall_zero_iff.mpr hu)
      obtain ⟨Q₁', hQ₁'N, hdQ₁⟩ := hN₁_cov Q₁ hQ₁
      obtain ⟨G', hG'N, hG'd⟩ := hNG_cov (mem_closedBall_zero_iff.mpr hG)
      obtain ⟨Q₂', hQ₂'N, hdQ₂⟩ := hN₂_cov Q₂ hQ₂
      have h18 : (((1 / 8 : ℝ≥0) : ℝ)) = 1 / 8 := by norm_num
      let q₀ : ι := ⟨⟨u', hu'N⟩, ⟨Q₁', hQ₁'N⟩, ⟨G', hG'N⟩, ⟨Q₂', hQ₂'N⟩⟩
      exact (kronQuadForm_net_step Z k s₁ s₂ hQ₁ hG hQ₂
        (mem_closedBall_zero_iff.mp (hN₀_sub hu'N)) (hN₁_norm _ hQ₁'N)
        (mem_closedBall_zero_iff.mp (hNG_sub hG'N))
        ((norm_sub_le_of_edist_le hu'd).trans_eq h18) hdQ₁
        ((norm_sub_le_of_edist_le hG'd).trans_eq h18) hdQ₂).trans
        (add_le_add (Finset.le_sup' fnet (Finset.mem_univ q₀)) le_rfl)
    linarith

end KroneckerProjectionSup

end Matrix

/-! ### 3. Subgaussian and $\psi_2$-Orlicz Concentration Bounds -/

namespace ProbabilityTheory

section SubgaussianConcentration

private def tensorIdxMap {p : Fin 3 → ℕ} (k : Fin 3)
    (t : Fin (p k) × Fin (p (k + 1)) × Fin (p (k + 2)))
    (l : Fin 3) : Fin (p l) :=
  if h : l = k then h ▸ t.1 else Matrix.pairModeIdx k t.2.1 t.2.2 ⟨l, h⟩

private lemma tensorIdxMap_injective {p : Fin 3 → ℕ} (k : Fin 3) :
    Function.Injective (tensorIdxMap (p := p) k) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have hk := congrFun h k
  have hnext := congrFun h (k + 1)
  have hprev := congrFun h (k + 2)
  simp only [tensorIdxMap, Matrix.pairModeIdx, ↓reduceDIte,
    dite_eq_right_of_eq_false (eq_false (Matrix.cyclicNext_ne k)),
    dite_eq_right_of_eq_false (eq_false (Matrix.cyclicPrev_ne k)),
    dite_eq_right_of_eq_false (eq_false (Matrix.cyclicNext_ne_prev k).symm)] at hk hnext hprev
  exact Prod.ext hk (Prod.ext (Fin.cast_injective _ hnext) (Fin.cast_injective _ hprev))

private lemma kronQuadForm_eq_sum {p : Fin 3 → ℕ} (Z : ((j : Fin 3) → Fin (p j)) → ℝ)
    (k : Fin 3) {s₁ s₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin (p k))) (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
    (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)) (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ) :
    Matrix.kronQuadForm Z k u Q₁ G Q₂ =
      ∑ t : Fin (p k) × Fin (p (k + 1)) × Fin (p (k + 2)),
        (u.ofLp t.1 *
          (Q₁ * (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) * Q₂ᵀ) t.2.1 t.2.2) *
          Z (tensorIdxMap k t) := by
  rw [Matrix.kronQuadForm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hidx : (fun j ↦ if h : j = k then h ▸ a else Matrix.pairModeIdx k b₁ b₂ ⟨j, h⟩) =
      tensorIdxMap k (a, b₁, b₂) := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp [tensorIdxMap]
    · dsimp only [tensorIdxMap]
  rw [Matrix.modeUnfold_apply, hidx]; ring

private lemma measureReal_ge_le_of_hasSubgaussianMGF_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (h : HasSubgaussianMGF X c₁ μ) (hc : c₁ ≤ c₂) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ X ω} ≤ Real.exp (-ε ^ 2 / (2 * (c₂ : ℝ))) := by
  rcases eq_or_ne c₁ 0 with rfl | hc₁
  · have hsub : {ω | ε ≤ X ω} ⊆ {ω | X ω ≠ 0} := fun ω hω h0 ↦ by
      simp only [Set.mem_ofPred_eq] at hω; linarith
    rw [measureReal_def, measure_mono_null hsub
      (ae_iff.mp h.ae_eq_zero_of_hasSubgaussianMGF_zero), ENNReal.toReal_zero]
    exact Real.exp_nonneg _
  · have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc₁)
    have hc₂_ge : (c₁ : ℝ) ≤ (c₂ : ℝ) := NNReal.coe_le_coe.mpr hc
    refine (h.measure_ge_le hε.le).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)

private lemma hasSubgaussianMGF_kronQuadForm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {p : Fin 3 → ℕ} (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) {K : ℝ≥0}
    (hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun ω ↦ Z ω idx) (K ^ 2) μ)
    (k : Fin 3) {s₁ s₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin (p k))) (Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ)
    (G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)) (Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ) :
    HasSubgaussianMGF (fun ω ↦ Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂)
      (∑ q : Fin (p k) × Fin (p (k + 1)) × Fin (p (k + 2)),
        ‖u.ofLp q.1 * (Q₁ * (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) * Q₂ᵀ) q.2.1 q.2.2‖₊ ^ 2 *
          K ^ 2) μ := by
  let W := Q₁ * (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) * Q₂ᵀ
  let w : Fin (p k) × Fin (p (k + 1)) × Fin (p (k + 2)) → ℝ := fun q ↦ u.ofLp q.1 * W q.2.1 q.2.2
  have hindep_w : iIndepFun (fun q ω ↦ w q * Z ω (tensorIdxMap k q)) μ :=
    (hindep.precomp (tensorIdxMap_injective k)).comp
      (fun q x ↦ w q * x) fun q ↦ measurable_const.mul measurable_id
  rw [show (fun ω ↦ Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂) =
      fun ω ↦ ∑ q, w q * Z ω (tensorIdxMap k q) from
    funext fun ω ↦ kronQuadForm_eq_sum (Z ω) k u Q₁ G Q₂]
  refine HasSubgaussianMGF.sum_of_iIndepFun hindep_w fun q _ ↦ ?_
  have hceq : NNReal.mk (w q ^ 2) (sq_nonneg (w q)) = ‖w q‖₊ ^ 2 :=
    NNReal.eq (by rw [NNReal.coe_mk, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs])
  exact hceq ▸ (hsub (tensorIdxMap k q)).const_mul (w q)

private lemma measureReal_abs_kronQuadForm_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 3 → ℕ} (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) {K : ℝ≥0}
    (hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun ω ↦ Z ω idx) (K ^ 2) μ)
    (k : Fin 3) {s₁ s₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin (p k))} {Q₁ : Matrix (Fin (p (k + 1))) (Fin s₁) ℝ}
    {G : EuclideanSpace ℝ (Fin s₁ × Fin s₂)} {Q₂ : Matrix (Fin (p (k + 2))) (Fin s₂) ℝ}
    (hu : ‖u‖ ≤ 1) (hQ₁ : Matrix.spectralNorm Q₁ ≤ 1)
    (hG : ‖G‖ ≤ 1) (hQ₂ : Matrix.spectralNorm Q₂ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((K : ℝ) ^ 2))) := by
  let W := Q₁ * (Matrix.of fun j₁ j₂ ↦ G.ofLp (j₁, j₂)) * Q₂ᵀ
  let c : Fin (p k) × Fin (p (k + 1)) × Fin (p (k + 2)) → ℝ≥0 :=
    fun q ↦ ‖u.ofLp q.1 * W q.2.1 q.2.2‖₊ ^ 2 * K ^ 2
  have hsub_pos := hasSubgaussianMGF_kronQuadForm Z hindep hsub k u Q₁ G Q₂
  have hsub_neg : HasSubgaussianMGF
      (fun ω ↦ -Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂) (∑ q, c q) μ := by
    rw [show (fun ω ↦ -Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂) =
        fun ω ↦ Matrix.kronQuadForm (Z ω) k (-u) Q₁ G Q₂ from
      funext fun ω ↦ by simpa using (Matrix.kronQuadForm_smul (Z ω) k (-1) 1 1 1 u Q₁ G Q₂).symm,
      ← Finset.sum_congr rfl fun q _ ↦ (by simp [c, PiLp.neg_apply, neg_mul] :
        ‖(-u).ofLp q.1 * W q.2.1 q.2.2‖₊ ^ 2 * K ^ 2 = c q)]
    exact hasSubgaussianMGF_kronQuadForm Z hindep hsub k (-u) Q₁ G Q₂
  have hsum_c : ∑ q, c q ≤ K ^ 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_pow]
    have hcoe : ((∑ q, c q : ℝ≥0) : ℝ) = (∑ a : Fin (p k), u.ofLp a ^ 2) *
        (∑ b₁ : Fin (p (k + 1)), ∑ b₂ : Fin (p (k + 2)), W b₁ b₂ ^ 2) * (K : ℝ) ^ 2 := by
      simp only [c, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
        Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_mul, Fintype.sum_prod_type]; congr 1
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
    have hu_sq : ∑ a : Fin (p k), u.ofLp a ^ 2 ≤ 1 := by
      rw [show ∑ a : Fin (p k), u.ofLp a ^ 2 = ‖u‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
      nlinarith [norm_nonneg u]
    rw [hcoe]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hu_sq
      (Matrix.sum_sq_mul_mul_transpose_le_one hQ₁ hG hQ₂)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one)
      (sq_nonneg _)).trans_eq (by ring)
  have hp1 := measureReal_ge_le_of_hasSubgaussianMGF_le hsub_pos hsum_c ht
  have hp2 := measureReal_ge_le_of_hasSubgaussianMGF_le hsub_neg hsum_c ht
  have hmono : μ.real {ω | t ≤ |Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂|} ≤
      μ.real {ω | t ≤ Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂} +
        μ.real {ω | t ≤ -Matrix.kronQuadForm (Z ω) k u Q₁ G Q₂} :=
    (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢; exact le_abs.mp hω).trans
      (measureReal_union_le _ _)
  rw [NNReal.coe_pow] at hp1 hp2; linarith

private lemma six_mul_seventeen_pow_mul_exp_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    6 * (17 : ℝ) ^ (7 * n) * Real.exp (-32 * (n : ℝ)) ≤ Real.exp (-(m : ℝ)) := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h17 : (17 : ℝ) ≤ Real.exp 3 := (by norm_num : (17 : ℝ) ≤ 2.7 ^ 3).trans
    ((pow_le_pow_left₀ (by norm_num) hexp1.le 3).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
  have h6 : (6 : ℝ) ≤ Real.exp 2 := (by norm_num : (6 : ℝ) ≤ 2.7 ^ 2).trans
    ((pow_le_pow_left₀ (by norm_num) hexp1.le 2).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
  have hpow17 : (17 : ℝ) ^ (7 * n) ≤ Real.exp (21 * (n : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) h17 _).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  calc 6 * (17 : ℝ) ^ (7 * n) * Real.exp (-32 * (n : ℝ))
      ≤ Real.exp 2 * Real.exp (21 * (n : ℝ)) * Real.exp (-32 * (n : ℝ)) := by gcongr
    _ = Real.exp (2 + 21 * (n : ℝ) + -32 * (n : ℝ)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith)

private lemma measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : ι → Set Ω) :
    μ.real (⋃ i : ι, f i) ≤ ∑ i : ι, μ.real (f i) :=
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ @measure_ne_top Ω _ μ _ (f i))
    (by simpa only [Finset.mem_univ, Set.iUnion_true] using
      measure_biUnion_finset_le (μ := μ) Finset.univ f)).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ @measure_ne_top Ω _ μ _ (f i))

private lemma rank_zero_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hM : M.rank = 0) :
    M = 0 := by
  have hbot : LinearMap.range M.toEuclideanLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hM)
  ext i j
  have hmem : M.toEuclideanLin (EuclideanSpace.single j 1) ∈ (⊥ : Submodule ℝ _) :=
    hbot ▸ LinearMap.mem_range_self _ _
  rw [Submodule.mem_bot] at hmem
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hmem
  change (∑ x : Fin n, M i x * Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) x) = 0 at hcoord
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hcoord
  exact hcoord

private lemma kron_eq_zero_of_factor_zero {p : Fin 3 → ℕ} (k : Fin 3)
    (P₁ : Matrix (Fin (p (k + 1))) (Fin (p (k + 1))) ℝ)
    (P₂ : Matrix (Fin (p (k + 2))) (Fin (p (k + 2))) ℝ) (h0 : P₁ = 0 ∨ P₂ = 0) :
    (Matrix.of fun rest₁ rest₂ ↦
      ∏ j : {j : Fin 3 // j ≠ k}, Matrix.modePairProj P₁ P₂ j (rest₁ j) (rest₂ j) :
      Matrix ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1))
        ((j : {j : Fin 3 // j ≠ k}) → Fin (p j.1)) ℝ) = 0 := by
  ext rest₁ rest₂; rw [Matrix.of_apply, Matrix.zero_apply]
  rcases h0 with rfl | rfl
  · exact Finset.prod_eq_zero (Finset.mem_univ ⟨k + 1, Matrix.cyclicNext_ne k⟩)
      (by rw [Matrix.modePairProj_next, Matrix.zero_apply])
  · exact Finset.prod_eq_zero (Finset.mem_univ ⟨k + 2, Matrix.cyclicPrev_ne k⟩)
      (by rw [Matrix.modePairProj_prev, Matrix.zero_apply])

private lemma tensorKronProjNormSup_eq_zero_of_degenerate {p r : Fin 3 → ℕ}
    (Z : ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3)
    (hdeg : Finset.univ.sup' Finset.univ_nonempty r = 0 ∨
      p k = 0 ∨ p (k + 1) = 0 ∨ p (k + 2) = 0) :
    Matrix.tensorKronProjNormSup Z r k = 0 := by
  refine le_antisymm ?_ (Matrix.tensorKronProjNormSup_nonneg Z r k)
  rw [Matrix.tensorKronProjNormSup_def]
  refine csSup_le ⟨0, Matrix.zero_mem_tensorKronProjNormSet Z r k⟩ fun x hx ↦ ?_
  rcases (Matrix.mem_tensorKronProjNormSet Z r k x).mp hx with ⟨P₁, P₂, _, _, hP₁r, _, _, _, rfl⟩
  rcases hdeg with hr0 | hpk0 | hp10 | hp20
  · have hr1 := Nat.eq_zero_of_le_zero ((Finset.le_sup' r (Finset.mem_univ (k + 1))).trans_eq hr0)
    rw [kron_eq_zero_of_factor_zero k P₁ P₂ (Or.inl (rank_zero_eq_zero P₁ (by omega))),
      Matrix.mul_zero, Matrix.spectralNorm_zero]
  · rw [show Matrix.modeUnfold k Z = 0 from by ext i rest; exact Fin.elim0 (hpk0 ▸ i),
      Matrix.zero_mul, Matrix.spectralNorm_zero]
  · rw [kron_eq_zero_of_factor_zero k P₁ P₂
      (Or.inl (by ext i j; exact Fin.elim0 (hp10 ▸ i))), Matrix.mul_zero, Matrix.spectralNorm_zero]
  · rw [kron_eq_zero_of_factor_zero k P₁ P₂
      (Or.inr (by ext i j; exact Fin.elim0 (hp20 ▸ i))), Matrix.mul_zero, Matrix.spectralNorm_zero]

private lemma measureReal_tensorKronProjNormSup_pos_eq_zero_of_ae_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p r : Fin 3 → ℕ}
    (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) (k : Fin 3)
    (hae : ∀ idx, (fun ω ↦ Z ω idx) =ᵐ[μ] 0) :
    μ.real {ω | 0 < Matrix.tensorKronProjNormSup (Z ω) r k} = 0 := by
  have hsub : {ω | 0 < Matrix.tensorKronProjNormSup (Z ω) r k} ⊆ ⋃ idx, {ω | Z ω idx ≠ 0} := by
    intro ω hω; by_contra hmem
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hmem
    simp [show Z ω = 0 from funext hmem] at hω
  rw [measureReal_def, measure_mono_null hsub
    (measure_iUnion_null fun idx ↦ ae_iff.mp (hae idx)), ENNReal.toReal_zero]

private lemma measureReal_tensorKronProjNormSup_gt_le_net {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p r : Fin 3 → ℕ} (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) {K : ℝ≥0}
    (hK : 0 < (K : ℝ)) (hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun ω ↦ Z ω idx) (K ^ 2) μ)
    (k : Fin 3) (hrMax : 1 ≤ Finset.univ.sup' Finset.univ_nonempty r) :
    let pMax := Finset.univ.sup' Finset.univ_nonempty p
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    μ.real {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} ≤
      (17 : ℝ) ^ (7 * (pMax * rMax)) * (2 * Real.exp (-32 * ((pMax * rMax : ℕ) : ℝ))) := by
  intro pMax rMax
  let s₁ : ℕ := min (2 * r (k + 1)) (p (k + 1))
  let s₂ : ℕ := min (2 * r (k + 2)) (p (k + 2))
  obtain ⟨ι, _, _, pts, hpts_norm, hcard_le, hnet_sup⟩ :=
    Matrix.exists_net_cover_kronUnitBall p k s₁ s₂
  by_cases hpdeg : p k = 0 ∨ p (k + 1) = 0 ∨ p (k + 2) = 0
  · rw [show {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [tensorKronProjNormSup_eq_zero_of_degenerate (Z ω) k (Or.inr hpdeg)]; positivity,
      measureReal_empty]; positivity
  · push Not at hpdeg
    let thresh : ℝ := 8 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ))
    have hpMax_pos : 1 ≤ pMax :=
      (Nat.pos_of_ne_zero hpdeg.1).trans_le (Finset.le_sup' p (Finset.mem_univ k))
    have hthresh_pos : 0 < thresh :=
      mul_pos (mul_pos (by norm_num) hK) (Real.sqrt_pos.mpr (by positivity))
    have hsub_union : {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} ⊆
        ⋃ q : ι, {ω | thresh ≤
          |Matrix.kronQuadForm (Z ω) k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω
      have h1 := Matrix.tensorKronProjNormSup_le_kronUnitBallSup (Z ω) r k
      have h2 := hnet_sup (Z ω)
      obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun q : ι ↦ |Matrix.kronQuadForm (Z ω) k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|)
      rw [hq₀] at h2; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨q₀, by linarith⟩
    have hpt : ∀ q : ι,
        μ.real {ω | thresh ≤
          |Matrix.kronQuadForm (Z ω) k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|} ≤
          2 * Real.exp (-32 * ((pMax * rMax : ℕ) : ℝ)) := fun q ↦ by
      rcases hpts_norm q with ⟨hu, hQ₁, hG, hQ₂⟩
      refine (measureReal_abs_kronQuadForm_ge_le Z hindep hsub k hu hQ₁ hG hQ₂
        hthresh_pos).trans_eq ?_
      congr 2; have hKne : (K : ℝ) ≠ 0 := hK.ne'
      dsimp [thresh]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast; field_simp [hKne]; ring
    have hdim_le : p k + p (k + 1) * s₁ + s₁ * s₂ + p (k + 2) * s₂ ≤ 7 * (pMax * rMax) := by
      have hp1 := Finset.le_sup' p (Finset.mem_univ (k + 1))
      have hp2 := Finset.le_sup' p (Finset.mem_univ (k + 2))
      have hs1p : s₁ ≤ pMax := (min_le_right _ _).trans hp1
      have hs1r : s₁ ≤ 2 * rMax :=
        (min_le_left _ _).trans (Nat.mul_le_mul_left 2 (Finset.le_sup' r (Finset.mem_univ _)))
      have hs2r : s₂ ≤ 2 * rMax :=
        (min_le_left _ _).trans (Nat.mul_le_mul_left 2 (Finset.le_sup' r (Finset.mem_univ _)))
      calc p k + p (k + 1) * s₁ + s₁ * s₂ + p (k + 2) * s₂
          ≤ pMax * rMax + pMax * (2 * rMax) + pMax * (2 * rMax) + pMax * (2 * rMax) := by
            gcongr; exact (Finset.le_sup' p (Finset.mem_univ k)).trans
              (Nat.le_mul_of_pos_right pMax hrMax)
        _ = 7 * (pMax * rMax) := by ring
    calc μ.real {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
            Matrix.tensorKronProjNormSup (Z ω) r k}
        ≤ μ.real (⋃ q : ι, {ω | thresh ≤
            |Matrix.kronQuadForm (Z ω) k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|}) :=
          measureReal_mono hsub_union
      _ ≤ ∑ q : ι, μ.real {ω | thresh ≤
            |Matrix.kronQuadForm (Z ω) k (pts q).u (pts q).Q₁ (pts q).G (pts q).Q₂|} :=
          measureReal_iUnion_fintype_le μ _
      _ ≤ (Fintype.card ι : ℝ) * (2 * Real.exp (-32 * ((pMax * rMax : ℕ) : ℝ))) :=
          (Finset.sum_le_sum fun q _ ↦ hpt q).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (17 : ℝ) ^ (7 * (pMax * rMax)) * (2 * Real.exp (-32 * ((pMax * rMax : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (hcard_le.trans (pow_le_pow_right₀ (by norm_num) hdim_le))
            (by positivity)

/-- **Single-mode subgaussian tensor operator-norm concentration**: for an order-3 random tensor
`Z` with mutually independent entries having subgaussian MGF parameter `K ^ 2`, the mode-`k`
rank-constrained Kronecker projection norm exceeds `16 * K * √(pMax * rMax)` with probability at
most `exp (-pMax)`. -/
theorem measureReal_tensorKronProjNormSup_gt_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p r : Fin 3 → ℕ} (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) {K : ℝ≥0}
    (hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun ω ↦ Z ω idx) (K ^ 2) μ) (k : Fin 3) :
    μ.real {ω | 16 * (K : ℝ) *
        Real.sqrt (((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ) *
          ((Finset.univ.sup' Finset.univ_nonempty r : ℕ) : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} ≤
      Real.exp (-((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ)) := by
  set pMax : ℕ := Finset.univ.sup' Finset.univ_nonempty p
  set rMax : ℕ := Finset.univ.sup' Finset.univ_nonempty r
  by_cases hdeg : rMax = 0 ∨ p k = 0 ∨ p (k + 1) = 0 ∨ p (k + 2) = 0
  · rw [show {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [tensorKronProjNormSup_eq_zero_of_degenerate (Z ω) k hdeg]; positivity,
      measureReal_empty]; exact Real.exp_nonneg _
  · push Not at hdeg
    rcases hdeg with ⟨hrMax0, hpk0, _, _⟩
    have hrMax_pos : 1 ≤ rMax := Nat.pos_of_ne_zero hrMax0
    have hpMax_pos : 1 ≤ pMax :=
      (Nat.pos_of_ne_zero hpk0).trans_le (Finset.le_sup' p (Finset.mem_univ k))
    rcases eq_or_ne K 0 with rfl | hK0
    · have h0 := measureReal_tensorKronProjNormSup_pos_eq_zero_of_ae_zero (r := r) Z k fun idx ↦
        (by simpa using hsub idx :
          HasSubgaussianMGF (fun ω ↦ Z ω idx) 0 μ).ae_eq_zero_of_hasSubgaussianMGF_zero
      simp only [NNReal.coe_zero, mul_zero, zero_mul, h0]; exact Real.exp_nonneg _
    · have hK_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
      have hnet := measureReal_tensorKronProjNormSup_gt_le_net Z hK_pos hindep hsub k hrMax_pos
      have hnn : 0 ≤ (17 : ℝ) ^ (7 * (pMax * rMax)) *
          Real.exp (-32 * ((pMax * rMax : ℕ) : ℝ)) := by positivity
      exact (hnet.trans (by linarith)).trans
        (six_mul_seventeen_pow_mul_exp_le hpMax_pos (Nat.le_mul_of_pos_right pMax hrMax_pos))

private lemma hasPsi2SqExp_of_memOrliczPsi_two_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hmeas : Measurable X) (hmem : MemOrliczPsi 2 X μ)
    (hnorm : psiOrliczNorm 2 X μ ≤ σ) : SubgaussianInterop.HasPsi2SqExp X σ μ := by
  rw [SubgaussianInterop.hasPsi2SqExp_iff]
  refine ⟨hσ, hmeas.aestronglyMeasurable, fun hσ0 ↦ ?_, fun hσpos ↦ ?_⟩
  · subst hσ0
    exact (eOrliczPsiNorm_eq_zero_iff zero_lt_two hmeas.aestronglyMeasurable).mp (by
      rw [← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def,
        le_antisymm hnorm (psiOrliczNorm_nonneg 2 X μ), ENNReal.ofReal_zero])
  · let c : ℝ≥0 := ⟨σ, hσpos.le⟩
    have hc_pos : (0 : ℝ≥0) < c := NNReal.coe_pos.mp hσpos
    have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / σ)) ∂μ ≤ 1 :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_two hmeas.aestronglyMeasurable hc_pos).mp (by
        rw [← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hnorm)
    let f : Ω → ℝ := fun ω ↦ Real.exp (X ω ^ 2 / σ ^ 2) - 1
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hmod' : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ 1 := by
      simpa only [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs] using hmod
    have hf_int : Integrable f μ :=
      ⟨(((hmeas.pow_const 2).div_const (σ ^ 2)).exp.sub measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr (hmod'.trans_lt ENNReal.one_lt_top)⟩
    refine ⟨by convert hf_int.add (integrable_const (1 : ℝ)) using 1; ext ω; simp [f], ?_⟩
    have h1 : ∫ ω, f ω ∂μ ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      ((ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)).symm ▸
        ENNReal.ofReal_one ▸ hmod')
    have hadd := integral_add hf_int (integrable_const (1 : ℝ))
    simp only [f, sub_add_cancel, integral_const, probReal_univ, one_smul] at hadd; linarith

private lemma hasSubgaussianMGF_of_memOrliczPsi_two_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hmeas : Measurable X) (hmean : ∫ ω, X ω ∂μ = 0)
    (hmem : MemOrliczPsi 2 X μ) (hnorm : psiOrliczNorm 2 X μ ≤ σ) :
    HasSubgaussianMGF X (NNReal.mk (8 * Real.sqrt 2 * σ) (by positivity) ^ 2) μ := by
  have hsg := SubgaussianInterop.hasSubgaussianMGF_of_centered_psi2SqExp
    (hasPsi2SqExp_of_memOrliczPsi_two_le hσ hmeas hmem hnorm) hmean
  exact (NNReal.eq (by
    rw [NNReal.coe_mk, NNReal.coe_pow, NNReal.coe_mk, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]; ring) : NNReal.mk (128 * σ ^ 2) (by positivity) =
      NNReal.mk (8 * Real.sqrt 2 * σ) (by positivity) ^ 2) ▸ hsg

/-- **Simultaneous 3-mode $\psi_2$-Orlicz tensor operator-norm concentration**: for an order-3
random tensor `Z` with mutually independent mean-zero entries satisfying `MemOrliczPsi 2` and
`psiOrliczNorm 2 ≤ σ`, the maximum over all three modes `k : Fin 3` of
`Matrix.tensorKronProjNormSup (Z ω) r k` exceeds `128 * √2 * σ * √(pMax * rMax)` with probability
at most `exp (-pMax)`. -/
theorem measureReal_forall_tensorKronProjNormSup_gt_le_of_memOrliczPsi
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p r : Fin 3 → ℕ} (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hmeas : ∀ idx, Measurable fun ω ↦ Z ω idx)
    (hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ) (hmean : ∀ idx, ∫ ω, Z ω idx ∂μ = 0)
    (hpsi : ∀ idx, MemOrliczPsi 2 (fun ω ↦ Z ω idx) μ ∧
      psiOrliczNorm 2 (fun ω ↦ Z ω idx) μ ≤ σ) :
    μ.real {ω | ∃ k : Fin 3, 128 * Real.sqrt 2 * σ *
        Real.sqrt (((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ) *
          ((Finset.univ.sup' Finset.univ_nonempty r : ℕ) : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} ≤
      Real.exp (-((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ)) := by
  set pMax : ℕ := Finset.univ.sup' Finset.univ_nonempty p
  set rMax : ℕ := Finset.univ.sup' Finset.univ_nonempty r
  by_cases hdeg : rMax = 0 ∨ pMax = 0
  · rw [show {ω | ∃ k : Fin 3, 128 * Real.sqrt 2 * σ * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro k; rw [tensorKronProjNormSup_eq_zero_of_degenerate (Z ω) k (hdeg.imp_right fun hp0 ↦
        Or.inl (Nat.eq_zero_of_le_zero ((Finset.le_sup' p (Finset.mem_univ k)).trans_eq hp0)))]
      positivity, measureReal_empty]; exact Real.exp_nonneg _
  · push Not at hdeg
    have hrMax_pos : 1 ≤ rMax := Nat.pos_of_ne_zero hdeg.1
    have hpMax_pos : 1 ≤ pMax := Nat.pos_of_ne_zero hdeg.2
    rcases eq_or_ne σ 0 with rfl | hσ0
    · have hae : ∀ idx, (fun ω ↦ Z ω idx) =ᵐ[μ] 0 := fun idx ↦
        ((SubgaussianInterop.hasPsi2SqExp_iff.mp
          (hasPsi2SqExp_of_memOrliczPsi_two_le le_rfl (hmeas idx) (hpsi idx).1 (hpsi idx).2)).2.2.1
          rfl)
      have hsub_null : {ω | ∃ k : Fin 3, 128 * Real.sqrt 2 * 0 *
          Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) < Matrix.tensorKronProjNormSup (Z ω) r k} ⊆
          ⋃ k : Fin 3, {ω | 0 < Matrix.tensorKronProjNormSup (Z ω) r k} :=
        fun _ ⟨k, hk⟩ ↦ Set.mem_iUnion.mpr ⟨k, by simpa using hk⟩
      have h0 : μ.real (⋃ k : Fin 3, {ω | 0 < Matrix.tensorKronProjNormSup (Z ω) r k}) = 0 :=
        le_antisymm ((measureReal_iUnion_fintype_le μ _).trans_eq (Finset.sum_eq_zero fun k _ ↦
          measureReal_tensorKronProjNormSup_pos_eq_zero_of_ae_zero Z k hae)) measureReal_nonneg
      exact ((measureReal_mono hsub_null).trans_eq h0).trans (Real.exp_nonneg _)
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      let K : ℝ≥0 := NNReal.mk (8 * Real.sqrt 2 * σ) (by positivity)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by change 0 < 8 * Real.sqrt 2 * σ; positivity
      have hsub : ∀ idx, HasSubgaussianMGF (fun ω ↦ Z ω idx) (K ^ 2) μ := fun idx ↦
        hasSubgaussianMGF_of_memOrliczPsi_two_centered hσ (hmeas idx) (hmean idx)
          (hpsi idx).1 (hpsi idx).2
      have h16 : 16 * (K : ℝ) = 128 * Real.sqrt 2 * σ := by
        change 16 * (8 * Real.sqrt 2 * σ) = 128 * Real.sqrt 2 * σ; ring
      rw [show {ω | ∃ k : Fin 3, 128 * Real.sqrt 2 * σ * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
          Matrix.tensorKronProjNormSup (Z ω) r k} =
          ⋃ k : Fin 3, {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
            Matrix.tensorKronProjNormSup (Z ω) r k} by ext ω; simp [h16]]
      calc μ.real (⋃ k : Fin 3, {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
              Matrix.tensorKronProjNormSup (Z ω) r k})
          ≤ ∑ k : Fin 3, μ.real {ω | 16 * (K : ℝ) * Real.sqrt ((pMax : ℝ) * (rMax : ℝ)) <
              Matrix.tensorKronProjNormSup (Z ω) r k} := measureReal_iUnion_fintype_le μ _
        _ ≤ 6 * (17 : ℝ) ^ (7 * (pMax * rMax)) * Real.exp (-32 * ((pMax * rMax : ℕ) : ℝ)) :=
            (Finset.sum_le_sum fun k _ ↦
              measureReal_tensorKronProjNormSup_gt_le_net Z hK_pos hindep hsub k hrMax_pos).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
        _ ≤ Real.exp (-(pMax : ℝ)) :=
            six_mul_seventeen_pow_mul_exp_le hpMax_pos (Nat.le_mul_of_pos_right pMax hrMax_pos)

/-- **Single-mode $\psi_2$-Orlicz tensor operator-norm concentration**: for an order-3 random
tensor `Z` with mutually independent mean-zero entries satisfying `MemOrliczPsi 2` and
`psiOrliczNorm 2 ≤ σ`, the mode-`k` rank-constrained Kronecker projection norm exceeds
`128 * √2 * σ * √(pMax * rMax)` with probability at most `exp (-pMax)`. -/
theorem measureReal_tensorKronProjNormSup_gt_le_of_memOrliczPsi
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p r : Fin 3 → ℕ} (Z : Ω → ((j : Fin 3) → Fin (p j)) → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hmeas : ∀ idx, Measurable fun ω ↦ Z ω idx)
    (hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ) (hmean : ∀ idx, ∫ ω, Z ω idx ∂μ = 0)
    (hpsi : ∀ idx, MemOrliczPsi 2 (fun ω ↦ Z ω idx) μ ∧
      psiOrliczNorm 2 (fun ω ↦ Z ω idx) μ ≤ σ) (k : Fin 3) :
    μ.real {ω | 128 * Real.sqrt 2 * σ *
        Real.sqrt (((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ) *
          ((Finset.univ.sup' Finset.univ_nonempty r : ℕ) : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} ≤
      Real.exp (-((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ)) := by
  have hsub : {ω | 128 * Real.sqrt 2 * σ *
      Real.sqrt (((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ) *
        ((Finset.univ.sup' Finset.univ_nonempty r : ℕ) : ℝ)) <
      Matrix.tensorKronProjNormSup (Z ω) r k} ⊆
      {ω | ∃ k : Fin 3, 128 * Real.sqrt 2 * σ *
        Real.sqrt (((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ) *
          ((Finset.univ.sup' Finset.univ_nonempty r : ℕ) : ℝ)) <
        Matrix.tensorKronProjNormSup (Z ω) r k} := fun _ hω ↦ ⟨k, hω⟩
  exact (measureReal_mono hsub).trans
    (measureReal_forall_tensorKronProjNormSup_gt_le_of_memOrliczPsi
      (p := p) (r := r) Z hσ hmeas hindep hmean hpsi)

end SubgaussianConcentration

/-! ### 4. Positive and Negative Non-Degenerate Witnesses -/

section Witnesses

/-- Positive non-degenerate witness on `((j : Fin 3) → Fin 2) → Bool` under
`rademacherProductMeasure`: symmetric half-Rademacher entries `±1/2` are nontrivial (`¬ Z =ᵐ[μ] 0`),
satisfy all mean-zero, independence, and `ψ₂`-Orlicz hypotheses with `σ = 1` and `r = fun _ ↦ 1`,
and obey the simultaneous 3-mode operator-norm concentration bound `≤ exp (-2)`. -/
theorem exists_nontrivial_tensorKronProjNormSup_concentration :
    let J := (j : Fin 3) → Fin 2
    let Ω := J → Bool
    let μ : Measure Ω := rademacherProductMeasure J
    let p : Fin 3 → ℕ := fun _ ↦ 2
    let r : Fin 3 → ℕ := fun _ ↦ 1
    Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      ∃ Z : Ω → J → ℝ,
        ¬ Z =ᵐ[μ] 0 ∧
        (∀ idx, Measurable fun ω ↦ Z ω idx) ∧
        iIndepFun (fun idx ω ↦ Z ω idx) μ ∧
        (∀ idx, ∫ ω, Z ω idx ∂μ = 0) ∧
        (∀ idx, MemOrliczPsi 2 (fun ω ↦ Z ω idx) μ ∧
          psiOrliczNorm 2 (fun ω ↦ Z ω idx) μ ≤ 1) ∧
        μ.real {ω | ∃ k : Fin 3, 128 * Real.sqrt 2 * (1 : ℝ) *
            Real.sqrt (((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ) *
              ((Finset.univ.sup' Finset.univ_nonempty r : ℕ) : ℝ)) <
            Matrix.tensorKronProjNormSup (Z ω) r k} ≤
          Real.exp (-((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ)) := by
  intro J Ω μ p r
  have hprob : IsProbabilityMeasure μ := instIsProbabilityMeasureRademacherProductMeasure J
  let φ : Bool → ℝ := fun b ↦ if b then 1 / 2 else -(1 / 2)
  let Z : Ω → J → ℝ := fun ω idx ↦ φ (ω idx)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hmeas : ∀ idx, Measurable fun ω ↦ Z ω idx := fun idx ↦ hφ_meas.comp (measurable_pi_apply idx)
  have hindep : iIndepFun (fun idx ω ↦ Z ω idx) μ := by
    dsimp only [μ]; rw [rademacherProductMeasure_def]
    exact iIndepFun_pi fun _ ↦ hφ_meas.aemeasurable
  have hmean : ∀ idx, ∫ ω, Z ω idx ∂μ = 0 := fun idx ↦ by
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    have hint : ∫ ω : Ω, φ (ω idx) ∂Measure.pi (fun _ : J ↦ μ₀) = ∫ b, φ b ∂μ₀ := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : J ↦ μ₀) idx).map_eq]
      exact (integral_map (measurable_pi_apply idx).aemeasurable hφ_meas.aestronglyMeasurable).symm
    dsimp only [μ]; rw [rademacherProductMeasure_def]
    change ∫ ω : Ω, φ (ω idx) ∂Measure.pi (fun _ : J ↦ μ₀) = 0
    rw [hint, integral_bernoulliMeasure]; norm_num [φ]
  have hpsi : ∀ idx, MemOrliczPsi 2 (fun ω ↦ Z ω idx) μ ∧
      psiOrliczNorm 2 (fun ω ↦ Z ω idx) μ ≤ 1 := fun idx ↦ by
    have he1 : eOrliczPsiNorm 2 (fun ω ↦ Z ω idx) μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
      rw [eOrliczPsiNorm_le_coe_iff zero_lt_two (hmeas idx).aestronglyMeasurable zero_lt_one]
      refine (lintegral_mono fun ω ↦ ?_).trans_eq (lintegral_one.trans measure_univ)
      have habs : |Z ω idx| = 1 / 2 := by dsimp [Z, φ]; cases ω idx <;> norm_num
      rw [NNReal.coe_one, div_one, habs, psiOrlicz_def, Real.rpow_two]
      have hexp4 : Real.exp ((1 / 2 : ℝ) ^ 2) ≤ 2 := by
        by_contra! hlt
        have hpow := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : 4 ≠ 0)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith [Real.exp_one_lt_three]
      exact ENNReal.ofReal_le_one.mpr (by linarith)
    exact ⟨memOrliczPsi_iff_lt_top.mpr (he1.trans_lt (by simp)),
      by rw [psiOrliczNorm_def]; exact (ENNReal.toReal_mono (by simp) he1).trans_eq (by simp)⟩
  have hne0 : ¬ Z =ᵐ[μ] 0 := fun hae ↦ by
    have hfalse : ∀ᵐ _ω ∂μ, False := by
      filter_upwards [hae] with ω hω
      have h0 := congrFun hω (fun _ ↦ 0)
      dsimp [Z, φ] at h0; cases hval : ω (fun _ ↦ 0) <;> simp [hval] at h0
    simp [ae_iff] at hfalse
  exact ⟨inferInstance, hprob, Z, hne0, hmeas, hindep, hmean, hpsi,
    measureReal_forall_tensorKronProjNormSup_gt_le_of_memOrliczPsi
      Z zero_le_one hmeas hindep hmean hpsi⟩

/-- Negative witness: the deterministic constant tensor `Z₀ _ _ = 1` on `Fin 3 → Fin 2` fails
`HasSubgaussianMGF` for every variance proxy `c : ℝ≥0`. -/
theorem not_hasSubgaussianMGF_const_tensor_entry (c : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun (_ : ((j : Fin 3) → Fin 2) → Bool) ↦ (1 : ℝ)) c
      (rademacherProductMeasure ((j : Fin 3) → Fin 2)) := by
  intro hsub
  have _ : IsProbabilityMeasure (rademacherProductMeasure ((j : Fin 3) → Fin 2)) :=
    instIsProbabilityMeasureRademacherProductMeasure _
  have hmean := SubgaussianInterop.integral_eq_zero_of_hasSubgaussianMGF hsub
  simp at hmean

/-- Negative concentration witness: on `((j : Fin 3) → Fin 2) → Bool` under
`rademacherProductMeasure`, the deterministic unit-entry tensor `Z₀ _ _ = 1` fails the `ψ₂`-Orlicz
bound `psiOrliczNorm 2 ≤ 1` and violates the `K = 0` concentration bound. -/
theorem exists_const_tensor_violating_concentration :
    let J := (j : Fin 3) → Fin 2
    let Ω := J → Bool
    let μ : Measure Ω := rademacherProductMeasure J
    let p : Fin 3 → ℕ := fun _ ↦ 2
    let r : Fin 3 → ℕ := fun _ ↦ 1
    let Z₀ : Ω → J → ℝ := fun _ _ ↦ 1
    (∀ idx, 1 < psiOrliczNorm 2 (fun ω ↦ Z₀ ω idx) μ) ∧
      Real.exp (-((Finset.univ.sup' Finset.univ_nonempty p : ℕ) : ℝ)) <
        μ.real {ω | (0 : ℝ) < Matrix.tensorKronProjNormSup (Z₀ ω) r 0} := by
  intro J Ω μ p r Z₀
  have _ : IsProbabilityMeasure μ := instIsProbabilityMeasureRademacherProductMeasure J
  refine ⟨fun idx ↦ ?_, ?_⟩
  · rw [psiOrliczNorm_const zero_lt_two (1 : ℝ) μ, abs_one, one_div, ← Real.sqrt_eq_rpow]
    have hlog : Real.log 2 < 1 :=
      (Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)
    exact (one_lt_inv₀ (Real.sqrt_pos.mpr (Real.log_pos (by norm_num)))).mpr
      (Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) hlog |>.trans_eq Real.sqrt_one)
  · have hpos : ∀ ω : Ω, (0 : ℝ) < Matrix.tensorKronProjNormSup (Z₀ ω) r 0 := fun ω ↦ by
      let Z₁ : Ω → ((j : Fin 3) → Fin (p j)) → ℝ := Z₀
      change (0 : ℝ) < Matrix.tensorKronProjNormSup (Z₁ ω) r 0
      let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
      have hP₁s : P₁ᵀ = P₁ := by ext i j; simp [P₁, and_comm]
      have hP₁i : P₁ * P₁ = P₁ := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [P₁]
      have hPr : ∀ k : Fin 3, P₁.rank ≤ 2 * r k :=
        fun k ↦ (Matrix.rank_le_card_height P₁).trans_eq (by simp [r])
      let Kmat : Matrix ((j : {j : Fin 3 // j ≠ 0}) → Fin (p j.1))
          ((j : {j : Fin 3 // j ≠ 0}) → Fin (p j.1)) ℝ :=
        Matrix.of fun rest₁ rest₂ ↦
          ∏ j : {j : Fin 3 // j ≠ 0}, Matrix.modePairProj P₁ P₁ j (rest₁ j) (rest₂ j)
      let A := Matrix.modeUnfold 0 (Z₁ ω) * Kmat
      have hmem : Matrix.spectralNorm A ∈ Matrix.tensorKronProjNormSet (Z₁ ω) r 0 :=
        (Matrix.mem_tensorKronProjNormSet (Z₁ ω) r 0 _).mpr
          ⟨P₁, P₁, hP₁s, hP₁i, hPr (0 + 1), hP₁s, hP₁i, hPr (0 + 2), rfl⟩
      let rest₀ := Matrix.pairModeIdx 0 (0 : Fin (p (0 + 1))) (0 : Fin (p (0 + 2)))
      have hA_ne : A ≠ 0 := fun h0 ↦ by
        have hent : A 0 rest₀ = 0 := by rw [h0]; rfl
        have hval : A 0 rest₀ = 1 := by
          dsimp only [A, Kmat, rest₀]
          rw [Matrix.mul_apply, ← Fintype.sum_equiv (Matrix.pairModeEquiv 0) _ _ (fun _ ↦ rfl),
            Fintype.sum_prod_type]
          simp only [Matrix.pairModeEquiv_apply, Matrix.modeUnfold_apply, Matrix.of_apply,
            Matrix.kronFactor_pairModeIdx, Z₁, Z₀, one_mul]
          simp [P₁, p]
        linarith
      exact (lt_of_le_of_ne (Matrix.spectralNorm_nonneg A)
        (Ne.symm ((Matrix.spectralNorm_eq_zero_iff A).not.mpr hA_ne))).trans_le
        (le_csSup (Matrix.bddAbove_tensorKronProjNormSet (Z₁ ω) r 0) hmem)
    rw [show {ω : Ω | (0 : ℝ) < Matrix.tensorKronProjNormSup (Z₀ ω) r 0} = Set.univ from
      Set.eq_univ_iff_forall.mpr hpos, probReal_univ]
    have hsup : Finset.univ.sup' Finset.univ_nonempty p = 2 :=
      le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by simp [p]) (Finset.le_sup' p (Finset.mem_univ 0))
    rw [hsup]; norm_num

end Witnesses

end ProbabilityTheory
