module

public import PaperLib.Analysis.Sobolev.MixedBox
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional

import PaperLib.Analysis.Sobolev.MixedBoxEmbedding
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mixed-Sobolev Parseval Identities and Uniform Gradient Bounds for Functional Tensor Trains

Mixed partial differentiation of functional tensor trains (`TensorTrain.fttEval`), exact Parseval
isometries between the multivariate dominating mixed-smoothness norm `H^2_mix([a, b]^d)` and the
discrete Euclidean `ℓ^2` norm of the underlying tensor train under univariate `H^2([a, b])`-
orthonormal bases, uniform `L^∞([a, b]^d)` and coordinate/Euclidean gradient bounds via
`H^2_mix([a, b]^d)`, and an explicit bivariate rank-`2` witness on `[0, 1]^2`, proved under standard
Lean axioms.

## Main declarations

* `TensorTrain.mixedPartial_fttEval`, `TensorTrain.mixedH2NormSq_fttEval_eq_sum_eval_sq`,
  `TensorTrain.mixedH2NormSq_fttEval_sub_eq_sum_sub_sq`.
* `TensorTrain.sq_fttEval_le_mixedH2NormSq`, `TensorTrain.sq_deriv_fttEval_le_mixedH2NormSq`,
  `TensorTrain.sum_sq_deriv_fttEval_le_mixedH2NormSq`,
  `TensorTrain.sq_fttEval_sub_le_mixedH2NormSq`,
  `TensorTrain.sq_deriv_fttEval_sub_le_mixedH2NormSq`,
  `TensorTrain.sum_sq_deriv_fttEval_sub_le_mixedH2NormSq`.
* `TensorTrain.exists_fttEval_mixedH2NormSq_and_deriv_le_fin_two`.

## References

* Mathias Oster, Leon Sallandt, Reinhold Schneider, *Approximating Optimal feedback Controllers
  of Finite Horizon Control Problems Using Hierarchical Tensor Formats*, arXiv:2104.06108 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace TensorTrain

/-! ### 1. Functional tensor-train mixed-`H^2` Parseval identity and `W^{1,∞}` bounds -/

section FTTMixedSobolev

/-- **Mixed partial derivative of `TensorTrain.fttEval`**: for `C^2` univariate bases `Φ`, applying
`MixedBox.mixedPartial α` differentiates each coordinate basis family by order `α p`. -/
theorem mixedPartial_fttEval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (α : Fin d → Fin 3)
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ} (hΦ : ∀ p s, ContDiff ℝ 2 (Φ p s))
    (H : TTDecomposition d n r ℝ) (x : Fin d → ℝ) :
    MixedBox.mixedPartial α (fttEval Φ H) x =
      fttEval (fun p s ↦ MixedBox.univariateIterDeriv (α p) (Φ p s)) H x := by
  rw [funext (fttEval_eq_sum_eval_mul_prod Φ H),
    MixedBox.mixedPartial_sum_mul_prod α H.eval (fun i p ↦ hΦ p (i p)) x,
    fttEval_eq_sum_eval_mul_prod]

/-- **Functional tensor-train mixed-`H^2` Parseval identity**: if each univariate basis `Φ p` is
`H^2([a, b])`-orthonormal, `MixedBox.mixedH2NormSq a b (fttEval Φ H)` equals
`∑ i, (H.eval i)^2`. -/
theorem mixedH2NormSq_fttEval_eq_sum_eval_sq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {a b : ℝ}
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ}
    (hΦ : ∀ p : Fin d, MixedBox.IsH2OrthonormalOn a b (Φ p))
    (H : TTDecomposition d n r ℝ) :
    MixedBox.mixedH2NormSq a b (fttEval Φ H) =
      ∑ i : (p : Fin d) → Fin (n p), (H.eval i) ^ 2 := by
  rw [funext (fttEval_eq_sum_eval_mul_prod Φ H)]
  exact MixedBox.mixedH2NormSq_sum_mul_prod_eq_sum_sq hΦ H.eval

/-- **Functional tensor-train difference Parseval identity**: if each univariate basis `Φ p` is
`H^2([a, b])`-orthonormal, `MixedBox.mixedH2NormSq a b (fttEval Φ H₁ - fttEval Φ H₂)` equals the
squared Frobenius error `∑ i, (H₁.eval i - H₂.eval i)^2`. -/
theorem mixedH2NormSq_fttEval_sub_eq_sum_sub_sq {d : ℕ} {n : Fin d → ℕ}
    {r₁ r₂ : Fin (d + 1) → ℕ} [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))] {a b : ℝ}
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ}
    (hΦ : ∀ p : Fin d, MixedBox.IsH2OrthonormalOn a b (Φ p))
    (H₁ : TTDecomposition d n r₁ ℝ) (H₂ : TTDecomposition d n r₂ ℝ) :
    MixedBox.mixedH2NormSq a b (fttEval Φ H₁ - fttEval Φ H₂) =
      ∑ i : (p : Fin d) → Fin (n p), (H₁.eval i - H₂.eval i) ^ 2 := by
  have hsub : fttEval Φ H₁ - fttEval Φ H₂ = fun x ↦
      ∑ i : (p : Fin d) → Fin (n p), (H₁.eval i - H₂.eval i) * ∏ p : Fin d, Φ p (i p) (x p) := by
    ext x
    simp only [Pi.sub_apply, fttEval_eq_sum_eval_mul_prod, ← Finset.sum_sub_distrib, sub_mul]
  rw [hsub]; exact MixedBox.mixedH2NormSq_sum_mul_prod_eq_sum_sq hΦ _

/-- **Uniform `L^∞` bound via `H^2_mix`** for `TensorTrain.fttEval` on
`MixedBox.closedBox d a b`. -/
theorem sq_fttEval_le_mixedH2NormSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {a b : ℝ} (hab : a < b)
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ} (hΦ : ∀ p s, ContDiff ℝ 2 (Φ p s))
    (H : TTDecomposition d n r ℝ) {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    (fttEval Φ H x) ^ 2 ≤
      MixedBox.sobolev1DConst a b ^ d * MixedBox.mixedH2NormSq a b (fttEval Φ H) := by
  rw [funext (fttEval_eq_sum_eval_mul_prod Φ H)]
  exact MixedBox.sq_sum_mul_prod_le_mixedH2NormSq hab H.eval (fun i p ↦ hΦ p (i p)) hx

/-- **Coordinate partial-derivative bound via `H^2_mix`** for `TensorTrain.fttEval` on
`MixedBox.closedBox d a b`. -/
theorem sq_deriv_fttEval_le_mixedH2NormSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {a b : ℝ} (hab : a < b)
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ} (hΦ : ∀ p s, ContDiff ℝ 2 (Φ p s))
    (H : TTDecomposition d n r ℝ) (k : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    (deriv (fun t ↦ fttEval Φ H (Function.update x k t)) (x k)) ^ 2 ≤
      MixedBox.sobolev1DConst a b ^ d * MixedBox.mixedH2NormSq a b (fttEval Φ H) := by
  rw [funext (fttEval_eq_sum_eval_mul_prod Φ H)]
  exact MixedBox.sq_deriv_sum_mul_prod_le_mixedH2NormSq hab H.eval (fun i p ↦ hΦ p (i p)) k hx

/-- **Squared Euclidean gradient bound via `H^2_mix`** for `TensorTrain.fttEval` on
`MixedBox.closedBox d a b`. -/
theorem sum_sq_deriv_fttEval_le_mixedH2NormSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {a b : ℝ} (hab : a < b)
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ} (hΦ : ∀ p s, ContDiff ℝ 2 (Φ p s))
    (H : TTDecomposition d n r ℝ) {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    (∑ k : Fin d, (deriv (fun t ↦ fttEval Φ H (Function.update x k t)) (x k)) ^ 2) ≤
      d * MixedBox.sobolev1DConst a b ^ d *
        MixedBox.mixedH2NormSq a b (fttEval Φ H) := by
  rw [funext (fttEval_eq_sum_eval_mul_prod Φ H)]
  exact MixedBox.sum_sq_deriv_sum_mul_prod_le_mixedH2NormSq hab H.eval
    (fun i p ↦ hΦ p (i p)) hx

private lemma fttEval_sub_eq_sum_sum {d : ℕ} {n₁ n₂ : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (Φ₁ : (p : Fin d) → Fin (n₁ p) → ℝ → ℝ) (Φ₂ : (p : Fin d) → Fin (n₂ p) → ℝ → ℝ)
    (H₁ : TTDecomposition d n₁ r₁ ℝ) (H₂ : TTDecomposition d n₂ r₂ ℝ) :
    fttEval Φ₁ H₁ - fttEval Φ₂ H₂ = fun z ↦
      ∑ m : ((p : Fin d) → Fin (n₁ p)) ⊕ ((p : Fin d) → Fin (n₂ p)),
        Sum.elim H₁.eval (fun j ↦ -H₂.eval j) m * ∏ p : Fin d,
          Sum.elim (fun (i : (q : Fin d) → Fin (n₁ q)) (q : Fin d) ↦ Φ₁ q (i q))
            (fun (j : (q : Fin d) → Fin (n₂ q)) (q : Fin d) ↦ Φ₂ q (j q)) m p (z p) := by
  ext z; simp only [Pi.sub_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, fttEval_eq_sum_eval_mul_prod, sub_eq_add_neg]

/-- **Uniform `L^∞` error bound via `H^2_mix`** for `fttEval Φ₁ H₁ - fttEval Φ₂ H₂` on
`MixedBox.closedBox d a b`. -/
theorem sq_fttEval_sub_le_mixedH2NormSq {d : ℕ} {n₁ n₂ : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    {a b : ℝ} (hab : a < b)
    {Φ₁ : (p : Fin d) → Fin (n₁ p) → ℝ → ℝ} {Φ₂ : (p : Fin d) → Fin (n₂ p) → ℝ → ℝ}
    (hΦ₁ : ∀ p s, ContDiff ℝ 2 (Φ₁ p s)) (hΦ₂ : ∀ p s, ContDiff ℝ 2 (Φ₂ p s))
    (H₁ : TTDecomposition d n₁ r₁ ℝ) (H₂ : TTDecomposition d n₂ r₂ ℝ)
    {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    (fttEval Φ₁ H₁ x - fttEval Φ₂ H₂ x) ^ 2 ≤
      MixedBox.sobolev1DConst a b ^ d *
        MixedBox.mixedH2NormSq a b (fttEval Φ₁ H₁ - fttEval Φ₂ H₂) := by
  change ((fttEval Φ₁ H₁ - fttEval Φ₂ H₂) x) ^ 2 ≤ _
  rw [fttEval_sub_eq_sum_sum Φ₁ Φ₂ H₁ H₂]
  exact MixedBox.sq_sum_mul_prod_le_mixedH2NormSq hab _
    (fun m p ↦ Sum.casesOn m (fun i ↦ hΦ₁ p (i p)) (fun j ↦ hΦ₂ p (j p))) hx

/-- **Coordinate partial-derivative error bound via `H^2_mix`** for `fttEval Φ₁ H₁ - fttEval Φ₂ H₂`
on `MixedBox.closedBox d a b`. -/
theorem sq_deriv_fttEval_sub_le_mixedH2NormSq {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {r₁ r₂ : Fin (d + 1) → ℕ} [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))] {a b : ℝ} (hab : a < b)
    {Φ₁ : (p : Fin d) → Fin (n₁ p) → ℝ → ℝ} {Φ₂ : (p : Fin d) → Fin (n₂ p) → ℝ → ℝ}
    (hΦ₁ : ∀ p s, ContDiff ℝ 2 (Φ₁ p s)) (hΦ₂ : ∀ p s, ContDiff ℝ 2 (Φ₂ p s))
    (H₁ : TTDecomposition d n₁ r₁ ℝ) (H₂ : TTDecomposition d n₂ r₂ ℝ) (k : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    (deriv (fun t ↦ (fttEval Φ₁ H₁ - fttEval Φ₂ H₂) (Function.update x k t)) (x k)) ^ 2 ≤
      MixedBox.sobolev1DConst a b ^ d *
        MixedBox.mixedH2NormSq a b (fttEval Φ₁ H₁ - fttEval Φ₂ H₂) := by
  rw [fttEval_sub_eq_sum_sum Φ₁ Φ₂ H₁ H₂]
  exact MixedBox.sq_deriv_sum_mul_prod_le_mixedH2NormSq hab _
    (fun m p ↦ Sum.casesOn m (fun i ↦ hΦ₁ p (i p)) (fun j ↦ hΦ₂ p (j p))) k hx

/-- **Squared Euclidean gradient error bound via `H^2_mix`** for `fttEval Φ₁ H₁ - fttEval Φ₂ H₂`
on `MixedBox.closedBox d a b`. -/
theorem sum_sq_deriv_fttEval_sub_le_mixedH2NormSq {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {r₁ r₂ : Fin (d + 1) → ℕ} [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))] {a b : ℝ} (hab : a < b)
    {Φ₁ : (p : Fin d) → Fin (n₁ p) → ℝ → ℝ} {Φ₂ : (p : Fin d) → Fin (n₂ p) → ℝ → ℝ}
    (hΦ₁ : ∀ p s, ContDiff ℝ 2 (Φ₁ p s)) (hΦ₂ : ∀ p s, ContDiff ℝ 2 (Φ₂ p s))
    (H₁ : TTDecomposition d n₁ r₁ ℝ) (H₂ : TTDecomposition d n₂ r₂ ℝ)
    {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    (∑ k : Fin d,
        (deriv (fun t ↦ (fttEval Φ₁ H₁ - fttEval Φ₂ H₂) (Function.update x k t)) (x k)) ^ 2) ≤
      d * MixedBox.sobolev1DConst a b ^ d *
        MixedBox.mixedH2NormSq a b (fttEval Φ₁ H₁ - fttEval Φ₂ H₂) := by
  rw [fttEval_sub_eq_sum_sum Φ₁ Φ₂ H₁ H₂]
  exact MixedBox.sum_sq_deriv_sum_mul_prod_le_mixedH2NormSq hab _
    (fun m p ↦ Sum.casesOn m (fun i ↦ hΦ₁ p (i p)) (fun j ↦ hΦ₂ p (j p))) hx

end FTTMixedSobolev

/-! ### 2. Bivariate functional tensor-train mixed-Sobolev witness (`d = 2` on `[0, 1]^2`) -/

section Witnesses

/-- **Bivariate FTT mixed-Sobolev witness (`d = 2` on `[0, 1]^2`)**: exhibits an
`H^2([0, 1])`-orthonormal basis `Φ` and a rank-`2` tensor train `H` with strictly positive
Parseval norm `MixedBox.mixedH2NormSq 0 1 (fttEval Φ H) = 2`, nonzero partial derivative
`6 / 13 ≠ 0` at `(1, 1 / 2) ∈ [0, 1]^2`, and verified `W^{1,∞}` mixed-Sobolev gradient bound. -/
theorem exists_fttEval_mixedH2NormSq_and_deriv_le_fin_two :
    ∃ (Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ)
      (H : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ) (x : Fin 2 → ℝ),
      (∀ p : Fin 2, MixedBox.IsH2OrthonormalOn 0 1 (Φ p)) ∧
      x ∈ MixedBox.closedBox 2 0 1 ∧
      MixedBox.mixedH2NormSq 0 1 (fttEval Φ H) =
        (∑ i : Fin 2 → Fin 2, (H.eval i) ^ 2) ∧
      MixedBox.mixedH2NormSq 0 1 (fttEval Φ H) = 2 ∧
      deriv (fun t ↦ fttEval Φ H (Function.update x 1 t)) (x 1) = 6 / 13 ∧
      (deriv (fun t ↦ fttEval Φ H (Function.update x 1 t)) (x 1)) ^ 2 ≤
        MixedBox.sobolev1DConst 0 1 ^ 2 *
          MixedBox.mixedH2NormSq 0 1 (fttEval Φ H) := by
  let Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ := fun _ s ↦
    if s = 0 then fun _ ↦ 1 else fun t ↦ Real.sqrt (12 / 13) * (t - 1 / 2)
  have hΦ : ∀ p : Fin 2, MixedBox.IsH2OrthonormalOn 0 1 (Φ p) :=
    fun _ ↦ MixedBox.isH2OrthonormalOn_unitAffinePair
  let H : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ :=
    (TTDecomposition.ofOuterProd fun _ s ↦ if s = (0 : Fin 2) then (1 : ℝ) else 0).add
      (TTDecomposition.ofOuterProd fun _ s ↦ if s = (1 : Fin 2) then (1 : ℝ) else 0)
      rfl rfl rfl rfl
  let x : Fin 2 → ℝ := ![1, 1 / 2]
  have hx : x ∈ MixedBox.closedBox 2 0 1 := by
    rw [MixedBox.mem_closedBox_iff]; intro p; fin_cases p <;> norm_num [x]
  let ePair : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun ab p ↦ if p = 0 then ab.1 else ab.2, invFun := fun i ↦ (i 0, i 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun i ↦ funext fun p ↦ by fin_cases p <;> rfl }
  have heval : ∀ i : Fin 2 → Fin 2, H.eval i = if i 0 = i 1 then 1 else 0 := fun i ↦ by
    rw [TTDecomposition.eval_add _ _ rfl rfl rfl rfl (by decide),
      TTDecomposition.eval_ofOuterProd, TTDecomposition.eval_ofOuterProd]
    simp only [Pi.add_apply, Matrix.outerProd_apply, Fin.prod_univ_two]
    rcases Fin.exists_fin_two.mp ⟨i 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨i 1, rfl⟩ with h1 | h1 <;> simp [h0, h1]
  have hsum : (∑ i : Fin 2 → Fin 2, (H.eval i) ^ 2) = 2 := by
    rw [← ePair.sum_comp, Fintype.sum_prod_type]
    simp [ePair, heval]
  have hparseval := mixedH2NormSq_fttEval_eq_sum_eval_sq hΦ H
  have hderiv : deriv (fun t ↦ fttEval Φ H (Function.update x 1 t)) (x 1) = 6 / 13 := by
    have hfun : (fun t ↦ fttEval Φ H (Function.update x 1 t)) =
        fun t ↦ 1 + (12 / 13 : ℝ) * (1 - 1 / 2) * (t - 1 / 2) := by
      ext t; rw [fttEval_eq_sum_eval_mul_prod, ← ePair.sum_comp, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.prod_univ_two, ePair, Equiv.coe_fn_mk, heval, Fin.isValue,
        ↓reduceIte, Function.update_self]
      have hupd0 : Function.update x 1 t 0 = 1 := by simp [x]
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      have h01 : ((0 : Fin 2) = 1) = False := by decide
      rw [hupd0]
      simp only [h10, h01, ↓reduceIte, Φ]
      rw [show Real.sqrt (12 / 13) * ((1 : ℝ) - 1 / 2) * (Real.sqrt (12 / 13) * (t - 1 / 2)) =
        (Real.sqrt (12 / 13)) ^ 2 * (1 - 1 / 2) * (t - 1 / 2) by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12 / 13)]; ring
    rw [hfun, ((((hasDerivAt_id' (x 1)).sub_const (1 / 2 : ℝ)).const_mul
      ((12 / 13 : ℝ) * (1 - 1 / 2))).const_add (1 : ℝ)).deriv]; norm_num
  exact ⟨Φ, H, x, hΦ, hx, hparseval, hparseval.trans hsum, hderiv,
    sq_deriv_fttEval_le_mixedH2NormSq zero_lt_one (fun p s ↦ (hΦ p).contDiff s) H 1 hx⟩

end Witnesses

end TensorTrain
