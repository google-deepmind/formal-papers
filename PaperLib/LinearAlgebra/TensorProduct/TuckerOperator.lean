module

public import PaperLib.LinearAlgebra.TensorProduct.Rank

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Tucker Arithmetic, Recompression, Kronecker-Separated Operators, and Mode Unfoldings

This module builds exact Tucker arithmetic and recompression, Kronecker-separated multilinear
operators with positive-definiteness and Galerkin compression laws, and mode-$k$ unfolding
factorizations on top of `PaperLib.LinearAlgebra.TensorProduct.Rank` and
`PaperLib.LinearAlgebra.TensorProduct.ModeProduct` inside `namespace Matrix`.

## Main declarations

* `Matrix.tenBlkDiag`, `Matrix.concatCols`, `Matrix.TuckerDecomp.add`,
  `Matrix.TuckerDecomp.smul`, `Matrix.TuckerDecomp.neg`, `Matrix.tenBlkDiagFamily`,
  `Matrix.concatColsFamily`, `Matrix.TuckerDecomp.sumFamily`: block-diagonal core concatenation,
  column concatenation, and exact Tucker arithmetic (addition, scalar multiplication, negation,
  and finite family summation) working uniformly for all orders `d : ℕ`.
* `Matrix.TuckerDecomp.recompress`, `Matrix.TuckerDecomp.exists_orthogonal_recompress`,
  `Matrix.TuckerDecomp.exists_orthogonal_add`,
  `Matrix.TuckerDecomp.frobeniusNorm_eval_sub_mk`,
  `Matrix.sq_frobeniusNorm_sub_multilinearContract_comp_proj_eq_sum`: exact factor-based
  recompression, column-space orthogonalization of single Tucker decompositions and sums,
  orthogonal core perturbation isometry, and composed-factor sequential ST-HOSVD Pythagorean error
  identities.
* `Matrix.modeKronOp`, `Matrix.modeKronOp_mulVec`, `Matrix.modeKronOp_mul`,
  `Matrix.IsOrthonormalCols.modeKronOp`, `Matrix.PosSemidef.modeKronOp`,
  `Matrix.PosDef.modeKronOp`, `Matrix.sepKronOp`, `Matrix.posSemidef_sepKronOp`,
  `Matrix.posDef_sepKronOp`, `Matrix.transpose_modeKronOp_mul_sepKronOp_mul`,
  `Matrix.TuckerDecomp.mapModeOp`, `Matrix.TuckerDecomp.mapSepOp`: Kronecker-separated
  multilinear operators and their finite sums, positive-semidefiniteness and positive-definiteness
  preservation over `ℝ`, Galerkin subspace compression, and exact action on `Matrix.TuckerDecomp`.
* `Matrix.modeUnfold_multilinearContract`, `Matrix.modeUnfold_sepKronOp_mulVec`: mode-$k$
  unfolding factorizations of all-mode multilinear contractions and Kronecker-separated sums.
* `Matrix.posDef_modeKronOp_fin_two`, `Matrix.tuckerDecomp_add_fin_two`,
  `Matrix.modeUnfold_multilinearContract_fin_two`, `Matrix.exists_not_posDef_sepKronOp_fin_two`:
  concrete `2 × 2` positive and negative witnesses.

## References

* Misha E. Kilmer, Arvind K. Saibaba, *Structured Matrix Approximations via Tensor
  Decompositions*, arXiv:2105.01170 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Block-diagonal core concatenation and exact Tucker arithmetic -/

section TuckerArithmetic

section ColumnConcat
variable {R : Type*}

/-- Horizontal column concatenation `[F | G]` of two matrices with the same row count `m`. -/
def concatCols {m s₁ s₂ : ℕ} (F : Matrix (Fin m) (Fin s₁) R) (G : Matrix (Fin m) (Fin s₂) R) :
    Matrix (Fin m) (Fin (s₁ + s₂)) R :=
  Matrix.of fun i j ↦
    if h : j.val < s₁ then F i ⟨j.val, h⟩ else G i ⟨j.val - s₁, by have := j.isLt; omega⟩

/-- Definitional expansion of `Matrix.concatCols`. -/
theorem concatCols_def {m s₁ s₂ : ℕ} (F : Matrix (Fin m) (Fin s₁) R)
    (G : Matrix (Fin m) (Fin s₂) R) :
    concatCols F G = Matrix.of fun i j ↦
      if h : j.val < s₁ then F i ⟨j.val, h⟩ else G i ⟨j.val - s₁, by have := j.isLt; omega⟩ := rfl

/-- Entrywise evaluation of `Matrix.concatCols`. -/
@[simp, grind =] theorem concatCols_apply {m s₁ s₂ : ℕ} (F : Matrix (Fin m) (Fin s₁) R)
    (G : Matrix (Fin m) (Fin s₂) R) (i : Fin m) (j : Fin (s₁ + s₂)) :
    concatCols F G i j =
      if h : j.val < s₁ then F i ⟨j.val, h⟩ else G i ⟨j.val - s₁, by have := j.isLt; omega⟩ := rfl

/-- Evaluating `Matrix.concatCols F G` on a left-block column index `j.1 < s₁`. -/
theorem concatCols_apply_lt {m s₁ s₂ : ℕ} (F : Matrix (Fin m) (Fin s₁) R)
    (G : Matrix (Fin m) (Fin s₂) R) (i : Fin m) {j : Fin (s₁ + s₂)} (hj : j.val < s₁) :
    concatCols F G i j = F i ⟨j.val, hj⟩ := by simp [hj]

/-- Evaluating `Matrix.concatCols F G` on a right-block column index `s₁ ≤ j.1`. -/
theorem concatCols_apply_ge {m s₁ s₂ : ℕ} (F : Matrix (Fin m) (Fin s₁) R)
    (G : Matrix (Fin m) (Fin s₂) R) (i : Fin m) {j : Fin (s₁ + s₂)} (hj : s₁ ≤ j.val) :
    concatCols F G i j = G i ⟨j.val - s₁, by have := j.isLt; omega⟩ := by
  simp [Nat.not_lt_of_ge hj]

/-- Horizontal column concatenation of an `ℓ`-indexed family of `m × s` matrices into an
`m × (ℓ * s)` matrix via `finProdFinEquiv`. -/
def concatColsFamily {ℓ m s : ℕ} (F : Fin ℓ → Matrix (Fin m) (Fin s) R) :
    Matrix (Fin m) (Fin (ℓ * s)) R :=
  Matrix.of fun i j ↦ F (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2

/-- Definitional expansion of `Matrix.concatColsFamily`. -/
theorem concatColsFamily_def {ℓ m s : ℕ} (F : Fin ℓ → Matrix (Fin m) (Fin s) R) :
    concatColsFamily F =
      Matrix.of fun i j ↦ F (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2 := rfl

/-- Entrywise evaluation of `Matrix.concatColsFamily`. -/
@[simp, grind =] theorem concatColsFamily_apply {ℓ m s : ℕ}
    (F : Fin ℓ → Matrix (Fin m) (Fin s) R) (i : Fin m) (j : Fin (ℓ * s)) :
    concatColsFamily F i j = F (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2 := rfl

end ColumnConcat

section CommSemiring
variable {d : ℕ} {n r₁ r₂ : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- Block-diagonal concatenation of two order-`d` core tensors `G₁` of shape `r₁` and `G₂` of
shape `r₂` into a core tensor of shape `fun k ↦ r₁ k + r₂ k`. Adding the two branch indicators
handles all orders `d : ℕ` uniformly, including `d = 0` where both branches hold and sum to
`G₁ + G₂`. -/
def tenBlkDiag (G₁ : ((k : Fin d) → Fin (r₁ k)) → R) (G₂ : ((k : Fin d) → Fin (r₂ k)) → R) :
    ((k : Fin d) → Fin (r₁ k + r₂ k)) → R :=
  fun idx ↦
    (if h : ∀ k, (idx k).val < r₁ k then G₁ (fun k ↦ ⟨(idx k).val, h k⟩) else 0) +
    (if h : ∀ k, r₁ k ≤ (idx k).val then
      G₂ (fun k ↦ ⟨(idx k).val - r₁ k, by have := (idx k).isLt; have := h k; omega⟩) else 0)

/-- Definitional expansion of `Matrix.tenBlkDiag`. -/
theorem tenBlkDiag_def (G₁ : ((k : Fin d) → Fin (r₁ k)) → R)
    (G₂ : ((k : Fin d) → Fin (r₂ k)) → R) :
    tenBlkDiag G₁ G₂ = fun idx ↦
      (if h : ∀ k, (idx k).val < r₁ k then G₁ (fun k ↦ ⟨(idx k).val, h k⟩) else 0) +
      (if h : ∀ k, r₁ k ≤ (idx k).val then
        G₂ (fun k ↦ ⟨(idx k).val - r₁ k, by have := (idx k).isLt; have := h k; omega⟩) else 0) :=
  rfl

/-- Coordinate evaluation of `Matrix.tenBlkDiag`. -/
@[simp, grind =] theorem tenBlkDiag_apply (G₁ : ((k : Fin d) → Fin (r₁ k)) → R)
    (G₂ : ((k : Fin d) → Fin (r₂ k)) → R) (idx : (k : Fin d) → Fin (r₁ k + r₂ k)) :
    tenBlkDiag G₁ G₂ idx =
      (if h : ∀ k, (idx k).val < r₁ k then G₁ (fun k ↦ ⟨(idx k).val, h k⟩) else 0) +
      (if h : ∀ k, r₁ k ≤ (idx k).val then
        G₂ (fun k ↦ ⟨(idx k).val - r₁ k, by have := (idx k).isLt; have := h k; omega⟩) else 0) :=
  rfl

/-- Exact sum of two Tucker decompositions via block-diagonal core concatenation and column
concatenation of mode factors. -/
def TuckerDecomp.add (T₁ : TuckerDecomp d n r₁ R) (T₂ : TuckerDecomp d n r₂ R) :
    TuckerDecomp d n (fun k ↦ r₁ k + r₂ k) R :=
  ⟨tenBlkDiag T₁.core T₂.core, fun k ↦ concatCols (T₁.factors k) (T₂.factors k)⟩

/-- Definitional expansion of `Matrix.TuckerDecomp.add`. -/
theorem TuckerDecomp.add_def (T₁ : TuckerDecomp d n r₁ R) (T₂ : TuckerDecomp d n r₂ R) :
    T₁.add T₂ = ⟨tenBlkDiag T₁.core T₂.core, fun k ↦ concatCols (T₁.factors k) (T₂.factors k)⟩ :=
  rfl

/-- Core of `Matrix.TuckerDecomp.add`. -/
@[simp, grind =] theorem TuckerDecomp.add_core (T₁ : TuckerDecomp d n r₁ R)
    (T₂ : TuckerDecomp d n r₂ R) : (T₁.add T₂).core = tenBlkDiag T₁.core T₂.core := rfl

/-- Mode factors of `Matrix.TuckerDecomp.add`. -/
@[simp, grind =] theorem TuckerDecomp.add_factors (T₁ : TuckerDecomp d n r₁ R)
    (T₂ : TuckerDecomp d n r₂ R) (k : Fin d) :
    (T₁.add T₂).factors k = concatCols (T₁.factors k) (T₂.factors k) := rfl

/-- Evaluating the Tucker sum `T₁.add T₂` yields `T₁.eval + T₂.eval` unconditionally for all
orders `d : ℕ` over any commutative semiring. -/
theorem TuckerDecomp.eval_add (T₁ : TuckerDecomp d n r₁ R) (T₂ : TuckerDecomp d n r₂ R) :
    (T₁.add T₂).eval = T₁.eval + T₂.eval := by
  ext i
  simp only [TuckerDecomp.eval_apply, TuckerDecomp.add_core, TuckerDecomp.add_factors,
    tenBlkDiag_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  congr 1
  · let f₁ : ((k : Fin d) → Fin (r₁ k)) → ((k : Fin d) → Fin (r₁ k + r₂ k)) :=
      fun idx k ↦ Fin.castAdd (r₂ k) (idx k)
    have hinj : Function.Injective f₁ := fun a b hab ↦ funext fun k ↦
      Fin.castAdd_injective (r₁ k) (r₂ k) (congr_fun hab k)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f₁))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hlt : ∀ k, (f₁ idx k).val < r₁ k := fun k ↦ (idx k).isLt
      rw [dite_eq_left hlt]
      refine congr_arg (· * T₁.core idx) ?_
      exact Finset.prod_congr rfl fun k _ ↦ concatCols_apply_lt _ _ _ (hlt k)
    · intro idx _ hnot
      have hnotlt : ¬ ∀ k, (idx k).val < r₁ k := fun hlt ↦
        hnot (Finset.mem_image.mpr
          ⟨fun k ↦ ⟨(idx k).val, hlt k⟩, Finset.mem_univ _, funext fun k ↦ Fin.ext rfl⟩)
      rw [dite_eq_right hnotlt, mul_zero]
  · let f₂ : ((k : Fin d) → Fin (r₂ k)) → ((k : Fin d) → Fin (r₁ k + r₂ k)) :=
      fun idx k ↦ Fin.natAdd (r₁ k) (idx k)
    have hinj : Function.Injective f₂ := fun a b hab ↦ funext fun k ↦
      Fin.natAdd_injective (r₂ k) (r₁ k) (congr_fun hab k)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f₂))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hge : ∀ k, r₁ k ≤ (f₂ idx k).val := fun k ↦ Nat.le_add_right (r₁ k) (idx k).val
      rw [dite_eq_left hge]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [concatCols_apply_ge _ _ _ (hge k)]
        exact congr_arg (T₂.factors k (i k)) (Fin.ext (Nat.add_sub_cancel_left (r₁ k) (idx k).val))
      · exact congr_arg T₂.core
          (funext fun k ↦ Fin.ext (Nat.add_sub_cancel_left (r₁ k) (idx k).val))
    · intro idx _ hnot
      have hnotge : ¬ ∀ k, r₁ k ≤ (idx k).val := fun hge ↦
        hnot (Finset.mem_image.mpr
          ⟨fun k ↦ ⟨(idx k).val - r₁ k, by have := (idx k).isLt; have := hge k; omega⟩,
            Finset.mem_univ _,
            funext fun k ↦ Fin.ext (Nat.add_sub_cancel' (hge k))⟩)
      rw [dite_eq_right hnotge, mul_zero]

/-- Scalar multiplication of a Tucker decomposition by scaling its core tensor. -/
def TuckerDecomp.smul (c : R) (T : TuckerDecomp d n r₁ R) : TuckerDecomp d n r₁ R :=
  ⟨c • T.core, T.factors⟩

/-- Definitional expansion of `Matrix.TuckerDecomp.smul`. -/
theorem TuckerDecomp.smul_def (c : R) (T : TuckerDecomp d n r₁ R) :
    T.smul c = ⟨c • T.core, T.factors⟩ := rfl

/-- Core of `Matrix.TuckerDecomp.smul`. -/
@[simp, grind =] theorem TuckerDecomp.smul_core (c : R) (T : TuckerDecomp d n r₁ R) :
    (T.smul c).core = c • T.core := rfl

/-- Mode factors of `Matrix.TuckerDecomp.smul`. -/
@[simp, grind =] theorem TuckerDecomp.smul_factors (c : R) (T : TuckerDecomp d n r₁ R) :
    (T.smul c).factors = T.factors := rfl

/-- Evaluating a scaled Tucker decomposition scales its evaluation: `(T.smul c).eval = c • T.eval`.
-/
theorem TuckerDecomp.eval_smul (c : R) (T : TuckerDecomp d n r₁ R) :
    (T.smul c).eval = c • T.eval :=
  multilinearContract_smul T.factors c T.core

/-- Block-diagonal concatenation of an `ℓ`-indexed family of core tensors `G h` of common shape `r`
into a core tensor of shape `fun k ↦ ℓ * r k`, indexed via `finProdFinEquiv`. Adding the sum of
single-block indicators over `h : Fin ℓ` works uniformly for all orders `d : ℕ` (including `d = 0`,
where every block contributes `G h` and sums to `∑ h, G h`). -/
def tenBlkDiagFamily {ℓ : ℕ} {r : Fin d → ℕ}
    (G : Fin ℓ → ((k : Fin d) → Fin (r k)) → R) :
    ((k : Fin d) → Fin (ℓ * r k)) → R :=
  fun idx ↦ ∑ h : Fin ℓ,
    if ∀ k : Fin d, (finProdFinEquiv.symm (idx k)).1 = h then
      G h (fun k ↦ (finProdFinEquiv.symm (idx k)).2)
    else 0

/-- Definitional expansion of `Matrix.tenBlkDiagFamily`. -/
theorem tenBlkDiagFamily_def {ℓ : ℕ} {r : Fin d → ℕ}
    (G : Fin ℓ → ((k : Fin d) → Fin (r k)) → R) :
    tenBlkDiagFamily G = fun idx ↦ ∑ h : Fin ℓ,
      if ∀ k : Fin d, (finProdFinEquiv.symm (idx k)).1 = h then
        G h (fun k ↦ (finProdFinEquiv.symm (idx k)).2)
      else 0 := rfl

/-- Coordinate evaluation of `Matrix.tenBlkDiagFamily`. -/
@[simp, grind =] theorem tenBlkDiagFamily_apply {ℓ : ℕ} {r : Fin d → ℕ}
    (G : Fin ℓ → ((k : Fin d) → Fin (r k)) → R) (idx : (k : Fin d) → Fin (ℓ * r k)) :
    tenBlkDiagFamily G idx = ∑ h : Fin ℓ,
      if ∀ k : Fin d, (finProdFinEquiv.symm (idx k)).1 = h then
        G h (fun k ↦ (finProdFinEquiv.symm (idx k)).2)
      else 0 := rfl

/-- Exact Tucker sum of a finite `Fin ℓ`-indexed family of Tucker decompositions of common core
shape `r`. -/
def TuckerDecomp.sumFamily {ℓ : ℕ} {r : Fin d → ℕ} (T : Fin ℓ → TuckerDecomp d n r R) :
    TuckerDecomp d n (fun k ↦ ℓ * r k) R :=
  ⟨tenBlkDiagFamily (fun h ↦ (T h).core), fun k ↦ concatColsFamily (fun h ↦ (T h).factors k)⟩

/-- Definitional expansion of `Matrix.TuckerDecomp.sumFamily`. -/
theorem TuckerDecomp.sumFamily_def {ℓ : ℕ} {r : Fin d → ℕ} (T : Fin ℓ → TuckerDecomp d n r R) :
    TuckerDecomp.sumFamily T =
      ⟨tenBlkDiagFamily (fun h ↦ (T h).core), fun k ↦ concatColsFamily (fun h ↦ (T h).factors k)⟩ :=
  rfl

/-- Core of `Matrix.TuckerDecomp.sumFamily`. -/
@[simp, grind =] theorem TuckerDecomp.sumFamily_core {ℓ : ℕ} {r : Fin d → ℕ}
    (T : Fin ℓ → TuckerDecomp d n r R) :
    (TuckerDecomp.sumFamily T).core = tenBlkDiagFamily (fun h ↦ (T h).core) := rfl

/-- Mode factors of `Matrix.TuckerDecomp.sumFamily`. -/
@[simp, grind =] theorem TuckerDecomp.sumFamily_factors {ℓ : ℕ} {r : Fin d → ℕ}
    (T : Fin ℓ → TuckerDecomp d n r R) (k : Fin d) :
    (TuckerDecomp.sumFamily T).factors k = concatColsFamily (fun h ↦ (T h).factors k) := rfl

/-- Evaluating `Matrix.TuckerDecomp.sumFamily T` yields `∑ h : Fin ℓ, (T h).eval` unconditionally
for all orders `d : ℕ` over any commutative semiring. -/
theorem TuckerDecomp.eval_sumFamily {ℓ : ℕ} {r : Fin d → ℕ} (T : Fin ℓ → TuckerDecomp d n r R) :
    (TuckerDecomp.sumFamily T).eval = ∑ h : Fin ℓ, (T h).eval := by
  ext i
  simp only [TuckerDecomp.eval_apply, TuckerDecomp.sumFamily_core, TuckerDecomp.sumFamily_factors,
    tenBlkDiagFamily_apply, Finset.mul_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  let f : ((k : Fin d) → Fin (r k)) → ((k : Fin d) → Fin (ℓ * r k)) :=
    fun idx k ↦ finProdFinEquiv (h, idx k)
  have hinj : Function.Injective f := fun a b hab ↦ funext fun k ↦ by
    have hk := finProdFinEquiv.injective (congr_fun hab k)
    exact congr_arg Prod.snd hk
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ heq ↦ hinj heq)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hall : ∀ k : Fin d, (finProdFinEquiv.symm (f idx k)).1 = h := fun k ↦ by simp [f]
    rw [ite_eq_left hall]
    congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by simp [f]
    · exact congr_arg (T h).core (funext fun k ↦ by simp [f])
  · intro idx _ hnot
    have hnotall : ¬ ∀ k : Fin d, (finProdFinEquiv.symm (idx k)).1 = h := fun hall ↦
      hnot (Finset.mem_image.mpr
        ⟨fun k ↦ (finProdFinEquiv.symm (idx k)).2, Finset.mem_univ _, funext fun k ↦ by
          dsimp only [f]
          rw [← hall k, Prod.mk.eta, Equiv.apply_symm_apply]⟩)
    rw [ite_eq_right hnotall, mul_zero]

end CommSemiring

section CommRing
variable {d : ℕ} {n r : Fin d → ℕ} {R : Type*} [CommRing R]

/-- Negation of a Tucker decomposition by negating its core tensor. -/
def TuckerDecomp.neg (T : TuckerDecomp d n r R) : TuckerDecomp d n r R :=
  ⟨-T.core, T.factors⟩

/-- Definitional expansion of `Matrix.TuckerDecomp.neg`. -/
theorem TuckerDecomp.neg_def (T : TuckerDecomp d n r R) :
    T.neg = ⟨-T.core, T.factors⟩ := rfl

/-- Core of `Matrix.TuckerDecomp.neg`. -/
@[simp, grind =] theorem TuckerDecomp.neg_core (T : TuckerDecomp d n r R) :
    T.neg.core = -T.core := rfl

/-- Mode factors of `Matrix.TuckerDecomp.neg`. -/
@[simp, grind =] theorem TuckerDecomp.neg_factors (T : TuckerDecomp d n r R) :
    T.neg.factors = T.factors := rfl

/-- Evaluating a negated Tucker decomposition negates its evaluation: `T.neg.eval = -T.eval`. -/
theorem TuckerDecomp.eval_neg (T : TuckerDecomp d n r R) : T.neg.eval = -T.eval :=
  multilinearContract_neg T.factors T.core

end CommRing

end TuckerArithmetic

/-! ### 2. Exact and approximate Tucker recompression -/

section TuckerRecompression

section CommSemiring
variable {d : ℕ} {n r s : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- Mode-wise Tucker recompression replacing factors `T.factors k` with `U k` while absorbing
transition matrices `Rmat k` into the core tensor `multilinearContract Rmat T.core`. -/
def TuckerDecomp.recompress (T : TuckerDecomp d n r R)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) R) : TuckerDecomp d n s R :=
  ⟨multilinearContract Rmat T.core, U⟩

/-- Definitional expansion of `Matrix.TuckerDecomp.recompress`. -/
theorem TuckerDecomp.recompress_def (T : TuckerDecomp d n r R)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) R) :
    T.recompress U Rmat = ⟨multilinearContract Rmat T.core, U⟩ := rfl

/-- Core of `Matrix.TuckerDecomp.recompress`. -/
@[simp, grind =] theorem TuckerDecomp.recompress_core (T : TuckerDecomp d n r R)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) R) :
    (T.recompress U Rmat).core = multilinearContract Rmat T.core := rfl

/-- Mode factors of `Matrix.TuckerDecomp.recompress`. -/
@[simp, grind =] theorem TuckerDecomp.recompress_factors (T : TuckerDecomp d n r R)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) R) :
    (T.recompress U Rmat).factors = U := rfl

/-- Exact recompression invariance: if `T.factors k = U k * Rmat k` for every mode `k`, then
`(T.recompress U Rmat).eval = T.eval`. -/
theorem TuckerDecomp.eval_recompress (T : TuckerDecomp d n r R)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) R)
    (hfac : ∀ k : Fin d, T.factors k = U k * Rmat k) :
    (T.recompress U Rmat).eval = T.eval := by
  rw [TuckerDecomp.eval_def, TuckerDecomp.recompress_core, TuckerDecomp.recompress_factors,
    multilinearContract_multilinearContract, TuckerDecomp.eval_def]
  exact congr_arg (fun M ↦ multilinearContract M T.core) (funext fun k ↦ (hfac k).symm)

/-- Recompression produces an orthogonal Tucker decomposition whenever every replacement factor
`U k` has orthonormal columns. -/
theorem TuckerDecomp.isOrthogonal_recompress (T : TuckerDecomp d n r R)
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) R)
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) :
    (T.recompress U Rmat).IsOrthogonal := hU

end CommSemiring

section RealRecompression
variable {d : ℕ} {n r r₁ r₂ : Fin d → ℕ}

/-- Every real Tucker decomposition admits an exact orthogonal recompression with core dimensions
equal to the mode factor ranks `(T.factors k).rank`. -/
theorem TuckerDecomp.exists_orthogonal_recompress (T : TuckerDecomp d n r ℝ) :
    ∃ T' : TuckerDecomp d n (fun k ↦ (T.factors k).rank) ℝ,
      T'.IsOrthogonal ∧ T'.eval = T.eval := by
  choose U Rmat hU hfac using fun k : Fin d ↦ exists_real_colSpace_factor (T.factors k)
  exact ⟨T.recompress U Rmat, T.isOrthogonal_recompress U Rmat hU,
    T.eval_recompress U Rmat hfac⟩

/-- The sum of two real Tucker decompositions admits an exact orthogonal Tucker representation
whose mode-`k` core dimension is `(concatCols (T₁.factors k) (T₂.factors k)).rank`. -/
theorem TuckerDecomp.exists_orthogonal_add (T₁ : TuckerDecomp d n r₁ ℝ)
    (T₂ : TuckerDecomp d n r₂ ℝ) :
    ∃ T : TuckerDecomp d n (fun k ↦ (concatCols (T₁.factors k) (T₂.factors k)).rank) ℝ,
      T.IsOrthogonal ∧ T.eval = T₁.eval + T₂.eval := by
  obtain ⟨T', hT', heval⟩ := (T₁.add T₂).exists_orthogonal_recompress
  exact ⟨T', hT', heval.trans (T₁.eval_add T₂)⟩

/-- Core-perturbation Frobenius isometry for orthogonal Tucker decompositions: replacing `T.core`
by `C'` while holding the orthonormal mode factors fixed incurs Frobenius error
`frobeniusNorm (T.core - C')`. -/
theorem TuckerDecomp.frobeniusNorm_eval_sub_mk {T : TuckerDecomp d n r ℝ}
    (hT : T.IsOrthogonal) (C' : ((k : Fin d) → Fin (r k)) → ℝ) :
    frobeniusNorm (T.eval - (TuckerDecomp.mk C' T.factors).eval) =
      frobeniusNorm (T.core - C') := by
  rw [TuckerDecomp.eval_def, TuckerDecomp.eval_def, ← multilinearContract_sub]
  exact frobeniusNorm_multilinearContract_of_isOrthonormalCols hT (T.core - C')

/-- Sequential ST-HOSVD Pythagorean error formula for composed orthonormal-column factors
`fun k ↦ U k * M k`: when every `U k` and `M k` has orthonormal columns, the composed factors have
orthonormal columns and the simultaneous projection residual decomposes orthogonally across modes.
-/
theorem sq_frobeniusNorm_sub_multilinearContract_comp_proj_eq_sum
    {Θ α β : Fin d → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    {U : (k : Fin d) → Matrix (Θ k) (α k) ℝ} {M : (k : Fin d) → Matrix (α k) (β k) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) (hM : ∀ k : Fin d, (M k).IsOrthonormalCols)
    (X : ((k : Fin d) → Θ k) → ℝ) :
    (∀ k : Fin d, (U k * M k).IsOrthonormalCols) ∧
      frobeniusNorm (X - multilinearContract (fun k ↦ (U k * M k) * (U k * M k)ᵀ) X) ^ 2 =
        ∑ k : Fin d,
          frobeniusNorm
            (multilinearContract (prefixProjMatrix (fun j ↦ U j * M j) k.val) X -
              modeEndo k ((U k * M k) * (U k * M k)ᵀ)
                (multilinearContract (prefixProjMatrix (fun j ↦ U j * M j) k.val) X)) ^ 2 := by
  have hUM : ∀ k : Fin d, (U k * M k).IsOrthonormalCols := fun k ↦ (hU k).mul (hM k)
  exact ⟨hUM, sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hUM X⟩

end RealRecompression

end TuckerRecompression

/-! ### 3. Kronecker-separated multilinear operators (`modeKronOp`, `sepKronOp`) -/

section KroneckerOperators

section ModeKronSemiring
variable {ι : Type*} [Fintype ι] {Ω Θ Φ : ι → Type*} {R : Type*} [CommSemiring R]

/-- The Kronecker-product matrix `⨂_k A k` on finite product multi-indices with entries
`(modeKronOp A) i j = ∏ k, A k (i k) (j k)`. -/
def modeKronOp (A : (k : ι) → Matrix (Ω k) (Θ k) R) :
    Matrix ((k : ι) → Ω k) ((k : ι) → Θ k) R :=
  Matrix.of fun i j ↦ ∏ k : ι, A k (i k) (j k)

/-- Definitional expansion of `Matrix.modeKronOp`. -/
theorem modeKronOp_def (A : (k : ι) → Matrix (Ω k) (Θ k) R) :
    modeKronOp A = Matrix.of fun i j ↦ ∏ k : ι, A k (i k) (j k) := rfl

/-- Entrywise evaluation of `Matrix.modeKronOp`. -/
@[simp, grind =] theorem modeKronOp_apply (A : (k : ι) → Matrix (Ω k) (Θ k) R)
    (i : (k : ι) → Ω k) (j : (k : ι) → Θ k) :
    modeKronOp A i j = ∏ k : ι, A k (i k) (j k) := rfl

/-- Action of `Matrix.modeKronOp A` by `mulVec` coincides with `Matrix.multilinearContract A`. -/
theorem modeKronOp_mulVec [DecidableEq ι] [∀ k, Fintype (Θ k)]
    (A : (k : ι) → Matrix (Ω k) (Θ k) R) (G : ((k : ι) → Θ k) → R) :
    modeKronOp A *ᵥ G = multilinearContract A G := by
  ext i; simp [mulVec, dotProduct, multilinearContract_apply]

/-- The Kronecker product of identity matrices in every mode is the identity matrix on the product
index space. -/
@[simp, grind =] theorem modeKronOp_one [∀ k, DecidableEq (Θ k)] :
    modeKronOp (fun k : ι ↦ (1 : Matrix (Θ k) (Θ k) R)) = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, modeKronOp_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Mixed-product property for `Matrix.modeKronOp`:
`modeKronOp A * modeKronOp B = modeKronOp (fun k ↦ A k * B k)`. -/
theorem modeKronOp_mul [DecidableEq ι] [∀ k, Fintype (Ω k)]
    (A : (k : ι) → Matrix (Φ k) (Ω k) R) (B : (k : ι) → Matrix (Ω k) (Θ k) R) :
    modeKronOp A * modeKronOp B = modeKronOp (fun k ↦ A k * B k) := by
  ext i j
  rw [Matrix.mul_apply, modeKronOp_apply]
  have hsum :
      (∑ ω : (k : ι) → Ω k, modeKronOp A i ω * modeKronOp B ω j) =
        ∑ ω : (k : ι) → Ω k, outerProd (fun k ω_k ↦ A k (i k) ω_k * B k ω_k (j k)) ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [modeKronOp_apply, outerProd_apply, Finset.prod_mul_distrib]
  rw [hsum, sum_outerProd]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Matrix.mul_apply]

/-- Transpose distributes across `Matrix.modeKronOp`. -/
@[simp, grind =] theorem modeKronOp_transpose (A : (k : ι) → Matrix (Ω k) (Θ k) R) :
    (modeKronOp A)ᵀ = modeKronOp (fun k ↦ (A k)ᵀ) := by
  ext i j; simp

/-- If every mode factor `A k` is symmetric, then `Matrix.modeKronOp A` is symmetric. -/
theorem IsSymm.modeKronOp {A : (k : ι) → Matrix (Θ k) (Θ k) R}
    (hA : ∀ k : ι, (A k).IsSymm) : (Matrix.modeKronOp A).IsSymm := by
  rw [IsSymm, modeKronOp_transpose]
  exact congr_arg Matrix.modeKronOp (funext fun k ↦ (hA k).eq)

/-- If every mode factor `U k` has orthonormal columns, then `Matrix.modeKronOp U` has orthonormal
columns (and hence `(modeKronOp U).mulVec` is injective). -/
theorem IsOrthonormalCols.modeKronOp [DecidableEq ι] [∀ k, Fintype (Ω k)]
    [∀ k, DecidableEq (Θ k)] {U : (k : ι) → Matrix (Ω k) (Θ k) R}
    (hU : ∀ k : ι, (U k).IsOrthonormalCols) : (Matrix.modeKronOp U).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, modeKronOp_transpose, modeKronOp_mul,
    show (fun k ↦ (U k)ᵀ * U k) = fun k ↦ 1 from funext fun k ↦ isOrthonormalCols_iff.mp (hU k),
    modeKronOp_one]

end ModeKronSemiring

section ModeKronPosDef
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] {Θ : ι → Type*} [∀ k, Finite (Θ k)]

/-- Over `ℝ`, if every mode factor `A k` is positive semidefinite, then `Matrix.modeKronOp A` is
positive semidefinite. -/
theorem PosSemidef.modeKronOp {A : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hA : ∀ k : ι, (A k).PosSemidef) : (Matrix.modeKronOp A).PosSemidef := by
  classical
  have : ∀ k, Fintype (Θ k) := fun k ↦ Fintype.ofFinite (Θ k)
  let S : (k : ι) → Matrix (Θ k) (Θ k) ℝ := fun k ↦ CFC.sqrt (A k)
  have hS_symm : ∀ k, (S k)ᵀ = S k := fun k ↦ by
    have hH : (S k).IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (A k))).1
    simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hfac : Matrix.modeKronOp A = (Matrix.modeKronOp S)ᴴ * Matrix.modeKronOp S := by
    rw [conjTranspose_eq_transpose_of_trivial, modeKronOp_transpose, modeKronOp_mul]
    refine congr_arg Matrix.modeKronOp (funext fun k ↦ ?_)
    rw [hS_symm k]
    have hsq := (hA k).sqrt_mul_transpose_sqrt
    rw [hS_symm k] at hsq
    exact hsq.symm
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self (Matrix.modeKronOp S)

/-- Over `ℝ`, if every mode factor `A k` is positive definite, then `Matrix.modeKronOp A` is
positive definite. -/
theorem PosDef.modeKronOp {A : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hA : ∀ k : ι, (A k).PosDef) : (Matrix.modeKronOp A).PosDef := by
  classical
  have : ∀ k, Fintype (Θ k) := fun k ↦ Fintype.ofFinite (Θ k)
  have hpsd : (Matrix.modeKronOp A).PosSemidef :=
    PosSemidef.modeKronOp fun k ↦ (hA k).posSemidef
  rw [hpsd.posDef_iff_mulVec_injective]
  have hinv : Matrix.modeKronOp (fun k ↦ (A k)⁻¹) * Matrix.modeKronOp A = 1 := by
    rw [modeKronOp_mul]
    have h1 : (fun k ↦ (A k)⁻¹ * A k) = fun k ↦ 1 := funext fun k ↦
      nonsing_inv_mul (A k) (isUnit_iff_ne_zero.mpr (ne_of_gt (hA k).det_pos))
    rw [h1, modeKronOp_one]
  intro x y hxy
  have hmul : (Matrix.modeKronOp (fun k ↦ (A k)⁻¹) * Matrix.modeKronOp A) *ᵥ x =
      (Matrix.modeKronOp (fun k ↦ (A k)⁻¹) * Matrix.modeKronOp A) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [hinv, one_mulVec] using hmul

end ModeKronPosDef

section SepKronOp
variable {κ ι : Type*} [Fintype κ] [Fintype ι] {Ω Θ Φ : ι → Type*} {R : Type*} [CommSemiring R]

/-- A finite separated Kronecker sum operator `∑ h : κ, modeKronOp (A h)` on finite product grids.
-/
def sepKronOp (A : κ → (k : ι) → Matrix (Ω k) (Θ k) R) :
    Matrix ((k : ι) → Ω k) ((k : ι) → Θ k) R :=
  ∑ h : κ, modeKronOp (A h)

/-- Definitional expansion of `Matrix.sepKronOp`. -/
theorem sepKronOp_def (A : κ → (k : ι) → Matrix (Ω k) (Θ k) R) :
    sepKronOp A = ∑ h : κ, modeKronOp (A h) := rfl

/-- Entrywise evaluation of `Matrix.sepKronOp`. -/
@[simp, grind =] theorem sepKronOp_apply (A : κ → (k : ι) → Matrix (Ω k) (Θ k) R)
    (i : (k : ι) → Ω k) (j : (k : ι) → Θ k) :
    sepKronOp A i j = ∑ h : κ, ∏ k : ι, A h k (i k) (j k) := by
  simp [sepKronOp_def, Matrix.sum_apply]

/-- Action of `Matrix.sepKronOp A` by `mulVec` expands into a sum of multilinear contractions. -/
theorem sepKronOp_mulVec [DecidableEq ι] [∀ k, Fintype (Θ k)]
    (A : κ → (k : ι) → Matrix (Ω k) (Θ k) R) (G : ((k : ι) → Θ k) → R) :
    sepKronOp A *ᵥ G = ∑ h : κ, multilinearContract (A h) G := by
  rw [sepKronOp_def, sum_mulVec]
  exact Finset.sum_congr rfl fun h _ ↦ modeKronOp_mulVec (A h) G

/-- Transpose distributes across `Matrix.sepKronOp`. -/
@[simp, grind =] theorem sepKronOp_transpose (A : κ → (k : ι) → Matrix (Ω k) (Θ k) R) :
    (sepKronOp A)ᵀ = sepKronOp (fun h k ↦ (A h k)ᵀ) := by
  rw [sepKronOp_def, transpose_sum, sepKronOp_def]
  exact Finset.sum_congr rfl fun h _ ↦ modeKronOp_transpose (A h)

/-- If every mode factor `A h k` is symmetric, then `Matrix.sepKronOp A` is symmetric. -/
theorem isSymm_sepKronOp {A : κ → (k : ι) → Matrix (Θ k) (Θ k) R}
    (hA : ∀ h k, (A h k).IsSymm) : (sepKronOp A).IsSymm := by
  rw [IsSymm, sepKronOp_transpose]
  exact congr_arg sepKronOp (funext fun h ↦ funext fun k ↦ (hA h k).eq)

/-- **Galerkin subspace compression of a Kronecker-separated operator**:
`(modeKronOp U)ᵀ * sepKronOp A * modeKronOp U = sepKronOp (fun h k ↦ (U k)ᵀ * A h k * U k)`. -/
theorem transpose_modeKronOp_mul_sepKronOp_mul [DecidableEq ι] [∀ k, Fintype (Ω k)]
    [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Φ k) R) (A : κ → (k : ι) → Matrix (Ω k) (Θ k) R)
    (V : (k : ι) → Matrix (Θ k) (Φ k) R) :
    (modeKronOp U)ᵀ * sepKronOp A * modeKronOp V =
      sepKronOp (fun h k ↦ (U k)ᵀ * A h k * V k) := by
  rw [sepKronOp_def, Matrix.mul_sum, Matrix.sum_mul, sepKronOp_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [modeKronOp_transpose, modeKronOp_mul, modeKronOp_mul]

/-- Symmetric Galerkin congruence specialization of
`Matrix.transpose_modeKronOp_mul_sepKronOp_mul`. -/
theorem transpose_modeKronOp_mul_sepKronOp_mul_self [DecidableEq ι] [∀ k, Fintype (Ω k)]
    (U : (k : ι) → Matrix (Ω k) (Φ k) R) (A : κ → (k : ι) → Matrix (Ω k) (Ω k) R) :
    (modeKronOp U)ᵀ * sepKronOp A * modeKronOp U =
      sepKronOp (fun h k ↦ (U k)ᵀ * A h k * U k) :=
  transpose_modeKronOp_mul_sepKronOp_mul U A U

end SepKronOp

section SepKronPosDef
variable {κ ι : Type*} [Fintype κ] [Fintype ι] {Θ : ι → Type*} [∀ k, Finite (Θ k)]

/-- Over `ℝ`, a separated Kronecker sum of positive-semidefinite mode factors is positive
semidefinite. -/
theorem posSemidef_sepKronOp {A : κ → (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hA : ∀ h k, (A h k).PosSemidef) : (sepKronOp A).PosSemidef :=
  posSemidef_sum Finset.univ fun h _ ↦ PosSemidef.modeKronOp (hA h)

/-- Over `ℝ`, a separated Kronecker sum of positive-semidefinite mode factors is positive definite
whenever at least one summand `h₀ : κ` has all mode factors positive definite. -/
theorem posDef_sepKronOp {A : κ → (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hA : ∀ h k, (A h k).PosSemidef)
    (hpos : ∃ h₀ : κ, ∀ k : ι, (A h₀ k).PosDef) : (sepKronOp A).PosDef := by
  classical
  obtain ⟨h₀, hh₀⟩ := hpos
  have hsplit : sepKronOp A = modeKronOp (A h₀) +
      ∑ h ∈ Finset.univ.erase h₀, modeKronOp (A h) := by
    rw [sepKronOp_def, ← Finset.add_sum_erase Finset.univ (fun h ↦ modeKronOp (A h))
      (Finset.mem_univ h₀)]
  rw [hsplit]
  exact (PosDef.modeKronOp hh₀).add_posSemidef
    (posSemidef_sum _ fun h _ ↦ PosSemidef.modeKronOp (hA h))

end SepKronPosDef

section TuckerAction
variable {d : ℕ} {n m r : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- Exact action of a single Kronecker-product operator `modeKronOp A` on a Tucker decomposition,
leaving the core unchanged and replacing each mode factor `T.factors k` with `A k * T.factors k`.
-/
def TuckerDecomp.mapModeOp (A : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (T : TuckerDecomp d n r R) : TuckerDecomp d m r R :=
  ⟨T.core, fun k ↦ A k * T.factors k⟩

/-- Definitional expansion of `Matrix.TuckerDecomp.mapModeOp`. -/
theorem TuckerDecomp.mapModeOp_def (A : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (T : TuckerDecomp d n r R) :
    T.mapModeOp A = ⟨T.core, fun k ↦ A k * T.factors k⟩ := rfl

/-- Core of `Matrix.TuckerDecomp.mapModeOp`. -/
@[simp, grind =] theorem TuckerDecomp.mapModeOp_core
    (A : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (T : TuckerDecomp d n r R) :
    (T.mapModeOp A).core = T.core := rfl

/-- Mode factors of `Matrix.TuckerDecomp.mapModeOp`. -/
@[simp, grind =] theorem TuckerDecomp.mapModeOp_factors
    (A : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (T : TuckerDecomp d n r R) (k : Fin d) :
    (T.mapModeOp A).factors k = A k * T.factors k := rfl

/-- Evaluating `T.mapModeOp A` agrees with applying `modeKronOp A *ᵥ T.eval`. -/
theorem TuckerDecomp.eval_mapModeOp (A : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (T : TuckerDecomp d n r R) :
    (T.mapModeOp A).eval = modeKronOp A *ᵥ T.eval := by
  rw [modeKronOp_mulVec, TuckerDecomp.eval_def, TuckerDecomp.eval_def,
    multilinearContract_multilinearContract]; rfl

/-- Exact action of a separated Kronecker sum operator `sepKronOp A` (with `ℓ` terms) on a Tucker
decomposition `T`, returning a Tucker decomposition of core shape `fun k ↦ ℓ * r k`. -/
def TuckerDecomp.mapSepOp {ℓ : ℕ}
    (A : Fin ℓ → (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (T : TuckerDecomp d n r R) : TuckerDecomp d m (fun k ↦ ℓ * r k) R :=
  TuckerDecomp.sumFamily (fun h ↦ T.mapModeOp (A h))

/-- Definitional expansion of `Matrix.TuckerDecomp.mapSepOp`. -/
theorem TuckerDecomp.mapSepOp_def {ℓ : ℕ}
    (A : Fin ℓ → (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (T : TuckerDecomp d n r R) :
    T.mapSepOp A = TuckerDecomp.sumFamily (fun h ↦ T.mapModeOp (A h)) := rfl

/-- Evaluating `T.mapSepOp A` agrees with applying `sepKronOp A *ᵥ T.eval`. -/
theorem TuckerDecomp.eval_mapSepOp {ℓ : ℕ}
    (A : Fin ℓ → (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (T : TuckerDecomp d n r R) :
    (T.mapSepOp A).eval = sepKronOp A *ᵥ T.eval := by
  rw [TuckerDecomp.mapSepOp_def, TuckerDecomp.eval_sumFamily, sepKronOp_mulVec,
    TuckerDecomp.eval_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [TuckerDecomp.eval_mapModeOp, modeKronOp_mulVec, TuckerDecomp.eval_def]

end TuckerAction

end KroneckerOperators

/-! ### 4. Mode-`k` unfolding factorizations of contractions and separated operators -/

section ModeUnfoldFactorization
variable {d : ℕ} {n m : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- **Mode-`k` unfolding factorization of `Matrix.multilinearContract`**:
`modeUnfold k (multilinearContract U G) = U k * modeUnfold k G * (modeKronOp (fun j ↦ U j.1))ᵀ`,
where the complementary Kronecker operator runs over `j : {j : Fin d // j ≠ k}`. -/
theorem modeUnfold_multilinearContract (k : Fin d)
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R)
    (G : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (multilinearContract U G) =
      U k * modeUnfold k G * (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ U j.val))ᵀ := by
  ext i rest
  rw [modeUnfold_apply, multilinearContract_apply, Matrix.mul_apply]
  have hrhs :
      (∑ col : (j : {j : Fin d // j ≠ k}) → Fin (n j),
          (U k * modeUnfold k G) i col *
            (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ U j.val))ᵀ col rest) =
        ∑ p : Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)),
          U k i p.1 * (∏ j : {j : Fin d // j ≠ k}, U j.val (rest j) (p.2 j)) *
            G (fun j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [modeUnfold_apply, transpose_apply, modeKronOp_apply]
    ring
  rw [hrhs]
  let e : ((j : Fin d) → Fin (n j)) ≃ Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
    Equiv.piSplitAt k (fun j ↦ Fin (n j))
  refine Fintype.sum_equiv e _ _ fun θ ↦ ?_
  have hθ : (fun j ↦ if h : j = k then h ▸ (e θ).1 else (e θ).2 ⟨j, h⟩) = θ := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, hj]
  rw [hθ]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceDIte, e, Equiv.piSplitAt_apply]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.erase k)
    (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
    (fun j ↦ U j (if h : j = k then h ▸ i else rest ⟨j, h⟩) (θ j))).trans
    (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])

/-- **Mode-`k` unfolding factorization of `Matrix.sepKronOp`**:
`modeUnfold k (sepKronOp A *ᵥ G) = ∑ h, A h k * modeUnfold k G * (modeKronOp (fun j ↦ A h j.1))ᵀ`.
-/
theorem modeUnfold_sepKronOp_mulVec {κ : Type*} [Fintype κ] (k : Fin d)
    (A : κ → (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R)
    (G : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (sepKronOp A *ᵥ G) =
      ∑ h : κ, A h k * modeUnfold k G *
        (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ A h j.val))ᵀ := by
  have hunf_sum : ∀ (F : κ → ((j : Fin d) → Fin (m j)) → R),
      modeUnfold k (∑ h : κ, F h) = ∑ h : κ, modeUnfold k (F h) := fun F ↦ by
    ext i rest; simp [Matrix.sum_apply]
  rw [sepKronOp_mulVec, hunf_sum]
  exact Finset.sum_congr rfl fun h _ ↦ modeUnfold_multilinearContract k (A h) G

end ModeUnfoldFactorization

/-! ### 5. Concrete `2 × 2` positive and negative witnesses -/

section Witnesses

/-- Concrete `2 × 2` symmetric positive-definite witness matrix `[[2, 1], [1, 2]]`. -/
def spdFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional expansion of `Matrix.spdFinTwo`. -/
theorem spdFinTwo_def :
    spdFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1 := rfl

/-- Entrywise evaluation of `Matrix.spdFinTwo`. -/
@[simp, grind =] theorem spdFinTwo_apply (i j : Fin 2) :
    spdFinTwo i j = if i = j then 2 else 1 := rfl

private lemma posDef_spdFinTwo : spdFinTwo.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, spdFinTwo_apply, ↓reduceIte,
      Fin.isValue]
    have hneq : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hneq with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
    have hform :
        x 0 * (2 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
          (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by ring
    have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
    have h01 : ((0 : Fin 2) ≠ (1 : Fin 2)) := by decide
    simp only [h10, h01, ↓reduceIte]
    linarith [sq_nonneg (x 0 + x 1)]

/-- Positive witness for `Matrix.PosDef.modeKronOp` on `d = 2, n = ![2, 2]` using `Matrix.spdFinTwo`
on both modes, with nontrivial off-diagonal entry. -/
theorem posDef_modeKronOp_fin_two :
    (modeKronOp (fun _ : Fin 2 ↦ spdFinTwo)).PosDef ∧
      modeKronOp (fun _ : Fin 2 ↦ spdFinTwo) (fun _ ↦ 0) (fun _ ↦ 1) = 1 := by
  refine ⟨PosDef.modeKronOp (fun _ ↦ posDef_spdFinTwo), ?_⟩
  simp

/-- Positive witness for `Matrix.TuckerDecomp.add` on `d = 2, n = ![2, 2]`: adding two
`1 × 1`-core Tucker decompositions of rank-one outer products evaluates to `2 • outerProd 1`. -/
theorem tuckerDecomp_add_fin_two :
    ∃ (T₁ T₂ : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ),
      (T₁.add T₂).eval = (2 : ℝ) • outerProd (1 : (k : Fin 2) → Fin (![2, 2] k) → ℝ) ∧
      (T₁.add T₂).eval ≠ 0 := by
  let onesF : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ 1
  let T : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 1, onesF⟩
  have hTeval : T.eval = outerProd (1 : (k : Fin 2) → Fin (![2, 2] k) → ℝ) := by
    ext i
    simp only [TuckerDecomp.eval_apply, outerProd_apply, Pi.one_apply, Finset.prod_const_one,
      mul_one, T, onesF, of_apply]
    have hcard : Fintype.card ((k : Fin 2) → Fin (![1, 1] k)) = 1 := by
      rw [Fintype.card_pi]; simp [Fin.prod_univ_two]
    rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
  refine ⟨T, T, ?_, ?_⟩
  · rw [T.eval_add, hTeval, two_smul]
  · intro hzero
    have h0 := congr_fun hzero (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)
    rw [T.eval_add, hTeval] at h0
    simp at h0

/-- Positive witness for `Matrix.modeUnfold_multilinearContract` on `d = 2, n = ![2, 2]` with
nontrivial Givens rotation factors and identity core. -/
theorem modeUnfold_multilinearContract_fin_two :
    let U : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![2, 2] k)) ℝ :=
      fun k ↦ match k with | ⟨0, _⟩ => givensFinTwo | ⟨1, _⟩ => givensFinTwo
    modeUnfold (0 : Fin 2) (multilinearContract U idTensorFinTwo) =
      U 0 * modeUnfold (0 : Fin 2) idTensorFinTwo *
        (modeKronOp (fun j : {j : Fin 2 // j ≠ 0} ↦ U j.val))ᵀ ∧
      modeUnfold (0 : Fin 2) (multilinearContract U idTensorFinTwo) ≠ 0 := by
  intro U
  refine ⟨modeUnfold_multilinearContract (0 : Fin 2) U idTensorFinTwo, ?_⟩
  intro hzero
  have hU : ∀ k : Fin 2, (U k).IsOrthonormalCols := fun k ↦ by
    fin_cases k <;> exact isOrthonormalCols_givensFinTwo
  have hXzero : multilinearContract U idTensorFinTwo = 0 := by
    ext i
    let rest : (j : {j : Fin 2 // j ≠ 0}) → Fin (![2, 2] j) := fun j ↦ i j.val
    have hval := congr_fun (congr_fun hzero (i 0)) rest
    simp only [modeUnfold_apply] at hval
    have hi : (fun j : Fin 2 ↦ if h : j = 0 then h ▸ i 0 else rest ⟨j, h⟩) = i :=
      funext fun j ↦ by
        by_cases hj : j = 0
        · subst hj; rfl
        · simp [hj, rest]
    rw [hi] at hval
    exact hval
  have hnorm := frobeniusNorm_multilinearContract_of_isOrthonormalCols hU idTensorFinTwo
  rw [hXzero, frobeniusNorm_zero] at hnorm
  have h00 := congr_fun ((frobeniusNorm_eq_zero _).mp hnorm.symm)
    (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)
  simp [idTensorFinTwo_apply] at h00

/-- Negative witness showing `Matrix.sepKronOp` can fail `Matrix.PosDef` when every summand has a
singular positive-semidefinite factor: a single-term sum on `Fin 2` with `0` on mode `1` is
positive semidefinite yet not positive definite. -/
theorem exists_not_posDef_sepKronOp_fin_two :
    ∃ A : Fin 1 → (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ h k, (A h k).PosSemidef) ∧ ¬ (sepKronOp A).PosDef := by
  let A : Fin 1 → (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ k ↦ if k = 0 then spdFinTwo else 0
  refine ⟨A, fun _ k ↦ ?_, fun hpd ↦ ?_⟩
  · by_cases hk : k = 0
    · simpa [A, hk] using posDef_spdFinTwo.posSemidef
    · simpa [A, hk] using PosSemidef.zero
  · have hzero : sepKronOp A = 0 := by
      ext i j
      simp only [sepKronOp_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fin.prod_univ_two]
      have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
      simp [A, h10]
    rw [hzero] at hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ)) (by
      intro h; have h0 := congr_fun h (fun _ ↦ 0); norm_num at h0)
    simp at hpos

end Witnesses

end Matrix
