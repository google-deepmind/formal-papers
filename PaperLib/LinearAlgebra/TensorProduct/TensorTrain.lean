module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tensor-Train Decompositions, Mode Contractions, and Unfolding Algebra

This module develops general order-`d` Tensor-Train (TT) decompositions, `k`-mode TT-unfoldings,
general `m/n`-mode tensor contractions, left-orthogonal TT-chain isometries, concrete 3D/4D
TT-dictionary unfolding identities, and column-slice Kronecker reductions inside `namespace Matrix`.

## Main declarations

* `Matrix.TTPrefixIdx`, `Matrix.TTSuffixIdx`, `Matrix.ttSplitEquiv`, `Matrix.ttUnfold`,
  `Matrix.ttUnfoldLinearEquiv`, `Matrix.frobeniusInner_ttUnfold`, `Matrix.frobeniusNorm_ttUnfold`:
  general `k`-th unfolding of order-`d` tensors as an `R`-linear equivalence and Frobenius isometry.
* `Matrix.tensorContract`, `Matrix.contractLastFirst`, `Matrix.ttUnfold_contractLastFirst_eq_mul`,
  `Matrix.tensorContract_modeProd_eq`: general `a/b`-mode tensor contraction, last-first mode
  contraction unfolding to matrix multiplication, and bridge to `Matrix.modeProd`.
* `Matrix.TTCore`, `Matrix.ttReconstruct`, `Matrix.ttSeqContract`,
  `Matrix.ttSeqContract_eq_ttReconstruct`, `Matrix.ttLeftChain`,
  `Matrix.isOrthonormalCols_ttLeftChain`: order-`d` TT-core families, rank-sum reconstruction,
  equivalence with sequential `contractLastFirst` contractions, and left-orthogonal TT-chain
  isometry.
* `Matrix.IsOrthonormalCols.kronecker`, `Matrix.IsOrthonormalCols.one_kronecker`,
  `Matrix.IsOrthonormalCols.frobenius_norm_mul_left`,
  `Matrix.IsOrthonormalCols.frobenius_norm_sq_sub_mul`, `Matrix.colMat`,
  `Matrix.colMat_one_kronecker_mul`, `Matrix.frobenius_norm_sq_sub_one_kronecker_mul`:
  orthonormal-column Kronecker calculus, orthogonal-projection Pythagoras, and column-slice
  Kronecker reduction.
* `Matrix.unfold3Mode1`, `Matrix.unfold3Mode2`, `Matrix.unfold4Mode2`, `Matrix.unfold4Mode3`,
  `Matrix.unfold5Mode3`, `Matrix.ttDict3`, `Matrix.ttDict4`, `Matrix.contract3x3LastFirst`,
  `Matrix.contract4x3LastFirst`, `Matrix.frobeniusNorm_sub_ttDict3_contract`,
  `Matrix.frobeniusNorm_sub_ttDict4_contract`: 3D and 4D TT-dictionary unfolding identities,
  Tucker/`modeProd` equivalence, and unit-norm column preservation.
* `Matrix.ttCoreWitness222`: explicit nontrivial `2 × 2 × 2` left-orthogonal TT-core witness.
-/

public section

namespace Matrix

open scoped Kronecker InnerProductSpace

/-! ### 1. General `k`-unfolding and `a/b`-mode tensor contraction -/

section TTUnfold

variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Prefix multi-index type `(i : Fin k) → Fin (n (Fin.castLE hk i))` for the first `k` modes of
an order-`d` tensor with mode dimensions `n : Fin d → ℕ`. -/
abbrev TTPrefixIdx {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d) : Type :=
  (i : Fin k) → Fin (n (Fin.castLE hk i))

/-- Suffix multi-index type `(j : Fin (d - k)) → Fin (n ⟨k + j.1, _⟩)` for the last `d - k` modes
of an order-`d` tensor with mode dimensions `n : Fin d → ℕ`. -/
abbrev TTSuffixIdx {d : ℕ} (n : Fin d → ℕ) (k : ℕ) : Type :=
  (j : Fin (d - k)) → Fin (n ⟨k + j.val, by omega⟩)

private lemma fin_dep_val_eq {α : Type*} {m : α → ℕ} {a b : α} (f : (x : α) → Fin (m x))
    (h : a = b) : (f a : ℕ) = f b := by subst h; rfl

/-- Canonical equivalence splitting a `d`-mode multi-index at `k ≤ d` into prefix modes
`0, …, k - 1` and suffix modes `k, …, d - 1`. -/
def ttSplitEquiv (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d) :
    ((i : Fin d) → Fin (n i)) ≃ TTPrefixIdx n k hk × TTSuffixIdx n k where
  toFun I := (fun i ↦ I (Fin.castLE hk i), fun j ↦ I ⟨k + j.val, by omega⟩)
  invFun p m :=
    if hm : m.val < k then Fin.cast (by congr 1) (p.1 ⟨m.val, hm⟩)
    else Fin.cast (by congr 1; ext; dsimp; omega) (p.2 ⟨m.val - k, by omega⟩)
  left_inv I := by
    funext m; by_cases hm : m.val < k
    · simp only [hm, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
      exact fin_dep_val_eq I (Fin.ext rfl)
    · simp only [hm, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
      exact fin_dep_val_eq I (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨I₁, I₂⟩; apply Prod.ext
    · funext i; apply Fin.ext
      have hi : (Fin.castLE hk i).val < k := i.isLt
      simp only [hi, ↓reduceDIte, Fin.val_cast]; exact fin_dep_val_eq I₁ (Fin.ext rfl)
    · funext j; apply Fin.ext
      have hj : ¬ (k + j.val < k) := by omega
      simp only [hj, ↓reduceDIte, Fin.val_cast]
      exact fin_dep_val_eq I₂ (Fin.ext (Nat.add_sub_cancel_left k j.val))

/-- Definitional expansion of `Matrix.ttSplitEquiv`. -/
theorem ttSplitEquiv_def (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d) (I : (i : Fin d) → Fin (n i)) :
    ttSplitEquiv n k hk I =
      (fun i ↦ I (Fin.castLE hk i), fun j : Fin (d - k) ↦ I ⟨k + j.val, by omega⟩) := by rfl

@[simp, grind =] theorem ttSplitEquiv_fst (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d)
    (I : (i : Fin d) → Fin (n i)) (i : Fin k) :
    (ttSplitEquiv n k hk I).1 i = I (Fin.castLE hk i) := by rfl

@[simp, grind =] theorem ttSplitEquiv_snd (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d)
    (I : (i : Fin d) → Fin (n i)) (j : Fin (d - k)) :
    (ttSplitEquiv n k hk I).2 j = I ⟨k + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem ttSplitEquiv_symm_castLE (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d)
    (I₁ : TTPrefixIdx n k hk) (I₂ : TTSuffixIdx n k) (i : Fin k) :
    (ttSplitEquiv n k hk).symm (I₁, I₂) (Fin.castLE hk i) = I₁ i := by
  apply Fin.ext; simp only [ttSplitEquiv, Equiv.coe_fn_symm_mk, Fin.val_castLE, i.isLt, ↓reduceDIte,
    Fin.val_cast]

@[simp, grind =] theorem ttSplitEquiv_symm_add (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d)
    (I₁ : TTPrefixIdx n k hk) (I₂ : TTSuffixIdx n k) (j : Fin (d - k)) :
    (ttSplitEquiv n k hk).symm (I₁, I₂) ⟨k + j.val, by omega⟩ = I₂ j := by
  have hj : ¬ (k + j.val < k) := by omega
  apply Fin.ext; simp only [ttSplitEquiv, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte, Fin.val_cast]
  exact fin_dep_val_eq I₂ (Fin.ext (Nat.add_sub_cancel_left k j.val))

/-- The `k`-th unfolding `𝒜_{[k]}` of an order-`d` tensor `𝒜`, matricizing the first `k` modes as
rows and the remaining `d - k` modes as columns. -/
def ttUnfold (k : ℕ) (hk : k ≤ d) (𝒜 : ((i : Fin d) → Fin (n i)) → R) :
    Matrix (TTPrefixIdx n k hk) (TTSuffixIdx n k) R :=
  Matrix.of fun I₁ I₂ ↦ 𝒜 ((ttSplitEquiv n k hk).symm (I₁, I₂))

/-- Definitional expansion of `Matrix.ttUnfold`. -/
theorem ttUnfold_def (k : ℕ) (hk : k ≤ d) (𝒜 : ((i : Fin d) → Fin (n i)) → R) :
    ttUnfold k hk 𝒜 = Matrix.of fun I₁ I₂ ↦ 𝒜 ((ttSplitEquiv n k hk).symm (I₁, I₂)) := by rfl

@[simp, grind =] theorem ttUnfold_apply (k : ℕ) (hk : k ≤ d) (𝒜 : ((i : Fin d) → Fin (n i)) → R)
    (I₁ : TTPrefixIdx n k hk) (I₂ : TTSuffixIdx n k) :
    ttUnfold k hk 𝒜 I₁ I₂ = 𝒜 ((ttSplitEquiv n k hk).symm (I₁, I₂)) := by rfl

/-- The `k`-th unfolding bundled as an `R`-linear equivalence
`(((i : Fin d) → Fin (n i)) → R) ≃ₗ[R] Matrix (TTPrefixIdx n k hk) (TTSuffixIdx n k) R`. -/
def ttUnfoldLinearEquiv (R : Type*) [Semiring R] (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d) :
    (((i : Fin d) → Fin (n i)) → R) ≃ₗ[R] Matrix (TTPrefixIdx n k hk) (TTSuffixIdx n k) R where
  toFun := ttUnfold k hk
  invFun M I := M (ttSplitEquiv n k hk I).1 (ttSplitEquiv n k hk I).2
  map_add' _ _ := by ext I₁ I₂; rfl
  map_smul' _ _ := by ext I₁ I₂; rfl
  left_inv 𝒜 := by funext I; simp [ttUnfold_apply]
  right_inv M := by ext I₁ I₂; simp [ttUnfold_apply]

@[simp, grind =] theorem ttUnfoldLinearEquiv_apply [Semiring R] (n : Fin d → ℕ) (k : ℕ)
    (hk : k ≤ d) (𝒜 : ((i : Fin d) → Fin (n i)) → R) :
    ttUnfoldLinearEquiv R n k hk 𝒜 = ttUnfold k hk 𝒜 := by rfl

@[simp, grind =] theorem ttUnfoldLinearEquiv_symm_apply [Semiring R] (n : Fin d → ℕ) (k : ℕ)
    (hk : k ≤ d) (M : Matrix (TTPrefixIdx n k hk) (TTSuffixIdx n k) R)
    (I : (i : Fin d) → Fin (n i)) :
    (ttUnfoldLinearEquiv R n k hk).symm M I =
      M (ttSplitEquiv n k hk I).1 (ttSplitEquiv n k hk I).2 := by rfl

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.ttUnfold` preserves the real Frobenius inner product. -/
theorem frobeniusInner_ttUnfold (k : ℕ) (hk : k ≤ d)
    (𝒜 ℬ : ((i : Fin d) → Fin (n i)) → ℝ) :
    ⟪ttUnfold k hk 𝒜, ttUnfold k hk ℬ⟫_ℝ = frobeniusInner 𝒜 ℬ := by
  rw [frobenius_real_inner_eq_sum_mul, frobeniusInner_def, ← Fintype.sum_prod_type']
  exact (ttSplitEquiv n k hk).symm.sum_comp fun I ↦ 𝒜 I * ℬ I

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.ttUnfold` preserves the real Frobenius norm. -/
theorem frobeniusNorm_ttUnfold (k : ℕ) (hk : k ≤ d) (𝒜 : ((i : Fin d) → Fin (n i)) → ℝ) :
    ‖ttUnfold k hk 𝒜‖ = frobeniusNorm 𝒜 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, frobeniusInner_ttUnfold, sq_frobeniusNorm]

end TTUnfold

section TensorContract

variable {d₁ d₂ : ℕ} {n₁ : Fin (d₁ + 1) → ℕ} {n₂ : Fin (d₂ + 1) → ℕ} {R : Type*}

/-- General `a/b`-mode tensor contraction `𝒜 ×_a^b ℬ` (Cichocki / Kolda–Bader) of an
order-`(d₁ + 1)` tensor `𝒜` and an order-`(d₂ + 1)` tensor `ℬ` along modes `a : Fin (d₁ + 1)` and
`b : Fin (d₂ + 1)` with matching dimension `hab : n₁ a = n₂ b`. -/
def tensorContract [Semiring R] (a : Fin (d₁ + 1)) (b : Fin (d₂ + 1)) (hab : n₁ a = n₂ b)
    (𝒜 : ((i : Fin (d₁ + 1)) → Fin (n₁ i)) → R) (ℬ : ((j : Fin (d₂ + 1)) → Fin (n₂ j)) → R) :
    ((k : Fin (d₁ + d₂)) → Fin (Fin.append (n₁ ∘ a.succAbove) (n₂ ∘ b.succAbove) k)) → R :=
  fun I ↦ ∑ s : Fin (n₁ a),
    𝒜 (a.insertNth (α := fun i ↦ Fin (n₁ i)) s
      (fun i ↦ Fin.cast (Fin.append_left (n₁ ∘ a.succAbove) (n₂ ∘ b.succAbove) i)
        (I (Fin.castAdd d₂ i)))) *
    ℬ (b.insertNth (α := fun j ↦ Fin (n₂ j)) (Fin.cast hab s)
      (fun j ↦ Fin.cast (Fin.append_right (n₁ ∘ a.succAbove) (n₂ ∘ b.succAbove) j)
        (I (Fin.natAdd d₁ j))))

@[simp, grind =] theorem tensorContract_apply [Semiring R] (a : Fin (d₁ + 1)) (b : Fin (d₂ + 1))
    (hab : n₁ a = n₂ b) (𝒜 : ((i : Fin (d₁ + 1)) → Fin (n₁ i)) → R)
    (ℬ : ((j : Fin (d₂ + 1)) → Fin (n₂ j)) → R)
    (I : (k : Fin (d₁ + d₂)) → Fin (Fin.append (n₁ ∘ a.succAbove) (n₂ ∘ b.succAbove) k)) :
    tensorContract a b hab 𝒜 ℬ I = ∑ s : Fin (n₁ a),
      𝒜 (a.insertNth (α := fun i ↦ Fin (n₁ i)) s
        (fun i ↦ Fin.cast (Fin.append_left (n₁ ∘ a.succAbove) (n₂ ∘ b.succAbove) i)
          (I (Fin.castAdd d₂ i)))) *
      ℬ (b.insertNth (α := fun j ↦ Fin (n₂ j)) (Fin.cast hab s)
        (fun j ↦ Fin.cast (Fin.append_right (n₁ ∘ a.succAbove) (n₂ ∘ b.succAbove) j)
          (I (Fin.natAdd d₁ j)))) := by rfl

/-- Last-first mode contraction `𝒜 ×_{d₁+1}^1 ℬ`, contracting the last mode of `𝒜` with the first
mode of `ℬ`. -/
def contractLastFirst [Semiring R] (hab : n₁ (Fin.last d₁) = n₂ 0)
    (𝒜 : ((i : Fin (d₁ + 1)) → Fin (n₁ i)) → R) (ℬ : ((j : Fin (d₂ + 1)) → Fin (n₂ j)) → R) :
    ((k : Fin (d₁ + d₂)) →
      Fin (Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove) k)) → R :=
  tensorContract (Fin.last d₁) 0 hab 𝒜 ℬ

/-- Definitional expansion of `Matrix.contractLastFirst`. -/
theorem contractLastFirst_def [Semiring R] (hab : n₁ (Fin.last d₁) = n₂ 0)
    (𝒜 : ((i : Fin (d₁ + 1)) → Fin (n₁ i)) → R) (ℬ : ((j : Fin (d₂ + 1)) → Fin (n₂ j)) → R) :
    contractLastFirst hab 𝒜 ℬ = tensorContract (Fin.last d₁) 0 hab 𝒜 ℬ := by rfl

/-- Canonical equivalence identifying the `d₁`-prefix index of `contractLastFirst hab 𝒜 ℬ` with the
`d₁`-prefix index of `𝒜`. -/
def contractLastFirstRowEquiv (n₁ : Fin (d₁ + 1) → ℕ) (n₂ : Fin (d₂ + 1) → ℕ) :
    TTPrefixIdx (Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove))
      d₁ (Nat.le_add_right d₁ d₂) ≃ TTPrefixIdx n₁ d₁ (Nat.le_succ d₁) where
  toFun I₁ i := Fin.cast (by
    change Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove)
      (Fin.castAdd d₂ i) = n₁ (Fin.castLE (Nat.le_succ d₁) i)
    rw [Fin.append_left]; exact congrArg n₁ (Fin.ext (by simp))) (I₁ i)
  invFun J₁ i := Fin.cast (by
    change n₁ (Fin.castLE (Nat.le_succ d₁) i) =
      Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove)
        (Fin.castAdd d₂ i)
    rw [Fin.append_left]; exact congrArg n₁ (Fin.ext (by simp))) (J₁ i)
  left_inv _ := by funext i; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
  right_inv _ := by funext i; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]

/-- Canonical equivalence identifying the `d₁`-suffix index of `contractLastFirst hab 𝒜 ℬ` with the
`1`-suffix index of `ℬ`. -/
def contractLastFirstColEquiv (n₁ : Fin (d₁ + 1) → ℕ) (n₂ : Fin (d₂ + 1) → ℕ) :
    TTSuffixIdx (Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove)) d₁ ≃
      TTSuffixIdx n₂ 1 where
  toFun I₂ j := Fin.cast (by
    have h1 : (⟨d₁ + j.val, by omega⟩ : Fin (d₁ + d₂)) = Fin.natAdd d₁ ⟨j.val, by omega⟩ := rfl
    rw [h1, Fin.append_right]; exact congrArg n₂ (Fin.ext (by simp [Fin.succAbove]; omega)))
      (I₂ ⟨j.val, by omega⟩)
  invFun J₂ j := Fin.cast (by
    have h1 : (⟨d₁ + j.val, by omega⟩ : Fin (d₁ + d₂)) = Fin.natAdd d₁ ⟨j.val, by omega⟩ := rfl
    rw [h1, Fin.append_right]; exact congrArg n₂ (Fin.ext (by simp [Fin.succAbove]; omega)))
      (J₂ ⟨j.val, by omega⟩)
  left_inv _ := by funext j; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
  right_inv _ := by funext j; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]

/-- Equivalence identifying the `d₁`-suffix index of `𝒜` (a singleton mode) with the `1`-prefix
index of `ℬ` along `hab : n₁ (Fin.last d₁) = n₂ 0`. -/
def contractLastFirstMidEquiv (hab : n₁ (Fin.last d₁) = n₂ 0) :
    TTSuffixIdx n₁ d₁ ≃ TTPrefixIdx n₂ 1 (Nat.succ_le_succ (Nat.zero_le d₂)) where
  toFun I j := Fin.cast (by
    have h0 : (⟨d₁ + 0, by omega⟩ : Fin (d₁ + 1)) = Fin.last d₁ := by ext; simp
    have h1 : Fin.castLE (Nat.succ_le_succ (Nat.zero_le d₂)) j = 0 := by ext; simp
    rw [h0, h1]; exact hab) (I ⟨0, by omega⟩)
  invFun J j := Fin.cast (by
    have h0 : (⟨d₁ + j.val, by omega⟩ : Fin (d₁ + 1)) = Fin.last d₁ := by ext; dsimp; omega
    have h1 : Fin.castLE (Nat.succ_le_succ (Nat.zero_le d₂)) (0 : Fin 1) = 0 := by ext; rfl
    rw [h0, h1]; exact hab.symm) (J 0)
  left_inv I := by
    funext j; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
    exact fin_dep_val_eq I (Fin.ext (by omega))
  right_inv J := by
    funext j; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
    exact fin_dep_val_eq J (Fin.ext (by omega))

/-- **Last-first contraction unfolds to exact matrix multiplication**:
`(𝒜 ×_{d₁+1}^1 ℬ)_{[d₁]}` equals `𝒜_{[d₁]} * ℬ_{[1]}` up to the canonical row, column, and shared
bond index equivalences. -/
theorem ttUnfold_contractLastFirst_eq_mul [Semiring R] (hab : n₁ (Fin.last d₁) = n₂ 0)
    (𝒜 : ((i : Fin (d₁ + 1)) → Fin (n₁ i)) → R) (ℬ : ((j : Fin (d₂ + 1)) → Fin (n₂ j)) → R) :
    ttUnfold d₁ (Nat.le_add_right d₁ d₂) (contractLastFirst hab 𝒜 ℬ) =
      (ttUnfold d₁ (Nat.le_succ d₁) 𝒜).submatrix (contractLastFirstRowEquiv n₁ n₂) id *
        (ttUnfold 1 (Nat.succ_le_succ (Nat.zero_le d₂)) ℬ).submatrix
          (contractLastFirstMidEquiv hab) (contractLastFirstColEquiv n₁ n₂) := by
  ext I₁ I₂
  rw [ttUnfold_apply, contractLastFirst_def, tensorContract_apply, Matrix.mul_apply]
  let e : Fin (n₁ (Fin.last d₁)) ≃ TTSuffixIdx n₁ d₁ :=
    { toFun := fun s j ↦ Fin.cast (congrArg n₁ (Fin.ext (by dsimp; omega))) s
      invFun := fun f ↦ Fin.cast (congrArg n₁ (Fin.ext (by simp))) (f ⟨0, by omega⟩)
      left_inv := fun _ ↦ by apply Fin.ext; rfl
      right_inv := fun f ↦ by
        funext j; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
        exact fin_dep_val_eq f (Fin.ext (by omega)) }
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  simp only [submatrix_apply, id_eq, ttUnfold_apply]
  congr 1
  · congr 1; funext m; by_cases hm : m.val < d₁
    · have hml : m = (Fin.last d₁).succAbove ⟨m.val, hm⟩ := by
        ext; simp [Fin.succAbove, Fin.lt_def, hm]
      rw [hml, Fin.insertNth_apply_succAbove]; apply Fin.ext
      have hm' : ((Fin.last d₁).succAbove ⟨m.val, hm⟩).val < d₁ := by
        simp [Fin.succAbove, Fin.lt_def, hm]
      have hcast : (Fin.castAdd d₂ ⟨m.val, hm⟩ : Fin (d₁ + d₂)) =
          Fin.castLE (Nat.le_add_right d₁ d₂) ⟨m.val, hm⟩ := rfl
      rw [Fin.val_cast, hcast, ttSplitEquiv_symm_castLE]
      simp only [ttSplitEquiv, Equiv.coe_fn_symm_mk, hm', ↓reduceDIte, Fin.val_cast,
        contractLastFirstRowEquiv, Equiv.coe_fn_mk]
      exact fin_dep_val_eq I₁ (Fin.ext (by simp [Fin.succAbove, Fin.lt_def, hm]))
    · have hml : m = Fin.last d₁ := by ext; dsimp; omega
      subst hml; rw [Fin.insertNth_apply_same]; apply Fin.ext; simp [ttSplitEquiv, e]
  · congr 1; funext m; by_cases hm : m.val = 0
    · have hm0 : m = 0 := Fin.ext hm
      subst hm0; rw [Fin.insertNth_apply_same]; apply Fin.ext
      simp only [ttSplitEquiv, contractLastFirstMidEquiv, e, Equiv.coe_fn_symm_mk,
        Equiv.coe_fn_mk, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte]
      simp_rw [Fin.val_cast]; rfl
    · have hms : m = (0 : Fin (d₂ + 1)).succAbove ⟨m.val - 1, by omega⟩ := by
        ext; simp [Fin.succAbove]; omega
      rw [hms, Fin.insertNth_apply_succAbove]; apply Fin.ext
      have hnot : ¬ (((0 : Fin (d₂ + 1)).succAbove ⟨m.val - 1, by omega⟩).val < 1) := by
        simp [Fin.succAbove]
      have hnat : Fin.natAdd d₁ ⟨m.val - 1, by omega⟩ =
          (⟨d₁ + (⟨m.val - 1, by omega⟩ : Fin (d₁ + d₂ - d₁)).val, by omega⟩ : Fin (d₁ + d₂)) := rfl
      rw [Fin.val_cast, hnat, ttSplitEquiv_symm_add]
      simp only [ttSplitEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, Fin.val_cast,
        contractLastFirstColEquiv, Equiv.coe_fn_mk]
      exact fin_dep_val_eq I₂ (Fin.ext (by simp [Fin.succAbove]))

/-- Bridge from `Matrix.modeProd` (Kolda–Bader `k`-mode product `𝒜 ×_k U`) to fiberwise summation:
`(modeProd k U 𝒜) i = ∑ j : Fin (n k), 𝒜 (updateModeIndex k i j) * U (i k) j`. -/
theorem tensorContract_modeProd_eq {d : ℕ} {n : Fin d → ℕ} [CommSemiring R]
    (k : Fin d) {m : ℕ} (U : Matrix (Fin m) (Fin (n k)) R)
    (𝒜 : ((i : Fin d) → Fin (n i)) → R)
    (i : (j : Fin d) → Fin (Function.update n k m j)) :
    modeProd k U 𝒜 i = ∑ j : Fin (n k),
      𝒜 (updateModeIndex k i j) * U (Fin.cast (Function.update_self k m n) (i k)) j := by
  rw [modeProd_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end TensorContract

/-! ### 2. General order-`d` Tensor-Train decomposition and left-orthogonal chain isometry -/

section OrthonormalKronecker

/-- Over a commutative semiring, the Kronecker product of matrices with orthonormal columns has
orthonormal columns. -/
theorem IsOrthonormalCols.kronecker {m₁ n₁ m₂ n₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommSemiring R] {Q₁ : Matrix m₁ n₁ R} {Q₂ : Matrix m₂ n₂ R}
    (h₁ : Q₁.IsOrthonormalCols) (h₂ : Q₂.IsOrthonormalCols) : (Q₁ ⊗ₖ Q₂).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, transpose_kronecker, ← mul_kronecker_mul,
    isOrthonormalCols_iff.mp h₁, isOrthonormalCols_iff.mp h₂, one_kronecker_one]

/-- Over a commutative semiring, `1 ⊗ₖ Q` has orthonormal columns whenever `Q` does. -/
theorem IsOrthonormalCols.one_kronecker {m n p R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq p] [CommSemiring R] {Q : Matrix n p R} (hQ : Q.IsOrthonormalCols) :
    ((1 : Matrix m m R) ⊗ₖ Q).IsOrthonormalCols :=
  isOrthonormalCols_one.kronecker hQ

/-- Over a commutative semiring, reindexing rows by a bijection preserves `IsOrthonormalCols`. -/
theorem IsOrthonormalCols.submatrix_left {m m' n R : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] [CommSemiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) (e : m' ≃ m) :
    (Q.submatrix e id).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext i j
  rw [Matrix.mul_apply, ← isOrthonormalCols_iff.mp hQ, Matrix.mul_apply]
  simpa [transpose_apply, submatrix_apply] using
    e.sum_comp fun k ↦ Q k i * Q k j

section MatrixFrobeniusPythagoras
open scoped Matrix.Norms.Frobenius

/-- Over `ℝ`, left multiplication by `Q` with orthonormal columns preserves the Frobenius inner
product. -/
theorem IsOrthonormalCols.frobenius_inner_mul_left {β α p : Type*} [Fintype β] [Fintype α]
    [Fintype p] [DecidableEq α] {Q : Matrix β α ℝ} (hQ : Q.IsOrthonormalCols)
    (Z₁ Z₂ : Matrix α p ℝ) : ⟪Q * Z₁, Q * Z₂⟫_ℝ = ⟪Z₁, Z₂⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
  have hQ' : Qᴴ * Q = 1 := by simpa [conjTranspose_eq_transpose_of_trivial] using hQ
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ', Matrix.one_mul]

/-- Over `ℝ`, left multiplication by `Q` with orthonormal columns preserves the Frobenius norm:
`‖Q * Z‖ = ‖Z‖`. -/
theorem IsOrthonormalCols.frobenius_norm_mul_left {β α p : Type*} [Fintype β] [Fintype α]
    [Fintype p] [DecidableEq α] {Q : Matrix β α ℝ} (hQ : Q.IsOrthonormalCols)
    (Z : Matrix α p ℝ) : ‖Q * Z‖ = ‖Z‖ := by
  have hsq : ‖Q * Z‖ ^ 2 = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hQ.frobenius_inner_mul_left Z Z]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Adjointness of left matrix multiplication for the real Frobenius inner product:
`⟪Q * Z, Y⟫_ℝ = ⟪Z, Qᵀ * Y⟫_ℝ`. -/
theorem frobenius_inner_mul_left_adj {β α p : Type*} [Fintype β] [Fintype α] [Fintype p]
    (Q : Matrix β α ℝ) (Z : Matrix α p ℝ) (Y : Matrix β p ℝ) :
    ⟪Q * Z, Y⟫_ℝ = ⟪Z, Qᵀ * Y⟫_ℝ := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, Matrix.mul_assoc]

/-- **Orthogonal-projection Pythagoras for orthonormal-column matrices**: when `Qᵀ * Q = 1`,
`‖Y - Q * Z‖ ^ 2 = ‖Qᵀ * Y - Z‖ ^ 2 + (‖Y‖ ^ 2 - ‖Qᵀ * Y‖ ^ 2)`. -/
theorem IsOrthonormalCols.frobenius_norm_sq_sub_mul {β α p : Type*} [Fintype β] [Fintype α]
    [Fintype p] [DecidableEq α] {Q : Matrix β α ℝ} (hQ : Q.IsOrthonormalCols)
    (Y : Matrix β p ℝ) (Z : Matrix α p ℝ) :
    ‖Y - Q * Z‖ ^ 2 = ‖Qᵀ * Y - Z‖ ^ 2 + (‖Y‖ ^ 2 - ‖Qᵀ * Y‖ ^ 2) := by
  have h1 : ‖Y - Q * Z‖ ^ 2 = ‖Y‖ ^ 2 - 2 * ⟪Q * Z, Y⟫_ℝ + ‖Q * Z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h2 : ‖Qᵀ * Y - Z‖ ^ 2 = ‖Qᵀ * Y‖ ^ 2 - 2 * ⟪Z, Qᵀ * Y⟫_ℝ + ‖Z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [h1, h2, hQ.frobenius_norm_mul_left, frobenius_inner_mul_left_adj]; ring

/-- Left multiplication by `Q` with orthonormal columns preserves every column's squared Euclidean
norm. -/
theorem IsOrthonormalCols.col_norm_sq_mul {β α p : Type*} [Fintype β] [Fintype α]
    [DecidableEq α] {Q : Matrix β α ℝ} (hQ : Q.IsOrthonormalCols)
    (G : Matrix α p ℝ) (j : p) :
    ∑ i : β, ((Q * G) i j) ^ 2 = ∑ k : α, (G k j) ^ 2 := by
  have hgram : ((Q * G)ᵀ * (Q * G)) j j = (Gᵀ * G) j j :=
    congr_fun (congr_fun (hQ.transpose_mul_self_mul G) j) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at hgram
  simpa only [transpose_apply, sq] using hgram

/-- Left multiplication by `Q` with orthonormal columns preserves the unit-norm columns condition:
`Q * G` has unit-norm columns if and only if `G` does. -/
theorem IsOrthonormalCols.unitCols_mul_iff {β α p : Type*} [Fintype β] [Fintype α]
    [DecidableEq α] {Q : Matrix β α ℝ} (hQ : Q.IsOrthonormalCols) (G : Matrix α p ℝ) :
    (∀ j : p, ∑ i : β, ((Q * G) i j) ^ 2 = 1) ↔ (∀ j : p, ∑ k : α, (G k j) ^ 2 = 1) := by
  simp_rw [hQ.col_norm_sq_mul G]

end MatrixFrobeniusPythagoras

end OrthonormalKronecker

section ColumnSliceKronecker

/-- Matricization of the `i`-th column of a block-row matrix `A : Matrix (m × α) p R`,
defined by `colMat A i a j = A (j, a) i`. -/
def colMat {m α p R : Type*} (A : Matrix (m × α) p R) (i : p) : Matrix α m R :=
  Matrix.of fun a j ↦ A (j, a) i

/-- Definitional expansion of `Matrix.colMat`. -/
theorem colMat_def {m α p R : Type*} (A : Matrix (m × α) p R) (i : p) :
    colMat A i = Matrix.of fun a j ↦ A (j, a) i := by rfl

/-- Entrywise evaluation of `Matrix.colMat A i`. -/
@[simp, grind =] theorem colMat_apply {m α p R : Type*} (A : Matrix (m × α) p R) (i : p)
    (a : α) (j : m) : colMat A i a j = A (j, a) i := by rfl

/-- Pointwise Kronecker-slice identity:
`((1_m ⊗ₖ G₁) * A) (j, s) i = (G₁ * colMat A i) s j`. -/
theorem one_kronecker_mul_apply {m α r p R : Type*} [Fintype m] [DecidableEq m] [Fintype r]
    [Semiring R] (G₁ : Matrix α r R) (A : Matrix (m × r) p R) (j : m) (s : α) (i : p) :
    (((1 : Matrix m m R) ⊗ₖ G₁) * A) (j, s) i = (G₁ * colMat A i) s j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [colMat_apply]
  · intro k _ hkj
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [Matrix.one_apply_ne (Ne.symm hkj)]
  · intro h; exact False.elim (h (Finset.mem_univ j))

/-- Column-matricization commutes with left multiplication by `1_m ⊗ₖ G₁`:
`colMat ((1_m ⊗ₖ G₁) * A) i = G₁ * colMat A i`. -/
@[simp, grind =] theorem colMat_one_kronecker_mul {m α r p R : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] [Semiring R] (G₁ : Matrix α r R) (A : Matrix (m × r) p R) (i : p) :
    colMat (((1 : Matrix m m R) ⊗ₖ G₁) * A) i = G₁ * colMat A i := by
  ext s j; exact one_kronecker_mul_apply G₁ A j s i

open scoped Matrix.Norms.Frobenius in
private lemma matrix_frobenius_norm_sq {u v : Type*} [Fintype u] [Fintype v]
    (M : Matrix u v ℝ) : ‖M‖ ^ 2 = ∑ x : u, ∑ y : v, (M x y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

open scoped Matrix.Norms.Frobenius in
/-- **Column-slice Kronecker reduction**: for `G₁ : Matrix α r ℝ`, `A : Matrix (m × r) p ℝ`, and
`Y : Matrix (m × α) p ℝ`,
`‖Y - (1_m ⊗ₖ G₁) * A‖ ^ 2 = ∑ i : p, ‖colMat Y i - G₁ * colMat A i‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_one_kronecker_mul {m α r p : Type*} [Fintype m] [DecidableEq m]
    [Fintype α] [Fintype r] [Fintype p] (G₁ : Matrix α r ℝ) (A : Matrix (m × r) p ℝ)
    (Y : Matrix (m × α) p ℝ) :
    ‖Y - ((1 : Matrix m m ℝ) ⊗ₖ G₁) * A‖ ^ 2 =
      ∑ i : p, ‖colMat Y i - G₁ * colMat A i‖ ^ 2 := by
  rw [matrix_frobenius_norm_sq, Fintype.sum_prod_type]
  simp_rw [matrix_frobenius_norm_sq, Matrix.sub_apply, one_kronecker_mul_apply, colMat_apply]
  calc ∑ j : m, ∑ s : α, ∑ i : p, (Y (j, s) i - (G₁ * colMat A i) s j) ^ 2
      = ∑ j : m, ∑ i : p, ∑ s : α, (Y (j, s) i - (G₁ * colMat A i) s j) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : p, ∑ j : m, ∑ s : α, (Y (j, s) i - (G₁ * colMat A i) s j) ^ 2 := Finset.sum_comm
    _ = ∑ i : p, ∑ s : α, ∑ j : m, (Y (j, s) i - (G₁ * colMat A i) s j) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end ColumnSliceKronecker

section TTCoreTheory

variable {R : Type*} {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- A `d`-mode Tensor-Train (TT) core family with mode dimensions `n : Fin d → ℕ` and TT-ranks
`r : Fin (d + 1) → ℕ` satisfying the boundary conditions `r 0 = 1` and `r (Fin.last d) = 1`. -/
@[ext]
structure TTCore (R : Type*) {d : ℕ} (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) where
  /-- The `k`-th third-order TT-core of shape `r k × n k × r (k + 1)`. -/
  core : (k : Fin d) → Fin (r ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) → Fin (n k) →
    Fin (r ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) → R
  /-- Left boundary TT-rank equals `1`. -/
  rank_zero : r 0 = 1
  /-- Right boundary TT-rank equals `1`. -/
  rank_last : r (Fin.last d) = 1

/-- The 2nd unfolding `(𝒢_k)_{[2]} : Matrix (Fin (n k) × Fin (r k)) (Fin (r (k + 1))) R` of the
`k`-th TT-core in reverse-lexicographic index order matching `(1_{n_k} ⊗ₖ ·)`. -/
def TTCore.unfold2 (T : TTCore R n r) (k : Fin d) :
    Matrix (Fin (n k) × Fin (r ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (r ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) R :=
  Matrix.of fun p α' ↦ T.core k p.2 p.1 α'

/-- Definitional expansion of `Matrix.TTCore.unfold2`. -/
theorem TTCore.unfold2_def (T : TTCore R n r) (k : Fin d) :
    T.unfold2 k = Matrix.of fun p α' ↦ T.core k p.2 p.1 α' := by rfl

@[simp, grind =] theorem TTCore.unfold2_apply (T : TTCore R n r) (k : Fin d)
    (p : Fin (n k) × Fin (r ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (α' : Fin (r ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    T.unfold2 k p α' = T.core k p.2 p.1 α' := by rfl

/-- A TT-core family `T` is *left-orthogonal through prefix `q ≤ d`* if the first `q` core
unfoldings `T.unfold2 k` (`k < q`) have orthonormal columns. -/
def TTCore.IsLeftOrthogonalPrefix [Semiring R] (T : TTCore R n r) (q : ℕ) : Prop :=
  ∀ k : Fin d, k.val < q → (T.unfold2 k).IsOrthonormalCols

@[simp, grind =] theorem TTCore.isLeftOrthogonalPrefix_iff [Semiring R] (T : TTCore R n r) (q : ℕ) :
    T.IsLeftOrthogonalPrefix q ↔ ∀ k : Fin d, k.val < q → (T.unfold2 k).IsOrthonormalCols :=
  Iff.rfl

/-- Explicit rank-sum Tensor-Train reconstruction:
`ttReconstruct T I = ∑ α, ∏ k : Fin d, T.core k (α k.castSucc) (I k) (α k.succ)`. -/
def ttReconstruct [CommSemiring R] (T : TTCore R n r) (I : (k : Fin d) → Fin (n k)) : R :=
  ∑ α : (j : Fin (d + 1)) → Fin (r j),
    ∏ k : Fin d, T.core k (α ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (I k) (α ⟨k.val +
        1, Nat.succ_lt_succ k.isLt⟩)

/-- Definitional expansion of `Matrix.ttReconstruct`. -/
theorem ttReconstruct_def [CommSemiring R] (T : TTCore R n r) (I : (k : Fin d) → Fin (n k)) :
    ttReconstruct T I = ∑ α : (j : Fin (d + 1)) → Fin (r j),
      ∏ k : Fin d,
        T.core k (α ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (I k) (α ⟨k.val +
            1, Nat.succ_lt_succ k.isLt⟩) := by
  rfl

/-- Mode dimension profile `(n 0, …, n (m - 1), r m)` for the `m`-th partial left-contracted
TT tensor (`m ≤ d`). -/
def ttPrefixDim (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (m : ℕ) (hm : m ≤ d) : Fin (m + 1) → ℕ :=
  Fin.snoc (fun i : Fin m ↦ n ⟨i.val, by omega⟩) (r ⟨m, by omega⟩)

/-- Third-order array packaging the `m`-th TT-core `T.core ⟨m, hm⟩` as a tensor on `Fin 3`. -/
def TTCore.coreAsOrder3 (T : TTCore R n r) {m : ℕ} (hm : m < d) :
    ((j : Fin 3) → Fin (![r ⟨m, Nat.lt_succ_of_lt hm⟩, n ⟨m, hm⟩,
      r ⟨m + 1, Nat.succ_lt_succ hm⟩] j)) → R :=
  fun J ↦ T.core ⟨m, hm⟩ (J 0) (J 1) (J 2)

private lemma ttPrefixDim_append_eq (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) {m : ℕ} (hm : m < d) :
    (Fin.append (ttPrefixDim n r m (Nat.le_of_lt hm) ∘ (Fin.last m).succAbove)
      (![r ⟨m, Nat.lt_succ_of_lt hm⟩, n ⟨m, hm⟩, r ⟨m + 1, Nat.succ_lt_succ hm⟩] ∘
        (0 : Fin 3).succAbove)) = ttPrefixDim n r (m + 1) hm := by
  funext k; by_cases hk : k.val < m
  · have hka : k = Fin.castAdd 2 ⟨k.val, hk⟩ := by ext; rfl
    rw [hka, Fin.append_left]
    change ttPrefixDim n r m (Nat.le_of_lt hm) ((Fin.last m).succAbove ⟨k.val, hk⟩) =
      ttPrefixDim n r (m + 1) hm (Fin.castAdd 2 ⟨k.val, hk⟩)
    simp only [ttPrefixDim, Fin.snoc, Fin.succAbove, Fin.lt_def, Fin.val_last, hk, ↓reduceIte,
      Fin.val_castSucc, Fin.val_castAdd, Nat.lt_succ_of_lt hk, ↓reduceDIte, cast_eq]
    exact congrArg n (Fin.ext rfl)
  · by_cases hkm : k.val = m
    · have hka : k = Fin.natAdd m (0 : Fin 2) := by ext; dsimp; omega
      rw [hka, Fin.append_right]
      simp only [ttPrefixDim, Fin.snoc, Function.comp_apply, Fin.succAbove, Fin.val_natAdd,
        Fin.val_zero, add_zero, Nat.lt_succ_self, ↓reduceDIte, cast_eq]; rfl
    · have hka : k = Fin.natAdd m (1 : Fin 2) := by ext; dsimp; omega
      rw [hka, Fin.append_right]
      have hnot : ¬ (m + 1 < m + 1) := Nat.lt_irrefl _
      simp only [ttPrefixDim, Fin.snoc, Function.comp_apply, Fin.succAbove, Fin.val_natAdd,
        Fin.val_one, hnot, ↓reduceDIte, cast_eq]; rfl

/-- Sequential left-to-right `contractLastFirst` prefix contraction of a TT-core family `T` up to
step `m ≤ d`, yielding an order-`(m + 1)` tensor with mode profile `(n 0, …, n (m - 1), r m)`. -/
def ttSeqContractPrefix [Semiring R] (T : TTCore R n r) : (m : ℕ) → (hm : m ≤ d) →
    ((k : Fin (m + 1)) → Fin (ttPrefixDim n r m hm k)) → R
  | 0, _ => fun _ ↦ 1
  | m + 1, hm =>
      castDimTensor (ttPrefixDim_append_eq n r hm)
        (contractLastFirst (by simp [ttPrefixDim])
          (ttSeqContractPrefix T m (Nat.le_of_succ_le hm)) (T.coreAsOrder3 hm))

/-- Full sequential `contractLastFirst` Tensor-Train contraction, evaluating the
trailing singleton bond index `r (Fin.last d) = 1` of `ttSeqContractPrefix T d le_rfl`. -/
def ttSeqContract [Semiring R] (T : TTCore R n r) (I : (k : Fin d) → Fin (n k)) : R :=
  ttSeqContractPrefix T d le_rfl fun k ↦
    if hk : k.val < d then
      Fin.cast (by simp [ttPrefixDim, Fin.snoc, hk]) (I ⟨k.val, hk⟩)
    else
      Fin.cast (by
        have hkeq : k = Fin.last d := by ext; dsimp; omega
        subst hkeq; simp only [ttPrefixDim, Fin.snoc_last]; exact T.rank_last.symm) (0 : Fin 1)

private lemma ttSeqContractPrefix_eq_sum [CommSemiring R] (T : TTCore R n r) :
    ∀ (m : ℕ) (hm : m ≤ d) (I : (k : Fin (m + 1)) → Fin (ttPrefixDim n r m hm k)),
      ttSeqContractPrefix T m hm I =
        ∑ α : (j : Fin m) → Fin (r ⟨j.val, by omega⟩),
          ∏ k : Fin m, T.core ⟨k.val, by omega⟩ (α k)
            (Fin.cast (by simp [ttPrefixDim, Fin.snoc, k.isLt]) (I k.castSucc))
            (if hk : k.val + 1 < m then α ⟨k.val + 1, hk⟩
              else Fin.cast (by
                have hlast : (⟨m, by omega⟩ : Fin (d + 1)) = ⟨k.val + 1, by omega⟩ := by
                  ext; dsimp; omega
                simp [ttPrefixDim, hlast]) (I (Fin.last m))) := by
  intro m hm; induction m with
  | zero => intro I; simp [ttSeqContractPrefix]
  | succ m ih =>
    intro I; rw [ttSeqContractPrefix, castDimTensor_apply]
    change ∑ s : Fin (ttPrefixDim n r m (Nat.le_of_succ_le hm) (Fin.last m)),
      ttSeqContractPrefix T m (Nat.le_of_succ_le hm) _ * T.coreAsOrder3 hm _ = _
    let e : ((j : Fin (m + 1)) → Fin (r ⟨j.val, by omega⟩)) ≃
        Fin (r ⟨m, by omega⟩) × ((j : Fin m) → Fin (r ⟨j.val, by omega⟩)) :=
      { toFun := fun α ↦ (α (Fin.last m), fun j ↦ α j.castSucc)
        invFun := fun p j ↦ if hj : j.val < m then p.2 ⟨j.val, hj⟩
          else Fin.cast (congrArg r (Fin.ext (by dsimp; omega))) p.1
        left_inv := fun α ↦ by
          funext j; by_cases hj : j.val < m
          · simp only [hj, ↓reduceDIte]; rfl
          · simp only [hj, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
            exact fin_dep_val_eq α (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨s, α⟩ ↦ Prod.ext (Fin.ext (by simp)) (funext fun j ↦ by simp [j.isLt]) }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    let es : Fin (ttPrefixDim n r m (Nat.le_of_succ_le hm) (Fin.last m)) ≃ Fin (r ⟨m, by omega⟩) :=
      finCongr (by simp [ttPrefixDim])
    refine Fintype.sum_equiv es _ _ fun s ↦ ?_
    rw [ih (Nat.le_of_succ_le hm), Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fin.prod_univ_castSucc]; congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1
      · simp [e]
      · apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
        have h1 : (k.castSucc : Fin (m + 1)) = (Fin.last m).succAbove k := by
          ext; simp [Fin.succAbove, Fin.lt_def, k.isLt]
        rw [h1, Fin.insertNth_apply_succAbove]; simp only [Fin.val_cast]
        exact fin_dep_val_eq I (Fin.ext (by simp))
      · by_cases hkm : k.val + 1 < m
        · simp [e, hkm]
        · have hlt : k.castSucc.val + 1 < m + 1 := by dsimp; omega
          simp only [hkm, hlt, ↓reduceDIte]; apply Fin.ext
          rw [Fin.val_cast, Fin.insertNth_apply_same]; simp [e, hkm, es, finCongr]
    · simp only [TTCore.coreAsOrder3]
      have hnot : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
      simp only [hnot, ↓reduceDIte]
      let f := Fin.insertNth (α := fun j : Fin 3 ↦
            Fin (![r ⟨m, Nat.lt_succ_of_lt hm⟩, n ⟨m, hm⟩, r ⟨m + 1, Nat.succ_lt_succ hm⟩] j))
          0 (Fin.cast (by simp [ttPrefixDim]) s)
          (fun j ↦ Fin.cast (Fin.append_right _ _ j)
            (Fin.cast (congr_fun (ttPrefixDim_append_eq n r hm).symm (Fin.natAdd m j))
              (I (Fin.natAdd m j))))
      change T.core ⟨m, hm⟩ (f 0) (f 1) (f 2) = _
      have ha : f 0 = e.symm (es s, α) (Fin.last m) := by
        dsimp only [f]; rw [Fin.insertNth_apply_same]; apply Fin.ext; simp [e, es, finCongr]
      have hb : f 1 = Fin.cast (by simp [ttPrefixDim, Fin.snoc]) (I (Fin.last m).castSucc) := by
        apply Fin.ext; change (f ((0 : Fin 3).succAbove 0) : ℕ) = _
        dsimp only [f]; rw [Fin.insertNth_apply_succAbove]; simp only [Fin.val_cast]
        exact fin_dep_val_eq I (Fin.ext (by simp))
      have hc : f 2 = Fin.cast (by simp [ttPrefixDim]) (I (Fin.last (m + 1))) := by
        apply Fin.ext; change (f ((0 : Fin 3).succAbove 1) : ℕ) = _
        dsimp only [f]; rw [Fin.insertNth_apply_succAbove]; simp only [Fin.val_cast]
        exact fin_dep_val_eq I (Fin.ext (by simp))
      rw [ha, hb, hc]; rfl

/-- **Equivalence of rank-sum TT reconstruction and sequential `contractLastFirst`
contraction**. -/
theorem ttSeqContract_eq_ttReconstruct [CommSemiring R] (T : TTCore R n r)
    (I : (k : Fin d) → Fin (n k)) : ttSeqContract T I = ttReconstruct T I := by
  rw [ttSeqContract, ttSeqContractPrefix_eq_sum, ttReconstruct_def]
  let e : ((j : Fin d) → Fin (r ⟨j.val, by omega⟩)) ≃ ((j : Fin (d + 1)) → Fin (r j)) :=
    { toFun := fun α j ↦ if hj : j.val < d then α ⟨j.val, hj⟩
        else Fin.cast (by
          have hlast : j = Fin.last d := by ext; dsimp; omega
          rw [hlast, T.rank_last]) (0 : Fin 1)
      invFun := fun β j ↦ β j.castSucc
      left_inv := fun α ↦ by funext j; simp [j.isLt]
      right_inv := fun β ↦ by
        funext j; by_cases hj : j.val < d
        · simp only [hj, ↓reduceDIte]; rfl
        · simp only [hj, ↓reduceDIte]
          have hlast : j = Fin.last d := by ext; dsimp; omega
          subst hlast; apply Fin.ext
          have hval : (β (Fin.last d)).val < 1 := T.rank_last ▸ (β (Fin.last d)).isLt
          simp; omega }
  refine Fintype.sum_equiv e _ _ fun α ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1
  · simp [e, k.isLt]
  · apply Fin.ext; simp [k.isLt]
  · by_cases hk : k.val + 1 < d
    · simp [e, hk]
    · simp only [hk, ↓reduceDIte]; apply Fin.ext; simp [e, hk]

/-- Reverse-nested prefix index type `Fin (n (q - 1)) × (⋯ × (Fin (n 0) × Unit))` aligned with
cascaded left Kronecker products `(1_{n_{q-1}} ⊗ₖ ⋯ (1_{n_1} ⊗ₖ G₁) ⋯)`. -/
@[expose] def TTRevPrefixIdx (n : Fin d → ℕ) : (q : ℕ) → q ≤ d → Type
  | 0, _ => Unit
  | q + 1, hq => Fin (n ⟨q, hq⟩) × TTRevPrefixIdx n q (Nat.le_of_succ_le hq)

/-- `Fintype` instance for `Matrix.TTRevPrefixIdx`. -/
instance instFintypeTTRevPrefixIdx (n : Fin d → ℕ) :
    ∀ (q : ℕ) (hq : q ≤ d), Fintype (TTRevPrefixIdx n q hq)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | q + 1, hq =>
      let _ := instFintypeTTRevPrefixIdx n q (Nat.le_of_succ_le hq)
      inferInstanceAs (Fintype (Fin (n ⟨q, hq⟩) × TTRevPrefixIdx n q (Nat.le_of_succ_le hq)))

/-- Recursive cascaded left TT-chain matrix `Q_q` for `q ≤ d`:
`Q_0 = [1]` (size `1 × r_0`), `Q_{q+1} = (1_{n_q} ⊗ₖ Q_q) * (𝒢_q)_{[2]}`. -/
def ttLeftChain [Semiring R] (T : TTCore R n r) : (q : ℕ) → (hq : q ≤ d) →
    Matrix (TTRevPrefixIdx n q hq) (Fin (r ⟨q, Nat.lt_succ_of_le hq⟩)) R
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | q + 1, hq =>
      ((1 : Matrix (Fin (n ⟨q, hq⟩)) (Fin (n ⟨q, hq⟩)) R) ⊗ₖ
        ttLeftChain T q (Nat.le_of_succ_le hq)) * T.unfold2 ⟨q, hq⟩

@[simp, grind =] theorem ttLeftChain_zero [Semiring R] (T : TTCore R n r) (h₀ : 0 ≤ d) :
    ttLeftChain T 0 h₀ = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =] theorem ttLeftChain_succ [Semiring R] (T : TTCore R n r) (q : ℕ)
    (hq : q + 1 ≤ d) :
    ttLeftChain T (q + 1) hq =
      ((1 : Matrix (Fin (n ⟨q, hq⟩)) (Fin (n ⟨q, hq⟩)) R) ⊗ₖ
        ttLeftChain T q (Nat.le_of_succ_le hq)) * T.unfold2 ⟨q, hq⟩ := by rfl

/-- **Left-orthogonal TT-chain isometry theorem**: if the first `q` core unfoldings `(𝒢_j)_{[2]}`
have orthonormal columns, then the cascaded Kronecker chain matrix `ttLeftChain T q hq` has
orthonormal columns. -/
theorem isOrthonormalCols_ttLeftChain [CommSemiring R] (T : TTCore R n r) (q : ℕ) (hq : q ≤ d)
    (horth : T.IsLeftOrthogonalPrefix q) : (ttLeftChain T q hq).IsOrthonormalCols := by
  induction q with
  | zero =>
    rw [isOrthonormalCols_iff]; ext i j
    have hij : i = j := Fin.ext (by
      have hi : i.val < 1 := lt_of_lt_of_eq i.isLt T.rank_zero
      have hj : j.val < 1 := lt_of_lt_of_eq j.isLt T.rank_zero
      omega)
    subst hij; rw [ttLeftChain_zero, Matrix.mul_apply, Matrix.one_apply_eq]
    change ∑ _ : Unit, (1 : R) * 1 = 1; simp
  | succ q ih =>
    rw [ttLeftChain_succ]
    exact (ih (Nat.le_of_succ_le hq) fun k hk ↦ horth k (Nat.lt_succ_of_lt hk)).one_kronecker.mul
      (horth ⟨q, hq⟩ (Nat.lt_succ_self q))

end TTCoreTheory

/-! ### 3. Concrete 3D and 4D TT-dictionary unfolding identities -/

section ConcreteUnfoldings

variable {α₁ α₂ α₃ α₄ α₅ R : Type*} {n₁ n₂ n₃ r₁ r₂ r₃ k n_e n_p : ℕ}

/-- Mode-1 unfolding `𝒳_{[1]} : Matrix α₁ (α₂ × α₃) R` of a 3-way tensor `𝒳`. -/
def unfold3Mode1 (𝒳 : α₁ → α₂ → α₃ → R) : Matrix α₁ (α₂ × α₃) R :=
  Matrix.of fun i₁ p ↦ 𝒳 i₁ p.1 p.2

@[simp, grind =] theorem unfold3Mode1_apply (𝒳 : α₁ → α₂ → α₃ → R) (i₁ : α₁) (p : α₂ × α₃) :
    unfold3Mode1 𝒳 i₁ p = 𝒳 i₁ p.1 p.2 := by rfl

/-- Mode-2 unfolding `𝒢_{[2]} : Matrix (α₂ × α₁) α₃ R` of a 3-way tensor `𝒢` in reverse-lex
row order aligned with `1_{α₂} ⊗ₖ G₁`. -/
def unfold3Mode2 (𝒢 : α₁ → α₂ → α₃ → R) : Matrix (α₂ × α₁) α₃ R :=
  Matrix.of fun p i₃ ↦ 𝒢 p.2 p.1 i₃

@[simp, grind =] theorem unfold3Mode2_apply (𝒢 : α₁ → α₂ → α₃ → R) (p : α₂ × α₁) (i₃ : α₃) :
    unfold3Mode2 𝒢 p i₃ = 𝒢 p.2 p.1 i₃ := by rfl

/-- Mode-2 unfolding `𝒴_{[2]} : Matrix (α₂ × α₁) (α₃ × α₄) R` of a 4-way tensor `𝒴`. -/
def unfold4Mode2 (𝒴 : α₁ → α₂ → α₃ → α₄ → R) : Matrix (α₂ × α₁) (α₃ × α₄) R :=
  Matrix.of fun p q ↦ 𝒴 p.2 p.1 q.1 q.2

@[simp, grind =] theorem unfold4Mode2_apply (𝒴 : α₁ → α₂ → α₃ → α₄ → R) (p : α₂ × α₁)
    (q : α₃ × α₄) : unfold4Mode2 𝒴 p q = 𝒴 p.2 p.1 q.1 q.2 := by rfl

/-- Mode-3 unfolding `𝒟_{[3]} : Matrix (α₃ × (α₂ × α₁)) α₄ R` of a 4-way tensor `𝒟`. -/
def unfold4Mode3 (𝒟 : α₁ → α₂ → α₃ → α₄ → R) : Matrix (α₃ × (α₂ × α₁)) α₄ R :=
  Matrix.of fun p i₄ ↦ 𝒟 p.2.2 p.2.1 p.1 i₄

@[simp, grind =] theorem unfold4Mode3_apply (𝒟 : α₁ → α₂ → α₃ → α₄ → R) (p : α₃ × (α₂ × α₁))
    (i₄ : α₄) : unfold4Mode3 𝒟 p i₄ = 𝒟 p.2.2 p.2.1 p.1 i₄ := by rfl

/-- Mode-3 unfolding `𝒴_{[3]} : Matrix (α₃ × (α₂ × α₁)) (α₄ × α₅) R` of a 5-way tensor `𝒴`. -/
def unfold5Mode3 (𝒴 : α₁ → α₂ → α₃ → α₄ → α₅ → R) : Matrix (α₃ × (α₂ × α₁)) (α₄ × α₅) R :=
  Matrix.of fun p q ↦ 𝒴 p.2.2 p.2.1 p.1 q.1 q.2

@[simp, grind =] theorem unfold5Mode3_apply (𝒴 : α₁ → α₂ → α₃ → α₄ → α₅ → R)
    (p : α₃ × (α₂ × α₁)) (q : α₄ × α₅) :
    unfold5Mode3 𝒴 p q = 𝒴 p.2.2 p.2.1 p.1 q.1 q.2 := by rfl

/-- Reassociated mode-3 unfolding `Matrix ((α₃ × α₂) × α₁) (α₄ × α₅) R` of a 5-way tensor `𝒴`,
aligned directly with `(1_{α₃ × α₂} ⊗ₖ G₁)`. -/
def unfold5Mode3Assoc (𝒴 : α₁ → α₂ → α₃ → α₄ → α₅ → R) :
    Matrix ((α₃ × α₂) × α₁) (α₄ × α₅) R :=
  (unfold5Mode3 𝒴).submatrix (Equiv.prodAssoc α₃ α₂ α₁) id

/-- Definitional expansion of `Matrix.unfold5Mode3Assoc`. -/
theorem unfold5Mode3Assoc_def (𝒴 : α₁ → α₂ → α₃ → α₄ → α₅ → R) :
    unfold5Mode3Assoc 𝒴 = (unfold5Mode3 𝒴).submatrix (Equiv.prodAssoc α₃ α₂ α₁) id := by rfl

@[simp, grind =] theorem unfold5Mode3Assoc_apply (𝒴 : α₁ → α₂ → α₃ → α₄ → α₅ → R)
    (p : (α₃ × α₂) × α₁) (q : α₄ × α₅) :
    unfold5Mode3Assoc 𝒴 p q = 𝒴 p.2 p.1.2 p.1.1 q.1 q.2 := by rfl

/-- 3D TT-dictionary reconstruction `G₁ ×₂¹ 𝒢₂ ×₃¹ G₃` as a 3-way tensor of shape
`n₁ × n₂ × k`. -/
def ttDict3 [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R) (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R)
    (G₃ : Matrix (Fin r₂) (Fin k) R) (i₁ : Fin n₁) (i₂ : Fin n₂) (c : Fin k) : R :=
  ∑ α₁ : Fin r₁, ∑ α₂ : Fin r₂, G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * G₃ α₂ c

/-- Definitional expansion of `Matrix.ttDict3`. -/
theorem ttDict3_def [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R) (G₃ : Matrix (Fin r₂) (Fin k) R)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (c : Fin k) :
    ttDict3 G₁ 𝒢₂ G₃ i₁ i₂ c =
      ∑ α₁ : Fin r₁, ∑ α₂ : Fin r₂, G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * G₃ α₂ c := by rfl

/-- Last-first contraction `𝒟 ×₃¹ 𝒳` of a 3-way dictionary `𝒟` and a 3-way coefficient tensor `𝒳`,
producing a 4-way tensor of shape `n₁ × n₂ × n_e × n_p`. -/
def contract3x3LastFirst [Semiring R] (𝒟 : Fin n₁ → Fin n₂ → Fin k → R)
    (𝒳 : Fin k → Fin n_e → Fin n_p → R) (i₁ : Fin n₁) (i₂ : Fin n₂) (e : Fin n_e) (p : Fin n_p) :
    R :=
  ∑ c : Fin k, 𝒟 i₁ i₂ c * 𝒳 c e p

/-- Definitional expansion of `Matrix.contract3x3LastFirst`. -/
theorem contract3x3LastFirst_def [Semiring R] (𝒟 : Fin n₁ → Fin n₂ → Fin k → R)
    (𝒳 : Fin k → Fin n_e → Fin n_p → R) (i₁ : Fin n₁) (i₂ : Fin n₂) (e : Fin n_e) (p : Fin n_p) :
    contract3x3LastFirst 𝒟 𝒳 i₁ i₂ e p = ∑ c : Fin k, 𝒟 i₁ i₂ c * 𝒳 c e p := by rfl

/-- Mode-2 unfolding of `ttDict3 G₁ 𝒢₂ G₃` equals `(1_{n₂} ⊗ₖ G₁) * (𝒢₂)_{[2]} * G₃`. -/
theorem unfold3Mode2_ttDict3 [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R) (G₃ : Matrix (Fin r₂) (Fin k) R) :
    unfold3Mode2 (ttDict3 G₁ 𝒢₂ G₃) =
      ((1 : Matrix (Fin n₂) (Fin n₂) R) ⊗ₖ G₁) * unfold3Mode2 𝒢₂ * G₃ := by
  ext ⟨i₂, i₁⟩ c
  rw [unfold3Mode2_apply, ttDict3_def, Matrix.mul_apply]
  simp_rw [one_kronecker_mul_apply, Matrix.mul_apply, colMat_apply, unfold3Mode2_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Mode-2 unfolding of `contract3x3LastFirst 𝒟 𝒳` equals `𝒟_{[2]} * 𝒳_{[1]}`. -/
theorem unfold4Mode2_contract3x3LastFirst [Semiring R] (𝒟 : Fin n₁ → Fin n₂ → Fin k → R)
    (𝒳 : Fin k → Fin n_e → Fin n_p → R) :
    unfold4Mode2 (contract3x3LastFirst 𝒟 𝒳) = unfold3Mode2 𝒟 * unfold3Mode1 𝒳 := by
  ext ⟨i₂, i₁⟩ ⟨e, p⟩; simp [unfold4Mode2_apply, contract3x3LastFirst_def, Matrix.mul_apply]

/-- Tucker / `n`-mode product representation of 3D TT reconstruction:
`G₁ ×₂¹ 𝒢₂ ×₃¹ G₃ = 𝒢₂ ×₁ G₁ ×₃ G₃ᵀ` via `Matrix.modeProd`. -/
theorem ttDict3_eq_modeProd [CommSemiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R) (G₃ : Matrix (Fin r₂) (Fin k) R)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (c : Fin k) :
    ttDict3 G₁ 𝒢₂ G₃ i₁ i₂ c =
      modeProd (n := Function.update ![r₁, n₂, r₂] 0 n₁) (2 : Fin 3)
        (G₃ᵀ.submatrix id (Fin.cast (by simp : Function.update ![r₁, n₂, r₂] 0 n₁ 2 = r₂)))
        (modeProd (n := ![r₁, n₂, r₂]) (0 : Fin 3) G₁ (fun I ↦ 𝒢₂ (I 0) (I 1) (I 2)))
        (fun j ↦ match j with | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => c) := by
  let idx : (j : Fin 3) → Fin (Function.update (Function.update ![r₁, n₂, r₂] 0 n₁) 2 k j) :=
    fun j ↦ match j with | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => c
  have houter := modeProd_apply (n := Function.update ![r₁, n₂, r₂] 0 n₁) (2 : Fin 3)
    (G₃ᵀ.submatrix id (Fin.cast (by simp : Function.update ![r₁, n₂, r₂] 0 n₁ 2 = r₂)))
    (modeProd (n := ![r₁, n₂, r₂]) (0 : Fin 3) G₁ (fun I ↦ 𝒢₂ (I 0) (I 1) (I 2))) idx
  refine Eq.trans ?_ houter.symm
  rw [ttDict3_def, Finset.sum_comm]
  refine Fintype.sum_equiv
    (finCongr (by simp : Function.update ![r₁, n₂, r₂] 0 n₁ 2 = r₂)).symm _ _ fun α₂ ↦ ?_
  rw [modeProd_apply (n := ![r₁, n₂, r₂]) (0 : Fin 3) G₁ (fun I ↦ 𝒢₂ (I 0) (I 1) (I 2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  simp only [submatrix_apply, id_eq, transpose_apply, finCongr_symm, finCongr_apply]
  let u := updateModeIndex (2 : Fin 3) idx
    (Fin.cast (by simp : Function.update ![r₁, n₂, r₂] 0 n₁ 2 = r₂).symm α₂)
  have h1 : updateModeIndex (0 : Fin 3) u α₁ 0 = α₁ :=
    Fin.ext (congrArg Fin.val (updateModeIndex_same (n := ![r₁, n₂, r₂]) (0 : Fin 3) u α₁))
  have h2 : updateModeIndex (0 : Fin 3) u α₁ 1 = i₂ :=
    Fin.ext ((congrArg Fin.val (updateModeIndex_ne (n := ![r₁, n₂, r₂])
      (by decide : (1 : Fin 3) ≠ 0) u α₁)).trans (congrArg Fin.val
      (updateModeIndex_ne (n := Function.update ![r₁, n₂, r₂] 0 n₁)
        (by decide : (1 : Fin 3) ≠ 2) idx _)))
  have h3 : updateModeIndex (0 : Fin 3) u α₁ 2 = α₂ :=
    Fin.ext ((congrArg Fin.val (updateModeIndex_ne (n := ![r₁, n₂, r₂])
      (by decide : (2 : Fin 3) ≠ 0) u α₁)).trans (congrArg Fin.val
      (updateModeIndex_same (n := Function.update ![r₁, n₂, r₂] 0 n₁) (2 : Fin 3) idx _)))
  have hc1 : Fin.cast (by simp : Function.update ![r₁, n₂, r₂] 0 n₁ 2 = r₂)
      (Fin.cast (by simp : Function.update ![r₁, n₂, r₂] 0 n₁ 2 = r₂).symm α₂) = α₂ := Fin.ext rfl
  have hc2 : Fin.cast (Function.update_self (2 : Fin 3) k (Function.update ![r₁, n₂, r₂] 0 n₁))
      (idx 2) = c := Fin.ext rfl
  have hc3 : Fin.cast (Function.update_self (0 : Fin 3) n₁ ![r₁, n₂, r₂]) (u 0) = i₁ :=
    Fin.ext (by
      rw [Fin.val_cast]; dsimp only [u]
      rw [updateModeIndex_ne (by decide : (0 : Fin 3) ≠ 2)]; rfl)
  rw [h1, h2, h3, hc1, hc2, hc3]; ring

open scoped Matrix.Norms.Frobenius in
/-- **3D TT-dictionary Frobenius unfolding identity**:
`‖𝒴 - (G₁ ×₂¹ 𝒢₂ ×₃¹ G₃) ×₃¹ 𝒳‖_F = ‖𝒴_{[2]} - (1_{n₂} ⊗ₖ G₁) * (𝒢₂)_{[2]} * G₃ * 𝒳_{[1]}‖_F`. -/
theorem frobeniusNorm_sub_ttDict3_contract (𝒴 : Fin n₁ → Fin n₂ → Fin n_e → Fin n_p → ℝ)
    (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → ℝ)
    (G₃ : Matrix (Fin r₂) (Fin k) ℝ) (𝒳 : Fin k → Fin n_e → Fin n_p → ℝ) :
    Real.sqrt (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂, ∑ e : Fin n_e, ∑ p : Fin n_p,
        (𝒴 i₁ i₂ e p - contract3x3LastFirst (ttDict3 G₁ 𝒢₂ G₃) 𝒳 i₁ i₂ e p) ^ 2) =
      ‖unfold4Mode2 𝒴 -
        ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ G₁) * unfold3Mode2 𝒢₂ * G₃ * unfold3Mode1 𝒳‖ := by
  refine (Real.sqrt_eq_iff_eq_sq
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg _)).mpr ?_
  rw [← unfold3Mode2_ttDict3, ← unfold4Mode2_contract3x3LastFirst, matrix_frobenius_norm_sq,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.sub_apply, unfold4Mode2_apply]
  exact Finset.sum_comm

/-- When `G₁` and `(𝒢₂)_{[2]}` have orthonormal columns, `(1_{n₂} ⊗ₖ G₁) * (𝒢₂)_{[2]}` has
orthonormal columns. -/
theorem isOrthonormalCols_ttDict3_left [CommSemiring R] {G₁ : Matrix (Fin n₁) (Fin r₁) R}
    {𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R} (hG₁ : G₁.IsOrthonormalCols)
    (hG₂ : (unfold3Mode2 𝒢₂).IsOrthonormalCols) :
    (((1 : Matrix (Fin n₂) (Fin n₂) R) ⊗ₖ G₁) * unfold3Mode2 𝒢₂).IsOrthonormalCols :=
  hG₁.one_kronecker.mul hG₂

/-- For a 3D TT-dictionary, when `G₁` and `(𝒢₂)_{[2]}` have orthonormal columns, `𝒟_{[2]}` has
unit-norm columns if and only if `G₃` has unit-norm columns. -/
theorem ttDict3_unitCols_iff {G₁ : Matrix (Fin n₁) (Fin r₁) ℝ} {𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → ℝ}
    (G₃ : Matrix (Fin r₂) (Fin k) ℝ) (hG₁ : G₁.IsOrthonormalCols)
    (hG₂ : (unfold3Mode2 𝒢₂).IsOrthonormalCols) :
    (∀ c : Fin k, ∑ p : Fin n₂ × Fin n₁, (unfold3Mode2 (ttDict3 G₁ 𝒢₂ G₃) p c) ^ 2 = 1) ↔
      (∀ c : Fin k, ∑ α₂ : Fin r₂, (G₃ α₂ c) ^ 2 = 1) := by
  rw [unfold3Mode2_ttDict3]
  exact (isOrthonormalCols_ttDict3_left hG₁ hG₂).unitCols_mul_iff G₃

/-- 4D TT-dictionary reconstruction `G₁ ×₂¹ 𝒢₂ ×₃¹ 𝒢₃ ×₄¹ G₄` as a 4-way tensor of shape
`n₁ × n₂ × n₃ × k`. -/
def ttDict4 [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R) (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R)
    (𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → R) (G₄ : Matrix (Fin r₃) (Fin k) R)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) (c : Fin k) : R :=
  ∑ α₁ : Fin r₁, ∑ α₂ : Fin r₂, ∑ α₃ : Fin r₃,
    G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * 𝒢₃ α₂ i₃ α₃ * G₄ α₃ c

/-- Definitional expansion of `Matrix.ttDict4`. -/
theorem ttDict4_def [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R) (𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → R)
    (G₄ : Matrix (Fin r₃) (Fin k) R) (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) (c : Fin k) :
    ttDict4 G₁ 𝒢₂ 𝒢₃ G₄ i₁ i₂ i₃ c = ∑ α₁ : Fin r₁, ∑ α₂ : Fin r₂, ∑ α₃ : Fin r₃,
      G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * 𝒢₃ α₂ i₃ α₃ * G₄ α₃ c := by rfl

/-- Last-first contraction `𝒟 ×₄¹ 𝒳` of a 4-way dictionary `𝒟` and a 3-way coefficient tensor `𝒳`,
producing a 5-way tensor of shape `n₁ × n₂ × n₃ × n_e × n_p`. -/
def contract4x3LastFirst [Semiring R] (𝒟 : Fin n₁ → Fin n₂ → Fin n₃ → Fin k → R)
    (𝒳 : Fin k → Fin n_e → Fin n_p → R) (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃)
    (e : Fin n_e) (p : Fin n_p) : R :=
  ∑ c : Fin k, 𝒟 i₁ i₂ i₃ c * 𝒳 c e p

/-- Definitional expansion of `Matrix.contract4x3LastFirst`. -/
theorem contract4x3LastFirst_def [Semiring R] (𝒟 : Fin n₁ → Fin n₂ → Fin n₃ → Fin k → R)
    (𝒳 : Fin k → Fin n_e → Fin n_p → R) (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃)
    (e : Fin n_e) (p : Fin n_p) :
    contract4x3LastFirst 𝒟 𝒳 i₁ i₂ i₃ e p = ∑ c : Fin k, 𝒟 i₁ i₂ i₃ c * 𝒳 c e p := by rfl

/-- Mode-3 unfolding of `ttDict4 G₁ 𝒢₂ 𝒢₃ G₄` equals
`(1_{n₃} ⊗ₖ (1_{n₂} ⊗ₖ G₁)) * (1_{n₃} ⊗ₖ (𝒢₂)_{[2]}) * (𝒢₃)_{[2]} * G₄`. -/
theorem unfold4Mode3_ttDict4 [CommSemiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R) (𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → R)
    (G₄ : Matrix (Fin r₃) (Fin k) R) :
    unfold4Mode3 (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) =
      ((1 : Matrix (Fin n₃) (Fin n₃) R) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) R) ⊗ₖ G₁)) *
        ((1 : Matrix (Fin n₃) (Fin n₃) R) ⊗ₖ unfold3Mode2 𝒢₂) *
        unfold3Mode2 𝒢₃ * G₄ := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
  ext ⟨i₃, i₂, i₁⟩ c
  rw [unfold4Mode3_apply, ttDict4_def, Matrix.mul_apply]
  simp_rw [one_kronecker_mul_apply]
  conv_rhs => enter [2, α₃, 1]; rw [Matrix.mul_apply]
  simp_rw [one_kronecker_mul_apply, Matrix.mul_apply, colMat_apply, unfold3Mode2_apply,
    Finset.sum_mul]
  calc ∑ α₁ : Fin r₁, ∑ α₂ : Fin r₂, ∑ α₃ : Fin r₃,
          G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * 𝒢₃ α₂ i₃ α₃ * G₄ α₃ c
      = ∑ α₂ : Fin r₂, ∑ α₁ : Fin r₁, ∑ α₃ : Fin r₃,
          G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * 𝒢₃ α₂ i₃ α₃ * G₄ α₃ c := Finset.sum_comm
    _ = ∑ α₂ : Fin r₂, ∑ α₃ : Fin r₃, ∑ α₁ : Fin r₁,
          G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * 𝒢₃ α₂ i₃ α₃ * G₄ α₃ c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ α₃ : Fin r₃, ∑ α₂ : Fin r₂, ∑ α₁ : Fin r₁,
          G₁ i₁ α₁ * 𝒢₂ α₁ i₂ α₂ * 𝒢₃ α₂ i₃ α₃ * G₄ α₃ c := Finset.sum_comm

/-- Mode-3 unfolding of `contract4x3LastFirst 𝒟 𝒳` equals `𝒟_{[3]} * 𝒳_{[1]}`. -/
theorem unfold5Mode3_contract4x3LastFirst [Semiring R]
    (𝒟 : Fin n₁ → Fin n₂ → Fin n₃ → Fin k → R) (𝒳 : Fin k → Fin n_e → Fin n_p → R) :
    unfold5Mode3 (contract4x3LastFirst 𝒟 𝒳) = unfold4Mode3 𝒟 * unfold3Mode1 𝒳 := by
  ext ⟨i₃, i₂, i₁⟩ ⟨e, p⟩; simp [unfold5Mode3_apply, contract4x3LastFirst_def, Matrix.mul_apply]

open scoped Matrix.Norms.Frobenius in
/-- **4D TT-dictionary Frobenius unfolding identity**:
`‖𝒴 - (G₁ ×₂¹ 𝒢₂ ×₃¹ 𝒢₃ ×₄¹ G₄) ×₄¹ 𝒳‖_F =`
`‖𝒴_{[3]} - (1_{n₃} ⊗ₖ (1_{n₂} ⊗ₖ G₁)) * (1_{n₃} ⊗ₖ (𝒢₂)_{[2]}) * (𝒢₃)_{[2]} * G₄ * 𝒳_{[1]}‖_F`. -/
theorem frobeniusNorm_sub_ttDict4_contract
    (𝒴 : Fin n₁ → Fin n₂ → Fin n₃ → Fin n_e → Fin n_p → ℝ)
    (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → ℝ)
    (𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → ℝ) (G₄ : Matrix (Fin r₃) (Fin k) ℝ)
    (𝒳 : Fin k → Fin n_e → Fin n_p → ℝ) :
    Real.sqrt (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂, ∑ i₃ : Fin n₃, ∑ e : Fin n_e, ∑ p : Fin n_p,
        (𝒴 i₁ i₂ i₃ e p - contract4x3LastFirst (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) 𝒳 i₁ i₂ i₃ e p) ^ 2) =
      ‖unfold5Mode3 𝒴 -
        ((1 : Matrix (Fin n₃) (Fin n₃) ℝ) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ G₁)) *
          ((1 : Matrix (Fin n₃) (Fin n₃) ℝ) ⊗ₖ unfold3Mode2 𝒢₂) *
          unfold3Mode2 𝒢₃ * G₄ * unfold3Mode1 𝒳‖ := by
  refine (Real.sqrt_eq_iff_eq_sq
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (norm_nonneg _)).mpr ?_
  rw [← unfold4Mode3_ttDict4, ← unfold5Mode3_contract4x3LastFirst, matrix_frobenius_norm_sq,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.sub_apply, unfold5Mode3_apply]
  calc ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂, ∑ i₃ : Fin n₃, ∑ e : Fin n_e, ∑ p : Fin n_p,
          (𝒴 i₁ i₂ i₃ e p - contract4x3LastFirst (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) 𝒳 i₁ i₂ i₃ e p) ^ 2
      = ∑ i₁ : Fin n₁, ∑ i₃ : Fin n₃, ∑ i₂ : Fin n₂, ∑ e : Fin n_e, ∑ p : Fin n_p,
          (𝒴 i₁ i₂ i₃ e p - contract4x3LastFirst (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) 𝒳 i₁ i₂ i₃ e p) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i₃ : Fin n₃, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂, ∑ e : Fin n_e, ∑ p : Fin n_p,
          (𝒴 i₁ i₂ i₃ e p - contract4x3LastFirst (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) 𝒳 i₁ i₂ i₃ e p) ^ 2 :=
        Finset.sum_comm
    _ = ∑ i₃ : Fin n₃, ∑ i₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ e : Fin n_e, ∑ p : Fin n_p,
          (𝒴 i₁ i₂ i₃ e p - contract4x3LastFirst (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) 𝒳 i₁ i₂ i₃ e p) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
/-- Reassociated 4D TT-dictionary Frobenius identity isolating `(1_{n₃ × n₂} ⊗ₖ G₁)` on the left for
direct column-slice Kronecker reduction (`Matrix.frobenius_norm_sq_sub_one_kronecker_mul`). -/
theorem frobeniusNorm_sub_ttDict4_contract_assoc
    (𝒴 : Fin n₁ → Fin n₂ → Fin n₃ → Fin n_e → Fin n_p → ℝ)
    (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → ℝ)
    (𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → ℝ) (G₄ : Matrix (Fin r₃) (Fin k) ℝ)
    (𝒳 : Fin k → Fin n_e → Fin n_p → ℝ) :
    Real.sqrt (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂, ∑ i₃ : Fin n₃, ∑ e : Fin n_e, ∑ p : Fin n_p,
        (𝒴 i₁ i₂ i₃ e p - contract4x3LastFirst (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) 𝒳 i₁ i₂ i₃ e p) ^ 2) =
      ‖unfold5Mode3Assoc 𝒴 -
        ((1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℝ) ⊗ₖ G₁) *
          (((1 : Matrix (Fin n₃) (Fin n₃) ℝ) ⊗ₖ unfold3Mode2 𝒢₂) *
            unfold3Mode2 𝒢₃ * G₄ * unfold3Mode1 𝒳).submatrix
            (Equiv.prodAssoc (Fin n₃) (Fin n₂) (Fin r₁)) id‖ := by
  rw [frobeniusNorm_sub_ttDict4_contract]
  have hreassoc_gen : ∀ (M : Matrix (Fin n₃ × (Fin n₂ × Fin r₁)) (Fin n_e × Fin n_p) ℝ),
      (((1 : Matrix (Fin n₃) (Fin n₃) ℝ) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ G₁)) * M).submatrix
        (Equiv.prodAssoc (Fin n₃) (Fin n₂) (Fin n₁)) id =
      ((1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℝ) ⊗ₖ G₁) *
        M.submatrix (Equiv.prodAssoc (Fin n₃) (Fin n₂) (Fin r₁)) id := fun M ↦ by
    ext ⟨⟨i₃, i₂⟩, i₁⟩ q
    simp only [submatrix_apply, id_eq, Equiv.prodAssoc_apply, Matrix.mul_apply]
    refine ((Equiv.prodAssoc (Fin n₃) (Fin n₂) (Fin r₁)).sum_comp _).symm.trans ?_
    refine Finset.sum_congr rfl fun ⟨⟨j₃, j₂⟩, α₁⟩ _ ↦ ?_
    simp only [Equiv.prodAssoc_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h3 : i₃ = j₃ <;> by_cases h2 : i₂ = j₂ <;> simp [h3, h2]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [unfold5Mode3Assoc_def, ← hreassoc_gen, matrix_frobenius_norm_sq, matrix_frobenius_norm_sq]
  simp only [Matrix.mul_assoc]
  exact ((Equiv.prodAssoc (Fin n₃) (Fin n₂) (Fin n₁)).sum_comp _).symm

/-- When `G₁`, `(𝒢₂)_{[2]}`, and `(𝒢₃)_{[2]}` have orthonormal columns, the 4D left TT-chain
product `(1_{n₃} ⊗ₖ (1_{n₂} ⊗ₖ G₁)) * (1_{n₃} ⊗ₖ (𝒢₂)_{[2]}) * (𝒢₃)_{[2]}` has orthonormal
columns. -/
theorem isOrthonormalCols_ttDict4_left [CommSemiring R] {G₁ : Matrix (Fin n₁) (Fin r₁) R}
    {𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → R} {𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → R}
    (hG₁ : G₁.IsOrthonormalCols) (hG₂ : (unfold3Mode2 𝒢₂).IsOrthonormalCols)
    (hG₃ : (unfold3Mode2 𝒢₃).IsOrthonormalCols) :
    (((1 : Matrix (Fin n₃) (Fin n₃) R) ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) R) ⊗ₖ G₁)) *
      ((1 : Matrix (Fin n₃) (Fin n₃) R) ⊗ₖ unfold3Mode2 𝒢₂) *
      unfold3Mode2 𝒢₃).IsOrthonormalCols :=
  (hG₁.one_kronecker.one_kronecker.mul hG₂.one_kronecker).mul hG₃

/-- For a 4D TT-dictionary, when `G₁`, `(𝒢₂)_{[2]}`, and `(𝒢₃)_{[2]}` have orthonormal columns,
`𝒟_{[3]}` has unit-norm columns if and only if `G₄` has unit-norm columns. -/
theorem ttDict4_unitCols_iff {G₁ : Matrix (Fin n₁) (Fin r₁) ℝ} {𝒢₂ : Fin r₁ → Fin n₂ → Fin r₂ → ℝ}
    {𝒢₃ : Fin r₂ → Fin n₃ → Fin r₃ → ℝ} (G₄ : Matrix (Fin r₃) (Fin k) ℝ)
    (hG₁ : G₁.IsOrthonormalCols) (hG₂ : (unfold3Mode2 𝒢₂).IsOrthonormalCols)
    (hG₃ : (unfold3Mode2 𝒢₃).IsOrthonormalCols) :
    (∀ c : Fin k, ∑ p : Fin n₃ × (Fin n₂ × Fin n₁),
        (unfold4Mode3 (ttDict4 G₁ 𝒢₂ 𝒢₃ G₄) p c) ^ 2 = 1) ↔
      (∀ c : Fin k, ∑ α₃ : Fin r₃, (G₄ α₃ c) ^ 2 = 1) := by
  rw [unfold4Mode3_ttDict4]
  exact (isOrthonormalCols_ttDict4_left hG₁ hG₂ hG₃).unitCols_mul_iff G₄

end ConcreteUnfoldings

/-! ### 4. Concrete `2 × 2 × 2` TT-decomposition non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Explicit nontrivial left-orthogonal `2 × 2 × 2` TT-core family with TT-ranks `(1, 2, 2, 1)`
built from `Matrix.givensFinTwo`. -/
noncomputable def ttCoreWitness222 : TTCore ℝ (fun _ : Fin 3 ↦ 2) ![1, 2, 2, 1] where
  core k := match k with
    | ⟨0, _⟩ => fun _ i₁ α₁ ↦ givensFinTwo i₁ α₁
    | ⟨1, _⟩ => fun α₁ i₂ α₂ ↦ if i₂.val = 0 then givensFinTwo α₁ α₂ else 0
    | ⟨2, _⟩ => fun α₂ _ _ ↦ if α₂.val = 0 then 1 else 0
  rank_zero := rfl
  rank_last := rfl

/-- The first two cores of `Matrix.ttCoreWitness222` are left-orthogonal. -/
theorem isLeftOrthogonalPrefix_ttCoreWitness222 : ttCoreWitness222.IsLeftOrthogonalPrefix 2 := by
  have hG : ∀ i' j' : Fin 2,
      ∑ x : Fin 2, givensFinTwo x i' * givensFinTwo x j' =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i' j' := fun i' j' ↦ by
    simpa only [Matrix.mul_apply, transpose_apply] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp isOrthonormalCols_givensFinTwo) i') j'
  intro k hk
  match k with
  | ⟨0, _⟩ =>
    rw [isOrthonormalCols_iff]; ext i j
    let i' : Fin 2 := i; let j' : Fin 2 := j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change ∑ x : Fin 2, ∑ _ : Fin 1, givensFinTwo x i' * givensFinTwo x j' =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i' j'
    simpa only [Fin.sum_univ_one] using hG i' j'
  | ⟨1, _⟩ =>
    rw [isOrthonormalCols_iff]; ext i j
    let i' : Fin 2 := i; let j' : Fin 2 := j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change ∑ x : Fin 2, ∑ y : Fin 2,
        (if x.val = 0 then givensFinTwo y i' else 0) * (if x.val =
            0 then givensFinTwo y j' else 0) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i' j'
    rw [Fin.sum_univ_two]
    simpa only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, mul_zero,
      Finset.sum_const_zero, add_zero] using hG i' j'
  | ⟨2, _⟩ => simp at hk

/-- Positive non-vacuity witness: there exists a `2 × 2 × 2` TT-core family with ranks
`(1, 2, 2, 1)` whose first two cores are left-orthogonal, whose left TT-chain has orthonormal
columns, and whose reconstructed tensor is nonzero. -/
theorem exists_leftOrthogonal_ttCore_222 :
    ∃ T : TTCore ℝ (fun _ : Fin 3 ↦ 2) ![1, 2, 2, 1],
      T.IsLeftOrthogonalPrefix 2 ∧
      (ttLeftChain T 2 (by decide)).IsOrthonormalCols ∧
      ttReconstruct T ≠ 0 := by
  refine ⟨ttCoreWitness222, isLeftOrthogonalPrefix_ttCoreWitness222,
    isOrthonormalCols_ttLeftChain ttCoreWitness222 2 (by decide)
      isLeftOrthogonalPrefix_ttCoreWitness222, ?_⟩
  intro hzero
  have h0 : ttReconstruct ttCoreWitness222 (fun _ ↦ 0) = 0 := congr_fun hzero (fun _ ↦ 0)
  rw [ttReconstruct_def] at h0
  let e : ((j : Fin 4) → Fin (![1, 2, 2, 1] j)) ≃ Fin 2 × Fin 2 :=
    { toFun := fun α ↦ (α 1, α 2)
      invFun := fun p j ↦ match j with
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
        | ⟨1, _⟩ => p.1
        | ⟨2, _⟩ => p.2
        | ⟨3, _⟩ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun α ↦ by
        funext j; match j with
        | ⟨0, _⟩ => apply Fin.ext; exact (Nat.lt_one_iff.mp (α ⟨0, by decide⟩).isLt).symm
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => apply Fin.ext; exact (Nat.lt_one_iff.mp (α ⟨3, by decide⟩).isLt).symm
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type] at h0
  simp only [Fin.prod_univ_three, Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk, ttCoreWitness222,
    Fin.val_zero, Fin.val_one, ↓reduceIte, givensFinTwo_def, of_apply,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0
  norm_num at h0

/-- Negative non-tautology witness: the zero `2 × 2 × 2` TT-core family fails
`IsLeftOrthogonalPrefix 2`. -/
theorem exists_not_leftOrthogonal_ttCore_222 :
    ∃ T : TTCore ℝ (fun _ : Fin 3 ↦ 2) ![1, 2, 2, 1], ¬ T.IsLeftOrthogonalPrefix 2 := by
  refine ⟨⟨fun _ _ _ _ ↦ 0, rfl, rfl⟩, fun h ↦ ?_⟩
  have h0 := isOrthonormalCols_iff.mp (h 0 (by decide))
  have h00 := congr_fun (congr_fun h0 ⟨0, by decide⟩) ⟨0, by decide⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h00
  change (∑ _ : Fin 2, ∑ _ : Fin 1, (0 : ℝ) * 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h00
  simp at h00

end Witnesses

end Matrix
