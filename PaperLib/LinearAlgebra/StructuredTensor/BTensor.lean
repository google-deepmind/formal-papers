module

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance

/-!
# B-Tensors, B₀-Tensors, and Yuan–You Structural Decomposition

Theory of Song–Qi $B$-tensors and $B_0$-tensors on real cubic tensors
`CubicTensor m n ℝ := (Fin m → Fin n) → ℝ`, building on `StructuredTensor.Dominance`.

## Main declarations

* **Predicates and basic algebraic closure**: `CubicTensor.IsBTensor`, `CubicTensor.IsB0Tensor`
  (`_def`, `@[grind =]` `_iff`, `_iff_mul`, `rowSum_pos`, `rowSum_nonneg`, `offDiag_lt`,
  `offDiag_le`, `isB0Tensor_zero`, `isBTensor_identity`, `isB0Tensor_identity`,
  `isB0Tensor_allOne`, `isBTensor_add`, `isB0Tensor_add`, `isBTensor_add_of_isB0Tensor`,
  `isBTensor_smul_iff`, `isB0Tensor_smul_iff`, `IsB0Tensor.smul`, `rowSum_two_eq_sum`,
  `isBTensor_two_iff`, `isB0Tensor_two_iff`).
* **$Z$-tensor equivalence (Song–Qi Theorem 8) and Peña's order-2 inclusions**:
  `CubicTensor.IsZTensor.isBTensor_iff_forall_rowSum_pos`,
  `CubicTensor.IsZTensor.isBTensor_iff_isStrictlyDiagDominant`,
  `CubicTensor.IsZTensor.isB0Tensor_iff_forall_rowSum_nonneg`,
  `CubicTensor.IsZTensor.isB0Tensor_iff_isDiagDominant`,
  `CubicTensor.IsZTensor.isPTensor_of_isBTensor`,
  `CubicTensor.IsZTensor.isP0Tensor_of_isB0Tensor`,
  `CubicTensor.isP0Tensor_two_iff_forall_principalMinor_nonneg`,
  `CubicTensor.IsB0Tensor.isP0Tensor_two`, `CubicTensor.IsBTensor.isPTensor_two`,
  `CubicTensor.IsBTensor.isPMatrix_toMatrix`,
  `CubicTensor.IsB0Tensor.principalMinor_nonneg_toMatrix`.
* **Positive-off-diagonal symmetry, Yuan–You decomposition, and Song–Qi Theorem 4**:
  `CubicTensor.IsPosOffDiagSymmetric` (`_def`, `@[grind =]` `_iff`,
  `IsSymmetric.isPosOffDiagSymmetric`, `IsZTensor.isPosOffDiagSymmetric`),
  `CubicTensor.posOffDiagRows` (`_def`, `@[simp, grind =]` `mem_posOffDiagRows`,
  `posOffDiagRows_eq_empty_iff_isZTensor`),
  `CubicTensor.IsPosOffDiagSymmetric.decomp_of_isB0Tensor`,
  `CubicTensor.IsPosOffDiagSymmetric.decomp_of_isBTensor`,
  `CubicTensor.IsSymmetric.of_eq_add_sum_partiallyAllOne`,
  `CubicTensor.IsSymmetric.isPosSemidef_of_isB0Tensor`,
  `CubicTensor.IsSymmetric.isP0Tensor_of_isB0Tensor`,
  `CubicTensor.IsSymmetric.isPosDef_of_isBTensor`, `CubicTensor.IsSymmetric.isPTensor_of_isBTensor`.
* **Sharpness and counterexample witnesses**: `CubicTensor.not_isB0Tensor_partiallyAllOne`,
  `CubicTensor.isB0Tensor_partiallyAllOne_singleton`,
  `CubicTensor.not_isB0Tensor_partiallyAllOne_fin_three`,
  `CubicTensor.posOffDiagSymmNonSymmWitness`, `CubicTensor.posOffDiagSymmNonSymmWitness_decomp`,
  `CubicTensor.yuanYouQuarticWitness`, `CubicTensor.not_isP0Tensor_identity_three_two`, and
  positive, negative, and separation `exists_*` witnesses across orders `2`, `3`, and `4`.

## References

* Pingzhi Yuan, Lihua You, *Some remarks on P, P_0, B and B_0 tensors*, arXiv:1405.1288 (2014)
  (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix

namespace CubicTensor

/-! ### Private combinatorial, order-2, and matrix helpers -/

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma exists_ne_of_ne_const {m n : ℕ} {idx : Fin m → Fin n} {i : Fin n} {k₀ : Fin m}
    (hk₀ : idx k₀ = i) (hne : idx ≠ fun _ ↦ i) : ∃ j k : Fin m, idx j ≠ idx k := by
  by_contra hall; push Not at hall
  exact hne (funext fun j ↦ (hall j k₀).trans hk₀)

private lemma ne_const_of_exists_ne {m n : ℕ} {idx : Fin m → Fin n} {i : Fin n}
    (hne : ∃ j k : Fin m, idx j ≠ idx k) : idx ≠ fun _ ↦ i := by
  intro h; rcases hne with ⟨j, k, hjk⟩; apply hjk; simp [h]

private def pairIdxEquiv (n : ℕ) : (Fin 2 → Fin n) ≃ Fin n × Fin n where
  toFun idx := (idx 0, idx 1)
  invFun p := ![p.1, p.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private def quadIdxEquiv (n : ℕ) : (Fin 4 → Fin n) ≃ Fin n × Fin n × Fin n × Fin n where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private lemma fin_two_ne_const_iff {n : ℕ} (i j : Fin n) :
    (![i, j] : Fin 2 → Fin n) ≠ (fun _ ↦ i) ↔ j ≠ i := by
  constructor
  · intro hne hj; apply hne; funext k; fin_cases k <;> simp [hj]
  · intro hji heq; exact hji (by simpa using congrFun heq 1)

private lemma sum_fin4_head_eq {n : ℕ} (h4 : 0 < 4) (i : Fin n) (F : (Fin 4 → Fin n) → ℝ) :
    (∑ idx : Fin 4 → Fin n, if idx ⟨0, h4⟩ = i then F idx else 0) =
      ∑ p : Fin n × Fin n × Fin n, F ![i, p.1, p.2.1, p.2.2] := by
  rw [← Equiv.sum_comp (quadIdxEquiv n).symm, Fintype.sum_prod_type]
  have hsymm (a c d f : Fin n) : (quadIdxEquiv n).symm (a, c, d, f) = ![a, c, d, f] := rfl
  simp_rw [hsymm, Fin.zero_eta]
  rw [Finset.sum_eq_single i]
  · simp [Fintype.sum_prod_type]
  · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma det_add_smul_one_pos_of_principalMinor_nonneg {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ s : Finset (Fin n), s.Nonempty → 0 ≤ M.principalMinor s)
    {ε : ℝ} (hε : 0 < ε) (s : Finset (Fin n)) :
    0 < (M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).principalMinor s := by
  let MS : Matrix s s ℝ := M.submatrix Subtype.val Subtype.val
  have hsub : (M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).principalMinor s =
      ((Matrix.scalar s) ε - (-MS)).det := by
    rw [Matrix.principalMinor_def]
    congr 1; ext a b
    by_cases hab : a = b
    · subst hab; simp [MS, Matrix.scalar_apply]; ring
    · simp [MS, Matrix.scalar_apply, hab, Subtype.coe_ne_coe.mpr hab]
  rw [hsub, ← Matrix.eval_charpoly (-MS) ε]
  have hdeg : (-MS).charpoly.natDegree < Fintype.card s + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; omega
  rw [Polynomial.eval_eq_sum_range' hdeg,
    ← Finset.sum_range_reflect (fun j ↦ (-MS).charpoly.coeff j * ε ^ j) (Fintype.card s + 1)]
  have hcoeff (k : ℕ) (hk : k ≤ Fintype.card s) :
      (-MS).charpoly.coeff (Fintype.card s + 1 - 1 - k) = MS.principalMinorSum k := by
    rw [Nat.add_sub_cancel,
      Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (-MS) hk,
      Matrix.principalMinorSum_def, Matrix.principalMinorSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
    rw [show (-MS : Matrix s s ℝ) = (-1 : ℝ) • MS by simp, Matrix.principalMinor_smul, hcard,
      ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [Finset.sum_range_succ']
  have h0 : (-MS).charpoly.coeff (Fintype.card s + 1 - 1 - 0) *
      ε ^ (Fintype.card s + 1 - 1 - 0) = ε ^ Fintype.card s := by
    rw [hcoeff 0 (Nat.zero_le _), Nat.add_sub_cancel, Nat.sub_zero,
      Matrix.principalMinorSum_zero, one_mul]
  have hrest : 0 ≤ ∑ k ∈ Finset.range (Fintype.card s),
      (-MS).charpoly.coeff (Fintype.card s + 1 - 1 - (k + 1)) *
        ε ^ (Fintype.card s + 1 - 1 - (k + 1)) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_le : k + 1 ≤ Fintype.card s := Finset.mem_range.mp hk
    rw [hcoeff (k + 1) hk_le]
    refine mul_nonneg ?_ (pow_nonneg hε.le _)
    rw [Matrix.principalMinorSum_def]
    refine Finset.sum_nonneg fun t ht ↦ ?_
    have ht_ne : t.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; omega)
    let emb : s ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hpm : MS.principalMinor t = M.principalMinor (t.map emb) :=
      Matrix.principalMinor_submatrix M emb t
    rw [hpm]; exact hM _ (Finset.Nonempty.map ht_ne)
  rw [h0]; exact add_pos_of_nonneg_of_pos hrest (pow_pos hε _)

/-! ### Section 1: B-tensors and B₀-tensors -/

section BTensors
variable {m n : ℕ}

/-- A real cubic tensor `A : CubicTensor m n ℝ` is a **B-tensor** if every mode-0 row sum
`A.rowSum i` is strictly positive and dominates every off-diagonal entry in row `i` scaled by
`n ^ (m - 1)` (`A idx < A.rowSum i / (n : ℝ) ^ (m - 1)`). -/
@[expose] def IsBTensor (A : CubicTensor m n ℝ) : Prop :=
  ∀ i : Fin n, 0 < A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
    idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → A idx < A.rowSum i / (n : ℝ) ^ (m - 1)

/-- Definitional expansion of `CubicTensor.IsBTensor`. -/
theorem isBTensor_def (A : CubicTensor m n ℝ) :
    A.IsBTensor = (∀ i : Fin n, 0 < A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
      idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → A idx < A.rowSum i / (n : ℝ) ^ (m - 1)) := rfl

/-- Characterization of `CubicTensor.IsBTensor`. -/
@[grind =] theorem isBTensor_iff (A : CubicTensor m n ℝ) :
    A.IsBTensor ↔ ∀ i : Fin n, 0 < A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
      idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → A idx < A.rowSum i / (n : ℝ) ^ (m - 1) := Iff.rfl

/-- A real cubic tensor `A : CubicTensor m n ℝ` is a **B₀-tensor** if every mode-0 row sum
`A.rowSum i` is nonnegative and satisfies `A idx ≤ A.rowSum i / (n : ℝ) ^ (m - 1)` for every
off-diagonal entry in row `i`. -/
@[expose] def IsB0Tensor (A : CubicTensor m n ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
    idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → A idx ≤ A.rowSum i / (n : ℝ) ^ (m - 1)

/-- Definitional expansion of `CubicTensor.IsB0Tensor`. -/
theorem isB0Tensor_def (A : CubicTensor m n ℝ) :
    A.IsB0Tensor = (∀ i : Fin n, 0 ≤ A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
      idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → A idx ≤ A.rowSum i / (n : ℝ) ^ (m - 1)) := rfl

/-- Characterization of `CubicTensor.IsB0Tensor`. -/
@[grind =] theorem isB0Tensor_iff (A : CubicTensor m n ℝ) :
    A.IsB0Tensor ↔ ∀ i : Fin n, 0 ≤ A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
      idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → A idx ≤ A.rowSum i / (n : ℝ) ^ (m - 1) := Iff.rfl

/-- Denominator-cleared characterization of `IsBTensor` (safe since `i : Fin n` implies `n > 0`). -/
theorem isBTensor_iff_mul (A : CubicTensor m n ℝ) :
    A.IsBTensor ↔ ∀ i : Fin n, 0 < A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
      idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → (n : ℝ) ^ (m - 1) * A idx < A.rowSum i := by
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ?_
  have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
  exact forall₄_congr fun _ _ _ _ ↦ by rw [lt_div_iff₀ hpow, mul_comm]

/-- Denominator-cleared characterization of `IsB0Tensor` (safe since `i : Fin n` gives `n > 0`). -/
theorem isB0Tensor_iff_mul (A : CubicTensor m n ℝ) :
    A.IsB0Tensor ↔ ∀ i : Fin n, 0 ≤ A.rowSum i ∧ ∀ (hm : 0 < m) (idx : Fin m → Fin n),
      idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) → (n : ℝ) ^ (m - 1) * A idx ≤ A.rowSum i := by
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ?_
  have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
  exact forall₄_congr fun _ _ _ _ ↦ by rw [le_div_iff₀ hpow, mul_comm]

/-- Every B-tensor is a B₀-tensor. -/
theorem IsBTensor.isB0Tensor {A : CubicTensor m n ℝ} (hA : A.IsBTensor) : A.IsB0Tensor :=
  fun i ↦ ⟨(hA i).1.le, fun hm idx h0 hne ↦ ((hA i).2 hm idx h0 hne).le⟩

/-- Every mode-0 row sum of a B-tensor is strictly positive. -/
theorem IsBTensor.rowSum_pos {A : CubicTensor m n ℝ} (hA : A.IsBTensor) (i : Fin n) :
    0 < A.rowSum i := (hA i).1

/-- Every mode-0 row sum of a B₀-tensor is nonnegative. -/
theorem IsB0Tensor.rowSum_nonneg {A : CubicTensor m n ℝ} (hA : A.IsB0Tensor) (i : Fin n) :
    0 ≤ A.rowSum i := (hA i).1

/-- Off-diagonal entry bound for a B-tensor. -/
theorem IsBTensor.offDiag_lt {A : CubicTensor m n ℝ} (hA : A.IsBTensor) (hm : 0 < m)
    {i : Fin n} {idx : Fin m → Fin n} (h0 : idx ⟨0, hm⟩ = i) (hne : idx ≠ fun _ ↦ i) :
    A idx < A.rowSum i / (n : ℝ) ^ (m - 1) := (hA i).2 hm idx h0 hne

/-- Off-diagonal entry bound for a B₀-tensor. -/
theorem IsB0Tensor.offDiag_le {A : CubicTensor m n ℝ} (hA : A.IsB0Tensor) (hm : 0 < m)
    {i : Fin n} {idx : Fin m → Fin n} (h0 : idx ⟨0, hm⟩ = i) (hne : idx ≠ fun _ ↦ i) :
    A idx ≤ A.rowSum i / (n : ℝ) ^ (m - 1) := (hA i).2 hm idx h0 hne

/-- The zero tensor is a B₀-tensor. -/
theorem isB0Tensor_zero : (0 : CubicTensor m n ℝ).IsB0Tensor := fun i ↦ by simp

/-- The identity cubic tensor of order `0 < m` is a B-tensor. -/
theorem isBTensor_identity (hm : 0 < m) : (identity m n : CubicTensor m n ℝ).IsBTensor := by
  intro i
  rw [identity_def, rowSum_diagonal hm]
  have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
  refine ⟨zero_lt_one, fun _ idx h0 hne ↦ ?_⟩
  obtain ⟨j, k, hjk⟩ := exists_ne_of_ne_const h0 hne
  rw [diagonal_apply_of_ne _ hjk]
  exact div_pos zero_lt_one hpow

/-- The identity cubic tensor is a B₀-tensor for every order `m`. -/
theorem isB0Tensor_identity : (identity m n : CubicTensor m n ℝ).IsB0Tensor := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; rw [rowSum_def]; simp only [lt_self_iff_false, ↓reduceDIte, le_refl, true_and]
    intro hm; exact False.elim hm
  · exact (isBTensor_identity hm).isB0Tensor

/-- The all-one cubic tensor `allOne m n` is a B₀-tensor for every order `m` and dimension `n`. -/
theorem isB0Tensor_allOne : (allOne m n : CubicTensor m n ℝ).IsB0Tensor := by
  intro i
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [rowSum_def]; simp only [lt_self_iff_false, ↓reduceDIte, le_refl, true_and]
    intro hm; exact False.elim hm
  · rw [← partiallyAllOne_univ, rowSum_partiallyAllOne hm]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
    have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
    refine ⟨hpow.le, fun _ idx _ _ ↦ ?_⟩
    rw [div_self hpow.ne', partiallyAllOne_univ, allOne_apply]

/-- Sum of two B-tensors is a B-tensor. -/
theorem isBTensor_add {A B : CubicTensor m n ℝ} (hA : A.IsBTensor) (hB : B.IsBTensor) :
    (A + B).IsBTensor := fun i ↦ by
  refine ⟨by rw [rowSum_add]; exact add_pos (hA.rowSum_pos i) (hB.rowSum_pos i), ?_⟩
  intro hm idx h0 hne
  rw [Pi.add_apply, rowSum_add, add_div]
  exact add_lt_add (hA.offDiag_lt hm h0 hne) (hB.offDiag_lt hm h0 hne)

/-- Sum of two B₀-tensors is a B₀-tensor. -/
theorem isB0Tensor_add {A B : CubicTensor m n ℝ} (hA : A.IsB0Tensor) (hB : B.IsB0Tensor) :
    (A + B).IsB0Tensor := fun i ↦ by
  refine ⟨by rw [rowSum_add]; exact add_nonneg (hA.rowSum_nonneg i) (hB.rowSum_nonneg i), ?_⟩
  intro hm idx h0 hne
  rw [Pi.add_apply, rowSum_add, add_div]
  exact add_le_add (hA.offDiag_le hm h0 hne) (hB.offDiag_le hm h0 hne)

/-- Sum of a B-tensor and a B₀-tensor is a B-tensor. -/
theorem isBTensor_add_of_isB0Tensor {A B : CubicTensor m n ℝ} (hA : A.IsBTensor)
    (hB : B.IsB0Tensor) : (A + B).IsBTensor := fun i ↦ by
  refine ⟨by rw [rowSum_add]; exact add_pos_of_pos_of_nonneg (hA.rowSum_pos i) (hB.rowSum_nonneg i),
    ?_⟩
  intro hm idx h0 hne
  rw [Pi.add_apply, rowSum_add, add_div]
  exact add_lt_add_of_lt_of_le (hA.offDiag_lt hm h0 hne) (hB.offDiag_le hm h0 hne)

/-- Positive scalar multiplication preserves and reflects the B-tensor property. -/
theorem isBTensor_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsBTensor ↔ A.IsBTensor := by
  simp only [isBTensor_iff, rowSum_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    mul_pos_iff_of_pos_left hc, mul_lt_mul_iff_of_pos_left hc]

/-- Nonnegative scalar multiplication preserves the B₀-tensor property. -/
theorem IsB0Tensor.smul {A : CubicTensor m n ℝ} (hA : A.IsB0Tensor) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsB0Tensor := by
  intro i
  refine ⟨by rw [rowSum_smul, smul_eq_mul]; exact mul_nonneg hc (hA.rowSum_nonneg i), ?_⟩
  intro hm idx h0 hne
  rw [Pi.smul_apply, smul_eq_mul, rowSum_smul, smul_eq_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hA.offDiag_le hm h0 hne) hc

/-- Positive scalar multiplication preserves and reflects the B₀-tensor property. -/
theorem isB0Tensor_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsB0Tensor ↔ A.IsB0Tensor := by
  simp only [isB0Tensor_iff, rowSum_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    mul_nonneg_iff_of_pos_left hc, mul_le_mul_iff_of_pos_left hc]

/-- For order `m = 2`, the `i`-th row sum equals `∑ j : Fin n, A ![i, j]`. -/
theorem rowSum_two_eq_sum {R : Type*} [AddCommMonoid R] (A : CubicTensor 2 n R) (i : Fin n) :
    A.rowSum i = ∑ j : Fin n, A ![i, j] := by
  rw [rowSum_apply_of_pos (by decide : 0 < 2), ← Equiv.sum_comp (pairIdxEquiv n).symm,
    Fintype.sum_prod_type]
  have hsymm (a b : Fin n) : (pairIdxEquiv n).symm (a, b) = ![a, b] := rfl
  simp_rw [hsymm]
  rw [Finset.sum_eq_single i]
  · simp [Fin.zero_eta]
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [Fin.zero_eta, ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Order-2 characterization of `IsBTensor` via matrix rows. -/
theorem isBTensor_two_iff (A : CubicTensor 2 n ℝ) :
    A.IsBTensor ↔
      ∀ i : Fin n, 0 < A.rowSum i ∧ ∀ j : Fin n, j ≠ i → A ![i, j] < A.rowSum i / n := by
  rw [isBTensor_iff]
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ⟨fun h j hji ↦ ?_, fun h _ idx h0 hne ↦ ?_⟩
  · have h' := h (by decide) ![i, j] rfl ((fin_two_ne_const_iff i j).mpr hji)
    simpa only [Nat.reduceSub, pow_one] using h'
  · have hidx : idx = ![i, idx 1] := funext fun k ↦ by
      fin_cases k
      · simpa using h0
      · rfl
    have h1ne : idx 1 ≠ i := (fin_two_ne_const_iff i (idx 1)).mp (hidx ▸ hne)
    have h' := h (idx 1) h1ne
    rw [hidx]; simpa only [Nat.reduceSub, pow_one] using h'

/-- Order-2 characterization of `IsB0Tensor` via matrix rows. -/
theorem isB0Tensor_two_iff (A : CubicTensor 2 n ℝ) :
    A.IsB0Tensor ↔
      ∀ i : Fin n, 0 ≤ A.rowSum i ∧ ∀ j : Fin n, j ≠ i → A ![i, j] ≤ A.rowSum i / n := by
  rw [isB0Tensor_iff]
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ ⟨fun h j hji ↦ ?_, fun h _ idx h0 hne ↦ ?_⟩
  · have h' := h (by decide) ![i, j] rfl ((fin_two_ne_const_iff i j).mpr hji)
    simpa only [Nat.reduceSub, pow_one] using h'
  · have hidx : idx = ![i, idx 1] := funext fun k ↦ by
      fin_cases k
      · simpa using h0
      · rfl
    have h1ne : idx 1 ≠ i := (fin_two_ne_const_iff i (idx 1)).mp (hidx ▸ hne)
    have h' := h (idx 1) h1ne
    rw [hidx]; simpa only [Nat.reduceSub, pow_one] using h'

end BTensors

/-! ### Section 2: Z-tensor equivalence (Song–Qi Theorem 8) and Peña's order-2 inclusions -/

section ZTensorAndOrder2
variable {m n : ℕ}

/-- **Song–Qi (2014, Theorem 8, strict row-sum equivalence)**: a Z-tensor of order `0 < m` is a
B-tensor if and only if all of its row sums are strictly positive. -/
theorem IsZTensor.isBTensor_iff_forall_rowSum_pos (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) : A.IsBTensor ↔ ∀ i : Fin n, 0 < A.rowSum i := by
  refine ⟨fun hB i ↦ hB.rowSum_pos i, fun hpos i ↦ ⟨hpos i, fun _ idx h0 hne ↦ ?_⟩⟩
  have hle : A idx ≤ 0 := hZ idx (exists_ne_of_ne_const (k₀ := ⟨0, hm⟩) h0 hne)
  exact hle.trans_lt (div_pos (hpos i) (pow_pos (Nat.cast_pos.mpr i.pos) _))

/-- **Song–Qi (2014, Theorem 8, strict dominance equivalence)**: a Z-tensor of order `0 < m` is a
B-tensor if and only if it is strictly diagonally dominant. -/
theorem IsZTensor.isBTensor_iff_isStrictlyDiagDominant (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) : A.IsBTensor ↔ A.IsStrictlyDiagDominant := by
  rw [hZ.isBTensor_iff_forall_rowSum_pos hm, isStrictlyDiagDominant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i, sub_pos]

/-- **Song–Qi (2014, Theorem 8, weak row-sum equivalence)**: a Z-tensor of order `0 < m` is a
B₀-tensor if and only if all of its row sums are nonnegative. -/
theorem IsZTensor.isB0Tensor_iff_forall_rowSum_nonneg (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) : A.IsB0Tensor ↔ ∀ i : Fin n, 0 ≤ A.rowSum i := by
  refine ⟨fun hB0 i ↦ hB0.rowSum_nonneg i, fun hnn i ↦ ⟨hnn i, fun _ idx h0 hne ↦ ?_⟩⟩
  have hle : A idx ≤ 0 := hZ idx (exists_ne_of_ne_const (k₀ := ⟨0, hm⟩) h0 hne)
  exact hle.trans (div_nonneg (hnn i) (pow_nonneg (Nat.cast_nonneg n) _))

/-- **Song–Qi (2014, Theorem 8, weak dominance equivalence)**: a Z-tensor of order `0 < m` is a
B₀-tensor if and only if it is weakly diagonally dominant. -/
theorem IsZTensor.isB0Tensor_iff_isDiagDominant (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) : A.IsB0Tensor ↔ A.IsDiagDominant := by
  rw [hZ.isB0Tensor_iff_forall_rowSum_nonneg hm, isDiagDominant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i, sub_nonneg]

/-- Every even-order (`0 < m`) B-tensor that is also a Z-tensor is a P-tensor. -/
theorem IsZTensor.isPTensor_of_isBTensor (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) (hB : A.IsBTensor) : A.IsPTensor :=
  ((hZ.isBTensor_iff_isStrictlyDiagDominant hm).mp hB).isPTensor he hm

/-- Every even-order (`0 < m`) B₀-tensor that is also a Z-tensor is a P₀-tensor. -/
theorem IsZTensor.isP0Tensor_of_isB0Tensor (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) (hB0 : A.IsB0Tensor) : A.IsP0Tensor :=
  ((hZ.isB0Tensor_iff_isDiagDominant hm).mp hB0).isP0Tensor he hm

/-- **Order-2 P₀-matrix characterization**: an order-2 real cubic tensor `A` is a P₀-tensor if
and only if every nonempty principal minor of `A.toMatrix` is nonnegative. -/
theorem isP0Tensor_two_iff_forall_principalMinor_nonneg (A : CubicTensor 2 n ℝ) :
    A.IsP0Tensor ↔ ∀ s : Finset (Fin n), s.Nonempty → 0 ≤ A.toMatrix.principalMinor s := by
  constructor
  · intro hP0 s hs
    have hPm (ε : ℝ) (hε : 0 < ε) :
        (A.toMatrix + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).IsPMatrix := by
      rw [Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos]
      intro x hx; obtain ⟨i, hxi, hi⟩ := hP0 x hx; rw [vecContract_two_eq_mulVec] at hi
      refine ⟨i, ?_⟩
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add]
      have hsq : 0 < x i * (ε * x i) := by
        rw [show x i * (ε * x i) = ε * (x i * x i) by ring]
        exact mul_pos hε (mul_self_pos.mpr hxi)
      linarith
    let f : ℝ → ℝ := fun ε ↦ (A.toMatrix + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).principalMinor s
    have hcont : Continuous f := by
      simp only [f, Matrix.principalMinor_def]
      exact Continuous.matrix_det
        (Continuous.matrix_submatrix
          (continuous_const.add (continuous_id.smul continuous_const)) _ _)
    have hlim : Filter.Tendsto (fun k : ℕ ↦ f (1 / ((k : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
      hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : f 0 = A.toMatrix.principalMinor s := by simp [f]
    rw [← h0]
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦
      (hPm _ (by positivity)).principalMinor_pos hs |>.le)
  · intro hM x hx
    by_contra hno; push Not at hno
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let ratio : Fin n → ℝ := fun i ↦ -(x i * A.vecContract x i) / (2 * x i ^ 2)
    have hratio_pos : ∀ i ∈ S, 0 < ratio i := fun i hi ↦ by
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact div_pos (neg_pos.mpr (hno i hxi)) (by positivity)
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S ratio hSne
    set ε : ℝ := ratio i₀
    have hPm : (A.toMatrix + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).IsPMatrix :=
      Matrix.isPMatrix_iff.mpr fun s _ ↦
        det_add_smul_one_pos_of_principalMinor_nonneg hM (hratio_pos i₀ hi₀) s
    obtain ⟨j, hj⟩ := hPm.exists_mul_mulVec_pos hx
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← vecContract_two_eq_mulVec] at hj
    by_cases hj0 : x j = 0
    · simp [hj0] at hj
    · have hε_le : ε ≤ ratio j := hi₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
      have hmul : ε * x j ^ 2 ≤ -(x j * A.vecContract x j) / 2 :=
        (mul_le_mul_of_nonneg_right hε_le (sq_nonneg _)).trans_eq
          (by simp only [ratio]; field_simp [hj0])
      have hlt_neg : x j * A.vecContract x j < 0 := hno j hj0
      have hexp : x j * (A.vecContract x j + ε * x j) = x j * A.vecContract x j + ε * x j ^ 2 := by
        ring
      linarith

private lemma row_decomp_two (A : CubicTensor 2 n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    A.vecContract x i = (A.rowSum i / n) * (∑ j : Fin n, x j) +
      ∑ j ∈ Finset.univ.erase i, (A.rowSum i / n - A ![i, j]) * (x i - x j) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  set r : ℝ := A.rowSum i / n
  have hdiag : A ![i, i] = r + ∑ j ∈ Finset.univ.erase i, (r - A ![i, j]) := by
    have hr : (n : ℝ) * r = A.rowSum i := mul_div_cancel₀ _ hn
    have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have hrow : A.rowSum i = A ![i, i] + ∑ j ∈ Finset.univ.erase i, A ![i, j] := by
      rw [rowSum_two_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    linarith
  have hsum_x : ∑ j : Fin n, x j = x i + ∑ j ∈ Finset.univ.erase i, x j := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  rw [vecContract_two_eq_mulVec, Matrix.mulVec, dotProduct]
  simp only [toMatrix_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A ![i, j] * x j) (Finset.mem_univ i),
    hdiag, hsum_x, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
  have hmatch : ∑ j ∈ Finset.univ.erase i, (r - A ![i, j]) * x i +
      ∑ j ∈ Finset.univ.erase i, A ![i, j] * x j =
      ∑ j ∈ Finset.univ.erase i, r * x j +
      ∑ j ∈ Finset.univ.erase i, (r - A ![i, j]) * (x i - x j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma order_two_max_coord_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0)
    (hsum : 0 ≤ ∑ j : Fin n, x j) :
    ∃ k : Fin n, 0 < x k ∧ ∀ j : Fin n, x j ≤ x k := by
  obtain ⟨j₀, _⟩ := exists_coord_ne_zero hx
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ x hne
  refine ⟨k, ?_, fun j ↦ hk j (Finset.mem_univ j)⟩
  by_contra hle; push Not at hle
  have hnonpos : ∀ j ∈ (Finset.univ : Finset (Fin n)), x j ≤ 0 :=
    fun j _ ↦ (hk j (Finset.mem_univ j)).trans hle
  have hsum0 : ∑ j : Fin n, x j = 0 := le_antisymm (Finset.sum_nonpos hnonpos) hsum
  have hall0 := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0
  exact hx (funext fun j ↦ hall0 j (Finset.mem_univ j))

/-- **Peña's inclusion (order 2, B₀-tensors)**: every order-2 B₀-tensor is a P₀-tensor. -/
theorem IsB0Tensor.isP0Tensor_two {A : CubicTensor 2 n ℝ} (hB0 : A.IsB0Tensor) : A.IsP0Tensor := by
  rw [isB0Tensor_two_iff] at hB0
  intro x hx
  wlog hsum : 0 ≤ ∑ j : Fin n, x j generalizing x
  · have hsum' : 0 ≤ ∑ j : Fin n, (-x) j := by simp; linarith
    obtain ⟨k, hxk, hk⟩ := this (-x) (neg_ne_zero.mpr hx) hsum'
    have hvec : A.vecContract (-x) = -A.vecContract x := by
      rw [show -x = (-1 : ℝ) • x by simp, vecContract_smul]; simp
    have hneg : (-x) k * A.vecContract (-x) k = x k * A.vecContract x k := by
      rw [hvec, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
    exact ⟨k, neg_ne_zero.mp hxk, hneg ▸ hk⟩
  · obtain ⟨k, hxk, hkmax⟩ := order_two_max_coord_pos hx hsum
    have hrow : 0 ≤ A.vecContract x k := by
      rw [row_decomp_two]
      refine add_nonneg (mul_nonneg (div_nonneg (hB0 k).1 (Nat.cast_nonneg n)) hsum)
        (Finset.sum_nonneg fun j hj ↦ mul_nonneg
          (sub_nonneg.mpr ((hB0 k).2 j (Finset.ne_of_mem_erase hj)))
          (sub_nonneg.mpr (hkmax j)))
    exact ⟨k, hxk.ne', mul_nonneg hxk.le hrow⟩

/-- **Peña's inclusion (order 2, B-tensors)**: every order-2 B-tensor is a P-tensor. -/
theorem IsBTensor.isPTensor_two {A : CubicTensor 2 n ℝ} (hB : A.IsBTensor) : A.IsPTensor := by
  rw [isBTensor_two_iff] at hB
  intro x hx
  wlog hsum : 0 ≤ ∑ j : Fin n, x j generalizing x
  · have hsum' : 0 ≤ ∑ j : Fin n, (-x) j := by simp; linarith
    obtain ⟨k, hk⟩ := this (-x) (neg_ne_zero.mpr hx) hsum'
    have hvec : A.vecContract (-x) = -A.vecContract x := by
      rw [show -x = (-1 : ℝ) • x by simp, vecContract_smul]; simp
    have hneg : (-x) k * A.vecContract (-x) k = x k * A.vecContract x k := by
      rw [hvec, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
    exact ⟨k, hneg ▸ hk⟩
  · obtain ⟨k, hxk, hkmax⟩ := order_two_max_coord_pos hx hsum
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
    have hr_pos : 0 < A.rowSum k / n := div_pos (hB k).1 hn_pos
    have hoff_pos : ∀ j ∈ Finset.univ.erase k, 0 < A.rowSum k / n - A ![k, j] := fun j hj ↦
      sub_pos.mpr ((hB k).2 j (Finset.ne_of_mem_erase hj))
    have hterm1 : 0 ≤ (A.rowSum k / n) * ∑ j : Fin n, x j := mul_nonneg hr_pos.le hsum
    have hterm2 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        (A.rowSum k / n - A ![k, j]) * (x k - x j) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hoff_pos j hj).le (sub_nonneg.mpr (hkmax j))
    have hpos_vec : 0 < A.vecContract x k := by
      rw [row_decomp_two]
      by_contra hle; push Not at hle
      have h1z : (A.rowSum k / n) * ∑ j : Fin n, x j = 0 := by linarith
      have h2z : ∑ j ∈ Finset.univ.erase k,
          (A.rowSum k / n - A ![k, j]) * (x k - x j) = 0 := by linarith
      have hsum0 : ∑ j : Fin n, x j = 0 := (mul_eq_zero.mp h1z).resolve_left hr_pos.ne'
      have hall_eq : ∀ j : Fin n, x j = x k := fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; rfl
        · have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦
            mul_nonneg (hoff_pos l hl).le (sub_nonneg.mpr (hkmax l))).mp h2z j hj_mem
          have hsub0 : x k - x j = 0 := (mul_eq_zero.mp hj0).resolve_left (hoff_pos j hj_mem).ne'
          linarith
      have hsum_nk : ∑ j : Fin n, x j = (n : ℝ) * x k := by
        simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_pos hn_pos hxk]
    exact ⟨k, mul_pos hxk hpos_vec⟩

/-- Every order-2 B-tensor corresponds to a P-matrix. -/
theorem IsBTensor.isPMatrix_toMatrix {A : CubicTensor 2 n ℝ} (hB : A.IsBTensor) :
    A.toMatrix.IsPMatrix :=
  (isPTensor_two_iff_isPMatrix A).mp hB.isPTensor_two

/-- Every nonempty principal minor of an order-2 B₀-tensor's matrix is nonnegative. -/
theorem IsB0Tensor.principalMinor_nonneg_toMatrix {A : CubicTensor 2 n ℝ} (hB0 : A.IsB0Tensor)
    {s : Finset (Fin n)} (hs : s.Nonempty) : 0 ≤ A.toMatrix.principalMinor s :=
  (isP0Tensor_two_iff_forall_principalMinor_nonneg A).mp hB0.isP0Tensor_two s hs

end ZTensorAndOrder2

/-! ### Section 3: Positive-off-diagonal symmetry, Yuan–You decomposition, and Song–Qi Theorem 4 -/

section YuanYouDecomp
variable {m n : ℕ}

/-- A cubic tensor `A : CubicTensor m n R` is **positive-off-diagonal symmetric** if every
strictly positive off-diagonal entry is invariant under all mode permutations `π`. -/
@[expose] def IsPosOffDiagSymmetric {R : Type*} [Zero R] [LT R] (A : CubicTensor m n R) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n),
    0 < A idx → (∃ j k : Fin m, idx j ≠ idx k) → A (idx ∘ π) = A idx

/-- Definitional expansion of `CubicTensor.IsPosOffDiagSymmetric`. -/
theorem isPosOffDiagSymmetric_def {R : Type*} [Zero R] [LT R] (A : CubicTensor m n R) :
    A.IsPosOffDiagSymmetric = (∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n),
      0 < A idx → (∃ j k : Fin m, idx j ≠ idx k) → A (idx ∘ π) = A idx) := rfl

/-- Characterization of `CubicTensor.IsPosOffDiagSymmetric` quantifying over distinct mode pairs. -/
@[grind =] theorem isPosOffDiagSymmetric_iff {R : Type*} [Zero R] [LT R]
    (A : CubicTensor m n R) :
    A.IsPosOffDiagSymmetric ↔ ∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n) (j k : Fin m),
      0 < A idx → idx j ≠ idx k → A (idx ∘ π) = A idx := by
  simp only [IsPosOffDiagSymmetric]
  exact forall₂_congr fun _ _ ↦ ⟨fun h j k hpos hjk ↦ h hpos ⟨j, k, hjk⟩,
    fun h hpos ⟨j, k, hjk⟩ ↦ h j k hpos hjk⟩

/-- Every symmetric cubic tensor is positive-off-diagonal symmetric. -/
theorem IsSymmetric.isPosOffDiagSymmetric {R : Type*} [Zero R] [LT R] {A : CubicTensor m n R}
    (hA : A.IsSymmetric) : A.IsPosOffDiagSymmetric :=
  fun π idx _ _ ↦ hA π idx

/-- Every Z-tensor over a preorder is vacuously positive-off-diagonal symmetric. -/
theorem IsZTensor.isPosOffDiagSymmetric {R : Type*} [Zero R] [Preorder R] {A : CubicTensor m n R}
    (hA : A.IsZTensor) : A.IsPosOffDiagSymmetric := fun _ idx hpos hne ↦
  absurd hpos (not_lt_of_ge (hA idx hne))

/-- The finite set of mode-0 row indices `i : Fin n` possessing at least one strictly positive
off-diagonal entry `A idx > 0` (`idx 0 = i`, `idx ≠ fun _ ↦ i`). -/
@[expose] noncomputable def posOffDiagRows (hm : 0 < m) (A : CubicTensor m n ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun i ↦ ∃ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) ∧ 0 < A idx)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `CubicTensor.posOffDiagRows`. -/
theorem posOffDiagRows_def (hm : 0 < m) (A : CubicTensor m n ℝ) :
    posOffDiagRows hm A = @Finset.filter (Fin n)
      (fun i ↦ ∃ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) ∧ 0 < A idx)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `CubicTensor.posOffDiagRows`. -/
@[simp, grind =] theorem mem_posOffDiagRows (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    i ∈ posOffDiagRows hm A ↔
      ∃ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) ∧ 0 < A idx := by
  rw [posOffDiagRows_def]; simp

/-- A cubic tensor of order `0 < m` is a Z-tensor iff `posOffDiagRows hm A = ∅`. -/
theorem posOffDiagRows_eq_empty_iff_isZTensor (hm : 0 < m) (A : CubicTensor m n ℝ) :
    posOffDiagRows hm A = ∅ ↔ A.IsZTensor := by
  constructor
  · intro hemp idx ⟨j, k, hjk⟩
    by_contra hgt; push Not at hgt
    have himem : idx ⟨0, hm⟩ ∈ posOffDiagRows hm A :=
      (mem_posOffDiagRows hm A _).mpr ⟨idx, rfl, ne_const_of_exists_ne ⟨j, k, hjk⟩, hgt⟩
    rw [hemp] at himem; exact Finset.notMem_empty _ himem
  · intro hZ; rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    obtain ⟨idx, h0, hne, hpos⟩ := (mem_posOffDiagRows hm A i).mp hi
    exact absurd hpos (not_lt_of_ge (hZ.apply_le_zero_of_ne_const h0 hne))

private lemma mem_posOffDiagRows_of_pos_of_ne_const (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hpos : A.IsPosOffDiagSymmetric) {idx : Fin m → Fin n} (hA : 0 < A idx)
    (hne : ∃ j k : Fin m, idx j ≠ idx k) (l : Fin m) :
    idx l ∈ posOffDiagRows hm A := by
  rw [mem_posOffDiagRows]
  let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ l
  refine ⟨idx ∘ π, by simp [π], ?_, ?_⟩
  · rcases hne with ⟨j, k, hjk⟩
    exact ne_const_of_exists_ne ⟨π.symm j, π.symm k, by simpa using hjk⟩
  · rwa [hpos π idx hA hne]

private lemma apply_le_zero_of_not_mem_posOffDiagRows (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hpos : A.IsPosOffDiagSymmetric) {idx : Fin m → Fin n}
    (hne : ∃ j k : Fin m, idx j ≠ idx k) {l : Fin m} (hl : idx l ∉ posOffDiagRows hm A) :
    A idx ≤ 0 := by
  by_contra hgt; push Not at hgt
  exact hl (mem_posOffDiagRows_of_pos_of_ne_const hm hpos hgt hne l)

private lemma step_decomp (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hpos : A.IsPosOffDiagSymmetric) (hB0 : A.IsB0Tensor)
    (hJ : (posOffDiagRows hm A).Nonempty) :
    ∃ (h : ℝ) (A' : CubicTensor m n ℝ), 0 < h ∧
      A = A' + h • partiallyAllOne m (posOffDiagRows hm A) ∧
      A'.IsPosOffDiagSymmetric ∧ A'.IsB0Tensor ∧ (A.IsBTensor → A'.IsBTensor) ∧
      posOffDiagRows hm A' ⊂ posOffDiagRows hm A := by
  set J := posOffDiagRows hm A
  let offSet (i : Fin n) : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun idx : Fin m → Fin n ↦ idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i
  have hS_ne (i : Fin n) (hi : i ∈ J) : (offSet i).Nonempty := by
    obtain ⟨idx, h0, hne, _⟩ := (mem_posOffDiagRows hm A i).mp hi
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hne⟩⟩
  have hex_max (i : Fin n) : ∃ β : Fin m → Fin n,
      (i ∈ J → β ∈ offSet i ∧ ∀ α ∈ offSet i, A α ≤ A β) := by
    by_cases hi : i ∈ J
    · obtain ⟨β, hβmem, hβmax⟩ := Finset.exists_max_image (offSet i) A (hS_ne i hi)
      exact ⟨β, fun _ ↦ ⟨hβmem, hβmax⟩⟩
    · exact ⟨fun _ ↦ i, fun h ↦ absurd h hi⟩
  choose β hβ using hex_max
  let d : Fin n → ℝ := fun i ↦ A (β i)
  have hd_pos : ∀ i ∈ J, 0 < d i := fun i hi ↦ by
    obtain ⟨α, h0, hne, hAα⟩ := (mem_posOffDiagRows hm A i).mp hi
    exact hAα.trans_le ((hβ i hi).2 α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hne⟩))
  obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image J d hJ
  set h : ℝ := d i₀
  have hh_pos : 0 < h := hd_pos i₀ hi₀
  set A' : CubicTensor m n ℝ := A - h • partiallyAllOne m J
  have hEq : A = A' + h • partiallyAllOne m J := (sub_add_cancel _ _).symm
  have hpos' : A'.IsPosOffDiagSymmetric := by
    intro π idx hA' hne
    have hE_nn : 0 ≤ (partiallyAllOne m J : CubicTensor m n ℝ) idx := by
      rw [partiallyAllOne_apply]; split_ifs <;> norm_num
    have hA_pos : 0 < A idx := by
      have hidx := congrFun hEq idx
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx
      linarith [mul_nonneg hh_pos.le hE_nn]
    have hsymmA := hpos π idx hA_pos hne
    have hsymmE := isSymmetric_partiallyAllOne m J (R := ℝ) π idx
    simp only [A', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsymmA, hsymmE]
  have hrow_not_mem (i : Fin n) (hi : i ∉ J) :
      A'.rowSum i = A.rowSum i ∧ ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i → A' idx = A idx := by
    have hE0 (idx : Fin m → Fin n) (h0 : idx ⟨0, hm⟩ = i) :
        (partiallyAllOne m J : CubicTensor m n ℝ) idx = 0 := by
      rw [partiallyAllOne_apply]; split_ifs with hc
      · exact absurd (h0 ▸ hc ⟨0, hm⟩) hi
      · rfl
    have hentry (idx : Fin m → Fin n) (h0 : idx ⟨0, hm⟩ = i) : A' idx = A idx := by
      dsimp only [A']; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hE0 idx h0, mul_zero, sub_zero]
    refine ⟨?_, hentry⟩
    rw [rowSum_apply_of_pos hm, rowSum_apply_of_pos hm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h0
    · exact hentry idx h0
    · rfl
  have hrow_mem (i : Fin n) (hi : i ∈ J) :
      A'.rowSum i = A.rowSum i - h * (J.card : ℝ) ^ (m - 1) := by
    have hr := rowSum_partiallyAllOne hm (R := ℝ) J i
    simp only [hi, ↓reduceIte] at hr
    rw [show A' = A - h • partiallyAllOne m J from rfl, rowSum_sub, rowSum_smul, hr, smul_eq_mul]
  have hbound_mem (i : Fin n) (hi : i ∈ J) (idx : Fin m → Fin n) (h0 : idx ⟨0, hm⟩ = i)
      (hne : idx ≠ fun _ ↦ i) : A' idx ≤ d i - h := by
    by_cases hc : ∀ l : Fin m, idx l ∈ J
    · have hle : A idx ≤ d i :=
        (hβ i hi).2 idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hne⟩)
      have hE1 : (partiallyAllOne m J : CubicTensor m n ℝ) idx = 1 := by
        rw [partiallyAllOne_apply]; simp [hc]
      dsimp only [A']; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hE1, mul_one]; linarith
    · push Not at hc; obtain ⟨l, hl⟩ := hc
      have hA_le : A idx ≤ 0 := apply_le_zero_of_not_mem_posOffDiagRows hm hpos
        (exists_ne_of_ne_const h0 hne) hl
      have hE0 : (partiallyAllOne m J : CubicTensor m n ℝ) idx = 0 := by
        rw [partiallyAllOne_apply]; split_ifs with hall
        · exact absurd (hall l) hl
        · rfl
      dsimp only [A']; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hE0, mul_zero, sub_zero]
      exact hA_le.trans (sub_nonneg.mpr (hi₀min i hi))
  have hfrac_le (i : Fin n) : h * ((J.card : ℝ) ^ (m - 1) / (n : ℝ) ^ (m - 1)) ≤ h := by
    have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
    have hcard_le_nat : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
    have hcard_le : (J.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hcard_le_nat
    exact mul_le_of_le_one_right hh_pos.le
      ((div_le_one hpow).mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le _))
  have hB0' : A'.IsB0Tensor := by
    intro i
    by_cases hi : i ∈ J
    · have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
      have hβmem := (hβ i hi).1
      rw [Finset.mem_filter] at hβmem
      have hdh_le : d i - h ≤ A'.rowSum i / (n : ℝ) ^ (m - 1) := by
        have hdi := hB0.offDiag_le hm hβmem.2.1 hβmem.2.2
        rw [hrow_mem i hi, sub_div, mul_div_assoc]; linarith [hfrac_le i]
      have hdiv_nn : 0 ≤ A'.rowSum i / (n : ℝ) ^ (m - 1) :=
        (sub_nonneg.mpr (hi₀min i hi)).trans hdh_le
      refine ⟨(div_nonneg_iff.mp hdiv_nn).elim (fun h1 ↦ h1.1)
        (fun hc ↦ absurd hpow (not_lt_of_ge hc.2)), ?_⟩
      intro _ idx h0 hne; exact (hbound_mem i hi idx h0 hne).trans hdh_le
    · obtain ⟨hr, hentry⟩ := hrow_not_mem i hi
      refine ⟨by rw [hr]; exact hB0.rowSum_nonneg i, fun _ idx h0 hne ↦ ?_⟩
      rw [hr, hentry idx h0]; exact hB0.offDiag_le hm h0 hne
  have hB' : A.IsBTensor → A'.IsBTensor := by
    intro hB i
    by_cases hi : i ∈ J
    · have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
      have hβmem := (hβ i hi).1
      rw [Finset.mem_filter] at hβmem
      have hdh_lt : d i - h < A'.rowSum i / (n : ℝ) ^ (m - 1) := by
        have hdi := hB.offDiag_lt hm hβmem.2.1 hβmem.2.2
        rw [hrow_mem i hi, sub_div, mul_div_assoc]; linarith [hfrac_le i]
      have hdiv_pos : 0 < A'.rowSum i / (n : ℝ) ^ (m - 1) :=
        (sub_nonneg.mpr (hi₀min i hi)).trans_lt hdh_lt
      refine ⟨pos_of_mul_pos_left (by rwa [div_eq_mul_inv] at hdiv_pos) (inv_pos.mpr hpow).le, ?_⟩
      intro _ idx h0 hne; exact (hbound_mem i hi idx h0 hne).trans_lt hdh_lt
    · obtain ⟨hr, hentry⟩ := hrow_not_mem i hi
      refine ⟨by rw [hr]; exact hB.rowSum_pos i, fun _ idx h0 hne ↦ ?_⟩
      rw [hr, hentry idx h0]; exact hB.offDiag_lt hm h0 hne
  have hsub : posOffDiagRows hm A' ⊂ J := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, hi₀, fun hmem ↦ ?_⟩
      obtain ⟨idx, h0, hne, hposA'⟩ := (mem_posOffDiagRows hm A' i₀).mp hmem
      have hle0 := hbound_mem i₀ hi₀ idx h0 hne
      simp only [h, sub_self] at hle0
      linarith
    · intro i hi'
      by_contra hi
      obtain ⟨idx, h0, hne, hposA'⟩ := (mem_posOffDiagRows hm A' i).mp hi'
      rw [(hrow_not_mem i hi).2 idx h0] at hposA'
      exact hi ((mem_posOffDiagRows hm A i).mpr ⟨idx, h0, hne, hposA'⟩)
  exact ⟨h, A', hh_pos, hEq, hpos', hB0', hB', hsub⟩

private lemma decomp_aux (strict : Bool) (hm : 0 < m) :
    ∀ (k : ℕ) (A : CubicTensor m n ℝ),
      A.IsPosOffDiagSymmetric →
      (if strict then A.IsBTensor else A.IsB0Tensor) →
      (posOffDiagRows hm A).card ≤ k →
      (A.IsZTensor ∧ (if strict then A.IsStrictlyDiagDominant else A.IsDiagDominant)) ∨
      ∃ (s : ℕ) (hs : 0 < s) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n))
          (M : CubicTensor m n ℝ),
        J ⟨0, hs⟩ = posOffDiagRows hm A ∧
        (∀ p, 0 < h p) ∧ (∀ p, (J p).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ (if strict then M.IsStrictlyDiagDominant else M.IsDiagDominant) ∧
        A = M + ∑ p : Fin s, h p • partiallyAllOne m (J p) := by
  intro k
  induction k with
  | zero =>
    intro A _ hB hk
    have hZ : A.IsZTensor :=
      (posOffDiagRows_eq_empty_iff_isZTensor hm A).mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hk))
    refine Or.inl ⟨hZ, ?_⟩
    cases strict
    · exact (hZ.isB0Tensor_iff_isDiagDominant hm).mp hB
    · exact (hZ.isBTensor_iff_isStrictlyDiagDominant hm).mp hB
  | succ k ih =>
    intro A hpos hB hk
    by_cases hJ : (posOffDiagRows hm A).Nonempty
    · have hB0 : A.IsB0Tensor := by
        cases strict
        · exact hB
        · exact hB.isB0Tensor
      obtain ⟨h₀, A', hh₀, hEq, hpos', hB0', hB', hsub⟩ := step_decomp hm hpos hB0 hJ
      have hcard' : (posOffDiagRows hm A').card ≤ k :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hk)
      have hBA' : if strict then A'.IsBTensor else A'.IsB0Tensor := by
        cases strict
        · exact hB0'
        · exact hB' hB
      rcases ih A' hpos' hBA' hcard' with ⟨hZ', hdom'⟩ |
          ⟨s', hs', h', J', M, hJ'0, hh', hJ'ne, hJ'anti, hMZ, hMdom, hA'⟩
      · refine Or.inr ⟨1, Nat.one_pos, ![h₀], ![posOffDiagRows hm A], A', rfl, ?_, ?_, ?_,
          hZ', hdom', ?_⟩
        · intro p; fin_cases p; exact hh₀
        · intro p; fin_cases p; exact hJ
        · intro a b hab; exact absurd (Subsingleton.elim a b) hab.ne
        · rw [Fin.sum_univ_one]; exact hEq
      · refine Or.inr ⟨s' + 1, Nat.succ_pos s', Fin.cons h₀ h',
          Fin.cons (posOffDiagRows hm A) J', M, rfl, ?_, ?_, ?_, hMZ, hMdom, ?_⟩
        · intro p; induction p using Fin.cases with
          | zero => simpa using hh₀
          | succ p => simpa using hh' p
        · intro p; induction p using Fin.cases with
          | zero => simpa using hJ
          | succ p => simpa using hJ'ne p
        · intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ c =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hle : J' c ≤ J' ⟨0, hs'⟩ :=
                hJ'anti.antitone (Fin.le_def.mpr (Nat.zero_le c.val))
              exact hle.trans_lt (hJ'0 ▸ hsub)
          | succ c =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Fin.succ_pos c).not_gt
            | succ d => simp only [Fin.cons_succ]; exact hJ'anti (Fin.succ_lt_succ_iff.mp hab)
        · conv_lhs => rw [hEq, hA']
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; abel
    · have hemp : posOffDiagRows hm A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      have hZ : A.IsZTensor := (posOffDiagRows_eq_empty_iff_isZTensor hm A).mp hemp
      refine Or.inl ⟨hZ, ?_⟩
      cases strict
      · exact (hZ.isB0Tensor_iff_isDiagDominant hm).mp hB
      · exact (hZ.isBTensor_iff_isStrictlyDiagDominant hm).mp hB

/-- **Yuan–You decomposition (Theorem 4.3, B₀-tensor case)**: every positive-off-diagonal
symmetric B₀-tensor of order `0 < m` is either already a weakly diagonally dominant Z-tensor, or
decomposes as `M + ∑ k, h k • partiallyAllOne m (J k)` with `M` a weakly diagonally dominant
Z-tensor, `h k > 0`, and strictly nested nonempty supports `J k`. -/
theorem IsPosOffDiagSymmetric.decomp_of_isB0Tensor (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hpos : A.IsPosOffDiagSymmetric) (hB0 : A.IsB0Tensor) :
    (A.IsZTensor ∧ A.IsDiagDominant) ∨
      ∃ (s : ℕ) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n)) (M : CubicTensor m n ℝ),
        0 < s ∧ (∀ k, 0 < h k) ∧ (∀ k, (J k).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsDiagDominant ∧ A = M + ∑ k : Fin s, h k • partiallyAllOne m (J k) := by
  rcases decomp_aux false hm (posOffDiagRows hm A).card A hpos hB0 le_rfl with
      ⟨hZ, hdom⟩ | ⟨s, hs, h, J, M, _, hh, hJne, hJanti, hMZ, hMdom, hEq⟩
  · exact Or.inl ⟨hZ, hdom⟩
  · exact Or.inr ⟨s, h, J, M, hs, hh, hJne, hJanti, hMZ, hMdom, hEq⟩

/-- **Yuan–You decomposition (Theorem 4.3, B-tensor case)**: every positive-off-diagonal
symmetric B-tensor of order `0 < m` is either already a strictly diagonally dominant Z-tensor, or
decomposes as `M + ∑ k, h k • partiallyAllOne m (J k)` with `M` a strictly diagonally dominant
Z-tensor, `h k > 0`, and strictly nested nonempty supports `J k`. -/
theorem IsPosOffDiagSymmetric.decomp_of_isBTensor (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hpos : A.IsPosOffDiagSymmetric) (hB : A.IsBTensor) :
    (A.IsZTensor ∧ A.IsStrictlyDiagDominant) ∨
      ∃ (s : ℕ) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n)) (M : CubicTensor m n ℝ),
        0 < s ∧ (∀ k, 0 < h k) ∧ (∀ k, (J k).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsStrictlyDiagDominant ∧
        A = M + ∑ k : Fin s, h k • partiallyAllOne m (J k) := by
  rcases decomp_aux true hm (posOffDiagRows hm A).card A hpos hB le_rfl with
      ⟨hZ, hdom⟩ | ⟨s, hs, h, J, M, _, hh, hJne, hJanti, hMZ, hMdom, hEq⟩
  · exact Or.inl ⟨hZ, hdom⟩
  · exact Or.inr ⟨s, h, J, M, hs, hh, hJne, hJanti, hMZ, hMdom, hEq⟩

/-- If a symmetric tensor equals `M + ∑ k, h k • partiallyAllOne m (J k)`, then `M` is also
symmetric (since every `partiallyAllOne m (J k)` is symmetric). -/
theorem IsSymmetric.of_eq_add_sum_partiallyAllOne {A M : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {s : ℕ} (h : Fin s → ℝ) (J : Fin s → Finset (Fin n))
    (hEq : A = M + ∑ k : Fin s, h k • partiallyAllOne m (J k)) : M.IsSymmetric := by
  have hS : (∑ k : Fin s, h k • (partiallyAllOne m (J k) : CubicTensor m n ℝ)).IsSymmetric := by
    refine Finset.sum_induction (p := fun T : CubicTensor m n ℝ ↦ T.IsSymmetric) _
      (fun _ _ ha hb ↦ isSymmetric_add ha hb) isSymmetric_zero fun k _ ↦
      isSymmetric_smul _ (isSymmetric_partiallyAllOne (R := ℝ) m (J k))
  have hM_eq : M = A - ∑ k : Fin s, h k • (partiallyAllOne m (J k) : CubicTensor m n ℝ) :=
    eq_sub_of_add_eq hEq.symm
  rw [hM_eq]; exact isSymmetric_sub hA hS

private lemma isPosSemidef_sum_smul_partiallyAllOne (he : Even m) {s : ℕ} (h : Fin s → ℝ)
    (hh : ∀ k, 0 < h k) (J : Fin s → Finset (Fin n)) :
    (∑ k : Fin s, h k • (partiallyAllOne m (J k) : CubicTensor m n ℝ)).IsPosSemidef := by
  refine Finset.sum_induction (p := fun T : CubicTensor m n ℝ ↦ T.IsPosSemidef) _
    (fun _ _ ha hb ↦ isPosSemidef_add ha hb) isPosSemidef_zero fun k _ ↦
    isPosSemidef_smul (hh k).le (isPosSemidef_partiallyAllOne he (J k))

/-- **Song–Qi (2014b, Theorem 4, weak semidefiniteness)**: every even-order (`0 < m`) symmetric
B₀-tensor is positive semidefinite. -/
theorem IsSymmetric.isPosSemidef_of_isB0Tensor (he : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB0 : A.IsB0Tensor) : A.IsPosSemidef := by
  rcases hA.isPosOffDiagSymmetric.decomp_of_isB0Tensor hm hB0 with
      ⟨_, hdom⟩ | ⟨s, h, J, M, _, hh, _, _, _, hMdom, hEq⟩
  · exact hdom.isPosSemidef_of_isSymmetric he hm hA
  · have hMsymm : M.IsSymmetric := hA.of_eq_add_sum_partiallyAllOne h J hEq
    rw [hEq]
    exact isPosSemidef_add (hMdom.isPosSemidef_of_isSymmetric he hm hMsymm)
      (isPosSemidef_sum_smul_partiallyAllOne he h hh J)

/-- **Song–Qi (2014b, Theorem 4, weak P₀-property)**: every even-order (`0 < m`) symmetric
B₀-tensor is a P₀-tensor. -/
theorem IsSymmetric.isP0Tensor_of_isB0Tensor (he : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB0 : A.IsB0Tensor) : A.IsP0Tensor :=
  (hA.isPosSemidef_of_isB0Tensor he hm hB0).isP0Tensor hm

/-- **Song–Qi (2014b, Theorem 4, strict definiteness)**: every even-order (`0 < m`) symmetric
B-tensor is positive definite. -/
theorem IsSymmetric.isPosDef_of_isBTensor (he : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : A.IsBTensor) : A.IsPosDef := by
  rcases hA.isPosOffDiagSymmetric.decomp_of_isBTensor hm hB with
      ⟨_, hdom⟩ | ⟨s, h, J, M, _, hh, _, _, _, hMdom, hEq⟩
  · exact hdom.isPosDef_of_isSymmetric he hm hA
  · have hMsymm : M.IsSymmetric := hA.of_eq_add_sum_partiallyAllOne h J hEq
    have hMpd : M.IsPosDef := hMdom.isPosDef_of_isSymmetric he hm hMsymm
    have hSpsd := isPosSemidef_sum_smul_partiallyAllOne he h hh J
    intro x hx; rw [hEq, homogForm_add]; exact add_pos_of_pos_of_nonneg (hMpd x hx) (hSpsd x)

/-- **Song–Qi (2014b, Theorem 4, strict P-property)**: every even-order (`0 < m`) symmetric
B-tensor is a P-tensor. -/
theorem IsSymmetric.isPTensor_of_isBTensor (he : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : A.IsBTensor) : A.IsPTensor :=
  (hA.isPosDef_of_isBTensor he hm hB).isPTensor hm

end YuanYouDecomp

/-! ### Section 4: Sharpness and counterexample witnesses -/

section Witnesses

/-- Whenever `m ≥ 2` and `J ⊂ Finset.univ` is a proper subset of cardinality `2 ≤ J.card`,
the partially all-one tensor `partiallyAllOne m J` is not a B₀-tensor. -/
theorem not_isB0Tensor_partiallyAllOne {m n : ℕ} (hm : 2 ≤ m) {J : Finset (Fin n)}
    (hJ_card : 2 ≤ J.card) (hJ_ne : J ≠ Finset.univ) :
    ¬ (partiallyAllOne m J : CubicTensor m n ℝ).IsB0Tensor := by
  intro hB0
  obtain ⟨i, hi, j, hj, hji⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hJ_card)
  have hm0 : 0 < m := by omega
  let idx : Fin m → Fin n := fun k ↦ if k = ⟨0, hm0⟩ then i else j
  have h0 : idx ⟨0, hm0⟩ = i := by simp [idx]
  have hne : idx ≠ fun _ ↦ i := fun h ↦ hji <| by
    have h1 := congrFun h ⟨1, hm⟩
    simpa [idx, Fin.ext_iff] using h1.symm
  have hentry : (partiallyAllOne m J : CubicTensor m n ℝ) idx = 1 := by
    rw [partiallyAllOne_apply]; split_ifs with hc
    · rfl
    · exfalso; apply hc; intro k; dsimp [idx]; split_ifs <;> assumption
  have hrow : (partiallyAllOne m J : CubicTensor m n ℝ).rowSum i = (J.card : ℝ) ^ (m - 1) := by
    simp [rowSum_partiallyAllOne hm0, hi]
  have hJ_lt : J.card < n := by
    simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJ_ne)
  have hpow_lt : (J.card : ℝ) ^ (m - 1) < (n : ℝ) ^ (m - 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hJ_lt) (Nat.cast_nonneg _) (by omega)
  have hpow_pos : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
  have hle := hB0.offDiag_le hm0 h0 hne
  rw [hentry, hrow, one_le_div hpow_pos] at hle
  linarith

/-- Every singleton partially all-one tensor `partiallyAllOne m {i}` of order `0 < m` is a
B₀-tensor. -/
theorem isB0Tensor_partiallyAllOne_singleton {m n : ℕ} (hm : 0 < m) (i : Fin n) :
    (partiallyAllOne m ({i} : Finset (Fin n)) : CubicTensor m n ℝ).IsB0Tensor := by
  have hZ : (partiallyAllOne m ({i} : Finset (Fin n)) : CubicTensor m n ℝ).IsZTensor := by
    intro idx ⟨j, k, hjk⟩
    rw [partiallyAllOne_apply]
    split_ifs with hc
    · exact absurd ((Finset.mem_singleton.mp (hc j)).trans (Finset.mem_singleton.mp (hc k)).symm)
        hjk
    · exact le_refl 0
  rw [hZ.isB0Tensor_iff_forall_rowSum_nonneg hm]
  intro l; rw [rowSum_partiallyAllOne hm]; split_ifs <;> simp

/-- In `CubicTensor 2 3 ℝ`, `partiallyAllOne 2 {0, 1}` is not a B₀-tensor. -/
theorem not_isB0Tensor_partiallyAllOne_fin_three :
    ¬ (partiallyAllOne 2 ({0, 1} : Finset (Fin 3)) : CubicTensor 2 3 ℝ).IsB0Tensor :=
  not_isB0Tensor_partiallyAllOne (le_refl 2) (by decide) (by decide)

/-- Non-symmetric order-2, dimension-3 tensor `[[7, 3, 1], [3, 9, -1], [1, 0, 4]]`: a B-tensor
satisfying positive-off-diagonal symmetry with a two-term Yuan–You decomposition. -/
@[expose] def posOffDiagSymmNonSymmWitness : CubicTensor 2 3 ℝ :=
  ofMatrix (Matrix.of ![![7, 3, 1], ![3, 9, -1], ![1, 0, 4]])

/-- Definitional expansion of `CubicTensor.posOffDiagSymmNonSymmWitness`. -/
theorem posOffDiagSymmNonSymmWitness_def :
    posOffDiagSymmNonSymmWitness =
      ofMatrix (Matrix.of ![![7, 3, 1], ![3, 9, -1], ![1, 0, 4]]) := rfl

/-- Entry evaluation of `CubicTensor.posOffDiagSymmNonSymmWitness`. -/
@[simp, grind =] theorem posOffDiagSymmNonSymmWitness_apply (idx : Fin 2 → Fin 3) :
    posOffDiagSymmNonSymmWitness idx =
      (![![(7 : ℝ), 3, 1], ![3, 9, -1], ![1, 0, 4]]) (idx 0) (idx 1) := rfl

/-- `posOffDiagSymmNonSymmWitness` is not symmetric (`(1, 2)` entry is `-1 ≠ 0`). -/
theorem not_isSymmetric_posOffDiagSymmNonSymmWitness :
    ¬ posOffDiagSymmNonSymmWitness.IsSymmetric := by
  intro h; have h12 := h (Equiv.swap (0 : Fin 2) 1) ![1, 2]
  norm_num [posOffDiagSymmNonSymmWitness_apply] at h12

/-- `posOffDiagSymmNonSymmWitness` is positive-off-diagonal symmetric. -/
theorem isPosOffDiagSymmetric_posOffDiagSymmNonSymmWitness :
    posOffDiagSymmNonSymmWitness.IsPosOffDiagSymmetric := by
  rw [isPosOffDiagSymmetric_iff]
  intro π idx j k hpos hjk
  have hpi : π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0 := by
    have h0 := (π 0).isLt; have h1 := (π 1).isLt
    have hne : (π 0).val ≠ (π 1).val := fun e ↦ absurd (π.injective (Fin.ext e)) (by decide)
    rcases (by omega : (π 0).val = 0 ∨ (π 0).val = 1) with hv | hv
    · left; exact ⟨Fin.ext hv, Fin.ext (by omega)⟩
    · right; exact ⟨Fin.ext hv, Fin.ext (by omega)⟩
  rcases hpi with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
  · rw [show idx ∘ π = idx from funext fun l ↦ by fin_cases l <;> simp [hp0, hp1]]
  · have hcomp : idx ∘ π = ![idx 1, idx 0] := funext fun l ↦ by fin_cases l <;> simp [hp0, hp1]
    have h01 : idx 0 ≠ idx 1 := fun heq ↦ hjk (by fin_cases j <;> fin_cases k <;> simp [heq])
    rw [hcomp]; generalize ha : idx 0 = a; generalize hb : idx 1 = b
    rw [ha, hb] at h01
    rw [show idx = ![a, b] from funext fun l ↦ by fin_cases l <;> simp [ha, hb]] at hpos
    fin_cases a <;> fin_cases b <;> simp_all [posOffDiagSymmNonSymmWitness_apply]; norm_num at hpos

/-- `posOffDiagSymmNonSymmWitness` is a B-tensor. -/
theorem isBTensor_posOffDiagSymmNonSymmWitness : posOffDiagSymmNonSymmWitness.IsBTensor := by
  rw [isBTensor_two_iff]; intro i
  have hr : posOffDiagSymmNonSymmWitness.rowSum i =
      if i = 0 then 11 else if i = 1 then 11 else 5 := by
    rw [rowSum_two_eq_sum]
    fin_cases i <;> simp [Fin.sum_univ_three, posOffDiagSymmNonSymmWitness_apply] <;> norm_num
  rw [hr]
  fin_cases i
  all_goals exact ⟨by norm_num, fun j hji ↦ by
    fin_cases j <;> (first | exact absurd rfl hji | norm_num)⟩

/-- Explicit two-step Yuan–You decomposition of `posOffDiagSymmNonSymmWitness`. -/
theorem posOffDiagSymmNonSymmWitness_decomp :
    let M : CubicTensor 2 3 ℝ := ofMatrix (Matrix.of ![![4, 0, 0], ![0, 6, -2], ![0, -1, 3]])
    M.IsZTensor ∧ M.IsStrictlyDiagDominant ∧ ¬ M.IsSymmetric ∧
      posOffDiagSymmNonSymmWitness =
        M + (1 : ℝ) • partiallyAllOne 2 ({0, 1, 2} : Finset (Fin 3)) +
          (2 : ℝ) • partiallyAllOne 2 ({0, 1} : Finset (Fin 3)) := by
  intro M
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isZTensor_two_iff_forall_ne]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  · rw [isStrictlyDiagDominant_iff]; intro i
    rw [offDiagRowAbsSum_two_eq_offDiagRowSum]
    fin_cases i <;> simp [M, Matrix.offDiagRowSum_def, Fin.sum_univ_three]
    norm_num
  · intro h; have h12 := h (Equiv.swap (0 : Fin 2) 1) ![1, 2]; norm_num [M] at h12
  · funext idx
    have hidx : idx = ![idx 0, idx 1] := funext fun k ↦ by fin_cases k <;> rfl
    rw [hidx]; generalize idx 0 = a; generalize idx 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [M, posOffDiagSymmNonSymmWitness_apply, partiallyAllOne_apply] <;> norm_num

/-- `allOne 2 2` is not a B-tensor (although it is a B₀-tensor). -/
theorem not_isBTensor_allOne_two : ¬ (allOne 2 2 : CubicTensor 2 2 ℝ).IsBTensor := by
  intro h
  have hlt := h.offDiag_lt (by decide : 0 < 2) (i := 0) (idx := ![0, 1]) rfl (by
    intro heq; have h1 := congrFun heq 1; simp at h1)
  have hr : (allOne 2 2 : CubicTensor 2 2 ℝ).rowSum 0 = 2 := by
    rw [rowSum_two_eq_sum]; simp
  rw [hr, allOne_apply] at hlt; norm_num at hlt

/-- `allOne 2 2` is not a P-tensor (vanishes on `![1, -1]`). -/
theorem not_isPTensor_allOne_two : ¬ (allOne 2 2 : CubicTensor 2 2 ℝ).IsPTensor := fun h ↦ by
  obtain ⟨i, hi⟩ := h ![1, -1] (fun e ↦ by have h0 := congrFun e 0; norm_num at h0)
  have hv (j : Fin 2) : (allOne 2 2 : CubicTensor 2 2 ℝ).vecContract ![1, -1] j = 0 := by
    rw [vecContract_two_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp
  rw [hv i, mul_zero] at hi; exact lt_irrefl 0 hi

/-- `strictlyCoposWitness` (`[[1, 2], [2, 1]]`) is not a B₀-tensor. -/
theorem not_isB0Tensor_strictlyCoposWitness : ¬ strictlyCoposWitness.IsB0Tensor := by
  intro h
  have hle := h.offDiag_le (by decide : 0 < 2) (i := 0) (idx := ![0, 1]) rfl (by
    intro heq; have h1 := congrFun heq 1; simp at h1)
  have hr : strictlyCoposWitness.rowSum 0 = 3 := by
    rw [rowSum_two_eq_sum]; simp [Fin.sum_univ_two, strictlyCoposWitness_apply]; norm_num
  rw [hr] at hle; norm_num [strictlyCoposWitness_apply] at hle

/-- `pTensorNonCoposWitness` (`[[1, -3], [0, 1]]`) is not a B₀-tensor (`rowSum 0 = -2 < 0`). -/
theorem not_isB0Tensor_pTensorNonCoposWitness : ¬ pTensorNonCoposWitness.IsB0Tensor := by
  intro h
  have hnn := h.rowSum_nonneg 0
  have hr : pTensorNonCoposWitness.rowSum 0 = -2 := by
    rw [rowSum_two_eq_sum]; simp [Fin.sum_univ_two, pTensorNonCoposWitness_apply]; norm_num
  linarith

/-- Positive non-vacuity witness for `IsBTensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isBTensor_two : ∃ A : CubicTensor 2 2 ℝ, A.IsBTensor :=
  ⟨identity 2 2, isBTensor_identity (by decide)⟩

/-- Negative witness for `IsBTensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isBTensor_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsBTensor :=
  ⟨allOne 2 2, not_isBTensor_allOne_two⟩

/-- Positive non-vacuity witness for `IsB0Tensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isB0Tensor_two : ∃ A : CubicTensor 2 2 ℝ, A.IsB0Tensor :=
  ⟨allOne 2 2, isB0Tensor_allOne⟩

/-- Negative witness for `IsB0Tensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isB0Tensor_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsB0Tensor :=
  ⟨strictlyCoposWitness, not_isB0Tensor_strictlyCoposWitness⟩

/-- Strict separation: `allOne 2 2` is a B₀-tensor that is neither a B-tensor nor a P-tensor. -/
theorem exists_isB0Tensor_not_isBTensor_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsB0Tensor ∧ ¬ A.IsBTensor ∧ ¬ A.IsPTensor :=
  ⟨allOne 2 2, isB0Tensor_allOne, not_isBTensor_allOne_two, not_isPTensor_allOne_two⟩

/-- Strict separation: `pTensorNonCoposWitness` is an order-2 P-tensor that is not a B₀-tensor. -/
theorem exists_isPTensor_not_isB0Tensor_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsPTensor ∧ ¬ A.IsB0Tensor :=
  ⟨pTensorNonCoposWitness, isPTensor_pTensorNonCoposWitness, not_isB0Tensor_pTensorNonCoposWitness⟩

/-- Odd-order identity tensor `identity 3 2` is not a P₀-tensor (tested at `![-1, 0]`). -/
theorem not_isP0Tensor_identity_three_two :
    ¬ (identity 3 2 : CubicTensor 3 2 ℝ).IsP0Tensor := by
  intro h
  have hne : (![(-1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
    have h0 := congrFun e 0; norm_num at h0
  obtain ⟨i, hi0, hi⟩ := h ![-1, 0] hne
  rw [vecContract_identity (by decide : 0 < 3), powVec_apply] at hi
  fin_cases i
  · norm_num at hi
  · simp at hi0

/-- Odd-order witness: `identity 3 2` is a symmetric B-tensor that fails to be a P₀-tensor. -/
theorem exists_isBTensor_odd_not_isP0Tensor :
    ∃ A : CubicTensor 3 2 ℝ, A.IsSymmetric ∧ A.IsBTensor ∧ ¬ A.IsP0Tensor :=
  ⟨identity 3 2, (isDiagonal_identity 3 2).isSymmetric, isBTensor_identity (by decide),
    not_isP0Tensor_identity_three_two⟩

/-- **Yuan–You (2014, Proposition 3.1)** family in `CubicTensor 4 3 ℝ`: `a_{0,0,0,0} = 29`,
`a_{0,i₁,i₂,i₃} = 28` for `(i₁,i₂,i₃) ≠ (0,0,0)`, `a_{i,i,i,i} = 1` and `a_{i,0,0,i} = b` for
`i ∈ {1, 2}`, and `0` elsewhere. -/
@[expose] def yuanYouQuarticWitness (b : ℝ) : CubicTensor 4 3 ℝ := fun idx ↦
  if idx 0 = 0 then (if idx = fun _ ↦ 0 then 29 else 28)
  else if idx = fun _ ↦ idx 0 then 1
  else if idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = idx 0 then b
  else 0

/-- Definitional expansion of `CubicTensor.yuanYouQuarticWitness`. -/
theorem yuanYouQuarticWitness_def (b : ℝ) :
    yuanYouQuarticWitness b = fun idx ↦
      if idx 0 = 0 then (if idx = fun _ ↦ 0 then 29 else 28)
      else if idx = fun _ ↦ idx 0 then 1
      else if idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = idx 0 then b
      else 0 := rfl

/-- Entry evaluation of `CubicTensor.yuanYouQuarticWitness`. -/
@[simp, grind =] theorem yuanYouQuarticWitness_apply (b : ℝ) (idx : Fin 4 → Fin 3) :
    yuanYouQuarticWitness b idx =
      if idx 0 = 0 then (if idx = fun _ ↦ 0 then 29 else 28)
      else if idx = fun _ ↦ idx 0 then 1
      else if idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = idx 0 then b
      else 0 := rfl

/-- `yuanYouQuarticWitness b` is never symmetric. -/
theorem not_isSymmetric_yuanYouQuarticWitness (b : ℝ) :
    ¬ (yuanYouQuarticWitness b).IsSymmetric := by
  intro h
  have heq := h (Equiv.swap (0 : Fin 4) 1) ![0, 1, 0, 0]
  have h1 : (![0, 1, 0, 0] ∘ Equiv.swap (0 : Fin 4) 1 : Fin 4 → Fin 3) = ![1, 0, 0, 0] := by
    funext k; fin_cases k <;> rfl
  have hl : yuanYouQuarticWitness b ![1, 0, 0, 0] = 0 := by
    have hne : (![1, 0, 0, 0] : Fin 4 → Fin 3) ≠ fun _ ↦ 1 := fun e ↦ by
      have h3 := congrFun e 3; simp at h3
    rw [yuanYouQuarticWitness_apply]; simp [hne]
  have hr : yuanYouQuarticWitness b ![0, 1, 0, 0] = 28 := by
    have hne : (![0, 1, 0, 0] : Fin 4 → Fin 3) ≠ fun _ ↦ 0 := fun e ↦ by
      have h1' := congrFun e 1; simp at h1'
    rw [yuanYouQuarticWitness_apply]; simp [hne]
  rw [h1, hl, hr] at heq; norm_num at heq

private lemma quad_eq_const_iff (a c d f : Fin 3) :
    (![a, c, d, f] : Fin 4 → Fin 3) = (fun _ ↦ a) ↔ (c, d, f) = (a, a, a) := by
  constructor
  · intro h; simp [show c = a from congrFun h 1, show d = a from congrFun h 2,
      show f = a from congrFun h 3]
  · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    funext k; fin_cases k <;> rfl

private lemma quad_off_cond_iff (a c d f : Fin 3) :
    ((![a, c, d, f] : Fin 4 → Fin 3) 1 = 0 ∧ (![a, c, d, f] : Fin 4 → Fin 3) 2 = 0 ∧
      (![a, c, d, f] : Fin 4 → Fin 3) 3 = a) ↔ (c, d, f) = (0, 0, a) := by
  simp [Prod.ext_iff]

private lemma sum_three_triple_one_point (v₁ v₂ : ℝ) :
    (∑ p : Fin 3 × Fin 3 × Fin 3, if p = (0, 0, 0) then v₁ else v₂) = v₁ + 26 * v₂ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0, 0, 0) : Fin 3 × Fin 3 × Fin 3))]
  have hrest : ∑ p ∈ Finset.univ.erase ((0, 0, 0) : Fin 3 × Fin 3 × Fin 3),
      (if p = (0, 0, 0) then v₁ else v₂) = 26 * v₂ := by
    have hterm (p : Fin 3 × Fin 3 × Fin 3)
        (hp : p ∈ Finset.univ.erase ((0, 0, 0) : Fin 3 × Fin 3 × Fin 3)) :
        (if p = (0, 0, 0) then v₁ else v₂) = v₂ := by simp [Finset.ne_of_mem_erase hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    norm_num
  simp [hrest]

private lemma sum_three_triple_two_points (i : Fin 3) (hi : i ≠ 0) (v₁ v₂ : ℝ) :
    (∑ p : Fin 3 × Fin 3 × Fin 3,
      if p = (i, i, i) then v₁ else if p = (0, 0, i) then v₂ else 0) = v₁ + v₂ := by
  have hne : (0, 0, i) ≠ (i, i, i) := fun h ↦ hi (by simp only [Prod.mk.injEq] at h; exact h.1.symm)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i, i, i)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  have hrest : ∑ p ∈ (Finset.univ.erase (i, i, i)).erase (0, 0, i),
      (if p = (i, i, i) then v₁ else if p = (0, 0, i) then v₂ else 0) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      simp [Finset.ne_of_mem_erase hp, Finset.ne_of_mem_erase (Finset.mem_erase.mp hp).2]
  simp [hne, hrest]

private lemma rowSum_yuanYouQuarticWitness (b : ℝ) (i : Fin 3) :
    (yuanYouQuarticWitness b).rowSum i = if i = 0 then 757 else 1 + b := by
  rw [rowSum_apply_of_pos (by decide : 0 < 4), sum_fin4_head_eq (by decide : 0 < 4)]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]
    have hrewrite : ∑ p : Fin 3 × Fin 3 × Fin 3, yuanYouQuarticWitness b ![0, p.1, p.2.1, p.2.2] =
        ∑ p : Fin 3 × Fin 3 × Fin 3, if p = (0, 0, 0) then (29 : ℝ) else 28 :=
      Finset.sum_congr rfl fun ⟨c, d, f⟩ _ ↦ by
        rw [yuanYouQuarticWitness_apply]; simp only [Matrix.cons_val_zero, ↓reduceIte,
          quad_eq_const_iff 0 c d f]
    rw [hrewrite, sum_three_triple_one_point]; norm_num
  · simp only [hi, ↓reduceIte]
    have hrewrite : ∑ p : Fin 3 × Fin 3 × Fin 3, yuanYouQuarticWitness b ![i, p.1, p.2.1, p.2.2] =
        ∑ p : Fin 3 × Fin 3 × Fin 3,
          if p = (i, i, i) then (1 : ℝ) else if p = (0, 0, i) then b else 0 :=
      Finset.sum_congr rfl fun ⟨c, d, f⟩ _ ↦ by
        rw [yuanYouQuarticWitness_apply]
        simp only [Matrix.cons_val_zero, hi, ↓reduceIte, quad_eq_const_iff i c d f,
          quad_off_cond_iff i c d f]
    rw [hrewrite, sum_three_triple_two_points i hi]

private lemma isBTensor_yuanYouQuarticWitness_aux {b : ℝ} (hb1 : -1 < b) (hb0 : b ≤ 0) :
    (yuanYouQuarticWitness b).IsBTensor := by
  intro i; rw [rowSum_yuanYouQuarticWitness]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]; refine ⟨by norm_num, fun _ idx h0 hne ↦ ?_⟩
    have hidx0 : idx 0 = 0 := by simpa using h0
    simp only [yuanYouQuarticWitness_apply, hidx0, ↓reduceIte, hne]; norm_num
  · simp only [hi, ↓reduceIte]; refine ⟨by linarith, fun _ idx h0 hne ↦ ?_⟩
    have hidx0 : idx 0 = i := by simpa using h0
    simp only [yuanYouQuarticWitness_apply, hidx0, hi, ↓reduceIte, hne]; split_ifs <;> linarith

private lemma isB0Tensor_yuanYouQuarticWitness_aux {b : ℝ} (hb1 : -1 ≤ b) (hb0 : b ≤ 0) :
    (yuanYouQuarticWitness b).IsB0Tensor := by
  intro i; rw [rowSum_yuanYouQuarticWitness]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]; refine ⟨by norm_num, fun _ idx h0 hne ↦ ?_⟩
    have hidx0 : idx 0 = 0 := by simpa using h0
    simp only [yuanYouQuarticWitness_apply, hidx0, ↓reduceIte, hne]; norm_num
  · simp only [hi, ↓reduceIte]; refine ⟨by linarith, fun _ idx h0 hne ↦ ?_⟩
    have hidx0 : idx 0 = i := by simpa using h0
    simp only [yuanYouQuarticWitness_apply, hidx0, hi, ↓reduceIte, hne]; split_ifs <;> linarith

/-- `yuanYouQuarticWitness (-1 / 2)` is an even-order non-symmetric B-tensor. -/
theorem isBTensor_yuanYouQuarticWitness_neg_half :
    (yuanYouQuarticWitness (-1 / 2)).IsBTensor :=
  isBTensor_yuanYouQuarticWitness_aux (by norm_num) (by norm_num)

/-- `yuanYouQuarticWitness (-1)` is an even-order non-symmetric B₀-tensor. -/
theorem isB0Tensor_yuanYouQuarticWitness_neg_one :
    (yuanYouQuarticWitness (-1)).IsB0Tensor :=
  isB0Tensor_yuanYouQuarticWitness_aux (by norm_num) (by norm_num)

private lemma not_isP0Tensor_yuanYouQuarticWitness_aux {b : ℝ} (hb : b < -4 / 9) :
    ¬ (yuanYouQuarticWitness b).IsP0Tensor := by
  intro hP0
  let x : Fin 3 → ℝ := ![-3, 2, 2]
  have hx : x ≠ 0 := fun e ↦ by have h0 := congrFun e 0; norm_num [x] at h0
  obtain ⟨i, _, hi⟩ := hP0 x hx
  have h4 : 0 < 4 := by decide
  rw [vecContract_apply_of_pos h4, sum_fin4_head_eq h4] at hi
  have hprod_eq (a c d f : Fin 3) :
      ∏ k ∈ Finset.univ.erase ⟨0, h4⟩, x ((![a, c, d, f] : Fin 4 → Fin 3) k) =
        x c * x d * x f := by
    have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    rw [show (⟨0, h4⟩ : Fin 4) = 0 from rfl, herase]; simp [mul_assoc]
  simp_rw [hprod_eq] at hi
  by_cases hi0 : i = 0
  · subst hi0
    have hsplit : ∑ p : Fin 3 × Fin 3 × Fin 3,
        yuanYouQuarticWitness b ![0, p.1, p.2.1, p.2.2] * (x p.1 * x p.2.1 * x p.2.2) =
        x 0 ^ 3 + 28 * (x 0 + x 1 + x 2) ^ 3 := by
      have hterm (p : Fin 3 × Fin 3 × Fin 3) :
          yuanYouQuarticWitness b ![0, p.1, p.2.1, p.2.2] * (x p.1 * x p.2.1 * x p.2.2) =
            (if p = (0, 0, 0) then x 0 ^ 3 else 0) + 28 * (x p.1 * x p.2.1 * x p.2.2) := by
        rcases p with ⟨c, d, f⟩
        rw [yuanYouQuarticWitness_apply]
        simp only [Matrix.cons_val_zero, ↓reduceIte, quad_eq_const_iff 0 c d f]
        split_ifs with hp
        · simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl, rfl⟩; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      congr 1; simp only [Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    rw [hsplit] at hi; norm_num [x] at hi
  · have hrewrite : ∑ p : Fin 3 × Fin 3 × Fin 3,
        yuanYouQuarticWitness b ![i, p.1, p.2.1, p.2.2] * (x p.1 * x p.2.1 * x p.2.2) =
        ∑ p : Fin 3 × Fin 3 × Fin 3,
          if p = (i, i, i) then x i ^ 3 else if p = (0, 0, i) then b * (x 0 * x 0 * x i)
          else 0 := by
      refine Finset.sum_congr rfl fun ⟨c, d, f⟩ _ ↦ ?_
      rw [yuanYouQuarticWitness_apply]
      simp only [Matrix.cons_val_zero, hi0, ↓reduceIte, quad_eq_const_iff i c d f,
        quad_off_cond_iff i c d f]
      split_ifs with ha hb
      · simp only [Prod.mk.injEq] at ha; rcases ha with ⟨rfl, rfl, rfl⟩; ring
      · simp only [Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl, rfl⟩; ring
      · ring
    rw [hrewrite, sum_three_triple_two_points i hi0] at hi
    fin_cases i
    · exact absurd rfl hi0
    · norm_num [x] at hi; linarith
    · norm_num [x] at hi; linarith

/-- `yuanYouQuarticWitness (-1 / 2)` is not a P₀-tensor (tested at `![-3, 2, 2]`). -/
theorem not_isP0Tensor_yuanYouQuarticWitness_neg_half :
    ¬ (yuanYouQuarticWitness (-1 / 2)).IsP0Tensor :=
  not_isP0Tensor_yuanYouQuarticWitness_aux (by norm_num)

/-- `yuanYouQuarticWitness (-1)` is not a P₀-tensor (tested at `![-3, 2, 2]`). -/
theorem not_isP0Tensor_yuanYouQuarticWitness_neg_one :
    ¬ (yuanYouQuarticWitness (-1)).IsP0Tensor :=
  not_isP0Tensor_yuanYouQuarticWitness_aux (by norm_num)

/-- Even-order non-symmetric witness (Yuan–You 2014, Proposition 3.1): a 4th-order, 3-dimensional
B-tensor that fails to be a P₀-tensor (and hence fails to be a P-tensor). -/
theorem exists_isBTensor_even_not_isP0Tensor :
    ∃ A : CubicTensor 4 3 ℝ, A.IsBTensor ∧ ¬ A.IsP0Tensor :=
  ⟨yuanYouQuarticWitness (-1 / 2), isBTensor_yuanYouQuarticWitness_neg_half,
    not_isP0Tensor_yuanYouQuarticWitness_neg_half⟩

/-- Even-order non-symmetric witness: a 4th-order, 3-dimensional B₀-tensor that fails to be a
P₀-tensor. -/
theorem exists_isB0Tensor_even_not_isP0Tensor :
    ∃ A : CubicTensor 4 3 ℝ, A.IsB0Tensor ∧ ¬ A.IsP0Tensor :=
  ⟨yuanYouQuarticWitness (-1), isB0Tensor_yuanYouQuarticWitness_neg_one,
    not_isP0Tensor_yuanYouQuarticWitness_neg_one⟩

end Witnesses

end CubicTensor
