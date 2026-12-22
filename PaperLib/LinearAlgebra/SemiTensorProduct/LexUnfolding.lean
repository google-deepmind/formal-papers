module

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
import Mathlib.Order.Hom.Lex

/-!
# Row-Major Multi-Index Calculus, Matricizations, and Covariant Kronecker Permutations

Row-major (lexicographic) multi-index bijections, mixed-radix decoding, finite linear-order
isomorphism laws, hypermatrix matricizations, iterated row-major Kronecker products for vectors
and matrices, and covariant Kronecker mode-permutation matrices inside `namespace Matrix`,
contrasting with `Matrix.colMajorEquiv` and reusing `Matrix.outerProd`, `Matrix.permuteModes`,
`Matrix.frobeniusInner`, `Matrix.frobeniusNorm`, and `Matrix.vecLinearEquiv`.

## Main declarations

* `Matrix.lexStride`, `Matrix.lexMultiIndexEquiv`, `Matrix.lexDecodeQuot`,
  `Matrix.one_based_double_index_encode`, `Matrix.one_based_double_index_decode`: row-major
  mixed-radix multi-index bijection and recursive decoding.
* `Matrix.doubleIndexOrderIso`, `Matrix.finOrderIsoSetoid`, `Matrix.FinOrderType`,
  `Matrix.finOrderTypeMulEquiv`: finite linear-order quotient monoid isomorphic to `(ℕ, *, 1)`.
* `Matrix.lexVecEquiv`, `Matrix.lexRowMatrixEquiv`, `Matrix.lexColMatrixEquiv`,
  `Matrix.lexMatricizeEquiv`, `Matrix.lexRowSingleEquiv`, `Matrix.lexColSingleEquiv`,
  `Matrix.lexRowStackEquiv`, `Matrix.dummyModeInsertEquiv`: row-major hypermatrix unfoldings.
* `Matrix.iteratedSemiTensorVec`, `Matrix.iteratedLexKronecker`, `Matrix.lexPermEquiv`,
  `Matrix.kroneckerPermMatrix`, `Matrix.kroneckerPermMatrixSq`,
  `Matrix.existsUnique_kroneckerPermMatrix`: iterated row-major Kronecker products and covariant
  mode-permutation matrices.

## References

* L. De Lathauwer, B. De Moor, and J. Vandewalle, *A Multilinear Singular Value Decomposition*,
  SIAM J. Matrix Anal. Appl. 21(4):1253–1278, 2000 (DOI `10.1137/S0895479896305696`).
* T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Review
  51(3):455–500, 2009 (DOI `10.1137/07070111X`).
* D. Cheng, H. Qi, and Z. Li, *Analysis and Control of Boolean Networks: A Semi-tensor Product
  Approach*, Springer, 2011, Chapter 2 (DOI `10.1007/978-0-85729-097-7_2`).
* D. Cheng, H. Qi, and Y. Zhao, *An Introduction to Semi-Tensor Product of Matrices and Its
  Applications*, World Scientific, 2011 (DOI `10.1142/8323`).
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012
  (DOI `10.1007/978-3-642-28027-6`).
* Yingzhe Jia, Daizhan Cheng, Jun-e Feng, *State Feedback Stabilization of Generic Logic Systems
  via Ledley Antecedence Solution*, arXiv:2011.13103 (2020) (source licensed under CC BY 4.0).
-/
public section
namespace Matrix
open scoped Kronecker

/-! ### 1. Row-major multi-index equivalence, mixed-radix decoding, and order-type monoid -/
section LexMultiIndex
variable {d : ℕ}
section StrideEquiv
variable (n : Fin d → ℕ)
/-- Row-major (lexicographic) stride `∏ t > s, n t` for mode `s : Fin d` of shape `n`. -/
def lexStride (s : Fin d) : ℕ := ∏ t ∈ Finset.univ.filter (s < ·), n t

theorem lexStride_def (s : Fin d) : lexStride n s = ∏ t ∈ Finset.univ.filter (s < ·), n t := by rfl

private lemma prod_castLE_rev_eq_lexStride (s : Fin d) :
    (∏ j : Fin s.rev, n (Fin.castLE s.rev.is_lt.le j).rev) = lexStride n s := by
  rw [lexStride_def, ← Finset.prod_coe_sort (Finset.univ.filter (s < ·)) n]
  have hsr : s.rev.val = d - (s.val + 1) := Fin.val_rev s
  let e : Fin s.rev ≃ {t : Fin d // t ∈ Finset.univ.filter (s < ·)} :=
    { toFun j := ⟨(Fin.castLE s.rev.is_lt.le j).rev, by
        have := j.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_rev, Fin.val_castLE]; omega⟩
      invFun t := ⟨t.val.rev.val, by
        have := (Finset.mem_filter.mp t.property).2; have :=
            Fin.val_rev t.val; rw [Fin.lt_def] at *; omega⟩
      left_inv j := by have := j.isLt; ext; simp only [Fin.val_rev, Fin.val_castLE]; omega
      right_inv t := by
        have := (Finset.mem_filter.mp t.property).2; rw [Fin.lt_def] at *; ext
        simp only [Fin.val_rev, Fin.val_castLE]; omega }
  exact Fintype.prod_equiv e _ (fun t ↦ n t.val) fun _ ↦ rfl

/-- Row-major (lexicographic) bijection `((s : Fin d) → Fin (n s)) ≃ Fin (∏ s, n s)`, mode `0`
slowest and mode `d - 1` fastest, defined by reversing `Matrix.colMajorEquiv`. -/
def lexMultiIndexEquiv : ((s : Fin d) → Fin (n s)) ≃ Fin (∏ s, n s) :=
  ((Equiv.piCongrLeft (fun s : Fin d ↦ Fin (n s)) Fin.revPerm).symm.trans
    (colMajorEquiv (fun k ↦ n k.rev))).trans
    (finCongr (Fintype.prod_equiv Fin.revPerm (fun k ↦ n k.rev) n fun _ ↦ rfl))

theorem lexMultiIndexEquiv_def : lexMultiIndexEquiv n =
    ((Equiv.piCongrLeft (fun s : Fin d ↦ Fin (n s)) Fin.revPerm).symm.trans
      (colMajorEquiv (fun k ↦ n k.rev))).trans
      (finCongr (Fintype.prod_equiv Fin.revPerm (fun k ↦ n k.rev) n fun _ ↦ rfl)) := by rfl

/-- Direct bridge contrasting `Matrix.lexMultiIndexEquiv` with `Matrix.colMajorEquiv`. -/
theorem lexMultiIndexEquiv_eq_colMajorEquiv_rev (i : (s : Fin d) → Fin (n s)) :
    (lexMultiIndexEquiv n i).val = (colMajorEquiv (fun k ↦ n k.rev) (fun k ↦ i k.rev)).val := by rfl

/-- Mixed-radix `ℕ`-value expansion of `Matrix.lexMultiIndexEquiv n i`. -/
theorem lexMultiIndexEquiv_val (i : (s : Fin d) → Fin (n s)) :
    (lexMultiIndexEquiv n i).val = ∑ s : Fin d, (i s).val * lexStride n s := by
  rw [lexMultiIndexEquiv_eq_colMajorEquiv_rev, val_colMajorEquiv]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  change (i k.rev).val * (∏ j : Fin k, n (Fin.castLE k.is_lt.le j).rev) =
    (i k.rev).val * lexStride n k.rev
  rw [← prod_castLE_rev_eq_lexStride n k.rev, Fin.rev_rev]

/-- Recursive mixed-radix quotient sequence `k₀ = k`, `k_{t+1} = ⌊k_t / n_{d-1-t}⌋`. -/
def lexDecodeQuot (k : ℕ) : ℕ → ℕ
  | 0 => k
  | t + 1 => if h : t < d then lexDecodeQuot k t / n (Fin.rev ⟨t, h⟩) else 0

@[simp, grind =] theorem lexDecodeQuot_zero (k : ℕ) : lexDecodeQuot n k 0 = k := by rfl

theorem lexDecodeQuot_succ_of_lt (k : ℕ) {t : ℕ} (ht : t < d) :
    lexDecodeQuot n k (t + 1) = lexDecodeQuot n k t / n (Fin.rev ⟨t, ht⟩) := by
  simp [lexDecodeQuot, ht]
end StrideEquiv
section SuccStride
variable (n : Fin (d + 1) → ℕ)
@[simp, grind =] theorem lexStride_last : lexStride n (Fin.last d) = 1 := by
  rw [lexStride_def, Finset.prod_filter]; simp [Fin.not_lt.mpr (Fin.le_last _)]

/-- Stride of `s.castSucc` equals the truncated stride multiplied by `n (Fin.last d)`. -/
theorem lexStride_castSucc (s : Fin d) :
    lexStride n s.castSucc = lexStride (fun t ↦ n t.castSucc) s * n (Fin.last d) := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
  simp [Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff]

@[simp, grind =] theorem lexStride_succ (s : Fin d) :
    lexStride n s.succ = lexStride (fun t ↦ n t.succ) s := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

@[simp, grind =] theorem lexStride_zero : lexStride n 0 = ∏ t : Fin d, n t.succ := by
  rw [lexStride_def, Finset.prod_filter, Fin.prod_univ_succ]; simp [Fin.succ_pos]

/-- Head-splitting step equation for `Matrix.lexMultiIndexEquiv` on `Fin (d + 1)`. -/
theorem lexMultiIndexEquiv_succ (i : (s : Fin (d + 1)) → Fin (n s)) :
    lexMultiIndexEquiv n i = finCongr (Fin.prod_univ_succ n).symm
      (finProdFinEquiv (i 0, lexMultiIndexEquiv (fun s ↦ n s.succ) (fun s ↦ i s.succ))) := by
  ext; simp only [lexMultiIndexEquiv_val, Fin.sum_univ_succ, lexStride_zero, lexStride_succ,
    finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]; ring

/-- Tail-splitting step equation for `Matrix.lexMultiIndexEquiv` on `Fin (d + 1)`. -/
theorem lexMultiIndexEquiv_castSucc (i : (s : Fin (d + 1)) → Fin (n s)) :
    lexMultiIndexEquiv n i = finCongr (Fin.prod_univ_castSucc n).symm (finProdFinEquiv
      (lexMultiIndexEquiv (fun s ↦ n s.castSucc) (fun s ↦ i s.castSucc), i (Fin.last d))) := by
  ext; simp only [lexMultiIndexEquiv_val, Fin.sum_univ_castSucc, lexStride_last, mul_one,
    finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  rw [add_comm, mul_comm, Finset.sum_mul]
  exact congrArg ((i (Fin.last d)).val + ·)
    (Finset.sum_congr rfl fun s _ ↦ by rw [lexStride_castSucc, mul_assoc])
end SuccStride
@[simp, grind =] theorem lexMultiIndexEquiv_zero (n : Fin 0 → ℕ) (i : (s : Fin 0) → Fin (n s)) :
    (lexMultiIndexEquiv n i).val = 0 := by rw [lexMultiIndexEquiv_val]; simp

/-- Two-mode specialization of `Matrix.lexMultiIndexEquiv`, matching `finProdFinEquiv`. -/
theorem lexMultiIndexEquiv_fin_two (n : Fin 2 → ℕ) (i : (s : Fin 2) → Fin (n s)) :
    lexMultiIndexEquiv n i = finCongr (Fin.prod_univ_two n).symm (finProdFinEquiv (i 0, i 1)) := by
  ext; simp only [lexMultiIndexEquiv_val, Fin.sum_univ_two, lexStride_zero, Fin.prod_univ_one,
    Fin.succ_zero_eq_one, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  rw [show lexStride n 1 = 1 from lexStride_last n]; ring

private lemma finCongr_lexMultiIndexEquiv_fin_two (n : Fin 2 → ℕ) (i : (s : Fin 2) → Fin (n s)) :
    finCongr (Fin.prod_univ_two n) (lexMultiIndexEquiv n i) = finProdFinEquiv (i 0, i 1) := by
  rw [lexMultiIndexEquiv_fin_two]; ext; simp

/-- Closed form of `Matrix.lexDecodeQuot`: `lexDecodeQuot n k t = k / lexStride n t.rev`. -/
theorem lexDecodeQuot_eq_div_lexStride (n : Fin d → ℕ) (k : ℕ) (t : Fin d) :
    lexDecodeQuot n k t.val = k / lexStride n t.rev := by
  rcases t with ⟨t, ht⟩; induction t with
  | zero =>
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht)
    rw [lexDecodeQuot_zero, show Fin.rev (⟨0, ht⟩ : Fin (d' + 1)) = Fin.last d' by ext; simp,
      lexStride_last, Nat.div_one]
  | succ t ih =>
    let a : Fin d := Fin.rev ⟨t, Nat.lt_of_succ_lt ht⟩
    have hstep : lexStride n (Fin.rev ⟨t + 1, ht⟩) = lexStride n a * n a := by
      have hf : Finset.univ.filter (Fin.rev ⟨t + 1, ht⟩ < ·) =
          insert a (Finset.univ.filter (a < ·)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, a, Fin.val_rev]; omega
      rw [lexStride_def, lexStride_def, hf, Finset.prod_insert (by simp), mul_comm]
    rw [lexDecodeQuot_succ_of_lt n k (Nat.lt_of_succ_lt ht), ih (Nat.lt_of_succ_lt ht),
      Nat.div_div_eq_div_mul, ← hstep]

/-- Mixed-radix remainder recovery: `((lexMultiIndexEquiv n).symm k t.rev).val` equals
`lexDecodeQuot n k.val t.val % n t.rev`. -/
theorem val_lexMultiIndexEquiv_symm_rev (n : Fin d → ℕ) (k : Fin (∏ s, n s)) (t : Fin d) :
    ((lexMultiIndexEquiv n).symm k t.rev).val = lexDecodeQuot n k.val t.val % n t.rev := by
  induction d with
  | zero => exact Fin.elim0 t
  | succ d ih =>
    obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective k; rw [Equiv.symm_apply_apply]
    have hv : (lexMultiIndexEquiv n i).val = (lexMultiIndexEquiv (fun s : Fin d ↦ n s.castSucc)
        (fun s ↦ i s.castSucc)).val * n (Fin.last d) + (i (Fin.last d)).val := by
      simpa only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, add_comm, mul_comm]
        using congrArg Fin.val (lexMultiIndexEquiv_castSucc n i)
    refine Fin.cases (by rw [show (0 : Fin (d + 1)).rev = Fin.last d by ext; simp, Fin.val_zero,
      lexDecodeQuot_zero, hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (i _).isLt])
      (fun u ↦ ?_) t
    have hdiv : (lexMultiIndexEquiv n i).val / n (Fin.last d) = (lexMultiIndexEquiv
        (fun s : Fin d ↦ n s.castSucc) (fun s ↦ i s.castSucc)).val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt (i _).isLt),
        Nat.div_eq_of_lt (i _).isLt, Nat.add_zero]
    rw [lexDecodeQuot_eq_div_lexStride, show u.succ.rev = u.rev.castSucc by ext; simp [Fin.val_rev],
      lexStride_castSucc, mul_comm, ← Nat.div_div_eq_div_mul, hdiv,
      ← lexDecodeQuot_eq_div_lexStride]
    simpa using ih (fun s ↦ n s.castSucc) (lexMultiIndexEquiv _ (fun s ↦ i s.castSucc)) u

/-- Mixed-radix subtraction decoding formula `k_t - k_{t+1} * n_{t.rev}` for every `t : Fin d`. -/
theorem val_lexMultiIndexEquiv_symm_rev_eq_sub (n : Fin d → ℕ) (k : Fin (∏ s, n s)) (t : Fin d) :
    ((lexMultiIndexEquiv n).symm k t.rev).val =
      lexDecodeQuot n k.val t.val - lexDecodeQuot n k.val (t.val + 1) * n t.rev := by
  rw [val_lexMultiIndexEquiv_symm_rev, lexDecodeQuot_succ_of_lt n k.val t.isLt]
  exact (Nat.sub_eq_of_eq_add (by rw [add_comm, mul_comm]; exact (Nat.div_add_mod _ _).symm)).symm

/-- Recovering `(i t.rev).val` directly from `(lexMultiIndexEquiv n i).val`. -/
theorem lexDecodeQuot_lexMultiIndexEquiv_sub (n : Fin d → ℕ) (i : (s : Fin d) → Fin (n s))
    (t : Fin d) : (i t.rev).val = lexDecodeQuot n (lexMultiIndexEquiv n i).val t.val -
      lexDecodeQuot n (lexMultiIndexEquiv n i).val (t.val + 1) * n t.rev := by
  have h := val_lexMultiIndexEquiv_symm_rev_eq_sub n (lexMultiIndexEquiv n i) t; simpa using h

/-- Terminal quotient recovery at the leading mode `0` of `d + 1` modes. -/
theorem val_lexMultiIndexEquiv_symm_zero (n : Fin (d + 1) → ℕ) (k : Fin (∏ s, n s)) :
    ((lexMultiIndexEquiv n).symm k 0).val = lexDecodeQuot n k.val d := by
  have hl : (Fin.last d).rev = 0 := by ext; simp
  have h := val_lexMultiIndexEquiv_symm_rev n k (Fin.last d); rw [hl, Fin.val_last] at h; rw [h]
  apply Nat.mod_eq_of_lt; have hq := lexDecodeQuot_eq_div_lexStride n k.val (Fin.last d)
  rw [Fin.val_last, hl, lexStride_zero] at hq; rw [hq, Nat.div_lt_iff_lt_mul
    (Nat.pos_of_mul_pos_left (by simpa [Fin.prod_univ_succ] using Nat.zero_lt_of_lt k.isLt))]
  simpa only [Fin.prod_univ_succ, mul_comm] using k.isLt

/-- Direct leading-mode recovery from `(lexMultiIndexEquiv n i).val`. -/
theorem lexDecodeQuot_lexMultiIndexEquiv_zero (n : Fin (d + 1) → ℕ)
    (i : (s : Fin (d + 1)) → Fin (n s)) :
    (i 0).val = lexDecodeQuot n (lexMultiIndexEquiv n i).val d := by
  have h := val_lexMultiIndexEquiv_symm_zero n (lexMultiIndexEquiv n i); simpa using h

/-- Canonical 1-based double-index encoding `k₁ = (i₁ - 1) * n + j₁`. -/
theorem one_based_double_index_encode {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val + 1 = ((i.val + 1) - 1) * n + (j.val + 1) := by
  simp only [finProdFinEquiv_apply_val, Nat.add_sub_cancel]; ring

/-- Canonical 1-based double-index decoding (sharp form `j₁ = k₁ - (i₁ - 1) * n`). -/
theorem one_based_double_index_decode {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.val + 1 = (((finProdFinEquiv (i, j)).val + 1) - 1) / n + 1 ∧
      j.val + 1 = ((finProdFinEquiv (i, j)).val + 1) - ((i.val + 1) - 1) * n := by
  have hv : (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
    simp only [finProdFinEquiv_apply_val]; ring
  refine ⟨?_, by rw [Nat.add_sub_cancel, hv]; omega⟩
  rw [Nat.add_sub_cancel, hv, Nat.mul_comm i.val n, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]
end LexMultiIndex

/-- Lexicographic order isomorphism `Fin m ×ₗ Fin n ≃o Fin (m * n)` backed by `finProdFinEquiv`. -/
def doubleIndexOrderIso (m n : ℕ) : Fin m ×ₗ Fin n ≃o Fin (m * n) where
  toEquiv := ofLex.trans finProdFinEquiv
  map_rel_iff' := by
    have hsm : StrictMono (fun x : Fin m ×ₗ Fin n ↦ finProdFinEquiv (ofLex x)) := fun a b hab ↦ by
      rw [Prod.Lex.lt_iff] at hab; rw [Fin.lt_def]; simp only [finProdFinEquiv_apply_val]
      rcases hab with hi | ⟨heq, hj⟩
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (ofLex a).2.isLt _)
          ((by ring : n + n * (ofLex a).1.val = n * ((ofLex a).1.val + 1)) ▸
            le_trans (Nat.mul_le_mul_left n hi) (Nat.le_add_left _ _))
      · rw [heq]; exact Nat.add_lt_add_right hj _
    exact fun {a b} ↦ hsm.le_iff_le

@[simp, grind =] theorem doubleIndexOrderIso_apply (m n : ℕ) (x : Fin m ×ₗ Fin n) :
    doubleIndexOrderIso m n x = finProdFinEquiv (ofLex x) := by rfl

@[simp, grind =] theorem doubleIndexOrderIso_symm_apply (m n : ℕ) (k : Fin (m * n)) :
    (doubleIndexOrderIso m n).symm k = toLex (finProdFinEquiv.symm k) := by rfl
/-- Two finite linear orders `Fin m` and `Fin n` are order-isomorphic iff `m = n`. -/
theorem nonempty_orderIso_fin_iff (m n : ℕ) : Nonempty (Fin m ≃o Fin n) ↔ m = n :=
  ⟨fun ⟨e⟩ ↦ by simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv,
    fun h ↦ h ▸ ⟨OrderIso.refl (Fin m)⟩⟩

/-- Setoid on `ℕ` identifying `m` and `n` when `Fin m` and `Fin n` are order-isomorphic. -/
@[expose] def finOrderIsoSetoid : Setoid ℕ where
  r m n := Nonempty (Fin m ≃o Fin n)
  iseqv := ⟨fun m ↦ ⟨OrderIso.refl (Fin m)⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Quotient of finite linear orders `Fin m` modulo `OrderIso` (monoid of finite order types). -/
@[expose] def FinOrderType : Type := Quotient finOrderIsoSetoid

/-- Canonical monoid structure on `Matrix.FinOrderType` induced by `Matrix.doubleIndexOrderIso`. -/
instance instMonoidFinOrderType : Monoid FinOrderType where
  one := Quotient.mk finOrderIsoSetoid 1
  mul := Quotient.lift₂ (fun m n ↦ Quotient.mk finOrderIsoSetoid (m * n)) fun a₁ b₁ a₂ b₂ ha hb ↦
    Quotient.sound <| let ⟨ea⟩ := ha; let ⟨eb⟩ := hb
      ⟨((doubleIndexOrderIso a₁ b₁).symm.trans (Prod.Lex.prodLexCongr ea eb)).trans
        (doubleIndexOrderIso a₂ b₂)⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun m n p ↦ Quotient.sound
    ⟨((doubleIndexOrderIso (m * n) p).symm.trans
      (Prod.Lex.prodLexCongr (doubleIndexOrderIso m n).symm (OrderIso.refl (Fin p)))).trans
      ((Prod.Lex.prodLexAssoc (Fin m) (Fin n) (Fin p)).trans
        ((Prod.Lex.prodLexCongr (OrderIso.refl (Fin m)) (doubleIndexOrderIso n p)).trans
          (doubleIndexOrderIso m (n * p))))⟩
  one_mul a := Quotient.inductionOn a fun n ↦ Quotient.sound
    ⟨(doubleIndexOrderIso 1 n).symm.trans (Prod.Lex.uniqueProd (Fin 1) (Fin n))⟩
  mul_one a := Quotient.inductionOn a fun n ↦ Quotient.sound
    ⟨(doubleIndexOrderIso n 1).symm.trans (Prod.Lex.prodUnique (Fin n) (Fin 1))⟩

/-- Nontriviality witness for `Matrix.FinOrderType`. -/
instance instNontrivialFinOrderType : Nontrivial FinOrderType :=
  ⟨Quotient.mk finOrderIsoSetoid 1, Quotient.mk finOrderIsoSetoid 2, fun h ↦ by
    have := (nonempty_orderIso_fin_iff 1 2).mp (Quotient.exact h); omega⟩

/-- Canonical monoid isomorphism `(ℕ, *, 1) ≃* Matrix.FinOrderType` sending `m` to the order-type
class of `Fin m`. -/
def finOrderTypeMulEquiv : ℕ ≃* FinOrderType where
  toFun := Quotient.mk finOrderIsoSetoid
  invFun := Quotient.lift id fun a b h ↦ (nonempty_orderIso_fin_iff a b).mp h
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem finOrderTypeMulEquiv_apply (m : ℕ) :
    finOrderTypeMulEquiv m = Quotient.mk finOrderIsoSetoid m := by rfl

@[simp, grind =] theorem finOrderTypeMulEquiv_symm_mk (m : ℕ) :
    finOrderTypeMulEquiv.symm (Quotient.mk finOrderIsoSetoid m) = m := by rfl

/-! ### 2. Row-major hypermatrix matricizations -/
section LexMatricization
variable {d : ℕ}
section MatricizeDefs
variable (n : Fin d → ℕ)
/-- Row-major vectorization `R`-linear equivalence along `Matrix.lexMultiIndexEquiv`. -/
def lexVecEquiv (R : Type*) [Semiring R] :
    (((s : Fin d) → Fin (n s)) → R) ≃ₗ[R] (Fin (∏ s, n s) → R) :=
  LinearEquiv.funCongrLeft R R (lexMultiIndexEquiv n).symm

theorem lexVecEquiv_def (R : Type*) [Semiring R] :
    lexVecEquiv n R = LinearEquiv.funCongrLeft R R (lexMultiIndexEquiv n).symm := by rfl

private def lexMatricizeIdx {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) :
    ((s : Fin d) → Fin (n s)) ≃
      Fin (∏ i : Fin a, n (e (.inl i))) × Fin (∏ j : Fin b, n (e (.inr j))) :=
  ((Equiv.piCongrLeft (fun s : Fin d ↦ Fin (n s)) e).symm.trans
    (Equiv.sumPiEquivProdPi fun ab ↦ Fin (n (e ab)))).trans
    (Equiv.prodCongr (lexMultiIndexEquiv _) (lexMultiIndexEquiv _))

/-- General bipartition matricization splitting modes along `e : Fin a ⊕ Fin b ≃ Fin d`. -/
def lexMatricizeEquiv {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d) (R : Type*) [Semiring R] :
    (((s : Fin d) → Fin (n s)) → R) ≃ₗ[R]
      Matrix (Fin (∏ i : Fin a, n (e (.inl i)))) (Fin (∏ j : Fin b, n (e (.inr j)))) R where
  toFun A := Matrix.of fun r c ↦ A ((lexMatricizeIdx n e).symm (r, c))
  invFun M idx := M (lexMatricizeIdx n e idx).1 (lexMatricizeIdx n e idx).2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv A := by funext idx; dsimp only [of_apply]; simp
  right_inv M := by ext r c; dsimp only [of_apply]; simp

/-- Row-vector matricization `Vᵀ(\mathcal{A})` placing all modes into `1 × ∏ s, n s`. -/
def lexRowStackEquiv (R : Type*) [Semiring R] :
    (((s : Fin d) → Fin (n s)) → R) ≃ₗ[R] Matrix (Fin 1) (Fin (∏ s, n s)) R where
  toFun A := Matrix.of fun _ c ↦ lexVecEquiv n R A c
  invFun M := (lexVecEquiv n R).symm (fun c ↦ M 0 c)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv A := by funext idx; simp
  right_inv M := by ext r c; rw [Subsingleton.elim r 0]; simp

/-- Inserting a dummy mode of dimension `1` at position `p` yields an `R`-linear equivalence. -/
def dummyModeInsertEquiv (p : Fin (d + 1)) (R : Type*) [Semiring R] :
    (((j : Fin d) → Fin (n j)) → R) ≃ₗ[R]
      (((s : Fin (d + 1)) → Fin (p.insertNth (α := fun _ ↦ ℕ) 1 n s)) → R) where
  toFun A idx := A fun j ↦
    finCongr (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j) (idx (p.succAbove j))
  invFun B idx := B (p.insertNth (α := fun s ↦ Fin (p.insertNth (α := fun _ ↦ ℕ) 1 n s))
    (finCongr (Fin.insertNth_apply_same (α := fun _ ↦ ℕ) p 1 n).symm 0)
    (fun j ↦ finCongr (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j).symm (idx j)))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv A := by funext idx; dsimp only; congr 1; funext j; simp
  right_inv B := by
    funext idx; dsimp only; congr 1; funext s; refine p.succAboveCases ?_ (fun _ ↦ by simp) s
    ext; simp only [Fin.insertNth_apply_same, finCongr_apply, Fin.val_cast, Fin.val_zero]
    exact (Nat.lt_one_iff.mp (by simpa [Fin.insertNth_apply_same (α := fun _ ↦ ℕ) p 1 n]
      using (idx p).isLt)).symm
end MatricizeDefs
/-- Row-stacking `R`-linear equivalence `V_r(A)` flattening `Matrix (Fin m) (Fin n) R`. -/
def lexRowMatrixEquiv (m n : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv A := by ext i j; simp
  right_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)

/-- Column-stacking `R`-linear equivalence `V_c(A)` via `Matrix.vecLinearEquiv`. -/
def lexColMatrixEquiv (m n : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (n * m) → R) :=
  (vecLinearEquiv R).trans (LinearEquiv.funCongrLeft R R finProdFinEquiv.symm)

theorem lexColMatrixEquiv_def (m n : ℕ) (R : Type*) [Semiring R] : lexColMatrixEquiv m n R =
    (vecLinearEquiv R).trans (LinearEquiv.funCongrLeft R R finProdFinEquiv.symm) := by rfl

/-- Mode-0 single-index unfolding `M_r(\mathcal{A})` (`n 0 × ∏ s, n s.succ`). -/
def lexRowSingleEquiv (n : Fin (d + 1) → ℕ) (R : Type*) [Semiring R] :
    (((s : Fin (d + 1)) → Fin (n s)) → R) ≃ₗ[R]
      Matrix (Fin (n 0)) (Fin (∏ s : Fin d, n s.succ)) R where
  toFun A := Matrix.of fun r c ↦ A (Fin.cons r ((lexMultiIndexEquiv _).symm c))
  invFun M idx := M (idx 0) (lexMultiIndexEquiv (fun s : Fin d ↦ n s.succ) (fun s ↦ idx s.succ))
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv M := by ext r c; simp
  left_inv A := by funext idx; dsimp only [of_apply]; rw [Equiv.symm_apply_apply]; congr 1
                   exact funext fun s ↦ Fin.cases (by simp) (fun _ ↦ by simp) s

/-- Last-mode single-index unfolding `M_c(\mathcal{A})` (`(∏ s, n s.castSucc) × n (Fin.last d)`). -/
def lexColSingleEquiv (n : Fin (d + 1) → ℕ) (R : Type*) [Semiring R] :
    (((s : Fin (d + 1)) → Fin (n s)) → R) ≃ₗ[R]
      Matrix (Fin (∏ s : Fin d, n s.castSucc)) (Fin (n (Fin.last d))) R where
  toFun A := Matrix.of fun r c ↦ A (Fin.snoc ((lexMultiIndexEquiv _).symm r) c)
  invFun M idx := M (lexMultiIndexEquiv _ (fun s ↦ idx s.castSucc)) (idx (Fin.last d))
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv M := by ext r c; simp
  left_inv A := by funext idx; dsimp only [of_apply]; rw [Equiv.symm_apply_apply]; congr 1
                   exact funext fun s ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) s
section LexMatricizationLemmas
variable {R : Type*} [Semiring R]
section VecLemmas
variable (n : Fin d → ℕ)
@[simp, grind =] theorem lexVecEquiv_apply (A : ((s : Fin d) → Fin (n s)) → R)
    (k : Fin (∏ s, n s)) : lexVecEquiv n R A k = A ((lexMultiIndexEquiv n).symm k) := by rfl

@[simp, grind =] theorem lexVecEquiv_symm_apply (v : Fin (∏ s, n s) → R)
    (i : (s : Fin d) → Fin (n s)) :
    (lexVecEquiv n R).symm v i = v (lexMultiIndexEquiv n i) := by rfl

@[grind =] theorem lexVecEquiv_lexMultiIndexEquiv (A : ((s : Fin d) → Fin (n s)) → R)
    (i : (s : Fin d) → Fin (n s)) : lexVecEquiv n R A (lexMultiIndexEquiv n i) = A i := by simp

/-- Over any semiring, `Matrix.lexVecEquiv` preserves `dotProduct`. -/
theorem dotProduct_lexVecEquiv (A B : ((s : Fin d) → Fin (n s)) → R) :
    lexVecEquiv n R A ⬝ᵥ lexVecEquiv n R B = A ⬝ᵥ B :=
  (lexMultiIndexEquiv n).symm.sum_comp fun i ↦ A i * B i

@[simp, grind =] theorem lexMatricizeEquiv_symm_apply {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d)
    (M : Matrix (Fin (∏ i : Fin a, n (e (.inl i)))) (Fin (∏ j : Fin b, n (e (.inr j)))) R)
    (idx : (s : Fin d) → Fin (n s)) : (lexMatricizeEquiv n e R).symm M idx =
      M (lexMultiIndexEquiv _ (fun i ↦ idx (e (.inl i))))
        (lexMultiIndexEquiv _ (fun j ↦ idx (e (.inr j)))) := by rfl

/-- Evaluating `Matrix.lexMatricizeEquiv n e R A` at the split indices of `idx` gives `A idx`. -/
theorem lexMatricizeEquiv_apply_split {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin d)
    (A : ((s : Fin d) → Fin (n s)) → R) (idx : (s : Fin d) → Fin (n s)) :
    lexMatricizeEquiv n e R A (lexMultiIndexEquiv _ (fun i ↦ idx (e (.inl i))))
      (lexMultiIndexEquiv _ (fun j ↦ idx (e (.inr j)))) = A idx :=
  congrFun ((lexMatricizeEquiv n e R).left_inv A) idx

@[simp, grind =] theorem lexRowStackEquiv_apply (A : ((s : Fin d) → Fin (n s)) → R) (r : Fin 1)
    (c : Fin (∏ s, n s)) : lexRowStackEquiv n R A r c = lexVecEquiv n R A c := by rfl

@[simp, grind =] theorem lexRowStackEquiv_symm_apply (M : Matrix (Fin 1) (Fin (∏ s, n s)) R)
    (idx : (s : Fin d) → Fin (n s)) :
    (lexRowStackEquiv n R).symm M idx = M 0 (lexMultiIndexEquiv n idx) := by rfl

@[simp, grind =] theorem dummyModeInsertEquiv_apply (p : Fin (d + 1))
    (A : ((j : Fin d) → Fin (n j)) → R)
    (idx : (s : Fin (d + 1)) → Fin (p.insertNth (α := fun _ ↦ ℕ) 1 n s)) :
    dummyModeInsertEquiv n p R A idx = A fun j ↦ finCongr
      (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j) (idx (p.succAbove j)) := by rfl
end VecLemmas
section Mat2DLemmas
variable (m n : ℕ)
@[simp, grind =] theorem lexRowMatrixEquiv_apply (A : Matrix (Fin m) (Fin n) R) (k : Fin (m * n)) :
    lexRowMatrixEquiv m n R A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =] theorem lexRowMatrixEquiv_symm_apply (v : Fin (m * n) → R) (i : Fin m)
    (j : Fin n) : (lexRowMatrixEquiv m n R).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

@[grind =] theorem lexRowMatrixEquiv_finProdFinEquiv (A : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (j : Fin n) : lexRowMatrixEquiv m n R A (finProdFinEquiv (i, j)) = A i j := by simp

@[simp, grind =] theorem lexColMatrixEquiv_apply (A : Matrix (Fin m) (Fin n) R) (k : Fin (n * m)) :
    lexColMatrixEquiv m n R A k = A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  simp [lexColMatrixEquiv_def]

@[simp, grind =] theorem lexColMatrixEquiv_symm_apply (v : Fin (n * m) → R) (i : Fin m)
    (j : Fin n) : (lexColMatrixEquiv m n R).symm v i j = v (finProdFinEquiv (j, i)) := by
  simp [lexColMatrixEquiv_def]

/-- Evaluation of `Matrix.lexColMatrixEquiv` matches `Matrix.vecLinearEquiv` on `(j, i)`. -/
theorem lexColMatrixEquiv_finProdFinEquiv (A : Matrix (Fin m) (Fin n) R) (j : Fin n) (i : Fin m) :
    lexColMatrixEquiv m n R A (finProdFinEquiv (j, i)) =
      vecLinearEquiv R A (j, i) := by simp

/-- Column-major vectorization equals row-major vectorization of the transpose `Aᵀ`. -/
theorem lexColMatrixEquiv_eq_lexRowMatrixEquiv_transpose (A : Matrix (Fin m) (Fin n) R) :
    lexColMatrixEquiv m n R A = lexRowMatrixEquiv n m R Aᵀ := by ext k; simp
end Mat2DLemmas
section SingleLemmas
variable (n : Fin (d + 1) → ℕ)
@[simp, grind =] theorem lexRowSingleEquiv_apply (A : ((s : Fin (d + 1)) → Fin (n s)) → R)
    (r : Fin (n 0)) (c : Fin (∏ s : Fin d, n s.succ)) :
    lexRowSingleEquiv n R A r c = A (Fin.cons r ((lexMultiIndexEquiv _).symm c)) := by rfl

@[simp, grind =] theorem lexRowSingleEquiv_symm_apply (M : Matrix (Fin (n 0))
    (Fin (∏ s : Fin d, n s.succ)) R) (idx : (s : Fin (d + 1)) → Fin (n s)) :
    (lexRowSingleEquiv n R).symm M idx =
      M (idx 0) (lexMultiIndexEquiv _ (fun s ↦ idx s.succ)) := by rfl

@[simp, grind =] theorem lexColSingleEquiv_apply (A : ((s : Fin (d + 1)) → Fin (n s)) → R)
    (r : Fin (∏ s : Fin d, n s.castSucc)) (c : Fin (n (Fin.last d))) :
    lexColSingleEquiv n R A r c = A (Fin.snoc ((lexMultiIndexEquiv _).symm r) c) := by rfl

@[simp, grind =] theorem lexColSingleEquiv_symm_apply (M : Matrix (Fin (∏ s : Fin d, n s.castSucc))
    (Fin (n (Fin.last d))) R) (idx : (s : Fin (d + 1)) → Fin (n s)) :
    (lexColSingleEquiv n R).symm M idx =
      M (lexMultiIndexEquiv _ (fun s ↦ idx s.castSucc)) (idx (Fin.last d)) := by rfl
end SingleLemmas
end LexMatricizationLemmas
section DummyMode
variable (n : Fin d → ℕ) (p : Fin (d + 1))
/-- Inserting a dummy dimension `1` at position `p : Fin (d + 1)` preserves `∏ s, n s`. -/
theorem prod_insertNth_one :
    (∏ s : Fin (d + 1), p.insertNth (α := fun _ ↦ ℕ) 1 n s) = ∏ j : Fin d, n j := by
  rw [Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same, one_mul]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Inserting a dummy mode of length `1` leaves `Matrix.lexMultiIndexEquiv` values unchanged. -/
theorem lexMultiIndexEquiv_insertNth_one_val
    (idx : (s : Fin (d + 1)) → Fin (p.insertNth (α := fun _ ↦ ℕ) 1 n s)) :
    (lexMultiIndexEquiv (p.insertNth (α := fun _ ↦ ℕ) 1 n) idx).val =
      (lexMultiIndexEquiv n fun j ↦ finCongr
        (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j) (idx (p.succAbove j))).val := by
  have hp0 : (idx p).val = 0 := Nat.lt_one_iff.mp
    (by simpa [Fin.insertNth_apply_same (α := fun _ ↦ ℕ) p 1 n] using (idx p).isLt)
  rw [lexMultiIndexEquiv_val, lexMultiIndexEquiv_val, Fin.sum_univ_succAbove _ p, hp0, zero_mul,
    zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [finCongr_apply, Fin.val_cast]; congr 1
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
    Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same]; simp [Fin.succAbove_lt_succAbove_iff]

/-- Inserting a dummy mode preserves `Matrix.lexVecEquiv` up to `finCongr (prod_insertNth_one)`. -/
theorem lexVecEquiv_dummyModeInsertEquiv {R : Type*} [Semiring R]
    (A : ((j : Fin d) → Fin (n j)) → R) :
    lexVecEquiv (p.insertNth (α := fun _ ↦ ℕ) 1 n) R (dummyModeInsertEquiv n p R A) =
      lexVecEquiv n R A ∘ finCongr (prod_insertNth_one n p) := by
  funext k; obtain ⟨idx, rfl⟩ := (lexMultiIndexEquiv _).surjective k
  rw [Function.comp_apply, show finCongr (prod_insertNth_one n p) (lexMultiIndexEquiv _ idx) =
      lexMultiIndexEquiv n fun j ↦ finCongr
        (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j) (idx (p.succAbove j)) from
    Fin.ext (by simpa using lexMultiIndexEquiv_insertNth_one_val n p idx),
    lexVecEquiv_lexMultiIndexEquiv, lexVecEquiv_lexMultiIndexEquiv, dummyModeInsertEquiv_apply]
end DummyMode
end LexMatricization

/-! ### 3. Iterated row-major Kronecker products (vectors and matrices) -/
section IteratedKronecker
variable {R : Type*} [CommSemiring R]
section Vec
variable {d : ℕ} {n : Fin d → ℕ} (x : (s : Fin d) → Fin (n s) → R)
/-- Iterated row-major Kronecker vector product `x₀ ⊗ ⋯ ⊗ x_{d-1}` via `Matrix.outerProd`. -/
def iteratedSemiTensorVec : Fin (∏ s, n s) → R := lexVecEquiv n R (outerProd x)

theorem iteratedSemiTensorVec_def :
    iteratedSemiTensorVec x = lexVecEquiv n R (outerProd x) := by rfl

@[simp, grind =] theorem iteratedSemiTensorVec_apply (k : Fin (∏ s, n s)) :
    iteratedSemiTensorVec x k = ∏ s : Fin d, x s ((lexMultiIndexEquiv n).symm k s) := by
  rw [iteratedSemiTensorVec_def, lexVecEquiv_apply, outerProd_apply]

@[grind =] theorem iteratedSemiTensorVec_lexMultiIndexEquiv (i : (s : Fin d) → Fin (n s)) :
    iteratedSemiTensorVec x (lexMultiIndexEquiv n i) = ∏ s : Fin d, x s (i s) := by simp

@[simp, grind =] theorem lexVecEquiv_symm_iteratedSemiTensorVec :
    (lexVecEquiv n R).symm (iteratedSemiTensorVec x) = outerProd x :=
  (lexVecEquiv n R).symm_apply_apply (outerProd x)

@[simp, grind =] theorem iteratedSemiTensorVec_update_zero (k : Fin d) :
    iteratedSemiTensorVec (Function.update x k 0) = 0 := by
  rw [iteratedSemiTensorVec_def, outerProd_update_zero, map_zero]

/-- Modewise additivity of `Matrix.iteratedSemiTensorVec`. -/
theorem iteratedSemiTensorVec_update_add (k : Fin d) (u v : Fin (n k) → R) :
    iteratedSemiTensorVec (Function.update x k (u + v)) = iteratedSemiTensorVec
      (Function.update x k u) + iteratedSemiTensorVec (Function.update x k v) := by
  rw [iteratedSemiTensorVec_def, outerProd_update_add, map_add]; rfl

/-- Modewise scalar homogeneity of `Matrix.iteratedSemiTensorVec`. -/
theorem iteratedSemiTensorVec_update_smul (k : Fin d) (c : R) (u : Fin (n k) → R) :
    iteratedSemiTensorVec (Function.update x k (c • u)) =
      c • iteratedSemiTensorVec (Function.update x k u) := by
  rw [iteratedSemiTensorVec_def, outerProd_update_smul, map_smul]; rfl

/-- Dot product of two `Matrix.iteratedSemiTensorVec` vectors factors across modes. -/
theorem dotProduct_iteratedSemiTensorVec (y : (s : Fin d) → Fin (n s) → R) :
    iteratedSemiTensorVec x ⬝ᵥ iteratedSemiTensorVec y = ∏ s : Fin d, (x s ⬝ᵥ y s) := by
  rw [iteratedSemiTensorVec_def, iteratedSemiTensorVec_def, dotProduct_lexVecEquiv,
    show outerProd x ⬝ᵥ outerProd y = ∑ i, outerProd (fun s j ↦ x s j * y s j) i by
      simp only [dotProduct, outerProd_apply, ← Finset.prod_mul_distrib], sum_outerProd]; rfl
end Vec
/-- At order `d = 0`, `Matrix.iteratedSemiTensorVec` is the constant vector `1`. -/
theorem iteratedSemiTensorVec_zero_dim {n : Fin 0 → ℕ} (x : (s : Fin 0) → Fin (n s) → R) :
    iteratedSemiTensorVec x = fun _ ↦ 1 := by ext k; simp

/-- Two-mode specialization of `Matrix.iteratedSemiTensorVec`, matching `Matrix.vecKronecker`. -/
theorem iteratedSemiTensorVec_fin_two {n : Fin 2 → ℕ} (x : (s : Fin 2) → Fin (n s) → R)
    (k : Fin (∏ s, n s)) :
    iteratedSemiTensorVec x k = vecKronecker (x 0) (x 1) (finCongr (Fin.prod_univ_two n) k) := by
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective k
  rw [iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_two,
    finCongr_lexMultiIndexEquiv_fin_two, vecKronecker_finProdFinEquiv]
section Mat
variable {d : ℕ} {m n : Fin d → ℕ} (A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R)
/-- Iterated row-major Kronecker product `A₀ ⊗ ⋯ ⊗ A_{d-1}` indexed via `lexMultiIndexEquiv`. -/
def iteratedLexKronecker : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R := Matrix.of fun r c ↦
  ∏ s : Fin d, A s ((lexMultiIndexEquiv m).symm r s) ((lexMultiIndexEquiv n).symm c s)

theorem iteratedLexKronecker_def : iteratedLexKronecker A = Matrix.of fun r c ↦
    ∏ s : Fin d, A s ((lexMultiIndexEquiv m).symm r s) ((lexMultiIndexEquiv n).symm c s) := by rfl

@[simp, grind =] theorem iteratedLexKronecker_apply (r : Fin (∏ s, m s)) (c : Fin (∏ s, n s)) :
    iteratedLexKronecker A r c =
      ∏ s : Fin d, A s ((lexMultiIndexEquiv m).symm r s) ((lexMultiIndexEquiv n).symm c s) := by rfl

@[grind =] theorem iteratedLexKronecker_apply_lex (i : (s : Fin d) → Fin (m s))
    (j : (s : Fin d) → Fin (n s)) :
    iteratedLexKronecker A (lexMultiIndexEquiv m i) (lexMultiIndexEquiv n j) =
      ∏ s : Fin d, A s (i s) (j s) := by simp

@[simp, grind =] theorem transpose_iteratedLexKronecker :
    (iteratedLexKronecker A)ᵀ = iteratedLexKronecker (fun s ↦ (A s)ᵀ) := by ext c r; rfl

/-- Action of `Matrix.iteratedLexKronecker A` on `Matrix.iteratedSemiTensorVec x`. -/
theorem iteratedLexKronecker_mulVec_iteratedSemiTensorVec (x : (s : Fin d) → Fin (n s) → R) :
    iteratedLexKronecker A *ᵥ iteratedSemiTensorVec x =
      iteratedSemiTensorVec (fun s ↦ A s *ᵥ x s) := by
  ext r; simp only [mulVec, dotProduct]; rw [← (lexMultiIndexEquiv n).sum_comp]
  simp only [iteratedLexKronecker_apply, iteratedSemiTensorVec_apply, Equiv.symm_apply_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun s j ↦ A s ((lexMultiIndexEquiv m).symm r s) j * x s j).symm

private lemma iteratedLexKronecker_update_apply (k : Fin d) (M : Matrix (Fin (m k)) (Fin (n k)) R)
    (r : Fin (∏ s, m s)) (c : Fin (∏ s, n s)) :
    iteratedLexKronecker (Function.update A k M) r c =
      M ((lexMultiIndexEquiv m).symm r k) ((lexMultiIndexEquiv n).symm c k) *
        ∏ s ∈ Finset.univ.erase k, A s ((lexMultiIndexEquiv m).symm r s)
          ((lexMultiIndexEquiv n).symm c s) := by
  rw [iteratedLexKronecker_apply, ← Finset.mul_prod_erase Finset.univ
    (fun s ↦ Function.update A k M s ((lexMultiIndexEquiv m).symm r s)
      ((lexMultiIndexEquiv n).symm c s)) (Finset.mem_univ k), Function.update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun s hs ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])

@[simp, grind =] theorem iteratedLexKronecker_update_zero (k : Fin d) :
    iteratedLexKronecker (Function.update A k 0) = 0 := by
  ext r c; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Modewise additivity of `Matrix.iteratedLexKronecker`. -/
theorem iteratedLexKronecker_update_add (k : Fin d) (B C : Matrix (Fin (m k)) (Fin (n k)) R) :
    iteratedLexKronecker (Function.update A k (B + C)) = iteratedLexKronecker
      (Function.update A k B) + iteratedLexKronecker (Function.update A k C) := by
  ext r c; simp only [Matrix.add_apply, iteratedLexKronecker_update_apply, add_mul]

/-- Modewise scalar homogeneity of `Matrix.iteratedLexKronecker`. -/
theorem iteratedLexKronecker_update_smul (k : Fin d) (c : R)
    (B : Matrix (Fin (m k)) (Fin (n k)) R) : iteratedLexKronecker (Function.update A k (c • B)) =
      c • iteratedLexKronecker (Function.update A k B) := by
  ext r col; simp only [Matrix.smul_apply, smul_eq_mul, iteratedLexKronecker_update_apply]
  exact mul_assoc _ _ _
end Mat
@[simp, grind =] theorem iteratedLexKronecker_one {d : ℕ} {m : Fin d → ℕ} :
    iteratedLexKronecker (fun s : Fin d ↦ (1 : Matrix (Fin (m s)) (Fin (m s)) R)) = 1 := by
  ext r c; obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv m).surjective r
  obtain ⟨j, rfl⟩ := (lexMultiIndexEquiv m).surjective c
  rw [iteratedLexKronecker_apply_lex, Matrix.one_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij ((lexMultiIndexEquiv m).injective h))]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/-- Mixed-product property for `Matrix.iteratedLexKronecker`. -/
theorem iteratedLexKronecker_mul {d : ℕ} {m k n : Fin d → ℕ}
    (A : (s : Fin d) → Matrix (Fin (m s)) (Fin (k s)) R)
    (B : (s : Fin d) → Matrix (Fin (k s)) (Fin (n s)) R) :
    iteratedLexKronecker A * iteratedLexKronecker B = iteratedLexKronecker (fun s ↦ A s * B s) := by
  ext r c; rw [Matrix.mul_apply, ← (lexMultiIndexEquiv k).sum_comp]
  simp only [iteratedLexKronecker_apply, Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun s j ↦
    A s ((lexMultiIndexEquiv m).symm r s) j * B s j ((lexMultiIndexEquiv n).symm c s)).symm

/-- Two-mode specialization of `Matrix.iteratedLexKronecker`, matching `A 0 ⊗ₖ A 1`. -/
theorem iteratedLexKronecker_fin_two {m n : Fin 2 → ℕ}
    (A : (s : Fin 2) → Matrix (Fin (m s)) (Fin (n s)) R) (r : Fin (∏ s, m s)) (c : Fin (∏ s, n s)) :
    iteratedLexKronecker A r c =
      (A 0 ⊗ₖ A 1) (finProdFinEquiv.symm (finCongr (Fin.prod_univ_two m) r))
        (finProdFinEquiv.symm (finCongr (Fin.prod_univ_two n) c)) := by
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv m).surjective r
  obtain ⟨j, rfl⟩ := (lexMultiIndexEquiv n).surjective c
  rw [iteratedLexKronecker_apply_lex, Fin.prod_univ_two, finCongr_lexMultiIndexEquiv_fin_two,
    finCongr_lexMultiIndexEquiv_fin_two, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    kronecker_apply]

/-- At order `d = 0`, every entry of `Matrix.iteratedLexKronecker` equals `1`. -/
theorem iteratedLexKronecker_zero_dim {m n : Fin 0 → ℕ}
    (A : (s : Fin 0) → Matrix (Fin (m s)) (Fin (n s)) R) (r : Fin (∏ s, m s)) (c : Fin (∏ s, n s)) :
    iteratedLexKronecker A r c = 1 := by simp
end IteratedKronecker
section RealFrobenius
variable {d : ℕ} (n : Fin d → ℕ)
/-- Over `ℝ`, `(Matrix.lexVecEquiv n ℝ).symm` is an inner-product isometry onto `frobeniusInner`. -/
theorem frobeniusInner_lexVecEquiv_symm (u v : Fin (∏ s, n s) → ℝ) :
    frobeniusInner ((lexVecEquiv n ℝ).symm u) ((lexVecEquiv n ℝ).symm v) = u ⬝ᵥ v := by
  rw [frobeniusInner_eq_dotProduct, ← dotProduct_lexVecEquiv n]; simp

/-- Over `ℝ`, `(Matrix.lexVecEquiv n ℝ).symm` identifies `frobeniusNorm` with `√(u ⬝ᵥ u)`. -/
theorem frobeniusNorm_lexVecEquiv_symm (u : Fin (∏ s, n s) → ℝ) :
    frobeniusNorm ((lexVecEquiv n ℝ).symm u) = Real.sqrt (u ⬝ᵥ u) := by
  rw [frobeniusNorm_def, frobeniusInner_lexVecEquiv_symm]
end RealFrobenius

/-! ### 4. Covariant Kronecker mode-permutation matrices -/
section KroneckerPermMatrix
variable {d : ℕ}
private lemma fin_val_congr {n : Fin d → ℕ} (i : (s : Fin d) → Fin (n s)) {a b : Fin d}
    (h : a = b) : (i a).val = (i b).val := by subst h; rfl

private lemma lexMultiIndexEquiv_eq_of_val {n₁ n₂ : Fin d → ℕ} (hn : ∀ s, n₁ s = n₂ s)
    (i₁ : (s : Fin d) → Fin (n₁ s)) (i₂ : (s : Fin d) → Fin (n₂ s))
    (hi : ∀ s, (i₁ s).val = (i₂ s).val) :
    finCongr (Finset.prod_congr rfl fun s _ ↦ hn s) (lexMultiIndexEquiv n₁ i₁) =
      lexMultiIndexEquiv n₂ i₂ := by
  ext; simp only [finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_val, lexStride_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hi s, Finset.prod_congr rfl fun t _ ↦ hn t]
section PermSemiring
variable (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
/-- Underlying index bijection `Fin (∏ s, n (σ s)) ≃ Fin (∏ s, n s)` for mode permutation `σ`. -/
def lexPermEquiv : Fin (∏ s, n (σ s)) ≃ Fin (∏ s, n s) :=
  ((lexMultiIndexEquiv (fun s ↦ n (σ s))).symm.trans
    (Equiv.piCongrLeft (fun s : Fin d ↦ Fin (n s)) σ)).trans (lexMultiIndexEquiv n)

theorem lexPermEquiv_def : lexPermEquiv n σ = ((lexMultiIndexEquiv (fun s ↦ n (σ s))).symm.trans
    (Equiv.piCongrLeft (fun s : Fin d ↦ Fin (n s)) σ)).trans (lexMultiIndexEquiv n) := by rfl

theorem lexPermEquiv_symm_lexMultiIndexEquiv (i : (s : Fin d) → Fin (n s)) :
    (lexPermEquiv n σ).symm (lexMultiIndexEquiv n i) =
      lexMultiIndexEquiv (fun s ↦ n (σ s)) (fun s ↦ i (σ s)) := by
  simp only [lexPermEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
section ExplicitR
variable (R : Type*) [Semiring R]
/-- Covariant Kronecker mode-permutation matrix `W^σ_{[n_0, ..., n_{d-1}]}` satisfying
`W *ᵥ iteratedSemiTensorVec x = iteratedSemiTensorVec (fun s ↦ x (σ s))`. -/
def kroneckerPermMatrix : Matrix (Fin (∏ s, n (σ s))) (Fin (∏ s, n s)) R :=
  Matrix.of fun r c ↦ if lexPermEquiv n σ r = c then 1 else 0

theorem kroneckerPermMatrix_def : kroneckerPermMatrix n σ R =
    Matrix.of fun r c ↦ if lexPermEquiv n σ r = c then 1 else 0 := by rfl

/-- Square cast of `Matrix.kroneckerPermMatrix n σ R` via `Fintype.prod_equiv σ`. -/
def kroneckerPermMatrixSq : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
  (kroneckerPermMatrix n σ R).submatrix
    (finCongr (Fintype.prod_equiv σ (fun s ↦ n (σ s)) n fun _ ↦ rfl).symm) id

theorem kroneckerPermMatrixSq_def :
    kroneckerPermMatrixSq n σ R = (kroneckerPermMatrix n σ R).submatrix
      (finCongr (Fintype.prod_equiv σ (fun s ↦ n (σ s)) n fun _ ↦ rfl).symm) id := by rfl
end ExplicitR
section ImplicitR
variable {R : Type*} [Semiring R]
@[simp, grind =] theorem kroneckerPermMatrix_apply (r : Fin (∏ s, n (σ s))) (c : Fin (∏ s, n s)) :
    kroneckerPermMatrix n σ R r c = if lexPermEquiv n σ r = c then 1 else 0 := by rfl

/-- Coordinate pullback action of `Matrix.kroneckerPermMatrix` on an arbitrary vector `v`. -/
theorem kroneckerPermMatrix_mulVec_apply (v : Fin (∏ s, n s) → R) (r : Fin (∏ s, n (σ s))) :
    (kroneckerPermMatrix n σ R *ᵥ v) r = v (lexPermEquiv n σ r) := by simp [mulVec, dotProduct]

/-- Bridge to `Matrix.permuteModes`: `W^σ *ᵥ lexVecEquiv A = lexVecEquiv (permuteModes σ A)`. -/
theorem kroneckerPermMatrix_mulVec (A : ((s : Fin d) → Fin (n s)) → R) :
    kroneckerPermMatrix n σ R *ᵥ lexVecEquiv n R A =
      lexVecEquiv (fun s ↦ n (σ s)) R (permuteModes R σ A) := by
  ext r; rw [kroneckerPermMatrix_mulVec_apply, lexVecEquiv_apply, lexVecEquiv_apply,
    permuteModes_apply]; simp [lexPermEquiv]
end ImplicitR
section Algebra
variable (R : Type*) [Semiring R]
/-- Transpose identity: `(W^σ_{[n]})ᵀ = W^{σ⁻¹}_{[n ∘ σ]}` after casting row indices. -/
theorem transpose_kroneckerPermMatrix : (kroneckerPermMatrix n σ R)ᵀ =
    (kroneckerPermMatrix (fun s ↦ n (σ s)) σ⁻¹ R).submatrix (finCongr (Finset.prod_congr rfl
      fun s _ ↦ congrArg n (by simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]))) id := by
  ext c r; obtain ⟨c₀, rfl⟩ := (lexPermEquiv n σ).symm.surjective r
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective c₀
  simp only [transpose_apply, submatrix_apply, id_eq, kroneckerPermMatrix_apply,
    Equiv.apply_symm_apply]; refine if_congr ?_ rfl rfl
  rw [← Equiv.eq_symm_apply (lexPermEquiv (fun s ↦ n (σ s)) σ⁻¹),
    lexPermEquiv_symm_lexMultiIndexEquiv, lexPermEquiv_symm_lexMultiIndexEquiv,
    ← lexMultiIndexEquiv_eq_of_val (fun s ↦ congrArg n (by simp only [Equiv.Perm.inv_def,
      Equiv.apply_symm_apply])) i (fun s ↦ i (σ (σ⁻¹ s)))
      (fun s ↦ fin_val_congr i (Equiv.apply_symm_apply σ s).symm),
    EmbeddingLike.apply_eq_iff_eq, eq_comm]

@[simp, grind =] theorem kroneckerPermMatrix_mul_transpose :
    kroneckerPermMatrix n σ R * (kroneckerPermMatrix n σ R)ᵀ = 1 := by
  ext r₁ r₂; simp only [Matrix.mul_apply, transpose_apply, kroneckerPermMatrix_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    EmbeddingLike.apply_eq_iff_eq]; by_cases h : r₁ = r₂ <;> simp [h, eq_comm]

@[simp, grind =] theorem transpose_mul_kroneckerPermMatrix :
    (kroneckerPermMatrix n σ R)ᵀ * kroneckerPermMatrix n σ R = 1 := by
  ext c₁ c₂; rw [Matrix.mul_apply, ← (lexPermEquiv n σ).symm.sum_comp]
  simp only [transpose_apply, kroneckerPermMatrix_apply, Equiv.apply_symm_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp, grind =] theorem kroneckerPermMatrixSq_mul_transpose :
    kroneckerPermMatrixSq n σ R * (kroneckerPermMatrixSq n σ R)ᵀ = 1 := by
  let e := finCongr (Fintype.prod_equiv σ (fun s ↦ n (σ s)) n fun _ ↦ rfl).symm
  ext r₁ r₂; have h := congrFun (congrFun (kroneckerPermMatrix_mul_transpose n σ R) (e r₁)) (e r₂)
  simp only [kroneckerPermMatrixSq, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
    Matrix.one_apply] at h ⊢; simpa only [EmbeddingLike.apply_eq_iff_eq] using h

@[simp, grind =] theorem transpose_mul_kroneckerPermMatrixSq :
    (kroneckerPermMatrixSq n σ R)ᵀ * kroneckerPermMatrixSq n σ R = 1 := by
  let e := finCongr (Fintype.prod_equiv σ (fun s ↦ n (σ s)) n fun _ ↦ rfl).symm
  ext c₁ c₂; have h := congrFun (congrFun (transpose_mul_kroneckerPermMatrix n σ R) c₁) c₂
  rw [Matrix.mul_apply] at h ⊢; rw [← e.sum_comp] at h; simpa [kroneckerPermMatrixSq, e] using h

/-- Over any semiring `R`, `Matrix.kroneckerPermMatrixSq n σ R` is a unit with transpose inverse. -/
theorem isUnit_kroneckerPermMatrixSq : IsUnit (kroneckerPermMatrixSq n σ R) :=
  ⟨⟨kroneckerPermMatrixSq n σ R, (kroneckerPermMatrixSq n σ R)ᵀ,
    kroneckerPermMatrixSq_mul_transpose n σ R, transpose_mul_kroneckerPermMatrixSq n σ R⟩, rfl⟩
end Algebra
end PermSemiring
/-- Characteristic covariant action: `W^σ *ᵥ (⨂_s x_s) = ⨂_s x_{σ(s)}`. -/
theorem kroneckerPermMatrix_mulVec_iteratedSemiTensorVec {n : Fin d → ℕ} (σ : Equiv.Perm (Fin d))
    {R : Type*} [CommSemiring R] (x : (s : Fin d) → Fin (n s) → R) :
    kroneckerPermMatrix n σ R *ᵥ iteratedSemiTensorVec x =
      iteratedSemiTensorVec (fun s ↦ x (σ s)) := by
  rw [iteratedSemiTensorVec_def, kroneckerPermMatrix_mulVec, permuteModes_outerProd]; rfl

/-- Existence and uniqueness of `Matrix.kroneckerPermMatrix n σ R` over any commutative semiring. -/
theorem existsUnique_kroneckerPermMatrix (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (R : Type*)
    [CommSemiring R] : ∃! W : Matrix (Fin (∏ s, n (σ s))) (Fin (∏ s, n s)) R,
      ∀ x : (s : Fin d) → Fin (n s) → R,
        W *ᵥ iteratedSemiTensorVec x = iteratedSemiTensorVec (fun s ↦ x (σ s)) := by
  refine ⟨kroneckerPermMatrix n σ R,
    fun x ↦ kroneckerPermMatrix_mulVec_iteratedSemiTensorVec σ x, fun W hW ↦ ?_⟩
  ext r c
  let x : (s : Fin d) → Fin (n s) → R := fun s ↦ Pi.single ((lexMultiIndexEquiv n).symm c s) 1
  have hx : iteratedSemiTensorVec x = Pi.single c (1 : R) := by
    ext k; rw [iteratedSemiTensorVec_def, outerProd_single_one, lexVecEquiv_apply,
      Pi.single_apply, Pi.single_apply]; simp
  have h1 := congrFun (hW x) r
  rw [← kroneckerPermMatrix_mulVec_iteratedSemiTensorVec σ x, hx] at h1
  simpa [mulVec, dotProduct, Pi.single_apply] using h1

/-- Identity permutation yields `1` after casting row indices via `1 s = s`. -/
theorem kroneckerPermMatrix_one (n : Fin d → ℕ) (R : Type*) [Semiring R] :
    (kroneckerPermMatrix n 1 R).submatrix (finCongr (Finset.prod_congr rfl fun s _ ↦
      congrArg n (Equiv.Perm.one_apply s).symm)) id = 1 := by
  ext r c; obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective c
  simp only [submatrix_apply, id_eq, kroneckerPermMatrix_apply, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [← Equiv.eq_symm_apply, lexPermEquiv_symm_lexMultiIndexEquiv,
    ← lexMultiIndexEquiv_eq_of_val (fun s ↦ congrArg n (Equiv.Perm.one_apply s).symm) i
      (fun s ↦ i ((1 : Equiv.Perm (Fin d)) s))
      (fun s ↦ fin_val_congr i (Equiv.Perm.one_apply s).symm), EmbeddingLike.apply_eq_iff_eq]

/-- Composition law: `W^τ_{[n ∘ σ]} * W^σ_{[n]} = W^{σ * τ}_{[n]}` up to row-index cast. -/
theorem kroneckerPermMatrix_mul_kroneckerPermMatrix (n : Fin d → ℕ) (σ τ : Equiv.Perm (Fin d))
    (R : Type*) [Semiring R] : kroneckerPermMatrix (fun s ↦ n (σ s)) τ R *
      kroneckerPermMatrix n σ R = (kroneckerPermMatrix n (σ * τ) R).submatrix (finCongr
        (Finset.prod_congr rfl fun s _ ↦ congrArg n (Equiv.Perm.mul_apply σ τ s).symm)) id := by
  ext r c; obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective c
  rw [Matrix.mul_apply]; simp only [submatrix_apply, id_eq, kroneckerPermMatrix_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; refine if_congr ?_ rfl rfl
  rw [← Equiv.eq_symm_apply (lexPermEquiv n σ), ← Equiv.eq_symm_apply (lexPermEquiv _ τ),
    ← Equiv.eq_symm_apply (lexPermEquiv n (σ * τ)), lexPermEquiv_symm_lexMultiIndexEquiv,
    lexPermEquiv_symm_lexMultiIndexEquiv, lexPermEquiv_symm_lexMultiIndexEquiv,
    ← lexMultiIndexEquiv_eq_of_val (fun s ↦ congrArg n (Equiv.Perm.mul_apply σ τ s).symm)
      (fun s ↦ i (σ (τ s))) (fun s ↦ i ((σ * τ) s))
      (fun s ↦ fin_val_congr i (Equiv.Perm.mul_apply σ τ s).symm), EmbeddingLike.apply_eq_iff_eq]

/-- Over any commutative ring `R`, the inverse of `kroneckerPermMatrixSq` is its transpose. -/
theorem kroneckerPermMatrixSq_inv (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (R : Type*)
    [CommRing R] : (kroneckerPermMatrixSq n σ R)⁻¹ = (kroneckerPermMatrixSq n σ R)ᵀ :=
  inv_eq_right_inv (kroneckerPermMatrixSq_mul_transpose n σ R)
end KroneckerPermMatrix

/-! ### 5. Non-vacuity and non-triviality witnesses -/
/-- Concrete `Fin 3` witness verifying `lexMultiIndexEquiv` (`6`) vs `colMajorEquiv` (`1`). -/
theorem exists_lex_ne_colMajor_fin_three : ∃ (n : Fin 3 → ℕ) (i : (s : Fin 3) → Fin (n s)),
    (lexMultiIndexEquiv n i).val = 6 ∧ (colMajorEquiv n i).val = 1 ∧
      (lexMultiIndexEquiv n i).val ≠ (colMajorEquiv n i).val := by
  let n : Fin 3 → ℕ | 0 => 2 | 1 => 3 | 2 => 2
  let i : (s : Fin 3) → Fin (n s) | 0 => (1 : Fin 2) | 1 => (0 : Fin 3) | 2 => (0 : Fin 2)
  have hs : lexStride n 0 = 6 ∧ lexStride n 1 = 2 ∧ lexStride n 2 = 1 := by decide
  have hl : (lexMultiIndexEquiv n i).val = 6 := by
    rw [lexMultiIndexEquiv_val, Fin.sum_univ_three]; simp [i, n, hs]
  have hc : (colMajorEquiv n i).val = 1 := by
    rw [val_colMajorEquiv, Fin.sum_univ_three]; simp [i, n]
  exact ⟨n, i, hl, hc, by omega⟩

/-- Concrete `Fin 2` witness verifying `iteratedSemiTensorVec` dot-product factorization. -/
theorem exists_iteratedSemiTensorVec_fin_two :
    ∃ x : (s : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) s) → ℤ,
      iteratedSemiTensorVec x ≠ 0 ∧ iteratedSemiTensorVec x ⬝ᵥ iteratedSemiTensorVec x = 225 := by
  let x : (s : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) s) → ℤ | 0 => ![3, 4] | 1 => ![1, 2, 2]
  have hd : iteratedSemiTensorVec x ⬝ᵥ iteratedSemiTensorVec x = 225 := by
    rw [dotProduct_iteratedSemiTensorVec, Fin.prod_univ_two]; decide
  exact ⟨x, fun h ↦ by simp [h] at hd, hd⟩

/-- Concrete `Fin 2` witness verifying nontriviality and `mulVec` of `iteratedLexKronecker`. -/
theorem exists_iteratedLexKronecker_fin_two :
    ∃ (A : (s : Fin 2) → Matrix (Fin 2) (Fin 2) ℤ) (x : (s : Fin 2) → Fin 2 → ℤ),
      iteratedLexKronecker (m := fun _ ↦ 2) (n := fun _ ↦ 2) A ≠ 0 ∧
        iteratedLexKronecker (m := fun _ ↦ 2) (n := fun _ ↦ 2) A *ᵥ
          iteratedSemiTensorVec (n := fun _ ↦ 2) x =
          iteratedSemiTensorVec (n := fun _ ↦ 2) (fun s ↦ A s *ᵥ x s) := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun h ↦ ?_, iteratedLexKronecker_mulVec_iteratedSemiTensorVec _ _⟩
  have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩; simp at h00

/-- Concrete `Fin 3` witness verifying `kroneckerPermMatrix` swaps modes on `(2, 2, 2)`. -/
theorem exists_kroneckerPermMatrix_fin_three :
    ∃ (σ : Equiv.Perm (Fin 3)) (x : (s : Fin 3) → Fin 2 → ℤ),
      kroneckerPermMatrix (fun _ : Fin 3 ↦ 2) σ ℤ ≠ 1 ∧
        kroneckerPermMatrix (fun _ : Fin 3 ↦ 2) σ ℤ *ᵥ
          iteratedSemiTensorVec (n := fun _ : Fin 3 ↦ 2) x =
          iteratedSemiTensorVec (n := fun _ : Fin 3 ↦ 2) (fun s ↦ x (σ s)) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let x : (s : Fin 3) → Fin 2 → ℤ := fun s j ↦ if s = 0 then (j.val : ℤ) else 1
  refine ⟨σ, x, fun h ↦ ?_, kroneckerPermMatrix_mulVec_iteratedSemiTensorVec σ x⟩
  have ha := kroneckerPermMatrix_mulVec_iteratedSemiTensorVec (n := fun _ : Fin 3 ↦ 2) σ x
  rw [h, one_mulVec] at ha; have hv := congrFun ha (lexMultiIndexEquiv _ ![0, 1, 0])
  rw [iteratedSemiTensorVec_lexMultiIndexEquiv, iteratedSemiTensorVec_lexMultiIndexEquiv,
    Fin.prod_univ_three, Fin.prod_univ_three] at hv
  have h01 : x 0 (![0, 1, 0] (0 : Fin 3)) * x 1 (![0, 1, 0] (1 : Fin 3)) *
      x 2 (![0, 1, 0] (2 : Fin 3)) = 0 ∧ x (σ 0) (![0, 1, 0] (0 : Fin 3)) *
      x (σ 1) (![0, 1, 0] (1 : Fin 3)) * x (σ 2) (![0, 1, 0] (2 : Fin 3)) = 1 := by decide
  omega

end Matrix
