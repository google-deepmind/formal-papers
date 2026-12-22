module

public import PaperLib.LinearAlgebra.NonnegativeTensor.DegreeBound

import Mathlib.Tactic.NormNum

/-!
# Strong Primitivity and Strongly Primitive Degree of Nonnegative Hypermatrices

Theory of Shao's strong primitivity and the strongly primitive degree `η(𝒜)` for nonnegative
order-`m` hypermatrices on a finite index type `V`:

1. **Definitions and order characterization** (`Hypermatrix.IsStronglyPrimitive`,
   `Hypermatrix.strongPrimitiveDegree`,
   `Hypermatrix.IsStronglyPrimitive.isLeast_strongPrimitiveDegree`,
   `Hypermatrix.IsStronglyPrimitive.strongPrimitiveDegree_pos`,
   `Hypermatrix.IsStronglyPrimitive.shaoPow_strongPrimitiveDegree_pos`,
   `Hypermatrix.strongPrimitiveDegree_le_of_forall_pos`,
   `Hypermatrix.strongPrimitiveDegree_eq_zero_of_not_isStronglyPrimitive`):
   entrywise positivity of some positive Shao power `shaoPow A k` and least-exponent properties.
2. **Comparison with primitivity and order-`2` coincidence**
   (`Hypermatrix.IsStronglyPrimitive.isPrimitive`,
   `Hypermatrix.IsStronglyPrimitive.primitiveDegree_le_strongPrimitiveDegree`,
   `Hypermatrix.isStronglyPrimitive_ofMatrix_iff`, `Hypermatrix.strongPrimitiveDegree_ofMatrix`):
   every strongly primitive hypermatrix of order `2 ≤ m` is primitive with `γ(𝒜) ≤ η(𝒜)`, and
   at `m = 2` strong primitivity coincides with matrix primitivity
   (`(ofMatrix M).strongPrimitiveDegree = M.primitiveIndex` for nonnegative `M`).
3. **Tail-positivity necessary condition and witnesses**
   (`Hypermatrix.IsStronglyPrimitive.exists_pos_cons`):
   every tail multi-index `α : Fin d → V` admits `i : V` with `0 < A (Fin.cons i α)`, together
   with sharpness and `Fin 3` separation witnesses (`shaoPow_one_allOnesTensor`,
   `isStronglyPrimitive_allOnesTensor`, `strongPrimitiveDegree_allOnesTensor`,
   `not_isStronglyPrimitive_wielandtOrderThreeFinThree`,
   `exists_isPrimitive_not_isStronglyPrimitive_fin_three`, `not_isStronglyPrimitive_unitTensor`).

## Main declarations

* `Hypermatrix.IsStronglyPrimitive`, `Hypermatrix.isStronglyPrimitive_def`,
  `Hypermatrix.isStronglyPrimitive_iff`, `Hypermatrix.strongPrimitiveDegree`,
  `Hypermatrix.strongPrimitiveDegree_def`,
  `Hypermatrix.strongPrimitiveDegree_eq_zero_of_not_isStronglyPrimitive`,
  `Hypermatrix.IsStronglyPrimitive.isLeast_strongPrimitiveDegree`,
  `Hypermatrix.IsStronglyPrimitive.strongPrimitiveDegree_pos`,
  `Hypermatrix.IsStronglyPrimitive.shaoPow_strongPrimitiveDegree_pos`,
  `Hypermatrix.strongPrimitiveDegree_le_of_forall_pos`
* `Hypermatrix.IsStronglyPrimitive.isPrimitive`,
  `Hypermatrix.IsStronglyPrimitive.primitiveDegree_le_strongPrimitiveDegree`,
  `Hypermatrix.isStronglyPrimitive_ofMatrix_iff`, `Hypermatrix.strongPrimitiveDegree_ofMatrix`
* `Hypermatrix.IsStronglyPrimitive.exists_pos_cons`
* `Hypermatrix.shaoPow_one_allOnesTensor`, `Hypermatrix.isStronglyPrimitive_allOnesTensor`,
  `Hypermatrix.strongPrimitiveDegree_allOnesTensor`,
  `Hypermatrix.not_isStronglyPrimitive_unitTensor`,
  `Hypermatrix.not_isStronglyPrimitive_wielandtOrderThreeFinThree`,
  `Hypermatrix.exists_isPrimitive_not_isStronglyPrimitive_fin_three`

## References

* Pingzhi Yuan, Zilong He, Lihua You, *New result and some open problems on the primitive degree
  of nonnegative tensors*, arXiv:1408.3457 (2014) (source licensed under CC BY 3.0).
-/

namespace Hypermatrix

section StrongPrimitivityDefs

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Shao's strong primitivity: a real order-`m` hypermatrix `A` is *strongly primitive* if `A` is
entrywise nonnegative and admits a positive Shao power `shaoPow A k` (`0 < k`) whose entries are
all strictly positive. -/
@[expose] public def IsStronglyPrimitive (A : Hypermatrix m V ℝ) : Prop :=
  A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx

public theorem isStronglyPrimitive_def (A : Hypermatrix m V ℝ) :
    A.IsStronglyPrimitive =
      (A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx) :=
  rfl

public theorem isStronglyPrimitive_iff (A : Hypermatrix m V ℝ) :
    A.IsStronglyPrimitive ↔
      A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx :=
  Iff.rfl

/-- The strongly primitive degree `η(A)` (`0` when `A` is not strongly primitive). -/
@[expose] public noncomputable def strongPrimitiveDegree (A : Hypermatrix m V ℝ) : ℕ :=
  sInf { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx }

public theorem strongPrimitiveDegree_def (A : Hypermatrix m V ℝ) :
    A.strongPrimitiveDegree =
      sInf
        { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx } :=
  rfl

/-- Totalized value guard: if `A` is not strongly primitive, `A.strongPrimitiveDegree = 0`. -/
public theorem strongPrimitiveDegree_eq_zero_of_not_isStronglyPrimitive {A : Hypermatrix m V ℝ}
    (hnp : ¬ A.IsStronglyPrimitive) : A.strongPrimitiveDegree = 0 := by
  rw [strongPrimitiveDegree_def]
  have hEmpty :
      { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx } =
        ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hnn, hk, hpos⟩
    exact hnp ⟨hnn, k, hk, hpos⟩
  rw [hEmpty, Nat.sInf_empty]

/-- Least-exponent characterization of `A.strongPrimitiveDegree` for strongly primitive `A`. -/
public theorem IsStronglyPrimitive.isLeast_strongPrimitiveDegree {A : Hypermatrix m V ℝ}
    (hA : A.IsStronglyPrimitive) :
    IsLeast
      { k : ℕ | 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx }
      A.strongPrimitiveDegree := by
  let S : Set ℕ :=
    { k : ℕ | 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx }
  have hS_ne : S.Nonempty := hA.2
  have hEq :
      { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx } =
        S := by
    ext k
    exact and_iff_right hA.1
  rw [strongPrimitiveDegree_def, hEq]
  exact ⟨Nat.sInf_mem hS_ne, fun _ hk ↦ Nat.sInf_le hk⟩

/-- For a strongly primitive hypermatrix `A`, `0 < A.strongPrimitiveDegree`. -/
public theorem IsStronglyPrimitive.strongPrimitiveDegree_pos {A : Hypermatrix m V ℝ}
    (hA : A.IsStronglyPrimitive) : 0 < A.strongPrimitiveDegree :=
  hA.isLeast_strongPrimitiveDegree.1.1

/-- For a strongly primitive hypermatrix `A`, every entry of `shaoPow A A.strongPrimitiveDegree`
is strictly positive. -/
public theorem IsStronglyPrimitive.shaoPow_strongPrimitiveDegree_pos {A : Hypermatrix m V ℝ}
    (hA : A.IsStronglyPrimitive) (idx : Fin ((m - 1) ^ A.strongPrimitiveDegree + 1) → V) :
    0 < shaoPow A A.strongPrimitiveDegree idx :=
  hA.isLeast_strongPrimitiveDegree.1.2 idx

/-- Any positive `k` with `shaoPow A k > 0` entrywise bounds `A.strongPrimitiveDegree` above. -/
public theorem strongPrimitiveDegree_le_of_forall_pos {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    {k : ℕ} (hk : 0 < k) (hpos : ∀ idx : Fin ((m - 1) ^ k + 1) → V, 0 < shaoPow A k idx) :
    A.strongPrimitiveDegree ≤ k := by
  have hsp : A.IsStronglyPrimitive := ⟨hA, k, hk, hpos⟩
  exact hsp.isLeast_strongPrimitiveDegree.2 ⟨hk, hpos⟩

end StrongPrimitivityDefs

section ComparisonAndMatrix

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Every strongly primitive order-`m` (`2 ≤ m`) hypermatrix `A` is primitive. -/
public theorem IsStronglyPrimitive.isPrimitive (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsStronglyPrimitive) : A.IsPrimitive := by
  obtain ⟨hnn, k, hk, hpos⟩ := hA
  refine (isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm A).mpr ⟨hnn, k, hk, fun u j ↦ ?_⟩
  rw [majorizationMatrix_apply]
  exact hpos (majorizationIdx ((m - 1) ^ k + 1) u j)

/-- Every strongly primitive order-`m` (`2 ≤ m`) hypermatrix `A` satisfies
`A.primitiveDegree ≤ A.strongPrimitiveDegree`. -/
public theorem IsStronglyPrimitive.primitiveDegree_le_strongPrimitiveDegree (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsStronglyPrimitive) :
    A.primitiveDegree ≤ A.strongPrimitiveDegree := by
  refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA.1 hA.strongPrimitiveDegree_pos
    fun u j ↦ ?_
  rw [majorizationMatrix_apply]
  exact hA.shaoPow_strongPrimitiveDegree_pos (majorizationIdx _ u j)

private lemma shaoPow_ofMatrix_eq [DecidableEq V] (M : Matrix V V ℝ) (k : ℕ) :
    shaoPow (ofMatrix M) k = castOrder (by simp : 2 = (2 - 1) ^ k + 1) (ofMatrix (M ^ k)) := by
  ext idx
  rw [castOrder_apply, ofMatrix_apply, ← majorizationMatrix_shaoPow_ofMatrix M k,
    majorizationMatrix_apply]
  congr 1
  ext p
  rcases p with ⟨p, hp⟩
  have hpow : (2 - 1) ^ k + 1 = 2 := by simp
  have hp2 : p = 0 ∨ p = 1 := by omega
  rcases hp2 with rfl | rfl
  · rfl
  · rfl

/-- For an order-`2` matrix `M : Matrix V V ℝ`, `ofMatrix M` is strongly primitive if and only if
`M` is primitive. -/
public theorem isStronglyPrimitive_ofMatrix_iff [DecidableEq V] (M : Matrix V V ℝ) :
    (ofMatrix M).IsStronglyPrimitive ↔ M.IsPrimitive := by
  rw [isStronglyPrimitive_iff, isNonneg_ofMatrix_iff, Matrix.isPrimitive_iff]
  refine and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j
    have hidx := h (Fin.cons i (fun _ : Fin ((2 - 1) ^ k) ↦ j))
    rw [shaoPow_ofMatrix_eq, castOrder_apply, ofMatrix_apply] at hidx
    exact hidx
  · intro h idx
    rw [shaoPow_ofMatrix_eq, castOrder_apply, ofMatrix_apply]
    exact h _ _

/-- For an entrywise nonnegative matrix `M : Matrix V V ℝ`,
`(ofMatrix M).strongPrimitiveDegree = M.primitiveIndex`. -/
public theorem strongPrimitiveDegree_ofMatrix [DecidableEq V] {M : Matrix V V ℝ}
    (hM_nn : ∀ i j : V, 0 ≤ M i j) :
    (ofMatrix M).strongPrimitiveDegree = M.primitiveIndex := by
  by_cases hM : M.IsPrimitive
  · have hT : (ofMatrix M).IsStronglyPrimitive := (isStronglyPrimitive_ofMatrix_iff M).mpr hM
    apply le_antisymm
    · refine hT.isLeast_strongPrimitiveDegree.2 ⟨hM.primitiveIndex_pos, fun idx ↦ ?_⟩
      rw [shaoPow_ofMatrix_eq, castOrder_apply, ofMatrix_apply]
      exact hM.pow_primitiveIndex_pos _ _
    · refine Matrix.primitiveIndex_le hT.strongPrimitiveDegree_pos fun i j ↦ ?_
      have hidx := hT.shaoPow_strongPrimitiveDegree_pos
        (Fin.cons i (fun _ : Fin ((2 - 1) ^ (ofMatrix M).strongPrimitiveDegree) ↦ j))
      rw [shaoPow_ofMatrix_eq, castOrder_apply, ofMatrix_apply] at hidx
      exact hidx
  · have hT : ¬ (ofMatrix M).IsStronglyPrimitive := by rwa [isStronglyPrimitive_ofMatrix_iff]
    rw [strongPrimitiveDegree_eq_zero_of_not_isStronglyPrimitive hT,
      Matrix.primitiveIndex_eq_zero_of_nonneg_of_not_isPrimitive hM_nn hM]

end ComparisonAndMatrix

section TailPositivity

variable {d : ℕ} {V : Type*} [Fintype V]

/-- **Necessary tail-positivity condition for strong primitivity**: if `1 ≤ d` and
`A : Hypermatrix (d + 1) V ℝ` is strongly primitive, then every tail multi-index `α : Fin d → V`
admits at least one head coordinate `i : V` with `0 < A (Fin.cons i α)`. -/
public theorem IsStronglyPrimitive.exists_pos_cons (hd : 1 ≤ d) {A : Hypermatrix (d + 1) V ℝ}
    (hA : A.IsStronglyPrimitive) (α : Fin d → V) :
    ∃ i : V, 0 < A (Fin.cons i α) := by
  obtain ⟨hnn, k, hk_pos, hpow_pos⟩ := hA
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
  let t : Fin (d ^ k' * d) → V := fun s ↦ α (finProdFinEquiv.symm s).2
  let i₀ : V := α ⟨0, hd⟩
  have hord : d ^ k' * d + 1 = (d + 1 - 1) ^ (k' + 1) + 1 := by simp [Nat.pow_succ]
  have hpos := hpow_pos (Fin.cons i₀ t ∘ Fin.cast hord.symm)
  change 0 < shaoPow A (k' + 1) (Fin.cons i₀ t ∘ Fin.cast hord.symm) at hpos
  have hpow_cast :
      shaoPow A (k' + 1) (Fin.cons i₀ t ∘ Fin.cast hord.symm) =
        generalMulTensor (shaoPow A k') A (Fin.cons i₀ t) := rfl
  rw [hpow_cast, generalMulTensor_cons, generalMul_def] at hpos
  have hpow_nn := hnn.shaoPow k'
  have hterm_nn (m : Fin (d ^ k') → V) :
      0 ≤ shaoPow A k' (Fin.cons i₀ m) *
        ∏ j : Fin (d ^ k'), A (Fin.cons (m j) fun l ↦ t (finProdFinEquiv (j, l))) :=
    mul_nonneg (hpow_nn _) (Finset.prod_nonneg fun j _ ↦ hnn _)
  obtain ⟨m, -, hm_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun m _ ↦ hterm_nn m).mp hpos
  have hprod_pos :
      0 < ∏ j : Fin (d ^ k'), A (Fin.cons (m j) fun l ↦ t (finProdFinEquiv (j, l))) :=
    pos_of_mul_pos_right hm_pos (hpow_nn _)
  let j₀ : Fin (d ^ k') := ⟨0, Nat.pow_pos hd⟩
  have hj₀_pos : 0 < A (Fin.cons (m j₀) fun l ↦ t (finProdFinEquiv (j₀, l))) := by
    by_contra hle
    have hzero : A (Fin.cons (m j₀) fun l ↦ t (finProdFinEquiv (j₀, l))) = 0 :=
      le_antisymm (not_lt.mp hle) (hnn _)
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have htail : (fun l ↦ t (finProdFinEquiv (j₀, l))) = α := funext fun l ↦ by
    change α (finProdFinEquiv.symm (finProdFinEquiv (j₀, l))).2 = α l
    rw [finProdFinEquiv.symm_apply_apply]
  rw [htail] at hj₀_pos
  exact ⟨m j₀, hj₀_pos⟩

end TailPositivity

section Witnesses

/-- For `1 ≤ m`, every `1`-st Shao power entry of `allOnesTensor m V` (`[Fintype V]`) is `1`. -/
public theorem shaoPow_one_allOnesTensor {m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m)
    (idx : Fin ((m - 1) ^ 1 + 1) → V) :
    shaoPow (allOnesTensor m V : Hypermatrix m V ℝ) 1 idx = 1 := by
  rw [shaoPow_one hm, castOrder_apply, allOnesTensor_apply]

/-- For every `1 ≤ m`, `allOnesTensor m V` is strongly primitive. -/
public theorem isStronglyPrimitive_allOnesTensor {m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m) :
    (allOnesTensor m V : Hypermatrix m V ℝ).IsStronglyPrimitive :=
  ⟨isNonneg_allOnesTensor m V, 1, Nat.one_pos, fun idx ↦ by
    rw [shaoPow_one_allOnesTensor hm]; exact zero_lt_one⟩

/-- For every `1 ≤ m`, `allOnesTensor m V` has strongly primitive degree `1`. -/
@[simp]
public theorem strongPrimitiveDegree_allOnesTensor {m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m) :
    (allOnesTensor m V : Hypermatrix m V ℝ).strongPrimitiveDegree = 1 := by
  have hsp := isStronglyPrimitive_allOnesTensor (V := V) hm
  exact le_antisymm
    (strongPrimitiveDegree_le_of_forall_pos (isNonneg_allOnesTensor m V) Nat.one_pos fun idx ↦ by
      rw [shaoPow_one_allOnesTensor hm]; exact zero_lt_one)
    hsp.strongPrimitiveDegree_pos

/-- On a nontrivial finite index type `V`, `unitTensor m V` (`2 ≤ m`) is not strongly primitive. -/
public theorem not_isStronglyPrimitive_unitTensor {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (hm : 2 ≤ m) :
    ¬ (unitTensor m V : Hypermatrix m V ℝ).IsStronglyPrimitive :=
  fun hsp ↦ not_isPrimitive_unitTensor hm (hsp.isPrimitive hm)

/-- Separation witness on `Fin 3`: `wielandtOrderThreeFinThree` is primitive (`primitiveDegree = 5`)
yet not strongly primitive. -/
public theorem not_isStronglyPrimitive_wielandtOrderThreeFinThree :
    ¬ wielandtOrderThreeFinThree.IsStronglyPrimitive := by
  intro hsp
  let α : Fin 2 → Fin 3 := ![0, 1]
  obtain ⟨i, hi⟩ := hsp.exists_pos_cons (by decide : 1 ≤ 2) α
  have h0 : wielandtOrderThreeFinThree (Fin.cons i α) = 0 := by
    rw [wielandtOrderThreeFinThree_apply]
    simp [α]
  rw [h0] at hi
  exact lt_irrefl 0 hi

/-- Concrete separation theorem on `Fin 3`: there exists a primitive order-`3` hypermatrix that is
not strongly primitive. -/
public theorem exists_isPrimitive_not_isStronglyPrimitive_fin_three :
    ∃ A : Hypermatrix 3 (Fin 3) ℝ, A.IsPrimitive ∧ ¬ A.IsStronglyPrimitive :=
  ⟨wielandtOrderThreeFinThree, isPrimitive_wielandtOrderThreeFinThree,
    not_isStronglyPrimitive_wielandtOrderThreeFinThree⟩

end Witnesses

end Hypermatrix
