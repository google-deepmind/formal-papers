module

public import PaperLib.Algebra.Semiheap.ContractionDiagram

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpness Counterexamples and Diagonal Biunits for Ternary Hypermatrix Products

This module establishes the pairwise distinctness of the four canonical ternary hypermatrix
products `ternaryProd₁`–`ternaryProd₄`, constructs sharpness counterexamples (`diagramRev₁` and
`hadamardTernaryProd`) showing that free-index order preservation and diagram representability are
essential in `contractionDiagram_classification`, proves that the diagonal indicator hypermatrix
`diagBiunit V R` is a one-sided biunit for each of the four canonical products, and proves that
`HypermatrixLeftProd (Fin 2) R` over any nontrivial commutative ring `R` admits no right biunit.

## Main declarations

- `Hypermatrix.ternaryProd_pairwise_distinct`: pairwise separation of `ternaryProd₁`,
  `ternaryProd₂`, `ternaryProd₃`, and `ternaryProd₄` over `Fin 2` and `ℚ`.
- `Hypermatrix.diagramRev₁`, `Hypermatrix.diagramRev₁_counterexample`: opposite-order contraction
  diagram `A_{njk} B_{nlm} C_{ilm}` satisfying generalized associativity while violating
  `PreservesFreeOrder`.
- `Hypermatrix.hadamardTernaryProd`, `Hypermatrix.hadamardTernaryProd_counterexample`: entrywise
  Hadamard ternary product satisfying generalized associativity without being representable by any
  9-slot contraction diagram.
- `Hypermatrix.diagBiunit`, `Hypermatrix.HypermatrixLeftProd.isLeftBiunit_diagBiunit`,
  `Hypermatrix.HypermatrixLeftSwapProd.isLeftBiunit_diagBiunit`,
  `Hypermatrix.HypermatrixRightSwapProd.isRightBiunit_diagBiunit`,
  `Hypermatrix.HypermatrixRightProd.isRightBiunit_diagBiunit`: diagonal indicator hypermatrix
  and its one-sided biunit properties.
- `Hypermatrix.HypermatrixLeftProd.not_isRightBiunit_fin_two`: non-existence of right biunits in
  `HypermatrixLeftProd (Fin 2) R` over a nontrivial commutative ring `R`.

## References

* Viktor Abramov, *Biunits of ternary algebra of hypermatrices*, arXiv:2405.17907 (2024) (source
  licensed under CC BY 4.0).
-/

namespace Hypermatrix

@[expose] public section

/-! ### Sharpness counterexamples and biunit existence/obstruction -/

section HypermatrixBiunit

open scoped Matrix

private def basis3 {V R : Type*} [DecidableEq V] [Zero R] [One R] (a b c : V) :
    Hypermatrix 3 V R :=
  fun idx ↦ if idx = tripleIdx a b c then 1 else 0

/-- Pairwise separation of `ternaryProd₁`, `ternaryProd₂`, `ternaryProd₃`, `ternaryProd₄`
over `V = Fin 2` and `R = ℚ`. -/
theorem ternaryProd_pairwise_distinct :
    (∃ A B C : Hypermatrix 3 (Fin 2) ℚ, ternaryProd₁ A B C ≠ ternaryProd₂ A B C) ∧
    (∃ A B C : Hypermatrix 3 (Fin 2) ℚ, ternaryProd₁ A B C ≠ ternaryProd₃ A B C) ∧
    (∃ A B C : Hypermatrix 3 (Fin 2) ℚ, ternaryProd₁ A B C ≠ ternaryProd₄ A B C) ∧
    (∃ A B C : Hypermatrix 3 (Fin 2) ℚ, ternaryProd₂ A B C ≠ ternaryProd₃ A B C) ∧
    (∃ A B C : Hypermatrix 3 (Fin 2) ℚ, ternaryProd₂ A B C ≠ ternaryProd₄ A B C) ∧
    (∃ A B C : Hypermatrix 3 (Fin 2) ℚ, ternaryProd₃ A B C ≠ ternaryProd₄ A B C) := by
  refine ⟨⟨basis3 0 0 1, basis3 0 0 1, basis3 0 0 0, ?_⟩,
    ⟨basis3 0 0 1, basis3 1 0 1, basis3 1 0 0, ?_⟩,
    ⟨basis3 0 1 0, basis3 0 1 0, basis3 0 0 0, ?_⟩,
    ⟨basis3 0 0 1, basis3 0 1 0, basis3 0 0 0, ?_⟩,
    ⟨basis3 0 0 1, basis3 0 1 0, basis3 0 0 0, ?_⟩,
    ⟨basis3 0 0 0, basis3 0 1 0, basis3 1 0 0, ?_⟩⟩ <;>
    (intro h; have h0 := congrFun h (tripleIdx 0 0 0)
     simp only [ternaryProd₁_apply, ternaryProd₂_apply, ternaryProd₃_apply, ternaryProd₄_apply,
       tripleEntry_def, basis3, Fin.sum_univ_two, funext_iff, Fin.forall_fin_succ, Fin.isValue,
       tripleIdx_zero, tripleIdx_one, tripleIdx_two, Fin.reduceEq] at h0
     norm_num at h0)

/-- Opposite-order generalized-associative diagram `A_{njk} B_{nlm} C_{ilm}` (`ternaryProd₁ C B A`)
showing that `PreservesFreeOrder` is necessary in `contractionDiagram_classification`. -/
def diagramRev₁ : ContractionDiagram where
  out := ![(2, 0), (0, 1), (0, 2)]
  wire := ![((2, 1), (1, 1)), ((2, 2), (1, 2)), ((1, 0), (0, 0))]

@[simp] theorem diagramRev₁_out : diagramRev₁.out = ![(2, 0), (0, 1), (0, 2)] := rfl

@[simp] theorem diagramRev₁_wire :
    diagramRev₁.wire = ![((2, 1), (1, 1)), ((2, 2), (1, 2)), ((1, 0), (0, 0))] := rfl

/-- `diagramRev₁` satisfies partition, no-self-contraction, connectivity, and generalized
associativity, yet fails `PreservesFreeOrder`. -/
theorem diagramRev₁_counterexample :
    diagramRev₁.IsPartition ∧ diagramRev₁.NoSelfContraction ∧ diagramRev₁.IsConnected ∧
      diagramRev₁.IsGenAssoc ∧ ¬ diagramRev₁.PreservesFreeOrder := by
  have hp : diagramRev₁.IsPartition := by decide
  have hno : diagramRev₁.NoSelfContraction := by decide
  have hconn : diagramRev₁.IsConnected := by decide
  have hnot : ¬ diagramRev₁.PreservesFreeOrder := by decide
  have hass : diagramRev₁.IsGenAssoc := fun V R _ _ A B C F G ↦ by
    have heval : ∀ X Y Z : Hypermatrix 3 V R, diagramRev₁.eval X Y Z = ternaryProd₁ Z Y X := by
      intro X Y Z; ext idx
      simp only [ContractionDiagram.eval_apply, sum_tripleIdx, ternaryProd₁_apply, tripleEntry_def]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ ?_
      have h0 : (fun s ↦ diagramRev₁.assign idx (tripleIdx l m n) (0, s)) =
          tripleIdx n (idx 1) (idx 2) := by
        funext s; fin_cases s
        · exact (ContractionDiagram.assign_wire_eq hp idx (tripleIdx l m n) 2).2
        · exact ContractionDiagram.assign_out hp idx (tripleIdx l m n) 1
        · exact ContractionDiagram.assign_out hp idx (tripleIdx l m n) 2
      have h1 : (fun s ↦ diagramRev₁.assign idx (tripleIdx l m n) (1, s)) = tripleIdx n l m := by
        funext s; fin_cases s
        · exact (ContractionDiagram.assign_wire_eq hp idx (tripleIdx l m n) 2).1
        · exact (ContractionDiagram.assign_wire_eq hp idx (tripleIdx l m n) 0).2
        · exact (ContractionDiagram.assign_wire_eq hp idx (tripleIdx l m n) 1).2
      have h2 : (fun s ↦ diagramRev₁.assign idx (tripleIdx l m n) (2, s)) =
          tripleIdx (idx 0) l m := by
        funext s; fin_cases s
        · exact ContractionDiagram.assign_out hp idx (tripleIdx l m n) 0
        · exact (ContractionDiagram.assign_wire_eq hp idx (tripleIdx l m n) 0).1
        · exact (ContractionDiagram.assign_wire_eq hp idx (tripleIdx l m n) 1).1
      rw [h0, h1, h2]; ring
    simp only [heval]
    exact ⟨(ternaryProd₁_assoc_right G F C B A).symm, (ternaryProd₁_assoc_left G F C B A).symm⟩
  exact ⟨hp, hno, hconn, hass, hnot⟩

/-- Entrywise (Hadamard) ternary product `(A * B * C)_{ijk} = A_{ijk} B_{ijk} C_{ijk}`. -/
def hadamardTernaryProd {V R : Type*} [Mul R] (A B C : Hypermatrix 3 V R) : Hypermatrix 3 V R :=
  fun idx ↦ A idx * B idx * C idx

@[simp] theorem hadamardTernaryProd_apply {V R : Type*} [Mul R] (A B C : Hypermatrix 3 V R)
    (idx : Fin 3 → V) : hadamardTernaryProd A B C idx = A idx * B idx * C idx := rfl

/-- Hadamard ternary product satisfies generalized associativity without being representable by
any 9-slot contraction diagram. -/
theorem hadamardTernaryProd_counterexample :
    (∀ (V R : Type*) [Fintype V] [CommSemiring R] (A B C F G : Hypermatrix 3 V R),
      hadamardTernaryProd (hadamardTernaryProd A B C) F G =
        hadamardTernaryProd A (hadamardTernaryProd F C B) G ∧
      hadamardTernaryProd A (hadamardTernaryProd F C B) G =
        hadamardTernaryProd A B (hadamardTernaryProd C F G)) ∧
    ¬ ∃ d : ContractionDiagram, ∀ A B C : Hypermatrix 3 (Fin 2) ℕ,
      d.eval A B C = hadamardTernaryProd A B C := by
  refine ⟨fun V R _ _ A B C F G ↦ ⟨funext fun _ ↦ by simp; ring,
    funext fun _ ↦ by simp; ring⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  have h := congrFun (hd (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)) (tripleIdx 0 0 0)
  simp at h

/-- Diagonal indicator order-3 hypermatrix `δ_{ijk} = 1` if `i = j = k` else `0`. -/
def diagBiunit (V R : Type*) [DecidableEq V] [Zero R] [One R] : Hypermatrix 3 V R :=
  fun idx ↦ if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0

@[simp] theorem diagBiunit_apply {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (idx : Fin 3 → V) : diagBiunit V R idx = if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0 := rfl

private lemma diagBiunit_left_sum {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Hypermatrix 3 V R) (idx : Fin 3 → V) (f : V → V → V → R)
    (hf : ∀ l m n, f l m n = diagBiunit V R (tripleIdx (idx 0) l m) *
      diagBiunit V R (tripleIdx n l m) * A (tripleIdx n (idx 1) (idx 2))) :
    (∑ l : V, ∑ m : V, ∑ n : V, f l m n) = A idx := by
  simp_rw [hf, diagBiunit, tripleIdx_zero, tripleIdx_one, tripleIdx_two]
  rw [Finset.sum_eq_single_of_mem (idx 0) (Finset.mem_univ _) fun l _ hl ↦
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ by simp [hl.symm]]
  rw [Finset.sum_eq_single_of_mem (idx 0) (Finset.mem_univ _) fun m _ hm ↦
    Finset.sum_eq_zero fun n _ ↦ by simp [hm.symm]]
  rw [Finset.sum_eq_single_of_mem (idx 0) (Finset.mem_univ _) fun n _ hn ↦ by simp [hn]]
  simp [tripleIdx_self]

private lemma diagBiunit_right_sum {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Hypermatrix 3 V R) (idx : Fin 3 → V) (f : V → V → V → R)
    (hf : ∀ l m n, f l m n = A (tripleIdx (idx 0) (idx 1) l) *
      diagBiunit V R (tripleIdx n m l) * diagBiunit V R (tripleIdx m n (idx 2))) :
    (∑ l : V, ∑ m : V, ∑ n : V, f l m n) = A idx := by
  simp_rw [hf, diagBiunit, tripleIdx_zero, tripleIdx_one, tripleIdx_two]
  rw [Finset.sum_eq_single_of_mem (idx 2) (Finset.mem_univ _) fun l _ hl ↦
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ by
      by_cases hm2 : m = idx 2 <;> by_cases hn2 : n = idx 2 <;> simp [hm2, hn2, hl.symm]]
  rw [Finset.sum_eq_single_of_mem (idx 2) (Finset.mem_univ _) fun m _ hm ↦
    Finset.sum_eq_zero fun n _ ↦ by by_cases hn2 : n = idx 2 <;> simp [hn2, hm, hm.symm]]
  rw [Finset.sum_eq_single_of_mem (idx 2) (Finset.mem_univ _) fun n _ hn ↦ by simp [hn, hn.symm]]
  simp [tripleIdx_self]

/-- `diagBiunit V R` is a left biunit in `HypermatrixLeftProd V R`. -/
theorem HypermatrixLeftProd.isLeftBiunit_diagBiunit (V R : Type*) [Fintype V] [DecidableEq V]
    [CommSemiring R] : Semiheap.IsLeftBiunit (⟨diagBiunit V R⟩ : HypermatrixLeftProd V R) :=
  fun A ↦
  HypermatrixLeftProd.ext (funext fun idx ↦ diagBiunit_left_sum A.val idx _ fun _ _ _ ↦ rfl)

/-- `diagBiunit V R` is a left biunit in `HypermatrixLeftSwapProd V R`. -/
theorem HypermatrixLeftSwapProd.isLeftBiunit_diagBiunit (V R : Type*) [Fintype V] [DecidableEq V]
    [CommSemiring R] : Semiheap.IsLeftBiunit (⟨diagBiunit V R⟩ : HypermatrixLeftSwapProd V R) :=
  fun A ↦
  HypermatrixLeftSwapProd.ext (funext fun idx ↦ diagBiunit_left_sum A.val idx _ fun l m _ ↦ by
    by_cases hlm : l = m <;>
      simp [diagBiunit, tripleIdx_zero, tripleIdx_one, tripleIdx_two, tripleEntry_def, hlm,
        eq_comm])

/-- `diagBiunit V R` is a right biunit in `HypermatrixRightSwapProd V R`. -/
theorem HypermatrixRightSwapProd.isRightBiunit_diagBiunit (V R : Type*) [Fintype V] [DecidableEq V]
    [CommSemiring R] : Semiheap.IsRightBiunit (⟨diagBiunit V R⟩ : HypermatrixRightSwapProd V R) :=
  fun A ↦
  HypermatrixRightSwapProd.ext (funext fun idx ↦ diagBiunit_right_sum A.val idx _ fun _ _ _ ↦ rfl)

/-- `diagBiunit V R` is a right biunit in `HypermatrixRightProd V R`. -/
theorem HypermatrixRightProd.isRightBiunit_diagBiunit (V R : Type*) [Fintype V] [DecidableEq V]
    [CommSemiring R] : Semiheap.IsRightBiunit (⟨diagBiunit V R⟩ : HypermatrixRightProd V R) :=
  fun A ↦
  HypermatrixRightProd.ext (funext fun idx ↦ diagBiunit_right_sum A.val idx _ fun _ m n ↦ by
    by_cases hmn : m = n <;>
      simp [diagBiunit, tripleIdx_zero, tripleIdx_one, tripleIdx_two, tripleEntry_def, hmn,
        eq_comm])

private lemma matrix_fin2_mul_fin2_prod_ne_one {R : Type*} [CommRing R] [Nontrivial R]
    (P Q : Matrix (Fin 2) (Fin 2 × Fin 2) R) : Pᵀ * Q ≠ 1 := by
  intro h
  have h0000 := congrFun (congrFun h (0, 0)) (0, 0)
  have h0001 := congrFun (congrFun h (0, 0)) (0, 1)
  have h0100 := congrFun (congrFun h (0, 1)) (0, 0)
  have h0101 := congrFun (congrFun h (0, 1)) (0, 1)
  have h0010 := congrFun (congrFun h (0, 0)) (1, 0)
  have h0110 := congrFun (congrFun h (0, 1)) (1, 0)
  have h1010 := congrFun (congrFun h (1, 0)) (1, 0)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
    Prod.mk.injEq, Fin.reduceEq, and_true, and_false, ↓reduceIte]
    at h0000 h0001 h0100 h0101 h0010 h0110 h1010
  have h01 : (1 : R) = 0 := by
    let a := P 0 (0, 0); let b := P 1 (0, 0); let c := P 0 (0, 1); let d := P 1 (0, 1)
    let e := P 0 (1, 0); let f := P 1 (1, 0)
    let x := Q 0 (0, 0); let y := Q 1 (0, 0); let z := Q 0 (0, 1); let w := Q 1 (0, 1)
    let u := Q 0 (1, 0); let v := Q 1 (1, 0)
    have hdet : (a * d - b * c) * (x * w - y * z) = 1 := by
      calc (a * d - b * c) * (x * w - y * z)
          = (a * x + b * y) * (c * z + d * w) - (a * z + b * w) * (c * x + d * y) := by ring
        _ = 1 * 1 - 0 * 0 := by rw [h0000, h0101, h0001, h0100]
        _ = 1 := by ring
    have hu : (a * d - b * c) * u = 0 := by
      calc (a * d - b * c) * u = d * (a * u + b * v) - b * (c * u + d * v) := by ring
        _ = d * 0 - b * 0 := by rw [h0010, h0110]
        _ = 0 := by ring
    have hv : (a * d - b * c) * v = 0 := by
      calc (a * d - b * c) * v = a * (c * u + d * v) - c * (a * u + b * v) := by ring
        _ = a * 0 - c * 0 := by rw [h0110, h0010]
        _ = 0 := by ring
    calc (1 : R) = (a * d - b * c) * (x * w - y * z) * (e * u + f * v) := by
          rw [hdet, h1010, mul_one]
      _ = (x * w - y * z) * (e * ((a * d - b * c) * u) + f * ((a * d - b * c) * v)) := by ring
      _ = 0 := by rw [hu, hv]; ring
  exact one_ne_zero h01

/-- In `HypermatrixLeftProd (Fin 2) R` over a nontrivial commutative ring `R`, no right biunit
exists (so no two-sided biunit exists). -/
theorem HypermatrixLeftProd.not_isRightBiunit_fin_two (R : Type*) [CommRing R] [Nontrivial R]
    (e : HypermatrixLeftProd (Fin 2) R) : ¬ Semiheap.IsRightBiunit e := by
  intro he
  let M : Matrix (Fin 2) (Fin 2 × Fin 2) R := (leftProdEquivTransposeMatrix (Fin 2) R e).val
  refine matrix_fin2_mul_fin2_prod_ne_one M M ?_
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  let A : HypermatrixLeftProd (Fin 2) R :=
    ⟨fun idx ↦ if idx = tripleIdx 0 p1 p2 then 1 else 0⟩
  have hA := congrFun (congrArg HypermatrixLeftProd.val (he A)) (tripleIdx 0 q1 q2)
  have hA0 : ∀ r1 r2 : Fin 2,
      (if tripleIdx 0 r1 r2 = tripleIdx 0 p1 p2 then (1 : R) else 0) =
        if r1 = p1 ∧ r2 = p2 then 1 else 0 := fun r1 r2 ↦ by
    congr 1; apply propext; constructor <;> intro hr
    · exact ⟨congrFun hr 1, congrFun hr 2⟩
    · rcases hr with ⟨rfl, rfl⟩; rfl
  simp only [HypermatrixLeftProd.val_br, ternaryProd₁_apply, tripleEntry_def, A,
    Fin.sum_univ_two, tripleIdx_zero, tripleIdx_one, tripleIdx_two, M, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq, leftProdEquivTransposeMatrix_apply]
    at hA ⊢
  simp only [hA0] at hA
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
       and_true, and_false, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add] at hA ⊢;
     exact hA)

end HypermatrixBiunit

end

end Hypermatrix
