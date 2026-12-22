/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Row-`ℓ₁` Determinant Bounds and Bounded Integer Bases for Matrix Kernels

For a square matrix `M` over a linearly ordered commutative ring, the Leibniz expansion of the
determinant yields the combinatorial row-`ℓ₁` bound `|M.det| ≤ ∏ i, ∑ j, |M i j|` (a strengthened
combinatorial counterpart to Hadamard's inequality since `‖v‖₂ ≤ ‖v‖₁`). Expressing each adjugate
entry `M.adjugate i j` via `Matrix.adjugate_apply` as the determinant of `M` with row `j` replaced
by a standard basis vector immediately bounds `|M.adjugate i j| ≤ B ^ (Fintype.card n - 1)` whenever
every row of `M` has `ℓ₁`-norm at most `B` (`1 ≤ B`).

Combining cofactor inversion with greedy basis completion by standard basis vectors yields two
structural consequences for any `m × n` integer matrix `B` whose rows have `ℓ₁`-norm at most `k`
(`1 ≤ k`):
1. Over any characteristic-zero field `K`, `ker (B.mulVecLin)` admits a basis of `d ≤ n` integer
   vectors with entries bounded in absolute value by `k ^ (n - 1)`, together with `d` pivot
   coordinates `ρ : Fin d → Fin n` and an integer scaling factor `1 ≤ D ≤ k ^ n` reconstructing
   every `α ∈ ker (B.mulVecLin)` from `α ∘ ρ` via Cramer's rule.
2. Any nonempty polytope `{x ∈ ℝ^n | lo_j / L ≤ x_j ≤ hi_j / L ∧ B x = 0}` with integer box
   numerators `lo, hi` and positive integer denominator `L` contains a rational extreme point with
   integer denominator `D * L` where `1 ≤ D ≤ k ^ n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.rowL1`: the `ℓ₁`-norm `∑ j, |M i j|` of row `i` of a matrix `M`.

## Main results

* `PaperLib.Matrix.abs_det_le_prod_rowL1`: `|M.det| ≤ ∏ i, rowL1 M i`.
* `PaperLib.Matrix.abs_det_le_pow_of_rowL1_le`: if `0 ≤ B` and every row has `rowL1 M i ≤ B`, then
  `|M.det| ≤ B ^ Fintype.card n`.
* `PaperLib.Matrix.abs_adjugate_apply_le_pow_of_rowL1_le`: if every row has `rowL1 M r ≤ B`, then
  `|M.adjugate i j| ≤ B ^ (Fintype.card n - 1)`.
* `PaperLib.Matrix.exists_int_kernel_basis_of_rowL1_le`: existence of an integer kernel basis with
  entries `≤ k ^ (n - 1)` and Cramer pivot reconstruction with denominator `1 ≤ D ≤ k ^ n`.
* `PaperLib.Matrix.exists_int_scaled_solution_in_box_ker_of_rowL1_le`: existence of a rational
  solution in a bounded rational box intersected with `ker B` of denominator `D * L` with
  `1 ≤ D ≤ k ^ n`.

## References

* [J. Hadamard, *Résolution d'une question relative aux déterminants*][hadamard1893] (1893),
  Bulletin des Sciences Mathématiques (2) **17**, 240–246.
* [A. Schrijver, *Theory of Linear and Integer Programming*][schrijver1986] (1986),
Wiley-Interscience
  Series in Discrete Mathematics, John Wiley & Sons, Chichester, Ch. 3 and §10.1,
  ISBN 978-0-471-90854-8.
* Jack Stade, *Probabilistically checkable proofs for the Existential Theory of the Reals*,
  arXiv:2605.23517 (2026) (source licensed under CC BY 4.0).

## Tags

matrix determinant, adjugate, Cramer's rule, integer kernel basis, linear programming, bit size
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

section DeterminantBounds

/-- The `ℓ₁`-norm `∑ j, |M i j|` of row `i` of a matrix `M`. -/
@[expose]
def rowL1 {m n R : Type*} [Fintype n] [AddCommGroup R] [Lattice R]
    (M : _root_.Matrix m n R) (i : m) : R :=
  ∑ j : n, |M i j|

/-- Every row `ℓ₁`-norm over a linearly ordered additive commutative group is nonnegative. -/
theorem rowL1_nonneg {m n R : Type*} [Fintype n] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (M : _root_.Matrix m n R) (i : m) :
    0 ≤ rowL1 M i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ₁`-norm of a standard basis vector row `Pi.single c 1` is `1`. -/
@[simp]
theorem rowL1_updateRow_single_self {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : _root_.Matrix n n R) (i j : n) :
    rowL1 (M.updateRow j (Pi.single i 1)) j = 1 := by
  simp only [rowL1, _root_.Matrix.updateRow_self]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    simp [Pi.single_eq_of_ne hci]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Row-`ℓ₁` determinant inequality**: for any square matrix `M` over a linearly ordered
commutative ring, `|M.det|` is at most the product of the `ℓ₁`-norms of the rows of `M`. -/
theorem abs_det_le_prod_rowL1 {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (M : _root_.Matrix n n R) :
    |M.det| ≤ ∏ i : n, rowL1 M i := by
  rw [← _root_.Matrix.det_transpose, _root_.Matrix.det_apply]
  have htri : |∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i : n, Mᵀ (σ i) i| ≤
      ∑ σ : Equiv.Perm n, |Equiv.Perm.sign σ • ∏ i : n, Mᵀ (σ i) i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ σ : Equiv.Perm n,
      |Equiv.Perm.sign σ • ∏ i : n, Mᵀ (σ i) i| = ∏ i : n, |M i (σ i)| := by
    intro σ
    have hsign : ∀ x : R, |Equiv.Perm.sign σ • x| = |x| := by
      intro x
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, Finset.abs_prod]
    rfl
  simp_rw [hterm] at htri
  refine htri.trans ?_
  simp only [rowL1]
  rw [Fintype.prod_sum]
  let emb : Equiv.Perm n ↪ (n → n) := ⟨DFunLike.coe, DFunLike.coe_injective⟩
  have hmap : (∑ σ : Equiv.Perm n, ∏ i : n, |M i (σ i)|) =
      ∑ f ∈ Finset.univ.map emb, ∏ i : n, |M i (f i)| := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦
    Finset.prod_nonneg fun i _ ↦ abs_nonneg _

/-- If every row of `M` has `ℓ₁`-norm bounded by `B ≥ 0`, then `|M.det| ≤ B ^ Fintype.card n`. -/
theorem abs_det_le_pow_of_rowL1_le {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : _root_.Matrix n n R) {B : R} (_hB0 : 0 ≤ B) (hB : ∀ i : n, rowL1 M i ≤ B) :
    |M.det| ≤ B ^ Fintype.card n := by
  refine (abs_det_le_prod_rowL1 M).trans ?_
  calc
    ∏ i : n, rowL1 M i ≤ ∏ _i : n, B :=
      Finset.prod_le_prod₀ (fun i _ ↦ rowL1_nonneg M i) fun i _ ↦ hB i
    _ = B ^ Fintype.card n := by simp

/-- If every row of `M` has `ℓ₁`-norm bounded by `B`, then every entry of the adjugate matrix
`M.adjugate` has absolute value at most `B ^ (Fintype.card n - 1)`. -/
theorem abs_adjugate_apply_le_pow_of_rowL1_le {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : _root_.Matrix n n R) {B : R} (hB : ∀ r : n, rowL1 M r ≤ B) (i j : n) :
    |M.adjugate i j| ≤ B ^ (Fintype.card n - 1) := by
  rw [_root_.Matrix.adjugate_apply]
  refine (abs_det_le_prod_rowL1 _).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    rowL1_updateRow_single_self, one_mul]
  have hle : ∏ r ∈ Finset.univ.erase j, rowL1 (M.updateRow j (Pi.single i 1)) r ≤
      ∏ _r ∈ Finset.univ.erase j, B := by
    refine Finset.prod_le_prod₀ (fun r _ ↦ rowL1_nonneg _ r) fun r hr ↦ ?_
    have hrj : r ≠ j := Finset.ne_of_mem_erase hr
    have hrow : rowL1 (M.updateRow j (Pi.single i 1)) r = rowL1 M r := by
      simp [rowL1, _root_.Matrix.updateRow_ne hrj]
    rw [hrow]
    exact hB r
  refine hle.trans ?_
  have hcard : (Finset.univ.erase j).card = Fintype.card n - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ j)
  simp [hcard]

end DeterminantBounds

section KernelAndPolytopeBounds

private noncomputable def greedyPick {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → V) (U : Submodule K V) : List α → List α
  | [] => []
  | a :: as =>
      @ite _ (f a ∈ U) (Classical.propDecidable _) (greedyPick f U as)
        (a :: greedyPick f (U ⊔ Submodule.span K {f a}) as)

private theorem greedyPick_sublist {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → V) (U : Submodule K V) (L : List α) :
    (greedyPick f U L).Sublist L := by
  induction L generalizing U with
  | nil => exact List.Sublist.slnil
  | cons a as ih =>
    simp only [greedyPick]
    split_ifs
    · exact List.Sublist.cons _ (ih U)
    · exact List.Sublist.cons_cons _ (ih _)

private def listTuple {V α : Type*} (f : α → V) (L : List α) : Fin L.length → V :=
  fun p ↦ f (L[p])

private theorem range_listTuple {V α : Type*} (f : α → V) (L : List α) :
    Set.range (listTuple f L) = f '' {a | a ∈ L} := by
  ext v
  simp only [Set.mem_range, listTuple, Set.mem_image, Set.mem_ofPred, List.mem_iff_getElem]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨L[i], ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

private theorem sup_span_greedyPick {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → V) (U : Submodule K V) (L : List α) :
    U ⊔ Submodule.span K (Set.range (listTuple f (greedyPick f U L))) =
      U ⊔ Submodule.span K (f '' {a | a ∈ L}) := by
  rw [range_listTuple]
  induction L generalizing U with
  | nil => simp [greedyPick]
  | cons a as ih =>
    have hcons : f '' {x | x ∈ a :: as} = {f a} ∪ f '' {x | x ∈ as} := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred, List.mem_cons, Set.mem_union,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
    rw [hcons, Submodule.span_union, ← sup_assoc]
    simp only [greedyPick]
    split_ifs with hmem
    · have hle : Submodule.span K {f a} ≤ U :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
      rw [sup_eq_left.mpr hle]
      exact ih U
    · have hcons' : f '' {x | x ∈ a :: greedyPick f (U ⊔ Submodule.span K {f a}) as} =
          {f a} ∪ f '' {x | x ∈ greedyPick f (U ⊔ Submodule.span K {f a}) as} := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred, List.mem_cons, Set.mem_union,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl | hx, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x, hx, rfl⟩
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨x, Or.inr hx, rfl⟩
      rw [hcons', Submodule.span_union, ← sup_assoc]
      exact ih (U ⊔ Submodule.span K {f a})

private theorem disjoint_and_linearIndependent_greedyPick {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (f : α → V) (U : Submodule K V) (L : List α) :
    Disjoint U (Submodule.span K (Set.range (listTuple f (greedyPick f U L)))) ∧
      LinearIndependent K (listTuple f (greedyPick f U L)) := by
  induction L generalizing U with
  | nil =>
    have hnil : greedyPick f U [] = [] := rfl
    rw [hnil]
    have hempty : IsEmpty (Fin ([] : List α).length) := by
      change IsEmpty (Fin 0)
      infer_instance
    refine ⟨?_, linearIndependent_empty_type⟩
    rw [range_listTuple]
    simp
  | cons a as ih =>
    by_cases hmem : f a ∈ U
    · have hpick : greedyPick f U (a :: as) = greedyPick f U as := by
        simp [greedyPick, hmem]
      rw [hpick]
      exact ih U
    · set tail := greedyPick f (U ⊔ Submodule.span K {f a}) as
      have hpick : greedyPick f U (a :: as) = a :: tail := by
        simp [greedyPick, hmem, tail]
      rw [hpick]
      rcases ih (U ⊔ Submodule.span K {f a}) with ⟨hdisj_tail, hli_tail⟩
      have htuple_eq : listTuple f (a :: tail) = Fin.cons (f a) (listTuple f tail) := by
        ext p
        refine Fin.cases ?_ ?_ p <;> simp [listTuple]
      have hfa_not_tail : f a ∉ Submodule.span K (Set.range (listTuple f tail)) := by
        intro hfa_in
        have hfa_left : f a ∈ U ⊔ Submodule.span K {f a} :=
          Submodule.mem_sup_right (Submodule.subset_span rfl)
        have hfa_zero : f a = 0 := hdisj_tail.le_bot ⟨hfa_left, hfa_in⟩
        exact hmem (hfa_zero ▸ U.zero_mem)
      have hli_cons : LinearIndependent K (listTuple f (a :: tail)) := by
        rw [htuple_eq, linearIndependent_finCons]
        exact ⟨hli_tail, hfa_not_tail⟩
      refine ⟨?_, hli_cons⟩
      rw [Submodule.disjoint_def]
      intro u hu hu_span
      have hrange_cons : Set.range (listTuple f (a :: tail)) =
          {f a} ∪ Set.range (listTuple f tail) := by
        rw [htuple_eq, Fin.range_cons, Set.singleton_union]
      rw [hrange_cons, Submodule.span_union, Submodule.mem_sup] at hu_span
      rcases hu_span with ⟨y, hy, z, hz, hyz⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, zero_add] at hyz
        subst hyz
        exact hdisj_tail.le_bot ⟨Submodule.mem_sup_left hu, hz⟩
      · exfalso
        have hz_in : z ∈ Submodule.span K (Set.range (listTuple f tail)) := hz
        have hcz : c • f a = u - z := eq_sub_of_add_eq hyz
        have hfa_eq : f a = c⁻¹ • u - c⁻¹ • z := by
          rw [← smul_sub, ← hcz, inv_smul_smul₀ hc]
        have hfa_zero : z = 0 := by
          have hz_left : z ∈ U ⊔ Submodule.span K {f a} := by
            have : z = u - c • f a := eq_sub_of_add_eq' hyz
            rw [this]
            exact (U ⊔ Submodule.span K {f a}).sub_mem (Submodule.mem_sup_left hu)
              (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))
          exact hdisj_tail.le_bot ⟨hz_left, hz_in⟩
        subst hfa_zero
        simp only [smul_zero, sub_zero] at hfa_eq
        exact hmem (hfa_eq ▸ U.smul_mem c⁻¹ hu)

/-- Auxiliary integer basis construction extending any finite integer row matrix `B` with row
`ℓ₁`-norm at most `k` (`1 ≤ k`) by standard basis rows to an invertible `n × n` integer matrix. -/
private theorem exists_extended_invertible_matrix {m : Type*} [Finite m] {n k : ℕ}
    (K : Type*) [Field K]
    (B : _root_.Matrix m (Fin n) ℤ) (hk : 1 ≤ k)
    (hB : ∀ i : m, rowL1 B i ≤ (k : ℤ)) :
    ∃ (r d : ℕ) (hsum : r + d = n) (rowIdx : Fin r → m) (ρ : Fin d → Fin n)
      (M : _root_.Matrix (Fin n) (Fin n) ℤ) (A : _root_.Matrix (Fin n) (Fin n) ℤ) (D : ℕ),
      Function.Injective ρ ∧
      1 ≤ D ∧ D ≤ k ^ n ∧
      M * A = (D : ℤ) • (1 : _root_.Matrix (Fin n) (Fin n) ℤ) ∧
      A * M = (D : ℤ) • (1 : _root_.Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ j c : Fin n, |A j c| ≤ (k : ℤ) ^ (n - 1)) ∧
      (∀ p : Fin r, M (Fin.cast hsum (Fin.castAdd d p)) = B (rowIdx p)) ∧
      (∀ q : Fin d, M (Fin.cast hsum (Fin.natAdd r q)) = Pi.single (ρ q) (1 : ℤ)) ∧
      Submodule.span K (Set.range (fun p : Fin r ↦ fun j : Fin n ↦ (B (rowIdx p) j : K))) =
        Submodule.span K (Set.range (fun i : m ↦ fun j : Fin n ↦ (B i j : K))) := by
  let _ := Fintype.ofFinite m
  let rowK : m → (Fin n → K) := fun i j ↦ (B i j : K)
  let stdK : Fin n → (Fin n → K) := fun c ↦ Pi.single c (1 : K)
  let allRows : List m := (Finset.univ : Finset m).toList
  let pickedRows : List m := greedyPick rowK (⊥ : Submodule K (Fin n → K)) allRows
  let r : ℕ := pickedRows.length
  let S : Submodule K (Fin n → K) := Submodule.span K (Set.range rowK)
  have hS_eq : Submodule.span K (Set.range (listTuple rowK pickedRows)) = S := by
    have hsup := sup_span_greedyPick rowK (⊥ : Submodule K (Fin n → K)) allRows
    rw [bot_sup_eq, bot_sup_eq] at hsup
    have hall : rowK '' {i | i ∈ allRows} = Set.range rowK := by
      ext v
      simp [allRows]
    rwa [hall] at hsup
  have hli_rows : LinearIndependent K (listTuple rowK pickedRows) :=
    (disjoint_and_linearIndependent_greedyPick rowK (⊥ : Submodule K (Fin n → K)) allRows).2
  let pickedCols : List (Fin n) := greedyPick stdK S (List.finRange n)
  let d : ℕ := pickedCols.length
  have hnodup_cols : pickedCols.Nodup :=
    (greedyPick_sublist stdK S (List.finRange n)).nodup (List.nodup_finRange n)
  rcases disjoint_and_linearIndependent_greedyPick stdK S (List.finRange n) with
    ⟨hdisj_cols, hli_cols⟩
  have hspan_top : S ⊔ Submodule.span K (Set.range (listTuple stdK pickedCols)) = ⊤ := by
    rw [sup_span_greedyPick]
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ c : Fin n, v c • stdK c := by
      ext j
      simp [stdK, Pi.single_apply]
    rw [hv]
    refine Submodule.mem_sup_right (sum_mem fun c _ ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨c, List.mem_finRange c, rfl⟩
  have hdisj_sum : Disjoint (Submodule.span K (Set.range (listTuple rowK pickedRows)))
      (Submodule.span K (Set.range (listTuple stdK pickedCols))) := by
    rwa [hS_eq]
  have hli_sum : LinearIndependent K
      (Sum.elim (listTuple rowK pickedRows) (listTuple stdK pickedCols)) :=
    LinearIndependent.sum_type hli_rows hli_cols hdisj_sum
  have hspan_sum : Submodule.span K
      (Set.range (Sum.elim (listTuple rowK pickedRows) (listTuple stdK pickedCols))) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hS_eq]
    exact hspan_top
  let bas : Module.Basis (Fin r ⊕ Fin d) K (Fin n → K) :=
    Module.Basis.mk hli_sum hspan_sum.ge
  have hsum : r + d = n := by
    have hcard := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard.symm
  let rowIdx : Fin r → m := fun p ↦ pickedRows[p]
  let ρ : Fin d → Fin n := fun q ↦ pickedCols[q]
  have hρ_inj : Function.Injective ρ := by
    intro q₁ q₂ hq
    exact (List.nodup_iff_injective_get.mp hnodup_cols) hq
  let eqv : Fin n ≃ Fin r ⊕ Fin d := (finCongr hsum.symm).trans finSumFinEquiv.symm
  let M : _root_.Matrix (Fin n) (Fin n) ℤ := _root_.Matrix.of fun u j ↦
    match eqv u with
    | Sum.inl p => B (rowIdx p) j
    | Sum.inr q => (Pi.single (ρ q) (1 : ℤ) : Fin n → ℤ) j
  have hcast_inl : ∀ p : Fin r, eqv (Fin.cast hsum (Fin.castAdd d p)) = Sum.inl p := by
    intro p
    simp [eqv]
  have hcast_inr : ∀ q : Fin d, eqv (Fin.cast hsum (Fin.natAdd r q)) = Sum.inr q := by
    intro q
    simp [eqv]
  have hM_inl : ∀ p : Fin r, M (Fin.cast hsum (Fin.castAdd d p)) = B (rowIdx p) := by
    intro p
    ext j
    simp [M, hcast_inl]
  have hM_inr : ∀ q : Fin d, M (Fin.cast hsum (Fin.natAdd r q)) = Pi.single (ρ q) (1 : ℤ) := by
    intro q
    ext j
    simp [M, hcast_inr]
  have hM_rowL1 : ∀ u : Fin n, rowL1 M u ≤ (k : ℤ) := by
    intro u
    change ∑ j : Fin n, |M u j| ≤ (k : ℤ)
    simp only [M, _root_.Matrix.of_apply]
    cases eqv u with
    | inl p => exact hB (rowIdx p)
    | inr q =>
      have h1 : (∑ j : Fin n, |(Pi.single (ρ q) (1 : ℤ) : Fin n → ℤ) j|) = 1 := by
        rw [Finset.sum_eq_single (ρ q)]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h1]
      exact_mod_cast hk
  have hMK_det_ne : (M.map (Int.castRingHom K)).det ≠ 0 := by
    intro hdet
    rw [← _root_.Matrix.exists_mulVec_eq_zero_iff] at hdet
    rcases hdet with ⟨v, hv_ne, hmul⟩
    have horth_row : ∀ p : Fin r, ∑ j : Fin n, rowK (rowIdx p) j * v j = 0 := by
      intro p
      have hu := congrFun hmul (Fin.cast hsum (Fin.castAdd d p))
      simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply,
        Int.coe_castRingHom, Pi.zero_apply] at hu
      rw [hM_inl p] at hu
      exact hu
    have horth_col : ∀ q : Fin d, ∑ j : Fin n, stdK (ρ q) j * v j = 0 := by
      intro q
      have hu := congrFun hmul (Fin.cast hsum (Fin.natAdd r q))
      simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply,
        Int.coe_castRingHom, Pi.zero_apply] at hu
      rw [hM_inr q] at hu
      rw [← hu]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j (ρ q) with rfl | hj
      · simp [stdK]
      · simp [stdK, hj]
    let dotV : (Fin n → K) →ₗ[K] K :=
      { toFun := fun w ↦ ∑ j : Fin n, w j * v j
        map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ by simp [mul_assoc, ← Finset.mul_sum] }
    have hker_top : (⊤ : Submodule K (Fin n → K)) ≤ LinearMap.ker dotV := by
      rw [← hspan_sum, Submodule.span_le]
      rintro w ⟨idx, rfl⟩
      cases idx with
      | inl p => exact horth_row p
      | inr q => exact horth_col q
    apply hv_ne
    ext j
    have hj_mem : stdK j ∈ LinearMap.ker dotV := hker_top Submodule.mem_top
    change ∑ c : Fin n, stdK j c * v c = 0 at hj_mem
    rw [Finset.sum_eq_single j] at hj_mem
    · simpa [stdK] using hj_mem
    · intro c _ hcj
      simp [stdK, hcj]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hMZ_det_ne : M.det ≠ 0 := by
    intro h0
    apply hMK_det_ne
    change ((Int.castRingHom K).mapMatrix M).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  let D : ℕ := M.det.natAbs
  have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hMZ_det_ne)
  have hD_le : D ≤ k ^ n := by
    have habs : |M.det| ≤ (k : ℤ) ^ Fintype.card (Fin n) :=
      abs_det_le_pow_of_rowL1_le M (by positivity) hM_rowL1
    rw [Fintype.card_fin, ← Int.natCast_natAbs] at habs
    exact_mod_cast habs
  let sgn : ℤ := if 0 ≤ M.det then 1 else -1
  have hsgn_det : sgn * M.det = (D : ℤ) := by
    dsimp [sgn, D]
    split_ifs with hnonneg
    · simp [Int.natAbs_of_nonneg hnonneg]
    · push Not at hnonneg
      have hneg : M.det ≤ 0 := hnonneg.le
      have : (M.det.natAbs : ℤ) = -M.det := Int.ofNat_natAbs_of_nonpos hneg
      linarith
  have hsgn_abs : |sgn| = 1 := by
    dsimp [sgn]
    split_ifs <;> norm_num
  let A : _root_.Matrix (Fin n) (Fin n) ℤ := sgn • M.adjugate
  have hMA : M * A = (D : ℤ) • (1 : _root_.Matrix (Fin n) (Fin n) ℤ) := by
    dsimp [A]
    rw [_root_.Matrix.mul_smul, _root_.Matrix.mul_adjugate, smul_smul, hsgn_det]
  have hAM : A * M = (D : ℤ) • (1 : _root_.Matrix (Fin n) (Fin n) ℤ) := by
    dsimp [A]
    rw [_root_.Matrix.smul_mul, _root_.Matrix.adjugate_mul, smul_smul, hsgn_det]
  have hA_bound : ∀ j c : Fin n, |A j c| ≤ (k : ℤ) ^ (n - 1) := by
    intro j c
    simp only [A, _root_.Matrix.smul_apply, smul_eq_mul, abs_mul, hsgn_abs, one_mul]
    have hcard := abs_adjugate_apply_le_pow_of_rowL1_le M hM_rowL1 j c
    rwa [Fintype.card_fin] at hcard
  refine ⟨r, d, hsum, rowIdx, ρ, M, A, D, hρ_inj, hD_pos, hD_le, hMA, hAM, hA_bound,
    hM_inl, hM_inr, hS_eq⟩

/-- **Bounded integer kernel basis theorem**: for any `m × n` integer matrix `B` whose rows have
`ℓ₁`-norm at most `k` (`1 ≤ k`) and any characteristic-zero field `K`, the kernel of
`(B.map (Int.castRingHom K)).mulVecLin` has a `K`-basis of `d ≤ n` integer vectors with entries
bounded in absolute value by `k ^ (n - 1)`, together with `d` injective pivot indices
`ρ : Fin d → Fin n` and an integer `1 ≤ D ≤ k ^ n` reconstructing every kernel vector `α` via
`α j = D⁻¹ * ∑ p, α (ρ p) * C j p`. -/
theorem exists_int_kernel_basis_of_rowL1_le {m : Type*} [Finite m] {n k : ℕ}
    (K : Type*) [Field K] [CharZero K]
    (B : _root_.Matrix m (Fin n) ℤ) (hk : 1 ≤ k)
    (hB : ∀ i : m, rowL1 B i ≤ (k : ℤ)) :
    ∃ (d : ℕ) (C : _root_.Matrix (Fin n) (Fin d) ℤ) (D : ℕ) (ρ : Fin d → Fin n)
      (b : Module.Basis (Fin d) K
        (LinearMap.ker ((B.map (Int.castRingHom K)).mulVecLin))),
      d ≤ n ∧
      Function.Injective ρ ∧
      1 ≤ D ∧ D ≤ k ^ n ∧
      (∀ j : Fin n, ∀ p : Fin d, |C j p| ≤ (k : ℤ) ^ (n - 1)) ∧
      (∀ p : Fin d, ∀ j : Fin n, (b p : Fin n → K) j = (C j p : K)) ∧
      (∀ α : Fin n → K, (B.map (Int.castRingHom K)).mulVecLin α = 0 →
        ∀ j : Fin n, α j = ((D : K))⁻¹ * ∑ p : Fin d, α (ρ p) * (C j p : K)) := by
  obtain ⟨r, d, hsum, rowIdx, ρ, M, A, D, hρ_inj, hD_pos, hD_le, hMA, hAM, hA_bound,
    hM_inl, hM_inr, hS_eq⟩ := exists_extended_invertible_matrix K B hk hB
  let colIdx : Fin d → Fin n := fun q ↦ Fin.cast hsum (Fin.natAdd r q)
  let C : _root_.Matrix (Fin n) (Fin d) ℤ := _root_.Matrix.of fun j q ↦ A j (colIdx q)
  have hd_le : d ≤ n := by omega
  have hC_bound : ∀ j : Fin n, ∀ q : Fin d, |C j q| ≤ (k : ℤ) ^ (n - 1) :=
    fun j q ↦ hA_bound j (colIdx q)
  have hC_pivots : ∀ q p : Fin d, C (ρ q) p = if q = p then (D : ℤ) else 0 := by
    intro q p
    have entry := congrArg (fun X ↦ X (colIdx q) (colIdx p)) hMA
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
      smul_eq_mul, mul_boole] at entry
    have hrow_q : M (colIdx q) = Pi.single (ρ q) (1 : ℤ) := hM_inr q
    rw [hrow_q] at entry
    rw [Finset.sum_eq_single (ρ q)] at entry
    · simp only [Pi.single_eq_same, one_mul] at entry
      have hinj : colIdx q = colIdx p ↔ q = p := by
        simp [colIdx, Fin.ext_iff]
      simpa [C, hinj] using entry
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let BK := B.map (Int.castRingHom K)
  have hcol_ker : ∀ p : Fin d, (fun j : Fin n ↦ (C j p : K)) ∈ LinearMap.ker BK.mulVecLin := by
    intro p
    rw [LinearMap.mem_ker]
    let vK : Fin n → K := fun j ↦ (C j p : K)
    let dotCol : (Fin n → K) →ₗ[K] K :=
      { toFun := fun w ↦ ∑ j : Fin n, w j * vK j
        map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ by simp [mul_assoc, ← Finset.mul_sum] }
    have hsub : Submodule.span K (Set.range (fun i : m ↦ fun j : Fin n ↦ (B i j : K))) ≤
        LinearMap.ker dotCol := by
      rw [← hS_eq, Submodule.span_le]
      rintro w ⟨idx, rfl⟩
      change ∑ j : Fin n, (B (rowIdx idx) j : K) * (C j p : K) = 0
      have entry := congrArg (fun X ↦ X (Fin.cast hsum (Fin.castAdd d idx)) (colIdx p)) hMA
      have hne : Fin.cast hsum (Fin.castAdd d idx) ≠ colIdx p := by
        simp [colIdx, Fin.ext_iff]
        omega
      simp only [_root_.Matrix.mul_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
        hne, ↓reduceIte, smul_zero] at entry
      rw [hM_inl idx] at entry
      exact_mod_cast entry
    ext i
    have hi_mem : (fun j : Fin n ↦ (B i j : K)) ∈ LinearMap.ker dotCol :=
      hsub (Submodule.subset_span ⟨i, rfl⟩)
    simpa [BK, _root_.Matrix.mulVec, dotProduct, vK, dotCol] using hi_mem
  have hD_neK : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcramer : ∀ α : Fin n → K, BK.mulVecLin α = 0 →
      ∀ j : Fin n, α j = ((D : K))⁻¹ * ∑ p : Fin d, α (ρ p) * (C j p : K) := by
    intro α hα
    let β : Fin n → K := fun j ↦ ((D : K))⁻¹ * ∑ p : Fin d, α (ρ p) * (C j p : K)
    have hβ_ker : BK.mulVecLin β = 0 := by
      have hβ_eq : β = ∑ p : Fin d, (((D : K))⁻¹ * α (ρ p)) • (fun j ↦ (C j p : K)) := by
        ext j
        simp [β, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [hβ_eq, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.mem_ker.mp (hcol_ker p), smul_zero]
    let MK := M.map (Int.castRingHom K)
    let AK := A.map (Int.castRingHom K)
    have hMK_eq : MK *ᵥ α = MK *ᵥ β := by
      ext u
      have hu_eq : ∃ s : Fin r ⊕ Fin d, u = match s with
          | Sum.inl idx => Fin.cast hsum (Fin.castAdd d idx)
          | Sum.inr q => colIdx q := by
        let eqv : Fin n ≃ Fin r ⊕ Fin d :=
          (finCongr hsum.symm).trans finSumFinEquiv.symm
        refine ⟨eqv u, ?_⟩
        have hsymm := eqv.symm_apply_apply u
        rcases h : eqv u with idx | q <;>
          · rw [h] at hsymm
            simpa [eqv, colIdx] using hsymm.symm
      rcases hu_eq with ⟨idx | q, rfl⟩
      · have hα_row := congrFun hα (rowIdx idx)
        have hβ_row := congrFun hβ_ker (rowIdx idx)
        simp only [BK, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct,
          _root_.Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply] at hα_row hβ_row
        simp only [MK, _root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply,
          Int.coe_castRingHom, hM_inl idx]
        rw [hα_row, hβ_row]
      · simp only [MK, _root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply,
          Int.coe_castRingHom]
        have hrow_q : M (colIdx q) = Pi.single (ρ q) (1 : ℤ) := hM_inr q
        rw [hrow_q]
        have hlhs : (∑ x : Fin n, ((Pi.single (ρ q) (1 : ℤ) : Fin n → ℤ) x : K) * α x) =
            α (ρ q) := by
          rw [Finset.sum_eq_single (ρ q)]
          · simp
          · intro x _ hx
            simp [Pi.single_eq_of_ne hx]
          · intro h
            exact absurd (Finset.mem_univ _) h
        have hrhs : (∑ x : Fin n, ((Pi.single (ρ q) (1 : ℤ) : Fin n → ℤ) x : K) * β x) =
            β (ρ q) := by
          rw [Finset.sum_eq_single (ρ q)]
          · simp
          · intro x _ hx
            simp [Pi.single_eq_of_ne hx]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hlhs, hrhs]
        dsimp [β]
        simp_rw [hC_pivots q]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, Int.cast_natCast]
          field_simp [hD_neK]
        · intro p _ hpq
          simp [hpq.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
    have hAM_K : AK * MK = (D : K) • (1 : _root_.Matrix (Fin n) (Fin n) K) := by
      ext i j
      have hentry := congrArg (fun X ↦ (X i j : K)) hAM
      simpa [AK, MK, _root_.Matrix.mul_apply, _root_.Matrix.one_apply, apply_ite] using hentry
    have hmul_eq : (AK * MK) *ᵥ α = (AK * MK) *ᵥ β := by
      rw [← _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.mulVec_mulVec, hMK_eq]
    rw [hAM_K, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec,
      _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec] at hmul_eq
    intro j
    have hj := congrFun hmul_eq j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_left_cancel₀ hD_neK hj
  let kerVec : Fin d → LinearMap.ker BK.mulVecLin :=
    fun p ↦ ⟨fun j ↦ (C j p : K), hcol_ker p⟩
  have hli_ker : LinearIndependent K kerVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hval : ∀ j : Fin n, ∑ q : Fin d, g q * (C j q : K) = 0 := by
      intro j
      have hj := congrFun (congrArg Subtype.val hg) j
      simpa [kerVec] using hj
    have hpiv := hval (ρ p)
    simp_rw [hC_pivots p] at hpiv
    rw [Finset.sum_eq_single p] at hpiv
    · simp only [↓reduceIte, Int.cast_natCast, mul_eq_zero] at hpiv
      exact hpiv.resolve_right hD_neK
    · intro q _ hqp
      simp [hqp.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hspan_ker : ⊤ ≤ Submodule.span K (Set.range kerVec) := by
    rintro ⟨α, hα⟩ _
    have hexp : (⟨α, hα⟩ : LinearMap.ker BK.mulVecLin) =
        ∑ p : Fin d, (((D : K))⁻¹ * α (ρ p)) • kerVec p := by
      ext j
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, kerVec]
      rw [hcramer α (LinearMap.mem_ker.mp hα) j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hexp]
    exact sum_mem fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let b : Module.Basis (Fin d) K (LinearMap.ker BK.mulVecLin) :=
    Module.Basis.mk hli_ker hspan_ker
  refine ⟨d, C, D, ρ, b, hd_le, hρ_inj, hD_pos, hD_le, hC_bound, ?_, hcramer⟩
  intro p j
  simp [b, kerVec]

private theorem exists_vertex_in_box_ker {m : Type*} {n : ℕ}
    (BK : _root_.Matrix m (Fin n) ℝ) (a b : Fin n → ℝ) :
    ∀ s : ℕ, ∀ x : Fin n → ℝ,
      (Finset.univ.filter fun j : Fin n ↦ a j < x j ∧ x j < b j).card = s →
      (∀ j : Fin n, a j ≤ x j ∧ x j ≤ b j) →
      BK.mulVecLin x = 0 →
      ∃ y : Fin n → ℝ,
        (∀ j : Fin n, a j ≤ y j ∧ y j ≤ b j) ∧
        BK.mulVecLin y = 0 ∧
        (∀ v : Fin n → ℝ, BK.mulVecLin v = 0 →
          (∀ j : Fin n, (y j = a j ∨ y j = b j) → v j = 0) → v = 0) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x hcard hbox hker
    by_cases hex : ∃ v : Fin n → ℝ, BK.mulVecLin v = 0 ∧
        (∀ j : Fin n, (x j = a j ∨ x j = b j) → v j = 0) ∧ v ≠ 0
    · obtain ⟨v, hv_ker, hv_tight, hv_ne⟩ := hex
      have hex_j : ∃ j : Fin n, v j ≠ 0 := Function.ne_iff.mp hv_ne
      let S : Finset (Fin n) := Finset.univ.filter fun j ↦ v j ≠ 0
      have hS_nonempty : S.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hex_j
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
      let step : Fin n → ℝ := fun j ↦
        if 0 < v j then (b j - x j) / v j else (a j - x j) / v j
      have hstep_pos : ∀ j ∈ S, 0 < step j := by
        intro j hj
        have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hnot_tight : ¬(x j = a j ∨ x j = b j) := fun ht ↦ hvj (hv_tight j ht)
        push Not at hnot_tight
        have hlt_a : a j < x j := lt_of_le_of_ne (hbox j).1 hnot_tight.1.symm
        have hlt_b : x j < b j := lt_of_le_of_ne (hbox j).2 hnot_tight.2
        dsimp [step]
        split_ifs with hpos
        · exact div_pos (sub_pos.mpr hlt_b) hpos
        · have hneg : v j < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hvj
          exact div_pos_of_neg_of_neg (sub_neg.mpr hlt_a) hneg
      obtain ⟨j_min, hj_min_mem, hj_min_le⟩ := S.exists_min_image step hS_nonempty
      let t : ℝ := step j_min
      have ht_pos : 0 < t := hstep_pos j_min hj_min_mem
      let x' : Fin n → ℝ := x + t • v
      have hx'_box : ∀ j : Fin n, a j ≤ x' j ∧ x' j ≤ b j := by
        intro j
        change a j ≤ x j + t * v j ∧ x j + t * v j ≤ b j
        by_cases hvj : v j = 0
        · simp [hvj, hbox j]
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
          have htle : t ≤ step j := hj_min_le j hjS
          dsimp [step] at htle
          split_ifs at htle with hpos
          · have hmul : t * v j ≤ b j - x j := (le_div_iff₀ hpos).mp htle
            have h0 : 0 ≤ t * v j := mul_nonneg ht_pos.le hpos.le
            exact ⟨by linarith [(hbox j).1], by linarith⟩
          · have hneg : v j < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hvj
            have hmul : a j - x j ≤ t * v j := (le_div_iff_of_neg hneg).mp htle
            have h0 : t * v j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hneg.le
            exact ⟨by linarith, by linarith [(hbox j).2]⟩
      have hx'_ker : BK.mulVecLin x' = 0 := by
        change BK *ᵥ (x + t • v) = 0
        have hker' : BK *ᵥ x = 0 := hker
        have hv_ker' : BK *ᵥ v = 0 := hv_ker
        rw [_root_.Matrix.mulVec_add, _root_.Matrix.mulVec_smul, hker', hv_ker', smul_zero,
          add_zero]
      have hsub_free : (Finset.univ.filter fun j ↦ a j < x' j ∧ x' j < b j) ⊂
          (Finset.univ.filter fun j ↦ a j < x j ∧ x j < b j) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j_min, ?_, ?_⟩
          · have hvj_min : v j_min ≠ 0 := (Finset.mem_filter.mp hj_min_mem).2
            have hnot_tight : ¬(x j_min = a j_min ∨ x j_min = b j_min) :=
              fun ht ↦ hvj_min (hv_tight j_min ht)
            push Not at hnot_tight
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (hbox j_min).1 hnot_tight.1.symm,
              lt_of_le_of_ne (hbox j_min).2 hnot_tight.2⟩
          · rw [Finset.mem_filter]
            rintro ⟨_, hlt_a, hlt_b⟩
            have hvj_min : v j_min ≠ 0 := (Finset.mem_filter.mp hj_min_mem).2
            dsimp [x', t, step] at hlt_a hlt_b
            split_ifs at hlt_a hlt_b with hpos
            · have heq : x j_min + (b j_min - x j_min) / v j_min * v j_min = b j_min := by
                rw [div_mul_cancel₀ _ hvj_min]
                ring
              linarith
            · have heq : x j_min + (a j_min - x j_min) / v j_min * v j_min = a j_min := by
                rw [div_mul_cancel₀ _ hvj_min]
                ring
              linarith
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          have htight : x j = a j ∨ x j = b j := by
            rcases lt_or_eq_of_le (hbox j).1 with ha | ha
            · rcases lt_or_eq_of_le (hbox j).2 with hb | hb
              · exact absurd ⟨ha, hb⟩ hnot
              · exact Or.inr hb
            · exact Or.inl ha.symm
          have hv0 : v j = 0 := hv_tight j htight
          have hx'j : x' j = x j := by simp [x', hv0]
          rw [hx'j] at hj
          rcases htight with ha | hb <;> linarith [hj.2.1, hj.2.2]
      have hcard_lt : (Finset.univ.filter fun j ↦ a j < x' j ∧ x' j < b j).card < s := by
        rw [← hcard]
        exact Finset.card_lt_card hsub_free
      exact ih _ hcard_lt x' rfl hx'_box hx'_ker
    · push Not at hex
      exact ⟨x, hbox, hker, hex⟩

/-- **Bounded rational extreme-point theorem**: if the polytope
`{x ∈ ℝ^n | ∀ j, lo j / L ≤ x j ≤ hi j / L ∧ B x = 0}` (for an `m × n` integer matrix `B` with row
`ℓ₁`-norm at most `k ≥ 1`, integer bounds `lo, hi`, and denominator `L ≥ 1`) is nonempty, then it
contains a rational vector `(p j : ℝ) / (D * L)` with integer numerators `p : Fin n → ℤ` and an
integer scaling factor `1 ≤ D ≤ k ^ n`. -/
theorem exists_int_scaled_solution_in_box_ker_of_rowL1_le {m : Type*} [Finite m] {n k L : ℕ}
    (B : _root_.Matrix m (Fin n) ℤ) (lo hi : Fin n → ℤ)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hB : ∀ i : m, rowL1 B i ≤ (k : ℤ))
    (hfeas : ∃ x : Fin n → ℝ,
      (∀ j : Fin n, (lo j : ℝ) / (L : ℝ) ≤ x j ∧ x j ≤ (hi j : ℝ) / (L : ℝ)) ∧
      (B.map (Int.castRingHom ℝ)).mulVecLin x = 0) :
    ∃ (D : ℕ) (p : Fin n → ℤ),
      1 ≤ D ∧ D ≤ k ^ n ∧
      (∀ j : Fin n, (D : ℤ) * lo j ≤ p j ∧ p j ≤ (D : ℤ) * hi j) ∧
      (B.map (Int.castRingHom ℝ)).mulVecLin
        (fun j ↦ (p j : ℝ) / ((D * L : ℕ) : ℝ)) = 0 := by
  obtain ⟨x₀, hbox₀, hker₀⟩ := hfeas
  let BK := B.map (Int.castRingHom ℝ)
  let a : Fin n → ℝ := fun j ↦ (lo j : ℝ) / (L : ℝ)
  let b : Fin n → ℝ := fun j ↦ (hi j : ℝ) / (L : ℝ)
  obtain ⟨y, hy_box, hy_ker, hy_vert⟩ :=
    exists_vertex_in_box_ker BK a b _ x₀ rfl hbox₀ hker₀
  classical
  let T : Finset (Fin n) := Finset.univ.filter fun j ↦ y j = a j ∨ y j = b j
  let B_aug : _root_.Matrix (m ⊕ T) (Fin n) ℤ := _root_.Matrix.of fun idx j ↦
    match idx with
    | Sum.inl i => B i j
    | Sum.inr t => (Pi.single t.val (1 : ℤ) : Fin n → ℤ) j
  have hB_aug : ∀ idx : m ⊕ T, rowL1 B_aug idx ≤ (k : ℤ) := by
    intro idx
    cases idx with
    | inl i => exact hB i
    | inr t =>
      change (∑ j : Fin n, |(Pi.single t.val (1 : ℤ) : Fin n → ℤ) j|) ≤ (k : ℤ)
      rw [Finset.sum_eq_single t.val]
      · simp only [Pi.single_eq_same, abs_one]
        exact_mod_cast hk
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
  obtain ⟨r, d, hsum, rowIdx, _ρ, M, A, D, _hρ_inj, hD_pos, hD_le, hMA, hAM, _hA_bound,
    hM_inl, _hM_inr, hS_eq⟩ := exists_extended_invertible_matrix ℝ B_aug hk hB_aug
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
    let q₀ : Fin d := ⟨0, hd_pos⟩
    let colIdx : Fin n := Fin.cast hsum (Fin.natAdd r q₀)
    let v : Fin n → ℝ := fun j ↦ (A j colIdx : ℝ)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hMA_diag := congrArg (fun X ↦ X colIdx colIdx) hMA
      simp only [_root_.Matrix.mul_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at hMA_diag
      have hzero : ∑ j : Fin n, M colIdx j * A j colIdx = 0 := by
        have hAj : ∀ j : Fin n, A j colIdx = 0 := by
          intro j
          have hj : (A j colIdx : ℝ) = 0 := congrFun hv0 j
          exact_mod_cast hj
        simp [hAj]
      omega
    have hv_aug_ker : (B_aug.map (Int.castRingHom ℝ)).mulVecLin v = 0 := by
      let dotV : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ ∑ j : Fin n, w j * v j
          map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by simp [mul_assoc, ← Finset.mul_sum] }
      have hsub : Submodule.span ℝ
          (Set.range (fun idx : m ⊕ T ↦ fun j : Fin n ↦ (B_aug idx j : ℝ))) ≤
          LinearMap.ker dotV := by
        rw [← hS_eq, Submodule.span_le]
        rintro w ⟨p, rfl⟩
        change ∑ j : Fin n, (B_aug (rowIdx p) j : ℝ) * (A j colIdx : ℝ) = 0
        have hentry := congrArg (fun X ↦ X (Fin.cast hsum (Fin.castAdd d p)) colIdx) hMA
        have hne : Fin.cast hsum (Fin.castAdd d p) ≠ colIdx := by
          simp [colIdx, Fin.ext_iff]
          omega
        simp only [_root_.Matrix.mul_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
          hne, ↓reduceIte, smul_zero] at hentry
        rw [hM_inl p] at hentry
        exact_mod_cast hentry
      ext idx
      have hmem : (fun j : Fin n ↦ (B_aug idx j : ℝ)) ∈ LinearMap.ker dotV :=
        hsub (Submodule.subset_span ⟨idx, rfl⟩)
      simpa [_root_.Matrix.mulVec, dotProduct, v, dotV] using hmem
    have hv_B : BK.mulVecLin v = 0 := by
      ext i
      have hi := congrFun hv_aug_ker (Sum.inl i)
      simpa [BK, B_aug, _root_.Matrix.mulVec, dotProduct] using hi
    have hv_tight : ∀ j : Fin n, (y j = a j ∨ y j = b j) → v j = 0 := by
      intro j hj
      let t : T := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have ht := congrFun hv_aug_ker (Sum.inr t)
      simp only [B_aug, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.map_apply, _root_.Matrix.of_apply, Int.coe_castRingHom,
        Pi.zero_apply] at ht
      rw [Finset.sum_eq_single j] at ht
      · simpa [t] using ht
      · intro c _ hcj
        simp [t, Pi.single_eq_of_ne hcj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hv_ne (hy_vert v hv_B hv_tight)
  have hr_eq : r = n := by omega
  let rhsInt : Fin n → ℤ := fun u ↦
    let p : Fin r := Fin.cast hr_eq.symm u
    match rowIdx p with
    | Sum.inl _ => 0
    | Sum.inr t => if y t.val = a t.val then lo t.val else hi t.val
  let pVec : Fin n → ℤ := A *ᵥ rhsInt
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_Ly : (M.map (Int.castRingHom ℝ)) *ᵥ ((L : ℝ) • y) =
      fun u ↦ (rhsInt u : ℝ) := by
    ext u
    let p : Fin r := Fin.cast hr_eq.symm u
    have hu_eq : u = Fin.cast hsum (Fin.castAdd d p) := by
      ext
      simp [p]
    have hMu : M u = B_aug (rowIdx p) := by
      rw [hu_eq, hM_inl p]
    simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.map_apply,
      Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul, hMu]
    have hlhs : (∑ x : Fin n, (B_aug (rowIdx p) x : ℝ) * ((L : ℝ) * y x)) =
        (L : ℝ) * ∑ x : Fin n, (B_aug (rowIdx p) x : ℝ) * y x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hlhs]
    change (L : ℝ) * ∑ x : Fin n, (B_aug (rowIdx p) x : ℝ) * y x =
      ((match rowIdx p with
        | Sum.inl _ => 0
        | Sum.inr t => if y t.val = a t.val then lo t.val else hi t.val : ℤ) : ℝ)
    rcases hidx : rowIdx p with i | t
    · have hi := congrFun hy_ker i
      simp only [BK, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply] at hi
      simp [B_aug, hi]
    · have hsum_t : (∑ x : Fin n, (B_aug (Sum.inr t) x : ℝ) * y x) = y t.val := by
        simp only [B_aug, _root_.Matrix.of_apply]
        rw [Finset.sum_eq_single t.val]
        · simp
        · intro x _ hxt
          simp [Pi.single_eq_of_ne hxt]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_t]
      have ht_mem : y t.val = a t.val ∨ y t.val = b t.val := (Finset.mem_filter.mp t.property).2
      dsimp only
      split_ifs with hya
      · rw [hya]
        dsimp [a]
        exact mul_div_cancel₀ _ hL_ne
      · have hyb : y t.val = b t.val := ht_mem.resolve_left hya
        rw [hyb]
        dsimp [b]
        exact mul_div_cancel₀ _ hL_ne
  have hpVec_eq : ∀ j : Fin n, (pVec j : ℝ) = (D : ℝ) * ((L : ℝ) * y j) := by
    have hmul := congrArg ((A.map (Int.castRingHom ℝ)) *ᵥ ·) hM_Ly
    rw [_root_.Matrix.mulVec_mulVec] at hmul
    have hAM_R : (A.map (Int.castRingHom ℝ)) * (M.map (Int.castRingHom ℝ)) =
        (D : ℝ) • (1 : _root_.Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      have hentry := congrArg (fun X ↦ (X i j : ℝ)) hAM
      simpa [_root_.Matrix.mul_apply, _root_.Matrix.one_apply, apply_ite] using hentry
    rw [hAM_R, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec] at hmul
    intro j
    have hj := congrFun hmul.symm j
    simpa [pVec, _root_.Matrix.mulVec, dotProduct] using hj
  have hy_eq_pVec : y = fun j ↦ (pVec j : ℝ) / ((D * L : ℕ) : ℝ) := by
    ext j
    rw [hpVec_eq j, Nat.cast_mul]
    field_simp [hD_ne, hL_ne]
  refine ⟨D, pVec, hD_pos, hD_le, ?_, ?_⟩
  · intro j
    rcases hy_box j with ⟨hlo, hhi⟩
    dsimp [a, b] at hlo hhi
    have hlo' : (((D : ℤ) * lo j : ℤ) : ℝ) ≤ (pVec j : ℝ) := by
      push_cast
      rw [hpVec_eq j]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < L)).mp hlo
      have : (0 : ℝ) < D := by positivity
      nlinarith
    have hhi' : (pVec j : ℝ) ≤ (((D : ℤ) * hi j : ℤ) : ℝ) := by
      push_cast
      rw [hpVec_eq j]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < L)).mp hhi
      have : (0 : ℝ) < D := by positivity
      nlinarith
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  · rwa [← hy_eq_pVec]

private example :
    let B : _root_.Matrix (Fin 1) (Fin 3) ℤ := !![1, 1, -2]
    ∃ (d : ℕ) (C : _root_.Matrix (Fin 3) (Fin d) ℤ) (D : ℕ) (ρ : Fin d → Fin 3)
      (_ : Module.Basis (Fin d) ℝ (LinearMap.ker ((B.map (Int.castRingHom ℝ)).mulVecLin))),
      d ≤ 3 ∧ Function.Injective ρ ∧ 1 ≤ D ∧ D ≤ 4 ^ 3 ∧
      ∀ j p, |C j p| ≤ (4 : ℤ) ^ 2 := by
  intro B
  have hB : ∀ i : Fin 1, rowL1 B i ≤ (4 : ℤ) := by
    intro i
    fin_cases i
    dsimp [B, rowL1]
    rw [Fin.sum_univ_three]
    norm_num
  obtain ⟨d, C, D, ρ, b, hd, hρ, hD1, hD2, hC, _, _⟩ :=
    exists_int_kernel_basis_of_rowL1_le ℝ B (by decide : 1 ≤ 4) hB
  exact ⟨d, C, D, ρ, b, hd, hρ, hD1, hD2, hC⟩

end KernelAndPolytopeBounds

end PaperLib.Matrix
