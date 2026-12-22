/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.RationalSlope

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 180-Degree Lattice-Path Reversal and Diagonal Primitive Catalan Enumeration

180-degree step reversal around the midpoint of `(A, E)`, negating vertex elevations for paths
from `(0, 0)` to `E` and giving an explicit bijection between primitive subdiagonal paths and
maximum-flaw paths, together with the `a = b = 1` Catalan specialization `catalan (g - 1)`.

## Main declarations

- `Combinatorics.reversePath`, `Combinatorics.reverseEquiv`, `Combinatorics.vertex_reversePath`,
  `Combinatorics.pointElevation_vertex_reversePath`,
  `Combinatorics.isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath`,
  `Combinatorics.isPrimitiveSubdiagonal_iff_flawCount_reversePath`,
  `Combinatorics.primitiveReverseEquiv`,
  `Combinatorics.card_primitiveSubdiagonal_eq_card_hasMaxFlaws`,
  `Combinatorics.card_primitiveSubdiagonal_eq_card_maxFlawCount`.
- `Combinatorics.primitiveSubdiagonalDiagEquiv`, `Combinatorics.card_primitiveSubdiagonal_diag`,
  `Combinatorics.card_primitiveSubdiagonal_mul_one`, `Combinatorics.card_hasMaxFlaws_diag`.

## References

* Federico Firoozi, Jonathan Jedwab, Amarpreet Rattan, *Combinatorial enumeration of lattice
  paths by flaws with respect to a linear boundary of rational slope*, arXiv:2406.09590 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 180-Degree Step Reversal and Primitive/Max-Flaw Correspondence -/

/-- 180-degree rotation of `P` around the midpoint of `(A, E)`, obtained by reversing `P.steps`. -/
@[expose] def reversePath {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) :
    PaperLib.CylindricPartition.LatticePath A E where
  steps := P.steps.reverse
  endPoint_eq := by
    rw [PaperLib.CylindricPartition.endPoint_def, List.count_reverse, List.count_reverse,
      ← PaperLib.CylindricPartition.endPoint_def, P.endPoint_eq]

/-- Definitional unfolding of `reversePath`. -/
theorem reversePath_def {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) :
    reversePath P = ⟨P.steps.reverse, (reversePath P).endPoint_eq⟩ := rfl

/-- Step sequence of `reversePath P`. -/
@[simp, grind =] theorem reversePath_steps {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    (reversePath P).steps = P.steps.reverse := rfl

/-- `reversePath` is an involution. -/
@[simp, grind =] theorem reversePath_reversePath {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    reversePath (reversePath P) = P :=
  PaperLib.CylindricPartition.LatticePath.ext (List.reverse_reverse P.steps)

/-- `reversePath` is involutive on `PaperLib.CylindricPartition.LatticePath A E`. -/
theorem reversePath_involutive (A E : ℤ × ℤ) :
    Function.Involutive (@reversePath A E) :=
  reversePath_reversePath

/-- `reversePath` is injective on `PaperLib.CylindricPartition.LatticePath A E`. -/
theorem reversePath_injective (A E : ℤ × ℤ) :
    Function.Injective (@reversePath A E) :=
  (reversePath_involutive A E).injective

/-- 180-degree step reversal as a self-equivalence on
`PaperLib.CylindricPartition.LatticePath (0, 0) E`. -/
@[expose] def reverseEquiv (E : ℤ × ℤ) :
    PaperLib.CylindricPartition.LatticePath (0, 0) E ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) E where
  toFun := reversePath
  invFun := reversePath
  left_inv := reversePath_reversePath
  right_inv := reversePath_reversePath

/-- Definitional unfolding of `reverseEquiv`. -/
theorem reverseEquiv_def (E : ℤ × ℤ) :
    reverseEquiv E =
      { toFun := reversePath
        invFun := reversePath
        left_inv := reversePath_reversePath
        right_inv := reversePath_reversePath } := rfl

/-- Evaluation of `reverseEquiv`. -/
@[simp, grind =] theorem reverseEquiv_apply (E : ℤ × ℤ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    reverseEquiv E P = reversePath P := rfl

/-- `reverseEquiv E` is self-inverse. -/
@[simp, grind =] theorem reverseEquiv_symm (E : ℤ × ℤ) :
    (reverseEquiv E).symm = reverseEquiv E := rfl

private theorem endPoint_zero_add_rev (A : ℤ × ℤ) (s : List Bool) :
    PaperLib.CylindricPartition.endPoint A s =
      (A.1 + (PaperLib.CylindricPartition.endPoint (0, 0) s).1,
       A.2 + (PaperLib.CylindricPartition.endPoint (0, 0) s).2) := by
  simp only [PaperLib.CylindricPartition.endPoint_def, zero_add]

/-- Vertex formula for `reversePath P` starting at `(0, 0)`:
`(reversePath P).vertex j = (E.1 - (P.vertex (P.steps.length - j)).1,
  E.2 - (P.vertex (P.steps.length - j)).2)`. -/
theorem vertex_reversePath {E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) E)
    (j : ℕ) :
    (reversePath P).vertex j =
      (E.1 - (P.vertex (P.steps.length - j)).1,
       E.2 - (P.vertex (P.steps.length - j)).2) := by
  have htake : (reversePath P).steps.take j =
      (P.steps.drop (P.steps.length - j)).reverse := by
    rw [reversePath_steps, List.take_reverse]
  have htail := (P.tail (P.steps.length - j)).endPoint_eq
  rw [P.tail_steps, endPoint_zero_add_rev] at htail
  have heq : (reversePath P).vertex j =
      PaperLib.CylindricPartition.endPoint (0, 0) (P.steps.drop (P.steps.length - j)) := by
    rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
      PaperLib.CylindricPartition.endPoint_def,
      List.count_reverse, List.count_reverse, ← PaperLib.CylindricPartition.endPoint_def]
  rw [heq]
  ext <;>
    [have := congrArg Prod.fst htail; have := congrArg Prod.snd htail] <;>
    dsimp only at * <;> omega

/-- When `pointElevation a b E = 0`, 180-degree reversal negates vertex elevations in reversed
index order: `pointElevation a b ((reversePath P).vertex j) =
  -pointElevation a b (P.vertex (P.steps.length - j))`. -/
theorem pointElevation_vertex_reversePath {a b : ℤ} {E : ℤ × ℤ} (hE : pointElevation a b E = 0)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (j : ℕ) :
    pointElevation a b ((reversePath P).vertex j) =
      -pointElevation a b (P.vertex (P.steps.length - j)) := by
  rw [vertex_reversePath P j, pointElevation_sub, hE, zero_sub]

/-- When `pointElevation a b E = 0`, `P` is primitive subdiagonal if and only if `reversePath P`
has maximum flaws (`HasMaxFlaws a b (reversePath P)`). -/
theorem isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E = 0) (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsPrimitiveSubdiagonal a b P ↔ HasMaxFlaws a b (reversePath P) := by
  rw [isPrimitiveSubdiagonal_def, hasMaxFlaws_iff_forall hE.le, reversePath_steps,
    List.length_reverse]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi0 hiL
    rw [pointElevation_vertex_reversePath hE P i]
    have := h (P.steps.length - i) (by omega) (by omega)
    omega
  · intro h i hi0 hiL
    have hrev := h (P.steps.length - i) (by omega) (by omega)
    rw [pointElevation_vertex_reversePath hE P (P.steps.length - i),
      Nat.sub_sub_self hiL.le] at hrev
    omega

/-- When `pointElevation a b E = 0` and `0 < P.steps.length`, `P` is primitive subdiagonal iff
`flawCount a b (reversePath P) = P.steps.length - 1`. -/
theorem isPrimitiveSubdiagonal_iff_flawCount_reversePath {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E = 0) (P : PaperLib.CylindricPartition.LatticePath (0, 0) E)
    (hL : 0 < P.steps.length) :
    IsPrimitiveSubdiagonal a b P ↔ flawCount a b (reversePath P) = P.steps.length - 1 := by
  rw [isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath hE, hasMaxFlaws_def, reversePath_steps,
    List.length_reverse]
  exact and_iff_right hL

/-- Explicit equivalence via 180-degree reversal between primitive subdiagonal paths and
maximum-flaw paths whenever `pointElevation a b E = 0`. -/
@[expose] def primitiveReverseEquiv (a b : ℤ) {E : ℤ × ℤ} (hE : pointElevation a b E = 0) :
    {P : PaperLib.CylindricPartition.LatticePath (0, 0) E // IsPrimitiveSubdiagonal a b P} ≃
      {P : PaperLib.CylindricPartition.LatticePath (0, 0) E // HasMaxFlaws a b P} where
  toFun P := ⟨reversePath P.val,
      (isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath hE P.val).mp P.property⟩
  invFun Q := ⟨reversePath Q.val, by
    rw [isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath hE, reversePath_reversePath]
    exact Q.property⟩
  left_inv P := Subtype.ext (reversePath_reversePath P.val)
  right_inv Q := Subtype.ext (reversePath_reversePath Q.val)

/-- Definitional unfolding of `primitiveReverseEquiv`. -/
theorem primitiveReverseEquiv_def (a b : ℤ) {E : ℤ × ℤ} (hE : pointElevation a b E = 0) :
    primitiveReverseEquiv a b hE =
      { toFun := fun P ↦
          ⟨reversePath P.val, (isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath hE P.val).mp
              P.property⟩
        invFun := fun Q ↦
          ⟨reversePath Q.val, by
            rw [isPrimitiveSubdiagonal_iff_hasMaxFlaws_reversePath hE, reversePath_reversePath]
            exact Q.property⟩
        left_inv := fun P ↦ Subtype.ext (reversePath_reversePath P.val)
        right_inv := fun Q ↦ Subtype.ext (reversePath_reversePath Q.val) } := rfl

/-- Underlying path formula for `primitiveReverseEquiv`. -/
@[simp, grind =] theorem coe_primitiveReverseEquiv_apply (a b : ℤ) {E : ℤ × ℤ}
    (hE : pointElevation a b E = 0)
    (P : {P : PaperLib.CylindricPartition.LatticePath (0, 0) E // IsPrimitiveSubdiagonal a b P}) :
    (primitiveReverseEquiv a b hE P).val = reversePath P.val := rfl

/-- Underlying path formula for `(primitiveReverseEquiv a b hE).symm`. -/
@[simp, grind =] theorem coe_primitiveReverseEquiv_symm_apply (a b : ℤ) {E : ℤ × ℤ}
    (hE : pointElevation a b E = 0)
    (Q : {P : PaperLib.CylindricPartition.LatticePath (0, 0) E // HasMaxFlaws a b P}) :
    ((primitiveReverseEquiv a b hE).symm Q).val = reversePath Q.val := rfl

/-- Equinumerosity of primitive subdiagonal paths and maximum-flaw paths from `(0, 0)` to
`(g * a, g * b)`. -/
theorem card_primitiveSubdiagonal_eq_card_hasMaxFlaws (a b g : ℕ) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        IsPrimitiveSubdiagonal a b P} =
      Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        HasMaxFlaws a b P} :=
  Fintype.card_congr (primitiveReverseEquiv a b (pointElevation_endPoint_diag a b g))

/-- When `0 < g` and `0 < a + b`, primitive subdiagonal paths from `(0, 0)` to `(g * a, g * b)`
are equinumerous with paths having `flawCount a b P = g * (a + b) - 1`. -/
theorem card_primitiveSubdiagonal_eq_card_maxFlawCount (a b g : ℕ) (hg : 0 < g)
    (hab : 0 < a + b) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        IsPrimitiveSubdiagonal a b P} =
      Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        flawCount a b P = g * (a + b) - 1} := by
  rw [card_primitiveSubdiagonal_eq_card_hasMaxFlaws]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun P ↦ ?_)
  have hL : P.steps.length = g * (a + b) := by
    have hlen := P.length_eq
    have hmul : ((g : ℤ) * a - 0) + ((g : ℤ) * b - 0) = ((g * (a + b) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul, Int.toNat_natCast] at hlen
    exact hlen
  have hpos : 0 < P.steps.length := by rw [hL]; exact Nat.mul_pos hg hab
  rw [hasMaxFlaws_def, hL]
  exact and_iff_right (by rw [← hL]; exact hpos)

/-! ### Diagonal (`a = b = 1`) Primitive and Maximum-Flaw Enumeration -/

private theorem primitive_diag_first_step {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1))
    (hP : IsPrimitiveSubdiagonal 1 1 P) (hL : 0 < P.steps.length) :
    P.steps[0]'hL = false := by
  have hlen : P.steps.length = 2 * n + 2 := by have := P.length_eq; omega
  have hlt1 : pointElevation 1 1 (P.vertex 1) < 0 :=
    ((isPrimitiveSubdiagonal_def 1 1 P).mp hP).2 1 Nat.zero_lt_one (by omega)
  have hv := P.vertex_succ hL
  rw [P.vertex_zero] at hv
  cases hb : P.steps[0]'hL
  · rfl
  · rw [hb, PaperLib.CylindricPartition.stepDelta_true] at hv
    have hv1 : P.vertex 1 = (0, 1) := by rw [hv]; ext <;> simp
    rw [hv1, pointElevation_north] at hlt1
    omega

private theorem primitive_diag_last_step {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1))
    (hP : IsPrimitiveSubdiagonal 1 1 P) (hL : 2 * n + 1 < P.steps.length) :
    P.steps[2 * n + 1]'hL = true := by
  have hlen : P.steps.length = 2 * n + 2 := by have := P.length_eq; omega
  have hlt : pointElevation 1 1 (P.vertex (2 * n + 1)) < 0 :=
    ((isPrimitiveSubdiagonal_def 1 1 P).mp hP).2 (2 * n + 1) (by omega) hL
  have hv := P.vertex_succ hL
  rw [show 2 * n + 1 + 1 = P.steps.length by omega, P.vertex_length] at hv
  cases hb : P.steps[2 * n + 1]'hL
  · rw [hb, PaperLib.CylindricPartition.stepDelta_false] at hv
    have hpe := congrArg (pointElevation 1 1) hv
    have hE : pointElevation 1 1 ((n : ℤ) + 1, (n : ℤ) + 1) = 0 := by
      simp [pointElevation_def]
    rw [hE, pointElevation_add, pointElevation_east] at hpe
    omega
  · rfl

private theorem primitive_diag_decomp {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1))
    (hP : IsPrimitiveSubdiagonal 1 1 P) :
    false :: ((P.steps.drop 1).take (2 * n) ++ [true]) = P.steps := by
  have hlen : P.steps.length = 2 * n + 2 := by have := P.length_eq; omega
  have h0 := primitive_diag_first_step P hP (by omega)
  have hlast := primitive_diag_last_step P hP (by omega)
  have hmlen : ((P.steps.drop 1).take (2 * n)).length = 2 * n := by
    rw [List.length_take, List.length_drop, hlen]; omega
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  cases i with
  | zero => simpa using h0
  | succ k =>
    rcases eq_or_lt_of_le (show k ≤ 2 * n by omega) with rfl | hlt
    · simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp only [hmlen, Nat.sub_self, List.getElem_cons_zero]
      exact hlast.symm
    · simp only [List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_drop]
      simp only [Nat.add_comm 1 k]

private theorem vertex_cons_false_append {n : ℕ}
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n))
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1))
    (hsteps : P.steps = false :: Q.steps ++ [true]) {k : ℕ} (hk : k ≤ 2 * n) :
    P.vertex (k + 1) = ((Q.vertex k).1 + 1, (Q.vertex k).2) := by
  have hqlen : Q.steps.length = 2 * n := by have := Q.length_eq; omega
  have htake : P.steps.take (k + 1) = false :: Q.steps.take k := by
    rw [hsteps, List.cons_append, List.take_succ_cons,
      List.take_append_of_le_length (by omega)]
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
    PaperLib.CylindricPartition.endPoint_cons_false,
      PaperLib.CylindricPartition.LatticePath.vertex_def,
    endPoint_zero_add_rev]
  ext <;> dsimp only <;> omega

private theorem primitive_diag_mid_endPoint {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1))
    (hP : IsPrimitiveSubdiagonal 1 1 P) :
    PaperLib.CylindricPartition.endPoint (0, 0) ((P.steps.drop 1).take (2 * n)) =
      ((n : ℤ), (n : ℤ)) := by
  have hdecomp : P.steps = false :: (P.steps.drop 1).take (2 * n) ++ [true] :=
    (primitive_diag_decomp P hP).symm
  have hP_end := P.endPoint_eq
  rw [hdecomp, PaperLib.CylindricPartition.endPoint_def] at hP_end
  simp only [List.count_cons_self, List.count_append, List.count_cons_of_ne
    (by decide : true ≠ false), List.count_cons_of_ne (by decide : false ≠ true),
    List.count_nil, zero_add] at hP_end
  rw [PaperLib.CylindricPartition.endPoint_def, zero_add, zero_add]
  ext <;> [have := congrArg Prod.fst hP_end; have := congrArg Prod.snd hP_end] <;>
    dsimp only at * <;> omega

private theorem primitive_diag_isStaircaseDyck {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1))
    (hP : IsPrimitiveSubdiagonal 1 1 P) :
    IsStaircaseDyck (⟨(P.steps.drop 1).take (2 * n),
      primitive_diag_mid_endPoint P hP⟩ :
        PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) := by
  let Q : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) :=
    ⟨(P.steps.drop 1).take (2 * n), primitive_diag_mid_endPoint P hP⟩
  change IsStaircaseDyck Q
  rw [isStaircaseDyck_def]
  intro k
  have hqlen : Q.steps.length = 2 * n := by have := Q.length_eq; omega
  rcases le_or_gt k (2 * n) with hk | hk
  · have hv := vertex_cons_false_append Q P (primitive_diag_decomp P hP).symm hk
    have hlenP : P.steps.length = 2 * n + 2 := by have := P.length_eq; omega
    have hlt := ((isPrimitiveSubdiagonal_def 1 1 P).mp hP).2 (k + 1) (by omega) (by omega)
    rw [hv, pointElevation_def] at hlt
    omega
  · rw [PaperLib.CylindricPartition.LatticePath.vertex_def, List.take_of_length_le (by omega),
    Q.endPoint_eq]

private theorem primitive_diag_wrap_endPoint {n : ℕ}
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) :
    PaperLib.CylindricPartition.endPoint (0, 0) (false :: Q.steps ++ [true]) =
      ((n : ℤ) + 1, (n : ℤ) + 1) := by
  have hQ_end := Q.endPoint_eq
  rw [PaperLib.CylindricPartition.endPoint_def] at hQ_end
  simp only [PaperLib.CylindricPartition.endPoint_def, List.cons_append, List.count_cons_self,
    List.count_append, List.count_cons_of_ne (by decide : true ≠ false),
    List.count_cons_of_ne (by decide : false ≠ true), List.count_nil, zero_add]
  ext <;> [have := congrArg Prod.fst hQ_end; have := congrArg Prod.snd hQ_end] <;>
    dsimp only at * <;> omega

private theorem primitive_diag_wrap_isPrimitive {n : ℕ}
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) (hQ : IsStaircaseDyck Q) :
    IsPrimitiveSubdiagonal 1 1 (⟨false :: Q.steps ++ [true],
      primitive_diag_wrap_endPoint Q⟩ :
        PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1)) := by
  let P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1) :=
    ⟨false :: Q.steps ++ [true], primitive_diag_wrap_endPoint Q⟩
  change IsPrimitiveSubdiagonal 1 1 P
  rw [isPrimitiveSubdiagonal_def]
  have hqlen : Q.steps.length = 2 * n := by have := Q.length_eq; omega
  have hplen : P.steps.length = 2 * n + 2 := by simp [P, hqlen]
  refine ⟨by omega, fun i hi0 hiL ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi0)
  have hk : k ≤ 2 * n := by omega
  have hv := vertex_cons_false_append Q P rfl hk
  have hdy := (isStaircaseDyck_def Q).mp hQ k
  rw [hv, pointElevation_def]
  omega

/-- Equivalence between diagonal primitive subdiagonal paths from `(0, 0)` to `(n + 1, n + 1)`
and subdiagonal Dyck paths from `(0, 0)` to `(n, n)`, given by deleting the initial East step
and terminal North step. -/
@[expose] def primitiveSubdiagonalDiagEquiv (n : ℕ) :
    {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1) //
        IsPrimitiveSubdiagonal 1 1 P} ≃
      {Q : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck Q} where
  toFun P :=
    ⟨⟨(P.val.steps.drop 1).take (2 * n), by exact primitive_diag_mid_endPoint P.val P.property⟩,
      by exact primitive_diag_isStaircaseDyck P.val P.property⟩
  invFun Q :=
    ⟨⟨false :: Q.val.steps ++ [true], by exact primitive_diag_wrap_endPoint Q.val⟩,
      by exact primitive_diag_wrap_isPrimitive Q.val Q.property⟩
  left_inv P := by
    apply Subtype.ext; apply PaperLib.CylindricPartition.LatticePath.ext
    exact primitive_diag_decomp P.val P.property
  right_inv Q := by
    apply Subtype.ext; apply PaperLib.CylindricPartition.LatticePath.ext
    dsimp only
    have hqlen : Q.val.steps.length = 2 * n := by have := Q.val.length_eq; omega
    rw [List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length hqlen.ge, List.take_of_length_le hqlen.le]

/-- Step sequence formula for `primitiveSubdiagonalDiagEquiv`. -/
@[simp, grind =] theorem primitiveSubdiagonalDiagEquiv_apply_steps (n : ℕ)
    (P : {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n + 1, n + 1) //
      IsPrimitiveSubdiagonal 1 1 P}) :
    (primitiveSubdiagonalDiagEquiv n P).val.steps = (P.val.steps.drop 1).take (2 * n) := rfl

/-- Step sequence formula for `(primitiveSubdiagonalDiagEquiv n).symm`. -/
@[simp, grind =] theorem primitiveSubdiagonalDiagEquiv_symm_apply_steps (n : ℕ)
    (Q : {Q : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck Q}) :
    ((primitiveSubdiagonalDiagEquiv n).symm Q).val.steps = false :: Q.val.steps ++ [true] := rfl

/-- For `1 ≤ g`, the number of primitive subdiagonal paths from `(0, 0)` to `(g, g)` equals
`catalan (g - 1)`. -/
theorem card_primitiveSubdiagonal_diag (g : ℕ) (hg : 1 ≤ g) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g) //
        IsPrimitiveSubdiagonal 1 1 P} = catalan (g - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [Nat.add_sub_cancel]
  exact (Fintype.card_congr (primitiveSubdiagonalDiagEquiv n)).trans (card_staircaseDyck n)

/-- Multiplicative endpoint form of `card_primitiveSubdiagonal_diag` for `(g * 1, g * 1)`. -/
theorem card_primitiveSubdiagonal_mul_one (g : ℕ) (hg : 1 ≤ g) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * 1, g * 1) //
        IsPrimitiveSubdiagonal 1 1 P} = catalan (g - 1) := by
  have hE : ((g : ℤ) * 1, (g : ℤ) * 1) = ((g : ℤ), (g : ℤ)) := by simp
  let e :
      {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * 1, g * 1) //
          IsPrimitiveSubdiagonal 1 1 P} ≃
        {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g) //
          IsPrimitiveSubdiagonal 1 1 P} :=
    { toFun := fun P ↦ ⟨⟨P.val.steps, by rw [← hE]; exact P.val.endPoint_eq⟩, P.property⟩
      invFun := fun P ↦ ⟨⟨P.val.steps, by rw [hE]; exact P.val.endPoint_eq⟩, P.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (card_primitiveSubdiagonal_diag g hg)

/-- For `1 ≤ g`, the number of maximum-flaw paths from `(0, 0)` to `(g, g)` equals
`catalan (g - 1)`. -/
theorem card_hasMaxFlaws_diag (g : ℕ) (hg : 1 ≤ g) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g) //
        HasMaxFlaws 1 1 P} = catalan (g - 1) := by
  have hE : pointElevation 1 1 ((g : ℤ), (g : ℤ)) = 0 := by simp [pointElevation_def]
  exact (Fintype.card_congr (primitiveReverseEquiv 1 1 hE)).symm.trans
    (card_primitiveSubdiagonal_diag g hg)

end Combinatorics
