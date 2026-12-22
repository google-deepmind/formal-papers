module

public import PaperLib.LinearAlgebra.Projectivization.PseudoArc
public import PaperLib.LinearAlgebra.Projectivization.Spread

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sharpness Counterexample for Line Pseudo-Arc Desarguesian Spread Extension over `GF(4)`

This module constructs an explicit `7`-element pseudo-arc of lines in `(GF(4)^2)^3` (`|ι| = 7 =
|F| + k` with `|F| = 4`, `k = 3`, and quadratic extension `E = GF(16)`) together with a `4`-element
subset `S₀` whose four `1`-element projections all lie in Desarguesian spreads modeled on
`Fin 2 → GF(16)`, yet which is not contained in any Desarguesian spread modeled on
`Fin 3 → GF(16)`. The entire construction and proof are verified strictly under standard Lean
axioms.

## Main results

* `Projectivization.exists_counterexample_line_pseudoArc_card_four`

## References

* S. Ball, G. Gamboa, and M. Lavrauw, *On additive MDS codes over small fields*,
  Adv. Math. Commun. **17**(4) (2023), 828–844.
* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Projectivization

section CounterexampleGF4

private inductive DseGF4 : Type
  | zero | one | t | t1
  deriving DecidableEq

private def dseGF4Add : DseGF4 → DseGF4 → DseGF4
  | .zero, x => x
  | x, .zero => x
  | .one, .one => .zero
  | .t, .t => .zero
  | .t1, .t1 => .zero
  | .one, .t => .t1
  | .t, .one => .t1
  | .one, .t1 => .t
  | .t1, .one => .t
  | .t, .t1 => .one
  | .t1, .t => .one

private def dseGF4Mul : DseGF4 → DseGF4 → DseGF4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .t, .t => .t1
  | .t1, .t1 => .t
  | .t, .t1 => .one
  | .t1, .t => .one

private def dseGF4Inv : DseGF4 → DseGF4
  | .zero => .zero
  | .one => .one
  | .t => .t1
  | .t1 => .t

private local instance instFintypeDseGF4 : Fintype DseGF4 where
  elems := {.zero, .one, .t, .t1}
  complete x := by cases x <;> simp

private local instance instFieldDseGF4 : Field DseGF4 where
  zero := .zero
  one := .one
  add := dseGF4Add
  neg := id
  sub := dseGF4Add
  mul := dseGF4Mul
  inv := dseGF4Inv
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := @nsmulRec _ ⟨.zero⟩ ⟨dseGF4Add⟩
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl
  zsmul := @zsmulRec _ ⟨.zero⟩ ⟨dseGF4Add⟩ ⟨id⟩ (@nsmulRec _ ⟨.zero⟩ ⟨dseGF4Add⟩)
  zsmul_zero' := fun _ ↦ rfl
  zsmul_succ' := fun _ _ ↦ rfl
  zsmul_neg' := fun _ _ ↦ rfl
  neg_add_cancel := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨.zero, .one, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

private theorem dseGF4_add_self (x : DseGF4) : x + x = 0 := by cases x <;> rfl

private theorem dseGF4_natCard : Nat.card DseGF4 = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

private structure DseGF16 : Type where
  re : DseGF4
  im : DseGF4
  deriving DecidableEq

private theorem dseGF16_ext {x y : DseGF16} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private def dseGF16Add (x y : DseGF16) : DseGF16 := ⟨x.re + y.re, x.im + y.im⟩

private def dseGF16Mul (x y : DseGF16) : DseGF16 :=
  ⟨x.re * y.re + DseGF4.t * (x.im * y.im),
    x.re * y.im + x.im * y.re + x.im * y.im⟩

private def dseGF16Norm (x : DseGF16) : DseGF4 :=
  x.re * x.re + x.re * x.im + DseGF4.t * (x.im * x.im)

private def dseGF16Inv (x : DseGF16) : DseGF16 :=
  let n := (dseGF16Norm x)⁻¹
  ⟨n * (x.re + x.im), n * x.im⟩

private theorem dseGF16Norm_ne_zero : ∀ a b : DseGF4, (a ≠ 0 ∨ b ≠ 0) →
    dseGF16Norm ⟨a, b⟩ ≠ 0 := by
  decide

private local instance instFintypeDseGF16 : Fintype DseGF16 :=
  Fintype.ofEquiv (DseGF4 × DseGF4)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.re, x.im)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private local instance instFieldDseGF16 : Field DseGF16 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := dseGF16Add
  neg := id
  sub := dseGF16Add
  mul := dseGF16Mul
  inv := dseGF16Inv
  add_assoc a b c := dseGF16_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := dseGF16_ext (zero_add _) (zero_add _)
  add_zero a := dseGF16_ext (add_zero _) (add_zero _)
  nsmul := @nsmulRec _ ⟨⟨0, 0⟩⟩ ⟨dseGF16Add⟩
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl
  zsmul := @zsmulRec _ ⟨⟨0, 0⟩⟩ ⟨dseGF16Add⟩ ⟨id⟩ (@nsmulRec _ ⟨⟨0, 0⟩⟩ ⟨dseGF16Add⟩)
  zsmul_zero' := fun _ ↦ rfl
  zsmul_succ' := fun _ _ ↦ rfl
  zsmul_neg' := fun _ _ ↦ rfl
  neg_add_cancel a := dseGF16_ext (dseGF4_add_self _) (dseGF4_add_self _)
  add_comm a b := dseGF16_ext (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := dseGF16_ext
    (by change (dseGF16Mul (dseGF16Mul a b) c).re = (dseGF16Mul a (dseGF16Mul b c)).re
        dsimp only [dseGF16Mul]; ring)
    (by change (dseGF16Mul (dseGF16Mul a b) c).im = (dseGF16Mul a (dseGF16Mul b c)).im
        dsimp only [dseGF16Mul]; ring)
  one_mul a := dseGF16_ext
    (by change (dseGF16Mul ⟨1, 0⟩ a).re = a.re; dsimp only [dseGF16Mul]; ring)
    (by change (dseGF16Mul ⟨1, 0⟩ a).im = a.im; dsimp only [dseGF16Mul]; ring)
  mul_one a := dseGF16_ext
    (by change (dseGF16Mul a ⟨1, 0⟩).re = a.re; dsimp only [dseGF16Mul]; ring)
    (by change (dseGF16Mul a ⟨1, 0⟩).im = a.im; dsimp only [dseGF16Mul]; ring)
  left_distrib a b c := dseGF16_ext
    (by change (dseGF16Mul a (dseGF16Add b c)).re =
          (dseGF16Add (dseGF16Mul a b) (dseGF16Mul a c)).re
        dsimp only [dseGF16Add, dseGF16Mul]; ring)
    (by change (dseGF16Mul a (dseGF16Add b c)).im =
          (dseGF16Add (dseGF16Mul a b) (dseGF16Mul a c)).im
        dsimp only [dseGF16Add, dseGF16Mul]; ring)
  right_distrib a b c := dseGF16_ext
    (by change (dseGF16Mul (dseGF16Add a b) c).re =
          (dseGF16Add (dseGF16Mul a c) (dseGF16Mul b c)).re
        dsimp only [dseGF16Add, dseGF16Mul]; ring)
    (by change (dseGF16Mul (dseGF16Add a b) c).im =
          (dseGF16Add (dseGF16Mul a c) (dseGF16Mul b c)).im
        dsimp only [dseGF16Add, dseGF16Mul]; ring)
  zero_mul a := dseGF16_ext
    (by change (dseGF16Mul ⟨0, 0⟩ a).re = 0; dsimp only [dseGF16Mul]; ring)
    (by change (dseGF16Mul ⟨0, 0⟩ a).im = 0; dsimp only [dseGF16Mul]; ring)
  mul_zero a := dseGF16_ext
    (by change (dseGF16Mul a ⟨0, 0⟩).re = 0; dsimp only [dseGF16Mul]; ring)
    (by change (dseGF16Mul a ⟨0, 0⟩).im = 0; dsimp only [dseGF16Mul]; ring)
  mul_comm a b := dseGF16_ext
    (by change (dseGF16Mul a b).re = (dseGF16Mul b a).re; dsimp only [dseGF16Mul]; ring)
    (by change (dseGF16Mul a b).im = (dseGF16Mul b a).im; dsimp only [dseGF16Mul]; ring)
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  mul_inv_cancel x hx := by
    have hne : x.re ≠ 0 ∨ x.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (dseGF16_ext h.1 h.2)
    have hn : dseGF16Norm x ≠ 0 := dseGF16Norm_ne_zero x.re x.im hne
    apply dseGF16_ext
    · change x.re * ((dseGF16Norm x)⁻¹ * (x.re + x.im)) +
          DseGF4.t * (x.im * ((dseGF16Norm x)⁻¹ * x.im)) = 1
      have hfac : x.re * ((dseGF16Norm x)⁻¹ * (x.re + x.im)) +
          DseGF4.t * (x.im * ((dseGF16Norm x)⁻¹ * x.im)) =
          (dseGF16Norm x)⁻¹ * dseGF16Norm x := by
        dsimp [dseGF16Norm]; ring
      rw [hfac, inv_mul_cancel₀ hn]
    · change x.re * ((dseGF16Norm x)⁻¹ * x.im) +
          x.im * ((dseGF16Norm x)⁻¹ * (x.re + x.im)) +
          x.im * ((dseGF16Norm x)⁻¹ * x.im) = 0
      have hfac : x.re * ((dseGF16Norm x)⁻¹ * x.im) +
          x.im * ((dseGF16Norm x)⁻¹ * (x.re + x.im)) +
          x.im * ((dseGF16Norm x)⁻¹ * x.im) =
          (dseGF16Norm x)⁻¹ * ((x.re * x.im + x.re * x.im) + (x.im * x.im + x.im * x.im)) := by
        ring
      rw [hfac, dseGF4_add_self, dseGF4_add_self, add_zero, mul_zero]
  inv_zero := by
    apply dseGF16_ext <;> rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

@[local simp] private theorem dseGF4_t_mul_t : DseGF4.t * DseGF4.t = DseGF4.t1 := rfl

@[local simp] private theorem dseGF4_t1_mul_t1 : DseGF4.t1 * DseGF4.t1 = DseGF4.t := rfl

@[local simp] private theorem dseGF4_t_mul_t1 : DseGF4.t * DseGF4.t1 = 1 := rfl

@[local simp] private theorem dseGF4_t1_mul_t : DseGF4.t1 * DseGF4.t = 1 := rfl

@[local simp] private theorem dseGF4_t_add_one : DseGF4.t + 1 = DseGF4.t1 := rfl

@[local simp] private theorem dseGF4_one_add_t : 1 + DseGF4.t = DseGF4.t1 := rfl

@[local simp] private theorem dseGF4_t1_add_one : DseGF4.t1 + 1 = DseGF4.t := rfl

@[local simp] private theorem dseGF4_one_add_t1 : 1 + DseGF4.t1 = DseGF4.t := rfl

@[local simp] private theorem dseGF4_t_add_t1 : DseGF4.t + DseGF4.t1 = 1 := rfl

@[local simp] private theorem dseGF4_t1_add_t : DseGF4.t1 + DseGF4.t = 1 := rfl

@[local simp] private theorem dseGF16_one_re : (1 : DseGF16).re = 1 := rfl

@[local simp] private theorem dseGF16_one_im : (1 : DseGF16).im = 0 := rfl

@[local simp] private theorem dseGF16_zero_re : (0 : DseGF16).re = 0 := rfl

@[local simp] private theorem dseGF16_zero_im : (0 : DseGF16).im = 0 := rfl

private local instance instModuleDseGF4GF16 : Module DseGF4 DseGF16 where
  smul c x := ⟨c * x.re, c * x.im⟩
  one_smul _ := dseGF16_ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := dseGF16_ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := dseGF16_ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := dseGF16_ext (left_distrib _ _ _) (left_distrib _ _ _)
  add_smul _ _ _ := dseGF16_ext (right_distrib _ _ _) (right_distrib _ _ _)
  zero_smul _ := dseGF16_ext (zero_mul _) (zero_mul _)

private local instance instAlgebraDseGF4GF16 : Algebra DseGF4 DseGF16 :=
  Algebra.ofModule'
    (fun r x ↦ dseGF16_ext
      (by change r * 1 * x.re + DseGF4.t * (r * 0 * x.im) = r * x.re; ring)
      (by change r * 1 * x.im + r * 0 * x.re + r * 0 * x.im = r * x.im; ring))
    (fun r x ↦ dseGF16_ext
      (by change x.re * (r * 1) + DseGF4.t * (x.im * (r * 0)) = r * x.re; ring)
      (by change x.re * (r * 0) + x.im * (r * 1) + x.im * (r * 0) = r * x.im; ring))

private theorem dseGF16_finrank : Module.finrank DseGF4 DseGF16 = 2 := by
  let e : (Fin 2 → DseGF4) ≃ₗ[DseGF4] DseGF16 :=
    { toFun := fun v ↦ ⟨v 0, v 1⟩
      invFun := fun x ↦ ![x.re, x.im]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq]; simp

private def dseMatA : Matrix (Fin 2) (Fin 2) DseGF4 :=
  ![![DseGF4.t, DseGF4.one], ![DseGF4.t1, DseGF4.t1]]

private def dseMatB : Matrix (Fin 2) (Fin 2) DseGF4 :=
  ![![DseGF4.t, DseGF4.t], ![DseGF4.t, DseGF4.t1]]

private def dseMatN3 : Matrix (Fin 2) (Fin 2) DseGF4 :=
  ![![DseGF4.one, DseGF4.t], ![DseGF4.one, DseGF4.zero]]

private def dseMatN4 : Matrix (Fin 2) (Fin 2) DseGF4 :=
  ![![DseGF4.one, DseGF4.t1], ![DseGF4.t1, DseGF4.zero]]

private def dseScalarVec : Fin 6 → Fin 3 → DseGF4
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![DseGF4.t1, DseGF4.t, 1]
  | 5 => ![DseGF4.t, DseGF4.t1, 1]

private def dseLineMap (i : Fin 7) : (Fin 2 → DseGF4) →ₗ[DseGF4] (Fin 3 → Fin 2 → DseGF4) :=
  if h : i.val < 6 then
    { toFun := fun w r ↦ dseScalarVec ⟨i.val, h⟩ r • w
      map_add' := fun _ _ ↦ by ext r j; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext r j; simp [mul_left_comm] }
  else
    { toFun := fun w ↦ ![dseMatA.mulVec w, dseMatB.mulVec w, w]
      map_add' := fun u v ↦ by
        ext r j; fin_cases r <;> simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext r j; fin_cases r <;> simp [Matrix.mulVec_smul] }

private def dsePi : Fin 7 → Submodule DseGF4 (Fin 3 → Fin 2 → DseGF4) :=
  fun i ↦ LinearMap.range (dseLineMap i)

private def dseDet3 (u v w : Fin 3 → DseGF4) : DseGF4 :=
  u 0 * (v 1 * w 2 + v 2 * w 1) +
  u 1 * (v 0 * w 2 + v 2 * w 0) +
  u 2 * (v 0 * w 1 + v 1 * w 0)

private def dseCross (u v : Fin 3 → DseGF4) : Fin 3 → DseGF4 :=
  ![u 1 * v 2 + u 2 * v 1, u 0 * v 2 + u 2 * v 0, u 0 * v 1 + u 1 * v 0]

private def dseDet2 (M : Matrix (Fin 2) (Fin 2) DseGF4) : DseGF4 :=
  M 0 0 * M 1 1 + M 0 1 * M 1 0

private theorem dse_det3_ne_zero : ∀ i j l : Fin 6, i < j → j < l →
    dseDet3 (dseScalarVec i) (dseScalarVec j) (dseScalarVec l) ≠ 0 := by
  decide

private theorem dse_cross_ne_zero : ∀ i j : Fin 6, i < j →
    dseCross (dseScalarVec i) (dseScalarVec j) ≠ 0 := by
  decide

private theorem dse_cross_mat_det_ne_zero : ∀ i j : Fin 6, i < j →
    let n := dseCross (dseScalarVec i) (dseScalarVec j)
    dseDet2 (n 0 • dseMatA + n 1 • dseMatB + n 2 • (1 : Matrix (Fin 2) (Fin 2) DseGF4)) ≠ 0 := by
  decide

private theorem dse_mulVec_eq_zero_of_det2_ne_zero (M : Matrix (Fin 2) (Fin 2) DseGF4)
    (hdet : dseDet2 M ≠ 0) {w : Fin 2 → DseGF4} (hw : M.mulVec w = 0) : w = 0 := by
  have h0 : M 0 0 * w 0 + M 0 1 * w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hw 0
  have h1 : M 1 0 * w 0 + M 1 1 * w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hw 1
  have hw0 : dseDet2 M * w 0 = 0 := by
    have hcomb := congr_arg (M 1 1 * ·) h0
    have hcomb2 := congr_arg (M 0 1 * ·) h1
    have hadd : M 1 1 * (M 0 0 * w 0 + M 0 1 * w 1) + M 0 1 * (M 1 0 * w 0 + M 1 1 * w 1) = 0 := by
      rw [h0, h1, mul_zero, mul_zero, add_zero]
    have hrew : M 1 1 * (M 0 0 * w 0 + M 0 1 * w 1) + M 0 1 * (M 1 0 * w 0 + M 1 1 * w 1) =
        dseDet2 M * w 0 + (M 1 1 * M 0 1 * w 1 + M 1 1 * M 0 1 * w 1) := by
      dsimp [dseDet2]; ring
    rw [hrew, dseGF4_add_self, add_zero] at hadd; exact hadd
  have hw1 : dseDet2 M * w 1 = 0 := by
    have hadd : M 1 0 * (M 0 0 * w 0 + M 0 1 * w 1) + M 0 0 * (M 1 0 * w 0 + M 1 1 * w 1) = 0 := by
      rw [h0, h1, mul_zero, mul_zero, add_zero]
    have hrew : M 1 0 * (M 0 0 * w 0 + M 0 1 * w 1) + M 0 0 * (M 1 0 * w 0 + M 1 1 * w 1) =
        dseDet2 M * w 1 + (M 1 0 * M 0 0 * w 0 + M 1 0 * M 0 0 * w 0) := by
      dsimp [dseDet2]; ring
    rw [hrew, dseGF4_add_self, add_zero] at hadd; exact hadd
  ext j; fin_cases j
  · exact (mul_eq_zero.mp hw0).resolve_left hdet
  · exact (mul_eq_zero.mp hw1).resolve_left hdet

private theorem dse_scalar_triple_zero {u v w : Fin 3 → DseGF4} (hdet : dseDet3 u v w ≠ 0)
    {a b c : DseGF4} (h : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 : a * u 0 + b * v 0 + c * w 0 = 0 := by simpa using congr_fun h 0
  have h1 : a * u 1 + b * v 1 + c * w 1 = 0 := by simpa using congr_fun h 1
  have h2 : a * u 2 + b * v 2 + c * w 2 = 0 := by simpa using congr_fun h 2
  have ha : dseDet3 u v w * a = 0 := by
    have hadd : (v 1 * w 2 + v 2 * w 1) * (a * u 0 + b * v 0 + c * w 0) +
        (v 0 * w 2 + v 2 * w 0) * (a * u 1 + b * v 1 + c * w 1) +
        (v 0 * w 1 + v 1 * w 0) * (a * u 2 + b * v 2 + c * w 2) = 0 := by
      rw [h0, h1, h2]; simp
    have hrew : (v 1 * w 2 + v 2 * w 1) * (a * u 0 + b * v 0 + c * w 0) +
        (v 0 * w 2 + v 2 * w 0) * (a * u 1 + b * v 1 + c * w 1) +
        (v 0 * w 1 + v 1 * w 0) * (a * u 2 + b * v 2 + c * w 2) =
        dseDet3 u v w * a +
        (b * (v 0 * v 1 * w 2 + v 0 * v 1 * w 2) + b * (v 0 * v 2 * w 1 + v 0 * v 2 * w 1) +
         b * (v 1 * v 2 * w 0 + v 1 * v 2 * w 0) + c * (v 1 * w 0 * w 2 + v 1 * w 0 * w 2) +
         c * (v 2 * w 0 * w 1 + v 2 * w 0 * w 1) + c * (v 0 * w 1 * w 2 + v 0 * w 1 * w 2)) := by
      dsimp [dseDet3]; ring
    rw [hrew] at hadd; simp only [dseGF4_add_self, mul_zero, add_zero] at hadd; exact hadd
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left hdet
  have hb : dseDet3 u v w * b = 0 := by
    have hadd : (u 1 * w 2 + u 2 * w 1) * (a * u 0 + b * v 0 + c * w 0) +
        (u 0 * w 2 + u 2 * w 0) * (a * u 1 + b * v 1 + c * w 1) +
        (u 0 * w 1 + u 1 * w 0) * (a * u 2 + b * v 2 + c * w 2) = 0 := by
      rw [h0, h1, h2]; simp
    have hrew : (u 1 * w 2 + u 2 * w 1) * (a * u 0 + b * v 0 + c * w 0) +
        (u 0 * w 2 + u 2 * w 0) * (a * u 1 + b * v 1 + c * w 1) +
        (u 0 * w 1 + u 1 * w 0) * (a * u 2 + b * v 2 + c * w 2) =
        dseDet3 u v w * b +
        (a * (u 0 * u 1 * w 2 + u 0 * u 1 * w 2) + a * (u 0 * u 2 * w 1 + u 0 * u 2 * w 1) +
         a * (u 1 * u 2 * w 0 + u 1 * u 2 * w 0) + c * (u 1 * w 0 * w 2 + u 1 * w 0 * w 2) +
         c * (u 2 * w 0 * w 1 + u 2 * w 0 * w 1) + c * (u 0 * w 1 * w 2 + u 0 * w 1 * w 2)) := by
      dsimp [dseDet3]; ring
    rw [hrew] at hadd; simp only [dseGF4_add_self, mul_zero, add_zero] at hadd; exact hadd
  have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_left hdet
  have hc : dseDet3 u v w * c = 0 := by
    have hadd : (u 1 * v 2 + u 2 * v 1) * (a * u 0 + b * v 0 + c * w 0) +
        (u 0 * v 2 + u 2 * v 0) * (a * u 1 + b * v 1 + c * w 1) +
        (u 0 * v 1 + u 1 * v 0) * (a * u 2 + b * v 2 + c * w 2) = 0 := by
      rw [h0, h1, h2]; simp
    have hrew : (u 1 * v 2 + u 2 * v 1) * (a * u 0 + b * v 0 + c * w 0) +
        (u 0 * v 2 + u 2 * v 0) * (a * u 1 + b * v 1 + c * w 1) +
        (u 0 * v 1 + u 1 * v 0) * (a * u 2 + b * v 2 + c * w 2) =
        dseDet3 u v w * c +
        (a * (u 0 * u 1 * v 2 + u 0 * u 1 * v 2) + a * (u 0 * u 2 * v 1 + u 0 * u 2 * v 1) +
         a * (u 1 * u 2 * v 0 + u 1 * u 2 * v 0) + b * (u 1 * v 0 * v 2 + u 1 * v 0 * v 2) +
         b * (u 2 * v 0 * v 1 + u 2 * v 0 * v 1) + b * (u 0 * v 1 * v 2 + u 0 * v 1 * v 2)) := by
      dsimp [dseDet3]; ring
    rw [hrew] at hadd; simp only [dseGF4_add_self, mul_zero, add_zero] at hadd; exact hadd
  exact ⟨ha0, hb0, (mul_eq_zero.mp hc).resolve_left hdet⟩

private theorem dse_triple_indep {i j l : Fin 7} (hij : i < j) (hjl : j < l)
    {u v w : Fin 2 → DseGF4} (h : dseLineMap i u + dseLineMap j v + dseLineMap l w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hi6 : i.val < 6 := by omega
  have hj6 : j.val < 6 := by omega
  by_cases hl6 : l.val < 6
  · have hdet := dse_det3_ne_zero ⟨i.val, hi6⟩ ⟨j.val, hj6⟩ ⟨l.val, hl6⟩ hij hjl
    have hcoord : ∀ a : Fin 2, u a = 0 ∧ v a = 0 ∧ w a = 0 := fun a ↦ by
      refine dse_scalar_triple_zero hdet ?_
      ext r
      have hr := congr_fun (congr_fun h r) a
      simpa [dseLineMap, hi6, hj6, hl6, mul_comm] using hr
    exact ⟨funext fun a ↦ (hcoord a).1, funext fun a ↦ (hcoord a).2.1,
      funext fun a ↦ (hcoord a).2.2⟩
  · have hl_eq : l = 6 := Fin.ext (by omega)
    subst hl_eq
    let n := dseCross (dseScalarVec ⟨i.val, hi6⟩) (dseScalarVec ⟨j.val, hj6⟩)
    have hdot_i : n 0 * dseScalarVec ⟨i.val, hi6⟩ 0 + n 1 * dseScalarVec ⟨i.val, hi6⟩ 1 +
        n 2 * dseScalarVec ⟨i.val, hi6⟩ 2 = 0 := by
      simp only [n, dseCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hrew : (dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 2 * dseScalarVec ⟨j.val, hj6⟩ 1) *
            dseScalarVec ⟨i.val, hi6⟩ 0 +
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 2 * dseScalarVec ⟨j.val, hj6⟩ 0) *
            dseScalarVec ⟨i.val, hi6⟩ 1 +
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨j.val, hj6⟩ 1 +
            dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨j.val, hj6⟩ 0) *
            dseScalarVec ⟨i.val, hi6⟩ 2 =
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨i.val, hi6⟩ 1 *
              dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨i.val, hi6⟩ 1 *
              dseScalarVec ⟨j.val, hj6⟩ 2) +
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨i.val, hi6⟩ 2 *
              dseScalarVec ⟨j.val, hj6⟩ 1 +
            dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨i.val, hi6⟩ 2 *
              dseScalarVec ⟨j.val, hj6⟩ 1) +
          (dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨i.val, hi6⟩ 2 *
              dseScalarVec ⟨j.val, hj6⟩ 0 +
            dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨i.val, hi6⟩ 2 *
              dseScalarVec ⟨j.val, hj6⟩ 0) := by ring
      rw [hrew]; simp only [dseGF4_add_self, add_zero]
    have hdot_j : n 0 * dseScalarVec ⟨j.val, hj6⟩ 0 + n 1 * dseScalarVec ⟨j.val, hj6⟩ 1 +
        n 2 * dseScalarVec ⟨j.val, hj6⟩ 2 = 0 := by
      simp only [n, dseCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hrew : (dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 2 * dseScalarVec ⟨j.val, hj6⟩ 1) *
            dseScalarVec ⟨j.val, hj6⟩ 0 +
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 2 * dseScalarVec ⟨j.val, hj6⟩ 0) *
            dseScalarVec ⟨j.val, hj6⟩ 1 +
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨j.val, hj6⟩ 1 +
            dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨j.val, hj6⟩ 0) *
            dseScalarVec ⟨j.val, hj6⟩ 2 =
          (dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨j.val, hj6⟩ 0 *
              dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 1 * dseScalarVec ⟨j.val, hj6⟩ 0 *
              dseScalarVec ⟨j.val, hj6⟩ 2) +
          (dseScalarVec ⟨i.val, hi6⟩ 2 * dseScalarVec ⟨j.val, hj6⟩ 0 *
              dseScalarVec ⟨j.val, hj6⟩ 1 +
            dseScalarVec ⟨i.val, hi6⟩ 2 * dseScalarVec ⟨j.val, hj6⟩ 0 *
              dseScalarVec ⟨j.val, hj6⟩ 1) +
          (dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨j.val, hj6⟩ 1 *
              dseScalarVec ⟨j.val, hj6⟩ 2 +
            dseScalarVec ⟨i.val, hi6⟩ 0 * dseScalarVec ⟨j.val, hj6⟩ 1 *
              dseScalarVec ⟨j.val, hj6⟩ 2) := by ring
      rw [hrew]; simp only [dseGF4_add_self, add_zero]
    have hr0 : dseScalarVec ⟨i.val, hi6⟩ 0 • u + dseScalarVec ⟨j.val, hj6⟩ 0 • v +
        dseMatA.mulVec w = 0 := by simpa [dseLineMap, hi6, hj6] using congr_fun h 0
    have hr1 : dseScalarVec ⟨i.val, hi6⟩ 1 • u + dseScalarVec ⟨j.val, hj6⟩ 1 • v +
        dseMatB.mulVec w = 0 := by simpa [dseLineMap, hi6, hj6] using congr_fun h 1
    have hr2 : dseScalarVec ⟨i.val, hi6⟩ 2 • u + dseScalarVec ⟨j.val, hj6⟩ 2 • v +
        w = 0 := by simpa [dseLineMap, hi6, hj6] using congr_fun h 2
    have hMw : (n 0 • dseMatA + n 1 • dseMatB +
        n 2 • (1 : Matrix (Fin 2) (Fin 2) DseGF4)).mulVec w = 0 := by
      have hcomb := congr_arg (n 0 • ·) hr0
      have hcomb1 := congr_arg (n 1 • ·) hr1
      have hcomb2 := congr_arg (n 2 • ·) hr2
      have hsum : n 0 • (dseScalarVec ⟨i.val, hi6⟩ 0 • u + dseScalarVec ⟨j.val, hj6⟩ 0 • v +
            dseMatA.mulVec w) +
          n 1 • (dseScalarVec ⟨i.val, hi6⟩ 1 • u + dseScalarVec ⟨j.val, hj6⟩ 1 • v +
            dseMatB.mulVec w) +
          n 2 • (dseScalarVec ⟨i.val, hi6⟩ 2 • u + dseScalarVec ⟨j.val, hj6⟩ 2 • v + w) = 0 := by
        rw [hr0, hr1, hr2]; simp
      have hsimp : n 0 • (dseScalarVec ⟨i.val, hi6⟩ 0 • u + dseScalarVec ⟨j.val, hj6⟩ 0 • v +
            dseMatA.mulVec w) +
          n 1 • (dseScalarVec ⟨i.val, hi6⟩ 1 • u + dseScalarVec ⟨j.val, hj6⟩ 1 • v +
            dseMatB.mulVec w) +
          n 2 • (dseScalarVec ⟨i.val, hi6⟩ 2 • u + dseScalarVec ⟨j.val, hj6⟩ 2 • v + w) =
          (n 0 * dseScalarVec ⟨i.val, hi6⟩ 0 + n 1 * dseScalarVec ⟨i.val, hi6⟩ 1 +
            n 2 * dseScalarVec ⟨i.val, hi6⟩ 2) • u +
          (n 0 * dseScalarVec ⟨j.val, hj6⟩ 0 + n 1 * dseScalarVec ⟨j.val, hj6⟩ 1 +
            n 2 * dseScalarVec ⟨j.val, hj6⟩ 2) • v +
          (n 0 • dseMatA + n 1 • dseMatB +
            n 2 • (1 : Matrix (Fin 2) (Fin 2) DseGF4)).mulVec w := by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_add, add_smul,
          smul_smul]
        abel
      rw [hsimp, hdot_i, hdot_j, zero_smul, zero_smul, zero_add, zero_add] at hsum
      exact hsum
    have hw0 : w = 0 :=
      dse_mulVec_eq_zero_of_det2_ne_zero _ (dse_cross_mat_det_ne_zero ⟨i.val, hi6⟩ ⟨j.val, hj6⟩ hij)
        hMw
    rw [hw0, Matrix.mulVec_zero, add_zero] at hr0 hr1
    rw [hw0, add_zero] at hr2
    have hcr := dse_cross_ne_zero ⟨i.val, hi6⟩ ⟨j.val, hj6⟩ hij
    have huv : ∀ a : Fin 2, u a = 0 ∧ v a = 0 := fun a ↦ by
      have ha0 : dseScalarVec ⟨i.val, hi6⟩ 0 * u a + dseScalarVec ⟨j.val, hj6⟩ 0 * v a = 0 := by
        simpa using congr_fun hr0 a
      have ha1 : dseScalarVec ⟨i.val, hi6⟩ 1 * u a + dseScalarVec ⟨j.val, hj6⟩ 1 * v a = 0 := by
        simpa using congr_fun hr1 a
      have ha2 : dseScalarVec ⟨i.val, hi6⟩ 2 * u a + dseScalarVec ⟨j.val, hj6⟩ 2 * v a = 0 := by
        simpa using congr_fun hr2 a
      have hM : ∀ p q : Fin 3,
          (dseScalarVec ⟨i.val, hi6⟩ p * dseScalarVec ⟨j.val, hj6⟩ q +
            dseScalarVec ⟨i.val, hi6⟩ q * dseScalarVec ⟨j.val, hj6⟩ p) ≠ 0 →
          u a = 0 ∧ v a = 0 := fun p q hpq ↦ by
        have hp : dseScalarVec ⟨i.val, hi6⟩ p * u a + dseScalarVec ⟨j.val, hj6⟩ p * v a = 0 := by
          fin_cases p <;> assumption
        have hq : dseScalarVec ⟨i.val, hi6⟩ q * u a + dseScalarVec ⟨j.val, hj6⟩ q * v a = 0 := by
          fin_cases q <;> assumption
        let M : Matrix (Fin 2) (Fin 2) DseGF4 :=
          ![![dseScalarVec ⟨i.val, hi6⟩ p, dseScalarVec ⟨j.val, hj6⟩ p],
            ![dseScalarVec ⟨i.val, hi6⟩ q, dseScalarVec ⟨j.val, hj6⟩ q]]
        have hMw' : M.mulVec ![u a, v a] = 0 := by
          ext r; fin_cases r <;> simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hdetM : dseDet2 M ≠ 0 := by
          simpa [dseDet2, M, mul_comm (dseScalarVec ⟨j.val, hj6⟩ p)] using hpq
        have hzero := dse_mulVec_eq_zero_of_det2_ne_zero M hdetM hMw'
        exact ⟨congr_fun hzero 0, congr_fun hzero 1⟩
      by_cases h0' : n 0 ≠ 0
      · exact hM 1 2 h0'
      · by_cases h1' : n 1 ≠ 0
        · exact hM 0 2 h1'
        · by_cases h2' : n 2 ≠ 0
          · exact hM 0 1 h2'
          · push Not at h0' h1' h2'
            exfalso; apply hcr; ext r; fin_cases r
            · exact h0'
            · exact h1'
            · exact h2'
    exact ⟨funext fun a ↦ (huv a).1, funext fun a ↦ (huv a).2, hw0⟩

private theorem dse_lineMap_inj (i : Fin 7) : Function.Injective (dseLineMap i) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_
  by_cases hi : i.val < 6
  · have hne : dseScalarVec ⟨i.val, hi⟩ ≠ 0 := by
      have : ∀ m : Fin 6, dseScalarVec m ≠ 0 := by decide
      exact this ⟨i.val, hi⟩
    obtain ⟨r, hr⟩ : ∃ r : Fin 3, dseScalarVec ⟨i.val, hi⟩ r ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0 := congr_fun hw r
    simp only [dseLineMap, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    exact (smul_eq_zero.mp h0).resolve_left hr
  · simpa [dseLineMap, hi] using congr_fun hw 2

private theorem dse_isPseudoArc : IsPseudoArc 2 3 dsePi := by
  rw [isPseudoArc_iff]
  have hV : Module.finrank DseGF4 (Fin 3 → Fin 2 → DseGF4) = 3 * 2 := by
    rw [Module.finrank_pi_fintype]; simp
  have hdim : ∀ j : Fin 7, Module.finrank DseGF4 (dsePi j) = 2 := fun j ↦ by
    rw [dsePi, LinearMap.finrank_range_of_inj (dse_lineMap_inj j)]; simp
  have hspan : ∀ s : Finset (Fin 7), s.card = 3 → ⨆ j ∈ s, dsePi j = ⊤ := fun s hs ↦ by
    let e := s.orderEmbOfFin hs
    let i := e 0; let j := e 1; let l := e 2
    have hij : i < j := e.strictMono (by decide)
    have hjl : j < l := e.strictMono (by decide)
    have hs_eq : s = {i, j, l} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hx' : x ∈ Set.range (s.orderEmbOfFin hs) := by
          rw [Finset.range_orderEmbOfFin s hs]; exact hx
        obtain ⟨m, rfl⟩ := hx'
        fin_cases m <;> simp [e, i, j, l]
      · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s hs _
    let f : ((Fin 2 → DseGF4) × (Fin 2 → DseGF4) × (Fin 2 → DseGF4)) →ₗ[DseGF4]
        (Fin 3 → Fin 2 → DseGF4) :=
      { toFun := fun p ↦ dseLineMap i p.1 + dseLineMap j p.2.1 + dseLineMap l p.2.2
        map_add' := fun p q ↦ by simp [map_add]; abel
        map_smul' := fun c p ↦ by simp [map_smul, smul_add] }
    have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := dse_triple_indep hij hjl hp
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hf_surj : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hV]; simp)).mp hf_inj
    rw [eq_top_iff]; intro v _
    obtain ⟨⟨u, v', w⟩, rfl⟩ := hf_surj v
    rw [hs_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_iSup_of_mem i
        (Submodule.mem_iSup_of_mem (by simp) ⟨u, rfl⟩)
    · exact Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (by simp) ⟨v', rfl⟩)
    · exact Submodule.mem_iSup_of_mem l
        (Submodule.mem_iSup_of_mem (by simp) ⟨w, rfl⟩)
  have hinj : Function.Injective dsePi := fun a b hab ↦ by
    by_contra hne
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 7, c ≠ a ∧ c ≠ b := by
      have hlt : ({a, b} : Finset (Fin 7)).card < (Finset.univ : Finset (Fin 7)).card := by
        calc ({a, b} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
          _ < 7 := by decide
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨c, fun h ↦ hc (by simp [h]), fun h ↦ hc (by simp [h])⟩
    have hcard : ({a, b, c} : Finset (Fin 7)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
    have htop := hspan {a, b, c} hcard
    have hle : (⨆ x ∈ ({a, b, c} : Finset (Fin 7)), dsePi x) ≤ dsePi a ⊔ dsePi c := by
      refine iSup₂_le fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact le_sup_left
      · rw [← hab]; exact le_sup_left
      · exact le_sup_right
    have htop_le : (⊤ : Submodule DseGF4 (Fin 3 → Fin 2 → DseGF4)) ≤ dsePi a ⊔ dsePi c :=
      htop ▸ hle
    have hfin_le := Submodule.finrank_mono htop_le
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq (dsePi a) (dsePi c)
    rw [finrank_top, hV] at hfin_le
    rw [hdim a, hdim c] at hsup_eq
    omega
  exact ⟨hV, hdim, hinj, hspan⟩

private theorem dse_phi_of_mat (N : Matrix (Fin 2) (Fin 2) DseGF4)
    (hmin : N * N + N + DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4) = 0)
    (h10 : N 1 0 ≠ 0) :
    ∃ φ : DseGF16 ≃ₗ[DseGF4] (Fin 2 → DseGF4),
      ∀ α z : DseGF16, φ (α * z) = (α.re • (1 : Matrix (Fin 2) (Fin 2) DseGF4) +
        α.im • N).mulVec (φ z) := by
  let e₀ : Fin 2 → DseGF4 := ![1, 0]
  let φ_lin : DseGF16 →ₗ[DseGF4] (Fin 2 → DseGF4) :=
    { toFun := fun z ↦ z.re • e₀ + z.im • N.mulVec e₀
      map_add' := fun x y ↦ by
        change (x.re + y.re) • e₀ + (x.im + y.im) • N.mulVec e₀ = _
        simp only [add_smul]; abel
      map_smul' := fun c x ↦ by
        change (c * x.re) • e₀ + (c * x.im) • N.mulVec e₀ =
          c • (x.re • e₀ + x.im • N.mulVec e₀)
        simp only [smul_add, smul_smul] }
  have hφ_inj : Function.Injective φ_lin := (injective_iff_map_eq_zero φ_lin).mpr fun z hz ↦ by
    have h1 := congr_fun hz 1
    simp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      e₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, Pi.zero_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, mul_one, add_zero] at h1
    have him : z.im = 0 := (mul_eq_zero.mp h1).resolve_right h10
    have h0 := congr_fun hz 0
    simp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk, him, zero_smul, add_zero, Pi.smul_apply,
      smul_eq_mul, e₀, Matrix.cons_val_zero, mul_one, Pi.zero_apply] at h0
    exact dseGF16_ext h0 him
  have hfin : Module.finrank DseGF4 DseGF16 = Module.finrank DseGF4 (Fin 2 → DseGF4) := by
    rw [dseGF16_finrank]; simp
  let φ : DseGF16 ≃ₗ[DseGF4] (Fin 2 → DseGF4) := LinearEquiv.ofBijective φ_lin
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hφ_inj⟩
  have hNN : N.mulVec (N.mulVec e₀) = DseGF4.t • e₀ + N.mulVec e₀ := by
    have h0 : (N * N + N + DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4)).mulVec e₀ = 0 := by
      rw [hmin, Matrix.zero_mulVec]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h0
    ext i
    have hi := congr_fun h0 i
    have hadd := congr_arg (· + ((DseGF4.t • e₀) i + (N.mulVec e₀) i)) hi
    simp only [Pi.add_apply, Pi.zero_apply, zero_add] at hadd
    have hrew : ((N.mulVec (N.mulVec e₀)) i + (N.mulVec e₀) i + (DseGF4.t • e₀) i) +
        ((DseGF4.t • e₀) i + (N.mulVec e₀) i) =
        (N.mulVec (N.mulVec e₀)) i +
        (((N.mulVec e₀) i + (N.mulVec e₀) i) + ((DseGF4.t • e₀) i + (DseGF4.t • e₀) i)) := by
      ring
    rw [hrew, dseGF4_add_self, dseGF4_add_self, add_zero, add_zero] at hadd
    exact hadd
  have hu : ∀ z : DseGF16, φ (⟨0, 1⟩ * z) = N.mulVec (φ z) := fun z ↦ by
    have hmul : (⟨0, 1⟩ : DseGF16) * z = ⟨DseGF4.t * z.im, z.re + z.im⟩ :=
      dseGF16_ext (by change (dseGF16Mul ⟨0, 1⟩ z).re = _; dsimp only [dseGF16Mul]; ring)
        (by change (dseGF16Mul ⟨0, 1⟩ z).im = _; dsimp only [dseGF16Mul]; ring)
    rw [hmul]
    change φ_lin ⟨DseGF4.t * z.im, z.re + z.im⟩ = N.mulVec (φ_lin z)
    dsimp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNN, smul_add, smul_smul,
      add_smul, mul_comm z.im DseGF4.t]
    abel
  refine ⟨φ, fun α z ↦ ?_⟩
  have hα : α = algebraMap DseGF4 DseGF16 α.re + algebraMap DseGF4 DseGF16 α.im * ⟨0, 1⟩ := by
    have halg : ∀ c : DseGF4, algebraMap DseGF4 DseGF16 c = ⟨c, 0⟩ := fun c ↦
      dseGF16_ext (mul_one c) (mul_zero c)
    rw [halg, halg]
    exact dseGF16_ext
      (by change α.re = (dseGF16Add ⟨α.re, 0⟩ (dseGF16Mul ⟨α.im, 0⟩ ⟨0, 1⟩)).re
          dsimp only [dseGF16Add, dseGF16Mul]; ring)
      (by change α.im = (dseGF16Add ⟨α.re, 0⟩ (dseGF16Mul ⟨α.im, 0⟩ ⟨0, 1⟩)).im
          dsimp only [dseGF16Add, dseGF16Mul]; ring)
  conv_lhs => rw [hα]
  rw [add_mul, map_add, ← Algebra.smul_def, map_smul, mul_assoc, ← Algebra.smul_def,
    map_smul, hu z, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem dse_proj_in_spread (a : Fin 7) (q : (Fin 3 → Fin 2 → DseGF4) →ₗ[DseGF4]
    (Fin 2 → Fin 2 → DseGF4))
    (hq_surj : Function.Surjective q) (hq_ker : LinearMap.ker q = dsePi a)
    (N : Matrix (Fin 2) (Fin 2) DseGF4)
    (hmin : N * N + N + DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4) = 0)
    (h10 : N 1 0 ≠ 0)
    (himg : ∀ i : Fin 7, i ≠ a → ∃ v : Fin 2 → DseGF16, v ≠ 0 ∧
      ∀ (φ : DseGF16 ≃ₗ[DseGF4] (Fin 2 → DseGF4)),
        (∀ α z : DseGF16, φ (α * z) = (α.re • (1 : Matrix (Fin 2) (Fin 2) DseGF4) +
          α.im • N).mulVec (φ z)) →
        (dsePi i).map q = ((Submodule.span DseGF16 {v}).restrictScalars DseGF4).map
          (LinearEquiv.piCongrRight (fun _ : Fin 2 ↦ φ)).toLinearMap) :
    ∃ S' : Set (Submodule DseGF4 ((Fin 3 → Fin 2 → DseGF4) ⧸
        (⨆ i ∈ ({a} : Set (Fin 7)), dsePi i))),
      IsDesarguesianSpread DseGF16 2 S' ∧
        Set.range (projSystemProjSet dsePi ({a} : Set (Fin 7))) ⊆ S' := by
  obtain ⟨φ, hφ⟩ := dse_phi_of_mat N hmin h10
  have hsup : (⨆ i ∈ ({a} : Set (Fin 7)), dsePi i) = dsePi a := by simp
  let eQ : ((Fin 3 → Fin 2 → DseGF4) ⧸ (⨆ i ∈ ({a} : Set (Fin 7)), dsePi i)) ≃ₗ[DseGF4]
      (Fin 2 → Fin 2 → DseGF4) :=
    (Submodule.quotEquivOfEq _ _ (hsup.trans hq_ker.symm)).trans
      (LinearMap.quotKerEquivOfSurjective q hq_surj)
  let e : (Fin 2 → DseGF16) ≃ₗ[DseGF4]
      ((Fin 3 → Fin 2 → DseGF4) ⧸ (⨆ i ∈ ({a} : Set (Fin 7)), dsePi i)) :=
    (LinearEquiv.piCongrRight (fun _ : Fin 2 ↦ φ)).trans eQ.symm
  refine ⟨(Submodule.map e.toLinearMap) '' stdDesarguesianSpread DseGF4 DseGF16 2,
    (isDesarguesianSpread_iff DseGF16).mpr ⟨e, rfl⟩, ?_⟩
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  have hia : i ≠ a := by simpa using hi
  obtain ⟨v, hv, hvi⟩ := himg i hia
  refine ⟨(Submodule.span DseGF16 {v}).restrictScalars DseGF4,
    mem_stdDesarguesianSpread.mpr ⟨v, hv, rfl⟩, ?_⟩
  have hcomp_q : eQ.toLinearMap.comp (⨆ x ∈ ({a} : Set (Fin 7)), dsePi x).mkQ = q := by
    ext x; rfl
  apply Submodule.map_injective_of_injective eQ.injective
  rw [projSystemProjSet_apply, ← Submodule.map_comp, ← Submodule.map_comp, hcomp_q, hvi φ hφ]
  congr 1
  exact LinearMap.ext fun x ↦ eQ.apply_symm_apply _

private theorem dse_range_graph_eq (N : Matrix (Fin 2) (Fin 2) DseGF4)
    (φ : DseGF16 ≃ₗ[DseGF4] (Fin 2 → DseGF4))
    (hφ : ∀ α z : DseGF16, φ (α * z) = (α.re • (1 : Matrix (Fin 2) (Fin 2) DseGF4) +
      α.im • N).mulVec (φ z))
    (α β : DseGF16) (hβ : β ≠ 0) (M : Matrix (Fin 2) (Fin 2) DseGF4)
    (hM : ∀ w : Fin 2 → DseGF4,
      (α.re • (1 : Matrix (Fin 2) (Fin 2) DseGF4) + α.im • N).mulVec w =
        M.mulVec ((β.re • (1 : Matrix (Fin 2) (Fin 2) DseGF4) + β.im • N).mulVec w))
    (K : Submodule DseGF4 (Fin 2 → Fin 2 → DseGF4))
    (hK : ∀ y : Fin 2 → Fin 2 → DseGF4, y ∈ K ↔ ∃ w : Fin 2 → DseGF4, y = ![M.mulVec w, w]) :
    K = ((Submodule.span DseGF16 {![α, β]}).restrictScalars DseGF4).map
      (LinearEquiv.piCongrRight (fun _ : Fin 2 ↦ φ)).toLinearMap := by
  ext y
  rw [hK y]
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    let z : DseGF16 := β⁻¹ * φ.symm w
    have hzb : z * β = φ.symm w := by
      dsimp only [z]; rw [mul_right_comm, inv_mul_cancel₀ hβ, one_mul]
    refine ⟨z • ![α, β], ⟨z, rfl⟩, ?_⟩
    funext r; fin_cases r
    · simp only [Fin.zero_eta, LinearEquiv.coe_toLinearMap, LinearEquiv.piCongrRight_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [mul_comm z α, hφ α z, hM (φ z), ← hφ β z, mul_comm β z, hzb, φ.apply_symm_apply]
    · simp only [Fin.mk_one, LinearEquiv.coe_toLinearMap, LinearEquiv.piCongrRight_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hzb, φ.apply_symm_apply]
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨φ (z * β), ?_⟩
    funext r; fin_cases r
    · simp only [Fin.zero_eta, LinearEquiv.coe_toLinearMap, LinearEquiv.piCongrRight_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [mul_comm z α, mul_comm z β, hφ α z, hφ β z, hM (φ z)]
    · simp only [Fin.mk_one, LinearEquiv.coe_toLinearMap, LinearEquiv.piCongrRight_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem dse_proj_all (A : Finset (Fin 7))
    (hA : A ⊆ ({0, 1, 2, 3} : Finset (Fin 7))) (hAc : A.card = 3 - 2) :
    ∃ S' : Set (Submodule DseGF4 ((Fin 3 → Fin 2 → DseGF4) ⧸
        (⨆ i ∈ (A : Set (Fin 7)), dsePi i))),
      IsDesarguesianSpread DseGF16 2 S' ∧
        Set.range (projSystemProjSet dsePi (A : Set (Fin 7))) ⊆ S' := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
  have ha : a ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := hA (Finset.mem_singleton_self a)
  rw [Finset.coe_singleton]
  have hminA : dseMatA * dseMatA + dseMatA +
      DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4) = 0 := by decide
  have hminB : dseMatB * dseMatB + dseMatB +
      DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4) = 0 := by decide
  have hminN3 : dseMatN3 * dseMatN3 + dseMatN3 +
      DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4) = 0 := by decide
  have hminN4 : dseMatN4 * dseMatN4 + dseMatN4 +
      DseGF4.t • (1 : Matrix (Fin 2) (Fin 2) DseGF4) = 0 := by decide
  have hpair_coord : ∀ (φ : DseGF16 ≃ₗ[DseGF4] (Fin 2 → DseGF4)) (r0 : Fin 2)
      (K : Submodule DseGF4 (Fin 2 → Fin 2 → DseGF4)),
      (∀ y, y ∈ K ↔ ∃ w : Fin 2 → DseGF4, y = Pi.single r0 w) →
      K = ((Submodule.span DseGF16 {Pi.single r0 (1 : DseGF16)}).restrictScalars DseGF4).map
        (LinearEquiv.piCongrRight (fun _ : Fin 2 ↦ φ)).toLinearMap := fun φ r0 K hK ↦ by
    ext y; rw [hK y]
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(φ.symm w) • Pi.single r0 (1 : DseGF16), ⟨φ.symm w, rfl⟩, ?_⟩
      ext r; by_cases hr : r = r0
      · subst hr; simp
      · simp [hr]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨φ z, ?_⟩
      ext r; by_cases hr : r = r0
      · subst hr; simp
      · simp [hr]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · -- Projection from `a = 0`: `q v = ![v 1, v 2]`, `N = dseMatB`
    let q : (Fin 3 → Fin 2 → DseGF4) →ₗ[DseGF4] (Fin 2 → Fin 2 → DseGF4) :=
      { toFun := fun v ↦ ![v 1, v 2]
        map_add' := fun _ _ ↦ by ext r; fin_cases r <;> rfl
        map_smul' := fun _ _ ↦ by ext r; fin_cases r <;> rfl }
    refine dse_proj_in_spread 0 q (fun y ↦ ⟨![0, y 0, y 1], by ext r; fin_cases r <;> rfl⟩)
      (by ext v; simp only [LinearMap.mem_ker, dsePi, LinearMap.mem_range]; constructor
          · intro hv; refine ⟨v 0, ?_⟩
            funext r; fin_cases r
            · simp [dseLineMap, dseScalarVec]
            · simpa [q, dseLineMap, dseScalarVec] using (congr_fun hv 0).symm
            · simpa [q, dseLineMap, dseScalarVec] using (congr_fun hv 1).symm
          · rintro ⟨w, rfl⟩; ext r; fin_cases r <;> simp [q, dseLineMap, dseScalarVec])
      dseMatB hminB (by decide) ?_
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · refine ⟨Pi.single 0 1, by decide, fun φ _ ↦ hpair_coord φ 0 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 1 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨Pi.single 1 1, by decide, fun φ _ ↦ hpair_coord φ 1 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 2 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨![1, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatB φ hφ 1 1 one_ne_zero 1
        (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 3 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨![⟨DseGF4.t, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatB φ hφ
        ⟨DseGF4.t, 0⟩ 1 one_ne_zero (DseGF4.t • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 4 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩⟩
    · refine ⟨![⟨DseGF4.t1, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatB φ hφ
        ⟨DseGF4.t1, 0⟩ 1 one_ne_zero (DseGF4.t1 • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 5 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩⟩
    · refine ⟨![⟨0, 1⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatB φ hφ
        ⟨0, 1⟩ 1 one_ne_zero dseMatB (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 6 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap]⟩⟩
  · -- Projection from `a = 1`: `q v = ![v 0, v 2]`, `N = dseMatA`
    let q : (Fin 3 → Fin 2 → DseGF4) →ₗ[DseGF4] (Fin 2 → Fin 2 → DseGF4) :=
      { toFun := fun v ↦ ![v 0, v 2]
        map_add' := fun _ _ ↦ by ext r; fin_cases r <;> rfl
        map_smul' := fun _ _ ↦ by ext r; fin_cases r <;> rfl }
    refine dse_proj_in_spread 1 q (fun y ↦ ⟨![y 0, 0, y 1], by ext r; fin_cases r <;> rfl⟩)
      (by ext v; simp only [LinearMap.mem_ker, dsePi, LinearMap.mem_range]; constructor
          · intro hv; refine ⟨v 1, ?_⟩
            funext r; fin_cases r
            · simpa [q, dseLineMap, dseScalarVec] using (congr_fun hv 0).symm
            · simp [dseLineMap, dseScalarVec]
            · simpa [q, dseLineMap, dseScalarVec] using (congr_fun hv 1).symm
          · rintro ⟨w, rfl⟩; ext r; fin_cases r <;> simp [q, dseLineMap, dseScalarVec])
      dseMatA hminA (by decide) ?_
    intro i hi
    fin_cases i
    · refine ⟨Pi.single 0 1, by decide, fun φ _ ↦ hpair_coord φ 0 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 0 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · exact False.elim (hi rfl)
    · refine ⟨Pi.single 1 1, by decide, fun φ _ ↦ hpair_coord φ 1 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 2 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨![1, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatA φ hφ 1 1 one_ne_zero 1
        (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 3 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨![⟨DseGF4.t1, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatA φ hφ
        ⟨DseGF4.t1, 0⟩ 1 one_ne_zero (DseGF4.t1 • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 4 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩⟩
    · refine ⟨![⟨DseGF4.t, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatA φ hφ
        ⟨DseGF4.t, 0⟩ 1 one_ne_zero (DseGF4.t • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 5 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩⟩
    · refine ⟨![⟨0, 1⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatA φ hφ
        ⟨0, 1⟩ 1 one_ne_zero dseMatA (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 6 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap]⟩⟩
  · -- Projection from `a = 2`: `q v = ![v 0, v 1]`, `N = dseMatN3`
    let q : (Fin 3 → Fin 2 → DseGF4) →ₗ[DseGF4] (Fin 2 → Fin 2 → DseGF4) :=
      { toFun := fun v ↦ ![v 0, v 1]
        map_add' := fun _ _ ↦ by ext r; fin_cases r <;> rfl
        map_smul' := fun _ _ ↦ by ext r; fin_cases r <;> rfl }
    let Binv : Matrix (Fin 2) (Fin 2) DseGF4 := Matrix.of ![![DseGF4.t, 1], ![1, 1]]
    have hBinv : dseMatB * Binv = 1 := by decide
    have hN3B : (DseGF4.t • dseMatN3) * dseMatB = dseMatA := by decide
    refine dse_proj_in_spread 2 q (fun y ↦ ⟨![y 0, y 1, 0], by ext r; fin_cases r <;> rfl⟩)
      (by ext v; simp only [LinearMap.mem_ker, dsePi, LinearMap.mem_range]; constructor
          · intro hv; refine ⟨v 2, ?_⟩
            funext r; fin_cases r
            · simpa [q, dseLineMap, dseScalarVec] using (congr_fun hv 0).symm
            · simpa [q, dseLineMap, dseScalarVec] using (congr_fun hv 1).symm
            · simp [dseLineMap, dseScalarVec]
          · rintro ⟨w, rfl⟩; ext r; fin_cases r <;> simp [q, dseLineMap, dseScalarVec])
      dseMatN3 hminN3 (by decide) ?_
    intro i hi
    fin_cases i
    · refine ⟨Pi.single 0 1, by decide, fun φ _ ↦ hpair_coord φ 0 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 0 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨Pi.single 1 1, by decide, fun φ _ ↦ hpair_coord φ 1 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 1 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · exact False.elim (hi rfl)
    · refine ⟨![1, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN3 φ hφ 1 1 one_ne_zero 1
        (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 3 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨![⟨DseGF4.t, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN3 φ hφ
        ⟨DseGF4.t, 0⟩ 1 one_ne_zero (DseGF4.t • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨DseGF4.t • w, ?_⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 4 (DseGF4.t1 • w), ⟨DseGF4.t1 • w, rfl⟩, ?_⟩⟩
      · rw [← hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
      · rw [hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
          cases w j <;> rfl
    · refine ⟨![⟨DseGF4.t1, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN3 φ hφ
        ⟨DseGF4.t1, 0⟩ 1 one_ne_zero (DseGF4.t1 • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨DseGF4.t1 • w, ?_⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 5 (DseGF4.t • w), ⟨DseGF4.t • w, rfl⟩, ?_⟩⟩
      · rw [← hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
      · rw [hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
          cases w j <;> rfl
    · refine ⟨![⟨0, DseGF4.t⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN3 φ hφ
        ⟨0, DseGF4.t⟩ 1 one_ne_zero (DseGF4.t • dseMatN3) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨dseMatB.mulVec w, ?_⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 6 (Binv.mulVec w), ⟨_, rfl⟩, ?_⟩⟩
      · rw [← hy]; funext r; fin_cases r
        · change dseMatA.mulVec w = (DseGF4.t • dseMatN3).mulVec (dseMatB.mulVec w)
          rw [Matrix.mulVec_mulVec, hN3B]
        · simp [q, dseLineMap]
      · rw [hy]; funext r; fin_cases r
        · change dseMatA.mulVec (Binv.mulVec w) = (DseGF4.t • dseMatN3).mulVec w
          rw [Matrix.mulVec_mulVec, ← hN3B, Matrix.mul_assoc, hBinv, Matrix.mul_one]
        · change dseMatB.mulVec (Binv.mulVec w) = w
          rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec]
  · -- Projection from `a = 3`: `q v = ![v 0 + v 2, v 1 + v 2]`, `N = dseMatN4`
    let q : (Fin 3 → Fin 2 → DseGF4) →ₗ[DseGF4] (Fin 2 → Fin 2 → DseGF4) :=
      { toFun := fun v ↦ ![v 0 + v 2, v 1 + v 2]
        map_add' := fun _ _ ↦ by ext r; fin_cases r <;> simp <;> abel
        map_smul' := fun _ _ ↦ by ext r j; fin_cases r <;> simp [mul_add] }
    let B1inv : Matrix (Fin 2) (Fin 2) DseGF4 := Matrix.of ![![1, 1], ![1, DseGF4.t]]
    have hB1inv : (dseMatB + 1) * B1inv = 1 := by decide
    have hN4B1 : (DseGF4.t • dseMatN4) * (dseMatB + 1) = dseMatA + 1 := by decide
    refine dse_proj_in_spread 3 q (fun y ↦ ⟨![y 0, y 1, 0], by ext r; fin_cases r <;> simp [q]⟩)
      (by ext v; simp only [LinearMap.mem_ker, dsePi, LinearMap.mem_range]; constructor
          · intro hv; refine ⟨v 2, ?_⟩
            have h0 : v 0 + v 2 = 0 := congr_fun hv 0
            have h1 : v 1 + v 2 = 0 := congr_fun hv 1
            have heq0 : v 0 = v 2 := by
              ext j; have := congr_arg (· + v 2 j) (congr_fun h0 j)
              simpa [add_assoc, dseGF4_add_self] using this
            have heq1 : v 1 = v 2 := by
              ext j; have := congr_arg (· + v 2 j) (congr_fun h1 j)
              simpa [add_assoc, dseGF4_add_self] using this
            ext r; fin_cases r
            · simp [dseLineMap, dseScalarVec, heq0]
            · simp [dseLineMap, dseScalarVec, heq1]
            · simp [dseLineMap, dseScalarVec]
          · rintro ⟨w, rfl⟩; ext r j; fin_cases r <;>
              simp [q, dseLineMap, dseScalarVec, dseGF4_add_self])
      dseMatN4 hminN4 (by decide) ?_
    intro i hi
    fin_cases i
    · refine ⟨Pi.single 0 1, by decide, fun φ _ ↦ hpair_coord φ 0 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 0 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨Pi.single 1 1, by decide, fun φ _ ↦ hpair_coord φ 1 _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 1 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · refine ⟨![1, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN4 φ hφ 1 1 one_ne_zero 1
        (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨w, by rw [← hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 2 w, ⟨w, rfl⟩, by rw [hy]; ext r; fin_cases r <;>
          simp [q, dseLineMap, dseScalarVec]⟩⟩
    · exact False.elim (hi rfl)
    · refine ⟨![⟨DseGF4.t1, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN4 φ hφ
        ⟨DseGF4.t1, 0⟩ 1 one_ne_zero (DseGF4.t1 • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨DseGF4.t1 • w, ?_⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 4 (DseGF4.t • w), ⟨DseGF4.t • w, rfl⟩, ?_⟩⟩
      · rw [← hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
          cases w j <;> rfl
      · rw [hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
          cases w j <;> rfl
    · refine ⟨![⟨DseGF4.t, 0⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN4 φ hφ
        ⟨DseGF4.t, 0⟩ 1 one_ne_zero (DseGF4.t • 1) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨DseGF4.t • w, ?_⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 5 (DseGF4.t1 • w), ⟨DseGF4.t1 • w, rfl⟩, ?_⟩⟩
      · rw [← hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
          cases w j <;> rfl
      · rw [hy]; ext r j; fin_cases r
        · simp [q, dseLineMap, dseScalarVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          cases w j <;> rfl
        · simp [q, dseLineMap, dseScalarVec]
          cases w j <;> rfl
    · refine ⟨![⟨0, DseGF4.t⟩, 1], by decide, fun φ hφ ↦ dse_range_graph_eq dseMatN4 φ hφ
        ⟨0, DseGF4.t⟩ 1 one_ne_zero (DseGF4.t • dseMatN4) (fun w ↦ by simp) _ fun y ↦ ?_⟩
      simp only [Submodule.mem_map, dsePi, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨w, rfl⟩, hy⟩ ↦ ⟨(dseMatB + 1).mulVec w, ?_⟩,
        fun ⟨w, hy⟩ ↦ ⟨dseLineMap 6 (B1inv.mulVec w), ⟨_, rfl⟩, ?_⟩⟩
      · rw [← hy]; funext r; fin_cases r
        · change dseMatA.mulVec w + w = (DseGF4.t • dseMatN4).mulVec ((dseMatB + 1).mulVec w)
          rw [Matrix.mulVec_mulVec, hN4B1, Matrix.add_mulVec, Matrix.one_mulVec]
        · change dseMatB.mulVec w + w = (dseMatB + 1).mulVec w
          rw [Matrix.add_mulVec, Matrix.one_mulVec]
      · rw [hy]; funext r; fin_cases r
        · change dseMatA.mulVec (B1inv.mulVec w) + B1inv.mulVec w =
            (DseGF4.t • dseMatN4).mulVec w
          have h1 : dseMatA.mulVec (B1inv.mulVec w) + B1inv.mulVec w =
              ((dseMatA + 1) * B1inv).mulVec w := by
            rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.one_mul, Matrix.mulVec_mulVec]
          rw [h1, ← hN4B1, Matrix.mul_assoc, hB1inv, Matrix.mul_one]
        · change dseMatB.mulVec (B1inv.mulVec w) + B1inv.mulVec w = w
          have h1 : dseMatB.mulVec (B1inv.mulVec w) + B1inv.mulVec w =
              ((dseMatB + 1) * B1inv).mulVec w := by
            rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.one_mul, Matrix.mulVec_mulVec]
          rw [h1, hB1inv, Matrix.one_mulVec]

private theorem dse_not_subset_spread :
    ¬ ∃ S : Set (Submodule DseGF4 (Fin 3 → Fin 2 → DseGF4)),
      IsDesarguesianSpread DseGF16 3 S ∧ Set.range dsePi ⊆ S := by
  rintro ⟨S, hSp, hsub⟩
  obtain ⟨e, rfl⟩ := (isDesarguesianSpread_iff DseGF16).mp hSp
  obtain ⟨U₀, hU₀, he₀⟩ := hsub ⟨0, rfl⟩
  obtain ⟨v₀, hv₀, rfl⟩ := mem_stdDesarguesianSpread.mp hU₀
  obtain ⟨U₁, hU₁, he₁⟩ := hsub ⟨1, rfl⟩
  obtain ⟨v₁, hv₁, rfl⟩ := mem_stdDesarguesianSpread.mp hU₁
  obtain ⟨U₂, hU₂, he₂⟩ := hsub ⟨2, rfl⟩
  obtain ⟨v₂, hv₂, rfl⟩ := mem_stdDesarguesianSpread.mp hU₂
  obtain ⟨U₃, hU₃, he₃⟩ := hsub ⟨3, rfl⟩
  obtain ⟨v₃, hv₃, rfl⟩ := mem_stdDesarguesianSpread.mp hU₃
  obtain ⟨U₆, hU₆, he₆⟩ := hsub ⟨6, rfl⟩
  obtain ⟨v₆, hv₆, rfl⟩ := mem_stdDesarguesianSpread.mp hU₆
  have hli : LinearIndependent DseGF16 ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by simpa [Fin.sum_univ_three] using hc
    have hm0 : e (c 0 • v₀) ∈ dsePi 0 := by
      rw [← he₀]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hm1 : e (c 1 • v₁) ∈ dsePi 1 := by
      rw [← he₁]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hm2 : e (c 2 • v₂) ∈ dsePi 2 := by
      rw [← he₂]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    obtain ⟨w₀, hw₀⟩ := hm0; obtain ⟨w₁, hw₁⟩ := hm1; obtain ⟨w₂, hw₂⟩ := hm2
    have hesum : dseLineMap 0 w₀ + dseLineMap 1 w₁ + dseLineMap 2 w₂ = 0 := by
      rw [hw₀, hw₁, hw₂, ← map_add, ← map_add, hsum, map_zero]
    obtain ⟨h0, h1, h2⟩ := dse_triple_indep (by decide) (by decide) hesum
    have hc0 : c 0 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hw₀, h0, map_zero, map_zero]))).resolve_right hv₀
    have hc1 : c 1 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hw₁, h1, map_zero, map_zero]))).resolve_right hv₁
    have hc2 : c 2 = 0 :=
      (smul_eq_zero.mp (e.injective (by rw [← hw₂, h2, map_zero, map_zero]))).resolve_right hv₂
    intro i; fin_cases i <;> assumption
  let bE : Module.Basis (Fin 3) DseGF16 (Fin 3 → DseGF16) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : bE 0 = v₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
  have hb1 : bE 1 = v₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
  have hb2 : bE 2 = v₂ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 2
  let a₀ : DseGF16 := bE.repr v₃ 0
  let a₁ : DseGF16 := bE.repr v₃ 1
  let a₂ : DseGF16 := bE.repr v₃ 2
  have hv₃_eq : a₀ • v₀ + a₁ • v₁ + a₂ • v₂ = v₃ := by
    have := bE.sum_repr v₃; rw [Fin.sum_univ_three, hb0, hb1, hb2] at this; exact this
  obtain ⟨u₀, hu₀⟩ : e (a₀ • v₀) ∈ dsePi 0 := by
    rw [← he₀]; exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  obtain ⟨u₁, hu₁⟩ : e (a₁ • v₁) ∈ dsePi 1 := by
    rw [← he₁]; exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  obtain ⟨u₂, hu₂⟩ : e (a₂ • v₂) ∈ dsePi 2 := by
    rw [← he₂]; exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  obtain ⟨u₃, hu₃⟩ : e v₃ ∈ dsePi 3 := by
    rw [← he₃]; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
  have hu3_eq : u₀ = u₃ ∧ u₁ = u₃ ∧ u₂ = u₃ := by
    have hsum : dseLineMap 0 u₀ + dseLineMap 1 u₁ + dseLineMap 2 u₂ = dseLineMap 3 u₃ := by
      rw [hu₀, hu₁, hu₂, hu₃, ← map_add, ← map_add, hv₃_eq]
    exact ⟨by simpa [dseLineMap, dseScalarVec] using congr_fun hsum 0,
      by simpa [dseLineMap, dseScalarVec] using congr_fun hsum 1,
      by simpa [dseLineMap, dseScalarVec] using congr_fun hsum 2⟩
  have hu3_ne : u₃ ≠ 0 := fun h ↦ hv₃ (e.injective (by rw [← hu₃, h, map_zero, map_zero]))
  have ha₀ : a₀ ≠ 0 := fun h ↦ hu3_ne (by
    rw [← hu3_eq.1]; apply dse_lineMap_inj 0; rw [hu₀, h, zero_smul, map_zero, map_zero])
  have ha₁ : a₁ ≠ 0 := fun h ↦ hu3_ne (by
    rw [← hu3_eq.2.1]; apply dse_lineMap_inj 1; rw [hu₁, h, zero_smul, map_zero, map_zero])
  have ha₂ : a₂ ≠ 0 := fun h ↦ hu3_ne (by
    rw [← hu3_eq.2.2]; apply dse_lineMap_inj 2; rw [hu₂, h, zero_smul, map_zero, map_zero])
  let g_lin : (Fin 3 → DseGF16) →ₗ[DseGF16] (Fin 3 → DseGF16) :=
    { toFun := fun x ↦ x 0 • (a₀ • v₀) + x 1 • (a₁ • v₁) + x 2 • (a₂ • v₂)
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun c x ↦ by simp [smul_add, mul_smul] }
  have hg_inj : Function.Injective g_lin := (injective_iff_map_eq_zero g_lin).mpr fun x hx ↦ by
    have hlin : (x 0 * a₀) • v₀ + (x 1 * a₁) • v₁ + (x 2 * a₂) • v₂ = 0 := by
      simpa [g_lin, mul_smul] using hx
    have hsum := Fintype.linearIndependent_iff.mp hli ![x 0 * a₀, x 1 * a₁, x 2 * a₂]
      (by simpa [Fin.sum_univ_three] using hlin)
    ext i; fin_cases i
    · exact (mul_eq_zero.mp (hsum 0)).resolve_right ha₀
    · exact (mul_eq_zero.mp (hsum 1)).resolve_right ha₁
    · exact (mul_eq_zero.mp (hsum 2)).resolve_right ha₂
  let g : (Fin 3 → DseGF16) ≃ₗ[DseGF16] (Fin 3 → DseGF16) := LinearEquiv.ofBijective g_lin
    ⟨hg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hg_inj⟩
  let e' : (Fin 3 → DseGF16) ≃ₗ[DseGF4] (Fin 3 → Fin 2 → DseGF4) :=
    (g.restrictScalars DseGF4).trans e
  have he'_single : ∀ (r : Fin 3) (x : DseGF16) (j : Fin 3), j ≠ r → e' (Pi.single r x) j = 0 := by
    intro r x j hj
    have hmem : e' (Pi.single r x) ∈ dsePi r.castSucc.castSucc.castSucc.castSucc := by
      fin_cases r
      · have hg0 : g (Pi.single 0 x) = (x * a₀) • v₀ := by
          change x • (a₀ • v₀) + (0 : DseGF16) • (a₁ • v₁) + (0 : DseGF16) • (a₂ • v₂) = _
          simp [smul_smul]
        change e (g (Pi.single 0 x)) ∈ dsePi 0; rw [hg0, ← he₀]
        exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · have hg1 : g (Pi.single 1 x) = (x * a₁) • v₁ := by
          change (0 : DseGF16) • (a₀ • v₀) + x • (a₁ • v₁) + (0 : DseGF16) • (a₂ • v₂) = _
          simp [smul_smul]
        change e (g (Pi.single 1 x)) ∈ dsePi 1; rw [hg1, ← he₁]
        exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · have hg2 : g (Pi.single 2 x) = (x * a₂) • v₂ := by
          change (0 : DseGF16) • (a₀ • v₀) + (0 : DseGF16) • (a₁ • v₁) + x • (a₂ • v₂) = _
          simp [smul_smul]
        change e (g (Pi.single 2 x)) ∈ dsePi 2; rw [hg2, ← he₂]
        exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    obtain ⟨w, hw⟩ := hmem
    rw [← hw]
    fin_cases r <;> fin_cases j <;> simp_all [dseLineMap, dseScalarVec]
  have he'_diag : ∀ x : DseGF16, e' ![x, x, x] 0 = e' ![x, x, x] 2 ∧
      e' ![x, x, x] 1 = e' ![x, x, x] 2 := fun x ↦ by
    have hgx : g ![x, x, x] = x • v₃ := by
      change x • (a₀ • v₀) + x • (a₁ • v₁) + x • (a₂ • v₂) = x • v₃
      rw [← smul_add, ← smul_add, hv₃_eq]
    have hmem : e' ![x, x, x] ∈ dsePi 3 := by
      change e (g ![x, x, x]) ∈ dsePi 3; rw [hgx, ← he₃]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    obtain ⟨w, hw⟩ := hmem
    rw [← hw]; simp [dseLineMap, dseScalarVec]
  let φ_lin : DseGF16 →ₗ[DseGF4] (Fin 2 → DseGF4) :=
    { toFun := fun x ↦ e' (Pi.single 2 x) 2
      map_add' := fun x y ↦ by rw [Pi.single_add, map_add]; rfl
      map_smul' := fun c x ↦ by rw [Pi.single_smul, map_smul]; rfl }
  have he'_eq : ∀ x : Fin 3 → DseGF16, e' x = fun r ↦ φ_lin (x r) := fun x ↦ by
    have hdecomp : x = Pi.single 0 (x 0) + Pi.single 1 (x 1) + Pi.single 2 (x 2) := by
      ext r; fin_cases r <;> simp
    have h02 : ∀ z : DseGF16, e' (Pi.single 0 z) 0 = φ_lin z := fun z ↦ by
      have hd := (he'_diag z).1
      have h1 : (![z, z, z] : Fin 3 → DseGF16) =
          Pi.single 0 z + Pi.single 1 z + Pi.single 2 z := by ext r; fin_cases r <;> simp
      rw [h1, map_add, map_add] at hd
      simp only [Pi.add_apply, he'_single 1 z 0 (by decide), he'_single 2 z 0 (by decide),
        he'_single 0 z 2 (by decide), he'_single 1 z 2 (by decide), add_zero, zero_add] at hd
      exact hd
    have h12 : ∀ z : DseGF16, e' (Pi.single 1 z) 1 = φ_lin z := fun z ↦ by
      have hd := (he'_diag z).2
      have h1 : (![z, z, z] : Fin 3 → DseGF16) =
          Pi.single 0 z + Pi.single 1 z + Pi.single 2 z := by ext r; fin_cases r <;> simp
      rw [h1, map_add, map_add] at hd
      simp only [Pi.add_apply, he'_single 0 z 1 (by decide), he'_single 2 z 1 (by decide),
        he'_single 0 z 2 (by decide), he'_single 1 z 2 (by decide), add_zero, zero_add] at hd
      exact hd
    rw [hdecomp, map_add, map_add]
    ext r; fin_cases r
    · simp [he'_single 1 _ 0 (by decide), he'_single 2 _ 0 (by decide), h02]
    · simp [he'_single 0 _ 1 (by decide), he'_single 2 _ 1 (by decide), h12]
    · simp [he'_single 0 _ 2 (by decide), he'_single 1 _ 2 (by decide), φ_lin]
  have hφ_inj : Function.Injective φ_lin := (injective_iff_map_eq_zero φ_lin).mpr fun x hx ↦ by
    have h0 : e' (Pi.single 2 x) = 0 := by
      rw [he'_eq]; ext r; fin_cases r <;> simp [hx]
    simpa using congr_fun (e'.injective (h0.trans (map_zero e').symm)) 2
  have hfin : Module.finrank DseGF4 DseGF16 = Module.finrank DseGF4 (Fin 2 → DseGF4) := by
    rw [dseGF16_finrank]; simp
  let φ : DseGF16 ≃ₗ[DseGF4] (Fin 2 → DseGF4) := LinearEquiv.ofBijective φ_lin
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hφ_inj⟩
  let w₆ : Fin 3 → DseGF16 := g.symm v₆
  have hw₆_ne : w₆ ≠ 0 := fun h ↦ hv₆ (by simpa [w₆] using congr_arg g h)
  have he'₆ : ((Submodule.span DseGF16 {w₆}).restrictScalars DseGF4).map e'.toLinearMap =
      dsePi 6 := by
    rw [← he₆]; ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨α, rfl⟩, hz⟩
      refine ⟨g (α • w₆), ⟨α, ?_⟩, hz⟩
      rw [map_smul, g.apply_symm_apply]
    · rintro ⟨_, ⟨α, rfl⟩, hz⟩
      refine ⟨α • w₆, ⟨α, rfl⟩, ?_⟩
      change e (g (α • w₆)) = z
      rw [map_smul, g.apply_symm_apply]
      exact hz
  have hw₆2 : w₆ 2 ≠ 0 := by
    intro h2
    have hmem : e' w₆ ∈ dsePi 6 := by
      rw [← he'₆]; exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    obtain ⟨u, hu⟩ := hmem
    have hu0 : u = 0 := by
      have := congr_fun hu 2; rw [he'_eq] at this; dsimp only at this; rw [h2, map_zero] at this
      simpa [dseLineMap] using this
    exact hw₆_ne (e'.injective (by rw [← hu, hu0, map_zero, map_zero]))
  let α : DseGF16 := w₆ 0 * (w₆ 2)⁻¹
  let β : DseGF16 := w₆ 1 * (w₆ 2)⁻¹
  have hφ_apply : ∀ x : DseGF16, φ x = φ_lin x := fun _ ↦ rfl
  have hAB : ∀ z : DseGF16, dseMatA.mulVec (φ z) = φ (α * z) ∧
      dseMatB.mulVec (φ z) = φ (β * z) := fun z ↦ by
    have hmem : e' ((z * (w₆ 2)⁻¹) • w₆) ∈ dsePi 6 := by
      rw [← he'₆]
      exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    obtain ⟨u, hu⟩ := hmem
    have hu_eq : u = φ z := by
      have h2 := congr_fun hu 2
      rw [he'_eq] at h2
      have hmul : (z * (w₆ 2)⁻¹) * w₆ 2 = z := by rw [mul_assoc, inv_mul_cancel₀ hw₆2, mul_one]
      simpa [dseLineMap, hφ_apply, hmul] using h2
    have h0 := congr_fun hu 0
    have h1 := congr_fun hu 1
    rw [he'_eq, hu_eq] at h0 h1
    have hm0 : (z * (w₆ 2)⁻¹) * w₆ 0 = α * z := by dsimp [α]; ring
    have hm1 : (z * (w₆ 2)⁻¹) * w₆ 1 = β * z := by dsimp [β]; ring
    exact ⟨by simpa [dseLineMap, hφ_apply, hm0] using h0,
      by simpa [dseLineMap, hφ_apply, hm1] using h1⟩
  have hcomm : ∀ w : Fin 2 → DseGF4,
      dseMatA.mulVec (dseMatB.mulVec w) = dseMatB.mulVec (dseMatA.mulVec w) := fun w ↦ by
    let z := φ.symm w
    have hzw : φ z = w := φ.apply_symm_apply w
    rw [← hzw, (hAB z).2, (hAB (β * z)).1, (hAB z).1, (hAB (α * z)).2,
      show α * (β * z) = β * (α * z) by ring]
  have hbad := congr_fun (hcomm ![1, 0]) 0
  have hne : dseMatA.mulVec (dseMatB.mulVec ![1, 0]) 0 ≠
      dseMatB.mulVec (dseMatA.mulVec ![1, 0]) 0 := by decide
  exact hne hbad

/-- **Sharpness counterexample at `|F| = 4`, `|E| = 16`, `k = 3`, `|ι| = 7 = |F| + k`** (proved
strictly under standard Lean axioms):
over `GF(4)` with quadratic extension `GF(16)`, there exists a `7`-element pseudo-arc of lines
`π` in `GF(4)^6` and a `4`-element subset `S₀` such that the projection of `π` from every
`1`-element subset of `S₀` is contained in a Desarguesian spread modeled on `Fin 2 → GF(16)`,
yet `π` itself is not contained in any Desarguesian spread modeled on `Fin 3 → GF(16)`. -/
theorem exists_counterexample_line_pseudoArc_card_four :
    ∃ (F E : Type) (_ : Field F) (_ : Finite F) (_ : Field E) (_ : Finite E) (_ : Algebra F E)
      (π : Fin 7 → Submodule F (Fin 3 → Fin 2 → F)) (S₀ : Finset (Fin 7)),
      Nat.card F = 4 ∧
      Module.finrank F E = 2 ∧
      IsPseudoArc 2 3 π ∧
      Fintype.card (Fin 7) = Nat.card F + 3 ∧
      S₀.card = 3 + 1 ∧
      (∀ A : Finset (Fin 7), A ⊆ S₀ → A.card = 3 - 2 →
        ∃ S' : Set (Submodule F ((Fin 3 → Fin 2 → F) ⧸ (⨆ i ∈ (A : Set (Fin 7)), π i))),
          IsDesarguesianSpread E 2 S' ∧
            Set.range (projSystemProjSet π (A : Set (Fin 7))) ⊆ S') ∧
      ¬ ∃ S : Set (Submodule F (Fin 3 → Fin 2 → F)),
        IsDesarguesianSpread E 3 S ∧ Set.range π ⊆ S :=
  ⟨DseGF4, DseGF16, instFieldDseGF4, inferInstance, instFieldDseGF16, inferInstance,
    instAlgebraDseGF4GF16, dsePi, {0, 1, 2, 3},
    dseGF4_natCard, dseGF16_finrank, dse_isPseudoArc,
    by rw [dseGF4_natCard]; rfl, by decide, dse_proj_all, dse_not_subset_spread⟩

end CounterexampleGF4

end Projectivization
