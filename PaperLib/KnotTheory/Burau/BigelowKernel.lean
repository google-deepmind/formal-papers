module

public import PaperLib.KnotTheory.Burau.BigelowHurwitz
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.KnotTheory.Burau.Reduced.Basic

import PaperLib.GroupTheory.Braid.ArtinFaithfulness
import PaperLib.KnotTheory.Burau.FoxDerivation
import PaperLib.KnotTheory.Burau.HeckeTower
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Kernel of the Five-Strand Burau Representation and Unfaithfulness for Five or More Strands

This module proves Stephen Bigelow's 1999 theorem that the unreduced and reduced Burau
representations of the Artin braid group $B_n$ fail to be faithful for every $n \ge 5$, over every
commutative ring $R$ and every unit $t \in R^\times$.

Building on the five-strand pure commutator `KnotTheory.bigelowBraid` and its Hurwitz nontriviality
(`KnotTheory.bigelowBraid_ne_one`) from `PaperLib.KnotTheory.Burau.BigelowHurwitz`, we evaluate
the elementary column and row recurrences of `burau 5 (LaurentPolynomial.genericUnit ℤ)` on sparse
Laurent vectors to show that `burau 5 (LaurentPolynomial.genericUnit ℤ) bigelowLeftConj` and
`burau 5 (LaurentPolynomial.genericUnit ℤ) bigelowRightConj` commute, whence
`burau 5 (LaurentPolynomial.genericUnit ℤ) bigelowBraid = 1` and, by scalar specialization,
`burau 5 t bigelowBraid = 1` over every commutative ring $R$ and unit $t \in R^\times$. Combining
this with injectivity, pure-subgroup preservation, and Burau kernel preservation along the
bottom-block strand inclusion `BraidGroup.castAdd` yields unfaithfulness of both `burau n t` and
`reducedBurauCol n t` for all $n \ge 5$.

## Main declarations

- `KnotTheory.burau_bigelowCore_laurent`, `KnotTheory.burau_bigelowBraid_laurent`,
  `KnotTheory.burau_bigelowBraid`: triviality of `bigelowCore` and `bigelowBraid` under the
  five-strand unreduced Burau representation over $\mathbb{Z}[T, T^{-1}]$ and over any commutative
  ring $R$ at any unit $t \in R^\times$.
- `KnotTheory.castAdd_injective`, `KnotTheory.castAdd_mem_pureSubgroup`,
  `KnotTheory.burau_castAdd_eq_one_of_eq_one`: injectivity, pure-subgroup preservation, and Burau
  kernel preservation of bottom-block strand inclusion `BraidGroup.castAdd`.
- `KnotTheory.exists_ne_one_mem_pureSubgroup_ker_burau`,
  `KnotTheory.not_injective_burau_of_five_le`,
  `KnotTheory.not_injective_reducedBurauCol_of_five_le`: existence of a nontrivial pure braid in
  $\ker(\mathrm{burau}\;n\;t)$ and unfaithfulness of the unreduced and reduced Burau representations
  for all $n \ge 5$.

## References

* Yangzhou Liu, *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual
  braids*, arXiv:2603.26851 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

open TauCeti TauCeti.KnotTheory
open scoped commutatorElement

/-! ### 1. Sparse Laurent Vector Evaluator and Triviality under the Burau Representation -/

section BurauKernel

private def evalGen5 (i : Fin 4) (s : Bool) : BraidGroup 5 :=
  if s then BraidGroup.sigma i else (BraidGroup.sigma i)⁻¹

private def evalWord5 : List (Fin 4 × Bool) → BraidGroup 5
  | [] => 1
  | (i, s) :: w => evalGen5 i s * evalWord5 w

private def invWord5 : List (Fin 4 × Bool) → List (Fin 4 × Bool)
  | [] => []
  | (i, s) :: w => invWord5 w ++ [(i, !s)]

private lemma evalWord5_append (w₁ w₂ : List (Fin 4 × Bool)) :
    evalWord5 (w₁ ++ w₂) = evalWord5 w₁ * evalWord5 w₂ := by
  induction w₁ with
  | nil => simp [evalWord5]
  | cons x w ih => rcases x with ⟨i, s⟩; simp [evalWord5, ih, mul_assoc]

private lemma evalWord5_invWord5 (w : List (Fin 4 × Bool)) :
    evalWord5 (invWord5 w) = (evalWord5 w)⁻¹ := by
  induction w with
  | nil => simp [invWord5, evalWord5]
  | cons x w ih =>
    rcases x with ⟨i, s⟩
    rw [invWord5, evalWord5_append, ih, show evalWord5 ((i, s) :: w) = evalGen5 i s * evalWord5 w
      from rfl, mul_inv_rev]
    congr 1; cases s <;> simp [evalWord5, evalGen5]

private def psiOneWord : List (Fin 4 × Bool) :=
  [(2, false), (1, true), (0, true), (0, true), (1, true),
   (3, true), (3, true), (3, true), (2, true), (1, true)]

private def psiTwoWord : List (Fin 4 × Bool) :=
  [(3, false), (2, true), (1, true), (0, false), (0, false), (1, true),
   (0, true), (0, true), (1, true), (1, true), (0, true),
   (3, true), (3, true), (3, true), (3, true), (3, true)]

private def loopWord : List (Fin 4 × Bool) :=
  [(3, true), (2, true), (1, true), (0, true), (0, true), (1, true), (2, true), (3, true)]

private lemma evalWord5_psiOneWord : evalWord5 psiOneWord = bigelowPsiOne := by
  rw [bigelowPsiOne_def]
  simp only [psiOneWord, evalWord5, evalGen5, Bool.false_eq_true, ↓reduceIte,
    pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private lemma evalWord5_psiTwoWord : evalWord5 psiTwoWord = bigelowPsiTwo := by
  rw [bigelowPsiTwo_def, show (BraidGroup.sigma (n := 5) 0) ^ (-2 : ℤ) =
      (BraidGroup.sigma 0)⁻¹ * (BraidGroup.sigma 0)⁻¹ by
    rw [show (-2 : ℤ) = -1 + -1 by decide, zpow_add, zpow_neg_one]]
  simp only [psiTwoWord, evalWord5, evalGen5, Bool.false_eq_true, ↓reduceIte,
    pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private lemma evalWord5_loopWord : evalWord5 loopWord = bigelowLoop := by
  rw [bigelowLoop_def]
  simp only [loopWord, evalWord5, evalGen5, ↓reduceIte,
    pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private structure Tup5 (α : Type) where
  (x0 x1 x2 x3 x4 : α)
  deriving DecidableEq

private def Tup5.get {α : Type} (t : Tup5 α) : Fin 5 → α
  | 0 => t.x0 | 1 => t.x1 | 2 => t.x2 | 3 => t.x3 | 4 => t.x4

private lemma strand5_eq (i : Fin 4) : BraidGroup.strand (n := 5) i = ⟨i.val, by omega⟩ :=
  Fin.ext (BraidGroup.val_strand (n := 5) i)

private lemma strandSucc5_eq (i : Fin 4) :
    BraidGroup.strandSucc (n := 5) i = ⟨i.val + 1, by omega⟩ :=
  Fin.ext (BraidGroup.val_strandSucc (n := 5) i)

private abbrev LPoly := LaurentPolynomial ℤ

private abbrev SparseLaurent := List (ℤ × ℤ)

private noncomputable def burau5Z (b : BraidGroup 5) : Matrix (Fin 5) (Fin 5) LPoly :=
  burau 5 (LaurentPolynomial.genericUnit ℤ) b

private lemma burau5Z_one : burau5Z 1 = 1 := by simp [burau5Z]

private lemma burau5Z_mul (a b : BraidGroup 5) : burau5Z (a * b) = burau5Z a * burau5Z b := by
  simp [burau5Z]

private noncomputable def toLaurent : SparseLaurent → LPoly
  | [] => 0
  | (e, c) :: xs => LaurentPolynomial.C c * LaurentPolynomial.T e + toLaurent xs

private def slZero : SparseLaurent := []

private def slOne : SparseLaurent := [(0, 1)]

private def slNegOne : SparseLaurent := [(0, -1)]

private def slT : SparseLaurent := [(1, 1)]

private lemma toLaurent_slZero : toLaurent slZero = 0 := rfl

private lemma toLaurent_slOne : toLaurent slOne = 1 := by simp [slOne, toLaurent]

private lemma toLaurent_slNegOne : toLaurent slNegOne = -1 := by simp [slNegOne, toLaurent]

private lemma toLaurent_slT : toLaurent slT = LaurentPolynomial.T 1 := by simp [slT, toLaurent]

private def slAddStep (e₁ c₁ : ℤ) (xs : SparseLaurent)
    (addXs : SparseLaurent → SparseLaurent) : SparseLaurent → SparseLaurent
  | [] => (e₁, c₁) :: xs
  | (e₂, c₂) :: ys =>
    if e₁ < e₂ then (e₁, c₁) :: addXs ((e₂, c₂) :: ys)
    else if e₂ < e₁ then (e₂, c₂) :: slAddStep e₁ c₁ xs addXs ys
    else if c₁ + c₂ = 0 then addXs ys
    else (e₁, c₁ + c₂) :: addXs ys

private def slAdd : SparseLaurent → SparseLaurent → SparseLaurent
  | [], ys => ys
  | (e₁, c₁) :: xs, ys => slAddStep e₁ c₁ xs (slAdd xs) ys

private lemma toLaurent_slAddStep (e₁ c₁ : ℤ) (xs : SparseLaurent)
    (addXs : SparseLaurent → SparseLaurent)
    (hadd : ∀ ys, toLaurent (addXs ys) = toLaurent xs + toLaurent ys) (ys : SparseLaurent) :
    toLaurent (slAddStep e₁ c₁ xs addXs ys) =
      (LaurentPolynomial.C c₁ * LaurentPolynomial.T e₁ + toLaurent xs) + toLaurent ys := by
  induction ys with
  | nil => simp [slAddStep, toLaurent]
  | cons y ys ih =>
    rcases y with ⟨e₂, c₂⟩; rw [slAddStep]; split_ifs with h1 h2 hc
    · rw [toLaurent, hadd ((e₂, c₂) :: ys)]; abel
    · rw [toLaurent, ih]; simp only [toLaurent]; abel
    · obtain rfl : e₁ = e₂ := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      rw [hadd ys, toLaurent]
      have hterm : LaurentPolynomial.C c₁ * LaurentPolynomial.T e₁ +
          LaurentPolynomial.C c₂ * LaurentPolynomial.T e₁ = 0 := by
        rw [← add_mul, ← map_add, hc, map_zero, zero_mul]
      calc
        toLaurent xs + toLaurent ys =
            (LaurentPolynomial.C c₁ * LaurentPolynomial.T e₁ +
              LaurentPolynomial.C c₂ * LaurentPolynomial.T e₁) + (toLaurent xs + toLaurent ys) := by
          rw [hterm, zero_add]
        _ = (LaurentPolynomial.C c₁ * LaurentPolynomial.T e₁ + toLaurent xs) +
              (LaurentPolynomial.C c₂ * LaurentPolynomial.T e₁ + toLaurent ys) := by abel
    · obtain rfl : e₁ = e₂ := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      rw [toLaurent, hadd ys, toLaurent, map_add]; ring

private lemma toLaurent_slAdd (xs ys : SparseLaurent) :
    toLaurent (slAdd xs ys) = toLaurent xs + toLaurent ys := by
  induction xs generalizing ys with
  | nil => simp [slAdd, toLaurent]
  | cons x xs ih => exact toLaurent_slAddStep x.1 x.2 xs (slAdd xs) ih ys

private def slShift (d : ℤ) : SparseLaurent → SparseLaurent
  | [] => []
  | (e, c) :: xs => (e + d, c) :: slShift d xs

private def slNeg : SparseLaurent → SparseLaurent
  | [] => []
  | (e, c) :: xs => (e, -c) :: slNeg xs

private lemma toLaurent_slShift (d : ℤ) (xs : SparseLaurent) :
    toLaurent (slShift d xs) = LaurentPolynomial.T d * toLaurent xs := by
  induction xs with
  | nil => simp [slShift, toLaurent]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    rw [slShift, toLaurent, ih, toLaurent, mul_add]; congr 1; rw [LaurentPolynomial.T_add]; ring

private lemma toLaurent_slNeg (xs : SparseLaurent) :
    toLaurent (slNeg xs) = -toLaurent xs := by
  induction xs with
  | nil => simp [slNeg, toLaurent]
  | cons x xs ih => rcases x with ⟨e, c⟩; rw [slNeg, toLaurent, ih, toLaurent, map_neg]; ring

private abbrev Vec5SL := Tup5 SparseLaurent

private noncomputable def toVec5 (v : Vec5SL) : Fin 5 → LPoly := fun k ↦ toLaurent (v.get k)

private def stepColPairSL (s : Bool) (x y : SparseLaurent) : SparseLaurent × SparseLaurent :=
  if s then (slAdd x (slShift 1 (slAdd y (slNeg x))), x)
  else (y, slAdd y (slShift (-1) (slAdd x (slNeg y))))

private def stepColSL (i : Fin 4) (s : Bool) (v : Vec5SL) : Vec5SL :=
  match i with
  | ⟨0, _⟩ => let p := stepColPairSL s v.x0 v.x1; ⟨p.1, p.2, v.x2, v.x3, v.x4⟩
  | ⟨1, _⟩ => let p := stepColPairSL s v.x1 v.x2; ⟨v.x0, p.1, p.2, v.x3, v.x4⟩
  | ⟨2, _⟩ => let p := stepColPairSL s v.x2 v.x3; ⟨v.x0, v.x1, p.1, p.2, v.x4⟩
  | ⟨3, _⟩ => let p := stepColPairSL s v.x3 v.x4; ⟨v.x0, v.x1, v.x2, p.1, p.2⟩

private def evalWordColSL : List (Fin 4 × Bool) → Vec5SL → Vec5SL
  | [], v => v
  | (i, s) :: w, v => stepColSL i s (evalWordColSL w v)

private def stepRowPairSL (s : Bool) (x y : SparseLaurent) : SparseLaurent × SparseLaurent :=
  if s then (slAdd y (slAdd x (slNeg (slShift 1 x))), slShift 1 x)
  else (slShift (-1) y, slAdd x (slAdd y (slNeg (slShift (-1) y))))

private def stepRowSL (i : Fin 4) (s : Bool) (r : Vec5SL) : Vec5SL :=
  match i with
  | ⟨0, _⟩ => let p := stepRowPairSL s r.x0 r.x1; ⟨p.1, p.2, r.x2, r.x3, r.x4⟩
  | ⟨1, _⟩ => let p := stepRowPairSL s r.x1 r.x2; ⟨r.x0, p.1, p.2, r.x3, r.x4⟩
  | ⟨2, _⟩ => let p := stepRowPairSL s r.x2 r.x3; ⟨r.x0, r.x1, p.1, p.2, r.x4⟩
  | ⟨3, _⟩ => let p := stepRowPairSL s r.x3 r.x4; ⟨r.x0, r.x1, r.x2, p.1, p.2⟩

private def evalWordRowSL : List (Fin 4 × Bool) → Vec5SL → Vec5SL
  | [], r => r
  | (i, s) :: w, r => evalWordRowSL w (stepRowSL i s r)

private lemma burau_evalGen5_mulVec (i : Fin 4) (s : Bool) (v : Fin 5 → LPoly) (a : Fin 5) :
    ((burau5Z (evalGen5 i s)).mulVec v) a =
      if s then
        if a = BraidGroup.strand i then
          v (BraidGroup.strand i) +
            LaurentPolynomial.T 1 * (v (BraidGroup.strandSucc i) - v (BraidGroup.strand i))
        else if a = BraidGroup.strandSucc i then v (BraidGroup.strand i) else v a
      else
        if a = BraidGroup.strand i then v (BraidGroup.strandSucc i)
        else if a = BraidGroup.strandSucc i then
          v (BraidGroup.strandSucc i) +
            LaurentPolynomial.T (-1) * (v (BraidGroup.strand i) - v (BraidGroup.strandSucc i))
        else v a := by
  let u : LPolyˣ := LaurentPolynomial.genericUnit ℤ
  have hu : (u : LPoly) = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val ℤ
  have huinv : ((u⁻¹ : LPolyˣ) : LPoly) = LaurentPolynomial.T (-1) :=
    LaurentPolynomial.genericUnit_inv ℤ
  have hTmul : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) = (1 : LPoly) := by
    rw [← LaurentPolynomial.T_add]; simp
  cases s
  · simp only [burau5Z, evalGen5, Bool.false_eq_true, ↓reduceIte, map_inv, burau_sigma,
      Matrix.GeneralLinearGroup.coe_inv, coe_burauGL, inv_burauMatrix]
    change (Matrix.mulVec ((1 : Matrix (Fin 5) (Fin 5) LPoly) -
        ((u⁻¹ : LPolyˣ) : LPoly) • Matrix.vecMulVec (burauCol (n := 5) (u : LPoly) i)
          (burauRow LPoly (n := 5) i)) v) a = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, burauRow_dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, huinv, burauCol_apply (n := 5) (u : LPoly) i a, hu]
    by_cases ha1 : a = BraidGroup.strand i
    · subst ha1
      rw [ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (BraidGroup.strand_ne_strandSucc (n := 5) i), sub_zero]
      calc
        v (BraidGroup.strand i) - LaurentPolynomial.T (-1) *
            ((v (BraidGroup.strand i) - v (BraidGroup.strandSucc i)) * LaurentPolynomial.T 1) =
          v (BraidGroup.strand i) - (v (BraidGroup.strand i) - v (BraidGroup.strandSucc i)) *
            (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by ring
        _ = v (BraidGroup.strandSucc i) := by rw [hTmul, mul_one]; ring
    · rw [ite_eq_right ha1, ite_eq_right ha1]
      by_cases ha2 : a = BraidGroup.strandSucc i
      · subst ha2; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right ha2, ite_eq_right ha2, sub_zero, mul_zero, mul_zero, sub_zero]
  · simp only [burau5Z, evalGen5, ↓reduceIte, burau_sigma, coe_burauGL]
    change (Matrix.mulVec (burauMatrix (n := 5) (u : LPoly) i) v) a = _
    rw [burauMatrix_mulVec, burauRow_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      burauCol_apply (n := 5) (u : LPoly) i a, hu]
    by_cases ha1 : a = BraidGroup.strand i
    · subst ha1
      rw [ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (BraidGroup.strand_ne_strandSucc (n := 5) i), sub_zero]
      ring
    · rw [ite_eq_right ha1, ite_eq_right ha1]
      by_cases ha2 : a = BraidGroup.strandSucc i
      · subst ha2; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right ha2, ite_eq_right ha2, sub_zero, mul_zero, sub_zero]

private lemma vecMul_burau_evalGen5 (i : Fin 4) (s : Bool) (r : Fin 5 → LPoly) (b : Fin 5) :
    (Matrix.vecMul r (burau5Z (evalGen5 i s))) b =
      if s then
        if b = BraidGroup.strand i then
          r (BraidGroup.strandSucc i) +
            (r (BraidGroup.strand i) - LaurentPolynomial.T 1 * r (BraidGroup.strand i))
        else if b = BraidGroup.strandSucc i then LaurentPolynomial.T 1 * r (BraidGroup.strand i)
        else r b
      else
        if b = BraidGroup.strand i then LaurentPolynomial.T (-1) * r (BraidGroup.strandSucc i)
        else if b = BraidGroup.strandSucc i then
          r (BraidGroup.strand i) +
            (r (BraidGroup.strandSucc i) - LaurentPolynomial.T (-1) * r (BraidGroup.strandSucc i))
        else r b := by
  let u : LPolyˣ := LaurentPolynomial.genericUnit ℤ
  have hu : (u : LPoly) = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val ℤ
  have huinv : ((u⁻¹ : LPolyˣ) : LPoly) = LaurentPolynomial.T (-1) :=
    LaurentPolynomial.genericUnit_inv ℤ
  have hTmul : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) = (1 : LPoly) := by
    rw [← LaurentPolynomial.T_add]; simp
  cases s
  · simp only [burau5Z, evalGen5, Bool.false_eq_true, ↓reduceIte, map_inv, burau_sigma,
      Matrix.GeneralLinearGroup.coe_inv, coe_burauGL, inv_burauMatrix]
    change (Matrix.vecMul r ((1 : Matrix (Fin 5) (Fin 5) LPoly) -
        ((u⁻¹ : LPolyˣ) : LPoly) • Matrix.vecMulVec (burauCol (n := 5) (u : LPoly) i)
          (burauRow LPoly (n := 5) i))) b = _
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
      dotProduct_burauCol, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      huinv, hu, burauRow_apply (R := LPoly) (n := 5) i b]
    by_cases hb1 : b = BraidGroup.strand i
    · subst hb1
      rw [ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (BraidGroup.strand_ne_strandSucc (n := 5) i), sub_zero, mul_one]
      calc
        r (BraidGroup.strand i) - LaurentPolynomial.T (-1) *
            (r (BraidGroup.strand i) * LaurentPolynomial.T 1 - r (BraidGroup.strandSucc i)) =
          r (BraidGroup.strand i) -
            r (BraidGroup.strand i) * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
            LaurentPolynomial.T (-1) * r (BraidGroup.strandSucc i) := by ring
        _ = LaurentPolynomial.T (-1) * r (BraidGroup.strandSucc i) := by
          rw [hTmul, mul_one, sub_self, zero_add]
    · rw [ite_eq_right hb1, ite_eq_right hb1]
      by_cases hb2 : b = BraidGroup.strandSucc i
      · subst hb2; rw [ite_eq_left rfl, ite_eq_left rfl]
        calc
          r (BraidGroup.strandSucc i) - LaurentPolynomial.T (-1) *
              ((r (BraidGroup.strand i) * LaurentPolynomial.T 1 - r (BraidGroup.strandSucc i)) *
                (0 - 1)) =
            r (BraidGroup.strand i) * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
              (r (BraidGroup.strandSucc i) -
                LaurentPolynomial.T (-1) * r (BraidGroup.strandSucc i)) := by ring
          _ = r (BraidGroup.strand i) +
              (r (BraidGroup.strandSucc i) -
                LaurentPolynomial.T (-1) * r (BraidGroup.strandSucc i)) := by rw [hTmul, mul_one]
      · rw [ite_eq_right hb2, ite_eq_right hb2, sub_zero, mul_zero, mul_zero, sub_zero]
  · simp only [burau5Z, evalGen5, ↓reduceIte, burau_sigma, coe_burauGL]
    change (Matrix.vecMul r (burauMatrix (n := 5) (u : LPoly) i)) b = _
    rw [vecMul_burauMatrix, dotProduct_burauCol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hu, burauRow_apply (R := LPoly) (n := 5) i b]
    by_cases hb1 : b = BraidGroup.strand i
    · subst hb1
      rw [ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (BraidGroup.strand_ne_strandSucc (n := 5) i), sub_zero]
      ring
    · rw [ite_eq_right hb1, ite_eq_right hb1]
      by_cases hb2 : b = BraidGroup.strandSucc i
      · subst hb2; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hb2, ite_eq_right hb2, sub_zero, mul_zero, sub_zero]

private lemma toVec5_stepColSL (i : Fin 4) (s : Bool) (v : Vec5SL) :
    toVec5 (stepColSL i s v) = (burau5Z (evalGen5 i s)).mulVec (toVec5 v) := by
  refine funext fun a ↦ ?_; rw [burau_evalGen5_mulVec, strand5_eq, strandSucc5_eq]
  fin_cases i <;> fin_cases a <;> cases s <;>
    simp [toVec5, stepColSL, stepColPairSL, Tup5.get, toLaurent_slAdd, toLaurent_slShift,
      toLaurent_slNeg, sub_eq_add_neg]

private lemma toVec5_evalWordColSL (w : List (Fin 4 × Bool)) (v : Vec5SL) :
    toVec5 (evalWordColSL w v) = (burau5Z (evalWord5 w)).mulVec (toVec5 v) := by
  induction w with
  | nil => simp [evalWordColSL, evalWord5, burau5Z_one]
  | cons x w ih =>
    rcases x with ⟨i, s⟩
    rw [evalWordColSL, toVec5_stepColSL, ih, evalWord5, burau5Z_mul, Matrix.mulVec_mulVec]

private lemma toVec5_stepRowSL (i : Fin 4) (s : Bool) (r : Vec5SL) :
    toVec5 (stepRowSL i s r) = Matrix.vecMul (toVec5 r) (burau5Z (evalGen5 i s)) := by
  refine funext fun b ↦ ?_; rw [vecMul_burau_evalGen5, strand5_eq, strandSucc5_eq]
  fin_cases i <;> fin_cases b <;> cases s <;>
    simp [toVec5, stepRowSL, stepRowPairSL, Tup5.get, toLaurent_slAdd, toLaurent_slShift,
      toLaurent_slNeg, sub_eq_add_neg]

private lemma toVec5_evalWordRowSL (w : List (Fin 4 × Bool)) (r : Vec5SL) :
    toVec5 (evalWordRowSL w r) = Matrix.vecMul (toVec5 r) (burau5Z (evalWord5 w)) := by
  induction w generalizing r with
  | nil => simp [evalWordRowSL, evalWord5, burau5Z_one]
  | cons x w ih =>
    rcases x with ⟨i, s⟩
    rw [evalWordRowSL, ih, toVec5_stepRowSL, evalWord5, burau5Z_mul, Matrix.vecMul_vecMul]

private def c3SL : Vec5SL := ⟨slZero, slZero, slZero, slT, slNegOne⟩

private def r3SL : Vec5SL := ⟨slZero, slZero, slZero, slOne, slNegOne⟩

private lemma toVec5_c3SL : toVec5 c3SL = burauCol (n := 5) (LaurentPolynomial.T 1 : LPoly) 3 := by
  refine funext fun k ↦ ?_; rw [burauCol_apply, strand5_eq, strandSucc5_eq]
  fin_cases k <;> simp [toVec5, c3SL, Tup5.get, toLaurent_slZero, toLaurent_slT, toLaurent_slNegOne]

private lemma toVec5_r3SL : toVec5 r3SL = burauRow LPoly (n := 5) 3 := by
  refine funext fun k ↦ ?_; rw [burauRow_apply, strand5_eq, strandSucc5_eq]
  fin_cases k <;>
    simp [toVec5, r3SL, Tup5.get, toLaurent_slZero, toLaurent_slOne, toLaurent_slNegOne]

private def vec5ShiftT (v : Vec5SL) : Vec5SL :=
  ⟨slShift 1 v.x0, slShift 1 v.x1, slShift 1 v.x2, slShift 1 v.x3, slShift 1 v.x4⟩

private lemma toVec5_vec5ShiftT (v : Vec5SL) :
    toVec5 (vec5ShiftT v) = (LaurentPolynomial.T 1 : LPoly) • toVec5 v := by
  refine funext fun k ↦ ?_; fin_cases k <;> simp [toVec5, vec5ShiftT, Tup5.get, toLaurent_slShift]

private lemma bigelow_loop_col_eigen :
    evalWordColSL loopWord (evalWordColSL psiTwoWord (evalWordColSL (invWord5 psiOneWord) c3SL)) =
      vec5ShiftT (evalWordColSL psiTwoWord (evalWordColSL (invWord5 psiOneWord) c3SL)) := by decide

private lemma bigelow_loop_row_eigen :
    evalWordRowSL loopWord (evalWordRowSL (invWord5 psiTwoWord) (evalWordRowSL psiOneWord r3SL)) =
      vec5ShiftT (evalWordRowSL (invWord5 psiTwoWord) (evalWordRowSL psiOneWord r3SL)) := by decide

/-- The universal Laurent unreduced Burau representation on five strands annihilates Bigelow's
core commutator `bigelowCore`. -/
theorem burau_bigelowCore_laurent :
    burau 5 (LaurentPolynomial.genericUnit ℤ) bigelowCore = 1 := by
  set u : LPolyˣ := LaurentPolynomial.genericUnit ℤ
  have hu : (u : LPoly) = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val ℤ
  have hP₂_inv : burau5Z bigelowPsiTwo⁻¹ * burau5Z bigelowPsiTwo = 1 := by
    rw [← burau5Z_mul, inv_mul_cancel, burau5Z_one]
  have hP₁_inv : burau5Z bigelowPsiOne⁻¹ * burau5Z bigelowPsiOne = 1 := by
    rw [← burau5Z_mul, inv_mul_cancel, burau5Z_one]
  set cvec : Fin 5 → LPoly := (burau5Z bigelowPsiOne⁻¹).mulVec
    (burauCol (n := 5) (LaurentPolynomial.T 1) 3)
  set rvec : Fin 5 → LPoly := Matrix.vecMul (burauRow LPoly (n := 5) 3) (burau5Z bigelowPsiOne)
  have hleft_mat : burau5Z bigelowLeftConj = 1 - Matrix.vecMulVec cvec rvec := by
    rw [bigelowLeftConj_def, burau5Z_mul, burau5Z_mul]
    have hs3 : burau5Z (BraidGroup.sigma 3) = burauMatrix (n := 5) (u : LPoly) 3 := by
      simp [burau5Z, u, burau_sigma, coe_burauGL]
    rw [hs3, burauMatrix_def, hu, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hP₁_inv,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hright_mat : burau5Z bigelowRightConj =
      burau5Z bigelowPsiTwo⁻¹ * burau5Z bigelowLoop * burau5Z bigelowPsiTwo := by
    rw [bigelowRightConj_def, burau5Z_mul, burau5Z_mul]
  have hc_eig : (burau5Z bigelowLoop).mulVec ((burau5Z bigelowPsiTwo).mulVec cvec) =
      (LaurentPolynomial.T 1 : LPoly) • ((burau5Z bigelowPsiTwo).mulVec cvec) := by
    have heval := congrArg toVec5 bigelow_loop_col_eigen
    simpa only [toVec5_evalWordColSL, toVec5_vec5ShiftT, toVec5_c3SL, evalWord5_loopWord,
      evalWord5_psiTwoWord, evalWord5_invWord5, evalWord5_psiOneWord] using heval
  have hr_eig : Matrix.vecMul (Matrix.vecMul rvec (burau5Z bigelowPsiTwo⁻¹)) (burau5Z bigelowLoop) =
      (LaurentPolynomial.T 1 : LPoly) • (Matrix.vecMul rvec (burau5Z bigelowPsiTwo⁻¹)) := by
    have heval := congrArg toVec5 bigelow_loop_row_eigen
    simpa only [toVec5_evalWordRowSL, toVec5_vec5ShiftT, toVec5_r3SL, evalWord5_loopWord,
      evalWord5_invWord5, evalWord5_psiTwoWord, evalWord5_psiOneWord] using heval
  have hright_c : (burau5Z bigelowRightConj).mulVec cvec =
      (LaurentPolynomial.T 1 : LPoly) • cvec := by
    rw [hright_mat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc_eig,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP₂_inv, Matrix.one_mulVec]
  have hright_r : Matrix.vecMul rvec (burau5Z bigelowRightConj) =
      (LaurentPolynomial.T 1 : LPoly) • rvec := by
    rw [hright_mat, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hr_eig, Matrix.smul_vecMul,
      Matrix.vecMul_vecMul, hP₂_inv, Matrix.vecMul_one]
  have hcomm : burau 5 u bigelowLeftConj * burau 5 u bigelowRightConj =
      burau 5 u bigelowRightConj * burau 5 u bigelowLeftConj := by
    apply Units.ext
    change burau5Z bigelowLeftConj * burau5Z bigelowRightConj =
      burau5Z bigelowRightConj * burau5Z bigelowLeftConj
    rw [hleft_mat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, hright_r, hright_c,
      Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
  rw [bigelowCore_def, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm,
    mul_inv_cancel_right, mul_inv_cancel]

/-- The universal Laurent unreduced Burau representation on five strands annihilates Bigelow's
braid `bigelowBraid`. -/
theorem burau_bigelowBraid_laurent :
    burau 5 (LaurentPolynomial.genericUnit ℤ) bigelowBraid = 1 := by
  rw [bigelowBraid_eq_conj_bigelowCore, map_mul, map_mul, map_inv, burau_bigelowCore_laurent,
    mul_one, mul_inv_cancel]

/-- Over every commutative ring $R$ and every unit $t \in R^\times$, the unreduced Burau
representation on five strands annihilates `bigelowBraid`. -/
@[simp]
theorem burau_bigelowBraid {R : Type*} [CommRing R] (t : Rˣ) :
    burau 5 t bigelowBraid = 1 := by
  let φ : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) t
  have hunit : Units.map φ.toMonoidHom (LaurentPolynomial.genericUnit ℤ) = t := by
    apply Units.ext; change φ (LaurentPolynomial.genericUnit ℤ : LaurentPolynomial ℤ) = (t : R)
    rw [LaurentPolynomial.genericUnit_val]; simp [φ, LaurentPolynomial.eval₂_T]
  have hmap := map_burau φ 5 (LaurentPolynomial.genericUnit ℤ) bigelowBraid
  rw [burau_bigelowBraid_laurent, map_one, hunit] at hmap
  exact hmap.symm

end BurauKernel

/-! ### 2. Strand-Embedding Injectivity and Unfaithfulness for $n \ge 5$ -/

section UnfaithfulnessFiveLe

private lemma castAdd_zero_eq_id (n : ℕ) :
    BraidGroup.castAdd (n := n) 0 = MonoidHom.id (BraidGroup (n + 1)) :=
  BraidGroup.hom_ext fun i ↦ by rw [BraidGroup.castAdd_sigma, MonoidHom.id_apply]; rfl

private lemma castAdd_succ_eq_comp (n m : ℕ) :
    BraidGroup.castAdd (n := n) (m + 1) =
      (BraidGroup.strandIncl (n := n + m)).comp (BraidGroup.castAdd (n := n) m) :=
  BraidGroup.hom_ext fun i ↦ by
    rw [BraidGroup.castAdd_sigma, MonoidHom.comp_apply, BraidGroup.castAdd_sigma,
      BraidGroup.strandIncl_sigma]; rfl

/-- Bottom-block strand embedding `BraidGroup.castAdd (n := n) m` is injective for all $n, m$. -/
theorem castAdd_injective (n m : ℕ) : Function.Injective (BraidGroup.castAdd (n := n) m) := by
  induction m with
  | zero => rw [castAdd_zero_eq_id]; exact Function.injective_id
  | succ m ih => rw [castAdd_succ_eq_comp]; exact BraidGroup.strandIncl_injective.comp ih

private lemma strandIncl_mem_pureSubgroup {m : ℕ} {b : BraidGroup (m + 1)}
    (hb : b ∈ BraidGroup.pureSubgroup (m + 1)) :
    BraidGroup.strandIncl b ∈ BraidGroup.pureSubgroup (m + 2) := by
  rw [BraidGroup.mem_pureSubgroup] at hb ⊢
  ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [BraidGroup.permHom_strandIncl_last]
  · simp [BraidGroup.permHom_strandIncl_castSucc, hb]

/-- Bottom-block strand embedding `BraidGroup.castAdd m` maps `BraidGroup.pureSubgroup (n + 1)`
into `BraidGroup.pureSubgroup (n + m + 1)`. -/
theorem castAdd_mem_pureSubgroup {n m : ℕ} {b : BraidGroup (n + 1)}
    (hb : b ∈ BraidGroup.pureSubgroup (n + 1)) :
    BraidGroup.castAdd m b ∈ BraidGroup.pureSubgroup (n + m + 1) := by
  induction m with
  | zero => rw [castAdd_zero_eq_id]; exact hb
  | succ m ih =>
    rw [castAdd_succ_eq_comp, MonoidHom.comp_apply]; exact strandIncl_mem_pureSubgroup ih

/-- Bottom-block strand embedding `BraidGroup.castAdd m` preserves membership in the kernel of the
unreduced Burau representation. -/
theorem burau_castAdd_eq_one_of_eq_one {n m : ℕ} {R : Type*} [CommRing R] {t : Rˣ}
    {b : BraidGroup (n + 1)} (hb : burau (n + 1) t b = 1) :
    burau (n + m + 1) t (BraidGroup.castAdd m b) = 1 := by
  apply Units.ext; ext i j; rw [Units.val_one, Matrix.one_apply]
  let e₁ : Fin (n + 1) → Fin (n + m + 1) := Fin.castLE (by omega)
  let e₂ : Fin m → Fin (n + m + 1) :=
    Fin.cast (Nat.add_right_comm n 1 m) ∘ Fin.natAdd (n + 1)
  have h11 := submatrix_burau_castAdd_castLE (R := R) t m b
  have h12 := submatrix_burau_castAdd_castLE_natAdd (R := R) t m b
  have h21 := submatrix_burau_castAdd_natAdd_castLE (R := R) t m b
  have h22 := submatrix_burau_castAdd_natAdd (R := R) t m b
  rw [hb, Units.val_one] at h11
  by_cases hi : (i : ℕ) < n + 1
  · let i' : Fin (n + 1) := ⟨i.val, hi⟩
    rw [show i = e₁ i' from Fin.ext rfl]
    by_cases hj : (j : ℕ) < n + 1
    · let j' : Fin (n + 1) := ⟨j.val, hj⟩
      rw [show j = e₁ j' from Fin.ext rfl]
      simpa [e₁, Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff] using
        congrArg (fun M : Matrix _ _ R ↦ M i' j') h11
    · let j' : Fin m := ⟨j.val - (n + 1), by omega⟩
      rw [show j = e₂ j' from Fin.ext (by simp [e₂, j']; omega),
        ite_eq_right (by simp [e₁, e₂, Fin.ext_iff]; omega)]
      simpa [e₁, e₂, Matrix.submatrix_apply] using congrArg (fun M : Matrix _ _ R ↦ M i' j') h12
  · let i' : Fin m := ⟨i.val - (n + 1), by omega⟩
    rw [show i = e₂ i' from Fin.ext (by simp [e₂, i']; omega)]
    by_cases hj : (j : ℕ) < n + 1
    · let j' : Fin (n + 1) := ⟨j.val, hj⟩
      rw [show j = e₁ j' from Fin.ext rfl, ite_eq_right (by simp [e₁, e₂, Fin.ext_iff]; omega)]
      simpa [e₁, e₂, Matrix.submatrix_apply] using congrArg (fun M : Matrix _ _ R ↦ M i' j') h21
    · let j' : Fin m := ⟨j.val - (n + 1), by omega⟩
      rw [show j = e₂ j' from Fin.ext (by simp [e₂, j']; omega)]
      have heq : (e₂ i' = e₂ j') ↔ i' = j' := by simp [e₂, Fin.ext_iff]
      simpa [e₂, Matrix.submatrix_apply, Matrix.one_apply, heq] using
        congrArg (fun M : Matrix _ _ R ↦ M i' j') h22

/-- For every $n \ge 5$, every commutative ring $R$, and every unit $t \in R^\times$, there exists
a nontrivial pure braid in the kernel of `burau n t`. -/
theorem exists_ne_one_mem_pureSubgroup_ker_burau {n : ℕ} (hn : 5 ≤ n)
    {R : Type*} [CommRing R] (t : Rˣ) :
    ∃ b ∈ BraidGroup.pureSubgroup n, b ≠ 1 ∧ burau n t b = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 4 + k + 1 := ⟨n - 5, by omega⟩
  refine ⟨BraidGroup.castAdd (n := 4) k bigelowBraid,
    castAdd_mem_pureSubgroup bigelowBraid_mem_pureSubgroup,
    fun h1 ↦ bigelowBraid_ne_one (castAdd_injective 4 k (h1.trans (map_one _).symm)),
    burau_castAdd_eq_one_of_eq_one (burau_bigelowBraid t)⟩

/-- **Bigelow's Unfaithfulness Theorem (Unreduced Burau)**: for every $n \ge 5$, every commutative
ring $R$, and every unit $t \in R^\times$, the unreduced Burau representation `burau n t` is not
injective. -/
theorem not_injective_burau_of_five_le {n : ℕ} (hn : 5 ≤ n) {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (burau n t) := fun hinj ↦ by
  obtain ⟨b, _, hne, hker⟩ := exists_ne_one_mem_pureSubgroup_ker_burau hn t
  exact hne (hinj (hker.trans (map_one (burau n t)).symm))

/-- **Bigelow's Unfaithfulness Theorem (Reduced Burau)**: for every $n \ge 5$, every commutative
ring $R$, and every unit $t \in R^\times$, the reduced Burau representation `reducedBurauCol n t`
is not injective. -/
theorem not_injective_reducedBurauCol_of_five_le {n : ℕ} (hn : 5 ≤ n)
    {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (reducedBurauCol n t) :=
  fun hinj ↦ not_injective_burau_of_five_le hn t
    (burau_injective_of_reducedBurauCol_injective hinj)

end UnfaithfulnessFiveLe

end KnotTheory
