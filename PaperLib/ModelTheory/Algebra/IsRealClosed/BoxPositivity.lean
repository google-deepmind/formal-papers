/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.IsRealClosed.OrderedRingDecidability
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Computability.RE

/-!
# Tarski Decidability of Uniform Linear-Combination Positivity on Rational Boxes

This module constructs an explicit, computably Gödel-encoded family of first-order sentences in
`FirstOrder.Language.ring.sum FirstOrder.Language.order` expressing that a finite family of
rational multivariate polynomial tuples admits a strictly positive real linear combination at every
point of a closed rational box `[p, q]ᵏ`. Combining this syntactic encoding with Tarski's
decidability theorem for `(ℝ, +, *, -, 0, 1, ≤)` (`OrderedRingDecidability.lean`) yields
computability of uniform box positivity over `ℝ` and directly implies computability of
`AddMonoidAlgebra.ExistPosOnBox` on finitely generated Laurent polynomial submodules over strictly
positive rational boxes, all under standard Lean axioms.

## Main declarations

- `FirstOrder.OrderedRing.existPosBoxSentence`: explicit ordered-ring sentence expressing uniform
  strict positivity of real linear combinations of rational polynomial tuples on `[p, q]ᵏ` after
  clearing denominators.
- `FirstOrder.OrderedRing.realize_existPosBoxSentence_iff`: semantic characterization of
  `ℝ ⊨ existPosBoxSentence k n G p q` in terms of `MvPolynomial.eval` and
  `MvPolynomial.ofMonomialList`.
- `FirstOrder.OrderedRing.computable_encodeSentence_existPosBoxSentence`: computability of the
  Gödel-code map `(k, n, G, p, q) ↦ encodeSentence (existPosBoxSentence k n G p q)`.
- `FirstOrder.OrderedRing.computablePred_existPosBoxReal`: decidability (`ComputablePred`) of
  uniform linear-combination positivity of rational polynomial tuples on `[p, q]ᵏ`.
- `FirstOrder.OrderedRing.computablePred_existPosOnBox_laurentSpanRealOfLists`: decidability
  (`ComputablePred`) of `0 < p ∧ p ≤ q ∧ ExistPosOnBox (laurentSpanRealOfLists k n G) p q`.
- `FirstOrder.OrderedRing.existPosBoxReal_witness_pos`,
  `FirstOrder.OrderedRing.existPosBoxReal_witness_neg`: non-degenerate positive (`k = 2, n = 2` on
  `[1/2, 2]²`) and negative (`k = 1, n = 2` on `[-1, 1]`) witnesses under standard Lean axioms.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring
open scoped BigOperators

/-! ### 1. Denominator Clearing for Monomial-List Encodings -/

private def polyDen (l : List (List ℕ × ℚ)) : ℕ :=
  l.foldr (fun p acc ↦ p.2.den * acc) 1

private def tupleDen (t : List (List (List ℕ × ℚ))) : ℕ :=
  t.foldr (fun l acc ↦ polyDen l * acc) 1

private def genDen (G : List (List (List (List ℕ × ℚ)))) : ℕ :=
  G.foldr (fun t acc ↦ tupleDen t * acc) 1

private lemma polyDen_pos (l : List (List ℕ × ℚ)) : 0 < polyDen l := by
  induction l with
  | nil => simp [polyDen]
  | cons p l ih => exact Nat.mul_pos p.2.pos ih

private lemma tupleDen_pos (t : List (List (List ℕ × ℚ))) : 0 < tupleDen t := by
  induction t with
  | nil => simp [tupleDen]
  | cons l t ih => exact Nat.mul_pos (polyDen_pos l) ih

private lemma genDen_pos (G : List (List (List (List ℕ × ℚ)))) : 0 < genDen G := by
  induction G with
  | nil => simp [genDen]
  | cons t G ih => exact Nat.mul_pos (tupleDen_pos t) ih

private lemma dvd_foldr_mul {α : Type*} (f : α → ℕ) {l : List α} {a : α} (ha : a ∈ l) :
    f a ∣ l.foldr (fun x acc ↦ f x * acc) 1 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hmem) _

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma list_getD_eq_default {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma dvd_genDen_of_mem_getD (G : List (List (List (List ℕ × ℚ)))) (j i : ℕ)
    {p : List ℕ × ℚ} (hp : p ∈ (G.getD j []).getD i []) :
    p.2.den ∣ genDen G := by
  by_cases hj : j < G.length
  · rw [list_getD_eq_getElem G [] hj] at hp
    by_cases hi : i < G[j].length
    · rw [list_getD_eq_getElem G[j] [] hi] at hp
      exact (dvd_foldr_mul (fun q : List ℕ × ℚ ↦ q.2.den) hp).trans
        ((dvd_foldr_mul polyDen (List.getElem_mem hi)).trans
          (dvd_foldr_mul tupleDen (List.getElem_mem hj)))
    · rw [list_getD_eq_default G[j] [] (Nat.le_of_not_lt hi)] at hp
      cases hp
  · rw [list_getD_eq_default G [] (Nat.le_of_not_lt hj)] at hp
    simp at hp

private lemma rat_mul_den_div_cast {R : Type*} [Field R] [CharZero R]
    {D : ℕ} {c : ℚ} (hdvd : c.den ∣ D) :
    ((c.num * ((D / c.den : ℕ) : ℤ) : ℤ) : R) = (D : R) * (c : R) := by
  have hden_ne : (c.den : R) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hmul : (c.den : R) * ((D / c.den : ℕ) : R) = (D : R) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, ← hmul]
  field_simp [hden_ne]

/-! ### 2. Scope-Uniform Ordered-Ring Term and Bounded-Formula Constructors -/

private abbrev boxInlLHom : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl

private abbrev boxInrLHom : Language.order →ᴸ Language.ring.sum Language.order := LHom.sumInr

private def boxZeroTerm {m : ℕ} :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin m) :=
  Term.func (boxInlLHom.onFunction FirstOrder.Ring.zeroFunc) ![]

private def boxOneTerm {m : ℕ} :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin m) :=
  Term.func (boxInlLHom.onFunction FirstOrder.Ring.oneFunc) ![]

private def boxNegTerm {m : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin m) :=
  Term.func (boxInlLHom.onFunction FirstOrder.Ring.negFunc) ![t]

private def boxAddTerm {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin m) :=
  Term.func (boxInlLHom.onFunction FirstOrder.Ring.addFunc) ![t₁, t₂]

private def boxMulTerm {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin m) :=
  Term.func (boxInlLHom.onFunction FirstOrder.Ring.mulFunc) ![t₁, t₂]

private def boxPowTerm {m : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    ℕ → (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)
  | 0 => boxOneTerm
  | d + 1 => boxMulTerm (boxPowTerm t d) t

private def boxNatTerm {m : ℕ} :
    ℕ → (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)
  | 0 => boxZeroTerm
  | n + 1 => boxAddTerm (boxNatTerm n) boxOneTerm

private def boxIntTerm {m : ℕ} (z : ℤ) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin m) :=
  match z with
  | Int.ofNat n => boxNatTerm n
  | Int.negSucc n => boxNegTerm (boxNatTerm (n + 1))

private def boxLeFormula {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (Language.ring.sum Language.order).BoundedFormula Empty m :=
  BoundedFormula.rel (boxInrLHom.onRelation (leSymb : Language.order.Relations 2)) ![t₁, t₂]

private def boxLtFormula {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (Language.ring.sum Language.order).BoundedFormula Empty m :=
  boxLeFormula t₁ t₂ ⊓ (boxLeFormula t₂ t₁).not

section RealizeBoxSyntax

variable {R : Type*} [CommRing R] [CompatibleRing R] [Language.order.Structure R]
  {m : ℕ} (xs : Fin m → R)

private lemma realize_boxZeroTerm :
    (boxZeroTerm (m := m)).realize (Sum.elim Empty.elim xs) = (0 : R) := by
  rw [boxZeroTerm, Term.realize_func]
  dsimp only [boxInlLHom]
  have hvec : (fun i : Fin 0 ↦ Term.realize (Sum.elim Empty.elim xs)
      ((![] : Fin 0 → (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) i)) = ![] :=
    funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]; exact CompatibleRing.funMap_zero _

private lemma realize_boxOneTerm :
    (boxOneTerm (m := m)).realize (Sum.elim Empty.elim xs) = (1 : R) := by
  rw [boxOneTerm, Term.realize_func]
  dsimp only [boxInlLHom]
  have hvec : (fun i : Fin 0 ↦ Term.realize (Sum.elim Empty.elim xs)
      ((![] : Fin 0 → (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) i)) = ![] :=
    funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]; exact CompatibleRing.funMap_one _

private lemma realize_boxNegTerm (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (boxNegTerm t).realize (Sum.elim Empty.elim xs) = -(t.realize (Sum.elim Empty.elim xs)) := by
  rw [boxNegTerm, Term.realize_func]
  dsimp only [boxInlLHom]
  have hvec : (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (![t] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t] := by ext i; fin_cases i; rfl
  rw [hvec, LHom.map_onFunction]; exact CompatibleRing.funMap_neg _

private lemma realize_boxAddTerm
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (boxAddTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) + t₂.realize (Sum.elim Empty.elim xs) := by
  rw [boxAddTerm, Term.realize_func]
  dsimp only [boxInlLHom]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁, Term.realize (Sum.elim Empty.elim xs) t₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]; exact CompatibleRing.funMap_add _

private lemma realize_boxMulTerm
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (boxMulTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) * t₂.realize (Sum.elim Empty.elim xs) := by
  rw [boxMulTerm, Term.realize_func]
  dsimp only [boxInlLHom]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁, Term.realize (Sum.elim Empty.elim xs) t₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]; exact CompatibleRing.funMap_mul _

private lemma realize_boxPowTerm
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) (d : ℕ) :
    (boxPowTerm t d).realize (Sum.elim Empty.elim xs) =
      (t.realize (Sum.elim Empty.elim xs)) ^ d := by
  induction d with
  | zero => simp [boxPowTerm, realize_boxOneTerm]
  | succ d ih => simp [boxPowTerm, realize_boxMulTerm, pow_succ, ih]

private lemma realize_boxNatTerm (n : ℕ) :
    (boxNatTerm (m := m) n).realize (Sum.elim Empty.elim xs) = (n : R) := by
  induction n with
  | zero => simp [boxNatTerm, realize_boxZeroTerm]
  | succ n ih => simp [boxNatTerm, realize_boxAddTerm, realize_boxOneTerm, ih]

private lemma realize_boxIntTerm (z : ℤ) :
    (boxIntTerm (m := m) z).realize (Sum.elim Empty.elim xs) = (z : R) := by
  cases z with
  | ofNat n => simp [boxIntTerm, realize_boxNatTerm]
  | negSucc n => simp [boxIntTerm, realize_boxNegTerm, realize_boxNatTerm, Int.cast_negSucc]

end RealizeBoxSyntax

private lemma realize_boxLeFormula {R : Type*} [CommRing R] [LE R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    {m : ℕ} (xs : Fin m → R)
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (boxLeFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs) := by
  rw [boxLeFormula]
  dsimp only [BoundedFormula.Realize]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁, Term.realize (Sum.elim Empty.elim xs) t₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, show boxInrLHom.onRelation (leSymb : Language.order.Relations 2) =
    (leSymb : (Language.ring.sum Language.order).Relations 2) from rfl]
  exact relMap_leSymb (L := Language.ring.sum Language.order) (M := R) _

private lemma realize_boxLtFormula {R : Type*} [CommRing R] [LinearOrder R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    {m : ℕ} (xs : Fin m → R)
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    (boxLtFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) < t₂.realize (Sum.elim Empty.elim xs) := by
  simp only [boxLtFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_boxLeFormula, lt_iff_le_not_ge]

/-! ### 3. Construction and Realization of `existPosBoxSentence` -/

private def monomialProdTerm {m : ℕ} (e : List ℕ) :
    ∀ (j : ℕ) (_hj : j ≤ m), (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)
  | 0, _ => boxOneTerm
  | j + 1, hj =>
    boxMulTerm (monomialProdTerm e j (Nat.le_of_succ_le hj))
      (boxPowTerm (orderedRingVarTerm ⟨j, hj⟩) (e.getD j 0))

private def scaledPolyTerm {m : ℕ} (k : ℕ) (hk : k ≤ m) (D : ℕ) :
    List (List ℕ × ℚ) → (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)
  | [] => boxZeroTerm
  | p :: l =>
    boxAddTerm
      (boxMulTerm (boxIntTerm (p.2.num * ((D / p.2.den : ℕ) : ℤ)))
        (monomialProdTerm p.1 k hk))
      (scaledPolyTerm k hk D l)

private def linCombTerm (k D i : ℕ) (G : List (List (List (List ℕ × ℚ)))) :
    ∀ (j : ℕ) (_hj : j ≤ G.length),
      (Language.ring.sum Language.order).Term (Empty ⊕ Fin (k + G.length))
  | 0, _ => boxZeroTerm
  | j + 1, hj =>
    boxAddTerm (linCombTerm k D i G j (Nat.le_of_succ_le hj))
      (boxMulTerm (orderedRingVarTerm ⟨k + j, by omega⟩)
        (scaledPolyTerm k (Nat.le_add_right k G.length) D ((G.getD j []).getD i [])))

private def posCoordsFormula (k D : ℕ) (G : List (List (List (List ℕ × ℚ)))) :
    ℕ → (Language.ring.sum Language.order).BoundedFormula Empty (k + G.length)
  | 0 => ⊤
  | i + 1 =>
    posCoordsFormula k D G i ⊓
      boxLtFormula boxZeroTerm (linCombTerm k D i G G.length le_rfl)

private def iterEx {k : ℕ} :
    ∀ m : ℕ, (Language.ring.sum Language.order).BoundedFormula Empty (k + m) →
      (Language.ring.sum Language.order).BoundedFormula Empty k
  | 0, φ => φ
  | m + 1, φ => iterEx m φ.ex

private def boxBoundsFormula (k : ℕ) (p q : ℚ) :
    ∀ (j : ℕ) (_hj : j ≤ k), (Language.ring.sum Language.order).BoundedFormula Empty k
  | 0, _ => ⊤
  | j + 1, hj =>
    boxBoundsFormula k p q j (Nat.le_of_succ_le hj) ⊓
      (boxLeFormula (boxIntTerm p.num)
          (boxMulTerm (boxIntTerm (p.den : ℤ)) (orderedRingVarTerm ⟨j, hj⟩)) ⊓
        boxLeFormula
          (boxMulTerm (boxIntTerm (q.den : ℤ)) (orderedRingVarTerm ⟨j, hj⟩))
          (boxIntTerm q.num))

/-- The ordered-ring sentence expressing that at every point `a ∈ [p, q]ᵏ`, there exists a real
linear combination of the rational polynomial tuples in `G` whose `n` coordinates are all strictly
positive (after clearing denominators by `genDen G`). -/
def existPosBoxSentence (k n : ℕ) (G : List (List (List (List ℕ × ℚ)))) (p q : ℚ) :
    (Language.ring.sum Language.order).Sentence :=
  ((boxBoundsFormula k p q k le_rfl).imp
    (iterEx G.length (posCoordsFormula k (genDen G) G n))).alls

private lemma eval_map_ofMonomialList {R : Type*} [Field R] [Algebra ℚ R]
    (k : ℕ) (a : Fin k → R) (l : List (List ℕ × ℚ)) :
    MvPolynomial.eval a (MvPolynomial.map (algebraMap ℚ R) (MvPolynomial.ofMonomialList k l)) =
      (l.map fun p ↦ (p.2 : R) * ∏ t : Fin k, a t ^ (p.1.getD t.val 0)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [MvPolynomial.ofMonomialList_cons, map_add, List.map_cons, List.sum_cons, ih,
      MvPolynomial.map_monomial, MvPolynomial.eval_monomial, eq_ratCast,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl

private lemma fin_append_left_val {α : Type*} {k m : ℕ} (a : Fin k → α) (r : Fin m → α)
    (t : Fin k) (ht : t.val < k + m) : Fin.append a r ⟨t.val, ht⟩ = a t :=
  Fin.append_left a r t

private lemma fin_append_right_val {α : Type*} {k m : ℕ} (a : Fin k → α) (r : Fin m → α)
    (j : Fin m) (hj : k + j.val < k + m) : Fin.append a r ⟨k + j.val, hj⟩ = r j :=
  Fin.append_right a r j

private lemma rat_le_iff {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℚ) (x : R) :
    (p.num : R) ≤ (p.den : R) * x ↔ (p : R) ≤ x := by
  rw [Rat.cast_def, div_le_iff₀' (Nat.cast_pos.mpr p.pos)]

private lemma le_rat_iff {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (q : ℚ) (x : R) :
    (q.den : R) * x ≤ (q.num : R) ↔ x ≤ (q : R) := by
  rw [Rat.cast_def, le_div_iff₀' (Nat.cast_pos.mpr q.pos)]

section RealizeBoxTerms

variable {R : Type*} [Field R] [CharZero R] [Algebra ℚ R]
  [CompatibleRing R] [Language.order.Structure R]

omit [CharZero R] [Algebra ℚ R] in
private lemma realize_monomialProdTerm {m : ℕ} (xs : Fin m → R) (e : List ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m),
      (monomialProdTerm e j hj).realize (Sum.elim Empty.elim xs) =
        ∏ l : Fin j, xs ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ ^ (e.getD l.val 0)
  | 0, _ => by simp [monomialProdTerm, realize_boxOneTerm]
  | j + 1, hj => by
    simp only [monomialProdTerm, realize_boxMulTerm, realize_boxPowTerm, realize_orderedRingVarTerm,
      Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [realize_monomialProdTerm xs e j (Nat.le_of_succ_le hj)]

private lemma realize_scaledPolyTerm {m : ℕ} (k : ℕ) (hk : k ≤ m) (xs : Fin m → R) (D : ℕ)
    (l : List (List ℕ × ℚ)) (hdvd : ∀ p ∈ l, p.2.den ∣ D) :
    (scaledPolyTerm k hk D l).realize (Sum.elim Empty.elim xs) =
      (D : R) * MvPolynomial.eval (fun t : Fin k ↦ xs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)
        (MvPolynomial.map (algebraMap ℚ R) (MvPolynomial.ofMonomialList k l)) := by
  induction l with
  | nil => simp [scaledPolyTerm, realize_boxZeroTerm]
  | cons p l ih =>
    have hp : p.2.den ∣ D := hdvd p (List.mem_cons_self ..)
    have hl : ∀ q ∈ l, q.2.den ∣ D := fun q hq ↦ hdvd q (List.mem_cons_of_mem p hq)
    simp only [scaledPolyTerm, realize_boxAddTerm, realize_boxMulTerm, realize_boxIntTerm,
      realize_monomialProdTerm, ih hl, eval_map_ofMonomialList, List.map_cons, List.sum_cons]
    rw [rat_mul_den_div_cast hp]
    ring

private lemma realize_linCombTerm (k i : ℕ) (G : List (List (List (List ℕ × ℚ))))
    (a : Fin k → R) (r : Fin G.length → R) :
    ∀ (j : ℕ) (hj : j ≤ G.length),
      (linCombTerm k (genDen G) i G j hj).realize (Sum.elim Empty.elim (Fin.append a r)) =
        (genDen G : R) * ∑ u : Fin j,
          r ⟨u.val, lt_of_lt_of_le u.isLt hj⟩ *
            MvPolynomial.eval a
              (MvPolynomial.map (algebraMap ℚ R)
                (MvPolynomial.ofMonomialList k ((G.getD u.val []).getD i [])))
  | 0, _ => by simp [linCombTerm, realize_boxZeroTerm]
  | j + 1, hj => by
    simp only [linCombTerm, realize_boxAddTerm, realize_boxMulTerm, realize_orderedRingVarTerm]
    rw [realize_linCombTerm k i G a r j (Nat.le_of_succ_le hj),
      realize_scaledPolyTerm k (Nat.le_add_right k G.length) (Fin.append a r) (genDen G)
        ((G.getD j []).getD i []) (fun p hp ↦ dvd_genDen_of_mem_getD G j i hp)]
    have ha_eq : (fun t : Fin k ↦ Fin.append a r
        ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_add_right k G.length)⟩) = a :=
      funext fun t ↦ fin_append_left_val a r t _
    have hr_eq : Fin.append a r ⟨k + j, by omega⟩ = r ⟨j, hj⟩ :=
      fin_append_right_val a r ⟨j, hj⟩ (by omega)
    rw [ha_eq, hr_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

end RealizeBoxTerms

section RealizeBoxFormulas

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra ℚ R]
  [CompatibleRing R] [Language.order.Structure R]
  [(Language.ring.sum Language.order).OrderedStructure R]

private lemma realize_posCoordsFormula (k : ℕ) (G : List (List (List (List ℕ × ℚ))))
    (a : Fin k → R) (r : Fin G.length → R) (n : ℕ) :
    (posCoordsFormula k (genDen G) G n).Realize Empty.elim (Fin.append a r) ↔
      ∀ i : Fin n,
        0 < ∑ j : Fin G.length,
          r j * MvPolynomial.eval a
            (MvPolynomial.map (algebraMap ℚ R)
              (MvPolynomial.ofMonomialList k ((G[j]).getD i []))) := by
  have hDpos : (0 : R) < (genDen G : R) := Nat.cast_pos.mpr (genDen_pos G)
  induction n with
  | zero => simp [posCoordsFormula]
  | succ n ih =>
    simp only [posCoordsFormula, BoundedFormula.realize_inf, realize_boxLtFormula,
      realize_boxZeroTerm, realize_linCombTerm, ih, mul_pos_iff_of_pos_left hDpos]
    have hget :
        (∑ j : Fin G.length, r j * MvPolynomial.eval a
          (MvPolynomial.map (algebraMap ℚ R)
            (MvPolynomial.ofMonomialList k ((G.getD j.val []).getD n [])))) =
        (∑ j : Fin G.length, r j * MvPolynomial.eval a
          (MvPolynomial.map (algebraMap ℚ R)
            (MvPolynomial.ofMonomialList k ((G[j]).getD n [])))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [list_getD_eq_getElem G [] j.isLt]; rfl
    rw [hget, Fin.forall_fin_succ']
    rfl

omit [Algebra ℚ R] in
private lemma realize_boxBoundsFormula (k : ℕ) (p q : ℚ) (a : Fin k → R) :
    ∀ (j : ℕ) (hj : j ≤ k),
      (boxBoundsFormula k p q j hj).Realize Empty.elim a ↔
        ∀ l : Fin j, (p : R) ≤ a ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ ∧
          a ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ ≤ (q : R)
  | 0, _ => by simp [boxBoundsFormula]
  | j + 1, hj => by
    simp only [boxBoundsFormula, BoundedFormula.realize_inf, realize_boxLeFormula,
      realize_boxIntTerm, realize_boxMulTerm, realize_orderedRingVarTerm, Int.cast_natCast,
      rat_le_iff, le_rat_iff]
    rw [realize_boxBoundsFormula k p q a j (Nat.le_of_succ_le hj), Fin.forall_fin_succ']
    rfl

end RealizeBoxFormulas

private lemma fin_snoc_append {α : Type*} {k m : ℕ} (a : Fin k → α) (r : Fin m → α) (x : α) :
    Fin.snoc (Fin.append a r) x = Fin.append a (Fin.snoc r x) := by
  ext i
  refine Fin.lastCases ?_ (fun u ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (k.add m) = Fin.natAdd k (Fin.last m) := by ext; simp [Nat.add_eq]
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun l ↦ ?_) (fun j ↦ ?_) u
    · rw [Fin.append_left]
      have hcast : Fin.castSucc (Fin.castAdd m l) = Fin.castAdd (m + 1) l := rfl
      rw [hcast, Fin.append_left]
    · rw [Fin.append_right]
      have hcast : Fin.castSucc (Fin.natAdd k j) = Fin.natAdd k j.castSucc := by ext; simp
      rw [hcast, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_iterEx {R : Type*} [(Language.ring.sum Language.order).Structure R]
    {k : ℕ} :
    ∀ {m : ℕ} (φ : (Language.ring.sum Language.order).BoundedFormula Empty (k + m))
      (a : Fin k → R),
      (iterEx m φ).Realize Empty.elim a ↔
        ∃ r : Fin m → R, φ.Realize Empty.elim (Fin.append a r)
  | 0, φ, a => by
    simp only [iterEx]
    constructor
    · intro h; refine ⟨Fin.elim0, ?_⟩
      convert h using 1; ext i; exact Fin.append_left a Fin.elim0 i
    · rintro ⟨r, h⟩
      convert h using 1; ext i; exact (Fin.append_left a r i).symm
  | m + 1, φ, a => by
    rw [iterEx, realize_iterEx φ.ex a]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨r, x, hx⟩; exact ⟨Fin.snoc r x, by rwa [← fin_snoc_append]⟩
    · rintro ⟨r, hr⟩
      exact ⟨Fin.init r, r (Fin.last m), by rwa [fin_snoc_append, Fin.snoc_init_self]⟩

private lemma realize_alls_iff {L : Language} {M : Type*} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      M ⊨ φ.alls ↔ ∀ a : Fin k → M, φ.Realize Empty.elim a
  | 0, φ => by
    simp only [BoundedFormula.alls, Sentence.Realize, Formula.Realize]
    constructor
    · intro h a
      rw [Subsingleton.elim a default, Subsingleton.elim (Empty.elim : Empty → M) default]
      exact h
    · intro h
      rw [Subsingleton.elim (default : Empty → M) Empty.elim]
      exact h default
  | k + 1, φ => by
    rw [BoundedFormula.alls, realize_alls_iff φ.all]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h a; simpa [Fin.snoc_init_self] using h (Fin.init a) (a (Fin.last k))
    · intro h a x; exact h (Fin.snoc a x)

/-- Realization of `existPosBoxSentence k n G p q` in `(ℝ, +, *, -, 0, 1, ≤)` is equivalent to
uniform linear-combination positivity of the rational polynomial tuples in `G` on `[p, q]ᵏ`. -/
theorem realize_existPosBoxSentence_iff (k n : ℕ) (G : List (List (List (List ℕ × ℚ))))
    (p q : ℚ) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ℝ ⊨ existPosBoxSentence k n G p q ↔
      ∀ a : Fin k → ℝ, (∀ l : Fin k, (p : ℝ) ≤ a l ∧ a l ≤ (q : ℝ)) →
        ∃ r : Fin G.length → ℝ, ∀ i : Fin n,
          0 < ∑ j : Fin G.length,
            r j * MvPolynomial.eval a
              (MvPolynomial.map (algebraMap ℚ ℝ)
                (MvPolynomial.ofMonomialList k ((G[j]).getD i []))) := by
  intro _ _
  have _ : (Language.ring.sum Language.order).OrderedStructure ℝ := ⟨fun _ ↦ Iff.rfl⟩
  rw [existPosBoxSentence, realize_alls_iff]
  refine forall_congr' fun a ↦ ?_
  rw [BoundedFormula.realize_imp, realize_boxBoundsFormula k p q a k le_rfl,
    realize_iterEx (posCoordsFormula k (genDen G) G n) a]
  exact imp_congr Iff.rfl (exists_congr fun r ↦ realize_posCoordsFormula k G a r n)

/-! ### 4. Computability of Gödel-Encoding `existPosBoxSentence` -/

private def boxVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)

private def boxZeroCode : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (boxInlLHom.onFunction FirstOrder.Ring.zeroFunc))
    (Encodable.encode ([] : List ℕ))

private def boxOneCode : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (boxInlLHom.onFunction FirstOrder.Ring.oneFunc))
    (Encodable.encode ([] : List ℕ))

private def boxNegCode (c : ℕ) : ℕ :=
  funcCode 1 (ComputableLanguage.encodeFunc (boxInlLHom.onFunction FirstOrder.Ring.negFunc))
    (Encodable.encode [c])

private def boxAddCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (boxInlLHom.onFunction FirstOrder.Ring.addFunc))
    (Encodable.encode [c₁, c₂])

private def boxMulCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (boxInlLHom.onFunction FirstOrder.Ring.mulFunc))
    (Encodable.encode [c₁, c₂])

private def boxLeCode (c₁ c₂ : ℕ) : ℕ :=
  relCode 2
    (ComputableLanguage.encodeRel (boxInrLHom.onRelation (leSymb : Language.order.Relations 2)))
    (Encodable.encode [c₁, c₂])

private def boxLtCode (c₁ c₂ : ℕ) : ℕ :=
  andCode (boxLeCode c₁ c₂) (negCode (boxLeCode c₂ c₁))

private def boxPowCode (c : ℕ) : ℕ → ℕ
  | 0 => boxOneCode
  | d + 1 => boxMulCode (boxPowCode c d) c

private def boxNatCode : ℕ → ℕ
  | 0 => boxZeroCode
  | n + 1 => boxAddCode (boxNatCode n) boxOneCode

private def boxIntCode (z : ℤ) : ℕ :=
  match z with
  | Int.ofNat n => boxNatCode n
  | Int.negSucc n => boxNegCode (boxNatCode (n + 1))

private def monomialProdCode (e : List ℕ) : ℕ → ℕ
  | 0 => boxOneCode
  | j + 1 => boxMulCode (monomialProdCode e j) (boxPowCode (boxVarCode j) (e.getD j 0))

private def scaledPolyCode (k D : ℕ) (l : List (List ℕ × ℚ)) : ℕ :=
  (l.map fun p ↦
    boxMulCode (boxIntCode (p.2.num * ((D / p.2.den : ℕ) : ℤ)))
      (monomialProdCode p.1 k)).foldr boxAddCode boxZeroCode

private def linCombCode (k D i : ℕ) (G : List (List (List (List ℕ × ℚ)))) (j : ℕ) : ℕ :=
  ((List.range j).map fun u ↦
    boxMulCode (boxVarCode (k + u))
      (scaledPolyCode k D ((G.getD u []).getD i []))).foldl boxAddCode boxZeroCode

private def posCoordsCode (k D : ℕ) (G : List (List (List (List ℕ × ℚ)))) (n : ℕ) : ℕ :=
  ((List.range n).map fun i ↦
    boxLtCode boxZeroCode (linCombCode k D i G G.length)).foldl andCode topCode

private def boxBoundsCode (p q : ℚ) (j : ℕ) : ℕ :=
  ((List.range j).map fun u ↦
    andCode
      (boxLeCode (boxIntCode p.num) (boxMulCode (boxIntCode (p.den : ℤ)) (boxVarCode u)))
      (boxLeCode (boxMulCode (boxIntCode (q.den : ℤ)) (boxVarCode u))
        (boxIntCode q.num))).foldl andCode topCode

private lemma encodeTerm_boxZeroTerm {m : ℕ} :
    encodeTerm (boxZeroTerm (m := m)) = boxZeroCode := by
  rw [boxZeroTerm, encodeTerm_func, List.ofFn_zero, boxZeroCode]

private lemma encodeTerm_boxOneTerm {m : ℕ} :
    encodeTerm (boxOneTerm (m := m)) = boxOneCode := by
  rw [boxOneTerm, encodeTerm_func, List.ofFn_zero, boxOneCode]

private lemma encodeTerm_boxNegTerm {m : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    encodeTerm (boxNegTerm t) = boxNegCode (encodeTerm t) := by
  rw [boxNegTerm, encodeTerm_func, boxNegCode]; simp

private lemma encodeTerm_boxAddTerm {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    encodeTerm (boxAddTerm t₁ t₂) = boxAddCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [boxAddTerm, encodeTerm_func, boxAddCode]; simp

private lemma encodeTerm_boxMulTerm {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    encodeTerm (boxMulTerm t₁ t₂) = boxMulCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [boxMulTerm, encodeTerm_func, boxMulCode]; simp

private lemma encodeBoundedFormula_boxLeFormula {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    encodeBoundedFormula (boxLeFormula t₁ t₂) = boxLeCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [boxLeFormula, encodeBoundedFormula_rel, boxLeCode]; simp

private lemma encodeBoundedFormula_boxLtFormula {m : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) :
    encodeBoundedFormula (boxLtFormula t₁ t₂) = boxLtCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [boxLtFormula, encodeBoundedFormula_inf, encodeBoundedFormula_not,
    encodeBoundedFormula_boxLeFormula, encodeBoundedFormula_boxLeFormula, boxLtCode]

private lemma encodeTerm_boxPowTerm {m : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin m)) (d : ℕ) :
    encodeTerm (boxPowTerm t d) = boxPowCode (encodeTerm t) d := by
  induction d with
  | zero => exact encodeTerm_boxOneTerm
  | succ d ih => simp [boxPowTerm, boxPowCode, encodeTerm_boxMulTerm, ih]

private lemma encodeTerm_boxNatTerm {m : ℕ} (n : ℕ) :
    encodeTerm (boxNatTerm (m := m) n) = boxNatCode n := by
  induction n with
  | zero => exact encodeTerm_boxZeroTerm
  | succ n ih => simp [boxNatTerm, boxNatCode, encodeTerm_boxAddTerm, encodeTerm_boxOneTerm, ih]

private lemma encodeTerm_boxIntTerm {m : ℕ} (z : ℤ) :
    encodeTerm (boxIntTerm (m := m) z) = boxIntCode z := by
  cases z with
  | ofNat n => exact encodeTerm_boxNatTerm n
  | negSucc n => simp [boxIntTerm, boxIntCode, encodeTerm_boxNegTerm, encodeTerm_boxNatTerm]

private lemma encodeTerm_monomialProdTerm {m : ℕ} (e : List ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m), encodeTerm (monomialProdTerm e j hj) = monomialProdCode e j
  | 0, _ => encodeTerm_boxOneTerm
  | j + 1, hj => by
    rw [monomialProdTerm, encodeTerm_boxMulTerm, encodeTerm_monomialProdTerm e j _,
      encodeTerm_boxPowTerm, encodeTerm_orderedRingVarTerm_eq]
    rfl

private lemma encodeTerm_scaledPolyTerm {m : ℕ} (k : ℕ) (hk : k ≤ m) (D : ℕ)
    (l : List (List ℕ × ℚ)) :
    encodeTerm (scaledPolyTerm k hk D l) = scaledPolyCode k D l := by
  induction l with
  | nil => exact encodeTerm_boxZeroTerm
  | cons p l ih =>
    simp only [scaledPolyTerm, scaledPolyCode, List.map_cons, List.foldr_cons,
      encodeTerm_boxAddTerm, encodeTerm_boxMulTerm, encodeTerm_boxIntTerm,
      encodeTerm_monomialProdTerm, ih]

private lemma encodeTerm_linCombTerm (k D i : ℕ) (G : List (List (List (List ℕ × ℚ)))) :
    ∀ (j : ℕ) (hj : j ≤ G.length),
      encodeTerm (linCombTerm k D i G j hj) = linCombCode k D i G j
  | 0, _ => encodeTerm_boxZeroTerm
  | j + 1, hj => by
    rw [linCombTerm, encodeTerm_boxAddTerm, encodeTerm_linCombTerm k D i G j _,
      encodeTerm_boxMulTerm, encodeTerm_orderedRingVarTerm_eq, encodeTerm_scaledPolyTerm]
    simp [linCombCode, List.range_succ, List.map_append, List.foldl_append, boxVarCode]

private lemma encodeBoundedFormula_posCoordsFormula (k D : ℕ)
    (G : List (List (List (List ℕ × ℚ)))) :
    ∀ n : ℕ, encodeBoundedFormula (posCoordsFormula k D G n) = posCoordsCode k D G n
  | 0 => encodeBoundedFormula_top
  | n + 1 => by
    rw [posCoordsFormula, encodeBoundedFormula_inf,
      encodeBoundedFormula_posCoordsFormula k D G n, encodeBoundedFormula_boxLtFormula,
      encodeTerm_boxZeroTerm, encodeTerm_linCombTerm]
    simp [posCoordsCode, List.range_succ, List.map_append, List.foldl_append]

private lemma encodeBoundedFormula_boxBoundsFormula (k : ℕ) (p q : ℚ) :
    ∀ (j : ℕ) (hj : j ≤ k),
      encodeBoundedFormula (boxBoundsFormula k p q j hj) = boxBoundsCode p q j
  | 0, _ => encodeBoundedFormula_top
  | j + 1, hj => by
    simp only [boxBoundsFormula, encodeBoundedFormula_inf,
      encodeBoundedFormula_boxBoundsFormula k p q j _, encodeBoundedFormula_boxLeFormula,
      encodeTerm_boxIntTerm, encodeTerm_boxMulTerm, encodeTerm_orderedRingVarTerm_eq]
    simp [boxBoundsCode, List.range_succ, List.map_append, List.foldl_append, boxVarCode]

private lemma encodeBoundedFormula_iterEx {k : ℕ} :
    ∀ {m : ℕ} (φ : (Language.ring.sum Language.order).BoundedFormula Empty (k + m)),
      encodeBoundedFormula (iterEx m φ) = exCode^[m] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | m + 1, φ => by
    rw [iterEx, encodeBoundedFormula_iterEx φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeBoundedFormula_alls_iter {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      encodeBoundedFormula φ.alls = allCode^[k] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | k + 1, φ => by
    rw [BoundedFormula.alls, encodeBoundedFormula_alls_iter φ.all, encodeBoundedFormula_all,
      Function.iterate_succ_apply]

private lemma primrec_boxVarCode : Primrec boxVarCode :=
  primrec_varCode.comp Primrec.nat_double_succ

private lemma primrec_boxNegCode : Primrec boxNegCode :=
  primrec_funcCode.comp
    ((Primrec.const (1, ComputableLanguage.encodeFunc
        (boxInlLHom.onFunction FirstOrder.Ring.negFunc))).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

private lemma primrec₂_boxAddCode : Primrec₂ boxAddCode :=
  (primrec_funcCode.comp
    ((Primrec.const (2, ComputableLanguage.encodeFunc
        (boxInlLHom.onFunction FirstOrder.Ring.addFunc))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_boxMulCode : Primrec₂ boxMulCode :=
  (primrec_funcCode.comp
    ((Primrec.const (2, ComputableLanguage.encodeFunc
        (boxInlLHom.onFunction FirstOrder.Ring.mulFunc))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_boxLeCode : Primrec₂ boxLeCode :=
  (primrec_relCode.comp
    ((Primrec.const (2, ComputableLanguage.encodeRel
        (boxInrLHom.onRelation (leSymb : Language.order.Relations 2)))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_boxLtCode : Primrec₂ boxLtCode :=
  primrec₂_andCode.comp primrec₂_boxLeCode
    (primrec_negCode.comp (primrec₂_boxLeCode.comp Primrec.snd Primrec.fst))

private lemma primrec₂_boxPowCode : Primrec₂ boxPowCode := by
  have hrec : Primrec₂ fun (c d : ℕ) ↦
      d.rec (motive := fun _ ↦ ℕ) boxOneCode (fun _ ih ↦ boxMulCode ih c) :=
    Primrec.nat_rec (Primrec.const boxOneCode)
      (primrec₂_boxMulCode.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  refine hrec.of_eq fun c d ↦ ?_
  induction d with
  | zero => rfl
  | succ d ih => simp [boxPowCode, ← ih]

private lemma primrec_boxNatCode : Primrec boxNatCode := by
  have hrec : Primrec (Nat.rec (motive := fun _ ↦ ℕ) boxZeroCode
      (fun _ ih ↦ boxAddCode ih boxOneCode)) :=
    Primrec.nat_rec₁ boxZeroCode
      (primrec₂_boxAddCode.comp Primrec.snd (Primrec.const boxOneCode)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [boxNatCode, ← ih]

private lemma primrec_boxIntCode : Primrec boxIntCode := by
  rw [Primrec.ofNat_iff]
  have hfn : Primrec fun n : ℕ ↦
      cond n.bodd (boxNegCode (boxNatCode (n.div2 + 1))) (boxNatCode n.div2) :=
    Primrec.cond Primrec.nat_bodd
      (primrec_boxNegCode.comp (primrec_boxNatCode.comp (Primrec.succ.comp Primrec.nat_div2)))
      (primrec_boxNatCode.comp Primrec.nat_div2)
  refine hfn.of_eq fun n ↦ ?_
  change _ = boxIntCode (Equiv.intEquivNat.symm n)
  simp only [Equiv.intEquivNat]
  cases hb : n.bodd <;> dsimp [Equiv.intEquivNatSumNat] <;> simp [hb, boxIntCode]

private lemma primrec₂_monomialProdCode : Primrec₂ monomialProdCode := by
  have hrec : Primrec₂ fun (e : List ℕ) (j : ℕ) ↦
      j.rec (motive := fun _ ↦ ℕ) boxOneCode
        (fun i ih ↦ boxMulCode ih (boxPowCode (boxVarCode i) (e.getD i 0))) :=
    Primrec.nat_rec (Primrec.const boxOneCode)
      (primrec₂_boxMulCode.comp (Primrec.snd.comp Primrec.snd)
        (primrec₂_boxPowCode.comp (primrec_boxVarCode.comp (Primrec.fst.comp Primrec.snd))
          ((Primrec.list_getD 0).comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).to₂
  refine hrec.of_eq fun e j ↦ ?_
  induction j with
  | zero => rfl
  | succ j ih => simp [monomialProdCode, ← ih]

private lemma primrec_foldr_mul : Primrec fun l : List ℕ ↦ l.foldr (· * ·) 1 :=
  Primrec.list_foldr Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma computable_foldr_mul {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun l : List α ↦ l.foldr (fun a acc ↦ f a * acc) 1 := by
  refine (primrec_foldr_mul.to_comp.comp
    (Computable.list_map Computable.id (hf.comp Computable.snd).to₂)).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [List.map_cons, List.foldr_cons, id_eq] using congrArg (f a * ·) ih

private lemma computable_genDen : Computable genDen :=
  computable_foldr_mul
    (computable_foldr_mul
      (computable_foldr_mul (Computability.computable_rat_den.comp Computable.snd)))

private lemma computable_scaledPolyCode :
    Computable fun x : (ℕ × ℕ) × List (List ℕ × ℚ) ↦ scaledPolyCode x.1.1 x.1.2 x.2 := by
  have hfold : Primrec fun l : List ℕ ↦ l.foldr boxAddCode boxZeroCode :=
    Primrec.list_foldr Primrec.id (Primrec.const boxZeroCode)
      (primrec₂_boxAddCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hterm : Computable₂ fun (x : (ℕ × ℕ) × List (List ℕ × ℚ)) (p : List ℕ × ℚ) ↦
      boxMulCode (boxIntCode (p.2.num * ((x.1.2 / p.2.den : ℕ) : ℤ)))
        (monomialProdCode p.1 x.1.1) := by
    have hnum := Computability.computable_rat_num.comp
      (Computable.snd.comp (Computable.snd : Computable fun
        y : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦ y.2))
    have hden := Computability.computable_rat_den.comp
      (Computable.snd.comp (Computable.snd : Computable fun
        y : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦ y.2))
    have hD : Computable fun y : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦ y.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hk : Computable fun y : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦ y.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hdiv := Computability.primrec_int_ofNat.to_comp.comp
      (Primrec.nat_div.to_comp.comp hD hden)
    have hcoef := primrec_boxIntCode.to_comp.comp
      (Computability.primrec_int_mul.to_comp.comp hnum hdiv)
    have hmon := primrec₂_monomialProdCode.to_comp.comp
      (Computable.fst.comp Computable.snd) hk
    exact primrec₂_boxMulCode.to_comp.comp hcoef hmon
  exact hfold.to_comp.comp (Computable.list_map Computable.snd hterm)

private lemma computable_linCombCode :
    Computable fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ))) ↦
      linCombCode x.1.1.1 x.1.1.2 x.1.2.1 x.2 x.1.2.2 := by
  have hfold : Primrec fun l : List ℕ ↦ l.foldl boxAddCode boxZeroCode :=
    Primrec.list_foldl Primrec.id (Primrec.const boxZeroCode)
      (primrec₂_boxAddCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hrange : Computable fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ))) ↦
      List.range x.1.2.2 :=
    Primrec.list_range.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hitem : Computable₂ fun
      (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ)))) (u : ℕ) ↦
      boxMulCode (boxVarCode (x.1.1.1 + u))
        (scaledPolyCode x.1.1.1 x.1.1.2 ((x.2.getD u []).getD x.1.2.1 [])) := by
    have hk : Computable fun y : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ)))) × ℕ ↦
        y.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hD : Computable fun y : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ)))) × ℕ ↦
        y.1.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hi : Computable fun y : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ)))) × ℕ ↦
        y.1.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hG : Computable fun y : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List (List ℕ × ℚ)))) × ℕ ↦
        y.1.2 :=
      Computable.snd.comp Computable.fst
    have hvar := primrec_boxVarCode.to_comp.comp (Primrec.nat_add.to_comp.comp hk Computable.snd)
    have hGj := (Primrec.list_getD ([] : List (List (List ℕ × ℚ)))).to_comp.comp hG Computable.snd
    have hGji := (Primrec.list_getD ([] : List (List ℕ × ℚ))).to_comp.comp hGj hi
    have hpoly := computable_scaledPolyCode.comp ((hk.pair hD).pair hGji)
    exact primrec₂_boxMulCode.to_comp.comp hvar hpoly
  exact hfold.to_comp.comp (Computable.list_map hrange hitem)

private lemma computable_posCoordsCode :
    Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) ↦
      posCoordsCode x.1.1 (genDen x.2) x.2 x.1.2 := by
  have hfold : Primrec fun l : List ℕ ↦ l.foldl andCode topCode :=
    Primrec.list_foldl Primrec.id (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hrange : Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) ↦
      List.range x.1.2 :=
    Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst)
  have hitem : Computable₂ fun
      (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) (i : ℕ) ↦
      boxLtCode boxZeroCode (linCombCode x.1.1 (genDen x.2) i x.2 x.2.length) := by
    have hk : Computable fun y : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × ℕ ↦ y.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hG : Computable fun y : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × ℕ ↦ y.1.2 :=
      Computable.snd.comp Computable.fst
    have hlc := computable_linCombCode.comp
      (((hk.pair (computable_genDen.comp hG)).pair
        (Computable.snd.pair (Computable.list_length.comp hG))).pair hG)
    exact primrec₂_boxLtCode.to_comp.comp (Computable.const boxZeroCode) hlc
  exact hfold.to_comp.comp (Computable.list_map hrange hitem)

private lemma computable_boxBoundsCode :
    Computable fun x : ℕ × ℚ × ℚ ↦ boxBoundsCode x.2.1 x.2.2 x.1 := by
  have hfold : Primrec fun l : List ℕ ↦ l.foldl andCode topCode :=
    Primrec.list_foldl Primrec.id (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hrange : Computable fun x : ℕ × ℚ × ℚ ↦ List.range x.1 :=
    Primrec.list_range.to_comp.comp Computable.fst
  have hitem : Computable₂ fun (x : ℕ × ℚ × ℚ) (u : ℕ) ↦
      andCode
        (boxLeCode (boxIntCode x.2.1.num)
          (boxMulCode (boxIntCode (x.2.1.den : ℤ)) (boxVarCode u)))
        (boxLeCode (boxMulCode (boxIntCode (x.2.2.den : ℤ)) (boxVarCode u))
          (boxIntCode x.2.2.num)) := by
    have hp : Computable fun y : (ℕ × ℚ × ℚ) × ℕ ↦ y.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hq : Computable fun y : (ℕ × ℚ × ℚ) × ℕ ↦ y.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have hu := primrec_boxVarCode.to_comp.comp
      (Computable.snd : Computable fun y : (ℕ × ℚ × ℚ) × ℕ ↦ y.2)
    have hpnum := primrec_boxIntCode.to_comp.comp (Computability.computable_rat_num.comp hp)
    have hpden := primrec_boxIntCode.to_comp.comp
      (Computability.primrec_int_ofNat.to_comp.comp (Computability.computable_rat_den.comp hp))
    have hqnum := primrec_boxIntCode.to_comp.comp (Computability.computable_rat_num.comp hq)
    have hqden := primrec_boxIntCode.to_comp.comp
      (Computability.primrec_int_ofNat.to_comp.comp (Computability.computable_rat_den.comp hq))
    exact primrec₂_andCode.to_comp.comp
      (primrec₂_boxLeCode.to_comp.comp hpnum (primrec₂_boxMulCode.to_comp.comp hpden hu))
      (primrec₂_boxLeCode.to_comp.comp (primrec₂_boxMulCode.to_comp.comp hqden hu) hqnum)
  exact hfold.to_comp.comp (Computable.list_map hrange hitem)

/-- The Gödel encoding of `existPosBoxSentence k n G p q` is a computable function of
`((k, n), (G, p, q))`. -/
theorem computable_encodeSentence_existPosBoxSentence :
    Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
      encodeSentence (existPosBoxSentence x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have hiterAll : Primrec₂ fun (m c : ℕ) ↦ allCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_allCode.comp Primrec.snd).to₂).to₂
  have hiterEx : Primrec₂ fun (m c : ℕ) ↦ exCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_exCode.comp Primrec.snd).to₂).to₂
  have hk : Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦ x.1.1 :=
    Computable.fst.comp Computable.fst
  have hG : Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦ x.2.1 :=
    Computable.fst.comp Computable.snd
  have hpq : Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦ x.2.2 :=
    Computable.snd.comp Computable.snd
  have hbounds := computable_boxBoundsCode.comp (hk.pair hpq)
  have hpos := computable_posCoordsCode.comp (Computable.fst.pair hG)
  have hex := hiterEx.to_comp.comp (Computable.list_length.comp hG) hpos
  have himp := primrec₂_impCode.to_comp.comp hbounds hex
  have hall := hiterAll.to_comp.comp hk himp
  refine hall.of_eq fun x ↦ ?_
  rw [existPosBoxSentence, encodeSentence_def, encodeFormula_def, encodeBoundedFormula_alls_iter,
    encodeBoundedFormula_imp, encodeBoundedFormula_boxBoundsFormula, encodeBoundedFormula_iterEx,
    encodeBoundedFormula_posCoordsFormula]

/-! ### 5. Tarski Decidability of Uniform Box Positivity and Laurent Submodule Bridge -/

/-- By Tarski's decidability theorem for `ℝ`, uniform linear-combination positivity of rational
multivariate polynomial tuples on a closed rational box `[p, q]ᵏ` is decidable. -/
theorem computablePred_existPosBoxReal :
    ComputablePred fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
      ∀ a : Fin x.1.1 → ℝ, (∀ l : Fin x.1.1, (x.2.2.1 : ℝ) ≤ a l ∧ a l ≤ (x.2.2.2 : ℝ)) →
        ∃ r : Fin x.2.1.length → ℝ, ∀ i : Fin x.1.2,
          0 < ∑ j : Fin x.2.1.length,
            r j * MvPolynomial.eval a
              (MvPolynomial.map (algebraMap ℚ ℝ)
                (MvPolynomial.ofMonomialList x.1.1 ((x.2.1[j]).getD i []))) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hreal : ComputablePred fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
      ℝ ⊨ existPosBoxSentence x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 :=
    computablePred_realize_real_of_encode computable_encodeSentence_existPosBoxSentence
  exact hreal.of_eq fun x ↦ realize_existPosBoxSentence_iff _ _ _ _ _

private lemma exists_mem_laurentSpanRealOfLists_pos_iff (k n : ℕ)
    (G : List (List (List (List ℕ × ℚ)))) {a : Fin k → ℝ} (ha : ∀ l : Fin k, a l ≠ 0) :
    (∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists k n G,
        ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (f i)) ↔
      ∃ r : Fin G.length → ℝ, ∀ i : Fin n,
        0 < ∑ j : Fin G.length,
          r j * MvPolynomial.eval a
            (MvPolynomial.map (algebraMap ℚ ℝ)
              (MvPolynomial.ofMonomialList k ((G[j]).getD i []))) := by
  let L := G.map fun t i ↦
    MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.tupleOfMonomialLists k n t i)
  have hlen : L.length = G.length := List.length_map _
  have hget : ∀ (j : Fin L.length) (i : Fin n),
      L.get j i = MvPolynomial.map (algebraMap ℚ ℝ)
        (MvPolynomial.ofMonomialList k ((G[j.cast hlen]).getD i [])) := by
    intro j i
    change L[j.val] i = _
    dsimp only [L]
    rw [List.getElem_map]
    rfl
  constructor
  · rintro ⟨f, hfM, hfpos⟩
    rw [AddMonoidAlgebra.laurentSpanRealOfLists_def,
      AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum] at hfM
    obtain ⟨h, rfl⟩ := hfM
    refine ⟨fun j ↦ AddMonoidAlgebra.evalLaurent a (h (j.cast hlen.symm)), fun i ↦ ?_⟩
    have hi := hfpos i
    rw [Finset.sum_apply, AddMonoidAlgebra.evalLaurent_finset_sum] at hi
    have hsum :
        (∑ j : Fin L.length,
          AddMonoidAlgebra.evalLaurent a
            ((h j • fun i' ↦ MvPolynomial.toLaurentHom (L.get j i')) i)) =
        ∑ j : Fin G.length,
          AddMonoidAlgebra.evalLaurent a (h (j.cast hlen.symm)) *
            MvPolynomial.eval a
              (MvPolynomial.map (algebraMap ℚ ℝ)
                (MvPolynomial.ofMonomialList k ((G[j]).getD i []))) := by
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
      simp only [finCongr_apply, Pi.smul_apply, smul_eq_mul,
        AddMonoidAlgebra.evalLaurent_mul ha, AddMonoidAlgebra.evalLaurent_toLaurentHom_eq_eval]
      have hcast : (j.cast hlen).cast hlen.symm = j := by ext; rfl
      rw [hcast, hget j i]
    rwa [← hsum]
  · rintro ⟨r, hr⟩
    refine ⟨∑ j : Fin L.length,
        AddMonoidAlgebra.single (0 : Fin k →₀ ℤ) (r (j.cast hlen)) •
          (fun i ↦ MvPolynomial.toLaurentHom (L.get j i)), ?_, fun i ↦ ?_⟩
    · rw [AddMonoidAlgebra.laurentSpanRealOfLists_def,
        AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum]
      exact ⟨fun j ↦ AddMonoidAlgebra.single 0 (r (j.cast hlen)), rfl⟩
    · rw [Finset.sum_apply, AddMonoidAlgebra.evalLaurent_finset_sum]
      have hsum :
          (∑ j : Fin L.length,
            AddMonoidAlgebra.evalLaurent a
              ((AddMonoidAlgebra.single (0 : Fin k →₀ ℤ) (r (j.cast hlen)) •
                fun i' ↦ MvPolynomial.toLaurentHom (L.get j i')) i)) =
          ∑ j : Fin G.length,
            r j * MvPolynomial.eval a
              (MvPolynomial.map (algebraMap ℚ ℝ)
                (MvPolynomial.ofMonomialList k ((G[j]).getD i []))) := by
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
        simp only [finCongr_apply, Pi.smul_apply, smul_eq_mul,
          AddMonoidAlgebra.evalLaurent_mul ha, AddMonoidAlgebra.evalLaurent_single,
          zero_apply, zpow_zero, Finset.prod_const_one, mul_one,
          AddMonoidAlgebra.evalLaurent_toLaurentHom_eq_eval]
        rw [hget j i]
      rw [hsum]
      exact hr i

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  obtain ⟨g, hg, hgp⟩ := ComputablePred.computable_iff.mp hp
  refine ComputablePred.computable_iff.mpr ⟨fun a ↦ g (f a), hg.comp hf, ?_⟩
  funext a
  exact congrFun hgp (f a)

/-- Decidability of `0 < p ∧ p ≤ q ∧ ExistPosOnBox (laurentSpanRealOfLists k n G) p q` over
strictly positive closed rational boxes `[p, q]ᵏ`. -/
theorem computablePred_existPosOnBox_laurentSpanRealOfLists :
    ComputablePred fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
      0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
        AddMonoidAlgebra.ExistPosOnBox
          (AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
          (x.2.2.1 : ℝ) (x.2.2.2 : ℝ) := by
  have hp_pos : ComputablePred fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
      0 < x.2.2.1 :=
    computablePred_comp (p := fun y : ℚ × ℚ ↦ y.1 < y.2) Computability.computablePred_rat_lt
      ((Computable.const (0 : ℚ)).pair (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have hpq_le : ComputablePred fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
      x.2.2.1 ≤ x.2.2.2 :=
    computablePred_comp (p := fun y : ℚ × ℚ ↦ y.1 ≤ y.2) Computability.computablePred_rat_le
      (Computable.snd.comp Computable.snd)
  have hcomb := hp_pos.and (hpq_le.and computablePred_existPosBoxReal)
  refine hcomb.of_eq fun x ↦ ?_
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
  rw [AddMonoidAlgebra.existPosOnBox_def]
  refine forall_congr' fun a ↦ ?_
  have hmem : (∀ l : Fin x.1.1, (x.2.2.1 : ℝ) ≤ a l ∧ a l ≤ (x.2.2.2 : ℝ)) ↔
      (∀ l : Fin x.1.1, a l ∈ Set.Icc (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :=
    forall_congr' fun _ ↦ Iff.rfl
  rw [← hmem]
  refine imp_congr_right fun ha ↦ ?_
  have hne : ∀ l : Fin x.1.1, a l ≠ 0 := fun l ↦
    ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hp : (0 : ℝ) < (x.2.2.1 : ℝ)) (ha l).1)
  exact (exists_mem_laurentSpanRealOfLists_pos_iff x.1.1 x.1.2 x.2.1 hne).symm

/-! ### 6. Non-Degenerate Positive and Negative Witnesses -/

/-- Positive witness (`k = 2, n = 2` on `[1/2, 2]²`): the two generators `(x₀ - 1, x₁)` and
`(2 - x₀, x₀)` are neither individually positive on `[1/2, 2]²`, yet their sum `(1, x₀ + x₁)` is
strictly positive everywhere on `[1/2, 2]²`. -/
theorem existPosBoxReal_witness_pos :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let G : List (List (List (List ℕ × ℚ))) :=
      [ [ [([1, 0], 1), ([0, 0], -1)], [([0, 1], 1)] ],
        [ [([0, 0], 2), ([1, 0], -1)], [([1, 0], 1)] ] ]
    ℝ ⊨ existPosBoxSentence 2 2 G (1 / 2) 2 := by
  intro _ _ G
  refine (realize_existPosBoxSentence_iff 2 2 G (1 / 2) 2).mpr fun a ha ↦ ?_
  refine ⟨![1, 1], fun i ↦ ?_⟩
  have ha0 : (1 / 2 : ℝ) ≤ a 0 ∧ a 0 ≤ 2 := by simpa using ha 0
  have ha1 : (1 / 2 : ℝ) ≤ a 1 ∧ a 1 ≤ 2 := by simpa using ha 1
  fin_cases i
  · change 0 < ∑ j : Fin 2,
        ![(1 : ℝ), 1] j * MvPolynomial.eval a
          (MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.ofMonomialList 2 (G[j].getD 0 [])))
    rw [Fin.sum_univ_two]
    simp only [G, eval_map_ofMonomialList, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    linarith
  · change 0 < ∑ j : Fin 2,
        ![(1 : ℝ), 1] j * MvPolynomial.eval a
          (MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.ofMonomialList 2 (G[j].getD 1 [])))
    rw [Fin.sum_univ_two]
    simp only [G, eval_map_ofMonomialList, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    linarith

/-- Negative witness (`k = 1, n = 2` on `[-1, 1]`): the generators `(x, -x)` and `(1, -1)` have
opposite coordinates, so no real linear combination can be strictly positive in both coordinates at
any point of `[-1, 1]`. -/
theorem existPosBoxReal_witness_neg :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let G : List (List (List (List ℕ × ℚ))) :=
      [ [ [([1], 1)], [([1], -1)] ],
        [ [([0], 1)], [([0], -1)] ] ]
    ¬ ℝ ⊨ existPosBoxSentence 1 2 G (-1) 1 := by
  intro _ _ G h
  have h' := (realize_existPosBoxSentence_iff 1 2 G (-1) 1).mp h
  obtain ⟨r, hr⟩ := h' ![1] (fun l ↦ by fin_cases l; norm_num)
  have h0 : 0 < ∑ j : Fin 2,
      r j * MvPolynomial.eval ![1]
        (MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.ofMonomialList 1 (G[j].getD 0 []))) :=
    hr 0
  have h1 : 0 < ∑ j : Fin 2,
      r j * MvPolynomial.eval ![1]
        (MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.ofMonomialList 1 (G[j].getD 1 []))) :=
    hr 1
  rw [Fin.sum_univ_two] at h0 h1
  simp only [G, eval_map_ofMonomialList, Fin.prod_univ_one] at h0 h1
  norm_num at h0 h1
  linarith

end OrderedRing

end FirstOrder
