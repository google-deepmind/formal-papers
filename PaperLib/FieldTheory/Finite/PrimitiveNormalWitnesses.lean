module

public import PaperLib.FieldTheory.Finite.NormalBasis
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Primitive Normal Basis Witnesses for Small Finite Fields

This module proves an isomorphism transfer principle for simultaneous primitive normal elements over
finite fields and constructs explicit, verified witnesses for the three sporadic base-degree pairs
$(q, n) \in \{(4, 3), (3, 4), (5, 4)\}$:

1. **Ring-isomorphism transfer**
   (`PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_ringEquiv`):
   any ring isomorphism $\varphi_0 : F \simeq+* F'$ between base fields lifts via
   `FiniteField.isSplittingField_sub` and `Polynomial.IsSplittingField.algEquiv` to a compatible
   ring isomorphism $E' \simeq+* E$ whenever $|E| = |E'|$, transferring simultaneous primitive
   normal elements across arbitrary universe-polymorphic realizations.
2. **Computable modular polynomial arithmetic and dual-basis verification**:
   concrete fixed-degree vector records over `ZMod p` with binary exponentiation and explicit
   dual bases reduce irreducibility, multiplicative order verification, and Frobenius-orbit linear
   independence to fast `decide` checks.
3. **Concrete sporadic witnesses**:
   - $(q, n) = (4, 3)$ via $X^6 + X + 1 \in \mathbb{F}_2[X]$ and the quadratic intermediate field
     `IntermediateField.frobeniusPow (ZMod 2) E' 2`;
   - $(q, n) = (3, 4)$ via $X^4 + X^3 + 2 \in \mathbb{F}_3[X]$;
   - $(q, n) = (5, 4)$ via $X^4 + 4 X^3 + X + 2 \in \mathbb{F}_5[X]$.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_ringEquiv`
- `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_card_four_finrank_three`
- `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_card_three_finrank_four`
- `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_card_five_finrank_four`

## References

* Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet, *Primitive normal pairs with
  prescribed traces over finite fields*, arXiv:2405.19068 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField

universe u v u' v'

/-! ### 1. Transfer Along Base-Field Ring Isomorphisms -/

section Transfer

private lemma exists_ringEquiv_commutes_of_ringEquiv
    {F : Type u} {E : Type v} {F' : Type u'} {E' : Type v'}
    [Field F] [Field E] [Finite E] [Algebra F E]
    [Field F'] [Field E'] [Finite E'] [Algebra F' E']
    (φ₀ : F ≃+* F') (hcard : Nat.card E = Nat.card E') :
    ∃ ψ : E' ≃+* E, ∀ c : F, ψ (algebraMap F' E' (φ₀ c)) = algebraMap F E c := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype E' := Fintype.ofFinite E'
  have hFcard : Fintype.card E = Fintype.card E' := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  let _ : Algebra F E' := RingHom.toAlgebra ((algebraMap F' E').comp φ₀.toRingHom)
  have _ : IsSplittingField F E (X ^ Fintype.card E - X) :=
    FiniteField.isSplittingField_sub E F
  have _ : IsSplittingField F E' (X ^ Fintype.card E - X) :=
    hFcard ▸ FiniteField.isSplittingField_sub E' F
  let e₁ : E ≃ₐ[F] SplittingField (X ^ Fintype.card E - X : F[X]) :=
    IsSplittingField.algEquiv E (X ^ Fintype.card E - X)
  let e₂ : E' ≃ₐ[F] SplittingField (X ^ Fintype.card E - X : F[X]) :=
    IsSplittingField.algEquiv E' (X ^ Fintype.card E - X)
  let ψ : E' ≃ₐ[F] E := e₂.trans e₁.symm
  exact ⟨ψ.toRingEquiv, fun c ↦ ψ.commutes c⟩

/-- Transfer of simultaneous primitive normal elements across a ring isomorphism `φ₀ : F ≃+* F'`
between finite base fields and an ambient cardinality equality `Nat.card E = Nat.card E'`. -/
theorem exists_isPrimitiveRoot_and_isNormalElement_of_ringEquiv
    {F : Type u} {E : Type v} {F' : Type u'} {E' : Type v'}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Field F'] [Fintype F'] [Field E'] [Finite E'] [Algebra F' E']
    (φ₀ : F ≃+* F') (hcard : Nat.card E = Nat.card E')
    (hw : ∃ α' : E', IsPrimitiveRoot α' (Nat.card E' - 1) ∧ IsNormalElement F' α') :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  obtain ⟨α', hprim', hnorm'⟩ := hw
  obtain ⟨ψ, hcomm⟩ := exists_ringEquiv_commutes_of_ringEquiv φ₀ hcard
  refine ⟨ψ α', hcard ▸ hprim'.map_of_injective ψ.injective, ?_⟩
  have hFcard : Nat.card F = Nat.card F' := Nat.card_congr φ₀.toEquiv
  have hpow : Nat.card F ^ Module.finrank F E = Nat.card F ^ Module.finrank F' E' := by
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), hcard,
      Module.natCard_eq_pow_finrank (K := F') (V := E'), hFcard]
  have hdeg : Module.finrank F E = Module.finrank F' E' :=
    Nat.pow_right_injective Finite.one_lt_card hpow
  have hcard_fintype : Fintype.card F = Fintype.card F' := by
    simpa only [Nat.card_eq_fintype_card] using hFcard
  rw [isNormalElement_def, Fintype.linearIndependent_iff]
  intro g hg i
  let term : Fin (Module.finrank F' E') → E := fun j ↦
    ψ (φ₀ (g ((finCongr hdeg).symm j)) •
      frobeniusOrbitTuple F' E' (Module.finrank F' E') α' j)
  have hsum_eq : ∑ j : Fin (Module.finrank F' E'), term j =
      ∑ k : Fin (Module.finrank F E),
        g k • frobeniusOrbitTuple F E (Module.finrank F E) (ψ α') k := by
    refine ((finCongr hdeg).sum_comp term).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [term, frobeniusOrbitTuple_apply, Algebra.smul_def,
      map_mul, map_pow, hcomm, hcard_fintype]
    rw [Equiv.symm_apply_apply]; rfl
  have hg' : ∑ j : Fin (Module.finrank F' E'),
      φ₀ (g ((finCongr hdeg).symm j)) •
        frobeniusOrbitTuple F' E' (Module.finrank F' E') α' j = 0 := by
    apply ψ.injective; rw [map_zero, map_sum]; exact hsum_eq.trans hg
  have hzero := Fintype.linearIndependent_iff.mp ((isNormalElement_def F' α').mp hnorm')
    (fun j ↦ φ₀ (g ((finCongr hdeg).symm j))) hg' (finCongr hdeg i)
  rw [Equiv.symm_apply_apply] at hzero
  exact φ₀.injective (hzero.trans (map_zero φ₀).symm)

end Transfer

/-! ### 2. Computable Modular Arithmetic, Dual Bases, and Degree Helpers -/

section Helpers

private def powBin {α : Type*} (one : α) (mul : α → α → α) (base : α) : ℕ → ℕ → α
  | 0, _ => one
  | _ + 1, 0 => one
  | fuel + 1, k + 1 =>
    let half := powBin one mul base fuel ((k + 1) / 2)
    let sq := mul half half
    if (k + 1) % 2 = 0 then sq else mul base sq

private lemma map_powBin {α E : Type*} [Monoid E] (eval : α → E) (one : α)
    (mul : α → α → α) (hone : eval one = 1) (hmul : ∀ a b, eval (mul a b) = eval a * eval b)
    (base : α) : ∀ fuel k : ℕ, k < 2 ^ fuel →
      eval (powBin one mul base fuel k) = (eval base) ^ k
  | 0, k, hk => by have : k = 0 := by simp at hk; omega
                   subst this; simp [powBin, hone]
  | _ + 1, 0, _ => by simp [powBin, hone]
  | fuel + 1, k + 1, hk => by
    have hhalf : (k + 1) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    have ih := map_powBin eval one mul hone hmul base fuel ((k + 1) / 2) hhalf
    dsimp only [powBin]
    split_ifs <;> [rw [hmul, ih, ← pow_add]; rw [hmul, hmul, ih, ← pow_add, ← pow_succ']] <;>
      congr 1 <;> omega

private structure Vec4 (p : ℕ) where
  (c0 c1 c2 c3 : ZMod p)
  deriving DecidableEq

private def Vec4.one (p : ℕ) : Vec4 p := ⟨1, 0, 0, 0⟩

private def Vec4.root (p : ℕ) : Vec4 p := ⟨0, 1, 0, 0⟩

private def Vec4.add {p : ℕ} (a b : Vec4 p) : Vec4 p :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

private def Vec4.smul {p : ℕ} (r : ZMod p) (a : Vec4 p) : Vec4 p :=
  ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3⟩

private def Vec4.mulX {p : ℕ} (t a : Vec4 p) : Vec4 p :=
  ⟨a.c3 * t.c0, a.c0 + a.c3 * t.c1, a.c1 + a.c3 * t.c2, a.c2 + a.c3 * t.c3⟩

private def Vec4.mul {p : ℕ} (t a b : Vec4 p) : Vec4 p :=
  let s3 := Vec4.smul a.c3 b
  let s2 := Vec4.add (Vec4.smul a.c2 b) (Vec4.mulX t s3)
  let s1 := Vec4.add (Vec4.smul a.c1 b) (Vec4.mulX t s2)
  Vec4.add (Vec4.smul a.c0 b) (Vec4.mulX t s1)

private def Vec4.pow {p : ℕ} (t a : Vec4 p) (k : ℕ) : Vec4 p :=
  powBin (Vec4.one p) (Vec4.mul t) a 11 k

private def Vec4.toFun {p : ℕ} (v : Vec4 p) : Fin 4 → ZMod p
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3

private def Vec4.dot {p : ℕ} (a b : Vec4 p) : ZMod p :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3

private lemma Vec4.dot_eq_sum {p : ℕ} (a b : Vec4 p) :
    a.dot b = ∑ k : Fin 4, a.toFun k * b.toFun k := by rw [Fin.sum_univ_four]; rfl

private noncomputable def Vec4.eval {p : ℕ} {E : Type*} [Ring E] [Algebra (ZMod p) E]
    (α : E) (v : Vec4 p) : E :=
  algebraMap (ZMod p) E v.c0 + algebraMap (ZMod p) E v.c1 * α +
    algebraMap (ZMod p) E v.c2 * α ^ 2 + algebraMap (ZMod p) E v.c3 * α ^ 3

private lemma Vec4.eval_one {p : ℕ} {E : Type*} [Ring E] [Algebra (ZMod p) E] (α : E) :
    Vec4.eval α (Vec4.one p) = 1 := by simp [Vec4.eval, Vec4.one]

private lemma Vec4.eval_root {p : ℕ} {E : Type*} [Ring E] [Algebra (ZMod p) E] (α : E) :
    Vec4.eval α (Vec4.root p) = α := by simp [Vec4.eval, Vec4.root]

private lemma Vec4.eval_add {p : ℕ} {E : Type*} [Ring E] [Algebra (ZMod p) E]
    (α : E) (a b : Vec4 p) : Vec4.eval α (Vec4.add a b) = Vec4.eval α a + Vec4.eval α b := by
  simp only [Vec4.eval, Vec4.add, map_add, add_mul]; abel

private lemma Vec4.eval_smul {p : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod p) E]
    (α : E) (r : ZMod p) (a : Vec4 p) :
    Vec4.eval α (Vec4.smul r a) = algebraMap (ZMod p) E r * Vec4.eval α a := by
  simp only [Vec4.eval, Vec4.smul, map_mul]; ring

private lemma Vec4.eval_mulX {p : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod p) E]
    {α : E} {t : Vec4 p} (ht : α ^ 4 = Vec4.eval α t) (a : Vec4 p) :
    Vec4.eval α (Vec4.mulX t a) = α * Vec4.eval α a := by
  rw [Vec4.eval] at ht; simp only [Vec4.eval, Vec4.mulX, map_add, map_mul]
  linear_combination -algebraMap (ZMod p) E a.c3 * ht

private lemma Vec4.eval_mul {p : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod p) E]
    {α : E} {t : Vec4 p} (ht : α ^ 4 = Vec4.eval α t) (a b : Vec4 p) :
    Vec4.eval α (Vec4.mul t a b) = Vec4.eval α a * Vec4.eval α b := by
  dsimp only [Vec4.mul]; simp only [Vec4.eval_add, Vec4.eval_smul, Vec4.eval_mulX ht]
  simp only [Vec4.eval]; ring

private lemma Vec4.eval_pow {p : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod p) E]
    {α : E} {t : Vec4 p} (ht : α ^ 4 = Vec4.eval α t) (a : Vec4 p) {k : ℕ} (hk : k < 2 ^ 11) :
    Vec4.eval α (Vec4.pow t a k) = (Vec4.eval α a) ^ k :=
  map_powBin (Vec4.eval α) (Vec4.one p) (Vec4.mul t) (Vec4.eval_one α)
    (Vec4.eval_mul ht) a 11 k hk

private lemma Vec4.eval_adjoinRoot_injective {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = 4) :
    Function.Injective (Vec4.eval (p := p) (E := AdjoinRoot f) (AdjoinRoot.root f)) := by
  intro a b hab
  let P : (ZMod p)[X] := C (a.c0 - b.c0) + C (a.c1 - b.c1) * X +
    C (a.c2 - b.c2) * X ^ 2 + C (a.c3 - b.c3) * X ^ 3
  have hmk : AdjoinRoot.mk f P = 0 := by
    have h0 : Vec4.eval (AdjoinRoot.root f) a - Vec4.eval (AdjoinRoot.root f) b = 0 :=
      sub_eq_zero.mpr hab
    simp only [Vec4.eval] at h0
    simp only [P, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change algebraMap (ZMod p) (AdjoinRoot f) (a.c0 - b.c0) +
        algebraMap (ZMod p) (AdjoinRoot f) (a.c1 - b.c1) * AdjoinRoot.root f +
        algebraMap (ZMod p) (AdjoinRoot f) (a.c2 - b.c2) * AdjoinRoot.root f ^ 2 +
        algebraMap (ZMod p) (AdjoinRoot f) (a.c3 - b.c3) * AdjoinRoot.root f ^ 3 = 0
    simp only [map_sub]; linear_combination h0
  have hdvd : f ∣ P := AdjoinRoot.mk_eq_zero.mp hmk
  have hP0 : P = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hPdeg : P.natDegree ≤ 3 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 3))
      refine (natDegree_add_le _ _).trans
        (max_le ?_ ((natDegree_C_mul_X_pow_le _ 2).trans (by omega)))
      exact (natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    omega
  have hc0 := congrArg (fun q ↦ q.coeff 0) hP0
  have hc1 := congrArg (fun q ↦ q.coeff 1) hP0
  have hc2 := congrArg (fun q ↦ q.coeff 2) hP0
  have hc3 := congrArg (fun q ↦ q.coeff 3) hP0
  simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    coeff_zero] at hc0 hc1 hc2 hc3
  have e0 : a.c0 = b.c0 := sub_eq_zero.mp (by simpa using hc0)
  have e1 : a.c1 = b.c1 := sub_eq_zero.mp (by simpa using hc1)
  have e2 : a.c2 = b.c2 := sub_eq_zero.mp (by simpa using hc2)
  have e3 : a.c3 = b.c3 := sub_eq_zero.mp (by simpa using hc3)
  cases a; cases b; simp only at e0 e1 e2 e3; congr

private structure Vec6 where
  (c0 c1 c2 c3 c4 c5 : ZMod 2)
  deriving DecidableEq

private def Vec6.one : Vec6 := ⟨1, 0, 0, 0, 0, 0⟩

private def Vec6.root : Vec6 := ⟨0, 1, 0, 0, 0, 0⟩

private def Vec6.add (a b : Vec6) : Vec6 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

private def Vec6.smul (r : ZMod 2) (a : Vec6) : Vec6 :=
  ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3, r * a.c4, r * a.c5⟩

private def Vec6.mulX (t a : Vec6) : Vec6 :=
  ⟨a.c5 * t.c0, a.c0 + a.c5 * t.c1, a.c1 + a.c5 * t.c2,
   a.c2 + a.c5 * t.c3, a.c3 + a.c5 * t.c4, a.c4 + a.c5 * t.c5⟩

private def Vec6.mul (t a b : Vec6) : Vec6 :=
  let s5 := Vec6.smul a.c5 b
  let s4 := Vec6.add (Vec6.smul a.c4 b) (Vec6.mulX t s5)
  let s3 := Vec6.add (Vec6.smul a.c3 b) (Vec6.mulX t s4)
  let s2 := Vec6.add (Vec6.smul a.c2 b) (Vec6.mulX t s3)
  let s1 := Vec6.add (Vec6.smul a.c1 b) (Vec6.mulX t s2)
  Vec6.add (Vec6.smul a.c0 b) (Vec6.mulX t s1)

private def Vec6.pow (t a : Vec6) (k : ℕ) : Vec6 := powBin Vec6.one (Vec6.mul t) a 11 k

private def Vec6.toFun (v : Vec6) : Fin 6 → ZMod 2
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4 | 5 => v.c5

private def Vec6.dot (a b : Vec6) : ZMod 2 :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4 + a.c5 * b.c5

private lemma Vec6.dot_eq_sum (a b : Vec6) :
    a.dot b = ∑ k : Fin 6, a.toFun k * b.toFun k := by rw [Fin.sum_univ_six]; rfl

private noncomputable def Vec6.eval {E : Type*} [Ring E] [Algebra (ZMod 2) E]
    (α : E) (v : Vec6) : E :=
  algebraMap (ZMod 2) E v.c0 + algebraMap (ZMod 2) E v.c1 * α +
    algebraMap (ZMod 2) E v.c2 * α ^ 2 + algebraMap (ZMod 2) E v.c3 * α ^ 3 +
    algebraMap (ZMod 2) E v.c4 * α ^ 4 + algebraMap (ZMod 2) E v.c5 * α ^ 5

private lemma Vec6.eval_one {E : Type*} [Ring E] [Algebra (ZMod 2) E] (α : E) :
    Vec6.eval α Vec6.one = 1 := by simp [Vec6.eval, Vec6.one]

private lemma Vec6.eval_root {E : Type*} [Ring E] [Algebra (ZMod 2) E] (α : E) :
    Vec6.eval α Vec6.root = α := by simp [Vec6.eval, Vec6.root]

private lemma Vec6.eval_add {E : Type*} [Ring E] [Algebra (ZMod 2) E] (α : E) (a b : Vec6) :
    Vec6.eval α (Vec6.add a b) = Vec6.eval α a + Vec6.eval α b := by
  simp only [Vec6.eval, Vec6.add, map_add, add_mul]; abel

private lemma Vec6.eval_smul {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    (α : E) (r : ZMod 2) (a : Vec6) :
    Vec6.eval α (Vec6.smul r a) = algebraMap (ZMod 2) E r * Vec6.eval α a := by
  simp only [Vec6.eval, Vec6.smul, map_mul]; ring

private lemma Vec6.eval_mulX {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    {α : E} {t : Vec6} (ht : α ^ 6 = Vec6.eval α t) (a : Vec6) :
    Vec6.eval α (Vec6.mulX t a) = α * Vec6.eval α a := by
  rw [Vec6.eval] at ht; simp only [Vec6.eval, Vec6.mulX, map_add, map_mul]
  linear_combination -algebraMap (ZMod 2) E a.c5 * ht

private lemma Vec6.eval_mul {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    {α : E} {t : Vec6} (ht : α ^ 6 = Vec6.eval α t) (a b : Vec6) :
    Vec6.eval α (Vec6.mul t a b) = Vec6.eval α a * Vec6.eval α b := by
  dsimp only [Vec6.mul]; simp only [Vec6.eval_add, Vec6.eval_smul, Vec6.eval_mulX ht]
  simp only [Vec6.eval]; ring

private lemma Vec6.eval_pow {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    {α : E} {t : Vec6} (ht : α ^ 6 = Vec6.eval α t) (a : Vec6) {k : ℕ} (hk : k < 2 ^ 11) :
    Vec6.eval α (Vec6.pow t a k) = (Vec6.eval α a) ^ k :=
  map_powBin (Vec6.eval α) Vec6.one (Vec6.mul t) (Vec6.eval_one α)
    (Vec6.eval_mul ht) a 11 k hk

private lemma Vec6.eval_adjoinRoot_injective {f : (ZMod 2)[X]} (hdeg : f.natDegree = 6) :
    Function.Injective (Vec6.eval (E := AdjoinRoot f) (AdjoinRoot.root f)) := by
  intro a b hab
  let P : (ZMod 2)[X] := C (a.c0 - b.c0) + C (a.c1 - b.c1) * X + C (a.c2 - b.c2) * X ^ 2 +
    C (a.c3 - b.c3) * X ^ 3 + C (a.c4 - b.c4) * X ^ 4 + C (a.c5 - b.c5) * X ^ 5
  have hmk : AdjoinRoot.mk f P = 0 := by
    have h0 : Vec6.eval (AdjoinRoot.root f) a - Vec6.eval (AdjoinRoot.root f) b = 0 :=
      sub_eq_zero.mpr hab
    simp only [Vec6.eval] at h0
    simp only [P, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change algebraMap (ZMod 2) (AdjoinRoot f) (a.c0 - b.c0) +
        algebraMap (ZMod 2) (AdjoinRoot f) (a.c1 - b.c1) * AdjoinRoot.root f +
        algebraMap (ZMod 2) (AdjoinRoot f) (a.c2 - b.c2) * AdjoinRoot.root f ^ 2 +
        algebraMap (ZMod 2) (AdjoinRoot f) (a.c3 - b.c3) * AdjoinRoot.root f ^ 3 +
        algebraMap (ZMod 2) (AdjoinRoot f) (a.c4 - b.c4) * AdjoinRoot.root f ^ 4 +
        algebraMap (ZMod 2) (AdjoinRoot f) (a.c5 - b.c5) * AdjoinRoot.root f ^ 5 = 0
    simp only [map_sub]; linear_combination h0
  have hdvd : f ∣ P := AdjoinRoot.mk_eq_zero.mp hmk
  have hP0 : P = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hPdeg : P.natDegree ≤ 5 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 5))
      refine (natDegree_add_le _ _).trans
        (max_le ?_ ((natDegree_C_mul_X_pow_le _ 4).trans (by omega)))
      refine (natDegree_add_le _ _).trans
        (max_le ?_ ((natDegree_C_mul_X_pow_le _ 3).trans (by omega)))
      refine (natDegree_add_le _ _).trans
        (max_le ?_ ((natDegree_C_mul_X_pow_le _ 2).trans (by omega)))
      exact (natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    omega
  have hc0 := congrArg (fun q ↦ q.coeff 0) hP0; have hc1 := congrArg (fun q ↦ q.coeff 1) hP0
  have hc2 := congrArg (fun q ↦ q.coeff 2) hP0; have hc3 := congrArg (fun q ↦ q.coeff 3) hP0
  have hc4 := congrArg (fun q ↦ q.coeff 4) hP0; have hc5 := congrArg (fun q ↦ q.coeff 5) hP0
  simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero]
    at hc0 hc1 hc2 hc3 hc4 hc5
  have e0 : a.c0 = b.c0 := sub_eq_zero.mp (by simpa using hc0)
  have e1 : a.c1 = b.c1 := sub_eq_zero.mp (by simpa using hc1)
  have e2 : a.c2 = b.c2 := sub_eq_zero.mp (by simpa using hc2)
  have e3 : a.c3 = b.c3 := sub_eq_zero.mp (by simpa using hc3)
  have e4 : a.c4 = b.c4 := sub_eq_zero.mp (by simpa using hc4)
  have e5 : a.c5 = b.c5 := sub_eq_zero.mp (by simpa using hc5)
  cases a; cases b; simp only at e0 e1 e2 e3 e4 e5; congr

private lemma isPrimitiveRoot_of_prime_dvd {M : Type*} [CommMonoid M] {ζ : M} {N : ℕ}
    (hN : 0 < N) (hpow : ζ ^ N = 1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ N → ζ ^ (N / p) ≠ 1) : IsPrimitiveRoot ζ N := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have hdvd : orderOf ζ ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hpos : 0 < orderOf ζ := Nat.pos_of_dvd_of_pos hdvd hN
  by_contra hne
  have hq : 1 < N / orderOf ζ := by
    rcases hdvd with ⟨k, hk⟩
    have : k ≠ 0 := fun h ↦ by rw [hk, h, mul_zero] at hN; omega
    have : k ≠ 1 := fun h ↦ hne (by rw [hk, h, mul_one])
    rw [hk, Nat.mul_div_cancel_left _ hpos]; omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hq.ne'
  have hpN : p ∣ N := dvd_trans hpdvd (Nat.div_dvd_of_dvd hdvd)
  have hdvd_div : orderOf ζ ∣ N / p := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left _ hpos] at hpdvd
    rcases hpdvd with ⟨m, hm⟩
    have hN' : N = p * (orderOf ζ * m) := by rw [hk, hm]; ring
    rw [hN', Nat.mul_div_cancel_left _ hp.pos]; exact dvd_mul_right _ _
  exact hprime p hp hpN (orderOf_dvd_iff_pow_eq_one.mp hdvd_div)

private lemma linearIndependent_fin_of_dual {K : Type*} [CommRing K] {n : ℕ}
    (v w : Fin n → Fin n → K)
    (hdual : ∀ i j : Fin n, (∑ k : Fin n, w j k * v i k) = if i = j then 1 else 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : ∑ k : Fin n, w j k * (∑ i : Fin n, c i • v i) k = 0 := by rw [hc]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  have h1 : ∑ i : Fin n, c i * ∑ k : Fin n, w j k * v i k = 0 := by
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  simpa [hdual] using h1

private lemma monic_eq_one {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hd : q.natDegree = 1) : q = X + C (q.coeff 0) := by
  ext k; rcases k with _ | _ | k
  · simp
  · have hlead : q.coeff 1 = 1 := hd ▸ hq.leadingCoeff; simp [hlead]
  · simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < k + 2 by omega), coeff_X]

private lemma monic_eq_two {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hd : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext k; rcases k with _ | _ | _ | k
  · simp
  · simp
  · simpa [coeff_X_pow] using (hd ▸ hq.leadingCoeff : q.coeff 2 = 1)
  · simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < k + 3 by omega), coeff_X_pow]

private lemma monic_eq_three {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hd : q.natDegree = 3) :
    q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext k; rcases k with _ | _ | _ | _ | k
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simpa [coeff_X_pow] using (hd ▸ hq.leadingCoeff : q.coeff 3 = 1)
  · simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < k + 4 by omega), coeff_X_pow]

private lemma monic_eq_four {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hd : q.natDegree = 4) :
    q = X ^ 4 + C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 +
      C (q.coeff 1) * X + C (q.coeff 0) := by
  ext k; rcases k with _ | _ | _ | _ | _ | k
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simpa [coeff_X_pow] using (hd ▸ hq.leadingCoeff : q.coeff 4 = 1)
  · simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < k + 5 by omega), coeff_X_pow]

private lemma irreducible_deg4_of {R : Type*} [Field R] {f : R[X]}
    (hmon : f.Monic) (hdeg : f.natDegree = 4) (hroot : ∀ x : R, f.eval x ≠ 0)
    (hquad : ∀ a₁ a₀ b₁ b₀ : R, ¬ (a₁ + b₁ = f.coeff 3 ∧ a₀ + b₀ + a₁ * b₁ = f.coeff 2 ∧
      a₁ * b₀ + a₀ * b₁ = f.coeff 1 ∧ a₀ * b₀ = f.coeff 0)) : Irreducible f := by
  rw [Monic.irreducible_iff_natDegree' hmon]
  refine ⟨fun h1 ↦ ?_, fun g h hg hh hmul hmem ↦ ?_⟩
  · have := congrArg Polynomial.natDegree h1; rw [hdeg, natDegree_one] at this; omega
  have hsum : g.natDegree + h.natDegree = 4 := by
    rw [← natDegree_mul hg.ne_zero hh.ne_zero, hmul, hdeg]
  rw [hdeg] at hmem; simp only [Finset.mem_Ioc] at hmem
  have hlo : 0 < h.natDegree := hmem.1
  have hhi : h.natDegree ≤ 2 := hmem.2
  interval_cases hd : h.natDegree
  · rw [monic_eq_one hh hd] at hmul
    have hz : (X + C (h.coeff 0)).eval (-h.coeff 0) = 0 := by
      rw [eval_add, eval_X, eval_C, neg_add_cancel]
    exact hroot (-h.coeff 0) (by rw [← hmul, eval_mul, hz, mul_zero])
  · have hg2 : g.natDegree = 2 := by omega
    rw [monic_eq_two hg hg2, monic_eq_two hh hd] at hmul
    have hmul' : X ^ 4 + C (g.coeff 1 + h.coeff 1) * X ^ 3 +
        C (g.coeff 0 + h.coeff 0 + g.coeff 1 * h.coeff 1) * X ^ 2 +
        C (g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1) * X + C (g.coeff 0 * h.coeff 0) = f := by
      rw [← hmul]; simp only [map_add, map_mul]; ring
    have c0 := congrArg (fun p ↦ p.coeff 0) hmul'; have c1 := congrArg (fun p ↦ p.coeff 1) hmul'
    have c2 := congrArg (fun p ↦ p.coeff 2) hmul'; have c3 := congrArg (fun p ↦ p.coeff 3) hmul'
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at c0 c1 c2 c3
    exact hquad (g.coeff 1) (g.coeff 0) (h.coeff 1) (h.coeff 0)
      ⟨by simpa using c3, by simpa using c2, by simpa using c1, by simpa using c0⟩

private lemma exists_witness_zmod_deg4 {p : ℕ} [Fact p.Prime]
    {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hq : Nat.card F = p) (hn : Module.finrank F E = 4)
    {poly : (ZMod p)[X]} (hmon : poly.Monic) (hdeg : poly.natDegree = 4) (hirr : Irreducible poly)
    (t : Vec4 p) (ht : ∀ α : AdjoinRoot poly, α = AdjoinRoot.root poly → α ^ 4 = Vec4.eval α t)
    (basis dual : Fin 4 → Vec4 p)
    (hdual : ∀ i j : Fin 4, (dual j).dot (basis i) = if i = j then 1 else 0)
    (hpowN : Vec4.pow t (Vec4.root p) (p ^ 4 - 1) = Vec4.one p)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ p ^ 4 - 1 →
      Vec4.pow t (Vec4.root p) ((p ^ 4 - 1) / q) ≠ Vec4.one p)
    (hb0 : basis 0 = Vec4.root p) (hb1 : basis 1 = Vec4.pow t (Vec4.root p) p)
    (hb2 : basis 2 = Vec4.pow t (Vec4.root p) (p ^ 2))
    (hb3 : basis 3 = Vec4.pow t (Vec4.root p) (p ^ 3))
    (hp_lt : p ^ 3 < 2 ^ 11) (hN_lt : p ^ 4 - 1 < 2 ^ 11) :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  have _ : Fact (Irreducible poly) := ⟨hirr⟩
  let E' := AdjoinRoot poly
  let α' : E' := AdjoinRoot.root poly
  have _ : Module.Finite (ZMod p) E' := hmon.finite_adjoinRoot
  have _ : Finite E' := Module.finite_of_finite (ZMod p)
  have hdegE' : Module.finrank (ZMod p) E' = 4 := by
    have hpb := (AdjoinRoot.powerBasis hirr.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim, hdeg] at hpb; exact hpb
  have hcardE' : Nat.card E' = p ^ 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := E'), Nat.card_zmod, hdegE']
  have htail : α' ^ 4 = Vec4.eval α' t := ht α' rfl
  have heval_inj := Vec4.eval_adjoinRoot_injective hdeg
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hN_pos : 0 < p ^ 4 - 1 := by
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    have : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left this 4
    omega
  have hpow_full : α' ^ (p ^ 4 - 1) = 1 := by
    rw [← Vec4.eval_root (p := p) α', ← Vec4.eval_pow htail _ hN_lt, hpowN, Vec4.eval_one]
  have hprim' : IsPrimitiveRoot α' (Nat.card E' - 1) := by
    rw [hcardE']
    refine isPrimitiveRoot_of_prime_dvd hN_pos hpow_full fun q hq hqdvd ↦ ?_
    have hlt_q : (p ^ 4 - 1) / q < 2 ^ 11 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    rw [← Vec4.eval_root (p := p) α', ← Vec4.eval_pow htail _ hlt_q, ← Vec4.eval_one (p := p) α']
    exact heval_inj.ne (hprime q hq hqdvd)
  have hliVec := linearIndependent_fin_of_dual (fun i ↦ (basis i).toFun)
    (fun j ↦ (dual j).toFun) fun i j ↦ by rw [← Vec4.dot_eq_sum]; exact hdual i j
  have hnorm' : IsNormalElement (ZMod p) α' := by
    rw [isNormalElement_def, Fintype.linearIndependent_iff]
    intro g hg
    rw [← (finCongr hdegE'.symm).sum_comp
      (fun i ↦ g i • frobeniusOrbitTuple (ZMod p) E' (Module.finrank (ZMod p) E') α' i)] at hg
    let g0 := g (finCongr hdegE'.symm 0); let g1 := g (finCongr hdegE'.symm 1)
    let g2 := g (finCongr hdegE'.symm 2); let g3 := g (finCongr hdegE'.symm 3)
    have hp1_lt : p < 2 ^ 11 := lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hp_lt
    have hp2_lt : p ^ 2 < 2 ^ 11 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hp_pos (by omega)) hp_lt
    have ev0 : Vec4.eval α' (basis 0) = α' := by rw [hb0, Vec4.eval_root]
    have ev1 : Vec4.eval α' (basis 1) = α' ^ p := by
      rw [hb1, Vec4.eval_pow htail _ hp1_lt, Vec4.eval_root]
    have ev2 : Vec4.eval α' (basis 2) = α' ^ p ^ 2 := by
      rw [hb2, Vec4.eval_pow htail _ hp2_lt, Vec4.eval_root]
    have ev3 : Vec4.eval α' (basis 3) = α' ^ p ^ 3 := by
      rw [hb3, Vec4.eval_pow htail _ hp_lt, Vec4.eval_root]
    have hg_eval : g0 • Vec4.eval α' (basis 0) + g1 • Vec4.eval α' (basis 1) +
        g2 • Vec4.eval α' (basis 2) + g3 • Vec4.eval α' (basis 3) = 0 := by
      rw [Fin.sum_univ_four] at hg
      simpa [ev0, ev1, ev2, ev3, frobeniusOrbitTuple_apply, ZMod.card, g0, g1, g2, g3] using hg
    let coeffs : Fin 4 → ZMod p | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3
    let comb : Vec4 p :=
      ⟨coeffs 0 * (basis 0).c0 + coeffs 1 * (basis 1).c0 +
         coeffs 2 * (basis 2).c0 + coeffs 3 * (basis 3).c0,
       coeffs 0 * (basis 0).c1 + coeffs 1 * (basis 1).c1 +
         coeffs 2 * (basis 2).c1 + coeffs 3 * (basis 3).c1,
       coeffs 0 * (basis 0).c2 + coeffs 1 * (basis 1).c2 +
         coeffs 2 * (basis 2).c2 + coeffs 3 * (basis 3).c2,
       coeffs 0 * (basis 0).c3 + coeffs 1 * (basis 1).c3 +
         coeffs 2 * (basis 2).c3 + coeffs 3 * (basis 3).c3⟩
    have hcomb_eval : Vec4.eval α' comb =
        g0 • Vec4.eval α' (basis 0) + g1 • Vec4.eval α' (basis 1) +
          g2 • Vec4.eval α' (basis 2) + g3 • Vec4.eval α' (basis 3) := by
      simp only [comb, Vec4.eval, map_add, map_mul, Algebra.smul_def, coeffs]; ring
    have hcomb_zero : comb = ⟨0, 0, 0, 0⟩ := by
      apply heval_inj; rw [hcomb_eval, hg_eval]; simp [Vec4.eval]
    have hsumVec : ∑ i : Fin 4, coeffs i • (basis i).toFun = 0 := by
      ext k; have hk := congrArg (fun v : Vec4 p ↦ v.toFun k) hcomb_zero
      fin_cases k <;> simpa [comb, Vec4.toFun, Fin.sum_univ_four] using hk
    have hcz := Fintype.linearIndependent_iff.mp hliVec coeffs hsumVec
    intro i; rw [← (finCongr hdegE'.symm).apply_symm_apply i]
    generalize (finCongr hdegE'.symm).symm i = j
    fin_cases j
    · exact hcz 0
    · exact hcz 1
    · exact hcz 2
    · exact hcz 3
  have hF_eq : Fintype.card F = Fintype.card (ZMod p) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hq, Nat.card_zmod]
  have hcard_eq : Nat.card E = Nat.card E' := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hn, hcardE']
  exact exists_isPrimitiveRoot_and_isNormalElement_of_ringEquiv
    (ringEquivOfCardEq hF_eq) hcard_eq ⟨α', hprim', hnorm'⟩

end Helpers

/-! ### 3. Witness for $q = 4$, $n = 3$ via $X^6 + X + 1 \in \mathbb{F}_2[X]$ -/

section CardFourFinrankThree

private noncomputable def poly2 : (ZMod 2)[X] := X ^ 6 + X + 1

private def tail2 : Vec6 := ⟨1, 1, 0, 0, 0, 0⟩

private def dual2 : Fin 6 → Vec6 :=
  ![ ⟨1, 1, 0, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0⟩,
     ⟨0, 0, 1, 0, 0, 1⟩, ⟨1, 0, 1, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩ ]

private def basis2 : Fin 6 → Vec6 :=
  let w := tail2.pow Vec6.root 21
  let a4 := tail2.pow Vec6.root 4
  let a16 := tail2.pow Vec6.root 16
  ![Vec6.root, tail2.mul w Vec6.root, a4, tail2.mul w a4, a16, tail2.mul w a16]

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private lemma zmod2_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_no_root : ∀ x : ZMod 2, x ^ 6 + x + 1 ≠ 0 := by decide

private lemma zmod2_mul_one : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide

private lemma zmod2_add_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

private lemma zmod2_no_deg2 : ∀ a₃ a₂ a₁ : ZMod 2,
    ¬ (1 + a₃ * a₃ + a₂ = 0 ∧ a₃ * 1 + a₂ * a₃ + a₁ = 0 ∧
      a₂ * 1 + a₁ * a₃ + 1 = 0 ∧ a₁ * 1 + 1 * a₃ = 1) := by decide

private lemma zmod2_no_deg3 : ∀ a₂ a₁ b₁ : ZMod 2,
    ¬ (a₁ + b₁ + a₂ * a₂ = 0 ∧ 1 + 1 + a₂ * b₁ + a₁ * a₂ = 0 ∧
      a₂ * 1 + 1 * a₂ + a₁ * b₁ = 0 ∧ a₁ * 1 + 1 * b₁ = 1) := by decide

private lemma poly2_pow63 : tail2.pow Vec6.root 63 = Vec6.one := by decide

private lemma poly2_pow21_ne : tail2.pow Vec6.root 21 ≠ Vec6.one := by decide

private lemma poly2_pow9_ne : tail2.pow Vec6.root 9 ≠ Vec6.one := by decide

private lemma dual2_orth : ∀ i j : Fin 6,
    (dual2 j).dot (basis2 i) = if i = j then 1 else 0 := by decide

private lemma natDegree_poly2 : poly2.natDegree = 6 := by
  rw [poly2, add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]; exact (natDegree_add_le _ _).trans_lt (by simp)

private lemma monic_poly2 : poly2.Monic := by
  rw [poly2, add_assoc]; refine (monic_X_pow 6).add_of_left ?_
  rw [degree_X_pow]; exact (degree_add_le _ _).trans_lt (max_lt (by simp) (by simp))

private lemma irreducible_poly2 : Irreducible poly2 := by
  rw [Monic.irreducible_iff_natDegree' monic_poly2]
  refine ⟨fun h1 ↦ ?_, fun g h hg hh hmul hmem ↦ ?_⟩
  · have := congrArg Polynomial.natDegree h1; rw [natDegree_poly2, natDegree_one] at this; omega
  have hsum : g.natDegree + h.natDegree = 6 := by
    rw [← natDegree_mul hg.ne_zero hh.ne_zero, hmul, natDegree_poly2]
  rw [natDegree_poly2] at hmem; simp only [Finset.mem_Ioc] at hmem
  have hlo : 0 < h.natDegree := hmem.1; have hhi : h.natDegree ≤ 3 := hmem.2
  interval_cases hd : h.natDegree
  · rw [monic_eq_one hh hd] at hmul
    have hz : (X + C (h.coeff 0)).eval (-h.coeff 0) = 0 := by
      rw [eval_add, eval_X, eval_C, neg_add_cancel]
    exact zmod2_no_root (-h.coeff 0) (by simpa [poly2] using (by rw [← hmul, eval_mul, hz,
      mul_zero] : poly2.eval (-h.coeff 0) = 0))
  · have hg4 : g.natDegree = 4 := by omega
    rw [monic_eq_four hg hg4, monic_eq_two hh hd] at hmul
    have hmul' : X ^ 6 + C (h.coeff 1 + g.coeff 3) * X ^ 5 +
        C (h.coeff 0 + g.coeff 3 * h.coeff 1 + g.coeff 2) * X ^ 4 +
        C (g.coeff 3 * h.coeff 0 + g.coeff 2 * h.coeff 1 + g.coeff 1) * X ^ 3 +
        C (g.coeff 2 * h.coeff 0 + g.coeff 1 * h.coeff 1 + g.coeff 0) * X ^ 2 +
        C (g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1) * X +
        C (g.coeff 0 * h.coeff 0) = poly2 := by
      rw [← hmul]; simp only [map_add, map_mul]; ring
    have c0 := congrArg (fun p ↦ p.coeff 0) hmul'; have c1 := congrArg (fun p ↦ p.coeff 1) hmul'
    have c2 := congrArg (fun p ↦ p.coeff 2) hmul'; have c3 := congrArg (fun p ↦ p.coeff 3) hmul'
    have c4 := congrArg (fun p ↦ p.coeff 4) hmul'; have c5 := congrArg (fun p ↦ p.coeff 5) hmul'
    simp only [poly2, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one]
      at c0 c1 c2 c3 c4 c5
    have h01 := zmod2_mul_one _ _ (by simpa using c0)
    have h5' := zmod2_add_zero _ _ (by simpa using c5)
    exact zmod2_no_deg2 (g.coeff 3) (g.coeff 2) (g.coeff 1)
      ⟨by simpa [h01.1, h01.2, h5'] using c4, by simpa [h01.1, h01.2, h5'] using c3,
       by simpa [h01.1, h01.2, h5'] using c2, by simpa [h01.1, h01.2, h5'] using c1⟩
  · have hg3 : g.natDegree = 3 := by omega
    rw [monic_eq_three hg hg3, monic_eq_three hh hd] at hmul
    have hmul' : X ^ 6 + C (g.coeff 2 + h.coeff 2) * X ^ 5 +
        C (g.coeff 1 + h.coeff 1 + g.coeff 2 * h.coeff 2) * X ^ 4 +
        C (g.coeff 0 + h.coeff 0 + g.coeff 2 * h.coeff 1 + g.coeff 1 * h.coeff 2) * X ^ 3 +
        C (g.coeff 2 * h.coeff 0 + g.coeff 0 * h.coeff 2 + g.coeff 1 * h.coeff 1) * X ^ 2 +
        C (g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1) * X +
        C (g.coeff 0 * h.coeff 0) = poly2 := by
      rw [← hmul]; simp only [map_add, map_mul]; ring
    have c0 := congrArg (fun p ↦ p.coeff 0) hmul'; have c1 := congrArg (fun p ↦ p.coeff 1) hmul'
    have c2 := congrArg (fun p ↦ p.coeff 2) hmul'; have c3 := congrArg (fun p ↦ p.coeff 3) hmul'
    have c4 := congrArg (fun p ↦ p.coeff 4) hmul'; have c5 := congrArg (fun p ↦ p.coeff 5) hmul'
    simp only [poly2, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one]
      at c0 c1 c2 c3 c4 c5
    have h01 := zmod2_mul_one _ _ (by simpa using c0)
    have h5' := zmod2_add_zero _ _ (by simpa using c5)
    exact zmod2_no_deg3 (g.coeff 2) (g.coeff 1) (h.coeff 1)
      ⟨by simpa [h01.1, h01.2, h5'] using c4, by simpa [h01.1, h01.2, h5'] using c3,
       by simpa [h01.1, h01.2, h5'] using c2, by simpa [h01.1, h01.2, h5'] using c1⟩

/-- Witness for `q = 4`, `n = 3`: every field extension $E / F$ with $|F| = 4$ and $[E : F] = 3$
contains an element that is simultaneously primitive and normal over $F$. -/
theorem exists_isPrimitiveRoot_and_isNormalElement_of_card_four_finrank_three
    (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hq : Nat.card F = 4) (hn : Module.finrank F E = 3) :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  have _ : Fact (Irreducible poly2) := ⟨irreducible_poly2⟩
  let E' := AdjoinRoot poly2
  let α' : E' := AdjoinRoot.root poly2
  have _ : Module.Finite (ZMod 2) E' := monic_poly2.finite_adjoinRoot
  have _ : Finite E' := Module.finite_of_finite (ZMod 2)
  have hdegE' : Module.finrank (ZMod 2) E' = 6 := by
    have hpb := (AdjoinRoot.powerBasis irreducible_poly2.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim, natDegree_poly2] at hpb; exact hpb
  have hcardE' : Nat.card E' = 64 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E'), Nat.card_zmod, hdegE']; rfl
  let F' := IntermediateField.frobeniusPow (ZMod 2) E' 2
  have _ : Finite F' := Subtype.finite
  have _ : Fintype F' := Fintype.ofFinite F'
  have hdegF'2 : Module.finrank (ZMod 2) F' = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hdegE']; exact ⟨3, rfl⟩)
  have hcardF' : Nat.card F' = 4 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (by rw [hdegE']; exact ⟨3, rfl⟩),
      Nat.card_zmod]; rfl
  have hdegF'E' : Module.finrank F' E' = 3 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) F' E'; rw [hdegF'2, hdegE'] at hmul; omega
  have htail : α' ^ 6 = Vec6.eval α' tail2 := by
    have hroot : α' ^ 6 + α' + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root poly2
      rw [poly2, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at h; exact h
    have h2 : (2 : E') = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E') 2, zmod2_two_eq_zero, map_zero]
    have h6 : α' ^ 6 = α' + 1 := by linear_combination hroot - (α' + 1) * h2
    rw [h6, Vec6.eval]; simp [tail2]; ring
  have heval_inj := Vec6.eval_adjoinRoot_injective natDegree_poly2
  have h63 : α' ^ 63 = 1 := by
    rw [← Vec6.eval_root α', ← Vec6.eval_pow htail _ (by omega), poly2_pow63, Vec6.eval_one]
  have h21 : α' ^ 21 ≠ 1 := by
    rw [← Vec6.eval_root α', ← Vec6.eval_pow htail _ (by omega), ← Vec6.eval_one α']
    exact heval_inj.ne poly2_pow21_ne
  have h9 : α' ^ 9 ≠ 1 := by
    rw [← Vec6.eval_root α', ← Vec6.eval_pow htail _ (by omega), ← Vec6.eval_one α']
    exact heval_inj.ne poly2_pow9_ne
  have hprim' : IsPrimitiveRoot α' (Nat.card E' - 1) := by
    rw [show Nat.card E' - 1 = 63 by rw [hcardE']]
    refine isPrimitiveRoot_of_prime_dvd (by omega) h63 fun p hp hpdvd ↦ ?_
    rw [show (63 : ℕ) = 3 ^ 2 * 7 from rfl, hp.dvd_mul] at hpdvd
    rcases hpdvd with hp3 | hp7
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp3)]; exact h21
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp7]; exact h9
  have hω_mem : α' ^ 21 ∈ F' := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
    calc (α' ^ 21) ^ 2 ^ 2 = α' ^ 63 * α' ^ 21 := by ring
      _ = α' ^ 21 := by rw [h63, one_mul]
  let ω : F' := ⟨α' ^ 21, hω_mem⟩
  have hliF' : LinearIndependent (ZMod 2) ![ (1 : F'), ω ] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : (c 0 • (1 : F') + c 1 • ω : E') = 0 := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
    have hne : c 0 = 0 ∧ c 1 = 0 := by
      rcases zmod2_zero_or_one (c 0) with hc0 | hc0 <;>
        rcases zmod2_zero_or_one (c 1) with hc1 | hc1
      · exact ⟨hc0, hc1⟩
      · rw [hc0, hc1, zero_smul, one_smul, zero_add] at hc'
        exact (pow_ne_zero 21 (hprim'.ne_zero (by omega)) hc').elim
      · rw [hc0, hc1, one_smul, zero_smul, add_zero] at hc'
        exact (one_ne_zero hc').elim
      · rw [hc0, hc1, one_smul, one_smul] at hc'
        have h2 : (2 : E') = 0 := by
          rw [← map_ofNat (algebraMap (ZMod 2) E') 2, zmod2_two_eq_zero, map_zero]
        have hc'' : (1 : E') + α' ^ 21 = 0 := hc'
        exact (h21 (by linear_combination hc'' - h2)).elim
    intro i; fin_cases i
    · exact hne.1
    · exact hne.2
  have hspanF' : Submodule.span (ZMod 2) (Set.range ![ (1 : F'), ω ]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hliF').trans (by rw [Fintype.card_fin, hdegF'2]))
  have hdecomp : ∀ x : F', ∃ a b : ZMod 2, (x : E') =
      algebraMap (ZMod 2) E' a + algebraMap (ZMod 2) E' b * α' ^ 21 := fun x ↦ by
    have hx : x ∈ Submodule.span (ZMod 2) (Set.range ![ (1 : F'), ω ]) :=
      hspanF' ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    exact ⟨c 0, c 1, by simp [Finsupp.sum_fintype, Fin.sum_univ_two, Algebra.smul_def, ω]⟩
  have hliVec := linearIndependent_fin_of_dual (fun i ↦ (basis2 i).toFun)
    (fun j ↦ (dual2 j).toFun) fun i j ↦ by rw [← Vec6.dot_eq_sum]; exact dual2_orth i j
  have hnorm' : IsNormalElement F' α' := by
    rw [isNormalElement_def, Fintype.linearIndependent_iff]; intro g hg
    rw [← (finCongr hdegF'E'.symm).sum_comp
      (fun i ↦ g i • frobeniusOrbitTuple F' E' (Module.finrank F' E') α' i)] at hg
    let g0 := g (finCongr hdegF'E'.symm 0); let g1 := g (finCongr hdegF'E'.symm 1)
    let g2 := g (finCongr hdegF'E'.symm 2)
    obtain ⟨a0, b0, h0⟩ := hdecomp g0; obtain ⟨a1, b1, h1⟩ := hdecomp g1
    obtain ⟨a2, b2, h2⟩ := hdecomp g2
    have hg_eval : (g0 : E') * α' + (g1 : E') * α' ^ 4 + (g2 : E') * α' ^ 16 = 0 := by
      have hcardF'_eq : Fintype.card F' = 4 := by rw [← Nat.card_eq_fintype_card, hcardF']
      rw [Fin.sum_univ_three] at hg
      simpa [frobeniusOrbitTuple_apply, Algebra.smul_def, hcardF'_eq, g0, g1, g2] using hg
    let coeffs : Fin 6 → ZMod 2 | 0 => a0 | 1 => b0 | 2 => a1 | 3 => b1 | 4 => a2 | 5 => b2
    let comb : Vec6 :=
      ⟨coeffs 0 * (basis2 0).c0 + coeffs 1 * (basis2 1).c0 + coeffs 2 * (basis2 2).c0 +
         coeffs 3 * (basis2 3).c0 + coeffs 4 * (basis2 4).c0 + coeffs 5 * (basis2 5).c0,
       coeffs 0 * (basis2 0).c1 + coeffs 1 * (basis2 1).c1 + coeffs 2 * (basis2 2).c1 +
         coeffs 3 * (basis2 3).c1 + coeffs 4 * (basis2 4).c1 + coeffs 5 * (basis2 5).c1,
       coeffs 0 * (basis2 0).c2 + coeffs 1 * (basis2 1).c2 + coeffs 2 * (basis2 2).c2 +
         coeffs 3 * (basis2 3).c2 + coeffs 4 * (basis2 4).c2 + coeffs 5 * (basis2 5).c2,
       coeffs 0 * (basis2 0).c3 + coeffs 1 * (basis2 1).c3 + coeffs 2 * (basis2 2).c3 +
         coeffs 3 * (basis2 3).c3 + coeffs 4 * (basis2 4).c3 + coeffs 5 * (basis2 5).c3,
       coeffs 0 * (basis2 0).c4 + coeffs 1 * (basis2 1).c4 + coeffs 2 * (basis2 2).c4 +
         coeffs 3 * (basis2 3).c4 + coeffs 4 * (basis2 4).c4 + coeffs 5 * (basis2 5).c4,
       coeffs 0 * (basis2 0).c5 + coeffs 1 * (basis2 1).c5 + coeffs 2 * (basis2 2).c5 +
         coeffs 3 * (basis2 3).c5 + coeffs 4 * (basis2 4).c5 + coeffs 5 * (basis2 5).c5⟩
    have hcomb_eval : Vec6.eval α' comb = 0 := by
      have hw : Vec6.eval α' (tail2.pow Vec6.root 21) = α' ^ 21 := by
        rw [Vec6.eval_pow htail _ (by omega), Vec6.eval_root]
      have ha4 : Vec6.eval α' (tail2.pow Vec6.root 4) = α' ^ 4 := by
        rw [Vec6.eval_pow htail _ (by omega), Vec6.eval_root]
      have ha16 : Vec6.eval α' (tail2.pow Vec6.root 16) = α' ^ 16 := by
        rw [Vec6.eval_pow htail _ (by omega), Vec6.eval_root]
      have hb0 : Vec6.eval α' (basis2 0) = α' := Vec6.eval_root α'
      have hb1 : Vec6.eval α' (basis2 1) = α' ^ 21 * α' := by
        change Vec6.eval α' (tail2.mul (tail2.pow Vec6.root 21) Vec6.root) = _
        rw [Vec6.eval_mul htail, hw, Vec6.eval_root]
      have hb3 : Vec6.eval α' (basis2 3) = α' ^ 21 * α' ^ 4 := by
        change Vec6.eval α' (tail2.mul (tail2.pow Vec6.root 21) (tail2.pow Vec6.root 4)) = _
        rw [Vec6.eval_mul htail, hw, ha4]
      have hb5 : Vec6.eval α' (basis2 5) = α' ^ 21 * α' ^ 16 := by
        change Vec6.eval α' (tail2.mul (tail2.pow Vec6.root 21) (tail2.pow Vec6.root 16)) = _
        rw [Vec6.eval_mul htail, hw, ha16]
      have hsplit : Vec6.eval α' comb =
          algebraMap (ZMod 2) E' (coeffs 0) * Vec6.eval α' (basis2 0) +
          algebraMap (ZMod 2) E' (coeffs 1) * Vec6.eval α' (basis2 1) +
          algebraMap (ZMod 2) E' (coeffs 2) * Vec6.eval α' (basis2 2) +
          algebraMap (ZMod 2) E' (coeffs 3) * Vec6.eval α' (basis2 3) +
          algebraMap (ZMod 2) E' (coeffs 4) * Vec6.eval α' (basis2 4) +
          algebraMap (ZMod 2) E' (coeffs 5) * Vec6.eval α' (basis2 5) := by
        simp only [comb, Vec6.eval, map_add, map_mul]; ring
      rw [hsplit, hb0, hb1, show basis2 2 = tail2.pow Vec6.root 4 from rfl, ha4, hb3,
        show basis2 4 = tail2.pow Vec6.root 16 from rfl, ha16, hb5]
      change algebraMap (ZMod 2) E' a0 * α' + algebraMap (ZMod 2) E' b0 * (α' ^ 21 * α') +
        algebraMap (ZMod 2) E' a1 * α' ^ 4 + algebraMap (ZMod 2) E' b1 * (α' ^ 21 * α' ^ 4) +
        algebraMap (ZMod 2) E' a2 * α' ^ 16 + algebraMap (ZMod 2) E' b2 * (α' ^ 21 * α' ^ 16) = 0
      rw [← hg_eval, h0, h1, h2]; ring
    have hcomb_zero : comb = ⟨0, 0, 0, 0, 0, 0⟩ := by
      apply heval_inj; rw [hcomb_eval]; simp [Vec6.eval]
    have hsumVec : ∑ i : Fin 6, coeffs i • (basis2 i).toFun = 0 := by
      ext k; have hk := congrArg (fun v : Vec6 ↦ v.toFun k) hcomb_zero
      fin_cases k <;> simpa [comb, Vec6.toFun, Fin.sum_univ_six] using hk
    have hcz := Fintype.linearIndependent_iff.mp hliVec coeffs hsumVec
    intro i; rw [← (finCongr hdegF'E'.symm).apply_symm_apply i]
    generalize (finCongr hdegF'E'.symm).symm i = j
    fin_cases j <;> apply Subtype.ext
    · change (g0 : E') = 0
      rw [h0, show a0 = 0 from hcz 0, show b0 = 0 from hcz 1, map_zero, zero_mul, add_zero]
    · change (g1 : E') = 0
      rw [h1, show a1 = 0 from hcz 2, show b1 = 0 from hcz 3, map_zero, zero_mul, add_zero]
    · change (g2 : E') = 0
      rw [h2, show a2 = 0 from hcz 4, show b2 = 0 from hcz 5, map_zero, zero_mul, add_zero]
  have hF_eq : Fintype.card F = Fintype.card F' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hq, hcardF']
  have hcard_eq : Nat.card E = Nat.card E' := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hn, hcardE']; rfl
  exact exists_isPrimitiveRoot_and_isNormalElement_of_ringEquiv
    (ringEquivOfCardEq hF_eq) hcard_eq ⟨α', hprim', hnorm'⟩

end CardFourFinrankThree

/-! ### 4. Witness for $q = 3$, $n = 4$ via $X^4 + X^3 + 2 \in \mathbb{F}_3[X]$ -/

section CardThreeFinrankFour

private noncomputable def poly3 : (ZMod 3)[X] := X ^ 4 + X ^ 3 + 2

private def tail3 : Vec4 3 := ⟨1, 0, 0, 2⟩

private def dual3 : Fin 4 → Vec4 3 :=
  ![ ⟨2, 1, 2, 0⟩, ⟨2, 0, 1, 1⟩, ⟨2, 0, 2, 0⟩, ⟨2, 0, 0, 0⟩ ]

private def basis3 : Fin 4 → Vec4 3 :=
  ![Vec4.root 3, tail3.pow (Vec4.root 3) 3, tail3.pow (Vec4.root 3) 9, tail3.pow (Vec4.root 3) 27]

private lemma zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by decide

private lemma zmod3_no_root : ∀ x : ZMod 3, x ^ 4 + x ^ 3 + 2 ≠ 0 := by decide

private lemma zmod3_no_quad : ∀ a₁ a₀ b₁ b₀ : ZMod 3,
    ¬ (a₁ + b₁ = 1 ∧ a₀ + b₀ + a₁ * b₁ = 0 ∧ a₁ * b₀ + a₀ * b₁ = 0 ∧ a₀ * b₀ = 2) := by decide

private lemma poly3_pow80 : tail3.pow (Vec4.root 3) 80 = Vec4.one 3 := by decide

private lemma poly3_pow40_ne : tail3.pow (Vec4.root 3) 40 ≠ Vec4.one 3 := by decide

private lemma poly3_pow16_ne : tail3.pow (Vec4.root 3) 16 ≠ Vec4.one 3 := by decide

private lemma dual3_orth : ∀ i j : Fin 4,
    (dual3 j).dot (basis3 i) = if i = j then 1 else 0 := by decide

private lemma natDegree_poly3 : poly3.natDegree = 4 := by
  rw [poly3, add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  have h2 : (2 : (ZMod 3)[X]).natDegree = 0 := by rw [← map_ofNat C 2, natDegree_C]
  exact (natDegree_add_le _ _).trans_lt (max_lt (by simp) (by omega))

private lemma monic_poly3 : poly3.Monic := by
  rw [poly3, add_assoc]; refine (monic_X_pow 4).add_of_left ?_; rw [degree_X_pow]
  have h2 : (2 : (ZMod 3)[X]).degree ≤ (0 : ℕ) := by rw [← map_ofNat C 2]; exact degree_C_le
  exact (degree_add_le _ _).trans_lt
    (max_lt (by rw [degree_X_pow]; exact_mod_cast (by omega : 3 < 4))
      (h2.trans_lt (by exact_mod_cast (by omega : 0 < 4))))

private lemma irreducible_poly3 : Irreducible poly3 := by
  refine irreducible_deg4_of monic_poly3 natDegree_poly3
    (fun x ↦ by simpa [poly3, eval_ofNat] using zmod3_no_root x) ?_
  intro a₁ a₀ b₁ b₀ ⟨c3, c2, c1, c0⟩
  rw [poly3, ← map_ofNat C 2] at c3 c2 c1 c0
  simp only [coeff_add, coeff_X_pow, coeff_C] at c3 c2 c1 c0
  exact zmod3_no_quad a₁ a₀ b₁ b₀ ⟨by simpa using c3, by simpa using c2,
    by simpa using c1, by simpa using c0⟩

/-- Witness for `q = 3`, `n = 4`: every field extension $E / F$ with $|F| = 3$ and $[E : F] = 4$
contains an element that is simultaneously primitive and normal over $F$. -/
theorem exists_isPrimitiveRoot_and_isNormalElement_of_card_three_finrank_four
    (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hq : Nat.card F = 3) (hn : Module.finrank F E = 4) :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  refine exists_witness_zmod_deg4 hq hn monic_poly3 natDegree_poly3 irreducible_poly3
    tail3 (fun α hα ↦ ?_) basis3 dual3 dual3_orth poly3_pow80 (fun q hq_p hqdvd ↦ ?_)
    rfl rfl rfl rfl (by decide) (by decide)
  · subst hα
    have hroot : (AdjoinRoot.root poly3) ^ 4 + (AdjoinRoot.root poly3) ^ 3 + 2 = 0 := by
      have h := AdjoinRoot.eval₂_root poly3
      rw [poly3, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X_pow,
        ← map_ofNat C 2, eval₂_C, map_ofNat] at h; exact h
    have h3 : (3 : AdjoinRoot poly3) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 3) (AdjoinRoot poly3)) 3, zmod3_three_eq_zero, map_zero]
    have h4 : (AdjoinRoot.root poly3) ^ 4 = 2 * (AdjoinRoot.root poly3) ^ 3 + 1 := by
      linear_combination hroot - ((AdjoinRoot.root poly3) ^ 3 + 1) * h3
    rw [h4, Vec4.eval]; simp [tail3, map_ofNat]; ring
  · rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 from rfl, hq_p.dvd_mul] at hqdvd
    rcases hqdvd with h2 | h5
    · rw [(Nat.prime_dvd_prime_iff_eq hq_p (by decide)).mp (hq_p.dvd_of_dvd_pow h2)]
      exact poly3_pow40_ne
    · rw [(Nat.prime_dvd_prime_iff_eq hq_p (by decide)).mp h5]; exact poly3_pow16_ne

end CardThreeFinrankFour

/-! ### 5. Witness for $q = 5$, $n = 4$ via $X^4 + 4 X^3 + X + 2 \in \mathbb{F}_5[X]$ -/

section CardFiveFinrankFour

private lemma zmod5_five_eq_zero : (5 : ZMod 5) = 0 := by decide

private lemma zmod5_prime : Nat.Prime 5 := by decide

private lemma zmod5_no_root : ∀ x : ZMod 5, x ^ 4 + 4 * x ^ 3 + x + 2 ≠ 0 := by decide

private lemma zmod5_no_deg2 : ∀ a b : ZMod 5,
    ¬ (b * (-b - a * (4 - a)) = 2 ∧ a * (-b - a * (4 - a)) + b * (4 - a) = 1) := by decide

private noncomputable def poly5 : (ZMod 5)[X] := X ^ 4 + 4 * X ^ 3 + X + 2

private def tail5 : Vec4 5 := ⟨3, 4, 0, 1⟩

private def dual5 : Fin 4 → Vec4 5 :=
  ![ ⟨1, 1, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 0, 2⟩ ]

private def basis5 : Fin 4 → Vec4 5 :=
  ![Vec4.root 5, tail5.pow (Vec4.root 5) 5, tail5.pow (Vec4.root 5) 25,
    tail5.pow (Vec4.root 5) 125]

private lemma poly5_pow624 : tail5.pow (Vec4.root 5) 624 = Vec4.one 5 := by decide

private lemma poly5_pow312_ne : tail5.pow (Vec4.root 5) 312 ≠ Vec4.one 5 := by decide

private lemma poly5_pow208_ne : tail5.pow (Vec4.root 5) 208 ≠ Vec4.one 5 := by decide

private lemma poly5_pow48_ne : tail5.pow (Vec4.root 5) 48 ≠ Vec4.one 5 := by decide

private lemma dual5_orth : ∀ i j : Fin 4,
    (dual5 j).dot (basis5 i) = if i = j then 1 else 0 := by decide

private lemma natDegree_poly5 : poly5.natDegree = 4 := by
  have _ : Fact (Nat.Prime 5) := ⟨zmod5_prime⟩
  rw [poly5, add_assoc, add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  have h4 : (4 : (ZMod 5)[X]).natDegree = 0 := by rw [← map_ofNat C 4, natDegree_C]
  have h2 : (2 : (ZMod 5)[X]).natDegree = 0 := by rw [← map_ofNat C 2, natDegree_C]
  have h1 : (4 * X ^ 3 : (ZMod 5)[X]).natDegree ≤ 3 :=
    natDegree_mul_le.trans (by rw [h4, natDegree_X_pow, zero_add])
  have h2le : (X + 2 : (ZMod 5)[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by omega))
  exact (natDegree_add_le _ _).trans_lt (max_lt (h1.trans_lt (by omega)) (h2le.trans_lt (by omega)))

private lemma monic_poly5 : poly5.Monic := by
  have _ : Fact (Nat.Prime 5) := ⟨zmod5_prime⟩
  rw [poly5, add_assoc, add_assoc]; refine (monic_X_pow 4).add_of_left ?_; rw [degree_X_pow]
  have h4 : (4 : (ZMod 5)[X]).degree ≤ (0 : ℕ) := by rw [← map_ofNat C 4]; exact degree_C_le
  have h2 : (2 : (ZMod 5)[X]).degree ≤ (0 : ℕ) := by rw [← map_ofNat C 2]; exact degree_C_le
  have h1 : (4 * X ^ 3 : (ZMod 5)[X]).degree ≤ (3 : ℕ) :=
    (degree_mul_le (4 : (ZMod 5)[X])
      (X ^ 3)).trans (by rw [degree_X_pow]; exact add_le_add h4 le_rfl)
  have h2le : (X + 2 : (ZMod 5)[X]).degree ≤ (1 : ℕ) :=
    (degree_add_le _ _).trans (max_le (by simp) (h2.trans (by exact_mod_cast (by omega : 0 ≤ 1))))
  exact (degree_add_le _ _).trans_lt
    (max_lt (h1.trans_lt (by exact_mod_cast (by omega : 3 < 4)))
      (h2le.trans_lt (by exact_mod_cast (by omega : 1 < 4))))

private lemma irreducible_poly5 : Irreducible poly5 := by
  have _ : Fact (Nat.Prime 5) := ⟨zmod5_prime⟩
  refine irreducible_deg4_of monic_poly5 natDegree_poly5
    (fun x ↦ by simpa [poly5, eval_ofNat] using zmod5_no_root x) ?_
  intro a₁ a₀ b₁ b₀ ⟨c3, c2, c1, c0⟩
  rw [poly5, ← map_ofNat C 4, ← map_ofNat C 2] at c3 c2 c1 c0
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at c3 c2 c1 c0
  have h3 : a₁ + b₁ = 4 := by simpa using c3
  have h2 : a₀ + b₀ + a₁ * b₁ = 0 := by simpa using c2
  have h1 : a₁ * b₀ + a₀ * b₁ = 1 := by simpa using c1
  have h0 : a₀ * b₀ = 2 := by simpa using c0
  have hb1 : b₁ = 4 - a₁ := eq_sub_of_add_eq' h3
  have hb0 : b₀ = -a₀ - a₁ * (4 - a₁) := by rw [hb1] at h2; linear_combination h2
  exact zmod5_no_deg2 a₁ a₀ ⟨by simpa [hb0] using h0, by simpa [hb1, hb0] using h1⟩

/-- Witness for `q = 5`, `n = 4`: every field extension $E / F$ with $|F| = 5$ and $[E : F] = 4$
contains an element that is simultaneously primitive and normal over $F$. -/
theorem exists_isPrimitiveRoot_and_isNormalElement_of_card_five_finrank_four
    (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hq : Nat.card F = 5) (hn : Module.finrank F E = 4) :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  have _ : Fact (Nat.Prime 5) := ⟨zmod5_prime⟩
  refine exists_witness_zmod_deg4 hq hn monic_poly5 natDegree_poly5 irreducible_poly5
    tail5 (fun α hα ↦ ?_) basis5 dual5 dual5_orth poly5_pow624 (fun q hq_p hqdvd ↦ ?_)
    rfl rfl rfl rfl (by decide) (by decide)
  · subst hα
    have hroot : (AdjoinRoot.root poly5) ^ 4 + 4 * (AdjoinRoot.root poly5) ^ 3 +
        AdjoinRoot.root poly5 + 2 = 0 := by
      have h := AdjoinRoot.eval₂_root poly5
      rw [poly5, eval₂_add, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_X_pow,
        eval₂_X, ← map_ofNat C 4, ← map_ofNat C 2, eval₂_C, eval₂_C, map_ofNat, map_ofNat] at h
      exact h
    have h5 : (5 : AdjoinRoot poly5) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 5) (AdjoinRoot poly5)) 5, zmod5_five_eq_zero, map_zero]
    have h4 : (AdjoinRoot.root poly5) ^ 4 =
        (AdjoinRoot.root poly5) ^ 3 + 4 * AdjoinRoot.root poly5 + 3 := by
      linear_combination hroot - ((AdjoinRoot.root poly5) ^ 3 + AdjoinRoot.root poly5 + 1) * h5
    rw [h4, Vec4.eval]; simp [tail5, map_ofNat]; ring
  · rw [show (5 ^ 4 - 1 : ℕ) = 2 ^ 4 * 3 * 13 from rfl, hq_p.dvd_mul, hq_p.dvd_mul] at hqdvd
    rcases hqdvd with (h2 | h3) | h13
    · rw [(Nat.prime_dvd_prime_iff_eq hq_p (by decide)).mp (hq_p.dvd_of_dvd_pow h2)]
      exact poly5_pow312_ne
    · rw [(Nat.prime_dvd_prime_iff_eq hq_p (by decide)).mp h3]; exact poly5_pow208_ne
    · rw [(Nat.prime_dvd_prime_iff_eq hq_p (by decide)).mp h13]; exact poly5_pow48_ne

end CardFiveFinrankFour

end PaperLib.FiniteField
