module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Data.EReal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Polynomial.Sturm.Infinity

import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.SignVariations
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Data.Finset.Jumps
import TauCeti.Data.List.SignVariations.Basic

/-!
# Budan–Fourier Theorem and Descartes' Rule of Signs Parity

This module formalizes the Budan–Fourier root-counting bound and parity theorem over arbitrary
ordered real closed fields, together with the full parity strengthening of Descartes' Rule of Signs:

1. **Extended endpoints (`Polynomial.extOf`, `Polynomial.evalAtExt`,
   `Polynomial.signVariationsAtExt`, `Polynomial.erealEquivWithBotWithTop`)**:
   embeds any ordered ring `R` into `WithBot (WithTop R)` (representing `[-∞, +∞]`), evaluates
   polynomial signs and list sign variations uniformly at `⊥`, `⊤`, and finite points `extOf x`,
   and provides the order isomorphism `EReal ≃o WithBot (WithTop ℝ)`.
2. **Fourier derivative sequence (`Polynomial.derivList`)**:
   defines `derivList f = [f, f', ..., f^{(deg f)}]` and computes its sign variations at `+∞`
   (`0`), `-∞` (`f.natDegree`), and `0` (`f.signVariations`).
3. **Budan–Fourier theorem (`Polynomial.budan_fourier`, `Polynomial.budan_fourier_Ioc`,
   `Polynomial.budan_fourier_ereal`)**:
   proves that for a nonzero polynomial `f` over an ordered real closed field `R`, at every point
   `c : R` the right-hand variations of `derivList f` coincide with its variations at `c`, while
   the left-hand variations exceed the variations at `c` by at least `f.rootMultiplicity c` with
   even excess; telescoping across roots via `Finset.sum_jumps` yields
   `countRootsIoc f a b ≤ V(a) - V(b)` and `Even (V(a) - V(b) - countRootsIoc f a b)` for all
   `a < b` in `WithBot (WithTop R)`.
4. **Descartes' Rule of Signs parity (`Polynomial.even_signVariations_sub_countP_pos`,
   `Polynomial.descartes_rule_of_signs`, `Polynomial.descartes_rule_of_signs_neg`)**:
   specializes Budan–Fourier to `(0, +∞)` to prove both `P.roots.countP (0 < ·) ≤ P.signVariations`
   and `Even (P.signVariations - P.roots.countP (0 < ·))` for every `P : R[X]` over an ordered
   real closed field, with negative-root analogue and explicit sharpness witnesses on `ℝ` and `ℚ`.

## Main declarations

- `Polynomial.extOf`, `Polynomial.evalAtExt`, `Polynomial.signVariationsAtExt`
- `Polynomial.erealEquivWithBotWithTop`
- `Polynomial.derivList`
- `Polynomial.signVariationsAtExt_derivList_top`,
  `Polynomial.signVariationsAtExt_derivList_bot`,
  `Polynomial.signVariationsAtExt_derivList_zero`
- `Polynomial.signVariationsRight_derivList`,
  `Polynomial.signVariationsAt_derivList_add_rootMultiplicity_le_left`,
  `Polynomial.even_signVariationsLeft_derivList_sub`
- `Polynomial.countRootsIoc`
- `Polynomial.budan_fourier`, `Polynomial.budan_fourier_le`, `Polynomial.even_budan_fourier_sub`
- `Polynomial.budan_fourier_Ioc`, `Polynomial.budan_fourier_Ioc_le`,
  `Polynomial.even_budan_fourier_Ioc_sub`, `Polynomial.budan_fourier_ereal`
- `Polynomial.even_signVariations_sub_countP_pos`, `Polynomial.descartes_rule_of_signs`,
  `Polynomial.descartes_rule_of_signs_neg`
- `Polynomial.budan_fourier_quadratic_witness`,
  `Polynomial.budan_fourier_sharp_quadratic_witness`, `Polynomial.descartes_sharp_decic_witness`,
  `Polynomial.budan_fourier_decic_Ioc_witness`, `Polynomial.descartes_parity_fails_rat_witness`

## References

* Jordy Lopez Garcia, Kelly Maluccio, Frank Sottile, Thomas Yahl, *Real solutions to systems of
  polynomial equations in Macaulay2*, arXiv:2208.05576 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

open SignType Set

/-! ### Extended endpoints and sign variations at infinity -/

section ExtendedEndpoints

/-- Canonical embedding of `R` into the two-sided order completion `WithBot (WithTop R)`. -/
def extOf {R : Type*} (x : R) : WithBot (WithTop R) :=
  WithBot.some (WithTop.some x)

/-- Definitional unfolding of `Polynomial.extOf`. -/
theorem extOf_def {R : Type*} (x : R) : extOf x = WithBot.some (WithTop.some x) :=
  rfl

private lemma eq_bot_or_top_or_extOf {R : Type*} (a : WithBot (WithTop R)) :
    a = ⊥ ∨ a = ⊤ ∨ ∃ x : R, a = extOf x := by
  rcases a with _ | (_ | x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨x, rfl⟩)

/-- `Polynomial.extOf` is injective. -/
theorem extOf_injective {R : Type*} : Function.Injective (extOf : R → WithBot (WithTop R)) :=
  fun _ _ h ↦ WithTop.coe_injective (WithBot.coe_injective h)

@[simp, grind =]
theorem extOf_inj {R : Type*} {x y : R} : extOf x = extOf y ↔ x = y :=
  extOf_injective.eq_iff

@[simp]
theorem extOf_ne_bot {R : Type*} (x : R) : extOf x ≠ ⊥ :=
  WithBot.coe_ne_bot

@[simp]
theorem bot_ne_extOf {R : Type*} (x : R) : (⊥ : WithBot (WithTop R)) ≠ extOf x :=
  (extOf_ne_bot x).symm

@[simp]
theorem extOf_ne_top {R : Type*} (x : R) : extOf x ≠ ⊤ := fun h ↦
  WithTop.coe_ne_top (WithBot.coe_injective h)

@[simp]
theorem top_ne_extOf {R : Type*} (x : R) : (⊤ : WithBot (WithTop R)) ≠ extOf x :=
  (extOf_ne_top x).symm

/-- `Polynomial.extOf` is strictly monotone on any preordered type. -/
theorem extOf_strictMono {R : Type*} [Preorder R] :
    StrictMono (extOf : R → WithBot (WithTop R)) :=
  WithBot.coe_strictMono.comp WithTop.coe_strictMono

@[simp, grind =]
theorem extOf_le_extOf_iff {R : Type*} [Preorder R] {x y : R} : extOf x ≤ extOf y ↔ x ≤ y :=
  WithBot.coe_le_coe.trans ⟨fun h ↦ by cases h; assumption, WithTop.LE.coe_le_coe⟩

@[simp, grind =]
theorem extOf_lt_extOf_iff {R : Type*} [Preorder R] {x y : R} : extOf x < extOf y ↔ x < y :=
  WithBot.coe_lt_coe.trans ⟨fun h ↦ by cases h; assumption, WithTop.LT.coe_lt_coe⟩

@[simp]
theorem bot_lt_extOf {R : Type*} [Preorder R] (x : R) : (⊥ : WithBot (WithTop R)) < extOf x :=
  WithBot.bot_lt_coe _

@[simp]
theorem extOf_lt_top {R : Type*} [Preorder R] (x : R) : extOf x < (⊤ : WithBot (WithTop R)) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top x)

/-- Evaluate a polynomial at an extended endpoint `a : WithBot (WithTop R)`: at `⊥` this returns
the parity-adjusted leading coefficient `p.leadingCoeff * (-1) ^ p.natDegree`, at `⊤` it returns
`p.leadingCoeff`, and at `extOf x` it returns `p.eval x`. -/
noncomputable def evalAtExt {R : Type*} [Ring R] (p : R[X]) : WithBot (WithTop R) → R
  | ⊥ => p.leadingCoeff * (-1) ^ p.natDegree
  | WithBot.some ⊤ => p.leadingCoeff
  | WithBot.some (WithTop.some x) => p.eval x

/-- Definitional characterization of `Polynomial.evalAtExt`. -/
theorem evalAtExt_def {R : Type*} [Ring R] (p : R[X]) (a : WithBot (WithTop R)) :
    evalAtExt p a =
      match a with
      | ⊥ => p.leadingCoeff * (-1) ^ p.natDegree
      | WithBot.some ⊤ => p.leadingCoeff
      | WithBot.some (WithTop.some x) => p.eval x := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩ <;> rfl

@[simp, grind =]
theorem evalAtExt_bot {R : Type*} [Ring R] (p : R[X]) :
    evalAtExt p ⊥ = p.leadingCoeff * (-1) ^ p.natDegree :=
  rfl

@[simp, grind =]
theorem evalAtExt_top {R : Type*} [Ring R] (p : R[X]) :
    evalAtExt p ⊤ = p.leadingCoeff :=
  rfl

@[simp, grind =]
theorem evalAtExt_extOf {R : Type*} [Ring R] (p : R[X]) (x : R) :
    evalAtExt p (extOf x) = p.eval x :=
  rfl

@[simp]
theorem evalAtExt_zero {R : Type*} [Ring R] (a : WithBot (WithTop R)) :
    evalAtExt (0 : R[X]) a = 0 := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩ <;> simp

@[simp]
theorem evalAtExt_C {R : Type*} [Ring R] (c : R) (a : WithBot (WithTop R)) :
    evalAtExt (C c) a = c := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩ <;> simp

@[simp]
theorem evalAtExt_neg {R : Type*} [Ring R] (p : R[X]) (a : WithBot (WithTop R)) :
    evalAtExt (-p) a = -evalAtExt p a := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩ <;> simp [neg_mul]

/-- Mapping coefficients along an injective ring homomorphism commutes with `evalAtExt`. -/
theorem evalAtExt_map {R S : Type*} [Ring R] [Ring S] (p : R[X]) (f : R →+* S)
    (hf : Function.Injective f) (a : WithBot (WithTop R)) :
    evalAtExt (p.map f) (WithBot.map (WithTop.map f) a) = f (evalAtExt p a) := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩
  · change evalAtExt (p.map f) ⊥ = f (evalAtExt p ⊥)
    simp [leadingCoeff_map_of_injective hf, natDegree_map_eq_of_injective hf]
  · change evalAtExt (p.map f) ⊤ = f (evalAtExt p ⊤)
    simp [leadingCoeff_map_of_injective hf]
  · change evalAtExt (p.map f) (extOf (f x)) = f (evalAtExt p (extOf x))
    simp

/-- Sign variations of a polynomial list `cs` at an extended endpoint `a : WithBot (WithTop R)`. -/
noncomputable def signVariationsAtExt {R : Type*} [Ring R] [LinearOrder R]
    (cs : List R[X]) (a : WithBot (WithTop R)) : ℕ :=
  List.signVariations (cs.map (evalAtExt · a))

/-- Definitional unfolding of `Polynomial.signVariationsAtExt`. -/
theorem signVariationsAtExt_def {R : Type*} [Ring R] [LinearOrder R]
    (cs : List R[X]) (a : WithBot (WithTop R)) :
    signVariationsAtExt cs a = List.signVariations (cs.map (evalAtExt · a)) :=
  rfl

@[simp, grind =]
theorem signVariationsAtExt_bot {R : Type*} [Ring R] [LinearOrder R] (cs : List R[X]) :
    signVariationsAtExt cs ⊥ = TauCeti.Sturm.signVariationsAtBot cs := by
  rw [signVariationsAtExt_def, TauCeti.Sturm.signVariationsAtBot_def]
  simp only [evalAtExt_bot]

@[simp, grind =]
theorem signVariationsAtExt_top {R : Type*} [Ring R] [LinearOrder R] (cs : List R[X]) :
    signVariationsAtExt cs ⊤ = TauCeti.Sturm.signVariationsAtTop cs := by
  rw [signVariationsAtExt_def, TauCeti.Sturm.signVariationsAtTop_def]
  simp only [evalAtExt_top]

@[simp, grind =]
theorem signVariationsAtExt_extOf {R : Type*} [Ring R] [LinearOrder R]
    (cs : List R[X]) (x : R) :
    signVariationsAtExt cs (extOf x) = TauCeti.Sturm.signVariationsAt cs x := by
  rw [signVariationsAtExt_def, TauCeti.Sturm.signVariationsAt_def]
  simp only [evalAtExt_extOf]

@[simp]
theorem signVariationsAtExt_nil {R : Type*} [Ring R] [LinearOrder R]
    (a : WithBot (WithTop R)) :
    signVariationsAtExt ([] : List R[X]) a = 0 := by
  simp [signVariationsAtExt_def]

@[simp]
theorem signVariationsAtExt_singleton {R : Type*} [Ring R] [LinearOrder R]
    (p : R[X]) (a : WithBot (WithTop R)) :
    signVariationsAtExt [p] a = 0 := by
  simp [signVariationsAtExt_def]

/-- Strictly monotone ring homomorphisms preserve `signVariationsAtExt`. -/
@[simp]
theorem signVariationsAtExt_map {R S : Type*} [Ring R] [LinearOrder R]
    [Ring S] [LinearOrder S] (cs : List R[X]) (f : R →+* S) (hf : StrictMono f)
    (a : WithBot (WithTop R)) :
    signVariationsAtExt (cs.map (Polynomial.map f)) (WithBot.map (WithTop.map f) a) =
      signVariationsAtExt cs a := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩
  · change signVariationsAtExt (cs.map (Polynomial.map f)) ⊥ = signVariationsAtExt cs ⊥
    simp [TauCeti.Sturm.signVariationsAtBot_map _ f hf]
  · change signVariationsAtExt (cs.map (Polynomial.map f)) ⊤ = signVariationsAtExt cs ⊤
    simp [TauCeti.Sturm.signVariationsAtTop_map _ f hf]
  · change signVariationsAtExt (cs.map (Polynomial.map f)) (extOf (f x)) =
      signVariationsAtExt cs (extOf x)
    simp [TauCeti.Sturm.signVariationsAt_map _ f hf x]

@[simp]
theorem signVariationsAtExt_map_neg {R : Type*} [Ring R] [LinearOrder R] [AddLeftStrictMono R]
    (cs : List R[X]) (a : WithBot (WithTop R)) :
    signVariationsAtExt (cs.map Neg.neg) a = signVariationsAtExt cs a := by
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩ <;> simp

/-- Canonical order isomorphism between `EReal` and `WithBot (WithTop ℝ)`. -/
noncomputable def erealEquivWithBotWithTop : EReal ≃o WithBot (WithTop ℝ) where
  toFun := EReal.rec ⊥ extOf ⊤
  invFun
    | ⊥ => ⊥
    | WithBot.some ⊤ => ⊤
    | WithBot.some (WithTop.some x) => (x : EReal)
  left_inv x := by
    induction x using EReal.rec with
    | bot => rfl
    | coe a => rfl
    | top => rfl
  right_inv x := by
    rcases eq_bot_or_top_or_extOf x with rfl | rfl | ⟨a, rfl⟩ <;> rfl
  map_rel_iff' {x y} := by
    induction x using EReal.rec with
    | bot => simp
    | coe a =>
      induction y using EReal.rec with
      | bot => simp [(EReal.bot_lt_coe a).not_ge]
      | coe b => simp [EReal.coe_le_coe_iff]
      | top => simp [le_top]
    | top =>
      induction y using EReal.rec with
      | bot => simp
      | coe b => simp [(EReal.coe_lt_top b).not_ge]
      | top => simp

@[simp]
theorem erealEquivWithBotWithTop_bot : erealEquivWithBotWithTop ⊥ = ⊥ :=
  rfl

@[simp]
theorem erealEquivWithBotWithTop_top : erealEquivWithBotWithTop ⊤ = ⊤ :=
  rfl

@[simp]
theorem erealEquivWithBotWithTop_coe (x : ℝ) :
    erealEquivWithBotWithTop (x : EReal) = extOf x :=
  rfl

@[simp]
theorem erealEquivWithBotWithTop_symm_bot : erealEquivWithBotWithTop.symm ⊥ = ⊥ :=
  rfl

@[simp]
theorem erealEquivWithBotWithTop_symm_top : erealEquivWithBotWithTop.symm ⊤ = ⊤ :=
  rfl

@[simp]
theorem erealEquivWithBotWithTop_symm_extOf (x : ℝ) :
    erealEquivWithBotWithTop.symm (extOf x) = (x : EReal) :=
  rfl

end ExtendedEndpoints

/-! ### Derivative list and boundary sign variations -/

section DerivList

/-- The Fourier sequence of iterated derivatives `[f, f', ..., f^{(deg f)}]` of `f : R[X]`. -/
noncomputable def derivList {R : Type*} [Semiring R] (f : R[X]) : List R[X] :=
  (List.range (f.natDegree + 1)).map (fun j ↦ derivative^[j] f)

/-- Definitional unfolding of `Polynomial.derivList`. -/
theorem derivList_def {R : Type*} [Semiring R] (f : R[X]) :
    derivList f = (List.range (f.natDegree + 1)).map (fun j ↦ derivative^[j] f) :=
  rfl

@[simp]
theorem length_derivList {R : Type*} [Semiring R] (f : R[X]) :
    (derivList f).length = f.natDegree + 1 := by
  rw [derivList_def, List.length_map, List.length_range]

@[simp]
theorem getElem_derivList {R : Type*} [Semiring R] (f : R[X]) {j : ℕ}
    (hj : j < (derivList f).length) :
    (derivList f)[j] = derivative^[j] f := by
  simp only [derivList_def, List.getElem_map, List.getElem_range]

/-- Option indexing into `derivList f`. -/
theorem getElem?_derivList {R : Type*} [Semiring R] (f : R[X]) (j : ℕ) :
    (derivList f)[j]? = if j ≤ f.natDegree then some (derivative^[j] f) else none := by
  rcases Nat.lt_or_ge j (f.natDegree + 1) with h | h
  · have hle : j ≤ f.natDegree := Nat.lt_succ_iff.mp h
    rw [derivList_def, List.getElem?_map, List.getElem?_range h]
    simp [hle]
  · have hnle : ¬ j ≤ f.natDegree := by omega
    rw [derivList_def,
      List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using h)]
    simp [hnle]

/-- Membership characterization for `Polynomial.derivList`. -/
theorem mem_derivList {R : Type*} [Semiring R] {f p : R[X]} :
    p ∈ derivList f ↔ ∃ j ≤ f.natDegree, derivative^[j] f = p := by
  simp only [derivList_def, List.mem_map, List.mem_range, Nat.lt_succ_iff]

@[simp]
theorem derivList_zero {R : Type*} [Semiring R] : derivList (0 : R[X]) = [0] := by
  rw [derivList_def]
  simp

/-- For a constant polynomial (`natDegree = 0`), `derivList f = [f]`. -/
theorem derivList_of_natDegree_zero {R : Type*} [Semiring R] {f : R[X]}
    (hf : f.natDegree = 0) :
    derivList f = [f] := by
  rw [derivList_def, hf]
  simp

/-- For a polynomial of positive degree in an add-torsion-free semiring,
`derivList f = f :: derivList f.derivative`. -/
theorem derivList_cons {R : Type*} [Semiring R] [HasUniqueDiv R] {f : R[X]}
    (hf : 0 < f.natDegree) :
    derivList f = f :: derivList f.derivative := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rw [derivList_def, derivList_def, natDegree_derivative, hd, Nat.succ_sub_one,
    List.range_succ_eq_map, List.map_cons, Function.iterate_zero_apply, List.map_map]
  congr 1

/-- Degree of the `j`-th iterated derivative for `j ≤ f.natDegree`. -/
theorem natDegree_iterate_derivative_eq_sub {R : Type*} [Semiring R] [HasUniqueDiv R]
    {f : R[X]} {j : ℕ} (hj : j ≤ f.natDegree) :
    (derivative^[j] f).natDegree = f.natDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj0 : (derivative^[j] f).natDegree ≠ 0 := by
      rw [ih (Nat.le_of_succ_le hj)]
      omega
    rw [Function.iterate_succ_apply', natDegree_derivative, ih (Nat.le_of_succ_le hj)]
    omega

/-- Leading coefficient of the `j`-th iterated derivative for `j ≤ f.natDegree`. -/
theorem leadingCoeff_iterate_derivative {R : Type*} [Semiring R] [HasUniqueDiv R]
    {f : R[X]} {j : ℕ} (hj : j ≤ f.natDegree) :
    (derivative^[j] f).leadingCoeff =
      (f.natDegree.descFactorial j : R) * f.leadingCoeff := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', leadingCoeff_derivative, ih (Nat.le_of_succ_le hj),
      natDegree_iterate_derivative_eq_sub (Nat.le_of_succ_le hj), mul_assoc,
      (Nat.cast_commute (f.natDegree - j) f.leadingCoeff).symm.eq, ← mul_assoc,
      ← Nat.cast_mul, Nat.mul_comm (f.natDegree.descFactorial j) (f.natDegree - j),
      ← Nat.descFactorial_succ]

/-- Every entry of `derivList f` is nonzero when `f ≠ 0` over an add-torsion-free semiring. -/
theorem ne_zero_of_mem_derivList {R : Type*} [Semiring R] [HasUniqueDiv R]
    {f p : R[X]} (hf : f ≠ 0) (hp : p ∈ derivList f) : p ≠ 0 := by
  obtain ⟨j, hj, rfl⟩ := mem_derivList.mp hp
  have hlc : (derivative^[j] f).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_iterate_derivative hj, ← nsmul_eq_mul]
    intro h0
    have hreg : IsSMulRegular R (f.natDegree.descFactorial j) :=
      IsSMulRegular.nat_of_hasUniqueDiv (Nat.descFactorial_pos.mpr hj).ne'
    exact leadingCoeff_ne_zero.mpr hf (hreg (h0.trans (nsmul_zero _).symm))
  exact leadingCoeff_ne_zero.mp hlc

/-- Mapping coefficients along an injective ring hom commutes with `derivList`. -/
theorem derivList_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) (p : R[X]) :
    derivList (p.map f) = (derivList p).map (Polynomial.map f) := by
  rw [derivList_def, derivList_def, natDegree_map_eq_of_injective hf, List.map_map]
  refine List.map_congr_left fun j _ ↦ ?_
  exact iterate_derivative_map p f j

private lemma signType_self (x : SignType) : SignType.sign x = x := by
  cases x <;> rfl

private lemma signVariations_replicate (s : SignType) :
    ∀ n : ℕ, List.signVariations (List.replicate n s) = 0
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    by_cases hs : s = 0
    · simp [hs, List.signVariations_eq_zero_of_forall_eq_zero]
    · rw [List.replicate_succ, List.replicate_succ,
        List.signVariations_cons_cons_of_ne_zero _ hs hs, ← List.replicate_succ,
        signVariations_replicate s (n + 1)]
      simp

/-- At `+∞`, the Fourier derivative sequence `derivList f` has zero sign variations. -/
theorem signVariationsAtExt_derivList_top {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (f : R[X]) :
    signVariationsAtExt (derivList f) ⊤ = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [signVariationsAtExt_top, TauCeti.Sturm.signVariationsAtTop_def, derivList_def, List.map_map]
  have hrep : ((List.range (f.natDegree + 1)).map
      (leadingCoeff ∘ fun j ↦ derivative^[j] f)).map SignType.sign =
      (List.replicate (f.natDegree + 1) (SignType.sign f.leadingCoeff)).map SignType.sign := by
    rw [List.map_map, List.map_replicate, signType_self]
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    have hj : j ≤ f.natDegree := by simpa using hj₁
    simp only [List.getElem_map, List.getElem_range, Function.comp_def, List.getElem_replicate]
    rw [leadingCoeff_iterate_derivative hj, sign_mul,
      sign_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)), one_mul]
  rw [List.signVariations_congr hrep]
  exact signVariations_replicate _ _

private def altSigns (s : SignType) : ℕ → List SignType
  | 0 => [s]
  | n + 1 => (s * (-1) ^ (n + 1)) :: altSigns s n

private lemma altSigns_eq (s : SignType) :
    ∀ n : ℕ, (List.range (n + 1)).map (fun j ↦ s * (-1 : SignType) ^ (n - j)) = altSigns s n
  | 0 => by simp [altSigns]
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, altSigns]
    congr 1
    simpa [Function.comp_def, Nat.succ_sub_succ_eq_sub] using altSigns_eq s n

private lemma sign_neg_one_pow_ne_zero (s : SignType) (hs : s ≠ 0) :
    ∀ k : ℕ, s * (-1 : SignType) ^ k ≠ 0
  | 0 => by simpa using hs
  | k + 1 => by
    rw [pow_succ, ← mul_assoc]
    have ih := sign_neg_one_pow_ne_zero s hs k
    cases h : s * (-1 : SignType) ^ k <;> simp_all

private lemma signVariations_altSigns (s : SignType) (hs : s ≠ 0) :
    ∀ n : ℕ, List.signVariations (altSigns s n) = n
  | 0 => by simp [altSigns]
  | n + 1 => by
    have hhead : s * (-1 : SignType) ^ (n + 1) ≠ 0 := sign_neg_one_pow_ne_zero s hs (n + 1)
    have hnext : s * (-1 : SignType) ^ n ≠ 0 := sign_neg_one_pow_ne_zero s hs n
    have hopp : SignType.sign (s * (-1 : SignType) ^ (n + 1)) ≠
        SignType.sign (s * (-1 : SignType) ^ n) := by
      rw [signType_self, signType_self, pow_succ, ← mul_assoc]
      cases h : s * (-1 : SignType) ^ n <;> simp_all
    cases n with
    | zero =>
      cases s with
      | zero => exact absurd rfl hs
      | pos => decide
      | neg => decide
    | succ m =>
      have ih := signVariations_altSigns s hs (m + 1)
      simp only [altSigns] at ih ⊢
      rw [List.signVariations_cons_cons_of_ne_zero _ hhead hnext]
      simp [hopp, ih]

/-- At `-∞`, the Fourier derivative sequence `derivList f` has `f.natDegree` sign variations. -/
theorem signVariationsAtExt_derivList_bot {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (f : R[X]) :
    signVariationsAtExt (derivList f) ⊥ = f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  rw [signVariationsAtExt_bot, TauCeti.Sturm.signVariationsAtBot_def, derivList_def, List.map_map]
  have hcongr : ((List.range (f.natDegree + 1)).map
      ((fun p : R[X] ↦ p.leadingCoeff * (-1) ^ p.natDegree) ∘
        fun j ↦ derivative^[j] f)).map SignType.sign =
      (altSigns (SignType.sign f.leadingCoeff) f.natDegree).map SignType.sign := by
    rw [← altSigns_eq, List.map_map, List.map_map]
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    have hj : j ≤ f.natDegree := by simpa using hj₁
    simp only [List.getElem_map, List.getElem_range, Function.comp_def]
    rw [signType_self, leadingCoeff_iterate_derivative hj,
      natDegree_iterate_derivative_eq_sub hj, mul_assoc, sign_mul,
      sign_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)), one_mul,
      sign_mul, sign_pow, Left.sign_neg, sign_one]
  rw [List.signVariations_congr hcongr]
  exact signVariations_altSigns (SignType.sign f.leadingCoeff) (by simp [hf]) f.natDegree

/-- At `0`, the sign variations of `derivList f` equal `f.signVariations`. -/
theorem signVariationsAtExt_derivList_zero {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (f : R[X]) :
    signVariationsAtExt (derivList f) (extOf 0) = f.signVariations := by
  by_cases hf : f = 0
  · simp [hf]
  rw [signVariationsAtExt_extOf, TauCeti.Sturm.signVariationsAt_def, derivList_def, List.map_map,
    signVariations, coeffList_of_ne_zero hf, List.map_reverse, List.signVariations_reverse]
  apply List.signVariations_congr
  rw [List.map_map, List.map_map]
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_def]
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul, sign_mul, sign_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)), one_mul]

/-- Mapping coefficients along a strictly monotone ring hom preserves `signVariationsAtExt`
of `derivList`. -/
theorem signVariationsAtExt_derivList_map {R S : Type*} [Ring R] [LinearOrder R]
    [Ring S] [LinearOrder S] (f : R →+* S) (hf : StrictMono f) (p : R[X])
    (a : WithBot (WithTop R)) :
    signVariationsAtExt (derivList (p.map f)) (WithBot.map (WithTop.map f) a) =
      signVariationsAtExt (derivList p) a := by
  rw [derivList_map f hf.injective p, signVariationsAtExt_map _ f hf a]

end DerivList

/-! ### Local one-sided sign variations of `derivList` -/

section LocalDerivList

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma firstSign_derivList_eval {p : R[X]} (hp : p ≠ 0) (c : R) :
    List.firstSign ((derivList p).map (eval c)) = p.derivSignRight c := by
  generalize hd : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases hc : p.eval c = 0
    · have hpos : 0 < p.natDegree := by
        by_contra h0
        have h0' : p.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero h0', eval_C] at hc
        exact hp (by rw [eq_C_of_natDegree_eq_zero h0', hc, C_0])
      rw [derivList_cons hpos, List.map_cons, hc, List.firstSign_zero_cons]
      have hderiv0 : p.derivative ≠ 0 := derivative_ne_zero.mpr hpos.ne'
      have hdeg : p.derivative.natDegree < d := by
        rw [natDegree_derivative, ← hd]
        omega
      rw [ih _ hdeg hderiv0 rfl, derivSignRight_derivative_of_isRoot hc]
    · have hpos : 0 < (derivList p).length := by simp
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨q, qs, hq⟩
      have hhd : q = p := by
        have h0 := congrArg (fun l ↦ l[0]?) hq
        simp only [getElem?_derivList, Nat.zero_le, ↓reduceIte, Function.iterate_zero_apply,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      rw [hhd] at hq
      rw [hq, List.map_cons, List.firstSign_cons_of_ne_zero _ hc, derivSignRight_eq_sign_eval p hc]

/-- At any point `c : R`, the right-hand variations of `derivList p` equal its variations at `c`. -/
theorem signVariationsRight_derivList {p : R[X]} (hp : p ≠ 0) (c : R) :
    TauCeti.Sturm.signVariationsRight (derivList p) c =
      TauCeti.Sturm.signVariationsAt (derivList p) c := by
  generalize hd : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases h0 : p.natDegree = 0
    · rw [TauCeti.Sturm.signVariationsRight_def, TauCeti.Sturm.signVariationsAt_def,
        derivList_of_natDegree_zero h0]
      simp
    · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h0
      have hderiv0 : p.derivative ≠ 0 := derivative_ne_zero.mpr h0
      have hdeg : p.derivative.natDegree < d := by
        rw [natDegree_derivative, ← hd]
        omega
      have hih := ih _ hdeg hderiv0 rfl
      rw [TauCeti.Sturm.signVariationsRight_def, TauCeti.Sturm.signVariationsAt_def,
        derivList_cons hpos, List.map_cons, List.map_cons, List.signVariations_cons,
        List.signVariations_cons]
      have hfirstR : List.firstSign ((derivList p.derivative).map (·.derivSignRight c)) =
          p.derivative.derivSignRight c := by
        have hhd : ∃ qs, derivList p.derivative = p.derivative :: qs := by
          rcases eq_or_ne p.derivative.natDegree 0 with hd0 | hd0
          · exact ⟨[], derivList_of_natDegree_zero hd0⟩
          · exact ⟨derivList p.derivative.derivative, derivList_cons (Nat.pos_of_ne_zero hd0)⟩
        obtain ⟨qs, hqs⟩ := hhd
        have hneR : p.derivative.derivSignRight c ≠ 0 := by
          simpa only [derivSignRight_eq_signRight, ne_eq, signRight_eq_zero_iff] using hderiv0
        rw [hqs, List.map_cons, List.firstSign_cons_of_ne_zero _ hneR, signType_self]
      rw [hfirstR, firstSign_derivList_eval hderiv0 c]
      have htail : List.signVariations ((derivList p.derivative).map (·.derivSignRight c)) =
          List.signVariations ((derivList p.derivative).map (eval c)) := by
        simpa [TauCeti.Sturm.signVariationsRight_def, TauCeti.Sturm.signVariationsAt_def] using hih
      rw [htail]
      by_cases hc : p.eval c = 0
      · have hsr : p.derivSignRight c = p.derivative.derivSignRight c :=
          (derivSignRight_derivative_of_isRoot hc).symm
        have hne : p.derivative.derivSignRight c ≠ 0 := by
          simpa only [derivSignRight_eq_signRight, ne_eq, signRight_eq_zero_iff] using hderiv0
        have hsign : SignType.sign (p.derivSignRight c) * p.derivative.derivSignRight c ≠ -1 := by
          rw [hsr]
          cases hs : p.derivative.derivSignRight c
          · exact absurd hs hne
          · decide
          · decide
        simpa [hc, derivSignRight_eq_signRight] using hsign
      · rw [derivSignRight_eq_sign_eval p hc, signType_self]

private lemma local_budan_fourier_step {p : R[X]} (hp : p ≠ 0) (c : R) :
    TauCeti.Sturm.signVariationsAt (derivList p) c + p.rootMultiplicity c ≤
        TauCeti.Sturm.signVariationsLeft (derivList p) c ∧
      Even (TauCeti.Sturm.signVariationsLeft (derivList p) c -
        TauCeti.Sturm.signVariationsAt (derivList p) c - p.rootMultiplicity c) := by
  generalize hd : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases h0 : p.natDegree = 0
    · have hne : p.eval c ≠ 0 := by
        rw [eq_C_of_natDegree_eq_zero h0, eval_C]
        exact fun hc ↦ hp (by rw [eq_C_of_natDegree_eq_zero h0, hc, C_0])
      rw [TauCeti.Sturm.signVariationsAt_def, TauCeti.Sturm.signVariationsLeft_def,
        derivList_of_natDegree_zero h0, rootMultiplicity_eq_zero hne]
      simp
    · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h0
      have hderiv0 : p.derivative ≠ 0 := derivative_ne_zero.mpr h0
      have hdeg : p.derivative.natDegree < d := by
        rw [natDegree_derivative, ← hd]
        omega
      obtain ⟨ih_le, ih_even⟩ := ih _ hdeg hderiv0 rfl
      have hfirstL : List.firstSign ((derivList p.derivative).map (·.derivSignLeft c)) =
          p.derivative.derivSignLeft c := by
        have hhd : ∃ qs, derivList p.derivative = p.derivative :: qs := by
          rcases eq_or_ne p.derivative.natDegree 0 with hd0 | hd0
          · exact ⟨[], derivList_of_natDegree_zero hd0⟩
          · exact ⟨derivList p.derivative.derivative, derivList_cons (Nat.pos_of_ne_zero hd0)⟩
        obtain ⟨qs, hqs⟩ := hhd
        have hneL : p.derivative.derivSignLeft c ≠ 0 :=
          (derivSignLeft_eq_zero_iff p.derivative c).not.2 hderiv0
        rw [hqs, List.map_cons, List.firstSign_cons_of_ne_zero _ hneL, signType_self]
      have hVA : TauCeti.Sturm.signVariationsAt (derivList p) c =
          (if SignType.sign (p.eval c) * p.derivative.derivSignRight c = -1 then 1 else 0) +
            TauCeti.Sturm.signVariationsAt (derivList p.derivative) c := by
        rw [TauCeti.Sturm.signVariationsAt_def, TauCeti.Sturm.signVariationsAt_def,
          derivList_cons hpos, List.map_cons, List.signVariations_cons,
          firstSign_derivList_eval hderiv0 c]
      have hVL : TauCeti.Sturm.signVariationsLeft (derivList p) c =
          (if SignType.sign (p.derivSignLeft c) * p.derivative.derivSignLeft c = -1 then 1 else 0) +
            TauCeti.Sturm.signVariationsLeft (derivList p.derivative) c := by
        rw [TauCeti.Sturm.signVariationsLeft_def, TauCeti.Sturm.signVariationsLeft_def,
          derivList_cons hpos, List.map_cons, List.signVariations_cons, hfirstL]
      by_cases hc : p.eval c = 0
      · have hrm : p.rootMultiplicity c = p.derivative.rootMultiplicity c + 1 := by
          have hmpos : 0 < p.rootMultiplicity c := (rootMultiplicity_pos hp).mpr hc
          rw [derivative_rootMultiplicity_of_root hc]
          omega
        have hVA0 : TauCeti.Sturm.signVariationsAt (derivList p) c =
            TauCeti.Sturm.signVariationsAt (derivList p.derivative) c := by
          rw [hVA, hc, sign_zero, zero_mul]
          simp
        have hVL1 : TauCeti.Sturm.signVariationsLeft (derivList p) c =
            1 + TauCeti.Sturm.signVariationsLeft (derivList p.derivative) c := by
          rw [hVL, signType_self, derivSignLeft_derivative_of_isRoot hc]
          have hne : p.derivSignLeft c ≠ 0 := (derivSignLeft_eq_zero_iff p c).not.2 hp
          have hmul : p.derivSignLeft c * -p.derivSignLeft c = -1 := by
            cases hs : p.derivSignLeft c
            · exact absurd hs hne
            · decide
            · decide
          rw [hmul]
          simp
        rw [hVA0, hVL1, hrm]
        refine ⟨by omega, ?_⟩
        have hsub : 1 + TauCeti.Sturm.signVariationsLeft (derivList p.derivative) c -
            TauCeti.Sturm.signVariationsAt (derivList p.derivative) c -
            (p.derivative.rootMultiplicity c + 1) =
            TauCeti.Sturm.signVariationsLeft (derivList p.derivative) c -
              TauCeti.Sturm.signVariationsAt (derivList p.derivative) c -
              p.derivative.rootMultiplicity c := by
          omega
        rwa [hsub]
      · have hrm : p.rootMultiplicity c = 0 := rootMultiplicity_eq_zero hc
        have hL0 : p.derivSignLeft c = SignType.sign (p.eval c) := derivSignLeft_eq_sign_eval p hc
        rw [hVA, hVL, hL0, signType_self, hrm, add_zero, Nat.sub_zero]
        set dA := if SignType.sign (p.eval c) * p.derivative.derivSignRight c = -1 then 1 else 0
        set dL := if SignType.sign (p.eval c) * p.derivative.derivSignLeft c = -1 then 1 else 0
        set m' := p.derivative.rootMultiplicity c
        rcases Nat.even_or_odd m' with hm'_even | hm'_odd
        · have heq : p.derivative.derivSignLeft c = p.derivative.derivSignRight c :=
            derivSignLeft_eq_derivSignRight_of_even p.derivative c hm'_even
          have hd_eq : dL = dA := by simp [dL, dA, heq]
          rw [hd_eq]
          refine ⟨by omega, ?_⟩
          have hsub : (dA + TauCeti.Sturm.signVariationsLeft (derivList p.derivative) c) -
              (dA + TauCeti.Sturm.signVariationsAt (derivList p.derivative) c) =
              (TauCeti.Sturm.signVariationsLeft (derivList p.derivative) c -
                TauCeti.Sturm.signVariationsAt (derivList p.derivative) c - m') + m' := by
            omega
          rw [hsub]
          exact ih_even.add hm'_even
        · have hm'_pos : 1 ≤ m' := Nat.succ_le_of_lt hm'_odd.pos
          have heq : p.derivative.derivSignLeft c = -p.derivative.derivSignRight c :=
            derivSignLeft_eq_neg_derivSignRight_of_odd p.derivative c hm'_odd
          have h0_ne : SignType.sign (p.eval c) ≠ 0 := by simp [hc]
          have hR_ne : p.derivative.derivSignRight c ≠ 0 := by
            simpa only [derivSignRight_eq_signRight, ne_eq, signRight_eq_zero_iff] using hderiv0
          have hd_sum : dL + dA = 1 := by
            simp only [dL, dA, heq, mul_neg]
            cases hs0 : SignType.sign (p.eval c)
            · exact absurd hs0 h0_ne
            · cases hsR : p.derivative.derivSignRight c
              · exact absurd hsR hR_ne
              · decide
              · decide
            · cases hsR : p.derivative.derivSignRight c
              · exact absurd hsR hR_ne
              · decide
              · decide
          refine ⟨by omega, ?_⟩
          obtain ⟨k, hk⟩ := ih_even
          obtain ⟨j, hj⟩ := hm'_odd
          refine ⟨k + j + dL, ?_⟩
          omega

/-- At any point `c : R`, `signVariationsAt (derivList p) c + p.rootMultiplicity c` is at most
`signVariationsLeft (derivList p) c`. -/
theorem signVariationsAt_derivList_add_rootMultiplicity_le_left {p : R[X]} (hp : p ≠ 0) (c : R) :
    TauCeti.Sturm.signVariationsAt (derivList p) c + p.rootMultiplicity c ≤
      TauCeti.Sturm.signVariationsLeft (derivList p) c :=
  (local_budan_fourier_step hp c).1

/-- At any point `c : R`, the local jump difference
`signVariationsLeft (derivList p) c - signVariationsAt (derivList p) c - p.rootMultiplicity c`
is even. -/
theorem even_signVariationsLeft_derivList_sub {p : R[X]} (hp : p ≠ 0) (c : R) :
    Even (TauCeti.Sturm.signVariationsLeft (derivList p) c -
      TauCeti.Sturm.signVariationsAt (derivList p) c - p.rootMultiplicity c) :=
  (local_budan_fourier_step hp c).2

end LocalDerivList

/-! ### Budan–Fourier theorem on bounded and extended intervals -/

section BudanFourier

/-- Total number of roots of `f` in the half-open interval `(a, b]` in `WithBot (WithTop R)`,
counted with multiplicity. -/
noncomputable def countRootsIoc {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (f : R[X]) (a b : WithBot (WithTop R)) : ℕ :=
  (f.roots.filter fun r ↦ a < extOf r ∧ extOf r ≤ b).card

/-- Definitional unfolding of `Polynomial.countRootsIoc`. -/
theorem countRootsIoc_def {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (f : R[X]) (a b : WithBot (WithTop R)) :
    countRootsIoc f a b = (f.roots.filter fun r ↦ a < extOf r ∧ extOf r ≤ b).card :=
  rfl

@[simp]
theorem countRootsIoc_zero {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (a b : WithBot (WithTop R)) :
    countRootsIoc (0 : R[X]) a b = 0 := by
  simp [countRootsIoc_def]

/-- Characterization of `countRootsIoc` on finite endpoints `extOf a` and `extOf b`. -/
@[simp, grind =]
theorem countRootsIoc_extOf {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (f : R[X]) (a b : R) :
    countRootsIoc f (extOf a) (extOf b) = (f.roots.filter fun r ↦ a < r ∧ r ≤ b).card := by
  simp [countRootsIoc_def]

/-- On `(⊥, ⊤]`, `countRootsIoc` counts all roots of `f` in `R` with multiplicity. -/
@[simp, grind =]
theorem countRootsIoc_bot_top {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R] (f : R[X]) :
    countRootsIoc f ⊥ ⊤ = f.roots.card := by
  simp [countRootsIoc_def]

/-- On `(extOf 0, ⊤]`, `countRootsIoc` counts the positive roots of `f` with multiplicity. -/
@[simp, grind =]
theorem countRootsIoc_extOf_zero_top {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (f : R[X]) :
    countRootsIoc f (extOf 0) ⊤ = f.roots.countP (0 < ·) := by
  simp [countRootsIoc_def, Multiset.countP_eq_card_filter]

/-- `countRootsIoc` never exceeds total root multiplicity `f.roots.card`. -/
theorem countRootsIoc_le_card_roots {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (f : R[X]) (a b : WithBot (WithTop R)) :
    countRootsIoc f a b ≤ f.roots.card := by
  rw [countRootsIoc_def]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

private lemma countRootsIoc_eq_sum_rootMultiplicity {R : Type*} [CommRing R] [IsDomain R]
    [LinearOrder R] {f : R[X]} (a b : R) :
    countRootsIoc f (extOf a) (extOf b) =
      ∑ r ∈ f.roots.toFinset with a < r ∧ r ≤ b, f.rootMultiplicity r := by
  rw [countRootsIoc_extOf]
  symm
  rw [← Multiset.sum_count_eq_card (s := f.roots.toFinset.filter fun r ↦ a < r ∧ r ≤ b)
    (m := f.roots.filter fun r ↦ a < r ∧ r ≤ b)
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hr).1,
       (Multiset.mem_filter.mp hr).2⟩)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Multiset.count_filter, count_roots]
  simp [(Finset.mem_filter.mp hr).2]

private lemma budan_fourier_finite_aux {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a < b) :
    countRootsIoc f (extOf a) (extOf b) ≤
        TauCeti.Sturm.signVariationsAt (derivList f) a -
          TauCeti.Sturm.signVariationsAt (derivList f) b ∧
      Even (TauCeti.Sturm.signVariationsAt (derivList f) a -
        TauCeti.Sturm.signVariationsAt (derivList f) b - countRootsIoc f (extOf a) (extOf b)) := by
  classical
  set cs := derivList f
  have hne : ∀ q ∈ cs, q ≠ 0 := fun q hq ↦ ne_zero_of_mem_derivList hf hq
  set S : Finset R := cs.toFinset.biUnion fun q ↦ q.roots.toFinset
  have hS_iff (x : R) : x ∈ S ↔ ∃ q ∈ cs, q.eval x = 0 := by
    simp only [S, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
    exact ⟨fun ⟨q, hq, hqr⟩ ↦ ⟨q, hq, (mem_roots (hne q hq)).mp hqr⟩,
      fun ⟨q, hq, hqz⟩ ↦ ⟨q, hq, (mem_roots (hne q hq)).mpr hqz⟩⟩
  obtain ⟨ua, haua, hua⟩ := cs.exists_signs_right a
  obtain ⟨ub, hbub, hub⟩ := cs.exists_signs_right b
  obtain ⟨a', haa', ha'min⟩ := exists_between (lt_min haua hab)
  have ha'u : a' < ua := ha'min.trans_le (min_le_left _ _)
  have ha'b : a' < b := ha'min.trans_le (min_le_right _ _)
  obtain ⟨b', hbb', hb'u⟩ := exists_between hbub
  have ha'S : a' ∉ S := fun h ↦ by
    obtain ⟨q, hq, hqz⟩ := (hS_iff a').mp h
    exact eval_ne_zero_of_sign_eq_derivSignRight (hne q hq) (hua q hq a' ⟨haa', ha'u⟩) hqz
  have hb'S : b' ∉ S := fun h ↦ by
    obtain ⟨q, hq, hqz⟩ := (hS_iff b').mp h
    exact eval_ne_zero_of_sign_eq_derivSignRight (hne q hq) (hub q hq b' ⟨hbb', hb'u⟩) hqz
  have ha'V : TauCeti.Sturm.signVariationsAt cs a' = TauCeti.Sturm.signVariationsAt cs a := by
    rw [TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦ hua q hq a' ⟨haa', ha'u⟩,
      signVariationsRight_derivList hf a]
  have hb'V : TauCeti.Sturm.signVariationsAt cs b' = TauCeti.Sturm.signVariationsAt cs b := by
    rw [TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦ hub q hq b' ⟨hbb', hb'u⟩,
      signVariationsRight_derivList hf b]
  have hjump_sum := Finset.sum_jumps S (fun x ↦ (TauCeti.Sturm.signVariationsAt cs x : ℤ))
    (fun x ↦ (TauCeti.Sturm.signVariationsLeft cs x : ℤ) -
      (TauCeti.Sturm.signVariationsRight cs x : ℤ))
    (fun c d _ _ hcd hno ↦ by
      congr 1
      refine TauCeti.Sturm.signVariationsAt_const cs hcd.le fun q hq x hx hqx ↦ ?_
      exact hno x ((hS_iff x).mpr ⟨q, hq, hqx⟩) hx)
    (fun c r d _ _ hcr hrd _ hsingle ↦ by
      have hcL : TauCeti.Sturm.signVariationsAt cs c = TauCeti.Sturm.signVariationsLeft cs r :=
        TauCeti.Sturm.signVariationsAt_eq_left fun q hq ↦
          (q.signs_at_isolated_point hcr hrd fun x hx hxr hqx ↦
            hxr (hsingle x ((hS_iff x).mpr ⟨q, hq, hqx⟩) hx)).1
      have hdR : TauCeti.Sturm.signVariationsAt cs d = TauCeti.Sturm.signVariationsRight cs r :=
        TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦
          (q.signs_at_isolated_point hcr hrd fun x hx hxr hqx ↦
            hxr (hsingle x ((hS_iff x).mpr ⟨q, hq, hqx⟩) hx)).2
      rw [hcL, hdR])
    (ha'b.trans hbb') ha'S hb'S
  rw [ha'V, hb'V] at hjump_sum
  have hfilter : S.filter (fun x ↦ a' < x ∧ x < b') = S.filter (fun x ↦ a < x ∧ x ≤ b) := by
    refine Finset.filter_congr fun x hx ↦ ⟨fun ⟨ha'x, hxb'⟩ ↦ ?_, fun ⟨hax, hxb⟩ ↦ ?_⟩
    · refine ⟨haa'.trans ha'x, le_of_not_gt fun hbx ↦ ?_⟩
      obtain ⟨q, hq, hqx⟩ := (hS_iff x).mp hx
      exact eval_ne_zero_of_sign_eq_derivSignRight (hne q hq)
        (hub q hq x ⟨hbx, hxb'.trans hb'u⟩) hqx
    · refine ⟨lt_of_not_ge fun hxa' ↦ ?_, hxb.trans_lt hbb'⟩
      obtain ⟨q, hq, hqx⟩ := (hS_iff x).mp hx
      exact eval_ne_zero_of_sign_eq_derivSignRight (hne q hq)
        (hua q hq x ⟨hax, hxa'.trans_lt ha'u⟩) hqx
  rw [hfilter] at hjump_sum
  have hsub_roots : f.roots.toFinset.filter (fun x ↦ a < x ∧ x ≤ b) ⊆
      S.filter (fun x ↦ a < x ∧ x ≤ b) := by
    intro x hx
    obtain ⟨hxr, hax, hxb⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨(hS_iff x).mpr ⟨f, ?_, ?_⟩, hax, hxb⟩
    · exact mem_derivList.mpr ⟨0, Nat.zero_le _, rfl⟩
    · exact (mem_roots hf).mp (Multiset.mem_toFinset.mp hxr)
  have hsum_mult : (countRootsIoc f (extOf a) (extOf b) : ℤ) =
      ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ b), (f.rootMultiplicity x : ℤ) := by
    rw [countRootsIoc_eq_sum_rootMultiplicity]
    push_cast
    refine Finset.sum_subset hsub_roots fun x hxS hxn ↦ ?_
    have hxn' : x ∉ f.roots.toFinset := fun hxf ↦
      hxn (Finset.mem_filter.mpr ⟨hxf, (Finset.mem_filter.mp hxS).2⟩)
    rw [Multiset.mem_toFinset, mem_roots hf] at hxn'
    simp [rootMultiplicity_eq_zero hxn']
  have hterm (x : R) :
      (f.rootMultiplicity x : ℤ) ≤
          (TauCeti.Sturm.signVariationsLeft cs x : ℤ) -
            (TauCeti.Sturm.signVariationsRight cs x : ℤ) ∧
        Even ((TauCeti.Sturm.signVariationsLeft cs x : ℤ) -
          (TauCeti.Sturm.signVariationsRight cs x : ℤ) - (f.rootMultiplicity x : ℤ)) := by
    have hR : TauCeti.Sturm.signVariationsRight cs x = TauCeti.Sturm.signVariationsAt cs x :=
      signVariationsRight_derivList hf x
    have hL : TauCeti.Sturm.signVariationsAt cs x + f.rootMultiplicity x ≤
        TauCeti.Sturm.signVariationsLeft cs x :=
      signVariationsAt_derivList_add_rootMultiplicity_le_left hf x
    have hE : Even (TauCeti.Sturm.signVariationsLeft cs x - TauCeti.Sturm.signVariationsAt cs x -
        f.rootMultiplicity x) := even_signVariationsLeft_derivList_sub hf x
    obtain ⟨k, hk⟩ := hE
    rw [hR]
    exact ⟨by omega, ⟨(k : ℤ), by omega⟩⟩
  have hsum_le : (countRootsIoc f (extOf a) (extOf b) : ℤ) ≤
      (TauCeti.Sturm.signVariationsAt cs a : ℤ) - (TauCeti.Sturm.signVariationsAt cs b : ℤ) := by
    rw [hsum_mult, hjump_sum]
    exact Finset.sum_le_sum fun x _ ↦ (hterm x).1
  have hsum_even : Even ((TauCeti.Sturm.signVariationsAt cs a : ℤ) -
      (TauCeti.Sturm.signVariationsAt cs b : ℤ) - (countRootsIoc f (extOf a) (extOf b) : ℤ)) := by
    rw [hjump_sum, hsum_mult, ← Finset.sum_sub_distrib]
    induction (S.filter fun x ↦ a < x ∧ x ≤ b) using Finset.induction_on with
    | empty => simp
    | insert x T hxT ihT =>
      rw [Finset.sum_insert hxT]
      exact (hterm x).2.add ihT
  obtain ⟨k, hk⟩ := hsum_even
  exact ⟨by omega, ⟨k.toNat, by omega⟩⟩

section RealClosedBudanFourier

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [IsRealClosed R] in
private lemma budan_fourier_reduce_left {f : R[X]} (hf : f ≠ 0)
    {a b : WithBot (WithTop R)} (hab : a < b) :
    ∃ x₀ : R, extOf x₀ < b ∧
      signVariationsAtExt (derivList f) a =
        TauCeti.Sturm.signVariationsAt (derivList f) x₀ ∧
      countRootsIoc f a b = countRootsIoc f (extOf x₀) b := by
  have hne : ∀ q ∈ derivList f, q ≠ 0 := fun q hq ↦ ne_zero_of_mem_derivList hf hq
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩
  · obtain ⟨B₁, hB₁, hR₁⟩ := TauCeti.Sturm.exists_atBot (derivList f) hne
    have hx₀ : ∃ x₀ : R, extOf x₀ < b ∧ x₀ < B₁ := by
      rcases eq_bot_or_top_or_extOf b with rfl | rfl | ⟨y, rfl⟩
      · exact absurd hab (lt_irrefl _)
      · exact ⟨B₁ - 1, extOf_lt_top _, sub_one_lt _⟩
      · exact ⟨min y B₁ - 1,
          extOf_lt_extOf_iff.mpr ((sub_one_lt _).trans_le (min_le_left _ _)),
          (sub_one_lt _).trans_le (min_le_right _ _)⟩
    obtain ⟨x₀, hx₀b, hx₀B⟩ := hx₀
    refine ⟨x₀, hx₀b, ?_, ?_⟩
    · rw [signVariationsAtExt_bot, hB₁ x₀ hx₀B]
    · rw [countRootsIoc_def, countRootsIoc_def]
      congr 1
      refine Multiset.filter_congr fun r hr ↦ ?_
      have hrz : f.eval r = 0 := (mem_roots hf).mp hr
      have hfmem : f ∈ derivList f := mem_derivList.mpr ⟨0, Nat.zero_le _, rfl⟩
      have hxr : x₀ < r := hx₀B.trans_le (hR₁ f hfmem r hrz)
      simp [hxr]
  · exact absurd hab (not_lt_of_ge le_top)
  · exact ⟨x, hab, signVariationsAtExt_extOf _ x, rfl⟩

omit [IsRealClosed R] in
private lemma budan_fourier_reduce_right {f : R[X]} (hf : f ≠ 0) (x₀ : R)
    {b : WithBot (WithTop R)} (hab : extOf x₀ < b) :
    ∃ y₀ : R, x₀ < y₀ ∧
      signVariationsAtExt (derivList f) b =
        TauCeti.Sturm.signVariationsAt (derivList f) y₀ ∧
      countRootsIoc f (extOf x₀) b = countRootsIoc f (extOf x₀) (extOf y₀) := by
  have hne : ∀ q ∈ derivList f, q ≠ 0 := fun q hq ↦ ne_zero_of_mem_derivList hf hq
  rcases eq_bot_or_top_or_extOf b with rfl | rfl | ⟨y, rfl⟩
  · exact absurd hab (not_lt_of_ge bot_le)
  · obtain ⟨B₂, hB₂, hR₂⟩ := TauCeti.Sturm.exists_atTop (derivList f) hne
    let y₀ := max x₀ B₂ + 1
    have hxy₀ : x₀ < y₀ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hBy₀ : B₂ < y₀ := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    refine ⟨y₀, hxy₀, ?_, ?_⟩
    · rw [signVariationsAtExt_top, hB₂ y₀ hBy₀]
    · rw [countRootsIoc_def, countRootsIoc_def]
      congr 1
      refine Multiset.filter_congr fun r hr ↦ ?_
      have hrz : f.eval r = 0 := (mem_roots hf).mp hr
      have hfmem : f ∈ derivList f := mem_derivList.mpr ⟨0, Nat.zero_le _, rfl⟩
      have hry₀ : r ≤ y₀ := (hR₂ f hfmem r hrz).trans hBy₀.le
      simp [hry₀]
  · exact ⟨y, extOf_lt_extOf_iff.mp hab, signVariationsAtExt_extOf _ y, rfl⟩

/-- **Budan–Fourier Theorem (extended endpoints)**: for a nonzero polynomial `f` over an ordered
real closed field `R` and any `a < b` in `WithBot (WithTop R)`, the number of roots of `f` in
`(a, b]` counted with multiplicity is at most `V(a) - V(b)` (where `V` counts sign variations of
`derivList f`), and the difference `V(a) - V(b) - countRootsIoc f a b` is even. -/
theorem budan_fourier {f : R[X]} (hf : f ≠ 0) {a b : WithBot (WithTop R)} (hab : a < b) :
    countRootsIoc f a b ≤
        signVariationsAtExt (derivList f) a - signVariationsAtExt (derivList f) b ∧
      Even (signVariationsAtExt (derivList f) a - signVariationsAtExt (derivList f) b -
        countRootsIoc f a b) := by
  obtain ⟨x₀, hx₀b, hVa, hca⟩ := budan_fourier_reduce_left hf hab
  obtain ⟨y₀, hxy₀, hVb, hcb⟩ := budan_fourier_reduce_right hf x₀ hx₀b
  rw [hVa, hVb, hca, hcb]
  exact budan_fourier_finite_aux hf hxy₀

/-- **Budan–Fourier upper bound (extended endpoints)**: for `f ≠ 0` and `a < b`, the root count on
`(a, b]` is at most `signVariationsAtExt (derivList f) a - signVariationsAtExt (derivList f) b`. -/
theorem budan_fourier_le {f : R[X]} (hf : f ≠ 0) {a b : WithBot (WithTop R)} (hab : a < b) :
    countRootsIoc f a b ≤
      signVariationsAtExt (derivList f) a - signVariationsAtExt (derivList f) b :=
  (budan_fourier hf hab).1

/-- **Budan–Fourier parity (extended endpoints)**: for `f ≠ 0` and `a < b`, the excess
`signVariationsAtExt (derivList f) a - signVariationsAtExt (derivList f) b - countRootsIoc f a b`
is even. -/
theorem even_budan_fourier_sub {f : R[X]} (hf : f ≠ 0) {a b : WithBot (WithTop R)}
    (hab : a < b) :
    Even (signVariationsAtExt (derivList f) a - signVariationsAtExt (derivList f) b -
      countRootsIoc f a b) :=
  (budan_fourier hf hab).2

/-- **Budan–Fourier Theorem (finite endpoints)**: for `f ≠ 0` and `a < b` in `R`, the number of
roots of `f` in `(a, b]` counted with multiplicity is at most `V(a) - V(b)` with even excess. -/
theorem budan_fourier_Ioc {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a < b) :
    (f.roots.filter fun r ↦ a < r ∧ r ≤ b).card ≤
        TauCeti.Sturm.signVariationsAt (derivList f) a -
          TauCeti.Sturm.signVariationsAt (derivList f) b ∧
      Even (TauCeti.Sturm.signVariationsAt (derivList f) a -
        TauCeti.Sturm.signVariationsAt (derivList f) b -
        (f.roots.filter fun r ↦ a < r ∧ r ≤ b).card) := by
  simpa [countRootsIoc_extOf] using budan_fourier hf (extOf_lt_extOf_iff.mpr hab)

/-- **Budan–Fourier upper bound (finite endpoints)**. -/
theorem budan_fourier_Ioc_le {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a < b) :
    (f.roots.filter fun r ↦ a < r ∧ r ≤ b).card ≤
      TauCeti.Sturm.signVariationsAt (derivList f) a -
        TauCeti.Sturm.signVariationsAt (derivList f) b :=
  (budan_fourier_Ioc hf hab).1

/-- **Budan–Fourier parity (finite endpoints)**. -/
theorem even_budan_fourier_Ioc_sub {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a < b) :
    Even (TauCeti.Sturm.signVariationsAt (derivList f) a -
      TauCeti.Sturm.signVariationsAt (derivList f) b -
      (f.roots.filter fun r ↦ a < r ∧ r ≤ b).card) :=
  (budan_fourier_Ioc hf hab).2

end RealClosedBudanFourier

/-- **Budan–Fourier Theorem on `EReal`**: real extended-interval formulation for `a < b : EReal` via
`Polynomial.erealEquivWithBotWithTop`. -/
theorem budan_fourier_ereal {f : ℝ[X]} (hf : f ≠ 0) {a b : EReal} (hab : a < b) :
    countRootsIoc f (erealEquivWithBotWithTop a) (erealEquivWithBotWithTop b) ≤
        signVariationsAtExt (derivList f) (erealEquivWithBotWithTop a) -
          signVariationsAtExt (derivList f) (erealEquivWithBotWithTop b) ∧
      Even (signVariationsAtExt (derivList f) (erealEquivWithBotWithTop a) -
        signVariationsAtExt (derivList f) (erealEquivWithBotWithTop b) -
        countRootsIoc f (erealEquivWithBotWithTop a) (erealEquivWithBotWithTop b)) :=
  budan_fourier hf (erealEquivWithBotWithTop.strictMono hab)

end BudanFourier

/-! ### Descartes' Rule of Signs parity -/

section Descartes

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Descartes' Rule of Signs parity**: over an ordered real closed field `R`, the difference
between the coefficient sign variations `P.signVariations` and the number of positive roots of `P`
(counted with multiplicity) is even. -/
theorem even_signVariations_sub_countP_pos (P : R[X]) :
    Even (P.signVariations - P.roots.countP (0 < ·)) := by
  by_cases hP : P = 0
  · simp [hP]
  have hbf := even_budan_fourier_sub hP (extOf_lt_top (0 : R))
  rw [signVariationsAtExt_derivList_zero, signVariationsAtExt_derivList_top,
    countRootsIoc_extOf_zero_top, Nat.sub_zero] at hbf
  exact hbf

/-- **Descartes' Rule of Signs (full form)**: over an ordered real closed field `R`, every
polynomial `P : R[X]` has at most `P.signVariations` positive roots (counted with multiplicity),
and `P.signVariations - P.roots.countP (0 < ·)` is even. -/
theorem descartes_rule_of_signs (P : R[X]) :
    P.roots.countP (0 < ·) ≤ P.signVariations ∧
      Even (P.signVariations - P.roots.countP (0 < ·)) :=
  ⟨P.roots_countP_pos_le_signVariations, even_signVariations_sub_countP_pos P⟩

/-- **Descartes' Rule of Signs for negative roots**: applying `descartes_rule_of_signs` to
`P.comp (-X)` bounds the negative roots of `P` (with multiplicity) by `(P.comp (-X)).signVariations`
with even difference. -/
theorem descartes_rule_of_signs_neg (P : R[X]) :
    P.roots.countP (· < 0) ≤ (P.comp (-X)).signVariations ∧
      Even ((P.comp (-X)).signVariations - P.roots.countP (· < 0)) := by
  have hcount : P.roots.countP (· < 0) = (P.comp (-X)).roots.countP (0 < ·) := by
    rw [roots_comp_neg_X, Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    exact Multiset.filter_congr fun x _ ↦ by simp
  rw [hcount]
  exact descartes_rule_of_signs (P.comp (-X))

end Descartes

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma real_sqrt_pos {y : ℝ} (hy : 0 < y) : ∃ z : ℝ, 0 < z ∧ z ^ 2 = y := by
  obtain ⟨w, hw⟩ := IsRealClosed.nonneg_iff_isSquare.mp hy.le
  rcases le_or_gt 0 w with hw0 | hw0
  · exact ⟨w, lt_of_le_of_ne hw0 fun h ↦ by subst h; linarith, by linarith⟩
  · exact ⟨-w, neg_pos.mpr hw0, by linarith⟩

private lemma root_two_pow_fourth_pos :
    ∃ α : ℝ, 0 < α ∧ 1 < α ∧ α < 2 ∧ α ^ 4 = 2 := by
  obtain ⟨s, hs_pos, hs_sq⟩ := real_sqrt_pos (by norm_num : (0 : ℝ) < 2)
  obtain ⟨α, hα_pos, hα_sq⟩ := real_sqrt_pos hs_pos
  have hα4 : α ^ 4 = 2 := by calc
    α ^ 4 = (α ^ 2) ^ 2 := by ring
    _ = s ^ 2 := by rw [hα_sq]
    _ = 2 := hs_sq
  have hα_gt1 : 1 < α := by
    by_contra hle
    push Not at hle
    have hpow : α ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hα_pos.le hle 4
    linarith
  have hα_lt2 : α < 2 := by
    by_contra hge
    push Not at hge
    have hpow : (2 : ℝ) ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  exact ⟨α, hα_pos, hα_gt1, hα_lt2, hα4⟩

private lemma decic_roots :
    ∃ α : ℝ, 0 < α ∧ 1 < α ∧ α < 2 ∧ α ^ 4 = 2 ∧
      (X * (2 * X - 3) * (X ^ 4 - 2) ^ 2 : ℝ[X]) ≠ 0 ∧
      (X * (2 * X - 3) * (X ^ 4 - 2) ^ 2 : ℝ[X]).roots = {0, 3 / 2, α, α, -α, -α} := by
  obtain ⟨α, hα_pos, hα_gt1, hα_lt2, hα4⟩ := root_two_pow_fourth_pos
  have hx4 : (X ^ 4 - 2 : ℝ[X]) = (X - C α) * (X + C α) * (X ^ 2 + C (α ^ 2)) := by
    have h2 : (2 : ℝ[X]) = C (α ^ 4) := by rw [← C_ofNat 2, hα4]
    rw [h2, map_pow, map_pow]
    ring
  have hquad_roots : (X ^ 2 + C (α ^ 2) : ℝ[X]).roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hq0 : (X ^ 2 + C (α ^ 2) : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval 0) h0
      simp only [eval_add, eval_pow, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, eval_zero] at this
      nlinarith [sq_pos_of_pos hα_pos]
    have hrz := (mem_roots hq0).mp hr
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hrz
    nlinarith [sq_nonneg r, sq_pos_of_pos hα_pos]
  have h2x3 : (2 * X - 3 : ℝ[X]) = C 2 * (X - C (3 / 2)) := by
    rw [mul_sub, ← C_mul, show (2 : ℝ) * (3 / 2) = 3 by norm_num, C_ofNat 2, C_ofNat 3]
  have hp0 : (X * (2 * X - 3) * (X ^ 4 - 2) ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (eval 1) h0
    norm_num at this
  have hp_fac : (X * (2 * X - 3) * (X ^ 4 - 2) ^ 2 : ℝ[X]) =
      C 2 * X * (X - C (3 / 2)) * (X - C α) ^ 2 * (X + C α) ^ 2 * (X ^ 2 + C (α ^ 2)) ^ 2 := by
    rw [h2x3, hx4]
    ring
  have hne0 : C 2 * X * (X - C (3 / 2)) * (X - C α) ^ 2 * (X + C α) ^ 2 *
      (X ^ 2 + C (α ^ 2)) ^ 2 ≠ 0 := hp_fac ▸ hp0
  have hne1 := left_ne_zero_of_mul hne0
  have hne2 := left_ne_zero_of_mul hne1
  have hne3 := left_ne_zero_of_mul hne2
  have hne4 := left_ne_zero_of_mul hne3
  refine ⟨α, hα_pos, hα_gt1, hα_lt2, hα4, hp0, ?_⟩
  rw [hp_fac, roots_mul hne0, roots_mul hne1, roots_mul hne2, roots_mul hne3, roots_mul hne4]
  simp only [roots_C, roots_X, roots_X_sub_C, roots_pow, hquad_roots, zero_add]
  rw [show (X + C α : ℝ[X]) = X - C (-α) by simp [sub_eq_add_neg], roots_X_sub_C,
    two_nsmul, two_nsmul]
  simp only [nsmul_zero, add_zero, Multiset.singleton_add, Multiset.cons_add,
    Multiset.insert_eq_cons]

/-- Non-sharpness witness on `ℝ`: `X ^ 2 + 1` has no real roots (`countRootsIoc = 0`), while the
Budan–Fourier drop from `⊥` to `⊤` is `2 - 0 = 2`, exceeding `0` by the even gap `2`. -/
theorem budan_fourier_quadratic_witness :
    let p : ℝ[X] := X ^ 2 + 1
    countRootsIoc p ⊥ ⊤ = 0 ∧
      signVariationsAtExt (derivList p) ⊥ = 2 ∧
      signVariationsAtExt (derivList p) ⊤ = 0 := by
  intro p
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hroots : p.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
    have hrz := (mem_roots hp0).mp hr
    simp only [IsRoot.def, p, eval_add, eval_pow, eval_X, eval_one] at hrz
    nlinarith [sq_nonneg r]
  refine ⟨?_, ?_, ?_⟩
  · simp [hroots]
  · rw [signVariationsAtExt_derivList_bot, hdeg]
  · rw [signVariationsAtExt_derivList_top]

/-- Sharpness witness on `ℝ`: `X ^ 2 - 1` has `2` roots in `(-2, 1]` (specifically `-1` and `1`,
showing the right endpoint `1` is included), matching the exact Budan–Fourier drop `2 - 0 = 2`. -/
theorem budan_fourier_sharp_quadratic_witness :
    let p : ℝ[X] := X ^ 2 - 1
    countRootsIoc p (extOf (-2)) (extOf 1) = 2 ∧
      TauCeti.Sturm.signVariationsAt (derivList p) (-2) = 2 ∧
      TauCeti.Sturm.signVariationsAt (derivList p) 1 = 0 := by
  intro p
  have hfac : p = (X - 1) * (X + 1) := by
    dsimp [p]
    ring
  have hroots : p.roots = {1, -1} := by
    have h1ne : (X - C 1 : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
    have h2ne : (X + C 1 : ℝ[X]) ≠ 0 := by
      rw [show (X + C 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg]]
      exact X_sub_C_ne_zero _
    rw [hfac, ← C_1, roots_mul (mul_ne_zero h1ne h2ne), roots_X_sub_C,
      show (X + C 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg], roots_X_sub_C,
      Multiset.singleton_add, ← Multiset.insert_eq_cons]
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hd : derivList p = [X ^ 2 - 1, 2 * X, 2] := by
    rw [derivList_def, hdeg]
    simp [List.range_succ, p, Function.iterate_succ_apply', one_add_one_eq_two, C_ofNat 2]
  refine ⟨?_, ?_, ?_⟩
  · rw [countRootsIoc_extOf, hroots,
      show ({1, -1} : Multiset ℝ) = ([1, -1] : List ℝ) from rfl,
      Multiset.filter_coe, Multiset.coe_card]
    simp [show (-2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 by norm_num,
      show (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 1 by norm_num]
  · rw [TauCeti.Sturm.signVariationsAt_def, hd, ← List.signVariations_map_sign]
    simp only [List.map_cons, List.map_nil, eval_sub, eval_pow, eval_X, eval_one, eval_mul,
      eval_ofNat]
    norm_num
    decide
  · rw [TauCeti.Sturm.signVariationsAt_def, hd, ← List.signVariations_map_sign]
    simp only [List.map_cons, List.map_nil, eval_sub, eval_pow, eval_X, eval_one, eval_mul,
      eval_ofNat]
    norm_num
    decide

/-- Sharpness witness for Descartes' Rule of Signs on `ℝ` with a boundary root at `0` and an
irrational double root at `2 ^ (1 / 4)`: `X * (2 * X - 3) * (X ^ 4 - 2) ^ 2` has `3` positive
roots (counted with multiplicity) and `3` coefficient sign variations. -/
theorem descartes_sharp_decic_witness :
    let p : ℝ[X] := X * (2 * X - 3) * (X ^ 4 - 2) ^ 2
    p.roots.countP (0 < ·) = 3 ∧ p.signVariations = 3 := by
  intro p
  obtain ⟨α, hα_pos, _, _, _, hp0, hroots⟩ := decic_roots
  have hcount : p.roots.countP (0 < ·) = 3 := by
    rw [show p = X * (2 * X - 3) * (X ^ 4 - 2) ^ 2 from rfl, hroots,
      show ({0, 3 / 2, α, α, -α, -α} : Multiset ℝ) =
        ([0, 3 / 2, α, α, -α, -α] : List ℝ) from rfl, Multiset.coe_countP]
    simp [hα_pos, hα_pos.le, show (0 : ℝ) < 3 / 2 by norm_num]
  have hp_expand : p = 2 * X ^ 10 - 3 * X ^ 9 - 8 * X ^ 6 + 12 * X ^ 5 + 8 * X ^ 2 - 12 * X := by
    dsimp [p]
    ring
  have hdeg : p.natDegree = 10 := by
    rw [hp_expand]
    compute_degree!
  have hcoeff : p.coeffList = [2, -3, 0, 0, -8, 12, 0, 0, 8, -12, 0] := by
    have hp0' : p ≠ 0 := hp0
    rw [coeffList_of_ne_zero hp0', hdeg, hp_expand]
    simp only [← C_ofNat 2, ← C_ofNat 3, ← C_ofNat 8, ← C_ofNat 12]
    simp only [List.range_succ, List.range_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    norm_num [coeff_X_pow]
  refine ⟨hcount, ?_⟩
  rw [signVariations, hcoeff, ← List.signVariations_map_sign]
  simp only [List.map_cons, List.map_nil, sign_zero,
    sign_pos (by norm_num : (0 : ℝ) < 2), sign_neg (by norm_num : (-3 : ℝ) < 0),
    sign_neg (by norm_num : (-8 : ℝ) < 0), sign_pos (by norm_num : (0 : ℝ) < 12),
    sign_pos (by norm_num : (0 : ℝ) < 8), sign_neg (by norm_num : (-12 : ℝ) < 0)]
  decide

/-- Half-open interval root-count witness on `ℝ` for `X * (2 * X - 3) * (X ^ 4 - 2) ^ 2` on
`(-2, 1]`, capturing `0` (multiplicity `1`) and `-2 ^ (1 / 4)` (multiplicity `2`). -/
theorem budan_fourier_decic_Ioc_witness :
    let p : ℝ[X] := X * (2 * X - 3) * (X ^ 4 - 2) ^ 2
    countRootsIoc p (extOf (-2)) (extOf 1) = 3 ∧
      3 ≤ TauCeti.Sturm.signVariationsAt (derivList p) (-2) -
        TauCeti.Sturm.signVariationsAt (derivList p) 1 ∧
      Even (TauCeti.Sturm.signVariationsAt (derivList p) (-2) -
        TauCeti.Sturm.signVariationsAt (derivList p) 1 -
        countRootsIoc p (extOf (-2)) (extOf 1)) := by
  intro p
  obtain ⟨α, _, hα_gt1, hα_lt2, _, hp0, hroots⟩ := decic_roots
  have hcnt : countRootsIoc p (extOf (-2)) (extOf 1) = 3 := by
    rw [countRootsIoc_extOf, show p = X * (2 * X - 3) * (X ^ 4 - 2) ^ 2 from rfl, hroots,
      show ({0, 3 / 2, α, α, -α, -α} : Multiset ℝ) =
        ([0, 3 / 2, α, α, -α, -α] : List ℝ) from rfl, Multiset.filter_coe, Multiset.coe_card]
    have h0 : (-2 : ℝ) < 0 ∧ (0 : ℝ) ≤ 1 := by norm_num
    have h32 : ¬ ((-2 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) ≤ 1) := by norm_num
    have hα : ¬ ((-2 : ℝ) < α ∧ α ≤ 1) := by intro ⟨_, h⟩; linarith
    have hnα : (-2 : ℝ) < -α ∧ -α ≤ 1 := ⟨by linarith, by linarith⟩
    simp [h0, h32, hα, hnα]
  have hbf := budan_fourier_Ioc hp0 (by norm_num : (-2 : ℝ) < 1)
  rw [← countRootsIoc_extOf, hcnt] at hbf
  exact ⟨hcnt, hbf.1, by simpa [hcnt] using hbf.2⟩

/-- Sharpness witness showing `[IsRealClosed R]` cannot be omitted from Descartes parity or
Budan–Fourier: over `ℚ`, `X ^ 2 - 2` has `1` coefficient sign change and `0` rational roots,
giving odd difference `1`. -/
theorem descartes_parity_fails_rat_witness :
    let p : ℚ[X] := X ^ 2 - 2
    p.signVariations = 1 ∧ p.roots.countP (0 < ·) = 0 ∧
      ¬ Even (p.signVariations - p.roots.countP (0 < ·)) := by
  intro p
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hroots : p.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hrz : r ^ 2 = 2 := by
      have := (mem_roots hp0).mp hr
      simp only [IsRoot.def, p, eval_sub, eval_pow, eval_X, eval_ofNat] at this
      linarith
    have hsq : IsSquare (2 : ℚ) := ⟨r, by linarith⟩
    have hnat : IsSquare (2 : ℕ) := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using hsq)
    obtain ⟨k, hk⟩ := hnat
    rcases le_or_gt k 1 with hk1 | hk2
    · interval_cases k <;> omega
    · nlinarith
  have hcoeff : p.coeffList = [1, 0, -2] := by
    rw [coeffList_of_ne_zero hp0, hdeg]
    simp only [List.range_succ, List.range_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    norm_num [p, coeff_X_pow]
  have hsv : p.signVariations = 1 := by
    rw [signVariations, hcoeff]
    decide
  refine ⟨hsv, ?_, ?_⟩
  · simp [hroots]
  · simp [hsv, hroots]

end Witnesses

end Polynomial
