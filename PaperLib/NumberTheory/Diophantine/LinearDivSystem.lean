module

public import PaperLib.NumberTheory.Diophantine.PosExistential
public import Mathlib.Computability.Primrec.List

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear Equation–Divisibility Systems and Conjunctive Definability

This module develops inhomogeneous integer linear equation–divisibility systems
`FirstOrder.AddDvd.LinearDivSystem`, their primitive-recursive `Primcodable` coding via
length-checked integer lists, compilation into positive-existential sentences in
`Language.addDvd` ($\mathcal{L}_{\mathrm{div}} = \{=, 0, 1, +, \mid\}$), and the API for
conjunctively linear-divisibility definable sets (`ConjDefinable`), proved under standard Lean
axioms:

1. **Linear equation–divisibility systems (`FirstOrder.AddDvd.LinearDivSystem`)**: canonical
   representation as pairs of integer affine equation and divisibility lists
   `List (List ℤ × ℤ) × List ((List ℤ × ℤ) × (List ℤ × ℤ))`, solvability predicate
   `IsSolvable` with `_def`/`_iff` API, and finite-coordinate equivalence `isSolvable_iff_fin`.
2. **Positive-existential compilation**: `toAddDvdSentence`,
   `isPositiveExistential_toAddDvdSentence`, `realize_toAddDvdSentence_iff`,
   `IsLinearDivSentence`, `linearDivTheory`, coordinate pinning `fixFirstVarNat` with
   `primrec_fixFirstVarNat`, and primitive-recursive sentence coding
   `primrec_encodeSentence_toAddDvdSentence_fixFirstVarNat`.
3. **Conjunctive definability (`ConjDefinable`, `ConjDefinable₁`, `ConjDefinable₂`,
   `ConjDefinable₃`)**: closure under congruence, `Set.univ`, `∅`, integer affine equations and
   divisibilities, intersections, coordinate preimages, existential block projection, the
   squaring–multiplication equivalence over 2-torsion-free commutative rings, and polynomial-system
   compilation `ConjDefinable.of_mvPolynomial_list`.

## Main declarations

- `FirstOrder.AddDvd.LinearDivSystem`, `FirstOrder.AddDvd.LinearDivSystem.varBound`,
  `FirstOrder.AddDvd.LinearDivSystem.IsSolvable`,
  `FirstOrder.AddDvd.LinearDivSystem.isSolvable_def`,
  `FirstOrder.AddDvd.LinearDivSystem.isSolvable_iff`,
  `FirstOrder.AddDvd.LinearDivSystem.isSolvable_iff_fin`,
  `FirstOrder.AddDvd.LinearDivSystem.toAddDvdSentence`,
  `FirstOrder.AddDvd.LinearDivSystem.isPositiveExistential_toAddDvdSentence`,
  `FirstOrder.AddDvd.LinearDivSystem.realize_toAddDvdSentence_iff`,
  `FirstOrder.AddDvd.IsLinearDivSentence`, `FirstOrder.AddDvd.linearDivTheory`,
  `FirstOrder.AddDvd.LinearDivSystem.fixFirstVarNat`,
  `FirstOrder.AddDvd.LinearDivSystem.fixFirstVarNat_def`,
  `FirstOrder.AddDvd.LinearDivSystem.isSolvable_fixFirstVarNat_iff`,
  `FirstOrder.AddDvd.LinearDivSystem.primrec_fixFirstVarNat`,
  `FirstOrder.AddDvd.LinearDivSystem.primrec_encodeSentence_toAddDvdSentence_fixFirstVarNat`.
- `FirstOrder.AddDvd.ConjDefinable`, `FirstOrder.AddDvd.ConjDefinable₁`,
  `FirstOrder.AddDvd.ConjDefinable₂`, `FirstOrder.AddDvd.ConjDefinable₃`,
  `FirstOrder.AddDvd.conjDefinable_def`, `FirstOrder.AddDvd.ConjDefinable.congr`,
  `FirstOrder.AddDvd.ConjDefinable.univ`, `FirstOrder.AddDvd.ConjDefinable.empty`,
  `FirstOrder.AddDvd.ConjDefinable.of_intAffineEq`,
  `FirstOrder.AddDvd.ConjDefinable.of_intAffineDvd`,
  `FirstOrder.AddDvd.ConjDefinable.inter`,
  `FirstOrder.AddDvd.ConjDefinable.preimage_comp`,
  `FirstOrder.AddDvd.ConjDefinable.exists_finAdd`,
  `FirstOrder.AddDvd.ConjDefinable.sq_of_mul`,
  `FirstOrder.AddDvd.ConjDefinable.mul_of_sq`,
  `FirstOrder.AddDvd.ConjDefinable.mul_of_sq_of_isAddTorsionFree`,
  `FirstOrder.AddDvd.ConjDefinable.of_mvPolynomial_list`.

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.AddDvd

open Language Structure BoundedFormula

/-! ### 1. Linear Equation–Divisibility Systems and Effective Coding -/

/-- Type alias for a finite conjunction of inhomogeneous integer linear equations `(c, c₀)`
(`∑ i, c[i] • x i + c₀ = 0`) and integer linear divisibilities `((a, a₀), (b, b₀))`
(`(∑ i, a[i] • x i + a₀) ∣ (∑ i, b[i] • x i + b₀)`). -/
abbrev LinearDivSystem : Type :=
  List (List ℤ × ℤ) × List ((List ℤ × ℤ) × (List ℤ × ℤ))

namespace LinearDivSystem

/-- Strict upper bound on all variable indices appearing in `sys`. -/
@[expose] def varBound (sys : LinearDivSystem) : ℕ :=
  max (sys.1.foldr (fun eq acc ↦ max eq.1.length acc) 0)
    (sys.2.foldr (fun d acc ↦ max (max d.1.1.length d.2.1.length) acc) 0)

private lemma le_varBound_of_mem_fst {sys : LinearDivSystem} {eq : List ℤ × ℤ} (heq : eq ∈ sys.1) :
    eq.1.length ≤ sys.varBound := by
  have hfold : ∀ (l : List (List ℤ × ℤ)) {x : List ℤ × ℤ},
      x ∈ l → x.1.length ≤ l.foldr (fun e acc ↦ max e.1.length acc) 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_max_left _ _
      · exact (ih hxl).trans (le_max_right _ _)
  exact (hfold sys.1 heq).trans (le_max_left _ _)

private lemma le_varBound_of_mem_snd_fst {sys : LinearDivSystem}
    {d : (List ℤ × ℤ) × (List ℤ × ℤ)} (hd : d ∈ sys.2) : d.1.1.length ≤ sys.varBound := by
  have hfold : ∀ (l : List ((List ℤ × ℤ) × (List ℤ × ℤ))) {x : (List ℤ × ℤ) × (List ℤ × ℤ)},
      x ∈ l → x.1.1.length ≤ l.foldr (fun p acc ↦ max (max p.1.1.length p.2.1.length) acc) 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (ih hxl).trans (le_max_right _ _)
  exact (hfold sys.2 hd).trans (le_max_right _ _)

private lemma le_varBound_of_mem_snd_snd {sys : LinearDivSystem}
    {d : (List ℤ × ℤ) × (List ℤ × ℤ)} (hd : d ∈ sys.2) : d.2.1.length ≤ sys.varBound := by
  have hfold : ∀ (l : List ((List ℤ × ℤ) × (List ℤ × ℤ))) {x : (List ℤ × ℤ) × (List ℤ × ℤ)},
      x ∈ l → x.2.1.length ≤ l.foldr (fun p acc ↦ max (max p.1.1.length p.2.1.length) acc) 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (ih hxl).trans (le_max_right _ _)
  exact (hfold sys.2 hd).trans (le_max_right _ _)

/-- A `LinearDivSystem` `sys` is *solvable* over a ring `R` if there exists an assignment
`x : ℕ → R` simultaneously satisfying every equation in `sys.1` and every divisibility in
`sys.2`. -/
@[expose] def IsSolvable (R : Type*) [Ring R] (sys : LinearDivSystem) : Prop :=
  ∃ x : ℕ → R,
    (∀ eq ∈ sys.1, (∑ i : Fin eq.1.length, eq.1[i] • x i.val) + (eq.2 : R) = 0) ∧
    (∀ d ∈ sys.2,
      ((∑ i : Fin d.1.1.length, d.1.1[i] • x i.val) + (d.1.2 : R)) ∣
        ((∑ i : Fin d.2.1.length, d.2.1[i] • x i.val) + (d.2.2 : R)))

/-- Definitional equation for `LinearDivSystem.IsSolvable`. -/
theorem isSolvable_def (R : Type*) [Ring R] (sys : LinearDivSystem) :
    IsSolvable R sys =
      (∃ x : ℕ → R,
        (∀ eq ∈ sys.1, (∑ i : Fin eq.1.length, eq.1[i] • x i.val) + (eq.2 : R) = 0) ∧
        (∀ d ∈ sys.2,
          ((∑ i : Fin d.1.1.length, d.1.1[i] • x i.val) + (d.1.2 : R)) ∣
            ((∑ i : Fin d.2.1.length, d.2.1[i] • x i.val) + (d.2.2 : R)))) := rfl

/-- Membership characterization of `LinearDivSystem.IsSolvable`. -/
@[simp, grind =]
theorem isSolvable_iff (R : Type*) [Ring R] (sys : LinearDivSystem) :
    IsSolvable R sys ↔
      ∃ x : ℕ → R,
        (∀ eq ∈ sys.1, (∑ i : Fin eq.1.length, eq.1[i] • x i.val) + (eq.2 : R) = 0) ∧
        (∀ d ∈ sys.2,
          ((∑ i : Fin d.1.1.length, d.1.1[i] • x i.val) + (d.1.2 : R)) ∣
            ((∑ i : Fin d.2.1.length, d.2.1[i] • x i.val) + (d.2.2 : R))) := Iff.rfl

private lemma sum_getD_eq {R : Type*} [Ring R] (c : List ℤ) {n : ℕ} (hc : c.length ≤ n)
    (x : Fin n → R) :
    (∑ j : Fin n, c.getD j.val 0 • x j) =
      ∑ i : Fin c.length, c[i] • x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ := by
  let e : Fin (c.length + (n - c.length)) ≃ Fin n := finCongr (Nat.add_sub_of_le hc)
  have h1 := Equiv.sum_comp e (fun j : Fin n ↦ c.getD j.val 0 • x j)
  rw [← h1, Fin.sum_univ_add]
  have hL : (∑ i : Fin c.length, c.getD (e (Fin.castAdd (n - c.length) i)).val 0 •
      x (e (Fin.castAdd (n - c.length) i))) =
      ∑ i : Fin c.length, c[i] • x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (Fin.castAdd (n - c.length) i)).val = i.val := rfl
    have hx : x (e (Fin.castAdd (n - c.length) i)) =
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ := congrArg x (Fin.ext rfl)
    rw [hi, hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    rfl
  have hR : (∑ j : Fin (n - c.length), c.getD (e (Fin.natAdd c.length j)).val 0 •
      x (e (Fin.natAdd c.length j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (e (Fin.natAdd c.length j)).val = c.length + j.val := rfl
    rw [hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp
  rw [hL, hR, add_zero]

/-- Finite-coordinate characterization of `LinearDivSystem.IsSolvable` at any variable bound
`n ≥ sys.varBound`. -/
theorem isSolvable_iff_fin {sys : LinearDivSystem} {n : ℕ} (hn : varBound sys ≤ n)
    (R : Type*) [Ring R] :
    IsSolvable R sys ↔
      ∃ x : Fin n → R,
        (∀ eq ∈ sys.1, ∑ j : Fin n, eq.1.getD j.val 0 • x j + (eq.2 : R) = 0) ∧
        (∀ d ∈ sys.2,
          (∑ j : Fin n, d.1.1.getD j.val 0 • x j + (d.1.2 : R)) ∣
            (∑ j : Fin n, d.2.1.getD j.val 0 • x j + (d.2.2 : R))) := by
  constructor
  · rintro ⟨x, heq, hdvd⟩
    refine ⟨fun j ↦ x j.val, fun eq hmem ↦ ?_, fun d hmem ↦ ?_⟩
    · rw [sum_getD_eq eq.1 ((le_varBound_of_mem_fst hmem).trans hn)]
      exact heq eq hmem
    · rw [sum_getD_eq d.1.1 ((le_varBound_of_mem_snd_fst hmem).trans hn),
        sum_getD_eq d.2.1 ((le_varBound_of_mem_snd_snd hmem).trans hn)]
      exact hdvd d hmem
  · rintro ⟨x, heq, hdvd⟩
    refine ⟨fun i ↦ if hi : i < n then x ⟨i, hi⟩ else 0, fun eq hmem ↦ ?_, fun d hmem ↦ ?_⟩
    · have hc : eq.1.length ≤ n := (le_varBound_of_mem_fst hmem).trans hn
      have hsub : (∑ i : Fin eq.1.length,
          eq.1[i] • (if hi : i.val < n then x ⟨i.val, hi⟩ else 0)) =
          ∑ j : Fin n, eq.1.getD j.val 0 • x j := by
        rw [sum_getD_eq eq.1 hc]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Nat.lt_of_lt_of_le i.isLt hc]
      rw [hsub]
      exact heq eq hmem
    · have hc1 : d.1.1.length ≤ n := (le_varBound_of_mem_snd_fst hmem).trans hn
      have hc2 : d.2.1.length ≤ n := (le_varBound_of_mem_snd_snd hmem).trans hn
      have h1 : (∑ i : Fin d.1.1.length,
          d.1.1[i] • (if hi : i.val < n then x ⟨i.val, hi⟩ else 0)) =
          ∑ j : Fin n, d.1.1.getD j.val 0 • x j := by
        rw [sum_getD_eq d.1.1 hc1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Nat.lt_of_lt_of_le i.isLt hc1]
      have h2 : (∑ i : Fin d.2.1.length,
          d.2.1[i] • (if hi : i.val < n then x ⟨i.val, hi⟩ else 0)) =
          ∑ j : Fin n, d.2.1.getD j.val 0 • x j := by
        rw [sum_getD_eq d.2.1 hc2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Nat.lt_of_lt_of_le i.isLt hc2]
      rw [h1, h2]
      exact hdvd d hmem

private def listIntLinTerm {n : ℕ} (c : Fin n → ℤ) (c₀ : ℤ) :
    Language.addDvd.Term (Empty ⊕ Fin n) :=
  let posTerms : List (Language.addDvd.Term (Empty ⊕ Fin n)) :=
    (List.finRange n).map fun j ↦
      if 0 ≤ c j then
        Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
          0 (fun _ t ↦ t + Term.var (.inr j)) (c j).toNat
      else 0
  let posConst : Language.addDvd.Term (Empty ⊕ Fin n) :=
    if 0 ≤ c₀ then natAddDvdTerm c₀.toNat else 0
  posTerms.foldr (· + ·) posConst

private def negListIntLinTerm {n : ℕ} (c : Fin n → ℤ) (c₀ : ℤ) :
    Language.addDvd.Term (Empty ⊕ Fin n) :=
  let negTerms : List (Language.addDvd.Term (Empty ⊕ Fin n)) :=
    (List.finRange n).map fun j ↦
      if c j < 0 then
        Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
          0 (fun _ t ↦ t + Term.var (.inr j)) (-c j).toNat
      else 0
  let negConst : Language.addDvd.Term (Empty ⊕ Fin n) :=
    if c₀ < 0 then natAddDvdTerm (-c₀).toNat else 0
  negTerms.foldr (· + ·) negConst

private lemma realize_natRec_add_var {R : Type*} [Ring R] {n : ℕ} (j : Fin n)
    (m : ℕ) (v : Empty ⊕ Fin n → R) :
    (Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
      0 (fun _ t ↦ t + Term.var (.inr j)) m).realize v = (m : ℤ) • v (.inr j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change (Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
      0 (fun _ t ↦ t + Term.var (.inr j)) m).realize v + v (.inr j) =
      ((m + 1 : ℕ) : ℤ) • v (.inr j)
    rw [ih, Nat.cast_succ, add_zsmul, one_zsmul]

private lemma realize_listIntLinTerm_sub {R : Type*} [Ring R] {n : ℕ}
    (c : Fin n → ℤ) (c₀ : ℤ) (x : Fin n → R) :
    (listIntLinTerm c c₀).realize (Sum.elim Empty.elim x) -
      (negListIntLinTerm c c₀).realize (Sum.elim Empty.elim x) =
        ∑ j : Fin n, c j • x j + (c₀ : R) := by
  have hfold : ∀ (l : List (Fin n)) (base₁ base₂ : Language.addDvd.Term (Empty ⊕ Fin n)),
      ((l.map fun j ↦ if 0 ≤ c j then
        Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
          0 (fun _ t ↦ t + Term.var (.inr j)) (c j).toNat else 0).foldr (· + ·)
          base₁).realize (Sum.elim Empty.elim x) -
      ((l.map fun j ↦ if c j < 0 then
        Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
          0 (fun _ t ↦ t + Term.var (.inr j)) (-c j).toNat else 0).foldr (· + ·)
          base₂).realize (Sum.elim Empty.elim x) =
      (l.map fun j ↦ c j • x j).sum +
        (base₁.realize (Sum.elim Empty.elim x) - base₂.realize (Sum.elim Empty.elim x)) := by
    intro l base₁ base₂
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, realize_add, List.sum_cons]
      have ha :
          ((if 0 ≤ c a then
            Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
              0 (fun _ t ↦ t + Term.var (.inr a)) (c a).toNat else 0).realize
            (Sum.elim Empty.elim x) : R) -
          (if c a < 0 then
            Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
              0 (fun _ t ↦ t + Term.var (.inr a)) (-c a).toNat else 0).realize
            (Sum.elim Empty.elim x) = c a • x a := by
        by_cases h1 : 0 ≤ c a
        · have h2 : ¬ c a < 0 := not_lt.mpr h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
            realize_natRec_add_var, realize_zero, sub_zero, Sum.elim_inr,
            Int.toNat_of_nonneg h1]
        · have h2 : c a < 0 := lt_of_not_ge h1
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
            realize_zero, zero_sub, realize_natRec_add_var, Sum.elim_inr,
            Int.toNat_of_nonneg (by omega), neg_smul, neg_neg]
      let A₁ := Term.realize (Sum.elim Empty.elim x)
        (if 0 ≤ c a then
          Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
            0 (fun _ t ↦ t + Term.var (Sum.inr a)) (c a).toNat else 0)
      let A₂ := Term.realize (Sum.elim Empty.elim x)
        (if c a < 0 then
          Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
            0 (fun _ t ↦ t + Term.var (Sum.inr a)) (-c a).toNat else 0)
      let B₁ := Term.realize (Sum.elim Empty.elim x)
        ((l.map fun j ↦ if 0 ≤ c j then
          Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
            0 (fun _ t ↦ t + Term.var (Sum.inr j)) (c j).toNat else 0).foldr (· + ·) base₁)
      let B₂ := Term.realize (Sum.elim Empty.elim x)
        ((l.map fun j ↦ if c j < 0 then
          Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
            0 (fun _ t ↦ t + Term.var (Sum.inr j)) (-c j).toNat else 0).foldr (· + ·) base₂)
      change (A₁ + B₁) - (A₂ + B₂) = _
      calc
        (A₁ + B₁) - (A₂ + B₂) = (A₁ - A₂) + (B₁ - B₂) := by abel
        _ = c a • x a +
            ((l.map fun j ↦ c j • x j).sum +
              (base₁.realize (Sum.elim Empty.elim x) -
                base₂.realize (Sum.elim Empty.elim x))) := by rw [ha, ih]
        _ = _ := by abel
  have hc0 :
      ((if 0 ≤ c₀ then natAddDvdTerm c₀.toNat else 0).realize
        (Sum.elim Empty.elim x) : R) -
      (if c₀ < 0 then natAddDvdTerm (-c₀).toNat else 0).realize
        (Sum.elim Empty.elim x) = (c₀ : R) := by
    by_cases h1 : 0 ≤ c₀
    · have h2 : ¬ c₀ < 0 := not_lt.mpr h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        realize_natAddDvdTerm, realize_zero, sub_zero,
        ← Int.cast_natCast, Int.toNat_of_nonneg h1]
    · have h2 : c₀ < 0 := lt_of_not_ge h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        realize_zero, zero_sub, realize_natAddDvdTerm,
        ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg]
  have hsum : ((List.finRange n).map fun j ↦ c j • x j).sum = ∑ j : Fin n, c j • x j := by
    simpa [List.sum_ofFn] using (Fin.sum_univ_def (fun j ↦ c j • x j)).symm
  dsimp [listIntLinTerm, negListIntLinTerm]
  rw [hfold, hc0, hsum]

private def eqFormula {n : ℕ} (c : Fin n → ℤ) (c₀ : ℤ) :
    Language.addDvd.BoundedFormula Empty n :=
  Term.bdEqual (listIntLinTerm c c₀) (negListIntLinTerm c c₀)

private lemma realize_eqFormula {R : Type*} [Ring R] {n : ℕ} (c : Fin n → ℤ) (c₀ : ℤ)
    (x : Fin n → R) :
    (eqFormula c c₀).Realize Empty.elim x ↔ ∑ j : Fin n, c j • x j + (c₀ : R) = 0 := by
  rw [eqFormula, BoundedFormula.realize_bdEqual, ← sub_eq_zero, realize_listIntLinTerm_sub]

private def dvdFormula {n : ℕ} (a : Fin n → ℤ) (a₀ : ℤ) (b : Fin n → ℤ) (b₀ : ℤ) :
    Language.addDvd.BoundedFormula Empty (n + 2) :=
  let shift : Language.addDvd.Term (Empty ⊕ Fin n) →
      Language.addDvd.Term (Empty ⊕ Fin (n + 2)) :=
    Term.relabel (Sum.map id fun j ↦ j.castSucc.castSucc)
  let u := Term.var (Sum.inr (Fin.castSucc (Fin.last n)) : Empty ⊕ Fin (n + 2))
  let v := Term.var (Sum.inr (Fin.last (n + 1)) : Empty ⊕ Fin (n + 2))
  Term.bdEqual (shift (listIntLinTerm a a₀)) (shift (negListIntLinTerm a a₀) + u) ⊓
    Term.bdEqual (shift (listIntLinTerm b b₀)) (shift (negListIntLinTerm b b₀) + v) ⊓
    addDvdRelFormula u v

private lemma isPositiveExistential_eqFormula {n : ℕ} (c : Fin n → ℤ) (c₀ : ℤ) :
    (eqFormula c c₀).IsPositiveExistential :=
  (BoundedFormula.IsAtomic.equal _ _).isPositiveExistential

private lemma isPositiveExistential_dvdFormula {n : ℕ}
    (a : Fin n → ℤ) (a₀ : ℤ) (b : Fin n → ℤ) (b₀ : ℤ) :
    (dvdFormula a a₀ b b₀).IsPositiveExistential :=
  ((BoundedFormula.IsAtomic.equal _ _).isPositiveExistential.inf
    (BoundedFormula.IsAtomic.equal _ _).isPositiveExistential).inf
    (isPositiveExistential_addDvdRelFormula _ _)

private def toAddDvdBoundedFormula (sys : LinearDivSystem) (n : ℕ) :
    Language.addDvd.BoundedFormula Empty n :=
  let eqConj : Language.addDvd.BoundedFormula Empty n :=
    sys.1.foldr (fun eq acc ↦ eqFormula (fun j : Fin n ↦ eq.1.getD j.val 0) eq.2 ⊓ acc) ⊤
  let dvdConj : Language.addDvd.BoundedFormula Empty n :=
    sys.2.foldr (fun d acc ↦
      ((dvdFormula (fun j : Fin n ↦ d.1.1.getD j.val 0) d.1.2
        (fun j : Fin n ↦ d.2.1.getD j.val 0) d.2.2).ex.ex) ⊓ acc) ⊤
  eqConj ⊓ dvdConj

private lemma isPositiveExistential_toAddDvdBoundedFormula (sys : LinearDivSystem) (n : ℕ) :
    (toAddDvdBoundedFormula sys n).IsPositiveExistential := by
  have heq : ∀ l : List (List ℤ × ℤ),
      (l.foldr (fun eq acc ↦
        eqFormula (fun j : Fin n ↦ eq.1.getD j.val 0) eq.2 ⊓ acc) ⊤).IsPositiveExistential := by
    intro l
    induction l with
    | nil => exact .top
    | cons eq l ih => exact (isPositiveExistential_eqFormula _ _).inf ih
  have hdvd : ∀ l : List ((List ℤ × ℤ) × (List ℤ × ℤ)),
      (l.foldr (fun d acc ↦
        ((dvdFormula (fun j : Fin n ↦ d.1.1.getD j.val 0) d.1.2
          (fun j : Fin n ↦ d.2.1.getD j.val 0) d.2.2).ex.ex) ⊓ acc)
        ⊤).IsPositiveExistential := by
    intro l
    induction l with
    | nil => exact .top
    | cons d l ih => exact (isPositiveExistential_dvdFormula _ _ _ _).ex.ex.inf ih
  exact (heq sys.1).inf (hdvd sys.2)

private lemma realize_toAddDvdBoundedFormula_iff {R : Type*} [Ring R] (sys : LinearDivSystem)
    (n : ℕ) (x : Fin n → R) :
    (toAddDvdBoundedFormula sys n).Realize Empty.elim x ↔
      (∀ eq ∈ sys.1, ∑ j : Fin n, eq.1.getD j.val 0 • x j + (eq.2 : R) = 0) ∧
      (∀ d ∈ sys.2,
        (∑ j : Fin n, d.1.1.getD j.val 0 • x j + (d.1.2 : R)) ∣
          (∑ j : Fin n, d.2.1.getD j.val 0 • x j + (d.2.2 : R))) := by
  have heqFold : ∀ (l : List (List ℤ × ℤ)),
      (l.foldr (fun eq acc ↦
        eqFormula (fun j : Fin n ↦ eq.1.getD j.val 0) eq.2 ⊓ acc) ⊤).Realize Empty.elim x ↔
        ∀ eq ∈ l, ∑ j : Fin n, eq.1.getD j.val 0 • x j + (eq.2 : R) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons eq l ih =>
      simp only [List.foldr_cons, BoundedFormula.realize_inf, realize_eqFormula, ih,
        List.mem_cons, forall_eq_or_imp]
  have hdvdEx : ∀ (a : Fin n → ℤ) (a₀ : ℤ) (b : Fin n → ℤ) (b₀ : ℤ),
      ((dvdFormula a a₀ b b₀).ex.ex).Realize Empty.elim x ↔
        (∑ j : Fin n, a j • x j + (a₀ : R)) ∣ (∑ j : Fin n, b j • x j + (b₀ : R)) := by
    intro a a₀ b b₀
    simp only [dvdFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_addDvdRelFormula,
      realize_add, Term.realize_var]
    have hshift : ∀ (t : Language.addDvd.Term (Empty ⊕ Fin n)) (u₀ u₁ : R),
        (t.relabel (Sum.map id fun j ↦ j.castSucc.castSucc)).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc x u₀) u₁)) =
          t.realize (Sum.elim Empty.elim x) := by
      intro t u₀ u₁
      rw [Term.realize_relabel]
      congr 1
      ext s
      rcases s with e | j
      · exact e.elim
      · simp [Fin.snoc_castSucc]
    have h0 (u₀ u₁ : R) :
        (Fin.snoc (Fin.snoc x u₀) u₁ : Fin (n + 2) → R) (Fin.castSucc (Fin.last n)) = u₀ := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    have h1' (u₀ u₁ : R) :
        (Fin.snoc (Fin.snoc x u₀) u₁ : Fin (n + 2) → R) (Fin.last (n + 1)) = u₁ :=
      Fin.snoc_last _ _
    constructor
    · rintro ⟨u₀, u₁, ⟨ha, hb⟩, hdvd⟩
      rw [hshift, hshift] at ha hb
      change Term.realize (Sum.elim Empty.elim x) (listIntLinTerm a a₀) =
        Term.realize (Sum.elim Empty.elim x) (negListIntLinTerm a a₀) +
          (Fin.snoc (Fin.snoc x u₀) u₁ : Fin (n + 2) → R) (Fin.castSucc (Fin.last n)) at ha
      change Term.realize (Sum.elim Empty.elim x) (listIntLinTerm b b₀) =
        Term.realize (Sum.elim Empty.elim x) (negListIntLinTerm b b₀) +
          (Fin.snoc (Fin.snoc x u₀) u₁ : Fin (n + 2) → R) (Fin.last (n + 1)) at hb
      change (Fin.snoc (Fin.snoc x u₀) u₁ : Fin (n + 2) → R) (Fin.castSucc (Fin.last n)) ∣
        (Fin.snoc (Fin.snoc x u₀) u₁ : Fin (n + 2) → R) (Fin.last (n + 1)) at hdvd
      rw [h0] at ha hdvd
      rw [h1'] at hb hdvd
      have hua : u₀ = ∑ j : Fin n, a j • x j + (a₀ : R) := by
        have hsub := realize_listIntLinTerm_sub a a₀ x
        rw [← hsub, eq_sub_iff_add_eq']
        exact ha.symm
      have hub : u₁ = ∑ j : Fin n, b j • x j + (b₀ : R) := by
        have hsub := realize_listIntLinTerm_sub b b₀ x
        rw [← hsub, eq_sub_iff_add_eq']
        exact hb.symm
      rw [hua, hub] at hdvd
      exact hdvd
    · intro hdvd
      refine ⟨∑ j : Fin n, a j • x j + (a₀ : R), ∑ j : Fin n, b j • x j + (b₀ : R), ⟨?_, ?_⟩, ?_⟩
      · rw [hshift, hshift]
        change Term.realize (Sum.elim Empty.elim x) (listIntLinTerm a a₀) =
          Term.realize (Sum.elim Empty.elim x) (negListIntLinTerm a a₀) +
            (Fin.snoc (Fin.snoc x (∑ j, a j • x j + ↑a₀)) (∑ j, b j • x j + ↑b₀) :
              Fin (n + 2) → R) (Fin.castSucc (Fin.last n))
        rw [h0]
        have hsub := realize_listIntLinTerm_sub a a₀ x
        rw [← hsub, add_sub_cancel]
      · rw [hshift, hshift]
        change Term.realize (Sum.elim Empty.elim x) (listIntLinTerm b b₀) =
          Term.realize (Sum.elim Empty.elim x) (negListIntLinTerm b b₀) +
            (Fin.snoc (Fin.snoc x (∑ j, a j • x j + ↑a₀)) (∑ j, b j • x j + ↑b₀) :
              Fin (n + 2) → R) (Fin.last (n + 1))
        rw [h1']
        have hsub := realize_listIntLinTerm_sub b b₀ x
        rw [← hsub, add_sub_cancel]
      · change (Fin.snoc (Fin.snoc x (∑ j, a j • x j + ↑a₀)) (∑ j, b j • x j + ↑b₀) :
            Fin (n + 2) → R) (Fin.castSucc (Fin.last n)) ∣
          (Fin.snoc (Fin.snoc x (∑ j, a j • x j + ↑a₀)) (∑ j, b j • x j + ↑b₀) :
            Fin (n + 2) → R) (Fin.last (n + 1))
        rw [h0, h1']
        exact hdvd
  have hdvdFold : ∀ (l : List ((List ℤ × ℤ) × (List ℤ × ℤ))),
      (l.foldr (fun d acc ↦
        ((dvdFormula (fun j : Fin n ↦ d.1.1.getD j.val 0) d.1.2
          (fun j : Fin n ↦ d.2.1.getD j.val 0) d.2.2).ex.ex) ⊓ acc) ⊤).Realize Empty.elim x ↔
        ∀ d ∈ l,
          (∑ j : Fin n, d.1.1.getD j.val 0 • x j + (d.1.2 : R)) ∣
            (∑ j : Fin n, d.2.1.getD j.val 0 • x j + (d.2.2 : R)) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.foldr_cons, BoundedFormula.realize_inf, hdvdEx, ih, List.mem_cons,
        forall_eq_or_imp]
  dsimp [toAddDvdBoundedFormula]
  rw [BoundedFormula.realize_inf, heqFold, hdvdFold]

/-- Positive-existential sentence in `Language.addDvd` expressing solvability of `sys` over any
ring `R`. -/
def toAddDvdSentence (sys : LinearDivSystem) : Language.addDvd.Sentence :=
  (toAddDvdBoundedFormula sys (varBound sys)).exs

/-- `toAddDvdSentence sys` is a positive-existential `Language.addDvd`-sentence. -/
theorem isPositiveExistential_toAddDvdSentence (sys : LinearDivSystem) :
    (toAddDvdSentence sys).IsPositiveExistential :=
  (isPositiveExistential_toAddDvdBoundedFormula sys (varBound sys)).exs

/-- Over every ring `R`, `R ⊨ toAddDvdSentence sys` holds if and only if `IsSolvable R sys`. -/
theorem realize_toAddDvdSentence_iff (R : Type*) [Ring R] (sys : LinearDivSystem) :
    R ⊨ toAddDvdSentence sys ↔ IsSolvable R sys := by
  change Formula.Realize (L := Language.addDvd)
    (toAddDvdBoundedFormula sys (varBound sys)).exs (default : Empty → R) ↔ _
  rw [BoundedFormula.realize_exs]
  have hdef : (default : Empty → R) = Empty.elim := Subsingleton.elim _ _
  rw [isSolvable_iff_fin le_rfl R]
  refine exists_congr fun x ↦ ?_
  rw [hdef, realize_toAddDvdBoundedFormula_iff]

/-- Prepend the equation `x₀ - (e : ℤ) = 0` to `sys` so that solvability over `R` pins variable
`0` to `(e : R)`. -/
@[expose] def fixFirstVarNat (sys : LinearDivSystem) (e : ℕ) : LinearDivSystem :=
  (([1], -(e : ℤ)) :: sys.1, sys.2)

/-- Definitional equation for `LinearDivSystem.fixFirstVarNat`. -/
theorem fixFirstVarNat_def (sys : LinearDivSystem) (e : ℕ) :
    fixFirstVarNat sys e = (([1], -(e : ℤ)) :: sys.1, sys.2) := rfl

/-- `IsSolvable R (fixFirstVarNat sys e)` holds if and only if `sys` has a solution `x : ℕ → R`
with `x 0 = (e : R)`. -/
theorem isSolvable_fixFirstVarNat_iff (sys : LinearDivSystem) (R : Type*) [Ring R] (e : ℕ) :
    IsSolvable R (fixFirstVarNat sys e) ↔
      ∃ x : ℕ → R, x 0 = (e : R) ∧
        (∀ eq ∈ sys.1, (∑ i : Fin eq.1.length, eq.1[i] • x i.val) + (eq.2 : R) = 0) ∧
        (∀ d ∈ sys.2,
          ((∑ i : Fin d.1.1.length, d.1.1[i] • x i.val) + (d.1.2 : R)) ∣
            ((∑ i : Fin d.2.1.length, d.2.1[i] • x i.val) + (d.2.2 : R))) := by
  simp only [isSolvable_iff, fixFirstVarNat, List.mem_cons, forall_eq_or_imp]
  refine exists_congr fun x ↦ ?_
  have h0 :
      ((∑ i : Fin ([1] : List ℤ).length, ([1] : List ℤ)[i] • x i.val) +
        (((-(e : ℤ) : ℤ) : R)) = 0) ↔ x 0 = (e : R) := by
    have hsum : (∑ i : Fin ([1] : List ℤ).length, ([1] : List ℤ)[i] • x i.val) = x 0 := by
      simp
    rw [hsum, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, sub_eq_zero]
  rw [h0, and_assoc]

/-- For any fixed `LinearDivSystem`, `e ↦ fixFirstVarNat sys e` is primitive recursive. -/
theorem primrec_fixFirstVarNat (sys : LinearDivSystem) :
    Primrec (fixFirstVarNat sys) := by
  have hneg : Primrec fun e : ℕ ↦ -(e : ℤ) :=
    Computability.primrec_int_neg.comp Computability.primrec_int_ofNat
  exact Primrec.pair
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const [1]) hneg) (Primrec.const sys.1))
    (Primrec.const sys.2)

private lemma varBound_fixFirstVarNat (sys : LinearDivSystem) (e : ℕ) :
    varBound (fixFirstVarNat sys e) = max 1 (varBound sys) := by
  dsimp [varBound, fixFirstVarNat]
  omega

/-- For any fixed `LinearDivSystem`, `e ↦ encodeSentence (toAddDvdSentence (fixFirstVarNat sys e))`
is primitive recursive. -/
theorem primrec_encodeSentence_toAddDvdSentence_fixFirstVarNat (sys : LinearDivSystem) :
    Primrec fun e : ℕ ↦
      encodeSentence (L := Language.addDvd) (toAddDvdSentence (fixFirstVarNat sys e)) := by
  let n : ℕ := max 1 (varBound sys)
  let c0 : Fin n → ℤ := fun j ↦ ([1] : List ℤ).getD j.val 0
  let posBase : Language.addDvd.Term (Empty ⊕ Fin n) :=
    (List.finRange n).map (fun j ↦
      if 0 ≤ c0 j then
        Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
          0 (fun _ t ↦ t + Term.var (.inr j)) (c0 j).toNat
      else 0) |>.foldr (· + ·) 0
  let negList : List (Language.addDvd.Term (Empty ⊕ Fin n)) :=
    (List.finRange n).map fun j ↦
      if c0 j < 0 then
        Nat.rec (motive := fun _ ↦ Language.addDvd.Term (Empty ⊕ Fin n))
          0 (fun _ t ↦ t + Term.var (.inr j)) (-c0 j).toNat
      else 0
  have hadd_eq : ∀ a b : Language.addDvd.Term (Empty ⊕ Fin n),
      encodeTerm (L := Language.addDvd) (a + b) =
        funcCode 2 (ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add)
          (Encodable.encode [encodeTerm a, encodeTerm b]) := fun a b ↦ by
    have h1 : encodeTerm (L := Language.addDvd) (a + b) =
        funcCode 2 (ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add)
          (Encodable.encode (List.ofFn fun i : Fin 2 ↦ encodeTerm (![a, b] i))) := rfl
    rw [h1, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hfold : ∀ (l : List (Language.addDvd.Term (Empty ⊕ Fin n)))
      {g : ℕ → Language.addDvd.Term (Empty ⊕ Fin n)},
      (Primrec fun e ↦ encodeTerm (L := Language.addDvd) (g e)) →
      Primrec fun e ↦ encodeTerm (L := Language.addDvd) (l.foldr (· + ·) (g e)) := by
    intro l g hg
    induction l with
    | nil => exact hg
    | cons a l ih =>
      refine (primrec_funcCode.comp
        (Primrec.pair
          (Primrec.const (2, ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add))
          (Primrec.encode.comp
            (Primrec.list_cons.comp (Primrec.const (encodeTerm a))
              (Primrec.list_cons.comp ih (Primrec.const [])))))).of_eq fun e ↦ ?_
      rw [List.foldr_cons, hadd_eq]
  have hnat : Primrec fun e : ℕ ↦
      encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin n) (natAddDvdTerm e) := by
    have hstep : Primrec₂ fun (_ : ℕ) (acc : ℕ) ↦
        funcCode 2 (ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add)
          (Encodable.encode [acc,
            encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin n) 1]) :=
      (primrec_funcCode.comp
        (Primrec.pair
          (Primrec.const (2, ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add))
          (Primrec.encode.comp
            (Primrec.list_cons.comp Primrec.snd
              (Primrec.const
                [encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin n) 1]))))).to₂
    refine (Primrec.nat_rec₁ (encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin n) 0)
      hstep).of_eq fun e ↦ ?_
    induction e with
    | zero => rfl
    | succ e ih =>
      dsimp only
      rw [natAddDvdTerm_succ, hadd_eq, ih]
  have hneg_ite : ∀ e : ℕ,
      (if -(e : ℤ) < 0 then natAddDvdTerm (-(-(e : ℤ))).toNat else
        (0 : Language.addDvd.Term (Empty ⊕ Fin n))) = natAddDvdTerm e := fun e ↦ by
    cases e with
    | zero => simp
    | succ k =>
      split_ifs
      · exact congrArg natAddDvdTerm (by omega)
      · omega
  have hpos_ite : ∀ e : ℕ,
      (if (0 : ℤ) ≤ -(e : ℤ) then natAddDvdTerm (-(e : ℤ)).toNat else
        (0 : Language.addDvd.Term (Empty ⊕ Fin n))) = 0 := fun e ↦ by
    cases e with
    | zero => simp
    | succ k =>
      split_ifs
      · omega
      · rfl
  have heq0 : Primrec fun e : ℕ ↦
      encodeBoundedFormula (L := Language.addDvd) (eqFormula c0 (-(e : ℤ))) := by
    have hnegTerm : Primrec fun e : ℕ ↦
        encodeTerm (L := Language.addDvd) (negListIntLinTerm c0 (-(e : ℤ))) := by
      refine (hfold negList hnat).of_eq fun e ↦ ?_
      dsimp only [negListIntLinTerm, negList]
      rw [hneg_ite e]
    have hposEq : ∀ e : ℕ, listIntLinTerm c0 (-(e : ℤ)) = posBase := fun e ↦ by
      dsimp only [listIntLinTerm, posBase]
      rw [hpos_ite e]
    exact (primrec₂_equalCode.comp (Primrec.const (encodeTerm posBase)) hnegTerm).of_eq fun e ↦ by
      rw [eqFormula, encodeBoundedFormula_bdEqual, hposEq]
  let tailEq := sys.1.foldr
    (fun eq acc ↦ eqFormula (fun j : Fin n ↦ eq.1.getD j.val 0) eq.2 ⊓ acc) ⊤
  let tailDvd := sys.2.foldr
    (fun d acc ↦
      ((dvdFormula (fun j : Fin n ↦ d.1.1.getD j.val 0) d.1.2
        (fun j : Fin n ↦ d.2.1.getD j.val 0) d.2.2).ex.ex) ⊓ acc) ⊤
  have hbody : Primrec fun e : ℕ ↦
      encodeBoundedFormula (L := Language.addDvd) ((eqFormula c0 (-(e : ℤ)) ⊓ tailEq) ⊓ tailDvd) :=
    primrec₂_andCode.comp
      (primrec₂_andCode.comp heq0 (Primrec.const (encodeBoundedFormula tailEq)))
      (Primrec.const (encodeBoundedFormula tailDvd))
  have hiter_gen : ∀ m : ℕ, Primrec fun e : ℕ ↦ (exCode^[m])
      (encodeBoundedFormula (L := Language.addDvd)
        ((eqFormula c0 (-(e : ℤ)) ⊓ tailEq) ⊓ tailDvd)) := by
    intro m
    induction m with
    | zero => exact hbody
    | succ m ih =>
      exact (primrec_exCode.comp ih).of_eq fun e ↦
        (Function.iterate_succ_apply' exCode m _).symm
  refine (hiter_gen n).of_eq fun e ↦ ?_
  have hexs : ∀ {k : ℕ} (φ : Language.addDvd.BoundedFormula Empty k),
      encodeSentence (L := Language.addDvd) φ.exs =
        (exCode^[k]) (encodeBoundedFormula φ) := by
    intro k φ
    induction k with
    | zero => rfl
    | succ k ihk =>
      change encodeSentence (φ.ex).exs = _
      rw [ihk φ.ex, encodeBoundedFormula_ex, Function.iterate_succ_apply]
  have hvb : varBound (fixFirstVarNat sys e) = n := varBound_fixFirstVarNat sys e
  have hsent_eq : ∀ (m : ℕ) (hm : m = n),
      encodeSentence (L := Language.addDvd) (toAddDvdBoundedFormula (fixFirstVarNat sys e) m).exs =
        (exCode^[n]) (encodeBoundedFormula (L := Language.addDvd)
          ((eqFormula c0 (-(e : ℤ)) ⊓ tailEq) ⊓ tailDvd)) := by
    rintro m rfl
    rw [hexs]
    rfl
  exact (hsent_eq (varBound (fixFirstVarNat sys e)) hvb).symm

end LinearDivSystem

/-- A `Language.addDvd`-sentence is a *linear equation–divisibility sentence* if it is compiled
from a `LinearDivSystem` via `LinearDivSystem.toAddDvdSentence`. -/
@[expose] def IsLinearDivSentence (σ : Language.addDvd.Sentence) : Prop :=
  ∃ sys : LinearDivSystem, σ = LinearDivSystem.toAddDvdSentence sys

/-- The set of `Language.addDvd`-sentences compiled from `LinearDivSystem`s that hold in `R`. -/
@[expose] def linearDivTheory (R : Type*) [Ring R] : Language.addDvd.Theory :=
  {σ : Language.addDvd.Sentence | IsLinearDivSentence σ ∧ R ⊨ σ}

/-- Definitional equation for `FirstOrder.AddDvd.IsLinearDivSentence`. -/
theorem isLinearDivSentence_def (σ : Language.addDvd.Sentence) :
    IsLinearDivSentence σ = (∃ sys : LinearDivSystem, σ = LinearDivSystem.toAddDvdSentence sys) :=
  rfl

/-- Definitional equation for `FirstOrder.AddDvd.linearDivTheory`. -/
theorem linearDivTheory_def (R : Type*) [Ring R] :
    linearDivTheory R = {σ : Language.addDvd.Sentence | IsLinearDivSentence σ ∧ R ⊨ σ} := rfl

/-- Membership characterization of `FirstOrder.AddDvd.linearDivTheory`. -/
@[simp, grind =]
theorem mem_linearDivTheory_iff (R : Type*) [Ring R] (σ : Language.addDvd.Sentence) :
    σ ∈ linearDivTheory R ↔ IsLinearDivSentence σ ∧ R ⊨ σ := Iff.rfl

/-- Every `LinearDivSystem` compiles to a sentence in `linearDivTheory R` iff it is solvable
over `R`. -/
theorem toAddDvdSentence_mem_linearDivTheory_iff (R : Type*) [Ring R] (sys : LinearDivSystem) :
    LinearDivSystem.toAddDvdSentence sys ∈ linearDivTheory R ↔
      LinearDivSystem.IsSolvable R sys :=
  ⟨fun ⟨_, h⟩ ↦ (LinearDivSystem.realize_toAddDvdSentence_iff R sys).mp h,
   fun h ↦ ⟨⟨sys, rfl⟩, (LinearDivSystem.realize_toAddDvdSentence_iff R sys).mpr h⟩⟩

/-! ### 2. Conjunctive Linear-Divisibility Definability and Polynomial Compilation -/

section ConjDefinable

private lemma sum_append_left {R : Type*} [AddCommMonoid R] {p k : ℕ} (f : Fin (p + k) → R)
    (hright : ∀ j : Fin k, f (Fin.natAdd p j) = 0) :
    (∑ j : Fin (p + k), f j) = ∑ i : Fin p, f (Fin.castAdd k i) := by
  rw [Fin.sum_univ_add]
  have h0 : (∑ j : Fin k, f (Fin.natAdd p j)) = 0 := Finset.sum_eq_zero fun j _ ↦ hright j
  rw [h0, add_zero]

/-- A subset `S : Set (Fin p → R)` is *conjunctively linear-divisibility definable* over `R`
if there exist `k : ℕ` and finite lists of integer linear equations and divisibilities in `p + k`
variables whose existential projection cuts out `S`. -/
@[expose] def ConjDefinable {R : Type*} [Ring R] {p : ℕ} (S : Set (Fin p → R)) : Prop :=
  ∃ (k : ℕ) (eqs : List ((Fin (p + k) → ℤ) × ℤ))
    (dvds : List (((Fin (p + k) → ℤ) × ℤ) × ((Fin (p + k) → ℤ) × ℤ))),
    ∀ v : Fin p → R, v ∈ S ↔ ∃ w : Fin k → R,
      (∀ eq ∈ eqs, ∑ j, eq.1 j • Fin.append v w j + (eq.2 : R) = 0) ∧
      (∀ d ∈ dvds,
        (∑ j, d.1.1 j • Fin.append v w j + (d.1.2 : R)) ∣
          (∑ j, d.2.1 j • Fin.append v w j + (d.2.2 : R)))

/-- Unary specialization of `ConjDefinable`. -/
abbrev ConjDefinable₁ {R : Type*} [Ring R] (S : Set R) : Prop :=
  ConjDefinable {v : Fin 1 → R | v 0 ∈ S}

/-- Binary specialization of `ConjDefinable`. -/
abbrev ConjDefinable₂ {R : Type*} [Ring R] (S : Set (R × R)) : Prop :=
  ConjDefinable {v : Fin 2 → R | (v 0, v 1) ∈ S}

/-- Ternary specialization of `ConjDefinable`. -/
abbrev ConjDefinable₃ {R : Type*} [Ring R] (S : Set (R × R × R)) : Prop :=
  ConjDefinable {v : Fin 3 → R | (v 0, v 1, v 2) ∈ S}

/-- Definitional equation for `FirstOrder.AddDvd.ConjDefinable`. -/
theorem conjDefinable_def {R : Type*} [Ring R] {p : ℕ} (S : Set (Fin p → R)) :
    ConjDefinable S =
      (∃ (k : ℕ) (eqs : List ((Fin (p + k) → ℤ) × ℤ))
        (dvds : List (((Fin (p + k) → ℤ) × ℤ) × ((Fin (p + k) → ℤ) × ℤ))),
        ∀ v : Fin p → R, v ∈ S ↔ ∃ w : Fin k → R,
          (∀ eq ∈ eqs, ∑ j, eq.1 j • Fin.append v w j + (eq.2 : R) = 0) ∧
          (∀ d ∈ dvds,
            (∑ j, d.1.1 j • Fin.append v w j + (d.1.2 : R)) ∣
              (∑ j, d.2.1 j • Fin.append v w j + (d.2.2 : R)))) := rfl

/-- Set-extensional congruence for `ConjDefinable`. -/
theorem ConjDefinable.congr {R : Type*} [Ring R] {p : ℕ} {S S' : Set (Fin p → R)}
    (hS : ConjDefinable S) (h : S = S') : ConjDefinable S' := h ▸ hS

/-- `Set.univ` is conjunctively linear-divisibility definable. -/
theorem ConjDefinable.univ {R : Type*} [Ring R] {p : ℕ} :
    ConjDefinable (Set.univ : Set (Fin p → R)) :=
  ⟨0, [], [], fun _ ↦ ⟨fun _ ↦ ⟨Fin.elim0, by simp, by simp⟩, fun _ ↦ Set.mem_univ _⟩⟩

/-- `∅` is conjunctively linear-divisibility definable over any ring `R` with `(1 : R) ≠ 0`. -/
theorem ConjDefinable.empty {R : Type*} [Ring R] [Nontrivial R] {p : ℕ} :
    ConjDefinable (∅ : Set (Fin p → R)) :=
  ⟨0, [(0, 1)], [], fun _ ↦
    ⟨fun h ↦ h.elim, fun ⟨_, heq, _⟩ ↦ by simpa using heq (0, 1) (by simp)⟩⟩

/-- Every inhomogeneous integer affine equation is conjunctively linear-divisibility definable. -/
theorem ConjDefinable.of_intAffineEq {R : Type*} [Ring R] {p : ℕ} (c : Fin p → ℤ) (c₀ : ℤ) :
    ConjDefinable {v : Fin p → R | ∑ i : Fin p, c i • v i + (c₀ : R) = 0} := by
  refine ⟨0, [(fun j ↦ c (j.cast rfl), c₀)], [], fun v ↦ ?_⟩
  have hsum : ∀ w : Fin 0 → R,
      (∑ j : Fin (p + 0), c (j.cast rfl) • Fin.append v w j) = ∑ i : Fin p, c i • v i := by
    intro w
    refine Finset.sum_bij (fun j _ ↦ j.cast rfl) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using h) (fun i _ ↦ ⟨i, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    change c (j.cast rfl) • Fin.append v w (Fin.castAdd 0 (j.cast rfl)) = _
    rw [Fin.append_left]
  constructor
  · intro hv
    refine ⟨Fin.elim0, ?_, by simp⟩
    intro eq heq
    rw [List.mem_singleton] at heq
    subst heq
    simpa [hsum] using hv
  · rintro ⟨w, heq, _⟩
    have h0 := heq _ (List.mem_singleton.mpr rfl)
    rw [hsum w] at h0
    exact h0

/-- Every inhomogeneous integer affine divisibility is conjunctively linear-divisibility
definable. -/
theorem ConjDefinable.of_intAffineDvd {R : Type*} [Ring R] {p : ℕ} (a b : Fin p → ℤ)
    (a₀ b₀ : ℤ) :
    ConjDefinable
      {v : Fin p → R |
        (∑ i : Fin p, a i • v i + (a₀ : R)) ∣ (∑ i : Fin p, b i • v i + (b₀ : R))} := by
  refine ⟨0, [], [((fun j ↦ a (j.cast rfl), a₀), (fun j ↦ b (j.cast rfl), b₀))],
    fun v ↦ ?_⟩
  have hsum : ∀ (f : Fin p → ℤ) (w : Fin 0 → R),
      (∑ j : Fin (p + 0), f (j.cast rfl) • Fin.append v w j) = ∑ i : Fin p, f i • v i := by
    intro f w
    refine Finset.sum_bij (fun j _ ↦ j.cast rfl) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using h) (fun i _ ↦ ⟨i, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    change f (j.cast rfl) • Fin.append v w (Fin.castAdd 0 (j.cast rfl)) = _
    rw [Fin.append_left]
  constructor
  · intro hv
    refine ⟨Fin.elim0, by simp, fun d hd ↦ ?_⟩
    rw [List.mem_singleton] at hd
    subst hd
    simpa [hsum] using hv
  · rintro ⟨w, _, hdvd⟩
    have h0 := hdvd _ (List.mem_singleton.mpr rfl)
    rw [hsum a w, hsum b w] at h0
    exact h0

private def liftLeftVec {n k₁ k₂ : ℕ} (f : Fin (n + k₁) → ℤ) : Fin (n + (k₁ + k₂)) → ℤ :=
  Fin.append (fun j ↦ f (Fin.castAdd k₁ j))
    (Fin.append (fun j ↦ f (Fin.natAdd n j)) (fun _ ↦ 0))

private def liftRightVec {n k₁ k₂ : ℕ} (f : Fin (n + k₂) → ℤ) : Fin (n + (k₁ + k₂)) → ℤ :=
  Fin.append (fun j ↦ f (Fin.castAdd k₂ j))
    (Fin.append (fun _ ↦ 0) (fun j ↦ f (Fin.natAdd n j)))

private lemma sum_liftLeftVec {R : Type*} [Ring R] {n k₁ k₂ : ℕ}
    (f : Fin (n + k₁) → ℤ) (v : Fin n → R) (w₁ : Fin k₁ → R) (w₂ : Fin k₂ → R) :
    ∑ j : Fin (n + (k₁ + k₂)), liftLeftVec f j • Fin.append v (Fin.append w₁ w₂) j =
      ∑ j : Fin (n + k₁), f j • Fin.append v w₁ j := by
  have hL : (fun j : Fin n ↦ liftLeftVec f (Fin.castAdd (k₁ + k₂) j) •
      Fin.append v (Fin.append w₁ w₂) (Fin.castAdd (k₁ + k₂) j)) =
      fun j : Fin n ↦ f (Fin.castAdd k₁ j) • v j := by
    ext j
    simp [liftLeftVec, Fin.append_left]
  have hR1 : (fun j : Fin k₁ ↦
      liftLeftVec (k₂ := k₂) f (Fin.natAdd n (Fin.castAdd k₂ j)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ j))) =
      fun j : Fin k₁ ↦ f (Fin.natAdd n j) • w₁ j := by
    ext j
    simp [liftLeftVec, Fin.append_right, Fin.append_left]
  have hR2 : (fun j : Fin k₂ ↦
      liftLeftVec (k₂ := k₂) f (Fin.natAdd n (Fin.natAdd k₁ j)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ j))) = 0 := by
    ext j
    simp [liftLeftVec, Fin.append_right]
  have hsplit : (∑ i : Fin (k₁ + k₂), liftLeftVec f (Fin.natAdd n i) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n i)) =
      (∑ i : Fin k₁, liftLeftVec (k₂ := k₂) f (Fin.natAdd n (Fin.castAdd k₂ i)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ i))) +
      (∑ i : Fin k₂, liftLeftVec (k₂ := k₂) f (Fin.natAdd n (Fin.natAdd k₁ i)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ i))) :=
    Fin.sum_univ_add fun i : Fin (k₁ + k₂) ↦
      liftLeftVec f (Fin.natAdd n i) • Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n i)
  rw [Fin.sum_univ_add, hsplit]
  have h1 : (∑ i : Fin n, liftLeftVec f (Fin.castAdd (k₁ + k₂) i) •
      Fin.append v (Fin.append w₁ w₂) (Fin.castAdd (k₁ + k₂) i)) =
      ∑ i : Fin n, f (Fin.castAdd k₁ i) • v i := congrArg Finset.univ.sum hL
  have h2 : (∑ i : Fin k₁, liftLeftVec f (Fin.natAdd n (Fin.castAdd k₂ i)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ i))) =
      ∑ i : Fin k₁, f (Fin.natAdd n i) • w₁ i := congrArg Finset.univ.sum hR1
  have h3 : (∑ i : Fin k₂, liftLeftVec f (Fin.natAdd n (Fin.natAdd k₁ i)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ i))) = 0 := by
    simpa using congrArg Finset.univ.sum hR2
  rw [h1, h2, h3, add_zero, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma sum_liftRightVec {R : Type*} [Ring R] {n k₁ k₂ : ℕ}
    (f : Fin (n + k₂) → ℤ) (v : Fin n → R) (w₁ : Fin k₁ → R) (w₂ : Fin k₂ → R) :
    ∑ j : Fin (n + (k₁ + k₂)), liftRightVec f j • Fin.append v (Fin.append w₁ w₂) j =
      ∑ j : Fin (n + k₂), f j • Fin.append v w₂ j := by
  have hL : (fun j : Fin n ↦ liftRightVec (k₁ := k₁) f (Fin.castAdd (k₁ + k₂) j) •
      Fin.append v (Fin.append w₁ w₂) (Fin.castAdd (k₁ + k₂) j)) =
      fun j : Fin n ↦ f (Fin.castAdd k₂ j) • v j := by
    ext j
    simp [liftRightVec, Fin.append_left]
  have hR1 : (fun j : Fin k₁ ↦
      liftRightVec (k₁ := k₁) f (Fin.natAdd n (Fin.castAdd k₂ j)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ j))) = 0 := by
    ext j
    simp [liftRightVec, Fin.append_right, Fin.append_left]
  have hR2 : (fun j : Fin k₂ ↦
      liftRightVec (k₁ := k₁) f (Fin.natAdd n (Fin.natAdd k₁ j)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ j))) =
      fun j : Fin k₂ ↦ f (Fin.natAdd n j) • w₂ j := by
    ext j
    simp [liftRightVec, Fin.append_right]
  have hsplit : (∑ i : Fin (k₁ + k₂), liftRightVec (k₁ := k₁) f (Fin.natAdd n i) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n i)) =
      (∑ i : Fin k₁, liftRightVec (k₁ := k₁) f (Fin.natAdd n (Fin.castAdd k₂ i)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ i))) +
      (∑ i : Fin k₂, liftRightVec (k₁ := k₁) f (Fin.natAdd n (Fin.natAdd k₁ i)) •
        Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ i))) :=
    Fin.sum_univ_add fun i : Fin (k₁ + k₂) ↦
      liftRightVec (k₁ := k₁) f (Fin.natAdd n i) • Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n i)
  rw [Fin.sum_univ_add, hsplit]
  have h1 : (∑ i : Fin n, liftRightVec (k₁ := k₁) f (Fin.castAdd (k₁ + k₂) i) •
      Fin.append v (Fin.append w₁ w₂) (Fin.castAdd (k₁ + k₂) i)) =
      ∑ i : Fin n, f (Fin.castAdd k₂ i) • v i := congrArg Finset.univ.sum hL
  have h2 : (∑ i : Fin k₁, liftRightVec (k₁ := k₁) f (Fin.natAdd n (Fin.castAdd k₂ i)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ i))) = 0 := by
    simpa using congrArg Finset.univ.sum hR1
  have h3 : (∑ i : Fin k₂, liftRightVec (k₁ := k₁) f (Fin.natAdd n (Fin.natAdd k₁ i)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ i))) =
      ∑ i : Fin k₂, f (Fin.natAdd n i) • w₂ i := congrArg Finset.univ.sum hR2
  rw [h1, h2, h3, zero_add, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- `ConjDefinable` is closed under finite intersections. -/
theorem ConjDefinable.inter {R : Type*} [Ring R] {p : ℕ} {S₁ S₂ : Set (Fin p → R)}
    (h₁ : ConjDefinable S₁) (h₂ : ConjDefinable S₂) : ConjDefinable (S₁ ∩ S₂) := by
  obtain ⟨k₁, eqs₁, dvds₁, hS₁⟩ := h₁
  obtain ⟨k₂, eqs₂, dvds₂, hS₂⟩ := h₂
  refine ⟨k₁ + k₂,
    (eqs₁.map fun eq ↦ (liftLeftVec eq.1, eq.2)) ++
      (eqs₂.map fun eq ↦ (liftRightVec eq.1, eq.2)),
    (dvds₁.map fun d ↦ ((liftLeftVec d.1.1, d.1.2), (liftLeftVec d.2.1, d.2.2))) ++
      (dvds₂.map fun d ↦ ((liftRightVec d.1.1, d.1.2), (liftRightVec d.2.1, d.2.2))),
    fun v ↦ ?_⟩
  rw [Set.mem_inter_iff, hS₁ v, hS₂ v]
  constructor
  · rintro ⟨⟨w₁, heq1, hdvd1⟩, ⟨w₂, heq2, hdvd2⟩⟩
    refine ⟨Fin.append w₁ w₂, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩
    · rw [List.mem_append, List.mem_map, List.mem_map] at heq
      rcases heq with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · dsimp only; rw [sum_liftLeftVec]; exact heq1 e he
      · dsimp only; rw [sum_liftRightVec]; exact heq2 e he
    · rw [List.mem_append, List.mem_map, List.mem_map] at hd
      rcases hd with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
      · dsimp only; rw [sum_liftLeftVec, sum_liftLeftVec]; exact hdvd1 p₀ hp₀
      · dsimp only; rw [sum_liftRightVec, sum_liftRightVec]; exact hdvd2 p₀ hp₀
  · rintro ⟨w, heqs, hdvds⟩
    let w₁ : Fin k₁ → R := fun j ↦ w (Fin.castAdd k₂ j)
    let w₂ : Fin k₂ → R := fun j ↦ w (Fin.natAdd k₁ j)
    have hw : w = Fin.append w₁ w₂ := by
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [w₁, w₂]
    rw [hw] at heqs hdvds
    refine ⟨⟨w₁, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩, ⟨w₂, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩⟩
    · have h0 := heqs (liftLeftVec eq.1, eq.2)
        (List.mem_append_left _ (List.mem_map_of_mem heq))
      dsimp only at h0
      rwa [sum_liftLeftVec] at h0
    · have h0 := hdvds ((liftLeftVec d.1.1, d.1.2), (liftLeftVec d.2.1, d.2.2))
        (List.mem_append_left _ (List.mem_map_of_mem hd))
      dsimp only at h0
      rwa [sum_liftLeftVec, sum_liftLeftVec] at h0
    · have h0 := heqs (liftRightVec eq.1, eq.2)
        (List.mem_append_right _ (List.mem_map_of_mem heq))
      dsimp only at h0
      rwa [sum_liftRightVec] at h0
    · have h0 := hdvds ((liftRightVec d.1.1, d.1.2), (liftRightVec d.2.1, d.2.2))
        (List.mem_append_right _ (List.mem_map_of_mem hd))
      dsimp only at h0
      rwa [sum_liftRightVec, sum_liftRightVec] at h0

/-- `ConjDefinable` is closed under preimages along arbitrary index maps `σ : Fin p → Fin q`. -/
theorem ConjDefinable.preimage_comp {R : Type*} [Ring R] {p q : ℕ} {S : Set (Fin p → R)}
    (hS : ConjDefinable S) (σ : Fin p → Fin q) :
    ConjDefinable ((fun u : Fin q → R ↦ u ∘ σ) ⁻¹' S) := by
  obtain ⟨k, eqs, dvds, h⟩ := hS
  let reindex : (Fin (p + k) → ℤ) → (Fin (q + k) → ℤ) := fun f ↦
    Fin.append (fun j : Fin q ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i = j),
      f (Fin.castAdd k i)) (fun j : Fin k ↦ f (Fin.natAdd p j))
  have hsum : ∀ (f : Fin (p + k) → ℤ) (u : Fin q → R) (w : Fin k → R),
      (∑ j : Fin (q + k), reindex f j • Fin.append u w j) =
        ∑ i : Fin (p + k), f i • Fin.append (u ∘ σ) w i := by
    intro f u w
    have hr : (∑ i : Fin (p + k), f i • Fin.append (u ∘ σ) w i) =
        (∑ i : Fin p, f (Fin.castAdd k i) • (Fin.append (u ∘ σ) w (Fin.castAdd k i))) +
        (∑ j : Fin k, f (Fin.natAdd p j) • Fin.append (u ∘ σ) w (Fin.natAdd p j)) :=
      Fin.sum_univ_add fun i : Fin (p + k) ↦ f i • Fin.append (u ∘ σ) w i
    rw [Fin.sum_univ_add, hr]
    have h1 : (∑ j : Fin q, reindex f (Fin.castAdd k j) • Fin.append u w (Fin.castAdd k j)) =
        ∑ i : Fin p, f (Fin.castAdd k i) • (u ∘ σ) i := by
      simp only [reindex, Fin.append_left]
      calc
        (∑ j : Fin q, (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i = j),
            f (Fin.castAdd k i)) • u j)
          = ∑ j : Fin q, ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ σ i = j),
              f (Fin.castAdd k i) • u j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [zsmul_eq_mul, Int.cast_sum, Finset.sum_mul]
        _ = ∑ j : Fin q, ∑ i : Fin p, if σ i = j then f (Fin.castAdd k i) • u j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter _ _
        _ = ∑ i : Fin p, ∑ j : Fin q, if σ i = j then f (Fin.castAdd k i) • u j else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin p, f (Fin.castAdd k i) • (u ∘ σ) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
    have h2 : (∑ j : Fin k, reindex f (Fin.natAdd q j) • Fin.append u w (Fin.natAdd q j)) =
        ∑ j : Fin k, f (Fin.natAdd p j) • w j := by
      simp [reindex, Fin.append_right]
    rw [h1, h2]
    simp [Fin.append_left, Fin.append_right]
  refine ⟨k, eqs.map (fun eq ↦ (reindex eq.1, eq.2)),
    dvds.map (fun d ↦ ((reindex d.1.1, d.1.2), (reindex d.2.1, d.2.2))), fun u ↦ ?_⟩
  rw [Set.mem_preimage, h (u ∘ σ)]
  constructor
  · rintro ⟨w, heq, hdvd⟩
    refine ⟨w, fun eq heq' ↦ ?_, fun d hd' ↦ ?_⟩
    · rw [List.mem_map] at heq'
      obtain ⟨e, he, rfl⟩ := heq'
      dsimp only
      rw [hsum]
      exact heq e he
    · rw [List.mem_map] at hd'
      obtain ⟨p₀, hp₀, rfl⟩ := hd'
      dsimp only
      rw [hsum, hsum]
      exact hdvd p₀ hp₀
  · rintro ⟨w, heq, hdvd⟩
    refine ⟨w, fun eq heq' ↦ ?_, fun d hd' ↦ ?_⟩
    · have := heq (reindex eq.1, eq.2) (List.mem_map_of_mem heq')
      dsimp only at this
      rwa [hsum] at this
    · have := hdvd ((reindex d.1.1, d.1.2), (reindex d.2.1, d.2.2)) (List.mem_map_of_mem hd')
      dsimp only at this
      rwa [hsum, hsum] at this

/-- `ConjDefinable` is closed under existential projection of the tail block `Fin m`. -/
theorem ConjDefinable.exists_finAdd {R : Type*} [Ring R] {p m : ℕ}
    {V : Set (Fin (p + m) → R)} (hV : ConjDefinable V) :
    ConjDefinable {v : Fin p → R | ∃ w : Fin m → R, Fin.append v w ∈ V} := by
  obtain ⟨k, eqs, dvds, h⟩ := hV
  let e : Fin (p + m + k) ≃ Fin (p + (m + k)) := finCongr (by omega)
  have hsum : ∀ (f : Fin (p + m + k) → ℤ) (v : Fin p → R) (w₁ : Fin m → R) (w₂ : Fin k → R),
      ∑ j : Fin (p + (m + k)), f (e.symm j) • Fin.append v (Fin.append w₁ w₂) j =
        ∑ i : Fin (p + m + k), f i • Fin.append (Fin.append v w₁) w₂ i := by
    intro f v w₁ w₂
    refine (Equiv.sum_comp e.symm
      (fun i : Fin (p + m + k) ↦ f i • Fin.append v (Fin.append w₁ w₂) (e i))).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rcases i with ⟨i, hi⟩
    by_cases h1 : i < p
    · have ha : e ⟨i, hi⟩ = Fin.castAdd (m + k) ⟨i, h1⟩ := by ext; rfl
      have hb : (⟨i, hi⟩ : Fin (p + m + k)) = Fin.castAdd k (Fin.castAdd m ⟨i, h1⟩) := by
        ext; rfl
      rw [ha, Fin.append_left, hb, Fin.append_left, Fin.append_left]
    · by_cases h2 : i < p + m
      · have hjm : i - p < m := by omega
        have ha : e ⟨i, hi⟩ = Fin.natAdd p (Fin.castAdd k ⟨i - p, hjm⟩) := by
          ext; change i = p + (i - p); omega
        have hb : (⟨i, hi⟩ : Fin (p + m + k)) = Fin.castAdd k (Fin.natAdd p ⟨i - p, hjm⟩) := by
          ext; change i = p + (i - p); omega
        rw [ha, Fin.append_right, Fin.append_left, hb, Fin.append_left, Fin.append_right]
      · have hjk : i - (p + m) < k := by omega
        have ha : e ⟨i, hi⟩ = Fin.natAdd p (Fin.natAdd m ⟨i - (p + m), hjk⟩) := by
          ext; change i = p + (m + (i - (p + m))); omega
        have hb : (⟨i, hi⟩ : Fin (p + m + k)) = Fin.natAdd (p + m) ⟨i - (p + m), hjk⟩ := by
          ext; change i = (p + m) + (i - (p + m)); omega
        rw [ha, Fin.append_right, Fin.append_right, hb, Fin.append_right]
  refine ⟨m + k, eqs.map (fun eq ↦ (fun j ↦ eq.1 (e.symm j), eq.2)),
    dvds.map (fun d ↦ ((fun j ↦ d.1.1 (e.symm j), d.1.2), (fun j ↦ d.2.1 (e.symm j), d.2.2))),
    fun v ↦ ?_⟩
  constructor
  · rintro ⟨w₁, hw₁⟩
    obtain ⟨w₂, heq, hdvd⟩ := (h (Fin.append v w₁)).1 hw₁
    refine ⟨Fin.append w₁ w₂, fun eq heq' ↦ ?_, fun d hd' ↦ ?_⟩
    · rw [List.mem_map] at heq'
      obtain ⟨eq₀, heq₀, rfl⟩ := heq'
      dsimp only
      rw [hsum]
      exact heq eq₀ heq₀
    · rw [List.mem_map] at hd'
      obtain ⟨d₀, hd₀, rfl⟩ := hd'
      dsimp only
      rw [hsum, hsum]
      exact hdvd d₀ hd₀
  · rintro ⟨w, heq, hdvd⟩
    let w₁ : Fin m → R := fun j ↦ w (Fin.castAdd k j)
    let w₂ : Fin k → R := fun j ↦ w (Fin.natAdd m j)
    have hw : w = Fin.append w₁ w₂ := by
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [w₁, w₂]
    rw [hw] at heq hdvd
    refine ⟨w₁, (h (Fin.append v w₁)).2 ⟨w₂, fun eq heq' ↦ ?_, fun d hd' ↦ ?_⟩⟩
    · have h0 := heq (fun j ↦ eq.1 (e.symm j), eq.2) (List.mem_map_of_mem heq')
      dsimp only at h0
      rwa [hsum] at h0
    · have h0 := hdvd ((fun j ↦ d.1.1 (e.symm j), d.1.2), (fun j ↦ d.2.1 (e.symm j), d.2.2))
        (List.mem_map_of_mem hd')
      dsimp only at h0
      rwa [hsum, hsum] at h0

/-- If multiplication is conjunctively linear-divisibility definable over `R`, then so is
squaring. -/
theorem ConjDefinable.sq_of_mul {R : Type*} [CommRing R]
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ConjDefinable₂ {p : R × R | p.2 = p.1 ^ 2} :=
  (hmul.preimage_comp (![0, 0, 1] : Fin 3 → Fin 2)).congr (by ext v; simp [sq])

/-- Over a commutative ring where multiplication by `2` is injective, conjunctive
linear-divisibility definability of squaring implies that of multiplication. -/
theorem ConjDefinable.mul_of_sq {R : Type*} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    (hsq : ConjDefinable₂ {p : R × R | p.2 = p.1 ^ 2}) :
    ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1} := by
  let idxSum : Fin 2 → Fin (3 + 4) := ![0, 3]
  let idxSy : Fin 2 → Fin (3 + 4) := ![1, 4]
  let idxAdd : Fin 2 → Fin (3 + 4) := ![6, 5]
  have h1 : ConjDefinable {u : Fin (3 + 4) → R | u 3 = u 0 ^ 2} :=
    (hsq.preimage_comp idxSum).congr (by ext u; rfl)
  have h2sq : ConjDefinable {u : Fin (3 + 4) → R | u 4 = u 1 ^ 2} :=
    (hsq.preimage_comp idxSy).congr (by ext u; rfl)
  have h3sq : ConjDefinable {u : Fin (3 + 4) → R | u 5 = u 6 ^ 2} :=
    (hsq.preimage_comp idxAdd).congr (by ext u; rfl)
  have h4add : ConjDefinable {u : Fin (3 + 4) → R | u 0 + u 1 - u 6 = 0} := by
    refine (ConjDefinable.of_intAffineEq ![1, 1, 0, 0, 0, 0, -1] 0).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_smul, zero_smul, neg_smul, add_zero, Int.cast_zero]
    abel_nf
  have h5id : ConjDefinable {u : Fin (3 + 4) → R | u 3 + u 4 + 2 • u 2 - u 5 = 0} := by
    refine (ConjDefinable.of_intAffineEq ![0, 0, 2, 1, 1, -1, 0] 0).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_smul, zero_smul, neg_smul, add_zero, zero_add, Int.cast_zero]
    have hs : (2 : ℤ) • u 2 = 2 • u 2 := by
      rw [two_zsmul, two_nsmul]
    rw [hs]
    abel_nf
  refine ((h1.inter h2sq |>.inter h3sq |>.inter h4add |>.inter h5id).exists_finAdd).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨w, ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩⟩
    change w 0 = v 0 ^ 2 at h1'
    change w 1 = v 1 ^ 2 at h2'
    change w 2 = w 3 ^ 2 at h3'
    change v 0 + v 1 - w 3 = 0 at h4'
    change w 0 + w 1 + 2 • v 2 - w 2 = 0 at h5'
    have hsum : w 3 = v 0 + v 1 := sub_eq_zero.mp (by linear_combination -h4')
    have heq2 : (2 : R) * v 2 = (2 : R) * (v 0 * v 1) := by
      have hid : (v 0 + v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + 2 * (v 0 * v 1) := by ring
      have h5'' : w 0 + w 1 + (2 : R) * v 2 - w 2 = 0 := by
        simpa [two_nsmul, two_mul] using h5'
      linear_combination h5'' - h1' - h2' + h3' + (congrArg (· ^ 2) hsum) + hid
    exact h2 _ _ heq2
  · intro hv
    refine ⟨![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1], ?_⟩
    have ha0 : Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 0 = v 0 := rfl
    have ha1 : Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 1 = v 1 := rfl
    have ha2 : Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 2 = v 2 := rfl
    have ha3 : Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 3 = v 0 ^ 2 := rfl
    have ha4 : Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 4 = v 1 ^ 2 := rfl
    have ha5 :
        Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 5 = (v 0 + v 1) ^ 2 := rfl
    have ha6 : Fin.append v ![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1] 6 = v 0 + v 1 := rfl
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    refine ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, sub_self _⟩, ?_⟩
    rw [hv, two_nsmul]
    ring

/-- Specialization of `ConjDefinable.mul_of_sq` for `[IsAddTorsionFree R]`. -/
theorem ConjDefinable.mul_of_sq_of_isAddTorsionFree {R : Type*} [CommRing R] [IsAddTorsionFree R]
    (hsq : ConjDefinable₂ {p : R × R | p.2 = p.1 ^ 2}) :
    ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1} := by
  refine ConjDefinable.mul_of_sq (fun a b hab ↦ ?_) hsq
  by_contra hab_ne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab_ne
  have hsmul : (2 : ℕ) • (a - b) = (0 : ℕ) • (a - b) := by
    rw [two_nsmul, zero_nsmul]
    linear_combination hab
  exact absurd (IsAddTorsionFree.nsmul_left_injective hsub hsmul) (by decide)

private lemma conjDefinable_mvPolynomial_eval {R : Type*} [CommRing R]
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ∀ {p : ℕ} (P : MvPolynomial (Fin p) ℤ),
      ConjDefinable {u : Fin (p + 1) → R |
        u (Fin.last p) = MvPolynomial.eval₂ (Int.castRingHom R) (fun i ↦ u i.castSucc) P}
  | p, P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine (ConjDefinable.of_intAffineEq
        (Fin.snoc (fun _ : Fin p ↦ 0) (-1)) c).congr ?_
      ext u
      simp only [Set.mem_ofPred_eq, eq_intCast]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, zero_smul, Finset.sum_const_zero, zero_add, Fin.snoc_last,
        neg_smul, one_smul]
      change (-u (Fin.last p) + (c : R) = 0) ↔
        u (Fin.last p) = MvPolynomial.eval₂ (Int.castRingHom R) (fun i : Fin p ↦ u i.castSucc)
          (MvPolynomial.C c)
      rw [MvPolynomial.eval₂_C, eq_intCast]
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    | add P₁ P₂ ih₁ ih₂ =>
      let i1 : Fin (p + 1) → Fin ((p + 1) + 2) :=
        Fin.snoc (fun j : Fin p ↦ Fin.castAdd 2 j.castSucc) (Fin.natAdd (p + 1) 0)
      let i2 : Fin (p + 1) → Fin ((p + 1) + 2) :=
        Fin.snoc (fun j : Fin p ↦ Fin.castAdd 2 j.castSucc) (Fin.natAdd (p + 1) 1)
      have h1 : ConjDefinable {u : Fin ((p + 1) + 2) → R |
          u (Fin.natAdd (p + 1) 0) = MvPolynomial.eval₂ (Int.castRingHom R)
            (fun j : Fin p ↦ u (Fin.castAdd 2 j.castSucc)) P₁} :=
        (ih₁.preimage_comp i1).congr (by ext u; simp [i1, Fin.snoc_castSucc, Fin.snoc_last])
      have h2 : ConjDefinable {u : Fin ((p + 1) + 2) → R |
          u (Fin.natAdd (p + 1) 1) = MvPolynomial.eval₂ (Int.castRingHom R)
            (fun j : Fin p ↦ u (Fin.castAdd 2 j.castSucc)) P₂} :=
        (ih₂.preimage_comp i2).congr (by ext u; simp [i2, Fin.snoc_castSucc, Fin.snoc_last])
      have hsum : ConjDefinable {u : Fin ((p + 1) + 2) → R |
          u (Fin.natAdd (p + 1) 0) + u (Fin.natAdd (p + 1) 1) -
            u (Fin.castAdd 2 (Fin.last p)) = 0} := by
        let c : Fin ((p + 1) + 2) → ℤ :=
          Fin.append (Fin.snoc (fun _ : Fin p ↦ 0) (-1)) ![1, 1]
        refine (ConjDefinable.of_intAffineEq c 0).congr ?_
        ext u
        simp only [Set.mem_ofPred_eq, Int.cast_zero, add_zero, c]
        rw [Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_castSucc]
        simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last,
          zero_smul, Finset.sum_const_zero, zero_add, neg_smul, one_smul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        abel_nf
      refine ((h1.inter h2 |>.inter hsum).exists_finAdd).congr ?_
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MvPolynomial.eval₂_add]
      have hfn : ∀ w : Fin 2 → R,
          (fun j : Fin p ↦ Fin.append v w (Fin.castAdd 2 j.castSucc)) =
            fun j : Fin p ↦ v j.castSucc := fun w ↦ by
        ext j; exact Fin.append_left v w j.castSucc
      have hlast : ∀ w : Fin 2 → R, Fin.append v w (Fin.castAdd 2 (Fin.last p)) = v (Fin.last p) :=
        fun w ↦ Fin.append_left v w (Fin.last p)
      have hw0 : ∀ w : Fin 2 → R, Fin.append v w (Fin.natAdd (p + 1) 0) = w 0 :=
        fun w ↦ Fin.append_right v w 0
      have hw1 : ∀ w : Fin 2 → R, Fin.append v w (Fin.natAdd (p + 1) 1) = w 1 :=
        fun w ↦ Fin.append_right v w 1
      constructor
      · rintro ⟨w, ⟨hP₁, hP₂⟩, hsum'⟩
        rw [hw0 w, hfn w] at hP₁
        rw [hw1 w, hfn w] at hP₂
        rw [hw0 w, hw1 w, hlast w] at hsum'
        linear_combination -hsum' + hP₁ + hP₂
      · intro hv
        refine ⟨![MvPolynomial.eval₂ (Int.castRingHom R) (fun j ↦ v j.castSucc) P₁,
            MvPolynomial.eval₂ (Int.castRingHom R) (fun j ↦ v j.castSucc) P₂], ⟨?_, ?_⟩, ?_⟩
        · rw [hw0, hfn]; rfl
        · rw [hw1, hfn]; rfl
        · rw [hw0, hw1, hlast]
          change MvPolynomial.eval₂ (Int.castRingHom R) (fun j ↦ v j.castSucc) P₁ +
            MvPolynomial.eval₂ (Int.castRingHom R) (fun j ↦ v j.castSucc) P₂ - v (Fin.last p) = 0
          linear_combination -hv
    | mul_X P₁ s ih =>
      let i1 : Fin (p + 1) → Fin ((p + 1) + 1) :=
        Fin.snoc (fun j : Fin p ↦ Fin.castAdd 1 j.castSucc) (Fin.natAdd (p + 1) 0)
      let iMul : Fin 3 → Fin ((p + 1) + 1) :=
        ![Fin.natAdd (p + 1) 0, Fin.castAdd 1 s.castSucc, Fin.castAdd 1 (Fin.last p)]
      have h1 : ConjDefinable {u : Fin ((p + 1) + 1) → R |
          u (Fin.natAdd (p + 1) 0) = MvPolynomial.eval₂ (Int.castRingHom R)
            (fun j : Fin p ↦ u (Fin.castAdd 1 j.castSucc)) P₁} :=
        (ih.preimage_comp i1).congr (by ext u; simp [i1, Fin.snoc_castSucc, Fin.snoc_last])
      have hmul' : ConjDefinable {u : Fin ((p + 1) + 1) → R |
          u (Fin.castAdd 1 (Fin.last p)) =
            u (Fin.natAdd (p + 1) 0) * u (Fin.castAdd 1 s.castSucc)} :=
        (hmul.preimage_comp iMul).congr (by ext u; rfl)
      refine ((h1.inter hmul').exists_finAdd).congr ?_
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      have hfn : ∀ w : Fin 1 → R,
          (fun j : Fin p ↦ Fin.append v w (Fin.castAdd 1 j.castSucc)) =
            fun j : Fin p ↦ v j.castSucc := fun w ↦ by
        ext j; exact Fin.append_left v w j.castSucc
      have hlast : ∀ w : Fin 1 → R, Fin.append v w (Fin.castAdd 1 (Fin.last p)) = v (Fin.last p) :=
        fun w ↦ Fin.append_left v w (Fin.last p)
      have hs' : ∀ w : Fin 1 → R, Fin.append v w (Fin.castAdd 1 s.castSucc) = v s.castSucc :=
        fun w ↦ Fin.append_left v w s.castSucc
      have hw0 : ∀ w : Fin 1 → R, Fin.append v w (Fin.natAdd (p + 1) 0) = w 0 :=
        fun w ↦ Fin.append_right v w 0
      constructor
      · rintro ⟨w, hP₁, hmul''⟩
        rw [hw0 w, hfn w] at hP₁
        rw [hlast w, hw0 w, hs' w] at hmul''
        rw [hmul'', hP₁]
      · intro hv
        refine ⟨fun _ ↦ MvPolynomial.eval₂ (Int.castRingHom R) (fun j ↦ v j.castSucc) P₁,
          ?_, ?_⟩
        · rw [hw0, hfn]
        · rw [hlast, hw0, hs']
          exact hv

/-- If multiplication is conjunctively linear-divisibility definable over `R`, then any finite list
of `ℤ`-polynomial zero equations cuts out a `ConjDefinable` set. -/
theorem ConjDefinable.of_mvPolynomial_list {R : Type*} [CommRing R]
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1})
    {p m : ℕ} (Ps : List (MvPolynomial (Fin p ⊕ Fin m) ℤ)) :
    ConjDefinable {v : Fin p → R | ∃ w : Fin m → R, ∀ P ∈ Ps,
      MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim v w) P = 0} := by
  let re : (Fin p ⊕ Fin m) ≃ Fin (p + m) := finSumFinEquiv
  have hsingle : ∀ P : MvPolynomial (Fin p ⊕ Fin m) ℤ,
      ConjDefinable {u : Fin (p + m) → R |
        MvPolynomial.eval₂ (Int.castRingHom R) (u ∘ re) P = 0} := by
    intro P
    let P' : MvPolynomial (Fin (p + m)) ℤ := MvPolynomial.rename re P
    have h1 := conjDefinable_mvPolynomial_eval hmul P'
    have h2 : ConjDefinable {u : Fin ((p + m) + 1) → R | u (Fin.last (p + m)) = 0} := by
      refine (ConjDefinable.of_intAffineEq (Fin.snoc (fun _ : Fin (p + m) ↦ 0) 1) 0).congr ?_
      ext u
      simp only [Set.mem_ofPred_eq, Int.cast_zero, add_zero]
      rw [Fin.sum_univ_castSucc]
      simp
    refine ((h1.inter h2).exists_finAdd).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hap : ∀ (z : Fin 1 → R),
        (fun i : Fin (p + m) ↦ Fin.append u z i.castSucc) = u := by
      intro z
      ext i
      change Fin.append u z (Fin.castAdd 1 i) = u i
      rw [Fin.append_left]
    have hlast : ∀ (z : Fin 1 → R), Fin.append u z (Fin.last (p + m)) = z 0 := by
      intro z
      change Fin.append u z (Fin.natAdd (p + m) 0) = z 0
      rw [Fin.append_right]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have hz1' : z 0 = MvPolynomial.eval₂ (Int.castRingHom R) u P' := by
        simpa [hlast z, hap z] using hz1
      have hz2' : z 0 = 0 := by
        simpa [hlast z] using hz2
      rw [hz2'] at hz1'
      simpa [P', MvPolynomial.eval₂_rename] using hz1'.symm
    · intro hu
      refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · change Fin.append u (fun _ ↦ (0 : R)) (Fin.last (p + m)) =
          MvPolynomial.eval₂ (Int.castRingHom R) (fun i ↦ Fin.append u (fun _ ↦ 0) i.castSucc) P'
        rw [hlast, hap]
        simpa [P', MvPolynomial.eval₂_rename] using hu.symm
      · change Fin.append u (fun _ ↦ (0 : R)) (Fin.last (p + m)) = 0
        rw [hlast]
  have hlist : ConjDefinable {u : Fin (p + m) → R | ∀ P ∈ Ps,
      MvPolynomial.eval₂ (Int.castRingHom R) (u ∘ re) P = 0} := by
    induction Ps with
    | nil =>
      refine ConjDefinable.univ.congr ?_
      ext u; simp
    | cons P Ps ih =>
      refine ((hsingle P).inter ih).congr ?_
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
  refine hlist.exists_finAdd.congr ?_
  ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun w ↦ forall₂_congr fun P _ ↦ ?_
  have hfn : (Fin.append v w ∘ re) = Sum.elim v w := by
    ext s
    rcases s with i | j <;> simp [re, Fin.append_left, Fin.append_right]
  rw [hfn]

end ConjDefinable

end FirstOrder.AddDvd

end
