module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

import TauCeti.Computability.RE

/-!
# Effective Polynomial Rings, Encoding, Arithmetic, and Euclidean Division

Canonical trailing-zero-free list encoding of univariate polynomial rings `R[X]`, primitive
recursive coefficient/monomial/degree/leading-coefficient operations, computable semiring, ring,
module, coefficient-mapping, evaluation, composition, formal differentiation, and field-coefficient
Euclidean division and normalized monic greatest common divisors.

## Main declarations

- `WithBot.equivOption`, `WithBot.instPrimcodable`, `WithBot.primrec_coe`,
  `Polynomial.stripTrailingZeros`, `Polynomial.ofList`, `Polynomial.toNormalizedList`,
  `Polynomial.equivNormalizedList`, `Polynomial.instPrimcodable`,
  `Polynomial.encode_eq_encode_toNormalizedList`: canonical trailing-zero-free list encoding of
  `R[X]` and `WithBot`.
- `Polynomial.primrec_stripTrailingZeros`, `Polynomial.primrec_toNormalizedList`,
  `Polynomial.primrec_ofList`, `Polynomial.primrec₂_coeff`, `Polynomial.primrec_C`,
  `Polynomial.primrec₂_monomial`, `Polynomial.primrec_degree`, `Polynomial.primrec_natDegree`,
  `Polynomial.primrec_leadingCoeff`: primitive recursiveness of structural polynomial maps.
- `Polynomial.computable_map`, `Polynomial.instIsComputableSemiring`,
  `Polynomial.instIsComputableSMul`, `Polynomial.instIsComputableModule`,
  `Polynomial.instIsComputableAddGroup`, `Polynomial.instIsComputableRing`,
  `Polynomial.computable₂_eval`, `Polynomial.computable₂_comp`, `Polynomial.computable_derivative`:
  effective arithmetic, homomorphism pushforward, evaluation, composition, and differentiation.
- `Polynomial.computable₂_div_and_mod`, `Polynomial.computable₂_div`, `Polynomial.computable₂_mod`,
  `Polynomial.computablePred_dvd`, `Polynomial.monicGcd`, `Polynomial.computable₂_monicGcd`:
  computable Euclidean quotient, remainder, divisibility, and normalized monic greatest common
  divisor over computable fields.

## References

* Yuchen Ding, Junfeng Li, *An AI Proof of 18-Variable Undecidability for Diophantine Equations
  over $\mathbb Z[i]$*, arXiv:2606.12776 (2026) (source licensed under CC BY 4.0).
-/

public section

open Encodable Polynomial

/-! ### Effective encoding of `WithBot` -/

namespace WithBot

/-- Explicit equivalence between `WithBot α` and `Option α` (`⊥ ↦ none`, `↑a ↦ some a`). -/
def equivOption (α : Type*) : WithBot α ≃ Option α :=
  ⟨fun x ↦ WithBot.recBotCoe none Option.some x, fun o ↦ o.elim ⊥ WithBot.some,
    fun x ↦ by cases x <;> rfl, fun o ↦ by cases o <;> rfl⟩

/-- Definitional unfolding of `WithBot.equivOption`. -/
theorem equivOption_def (α : Type*) :
    equivOption α = ⟨fun x ↦ WithBot.recBotCoe none Option.some x, fun o ↦ o.elim ⊥ WithBot.some,
      fun x ↦ by cases x <;> rfl, fun o ↦ by cases o <;> rfl⟩ := by rfl

/-- `WithBot.equivOption` maps `⊥` to `none`. -/
@[simp, grind =] theorem equivOption_bot {α : Type*} : equivOption α ⊥ = none := by rfl

/-- `WithBot.equivOption` maps `(a : WithBot α)` to `Option.some a`. -/
@[simp, grind =] theorem equivOption_coe {α : Type*} (a : α) :
    equivOption α (a : WithBot α) = Option.some a := by rfl

/-- The inverse of `WithBot.equivOption` maps `none` to `⊥`. -/
@[simp, grind =] theorem equivOption_symm_none {α : Type*} :
    (equivOption α).symm none = ⊥ := by rfl

/-- The inverse of `WithBot.equivOption` maps `Option.some a` to `(a : WithBot α)`. -/
@[simp, grind =] theorem equivOption_symm_some {α : Type*} (a : α) :
    (equivOption α).symm (Option.some a) = (a : WithBot α) := by rfl

/-- Canonical `Primcodable` instance on `WithBot α` transported from `Option α`. -/
instance instPrimcodable {α : Type*} [Primcodable α] : Primcodable (WithBot α) :=
  Primcodable.ofEquiv (Option α) (equivOption α)

/-- Coercion `(↑·) : α → WithBot α` is primitive recursive on `[Primcodable α]`. -/
theorem primrec_coe {α : Type*} [Primcodable α] : Primrec (fun a : α ↦ (a : WithBot α)) :=
  ((Primrec.of_equiv_symm (e := equivOption α)).comp Primrec.option_some).of_eq fun _ ↦ rfl

end WithBot

namespace Polynomial

private lemma list_sum_map_range {A : Type*} [AddCommMonoid A] (n : ℕ) (h : ℕ → A) :
    ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Canonical trailing-zero-free coefficient list encoding of `R[X]` -/

section Encoding

/-- Strip trailing zeros from a finite coefficient list `L : List R`, testing zero via injective
`encode` on `[Primcodable R]` so no `[DecidableEq R]` binder is needed. -/
def stripTrailingZeros {R : Type*} [Zero R] [Primcodable R] : List R → List R
  | [] => []
  | a :: L =>
    let L' := stripTrailingZeros L
    if L'.isEmpty && (encode a == encode (0 : R)) then [] else a :: L'

/-- Structural recursion equation for `Polynomial.stripTrailingZeros`. -/
theorem stripTrailingZeros_def {R : Type*} [Zero R] [Primcodable R] (L : List R) :
    stripTrailingZeros L = match L with
      | [] => []
      | a :: s =>
        if (stripTrailingZeros s).isEmpty && (encode a == encode (0 : R)) then []
        else a :: stripTrailingZeros s := by cases L <;> rfl

/-- Stripping trailing zeros from the empty coefficient list yields `[]`. -/
@[simp, grind =] theorem stripTrailingZeros_nil {R : Type*} [Zero R] [Primcodable R] :
    stripTrailingZeros ([] : List R) = [] := by rfl

/-- Cons recursion equation for `Polynomial.stripTrailingZeros`. -/
@[simp, grind =] theorem stripTrailingZeros_cons {R : Type*} [Zero R] [Primcodable R]
    (a : R) (L : List R) : stripTrailingZeros (a :: L) =
      if (stripTrailingZeros L).isEmpty && (encode a == encode (0 : R)) then []
      else a :: stripTrailingZeros L := by rfl

/-- `stripTrailingZeros (a :: L)` is empty iff `stripTrailingZeros L` is empty and `a = 0`. -/
theorem stripTrailingZeros_cons_eq_nil_iff {R : Type*} [Zero R] [Primcodable R] {a : R}
    {L : List R} : stripTrailingZeros (a :: L) = [] ↔ stripTrailingZeros L = [] ∧ a = 0 := by
  rw [stripTrailingZeros_cons]
  by_cases hL : stripTrailingZeros L = [] <;> by_cases ha : a = 0 <;>
    simp [hL, ha, encode_injective.eq_iff]

/-- `Polynomial.stripTrailingZeros` is idempotent. -/
@[simp, grind =] theorem stripTrailingZeros_idem {R : Type*} [Zero R] [Primcodable R]
    (L : List R) : stripTrailingZeros (stripTrailingZeros L) = stripTrailingZeros L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [stripTrailingZeros_cons]
    by_cases hcond : ((stripTrailingZeros L).isEmpty && (encode a == encode (0 : R))) = true <;>
      simp [hcond, ih]

/-- Stripping trailing zeros preserves zero-padded entry lookup at every index `n`. -/
theorem getD_stripTrailingZeros {R : Type*} [Zero R] [Primcodable R] (L : List R) (n : ℕ) :
    (stripTrailingZeros L).getD n 0 = L.getD n 0 := by
  induction L generalizing n with
  | nil => simp
  | cons a L ih =>
    rw [stripTrailingZeros_cons]
    by_cases hcond : ((stripTrailingZeros L).isEmpty && (encode a == encode (0 : R))) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, encode_injective.eq_iff] at hcond
      rcases n with _ | n <;>
        [simp [hcond.2]; (have h0 := ih n; rw [hcond.1] at h0; simpa using h0)]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rcases n with _ | n <;> [simp; simpa using ih n]

private lemma getLast_ne_zero_of_stripTrailingZeros_eq_self {R : Type*} [Zero R] [Primcodable R]
    {L : List R} (hL : stripTrailingZeros L = L) (hne : L ≠ []) : L.getLast hne ≠ 0 := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a s ih =>
    by_cases hs : s = []
    · subst hs; rw [List.getLast_singleton]; rintro rfl
      exact hne ((by simp : stripTrailingZeros ([0] : List R) = []) ▸ hL).symm
    · rw [List.getLast_cons hs]; refine ih ?_ hs; rw [stripTrailingZeros_cons] at hL
      by_cases hcond : ((stripTrailingZeros s).isEmpty && (encode a == encode (0 : R))) = true
      · simp only [hcond, ↓reduceIte] at hL; exact (hne hL.symm).elim
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hL; exact (List.cons.inj hL).2

/-- Lists with identical zero-padded coefficients have identical normalized forms. -/
theorem stripTrailingZeros_eq_of_getD_eq {R : Type*} [Zero R] [Primcodable R]
    {L₁ L₂ : List R} (h : ∀ n : ℕ, L₁.getD n 0 = L₂.getD n 0) :
    stripTrailingZeros L₁ = stripTrailingZeros L₂ := by
  suffices ∀ A B : List R, stripTrailingZeros A = A → stripTrailingZeros B = B →
      (∀ n : ℕ, A.getD n 0 = B.getD n 0) → A = B by
    refine this _ _ (stripTrailingZeros_idem L₁) (stripTrailingZeros_idem L₂) fun n ↦ ?_
    rw [getD_stripTrailingZeros, getD_stripTrailingZeros, h n]
  intro A B hA hB hget
  wlog hlen : A.length ≤ B.length generalizing A B
  · exact (this B A hB hA (fun n ↦ (hget n).symm) (Nat.le_of_not_le hlen)).symm
  rcases hlen.eq_or_lt with heq | hlt
  · refine List.ext_getElem heq fun i hi₁ hi₂ ↦ ?_
    have hi := hget i
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some] at hi
  · have hBne : B ≠ [] := List.ne_nil_of_length_pos (Nat.zero_le _ |>.trans_lt hlt)
    have hidx : B.length - 1 < B.length := Nat.sub_lt (List.length_pos_iff.mpr hBne) zero_lt_one
    have hi := hget (B.length - 1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_sub_one_of_lt hlt),
      Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      ← List.getLast_eq_getElem hBne] at hi
    exact (getLast_ne_zero_of_stripTrailingZeros_eq_self hB hBne hi.symm).elim

/-- Evaluate a coefficient list `L = [a₀, a₁, …, a_{m-1}]` to `∑ᵢ aᵢ Xⁱ`. -/
noncomputable def ofList {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: L => C a + X * ofList L

/-- Structural recursion equation for `Polynomial.ofList`. -/
theorem ofList_def {R : Type*} [Semiring R] (L : List R) :
    ofList L = match L with | [] => 0 | a :: s => C a + X * ofList s := by cases L <;> rfl

/-- The polynomial represented by the empty coefficient list is `0`. -/
@[simp, grind =] theorem ofList_nil {R : Type*} [Semiring R] : ofList ([] : List R) = 0 := by rfl

/-- Cons recursion equation for `Polynomial.ofList`. -/
@[simp, grind =] theorem ofList_cons {R : Type*} [Semiring R] (a : R) (L : List R) :
    ofList (a :: L) = C a + X * ofList L := by rfl

/-- The `n`-th coefficient of `ofList L` is the zero-padded `n`-th entry `L.getD n 0`. -/
@[simp, grind =] theorem coeff_ofList {R : Type*} [Semiring R] (L : List R) (n : ℕ) :
    (ofList L).coeff n = L.getD n 0 := by
  induction L generalizing n with
  | nil => simp
  | cons a L ih => rcases n with _ | n <;> [simp; simp [coeff_X_mul, ih]]

/-- Stripping trailing zeros from `L` does not change the polynomial `ofList L`. -/
@[simp, grind =] theorem ofList_stripTrailingZeros {R : Type*} [Semiring R] [Primcodable R]
    (L : List R) : ofList (stripTrailingZeros L) = ofList L := by
  ext n; rw [coeff_ofList, coeff_ofList, getD_stripTrailingZeros]

/-- Map a polynomial `f : R[X]` to its unique normalized (trailing-zero-free) coefficient list. -/
noncomputable def toNormalizedList {R : Type*} [Semiring R] [Primcodable R] (f : R[X]) : List R :=
  stripTrailingZeros ((List.range (natDegree f + 1)).map f.coeff)

/-- Unfolded formula for `Polynomial.toNormalizedList`. -/
theorem toNormalizedList_def {R : Type*} [Semiring R] [Primcodable R] (f : R[X]) :
    toNormalizedList f = stripTrailingZeros ((List.range (natDegree f + 1)).map f.coeff) := by rfl

/-- `toNormalizedList f` is invariant under `stripTrailingZeros`. -/
@[simp, grind =] theorem stripTrailingZeros_toNormalizedList {R : Type*} [Semiring R]
    [Primcodable R] (f : R[X]) : stripTrailingZeros (toNormalizedList f) = toNormalizedList f := by
  rw [toNormalizedList_def, stripTrailingZeros_idem]

/-- The normalized coefficient list of `0 : R[X]` is empty. -/
@[simp, grind =] theorem toNormalizedList_zero {R : Type*} [Semiring R] [Primcodable R] :
    toNormalizedList (0 : R[X]) = [] := by simp [toNormalizedList_def]

/-- Zero-padded lookup in `toNormalizedList f` equals `f.coeff n`. -/
@[grind =] theorem getD_toNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) (n : ℕ) : (toNormalizedList f).getD n 0 = f.coeff n := by
  rw [toNormalizedList_def, getD_stripTrailingZeros, List.getD_eq_getElem?_getD]
  by_cases hn : n < natDegree f + 1
  · rw [List.getElem?_eq_getElem (by simpa using hn)]; simp
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hn), Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Option-indexed lookup in `toNormalizedList f` with default `0` equals `f.coeff n`. -/
@[simp, grind =] theorem getD_getElem?_toNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) (n : ℕ) : (toNormalizedList f)[n]?.getD 0 = f.coeff n := by
  rw [← List.getD_eq_getElem?_getD, getD_toNormalizedList]

/-- Evaluating `ofList` on `toNormalizedList f` recovers `f`. -/
@[simp, grind =] theorem ofList_toNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) : ofList (toNormalizedList f) = f := by
  ext n; rw [coeff_ofList, getD_toNormalizedList]

/-- Normalizing `ofList L` yields `stripTrailingZeros L`. -/
@[simp, grind =] theorem toNormalizedList_ofList {R : Type*} [Semiring R] [Primcodable R]
    (L : List R) : toNormalizedList (ofList L) = stripTrailingZeros L := by
  have h := stripTrailingZeros_eq_of_getD_eq (L₁ := toNormalizedList (ofList L)) (L₂ := L)
    fun n ↦ by rw [getD_toNormalizedList, coeff_ofList]
  rwa [stripTrailingZeros_toNormalizedList] at h

/-- A polynomial `f : R[X]` has empty normalized coefficient list iff `f = 0`. -/
@[simp, grind =] theorem toNormalizedList_eq_nil_iff {R : Type*} [Semiring R] [Primcodable R]
    {f : R[X]} : toNormalizedList f = [] ↔ f = 0 :=
  ⟨fun h ↦ by rw [← ofList_toNormalizedList f, h, ofList_nil], fun h ↦ h ▸ toNormalizedList_zero⟩

/-- For any nonzero `f : R[X]`, `(toNormalizedList f).length = natDegree f + 1`. -/
theorem length_toNormalizedList_of_ne_zero {R : Type*} [Semiring R] [Primcodable R]
    {f : R[X]} (hf : f ≠ 0) : (toNormalizedList f).length = natDegree f + 1 := by
  have hne : toNormalizedList f ≠ [] := mt toNormalizedList_eq_nil_iff.mp hf
  apply le_antisymm
  · by_contra! hgt
    have hidx : (toNormalizedList f).length - 1 < (toNormalizedList f).length :=
      Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one
    have hcoeff := getD_toNormalizedList f ((toNormalizedList f).length - 1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      ← List.getLast_eq_getElem hne] at hcoeff
    exact getLast_ne_zero_of_stripTrailingZeros_eq_self (stripTrailingZeros_toNormalizedList f) hne
      (hcoeff.trans (coeff_eq_zero_of_natDegree_lt (by omega)))
  · by_contra! hlt
    have hcoeff := getD_toNormalizedList f (natDegree f)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hcoeff
    exact (leadingCoeff_ne_zero.mpr hf) hcoeff.symm

/-- Express `f.degree` directly from `toNormalizedList f`. -/
theorem degree_eq_of_toNormalizedList {R : Type*} [Semiring R] [Primcodable R] (f : R[X]) :
    f.degree = match toNormalizedList f with | [] => ⊥ | _ :: s => (s.length : WithBot ℕ) := by
  by_cases hf : f = 0
  · subst hf; simp
  · cases hL : toNormalizedList f with
    | nil => exact (hf (toNormalizedList_eq_nil_iff.mp hL)).elim
    | cons _ s =>
      have hlen := length_toNormalizedList_of_ne_zero hf
      rw [hL, List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only; rw [degree_eq_natDegree hf, ← hlen]

/-- Express `natDegree f` as `(toNormalizedList f).length - 1` for every `f : R[X]`. -/
theorem natDegree_eq_length_pred_toNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) : natDegree f = (toNormalizedList f).length - 1 := by
  by_cases hf : f = 0 <;> [simp [hf]; (rw [length_toNormalizedList_of_ne_zero hf]; omega)]

/-- Express `f.leadingCoeff` as the head of `(toNormalizedList f).reverse` (defaulting to `0`). -/
theorem leadingCoeff_eq_head_reverse_toNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) : f.leadingCoeff = (toNormalizedList f).reverse.getD 0 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hlen := length_toNormalizedList_of_ne_zero hf
    have hidx : natDegree f < (toNormalizedList f).length := by omega
    have hcoeff := getD_toNormalizedList f (natDegree f)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hcoeff
    have hrlen : 0 < (toNormalizedList f).reverse.length := by simp; omega
    rw [leadingCoeff, ← hcoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlen,
      Option.getD_some, List.getElem_reverse]; congr 1; omega

/-- Canonical bijection between `R[X]` and `{L : List R // stripTrailingZeros L = L}`. -/
noncomputable def equivNormalizedList {R : Type*} [Semiring R] [Primcodable R] :
    R[X] ≃ {L : List R // stripTrailingZeros L = L} :=
  ⟨fun f ↦ ⟨toNormalizedList f, stripTrailingZeros_toNormalizedList f⟩,
    fun L ↦ ofList L.val, ofList_toNormalizedList,
    fun L ↦ Subtype.ext ((toNormalizedList_ofList L.val).trans L.property)⟩

/-- Definitional unfolding of `Polynomial.equivNormalizedList`. -/
theorem equivNormalizedList_def {R : Type*} [Semiring R] [Primcodable R] :
    (equivNormalizedList : R[X] ≃ {L : List R // stripTrailingZeros L = L}) =
      ⟨fun f ↦ ⟨toNormalizedList f, stripTrailingZeros_toNormalizedList f⟩,
        fun L ↦ ofList L.val, ofList_toNormalizedList,
        fun L ↦ Subtype.ext ((toNormalizedList_ofList L.val).trans L.property)⟩ := by rfl

/-- Forward evaluation of `Polynomial.equivNormalizedList`. -/
theorem equivNormalizedList_apply {R : Type*} [Semiring R] [Primcodable R] (f : R[X]) :
    equivNormalizedList f = ⟨toNormalizedList f, stripTrailingZeros_toNormalizedList f⟩ := by rfl

/-- The underlying list of `equivNormalizedList f` is `toNormalizedList f`. -/
@[simp, grind =] theorem coe_equivNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) : ((equivNormalizedList f) : List R) = toNormalizedList f := by rfl

/-- Inverse evaluation of `Polynomial.equivNormalizedList` maps a normalized list `L` to
`ofList L.1`. -/
@[simp, grind =] theorem equivNormalizedList_symm_apply {R : Type*} [Semiring R] [Primcodable R]
    (L : {L : List R // stripTrailingZeros L = L}) :
    equivNormalizedList.symm L = ofList L.val := by rfl

/-- Trailing-zero stripping `stripTrailingZeros : List R → List R` is primitive recursive. -/
theorem primrec_stripTrailingZeros {R : Type*} [Zero R] [Primcodable R] :
    Primrec (stripTrailingZeros : List R → List R) := by
  have hempty : Primrec (List.isEmpty : List R → Bool) :=
    (Primrec.list_casesOn Primrec.id (Primrec.const true) (Primrec.const false).to₂).of_eq
      fun L ↦ by cases L <;> rfl
  have hcond : Primrec fun p : R × List R ↦ p.2.isEmpty && (encode p.1 == encode (0 : R)) :=
    Primrec.and.comp (hempty.comp Primrec.snd)
      (Primrec.beq.comp (Primrec.encode.comp Primrec.fst) (Primrec.const (encode (0 : R))))
  let stepFn : R → List R → List R := fun a s ↦
    if s.isEmpty && (encode a == encode (0 : R)) then [] else a :: s
  have hstep : Primrec fun q : List R × (R × List R) ↦ stepFn q.2.1 q.2.2 :=
    (Primrec.cond (hcond.comp Primrec.snd) (Primrec.const ([] : List R))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).of_eq fun q ↦ by
      dsimp only [stepFn]; cases q.2.2.isEmpty && (encode q.2.1 == encode (0 : R)) <;> rfl
  refine (Primrec.list_foldr Primrec.id (Primrec.const ([] : List R)) hstep.to₂).of_eq fun L ↦ ?_
  change List.foldr stepFn [] L = stripTrailingZeros L
  induction L with | nil => rfl | cons a L ih => rw [List.foldr_cons, ih, stripTrailingZeros_cons]

/-- Computability of `Polynomial.stripTrailingZeros`. -/
theorem computable_stripTrailingZeros {R : Type*} [Zero R] [Primcodable R] :
    Computable (stripTrailingZeros : List R → List R) := primrec_stripTrailingZeros.to_comp

/-- The normalized-list predicate `stripTrailingZeros L = L` is primitive recursive. -/
theorem primrecPred_stripTrailingZeros_eq_self {R : Type*} [Zero R] [Primcodable R] :
    PrimrecPred fun L : List R ↦ stripTrailingZeros L = L :=
  Primrec.eq.comp primrec_stripTrailingZeros Primrec.id

/-- Constructive decidability of normalized coefficient lists via `Encodable`. -/
instance instDecidablePredNormalizedList {R : Type*} [Zero R] [Primcodable R] :
    DecidablePred (fun L : List R ↦ stripTrailingZeros L = L) :=
  fun L ↦ @Encodable.decidableEqOfEncodable (List R) _ (stripTrailingZeros L) L

/-- Canonical `Primcodable` instance on the subtype of normalized coefficient lists. -/
instance instPrimcodableNormalizedList {R : Type*} [Zero R] [Primcodable R] :
    Primcodable {L : List R // stripTrailingZeros L = L} :=
  Primcodable.subtype primrecPred_stripTrailingZeros_eq_self

/-- Canonical `Primcodable` instance on `R[X]` induced by normalized coefficient lists. -/
noncomputable instance instPrimcodable {R : Type*} [Semiring R] [Primcodable R] :
    Primcodable R[X] :=
  Primcodable.ofEquiv {L : List R // stripTrailingZeros L = L} equivNormalizedList

/-- Encoding a polynomial agrees with encoding its normalized coefficient list. -/
@[grind =] theorem encode_eq_encode_toNormalizedList {R : Type*} [Semiring R] [Primcodable R]
    (f : R[X]) : encode f = encode (toNormalizedList f) := by rfl

/-- Extracting `toNormalizedList : R[X] → List R` is primitive recursive. -/
theorem primrec_toNormalizedList {R : Type*} [Semiring R] [Primcodable R] :
    Primrec (toNormalizedList : R[X] → List R) :=
  (Primrec.subtypeVal.comp (Primrec.of_equiv (e := equivNormalizedList))).of_eq
    coe_equivNormalizedList

/-- Extracting `toNormalizedList : R[X] → List R` is computable. -/
theorem computable_toNormalizedList {R : Type*} [Semiring R] [Primcodable R] :
    Computable (toNormalizedList : R[X] → List R) := primrec_toNormalizedList.to_comp

/-- Reconstructing `ofList : List R → R[X]` from a coefficient list is primitive recursive. -/
theorem primrec_ofList {R : Type*} [Semiring R] [Primcodable R] :
    Primrec (ofList : List R → R[X]) :=
  ((Primrec.of_equiv_symm (e := equivNormalizedList)).comp
    (Primrec.subtype_mk (h := stripTrailingZeros_idem) primrec_stripTrailingZeros)).of_eq
    ofList_stripTrailingZeros

/-- Reconstructing `ofList : List R → R[X]` is computable. -/
theorem computable_ofList {R : Type*} [Semiring R] [Primcodable R] :
    Computable (ofList : List R → R[X]) := primrec_ofList.to_comp

/-- Coefficient extraction `fun (f : R[X]) (n : ℕ) ↦ f.coeff n` is primitive recursive. -/
theorem primrec₂_coeff {R : Type*} [Semiring R] [Primcodable R] :
    Primrec₂ (fun (f : R[X]) (n : ℕ) ↦ f.coeff n) :=
  Primrec₂.mk (((Primrec.list_getD (0 : R)).comp
    (primrec_toNormalizedList.comp Primrec.fst) Primrec.snd).of_eq
    fun p ↦ getD_toNormalizedList p.1 p.2)

/-- Coefficient extraction `fun (f : R[X]) (n : ℕ) ↦ f.coeff n` is computable. -/
theorem computable₂_coeff {R : Type*} [Semiring R] [Primcodable R] :
    Computable₂ (fun (f : R[X]) (n : ℕ) ↦ f.coeff n) :=
  primrec₂_coeff.to_comp

/-- Constant polynomial embedding `Polynomial.C : R → R[X]` is primitive recursive. -/
theorem primrec_C {R : Type*} [Semiring R] [Primcodable R] :
    Primrec (Polynomial.C : R → R[X]) :=
  (primrec_ofList.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq fun _ ↦ by simp

/-- Constant polynomial embedding `Polynomial.C : R → R[X]` is computable. -/
theorem computable_C {R : Type*} [Semiring R] [Primcodable R] :
    Computable (Polynomial.C : R → R[X]) := primrec_C.to_comp

/-- Monomial construction `fun (n : ℕ) (a : R) ↦ monomial n a` is primitive recursive. -/
theorem primrec₂_monomial {R : Type*} [Semiring R] [Primcodable R] :
    Primrec₂ (fun (n : ℕ) (a : R) ↦ monomial n a) := by
  have hzeros : Primrec fun n : ℕ ↦ List.replicate n (0 : R) :=
    (Primrec.list_map Primrec.list_range (Primrec.const (0 : R)).to₂).of_eq
      fun _ ↦ by simp [List.map_const']
  refine Primrec₂.mk <| (primrec_ofList.comp
    (Primrec.list_concat.comp (hzeros.comp Primrec.fst) Primrec.snd)).of_eq fun ⟨n, a⟩ ↦ ?_
  ext k; rw [coeff_ofList, coeff_monomial, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hk : k < (List.replicate n (0 : R)).length := by simpa using hlt
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk, List.getElem_replicate]
    simp [hlt.ne']
  · rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hgt.ne]

/-- Monomial construction `fun (n : ℕ) (a : R) ↦ monomial n a` is computable. -/
theorem computable₂_monomial {R : Type*} [Semiring R] [Primcodable R] :
    Computable₂ (fun (n : ℕ) (a : R) ↦ monomial n a) :=
  primrec₂_monomial.to_comp

/-- Degree `Polynomial.degree : R[X] → WithBot ℕ` is primitive recursive. -/
theorem primrec_degree {R : Type*} [Semiring R] [Primcodable R] :
    Primrec (Polynomial.degree : R[X] → WithBot ℕ) :=
  (Primrec.list_casesOn primrec_toNormalizedList (Primrec.const (⊥ : WithBot ℕ))
    (WithBot.primrec_coe.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    fun f ↦ by rw [degree_eq_of_toNormalizedList f]; cases toNormalizedList f <;> rfl

/-- Degree `Polynomial.degree : R[X] → WithBot ℕ` is computable. -/
theorem computable_degree {R : Type*} [Semiring R] [Primcodable R] :
    Computable (Polynomial.degree : R[X] → WithBot ℕ) := primrec_degree.to_comp

/-- Totalized natural degree `natDegree : R[X] → ℕ` (sending `0` to `0`) is primitive recursive. -/
theorem primrec_natDegree {R : Type*} [Semiring R] [Primcodable R] :
    Primrec (natDegree : R[X] → ℕ) :=
  (Primrec.pred.comp (Primrec.list_length.comp primrec_toNormalizedList)).of_eq fun f ↦ by
    rw [Nat.pred_eq_sub_one, ← natDegree_eq_length_pred_toNormalizedList]

/-- Totalized natural degree `natDegree : R[X] → ℕ` is computable. -/
theorem computable_natDegree {R : Type*} [Semiring R] [Primcodable R] :
    Computable (natDegree : R[X] → ℕ) := primrec_natDegree.to_comp

/-- Leading coefficient `Polynomial.leadingCoeff : R[X] → R` (`0 ↦ 0`) is primitive recursive. -/
theorem primrec_leadingCoeff {R : Type*} [Semiring R] [Primcodable R] :
    Primrec (Polynomial.leadingCoeff : R[X] → R) :=
  (((Primrec.list_getD (0 : R)).comp Primrec.list_reverse (Primrec.const 0)).comp
    primrec_toNormalizedList).of_eq fun f ↦ (leadingCoeff_eq_head_reverse_toNormalizedList f).symm

/-- Leading coefficient `Polynomial.leadingCoeff : R[X] → R` is computable. -/
theorem computable_leadingCoeff {R : Type*} [Semiring R] [Primcodable R] :
    Computable (Polynomial.leadingCoeff : R[X] → R) := primrec_leadingCoeff.to_comp

end Encoding

/-! ### Effective arithmetic, evaluation, composition, and formal differentiation -/

section Arithmetic

private lemma getD_map_toNormalizedList {R S : Type*} [Semiring R] [Primcodable R] [Zero S]
    {h : R → S} (h0 : h 0 = 0) (f : R[X]) (n : ℕ) :
    ((toNormalizedList f).map h).getD n 0 = h (f.coeff n) := by
  rw [← getD_toNormalizedList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (toNormalizedList f)[n]? <;> simp [h0]

/-- Mapping coefficients along any computable semiring homomorphism `φ : R →+* S` is computable. -/
theorem computable_map {R S : Type*} [Semiring R] [Primcodable R] [Semiring S] [Primcodable S]
    {φ : R →+* S} (hφ : Computable φ) : Computable (Polynomial.map φ) := by
  refine (computable_ofList.comp (Computable.list_map computable_toNormalizedList
    (hφ.comp Computable.snd).to₂)).of_eq fun f ↦ ?_
  ext n; rw [coeff_ofList, getD_map_toNormalizedList φ.map_zero, coeff_map]

private lemma computable₂_polyAdd {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] : Computable₂ ((· + ·) : R[X] → R[X] → R[X]) := by
  have hlenF := Primrec.list_length.to_comp.comp
    (computable_toNormalizedList.comp (Computable.fst (α := R[X]) (β := R[X])))
  have hlenG := Primrec.list_length.to_comp.comp
    (computable_toNormalizedList.comp (Computable.snd (α := R[X]) (β := R[X])))
  have hrange := Primrec.list_range.to_comp.comp (Primrec.nat_max.to_comp.comp hlenF hlenG)
  have hcoeff : Computable₂ fun (p : R[X] × R[X]) (i : ℕ) ↦ p.1.coeff i + p.2.coeff i :=
    Computable.to₂ <|
      (computable₂_coeff.comp (Computable.fst.comp Computable.fst) Computable.snd).add
        (computable₂_coeff.comp (Computable.snd.comp Computable.fst) Computable.snd)
  refine Computable₂.mk <|
    (computable_ofList.comp (Computable.list_map hrange hcoeff)).of_eq fun ⟨f, g⟩ ↦ ?_
  ext n; let fn : ℕ → R := fun i ↦ f.coeff i + g.coeff i
  change (ofList ((List.range (max (toNormalizedList f).length (toNormalizedList g).length)).map
    fn)).coeff n = (f + g).coeff n
  rw [coeff_ofList, coeff_add, List.getD_eq_getElem?_getD]
  by_cases hn : n < max (toNormalizedList f).length (toNormalizedList g).length
  · rw [List.getElem?_eq_getElem (by simpa using hn)]; simp [fn]
  · have hle := not_lt.mp hn
    rw [List.getElem?_eq_none (by simpa using hle), Option.getD_none, ← getD_toNormalizedList f,
      ← getD_toNormalizedList g, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none ((le_max_left _ _).trans hle),
      List.getElem?_eq_none ((le_max_right _ _).trans hle)]; simp

private lemma computable₂_polyMul {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] : Computable₂ ((· * ·) : R[X] → R[X] → R[X]) := by
  have hXg : Computable fun g : R[X] ↦ X * g :=
    (primrec_ofList.comp (Primrec.list_cons.comp (Primrec.const (0 : R))
      primrec_toNormalizedList)).to_comp.of_eq fun g ↦ by
      rw [ofList_cons, C_0, zero_add, ofList_toNormalizedList]
  have hCg : Computable₂ fun (a : R) (g : R[X]) ↦ C a * g := by
    refine Computable₂.mk <| (computable_ofList.comp (Computable.list_map
      (computable_toNormalizedList.comp Computable.snd)
      ((Computable.fst.comp Computable.fst).mul Computable.snd).to₂)).of_eq fun ⟨a, g⟩ ↦ ?_
    ext n; rw [coeff_ofList, getD_map_toNormalizedList (h := (a * ·)) (mul_zero a), coeff_C_mul]
  have hshift : Computable₂ fun (k : ℕ) (h : R[X]) ↦ X ^ k * h :=
    Computable₂.mk <| (Computable.nat_rec (α := ℕ × R[X]) Computable.fst Computable.snd
      (hXg.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun ⟨k, h⟩ ↦ by
      induction k with | zero => simp | succ k ih => change X * _ = _; rw [ih, pow_succ', mul_assoc]
  have hrange : Computable fun p : R[X] × R[X] ↦ List.range (toNormalizedList p.1).length :=
    Primrec.list_range.to_comp.comp
      (Primrec.list_length.to_comp.comp (computable_toNormalizedList.comp Computable.fst))
  have hterm : Computable₂ fun (p : R[X] × R[X]) (i : ℕ) ↦ X ^ i * (C (p.1.coeff i) * p.2) :=
    Computable.to₂ <| hshift.comp Computable.snd
      (hCg.comp (computable₂_coeff.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.snd.comp Computable.fst))
  refine Computable₂.mk <| ((Computable.list_foldr computable₂_polyAdd 0).comp
    (Computable.list_map hrange hterm)).of_eq fun ⟨f, g⟩ ↦ ?_
  have hfold : ∀ L : List R[X], L.foldr (· + ·) 0 = L.sum := fun L ↦ by
    induction L with | nil => rfl | cons a s ih => simp [ih]
  rw [hfold]
  change ((List.range (toNormalizedList f).length).map
    (fun i ↦ X ^ i * (C (f.coeff i) * g))).sum = f * g
  rw [list_sum_map_range]
  by_cases hf : f = 0
  · subst hf; simp
  · rw [length_toNormalizedList_of_ne_zero hf]
    conv_rhs => rw [as_sum_range_C_mul_X_pow f, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, ((commute_X (C (f.coeff i))).pow_left i).eq]

/-- The univariate polynomial semiring `R[X]` over any computable semiring `R` is computable. -/
instance instIsComputableSemiring {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] : IsComputableSemiring R[X] :=
  isComputableSemiring_iff.mpr ⟨computable₂_polyAdd, computable₂_polyMul⟩

/-- Scalar multiplication `R → R[X] → R[X]` over a computable semiring `R` is computable. -/
instance instIsComputableSMul {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] : IsComputableSMul R R[X] where
  computable_smul := Computable₂.mk <|
    (((computable_C.comp Computable.fst).mul Computable.snd)).of_eq fun p ↦ (smul_eq_C_mul p.1).symm

/-- `R[X]` is a computable left `R`-module over any computable semiring `R`. -/
instance instIsComputableModule {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] : IsComputableModule R R[X] :=
  isComputableModule_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- `R[X]` is a computable additive group over any computable ring `R`. -/
instance instIsComputableAddGroup {R : Type*} [Ring R] [Primcodable R]
    [IsComputableRing R] : IsComputableAddGroup R[X] := by
  refine isComputableAddGroup_iff.mpr ⟨computable₂_add, (computable_ofList.comp
    (Computable.list_map computable_toNormalizedList (Computable.snd.neg).to₂)).of_eq fun f ↦ ?_⟩
  ext n; rw [coeff_ofList, getD_map_toNormalizedList (h := Neg.neg) neg_zero, coeff_neg]

/-- `R[X]` is a computable ring over any computable ring `R`. -/
instance instIsComputableRing {R : Type*} [Ring R] [Primcodable R]
    [IsComputableRing R] : IsComputableRing R[X] :=
  isComputableRing_iff.mpr ⟨computable₂_add, computable_neg, computable₂_mul⟩

/-- Right power evaluation `Polynomial.eval : R → R[X] → R` is computable. -/
theorem computable₂_eval {R : Type*} [Semiring R] [Primcodable R] [IsComputableSemiring R] :
    Computable₂ (Polynomial.eval : R → R[X] → R) := by
  have hrange : Computable fun p : R × R[X] ↦ List.range (natDegree p.2 + 1) :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
      (computable_natDegree.comp Computable.snd))
  have hterm : Computable₂ fun (p : R × R[X]) (i : ℕ) ↦ p.2.coeff i * p.1 ^ i :=
    Computable.to₂ <| (computable₂_coeff.comp (Computable.snd.comp Computable.fst)
      Computable.snd).mul ((Computable.fst.comp Computable.fst).pow Computable.snd)
  refine Computable₂.mk <|
    (Computable.list_sum (Computable.list_map hrange hterm)).of_eq fun ⟨a, f⟩ ↦ ?_
  change ((List.range (natDegree f + 1)).map (fun i ↦ f.coeff i * a ^ i)).sum = f.eval a
  rw [list_sum_map_range, eval_eq_sum_range]

/-- Polynomial composition `Polynomial.comp : R[X] → R[X] → R[X]` is computable. -/
theorem computable₂_comp {R : Type*} [Semiring R] [Primcodable R] [IsComputableSemiring R] :
    Computable₂ (Polynomial.comp : R[X] → R[X] → R[X]) := by
  have hrange : Computable fun p : R[X] × R[X] ↦ List.range (natDegree p.1 + 1) :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
      (computable_natDegree.comp Computable.fst))
  have hterm : Computable₂ fun (p : R[X] × R[X]) (i : ℕ) ↦ C (p.1.coeff i) * p.2 ^ i :=
    Computable.to₂ <| (computable_C.comp (computable₂_coeff.comp
      (Computable.fst.comp Computable.fst) Computable.snd)).mul
      ((Computable.snd.comp Computable.fst).pow Computable.snd)
  refine Computable₂.mk <|
    (Computable.list_sum (Computable.list_map hrange hterm)).of_eq fun ⟨f, g⟩ ↦ ?_
  change ((List.range (natDegree f + 1)).map (fun i ↦ C (f.coeff i) * g ^ i)).sum = f.comp g
  rw [list_sum_map_range, comp, eval₂_eq_sum_range]

/-- Formal differentiation `fun f : R[X] ↦ derivative f` is computable. -/
theorem computable_derivative {R : Type*} [Semiring R] [Primcodable R]
    [IsComputableSemiring R] : Computable (fun f : R[X] ↦ derivative f) := by
  have hterm : Computable₂ fun (f : R[X]) (i : ℕ) ↦ f.coeff (i + 1) * ((i + 1 : ℕ) : R) :=
    Computable.to₂ <|
      (computable₂_coeff.comp Computable.fst (Computable.succ.comp Computable.snd)).mul
        (Computable.natCast (Computable.succ.comp Computable.snd))
  refine (computable_ofList.comp (Computable.list_map
    (Primrec.list_range.to_comp.comp computable_natDegree) hterm)).of_eq fun f ↦ ?_
  ext n; let fn : ℕ → R := fun i ↦ f.coeff (i + 1) * ((i + 1 : ℕ) : R)
  change (ofList ((List.range (natDegree f)).map fn)).coeff n = (derivative f).coeff n
  rw [coeff_ofList, coeff_derivative, List.getD_eq_getElem?_getD]
  by_cases hn : n < natDegree f
  · rw [List.getElem?_eq_getElem (by simpa using hn)]; simp [fn]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hn), Option.getD_none,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (not_lt.mp hn)), zero_mul]

end Arithmetic

/-! ### Computable Euclidean division and normalized monic `gcd` over computable fields -/

section FieldDivision

private lemma primrecPred_withBot_lt :
    PrimrecPred fun uv : WithBot ℕ × WithBot ℕ ↦ uv.1 < uv.2 := by
  let optLt : Option ℕ × Option ℕ → Bool := fun pq ↦
    Option.casesOn pq.1 pq.2.isSome fun a ↦ Option.casesOn pq.2 false fun b ↦ decide (a < b)
  have hopt : Primrec optLt := Primrec.option_casesOn Primrec.fst
    (Primrec.option_isSome.comp Primrec.snd)
    (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
      ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide).to₂).to₂
  have hpair := ((Primrec.of_equiv (e := WithBot.equivOption ℕ)).comp Primrec.fst).pair
    ((Primrec.of_equiv (e := WithBot.equivOption ℕ)).comp Primrec.snd)
  refine (Primrec.eq.comp (hopt.comp hpair) (Primrec.const true)).of_eq fun ⟨u, v⟩ ↦ ?_
  induction u using WithBot.recBotCoe <;> induction v using WithBot.recBotCoe <;> simp [optLt]

/-- Over any computable field `K`, totalized Euclidean quotient `(· / ·)` and remainder `(· % ·)`
(`f / 0 = 0`, `f % 0 = f`) are computable. -/
theorem computable₂_div_and_mod {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    Computable₂ ((· / ·) : K[X] → K[X] → K[X]) ∧
      Computable₂ ((· % ·) : K[X] → K[X] → K[X]) := by
  let f₀ : (K[X] × K[X]) × (K[X] × K[X]) → K[X] := fun x ↦ x.1.1
  let g₀ : (K[X] × K[X]) × (K[X] × K[X]) → K[X] := fun x ↦ x.1.2
  let q₀ : (K[X] × K[X]) × (K[X] × K[X]) → K[X] := fun x ↦ x.2.1
  let r₀ : (K[X] × K[X]) × (K[X] × K[X]) → K[X] := fun x ↦ x.2.2
  have hf : Computable f₀ := Computable.fst.comp Computable.fst
  have hg : Computable g₀ := Computable.snd.comp Computable.fst
  have hq : Computable q₀ := Computable.fst.comp Computable.snd
  have hr : Computable r₀ := Computable.snd.comp Computable.snd
  have hg0 := hg.computablePred_eq (Computable.const 0)
  have hlt := ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ ((computable_degree.comp hr).pair (computable_degree.comp hg)))
    primrecPred_withBot_lt.computablePred
  have hrel := (PaperLib.ComputablePred.or
    (hg0.and ((hq.computablePred_eq (Computable.const 0)).and (hr.computablePred_eq hf)))
    (hg0.not.and ((((hg.mul hq).add hr).computablePred_eq hf).and hlt))).to_re
  have htot : Computable fun fg : K[X] × K[X] ↦ (fg.1 / fg.2, fg.1 % fg.2) := by
    rw [PaperLib.computable_iff_rePred_graph]
    refine hrel.of_eq fun ⟨⟨f, g⟩, ⟨q, r⟩⟩ ↦ ⟨?_, fun h ↦ ?_⟩
    · dsimp only [f₀, g₀, q₀, r₀]; rintro (⟨rfl, rfl, rfl⟩ | ⟨hg', hqr, hlt'⟩)
      · simp
      · have hdm := EuclideanDomain.div_add_mod f g
        have hqe : q = f / g := by
          by_contra hne
          have hsub : g * (q - f / g) = f % g - r := by
            calc g * (q - f / g) = (g * q + r) - (g * (f / g) + f % g) + (f % g - r) := by ring
              _ = f % g - r := by rw [hqr, hdm]; ring
          exact not_lt_of_ge (degree_le_mul_left g (sub_ne_zero.mpr hne))
            (hsub ▸ lt_of_le_of_lt (degree_sub_le _ _) (max_lt (EuclideanDomain.mod_lt f hg') hlt'))
        subst hqe
        have hre : r = f % g := by
          calc r = (g * (f / g) + r) - g * (f / g) := by ring
            _ = (g * (f / g) + f % g) - g * (f / g) := by rw [hqr, hdm]
            _ = f % g := by ring
        subst hre; rfl
    · dsimp only [f₀, g₀, q₀, r₀] at h ⊢; injection h with h1 h2; subst h1; subst h2
      by_cases hg' : g = 0
      · exact Or.inl ⟨hg', by simp [hg'], by simp [hg']⟩
      · exact Or.inr ⟨hg', EuclideanDomain.div_add_mod f g, EuclideanDomain.mod_lt f hg'⟩
  exact ⟨(Computable.fst.comp htot).to₂, (Computable.snd.comp htot).to₂⟩

/-- Euclidean quotient `(· / ·) : K[X] → K[X] → K[X]` is computable over any computable field. -/
theorem computable₂_div {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    Computable₂ ((· / ·) : K[X] → K[X] → K[X]) := computable₂_div_and_mod.1

/-- Euclidean remainder `(· % ·) : K[X] → K[X] → K[X]` is computable over any computable field. -/
theorem computable₂_mod {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    Computable₂ ((· % ·) : K[X] → K[X] → K[X]) := computable₂_div_and_mod.2

/-- Polynomial divisibility `p.1 ∣ p.2` is a computable relation on `K[X] × K[X]`. -/
theorem computablePred_dvd {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    ComputablePred fun p : K[X] × K[X] ↦ p.1 ∣ p.2 :=
  ((computable₂_mod.comp Computable.snd Computable.fst).computablePred_eq
    (Computable.const 0)).of_eq fun p ↦ @EuclideanDomain.mod_eq_zero _ _ p.2 p.1

/-- Normalized monic greatest common divisor `monicGcd f g` in `K[X]`: `0` on `(0, 0)`, and
otherwise the unique monic generator of `(f, g)`. -/
noncomputable def monicGcd {K : Type*} [Field K] (f g : K[X]) : K[X] := by
  classical exact normalize (EuclideanDomain.gcd f g)

/-- Unique characterizing dichotomy of `Polynomial.monicGcd`. -/
theorem monicGcd_def {K : Type*} [Field K] (f g : K[X]) :
    (f = 0 ∧ g = 0 ∧ monicGcd f g = 0) ∨
      ((f ≠ 0 ∨ g ≠ 0) ∧ (monicGcd f g).Monic ∧ monicGcd f g ∣ f ∧ monicGcd f g ∣ g ∧
        ∀ h : K[X], h ∣ f → h ∣ g → h ∣ monicGcd f g) := by
  classical
  by_cases hfg : f = 0 ∧ g = 0
  · rcases hfg with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, by simp [monicGcd]⟩
  · refine Or.inr ⟨by tauto, monic_normalize (by rwa [Ne, EuclideanDomain.gcd_eq_zero_iff]),
      normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f g),
      normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f g), fun h hf hg ↦ ?_⟩
    exact normalize_dvd_iff.mp
      (by simpa [monicGcd] using normalize_dvd_iff.mpr (EuclideanDomain.dvd_gcd hf hg))

/-- The normalized monic greatest common divisor of `0` and `0` is `0`. -/
@[simp, grind =] theorem monicGcd_zero_zero {K : Type*} [Field K] :
    monicGcd (0 : K[X]) 0 = 0 := by classical simp [monicGcd]

/-- Whenever `f ≠ 0 ∨ g ≠ 0`, `monicGcd f g` is monic. -/
theorem monic_monicGcd {K : Type*} [Field K] {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    (monicGcd f g).Monic := by
  rcases monicGcd_def f g with ⟨rfl, rfl, _⟩ | ⟨_, hm, _⟩
  · exact h.elim (fun hf ↦ (hf rfl).elim) fun hg ↦ (hg rfl).elim
  · exact hm

/-- `monicGcd f g` vanishes iff both `f` and `g` are zero. -/
@[simp, grind =] theorem monicGcd_eq_zero_iff {K : Type*} [Field K] {f g : K[X]} :
    monicGcd f g = 0 ↔ f = 0 ∧ g = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  by_contra hne
  exact (monic_monicGcd (by tauto : f ≠ 0 ∨ g ≠ 0)).ne_zero h0

/-- `monicGcd f g` divides its left argument `f`. -/
theorem monicGcd_dvd_left {K : Type*} [Field K] (f g : K[X]) : monicGcd f g ∣ f := by
  rcases monicGcd_def f g with ⟨rfl, _, hd⟩ | ⟨_, _, hdf, _⟩ <;> [simp [hd]; exact hdf]

/-- `monicGcd f g` divides its right argument `g`. -/
theorem monicGcd_dvd_right {K : Type*} [Field K] (f g : K[X]) : monicGcd f g ∣ g := by
  rcases monicGcd_def f g with ⟨_, rfl, hd⟩ | ⟨_, _, _, hdg, _⟩ <;> [simp [hd]; exact hdg]

/-- Every common divisor of `f` and `g` divides `monicGcd f g`. -/
theorem dvd_monicGcd {K : Type*} [Field K] {h f g : K[X]} (hf : h ∣ f) (hg : h ∣ g) :
    h ∣ monicGcd f g := by
  rcases monicGcd_def f g with ⟨rfl, rfl, hd⟩ | ⟨_, _, _, _, hmax⟩ <;>
    [simp [hd]; exact hmax h hf hg]

/-- Divisibility into `monicGcd f g` is equivalent to common divisibility of `f` and `g`. -/
@[simp, grind =] theorem dvd_monicGcd_iff {K : Type*} [Field K] {h f g : K[X]} :
    h ∣ monicGcd f g ↔ h ∣ f ∧ h ∣ g :=
  ⟨fun hd ↦ ⟨hd.trans (monicGcd_dvd_left f g), hd.trans (monicGcd_dvd_right f g)⟩,
    fun ⟨hf, hg⟩ ↦ dvd_monicGcd hf hg⟩

/-- Symmetry of `Polynomial.monicGcd`. -/
theorem monicGcd_comm {K : Type*} [Field K] (f g : K[X]) : monicGcd f g = monicGcd g f := by
  by_cases hfg : f = 0 ∧ g = 0
  · simp [hfg.1, hfg.2]
  · exact eq_of_monic_of_associated (monic_monicGcd (by tauto)) (monic_monicGcd (by tauto))
      (associated_of_dvd_dvd (dvd_monicGcd (monicGcd_dvd_right f g) (monicGcd_dvd_left f g))
        (dvd_monicGcd (monicGcd_dvd_right g f) (monicGcd_dvd_left g f)))

/-- Over any computable field `K`, `monicGcd : K[X] → K[X] → K[X]` is computable. -/
theorem computable₂_monicGcd {K : Type*} [Field K] [Primcodable K] [IsComputableRing K] :
    Computable₂ (monicGcd : K[X] → K[X] → K[X]) := by
  classical
  let fc : (((K[X] × K[X]) × K[X]) × (K[X] × K[X])) → K[X] := fun x ↦ x.1.1.1
  let gc : (((K[X] × K[X]) × K[X]) × (K[X] × K[X])) → K[X] := fun x ↦ x.1.1.2
  let dc : (((K[X] × K[X]) × K[X]) × (K[X] × K[X])) → K[X] := fun x ↦ x.1.2
  have hfc : Computable fc := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hgc : Computable gc := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hdc : Computable dc := Computable.snd.comp Computable.fst
  have hf0 := hfc.computablePred_eq (Computable.const 0)
  have hg0 := hgc.computablePred_eq (Computable.const 0)
  have hbez := ((((Computable.fst.comp Computable.snd).mul hfc).add
    ((Computable.snd.comp Computable.snd).mul hgc))).computablePred_eq hdc
  have hdvd_f := ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ (hdc.pair hfc)) computablePred_dvd
  have hdvd_g := ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ (hdc.pair hgc)) computablePred_dvd
  have hbody := PaperLib.ComputablePred.or
    (hf0.and (hg0.and (hdc.computablePred_eq (Computable.const 0))))
    ((PaperLib.ComputablePred.or hf0.not hg0.not).and
      (((computable_leadingCoeff.comp hdc).computablePred_eq
        (Computable.const 1)).and (hdvd_f.and (hdvd_g.and hbez))))
  have htot : Computable fun fg : K[X] × K[X] ↦ monicGcd fg.1 fg.2 := by
    rw [PaperLib.computable_iff_rePred_graph]
    refine (PaperLib.REPred.exists_primcodable hbody.to_re).of_eq fun ⟨⟨f, g⟩, d⟩ ↦
      ⟨?_, fun hd_eq ↦ ?_⟩
    · dsimp only [fc, gc, dc]; rintro ⟨⟨u, v⟩, ⟨rfl, rfl, rfl⟩ | ⟨hor, hmon, hdf', hdg', huv⟩⟩
      · simp
      · have hm_dvd : monicGcd f g ∣ d := huv ▸ dvd_add
          (dvd_mul_of_dvd_right (monicGcd_dvd_left f g) u)
          (dvd_mul_of_dvd_right (monicGcd_dvd_right f g) v)
        exact (eq_of_monic_of_associated hmon (monic_monicGcd hor)
          (associated_of_dvd_dvd (dvd_monicGcd hdf' hdg') hm_dvd)).symm
    · dsimp only [fc, gc, dc] at hd_eq ⊢; subst hd_eq
      by_cases hfg : f = 0 ∧ g = 0
      · rcases hfg with ⟨rfl, rfl⟩; exact ⟨(0, 0), Or.inl ⟨rfl, rfl, by simp⟩⟩
      · have hor : f ≠ 0 ∨ g ≠ 0 := by tauto
        let c := (normUnit (EuclideanDomain.gcd f g) : K[X])
        refine ⟨(EuclideanDomain.gcdA f g * c, EuclideanDomain.gcdB f g * c),
          Or.inr ⟨hor, monic_monicGcd hor, monicGcd_dvd_left f g, monicGcd_dvd_right f g, ?_⟩⟩
        calc EuclideanDomain.gcdA f g * c * f + EuclideanDomain.gcdB f g * c * g
            = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * c := by ring
          _ = EuclideanDomain.gcd f g * c := by rw [← EuclideanDomain.gcd_eq_gcd_ab f g]
          _ = monicGcd f g := by simp [monicGcd, normalize_apply, c]
  exact htot.to₂

end FieldDivision

end Polynomial

end
