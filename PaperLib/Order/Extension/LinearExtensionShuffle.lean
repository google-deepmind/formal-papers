module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Sigma

/-!
# Ordinal Sums, Unique-Extremum Removal, and Multinomial Shuffle Formulas for Linear Extensions

This module develops the enumerative behavior of `Order.linearExtensionCount` under ordinal
(lexicographic) sums, removal of least or greatest elements, and binary or indexed disjoint unions
of finite posets:
1. **Ordinal sums and unique-extremum removal**: subtype order isomorphism for punctured
   lexicographic sums (`OrderIso.lexSumSubtypeNeInrOrderIso`), multiplicativity of linear extension
   counts under ordinal sums (`Order.linearExtensionCount_lexSum`), canonical lexicographic-sum
   decompositions at a minimum or maximum element (`OrderIso.orderIsoUnitLexSumSubtypeNe`,
   `OrderIso.orderIsoLexSumUnitSubtypeNe`), and invariance of $e(P)$ under deleting a least or
   greatest element (`Order.linearExtensionCount_subtype_ne_of_forall_le`,
   `Order.linearExtensionCount_subtype_ne_bot`,
   `Order.linearExtensionCount_subtype_ne_of_forall_ge`,
   `Order.linearExtensionCount_subtype_ne_top`).
2. **Binary and multinomial shuffle formulas for disjoint unions**: subtype and empty-summand order
   isomorphisms on `P₁ ⊕ P₂` (`OrderIso.sumEmptyLeftOrderIso`, `OrderIso.sumEmptyRightOrderIso`,
   `OrderIso.sumSubtypeNeInlOrderIso`, `OrderIso.sumSubtypeNeInrOrderIso`), the binomial shuffle
   formula (`Order.linearExtensionCount_sum`), `Finset`-indexed sigma-poset decomposition
   (`OrderIso.sigmaConsOrderIso`), and the multinomial shuffle formula across `Finset`-indexed
   (`Order.linearExtensionCount_sigma_finset`) and `Fintype`-indexed families in multinomial,
   factorial-cleared, divisibility, exact `ℕ`-division, and `ℚ`-division forms
   (`Order.linearExtensionCount_sigma_eq_multinomial_mul_prod`,
   `Order.prod_factorial_mul_linearExtensionCount_sigma`,
   `Order.prod_factorial_dvd_factorial_sum_mul_prod`,
   `Order.linearExtensionCount_sigma_eq_factorial_div_mul_prod`,
   `Order.cast_linearExtensionCount_sigma`).

## Main declarations

- `Order.linearExtensionCount_lexSum`: product formula
  $e(P \oplus_{\mathrm{lex}} Q) = e(P) \cdot e(Q)$ for finite posets.
- `Order.linearExtensionCount_subtype_ne_of_forall_le`,
  `Order.linearExtensionCount_subtype_ne_bot`,
  `Order.linearExtensionCount_subtype_ne_of_forall_ge`,
  `Order.linearExtensionCount_subtype_ne_top`: invariance of $e(P)$ upon removing a least or
  greatest element.
- `Order.linearExtensionCount_sum`: binary disjoint-union shuffle formula
  $e(P_1 \oplus P_2) = \binom{|P_1| + |P_2|}{|P_1|} e(P_1) e(P_2)$.
- `Order.linearExtensionCount_sigma_finset`,
  `Order.linearExtensionCount_sigma_eq_multinomial_mul_prod`,
  `Order.prod_factorial_mul_linearExtensionCount_sigma`,
  `Order.prod_factorial_dvd_factorial_sum_mul_prod`,
  `Order.linearExtensionCount_sigma_eq_factorial_div_mul_prod`,
  `Order.cast_linearExtensionCount_sigma`: indexed disjoint-union multinomial shuffle formulas.
-/

@[expose] public section

namespace Order

section OrdinalSumAndExtremumRemoval

/-- The lexicographic order synonym `Lex` on $\alpha$ is finite whenever $\alpha$ is finite. -/
instance _root_.Lex.instFinite {α : Type*} [Finite α] : Finite (Lex α) :=
  Finite.of_equiv α toLex

/-- For $u \in Q$, removing $\mathrm{toLex}(\mathrm{inr}\, u)$ from the ordinal sum
$P \oplus_{\mathrm{lex}} Q$ yields a preorder canonically order-isomorphic to
$P \oplus_{\mathrm{lex}} \{y : Q \mid y \ne u\}$. -/
def _root_.OrderIso.lexSumSubtypeNeInrOrderIso (P : Type*) {Q : Type*} [Preorder P] [Preorder Q]
    (u : Q) :
    {x : P ⊕ₗ Q // x ≠ toLex (Sum.inr u)} ≃o P ⊕ₗ {y : Q // y ≠ u} where
  toFun x :=
    match hs : ofLex x.val with
    | Sum.inl p => toLex (Sum.inl p)
    | Sum.inr q =>
      toLex (Sum.inr ⟨q, fun hqu ↦ x.property (by rw [← toLex_ofLex x.val, hs, hqu])⟩)
  invFun y :=
    match ofLex y with
    | Sum.inl p => ⟨toLex (Sum.inl p), by simp⟩
    | Sum.inr q => ⟨toLex (Sum.inr q.val), by simp [q.property]⟩
  left_inv := fun ⟨x, _⟩ ↦ by obtain ⟨_ | _, rfl⟩ := toLex.surjective x <;> rfl
  right_inv y := by obtain ⟨_ | ⟨_, _⟩, rfl⟩ := toLex.surjective y <;> rfl
  map_rel_iff' := by
    rintro ⟨x₁, _⟩ ⟨x₂, _⟩
    obtain ⟨_ | _, rfl⟩ := toLex.surjective x₁ <;>
      obtain ⟨_ | _, rfl⟩ := toLex.surjective x₂ <;> simp

@[simp, grind =]
lemma _root_.OrderIso.lexSumSubtypeNeInrOrderIso_apply_inl (P : Type*) {Q : Type*} [Preorder P]
    [Preorder Q] (u : Q) (p : P) (hp : (toLex (Sum.inl p) : P ⊕ₗ Q) ≠ toLex (Sum.inr u)) :
    OrderIso.lexSumSubtypeNeInrOrderIso P u ⟨toLex (Sum.inl p), hp⟩ = toLex (Sum.inl p) := rfl

@[simp, grind =]
lemma _root_.OrderIso.lexSumSubtypeNeInrOrderIso_apply_inr (P : Type*) {Q : Type*} [Preorder P]
    [Preorder Q] (u q : Q) (hq : (toLex (Sum.inr q) : P ⊕ₗ Q) ≠ toLex (Sum.inr u)) :
    OrderIso.lexSumSubtypeNeInrOrderIso P u ⟨toLex (Sum.inr q), hq⟩ =
      toLex (Sum.inr ⟨q, fun hqu ↦ hq (congr_arg (toLex ∘ Sum.inr) hqu)⟩) := rfl

@[simp, grind =]
lemma _root_.OrderIso.lexSumSubtypeNeInrOrderIso_symm_apply_inl (P : Type*) {Q : Type*}
    [Preorder P] [Preorder Q] (u : Q) (p : P) :
    ((OrderIso.lexSumSubtypeNeInrOrderIso P u).symm (toLex (Sum.inl p))).val =
      toLex (Sum.inl p) := rfl

@[simp, grind =]
lemma _root_.OrderIso.lexSumSubtypeNeInrOrderIso_symm_apply_inr (P : Type*) {Q : Type*}
    [Preorder P] [Preorder Q] (u : Q) (q : {y : Q // y ≠ u}) :
    ((OrderIso.lexSumSubtypeNeInrOrderIso P u).symm (toLex (Sum.inr q))).val =
      toLex (Sum.inr q.val) := rfl

/-- When $Q$ is nonempty, the maximal elements of $P \oplus_{\mathrm{lex}} Q$ are precisely the
right injections of maximal elements of $Q$. -/
@[simp]
lemma isMax_lexSum_iff {P Q : Type*} [Preorder P] [Preorder Q] [Nonempty Q] (x : P ⊕ₗ Q) :
    IsMax x ↔ ∃ u : Q, IsMax u ∧ x = toLex (Sum.inr u) := by
  obtain ⟨p | q, rfl⟩ := toLex.surjective x
  · refine ⟨fun hp ↦ ?_, fun ⟨_, _, h⟩ ↦ (Sum.inl_ne_inr (ofLex.injective h)).elim⟩
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    exact (Sum.lex_inr_inl (hp (Sum.Lex.sep p q₀))).elim
  · refine ⟨fun hq ↦ ⟨q, fun q' hqq' ↦ Sum.Lex.inr_le_inr_iff.mp (hq (Sum.Lex.inr hqq')), rfl⟩,
      ?_⟩
    rintro ⟨u, hu, heq⟩ y hy
    rcases Sum.inr.inj (ofLex.injective heq) with rfl
    obtain ⟨p | q', rfl⟩ := toLex.surjective y
    · exact (Sum.lex_inr_inl hy).elim
    · exact Sum.Lex.inr (hu (Sum.Lex.inr_le_inr_iff.mp hy))

/-- For any two finite posets $P$ and $Q$, the number of linear extensions of their ordinal sum
$P \oplus_{\mathrm{lex}} Q$ equals $e(P) \cdot e(Q)$. -/
@[simp]
theorem linearExtensionCount_lexSum (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] :
    linearExtensionCount (P ⊕ₗ Q) = linearExtensionCount P * linearExtensionCount Q := by
  revert Q
  intro Q _ _
  generalize hn : Nat.card Q = n
  induction n using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    by_cases hQ : Nonempty Q
    · have : Nonempty (P ⊕ₗ Q) := ⟨toLex (Sum.inr hQ.some)⟩
      rw [linearExtensionCount_eq_sum_isMax (P ⊕ₗ Q),
        linearExtensionCount_eq_sum_isMax Q, Finset.mul_sum]
      refine (Finset.sum_bij (fun u _ ↦ toLex (Sum.inr u)) ?_ ?_ ?_ ?_).symm
      · intro u hu
        exact (Set.Finite.mem_toFinset _).mpr
          ((isMax_lexSum_iff (toLex (Sum.inr u))).mpr ⟨u, (Set.Finite.mem_toFinset _).mp hu, rfl⟩)
      · intro u₁ _ u₂ _ h
        exact Sum.inr.inj (ofLex.injective h)
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := (isMax_lexSum_iff x).mp ((Set.Finite.mem_toFinset _).mp hx)
        exact ⟨u, (Set.Finite.mem_toFinset _).mpr hu, rfl⟩
      · intro u _
        rw [(OrderIso.lexSumSubtypeNeInrOrderIso P u).linearExtensionCount_eq]
        exact (ih (Nat.card {y : Q // y ≠ u})
          (by rw [natCard_subtype_ne, ← hn]; exact Nat.sub_lt Nat.card_pos zero_lt_one)
          {y : Q // y ≠ u} rfl).symm
    · have : IsEmpty Q := not_nonempty_iff.mp hQ
      rw [(OrderIso.sumLexEmpty : P ⊕ₗ Q ≃o P).linearExtensionCount_eq,
        linearExtensionCount_of_isEmpty Q, mul_one]

/-- When $r \in P$ satisfies $r \le x$ for all $x \in P$ in a partial order $P$, $P$ is
canonically order-isomorphic to $\mathrm{Unit} \oplus_{\mathrm{lex}} \{x : P \mid x \ne r\}$. -/
noncomputable def _root_.OrderIso.orderIsoUnitLexSumSubtypeNe {P : Type*} [PartialOrder P]
    {r : P} (hr : ∀ x : P, r ≤ x) :
    P ≃o Unit ⊕ₗ {x : P // x ≠ r} where
  toFun x := by
    classical
    exact if h : x = r then toLex (Sum.inl ()) else toLex (Sum.inr ⟨x, h⟩)
  invFun s := Sum.rec (fun _ ↦ r) Subtype.val (ofLex s)
  left_inv x := by classical by_cases h : x = r <;> simp [h]
  right_inv s := by
    classical
    obtain ⟨⟨⟩ | ⟨x, hx⟩, rfl⟩ := toLex.surjective s
    · simp
    · simp [hx]
  map_rel_iff' := by
    classical
    intro x y
    simp only [Equiv.coe_fn_mk]
    split_ifs with hx hy hy
    · rw [hx, hy]; simp
    · rw [hx]; simp [hr y]
    · rw [hy]
      have h1 : ¬ (toLex (Sum.inr ⟨x, hx⟩) : Unit ⊕ₗ {z : P // z ≠ r}) ≤ toLex (Sum.inl ()) :=
        Sum.lex_inr_inl
      rw [iff_of_false h1]
      exact fun hxr ↦ hx (le_antisymm hxr (hr x))
    · exact Sum.Lex.inr_le_inr_iff

@[simp, grind =]
lemma _root_.OrderIso.orderIsoUnitLexSumSubtypeNe_apply_self {P : Type*} [PartialOrder P] {r : P}
    (hr : ∀ x : P, r ≤ x) :
    OrderIso.orderIsoUnitLexSumSubtypeNe hr r = toLex (Sum.inl ()) := by
  apply (OrderIso.orderIsoUnitLexSumSubtypeNe hr).symm.injective
  rw [(OrderIso.orderIsoUnitLexSumSubtypeNe hr).symm_apply_apply]; rfl

@[simp, grind =]
lemma _root_.OrderIso.orderIsoUnitLexSumSubtypeNe_apply_of_ne {P : Type*} [PartialOrder P]
    {r x : P} (hr : ∀ z : P, r ≤ z) (hx : x ≠ r) :
    OrderIso.orderIsoUnitLexSumSubtypeNe hr x = toLex (Sum.inr ⟨x, hx⟩) := by
  apply (OrderIso.orderIsoUnitLexSumSubtypeNe hr).symm.injective
  rw [(OrderIso.orderIsoUnitLexSumSubtypeNe hr).symm_apply_apply]; rfl

@[simp, grind =]
lemma _root_.OrderIso.orderIsoUnitLexSumSubtypeNe_symm_apply_inl {P : Type*} [PartialOrder P]
    {r : P} (hr : ∀ x : P, r ≤ x) (u : Unit) :
    (OrderIso.orderIsoUnitLexSumSubtypeNe hr).symm (toLex (Sum.inl u)) = r := rfl

@[simp, grind =]
lemma _root_.OrderIso.orderIsoUnitLexSumSubtypeNe_symm_apply_inr {P : Type*} [PartialOrder P]
    {r : P} (hr : ∀ x : P, r ≤ x) (x : {x : P // x ≠ r}) :
    (OrderIso.orderIsoUnitLexSumSubtypeNe hr).symm (toLex (Sum.inr x)) = x.val := rfl

/-- When $t \in P$ satisfies $x \le t$ for all $x \in P$ in a partial order $P$, $P$ is
canonically order-isomorphic to $\{x : P \mid x \ne t\} \oplus_{\mathrm{lex}} \mathrm{Unit}$. -/
noncomputable def _root_.OrderIso.orderIsoLexSumUnitSubtypeNe {P : Type*} [PartialOrder P]
    {t : P} (ht : ∀ x : P, x ≤ t) :
    P ≃o {x : P // x ≠ t} ⊕ₗ Unit where
  toFun x := by
    classical
    exact if h : x = t then toLex (Sum.inr ()) else toLex (Sum.inl ⟨x, h⟩)
  invFun s := Sum.rec Subtype.val (fun _ ↦ t) (ofLex s)
  left_inv x := by classical by_cases h : x = t <;> simp [h]
  right_inv s := by
    classical
    obtain ⟨⟨x, hx⟩ | ⟨⟩, rfl⟩ := toLex.surjective s
    · simp [hx]
    · simp
  map_rel_iff' := by
    classical
    intro x y
    simp only [Equiv.coe_fn_mk]
    split_ifs with hx hy hy
    · rw [hx, hy]; simp
    · rw [hx]
      have h1 : ¬ (toLex (Sum.inr ()) : {z : P // z ≠ t} ⊕ₗ Unit) ≤ toLex (Sum.inl ⟨y, hy⟩) :=
        Sum.lex_inr_inl
      rw [iff_of_false h1]
      exact fun hty ↦ hy (le_antisymm (ht y) hty)
    · rw [hy]; simp [ht x]
    · exact Sum.Lex.inl_le_inl_iff

@[simp, grind =]
lemma _root_.OrderIso.orderIsoLexSumUnitSubtypeNe_apply_self {P : Type*} [PartialOrder P] {t : P}
    (ht : ∀ x : P, x ≤ t) :
    OrderIso.orderIsoLexSumUnitSubtypeNe ht t = toLex (Sum.inr ()) := by
  apply (OrderIso.orderIsoLexSumUnitSubtypeNe ht).symm.injective
  rw [(OrderIso.orderIsoLexSumUnitSubtypeNe ht).symm_apply_apply]; rfl

@[simp, grind =]
lemma _root_.OrderIso.orderIsoLexSumUnitSubtypeNe_apply_of_ne {P : Type*} [PartialOrder P]
    {t x : P} (ht : ∀ z : P, z ≤ t) (hx : x ≠ t) :
    OrderIso.orderIsoLexSumUnitSubtypeNe ht x = toLex (Sum.inl ⟨x, hx⟩) := by
  apply (OrderIso.orderIsoLexSumUnitSubtypeNe ht).symm.injective
  rw [(OrderIso.orderIsoLexSumUnitSubtypeNe ht).symm_apply_apply]; rfl

@[simp, grind =]
lemma _root_.OrderIso.orderIsoLexSumUnitSubtypeNe_symm_apply_inl {P : Type*} [PartialOrder P]
    {t : P} (ht : ∀ x : P, x ≤ t) (x : {x : P // x ≠ t}) :
    (OrderIso.orderIsoLexSumUnitSubtypeNe ht).symm (toLex (Sum.inl x)) = x.val := rfl

@[simp, grind =]
lemma _root_.OrderIso.orderIsoLexSumUnitSubtypeNe_symm_apply_inr {P : Type*} [PartialOrder P]
    {t : P} (ht : ∀ x : P, x ≤ t) (u : Unit) :
    (OrderIso.orderIsoLexSumUnitSubtypeNe ht).symm (toLex (Sum.inr u)) = t := rfl

/-- If $r \in P$ is less than or equal to every element of a finite poset $P$, then removing $r$
preserves the number of linear extensions: $e(P) = e(\{x : P \mid x \ne r\})$. -/
theorem linearExtensionCount_subtype_ne_of_forall_le {P : Type*} [PartialOrder P] [Finite P]
    {r : P} (hr : ∀ x : P, r ≤ x) :
    linearExtensionCount P = linearExtensionCount {x : P // x ≠ r} := by
  rw [(OrderIso.orderIsoUnitLexSumSubtypeNe hr).linearExtensionCount_eq,
    linearExtensionCount_lexSum, linearExtensionCount_of_subsingleton Unit, one_mul]

/-- Removing the bottom element $\bot$ of a finite poset $P$ preserves the number of linear
extensions. -/
@[simp]
theorem linearExtensionCount_subtype_ne_bot (P : Type*) [PartialOrder P] [OrderBot P] [Finite P] :
    linearExtensionCount {x : P // x ≠ ⊥} = linearExtensionCount P :=
  (linearExtensionCount_subtype_ne_of_forall_le (fun _ ↦ bot_le)).symm

/-- If $t \in P$ is greater than or equal to every element of a finite poset $P$, then removing $t$
preserves the number of linear extensions: $e(P) = e(\{x : P \mid x \ne t\})$. -/
theorem linearExtensionCount_subtype_ne_of_forall_ge {P : Type*} [PartialOrder P] [Finite P]
    {t : P} (ht : ∀ x : P, x ≤ t) :
    linearExtensionCount P = linearExtensionCount {x : P // x ≠ t} := by
  rw [(OrderIso.orderIsoLexSumUnitSubtypeNe ht).linearExtensionCount_eq,
    linearExtensionCount_lexSum, linearExtensionCount_of_subsingleton Unit, mul_one]

/-- Removing the top element $\top$ of a finite poset $P$ preserves the number of linear
extensions. -/
@[simp]
theorem linearExtensionCount_subtype_ne_top (P : Type*) [PartialOrder P] [OrderTop P] [Finite P] :
    linearExtensionCount {x : P // x ≠ ⊤} = linearExtensionCount P :=
  (linearExtensionCount_subtype_ne_of_forall_ge (fun _ ↦ le_top)).symm

end OrdinalSumAndExtremumRemoval

section DisjointUnionShuffleFormula

open Finset
open scoped Nat

/-- When $P_1$ is empty, the disjoint union $P_1 \oplus P_2$ is canonically order-isomorphic to
$P_2$. -/
def _root_.OrderIso.sumEmptyLeftOrderIso (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂]
    [IsEmpty P₁] :
    P₁ ⊕ P₂ ≃o P₂ where
  toFun := Sum.rec isEmptyElim id
  invFun := Sum.inr
  left_inv := fun | Sum.inl p₁ => isEmptyElim p₁ | Sum.inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦
    match a, b with
    | Sum.inl p₁, _ => isEmptyElim p₁
    | Sum.inr _, Sum.inl q₁ => isEmptyElim q₁
    | Sum.inr _, Sum.inr _ => Sum.inr_le_inr_iff.symm

@[simp, grind =]
lemma _root_.OrderIso.sumEmptyLeftOrderIso_apply_inr (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂]
    [IsEmpty P₁] (p₂ : P₂) :
    OrderIso.sumEmptyLeftOrderIso P₁ P₂ (Sum.inr p₂) = p₂ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumEmptyLeftOrderIso_symm_apply (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂]
    [IsEmpty P₁] (p₂ : P₂) :
    (OrderIso.sumEmptyLeftOrderIso P₁ P₂).symm p₂ = Sum.inr p₂ := rfl

/-- When $P_2$ is empty, the disjoint union $P_1 \oplus P_2$ is canonically order-isomorphic to
$P_1$. -/
def _root_.OrderIso.sumEmptyRightOrderIso (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂]
    [IsEmpty P₂] :
    P₁ ⊕ P₂ ≃o P₁ where
  toFun := Sum.rec id isEmptyElim
  invFun := Sum.inl
  left_inv := fun | Sum.inl _ => rfl | Sum.inr p₂ => isEmptyElim p₂
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦
    match a, b with
    | Sum.inl _, Sum.inl _ => Sum.inl_le_inl_iff.symm
    | Sum.inl _, Sum.inr q₂ => isEmptyElim q₂
    | Sum.inr p₂, _ => isEmptyElim p₂

@[simp, grind =]
lemma _root_.OrderIso.sumEmptyRightOrderIso_apply_inl (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂]
    [IsEmpty P₂] (p₁ : P₁) :
    OrderIso.sumEmptyRightOrderIso P₁ P₂ (Sum.inl p₁) = p₁ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumEmptyRightOrderIso_symm_apply (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂]
    [IsEmpty P₂] (p₁ : P₁) :
    (OrderIso.sumEmptyRightOrderIso P₁ P₂).symm p₁ = Sum.inl p₁ := rfl

/-- Removing $\mathrm{inl}\, u_1$ from the disjoint union $P_1 \oplus P_2$ yields a preorder
canonically order-isomorphic to $\{x : P_1 \mid x \ne u_1\} \oplus P_2$. -/
def _root_.OrderIso.sumSubtypeNeInlOrderIso {P₁ : Type*} (P₂ : Type*) [Preorder P₁] [Preorder P₂]
    (u₁ : P₁) :
    {x : P₁ ⊕ P₂ // x ≠ Sum.inl u₁} ≃o {x : P₁ // x ≠ u₁} ⊕ P₂ where
  toFun
    | ⟨Sum.inl p₁, h⟩ => Sum.inl ⟨p₁, fun hp ↦ h (congr_arg Sum.inl hp)⟩
    | ⟨Sum.inr p₂, _⟩ => Sum.inr p₂
  invFun
    | Sum.inl p₁ => ⟨Sum.inl p₁.val, by simp [p₁.property]⟩
    | Sum.inr p₂ => ⟨Sum.inr p₂, by simp⟩
  left_inv x := by rcases x with ⟨_ | _, _⟩ <;> rfl
  right_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr _ => rfl
  map_rel_iff' := by rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInlOrderIso_apply_inl {P₁ : Type*} (P₂ : Type*) [Preorder P₁]
    [Preorder P₂] (u₁ p₁ : P₁) (h : (Sum.inl p₁ : P₁ ⊕ P₂) ≠ Sum.inl u₁) :
    OrderIso.sumSubtypeNeInlOrderIso P₂ u₁ ⟨Sum.inl p₁, h⟩ =
      Sum.inl ⟨p₁, fun hp ↦ h (congr_arg Sum.inl hp)⟩ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInlOrderIso_apply_inr {P₁ : Type*} (P₂ : Type*) [Preorder P₁]
    [Preorder P₂] (u₁ : P₁) (p₂ : P₂) (h : (Sum.inr p₂ : P₁ ⊕ P₂) ≠ Sum.inl u₁) :
    OrderIso.sumSubtypeNeInlOrderIso P₂ u₁ ⟨Sum.inr p₂, h⟩ = Sum.inr p₂ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInlOrderIso_symm_apply_inl {P₁ : Type*} (P₂ : Type*) [Preorder P₁]
    [Preorder P₂] (u₁ : P₁) (p₁ : {x : P₁ // x ≠ u₁}) :
    ((OrderIso.sumSubtypeNeInlOrderIso P₂ u₁).symm (Sum.inl p₁)).val = Sum.inl p₁.val := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInlOrderIso_symm_apply_inr {P₁ : Type*} (P₂ : Type*) [Preorder P₁]
    [Preorder P₂] (u₁ : P₁) (p₂ : P₂) :
    ((OrderIso.sumSubtypeNeInlOrderIso P₂ u₁).symm (Sum.inr p₂)).val = Sum.inr p₂ := rfl

/-- Removing $\mathrm{inr}\, u_2$ from the disjoint union $P_1 \oplus P_2$ yields a preorder
canonically order-isomorphic to $P_1 \oplus \{y : P_2 \mid y \ne u_2\}$. -/
def _root_.OrderIso.sumSubtypeNeInrOrderIso (P₁ : Type*) {P₂ : Type*} [Preorder P₁] [Preorder P₂]
    (u₂ : P₂) :
    {x : P₁ ⊕ P₂ // x ≠ Sum.inr u₂} ≃o P₁ ⊕ {y : P₂ // y ≠ u₂} where
  toFun
    | ⟨Sum.inl p₁, _⟩ => Sum.inl p₁
    | ⟨Sum.inr p₂, h⟩ => Sum.inr ⟨p₂, fun hp ↦ h (congr_arg Sum.inr hp)⟩
  invFun
    | Sum.inl p₁ => ⟨Sum.inl p₁, by simp⟩
    | Sum.inr p₂ => ⟨Sum.inr p₂.val, by simp [p₂.property]⟩
  left_inv x := by rcases x with ⟨_ | _, _⟩ <;> rfl
  right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl
  map_rel_iff' := by rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInrOrderIso_apply_inl (P₁ : Type*) {P₂ : Type*} [Preorder P₁]
    [Preorder P₂] (u₂ : P₂) (p₁ : P₁) (h : (Sum.inl p₁ : P₁ ⊕ P₂) ≠ Sum.inr u₂) :
    OrderIso.sumSubtypeNeInrOrderIso P₁ u₂ ⟨Sum.inl p₁, h⟩ = Sum.inl p₁ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInrOrderIso_apply_inr (P₁ : Type*) {P₂ : Type*} [Preorder P₁]
    [Preorder P₂] (u₂ p₂ : P₂) (h : (Sum.inr p₂ : P₁ ⊕ P₂) ≠ Sum.inr u₂) :
    OrderIso.sumSubtypeNeInrOrderIso P₁ u₂ ⟨Sum.inr p₂, h⟩ =
      Sum.inr ⟨p₂, fun hp ↦ h (congr_arg Sum.inr hp)⟩ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInrOrderIso_symm_apply_inl (P₁ : Type*) {P₂ : Type*} [Preorder P₁]
    [Preorder P₂] (u₂ : P₂) (p₁ : P₁) :
    ((OrderIso.sumSubtypeNeInrOrderIso P₁ u₂).symm (Sum.inl p₁)).val = Sum.inl p₁ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sumSubtypeNeInrOrderIso_symm_apply_inr (P₁ : Type*) {P₂ : Type*} [Preorder P₁]
    [Preorder P₂] (u₂ : P₂) (p₂ : {y : P₂ // y ≠ u₂}) :
    ((OrderIso.sumSubtypeNeInrOrderIso P₁ u₂).symm (Sum.inr p₂)).val = Sum.inr p₂.val := rfl

/-- Left injection into a disjoint union preserves and reflects maximality. -/
@[simp, grind =]
lemma isMax_sum_inl_iff {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] {u₁ : P₁} :
    IsMax (Sum.inl u₁ : P₁ ⊕ P₂) ↔ IsMax u₁ := by
  refine ⟨fun h x hx ↦ Sum.inl_le_inl_iff.mp (h (Sum.inl_le_inl_iff.mpr hx)), fun h x hx ↦ ?_⟩
  rcases x with p₁ | p₂
  · exact Sum.inl_le_inl_iff.mpr (h (Sum.inl_le_inl_iff.mp hx))
  · exact (Sum.not_inl_le_inr hx).elim

/-- Right injection into a disjoint union preserves and reflects maximality. -/
@[simp, grind =]
lemma isMax_sum_inr_iff {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] {u₂ : P₂} :
    IsMax (Sum.inr u₂ : P₁ ⊕ P₂) ↔ IsMax u₂ := by
  refine ⟨fun h x hx ↦ Sum.inr_le_inr_iff.mp (h (Sum.inr_le_inr_iff.mpr hx)), fun h x hx ↦ ?_⟩
  rcases x with p₁ | p₂
  · exact (Sum.not_inr_le_inl hx).elim
  · exact Sum.inr_le_inr_iff.mpr (h (Sum.inr_le_inr_iff.mp hx))

/-- The maximal elements of a disjoint union $P_1 \oplus P_2$ decompose as the disjoint sum of
the maximal elements of $P_1$ and those of $P_2$. -/
@[simp]
lemma toFinset_isMax_sum (P₁ P₂ : Type*) [Preorder P₁] [Preorder P₂] [Finite P₁] [Finite P₂] :
    {x : P₁ ⊕ P₂ | IsMax x}.toFinite.toFinset =
      ({u₁ : P₁ | IsMax u₁}.toFinite.toFinset).disjSum
        ({u₂ : P₂ | IsMax u₂}.toFinite.toFinset) := by
  ext x
  rcases x with u₁ | u₂ <;> simp

/-- For any two finite posets $P_1$ and $P_2$ equipped with the disjoint-union partial order on
$P_1 \oplus P_2$, $e(P_1 \oplus P_2) = \binom{|P_1| + |P_2|}{|P_1|} \cdot e(P_1) \cdot e(P_2)$. -/
@[simp]
theorem linearExtensionCount_sum (P₁ P₂ : Type*) [PartialOrder P₁] [PartialOrder P₂]
    [Finite P₁] [Finite P₂] :
    linearExtensionCount (P₁ ⊕ P₂) =
      (Nat.card P₁ + Nat.card P₂).choose (Nat.card P₁) *
        linearExtensionCount P₁ * linearExtensionCount P₂ := by
  revert P₁ P₂
  intro P₁ P₂ _ _ _ _
  generalize hn : Nat.card P₁ + Nat.card P₂ = n
  induction n using Nat.strong_induction_on generalizing P₁ P₂ with
  | ind n ih =>
    rw [← hn]
    by_cases hP₁ : Nonempty P₁
    · by_cases hP₂ : Nonempty P₂
      · have : Nonempty (P₁ ⊕ P₂) := ⟨Sum.inl hP₁.some⟩
        rw [linearExtensionCount_eq_sum_isMax (P₁ ⊕ P₂), toFinset_isMax_sum,
          ← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
        obtain ⟨c₁, hc₁⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := P₁)).ne'
        obtain ⟨c₂, hc₂⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := P₂)).ne'
        have hleft : ∑ u₁ ∈ {u₁ : P₁ | IsMax u₁}.toFinite.toFinset,
            linearExtensionCount {x : P₁ ⊕ P₂ // x ≠ Function.Embedding.inl u₁} =
            (c₁ + (c₂ + 1)).choose c₁ * linearExtensionCount P₁ * linearExtensionCount P₂ := by
          rw [linearExtensionCount_eq_sum_isMax P₁, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Function.Embedding.inl_apply,
            (OrderIso.sumSubtypeNeInlOrderIso P₂ u₁).linearExtensionCount_eq,
            ih (Nat.card {x : P₁ // x ≠ u₁} + Nat.card P₂)
              (by rw [natCard_subtype_ne, ← hn, hc₁, hc₂]; omega) {x : P₁ // x ≠ u₁} P₂ rfl,
            natCard_subtype_ne, hc₁, hc₂, Nat.succ_sub_one]
        have hright : ∑ u₂ ∈ {u₂ : P₂ | IsMax u₂}.toFinite.toFinset,
            linearExtensionCount {x : P₁ ⊕ P₂ // x ≠ Function.Embedding.inr u₂} =
            ((c₁ + 1) + c₂).choose (c₁ + 1) * linearExtensionCount P₁ *
              linearExtensionCount P₂ := by
          rw [linearExtensionCount_eq_sum_isMax P₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
          rw [Function.Embedding.inr_apply,
            (OrderIso.sumSubtypeNeInrOrderIso P₁ u₂).linearExtensionCount_eq,
            ih (Nat.card P₁ + Nat.card {y : P₂ // y ≠ u₂})
              (by rw [natCard_subtype_ne, ← hn, hc₁, hc₂]; omega) P₁ {y : P₂ // y ≠ u₂} rfl,
            natCard_subtype_ne, hc₁, hc₂, Nat.succ_sub_one]
        rw [hleft, hright, hc₁, hc₂, ← add_mul, ← add_mul]
        congr 2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (Nat.choose_succ_succ (c₁ + c₂ + 1) c₁).symm
      · have : IsEmpty P₂ := not_nonempty_iff.mp hP₂
        rw [(OrderIso.sumEmptyRightOrderIso P₁ P₂).linearExtensionCount_eq,
          Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty P₂›), add_zero, Nat.choose_self, one_mul,
          linearExtensionCount_of_isEmpty P₂, mul_one]
    · have : IsEmpty P₁ := not_nonempty_iff.mp hP₁
      rw [(OrderIso.sumEmptyLeftOrderIso P₁ P₂).linearExtensionCount_eq,
        Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty P₁›), zero_add, Nat.choose_zero_right, one_mul,
        linearExtensionCount_of_isEmpty P₁, one_mul]

/-- Order isomorphism decomposing a sigma preorder over `Finset.cons` of $a \notin s$ into
$P_a \oplus \Sigma_{i \in s} P_i$. -/
noncomputable def _root_.OrderIso.sigmaConsOrderIso {ι : Type*} (P : ι → Type*)
    [∀ i, Preorder (P i)] {s : Finset ι} {a : ι} (ha : a ∉ s) :
    (Σ i : {x // x ∈ s.cons a ha}, P i.val) ≃o P a ⊕ (Σ i : {x // x ∈ s}, P i.val) where
  toFun x := by
    classical
    exact if h : x.1.val = a then Sum.inl (h ▸ x.2)
      else Sum.inr ⟨⟨x.1.val, (mem_cons.mp x.1.property).resolve_left h⟩, x.2⟩
  invFun
    | Sum.inl p => ⟨⟨a, mem_cons_self a s⟩, p⟩
    | Sum.inr ⟨i, p⟩ => ⟨⟨i.val, mem_cons.mpr (Or.inr i.property)⟩, p⟩
  left_inv x := by
    classical
    rcases x with ⟨⟨i, _⟩, _⟩
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv y := by
    classical
    rcases y with p | ⟨⟨i, hi⟩, p⟩
    · simp
    · simp [ne_of_mem_of_not_mem hi ha]
  map_rel_iff' := by
    classical
    rintro ⟨⟨i, hi⟩, p⟩ ⟨⟨j, hj⟩, q⟩
    simp only [Equiv.coe_fn_mk]
    by_cases hia : i = a <;> by_cases hja : j = a
    · subst hia hja; simp [Sigma.mk_le_mk_iff]
    · subst hia
      simp only [↓reduceDIte, hja, Sum.not_inl_le_inr, false_iff, Sigma.le_def, not_exists]
      rintro ⟨rfl⟩; exact (hja rfl).elim
    · subst hja
      simp only [hia, ↓reduceDIte, Sum.not_inr_le_inl, false_iff, Sigma.le_def, not_exists]
      rintro ⟨rfl⟩; exact (hia rfl).elim
    · simp only [hia, hja, ↓reduceDIte, Sum.inr_le_inr_iff]
      exact ⟨fun h ↦ by rcases h with ⟨_, _, _, hle⟩; exact Sigma.LE.fiber _ _ _ hle,
        fun h ↦ by rcases h with ⟨_, _, _, hle⟩; exact Sigma.LE.fiber _ _ _ hle⟩

@[simp, grind =]
lemma _root_.OrderIso.sigmaConsOrderIso_apply_self {ι : Type*} (P : ι → Type*)
    [∀ i, Preorder (P i)] {s : Finset ι} {a : ι} (ha : a ∉ s) (p : P a) :
    OrderIso.sigmaConsOrderIso P ha ⟨⟨a, mem_cons_self a s⟩, p⟩ = Sum.inl p := by
  apply (OrderIso.sigmaConsOrderIso P ha).symm.injective
  rw [(OrderIso.sigmaConsOrderIso P ha).symm_apply_apply]; rfl

@[simp, grind =]
lemma _root_.OrderIso.sigmaConsOrderIso_apply_of_ne {ι : Type*} (P : ι → Type*)
    [∀ i, Preorder (P i)] {s : Finset ι} {a : ι} (ha : a ∉ s) (i : {x // x ∈ s}) (p : P i.val) :
    OrderIso.sigmaConsOrderIso P ha ⟨⟨i.val, mem_cons.mpr (Or.inr i.property)⟩, p⟩ =
        Sum.inr ⟨i, p⟩ := by
  apply (OrderIso.sigmaConsOrderIso P ha).symm.injective
  rw [(OrderIso.sigmaConsOrderIso P ha).symm_apply_apply]; rfl

@[simp, grind =]
lemma _root_.OrderIso.sigmaConsOrderIso_symm_apply_inl {ι : Type*} (P : ι → Type*)
    [∀ i, Preorder (P i)] {s : Finset ι} {a : ι} (ha : a ∉ s) (p : P a) :
    (OrderIso.sigmaConsOrderIso P ha).symm (Sum.inl p) = ⟨⟨a, mem_cons_self a s⟩, p⟩ := rfl

@[simp, grind =]
lemma _root_.OrderIso.sigmaConsOrderIso_symm_apply_inr {ι : Type*} (P : ι → Type*)
    [∀ i, Preorder (P i)] {s : Finset ι} {a : ι} (ha : a ∉ s) (i : {x // x ∈ s}) (p : P i.val) :
    (OrderIso.sigmaConsOrderIso P ha).symm (Sum.inr ⟨i, p⟩) =
      ⟨⟨i.val, mem_cons.mpr (Or.inr i.property)⟩, p⟩ := rfl

private def sigmaUnivOrderIso {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, Preorder (P i)] :
    (Σ i : {x // x ∈ (Finset.univ : Finset ι)}, P i.val) ≃o Σ i : ι, P i where
  toFun x := ⟨x.1.val, x.2⟩
  invFun x := ⟨⟨x.1, mem_univ x.1⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
    exact ⟨fun h ↦ by rcases h with ⟨_, _, _, hle⟩; exact Sigma.LE.fiber _ _ _ hle,
      fun h ↦ by rcases h with ⟨_, _, _, hle⟩; exact Sigma.LE.fiber _ _ _ hle⟩

/-- For any family $(P_i)_{i \in \iota}$ of finite posets and any finite index subset
$s \subseteq \iota$, the number of linear extensions of the disjoint union $\Sigma_{i \in s} P_i$
equals $\mathrm{multinomial}(s, |P_i|) \cdot \prod_{i \in s} e(P_i)$. -/
theorem linearExtensionCount_sigma_finset {ι : Type*} (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] (s : Finset ι) :
    linearExtensionCount (Σ i : {x // x ∈ s}, P i.val) =
      Nat.multinomial s (fun i ↦ Nat.card (P i)) * ∏ i ∈ s, linearExtensionCount (P i) := by
  induction s using Finset.cons_induction with
  | empty =>
    have : IsEmpty (Σ i : {x // x ∈ (∅ : Finset ι)}, P i.val) :=
        ⟨fun x ↦ notMem_empty x.1.val x.1.property⟩
    rw [linearExtensionCount_of_isEmpty, Nat.multinomial_empty, Finset.prod_empty, mul_one]
  | cons a s ha ih =>
    have hcard : Nat.card (Σ i : {x // x ∈ s}, P i.val) = ∑ i ∈ s, Nat.card (P i) := by
      classical
      have := fun i ↦ Fintype.ofFinite (P i)
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_coe_sort s (fun i ↦ Fintype.card (P i))
    rw [(OrderIso.sigmaConsOrderIso P ha).linearExtensionCount_eq, linearExtensionCount_sum, ih,
      hcard, Nat.multinomial_cons ha, Finset.prod_cons ha]
    ring

/-- For any finite family $(P_i)_{i \in \iota}$ of finite posets equipped with the disjoint-union
partial order on $\Sigma_{i : \iota} P_i$,
$e(\Sigma_{i : \iota} P_i) = \mathrm{multinomial}(|P_i|)_{i \in \iota} \cdot \prod_i e(P_i)$. -/
theorem linearExtensionCount_sigma_eq_multinomial_mul_prod {ι : Type*} [Fintype ι]
    (P : ι → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] :
    linearExtensionCount (Σ i : ι, P i) =
      Nat.multinomial univ (fun i ↦ Nat.card (P i)) * ∏ i : ι, linearExtensionCount (P i) := by
  rw [← (sigmaUnivOrderIso P).linearExtensionCount_eq,
    linearExtensionCount_sigma_finset P univ]

/-- Factorial-cleared shuffle identity: for any finite family $(P_i)_{i \in \iota}$ of finite
posets,
$(\prod_i |P_i|!) \cdot e(\Sigma_{i : \iota} P_i) = (\sum_i |P_i|)! \cdot \prod_i e(P_i)$. -/
theorem prod_factorial_mul_linearExtensionCount_sigma {ι : Type*} [Fintype ι]
    (P : ι → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] :
    (∏ i : ι, (Nat.card (P i))!) * linearExtensionCount (Σ i : ι, P i) =
      (∑ i : ι, Nat.card (P i))! * ∏ i : ι, linearExtensionCount (P i) := by
  rw [linearExtensionCount_sigma_eq_multinomial_mul_prod, ← mul_assoc, Nat.multinomial_spec]

/-- For any finite family $(P_i)_{i \in \iota}$ of finite posets, $\prod_i |P_i|!$ divides
$(\sum_i |P_i|)! \cdot \prod_i e(P_i)$ with quotient $e(\Sigma_{i : \iota} P_i)$. -/
theorem prod_factorial_dvd_factorial_sum_mul_prod {ι : Type*} [Fintype ι]
    (P : ι → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] :
    (∏ i : ι, (Nat.card (P i))!) ∣
      (∑ i : ι, Nat.card (P i))! * ∏ i : ι, linearExtensionCount (P i) :=
  ⟨linearExtensionCount (Σ i : ι, P i), (prod_factorial_mul_linearExtensionCount_sigma P).symm⟩

/-- Exact `ℕ`-division shuffle formula: for any finite family $(P_i)_{i \in \iota}$ of finite
posets, $e(\Sigma_{i : \iota} P_i) = ((\sum_i |P_i|)! / \prod_i |P_i|!) \cdot \prod_i e(P_i)$. -/
theorem linearExtensionCount_sigma_eq_factorial_div_mul_prod {ι : Type*} [Fintype ι]
    (P : ι → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] :
    linearExtensionCount (Σ i : ι, P i) =
      ((∑ i : ι, Nat.card (P i))! / ∏ i : ι, (Nat.card (P i))!) *
        ∏ i : ι, linearExtensionCount (P i) :=
  linearExtensionCount_sigma_eq_multinomial_mul_prod P

/-- Exact `ℚ`-division shuffle formula: for any finite family $(P_i)_{i \in \iota}$ of finite
posets, $e(\Sigma_{i : \iota} P_i) = \frac{(\sum_i |P_i|)!}{\prod_i |P_i|!} \prod_i e(P_i)$ in
$\mathbb{Q}$. -/
theorem cast_linearExtensionCount_sigma {ι : Type*} [Fintype ι]
    (P : ι → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] :
    (linearExtensionCount (Σ i : ι, P i) : ℚ) =
      ((∑ i : ι, Nat.card (P i))! : ℚ) / (∏ i : ι, ((Nat.card (P i))! : ℚ)) *
        ∏ i : ι, (linearExtensionCount (P i) : ℚ) := by
  have hprod_ne : (∏ i : ι, ((Nat.card (P i))! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, eq_div_iff hprod_ne, mul_comm]
  exact_mod_cast prod_factorial_mul_linearExtensionCount_sigma P

/-- Concrete nontrivial evaluation: the disjoint union $\mathrm{Fin}\, 2 \oplus \mathrm{Fin}\, 2$
of two $2$-element chains has $\binom{4}{2} \cdot 1 \cdot 1 = 6$ linear extensions. -/
theorem linearExtensionCount_fin_two_sum :
    linearExtensionCount (Fin 2 ⊕ Fin 2) = 6 := by
  rw [linearExtensionCount_sum, linearExtensionCount_of_linearOrder, Nat.card_fin]
  decide

/-- Concrete nontrivial evaluation: the ordinal sum
$(\mathrm{Fin}\, 2 \oplus \mathrm{Fin}\, 2) \oplus_{\mathrm{lex}}
(\mathrm{Fin}\, 2 \oplus \mathrm{Fin}\, 2)$ has $6 \cdot 6 = 36$ linear extensions. -/
theorem linearExtensionCount_fin_two_sum_lexSum :
    linearExtensionCount ((Fin 2 ⊕ Fin 2) ⊕ₗ (Fin 2 ⊕ Fin 2)) = 36 := by
  rw [linearExtensionCount_lexSum, linearExtensionCount_fin_two_sum]

/-- Concrete nontrivial evaluation: the $3$-component disjoint union
$\Sigma_{i : \mathrm{Fin}\, 3} \mathrm{Fin}\, 2$ has $6! / (2! \cdot 2! \cdot 2!) = 90$ linear
extensions. -/
theorem linearExtensionCount_sigma_fin_three_fin_two :
    linearExtensionCount (Σ _ : Fin 3, Fin 2) = 90 := by
  rw [linearExtensionCount_sigma_eq_multinomial_mul_prod]
  simp only [Nat.card_fin, linearExtensionCount_of_linearOrder, Finset.prod_const_one, mul_one]
  decide

end DisjointUnionShuffleFormula

end Order
