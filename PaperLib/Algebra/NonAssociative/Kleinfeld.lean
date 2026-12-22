module

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.NonAssoc.Malcev.Alternative
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Artin's Two-Generator Theorem, Kleinfeld's Function, and Commutative Nilpotency

Characteristic-free structure theory of alternative rings without unitality assumptions, building
on `PaperLib.Algebra.NonAssociative.Alternative`,
`PaperLib.Algebra.NonAssoc.PowerAssociative.Basic`, and
`PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic`:

1. **Artin's two-generator associativity theorem**: in any non-unital alternative ring `A` of
   arbitrary characteristic, `NonUnitalSubring.closure ({x, y} : Set A)` is associative
   (`NonUnitalRing`), `Subring.closure ({x, y} : Set A)` is an associative `Ring` when `A` is
   unital, and single-generator closures are commutative associative.
2. **Commutator–associator identities, nuclear–associator calculus, and commutative center**:
   `(x * y) * r - r * (x * y) - x * (y * r - r * y) - (x * r - r * x) * y =
   (3 : ℕ) • associator x y r`, nuclear associator absorption, `[N(A), [A, A, A]] = 0`,
   `[A, N(A)] ⊆ N(A)`, and `NonAssocRing.commCenterSubring A` (which equals `assocCenter A`
   whenever `A` has no `3`-torsion).
3. **Kleinfeld's four-variable function and 1953 commutator theorem**: 4-linearity and complete
   skew-symmetry of `NonAssocRing.kleinfeld`, Kleinfeld's product identities `(I)` and `(II)`,
   `associator (v * v) y z = v * kleinfeld a b y z + kleinfeld a b y z * v` for
   `v = a * b - b * a`, annihilation `associator (v * v) y z * v = 0 = v * associator (v * v) y z`,
   and nuclearity of commutator fourth powers `rightMulPow (a * b - b * a) 3 ∈ nucleus A`.
4. **Smiley–Bruck–Kleinfeld commutative alternative nilpotency and Goodaire–Robinson witness**: in
   every commutative alternative ring, `(3 : ℕ) • associator x y z = 0`, `kleinfeld = 0`,
   `a ↦ associator a y z` is a derivation annihilating `associator x y z`, and
   `associator x y z * associator x y z = 0` (`rightMulPow (associator x y z) 2 = 0`), witnessed in
   characteristic `3` by the 7-dimensional commutative nonassociative alternative `ZMod 3`-algebra
   `NonAssocRing.GoodaireRobinsonZMod3`.

## Main declarations

- `NonAssocRing.associator_eq_zero_of_mem_closure_pair`,
  `NonAssocRing.mul_assoc_of_mem_closure_pair`, `NonAssocRing.instNonUnitalRingClosurePair`,
  `NonAssocRing.associator_eq_zero_of_mem_subring_closure_pair`,
  `NonAssocRing.mul_assoc_of_mem_subring_closure_pair`, `NonAssocRing.instRingSubringClosurePair`,
  `NonAssocRing.mul_comm_of_mem_closure_singleton`,
  `NonAssocRing.instNonUnitalCommRingClosureSingleton`,
  `NonAssocRing.mul_comm_of_mem_subring_closure_singleton`,
  `NonAssocRing.instCommRingSubringClosureSingleton`
- `NonAssocRing.commutator_mul_sub_eq_three_nsmul_associator`,
  `NonAssocRing.associator_nucleus_mul_left`, `NonAssocRing.associator_mul_nucleus_right`,
  `NonAssocRing.associator_mul_nucleus_left`,
  `NonAssocRing.associator_mul_nucleus_left_eq_mul_right`,
  `NonAssocRing.nucleus_mul_associator_eq_associator_mul`,
  `NonAssocRing.associator_nucleus_mul_left_eq_mul_right`,
  `NonAssocRing.commutator_nucleus_mem_nucleus`, `NonAssocRing.commCenterSubring`,
  `NonAssocRing.assocCenter_le_commCenterSubring`,
  `NonAssocRing.commCenterSubring_eq_assocCenter_of_three_torsion_free`
- `NonAssocRing.kleinfeld`, `NonAssocRing.kleinfeld_swap_12`, `NonAssocRing.kleinfeld_swap_23`,
  `NonAssocRing.kleinfeld_swap_34`, `NonAssocRing.kleinfeld_perm_13_24`,
  `NonAssocRing.mul_kleinfeld_self`, `NonAssocRing.kleinfeld_mul_self`,
  `NonAssocRing.associator_sq_commutator_eq`,
  `NonAssocRing.associator_sq_commutator_left_eq_zero`,
  `NonAssocRing.associator_sq_commutator_mul_eq_zero`,
  `NonAssocRing.mul_associator_sq_commutator_eq_zero`,
  `NonAssocRing.fourth_pow_commutator_mem_nucleus`
- `NonAssocRing.three_nsmul_associator_eq_zero`, `NonAssocRing.kleinfeld_eq_zero_of_comm`,
  `NonAssocRing.associator_mul_eq_derivation_of_comm`,
  `NonAssocRing.associator_associator_self_eq_zero_of_comm`,
  `NonAssocRing.associator_sq_eq_zero_of_comm`,
  `NonAssocRing.rightMulPow_associator_two_eq_zero_of_comm`,
  `NonAssocRing.GoodaireRobinsonZMod3`

## References

* Erwin Kleinfeld, Yoav Segev, *A short characterization of the Octonions*, arXiv:2102.09800
  (2021) (source licensed under CC0 1.0).
-/

public section

namespace NonAssocRing

/-! ### 1. Artin's two-generator associativity theorem -/

private inductive Word2 : Type
  | var : Bool → Word2
  | mul : Word2 → Word2 → Word2

private def Word2.len : Word2 → ℕ
  | .var _ => 1
  | .mul u v => u.len + v.len

@[simp] private lemma Word2.len_var (b : Bool) : (Word2.var b).len = 1 := rfl

@[simp] private lemma Word2.len_mul (u v : Word2) : (Word2.mul u v).len = u.len + v.len := rfl

private lemma Word2.len_pos : ∀ w : Word2, 1 ≤ w.len
  | .var _ => le_rfl
  | .mul u v => by have := u.len_pos; have := v.len_pos; simp only [len_mul]; omega

private def Word2.eval {A : Type*} [Mul A] (x y : A) : Word2 → A
  | .var false => x
  | .var true => y
  | .mul u v => u.eval x y * v.eval x y

@[simp] private lemma Word2.eval_mul {A : Type*} [Mul A] (x y : A) (u v : Word2) :
    (Word2.mul u v).eval x y = u.eval x y * v.eval x y := rfl

section AssociatorHelpers

variable {A : Type*} [NonUnitalNonAssocRing A]

private lemma associator_neg_1 (x y z : A) : associator (-x) y z = -associator x y z := by
  simp only [associator_apply, neg_mul]; abel

private lemma associator_neg_2 (x y z : A) : associator x (-y) z = -associator x y z := by
  simp only [associator_apply, neg_mul, mul_neg]; abel

private lemma associator_neg_3 (x y z : A) : associator x y (-z) = -associator x y z := by
  simp only [associator_apply, mul_neg]; abel

private lemma associator_sub_1 (x₁ x₂ y z : A) :
    associator (x₁ - x₂) y z = associator x₁ y z - associator x₂ y z := by
  rw [sub_eq_add_neg, TauCeti.associator_add_left, associator_neg_1, ← sub_eq_add_neg]

private lemma nsmul_mul_left_eq (n : ℕ) (x y : A) : (n • x) * y = n • (x * y) :=
  (AddMonoidHom.mulRight y).map_nsmul n x

private lemma mul_nsmul_right_eq (n : ℕ) (x y : A) : x * (n • y) = n • (x * y) :=
  (AddMonoidHom.mulLeft x).map_nsmul n y

private lemma zsmul_mul_left_eq (k : ℤ) (x y : A) : (k • x) * y = k • (x * y) :=
  (AddMonoidHom.mulRight y).map_zsmul k x

private lemma mul_zsmul_right_eq (k : ℤ) (x y : A) : x * (k • y) = k • (x * y) :=
  (AddMonoidHom.mulLeft x).map_zsmul k y

private lemma associator_eq_zero_of_mem_addSubgroup_closure {s : Set A}
    (h : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, associator u v w = 0) {a b c : A}
    (ha : a ∈ AddSubgroup.closure s) (hb : b ∈ AddSubgroup.closure s)
    (hc : c ∈ AddSubgroup.closure s) : associator a b c = 0 := by
  induction ha using AddSubgroup.closure_induction generalizing b c with
  | mem u hu =>
    induction hb using AddSubgroup.closure_induction generalizing c with
    | mem v hv =>
      induction hc using AddSubgroup.closure_induction with
      | mem w hw => exact h u hu v hv w hw
      | zero => exact TauCeti.associator_zero_right u v
      | add _ _ _ _ ih₁ ih₂ => rw [TauCeti.associator_add_right, ih₁, ih₂, add_zero]
      | neg _ _ ih => rw [associator_neg_3, ih, neg_zero]
    | zero => exact TauCeti.associator_zero_middle u c
    | add _ _ _ _ ih₁ ih₂ => rw [TauCeti.associator_add_middle, ih₁ hc, ih₂ hc, add_zero]
    | neg _ _ ih => rw [associator_neg_2, ih hc, neg_zero]
  | zero => exact TauCeti.associator_zero_left b c
  | add _ _ _ _ ih₁ ih₂ => rw [TauCeti.associator_add_left, ih₁ hb hc, ih₂ hb hc, add_zero]
  | neg _ _ ih => rw [associator_neg_1, ih hb hc, neg_zero]

private lemma word2_right_split (x y : A) {n : ℕ}
    (ih : ∀ p q r : Word2, p.len + q.len + r.len < n →
      associator (p.eval x y) (q.eval x y) (r.eval x y) = 0)
    (u v : Word2) (huv : u.len + v.len < n) :
    ∃ (a : Word2) (b : Bool), a.len + 1 = u.len + v.len ∧
      (Word2.mul u v).eval x y = a.eval x y * (Word2.var b).eval x y := by
  induction v generalizing u with
  | var b => exact ⟨u, b, rfl, rfl⟩
  | mul v₁ v₂ _ ih₂ =>
    simp only [Word2.len_mul] at huv
    have hassoc := (sub_eq_zero.mp (ih u v₁ v₂ (by omega))).symm
    obtain ⟨a, b, hlen, heval⟩ := ih₂ (.mul u v₁) (by simp only [Word2.len_mul]; omega)
    simp only [Word2.len_mul, Word2.eval_mul] at hlen heval ⊢
    exact ⟨a, b, by omega, hassoc.trans heval⟩

private lemma word2_left_split (x y : A) {n : ℕ}
    (ih : ∀ p q r : Word2, p.len + q.len + r.len < n →
      associator (p.eval x y) (q.eval x y) (r.eval x y) = 0)
    (u v : Word2) (huv : u.len + v.len < n) :
    ∃ (b : Bool) (a : Word2), 1 + a.len = u.len + v.len ∧
      (Word2.mul u v).eval x y = (Word2.var b).eval x y * a.eval x y := by
  induction u generalizing v with
  | var b => exact ⟨b, v, rfl, rfl⟩
  | mul u₁ u₂ ih₁ _ =>
    simp only [Word2.len_mul] at huv
    have hassoc := sub_eq_zero.mp (ih u₁ u₂ v (by omega))
    obtain ⟨b, a, hlen, heval⟩ := ih₁ (.mul u₂ v) (by simp only [Word2.len_mul]; omega)
    simp only [Word2.len_mul, Word2.eval_mul] at hlen heval ⊢
    exact ⟨b, a, by omega, hassoc.trans heval⟩

private lemma mul_mem_word2_addSubgroup_closure (x y : A) {a b : A}
    (ha : a ∈ AddSubgroup.closure (Set.range (Word2.eval x y)))
    (hb : b ∈ AddSubgroup.closure (Set.range (Word2.eval x y))) :
    a * b ∈ AddSubgroup.closure (Set.range (Word2.eval x y)) := by
  induction ha using AddSubgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨u, rfl⟩ := hu
    induction hb using AddSubgroup.closure_induction with
    | mem _ hv => obtain ⟨v, rfl⟩ := hv; exact AddSubgroup.subset_closure ⟨Word2.mul u v, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | neg _ _ ih => rw [mul_neg]; exact neg_mem ih
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | neg _ _ ih => rw [neg_mul]; exact neg_mem ih

private lemma closure_pair_le_word2_addSubgroup (x y : A) {a : A}
    (ha : a ∈ NonUnitalSubring.closure ({x, y} : Set A)) :
    a ∈ AddSubgroup.closure (Set.range (Word2.eval x y)) := by
  let S : NonUnitalSubring A :=
    { AddSubgroup.closure (Set.range (Word2.eval x y)) with
      mul_mem' := mul_mem_word2_addSubgroup_closure x y }
  exact (NonUnitalSubring.closure_le.mpr (fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact AddSubgroup.subset_closure ⟨Word2.var false, rfl⟩
    · exact AddSubgroup.subset_closure ⟨Word2.var true, rfl⟩) : _ ≤ S) ha

end AssociatorHelpers

section ArtinNonUnital

variable {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]

private lemma bool_eq_or_eq_of_ne {b₀ b₁ : Bool} (hne : b₀ ≠ b₁) (b₂ : Bool) :
    b₂ = b₀ ∨ b₂ = b₁ := by cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma artin_step_two_vars (x y : A) {n : ℕ}
    (ih : ∀ p q r : Word2, p.len + q.len + r.len < n →
      associator (p.eval x y) (q.eval x y) (r.eval x y) = 0)
    (b₀ b₁ : Bool) (t : Word2) (hn : 1 + 1 + t.len = n) :
    associator ((Word2.var b₀).eval x y) ((Word2.var b₁).eval x y) (t.eval x y) = 0 := by
  by_cases hbb : b₀ = b₁
  · rw [hbb, associator_self_left]
  · cases t with
    | var b₂ =>
      rcases bool_eq_or_eq_of_ne hbb b₂ with h2 | h2
      · rw [h2]; exact associator_self_outer _ _
      · rw [h2]; exact associator_self_right _ _
    | mul t₁ t₂ =>
      simp only [Word2.len_mul] at hn
      obtain ⟨a, b₂, hal, hev⟩ := word2_right_split x y ih t₁ t₂ (by omega)
      rw [hev]
      have ha_lt : (Word2.var b₀).len + (Word2.var b₁).len + a.len < n := by
        simp only [Word2.len_var]; omega
      have ha_lt' : (Word2.var b₁).len + (Word2.var b₀).len + a.len < n := by
        simp only [Word2.len_var]; omega
      rcases bool_eq_or_eq_of_ne hbb b₂ with h2 | h2
      · rw [h2, associator_mul_right_self, ih (.var b₀) (.var b₁) a ha_lt, mul_zero]
      · rw [h2, associator_swap_left ((Word2.var b₁).eval x y) ((Word2.var b₀).eval x y),
          associator_mul_right_self, ih (.var b₁) (.var b₀) a ha_lt', mul_zero, neg_zero]

private lemma artin_step_one_var (x y : A) {n : ℕ}
    (ih : ∀ p q r : Word2, p.len + q.len + r.len < n →
      associator (p.eval x y) (q.eval x y) (r.eval x y) = 0) :
    ∀ (k : ℕ) (b₀ : Bool) (v w : Word2), v.len = k → 1 + v.len + w.len = n →
      associator ((Word2.var b₀).eval x y) (v.eval x y) (w.eval x y) = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro b₀ v w hvk hn
    cases v with
    | var b₁ => exact artin_step_two_vars x y ih b₀ b₁ w hn
    | mul v₁ v₂ =>
      have hw_pos := w.len_pos
      simp only [Word2.len_mul] at hvk hn
      obtain ⟨b₁, v', hv'len, hv'ev⟩ := word2_left_split x y ih v₁ v₂ (by omega)
      rw [hv'ev]
      let z₀ := (Word2.var b₀).eval x y
      let z₁ := (Word2.var b₁).eval x y
      have hcoc := associator_cocycle z₁ (v'.eval x y) (w.eval x y) z₀
      have ht1 : associator (v'.eval x y) (w.eval x y) z₀ = 0 :=
        ih v' w (.var b₀) (by simp only [Word2.len_var]; omega)
      have ht3 : associator z₁ (v'.eval x y * w.eval x y) z₀ = 0 := by
        rw [← Word2.eval_mul, associator_cycle_left z₀ z₁ ((Word2.mul v' w).eval x y)]
        exact artin_step_two_vars x y ih b₀ b₁ (.mul v' w) (by simp only [Word2.len_mul]; omega)
      have ht4 : associator z₁ (v'.eval x y) (w.eval x y * z₀) = 0 :=
        ihk v'.len (by omega) b₁ v' (.mul w (.var b₀)) rfl
          (by simp only [Word2.len_mul, Word2.len_var]; omega)
      have ht5 : associator z₁ (v'.eval x y) (w.eval x y) = 0 :=
        ih (.var b₁) v' w (by simp only [Word2.len_var]; omega)
      rw [ht1, ht3, ht4, ht5, mul_zero, zero_mul, zero_sub, add_zero, sub_zero, add_zero,
        neg_eq_zero] at hcoc
      rwa [associator_cycle_right (z₁ * v'.eval x y) (w.eval x y) z₀]

private lemma artin_word2_associator_eq_zero (x y : A) :
    ∀ (n : ℕ) (u v w : Word2), u.len + v.len + w.len = n →
      associator (u.eval x y) (v.eval x y) (w.eval x y) = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    have ih : ∀ p q r : Word2, p.len + q.len + r.len < n →
        associator (p.eval x y) (q.eval x y) (r.eval x y) = 0 :=
      fun p q r hlt ↦ ihn _ hlt p q r rfl
    intro u v w hn
    cases u with
    | var b₀ => exact artin_step_one_var x y ih v.len b₀ v w rfl hn
    | mul u₁ u₂ =>
      have := v.len_pos; have := w.len_pos
      simp only [Word2.len_mul] at hn
      obtain ⟨b₁, u', hu'len, hu'ev⟩ := word2_left_split x y ih u₁ u₂ (by omega)
      rw [hu'ev]
      let z₁ := (Word2.var b₁).eval x y
      have hcoc := associator_cocycle z₁ (u'.eval x y) (v.eval x y) (w.eval x y)
      have ht1 := ih u' v w (by omega)
      have ht3 := artin_step_one_var x y ih (Word2.mul u' v).len b₁ (.mul u' v) w rfl
        (by simp only [Word2.len_mul]; omega)
      have ht4 := artin_step_one_var x y ih u'.len b₁ u' (.mul v w) rfl
        (by simp only [Word2.len_mul]; omega)
      have ht5 := ih (.var b₁) u' v (by simp only [Word2.len_var]; omega)
      rw [Word2.eval_mul] at ht3 ht4
      rw [ht1, ht3, ht4, ht5, mul_zero, zero_mul, zero_sub, add_zero, sub_zero, add_zero,
        neg_eq_zero] at hcoc
      exact hcoc

/-- **Artin's two-generator associativity theorem** (associator form): in any non-unital
alternative ring `A` of arbitrary characteristic, the associator vanishes on every triple of
elements in `NonUnitalSubring.closure ({x, y} : Set A)`. -/
theorem associator_eq_zero_of_mem_closure_pair {x y a b c : A}
    (ha : a ∈ NonUnitalSubring.closure ({x, y} : Set A))
    (hb : b ∈ NonUnitalSubring.closure ({x, y} : Set A))
    (hc : c ∈ NonUnitalSubring.closure ({x, y} : Set A)) :
    associator a b c = 0 := by
  refine associator_eq_zero_of_mem_addSubgroup_closure ?_
    (closure_pair_le_word2_addSubgroup x y ha) (closure_pair_le_word2_addSubgroup x y hb)
    (closure_pair_le_word2_addSubgroup x y hc)
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  exact artin_word2_associator_eq_zero x y _ u v w rfl

/-- **Artin's two-generator associativity theorem** (multiplication form): any three elements of
`NonUnitalSubring.closure ({x, y} : Set A)` in a non-unital alternative ring associate. -/
theorem mul_assoc_of_mem_closure_pair {x y a b c : A}
    (ha : a ∈ NonUnitalSubring.closure ({x, y} : Set A))
    (hb : b ∈ NonUnitalSubring.closure ({x, y} : Set A))
    (hc : c ∈ NonUnitalSubring.closure ({x, y} : Set A)) :
    a * b * c = a * (b * c) :=
  sub_eq_zero.mp (associator_eq_zero_of_mem_closure_pair ha hb hc)

/-- The non-unital subring `NonUnitalSubring.closure ({x, y} : Set A)` generated by any two
elements of a non-unital alternative ring is an associative `NonUnitalRing`. -/
instance instNonUnitalRingClosurePair (x y : A) :
    NonUnitalRing (NonUnitalSubring.closure ({x, y} : Set A)) where
  __ := (inferInstance : NonUnitalNonAssocRing (NonUnitalSubring.closure ({x, y} : Set A)))
  mul_assoc a b c := Subtype.ext (mul_assoc_of_mem_closure_pair a.property b.property c.property)

private lemma mul_mem_rightMulPow_addSubgroup_closure (x : A) {a b : A}
    (ha : a ∈ AddSubgroup.closure (Set.range (rightMulPow x)))
    (hb : b ∈ AddSubgroup.closure (Set.range (rightMulPow x))) :
    a * b ∈ AddSubgroup.closure (Set.range (rightMulPow x)) := by
  induction ha using AddSubgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨m, rfl⟩ := hu
    induction hb using AddSubgroup.closure_induction with
    | mem _ hv =>
      obtain ⟨n, rfl⟩ := hv
      rw [IsPowerAssociative.rightMulPow_mul]
      exact AddSubgroup.subset_closure ⟨m + n + 1, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | neg _ _ ih => rw [mul_neg]; exact neg_mem ih
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | neg _ _ ih => rw [neg_mul]; exact neg_mem ih

private lemma mul_comm_of_mem_rightMulPow_closure (x : A) {a b : A}
    (ha : a ∈ AddSubgroup.closure (Set.range (rightMulPow x)))
    (hb : b ∈ AddSubgroup.closure (Set.range (rightMulPow x))) :
    a * b = b * a := by
  induction ha using AddSubgroup.closure_induction generalizing b with
  | mem _ hu =>
    obtain ⟨m, rfl⟩ := hu
    induction hb using AddSubgroup.closure_induction with
    | mem _ hv => obtain ⟨n, rfl⟩ := hv; exact rightMulPow_mul_comm x m n
    | zero => rw [mul_zero, zero_mul]
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | neg _ _ ih => rw [mul_neg, neg_mul, ih]
  | zero => rw [zero_mul, mul_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁ hb, ih₂ hb]
  | neg _ _ ih => rw [neg_mul, mul_neg, ih hb]

/-- Any two elements in the single-generator non-unital subring
`NonUnitalSubring.closure ({x} : Set A)` of an alternative ring commute. -/
theorem mul_comm_of_mem_closure_singleton {x a b : A}
    (ha : a ∈ NonUnitalSubring.closure ({x} : Set A))
    (hb : b ∈ NonUnitalSubring.closure ({x} : Set A)) :
    a * b = b * a := by
  let S : NonUnitalSubring A :=
    { AddSubgroup.closure (Set.range (rightMulPow x)) with
      mul_mem' := mul_mem_rightMulPow_addSubgroup_closure x }
  have hle : NonUnitalSubring.closure ({x} : Set A) ≤ S :=
    NonUnitalSubring.closure_le.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact AddSubgroup.subset_closure ⟨0, rightMulPow_zero z⟩
  exact mul_comm_of_mem_rightMulPow_closure x (hle ha) (hle hb)

/-- The non-unital subring `NonUnitalSubring.closure ({x} : Set A)` generated by a single element
of an alternative ring is a commutative associative `NonUnitalCommRing`. -/
instance instNonUnitalCommRingClosureSingleton (x : A) :
    NonUnitalCommRing (NonUnitalSubring.closure ({x} : Set A)) where
  __ := (inferInstance : NonUnitalNonAssocRing (NonUnitalSubring.closure ({x} : Set A)))
  mul_assoc a b c := by
    have hsub : NonUnitalSubring.closure ({x} : Set A) ≤
        NonUnitalSubring.closure ({x, x} : Set A) := NonUnitalSubring.closure_mono (by simp)
    exact Subtype.ext (mul_assoc_of_mem_closure_pair (hsub a.property) (hsub b.property)
        (hsub c.property))
  mul_comm a b := Subtype.ext (mul_comm_of_mem_closure_singleton a.property b.property)

end ArtinNonUnital

section ArtinUnitalHelpers

variable {A : Type*} [NonAssocRing A]

private lemma mem_subring_closure_iff_exists_zsmul_one_add {s : Set A} {u : A}
    (hu : u ∈ Subring.closure s) :
    ∃ (k : ℤ) (c : A), c ∈ NonUnitalSubring.closure s ∧ u = k • (1 : A) + c := by
  induction hu using Subring.closure_induction with
  | mem z hz => exact ⟨0, z, NonUnitalSubring.subset_closure hz, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, 0, zero_mem _, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, c₁, hc₁, rfl⟩ := ih₁; obtain ⟨k₂, c₂, hc₂, rfl⟩ := ih₂
    exact ⟨k₁ + k₂, c₁ + c₂, add_mem hc₁ hc₂, by rw [add_zsmul]; abel⟩
  | neg _ _ ih =>
    obtain ⟨k, c, hc, rfl⟩ := ih
    exact ⟨-k, -c, neg_mem hc, by rw [neg_zsmul]; abel⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, c₁, hc₁, rfl⟩ := ih₁; obtain ⟨k₂, c₂, hc₂, rfl⟩ := ih₂
    refine ⟨k₁ * k₂, k₁ • c₂ + k₂ • c₁ + c₁ * c₂,
      add_mem (add_mem (zsmul_mem hc₂ k₁) (zsmul_mem hc₁ k₂)) (mul_mem hc₁ hc₂), ?_⟩
    rw [add_mul, mul_add, mul_add, zsmul_mul_left_eq, mul_zsmul_right_eq, one_mul, ← mul_smul,
      zsmul_mul_left_eq, one_mul, mul_zsmul_right_eq, mul_one]; abel

private lemma associator_zsmul_one_left (k : ℤ) (y z : A) : associator (k • (1 : A)) y z = 0 := by
  rw [associator_apply, zsmul_mul_left_eq, one_mul, zsmul_mul_left_eq, zsmul_mul_left_eq,
    one_mul, sub_self]

private lemma associator_zsmul_one_middle (x : A) (k : ℤ) (z : A) :
    associator x (k • (1 : A)) z = 0 := by
  rw [associator_apply, mul_zsmul_right_eq, mul_one, zsmul_mul_left_eq, zsmul_mul_left_eq,
    one_mul, mul_zsmul_right_eq, sub_self]

private lemma associator_zsmul_one_right (x y : A) (k : ℤ) :
    associator x y (k • (1 : A)) = 0 := by
  rw [associator_apply, mul_zsmul_right_eq, mul_one, mul_zsmul_right_eq, mul_one,
    mul_zsmul_right_eq, sub_self]

end ArtinUnitalHelpers

section ArtinUnital

variable {A : Type*} [NonAssocRing A] [IsAlternative A]

/-- **Artin's two-generator associativity theorem** (unital associator form): in any unital
alternative ring `A`, `associator a b c = 0` for all elements
`a, b, c ∈ Subring.closure ({x, y} : Set A)`. -/
theorem associator_eq_zero_of_mem_subring_closure_pair {x y a b c : A}
    (ha : a ∈ Subring.closure ({x, y} : Set A)) (hb : b ∈ Subring.closure ({x, y} : Set A))
    (hc : c ∈ Subring.closure ({x, y} : Set A)) : associator a b c = 0 := by
  obtain ⟨k₁, c₁, hc₁, rfl⟩ := mem_subring_closure_iff_exists_zsmul_one_add ha
  obtain ⟨k₂, c₂, hc₂, rfl⟩ := mem_subring_closure_iff_exists_zsmul_one_add hb
  obtain ⟨k₃, c₃, hc₃, rfl⟩ := mem_subring_closure_iff_exists_zsmul_one_add hc
  rw [TauCeti.associator_add_left, associator_zsmul_one_left, zero_add,
    TauCeti.associator_add_middle, associator_zsmul_one_middle, zero_add,
    TauCeti.associator_add_right, associator_zsmul_one_right, zero_add]
  exact associator_eq_zero_of_mem_closure_pair hc₁ hc₂ hc₃

/-- **Artin's two-generator associativity theorem** (unital multiplication form): any three
elements of `Subring.closure ({x, y} : Set A)` in a unital alternative ring associate. -/
theorem mul_assoc_of_mem_subring_closure_pair {x y a b c : A}
    (ha : a ∈ Subring.closure ({x, y} : Set A)) (hb : b ∈ Subring.closure ({x, y} : Set A))
    (hc : c ∈ Subring.closure ({x, y} : Set A)) : a * b * c = a * (b * c) :=
  sub_eq_zero.mp (associator_eq_zero_of_mem_subring_closure_pair ha hb hc)

/-- The unital subring `Subring.closure ({x, y} : Set A)` generated by any two elements of a unital
alternative ring is an associative `Ring`. -/
instance instRingSubringClosurePair (x y : A) :
    Ring (Subring.closure ({x, y} : Set A)) where
  __ := (inferInstance : NonAssocRing (Subring.closure ({x, y} : Set A)))
  mul_assoc a b c :=
      Subtype.ext (mul_assoc_of_mem_subring_closure_pair a.property b.property c.property)

/-- Any two elements in `Subring.closure ({x} : Set A)` of a unital alternative ring commute. -/
theorem mul_comm_of_mem_subring_closure_singleton {x a b : A}
    (ha : a ∈ Subring.closure ({x} : Set A)) (hb : b ∈ Subring.closure ({x} : Set A)) :
    a * b = b * a := by
  obtain ⟨k₁, c₁, hc₁, rfl⟩ := mem_subring_closure_iff_exists_zsmul_one_add ha
  obtain ⟨k₂, c₂, hc₂, rfl⟩ := mem_subring_closure_iff_exists_zsmul_one_add hb
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, zsmul_mul_left_eq,
    mul_zsmul_right_eq, one_mul, ← mul_smul, zsmul_mul_left_eq, one_mul, mul_zsmul_right_eq,
    mul_one, zsmul_mul_left_eq, mul_zsmul_right_eq, one_mul, ← mul_smul, mul_comm k₁ k₂,
    zsmul_mul_left_eq, one_mul, mul_zsmul_right_eq, mul_one,
    mul_comm_of_mem_closure_singleton hc₁ hc₂]; abel

/-- `Subring.closure ({x} : Set A)` in a unital alternative ring is a `CommRing`. -/
instance instCommRingSubringClosureSingleton (x : A) :
    CommRing (Subring.closure ({x} : Set A)) where
  __ := (inferInstance : NonAssocRing (Subring.closure ({x} : Set A)))
  mul_assoc a b c := by
    have hsub : Subring.closure ({x} : Set A) ≤ Subring.closure ({x, x} : Set A) :=
      Subring.closure_mono (by simp)
    exact Subtype.ext (mul_assoc_of_mem_subring_closure_pair (hsub a.property) (hsub b.property)
        (hsub c.property))
  mul_comm a b := Subtype.ext (mul_comm_of_mem_subring_closure_singleton a.property b.property)

end ArtinUnital

/-! ### 2. Commutator–associator identities, nuclear–associator calculus, and commutative center -/

section NuclearGeneral

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- Left multiplication by `n ∈ nucleus A` pulls out of the first slot of `associator`. -/
theorem associator_nucleus_mul_left {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    associator (n * x) y z = n * associator x y z := by
  have hleft := mem_leftNucleus_iff.mp (mem_nucleus_iff.mp hn).1
  have h := associator_cocycle n x y z
  rw [hleft (x * y) z, hleft x (y * z), hleft x y, zero_mul, add_zero, sub_zero, add_zero,
    sub_eq_zero] at h
  exact h.symm

/-- Right multiplication by `n ∈ nucleus A` pulls out of the third slot of `associator`. -/
theorem associator_mul_nucleus_right {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    associator x y (z * n) = associator x y z * n := by
  have hright := mem_rightNucleus_iff.mp (mem_nucleus_iff.mp hn).2.2
  have h := associator_cocycle x y z n
  rw [hright y z, hright (x * y) z, hright x (y * z), mul_zero, zero_sub, neg_zero, zero_add,
    zero_sub] at h
  exact sub_eq_zero.mp <| by
    calc associator x y (z * n) - associator x y z * n
        = -(-associator x y (z * n) + associator x y z * n) := by abel
      _ = 0 := by rw [h, neg_zero]

end NuclearGeneral

section NuclearAndCenterAlternative

variable {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]

/-- **Bruck–Kleinfeld commutator–associator identity**:
`(x * y) * r - r * (x * y) - x * (y * r - r * y) - (x * r - r * x) * y =
(3 : ℕ) • associator x y r`. -/
theorem commutator_mul_sub_eq_three_nsmul_associator (x y r : A) :
    (x * y) * r - r * (x * y) - x * (y * r - r * y) - (x * r - r * x) * y =
      (3 : ℕ) • associator x y r := by
  have hexp : (x * y) * r - r * (x * y) - x * (y * r - r * y) - (x * r - r * x) * y =
      associator x y r - associator x r y + associator r x y := by
    simp only [associator_apply, mul_sub, sub_mul]; abel
  rw [hexp, associator_swap_right x y r, associator_cycle_right x y r]
  simp only [succ_nsmul, zero_nsmul, zero_add]; abel

/-- In an alternative ring, `associator (x * n) y z = n * associator x y z` for `n ∈ nucleus A`. -/
theorem associator_mul_nucleus_left {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    associator (x * n) y z = n * associator x y z := by
  have hleft := mem_leftNucleus_iff.mp (mem_nucleus_iff.mp hn).1
  have hmid := mem_middleNucleus_iff.mp (mem_nucleus_iff.mp hn).2.1
  have h := associator_cocycle x n y z
  rw [hleft y z, hmid x (y * z), hmid x y, mul_zero, zero_mul, zero_sub, sub_zero, add_zero] at h
  have hxn : associator (x * n) y z = associator x (n * y) z :=
    sub_eq_zero.mp <| by
      calc associator (x * n) y z - associator x (n * y) z
          = -(-associator (x * n) y z + associator x (n * y) z) := by abel
        _ = 0 := by rw [h, neg_zero]
  rw [hxn, ← associator_cycle_left x (n * y) z, associator_nucleus_mul_left hn y z x,
    associator_cycle_left x y z]

/-- In an alternative ring, `associator (x * n) y z = associator x y z * n` for `n ∈ nucleus A`. -/
theorem associator_mul_nucleus_left_eq_mul_right {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    associator (x * n) y z = associator x y z * n := by
  rw [← associator_cycle_left (x * n) y z, associator_mul_nucleus_right hn y z x,
    associator_cycle_left x y z]

/-- Every nuclear element `n ∈ nucleus A` commutes with every associator in an alternative ring. -/
theorem nucleus_mul_associator_eq_associator_mul {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    n * associator x y z = associator x y z * n := by
  rw [← associator_mul_nucleus_left hn x y z, associator_mul_nucleus_left_eq_mul_right hn x y z]

/-- In an alternative ring, `associator (n * x) y z = associator x y z * n` for `n ∈ nucleus A`. -/
theorem associator_nucleus_mul_left_eq_mul_right {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    associator (n * x) y z = associator x y z * n := by
  rw [associator_nucleus_mul_left hn x y z, nucleus_mul_associator_eq_associator_mul hn x y z]

/-- In an alternative ring, `[A, N(A)] ⊆ N(A)`: `x * n - n * x ∈ nucleus A` for `n ∈ nucleus A`. -/
theorem commutator_nucleus_mem_nucleus {n : A} (hn : n ∈ nucleus A) (x : A) :
    x * n - n * x ∈ nucleus A := by
  rw [← leftNucleus_eq_nucleus A, mem_leftNucleus_iff]; intro y z
  rw [associator_sub_1, associator_mul_nucleus_left hn, associator_nucleus_mul_left hn, sub_self]

/-- Symmetric form: `n * x - x * n ∈ nucleus A` for `n ∈ nucleus A` in an alternative ring. -/
theorem commutator_nucleus_left_mem_nucleus {n : A} (hn : n ∈ nucleus A) (x : A) :
    n * x - x * n ∈ nucleus A := by
  simpa only [neg_sub] using neg_mem (commutator_nucleus_mem_nucleus hn x)

variable (A) in
/-- The *commutative center subring* `commCenterSubring A` of a non-unital alternative ring `A`,
with carrier `{z : A | ∀ x : A, z * x = x * z}`. -/
def commCenterSubring : NonUnitalSubring A where
  carrier := {z : A | ∀ x : A, z * x = x * z}
  mul_mem' {c d} hc hd x := by
    have h3 : (3 : ℕ) • associator d x c = 0 := by
      have hid := commutator_mul_sub_eq_three_nsmul_associator d x c
      rw [← hc (d * x), ← hc x, hc d] at hid
      simp only [sub_self, mul_zero, zero_mul] at hid
      exact hid.symm
    have h3' : (3 : ℕ) • associator c d x = 0 := by rwa [associator_cycle_left c d x] at h3
    have hid := commutator_mul_sub_eq_three_nsmul_associator c d x
    rw [hd x, hc x, h3'] at hid
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hid
    exact sub_eq_zero.mp hid
  zero_mem' x := by rw [zero_mul, mul_zero]
  add_mem' {c d} hc hd x := by rw [add_mul, mul_add, hc x, hd x]
  neg_mem' {c} hc x := by rw [neg_mul, mul_neg, hc x]

/-- Carrier set definition of `NonAssocRing.commCenterSubring`. -/
theorem commCenterSubring_def :
    (commCenterSubring A : Set A) = {z : A | ∀ x : A, z * x = x * z} := (rfl)

/-- Membership characterization for `NonAssocRing.commCenterSubring`. -/
@[simp, grind =]
theorem mem_commCenterSubring_iff {z : A} :
    z ∈ commCenterSubring A ↔ ∀ x : A, z * x = x * z := Iff.rfl

/-- Compatibility between `commCenterSubring A` and `commCenter R A`. -/
theorem mem_commCenterSubring_iff_mem_commCenter (R : Type*) [Semiring R] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {z : A} :
    z ∈ commCenterSubring A ↔ z ∈ commCenter R A :=
  mem_commCenterSubring_iff.trans mem_commCenter_iff.symm

variable (A) in
/-- Carrier equality `(commCenterSubring A : Set A) = (commCenter ℤ A : Set A)`. -/
theorem coe_commCenterSubring_eq_commCenter_int :
    (commCenterSubring A : Set A) = (commCenter ℤ A : Set A) :=
  Set.ext fun _ ↦ mem_commCenterSubring_iff_mem_commCenter ℤ

/-- `commCenterSubring A` is a commutative non-unital ring. -/
instance instNonUnitalNonAssocCommRingCommCenterSubring :
    NonUnitalNonAssocCommRing (commCenterSubring A) where
  __ := (inferInstance : NonUnitalNonAssocRing (commCenterSubring A))
  mul_comm a b := Subtype.ext (mem_commCenterSubring_iff.mp a.property b.val)

variable (A) in
/-- `assocCenter A` is contained in `commCenterSubring A`. -/
theorem assocCenter_le_commCenterSubring : assocCenter A ≤ commCenterSubring A :=
  fun _ hc ↦ (mem_assocCenter_iff.mp hc).2

variable (A) in
/-- In a `3`-torsion-free alternative ring, `commCenterSubring A = assocCenter A`. -/
theorem commCenterSubring_eq_assocCenter_of_three_torsion_free
    (h3 : ∀ x : A, (3 : ℕ) • x = 0 → x = 0) :
    commCenterSubring A = assocCenter A := by
  refine le_antisymm (fun c hc ↦ ?_) (assocCenter_le_commCenterSubring A)
  have hc' := mem_commCenterSubring_iff.mp hc
  rw [mem_assocCenter_iff, ← rightNucleus_eq_nucleus A, mem_rightNucleus_iff]
  refine ⟨fun x y ↦ h3 _ ?_, hc'⟩
  have hid := commutator_mul_sub_eq_three_nsmul_associator x y c
  rw [← hc' (x * y), ← hc' y, ← hc' x] at hid
  simp only [sub_self, mul_zero, zero_mul] at hid
  exact hid.symm

end NuclearAndCenterAlternative

/-! ### 3. Kleinfeld's four-variable alternating function and 1953 commutator theorem -/

section KleinfeldLinearity

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- **Kleinfeld's four-variable function** on a nonassociative ring `A`, defined by
`kleinfeld w x y z = associator (w * x) y z - x * associator w y z - associator x y z * w`. -/
def kleinfeld (w x y z : A) : A :=
  associator (w * x) y z - x * associator w y z - associator x y z * w

/-- Explicit defining formula for `NonAssocRing.kleinfeld`. -/
theorem kleinfeld_def (w x y z : A) :
    kleinfeld w x y z = associator (w * x) y z - x * associator w y z - associator x y z * w :=
  (rfl)

/-- Additivity of `kleinfeld` in each argument. -/
theorem kleinfeld_add_1 (w₁ w₂ x y z : A) :
    kleinfeld (w₁ + w₂) x y z = kleinfeld w₁ x y z + kleinfeld w₂ x y z := by
  simp only [kleinfeld_def, add_mul, mul_add, TauCeti.associator_add_left]; abel

theorem kleinfeld_add_2 (w x₁ x₂ y z : A) :
    kleinfeld w (x₁ + x₂) y z = kleinfeld w x₁ y z + kleinfeld w x₂ y z := by
  simp only [kleinfeld_def, mul_add, add_mul, TauCeti.associator_add_left]; abel

theorem kleinfeld_add_3 (w x y₁ y₂ z : A) :
    kleinfeld w x (y₁ + y₂) z = kleinfeld w x y₁ z + kleinfeld w x y₂ z := by
  simp only [kleinfeld_def, TauCeti.associator_add_middle, mul_add, add_mul]; abel

theorem kleinfeld_add_4 (w x y z₁ z₂ : A) :
    kleinfeld w x y (z₁ + z₂) = kleinfeld w x y z₁ + kleinfeld w x y z₂ := by
  simp only [kleinfeld_def, TauCeti.associator_add_right, mul_add, add_mul]; abel

@[simp, grind =] theorem kleinfeld_zero_1 (x y z : A) : kleinfeld 0 x y z = 0 := by
  simp [kleinfeld_def]

@[simp, grind =] theorem kleinfeld_zero_2 (w y z : A) : kleinfeld w 0 y z = 0 := by
  simp [kleinfeld_def]

@[simp, grind =] theorem kleinfeld_zero_3 (w x z : A) : kleinfeld w x 0 z = 0 := by
  simp [kleinfeld_def]

@[simp, grind =] theorem kleinfeld_zero_4 (w x y : A) : kleinfeld w x y 0 = 0 := by
  simp [kleinfeld_def]

@[simp, grind =]
theorem kleinfeld_neg_1 (w x y z : A) : kleinfeld (-w) x y z = -kleinfeld w x y z := by
  simp only [kleinfeld_def, neg_mul, mul_neg, associator_neg_1]; abel

@[simp, grind =]
theorem kleinfeld_neg_2 (w x y z : A) : kleinfeld w (-x) y z = -kleinfeld w x y z := by
  simp only [kleinfeld_def, neg_mul, mul_neg, associator_neg_1]; abel

@[simp, grind =]
theorem kleinfeld_neg_3 (w x y z : A) : kleinfeld w x (-y) z = -kleinfeld w x y z := by
  simp only [kleinfeld_def, associator_neg_2, mul_neg, neg_mul]; abel

@[simp, grind =]
theorem kleinfeld_neg_4 (w x y z : A) : kleinfeld w x y (-z) = -kleinfeld w x y z := by
  simp only [kleinfeld_def, associator_neg_3, mul_neg, neg_mul]; abel

theorem kleinfeld_sub_1 (w₁ w₂ x y z : A) :
    kleinfeld (w₁ - w₂) x y z = kleinfeld w₁ x y z - kleinfeld w₂ x y z := by
  rw [sub_eq_add_neg, kleinfeld_add_1, kleinfeld_neg_1, ← sub_eq_add_neg]

theorem kleinfeld_sub_2 (w x₁ x₂ y z : A) :
    kleinfeld w (x₁ - x₂) y z = kleinfeld w x₁ y z - kleinfeld w x₂ y z := by
  rw [sub_eq_add_neg, kleinfeld_add_2, kleinfeld_neg_2, ← sub_eq_add_neg]

theorem kleinfeld_sub_3 (w x y₁ y₂ z : A) :
    kleinfeld w x (y₁ - y₂) z = kleinfeld w x y₁ z - kleinfeld w x y₂ z := by
  rw [sub_eq_add_neg, kleinfeld_add_3, kleinfeld_neg_3, ← sub_eq_add_neg]

theorem kleinfeld_sub_4 (w x y z₁ z₂ : A) :
    kleinfeld w x y (z₁ - z₂) = kleinfeld w x y z₁ - kleinfeld w x y z₂ := by
  rw [sub_eq_add_neg, kleinfeld_add_4, kleinfeld_neg_4, ← sub_eq_add_neg]

theorem kleinfeld_smul_1 {R : Type*} [Semiring R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : R) (w x y z : A) :
    kleinfeld (r • w) x y z = r • kleinfeld w x y z := by
  simp only [kleinfeld_def, smul_mul_assoc, mul_smul_comm, TauCeti.associator_smul_left, smul_sub]

theorem kleinfeld_smul_2 {R : Type*} [Semiring R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : R) (w x y z : A) :
    kleinfeld w (r • x) y z = r • kleinfeld w x y z := by
  simp only [kleinfeld_def, smul_mul_assoc, mul_smul_comm, TauCeti.associator_smul_left, smul_sub]

theorem kleinfeld_smul_3 {R : Type*} [Semiring R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : R) (w x y z : A) :
    kleinfeld w x (r • y) z = r • kleinfeld w x y z := by
  simp only [kleinfeld_def, smul_mul_assoc, mul_smul_comm, TauCeti.associator_smul_middle,
    smul_sub]

theorem kleinfeld_smul_4 {R : Type*} [Semiring R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : R) (w x y z : A) :
    kleinfeld w x y (r • z) = r • kleinfeld w x y z := by
  simp only [kleinfeld_def, smul_mul_assoc, mul_smul_comm, TauCeti.associator_smul_right, smul_sub]

end KleinfeldLinearity

section KleinfeldAlternative

variable {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]

private lemma associator_mul_self_middle_left (p u v : A) :
    associator p (p * u) v = associator p u v * p := by
  rw [associator_mul_middle_left, associator_mul_self_left]; abel

private lemma associator_mul_self_middle_inner (p u v : A) :
    associator p (u * p) v = p * associator p u v := by
  rw [associator_swap_right p v (u * p), associator_mul_right_self p v u,
    associator_swap_right p u v, mul_neg, neg_neg]

/-- Diagonal vanishing of `kleinfeld` in slots `1` and `2`: `kleinfeld x x y z = 0`. -/
@[simp, grind =] theorem kleinfeld_self_12 (x y z : A) : kleinfeld x x y z = 0 := by
  rw [kleinfeld_def, associator_mul_self_left]; abel

/-- Diagonal vanishing of `kleinfeld` in slots `2` and `3`: `kleinfeld w x x z = 0`. -/
@[simp, grind =] theorem kleinfeld_self_23 (w x z : A) : kleinfeld w x x z = 0 := by
  rw [kleinfeld_def, ← associator_cycle_left w x z, ← associator_cycle_left (w * x) x z,
    associator_mul_right_self x z w, associator_cycle_left w x z, associator_self_left,
    zero_mul, sub_zero, sub_self]

/-- Diagonal vanishing of `kleinfeld` in slots `3` and `4`: `kleinfeld w x y y = 0`. -/
@[simp, grind =] theorem kleinfeld_self_34 (w x y : A) : kleinfeld w x y y = 0 := by
  simp only [kleinfeld_def, associator_self_right, mul_zero, zero_mul, sub_zero]

/-- Polarized skew-symmetry of `kleinfeld` in slots `1` and `2`. -/
theorem kleinfeld_add_swap_12 (w x y z : A) : kleinfeld w x y z + kleinfeld x w y z = 0 := by
  have h := kleinfeld_self_12 (w + x) y z
  rw [kleinfeld_add_1, kleinfeld_add_2, kleinfeld_add_2, kleinfeld_self_12, kleinfeld_self_12,
    zero_add, add_zero] at h
  exact h

/-- Swapping slots `1` and `2` negates `kleinfeld`. -/
theorem kleinfeld_swap_12 (w x y z : A) : kleinfeld x w y z = -kleinfeld w x y z :=
  eq_neg_of_add_eq_zero_left (kleinfeld_add_swap_12 x w y z)

/-- Polarized skew-symmetry of `kleinfeld` in slots `2` and `3`. -/
theorem kleinfeld_add_swap_23 (w x y z : A) : kleinfeld w x y z + kleinfeld w y x z = 0 := by
  have h := kleinfeld_self_23 w (x + y) z
  rw [kleinfeld_add_2, kleinfeld_add_3, kleinfeld_add_3, kleinfeld_self_23, kleinfeld_self_23,
    zero_add, add_zero] at h
  exact h

/-- Swapping slots `2` and `3` negates `kleinfeld`. -/
theorem kleinfeld_swap_23 (w x y z : A) : kleinfeld w y x z = -kleinfeld w x y z :=
  eq_neg_of_add_eq_zero_left (kleinfeld_add_swap_23 w y x z)

/-- Polarized skew-symmetry of `kleinfeld` in slots `3` and `4`. -/
theorem kleinfeld_add_swap_34 (w x y z : A) : kleinfeld w x y z + kleinfeld w x z y = 0 := by
  have h := kleinfeld_self_34 w x (y + z)
  rw [kleinfeld_add_3, kleinfeld_add_4, kleinfeld_add_4, kleinfeld_self_34, kleinfeld_self_34,
    zero_add, add_zero] at h
  exact h

/-- Swapping slots `3` and `4` negates `kleinfeld`. -/
theorem kleinfeld_swap_34 (w x y z : A) : kleinfeld w x z y = -kleinfeld w x y z :=
  eq_neg_of_add_eq_zero_left (kleinfeld_add_swap_34 w x z y)

@[simp, grind =] theorem kleinfeld_self_13 (x y z : A) : kleinfeld x y x z = 0 := by
  rw [kleinfeld_swap_12 y x x z, kleinfeld_self_23, neg_zero]

@[simp, grind =] theorem kleinfeld_self_24 (w x y : A) : kleinfeld w x y x = 0 := by
  rw [kleinfeld_swap_34 w x x y, kleinfeld_self_23, neg_zero]

@[simp, grind =] theorem kleinfeld_self_14 (x y z : A) : kleinfeld x y z x = 0 := by
  rw [kleinfeld_swap_12 y x z x, kleinfeld_self_24, neg_zero]

/-- Swapping slots `1` and `3` negates `kleinfeld`. -/
theorem kleinfeld_swap_13 (w x y z : A) : kleinfeld y x w z = -kleinfeld w x y z := by
  rw [kleinfeld_swap_12 x y w z, kleinfeld_swap_23 x w y z, kleinfeld_swap_12 w x y z, neg_neg]

/-- Swapping slots `2` and `4` negates `kleinfeld`. -/
theorem kleinfeld_swap_24 (w x y z : A) : kleinfeld w z y x = -kleinfeld w x y z := by
  rw [kleinfeld_swap_23 w y z x, kleinfeld_swap_34 w y x z, kleinfeld_swap_23 w x y z, neg_neg]

/-- Swapping slots `1` and `4` negates `kleinfeld`. -/
theorem kleinfeld_swap_14 (w x y z : A) : kleinfeld z x y w = -kleinfeld w x y z := by
  rw [kleinfeld_swap_13 y x z w, kleinfeld_swap_34 y x w z, kleinfeld_swap_13 w x y z, neg_neg]

/-- Double transposition `(1 3)(2 4)` preserves `kleinfeld`. -/
theorem kleinfeld_perm_13_24 (w x y z : A) : kleinfeld w x y z = kleinfeld y z w x := by
  rw [kleinfeld_swap_13 w z y x, kleinfeld_swap_24 w x y z, neg_neg]

/-- Behavior of `kleinfeld` on the opposite alternative ring `Aᵐᵒᵖ`. -/
theorem kleinfeld_op (w x y z : A) :
    kleinfeld (MulOpposite.op w) (MulOpposite.op x) (MulOpposite.op y) (MulOpposite.op z) =
      -MulOpposite.op (kleinfeld w x y z) := by
  apply MulOpposite.unop_injective
  have h12 := kleinfeld_add_swap_12 w x y z
  simp only [kleinfeld_def, ← MulOpposite.op_mul, associator_op, MulOpposite.unop_sub,
    MulOpposite.unop_neg, MulOpposite.unop_mul, MulOpposite.unop_op] at h12 ⊢
  rw [associator_swap_outer (x * w) y z, associator_swap_outer w y z, associator_swap_outer x y z,
    neg_neg, neg_neg, neg_neg]
  exact sub_eq_zero.mp <| by
    calc associator (x * w) y z - associator w y z * x - w * associator x y z -
            -(associator (w * x) y z - x * associator w y z - associator x y z * w)
        = (associator (w * x) y z - x * associator w y z - associator x y z * w) +
            (associator (x * w) y z - w * associator x y z - associator w y z * x) := by abel
      _ = 0 := h12

/-- **Kleinfeld's Identity (I)**: in any non-unital alternative ring of arbitrary characteristic,
`p * kleinfeld p q r s = kleinfeld p q (p * r) s + associator p q s * (p * r - r * p)`. -/
theorem mul_kleinfeld_self (p q r s : A) :
    p * kleinfeld p q r s = kleinfeld p q (p * r) s + associator p q s * (p * r - r * p) := by
  have h1 : kleinfeld (p * r) p q s - kleinfeld p q (p * r) s = 0 := by
    rw [kleinfeld_swap_12 p (p * r) q s, kleinfeld_swap_23 p q (p * r) s, neg_neg, sub_self]
  have h2 := kleinfeld_add_swap_12 p q (r * p) s
  have h3 := kleinfeld_add_swap_12 p q s (r * p)
  have h4 : kleinfeld p (r * p) q s + kleinfeld q (r * p) p s = 0 := by
    rw [kleinfeld_swap_13 p (r * p) q s, add_neg_cancel]
  have h5 : kleinfeld p s q (r * p) + kleinfeld q s p (r * p) = 0 := by
    rw [kleinfeld_swap_13 p s q (r * p), add_neg_cancel]
  have h6 := associator_cocycle p s q (r * p)
  have h7 : p * (kleinfeld p q r s + kleinfeld q p r s) = 0 := by
    rw [kleinfeld_add_swap_12, mul_zero]
  have h8 : p * (kleinfeld p q s r + kleinfeld q p s r) = 0 := by
    rw [kleinfeld_add_swap_12, mul_zero]
  have h9 : p * (kleinfeld p s q r + kleinfeld q s p r) = 0 := by
    rw [kleinfeld_swap_13 p s q r, add_neg_cancel, mul_zero]
  have h10 : p * (kleinfeld p q r s + kleinfeld p r q s) = 0 := by
    rw [kleinfeld_add_swap_23, mul_zero]
  have h11 : p * (kleinfeld q r p s - kleinfeld r p q s) = 0 := by
    rw [kleinfeld_swap_12 r q p s, kleinfeld_swap_23 r p q s, neg_neg, sub_self, mul_zero]
  have h12 := congrArg (p * ·) (associator_cocycle p s q r)
  rw [mul_zero] at h12
  simp only [kleinfeld_def] at h1 h2 h3 h4 h5 h7 h8 h9 h10 h11
  rw [IsFlexible.flexible p r, associator_mul_self_middle_left p r s] at h1
  rw [associator_mul_self_middle_inner p r s] at h2
  rw [associator_mul_right_self p s r, associator_swap_right p r s,
    associator_swap_right (p * q) (r * p) s, associator_swap_right (q * p) (r * p) s,
    associator_swap_right q (r * p) s] at h3
  rw [associator_swap_left q (r * p) s, associator_swap_left p (r * p) s,
    associator_mul_self_middle_inner p r s, associator_swap_left p q s,
    associator_swap_left p (q * (r * p)) s] at h4
  rw [associator_mul_right_self p q r, associator_swap_left q (p * s) (r * p),
    associator_swap_left q s (r * p), associator_swap_right q (r * p) s,
    associator_swap_left p (q * s) (r * p), associator_mul_right_self p (q * s) r,
    associator_swap_left p q (r * p), associator_mul_right_self p q r,
    associator_swap_left p s (r * p), associator_mul_right_self p s r,
    associator_swap_right p r s] at h5
  rw [associator_swap_left q s (r * p), associator_swap_right q (r * p) s,
    associator_swap_left q (p * s) (r * p), associator_mul_right_self p (s * q) r,
    associator_swap_right p (q * (r * p)) s, associator_swap_right p q s] at h6
  rw [associator_swap_right (p * q) r s, associator_swap_right (q * p) r s,
    associator_swap_right p r s, associator_swap_right q r s] at h8
  rw [associator_swap_left q (p * s) r, associator_swap_left q s r,
    associator_swap_right q r s, associator_swap_left p (q * s) r,
    associator_swap_left p q r, associator_swap_left p s r,
    associator_swap_right p r s] at h9
  rw [associator_swap_left q r s] at h10
  rw [associator_swap_left p (q * r) s, associator_swap_left p q s,
    associator_swap_left p r s, associator_swap_left q r s,
    associator_swap_left q (r * p) s] at h11
  rw [associator_swap_left q s r, associator_swap_right q r s,
    associator_swap_left q (p * s) r, associator_swap_right p (q * r) s,
    associator_swap_right p q s] at h12
  have hsum := congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) (congrArg₂ (· + ·) h3 h4))
      (congrArg₂ (· - ·) (congrArg₂ (· + ·) h7 h8) (congrArg₂ (· + ·) h5 h6)))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) h9 h10) (congrArg₂ (· + ·) h11 h12))
  simp only [add_zero, sub_zero] at hsum
  simp only [kleinfeld_def, associator_mul_self_middle_left p r s]
  simp only [mul_add, mul_sub, neg_mul, mul_neg] at hsum ⊢
  refine sub_eq_zero.mp ?_
  rw [← hsum]
  abel

/-- **Kleinfeld's Identity (II)** (`Aᵐᵒᵖ` dual of `mul_kleinfeld_self`):
`kleinfeld p q r s * p = kleinfeld p q (r * p) s + (p * r - r * p) * associator p q s`. -/
theorem kleinfeld_mul_self (p q r s : A) :
    kleinfeld p q r s * p = kleinfeld p q (r * p) s + (p * r - r * p) * associator p q s := by
  have hop := mul_kleinfeld_self (MulOpposite.op p) (MulOpposite.op q)
    (MulOpposite.op r) (MulOpposite.op s)
  have hpr : MulOpposite.op p * MulOpposite.op r = MulOpposite.op (r * p) := rfl
  have hrp : MulOpposite.op r * MulOpposite.op p = MulOpposite.op (p * r) := rfl
  rw [hpr, hrp, kleinfeld_op, kleinfeld_op, associator_op] at hop
  simp only [MulOpposite.unop_op] at hop
  rw [associator_swap_outer p q s, MulOpposite.op_neg, neg_neg] at hop
  have hu := congrArg MulOpposite.unop hop
  simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_add,
    MulOpposite.unop_sub, MulOpposite.unop_op] at hu
  exact sub_eq_zero.mp <| by
    have h0 := sub_eq_zero.mpr hu
    calc kleinfeld p q r s * p - (kleinfeld p q (r * p) s + (p * r - r * p) * associator p q s)
        = -(-kleinfeld p q r s * p - (-kleinfeld p q (r * p) s +
            (r * p - p * r) * associator p q s)) := by
          simp only [neg_mul, sub_mul]; abel
      _ = 0 := by rw [h0, neg_zero]

private lemma associator_moufang_left_self (p r x y : A) :
    associator ((p * r) * p) x y =
      p * (r * associator p x y) + p * (associator r x y * p) + associator p x y * (r * p) := by
  have hI := mul_kleinfeld_self p x r y
  have hperm : kleinfeld p x (p * r) y = kleinfeld (p * r) p x y := by
    rw [kleinfeld_swap_23 p (p * r) x y, kleinfeld_swap_12 (p * r) p x y, neg_neg]
  have hrp : kleinfeld p x r y = kleinfeld r p x y := by
    rw [kleinfeld_swap_23 p r x y, kleinfeld_swap_12 r p x y, neg_neg]
  have hp12 := congrArg (p * ·) (kleinfeld_add_swap_12 p r x y)
  rw [hperm, hrp] at hI
  simp only [kleinfeld_def, mul_sub, mul_add, mul_zero] at hI hp12
  exact sub_eq_zero.mp <| by
    calc associator ((p * r) * p) x y -
            (p * (r * associator p x y) + p * (associator r x y * p) + associator p x y * (r * p))
        = (p * associator (p * r) x y - p * (r * associator p x y) -
            p * (associator r x y * p) +
            (p * associator (r * p) x y - p * (p * associator r x y) -
              p * (associator p x y * r))) -
          (p * associator (r * p) x y - p * (p * associator r x y) -
            p * (associator p x y * r) -
            (associator ((p * r) * p) x y - p * associator (p * r) x y -
              associator p x y * (p * r) + (associator p x y * (p * r) -
              associator p x y * (r * p)))) := by abel
      _ = 0 := by rw [hp12, sub_eq_zero.mpr hI, sub_self]

private lemma mul_comm_moufang_sum (a b u : A) :
    (a * b) * (b * u) + (b * u) * (a * b) + (b * a) * (u * b) + (u * b) * (b * a) =
      a * ((b * b) * u) + u * ((b * b) * a) + b * ((a * u + u * a) * b) := by
  have hm1 := moufang_middle_right b u a
  have hm2 := moufang_middle_right b a u
  have ha1 : (a * b) * (b * u) - a * ((b * b) * u) = associator a b u * b := by
    rw [IsLeftAlternative.left_alt b u, ← associator_apply a b (b * u),
      associator_swap_left b a (b * u), associator_mul_self_right_inner b a u,
      associator_swap_left a b u, neg_mul, neg_neg]
  have ha2 : (u * b) * (b * a) - u * ((b * b) * a) = -(associator a b u * b) := by
    rw [IsLeftAlternative.left_alt b a, ← associator_apply u b (b * a),
      associator_swap_left b u (b * a), associator_mul_self_right_inner b u a,
      associator_cycle_left a b u]
  rw [hm1, hm2, add_mul, mul_add]
  exact sub_eq_zero.mp <| by
    calc (a * b) * (b * u) + b * (u * a * b) + b * (a * u * b) + (u * b) * (b * a) -
            (a * ((b * b) * u) + u * ((b * b) * a) + (b * (a * u * b) + b * (u * a * b)))
        = ((a * b) * (b * u) - a * ((b * b) * u)) +
            ((u * b) * (b * a) - u * ((b * b) * a)) := by abel
      _ = 0 := by rw [ha1, ha2, add_neg_cancel]

/-- **Kleinfeld's commutator-square associator formula**: for `v = a * b - b * a` and any
`y, z : A`, `associator (v * v) y z = v * kleinfeld a b y z + kleinfeld a b y z * v`. -/
theorem associator_sq_commutator_eq (a b y z : A) :
    associator ((a * b - b * a) * (a * b - b * a)) y z =
      (a * b - b * a) * kleinfeld a b y z + kleinfeld a b y z * (a * b - b * a) := by
  have hvv : (a * b - b * a) * (a * b - b * a) = (a * b) * (a * b) + (b * a) * (b * a) -
      (a * (b * b)) * a - (b * (a * a)) * b := by
    simp only [sub_mul, mul_sub, moufang_middle a b b, moufang_middle b a a]; abel
  have hab : associator (a * b) y z = kleinfeld a b y z + b * associator a y z +
      associator b y z * a := by rw [kleinfeld_def]; abel
  have hba : associator (b * a) y z = -kleinfeld a b y z + a * associator b y z +
      associator a y z * b := by rw [← kleinfeld_swap_12 a b y z, kleinfeld_def]; abel
  rw [hvv, associator_sub_1, associator_sub_1, TauCeti.associator_add_left,
    associator_mul_self_left (a * b) y z, associator_mul_self_left (b * a) y z,
    associator_moufang_left_self a (b * b) y z, associator_moufang_left_self b (a * a) y z,
    associator_mul_self_left b y z, associator_mul_self_left a y z, hab, hba]
  have hu := sub_eq_zero.mpr (mul_comm_moufang_sum a b (associator a y z))
  have hv := sub_eq_zero.mpr (mul_comm_moufang_sum b a (associator b y z))
  have h0 := congrArg₂ (· + ·) hu hv
  rw [add_zero] at h0
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_neg, neg_mul] at h0 ⊢
  refine sub_eq_zero.mp ?_
  rw [← h0]
  abel

/-- For `v = a * b - b * a`, `associator (v * v) a z = 0` for all `z : A`. -/
theorem associator_sq_commutator_left_eq_zero (a b z : A) :
    associator ((a * b - b * a) * (a * b - b * a)) a z = 0 := by
  rw [associator_sq_commutator_eq, kleinfeld_self_13, mul_zero, zero_mul, add_zero]

/-- For `v = a * b - b * a`, `associator (v * v) b z = 0` for all `z : A`. -/
theorem associator_sq_commutator_right_eq_zero (a b z : A) :
    associator ((a * b - b * a) * (a * b - b * a)) b z = 0 := by
  rw [associator_sq_commutator_eq, kleinfeld_self_23, mul_zero, zero_mul, add_zero]

/-- If `associator u x t = 0` for all `t : A`, then `kleinfeld y z x u = 0` for all `y, z : A`. -/
theorem kleinfeld_eq_zero_of_associator_eq_zero {u x : A}
    (h : ∀ t : A, associator u x t = 0) (y z : A) : kleinfeld y z x u = 0 := by
  have h' : ∀ t : A, associator t x u = 0 := fun t ↦ by
    rw [associator_swap_outer u x t, h t, neg_zero]
  rw [kleinfeld_def, h' (y * z), h' y, h' z, mul_zero, zero_mul, sub_zero, sub_zero]

/-- If `associator u x t = 0` for all `t : A`, then
`associator u (x * y) z = associator u y z * x`. -/
theorem associator_mul_middle_of_associator_eq_zero {u x : A}
    (h : ∀ t : A, associator u x t = 0) (y z : A) :
    associator u (x * y) z = associator u y z * x := by
  have hk : kleinfeld x y z u = 0 := by
    rw [kleinfeld_swap_12 y x z u, kleinfeld_swap_23 y z x u, neg_neg]
    exact kleinfeld_eq_zero_of_associator_eq_zero h y z
  rw [kleinfeld_def, associator_cycle_left u (x * y) z, associator_cycle_left u x z,
    associator_cycle_left u y z, h z, mul_zero, sub_zero, sub_eq_zero] at hk
  exact hk

/-- For `v = a * b - b * a`, `associator (v * v) (a * b) z = 0` for all `z : A`. -/
theorem associator_sq_commutator_mul_eq_zero_middle (a b z : A) :
    associator ((a * b - b * a) * (a * b - b * a)) (a * b) z = 0 := by
  rw [associator_mul_middle_of_associator_eq_zero (associator_sq_commutator_left_eq_zero a b) b z,
    associator_sq_commutator_right_eq_zero, zero_mul]

/-- **Kleinfeld's commutator-square right annihilator theorem** (`[K1, Theorem 3.1]`): for all
`a, b, y, z : A`, `associator ((a * b - b * a) * (a * b - b * a)) y z * (a * b - b * a) = 0`. -/
theorem associator_sq_commutator_mul_eq_zero (a b y z : A) :
    associator ((a * b - b * a) * (a * b - b * a)) y z * (a * b - b * a) = 0 := by
  let u := (a * b - b * a) * (a * b - b * a)
  have hu_a : ∀ t : A, associator u a t = 0 := associator_sq_commutator_left_eq_zero a b
  have hu_b : ∀ t : A, associator u b t = 0 := associator_sq_commutator_right_eq_zero a b
  have hu_ab : ∀ t : A, associator u (a * b) t = 0 :=
    associator_sq_commutator_mul_eq_zero_middle a b
  have hpol : y * kleinfeld a z b u + a * kleinfeld y z b u =
      kleinfeld a z (y * b) u + kleinfeld y z (a * b) u +
        associator a z u * (y * b - b * y) + associator y z u * (a * b - b * a) := by
    have hsum := sub_eq_zero.mpr (mul_kleinfeld_self (a + y) z b u)
    have ha := sub_eq_zero.mpr (mul_kleinfeld_self a z b u)
    have hy := sub_eq_zero.mpr (mul_kleinfeld_self y z b u)
    have h0 := congrArg₂ (· - ·) (congrArg₂ (· - ·) hsum ha) hy
    rw [sub_zero, sub_zero] at h0
    simp only [kleinfeld_add_1, kleinfeld_add_3, TauCeti.associator_add_left, add_mul, mul_add,
      mul_sub] at h0 ⊢
    refine sub_eq_zero.mp ?_
    rw [← h0]
    abel
  have hk_bu := kleinfeld_eq_zero_of_associator_eq_zero hu_b
  have hk_au := kleinfeld_eq_zero_of_associator_eq_zero hu_a
  have hk_abu := kleinfeld_eq_zero_of_associator_eq_zero hu_ab
  have hk1 : kleinfeld a z (y * b) u = 0 := by
    rw [kleinfeld_swap_12 z a (y * b) u, kleinfeld_swap_23 z (y * b) a u, neg_neg]
    exact hk_au z (y * b)
  have hazu : associator a z u = 0 := by
    rw [associator_cycle_left u a z, hu_a z]
  rw [hk_bu a z, hk_bu y z, hk1, hk_abu y z, hazu, mul_zero, mul_zero, add_zero, zero_add,
    zero_mul, zero_add, associator_cycle_left u y z] at hpol
  exact hpol.symm

/-- **Kleinfeld's commutator-square left annihilator theorem**: for all `a, b, y, z : A`,
`(a * b - b * a) * associator ((a * b - b * a) * (a * b - b * a)) y z = 0`. -/
theorem mul_associator_sq_commutator_eq_zero (a b y z : A) :
    (a * b - b * a) * associator ((a * b - b * a) * (a * b - b * a)) y z = 0 := by
  have hop := associator_sq_commutator_mul_eq_zero (MulOpposite.op b) (MulOpposite.op a)
    (MulOpposite.op z) (MulOpposite.op y)
  have hcomm : MulOpposite.op b * MulOpposite.op a - MulOpposite.op a * MulOpposite.op b =
      MulOpposite.op (a * b - b * a) := rfl
  rw [hcomm, ← MulOpposite.op_mul, associator_op] at hop
  simp only [MulOpposite.unop_op] at hop
  rw [associator_cycle_left ((a * b - b * a) * (a * b - b * a)) y z] at hop
  have hu := congrArg MulOpposite.unop hop
  simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op,
    MulOpposite.unop_zero, neg_mul, neg_eq_zero] at hu
  exact hu

/-- For any `a, b : A`, `((a * b - b * a) * (a * b - b * a)) * ((a * b - b * a) * (a * b - b * a))`
belongs to `NonAssocRing.nucleus A`. -/
theorem sq_mul_sq_commutator_mem_nucleus (a b : A) :
    let v := a * b - b * a
    (v * v) * (v * v) ∈ nucleus A := by
  intro v
  rw [← leftNucleus_eq_nucleus A, mem_leftNucleus_iff]; intro y z
  rw [associator_mul_self_left (v * v) y z, IsLeftAlternative.left_alt v,
    mul_associator_sq_commutator_eq_zero a b y z, mul_zero, ← IsRightAlternative.right_alt _ v,
    associator_sq_commutator_mul_eq_zero a b y z, zero_mul, add_zero]

/-- **Kleinfeld's commutator fourth-power nuclearity theorem**: for all `a, b : A` in a non-unital
alternative ring, `rightMulPow (a * b - b * a) 3 ∈ NonAssocRing.nucleus A`. -/
theorem fourth_pow_commutator_mem_nucleus (a b : A) :
    rightMulPow (a * b - b * a) 3 ∈ nucleus A := by
  rw [rightMulPow_three, ← IsFourthPowerAssociative.sq_mul_sq]
  exact sq_mul_sq_commutator_mem_nucleus a b

end KleinfeldAlternative

/-! ### 4. Smiley's commutative alternative theorem and Goodaire–Robinson `ZMod 3` witness -/

section CommutativeAlternative

variable {A : Type*} [NonUnitalNonAssocCommRing A] [IsAlternative A]

/-- In any commutative alternative ring, `(3 : ℕ) • associator x y z = 0`. -/
theorem three_nsmul_associator_eq_zero (x y z : A) : (3 : ℕ) • associator x y z = 0 := by
  have h := commutator_mul_sub_eq_three_nsmul_associator x y z
  rw [mul_comm (x * y) z, mul_comm y z, mul_comm x z, sub_self, sub_self, sub_self, mul_zero,
    zero_mul, sub_zero, sub_zero] at h
  exact h.symm

/-- In any commutative alternative ring, `kleinfeld w x y z = 0`. -/
@[simp, grind =]
theorem kleinfeld_eq_zero_of_comm (w x y z : A) : kleinfeld w x y z = 0 := by
  have hsym : kleinfeld x w y z = kleinfeld w x y z := by
    simp only [kleinfeld_def, mul_comm x w, mul_comm w (associator x y z),
      mul_comm (associator w y z) x]; abel
  have h2 : kleinfeld w x y z + kleinfeld w x y z = 0 := by
    have h := kleinfeld_add_swap_12 w x y z; rwa [hsym] at h
  have h3 : (3 : ℕ) • kleinfeld w x y z = 0 := by
    rw [kleinfeld_def, nsmul_sub, nsmul_sub, ← mul_nsmul_right_eq, ← nsmul_mul_left_eq,
      three_nsmul_associator_eq_zero, three_nsmul_associator_eq_zero,
      three_nsmul_associator_eq_zero, mul_zero, zero_mul, sub_zero, sub_zero]
  simp only [succ_nsmul, zero_nsmul, zero_add] at h3
  calc kleinfeld w x y z = (kleinfeld w x y z + kleinfeld w x y z) + kleinfeld w x y z := by
        rw [h2, zero_add]
    _ = 0 := h3

/-- In any commutative alternative ring, `a ↦ associator a y z` is a derivation:
`associator (a * b) y z = a * associator b y z + b * associator a y z`. -/
theorem associator_mul_eq_derivation_of_comm (a b y z : A) :
    associator (a * b) y z = a * associator b y z + b * associator a y z := by
  have h := kleinfeld_eq_zero_of_comm a b y z
  rw [kleinfeld_def, mul_comm (associator b y z) a] at h
  exact sub_eq_zero.mp <| by
    calc associator (a * b) y z - (a * associator b y z + b * associator a y z)
        = associator (a * b) y z - b * associator a y z - a * associator b y z := by abel
      _ = 0 := h

/-- In any commutative alternative ring, `associator (associator x y z) y z = 0`. -/
theorem associator_associator_self_eq_zero_of_comm (x y z : A) :
    associator (associator x y z) y z = 0 := by
  have hyz_comm : y * (z * associator x y z) = z * (y * associator x y z) := by
    have h0 : associator (y * z) x (y * z) = 0 := associator_self_outer (y * z) x
    rw [associator_mul_eq_derivation_of_comm y z x (y * z), associator_mul_right_self z x y,
      associator_cycle_right x y z, mul_comm y z, associator_mul_right_self y x z,
      associator_swap_left x y z, mul_neg, mul_neg] at h0
    exact sub_eq_zero.mp <| by
      calc y * (z * associator x y z) - z * (y * associator x y z)
          = y * (z * associator x y z) + -(z * (y * associator x y z)) := by abel
        _ = 0 := h0
  have hD_yz : associator (y * z) y z = 0 := by
    rw [associator_mul_eq_derivation_of_comm y z y z, associator_self_outer, associator_self_left,
      mul_zero, mul_zero, add_zero]
  have hf1 : associator (associator x y z) y z =
      z * (y * associator x y z) - (y * z) * associator x y z := by
    calc associator (associator x y z) y z
        = associator ((x * y) * z - x * (y * z)) y z := rfl
      _ = z * (y * associator x y z) - (y * z) * associator x y z := by
        rw [associator_sub_1, associator_mul_eq_derivation_of_comm (x * y) z y z,
          associator_mul_eq_derivation_of_comm x y y z,
          associator_mul_eq_derivation_of_comm x (y * z) y z, hD_yz, associator_self_outer,
          associator_self_left]
        simp only [mul_zero, zero_add]
  have hf2 : associator (associator x y z) y z =
      (y * z) * associator x y z - y * (z * associator x y z) := by
    calc associator (associator x y z) y z
        = associator ((y * z) * x - y * (z * x)) y z := by rw [← associator_cycle_left x y z]; rfl
      _ = (y * z) * associator x y z - y * (z * associator x y z) := by
        rw [associator_sub_1, associator_mul_eq_derivation_of_comm (y * z) x y z,
          associator_mul_eq_derivation_of_comm y (z * x) y z,
          associator_mul_eq_derivation_of_comm z x y z, hD_yz, associator_self_outer,
          associator_self_left]
        simp only [mul_zero, add_zero]
  have h2 : associator (associator x y z) y z + associator (associator x y z) y z = 0 := by
    have hs := congrArg₂ (· + ·) hf1 hf2
    calc associator (associator x y z) y z + associator (associator x y z) y z
        = (z * (y * associator x y z) - (y * z) * associator x y z) +
            ((y * z) * associator x y z - y * (z * associator x y z)) := hs
      _ = z * (y * associator x y z) - y * (z * associator x y z) := by abel
      _ = 0 := by rw [hyz_comm, sub_self]
  have h3 := three_nsmul_associator_eq_zero (associator x y z) y z
  simp only [succ_nsmul, zero_nsmul, zero_add] at h3
  calc associator (associator x y z) y z
      = (associator (associator x y z) y z + associator (associator x y z) y z) +
          associator (associator x y z) y z := by rw [h2, zero_add]
    _ = 0 := h3

/-- **Bruck–Kleinfeld–Smiley theorem**: in any commutative alternative ring,
`associator x y z * associator x y z = 0`. -/
theorem associator_sq_eq_zero_of_comm (x y z : A) :
    associator x y z * associator x y z = 0 := by
  have hpol : ∀ u : A, associator (associator x y z) u z +
      associator (associator x u z) y z = 0 := fun u ↦ by
    have h := associator_associator_self_eq_zero_of_comm x (y + u) z
    rw [TauCeti.associator_add_middle x y u z, TauCeti.associator_add_left,
      TauCeti.associator_add_middle, TauCeti.associator_add_middle,
      associator_associator_self_eq_zero_of_comm x y z,
      associator_associator_self_eq_zero_of_comm x u z, zero_add, add_zero] at h
    exact h
  have hwyz : associator y (associator x y z) z = 0 := by
    rw [associator_swap_left (associator x y z) y z,
      associator_associator_self_eq_zero_of_comm x y z, neg_zero]
  have hwxz : associator x (associator x y z) z = 0 := by
    rw [associator_swap_left (associator x y z) x z, associator_swap_left y x z,
      associator_neg_1, neg_neg, associator_associator_self_eq_zero_of_comm y x z]
  have hxy := hpol (x * y)
  have ht1 : associator (associator x y z) (x * y) z = 0 := by
    rw [associator_swap_left (x * y) (associator x y z) z,
      associator_mul_eq_derivation_of_comm x y (associator x y z) z, hwyz, hwxz,
      mul_zero, mul_zero, add_zero, neg_zero]
  have ht2 : associator (associator x (x * y) z) y z =
      associator x y z * associator x y z := by
    rw [associator_mul_self_middle_left x y z, mul_comm (associator x y z) x,
      associator_mul_eq_derivation_of_comm x (associator x y z) y z,
      associator_associator_self_eq_zero_of_comm x y z, mul_zero, zero_add]
  rw [ht1, ht2, zero_add] at hxy
  exact hxy

/-- **Smiley's cube nilpotency corollary**: `rightMulPow (associator x y z) 2 = 0` in any
commutative alternative ring. -/
theorem rightMulPow_associator_two_eq_zero_of_comm (x y z : A) :
    rightMulPow (associator x y z) 2 = 0 := by
  rw [rightMulPow_two, associator_sq_eq_zero_of_comm, mul_zero]

end CommutativeAlternative

section GoodaireRobinsonWitness

/-- **Goodaire–Robinson 7-dimensional commutative alternative `ZMod 3`-algebra**: basis
`e₁, e₂, e₃, f₁, f₂, f₃, u` over `ZMod 3` with symmetric products `e₁ * e₂ = f₃`,
`e₂ * e₃ = f₁`, `e₃ * e₁ = f₂`, `e₂ * f₂ = u`, `e₃ * f₃ = -u`, and all other basis products `0`. -/
@[ext]
structure GoodaireRobinsonZMod3 where
  /-- Coordinate of `e₁`. -/ e₁ : ZMod 3
  /-- Coordinate of `e₂`. -/ e₂ : ZMod 3
  /-- Coordinate of `e₃`. -/ e₃ : ZMod 3
  /-- Coordinate of `f₁`. -/ f₁ : ZMod 3
  /-- Coordinate of `f₂`. -/ f₂ : ZMod 3
  /-- Coordinate of `f₃`. -/ f₃ : ZMod 3
  /-- Coordinate of `u`. -/ u : ZMod 3

namespace GoodaireRobinsonZMod3

/-- Zero element of `GoodaireRobinsonZMod3`. -/
instance instZero : Zero GoodaireRobinsonZMod3 := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

@[simp] private lemma zero_e₁ : (0 : GoodaireRobinsonZMod3).e₁ = 0 := rfl

@[simp] private lemma zero_e₂ : (0 : GoodaireRobinsonZMod3).e₂ = 0 := rfl

@[simp] private lemma zero_e₃ : (0 : GoodaireRobinsonZMod3).e₃ = 0 := rfl

@[simp] private lemma zero_f₁ : (0 : GoodaireRobinsonZMod3).f₁ = 0 := rfl

@[simp] private lemma zero_f₂ : (0 : GoodaireRobinsonZMod3).f₂ = 0 := rfl

@[simp] private lemma zero_f₃ : (0 : GoodaireRobinsonZMod3).f₃ = 0 := rfl

@[simp] private lemma zero_u : (0 : GoodaireRobinsonZMod3).u = 0 := rfl

/-- Default inhabited witness `0` on `GoodaireRobinsonZMod3`. -/
instance instInhabited : Inhabited GoodaireRobinsonZMod3 := ⟨0⟩

/-- Coordinatewise addition on `GoodaireRobinsonZMod3`. -/
instance instAdd : Add GoodaireRobinsonZMod3 :=
  ⟨fun x y ↦ ⟨x.e₁ + y.e₁, x.e₂ + y.e₂, x.e₃ + y.e₃, x.f₁ + y.f₁, x.f₂ + y.f₂, x.f₃ + y.f₃,
    x.u + y.u⟩⟩

@[simp] private lemma add_e₁ (x y : GoodaireRobinsonZMod3) : (x + y).e₁ = x.e₁ + y.e₁ := rfl

@[simp] private lemma add_e₂ (x y : GoodaireRobinsonZMod3) : (x + y).e₂ = x.e₂ + y.e₂ := rfl

@[simp] private lemma add_e₃ (x y : GoodaireRobinsonZMod3) : (x + y).e₃ = x.e₃ + y.e₃ := rfl

@[simp] private lemma add_f₁ (x y : GoodaireRobinsonZMod3) : (x + y).f₁ = x.f₁ + y.f₁ := rfl

@[simp] private lemma add_f₂ (x y : GoodaireRobinsonZMod3) : (x + y).f₂ = x.f₂ + y.f₂ := rfl

@[simp] private lemma add_f₃ (x y : GoodaireRobinsonZMod3) : (x + y).f₃ = x.f₃ + y.f₃ := rfl

@[simp] private lemma add_u (x y : GoodaireRobinsonZMod3) : (x + y).u = x.u + y.u := rfl

/-- Coordinatewise negation on `GoodaireRobinsonZMod3`. -/
instance instNeg : Neg GoodaireRobinsonZMod3 :=
  ⟨fun x ↦ ⟨-x.e₁, -x.e₂, -x.e₃, -x.f₁, -x.f₂, -x.f₃, -x.u⟩⟩

/-- Coordinatewise subtraction on `GoodaireRobinsonZMod3`. -/
instance instSub : Sub GoodaireRobinsonZMod3 :=
  ⟨fun x y ↦ ⟨x.e₁ - y.e₁, x.e₂ - y.e₂, x.e₃ - y.e₃, x.f₁ - y.f₁, x.f₂ - y.f₂, x.f₃ - y.f₃,
    x.u - y.u⟩⟩

/-- Coordinatewise scalar action on `GoodaireRobinsonZMod3`. -/
instance instSMul {S : Type*} [SMul S (ZMod 3)] : SMul S GoodaireRobinsonZMod3 :=
  ⟨fun s x ↦ ⟨s • x.e₁, s • x.e₂, s • x.e₃, s • x.f₁, s • x.f₂, s • x.f₃, s • x.u⟩⟩

@[simp] private lemma smul_e₁ (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).e₁ = s * x.e₁ :=
  rfl

@[simp] private lemma smul_e₂ (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).e₂ = s * x.e₂ :=
  rfl

@[simp] private lemma smul_e₃ (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).e₃ = s * x.e₃ :=
  rfl

@[simp] private lemma smul_f₁ (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).f₁ = s * x.f₁ :=
  rfl

@[simp] private lemma smul_f₂ (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).f₂ = s * x.f₂ :=
  rfl

@[simp] private lemma smul_f₃ (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).f₃ = s * x.f₃ :=
  rfl

@[simp] private lemma smul_u (s : ZMod 3) (x : GoodaireRobinsonZMod3) : (s • x).u = s * x.u := rfl

/-- Symmetric bilinear multiplication on `GoodaireRobinsonZMod3`. -/
instance instMul : Mul GoodaireRobinsonZMod3 where
  mul x y := ⟨0, 0, 0,
    x.e₂ * y.e₃ + x.e₃ * y.e₂,
    x.e₃ * y.e₁ + x.e₁ * y.e₃,
    x.e₁ * y.e₂ + x.e₂ * y.e₁,
    x.e₂ * y.f₂ + x.f₂ * y.e₂ - x.e₃ * y.f₃ - x.f₃ * y.e₃⟩

@[simp, grind =] theorem mul_e₁ (x y : GoodaireRobinsonZMod3) : (x * y).e₁ = 0 := rfl

@[simp, grind =] theorem mul_e₂ (x y : GoodaireRobinsonZMod3) : (x * y).e₂ = 0 := rfl

@[simp, grind =] theorem mul_e₃ (x y : GoodaireRobinsonZMod3) : (x * y).e₃ = 0 := rfl

@[simp, grind =] theorem mul_f₁ (x y : GoodaireRobinsonZMod3) :
    (x * y).f₁ = x.e₂ * y.e₃ + x.e₃ * y.e₂ := rfl

@[simp, grind =] theorem mul_f₂ (x y : GoodaireRobinsonZMod3) :
    (x * y).f₂ = x.e₃ * y.e₁ + x.e₁ * y.e₃ := rfl

@[simp, grind =] theorem mul_f₃ (x y : GoodaireRobinsonZMod3) :
    (x * y).f₃ = x.e₁ * y.e₂ + x.e₂ * y.e₁ := rfl

@[simp, grind =] theorem mul_u (x y : GoodaireRobinsonZMod3) :
    (x * y).u = x.e₂ * y.f₂ + x.f₂ * y.e₂ - x.e₃ * y.f₃ - x.f₃ * y.e₃ := rfl

/-- Coordinatewise `AddCommGroup` structure on `GoodaireRobinsonZMod3`. -/
instance instAddCommGroup : AddCommGroup GoodaireRobinsonZMod3 where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  add_comm a b := by ext <;> exact add_comm _ _

/-- `GoodaireRobinsonZMod3` is a commutative non-unital nonassociative ring. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing GoodaireRobinsonZMod3 where
  __ := instAddCommGroup
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Coordinatewise `Module (ZMod 3)` structure on `GoodaireRobinsonZMod3`. -/
instance instModule : Module (ZMod 3) GoodaireRobinsonZMod3 where
  one_smul x := by ext <;> exact one_smul _ _
  mul_smul r s x := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero (M := ZMod 3) r
  smul_add r x y := by ext <;> exact smul_add _ _ _
  add_smul r s x := by ext <;> exact add_smul _ _ _
  zero_smul x := by ext <;> exact zero_smul (ZMod 3) _

/-- Scalar tower compatibility on `GoodaireRobinsonZMod3`. -/
instance instIsScalarTower :
    IsScalarTower (ZMod 3) GoodaireRobinsonZMod3 GoodaireRobinsonZMod3 where
  smul_assoc r x y := by ext <;> simp <;> ring

/-- Right scalar commutativity on `GoodaireRobinsonZMod3`. -/
instance instSMulCommClass :
    SMulCommClass (ZMod 3) GoodaireRobinsonZMod3 GoodaireRobinsonZMod3 where
  smul_comm r x y := by ext <;> simp <;> ring

private lemma left_alt_aux (x y : GoodaireRobinsonZMod3) : x * x * y = x * (x * y) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  ext
  · rfl
  · rfl
  · rfl
  · simp
  · simp
  · simp
  · simp only [mul_u, mul_e₂, mul_f₂, mul_e₃, mul_f₃, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero]
    linear_combination (x.e₁ * x.e₃ * y.e₂ - x.e₁ * x.e₂ * y.e₃) * h3

/-- `GoodaireRobinsonZMod3` is an alternative algebra over `ZMod 3`. -/
instance instIsAlternative : IsAlternative GoodaireRobinsonZMod3 where
  left_alt := left_alt_aux
  right_alt x y := by rw [mul_comm (x * y) y, mul_comm x y, ← left_alt_aux y x, mul_comm (y * y) x]

/-- Basis element `e₁` of `GoodaireRobinsonZMod3`. -/
def basisE₁ : GoodaireRobinsonZMod3 := ⟨1, 0, 0, 0, 0, 0, 0⟩

/-- Basis element `e₂` of `GoodaireRobinsonZMod3`. -/
def basisE₂ : GoodaireRobinsonZMod3 := ⟨0, 1, 0, 0, 0, 0, 0⟩

/-- Basis element `e₃` of `GoodaireRobinsonZMod3`. -/
def basisE₃ : GoodaireRobinsonZMod3 := ⟨0, 0, 1, 0, 0, 0, 0⟩

/-- Basis element `u` of `GoodaireRobinsonZMod3`. -/
def basisU : GoodaireRobinsonZMod3 := ⟨0, 0, 0, 0, 0, 0, 1⟩

/-- On `GoodaireRobinsonZMod3`, `(e₁ * e₂) * e₃ ≠ e₁ * (e₂ * e₃)`. -/
theorem mul_basisE₁_basisE₂_mul_basisE₃_ne :
    (basisE₁ * basisE₂) * basisE₃ ≠ basisE₁ * (basisE₂ * basisE₃) := by
  intro h
  have hu := congrArg GoodaireRobinsonZMod3.u h
  change ((0 * _ + _ * 0 - 0 * _ - (1 * 1 + 0 * 0) * 1 : ZMod 3) =
    (1 * (0 * 1 + 1 * 0) + 0 * 0 - 0 * (1 * 0 + 0 * 1) - 0 * 0 : ZMod 3)) at hu
  exact absurd hu (by decide)

/-- `GoodaireRobinsonZMod3` is not associative. -/
theorem not_associative :
    ¬ Std.Associative
      (· * · : GoodaireRobinsonZMod3 → GoodaireRobinsonZMod3 → GoodaireRobinsonZMod3) :=
  fun ⟨h⟩ ↦ mul_basisE₁_basisE₂_mul_basisE₃_ne (h basisE₁ basisE₂ basisE₃)

/-- `basisU` is nonzero in `GoodaireRobinsonZMod3`. -/
theorem basisU_ne_zero : basisU ≠ 0 := fun h ↦
  (one_ne_zero : (1 : ZMod 3) ≠ 0) (congrArg GoodaireRobinsonZMod3.u h)

/-- `basisU` annihilates every element of `GoodaireRobinsonZMod3`. -/
@[simp, grind =] theorem mul_basisU (x : GoodaireRobinsonZMod3) : x * basisU = 0 := by
  ext <;> simp [basisU]

/-- `GoodaireRobinsonZMod3` contains nonzero square-zero elements
(`basisU ≠ 0 ∧ basisU * basisU = 0`). -/
theorem exists_ne_zero_sq_eq_zero : ∃ x : GoodaireRobinsonZMod3, x ≠ 0 ∧ x * x = 0 :=
  ⟨basisU, basisU_ne_zero, mul_basisU basisU⟩

/-- Sharpness of `commCenterSubring_eq_assocCenter_of_three_torsion_free` in characteristic `3`:
on `GoodaireRobinsonZMod3`, `assocCenter ≠ commCenterSubring`. -/
theorem assocCenter_ne_commCenterSubring :
    assocCenter GoodaireRobinsonZMod3 ≠ commCenterSubring GoodaireRobinsonZMod3 := by
  intro h
  have he₁_comm : basisE₁ ∈ commCenterSubring GoodaireRobinsonZMod3 :=
    mem_commCenterSubring_iff.mpr fun x ↦ mul_comm basisE₁ x
  rw [← h, mem_assocCenter_iff] at he₁_comm
  exact mul_basisE₁_basisE₂_mul_basisE₃_ne
    (sub_eq_zero.mp (mem_leftNucleus_iff.mp (mem_nucleus_iff.mp he₁_comm.1).1 basisE₂ basisE₃))

end GoodaireRobinsonZMod3

end GoodaireRobinsonWitness

end NonAssocRing

end
