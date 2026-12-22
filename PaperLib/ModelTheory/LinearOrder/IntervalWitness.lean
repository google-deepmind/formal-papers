module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Finite List Extremal Bounds, Order-Interval Witnesses, and Finite Universality

This module establishes order-theoretic foundations for quantifier elimination, back-and-forth
extension, and finite universality in dense linear orders without endpoints:

1. **Extremal bounds for right folds on lists (`List`)**: Over any `LinearOrder M` (without
   assuming `OrderBot` or `OrderTop`), `l.foldr max a` belongs to `a :: l`, bounds every element
   of `a :: l` from above, and satisfies universal `@[simp]` upper-bound characterizations for `≤`
   and `<`; dually, `l.foldr min a` belongs to `a :: l`, bounds every element of `a :: l` from
   below, and satisfies universal `@[simp]` lower-bound characterizations.
2. **Order-interval witness equivalences (`Order`)**: In any nonempty dense linear order without
   endpoints `M`, finite families of strict lower bounds, strict upper bounds, and equality
   constraints—presented either as lists (`List M`) or as `Fin`-indexed tuples (`Fin l → M`)—admit
   a simultaneous witness in `M` if and only if the quantifier-free pairwise compatibility
   conditions hold.
3. **One-point order-cut extension and finite universality (`Order`)**: Any strict-order-preserving
   matching between finite tuples `xs : Fin n → N` (in an arbitrary linear order `N`) and
   `ys : Fin n → M` extends by any `a : N` to some `b : M` realizing the exact same strict
   inequalities and equalities, yielding tuple embeddings and a strict order embedding
   `Order.orderEmbeddingOfFinite M N : N ↪o M` for every finite linear order `N`.
4. **Nontrivial witnesses and hypothesis sharpness (`Order`)**: Positive witness on `ℚ` and sharp
   counterexample witnesses on `ℤ` and `Set.Icc (0 : ℚ) 1` demonstrating the independent necessity
   of `[DenselyOrdered M]`, `[NoMaxOrder M]`, and `[NoMinOrder M]`.

## Main declarations

- `List.foldr_max_mem`, `List.le_foldr_max_of_mem`, `List.foldr_max_le_iff`,
  `List.foldr_max_lt_iff`: membership, upper-bound, and universal `@[simp]` characterizations for
  `l.foldr max a` in a linear order.
- `List.foldr_min_mem`, `List.foldr_min_le_of_mem`, `List.le_foldr_min_iff`,
  `List.lt_foldr_min_iff`: membership, lower-bound, and universal `@[simp]` characterizations for
  `l.foldr min a` in a linear order.
- `Order.exists_gt_and_lt_list`, `Order.exists_gt_and_lt_and_eq_list`,
  `Order.exists_gt_and_lt_fin`, `Order.exists_gt_and_lt_and_eq_fin`: list and `Fin`-tuple
  order-interval witness equivalences with and without equality constraints.
- `Order.exists_order_cut_extension`, `Order.exists_snoc_lt_iff_lt`,
  `Order.exists_tuple_lt_iff_lt`: back-and-forth one-point order-cut extension, `Fin.snoc`
  strict-order extension, and finite-tuple strict-order realization.
- `Order.orderEmbeddingOfFinite`, `Order.orderEmbeddingOfFinite_def`,
  `Order.orderEmbeddingOfFinite_apply`, `Order.orderEmbeddingOfFinite_strictMono`,
  `Order.orderEmbeddingOfFinite_lt_iff_lt`, `Order.orderEmbeddingOfFinite_le_iff_le`,
  `Order.orderEmbeddingOfFinite_eq_iff`, `Order.orderEmbeddingOfFinite_injective`,
  `Order.nonempty_orderEmbedding_of_finite`: canonical strict order embedding of any finite linear
  order into a nonempty dense linear order without endpoints and its evaluation/order API.
- `Order.exists_between_zero_one_rat`, `Order.not_exists_between_zero_one_int`,
  `Order.not_exists_gt_rat_Icc_zero_one`, `Order.not_exists_lt_rat_Icc_zero_one`: concrete
  nontrivial positive and hypothesis-sharpness witnesses on `ℚ`, `ℤ`, and `Set.Icc (0 : ℚ) 1`.

## References

* Grzegorz Jagiella, *On canonicity of almost linear minimal orders*, arXiv:2609.36313 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section LinearOrder

variable {M : Type*} [LinearOrder M]

/-- In a linear order `M`, the right fold `l.foldr max a` belongs to `a :: l`. -/
theorem foldr_max_mem (a : M) (l : List M) : l.foldr max a ∈ a :: l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases max_choice b (l.foldr max a) with hmax | hmax
    · rw [hmax]
      exact List.mem_cons_of_mem a List.mem_cons_self
    · rw [hmax]
      rcases List.mem_cons.mp ih with hEq | hmem
      · rw [hEq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hmem)

/-- In a linear order `M`, the right fold `l.foldr max a` is an upper bound for every element of
`a :: l`. -/
theorem le_foldr_max_of_mem (a : M) (l : List M) : ∀ x ∈ a :: l, x ≤ l.foldr max a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (ih x List.mem_cons_self).trans (le_max_right _ _)
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact le_max_left _ _
      · exact (ih x (List.mem_cons_of_mem a hx'')).trans (le_max_right _ _)

/-- In a linear order `M`, `l.foldr max a ≤ b` holds if and only if `a ≤ b` and every element of
`l` is at most `b`. -/
@[simp, grind =]
theorem foldr_max_le_iff (a b : M) (l : List M) :
    l.foldr max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  refine ⟨fun h ↦ ⟨(le_foldr_max_of_mem a l a List.mem_cons_self).trans h,
    fun x hx ↦ (le_foldr_max_of_mem a l x (List.mem_cons_of_mem a hx)).trans h⟩, ?_⟩
  rintro ⟨ha, hl⟩
  rcases List.mem_cons.mp (foldr_max_mem a l) with hEq | hmem
  · rw [hEq]
    exact ha
  · exact hl _ hmem

/-- In a linear order `M`, `l.foldr max a < b` holds if and only if `a < b` and every element of
`l` is strictly less than `b`. -/
@[simp, grind =]
theorem foldr_max_lt_iff (a b : M) (l : List M) :
    l.foldr max a < b ↔ a < b ∧ ∀ x ∈ l, x < b := by
  refine ⟨fun h ↦ ⟨(le_foldr_max_of_mem a l a List.mem_cons_self).trans_lt h,
    fun x hx ↦ (le_foldr_max_of_mem a l x (List.mem_cons_of_mem a hx)).trans_lt h⟩, ?_⟩
  rintro ⟨ha, hl⟩
  rcases List.mem_cons.mp (foldr_max_mem a l) with hEq | hmem
  · rw [hEq]
    exact ha
  · exact hl _ hmem

/-- In a linear order `M`, the right fold `l.foldr min a` belongs to `a :: l`. -/
theorem foldr_min_mem (a : M) (l : List M) : l.foldr min a ∈ a :: l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases min_choice b (l.foldr min a) with hmin | hmin
    · rw [hmin]
      exact List.mem_cons_of_mem a List.mem_cons_self
    · rw [hmin]
      rcases List.mem_cons.mp ih with hEq | hmem
      · rw [hEq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hmem)

/-- In a linear order `M`, the right fold `l.foldr min a` is a lower bound for every element of
`a :: l`. -/
theorem foldr_min_le_of_mem (a : M) (l : List M) : ∀ x ∈ a :: l, l.foldr min a ≤ x := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (min_le_right _ _).trans (ih x List.mem_cons_self)
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih x (List.mem_cons_of_mem a hx''))

/-- In a linear order `M`, `b ≤ l.foldr min a` holds if and only if `b ≤ a` and `b` is at most
every element of `l`. -/
@[simp, grind =]
theorem le_foldr_min_iff (a b : M) (l : List M) :
    b ≤ l.foldr min a ↔ b ≤ a ∧ ∀ x ∈ l, b ≤ x := by
  refine ⟨fun h ↦ ⟨h.trans (foldr_min_le_of_mem a l a List.mem_cons_self),
    fun x hx ↦ h.trans (foldr_min_le_of_mem a l x (List.mem_cons_of_mem a hx))⟩, ?_⟩
  rintro ⟨ha, hl⟩
  rcases List.mem_cons.mp (foldr_min_mem a l) with hEq | hmem
  · rw [hEq]
    exact ha
  · exact hl _ hmem

/-- In a linear order `M`, `b < l.foldr min a` holds if and only if `b < a` and `b` is strictly
less than every element of `l`. -/
@[simp, grind =]
theorem lt_foldr_min_iff (a b : M) (l : List M) :
    b < l.foldr min a ↔ b < a ∧ ∀ x ∈ l, b < x := by
  refine ⟨fun h ↦ ⟨h.trans_le (foldr_min_le_of_mem a l a List.mem_cons_self),
    fun x hx ↦ h.trans_le (foldr_min_le_of_mem a l x (List.mem_cons_of_mem a hx))⟩, ?_⟩
  rintro ⟨ha, hl⟩
  rcases List.mem_cons.mp (foldr_min_mem a l) with hEq | hmem
  · rw [hEq]
    exact ha
  · exact hl _ hmem

end LinearOrder

end List

namespace Order

section IntervalWitness

variable {M : Type*} [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M]
  [Nonempty M]

/-- For any finite lists `lower` and `upper` in a nonempty dense linear order without endpoints
`M`, there exists `x : M` strictly greater than all elements of `lower` and strictly less than all
elements of `upper` if and only if every element of `lower` is strictly less than every element of
`upper`. -/
theorem exists_gt_and_lt_list (lower upper : List M) :
    (∃ x : M, (∀ a ∈ lower, a < x) ∧ (∀ b ∈ upper, x < b)) ↔
      ∀ a ∈ lower, ∀ b ∈ upper, a < b := by
  refine ⟨fun ⟨x, hlow, hupp⟩ a ha b hb ↦ (hlow a ha).trans (hupp b hb), fun h ↦ ?_⟩
  rcases lower with _ | ⟨a, l⟩ <;> rcases upper with _ | ⟨b, u⟩
  · obtain ⟨x⟩ := ‹Nonempty M›
    exact ⟨x, by simp, by simp⟩
  · obtain ⟨x, hx⟩ := exists_lt (u.foldr min b)
    exact ⟨x, by simp, fun y hy ↦ hx.trans_le (List.foldr_min_le_of_mem b u y hy)⟩
  · obtain ⟨x, hx⟩ := exists_gt (l.foldr max a)
    exact ⟨x, fun y hy ↦ (List.le_foldr_max_of_mem a l y hy).trans_lt hx, by simp⟩
  · obtain ⟨x, hx₁, hx₂⟩ :=
      exists_between (h _ (List.foldr_max_mem a l) _ (List.foldr_min_mem b u))
    exact ⟨x, fun y hy ↦ (List.le_foldr_max_of_mem a l y hy).trans_lt hx₁,
      fun z hz ↦ hx₂.trans_le (List.foldr_min_le_of_mem b u z hz)⟩

/-- In a nonempty dense linear order without endpoints `M`, existence of `y : M` satisfying
`∀ a ∈ lower, a < y`, `∀ b ∈ upper, y < b`, and `∀ c ∈ eqs, y = c` reduces to checking the head
element `c₀` when `eqs = c₀ :: _` and to `∀ a ∈ lower, ∀ b ∈ upper, a < b` when `eqs = []`. -/
theorem exists_gt_and_lt_and_eq_list (lower upper eqs : List M) :
    (∃ y : M, (∀ a ∈ lower, a < y) ∧ (∀ b ∈ upper, y < b) ∧ (∀ c ∈ eqs, y = c)) ↔
      match eqs with
      | [] => ∀ a ∈ lower, ∀ b ∈ upper, a < b
      | c₀ :: _ => (∀ a ∈ lower, a < c₀) ∧ (∀ b ∈ upper, c₀ < b) ∧ (∀ c ∈ eqs, c₀ = c) := by
  rcases eqs with _ | ⟨c₀, rest⟩
  · simp [exists_gt_and_lt_list]
  · refine ⟨fun ⟨y, hL, hU, hE⟩ ↦ ?_, fun ⟨hL, hU, hE⟩ ↦ ⟨c₀, hL, hU, hE⟩⟩
    obtain rfl : y = c₀ := hE c₀ List.mem_cons_self
    exact ⟨hL, hU, hE⟩

/-- In a nonempty dense linear order without endpoints `M`, for any finite tuples `y : Fin l → M`
and `z : Fin m → M`, there exists `x : M` satisfying `∀ i, y i < x` and `∀ j, x < z j` if and only
if `∀ i j, y i < z j`. -/
theorem exists_gt_and_lt_fin {l m : ℕ} (y : Fin l → M) (z : Fin m → M) :
    (∃ x : M, (∀ i : Fin l, y i < x) ∧ (∀ j : Fin m, x < z j)) ↔
      ∀ (i : Fin l) (j : Fin m), y i < z j := by
  have h := exists_gt_and_lt_list (List.ofFn y) (List.ofFn z)
  simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using h

/-- In a nonempty dense linear order without endpoints `M`, existence of `x : M` satisfying
`∀ i : Fin l, y i < x`, `∀ j : Fin m, x < z j`, and `∀ k : Fin n, x = u k` reduces to checking
`u ⟨0, h⟩` when `0 < n` and to `∀ i j, y i < z j` when `n = 0`. -/
theorem exists_gt_and_lt_and_eq_fin {l m n : ℕ} (y : Fin l → M) (z : Fin m → M)
    (u : Fin n → M) :
    (∃ x : M, (∀ i : Fin l, y i < x) ∧ (∀ j : Fin m, x < z j) ∧ (∀ k : Fin n, x = u k)) ↔
      if h : 0 < n then
        (∀ i : Fin l, y i < u ⟨0, h⟩) ∧ (∀ j : Fin m, u ⟨0, h⟩ < z j) ∧
          (∀ k : Fin n, u ⟨0, h⟩ = u k)
      else
        ∀ (i : Fin l) (j : Fin m), y i < z j := by
  split_ifs with h
  · exact ⟨fun ⟨x, hy, hz, hu⟩ ↦ hu ⟨0, h⟩ ▸ ⟨hy, hz, hu⟩,
      fun ⟨hy, hz, hu⟩ ↦ ⟨u ⟨0, h⟩, hy, hz, hu⟩⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos h
    simp [exists_gt_and_lt_fin]

section CutExtension

variable {N : Type*} [LinearOrder N]

/-- Given a linear order `N`, a nonempty dense linear order without endpoints `M`, tuples
`xs : Fin n → N` and `ys : Fin n → M` having the same strict-order relation, and any element
`a : N`, there exists `b : M` realizing the exact same strict inequalities and equalities over `ys`
as `a` realizes over `xs`. -/
theorem exists_order_cut_extension {n : ℕ} (xs : Fin n → N) (ys : Fin n → M)
    (hord : ∀ i j : Fin n, xs i < xs j ↔ ys i < ys j) (a : N) :
    ∃ b : M, ∀ i : Fin n,
      (xs i < a ↔ ys i < b) ∧ (a < xs i ↔ b < ys i) ∧ (a = xs i ↔ b = ys i) := by
  classical
  have heq : ∀ i j : Fin n, xs i = xs j ↔ ys i = ys j := fun i j ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt (a := ys j),
      ← not_lt (a := ys i), hord, hord]
  by_cases hex : ∃ k : Fin n, a = xs k
  · obtain ⟨k, rfl⟩ := hex
    exact ⟨ys k, fun i ↦ ⟨hord i k, hord k i, heq k i⟩⟩
  · push Not at hex
    let lower := (List.finRange n).filterMap (fun i ↦ if xs i < a then some (ys i) else none)
    let upper := (List.finRange n).filterMap (fun i ↦ if a < xs i then some (ys i) else none)
    have hlu : ∀ y ∈ lower, ∀ z ∈ upper, y < z := by
      intro y hy z hz
      simp only [lower, upper, List.mem_filterMap, List.mem_finRange, true_and] at hy hz
      rcases hy with ⟨i, hi⟩
      rcases hz with ⟨j, hj⟩
      split_ifs at hi with hia
      split_ifs at hj with haj
      simp only [Option.some.injEq] at hi hj
      subst hi hj
      exact (hord i j).mp (hia.trans haj)
    obtain ⟨b, hlow, hupp⟩ := (exists_gt_and_lt_list lower upper).mpr hlu
    refine ⟨b, fun i ↦ ?_⟩
    rcases lt_trichotomy (xs i) a with hlt | heq' | hgt
    · have hyb : ys i < b := hlow (ys i) (by
        simp only [lower, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [hlt]⟩)
      exact ⟨iff_of_true hlt hyb, iff_of_false (asymm hlt) (asymm hyb),
        iff_of_false (ne_of_gt hlt) (ne_of_gt hyb)⟩
    · exact False.elim (hex i heq'.symm)
    · have hby : b < ys i := hupp (ys i) (by
        simp only [upper, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [hgt]⟩)
      exact ⟨iff_of_false (asymm hgt) (asymm hby), iff_of_true hgt hby,
        iff_of_false (ne_of_lt hgt) (ne_of_lt hby)⟩

/-- Given tuples `xs : Fin n → N` in a linear order `N` and `ys : Fin n → M` in a nonempty dense
linear order without endpoints `M` with the same strict-order relation, any one-point extension
`Fin.snoc xs a` of `xs` admits a matching extension `Fin.snoc ys b` of `ys` preserving `<`. -/
theorem exists_snoc_lt_iff_lt {n : ℕ} (xs : Fin n → N) (ys : Fin n → M)
    (hord : ∀ i j : Fin n, xs i < xs j ↔ ys i < ys j) (a : N) :
    ∃ b : M, ∀ i j : Fin (n + 1),
      (Fin.snoc xs a : Fin (n + 1) → N) i < (Fin.snoc xs a : Fin (n + 1) → N) j ↔
        (Fin.snoc ys b : Fin (n + 1) → M) i < (Fin.snoc ys b : Fin (n + 1) → M) j := by
  obtain ⟨b, hb⟩ := exists_order_cut_extension (M := M) xs ys hord a
  refine ⟨b, fun i j ↦ ?_⟩
  refine i.lastCases ?_ (fun i₀ ↦ ?_) <;> refine j.lastCases ?_ (fun j₀ ↦ ?_)
  · simp
  · simp [(hb j₀).2.1]
  · simp [(hb i₀).1]
  · simp [hord i₀ j₀]

/-- For every tuple `xs : Fin n → N` in a linear order `N` and every nonempty dense linear order
without endpoints `M`, there exists a tuple `ys : Fin n → M` with the same strict-order relation as
`xs`. -/
theorem exists_tuple_lt_iff_lt {n : ℕ} (xs : Fin n → N) :
    ∃ ys : Fin n → M, ∀ i j : Fin n, xs i < xs j ↔ ys i < ys j := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨ys₀, hys₀⟩ := ih (Fin.init xs)
    obtain ⟨b, hb⟩ := exists_snoc_lt_iff_lt (M := M) (Fin.init xs) ys₀ hys₀ (xs (Fin.last n))
    refine ⟨Fin.snoc ys₀ b, ?_⟩
    simpa only [Fin.snoc_init_self] using hb

end CutExtension

end IntervalWitness

section FiniteUniversality

/-- Canonical strict order embedding of any finite linear order `N` into any nonempty dense linear
order without endpoints `M`, constructed by realizing the strict-order type of a `Fin` enumeration
of `N` inside `M`. -/
noncomputable def orderEmbeddingOfFinite (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] : N ↪o M :=
  let e := (Finite.exists_equiv_fin N).choose_spec.some
  OrderEmbedding.ofStrictMono
    (fun x ↦ (exists_tuple_lt_iff_lt (M := M) e.symm).choose (e x))
    fun x y hxy ↦
      ((exists_tuple_lt_iff_lt (M := M) e.symm).choose_spec (e x) (e y)).mp
        (by simpa using hxy)

/-- Definitional characterization of `Order.orderEmbeddingOfFinite M N`. -/
theorem orderEmbeddingOfFinite_def (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] :
    orderEmbeddingOfFinite M N =
      OrderEmbedding.ofStrictMono
        (fun x ↦
          (exists_tuple_lt_iff_lt (M := M)
            (Finite.exists_equiv_fin N).choose_spec.some.symm).choose
            ((Finite.exists_equiv_fin N).choose_spec.some x))
        (fun x y hxy ↦
          ((exists_tuple_lt_iff_lt (M := M)
            (Finite.exists_equiv_fin N).choose_spec.some.symm).choose_spec
            ((Finite.exists_equiv_fin N).choose_spec.some x)
            ((Finite.exists_equiv_fin N).choose_spec.some y)).mp
            (by simpa using hxy)) :=
  rfl

/-- Pointwise evaluation formula for `Order.orderEmbeddingOfFinite M N`. -/
theorem orderEmbeddingOfFinite_apply (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] (x : N) :
    orderEmbeddingOfFinite M N x =
      (exists_tuple_lt_iff_lt (M := M)
        (Finite.exists_equiv_fin N).choose_spec.some.symm).choose
        ((Finite.exists_equiv_fin N).choose_spec.some x) :=
  rfl

/-- `Order.orderEmbeddingOfFinite M N` is strictly monotone. -/
theorem orderEmbeddingOfFinite_strictMono (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] :
    StrictMono (orderEmbeddingOfFinite M N) :=
  (orderEmbeddingOfFinite M N).strictMono

/-- `Order.orderEmbeddingOfFinite M N` preserves and reflects `<`. -/
@[simp high, grind =]
theorem orderEmbeddingOfFinite_lt_iff_lt (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] {x y : N} :
    orderEmbeddingOfFinite M N x < orderEmbeddingOfFinite M N y ↔ x < y :=
  (orderEmbeddingOfFinite M N).lt_iff_lt

/-- `Order.orderEmbeddingOfFinite M N` preserves and reflects `≤`. -/
@[simp high, grind =]
theorem orderEmbeddingOfFinite_le_iff_le (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] {x y : N} :
    orderEmbeddingOfFinite M N x ≤ orderEmbeddingOfFinite M N y ↔ x ≤ y :=
  (orderEmbeddingOfFinite M N).le_iff_le

/-- `Order.orderEmbeddingOfFinite M N` preserves and reflects equality. -/
@[simp high, grind =]
theorem orderEmbeddingOfFinite_eq_iff (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] {x y : N} :
    orderEmbeddingOfFinite M N x = orderEmbeddingOfFinite M N y ↔ x = y :=
  (orderEmbeddingOfFinite M N).eq_iff_eq

/-- `Order.orderEmbeddingOfFinite M N` is injective. -/
theorem orderEmbeddingOfFinite_injective (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] :
    Function.Injective (orderEmbeddingOfFinite M N) :=
  (orderEmbeddingOfFinite M N).injective

/-- Every finite linear order `N` admits a strict order embedding into any nonempty dense linear
order without endpoints `M`. -/
theorem nonempty_orderEmbedding_of_finite (M N : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] [NoMinOrder M] [Nonempty M] [LinearOrder N] [Finite N] :
    Nonempty (N ↪o M) :=
  ⟨orderEmbeddingOfFinite M N⟩

end FiniteUniversality

section BoundaryWitnesses

/-- Positive witness on the nontrivial dense linear order `ℚ`: the lists `[0]` and `[1]` admit a
strictly intermediate rational element. -/
theorem exists_between_zero_one_rat :
    ∃ x : ℚ, (∀ a ∈ ([0] : List ℚ), a < x) ∧ (∀ b ∈ ([1] : List ℚ), x < b) :=
  (exists_gt_and_lt_list [0] [1]).mpr (by simp)

/-- Sharpness of `[DenselyOrdered M]` in `Order.exists_gt_and_lt_list` on the nontrivial linear
order without endpoints `ℤ`: every element of `[0]` is strictly less than every element of `[1]`,
yet no integer lies strictly between `[0]` and `[1]`. -/
theorem not_exists_between_zero_one_int :
    (∀ a ∈ ([0] : List ℤ), ∀ b ∈ ([1] : List ℤ), a < b) ∧
      ¬ ∃ x : ℤ, (∀ a ∈ ([0] : List ℤ), a < x) ∧ (∀ b ∈ ([1] : List ℤ), x < b) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨x, hx0, hx1⟩
  have h0 : 1 ≤ x := hx0 0 List.mem_cons_self
  have h1 : x < 1 := hx1 1 List.mem_cons_self
  exact not_lt_of_ge h0 h1

/-- Sharpness of `[NoMaxOrder M]` in `Order.exists_gt_and_lt_list` on the nontrivial dense linear
order `Set.Icc (0 : ℚ) 1`: the pairwise compatibility condition between `[1]` and `[]` holds
vacuously, yet no element of `Set.Icc (0 : ℚ) 1` is strictly greater than `1`. -/
theorem not_exists_gt_rat_Icc_zero_one :
    Nontrivial (Set.Icc (0 : ℚ) 1) ∧
      DenselyOrdered (Set.Icc (0 : ℚ) 1) ∧
      (∀ a ∈ ([⟨1, Set.right_mem_Icc.mpr zero_le_one⟩] : List (Set.Icc (0 : ℚ) 1)),
        ∀ b ∈ ([] : List (Set.Icc (0 : ℚ) 1)), a < b) ∧
      ¬ ∃ x : Set.Icc (0 : ℚ) 1,
        (∀ a ∈ ([⟨1, Set.right_mem_Icc.mpr zero_le_one⟩] : List (Set.Icc (0 : ℚ) 1)),
          a < x) ∧
          (∀ b ∈ ([] : List (Set.Icc (0 : ℚ) 1)), x < b) := by
  refine ⟨⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, ?_⟩,
    inferInstance, by simp, ?_⟩
  · intro h
    exact zero_ne_one (α := ℚ) (congrArg Subtype.val h)
  · rintro ⟨⟨x, _, hx1⟩, hxgt, -⟩
    have hlt : (1 : ℚ) < x := hxgt ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ List.mem_cons_self
    exact not_lt_of_ge hx1 hlt

/-- Sharpness of `[NoMinOrder M]` in `Order.exists_gt_and_lt_list` on the nontrivial dense linear
order `Set.Icc (0 : ℚ) 1`: the pairwise compatibility condition between `[]` and `[0]` holds
vacuously, yet no element of `Set.Icc (0 : ℚ) 1` is strictly less than `0`. -/
theorem not_exists_lt_rat_Icc_zero_one :
    Nontrivial (Set.Icc (0 : ℚ) 1) ∧
      DenselyOrdered (Set.Icc (0 : ℚ) 1) ∧
      (∀ a ∈ ([] : List (Set.Icc (0 : ℚ) 1)),
        ∀ b ∈ ([⟨0, Set.left_mem_Icc.mpr zero_le_one⟩] : List (Set.Icc (0 : ℚ) 1)), a < b) ∧
      ¬ ∃ x : Set.Icc (0 : ℚ) 1,
        (∀ a ∈ ([] : List (Set.Icc (0 : ℚ) 1)), a < x) ∧
          (∀ b ∈ ([⟨0, Set.left_mem_Icc.mpr zero_le_one⟩] : List (Set.Icc (0 : ℚ) 1)),
            x < b) := by
  refine ⟨⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, ?_⟩,
    inferInstance, by simp, ?_⟩
  · intro h
    exact zero_ne_one (α := ℚ) (congrArg Subtype.val h)
  · rintro ⟨⟨x, hx0, _⟩, -, hxlt⟩
    have hlt : x < (0 : ℚ) := hxlt ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ List.mem_cons_self
    exact not_lt_of_ge hx0 hlt

end BoundaryWitnesses

end Order

end
