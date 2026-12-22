module

public import PaperLib.Order.Partition.Pairing
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Pairing Rotation, Partner Involution, and Permutation-Quotient Enumeration

Odd double-factorial identities, the computable partner involution on arbitrary finite pair
partitions (`Finpartition.IsPairing`), general pairing extension and rotation operations with their
bridge to `TauCeti.PerfectMatching.reconnect`, and the specialization to pair partitions of
`Finset.Icc 1 (2 * n)` (`Finpartition.IccPairing n`): Stanley's permutation-quotient enumeration
`(2 * n)! / (2 ^ n * n !) = (2 * n - 1)‼`, Prodinger's step equivalence
`IccPairing (n + 1) ≃ IccPairing n × Finset.Icc 1 (2 * n + 1)`, and the additive-split count
`(1 + (2 * n - 2)) * (2 * n - 3)‼ = (2 * n - 1)‼`.

## Main declarations

- `Nat`: `doubleFactorial_two_mul_add_one_sub_one`, `doubleFactorial_two_mul_sub_one_eq_prod_range`,
  `doubleFactorial_two_mul_sub_one_eq_prod_Icc`, `doubleFactorial_two_mul_sub_one_eq_prod_fin`,
  `one_add_two_mul_sub_two_mul_doubleFactorial`, `factorial_two_mul_div_two_pow_mul_factorial`.
- `Finpartition.IsPairing`: `partner`, `partner_def`, `partner_mem_part`, `partner_ne`,
  `partner_mem`, `partner_eq_iff`, `part_eq_pair_partner`, `pair_partner_mem_parts`,
  `partner_eq_iff_pair_mem_parts`, `partner_eq_of_pair_mem_parts`, `partner_partner`,
  `partner_eq_toPerfectMatching`.
- `Finpartition`: `insertOwnPair`, `rotatePair`, `toPerfectMatching_insertOwnPair_reconnect`,
  `toFinpartition_reconnect_toPerfectMatching_insertOwnPair`, `pairGrowStep`, `pairLastPartner`,
  `pairReduceStep`, `pairStepEquiv`.
- `Finpartition.IccPairing`: `IccPairing`, `ofParts`, `zero`, `one`, `insertOwnPair`, `rotatePair`,
  `growStep`, `lastLetter`, `reduceStep`, `stepEquiv`, `ofPerm`, `ofPermFiberEquiv`,
  `ofPerm_surjective`, `card_fiber_ofPerm`, `card_mul_two_pow_mul_factorial`,
  `card_eq_factorial_div`, `card_eq_doubleFactorial`, `card_filter_ownPair_mem`,
  `card_filter_ownPair_notMem`, `card_ownPair_add_card_not_ownPair`,
  `card_ownPair_add_card_not_ownPair_eq_doubleFactorial`, `exampleTwoOwnPair`, `exampleTwoRotated`,
  `nontrivial_two`.
-/

public section

open Finset
open scoped Nat

namespace Nat

/-- One-step odd double-factorial recurrence: `(2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼`. -/
theorem doubleFactorial_two_mul_add_one_sub_one (n : ℕ) :
    (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]

/-- Product formula for the odd double factorial over `Finset.range n`. -/
theorem doubleFactorial_two_mul_sub_one_eq_prod_range :
    ∀ n : ℕ, (2 * n - 1)‼ = ∏ i ∈ Finset.range n, (2 * i + 1)
  | 0 => rfl
  | n + 1 => by
    rw [doubleFactorial_two_mul_add_one_sub_one, Finset.prod_range_succ,
      ← doubleFactorial_two_mul_sub_one_eq_prod_range n, Nat.mul_comm]

/-- Product formula for the odd double factorial over `Finset.Icc 1 n`. -/
theorem doubleFactorial_two_mul_sub_one_eq_prod_Icc :
    ∀ n : ℕ, (2 * n - 1)‼ = ∏ i ∈ Finset.Icc 1 n, (2 * i - 1)
  | 0 => by simp
  | n + 1 => by
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [mem_Icc, mem_insert]; omega,
      Finset.prod_insert (by simp), ← doubleFactorial_two_mul_sub_one_eq_prod_Icc n,
      doubleFactorial_two_mul_add_one_sub_one, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- Product formula for the odd double factorial over `Fin n`. -/
theorem doubleFactorial_two_mul_sub_one_eq_prod_fin (n : ℕ) :
    (2 * n - 1)‼ = ∏ i : Fin n, (2 * i.val + 1) := by
  rw [doubleFactorial_two_mul_sub_one_eq_prod_range, Fin.prod_univ_eq_prod_range (2 * · + 1)]

/-- Additive-split recurrence: `(1 + (2 * n - 2)) * (2 * n - 3)‼ = (2 * n - 1)‼` for `1 ≤ n`. -/
theorem one_add_two_mul_sub_two_mul_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    (1 + (2 * n - 2)) * (2 * n - 3)‼ = (2 * n - 1)‼ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 1 + (2 * (k + 1) - 2) = 2 * k + 1 by omega,
    show 2 * (k + 1) - 3 = 2 * k - 1 by omega, ← doubleFactorial_two_mul_add_one_sub_one]

/-- Quotient formula for the odd double factorial: `(2 * n)! / (2 ^ n * n !) = (2 * n - 1)‼`. -/
theorem factorial_two_mul_div_two_pow_mul_factorial (n : ℕ) :
    (2 * n)! / (2 ^ n * n !) = (2 * n - 1)‼ := by
  rw [Nat.factorial_two_mul_eq_mul_doubleFactorial, Nat.mul_div_right _ (by positivity)]

end Nat

namespace Finpartition

section PartnerInvolution

variable {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s}

/-- Transporting `Finpartition.IsPairing` across `Finpartition.copy`. -/
theorem IsPairing.copy {t : Finset α} (hP : P.IsPairing) (h : s = t) : (P.copy h).IsPairing := by
  rw [isPairing_iff, copy_parts]; exact isPairing_iff.mp hP

/-- The part through `x` is unchanged under `Finpartition.copy`. -/
@[simp]
theorem part_copy {t : Finset α} (P : Finpartition s) (h : s = t) (x : α) :
    (P.copy h).part x = P.part x := by subst h; rfl

/-- The computable partner involution of a pair partition `P` of `s`: sends `x ∈ s` to the unique
distinct element in `P.part x`. -/
@[expose] def IsPairing.partner (hP : P.IsPairing) {x : α} (hx : x ∈ s) : α :=
  (P.part x).choose (· ≠ x) (hP.existsUnique_mem_part_ne hx)

/-- Definitional formula for `Finpartition.IsPairing.partner`. -/
theorem IsPairing.partner_def (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    hP.partner hx = (P.part x).choose (· ≠ x) (hP.existsUnique_mem_part_ne hx) := rfl

/-- The partner of `x ∈ s` lies in `P.part x`. -/
theorem IsPairing.partner_mem_part (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    hP.partner hx ∈ P.part x :=
  (Finset.choose_spec (· ≠ x) (P.part x) (hP.existsUnique_mem_part_ne hx)).1

/-- The partner of `x ∈ s` is distinct from `x`. -/
theorem IsPairing.partner_ne (hP : P.IsPairing) {x : α} (hx : x ∈ s) : hP.partner hx ≠ x :=
  (Finset.choose_spec (· ≠ x) (P.part x) (hP.existsUnique_mem_part_ne hx)).2

/-- The partner of `x ∈ s` belongs to `s`. -/
theorem IsPairing.partner_mem (hP : P.IsPairing) {x : α} (hx : x ∈ s) : hP.partner hx ∈ s :=
  P.part_subset x (hP.partner_mem_part hx)

/-- Characterization of `IsPairing.partner` by distinct membership in `P.part x`. -/
@[simp]
theorem IsPairing.partner_eq_iff (hP : P.IsPairing) {x : α} (hx : x ∈ s) {y : α} :
    hP.partner hx = y ↔ y ∈ P.part x ∧ y ≠ x :=
  Finset.choose_eq_iff (· ≠ x) (P.part x) (hP.existsUnique_mem_part_ne hx)

/-- The block of a pair partition through `x ∈ s` is `{x, hP.partner hx}`. -/
theorem IsPairing.part_eq_pair_partner (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    P.part x = {x, hP.partner hx} := by
  ext y; by_cases hyx : y = x
  · subst hyx; simp [P.mem_part hx]
  · simp only [mem_insert, mem_singleton, hyx, false_or]
    exact ⟨fun hy ↦ ((hP.partner_eq_iff hx).mpr ⟨hy, hyx⟩).symm,
      fun hy ↦ hy ▸ hP.partner_mem_part hx⟩

/-- The pair `{x, hP.partner hx}` is a block of `P`. -/
theorem IsPairing.pair_partner_mem_parts (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    {x, hP.partner hx} ∈ P.parts := by
  rw [← hP.part_eq_pair_partner hx]; exact P.part_mem.mpr hx

/-- `y` is the partner of `x ∈ s` in a pair partition `P` if and only if `{x, y} ∈ P.parts`. -/
theorem IsPairing.partner_eq_iff_pair_mem_parts (hP : P.IsPairing) {x : α} (hx : x ∈ s) {y : α} :
    hP.partner hx = y ↔ {x, y} ∈ P.parts := by
  refine ⟨fun h ↦ h ▸ hP.pair_partner_mem_parts hx, fun hxy ↦ ?_⟩
  have hne : y ≠ x := fun h ↦ by have hc := isPairing_iff.mp hP {x, y} hxy; simp [h] at hc
  exact (hP.partner_eq_iff hx).mpr
    ⟨P.part_eq_of_mem hxy (mem_insert_self x {y}) ▸ mem_insert_of_mem (mem_singleton_self y), hne⟩

/-- If `{x, y} ∈ P.parts` for a pairing `P`, then the partner of `x` is `y`. -/
theorem IsPairing.partner_eq_of_pair_mem_parts (hP : P.IsPairing) {x y : α}
    {hx : x ∈ s} (hxy : {x, y} ∈ P.parts) : hP.partner hx = y :=
  (hP.partner_eq_iff_pair_mem_parts hx).mpr hxy

/-- The partner map of a pair partition is an involution on `s`. -/
@[simp]
theorem IsPairing.partner_partner (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    hP.partner (hP.partner_mem hx) = x :=
  hP.partner_eq_of_pair_mem_parts (by rw [pair_comm]; exact hP.pair_partner_mem_parts hx)

/-- Transporting `IsPairing.partner` across `Finpartition.copy`. -/
@[simp]
theorem IsPairing.partner_copy {t : Finset α} (hP : P.IsPairing) (h : s = t)
    {x : α} (hx : x ∈ t) : (hP.copy h).partner hx = hP.partner (h ▸ hx) := by subst h; rfl

/-- On `univ : Finset α`, `IsPairing.partner` agrees with `IsPairing.toPerfectMatching`. -/
theorem IsPairing.partner_eq_toPerfectMatching [Fintype α]
    {P : Finpartition (univ : Finset α)} (hP : P.IsPairing) (x : α) :
    hP.partner (mem_univ x) = hP.toPerfectMatching.val x :=
  ((hP.toPerfectMatching_apply_eq_iff x _).mpr
    ⟨hP.partner_mem_part (mem_univ x), hP.partner_ne (mem_univ x)⟩).symm

end PartnerInvolution

section GeneralRotation

variable {α : Type*} [DecidableEq α] {s : Finset α} {u v : α}

/-- Extend a pairing `P` of `s` to `insert u (insert v s)` by adjoining the fresh block `{u, v}`. -/
def insertOwnPair (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) :
    {Q : Finpartition (insert u (insert v s)) // Q.IsPairing} :=
  ⟨P.val.extend (insert_nonempty u {v}).ne_empty
    (disjoint_right.mpr fun _ hx ↦
      (mem_insert.mp hx).elim (· ▸ hu) (fun h ↦ mem_singleton.mp h ▸ hv))
    (by ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto),
    isPairing_iff.mpr fun B hB ↦ by
      rw [extend_parts] at hB
      exact (mem_insert.mp hB).elim (· ▸ card_pair huv) (isPairing_iff.mp P.property B)⟩

/-- The parts of `Finpartition.insertOwnPair` are `insert {u, v} P.1.parts`. -/
@[simp, grind =]
theorem insertOwnPair_parts (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) :
    (insertOwnPair hu hv huv P).val.parts = insert {u, v} P.val.parts := by rfl

/-- Rotate `{P.2.partner hb, b}` with fresh `u, v ∉ s` (`u ≠ v`), giving `{a, u}` and `{b, v}`. -/
def rotatePair (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    {Q : Finpartition (insert u (insert v s)) // Q.IsPairing} := by
  let a := P.property.partner hb; have ha := P.property.partner_mem hb; have hab :=
      P.property.partner_ne hb
  have hab_parts : {a, b} ∈ P.val.parts := by
      rw [pair_comm]; exact P.property.pair_partner_mem_parts hb
  have hdisj₁ : Disjoint ((s.erase a).erase b) {b, v} :=
    disjoint_right.mpr fun x hx ↦ (mem_insert.mp hx).elim (by rintro rfl; simp) (fun h ↦ by
      rw [mem_singleton.mp h]; exact fun hm ↦ hv (mem_of_mem_erase (mem_of_mem_erase hm)))
  have hdisj₂ : Disjoint (insert v (s.erase a)) {a, u} :=
    disjoint_right.mpr fun _ hx ↦ (mem_insert.mp hx).elim
      (by rintro rfl; simp [show a ≠ v from fun h ↦ hv (h ▸ ha)])
      (fun h ↦ by rw [mem_singleton.mp h]; simp [huv, hu])
  have hsup₁ : ((s.erase a).erase b) ⊔ {b, v} = insert v (s.erase a) := by
    ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton]; grind
  have hsup₂ : insert v (s.erase a) ⊔ {a, u} = insert u (insert v s) := by
    ext x; simp only [mem_union, mem_insert, mem_erase, mem_singleton]; grind
  let P₁ := (P.val.erasePair hab_parts).extend (insert_nonempty b {v}).ne_empty hdisj₁ hsup₁
  refine ⟨P₁.extend (insert_nonempty a {u}).ne_empty hdisj₂ hsup₂,
    isPairing_iff.mpr fun B hB ↦ ?_⟩
  simp only [P₁, extend_parts, erasePair_parts, mem_insert, mem_erase] at hB
  rcases hB with rfl | rfl | ⟨_, hB⟩
  exacts [card_pair (fun h ↦ hu (h ▸ ha)), card_pair (fun h ↦ hv (h ▸ hb)),
    isPairing_iff.mp P.property B hB]

/-- The parts of `Finpartition.rotatePair` replace `{a, b}` by `{a, u}` and `{b, v}`. -/
@[simp, grind =] theorem rotatePair_parts (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    (rotatePair hu hv huv P hb).val.parts =
      insert {P.property.partner hb, u} (insert {b, v}
          (P.val.parts.erase {P.property.partner hb, b})) := by
  simp [rotatePair]

/-- In `insertOwnPair hu hv huv P`, the partner of `v` is `u`. -/
@[simp] theorem partner_insertOwnPair_right (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) :
    (insertOwnPair hu hv huv P).property.partner (mem_insert_of_mem (mem_insert_self v s)) = u :=
  (insertOwnPair hu hv huv P).property.partner_eq_of_pair_mem_parts
    (by rw [pair_comm, insertOwnPair_parts]; exact mem_insert_self _ _)

/-- In `insertOwnPair hu hv huv P`, the partner of `u` is `v`. -/
@[simp] theorem partner_insertOwnPair_left (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) :
    (insertOwnPair hu hv huv P).property.partner (mem_insert_self u (insert v s)) = v :=
  (insertOwnPair hu hv huv P).property.partner_eq_of_pair_mem_parts
    (by rw [insertOwnPair_parts]; exact mem_insert_self _ _)

/-- On elements of `s`, `insertOwnPair` preserves the partner involution of `P`. -/
theorem partner_insertOwnPair_of_mem (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {x : α} (hx : x ∈ s) :
    (insertOwnPair hu hv huv P).property.partner (mem_insert_of_mem (mem_insert_of_mem hx)) =
      P.property.partner hx :=
  (insertOwnPair hu hv huv P).property.partner_eq_of_pair_mem_parts
    (by rw [insertOwnPair_parts]; exact mem_insert_of_mem (P.property.pair_partner_mem_parts hx))

/-- In `rotatePair hu hv huv P hb`, the partner of `v` is `b`. -/
@[simp] theorem partner_rotatePair_right (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    (rotatePair hu hv huv P hb).property.partner (mem_insert_of_mem (mem_insert_self v s)) = b :=
  (rotatePair hu hv huv P hb).property.partner_eq_of_pair_mem_parts
    (by rw [pair_comm, rotatePair_parts]; exact mem_insert_of_mem (mem_insert_self _ _))

/-- In `rotatePair hu hv huv P hb`, the partner of `u` is `P.2.partner hb`. -/
@[simp] theorem partner_rotatePair_left (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    (rotatePair hu hv huv P hb).property.partner (mem_insert_self u (insert v s)) =
        P.property.partner hb :=
  (rotatePair hu hv huv P hb).property.partner_eq_of_pair_mem_parts
    (by rw [pair_comm, rotatePair_parts]; exact mem_insert_self _ _)

/-- Away from `{P.2.partner hb, b}`, `rotatePair` preserves the partner involution of `P`. -/
theorem partner_rotatePair_of_mem_of_ne (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {b x : α} (hb : b ∈ s) (hx : x ∈ s)
    (hxb : x ≠ b) (hxa : x ≠ P.property.partner hb) :
    (rotatePair hu hv huv P hb).property.partner (mem_insert_of_mem (mem_insert_of_mem hx)) =
      P.property.partner hx := by
  apply (rotatePair hu hv huv P hb).property.partner_eq_of_pair_mem_parts
  rw [rotatePair_parts]
  refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦ ?_,
    P.property.pair_partner_mem_parts hx⟩))
  rcases mem_insert.mp (heq ▸ mem_insert_self x _ : x ∈
      ({P.property.partner hb, b} : Finset α)) with
    rfl | hm; exacts [hxa rfl, hxb (mem_singleton.mp hm)]

/-- Bridge to `TauCeti.PerfectMatching.reconnect`: when `insert u (insert v s) = univ`, adjoining
`{u, v}` via `insertOwnPair` and reconnecting `v` with `b ∈ s` yields the perfect matching of
`rotatePair hu hv huv P hb`. -/
theorem toPerfectMatching_insertOwnPair_reconnect [Fintype α] (hu : u ∉ s) (hv : v ∉ s)
    (huv : u ≠ v) (huniv : insert u (insert v s) = univ)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    (((insertOwnPair hu hv huv P).property.copy huniv).toPerfectMatching).reconnect v b =
      ((rotatePair hu hv huv P hb).property.copy huniv).toPerfectMatching := by
  let D_own := ((insertOwnPair hu hv huv P).property.copy huniv).toPerfectMatching
  let D_rot := ((rotatePair hu hv huv P hb).property.copy huniv).toPerfectMatching
  change D_own.reconnect v b = D_rot
  have hown_v : D_own.val v = u := by
    rw [← IsPairing.partner_eq_toPerfectMatching, IsPairing.partner_copy]
    exact partner_insertOwnPair_right hu hv huv P
  have hown_b : D_own.val b = P.property.partner hb := by
    rw [← IsPairing.partner_eq_toPerfectMatching, IsPairing.partner_copy]
    exact partner_insertOwnPair_of_mem hu hv huv P hb
  have hrot_v : D_rot.val v = b := by
    rw [← IsPairing.partner_eq_toPerfectMatching, IsPairing.partner_copy]
    exact partner_rotatePair_right hu hv huv P hb
  have hrot_u : D_rot.val u = P.property.partner hb := by
    rw [← IsPairing.partner_eq_toPerfectMatching, IsPairing.partner_copy]
    exact partner_rotatePair_left hu hv huv P hb
  have hbv : b ≠ v := fun h ↦ hv (h ▸ hb)
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  by_cases hxv : x = v
  · rw [hxv, TauCeti.PerfectMatching.reconnect_val_self hbv, hrot_v]
  by_cases hxb : x = b
  · rw [hxb, TauCeti.PerfectMatching.reconnect_val_right hbv, D_rot.apply_eq_of_apply_eq hrot_v]
  by_cases hxu : x = u
  · rw [hxu, ← hown_v, TauCeti.PerfectMatching.reconnect_val_val_self hbv, hown_b, hown_v, hrot_u]
  by_cases hxa : x = P.property.partner hb
  · rw [hxa, ← hown_b, TauCeti.PerfectMatching.reconnect_val_val_right hbv, hown_v, hown_b,
      D_rot.apply_eq_of_apply_eq hrot_u]
  have hxs : x ∈ s := by
    have hm : x ∈ insert u (insert v s) := huniv.symm ▸ mem_univ x
    exact ((mem_insert.mp hm).resolve_left hxu |> mem_insert.mp).resolve_left hxv
  rw [TauCeti.PerfectMatching.reconnect_val_of_ne hxv hxb (hown_v.symm ▸ hxu) (hown_b.symm ▸ hxa)]
  dsimp only [D_own, D_rot]
  rw [← IsPairing.partner_eq_toPerfectMatching, ← IsPairing.partner_eq_toPerfectMatching,
    IsPairing.partner_copy (insertOwnPair hu hv huv P).property huniv (mem_univ x),
    IsPairing.partner_copy (rotatePair hu hv huv P hb).property huniv (mem_univ x),
    partner_insertOwnPair_of_mem hu hv huv P hxs,
    partner_rotatePair_of_mem_of_ne hu hv huv P hb hxs hxb hxa]

/-- Orbit-partition form of `toPerfectMatching_insertOwnPair_reconnect`. -/
theorem toFinpartition_reconnect_toPerfectMatching_insertOwnPair [Fintype α] (hu : u ∉ s)
    (hv : v ∉ s) (huv : u ≠ v) (huniv : insert u (insert v s) = univ)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    ((((insertOwnPair hu hv huv P).property.copy huniv).toPerfectMatching).reconnect v
        b).toFinpartition =
      (rotatePair hu hv huv P hb).val.copy huniv := by
  rw [toPerfectMatching_insertOwnPair_reconnect hu hv huv huniv P hb,
    IsPairing.toFinpartition_toPerfectMatching]

/-- One-step growth of a pairing of `s` to `insert u (insert v s)` determined by `x ∈ insert u s`:
rotate the block of `x` if `x ∈ s`, or adjoin `{u, v}` if `x = u`. -/
def pairGrowStep (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) (x : {x // x ∈ insert u s}) :
    {Q : Finpartition (insert u (insert v s)) // Q.IsPairing} :=
  if hx : x.val ∈ s then rotatePair hu hv huv P hx else insertOwnPair hu hv huv P

/-- When `x.1 ∈ s`, `pairGrowStep` performs `rotatePair`. -/
theorem pairGrowStep_of_mem (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {x : {x // x ∈ insert u s}} (hx : x.val ∈ s) :
    pairGrowStep hu hv huv P x = rotatePair hu hv huv P hx := by simp [pairGrowStep, hx]

/-- When `x.1 = u`, `pairGrowStep` performs `insertOwnPair`. -/
theorem pairGrowStep_of_eq (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {x : {x // x ∈ insert u s}} (hx : x.val = u) :
    pairGrowStep hu hv huv P x = insertOwnPair hu hv huv P := by
  simp [pairGrowStep, show x.val ∉ s from fun h ↦ hu (hx ▸ h)]

/-- The partner of `v` in a pairing of `insert u (insert v s)`, lying in `insert u s`. -/
def pairLastPartner (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing}) :
    {x // x ∈ insert u s} :=
  ⟨Q.property.partner (mem_insert_of_mem (mem_insert_self v s)), by
    have hmem := Q.property.partner_mem (mem_insert_of_mem (mem_insert_self v s))
    have hne := Q.property.partner_ne (mem_insert_of_mem (mem_insert_self v s))
    simp only [mem_insert] at hmem ⊢; tauto⟩

/-- Underlying value of `Finpartition.pairLastPartner`. -/
@[simp]
theorem coe_pairLastPartner (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing}) :
    (pairLastPartner Q).val = Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) := by rfl

private lemma partner_left_ne_right_of_mem (hu : u ∉ s)
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing})
    (hb : Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) ∈ s) :
    Q.property.partner (mem_insert_self u (insert v s)) ≠ v := fun h ↦ by
  have huv_mem : {u, v} ∈ Q.val.parts := (Q.property.partner_eq_iff_pair_mem_parts _).mp h
  exact hu (Q.property.partner_eq_of_pair_mem_parts (by rwa [pair_comm]) ▸ hb)

/-- One-step reduction from a pairing of `insert u (insert v s)` to a pairing of `s`, reversing
`rotatePair` when `v`'s partner lies in `s` and erasing `{u, v}` otherwise. -/
def pairReduceStep (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing}) :
    {P : Finpartition s // P.IsPairing} :=
  if hb : Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) ∈ s then by
    let hv_m : v ∈ insert u (insert v s) := mem_insert_of_mem (mem_insert_self v s)
    let hu_m : u ∈ insert u (insert v s) := mem_insert_self u (insert v s)
    let a := Q.property.partner hu_m; let b := Q.property.partner hv_m
    have hav : a ≠ v := partner_left_ne_right_of_mem hu Q hb
    have ha : a ∈ s := ((mem_insert.mp (Q.property.partner_mem hu_m)).resolve_left
      (Q.property.partner_ne hu_m) |> mem_insert.mp).resolve_left hav
    have hB1 : {a, u} ∈ Q.val.parts := by
        rw [pair_comm]; exact Q.property.pair_partner_mem_parts hu_m
    have hB2 : {b, v} ∈ Q.val.parts := by
        rw [pair_comm]; exact Q.property.pair_partner_mem_parts hv_m
    have hab : a ≠ b := fun h ↦ by
      have hp := Q.val.eq_of_mem_parts hB1 (h ▸ hB2) (mem_insert_self a _) (mem_insert_self a _)
      have hu' : u ∈ ({a, v} : Finset α) := hp ▸ mem_insert_of_mem (mem_singleton_self u)
      rcases mem_insert.mp hu' with h' | h'; exacts [hu (h' ▸ ha), huv (mem_singleton.mp h')]
    have hB2_m : {b, v} ∈ (Q.val.erasePair hB1).parts := by
      rw [erasePair_parts]; refine mem_erase.mpr ⟨fun heq ↦ ?_, hB2⟩
      rcases mem_insert.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v) :
        v ∈ ({a, u} : Finset α)) with h | h
      exacts [hav h.symm, huv (mem_singleton.mp h).symm]
    have hcopy : ((((insert u (insert v s)).erase a).erase u).erase b).erase v =
        (s.erase a).erase b := by ext x; simp only [mem_erase, mem_insert]; grind
    exact ⟨insertPair ha (mem_erase.mpr ⟨hab.symm, hb⟩) (((Q.val.erasePair hB1).erasePair
      hB2_m).copy hcopy), (((Q.property.erasePair hB1).erasePair hB2_m).copy hcopy).insertPair ha
        (mem_erase.mpr ⟨hab.symm, hb⟩)⟩
  else
    have huv_m : {u, v} ∈ Q.val.parts := by
      have hbu : Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) = u :=
        (mem_insert.mp (pairLastPartner Q).property).resolve_right hb
      rw [pair_comm]; exact (Q.property.partner_eq_iff_pair_mem_parts _).mp hbu
    have hcopy : ((insert u (insert v s)).erase u).erase v = s := by
      ext x; simp only [mem_erase, mem_insert]; grind
    ⟨(Q.val.erasePair huv_m).copy hcopy, (Q.property.erasePair huv_m).copy hcopy⟩

private lemma pairReduceStep_parts_of_mem (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing})
    (hb : Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) ∈ s) :
    (pairReduceStep hu hv huv Q).val.parts =
      insert {Q.property.partner (mem_insert_self u (insert v s)),
        Q.property.partner (mem_insert_of_mem (mem_insert_self v s))}
        ((Q.val.parts.erase {Q.property.partner (mem_insert_self u (insert v s)), u}).erase
          {Q.property.partner (mem_insert_of_mem (mem_insert_self v s)), v}) := by
  simp [pairReduceStep, hb]

private lemma pairReduceStep_parts_of_notMem (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing})
    (hb : Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) ∉ s) :
    (pairReduceStep hu hv huv Q).val.parts = Q.val.parts.erase {u, v} := by
        simp [pairReduceStep, hb]

/-- `{u, v}` is a block of `Q` if and only if the partner of `v` in `Q` equals `u`. -/
theorem pair_mem_parts_iff_partner_eq
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing}) :
    {u, v} ∈ Q.val.parts ↔ Q.property.partner (mem_insert_of_mem (mem_insert_self v s)) = u := by
  rw [pair_comm, Q.property.partner_eq_iff_pair_mem_parts]

/-- Reducing after `insertOwnPair` recovers `P`. -/
@[simp] theorem pairReduceStep_insertOwnPair (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) :
    pairReduceStep hu hv huv (insertOwnPair hu hv huv P) = P := Subtype.ext (Finpartition.ext <| by
  rw [pairReduceStep_parts_of_notMem hu hv huv _ (by simpa using hu), insertOwnPair_parts,
    Finset.erase_insert (fun h ↦ hu (P.val.le h (mem_insert_self u {v})))])

/-- Reducing after `rotatePair` recovers `P`. -/
@[simp] theorem pairReduceStep_rotatePair (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) {b : α} (hb : b ∈ s) :
    pairReduceStep hu hv huv (rotatePair hu hv huv P hb) = P := by
  have hB : {P.property.partner hb, b} ∈ P.val.parts := by
    rw [pair_comm]; exact P.property.pair_partner_mem_parts hb
  have hnot1 : ({P.property.partner hb, u} : Finset α) ∉
      insert {b, v} (P.val.parts.erase {P.property.partner hb, b}) := by
    rw [mem_insert, mem_erase]; rintro (heq | ⟨_, hm⟩)
    · rcases mem_insert.mp (heq ▸ mem_insert_of_mem (mem_singleton_self u) :
        u ∈ ({b, v} : Finset α)) with h | h; exacts [hu (h ▸ hb), huv (mem_singleton.mp h)]
    · exact hu (P.val.le hm (mem_insert_of_mem (mem_singleton_self u)))
  have hnot2 : ({b, v} : Finset α) ∉ P.val.parts.erase {P.property.partner hb, b} := fun h ↦
    hv (P.val.le (mem_erase.mp h).2 (mem_insert_of_mem (mem_singleton_self v)))
  refine Subtype.ext (Finpartition.ext ?_)
  rw [pairReduceStep_parts_of_mem hu hv huv _ (by simpa using hb), partner_rotatePair_left,
    partner_rotatePair_right, rotatePair_parts, Finset.erase_insert hnot1,
    Finset.erase_insert hnot2, Finset.insert_erase hB]

/-- Extracting `pairLastPartner` after `pairGrowStep` recovers `x`. -/
@[simp] theorem pairLastPartner_pairGrowStep (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) (x : {x // x ∈ insert u s}) :
    pairLastPartner (pairGrowStep hu hv huv P x) = x := by
  by_cases hx : x.val ∈ s
  · ext; simp [pairGrowStep_of_mem hu hv huv P hx]
  · have hxu := (mem_insert.mp x.property).resolve_right hx; ext; simp [pairGrowStep_of_eq, hxu]

/-- Reducing after `pairGrowStep` recovers `P`. -/
@[simp] theorem pairReduceStep_pairGrowStep (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (P : {P : Finpartition s // P.IsPairing}) (x : {x // x ∈ insert u s}) :
    pairReduceStep hu hv huv (pairGrowStep hu hv huv P x) = P := by
  by_cases hx : x.val ∈ s
  · rw [pairGrowStep_of_mem hu hv huv P hx, pairReduceStep_rotatePair]
  · rw [pairGrowStep_of_eq hu hv huv P ((mem_insert.mp x.property).resolve_right hx),
      pairReduceStep_insertOwnPair]

/-- Growing from `(pairReduceStep Q, pairLastPartner Q)` recovers `Q`. -/
@[simp] theorem pairGrowStep_pairReduceStep_pairLastPartner (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing}) :
    pairGrowStep hu hv huv (pairReduceStep hu hv huv Q) (pairLastPartner Q) = Q := by
  by_cases hb : (pairLastPartner Q).val ∈ s
  · let a := Q.property.partner (mem_insert_self u (insert v s))
    let b := Q.property.partner (mem_insert_of_mem (mem_insert_self v s)); have hb' : b ∈ s := hb
    have hB1 : {a, u} ∈ Q.val.parts := by rw [pair_comm]; exact Q.property.pair_partner_mem_parts _
    have hB2 : {b, v} ∈ Q.val.parts := by rw [pair_comm]; exact Q.property.pair_partner_mem_parts _
    have hB2_ne : ({b, v} : Finset α) ≠ {a, u} := fun heq ↦ by
      rcases mem_insert.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v) :
        v ∈ ({a, u} : Finset α)) with h | h
      exacts [partner_left_ne_right_of_mem hu Q hb' h.symm, huv (mem_singleton.mp h).symm]
    have hab_notMem : ({a, b} : Finset α) ∉ (Q.val.parts.erase {a, u}).erase {b, v} := fun hm ↦ by
      rcases mem_erase.mp (mem_erase.mp hm).2 with ⟨hne1, hmem0⟩
      exact disjoint_left.mp (Q.val.disjoint hmem0 hB1 hne1)
        (mem_insert_self a {b}) (mem_insert_self a {u})
    have hred_p : (pairReduceStep hu hv huv Q).property.partner hb = a :=
      (pairReduceStep hu hv huv Q).property.partner_eq_of_pair_mem_parts (by
        rw [pair_comm, pairReduceStep_parts_of_mem hu hv huv Q hb']; exact mem_insert_self _ _)
    refine Subtype.ext (Finpartition.ext ?_)
    rw [pairGrowStep_of_mem hu hv huv _ hb, rotatePair_parts, hred_p,
      pairReduceStep_parts_of_mem hu hv huv Q hb', coe_pairLastPartner,
      Finset.erase_insert hab_notMem, Finset.insert_erase (mem_erase.mpr ⟨hB2_ne, hB2⟩),
      Finset.insert_erase hB1]
  · have hbu : (pairLastPartner Q).val = u :=
      (mem_insert.mp (pairLastPartner Q).property).resolve_right hb
    refine Subtype.ext (Finpartition.ext ?_)
    rw [pairGrowStep_of_eq hu hv huv _ hbu, insertOwnPair_parts,
      pairReduceStep_parts_of_notMem hu hv huv Q hb,
      Finset.insert_erase ((pair_mem_parts_iff_partner_eq Q).mpr hbu)]

/-- Canonical step equivalence decomposing pairings of `insert u (insert v s)` into pairings of `s`
together with the partner of `v` in `insert u s`. -/
def pairStepEquiv (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v) :
    {Q : Finpartition (insert u (insert v s)) // Q.IsPairing} ≃
      {P : Finpartition s // P.IsPairing} × {x // x ∈ insert u s} where
  toFun Q := (pairReduceStep hu hv huv Q, pairLastPartner Q)
  invFun p := pairGrowStep hu hv huv p.1 p.2
  left_inv Q := pairGrowStep_pairReduceStep_pairLastPartner hu hv huv Q
  right_inv p := Prod.ext (pairReduceStep_pairGrowStep hu hv huv p.1 p.2)
    (pairLastPartner_pairGrowStep hu hv huv p.1 p.2)

/-- Forward evaluation of `Finpartition.pairStepEquiv`. -/
@[simp] theorem pairStepEquiv_apply (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (Q : {Q : Finpartition (insert u (insert v s)) // Q.IsPairing}) :
    pairStepEquiv hu hv huv Q = (pairReduceStep hu hv huv Q, pairLastPartner Q) := by rfl

/-- Inverse evaluation of `Finpartition.pairStepEquiv`. -/
@[simp] theorem pairStepEquiv_symm_apply (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v)
    (p : {P : Finpartition s // P.IsPairing} × {x // x ∈ insert u s}) :
    (pairStepEquiv hu hv huv).symm p = pairGrowStep hu hv huv p.1 p.2 := by rfl

end GeneralRotation

/-- Pair partitions (2-partitions) of `{1, ..., 2 * n}`. -/
abbrev IccPairing (n : ℕ) := {P : Finpartition (Finset.Icc 1 (2 * n)) // P.IsPairing}

namespace IccPairing

/-- Construct an `IccPairing n` directly from its block finset `parts` by verifying block size `2`,
pairwise disjointness, and union `Finset.Icc 1 (2 * n)`. -/
@[expose] def ofParts (n : ℕ) (parts : Finset (Finset ℕ)) (hcard : ∀ B ∈ parts, #B = 2)
    (hdisj : ∀ B₁ ∈ parts, ∀ B₂ ∈ parts, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hunion : parts.biUnion id = Finset.Icc 1 (2 * n)) : IccPairing n :=
  ⟨{ parts := parts
     supIndep := Set.PairwiseDisjoint.supIndep fun B₁ hB₁ B₂ hB₂ hne ↦ hdisj B₁ hB₁ B₂ hB₂ hne
     sup_parts := by rw [Finset.sup_eq_biUnion, hunion]
     bot_notMem := fun h ↦ by have hc := hcard ∅ h; simp at hc }, isPairing_iff.mpr hcard⟩

/-- The parts of `IccPairing.ofParts` are the given finset `parts`. -/
@[simp] theorem ofParts_parts (n : ℕ) (parts : Finset (Finset ℕ)) (hcard : ∀ B ∈ parts, #B = 2)
    (hdisj : ∀ B₁ ∈ parts, ∀ B₂ ∈ parts, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hunion : parts.biUnion id = Finset.Icc 1 (2 * n)) :
    (ofParts n parts hcard hdisj hunion).val.parts = parts := rfl

/-- The unique pair partition of `∅ = Finset.Icc 1 0`. -/
@[expose] def zero : IccPairing 0 := ofParts 0 ∅ (by decide) (by decide) (by decide)

/-- The unique pair partition `{{1, 2}}` of `{1, 2} = Finset.Icc 1 2`. -/
@[expose] def one : IccPairing 1 := ofParts 1 {{1, 2}} (by decide) (by decide) (by decide)

/-- There is a unique pair partition of `Finset.Icc 1 0`. -/
instance instUniqueZero : Unique (IccPairing 0) where
  default := zero
  uniq π := Subtype.ext (Finpartition.ext <| by rw [parts_eq_empty_iff.mpr (by decide)]; rfl)

/-- There is a unique pair partition of `Finset.Icc 1 2`. -/
instance instUniqueOne : Unique (IccPairing 1) where
  default := one
  uniq π := by
    have h1 : 1 ∈ Finset.Icc 1 (2 * 1) := by decide
    have hp_m := π.property.partner_mem h1; have hp_ne := π.property.partner_ne h1
    have hp2 : π.property.partner h1 = 2 := by rw [mem_Icc] at hp_m; omega
    have h12 : ({1, 2} : Finset ℕ) ∈ π.val.parts := by
      have h := π.property.pair_partner_mem_parts h1; rwa [hp2] at h
    have hcard := π.property.card_eq_two_mul; have hIcc : #(Finset.Icc 1 (2 * 1)) = 2 := by decide
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (by omega : #π.val.parts = 1)
    have hBeq : B = {1, 2} := (mem_singleton.mp (hB ▸ h12)).symm
    exact Subtype.ext (Finpartition.ext <| by rw [hB, hBeq]; rfl)

section InductiveStep

private lemma notMem_Icc_one (n : ℕ) : 2 * n + 1 ∉ Finset.Icc 1 (2 * n) := by simp [mem_Icc]

private lemma notMem_Icc_two (n : ℕ) : 2 * n + 2 ∉ Finset.Icc 1 (2 * n) := by simp [mem_Icc]

private lemma insert_insert_Icc (n : ℕ) :
    insert (2 * n + 1) (insert (2 * n + 2) (Finset.Icc 1 (2 * n))) =
      Finset.Icc 1 (2 * (n + 1)) := by ext x; simp only [mem_insert, mem_Icc]; omega

private lemma insert_Icc_eq (n : ℕ) :
    insert (2 * n + 1) (Finset.Icc 1 (2 * n)) = Finset.Icc 1 (2 * n + 1) := by
  ext x; simp only [mem_insert, mem_Icc]; omega

/-- Adjoin the new block `{2 * n + 1, 2 * n + 2}` to a 2-partition `π` of `{1, ..., 2 * n}`. -/
def insertOwnPair {n : ℕ} (π : IccPairing n) : IccPairing (n + 1) :=
  let Q := Finpartition.insertOwnPair (notMem_Icc_one n) (notMem_Icc_two n) (by omega) π
  ⟨Q.val.copy (insert_insert_Icc n), Q.property.copy (insert_insert_Icc n)⟩

/-- The parts of `π.insertOwnPair` are `insert {2 * n + 1, 2 * n + 2} π.1.parts`. -/
@[simp, grind =] theorem insertOwnPair_parts {n : ℕ} (π : IccPairing n) :
    (π.insertOwnPair).val.parts = insert {2 * n + 1, 2 * n + 2} π.val.parts := by
        simp [insertOwnPair]

/-- Rotate `{π.2.partner hb, b}` with `2 * n + 1` and `2 * n + 2`, replacing `{a, b}` by
`{a, 2 * n + 1}` and `{b, 2 * n + 2}`. -/
def rotatePair {n : ℕ} (π : IccPairing n) {b : ℕ} (hb : b ∈ Finset.Icc 1 (2 * n)) :
    IccPairing (n + 1) :=
  let Q := Finpartition.rotatePair (notMem_Icc_one n) (notMem_Icc_two n) (by omega) π hb
  ⟨Q.val.copy (insert_insert_Icc n), Q.property.copy (insert_insert_Icc n)⟩

/-- The parts of `π.rotatePair hb` replace `{a, b}` by `{a, 2 * n + 1}` and `{b, 2 * n + 2}`. -/
@[simp, grind =] theorem rotatePair_parts {n : ℕ} (π : IccPairing n) {b : ℕ}
    (hb : b ∈ Finset.Icc 1 (2 * n)) :
    (π.rotatePair hb).val.parts =
      insert {π.property.partner hb, 2 * n + 1}
        (insert {b, 2 * n + 2} (π.val.parts.erase {π.property.partner hb, b})) := by
            simp [rotatePair]

/-- Prodinger's one-step growth on `IccPairing n`: given `x ∈ Finset.Icc 1 (2 * n + 1)`, rotate the
block containing `x` if `x ≤ 2 * n`, and adjoin `{2 * n + 1, 2 * n + 2}` if `x = 2 * n + 1`. -/
def growStep {n : ℕ} (π : IccPairing n) (x : Finset.Icc 1 (2 * n + 1)) : IccPairing (n + 1) :=
  if hx : x.val ∈ Finset.Icc 1 (2 * n) then π.rotatePair hx else π.insertOwnPair

/-- Evaluation of `IccPairing.growStep` when `x.1 ∈ Finset.Icc 1 (2 * n)`. -/
theorem growStep_of_mem {n : ℕ} (π : IccPairing n) {x : Finset.Icc 1 (2 * n + 1)}
    (hx : x.val ∈ Finset.Icc 1 (2 * n)) : π.growStep x = π.rotatePair hx := by simp [growStep, hx]

/-- Evaluation of `IccPairing.growStep` when `x.1 = 2 * n + 1`. -/
theorem growStep_of_eq {n : ℕ} (π : IccPairing n) {x : Finset.Icc 1 (2 * n + 1)}
    (hx : x.val = 2 * n + 1) : π.growStep x = π.insertOwnPair := by
  simp [growStep, show x.val ∉ Finset.Icc 1 (2 * n) from fun h ↦ notMem_Icc_one n (hx ▸ h)]

/-- The last trapezoidal letter `π'.2.partner (2 * n + 2) ∈ Finset.Icc 1 (2 * n + 1)`. -/
def lastLetter {n : ℕ} (π' : IccPairing (n + 1)) : Finset.Icc 1 (2 * n + 1) :=
  ⟨π'.property.partner (x := 2 * n + 2) (mem_Icc.mpr (by omega)), by
    have hmem := mem_Icc.mp (π'.property.partner_mem (x := 2 * n + 2) (mem_Icc.mpr (by omega)))
    have hne := π'.property.partner_ne (x :=
        2 * n + 2) (mem_Icc.mpr (by omega)); rw [mem_Icc]; omega⟩

/-- Underlying natural-number value of `IccPairing.lastLetter`. -/
@[simp] theorem coe_lastLetter {n : ℕ} (π' : IccPairing (n + 1)) :
    (π'.lastLetter : ℕ) = π'.property.partner (x := 2 * n + 2) (mem_Icc.mpr (by omega)) := by rfl

/-- One-step reduction from `IccPairing (n + 1)` to `IccPairing n`, inverse to `growStep`. -/
def reduceStep {n : ℕ} (π' : IccPairing (n + 1)) : IccPairing n :=
  Finpartition.pairReduceStep (notMem_Icc_one n) (notMem_Icc_two n) (by omega)
    ⟨π'.val.copy (insert_insert_Icc n).symm, π'.property.copy (insert_insert_Icc n).symm⟩

private lemma copy_growStep_eq {n : ℕ} (π : IccPairing n) (x : Finset.Icc 1 (2 * n + 1)) :
    (⟨(π.growStep x).val.copy (insert_insert_Icc n).symm,
      (π.growStep x).property.copy (insert_insert_Icc n).symm⟩ :
        {Q : Finpartition (insert (2 * n + 1) (insert (2 * n + 2) (Finset.Icc 1 (2 * n)))) //
          Q.IsPairing}) =
      Finpartition.pairGrowStep (notMem_Icc_one n) (notMem_Icc_two n) (by omega) π
        ⟨x.val, (insert_Icc_eq n).symm ▸ x.property⟩ := by
  let x' : {y // y ∈ insert (2 * n + 1) (Finset.Icc 1 (2 * n))} :=
    ⟨x.val, (insert_Icc_eq n).symm ▸ x.property⟩
  by_cases hx : x.val ∈ Finset.Icc 1 (2 * n)
  · have hx' : x'.val ∈ Finset.Icc 1 (2 * n) := hx
    exact Subtype.ext (Finpartition.ext <| by
      rw [copy_parts, growStep_of_mem π hx, rotatePair_parts,
        pairGrowStep_of_mem _ _ _ π hx', Finpartition.rotatePair_parts])
  · have hxeq : x.val = 2 * n + 1 := by
      have := mem_Icc.mp x.property; simp only [mem_Icc] at hx; omega
    have hxeq' : x'.val = 2 * n + 1 := hxeq
    exact Subtype.ext (Finpartition.ext <| by
      rw [copy_parts, growStep_of_eq π hxeq, insertOwnPair_parts,
        pairGrowStep_of_eq _ _ _ π hxeq', Finpartition.insertOwnPair_parts])

/-- Extracting `lastLetter` after `growStep` recovers `x`. -/
@[simp] theorem lastLetter_growStep {n : ℕ} (π : IccPairing n) (x : Finset.Icc 1 (2 * n + 1)) :
    (π.growStep x).lastLetter = x := Subtype.ext <| by
  simpa [Finpartition.pairLastPartner_pairGrowStep] using
    congrArg (fun Q ↦ (Finpartition.pairLastPartner Q).val) (copy_growStep_eq π x)

/-- Reducing after `growStep` recovers `π`. -/
@[simp] theorem reduceStep_growStep {n : ℕ} (π : IccPairing n) (x : Finset.Icc 1 (2 * n + 1)) :
    (π.growStep x).reduceStep = π := by
  rw [reduceStep, copy_growStep_eq, pairReduceStep_pairGrowStep]

/-- Growing from `(π'.reduceStep, π'.lastLetter)` recovers `π'`. -/
@[simp] theorem growStep_reduceStep_lastLetter {n : ℕ} (π' : IccPairing (n + 1)) :
    (π'.reduceStep).growStep π'.lastLetter = π' := by
  let Q : {Q : Finpartition (insert (2 * n + 1) (insert (2 * n + 2) (Finset.Icc 1 (2 * n)))) //
      Q.IsPairing} :=
          ⟨π'.val.copy (insert_insert_Icc n).symm, π'.property.copy (insert_insert_Icc n).symm⟩
  have hcopy := copy_growStep_eq π'.reduceStep π'.lastLetter
  have hlast : (⟨(π'.lastLetter : ℕ), (insert_Icc_eq n).symm ▸ π'.lastLetter.property⟩ :
      {x // x ∈ insert (2 * n + 1) (Finset.Icc 1 (2 * n))}) = pairLastPartner Q :=
    Subtype.ext <| (IsPairing.partner_copy π'.property (insert_insert_Icc n).symm
      (mem_insert_of_mem (mem_insert_self (2 * n + 2) _))).symm
  have hred : π'.reduceStep = pairReduceStep (notMem_Icc_one n) (notMem_Icc_two n) (by omega) Q :=
    rfl
  rw [hlast, hred, pairGrowStep_pairReduceStep_pairLastPartner] at hcopy
  exact Subtype.ext (Finpartition.ext (by
    simpa [Q, ← hred] using congrArg (fun R ↦ R.val.parts) hcopy))

/-- Prodinger's canonical step equivalence
`IccPairing (n + 1) ≃ IccPairing n × Finset.Icc 1 (2 * n + 1)`. -/
def stepEquiv (n : ℕ) : IccPairing (n + 1) ≃ IccPairing n × Finset.Icc 1 (2 * n + 1) where
  toFun π' := (π'.reduceStep, π'.lastLetter)
  invFun p := p.1.growStep p.2
  left_inv π' := growStep_reduceStep_lastLetter π'
  right_inv p := Prod.ext (reduceStep_growStep p.1 p.2) (lastLetter_growStep p.1 p.2)

/-- Forward evaluation of `IccPairing.stepEquiv`. -/
@[simp] theorem stepEquiv_apply (n : ℕ) (π' : IccPairing (n + 1)) :
    stepEquiv n π' = (π'.reduceStep, π'.lastLetter) := by rfl

/-- Inverse evaluation of `IccPairing.stepEquiv`. -/
@[simp] theorem stepEquiv_symm_apply (n : ℕ) (p : IccPairing n × Finset.Icc 1 (2 * n + 1)) :
    (stepEquiv n).symm p = p.1.growStep p.2 := by rfl

private lemma pair_two_mul_add_one_mem_parts_iff {n : ℕ} (π' : IccPairing (n + 1)) :
    {2 * n + 1, 2 * n + 2} ∈ π'.val.parts ↔ (π'.lastLetter : ℕ) = 2 * n + 1 := by
  rw [coe_lastLetter, pair_comm, π'.property.partner_eq_iff_pair_mem_parts]

end InductiveStep

section StanleyEnumeration

private def finTwoEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  right_inv k := Fin.ext (by dsimp only; omega)

private def pairOfPerm (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (i : Fin n) : Finset ℕ :=
  {(σ (finTwoEquiv n (i, 0))).val + 1, (σ (finTwoEquiv n (i, 1))).val + 1}

private lemma card_pairOfPerm (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (i : Fin n) :
    #(pairOfPerm n σ i) = 2 := card_pair fun h ↦ by
  have harg := congrArg Fin.val (σ.injective (Fin.ext (by omega :
    (σ (finTwoEquiv n (i, 0))).val = (σ (finTwoEquiv n (i, 1))).val)))
  simp only [finTwoEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one] at harg; omega

private lemma disjoint_pairOfPerm {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) {i j : Fin n}
    (hij : i ≠ j) : Disjoint (pairOfPerm n σ i) (pairOfPerm n σ j) :=
  disjoint_left.mpr fun _ hxi hxj ↦ by
    simp only [pairOfPerm, mem_insert, mem_singleton] at hxi hxj
    have hinj : ∀ a b : Fin n × Fin 2,
        (σ (finTwoEquiv n a)).val + 1 = (σ (finTwoEquiv n b)).val + 1 → a.1 = b.1 := fun a b hab ↦
      congrArg Prod.fst ((finTwoEquiv n).injective (σ.injective (Fin.ext (by omega))))
    rcases hxi with rfl | rfl <;> rcases hxj with h | h
    exacts [hij (hinj (i, 0) (j, 0) h), hij (hinj (i, 0) (j, 1) h),
      hij (hinj (i, 1) (j, 0) h), hij (hinj (i, 1) (j, 1) h)]

/-- The pair partition of `{1, ..., 2 * n}` obtained by grouping the sequence
`(σ 0 + 1, σ 1 + 1, ..., σ (2 * n - 1) + 1)` into `n` consecutive unordered pairs. -/
def ofPerm (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : IccPairing n :=
  ofParts n (Finset.univ.image (pairOfPerm n σ))
    (fun B hB ↦ by obtain ⟨i, -, rfl⟩ := mem_image.mp hB; exact card_pairOfPerm n σ i)
    (fun B₁ hB₁ B₂ hB₂ hne ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hB₁; obtain ⟨j, -, rfl⟩ := mem_image.mp hB₂
      exact disjoint_pairOfPerm σ (fun h ↦ hne (congrArg _ h)))
    (by
      ext x; simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq, mem_Icc]
      refine ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · simp only [pairOfPerm, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
      · let k : Fin (2 * n) := σ.symm ⟨x - 1, by omega⟩
        rcases hkb : (finTwoEquiv n).symm k with ⟨i, b⟩
        have hev : (σ (finTwoEquiv n (i, b))).val + 1 = x := by
          rw [← hkb, (finTwoEquiv n).apply_symm_apply]; simp [k]; omega
        refine ⟨pairOfPerm n σ i, ⟨i, rfl⟩, ?_⟩
        simp only [pairOfPerm, mem_insert, mem_singleton]
        fin_cases b; exacts [Or.inl hev.symm, Or.inr hev.symm])

/-- The parts of `IccPairing.ofPerm n σ` are the `n` consecutive pairs from `σ`. -/
@[simp] theorem ofPerm_parts (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    (ofPerm n σ).val.parts = Finset.univ.image (fun i : Fin n ↦
      ({(σ ⟨2 * i.val, by omega⟩).val + 1, (σ ⟨2 * i.val + 1, by omega⟩).val +
          1} : Finset ℕ)) := by rfl

/-- `IccPairing.ofPerm n` is surjective onto `IccPairing n`. -/
theorem ofPerm_surjective (n : ℕ) : Function.Surjective (ofPerm n) := fun π ↦ by
  have hcards : #π.val.parts = n := by
      have h := π.property.card_eq_two_mul; rw [Nat.card_Icc] at h; omega
  let e : Fin n ≃ π.val.parts := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcards])).symm
  let ep : Fin n → Fin 2 → ℕ := fun i b ↦
    let hne := π.val.nonempty_of_mem_parts (e i).property
    if b = 0 then hne.choose else π.property.partner (π.val.le (e i).property hne.choose_spec)
  have hep_m : ∀ i b, ep i b ∈ (e i).val := fun i b ↦ by
    dsimp only [ep]; split_ifs
    · exact (π.val.nonempty_of_mem_parts (e i).property).choose_spec
    · have hm :=
        π.property.partner_mem_part (π.val.le (e i).property (π.val.nonempty_of_mem_parts
            (e i).property).choose_spec)
      rwa [π.val.part_eq_of_mem (e i).property (π.val.nonempty_of_mem_parts
          (e i).property).choose_spec] at hm
  have hep_ne : ∀ i, ep i 0 ≠ ep i 1 := fun i ↦ by
    dsimp only [ep]; simp only [↓reduceIte, one_ne_zero]
    exact (π.property.partner_ne (π.val.le (e i).property (π.val.nonempty_of_mem_parts
        (e i).property).choose_spec)).symm
  let g : Fin (2 * n) → Fin (2 * n) := fun k ↦
    let p := (finTwoEquiv n).symm k
    have hIcc := mem_Icc.mp (π.val.le (e p.1).property (hep_m p.1 p.2))
    ⟨ep p.1 p.2 - 1, by omega⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    set p₁ := (finTwoEquiv n).symm k₁; set p₂ := (finTwoEquiv n).symm k₂
    have h1 := (mem_Icc.mp (π.val.le (e p₁.1).property (hep_m p₁.1 p₁.2))).1
    have h2 := (mem_Icc.mp (π.val.le (e p₂.1).property (hep_m p₂.1 p₂.2))).1
    have hv : ep p₁.1 p₁.2 - 1 = ep p₂.1 p₂.2 - 1 := congrArg Fin.val h
    have heq : ep p₁.1 p₁.2 = ep p₂.1 p₂.2 := by omega
    have hfst : p₁.1 = p₂.1 :=
        e.injective (Subtype.ext (π.val.eq_of_mem_parts (e p₁.1).property (e p₂.1).property
      (hep_m p₁.1 p₁.2) (heq ▸ hep_m p₂.1 p₂.2)))
    have hsnd : p₁.2 = p₂.2 := by
      rw [hfst] at heq; rcases p₁ with ⟨_, b₁⟩; rcases p₂ with ⟨_, b₂⟩
      fin_cases b₁ <;> fin_cases b₂
      exacts [rfl, (hep_ne _ heq).elim, (hep_ne _ heq.symm).elim, rfl]
    exact (finTwoEquiv n).symm.injective (Prod.ext hfst hsnd)
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, Subtype.ext (Finpartition.ext <| Finset.ext fun B ↦ ?_)⟩
  have hpair : ∀ i, pairOfPerm n σ i = (e i).val := fun i ↦ by
    have hval : ∀ b, (g (finTwoEquiv n (i, b))).val + 1 = ep i b := fun b ↦ by
      have h1 := (mem_Icc.mp (π.val.le (e i).property (hep_m i b))).1
      change ep ((finTwoEquiv n).symm (finTwoEquiv n (i, b))).1
        ((finTwoEquiv n).symm (finTwoEquiv n (i, b))).2 - 1 + 1 = ep i b
      rw [(finTwoEquiv n).symm_apply_apply]; dsimp only; omega
    change ({(g (finTwoEquiv n (i, 0))).val + 1, (g (finTwoEquiv n (i, 1))).val + 1} : Finset ℕ) = _
    rw [hval 0, hval 1]
    exact eq_of_subset_of_card_le (fun x hx ↦ (mem_insert.mp hx).elim (· ▸ hep_m i 0)
      (fun h ↦ mem_singleton.mp h ▸ hep_m i 1))
      (by rw [isPairing_iff.mp π.property (e i).val (e i).property, card_pair (hep_ne i)])
  change B ∈ Finset.univ.image (pairOfPerm n _) ↔ B ∈ π.val.parts
  simp only [mem_image, mem_univ, true_and, hpair]
  exact ⟨fun ⟨i, h⟩ ↦ h ▸ (e i).property,
    fun hB ↦ ⟨e.symm ⟨B, hB⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

private def permBlock {n : ℕ} (τ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    Equiv.Perm (Fin (2 * n)) :=
  (finTwoEquiv n).symm.trans (({
    toFun := fun p ↦ (τ p.1, if flip p.1 then Equiv.swap 0 1 p.2 else p.2)
    invFun := fun p ↦ (τ.symm p.1, if flip (τ.symm p.1) then Equiv.swap 0 1 p.2 else p.2)
    left_inv := fun p ↦ Prod.ext (τ.symm_apply_apply p.1) (by
      dsimp only; rw [τ.symm_apply_apply]; split_ifs <;> simp)
    right_inv := fun p ↦ Prod.ext (τ.apply_symm_apply p.1) (by dsimp only; split_ifs <;> simp) } :
    Equiv.Perm (Fin n × Fin 2)).trans (finTwoEquiv n))

private lemma permBlock_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (i : Fin n) (b : Fin 2) :
    permBlock τ flip (finTwoEquiv n (i, b)) =
      finTwoEquiv n (τ i, if flip i then Equiv.swap 0 1 b else b) := by simp [permBlock]

private lemma ofPerm_permBlock {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (τ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    ofPerm n ((permBlock τ flip).trans σ) = ofPerm n σ := Subtype.ext (Finpartition.ext <|
  Finset.ext fun B ↦ by
    change B ∈ Finset.univ.image (pairOfPerm n ((permBlock τ flip).trans σ)) ↔
      B ∈ Finset.univ.image (pairOfPerm n σ)
    have hp : ∀ i, pairOfPerm n ((permBlock τ flip).trans σ) i = pairOfPerm n σ (τ i) := fun i ↦ by
      dsimp only [pairOfPerm, Equiv.trans_apply]; rw [permBlock_apply, permBlock_apply]
      cases flip i <;> simp [pair_comm]
    simp only [mem_image, mem_univ, true_and, hp]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨τ i, h⟩, fun ⟨j, h⟩ ↦ ⟨τ.symm j, by simpa using h⟩⟩)

/-- Stanley's fiber equivalence: permutations in the fiber of `π : IccPairing n` under
`IccPairing.ofPerm` correspond bijectively to `Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
noncomputable def ofPermFiberEquiv {n : ℕ} (π : IccPairing n) :
    {σ : Equiv.Perm (Fin (2 * n)) // ofPerm n σ = π} ≃ Equiv.Perm (Fin n) × (Fin n → Bool) := by
  let σ₀ := Classical.choose (ofPerm_surjective n π)
  have hσ₀ : ofPerm n σ₀ = π := Classical.choose_spec (ofPerm_surjective n π)
  let F : Equiv.Perm (Fin n) × (Fin n → Bool) → {σ : Equiv.Perm (Fin (2 * n)) // ofPerm n σ = π} :=
    fun p ↦ ⟨(permBlock p.1 p.2).trans σ₀, by rw [ofPerm_permBlock, hσ₀]⟩
  have hF_inj : Function.Injective F := by
    rintro ⟨τ₁, fl₁⟩ ⟨τ₂, fl₂⟩ h
    have hp : permBlock τ₁ fl₁ = permBlock τ₂ fl₂ := Equiv.ext fun k ↦
      σ₀.injective (Equiv.congr_fun (congrArg Subtype.val h) k)
    have h0 : ∀ i, (τ₁ i, if fl₁ i then Equiv.swap (0 : Fin 2) 1 0 else 0) =
        (τ₂ i, if fl₂ i then Equiv.swap (0 : Fin 2) 1 0 else 0) := fun i ↦ by
      have hi := Equiv.congr_fun hp (finTwoEquiv n (i, 0))
      rw [permBlock_apply, permBlock_apply] at hi; exact (finTwoEquiv n).injective hi
    refine Prod.ext (Equiv.ext fun i ↦ (Prod.mk.inj (h0 i)).1) (funext fun i ↦ ?_)
    have hb := (Prod.mk.inj (h0 i)).2
    cases h1 : fl₁ i <;> cases h2 : fl₂ i <;> simp [h1, h2] at hb ⊢
  have hF_surj : Function.Surjective F := by
    rintro ⟨σ, hσ⟩
    have hex : ∀ i : Fin n, ∃ j : Fin n, pairOfPerm n σ₀ j = pairOfPerm n σ i := fun i ↦ by
      have hmem : pairOfPerm n σ i ∈ (ofPerm n σ₀).val.parts := by
        rw [hσ₀, ← hσ]; exact mem_image_of_mem (pairOfPerm n σ) (mem_univ i)
      obtain ⟨j, -, hj⟩ := mem_image.mp hmem; exact ⟨j, hj⟩
    let f : Fin n → Fin n := fun i ↦ Classical.choose (hex i)
    have hf : ∀ i, pairOfPerm n σ₀ (f i) = pairOfPerm n σ i := fun i ↦ Classical.choose_spec (hex i)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne; have hdisj := disjoint_pairOfPerm σ hne
      rw [← hf i, hij, hf j, disjoint_self] at hdisj
      have hc := card_pairOfPerm n σ j; simp [hdisj] at hc
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let fl : Fin n → Bool := fun i ↦
      decide (σ (finTwoEquiv n (i, 0)) = σ₀ (finTwoEquiv n (τ i, 1)))
    refine ⟨(τ, fl), Subtype.ext (Equiv.ext fun k ↦ ?_)⟩
    rcases hkb : (finTwoEquiv n).symm k with ⟨i, b⟩
    rw [← (finTwoEquiv n).apply_symm_apply k, hkb]
    change σ₀ (permBlock τ fl (finTwoEquiv n (i, b))) = σ (finTwoEquiv n (i, b))
    rw [permBlock_apply]
    have hne₀ : σ (finTwoEquiv n (i, 0)) ≠ σ (finTwoEquiv n (i, 1)) := fun h ↦ by
      have := congrArg Prod.snd ((finTwoEquiv n).injective (σ.injective h)); simp at this
    have hmem : ∀ c : Fin 2, σ (finTwoEquiv n (i, c)) = σ₀ (finTwoEquiv n (τ i, 0)) ∨
        σ (finTwoEquiv n (i, c)) = σ₀ (finTwoEquiv n (τ i, 1)) := fun c ↦ by
      have hm : (σ (finTwoEquiv n (i, c))).val + 1 ∈ pairOfPerm n σ₀ (τ i) :=
        hf i ▸ by
          fin_cases c; exacts [mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)]
      simp only [pairOfPerm, mem_insert, mem_singleton] at hm
      exact hm.imp (fun h ↦ Fin.ext (by omega)) (fun h ↦ Fin.ext (by omega))
    fin_cases b <;> by_cases hfl : σ (finTwoEquiv n (i, 0)) = σ₀ (finTwoEquiv n (τ i, 1))
    · simp [fl, hfl]
    · simp [fl, (hmem 0).resolve_right hfl]
    · simp [fl, hfl, (hmem 1).resolve_right (fun h ↦ hne₀ (hfl.trans h.symm))]
    · have h00 := (hmem 0).resolve_right hfl
      simp [fl, hfl, (hmem 1).resolve_left (fun h ↦ hne₀ (h00.trans h.symm))]
  exact (Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).symm

/-- Every fiber of `IccPairing.ofPerm n` has cardinality `2 ^ n * n !`. -/
theorem card_fiber_ofPerm {n : ℕ} (π : IccPairing n) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦ ofPerm n σ = π) = 2 ^ n * n ! := by
  rw [← Fintype.card_subtype, Fintype.card_congr (ofPermFiberEquiv π), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- Double-counting identity: `Fintype.card (IccPairing n) * (2 ^ n * n !) = (2 * n)!`. -/
theorem card_mul_two_pow_mul_factorial (n : ℕ) :
    Fintype.card (IccPairing n) * (2 ^ n * n !) = (2 * n)! := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := ofPerm n) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ mem_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h, Finset.sum_congr rfl fun π _ ↦ card_fiber_ofPerm π, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- Stanley's quotient formula: `Fintype.card (IccPairing n) = (2 * n)! / (2 ^ n * n !)`. -/
theorem card_eq_factorial_div (n : ℕ) :
    Fintype.card (IccPairing n) = (2 * n)! / (2 ^ n * n !) := by
  rw [← card_mul_two_pow_mul_factorial n, Nat.mul_div_cancel _ (by positivity)]

/-- The number of 2-partitions of `{1, ..., 2 * n}` equals `(2 * n - 1)‼`. -/
theorem card_eq_doubleFactorial (n : ℕ) : Fintype.card (IccPairing n) = (2 * n - 1)‼ := by
  rw [card_eq_factorial_div, Nat.factorial_two_mul_div_two_pow_mul_factorial]

end StanleyEnumeration

section AdditiveSplit

/-- For `1 ≤ n`, the number of 2-partitions of `{1, ..., 2 * n}` containing `{2 * n - 1, 2 * n}`
equals `(2 * n - 3)‼`. -/
theorem card_filter_ownPair_mem (n : ℕ) (hn : 1 ≤ n) :
    #(Finset.univ.filter fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∈ π.val.parts) =
      (2 * n - 3)‼ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : #(Finset.univ.filter fun π' : IccPairing (k + 1) ↦
      {2 * k + 1, 2 * k + 2} ∈ π'.val.parts) =
      #(Finset.univ.filter fun p : IccPairing k × Finset.Icc 1 (2 * k + 1) ↦
        (p.2 : ℕ) = 2 * k + 1) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (stepEquiv k) pair_two_mul_add_one_mem_parts_iff)
  have hfilt : (Finset.univ.filter fun p : IccPairing k × Finset.Icc 1 (2 * k + 1) ↦
      (p.2 : ℕ) = 2 * k + 1) = Finset.univ ×ˢ {⟨2 * k + 1, by rw [mem_Icc]; omega⟩} := by
    ext ⟨π, x⟩; simp [Subtype.ext_iff, eq_comm]
  rw [hfilt, Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one,
    card_eq_doubleFactorial] at h1
  simpa [Nat.mul_add] using h1

/-- For `1 ≤ n`, the number of 2-partitions of `{1, ..., 2 * n}` not containing
`{2 * n - 1, 2 * n}` equals `(2 * n - 2) * (2 * n - 3)‼`. -/
theorem card_filter_ownPair_notMem (n : ℕ) (hn : 1 ≤ n) :
    #(Finset.univ.filter fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∉ π.val.parts) =
      (2 * n - 2) * (2 * n - 3)‼ := by
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (IccPairing n)))
    (fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∈ π.val.parts)
  rw [Finset.card_univ, card_eq_doubleFactorial, card_filter_ownPair_mem n hn] at htot
  have hrec := Nat.one_add_two_mul_sub_two_mul_doubleFactorial hn
  rw [Nat.add_mul, Nat.one_mul] at hrec; omega

/-- Additive-split count: `#{own pair} + #{rotated} = (1 + (2 * n - 2)) * (2 * n - 3)‼`. -/
theorem card_ownPair_add_card_not_ownPair (n : ℕ) (hn : 1 ≤ n) :
    #(Finset.univ.filter fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∈ π.val.parts) +
      #(Finset.univ.filter fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∉ π.val.parts) =
      (1 + (2 * n - 2)) * (2 * n - 3)‼ := by
  rw [card_filter_ownPair_mem n hn, card_filter_ownPair_notMem n hn, Nat.add_mul, Nat.one_mul]

/-- Additive-split enumeration: `#{own pair} + #{rotated} = (2 * n - 1)‼`. -/
theorem card_ownPair_add_card_not_ownPair_eq_doubleFactorial (n : ℕ) (hn : 1 ≤ n) :
    #(Finset.univ.filter fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∈ π.val.parts) +
      #(Finset.univ.filter fun π : IccPairing n ↦ {2 * n - 1, 2 * n} ∉ π.val.parts) =
      (2 * n - 1)‼ := by
  rw [card_ownPair_add_card_not_ownPair n hn, Nat.one_add_two_mul_sub_two_mul_doubleFactorial hn]

end AdditiveSplit

section Witnesses

/-- Concrete 2-partition `{{1, 2}, {3, 4}}` of `{1, 2, 3, 4}` containing `{3, 4}`. -/
@[expose] def exampleTwoOwnPair : IccPairing 2 :=
  ofParts 2 {{1, 2}, {3, 4}} (by decide) (by decide) (by decide)

/-- Concrete 2-partition `{{1, 3}, {2, 4}}` of `{1, 2, 3, 4}` arising by rotating `{1, 2}`. -/
@[expose] def exampleTwoRotated : IccPairing 2 :=
  ofParts 2 {{1, 3}, {2, 4}} (by decide) (by decide) (by decide)

/-- `exampleTwoOwnPair` contains `{3, 4}` while `exampleTwoRotated` does not. -/
theorem exampleTwoOwnPair_mem_and_notMem :
    ({3, 4} : Finset ℕ) ∈ exampleTwoOwnPair.val.parts ∧
      ({3, 4} : Finset ℕ) ∉ exampleTwoRotated.val.parts := by decide

/-- Rotating `IccPairing.one` at `2` yields `exampleTwoRotated`. -/
theorem rotatePair_one_two : one.rotatePair (b := 2) (by decide) = exampleTwoRotated := by
  refine Subtype.ext (Finpartition.ext ?_)
  have hp : one.property.partner (by decide : 2 ∈ Finset.Icc 1 (2 * 1)) = 1 :=
    one.property.partner_eq_of_pair_mem_parts (by decide)
  rw [rotatePair_parts, hp]; decide

/-- `IccPairing 2` is nontrivial, witnessed by `exampleTwoOwnPair ≠ exampleTwoRotated`. -/
instance nontrivial_two : Nontrivial (IccPairing 2) :=
  ⟨⟨exampleTwoOwnPair, exampleTwoRotated, by decide⟩⟩

end Witnesses

end IccPairing

end Finpartition
