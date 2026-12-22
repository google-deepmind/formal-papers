/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Circular.Defs
public import PaperLib.Order.Interval.Betweenness.Defs

import PaperLib.Order.Circular.BasepointCut
import Mathlib.Data.ZMod.Basic

/-!
# Strict Cycle Orders, CircularOrder Equivalence, and Modular Cycle Orders

This module develops the correspondence between Huntington's strict cycle orders
(`Order.Betweenness.IsStrictCycleOrder`) and Mathlib's reflexive `CircularOrder` via
Huntington–Novák total cyclic orders (`Order.Circular.IsTotalCyclicOrder`) on arbitrary
universe-polymorphic carriers, together with the canonical modular cycle order
`Order.Betweenness.zmodCycleOrder` on `ZMod p` and the classification of finite strict cycle
orders up to ternary relation isomorphism `Order.Betweenness.RelIso`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Order.Betweenness.toReflCyclicRel`: reflexive completion
  $r(a, b, c) \vee a = b \vee b = c \vee c = a$ of a ternary relation $r$.
* `Order.Betweenness.IsStrictCycleOrder.toCircularOrder`: canonical `CircularOrder` structure on $V$
  induced by a strict cycle order $r$, with non-strict relation `toReflCyclicRel r` and strict
  relation $r$.
* `Order.Betweenness.zmodCycleOrder`: canonical modular cycle order on `ZMod p` defined via
  positive natural step lengths $l, t, s > 0$ summing to $p$.

## Main results

* `Order.Betweenness.sbtw_isStrictCycleOrder`: on any `CircularOrder`, strict cyclic betweenness
  `sbtw` satisfies `IsStrictCycleOrder`.
* `Order.Betweenness.IsStrictCycleOrder.isTotalCyclicOrder_toReflCyclicRel`: the reflexive
  completion `toReflCyclicRel r` of a strict cycle order satisfies
  `Order.Circular.IsTotalCyclicOrder`.
* `Order.Betweenness.IsStrictCycleOrder.toCircularOrder_btw_iff`,
  `Order.Betweenness.IsStrictCycleOrder.toCircularOrder_sbtw_iff`: characterizations of `btw` and
  `sbtw` in `IsStrictCycleOrder.toCircularOrder`.
* `Order.Betweenness.IsStrictCycleOrder.exists_fin_relIso`: every strict cycle order on a finite
  type $V$ is isomorphic via `RelIso` to `sbtw` on `Fin (Nat.card V)`.
* `Order.Betweenness.zmodCycleOrder_eq_sbtw`,
  `Order.Betweenness.isStrictCycleOrder_zmodCycleOrder`: for positive modulus `[NeZero p]`,
  `zmodCycleOrder p` coincides with `sbtw` on `ZMod p` and forms a strict cycle order.
* `Order.Betweenness.IsStrictCycleOrder.exists_relIso_zmodCycleOrder`: every strict cycle order on
  a finite nonempty type $V$ is isomorphic via `RelIso` to `zmodCycleOrder (Nat.card V)`.
* `Order.Betweenness.zmodCycleOrder_three_zero_one_two`,
  `Order.Betweenness.not_isSymmetricEnds_zmodCycleOrder_three`: positive and non-symmetry
  witnesses for `zmodCycleOrder 3`.

## References

* E. V. Huntington, *A New Set of Postulates for Betweenness, with Proof of Complete Independence*,
  Trans. Amer. Math. Soc. **26** (1924), 257–282, `doi:10.1090/s0002-9947-1924-1501278-0`.
* E. V. Huntington, *Inter-Relations Among the Four Principal Types of Order*,
  Trans. Amer. Math. Soc. **38** (1935), 1–9, `doi:10.1090/s0002-9947-1935-1501800-1`.
* V. Novák, *Cyclically ordered sets*, Czechoslovak Math. J. **32** (1982), 460–473,
  `doi:10.21136/cmj.1982.101821`.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Ch. 1–2, `doi:10.1017/cbo9780511809088`,
  ISBN 0-521-78451-4.
* Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña, *A characterization of locally
  ordered ternary relations in terms of digraphs*, arXiv:2509.11956 (2025) (source licensed
  under CC BY 4.0).

## Tags

strict cycle order, circular order, cyclic order, betweenness, modular cycle order
-/

namespace Order.Betweenness

public section

section CircularCorrespondence

variable {V : Type*}

/-- On any `CircularOrder`, strict cyclic betweenness `sbtw` forms a strict cycle order. -/
theorem sbtw_isStrictCycleOrder [CircularOrder V] :
    IsStrictCycleOrder (sbtw : V → V → V → Prop) := by
  refine ⟨?_, fun _ _ _ habc hacb ↦ habc.not_sbtw hacb.cyclic_left, ?_,
    fun _ _ _ h ↦ h.cyclic_left,
    fun _ _ _ _ habc hbxc ↦ (hbxc.cyclic_left.trans_left habc.cyclic_right).cyclic_left⟩
  · intro a b c hab hbc hac
    rcases btw_total a b c with h | h
    · exact Or.inl (Order.Circular.sbtw_iff_btw_and_ne.mpr ⟨h, hab, hbc, hac.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Order.Circular.sbtw_iff_btw_and_ne.mpr ⟨h, hbc.symm, hab.symm, hac⟩)))))
  · intro a b c habc
    obtain ⟨_, hab, hbc, hca⟩ := Order.Circular.sbtw_iff_btw_and_ne.mp habc
    exact ⟨hab, hbc, hca.symm⟩

/-- Reflexive completion $r(a, b, c) \vee a = b \vee b = c \vee c = a$ of a ternary relation
$r$. -/
@[expose]
def toReflCyclicRel (r : V → V → V → Prop) (a b c : V) : Prop :=
  r a b c ∨ a = b ∨ b = c ∨ c = a

/-- Definitional formula for `Order.Betweenness.toReflCyclicRel`. -/
lemma toReflCyclicRel_def (r : V → V → V → Prop) :
    toReflCyclicRel r = fun a b c ↦ r a b c ∨ a = b ∨ b = c ∨ c = a := rfl

/-- Unfolding characterization of `Order.Betweenness.toReflCyclicRel`. -/
@[simp, grind =]
lemma toReflCyclicRel_iff {r : V → V → V → Prop} {a b c : V} :
    toReflCyclicRel r a b c ↔ r a b c ∨ a = b ∨ b = c ∨ c = a := Iff.rfl

private lemma rel_of_toReflCyclicRel {r : V → V → V → Prop} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h : toReflCyclicRel r a b c) : r a b c := by
  rcases toReflCyclicRel_iff.mp h with hr | rfl | rfl | hca
  · exact hr
  · exact absurd rfl hab
  · exact absurd rfl hbc
  · exact absurd hca.symm hac

/-- Reflexive completion `toReflCyclicRel r` of a strict cycle order satisfies
`Order.Circular.IsTotalCyclicOrder`. -/
theorem IsStrictCycleOrder.isTotalCyclicOrder_toReflCyclicRel {r : V → V → V → Prop}
    (hr : IsStrictCycleOrder r) : Order.Circular.IsTotalCyclicOrder (toReflCyclicRel r) := by
  rw [Order.Circular.isTotalCyclicOrder_iff, Order.Circular.isPartialCyclicOrder_iff]
  refine ⟨⟨fun c ↦ Or.inr (Or.inl rfl), ?_, ?_, ?_, fun a _ c _ ↦ Or.inr (Or.inl rfl)⟩, ?_⟩
  · rintro a b c (h₁ | hab | hbc | hca) (h₂ | hba | hac | hcb)
    · exact (hr.isLeftAsymm h₁ h₂).elim
    all_goals first | exact Or.inl ‹_› | exact Or.inl (Eq.symm ‹_›) |
      exact Or.inr (Or.inl ‹_›) | exact Or.inr (Or.inl (Eq.symm ‹_›)) |
      exact Or.inr (Or.inr ‹_›) | exact Or.inr (Or.inr (Eq.symm ‹_›))
  · intro a b c d hab hac had hbc _hbd hcd h₁ h₂
    have habc : r a b c := rel_of_toReflCyclicRel hab hbc hac h₁
    have hacd : r a c d := rel_of_toReflCyclicRel hac hcd had h₂
    exact ⟨Or.inl (hr.isInnerLeftTrans hacd habc), Or.inl (hr.isInnerShiftTrans hacd habc)⟩
  · rintro a b c (h | rfl | rfl | rfl)
    · exact Or.inl (hr.isCyclicShift h)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro a b c
    rcases eq_or_ne a b with rfl | hab
    · exact Or.inl (Or.inr (Or.inl rfl))
    rcases eq_or_ne b c with rfl | hbc
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    rcases eq_or_ne a c with rfl | hac
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    exact (hr.dichotomy hab hbc hac).imp (fun h ↦ Or.inl h.1) (fun h ↦ Or.inl h.2.2)

/-- Canonical `CircularOrder` structure induced by a strict cycle order $r$, with `btw` given by
`toReflCyclicRel r` and `sbtw` equal to $r$. -/
@[expose, instance_reducible]
def IsStrictCycleOrder.toCircularOrder {r : V → V → V → Prop}
    (hr : IsStrictCycleOrder r) : CircularOrder V where
  btw := toReflCyclicRel r
  sbtw := r
  btw_refl _ := Or.inr (Or.inl rfl)
  btw_cyclic_left := hr.isTotalCyclicOrder_toReflCyclicRel.isPartialCyclicOrder.cyclic_left
  sbtw_iff_btw_not_btw := by
    refine ⟨fun h ↦ ⟨Or.inl h, ?_⟩, fun ⟨hbtw, hnot⟩ ↦ ?_⟩
    · rintro (hcba | hcb | hba | hac)
      · exact hr.not_symm_ends h hcba
      · exact hr.isStrictTriple.ne_right h hcb.symm
      · exact hr.isStrictTriple.ne_left h hba.symm
      · exact hr.isStrictTriple.ne_ends h hac
    · rcases toReflCyclicRel_iff.mp hbtw with h | rfl | rfl | rfl
      · exact h
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hnot
  sbtw_trans_left h₁ h₂ := hr.isInnerMidTrans h₁ h₂
  btw_antisymm := hr.isTotalCyclicOrder_toReflCyclicRel.antisymm_ends
  btw_total := hr.isTotalCyclicOrder_toReflCyclicRel.total_swap_ends

/-- Definitional formula for the `SBtw` structure of `IsStrictCycleOrder.toCircularOrder`. -/
lemma IsStrictCycleOrder.toCircularOrder_def {r : V → V → V → Prop} (hr : IsStrictCycleOrder r) :
    hr.toCircularOrder.toSBtw = ⟨r⟩ := rfl

/-- Characterization of `Btw.btw` in `IsStrictCycleOrder.toCircularOrder`. -/
lemma IsStrictCycleOrder.toCircularOrder_btw_iff {r : V → V → V → Prop}
    (hr : IsStrictCycleOrder r) {a b c : V} :
    @Btw.btw V hr.toCircularOrder.toBtw a b c ↔ toReflCyclicRel r a b c := Iff.rfl

/-- Characterization of `SBtw.sbtw` in `IsStrictCycleOrder.toCircularOrder`. -/
lemma IsStrictCycleOrder.toCircularOrder_sbtw_iff {r : V → V → V → Prop}
    (hr : IsStrictCycleOrder r) {a b c : V} :
    @SBtw.sbtw V hr.toCircularOrder.toSBtw a b c ↔ r a b c := Iff.rfl

/-- Every strict cycle order on a finite type $V$ is isomorphic via `RelIso` to `sbtw` on
`Fin (Nat.card V)`. -/
theorem IsStrictCycleOrder.exists_fin_relIso [Finite V] {r : V → V → V → Prop}
    (hr : IsStrictCycleOrder r) :
    Nonempty (RelIso r (sbtw : Fin (Nat.card V) → Fin (Nat.card V) → Fin (Nat.card V) → Prop)) := by
  let : CircularOrder V := hr.toCircularOrder
  obtain ⟨n, ⟨E⟩⟩ := Order.Circular.exists_fin_circleOrderEquiv V
  have hn : n = Nat.card V := by simpa [Nat.card_fin] using (Nat.card_congr E.toEquiv).symm
  subst hn
  exact ⟨⟨E.toEquiv, E.map_sbtw_iff⟩⟩

end CircularCorrespondence

section ModularCycleOrders

variable {V : Type*}

/-- Canonical modular cycle order on `ZMod p`: $j = i + l$, $k = j + t$, and $i = k + s$ in
`ZMod p` for positive natural step lengths $l, t, s > 0$ summing to $l + t + s = p$. -/
@[expose]
def zmodCycleOrder (p : ℕ) (i j k : ZMod p) : Prop :=
  ∃ l t s : ℕ, 0 < l ∧ 0 < t ∧ 0 < s ∧ l + t + s = p ∧
    j = i + (l : ZMod p) ∧ k = j + (t : ZMod p) ∧ i = k + (s : ZMod p)

/-- Definitional formula for `Order.Betweenness.zmodCycleOrder`. -/
lemma zmodCycleOrder_def (p : ℕ) :
    zmodCycleOrder p = fun i j k : ZMod p ↦
      ∃ l t s : ℕ, 0 < l ∧ 0 < t ∧ 0 < s ∧ l + t + s = p ∧
        j = i + (l : ZMod p) ∧ k = j + (t : ZMod p) ∧ i = k + (s : ZMod p) := rfl

/-- Unfolding characterization of `Order.Betweenness.zmodCycleOrder`. -/
lemma zmodCycleOrder_iff {p : ℕ} {i j k : ZMod p} :
    zmodCycleOrder p i j k ↔ ∃ l t s : ℕ, 0 < l ∧ 0 < t ∧ 0 < s ∧ l + t + s = p ∧
      j = i + (l : ZMod p) ∧ k = j + (t : ZMod p) ∧ i = k + (s : ZMod p) := Iff.rfl

private lemma mod_eq_of_lt_two_mul {p x : ℕ} (hx : x < 2 * p) :
    x % p = if x < p then x else x - p := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hge : p ≤ x := Nat.le_of_not_lt hlt
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private lemma zmodCycleOrder_succ_iff_sbtw {n : ℕ} (i j k : ZMod (n + 1)) :
    zmodCycleOrder (n + 1) i j k ↔ sbtw i j k := by
  let fi : Fin (n + 1) := i
  let fj : Fin (n + 1) := j
  let fk : Fin (n + 1) := k
  have hsbtw : sbtw i j k ↔ sbtw fi fj fk := Iff.rfl
  have hvi : i.val = fi.val := rfl
  have hvj : j.val = fj.val := rfl
  have hvk : k.val = fk.val := rfl
  have hi_lt := fi.isLt
  have hj_lt := fj.isLt
  have hk_lt := fk.isLt
  have hstep : ∀ {x y : ZMod (n + 1)} {m : ℕ},
      x.val + m = y.val ∨ x.val + m = (n + 1) + y.val → y = x + (m : ZMod (n + 1)) := by
    intro x y m hm
    have hy := y.val_lt
    exact ZMod.val_injective (n + 1) (by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, mod_eq_of_lt_two_mul (by omega)]
      split_ifs <;> omega)
  rw [zmodCycleOrder_iff, hsbtw, Fin.sbtw_iff]
  simp only [Fin.lt_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, t, s, hl, ht, hs, hsum, hj, hk, -⟩
    have hj_val : fj.val = (fi.val + l) % (n + 1) := by
      simpa [ZMod.val_add, ZMod.val_natCast, Nat.add_mod, hvi, hvj] using congrArg ZMod.val hj
    have hk_val : fk.val = (fj.val + t) % (n + 1) := by
      simpa [ZMod.val_add, ZMod.val_natCast, Nat.add_mod, hvj, hvk] using congrArg ZMod.val hk
    rw [mod_eq_of_lt_two_mul (by omega)] at hj_val
    split_ifs at hj_val with h1 <;>
      · rw [hj_val, mod_eq_of_lt_two_mul (by omega)] at hk_val
        split_ifs at hk_val with h2 <;> omega
  · rintro (⟨hij, hjk⟩ | ⟨hjk, hki⟩ | ⟨hki, hij⟩)
    · exact ⟨fj.val - fi.val, fk.val - fj.val, (n + 1) +
        fi.val - fk.val, by omega, by omega, by omega,
        by omega, hstep (by omega), hstep (by omega), hstep (by omega)⟩
    · exact ⟨(n + 1) +
        fj.val - fi.val, fk.val - fj.val, fi.val - fk.val, by omega, by omega, by omega,
        by omega, hstep (by omega), hstep (by omega), hstep (by omega)⟩
    · exact ⟨fj.val - fi.val, (n + 1) +
        fk.val - fj.val, fi.val - fk.val, by omega, by omega, by omega,
        by omega, hstep (by omega), hstep (by omega), hstep (by omega)⟩

/-- For `p : ℕ` with `[NeZero p]`, `zmodCycleOrder p` coincides with `sbtw` on `ZMod p`. -/
theorem zmodCycleOrder_eq_sbtw (p : ℕ) [NeZero p] :
    zmodCycleOrder p = (sbtw : ZMod p → ZMod p → ZMod p → Prop) := by
  rcases p with _ | n
  · exact absurd rfl (NeZero.ne 0)
  ext i j k
  exact zmodCycleOrder_succ_iff_sbtw i j k

/-- For any positive modulus $p$ (`[NeZero p]`), `zmodCycleOrder p` is a strict cycle order. -/
theorem isStrictCycleOrder_zmodCycleOrder (p : ℕ) [NeZero p] :
    IsStrictCycleOrder (zmodCycleOrder p) :=
  zmodCycleOrder_eq_sbtw p ▸ sbtw_isStrictCycleOrder

private def finRelIsoZModSucc (n : ℕ) :
    RelIso (sbtw : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Prop)
      (sbtw : ZMod (n + 1) → ZMod (n + 1) → ZMod (n + 1) → Prop) := ⟨Equiv.refl _, Iff.rfl⟩

/-- Every strict cycle order on a finite nonempty type $V$ (`0 < Nat.card V`) is isomorphic via
`RelIso` to `zmodCycleOrder (Nat.card V)`. -/
theorem IsStrictCycleOrder.exists_relIso_zmodCycleOrder [Finite V] [Nonempty V]
    {r : V → V → V → Prop} (hr : IsStrictCycleOrder r) :
    Nonempty (RelIso r (zmodCycleOrder (Nat.card V))) := by
  obtain ⟨e⟩ := hr.exists_fin_relIso
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := V)).ne'
  rw [hn] at e ⊢
  rw [zmodCycleOrder_eq_sbtw (n + 1)]
  exact ⟨e.trans (finRelIsoZModSucc n)⟩

/-- Positive witness for `zmodCycleOrder 3` on `(0, 1, 2)`. -/
theorem zmodCycleOrder_three_zero_one_two : zmodCycleOrder 3 0 1 2 :=
  ⟨1, 1, 1, by omega, by omega, by omega, by omega, by decide, by decide, by decide⟩

/-- Negative witness: `zmodCycleOrder 3` is not endpoint-symmetric (`¬ IsSymmetricEnds`). -/
theorem not_isSymmetricEnds_zmodCycleOrder_three : ¬ IsSymmetricEnds (zmodCycleOrder 3) :=
  fun hs ↦ (isStrictCycleOrder_zmodCycleOrder 3).isLeftAsymm
    ((isStrictCycleOrder_zmodCycleOrder 3).isCyclicShift zmodCycleOrder_three_zero_one_two)
    (hs zmodCycleOrder_three_zero_one_two)

end ModularCycleOrders

end
end Order.Betweenness
