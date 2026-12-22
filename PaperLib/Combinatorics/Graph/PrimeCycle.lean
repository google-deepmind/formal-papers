/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Zify

/-!
# Prime Cycles and Primitive-Repetition Factorization on Serre Graphs

This module develops rooted closed walks, cyclic shifts, repetitions, non-backtracking (reduced)
closed walks, primitive closed walks, unique primitive-repetition factorization, and the prime
cycle quotient `TauCeti.SerreGraph.PrimeCycle` on universe-polymorphic Serre graphs
(`TauCeti.SerreGraph`).

## Main declarations

* `TauCeti.SerreGraph.RootedClosedWalk`, `TauCeti.SerreGraph.RootedClosedWalk.nextIdx`,
  `TauCeti.SerreGraph.RootedClosedWalk.rotate`, `TauCeti.SerreGraph.RootedClosedWalk.repeatWalk`:
  rooted closed walks of positive length, cyclic successor index, cyclic rotation, and `c`-fold
  walk repetition.
* `TauCeti.SerreGraph.RootedClosedWalk.IsReducedClosedWalk`,
  `TauCeti.SerreGraph.RootedClosedWalk.IsPrimitiveClosedWalk`,
  `TauCeti.SerreGraph.existsUnique_primitive_repeat`: non-backtracking and primitivity predicates
  and unique factorization of every reduced closed walk as a repetition of a primitive walk.
* `TauCeti.SerreGraph.PrimitiveClosedWalk`, `TauCeti.SerreGraph.primitiveCycleSetoid`,
  `TauCeti.SerreGraph.PrimeCycle`, `TauCeti.SerreGraph.PrimeCycle.mk`: the quotient of primitive
  closed walks by cyclic shift.
* `TauCeti.SerreGraph.RootedClosedWalk.edgeNorm`, `TauCeti.SerreGraph.PrimeCycle.length`,
  `TauCeti.SerreGraph.PrimeCycle.edgeNorm`, `TauCeti.SerreGraph.PrimeCycle.metricLength`:
  shift-invariant combinatorial length, multiplicative edge-transition norm, and metric length.
* `TauCeti.SerreGraph.roseUnitLoop`, `TauCeti.SerreGraph.roseUnitPrimeCycleEquiv`,
  `TauCeti.SerreGraph.rose_unit_primeCycle_witness`: explicit classification of primitive closed
  walks and prime cycles on the 1-loop bouquet `rose Unit`.

## References

* Mariia Vetluzhskikh, Dmitry Zakharov, *Critical groups in harmonic abelian quotients*,
  arXiv:2409.04629 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace TauCeti.SerreGraph

/-! ### Rooted Closed Walks, Cyclic Rotation, and Repetition -/

section RootedClosedWalks

variable {Γ : SerreGraph.{u, v}}

/-- A rooted closed walk of positive length in a Serre graph `Γ`, represented by a positive
length `len` and a cyclically contiguous sequence of darts `Fin len → Γ.E`. -/
@[ext]
structure RootedClosedWalk (Γ : SerreGraph.{u, v}) where
  /-- The positive combinatorial length (number of darts) of the closed walk. -/
  len : ℕ
  /-- Positivity of the walk length. -/
  len_pos : 0 < len
  /-- The sequence of darts traversed by the walk. -/
  darts : Fin len → Γ.E
  /-- Cyclic contiguity: target of step `i` equals source of step `(i + 1) mod len`. -/
  contiguous : ∀ i : Fin len,
    Γ.tgt (darts i) = Γ.src (darts ⟨(i.val + 1) % len, Nat.mod_lt _ len_pos⟩)

/-- Two rooted closed walks of equal length with pointwise equal darts at every index `< len`
are equal. -/
theorem RootedClosedWalk.ext_of_len_eq {C₁ C₂ : Γ.RootedClosedWalk} (hlen : C₁.len = C₂.len)
    (hdarts : ∀ (k : ℕ) (hk₁ : k < C₁.len) (hk₂ : k < C₂.len),
      C₁.darts ⟨k, hk₁⟩ = C₂.darts ⟨k, hk₂⟩) : C₁ = C₂ := by
  rcases C₁ with ⟨l₁, p₁, d₁, c₁⟩; rcases C₂ with ⟨l₂, p₂, d₂, c₂⟩
  dsimp at hlen hdarts; subst hlen
  have hd : d₁ = d₂ := funext fun ⟨k, hk⟩ ↦ hdarts k hk hk
  subst hd; rfl

private lemma darts_eq_of_walk_eq {C₁ C₂ : Γ.RootedClosedWalk} (h : C₁ = C₂) (k : ℕ)
    (hk₁ : k < C₁.len) (hk₂ : k < C₂.len) : C₁.darts ⟨k, hk₁⟩ = C₂.darts ⟨k, hk₂⟩ := by
  subst h; rfl

private lemma add_sub_mod_self_eq_zero {r n : ℕ} (hn : 0 < n) :
    (r + (n - r % n)) % n = 0 := by
  have h : r + (n - r % n) = n * (r / n + 1) := by
    have hdiv := Nat.div_add_mod r n
    have hlt := Nat.mod_lt r hn
    rw [mul_add, mul_one]; omega
  rw [h, Nat.mul_mod_right]

/-- The cyclic successor index `(i + 1) mod C.len` along a rooted closed walk `C`. -/
def RootedClosedWalk.nextIdx (C : Γ.RootedClosedWalk) (i : Fin C.len) : Fin C.len :=
  ⟨(i.val + 1) % C.len, Nat.mod_lt _ C.len_pos⟩

/-- Definitional unfolding of `RootedClosedWalk.nextIdx`. -/
theorem RootedClosedWalk.nextIdx_def (C : Γ.RootedClosedWalk) :
    C.nextIdx = fun i ↦ ⟨(i.val + 1) % C.len, Nat.mod_lt _ C.len_pos⟩ := by rfl

/-- Value of `RootedClosedWalk.nextIdx`. -/
@[simp, grind =]
theorem RootedClosedWalk.val_nextIdx (C : Γ.RootedClosedWalk) (i : Fin C.len) :
    (C.nextIdx i).val = (i.val + 1) % C.len := by rfl

private lemma nextIdx_shift_mod {n : ℕ} (i : Fin n) (r : ℕ) :
    ((i.val + 1) % n + r) % n = ((i.val + r) % n + 1) % n := by
  rw [Nat.add_mod ((i.val + 1) % n) r n, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((i.val + r) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]

/-- Cyclic rotation of a rooted closed walk `C` by `r` steps forward. -/
def RootedClosedWalk.rotate (C : Γ.RootedClosedWalk) (r : ℕ) : Γ.RootedClosedWalk where
  len := C.len
  len_pos := C.len_pos
  darts i := C.darts ⟨(i.val + r) % C.len, Nat.mod_lt _ C.len_pos⟩
  contiguous i := by
    have hidx : (⟨((i.val + 1) % C.len + r) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
        C.nextIdx ⟨(i.val + r) % C.len, Nat.mod_lt _ C.len_pos⟩ := Fin.ext (nextIdx_shift_mod i r)
    rw [hidx]; exact C.contiguous ⟨(i.val + r) % C.len, Nat.mod_lt _ C.len_pos⟩

/-- Length of a rotated walk equals the original length. -/
@[simp, grind =]
theorem RootedClosedWalk.len_rotate (C : Γ.RootedClosedWalk) (r : ℕ) :
    (C.rotate r).len = C.len := by rfl

/-- Darts of a rotated walk `C.rotate r`. -/
@[simp, grind =]
theorem RootedClosedWalk.darts_rotate (C : Γ.RootedClosedWalk) (r : ℕ)
    (i : Fin (C.rotate r).len) :
    (C.rotate r).darts i = C.darts ⟨(i.val + r) % C.len, Nat.mod_lt _ C.len_pos⟩ := by rfl

/-- Rotating a rooted closed walk by `0` steps leaves it unchanged. -/
@[simp, grind =]
theorem RootedClosedWalk.rotate_zero (C : Γ.RootedClosedWalk) : C.rotate 0 = C := by
  exact RootedClosedWalk.ext_of_len_eq rfl fun _ _ hk₂ ↦
    congrArg C.darts (Fin.ext (Nat.mod_eq_of_lt hk₂))

/-- Rotating by `r` and then by `s` equals rotating by `r + s`. -/
@[simp, grind =]
theorem RootedClosedWalk.rotate_rotate (C : Γ.RootedClosedWalk) (r s : ℕ) :
    (C.rotate r).rotate s = C.rotate (r + s) := by
  refine RootedClosedWalk.ext_of_len_eq rfl fun k _ _ ↦ congrArg C.darts <| Fin.ext ?_
  dsimp [rotate]
  rw [Nat.add_mod ((k + s) % C.len) r C.len, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_right_comm, Nat.add_assoc]

/-- Rotating a rooted closed walk by `r % C.len` agrees with rotating by `r`. -/
theorem RootedClosedWalk.rotate_mod_len (C : Γ.RootedClosedWalk) (r : ℕ) :
    C.rotate (r % C.len) = C.rotate r := by
  refine RootedClosedWalk.ext_of_len_eq rfl fun k _ _ ↦ congrArg C.darts <| Fin.ext ?_
  dsimp [rotate]; rw [Nat.add_mod k (r % C.len) C.len, Nat.mod_mod, ← Nat.add_mod]

/-- Rotating a rooted closed walk by its own length `C.len` returns `C`. -/
@[simp, grind =]
theorem RootedClosedWalk.rotate_len (C : Γ.RootedClosedWalk) : C.rotate C.len = C := by
  rw [← C.rotate_mod_len, Nat.mod_self, C.rotate_zero]

/-- The `c`-fold repetition (`0 < c`) of a rooted closed walk `C`. -/
def RootedClosedWalk.repeatWalk (C : Γ.RootedClosedWalk) (c : ℕ) (hc : 0 < c) :
    Γ.RootedClosedWalk where
  len := c * C.len
  len_pos := Nat.mul_pos hc C.len_pos
  darts j := C.darts ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩
  contiguous j := by
    have hidx : (⟨((j.val + 1) % (c * C.len)) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
        C.nextIdx ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩ := Fin.ext <| by
      dsimp [nextIdx]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left C.len c),
        Nat.add_mod (j.val % C.len) 1 C.len, Nat.mod_mod, ← Nat.add_mod]
    rw [hidx]; exact C.contiguous ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩

/-- Length of a `c`-fold repeated walk is `c * C.len`. -/
@[simp, grind =]
theorem RootedClosedWalk.len_repeatWalk (C : Γ.RootedClosedWalk) (c : ℕ) (hc : 0 < c) :
    (C.repeatWalk c hc).len = c * C.len := by rfl

/-- Darts of a `c`-fold repeated walk `C.repeatWalk c hc`. -/
@[simp, grind =]
theorem RootedClosedWalk.darts_repeatWalk (C : Γ.RootedClosedWalk) (c : ℕ) (hc : 0 < c)
    (j : Fin (C.repeatWalk c hc).len) :
    (C.repeatWalk c hc).darts j = C.darts ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩ := by rfl

/-- The `1`-fold repetition of a rooted closed walk equals itself. -/
@[simp, grind =]
theorem RootedClosedWalk.repeatWalk_one (C : Γ.RootedClosedWalk) :
    C.repeatWalk 1 Nat.one_pos = C := by
  exact RootedClosedWalk.ext_of_len_eq (Nat.one_mul C.len) fun _ _ hk₂ ↦
    congrArg C.darts (Fin.ext (Nat.mod_eq_of_lt hk₂))

/-- Iterated repetition `(C.repeatWalk c₁ hc₁).repeatWalk c₂ hc₂` equals
`C.repeatWalk (c₂ * c₁) (Nat.mul_pos hc₂ hc₁)`. -/
theorem RootedClosedWalk.repeatWalk_repeatWalk (C : Γ.RootedClosedWalk)
    {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (C.repeatWalk c₁ hc₁).repeatWalk c₂ hc₂ = C.repeatWalk (c₂ * c₁) (Nat.mul_pos hc₂ hc₁) := by
  exact RootedClosedWalk.ext_of_len_eq (Nat.mul_assoc c₂ c₁ C.len).symm fun k _ _ ↦
    congrArg C.darts (Fin.ext (Nat.mod_mod_of_dvd k (dvd_mul_left C.len c₁)))

/-! ### Non-Backtracking, Primitivity, and Unique Factorization -/

/-- A rooted closed walk is *reduced* (non-backtracking and tailless) if no dart is immediately
followed by its reverse, including across the wrap-around step from `len - 1` to `0`. -/
def RootedClosedWalk.IsReducedClosedWalk (C : Γ.RootedClosedWalk) : Prop :=
  ∀ i : Fin C.len, C.darts (C.nextIdx i) ≠ Γ.rev (C.darts i)

/-- Definitional unfolding of `RootedClosedWalk.IsReducedClosedWalk`. -/
theorem isReducedClosedWalk_def (C : Γ.RootedClosedWalk) :
    C.IsReducedClosedWalk = ∀ i : Fin C.len, C.darts (C.nextIdx i) ≠ Γ.rev (C.darts i) := by rfl

/-- Characterization of `RootedClosedWalk.IsReducedClosedWalk`. -/
@[grind =]
theorem isReducedClosedWalk_iff (C : Γ.RootedClosedWalk) :
    C.IsReducedClosedWalk ↔ ∀ i : Fin C.len, C.darts (C.nextIdx i) ≠ Γ.rev (C.darts i) := by rfl

/-- Cyclic rotation preserves `RootedClosedWalk.IsReducedClosedWalk`. -/
theorem RootedClosedWalk.IsReducedClosedWalk.rotate {C : Γ.RootedClosedWalk}
    (hC : C.IsReducedClosedWalk) (r : ℕ) : (C.rotate r).IsReducedClosedWalk := fun i ↦ by
  dsimp [RootedClosedWalk.rotate, RootedClosedWalk.nextIdx]
  have hidx : (⟨((i.val + 1) % C.len + r) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
      C.nextIdx ⟨(i.val + r) % C.len, Nat.mod_lt _ C.len_pos⟩ := Fin.ext (nextIdx_shift_mod i r)
  rw [hidx]; exact hC ⟨(i.val + r) % C.len, Nat.mod_lt _ C.len_pos⟩

/-- A `c`-fold repetition (`0 < c`) is reduced if and only if the base walk is reduced. -/
@[simp, grind =]
theorem isReducedClosedWalk_repeatWalk_iff (C : Γ.RootedClosedWalk) {c : ℕ} (hc : 0 < c) :
    (C.repeatWalk c hc).IsReducedClosedWalk ↔ C.IsReducedClosedWalk := by
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hstep := h ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left C.len hc)⟩
    dsimp [RootedClosedWalk.repeatWalk, RootedClosedWalk.nextIdx] at hstep
    have h1 : (⟨((i.val + 1) % (c * C.len)) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
        C.nextIdx i := Fin.ext (Nat.mod_mod_of_dvd _ (dvd_mul_left C.len c))
    have h2 : (⟨i.val % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rwa [h1, h2] at hstep
  · dsimp [RootedClosedWalk.repeatWalk, RootedClosedWalk.nextIdx]
    have h1 : (⟨((j.val + 1) % (c * C.len)) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
        C.nextIdx ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩ := Fin.ext <| by
      dsimp [RootedClosedWalk.nextIdx]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left C.len c),
        Nat.add_mod (j.val % C.len) 1 C.len, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]; exact h ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩

/-- A rooted closed walk is *primitive* if it is reduced and is not a `c`-fold repetition
(`2 ≤ c`) of any shorter rooted closed walk. -/
def RootedClosedWalk.IsPrimitiveClosedWalk (C : Γ.RootedClosedWalk) : Prop :=
  C.IsReducedClosedWalk ∧
    ∀ (B : Γ.RootedClosedWalk) (c : ℕ) (hc : 2 ≤ c), C ≠ B.repeatWalk c (by omega)

/-- Definitional unfolding of `RootedClosedWalk.IsPrimitiveClosedWalk`. -/
theorem isPrimitiveClosedWalk_def (C : Γ.RootedClosedWalk) :
    C.IsPrimitiveClosedWalk =
      (C.IsReducedClosedWalk ∧
        ∀ (B : Γ.RootedClosedWalk) (c : ℕ) (hc : 2 ≤ c), C ≠ B.repeatWalk c (by omega)) := by rfl

/-- Characterization of `RootedClosedWalk.IsPrimitiveClosedWalk`. -/
@[grind =]
theorem isPrimitiveClosedWalk_iff (C : Γ.RootedClosedWalk) :
    C.IsPrimitiveClosedWalk ↔
      C.IsReducedClosedWalk ∧
        ∀ (B : Γ.RootedClosedWalk) (c : ℕ) (hc : 2 ≤ c), C ≠ B.repeatWalk c (by omega) := by rfl

private def prefixClosedWalk (C : Γ.RootedClosedWalk) (d : ℕ) (hd : 0 < d) (hdle : d ≤ C.len)
    (hper : C.rotate d = C) : Γ.RootedClosedWalk where
  len := d
  len_pos := hd
  darts i := C.darts ⟨i.val, lt_of_lt_of_le i.isLt hdle⟩
  contiguous i := by
    by_cases hi : i.val + 1 < d
    · have hdart : C.darts ⟨(i.val + 1) % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hdle⟩ =
          C.darts (C.nextIdx ⟨i.val, lt_of_lt_of_le i.isLt hdle⟩) :=
            congrArg C.darts <| Fin.ext <| by
        dsimp [RootedClosedWalk.nextIdx]
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (lt_of_lt_of_le hi hdle)]
      rw [hdart]; exact C.contiguous ⟨i.val, lt_of_lt_of_le i.isLt hdle⟩
    · have hid : i.val + 1 = d := by omega
      have h0 : C.darts ⟨0, C.len_pos⟩ = C.darts ⟨d % C.len, Nat.mod_lt _ C.len_pos⟩ := by
        simpa [RootedClosedWalk.rotate] using (darts_eq_of_walk_eq hper 0 C.len_pos C.len_pos).symm
      have hidx : (⟨(i.val + 1) % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hdle⟩ : Fin C.len) =
          ⟨0, C.len_pos⟩ := Fin.ext (by dsimp; rw [hid, Nat.mod_self])
      have hidxC : C.nextIdx ⟨i.val, lt_of_lt_of_le i.isLt hdle⟩ =
          ⟨d % C.len, Nat.mod_lt _ C.len_pos⟩ :=
        Fin.ext (by dsimp [RootedClosedWalk.nextIdx]; rw [hid])
      rw [hidx, h0, ← hidxC]; exact C.contiguous ⟨i.val, lt_of_lt_of_le i.isLt hdle⟩

private lemma rotate_mul_eq_self {C : Γ.RootedClosedWalk} {d : ℕ} (hper : C.rotate d = C)
    (k : ℕ) : C.rotate (k * d) = C := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← C.rotate_rotate, ih, hper]

private lemma prefixClosedWalk_repeatWalk (C : Γ.RootedClosedWalk) {d c : ℕ} (hd : 0 < d)
    (hc : 0 < c) (hdle : d ≤ C.len) (hlen : c * d = C.len) (hper : C.rotate d = C) :
    (prefixClosedWalk C d hd hdle hper).repeatWalk c hc = C := by
  refine RootedClosedWalk.ext_of_len_eq hlen fun k _ hk₂ ↦ ?_
  dsimp [RootedClosedWalk.repeatWalk, prefixClosedWalk]
  have hlt : k % d < C.len := lt_of_lt_of_le (Nat.mod_lt _ hd) hdle
  have hstep := darts_eq_of_walk_eq (rotate_mul_eq_self hper (k / d)) (k % d) hlt hlt
  dsimp [RootedClosedWalk.rotate] at hstep
  have hfin : (⟨((k % d) + (k / d) * d) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
      ⟨k, hk₂⟩ := Fin.ext <| by
    dsimp; rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt hk₂]
  rw [hfin] at hstep; exact hstep.symm

private lemma bezout_nat_mod {r n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ, (a * r) % n = Nat.gcd r n % n := by
  let a : ℕ := ((Nat.gcdA r n % (n : ℤ) + (n : ℤ)) % (n : ℤ)).toNat
  have ha : (a : ℤ) = (Nat.gcdA r n % (n : ℤ) + (n : ℤ)) % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne'))
  refine ⟨a, ?_⟩
  zify
  rw [ha, Nat.gcd_eq_gcd_ab r n]
  have hmod : (((Nat.gcdA r n % (n : ℤ) + (n : ℤ)) % (n : ℤ)) * (r : ℤ)) % (n : ℤ) =
      (Nat.gcdA r n * (r : ℤ)) % (n : ℤ) := by
    rw [Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
      Int.emod_emod, ← Int.mul_emod]
  rw [hmod, mul_comm (r : ℤ) (Nat.gcdA r n), Int.add_mul_emod_self_left]

/-- A primitive closed walk equals its `r`-step rotation if and only if `C.len ∣ r`. -/
theorem RootedClosedWalk.IsPrimitiveClosedWalk.rotate_eq_iff {C : Γ.RootedClosedWalk}
    (hC : C.IsPrimitiveClosedWalk) (r : ℕ) : C.rotate r = C ↔ C.len ∣ r := by
  refine ⟨fun hrot ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [← C.rotate_mod_len] at hrot
    by_cases hr0 : r % C.len = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exfalso
      have hrpos : 0 < r % C.len := Nat.pos_of_ne_zero hr0
      have hrlt : r % C.len < C.len := Nat.mod_lt r C.len_pos
      obtain ⟨a, ha⟩ := bezout_nat_mod (r := r % C.len) C.len_pos
      let g := Nat.gcd (r % C.len) C.len
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left C.len hrpos
      have hglt : g < C.len := lt_of_le_of_lt (Nat.gcd_le_left C.len hrpos) hrlt
      have hrot_g : C.rotate g = C := by
        have h1 := rotate_mul_eq_self hrot a
        rwa [← C.rotate_mod_len, ha, C.rotate_mod_len] at h1
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_right (r % C.len) C.len
      have hc' : c * g = C.len := by rw [mul_comm]; exact hc.symm
      have hc2 : 2 ≤ c := by
        by_contra hc_lt
        have : c * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
        omega
      exact hC.2 (prefixClosedWalk C g hgpos (le_of_lt hglt) hrot_g) c hc2
        (prefixClosedWalk_repeatWalk C hgpos (by omega) (le_of_lt hglt) hc' hrot_g).symm
  · rw [hk, mul_comm]; exact rotate_mul_eq_self C.rotate_len k

/-- Cyclic rotation preserves `RootedClosedWalk.IsPrimitiveClosedWalk`. -/
theorem RootedClosedWalk.IsPrimitiveClosedWalk.rotate {C : Γ.RootedClosedWalk}
    (hC : C.IsPrimitiveClosedWalk) (r : ℕ) : (C.rotate r).IsPrimitiveClosedWalk := by
  refine ⟨hC.1.rotate r, fun B c hc heq ↦ ?_⟩
  have hrot := congrArg (fun W : Γ.RootedClosedWalk ↦ W.rotate (C.len - r % C.len)) heq
  rw [C.rotate_rotate, ← C.rotate_mod_len (r + (C.len - r % C.len)),
    add_sub_mod_self_eq_zero C.len_pos, C.rotate_zero] at hrot
  have hrep : (B.repeatWalk c (by omega)).rotate (C.len - r % C.len) =
      (B.rotate (C.len - r % C.len)).repeatWalk c (by omega) :=
    RootedClosedWalk.ext_of_len_eq rfl fun k _ _ ↦ congrArg B.darts <| Fin.ext <| by
      dsimp [RootedClosedWalk.rotate, RootedClosedWalk.repeatWalk]
      rw [Nat.mod_mod_of_dvd (k + (C.len - r % C.len)) (dvd_mul_left B.len c),
        Nat.add_mod (k % B.len) (C.len - r % C.len) B.len, Nat.mod_mod, ← Nat.add_mod]
  rw [hrep] at hrot; exact hC.2 (B.rotate (C.len - r % C.len)) c hc hrot

/-- **Unique Primitive-Repetition Decomposition**: every rooted reduced closed walk `C` factors
uniquely as `P₀.repeatWalk c hc` where `P₀` is primitive and `1 ≤ c`. -/
theorem existsUnique_primitive_repeat {C : Γ.RootedClosedWalk} (hC : C.IsReducedClosedWalk) :
    ∃! p : {P₀ : Γ.RootedClosedWalk // P₀.IsPrimitiveClosedWalk} × {c : ℕ // 1 ≤ c},
      C = p.1.val.repeatWalk p.2.val (Nat.lt_of_lt_of_le Nat.zero_lt_one p.2.property) := by
  have hex : ∀ (n : ℕ) (W : Γ.RootedClosedWalk), W.len = n → W.IsReducedClosedWalk →
      ∃ p : {P₀ : Γ.RootedClosedWalk // P₀.IsPrimitiveClosedWalk} × {c : ℕ // 1 ≤ c},
        W = p.1.val.repeatWalk p.2.val (Nat.lt_of_lt_of_le Nat.zero_lt_one p.2.property) :=
          fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hlen hW
      by_cases hprim : W.IsPrimitiveClosedWalk
      · exact ⟨⟨⟨W, hprim⟩, ⟨1, le_rfl⟩⟩, W.repeatWalk_one.symm⟩
      · rw [isPrimitiveClosedWalk_iff] at hprim; push Not at hprim
        obtain ⟨B, c, hc2, hWB⟩ := hprim hW
        have hcpos : 0 < c := by omega
        have hBred : B.IsReducedClosedWalk :=
          (isReducedClosedWalk_repeatWalk_iff B hcpos).mp (hWB ▸ hW)
        have hBlt : B.len < n := by
          have hlenW : W.len = c * B.len := by rw [hWB, B.len_repeatWalk]
          have hBpos := B.len_pos
          have h2le : 2 * B.len ≤ c * B.len := Nat.mul_le_mul_right B.len hc2
          omega
        obtain ⟨⟨⟨P₀, hP₀⟩, ⟨c₀, hc₀⟩⟩, hB_eq⟩ := ih B.len hBlt B rfl hBred
        have hc0pos : 0 < c₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hc₀
        exact ⟨⟨⟨P₀, hP₀⟩, ⟨c * c₀, Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hcpos hc0pos).ne'⟩⟩,
          by rw [hWB, hB_eq, P₀.repeatWalk_repeatWalk hc0pos hcpos]⟩
  obtain ⟨p, hp⟩ := hex C.len C rfl hC
  refine ⟨p, hp, ?_⟩
  rintro ⟨⟨P₁, hP₁⟩, ⟨c₁, hc₁⟩⟩ h1; rcases p with ⟨⟨P₂, hP₂⟩, ⟨c₂, hc₂⟩⟩
  have hc₁pos : 0 < c₁ := by omega
  have hc₂pos : 0 < c₂ := by omega
  have h12 : P₁.repeatWalk c₁ hc₁pos = P₂.repeatWalk c₂ hc₂pos := h1.symm.trans hp
  have hlen12 : c₁ * P₁.len = c₂ * P₂.len := congrArg RootedClosedWalk.len h12
  have hrot_lemma : ∀ {A B : Γ.RootedClosedWalk} {a b : ℕ} (ha : 0 < a) (hb : 0 < b),
      A.repeatWalk a ha = B.repeatWalk b hb → A.rotate B.len = A := by
    intro A B a b ha hb hab
    have hlenab : a * A.len = b * B.len := congrArg RootedClosedWalk.len hab
    refine RootedClosedWalk.ext_of_len_eq rfl fun k _ hk₂ ↦ ?_
    have hm1 : (k + B.len) % (a * A.len) < (A.repeatWalk a ha).len :=
      Nat.mod_lt _ (Nat.mul_pos ha A.len_pos)
    have hm2 : (k + B.len) % (a * A.len) < (B.repeatWalk b hb).len := by
      dsimp [RootedClosedWalk.repeatWalk]; rw [← hlenab]; exact hm1
    have hstep := darts_eq_of_walk_eq hab ((k + B.len) % (a * A.len)) hm1 hm2
    have hm01 : k % (a * A.len) < (A.repeatWalk a ha).len :=
      Nat.mod_lt _ (Nat.mul_pos ha A.len_pos)
    have hm02 : k % (a * A.len) < (B.repeatWalk b hb).len := by
      dsimp [RootedClosedWalk.repeatWalk]; rw [← hlenab]; exact hm01
    have hstep0 := darts_eq_of_walk_eq hab (k % (a * A.len)) hm01 hm02
    dsimp [RootedClosedWalk.repeatWalk] at hstep hstep0
    have e1 : ((k + B.len) % (a * A.len)) % A.len = (k + B.len) % A.len :=
      Nat.mod_mod_of_dvd _ (dvd_mul_left A.len a)
    have e2 : ((k + B.len) % (a * A.len)) % B.len = k % B.len := by
      rw [hlenab, Nat.mod_mod_of_dvd _ (dvd_mul_left B.len b), Nat.add_mod_right]
    have e3 : (k % (a * A.len)) % A.len = k := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left A.len a), Nat.mod_eq_of_lt hk₂]
    have e4 : (k % (a * A.len)) % B.len = k % B.len := by
      rw [hlenab, Nat.mod_mod_of_dvd _ (dvd_mul_left B.len b)]
    calc A.darts ⟨(k + B.len) % A.len, Nat.mod_lt _ A.len_pos⟩
        = A.darts ⟨((k + B.len) % (a * A.len)) % A.len, Nat.mod_lt _ A.len_pos⟩ :=
          congrArg A.darts (Fin.ext e1.symm)
      _ = B.darts ⟨((k + B.len) % (a * A.len)) % B.len, Nat.mod_lt _ B.len_pos⟩ := hstep
      _ = B.darts ⟨k % B.len, Nat.mod_lt _ B.len_pos⟩ := congrArg B.darts (Fin.ext e2)
      _ = B.darts ⟨(k % (a * A.len)) % B.len, Nat.mod_lt _ B.len_pos⟩ :=
          congrArg B.darts (Fin.ext e4.symm)
      _ = A.darts ⟨(k % (a * A.len)) % A.len, Nat.mod_lt _ A.len_pos⟩ := hstep0.symm
      _ = A.darts ⟨k, hk₂⟩ := congrArg A.darts (Fin.ext e3)
  have hdeq : P₁.len = P₂.len := Nat.dvd_antisymm
    ((hP₁.rotate_eq_iff P₂.len).mp (hrot_lemma hc₁pos hc₂pos h12))
    ((hP₂.rotate_eq_iff P₁.len).mp (hrot_lemma hc₂pos hc₁pos h12.symm))
  have hceq : c₁ = c₂ := Nat.mul_right_cancel P₂.len_pos (hdeq ▸ hlen12)
  have hPeq : P₁ = P₂ := RootedClosedWalk.ext_of_len_eq hdeq fun k hk₁ hk₂ ↦ by
    have hstep := darts_eq_of_walk_eq h12 k
      (lt_of_lt_of_le hk₁ (Nat.le_mul_of_pos_left _ hc₁pos))
      (lt_of_lt_of_le hk₂ (Nat.le_mul_of_pos_left _ hc₂pos))
    dsimp [RootedClosedWalk.repeatWalk] at hstep
    exact (congrArg P₁.darts (Fin.ext (Nat.mod_eq_of_lt hk₁).symm)).trans <|
      hstep.trans (congrArg P₂.darts (Fin.ext (Nat.mod_eq_of_lt hk₂)))
  simp [hPeq, hceq]

/-! ### Prime Cycle Quotient and Shift-Invariant Cycle Weights -/

/-- Subtype of primitive rooted closed walks in `Γ`. -/
abbrev PrimitiveClosedWalk (Γ : SerreGraph.{u, v}) : Type v :=
  {C : Γ.RootedClosedWalk // C.IsPrimitiveClosedWalk}

/-- Cyclic-shift equivalence relation on primitive closed walks. -/
def primitiveCycleSetoid (Γ : SerreGraph.{u, v}) : Setoid Γ.PrimitiveClosedWalk where
  r C₁ C₂ := ∃ r : ℕ, C₁.val.rotate r = C₂.val
  iseqv :=
    { refl C := ⟨0, C.val.rotate_zero⟩
      symm {C₁ _} := fun ⟨r, hr⟩ ↦ ⟨C₁.val.len - r % C₁.val.len, by
        rw [← hr, C₁.val.rotate_rotate, ← C₁.val.rotate_mod_len (r + (C₁.val.len - r % C₁.val.len)),
          add_sub_mod_self_eq_zero C₁.val.len_pos, C₁.val.rotate_zero]⟩
      trans {C₁ _ _} := fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, by rw [← C₁.val.rotate_rotate, hr, hs]⟩ }

/-- The type `𝔓(Γ)` of prime cycles of a Serre graph `Γ`: cyclic-shift equivalence classes of
primitive non-backtracking tailless closed walks. -/
def PrimeCycle (Γ : SerreGraph.{u, v}) : Type v := Quotient Γ.primitiveCycleSetoid

/-- Canonical projection from a primitive rooted closed walk to `Γ.PrimeCycle`. -/
def PrimeCycle.mk (C : Γ.PrimitiveClosedWalk) : Γ.PrimeCycle :=
  Quotient.mk Γ.primitiveCycleSetoid C

/-- Quotient induction principle for `TauCeti.SerreGraph.PrimeCycle`. -/
@[elab_as_elim]
theorem PrimeCycle.ind {motive : Γ.PrimeCycle → Prop}
    (h : ∀ C : Γ.PrimitiveClosedWalk, motive (PrimeCycle.mk C)) (P : Γ.PrimeCycle) :
    motive P := by
  exact Quotient.inductionOn P h

/-- Surjectivity of `PrimeCycle.mk`. -/
theorem PrimeCycle.mk_surjective : Function.Surjective (PrimeCycle.mk (Γ := Γ)) := by
  exact Quotient.mk_surjective

/-- Two primitive closed walks represent the same prime cycle if and only if one is a cyclic
rotation of the other. -/
@[simp, grind =]
theorem PrimeCycle.mk_eq_mk_iff (C₁ C₂ : Γ.PrimitiveClosedWalk) :
    PrimeCycle.mk C₁ = PrimeCycle.mk C₂ ↔ ∃ r : ℕ, C₁.val.rotate r = C₂.val := by
  exact Quotient.eq

/-- Multiplicative edge-transition weight `∏_{i} w(e_i, e_{i+1})` around a rooted closed walk. -/
def RootedClosedWalk.edgeNorm (C : Γ.RootedClosedWalk) {R : Type*} [CommMonoid R]
    (w : Γ.E → Γ.E → R) : R :=
  ∏ i : Fin C.len, w (C.darts i) (C.darts (C.nextIdx i))

/-- Definitional unfolding of `RootedClosedWalk.edgeNorm`. -/
theorem RootedClosedWalk.edgeNorm_def (C : Γ.RootedClosedWalk) {R : Type*} [CommMonoid R]
    (w : Γ.E → Γ.E → R) :
    C.edgeNorm w = ∏ i : Fin C.len, w (C.darts i) (C.darts (C.nextIdx i)) := by rfl

private def shiftEquiv {n : ℕ} (hn : 0 < n) (r : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + (n - r % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext <| by
    dsimp; rw [Nat.add_mod ((i.val + r) % n) (n - r % n) n, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_assoc, Nat.add_mod i.val (r + (n - r % n)) n, add_sub_mod_self_eq_zero hn,
      add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  right_inv j := Fin.ext <| by
    dsimp; rw [Nat.add_mod ((j.val + (n - r % n)) % n) r n, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_assoc, Nat.add_mod j.val ((n - r % n) + r) n, Nat.add_comm (n - r % n) r,
      add_sub_mod_self_eq_zero hn, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]

/-- Cyclic rotation preserves `RootedClosedWalk.edgeNorm`. -/
@[simp, grind =]
theorem RootedClosedWalk.edgeNorm_rotate (C : Γ.RootedClosedWalk) {R : Type*} [CommMonoid R]
    (w : Γ.E → Γ.E → R) (r : ℕ) : (C.rotate r).edgeNorm w = C.edgeNorm w := by
  dsimp [RootedClosedWalk.edgeNorm, RootedClosedWalk.rotate, RootedClosedWalk.nextIdx]
  refine Fintype.prod_equiv (shiftEquiv C.len_pos r) _ _ fun i ↦ ?_
  have hidx : (⟨((i.val + 1) % C.len + r) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
      ⟨((shiftEquiv C.len_pos r i).val + 1) % C.len, Nat.mod_lt _ C.len_pos⟩ :=
    Fin.ext (nextIdx_shift_mod i r)
  rw [hidx]; rfl

/-- The edge norm of a `c`-fold repeated walk equals the `c`-th power of the base edge norm. -/
@[simp, grind =]
theorem RootedClosedWalk.edgeNorm_repeatWalk (C : Γ.RootedClosedWalk) {R : Type*} [CommMonoid R]
    (w : Γ.E → Γ.E → R) {c : ℕ} (hc : 0 < c) :
    (C.repeatWalk c hc).edgeNorm w = (C.edgeNorm w) ^ c := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · rw [C.repeatWalk_one, pow_one]
    · let eqv : Fin (c * C.len) ⊕ Fin C.len ≃ Fin ((c + 1) * C.len) :=
        finSumFinEquiv.trans (finCongr (Nat.succ_mul c C.len).symm)
      change (∏ j : Fin ((c + 1) * C.len),
          w (C.darts ⟨j.val % C.len, Nat.mod_lt _ C.len_pos⟩)
            (C.darts ⟨((j.val + 1) % ((c + 1) * C.len)) % C.len, Nat.mod_lt _ C.len_pos⟩)) =
        (C.edgeNorm w) ^ (c + 1)
      rw [← eqv.prod_comp, Fintype.prod_sum_type]
      have h1 : (∏ x : Fin (c * C.len),
          w (C.darts ⟨(eqv (Sum.inl x)).val % C.len, Nat.mod_lt _ C.len_pos⟩)
            (C.darts ⟨(((eqv (Sum.inl x)).val + 1) % ((c + 1) * C.len)) % C.len,
              Nat.mod_lt _ C.len_pos⟩)) = (C.repeatWalk c hc').edgeNorm w :=
        Finset.prod_congr rfl fun x _ ↦ by
          have hx : (eqv (Sum.inl x)).val = x.val := rfl
          have hf1 : (⟨(eqv (Sum.inl x)).val % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
              ⟨x.val % C.len, Nat.mod_lt _ C.len_pos⟩ := Fin.ext (by dsimp; rw [hx])
          have hf2 : (⟨(((eqv (Sum.inl x)).val + 1) % ((c + 1) * C.len)) % C.len,
              Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
              ⟨((x.val + 1) % (c * C.len)) % C.len, Nat.mod_lt _ C.len_pos⟩ := Fin.ext <| by
            dsimp
            rw [hx, Nat.mod_mod_of_dvd _ (dvd_mul_left C.len (c + 1)),
              Nat.mod_mod_of_dvd _ (dvd_mul_left C.len c)]
          dsimp only [RootedClosedWalk.edgeNorm, RootedClosedWalk.repeatWalk,
            RootedClosedWalk.nextIdx]
          rw [hf1, hf2]
      have h2 : (∏ y : Fin C.len,
          w (C.darts ⟨(eqv (Sum.inr y)).val % C.len, Nat.mod_lt _ C.len_pos⟩)
            (C.darts ⟨(((eqv (Sum.inr y)).val + 1) % ((c + 1) * C.len)) % C.len,
              Nat.mod_lt _ C.len_pos⟩)) = C.edgeNorm w :=
        Finset.prod_congr rfl fun y _ ↦ by
          have hy : (eqv (Sum.inr y)).val = c * C.len + y.val := rfl
          have hf1 : (⟨(eqv (Sum.inr y)).val % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) = y :=
            Fin.ext (by dsimp; rw [hy, mul_comm c C.len, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt])
          have hf2 : (⟨(((eqv (Sum.inr y)).val + 1) % ((c + 1) * C.len)) % C.len,
              Nat.mod_lt _ C.len_pos⟩ : Fin C.len) = C.nextIdx y := Fin.ext <| by
            dsimp [RootedClosedWalk.nextIdx]
            rw [hy, Nat.mod_mod_of_dvd _ (dvd_mul_left C.len (c + 1)), Nat.add_assoc,
              mul_comm c C.len, Nat.mul_add_mod]
          rw [hf1, hf2]
      rw [h1, h2, ih hc', pow_succ]

/-- The combinatorial length of a prime cycle `P : Γ.PrimeCycle`. -/
def PrimeCycle.length (P : Γ.PrimeCycle) : ℕ :=
  Quotient.lift (s := Γ.primitiveCycleSetoid) (fun C : Γ.PrimitiveClosedWalk ↦ C.val.len)
    (fun _ _ ⟨_, hr⟩ ↦ by simpa using congrArg RootedClosedWalk.len hr) P

/-- Evaluation of `PrimeCycle.length` on `PrimeCycle.mk C`. -/
@[simp, grind =]
theorem PrimeCycle.length_mk (C : Γ.PrimitiveClosedWalk) :
    (PrimeCycle.mk C).length = C.val.len := by rfl

/-- Every prime cycle has strictly positive length. -/
theorem PrimeCycle.length_pos (P : Γ.PrimeCycle) : 0 < P.length := by
  induction P using PrimeCycle.ind with | _ C => exact C.val.len_pos

/-- The multiplicative edge-transition norm `∏_{i} w(e_i, e_{i+1})` around a prime cycle `P`. -/
def PrimeCycle.edgeNorm (P : Γ.PrimeCycle) (w : Γ.E → Γ.E → ℂ) : ℂ :=
  Quotient.lift (s := Γ.primitiveCycleSetoid) (fun C : Γ.PrimitiveClosedWalk ↦ C.val.edgeNorm w)
    (fun _ _ ⟨_, hr⟩ ↦ by rw [← hr, RootedClosedWalk.edgeNorm_rotate]) P

/-- Evaluation of `PrimeCycle.edgeNorm` on `PrimeCycle.mk C`. -/
@[simp, grind =]
theorem PrimeCycle.edgeNorm_mk (C : Γ.PrimitiveClosedWalk) (w : Γ.E → Γ.E → ℂ) :
    (PrimeCycle.mk C).edgeNorm w = C.val.edgeNorm w := by rfl

/-- The metric length `∑_{i} x(edge(e_i))` of a prime cycle `P` with respect to undirected edge
weights `x : Γ.Edge → ℂ`. -/
def PrimeCycle.metricLength (P : Γ.PrimeCycle) (x : Γ.Edge → ℂ) : ℂ :=
  Quotient.lift (s := Γ.primitiveCycleSetoid)
    (fun C : Γ.PrimitiveClosedWalk ↦ ∑ i : Fin C.val.len, x (Γ.edge (C.val.darts i)))
    (fun C₁ _ ⟨r, hr⟩ ↦ by
      rw [← hr]; dsimp [RootedClosedWalk.rotate]
      exact (Fintype.sum_equiv (shiftEquiv C₁.val.len_pos r) _ _ fun _ ↦ rfl).symm) P

/-- Evaluation of `PrimeCycle.metricLength` on `PrimeCycle.mk C`. -/
@[simp, grind =]
theorem PrimeCycle.metricLength_mk (C : Γ.PrimitiveClosedWalk) (x : Γ.Edge → ℂ) :
    (PrimeCycle.mk C).metricLength x = ∑ i : Fin C.val.len, x (Γ.edge (C.val.darts i)) := by rfl

end RootedClosedWalks

/-! ### Concrete Non-Vacuity Witness: Classification of Prime Cycles on `rose Unit` -/

section Witnesses

/-- The fundamental length-`1` rooted closed walk traversing dart `((), b)` of `rose Unit`. -/
def roseUnitLoop (b : Bool) : (rose Unit).RootedClosedWalk where
  len := 1
  len_pos := Nat.one_pos
  darts _ := ((PUnit.unit, b) : (rose Unit).E)
  contiguous _ := rfl

/-- Length of `roseUnitLoop b` is `1`. -/
@[simp, grind =]
theorem len_roseUnitLoop (b : Bool) : (roseUnitLoop b).len = 1 := by rfl

/-- Every step of `roseUnitLoop b` traverses dart `(PUnit.unit, b)`. -/
@[simp, grind =]
theorem darts_roseUnitLoop (b : Bool) (i : Fin (roseUnitLoop b).len) :
    (roseUnitLoop b).darts i = ((PUnit.unit, b) : (rose Unit).E) := by rfl

/-- Each fundamental loop `roseUnitLoop b` on `rose Unit` is primitive. -/
theorem isPrimitiveClosedWalk_roseUnitLoop (b : Bool) :
    (roseUnitLoop b).IsPrimitiveClosedWalk := by
  refine ⟨fun i ↦ ?_, fun B c hc heq ↦ ?_⟩
  · rw [darts_roseUnitLoop, darts_roseUnitLoop]
    exact ((rose Unit).rev_ne _).symm
  · have hlen := congrArg RootedClosedWalk.len heq
    rw [len_roseUnitLoop, B.len_repeatWalk] at hlen
    have hB := B.len_pos
    have : 2 * B.len ≤ c * B.len := Nat.mul_le_mul_right B.len hc
    omega

private lemma roseUnit_dart_eq_or_rev (e f : (rose Unit).E) :
    e = f ∨ e = (rose Unit).rev f := by
  rcases e with ⟨⟨⟩, b₁⟩; rcases f with ⟨⟨⟩, b₂⟩
  cases b₁ <;> cases b₂ <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma roseUnit_reduced_darts_const {C : (rose Unit).RootedClosedWalk}
    (hC : C.IsReducedClosedWalk) (k : ℕ) (hk : k < C.len) :
    C.darts ⟨k, hk⟩ = C.darts ⟨0, C.len_pos⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < C.len := Nat.lt_of_succ_lt hk
    have hstep := hC ⟨k, hk'⟩
    have hnext : C.nextIdx ⟨k, hk'⟩ = ⟨k + 1, hk⟩ :=
      Fin.ext (by dsimp [RootedClosedWalk.nextIdx]; exact Nat.mod_eq_of_lt hk)
    rw [hnext] at hstep
    rcases roseUnit_dart_eq_or_rev (C.darts ⟨k + 1, hk⟩) (C.darts ⟨k, hk'⟩) with heq | hrev
    · exact heq.trans (ih hk')
    · exact absurd hrev hstep

private lemma roseUnit_primitive_eq_loop {C : (rose Unit).RootedClosedWalk}
    (hC : C.IsPrimitiveClosedWalk) :
    C = roseUnitLoop (Prod.snd (C.darts ⟨0, C.len_pos⟩)) := by
  let b : Bool := Prod.snd (C.darts ⟨0, C.len_pos⟩)
  have hd0 : C.darts ⟨0, C.len_pos⟩ = ((PUnit.unit, b) : (rose Unit).E) :=
    Prod.ext (Subsingleton.elim _ _) rfl
  have heq_rep : C = (roseUnitLoop b).repeatWalk C.len C.len_pos :=
    RootedClosedWalk.ext_of_len_eq (Nat.mul_one C.len).symm fun k hk _ ↦ by
      rw [roseUnit_reduced_darts_const hC.1 k hk, hd0]; rfl
  have hlen1 : C.len = 1 := by
    by_contra hne
    have h2 : 2 ≤ C.len := by have := C.len_pos; omega
    exact hC.2 (roseUnitLoop b) C.len h2 heq_rep
  refine RootedClosedWalk.ext_of_len_eq hlen1 fun k hk _ ↦ ?_
  have hk0 : k = 0 := by omega
  subst hk0
  rw [hd0, darts_roseUnitLoop]

/-- Explicit equivalence `Bool ≃ (rose Unit).PrimeCycle` sending each orientation `b : Bool` of
the unique loop of `rose Unit` to its length-`1` prime cycle. -/
def roseUnitPrimeCycleEquiv : Bool ≃ (rose Unit).PrimeCycle where
  toFun b := PrimeCycle.mk ⟨roseUnitLoop b, isPrimitiveClosedWalk_roseUnitLoop b⟩
  invFun P := Quotient.lift (s := (rose Unit).primitiveCycleSetoid)
    (fun C : (rose Unit).PrimitiveClosedWalk ↦ Prod.snd (C.val.darts ⟨0, C.val.len_pos⟩))
    (fun C₁ C₂ ⟨r, hr⟩ ↦ by
      have hd := darts_eq_of_walk_eq hr 0 (C₁.val.rotate r).len_pos C₂.val.len_pos
      rw [C₁.val.darts_rotate] at hd
      rw [← hd, roseUnit_reduced_darts_const C₁.property.1 _ (Nat.mod_lt _ C₁.val.len_pos)]) P
  left_inv b := rfl
  right_inv P := by
    induction P using PrimeCycle.ind with
    | _ C =>
      exact (PrimeCycle.mk_eq_mk_iff _ _).mpr
        ⟨0, by rw [RootedClosedWalk.rotate_zero]; exact
          (roseUnit_primitive_eq_loop C.property).symm⟩

/-- Evaluation of `roseUnitPrimeCycleEquiv` on `b : Bool`. -/
@[simp, grind =]
theorem roseUnitPrimeCycleEquiv_apply (b : Bool) :
    roseUnitPrimeCycleEquiv b =
      PrimeCycle.mk ⟨roseUnitLoop b, isPrimitiveClosedWalk_roseUnitLoop b⟩ := by rfl

/-- Concrete witness on `rose Unit`: there are exactly two prime cycles, both of length `1`, with
edge norms `w (PUnit.unit, false) (PUnit.unit, false)` and
`w (PUnit.unit, true) (PUnit.unit, true)`. -/
theorem rose_unit_primeCycle_witness (w : (rose Unit).E → (rose Unit).E → ℂ) :
    (∀ b : Bool, (roseUnitPrimeCycleEquiv b).length = 1) ∧
      (∀ b : Bool,
        (roseUnitPrimeCycleEquiv b).edgeNorm w =
          w ((PUnit.unit, b) : (rose Unit).E) ((PUnit.unit, b) : (rose Unit).E)) := by
  refine ⟨fun b ↦ by rw [roseUnitPrimeCycleEquiv_apply, PrimeCycle.length_mk, len_roseUnitLoop],
    fun b ↦ ?_⟩
  rw [roseUnitPrimeCycleEquiv_apply, PrimeCycle.edgeNorm_mk, RootedClosedWalk.edgeNorm_def]
  have h1 : (Finset.univ : Finset (Fin (roseUnitLoop b).len)) = {⟨0, Nat.one_pos⟩} := by
    ext ⟨k, hk⟩
    rw [len_roseUnitLoop] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  rw [h1, Finset.prod_singleton, darts_roseUnitLoop, darts_roseUnitLoop]

end Witnesses

end TauCeti.SerreGraph
