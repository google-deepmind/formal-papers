/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar

/-!
# Blocks of consecutive vertices of a cycle

Several proofs work with a cycle that is induced except possibly for one chord. This file defines
the vertex at a cyclic position and the block of consecutive vertices starting at a position. It
shows that such a block is an induced path when it does not contain both ends of the chord. This is
used in the proofs about wheels and holes with extra edges.

## Main definitions

* `cycAt`: the vertex at a cyclic position
* `arc`: a block of consecutive vertices of a cycle

## Main results

* `arc_isPathFrom`: a block avoiding the chord is a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The vertex of the cycle `C` at cyclic position `t`. -/
def cycAt (C : List V) (x₀ : V) (t : ℕ) : V := C.getD (t % C.length) x₀

/-- The cyclically contiguous block of `C` of length `L` starting at cyclic position `a`. -/
@[expose] def arc (C : List V) (x₀ : V) (a L : ℕ) : List V :=
  (List.range L).map (fun t => cycAt C x₀ (a + t))

/-- A block of length `L` has `L` vertices. -/
theorem arc_length (C : List V) (x₀ : V) (a L : ℕ) : (arc C x₀ a L).length = L := by
  simp [arc]

/-- Entry `t` of the block starting at `a` is the vertex at cyclic position `a + t`. -/
theorem arc_getElem (C : List V) (x₀ : V) (a L t : ℕ) (ht : t < (arc C x₀ a L).length) :
    (arc C x₀ a L)[t]'ht = cycAt C x₀ (a + t) := by
  simp [arc]

/-- A vertex lies in the block of length `L` starting at `a` exactly when it is at cyclic position
`a + t` for some `t < L`. -/
theorem mem_arc_iff (C : List V) (x₀ : V) (a L : ℕ) (x : V) :
    x ∈ arc C x₀ a L ↔ ∃ t, t < L ∧ x = cycAt C x₀ (a + t) := by
  simp only [arc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

/-- Below the length of `C`, the cyclic position `t` is entry `t` of `C`. -/
theorem cycAt_of_lt {C : List V} {x₀ : V} {t : ℕ} (ht : t < C.length) :
    cycAt C x₀ t = C[t]'ht := by
  rw [cycAt, Nat.mod_eq_of_lt ht, List.getD_eq_getElem C x₀ ht]

/-- The vertex at cyclic position `t` is entry `t % |C|` of `C`. -/
theorem cycAt_mod_lt {C : List V} {x₀ : V} (hpos : 0 < C.length) (t : ℕ) :
    cycAt C x₀ t = C[t % C.length]'(Nat.mod_lt _ hpos) := by
  rw [cycAt, List.getD_eq_getElem C x₀ (Nat.mod_lt _ hpos)]

/-- The vertex at any cyclic position of a nonempty list belongs to the list. -/
theorem cycAt_mem {C : List V} {x₀ : V} (hpos : 0 < C.length) (t : ℕ) :
    cycAt C x₀ t ∈ C := by
  rw [cycAt_mod_lt hpos]; exact List.getElem_mem _

/-- In a list with no repeated entries, two cyclic positions give the same vertex only when they
agree modulo the length. -/
theorem cycAt_inj {C : List V} {x₀ : V} (hnd : C.Nodup) (hpos : 0 < C.length) {s t : ℕ}
    (h : cycAt C x₀ s = cycAt C x₀ t) : s % C.length = t % C.length := by
  rw [cycAt_mod_lt hpos, cycAt_mod_lt hpos] at h
  exact (List.Nodup.getElem_inj_iff hnd).mp h

/-- In a list with no repeated entries, cyclic positions that differ modulo the length give
different vertices. -/
theorem cycAt_ne {C : List V} {x₀ : V} (hnd : C.Nodup) (hpos : 0 < C.length) {s t : ℕ}
    (h : s % C.length ≠ t % C.length) : cycAt C x₀ s ≠ cycAt C x₀ t :=
  fun he => h (cycAt_inj hnd hpos he)

/-- Cyclic positions that agree modulo the length give the same vertex. -/
theorem cycAt_congr {C : List V} {x₀ : V} {s t : ℕ} (h : s % C.length = t % C.length) :
    cycAt C x₀ s = cycAt C x₀ t := by
  rw [cycAt, cycAt, h]

private theorem mod_cancel_left {a s t n : ℕ} (h : (a + s) % n = (a + t) % n) : s % n = t % n :=
  Nat.ModEq.add_left_cancel' a h

/-- For `x < 2n`, the residue `x % n` is `x` if `x < n` and `x - n` otherwise. -/
theorem mod_two_cases {x n : ℕ} (h : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Let `C` be a cycle of `G` that is induced except possibly for the chord between `C[hh]` and
`C[jj]`. A block of `L` consecutive positions starting at `a`, with `1 ≤ L ≤ |C| - 1`, that does not
contain both `hh` and `jj`, is a path of `G` from `C[a]` to `C[a + L - 1]`. -/
theorem arc_isPathFrom {G : SimpleGraph V} {C : List V} {hh jj : ℕ}
    (hnd : C.Nodup) (hn4 : 4 ≤ C.length)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = hh ∧ b = jj) ∨ (a = jj ∧ b = hh))))
    (x₀ : V) (a L : ℕ) (hL : 1 ≤ L) (hLn : L ≤ C.length - 1)
    (hexc : ∀ t, t < L → ∀ u, u < L →
      ¬ ((a + t) % C.length = hh ∧ (a + u) % C.length = jj)) :
    IsPathFrom G (arc C x₀ a L) (cycAt C x₀ a) (cycAt C x₀ (a + L - 1)) := by
  have hpos : 0 < C.length := by omega
  have hlenA : (arc C x₀ a L).length = L := arc_length C x₀ a L
  have hidx : ∀ t, t < L → ∀ u, u < L →
      ((a + t) % C.length = (a + u) % C.length → t = u) := by
    intro t ht u hu he
    have h2 := mod_cancel_left he
    rwa [Nat.mod_eq_of_lt (show t < C.length by omega),
      Nat.mod_eq_of_lt (show u < C.length by omega)] at h2
  have hkey : ∀ t, t < L → ∀ u, u < L →
      (G.Adj (cycAt C x₀ (a + t)) (cycAt C x₀ (a + u)) ↔ (t + 1 = u ∨ u + 1 = t)) := by
    intro t ht u hu
    have hA : (a + t) % C.length < C.length := Nat.mod_lt _ hpos
    have hB : (a + u) % C.length < C.length := Nat.mod_lt _ hpos
    rw [cycAt_mod_lt hpos (a + t), cycAt_mod_lt hpos (a + u)]
    constructor
    · intro hadj
      rcases hinduced _ _ hA hB hadj with hc | he
      · rcases hc with hc | hc
        · rw [Nat.mod_add_mod] at hc
          have h2 := mod_cancel_left (a := a) (s := u) (t := t + 1) hc
          rw [Nat.mod_eq_of_lt (show u < C.length by omega),
            Nat.mod_eq_of_lt (show t + 1 < C.length by omega)] at h2
          omega
        · rw [Nat.mod_add_mod] at hc
          have h2 := mod_cancel_left (a := a) (s := t) (t := u + 1) hc
          rw [Nat.mod_eq_of_lt (show t < C.length by omega),
            Nat.mod_eq_of_lt (show u + 1 < C.length by omega)] at h2
          omega
      · exfalso
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hexc t ht u hu ⟨h1, h2⟩
        · exact hexc u hu t ht ⟨h2, h1⟩
    · intro hc
      refine hcycle _ _ hA hB ?_
      rcases hc with hc | hc
      · left; rw [Nat.mod_add_mod]; congr 1; omega
      · right; rw [Nat.mod_add_mod]; congr 1; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro he
    rw [he] at hlenA
    simp only [List.length_nil] at hlenA
    omega
  · rw [arc]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro s hs t ht hst
    rw [List.mem_range] at hs ht
    exact hidx s hs t ht (cycAt_inj hnd hpos hst)
  · intro t u ht hu
    have ht' : t < L := hlenA ▸ ht
    have hu' : u < L := hlenA ▸ hu
    rw [arc_getElem C x₀ a L t ht, arc_getElem C x₀ a L u hu]
    exact hkey t ht' u hu'
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      arc_getElem C x₀ a L 0 (by omega)]
    simp
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      arc_getElem C x₀ a L _ (by omega), hlenA]
    have he : a + (L - 1) = a + L - 1 := by omega
    rw [he]

end PaperLib.PerfectGraph
