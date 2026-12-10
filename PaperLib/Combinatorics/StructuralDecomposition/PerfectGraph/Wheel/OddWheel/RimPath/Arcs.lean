/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Segment
import Mathlib.Tactic.TypeStar

/-!
# Arcs of the rim

Let `(C, Y)` be a wheel and `v` a vertex off `C ∪ Y` that is not `Y`-complete. This part of the
development proves that if a path `P` of `C` has ends adjacent to `v` of opposite wheel parity, then
`v` has a neighbour inside `P` or `P` is a single edge. This file sets up positions on the rim. A
function `D` lists the rim from a base position `k`, and `rimArc` is the arc between two positions.
It proves the facts used before the main case split: the hole formed by `v` and an arc between two
consecutive neighbours of `v` has even length, an odd number of `Y`-complete edges lies on the arc,
and a minimal anticonnected `Y' ⊆ Y` keeping this odd count has exactly two `Y'`-complete vertices
on the arc and another one far from it.

## Main definitions

* `rimArc`: the arc of the rim between two positions
* `rimArcHole`: the hole formed by an arc and `v`
* `arcCount`: the number of complete edges on an arc

## Main results

* `even_of_rimArcHole`: the arc has even length
* `odd_arcCount`: an odd number of complete edges
* `exists_minimal_odd_arcCount`: a minimal hub
* `exists_unique_complete_edge_of_minimal`: the two complete vertices
* `exists_far_complete_vertex`: a complete vertex far from the arc

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C : List V}

/-! ## The rim, indexed by cyclic offset from a base position `k`

Throughout, `n = C.length`, and `D t` is the vertex at cyclic position `k + t` of the rim.
Every statement below is phrased for offsets `< n`, so that all index reasoning is `omega`. -/

/-- The arc of the rim `C` from cyclic position `k + a` to cyclic position `k + b`. -/
@[expose] def rimArc (C : List V) (k a b : ℕ) : List V := (C.rotate (k + a)).take (b - a + 1)

/-- The arc from position `k + a` to `k + b` has `b - a + 1` vertices when this is at most the
length of `C`. -/
theorem rimArc_length (C : List V) (k a b : ℕ) (h : b - a + 1 ≤ C.length) :
    (rimArc C k a b).length = b - a + 1 := by
  simp only [rimArc, List.length_take, List.length_rotate]
  omega

/-- The `t`-th vertex of the arc from position `k + a` is the vertex of `C` at position `(k + a + t)
mod |C|`. -/
private theorem rimArc_getElem (hn : 0 < C.length) (k a b t : ℕ)
    (ht : t < (rimArc C k a b).length) :
    (rimArc C k a b)[t]'ht = C[(k + a + t) % C.length]'(Nat.mod_lt _ hn) :=
  getElem_rotate_take hn ht

/-- For a nonempty list `C` and a base position `k`, there is a function `D` with `D t` the vertex
of `C` at position `(k + t) mod |C|`. -/
theorem rim_exists (hn : 0 < C.length) (k : ℕ) :
    ∃ D : ℕ → V, ∀ t : ℕ, C[(k + t) % C.length]? = some (D t) :=
  ⟨fun t => C[(k + t) % C.length]'(Nat.mod_lt _ hn), fun _t => List.getElem?_eq_getElem _⟩

section Rim

variable {k n : ℕ} {D : ℕ → V}

/-- Every value of the rim function lies on `C`. -/
theorem rim_mem (hn : 0 < C.length) (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (t : ℕ) :
    D t ∈ C := mem_of_pos hn (hD t)

/-- Positions that agree modulo the length of `C` give the same rim vertex. -/
theorem rim_congr (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    {a b : ℕ} (h : a % C.length = b % C.length) : D a = D b := by
  have h1 : (k + a) % C.length = (k + b) % C.length := by
    have := add_mod_congr (n := C.length) h k
    rw [Nat.add_comm a k, Nat.add_comm b k] at this
    exact this
  have hx := hD a
  rw [h1, hD b] at hx
  exact (Option.some_injective _ hx).symm

/-- The vertex of `C` at position `(k + t) mod |C|` is `D t`. -/
theorem rim_eq_getElem (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (t : ℕ) :
    C[(k + t) % C.length]'(Nat.mod_lt _ hn) = D t :=
  Option.some_injective _ ((List.getElem?_eq_getElem (Nat.mod_lt _ hn)).symm.trans (hD t))

/-- Rotating `C` by `k` gives a hole of the same length whose `t`-th vertex is `D t`. -/
theorem rim_rot (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n) :
    IsHoleList G (C.rotate k) ∧ (C.rotate k).length = n ∧
      ∀ (t : ℕ) (ht : t < (C.rotate k).length), (C.rotate k)[t]'ht = D t := by
  refine ⟨isHoleList_rotate hC k, by simpa using hnn, fun t ht => ?_⟩
  rw [getElem_rotate_eq hn ht, Nat.add_comm t k]
  exact rim_eq_getElem hn hD t

/-- For positions `a, b < n`, the vertices `D a` and `D b` are adjacent exactly when `a` and `b` are
consecutive, or are `0` and `n - 1`. -/
theorem rim_adj (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    G.Adj (D a) (D b) ↔ (b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = n - 1) ∨ (b = 0 ∧ a = n - 1)) := by
  obtain ⟨hE, hElen, hEget⟩ := rim_rot hC hn hD hnn
  have ha' : a < (C.rotate k).length := by omega
  have hb' : b < (C.rotate k).length := by omega
  constructor
  · intro hadj
    rw [← hEget a ha', ← hEget b hb'] at hadj
    have := hole_adj_index hE ha' hb' hadj
    rw [hElen] at this
    exact this
  · intro hcase
    rw [← hEget a ha', ← hEget b hb']
    rw [hole_adj_iff hE ha' hb', hElen]
    rcases hcase with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h, Nat.mod_eq_of_lt (by omega)])
    · exact Or.inr (by rw [h, Nat.mod_eq_of_lt (by omega)])
    · exact Or.inr (by subst h1; subst h2; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
    · exact Or.inl (by subst h1; subst h2; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])

/-- Distinct positions below `n` give distinct rim vertices. -/
theorem rim_ne (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) : D a ≠ D b := by
  obtain ⟨hE, hElen, hEget⟩ := rim_rot hC hn hD hnn
  have ha' : a < (C.rotate k).length := by omega
  have hb' : b < (C.rotate k).length := by omega
  rw [← hEget a ha', ← hEget b hb']
  exact hole_ne_of_ne_index hE ha' hb' hab

/-- Every vertex of `C` is `D t` for some `t < n`. -/
theorem rim_surj (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {z : V} (hz : z ∈ C) : ∃ t, t < n ∧ z = D t := by
  obtain ⟨hE, hElen, hEget⟩ := rim_rot hC hn hD hnn
  obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem (List.mem_rotate.mpr hz : z ∈ C.rotate k)
  exact ⟨t, by omega, by rw [← hteq, hEget t ht]⟩

/-- If `D a = D b` with `a, b < n`, then `a = b`. -/
theorem rim_inj (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (ha : a < n) (hb : b < n) (h : D a = D b) : a = b := by
  by_contra hne
  exact rim_ne hC hn hD hnn ha hb hne h

/-! ## Arcs -/

/-- The `t`-th vertex of the arc from position `a` is `D (a + t)`. -/
theorem rimArc_getElem_eq (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (a b t : ℕ)
    (ht : t < (rimArc C k a b).length) : (rimArc C k a b)[t]'ht = D (a + t) := by
  have h1 : (rimArc C k a b)[t]'ht = C[(k + a + t) % C.length]'(Nat.mod_lt _ hn) :=
    rimArc_getElem hn k a b t ht
  have h2 : C[(k + (a + t)) % C.length]'(Nat.mod_lt _ hn) = D (a + t) :=
    rim_eq_getElem hn hD (a + t)
  exact h1.trans ((getElem_congr_idx C _ _ (by congr 1; omega)).trans h2)

/-- A vertex lies on the arc from `a` to `b` exactly when it is `D t` for some `t` with `a ≤ t ≤ b`.
-/
theorem mem_rimArc_iff (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (hab : a ≤ b) (hlen : b - a + 1 ≤ n) {z : V} :
    z ∈ rimArc C k a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ z = D t := by
  have hL : (rimArc C k a b).length = b - a + 1 := rimArc_length C k a b (by omega)
  constructor
  · intro hz
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hz
    exact ⟨a + t, by omega, by omega, by rw [← hteq, rimArc_getElem_eq hn hD a b t ht]⟩
  · rintro ⟨t, hta, htb, rfl⟩
    have ht : t - a < (rimArc C k a b).length := by omega
    have : (rimArc C k a b)[t - a]'ht = D t := by
      rw [rimArc_getElem_eq hn hD a b (t - a) ht]
      congr 1
      omega
    rw [← this]
    exact List.getElem_mem ht

/-- If `a < b` and the arc leaves out at least one vertex of `C`, then the arc is a path from `D a`
to `D b`. -/
theorem rimArc_isPathFrom (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (hab : a < b) (hlen : b - a + 2 ≤ n) :
    IsPathFrom G (rimArc C k a b) (D a) (D b) := by
  have h1 : 2 ≤ b - a + 1 := by omega
  have h2 : (b - a + 1) + 1 ≤ C.length := by omega
  have hp : (k + a) % C.length < C.length := Nat.mod_lt _ hn
  have hq : (k + b) % C.length < C.length := Nat.mod_lt _ hn
  have key := isPathFrom_rotate_take (k := k + a) (L := b - a + 1) hC hp hq h1 h2 rfl
    (show (k + a + (b - a + 1) - 1) % C.length = (k + b) % C.length by
      congr 1; omega)
  rw [rim_eq_getElem hn hD a, rim_eq_getElem hn hD b] at key
  exact key

/-- An arc that leaves out at least one vertex of the hole `C` is a path. -/
theorem rimArc_isPathList (hC : IsHoleList G C)
    {a b : ℕ} (hlen : b - a + 2 ≤ C.length) :
    IsPathList G (rimArc C k a b) :=
  isPathList_rotate_take hC (by omega) (by omega)

private theorem arc_singleton (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (a : ℕ) (h2 : 2 ≤ C.length) :
    rimArc C k a a = [D a] := by
  have hL : (rimArc C k a a).length = 1 := by
    have := rimArc_length C k a a (show a - a + 1 ≤ C.length by omega); omega
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hL
  have e1 : (rimArc C k a a)[0]? = some z := by rw [hz]; rfl
  have e2 : (rimArc C k a a)[0]? = some ((rimArc C k a a)[0]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have h0 : (rimArc C k a a)[0]'(by omega) = D (a + 0) := rimArc_getElem_eq hn hD a a 0 (by omega)
  have e3 := e2.symm.trans e1
  rw [h0] at e3
  have hz0 : z = D a := by simpa using (Option.some_injective _ e3).symm
  rw [hz, hz0]

/-- The version of `rimArc_isPathFrom` with `a ≤ b`. -/
theorem rimArc_isPathFrom_of_le (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (hab : a ≤ b) (hlen : b - a + 2 ≤ n) :
    IsPathFrom G (rimArc C k a b) (D a) (D b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [arc_singleton hn hD a (by omega)]
    exact ⟨isPathList_singleton G _, rfl, rfl⟩
  · exact rimArc_isPathFrom hC hn hD hnn hlt hlen

/-- The reversed arc is a path from `D b` to `D a`. -/
theorem rimArc_reverse_isPathFrom (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (hab : a ≤ b) (hlen : b - a + 2 ≤ n) :
    IsPathFrom G (rimArc C k a b).reverse (D b) (D a) :=
  isPathFrom_reverse (rimArc_isPathFrom_of_le hC hn hD hnn hab hlen)

/-- A vertex lies on the reversed arc from `a` to `b` exactly when it is `D t` for some `t` with `a
≤ t ≤ b`. -/
theorem mem_rimArc_reverse_iff (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {a b : ℕ} (hab : a ≤ b) (hlen : b - a + 1 ≤ n) {z : V} :
    z ∈ (rimArc C k a b).reverse ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ z = D t := by
  rw [List.mem_reverse]
  exact mem_rimArc_iff hn hD hnn hab hlen

/-! ## Gluing two arcs through `v`

Paths built through `v` have two disjoint rim arcs joined by `v`, where `v` is adjacent to the last
vertex of the first arc, the first vertex of the second arc, and no other vertex of either. -/

/-- Let `A` be a path ending at `D e₁` whose vertices are the rim vertices at positions `a₁, …, b₁`,
and `B` a path starting at `D e₂` whose vertices are at positions `a₂, …, b₂`, with a gap between
the two blocks. If a vertex `v` off `C` is adjacent to exactly `D e₁` in the first block and `D e₂`
in the second, then `A ++ v :: B` is a path. -/
theorem glue_two_arcs (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    {v : V} (hvC : v ∉ C)
    {A B : List V} {a₁ b₁ a₂ b₂ e₁ e₂ : ℕ} {f₁ f₂ : V}
    (hA : IsPathFrom G A f₁ (D e₁))
    (hAmem : ∀ z, z ∈ A ↔ ∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t)
    (hB : IsPathFrom G B (D e₂) f₂)
    (hBmem : ∀ z, z ∈ B ↔ ∃ t, a₂ ≤ t ∧ t ≤ b₂ ∧ z = D t)
    (hsep : b₁ + 1 < a₂) (ha₂ : a₂ ≤ b₂) (hb₂ : b₂ < n)
    (hwrap : ¬ (a₁ = 0 ∧ b₂ = n - 1))
    (he₁ : a₁ ≤ e₁ ∧ e₁ ≤ b₁) (he₂ : a₂ ≤ e₂ ∧ e₂ ≤ b₂)
    (hv₁ : ∀ t, a₁ ≤ t → t ≤ b₁ → (G.Adj v (D t) ↔ t = e₁))
    (hv₂ : ∀ t, a₂ ≤ t → t ≤ b₂ → (G.Adj v (D t) ↔ t = e₂)) :
    IsPathFrom G (A ++ (v :: B)) f₁ f₂ := by
  have hvB : IsPathFrom G (v :: B) v f₂ := by
    refine isPathFrom_cons hB ((hv₂ e₂ he₂.1 he₂.2).mpr rfl) ?_ ?_
    · intro hvB
      obtain ⟨t, _, _, hvt⟩ := (hBmem v).mp hvB
      exact hvC (hvt ▸ rim_mem hn hD t)
    · intro x hx hxe
      obtain ⟨t, ht1, ht2, rfl⟩ := (hBmem x).mp hx
      intro hadj
      exact hxe (by rw [(hv₂ t ht1 ht2).mp hadj])
  refine glue_path hA hvB ?_ ?_
  · intro x hx hxmem
    obtain ⟨t₁, ht11, ht12, rfl⟩ := (hAmem x).mp hx
    rcases List.mem_cons.mp hxmem with heq | hxB
    · exact hvC (heq ▸ rim_mem hn hD t₁)
    · obtain ⟨t₂, ht21, ht22, ht2eq⟩ := (hBmem _).mp hxB
      have : t₁ = t₂ := rim_inj hC hn hD hnn (by omega) (by omega) ht2eq
      omega
  · intro x hx y hy
    obtain ⟨t₁, ht11, ht12, rfl⟩ := (hAmem x).mp hx
    rcases List.mem_cons.mp hy with rfl | hyB
    · constructor
      · intro hadj
        exact ⟨by rw [rim_inj hC hn hD hnn (by omega) (by omega)
            ((hv₁ t₁ ht11 ht12).mp hadj.symm ▸ rfl : D t₁ = D e₁)], rfl⟩
      · rintro ⟨h1, -⟩
        have : t₁ = e₁ := rim_inj hC hn hD hnn (by omega) (by omega) h1
        exact ((hv₁ t₁ ht11 ht12).mpr this).symm
    · obtain ⟨t₂, ht21, ht22, rfl⟩ := (hBmem y).mp hyB
      have hne : ¬ G.Adj (D t₁) (D t₂) := by
        rw [rim_adj hC hn hD hnn (show t₁ < n by omega) (show t₂ < n by omega)]
        push Not
        refine ⟨by omega, by omega, ?_, by omega⟩
        rintro rfl
        exact fun hh => hwrap ⟨by omega, by omega⟩
      refine iff_of_false hne ?_
      rintro ⟨-, h2⟩
      exact hvC (h2 ▸ rim_mem hn hD t₂)

end Rim

/-! ## The hole `v-p₁-⋯-p_j-v` and the arc edge-count -/

section Setup

variable {k n L : ℕ} {D : ℕ → V} {Y : Set V} {v : V}

/-- The list made of the arc from position `k` to position `k + L`, followed by `v`. -/
@[expose] def rimArcHole (C : List V) (k L : ℕ) (v : V) : List V := rimArc C k 0 L ++ [v]

/-- The hole formed by an arc of `L` edges and `v` has `L + 2` vertices. -/
theorem rimArcHole_length (h : L + 1 ≤ C.length) : (rimArcHole C k L v).length = L + 2 := by
  simp only [rimArcHole, List.length_append, List.length_cons, List.length_nil,
    rimArc_length C k 0 L (by omega)]
  omega

private theorem bigHole_get (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (h : L + 1 ≤ C.length)
    {t : ℕ} (ht : t ≤ L) : (rimArcHole C k L v)[t]? = some (D t) := by
  have hal : (rimArc C k 0 L).length = L + 1 := rimArc_length C k 0 L (by omega)
  have h1 : (rimArcHole C k L v)[t]? = (rimArc C k 0 L)[t]? :=
    List.getElem?_append_left (by omega)
  rw [h1, List.getElem?_eq_getElem (show t < (rimArc C k 0 L).length by omega),
    rimArc_getElem_eq hn hD 0 L t (by omega)]
  simp

private theorem bigHole_get_v (h : L + 1 ≤ C.length) :
    (rimArcHole C k L v)[L + 1]? = some v := by
  have hal : (rimArc C k 0 L).length = L + 1 := rimArc_length C k 0 L (by omega)
  rw [rimArcHole, List.getElem?_append_right (by omega)]
  simp [hal]

/-- A vertex lies on this hole exactly when it is `v` or `D t` for some `t ≤ L`. -/
theorem mem_rimArcHole_iff (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (h : L + 1 ≤ n) {z : V} :
    z ∈ rimArcHole C k L v ↔ ((∃ t, t ≤ L ∧ z = D t) ∨ z = v) := by
  simp only [rimArcHole, List.mem_append, List.mem_singleton,
    mem_rimArc_iff hn hD hnn (Nat.zero_le L) (by omega)]
  constructor
  · rintro (⟨t, -, ht, rfl⟩ | rfl)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · exact Or.inl ⟨t, Nat.zero_le _, ht, rfl⟩
    · exact Or.inr rfl

/-- If `2 ≤ L`, `L + 2 ≤ n`, and `v` off `C` is adjacent to exactly the ends `D 0` and `D L` of the
arc, then the arc followed by `v` is a hole. -/
theorem rimArcHole_isHoleList (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hL1 : 2 ≤ L) (hL2 : L + 2 ≤ n) (hvC : v ∉ C)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L))) :
    IsHoleList G (rimArcHole C k L v) := by
  have hal : (rimArc C k 0 L).length = L + 1 := rimArc_length C k 0 L (by omega)
  refine glue_hole (rimArc_isPathFrom_of_le hC hn hD hnn (Nat.zero_le L) (by omega))
    (⟨isPathList_singleton G v, rfl, rfl⟩ : IsPathFrom G [v] v v) ?_ ?_
    (by have hv1 : ([v] : List V).length = 1 := rfl; omega)
  · intro z hz
    rw [mem_rimArc_iff hn hD hnn (Nat.zero_le L) (by omega)] at hz
    obtain ⟨t, -, ht, rfl⟩ := hz
    simp only [List.mem_singleton]
    intro hcon
    exact hvC (hcon ▸ rim_mem hn hD t)
  · intro z hz w hw
    rw [mem_rimArc_iff hn hD hnn (Nat.zero_le L) (by omega)] at hz
    obtain ⟨t, -, ht, rfl⟩ := hz
    rw [List.mem_singleton] at hw
    subst hw
    rw [SimpleGraph.adj_comm, hvD t ht]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact Or.inr (rim_inj hC hn hD hnn (by omega) (by omega) h1)
      · exact Or.inl (rim_inj hC hn hD hnn (by omega) (by omega) h1)

/-- In a Berge graph, if `v` off `C` is adjacent to exactly the ends `D 0` and `D L` of an arc with
`2 ≤ L` and `L + 2 ≤ n`, then `L` is even. The hole formed by the arc and `v` has length `L + 2`. -/
theorem even_of_rimArcHole (hBerge : IsBerge G) (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hL1 : 2 ≤ L) (hL2 : L + 2 ≤ n) (hvC : v ∉ C)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L))) :
    Even L := by
  have hH := rimArcHole_isHoleList hC hn hD hnn hL1 hL2 hvC hvD
  have := hBerge.even_of_isHoleList hH
  rw [holeLength, rimArcHole_length (v := v) (show L + 1 ≤ C.length by omega)] at this
  obtain ⟨r, hr⟩ := this
  exact ⟨r - 1, by omega⟩

/-! ### The number of `Z`-complete edges on the arc -/

/-- The number of `Z`-complete edges among the `L` edges of the arc from cyclic position `k` to
cyclic position `k + L`. -/
noncomputable def arcCount (G : SimpleGraph V) (Z : Set V) (C : List V) (k L : ℕ) : ℕ :=
  cycCount G Z C (k + L) - cycCount G Z C k

private theorem arcCount_eq (Z : Set V) (k L : ℕ) :
    cycCount G Z C (k + L) = cycCount G Z C k + arcCount G Z C k L := by
  have h := cycCount_add (G := G) (Y := Z) (C := C) k L
  simp only [arcCount]
  omega

/-- An arc with no edges has no complete edges. -/
theorem arcCount_zero (Z : Set V) (k : ℕ) : arcCount G Z C k 0 = 0 := by
  simp [arcCount]

/-- The count of complete edges is additive when an arc is split into two consecutive arcs. -/
theorem arcCount_split (Z : Set V) (k a b : ℕ) :
    arcCount G Z C k (a + b) = arcCount G Z C k a + arcCount G Z C (k + a) b := by
  have h1 := arcCount_eq (G := G) (C := C) Z k (a + b)
  have h2 := arcCount_eq (G := G) (C := C) Z k a
  have h3 := arcCount_eq (G := G) (C := C) Z (k + a) b
  rw [show k + a + b = k + (a + b) from by omega] at h3
  omega

/-- A single complete edge counts once. -/
theorem arcCount_one_pos {Z : Set V} {k : ℕ} (h : CycEdge G Z C k) :
    arcCount G Z C k 1 = 1 := by
  have h1 := cycCount_add (G := G) (Y := Z) (C := C) k 1
  have h2 := arcCount_eq (G := G) (C := C) Z k 1
  simp only [Finset.sum_range_one, Nat.add_zero] at h1
  rw [ite_eq_left h] at h1
  omega

/-- A single edge that is not complete counts zero. -/
theorem arcCount_one_neg {Z : Set V} {k : ℕ} (h : ¬ CycEdge G Z C k) :
    arcCount G Z C k 1 = 0 := by
  have h1 := cycCount_add (G := G) (Y := Z) (C := C) k 1
  have h2 := arcCount_eq (G := G) (C := C) Z k 1
  simp only [Finset.sum_range_one, Nat.add_zero] at h1
  rw [ite_eq_right h] at h1
  omega

/-- Two hubs with the same `CycEdge` pattern along an arc have the same arc-count. -/
theorem arcCount_congr {Z Z' : Set V} {k : ℕ} : ∀ m : ℕ,
    (∀ t, t < m → (CycEdge G Z C (k + t) ↔ CycEdge G Z' C (k + t))) →
    arcCount G Z C k m = arcCount G Z' C k m := by
  intro m
  induction m with
  | zero => intro _; rw [arcCount_zero, arcCount_zero]
  | succ m ih =>
      intro h
      have h1 : arcCount G Z C k (m + 1) = arcCount G Z C k m + arcCount G Z C (k + m) 1 :=
        arcCount_split Z k m 1
      have h2 : arcCount G Z' C k (m + 1) = arcCount G Z' C k m + arcCount G Z' C (k + m) 1 :=
        arcCount_split Z' k m 1
      have hm := ih (fun t ht => h t (by omega))
      have hlast : arcCount G Z C (k + m) 1 = arcCount G Z' C (k + m) 1 := by
        by_cases hc : CycEdge G Z C (k + m)
        · rw [arcCount_one_pos hc, arcCount_one_pos ((h m (by omega)).mp hc)]
        · rw [arcCount_one_neg hc, arcCount_one_neg (fun hh => hc ((h m (by omega)).mpr hh))]
      omega

/-- The total number of `Z`-complete edges of the rim, read off from the base point `k`. -/
theorem arcCount_full (Z : Set V) (k n : ℕ) (hnn : C.length = n) :
    arcCount G Z C k n = cycCount G Z C C.length := by
  have h1 := arcCount_eq (G := G) (C := C) Z k n
  have h2 := cycCount_add_length (G := G) (Y := Z) (C := C) k
  rw [hnn] at h2
  rw [hnn]
  omega

end Setup

/-! ## `Y'`: a minimal anticonnected subset with an odd arc-count, to which `v` is not complete -/

section Choice

variable {k n L : ℕ} {D : ℕ → V} {Y : Set V} {v : V}

/-- The edge at position `p` of a cyclic list is `Z`-complete exactly when its two ends are
`Z`-complete. -/
theorem cycEdge_iff_edgeComplete {W : List V} {Z : Set V} {p : ℕ} {α β : V}
    (ha : W[p % W.length]? = some α) (hb : W[(p + 1) % W.length]? = some β) :
    CycEdge G Z W p ↔ EdgeComplete G Z α β := by
  constructor
  · rintro ⟨u, w, hu, hw, hE⟩
    obtain rfl : α = u := Option.some_injective _ (ha.symm.trans hu)
    obtain rfl : β = w := Option.some_injective _ (hb.symm.trans hw)
    exact hE
  · intro hE
    exact ⟨α, β, ha, hb, hE⟩

private theorem getElem_eq_of_getElem? {W : List V} {i : ℕ} {z : V} (hi : i < W.length)
    (h : W[i]? = some z) : W[i]'hi = z :=
  Option.some_injective _ ((List.getElem?_eq_getElem hi).symm.trans h)

/-- Let `(C, Y)` be a wheel in a Berge graph. If the vertices at positions `k` and `k + L` have
opposite wheel parity, then the arc between them has an odd number of `Y`-complete edges. -/
theorem odd_arcCount [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y) (hn : 0 < C.length) {k L : ℕ} {x y : V}
    (hx : C[k % C.length]? = some x) (hy : C[(k + L) % C.length]? = some y)
    (hopp : OppositeWheelParity G C Y x y) :
    Odd (arcCount G Y C k L) := by
  classical
  have := Fintype.ofFinite V
  have hC : IsHoleList G C := hw.isHoleList
  have heven := even_cycCount_of_wheel hBerge hw
  have hi : k % C.length < C.length := Nat.mod_lt _ hn
  have hj : (k + L) % C.length < C.length := Nat.mod_lt _ hn
  have hxe : C[k % C.length]'hi = x := getElem_eq_of_getElem? hi hx
  have hye : C[(k + L) % C.length]'hj = y := getElem_eq_of_getElem? hj hy
  have hij : k % C.length ≠ (k + L) % C.length := fun h =>
    hopp.ne (hxe.symm.trans ((getElem_congr_idx C hi hj h).trans hye))
  have hsw := sameWheelParity_iff (Y := Y) hC heven hi hj hij
  rw [hxe, hye] at hsw
  have hne : ¬ (cycCount G Y C (k % C.length) % 2
      = cycCount G Y C ((k + L) % C.length) % 2) := fun h => hopp.not_same (hsw.mpr h)
  have e1 := cycCount_mod_two (G := G) (Y := Y) (C := C) heven k
  have e2 := cycCount_mod_two (G := G) (Y := Y) (C := C) heven (k + L)
  have e3 := arcCount_eq (G := G) (C := C) Y k L
  rw [Nat.odd_iff]
  omega

/-- Let `Y` be anticonnected, let `v` not be complete to `Y`, and suppose an arc has an odd number
of `Y`-complete edges. Then there is a minimal anticonnected `Y' ⊆ Y` such that the arc has an odd
number of `Y'`-complete edges and `v` is not `Y'`-complete. -/
theorem exists_minimal_odd_arcCount [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    {v : V} {k L : ℕ} (hYanti : AnticonnectedSet G Y) (hvnc : ¬ VertexComplete G v Y)
    (hodd : Odd (arcCount G Y C k L)) :
    ∃ Y' : Set V, Y' ⊆ Y ∧ AnticonnectedSet G Y' ∧ Odd (arcCount G Y' C k L) ∧
      ¬ VertexComplete G v Y' ∧
      ∀ Z : Set V, Z ⊆ Y' → AnticonnectedSet G Z → Odd (arcCount G Z C k L) →
        ¬ VertexComplete G v Z → Z = Y' := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨Y', ⟨h1, h2, h3, h4⟩, hmin⟩ :=
    exists_min_nat
      (fun Z : Set V => Z ⊆ Y ∧ AnticonnectedSet G Z ∧ Odd (arcCount G Z C k L) ∧
        ¬ VertexComplete G v Z)
      (fun Z => Z.ncard) ⟨Y, subset_rfl, hYanti, hodd, hvnc⟩
  refine ⟨Y', h1, h2, h3, h4, fun Z hZY' hZa hZodd hZv => ?_⟩
  exact Set.eq_of_subset_of_ncard_le hZY'
    (hmin Z ⟨hZY'.trans h1, hZa, hZodd, hZv⟩) (Set.toFinite _)

/-- The `Y'`-complete edges of the hole `v-p₁-⋯-p_j-v` are exactly those of the arc, because `v`
itself is not `Y'`-complete. -/
private theorem cycCount_bigHole (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hL2 : L + 2 ≤ n) {Z : Set V} (hvZ : ¬ VertexComplete G v Z) :
    cycCount G Z (rimArcHole C k L v) (rimArcHole C k L v).length
      = arcCount G Z C k L := by
  have hlen : (rimArcHole C k L v).length = L + 2 := rimArcHole_length (v := v) (by omega)
  have hHm : ∀ m, m ≤ L → (rimArcHole C k L v)[m % (rimArcHole C k L v).length]? = some (D m) := by
    intro m hm
    rw [hlen, Nat.mod_eq_of_lt (by omega)]
    exact bigHole_get hn hD (by omega) hm
  have hHv : (rimArcHole C k L v)[(L + 1) % (rimArcHole C k L v).length]? = some v := by
    rw [hlen, Nat.mod_eq_of_lt (by omega)]
    exact bigHole_get_v (by omega)
  have hHw : (rimArcHole C k L v)[(L + 1 + 1) % (rimArcHole C k L v).length]? = some (D 0) := by
    rw [hlen, show L + 1 + 1 = L + 2 from rfl, Nat.mod_self]
    exact bigHole_get hn hD (by omega) (Nat.zero_le L)
  have hCm : ∀ m, CycEdge G Z C (k + m) ↔ EdgeComplete G Z (D m) (D (m + 1)) := by
    intro m
    refine cycEdge_iff_edgeComplete (hD m) ?_
    have := hD (m + 1)
    rw [show k + (m + 1) = k + m + 1 from by omega] at this
    exact this
  have hHedge : ∀ m, m < L →
      (CycEdge G Z (rimArcHole C k L v) m ↔ CycEdge G Z C (k + m)) := by
    intro m hm
    rw [cycEdge_iff_edgeComplete (hHm m (by omega)) (hHm (m + 1) (by omega)), hCm m]
  have hHL : ¬ CycEdge G Z (rimArcHole C k L v) L := by
    rw [cycEdge_iff_edgeComplete (hHm L le_rfl) (by simpa using hHv)]
    exact fun hE => hvZ hE.2.2
  have hHL1 : ¬ CycEdge G Z (rimArcHole C k L v) (L + 1) := by
    rw [cycEdge_iff_edgeComplete hHv hHw]
    exact fun hE => hvZ hE.2.1
  have hsum := cycCount_eq_sum (G := G) (Y := Z) (C := rimArcHole C k L v) (L + 2)
  have hadd := cycCount_add (G := G) (Y := Z) (C := C) k L
  have hac := arcCount_eq (G := G) (C := C) Z k L
  rw [hlen, hsum, Finset.sum_range_succ, Finset.sum_range_succ,
    ite_eq_right hHL1, ite_eq_right hHL, arcCount, hadd, Nat.add_sub_cancel_left, Nat.add_zero]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hiff := hHedge m (Finset.mem_range.mp hm)
  by_cases hcase : CycEdge G Z (rimArcHole C k L v) m
  · rw [ite_eq_left hcase, ite_eq_left (hiff.mp hcase)]
  · rw [ite_eq_right hcase, ite_eq_right (fun hh => hcase (hiff.mpr hh))]

end Choice

/-! ## The two `Y'`-complete vertices of the hole, and the far `Y'`-complete vertex -/

section Config

variable {k n L : ℕ} {D : ℕ → V} {Y : Set V} {v : V}

/-- Let `G` be Berge and `Y'` anticonnected off `C`. Suppose `v` off `C ∪ Y'`, not `Y'`-complete, is
adjacent to exactly the ends `D 0` and `D L` of an arc with an odd number of `Y'`-complete edges.
Then the arc has exactly two `Y'`-complete vertices, and they are consecutive, `D s` and `D (s +
1)`. This follows from the parity result for holes applied to the hole formed by the arc and `v`. -/
theorem exists_unique_complete_edge_of_minimal [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hL1 : 2 ≤ L) (hL2 : L + 2 ≤ n) (hvC : v ∉ C) (hvY' : v ∉ Y')
    (hY'anti : AnticonnectedSet G Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hvZ : ¬ VertexComplete G v Y') (hodd : Odd (arcCount G Y' C k L)) :
    ∃ s, s + 1 ≤ L ∧ VertexComplete G (D s) Y' ∧ VertexComplete G (D (s + 1)) Y' ∧
      ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1) := by
  classical
  have := Fintype.ofFinite V
  have hH : IsHoleList G (rimArcHole C k L v) := rimArcHole_isHoleList hC hn hD hnn hL1 hL2 hvC hvD
  have hmem : ∀ z : V, z ∈ rimArcHole C k L v ↔ ((∃ t, t ≤ L ∧ z = D t) ∨ z = v) :=
    fun z => mem_rimArcHole_iff (v := v) hn hD hnn (show L + 1 ≤ n by omega)
  have hHY' : ∀ w ∈ rimArcHole C k L v, w ∉ Y' := by
    intro w hwmem
    rcases (hmem w).mp hwmem with ⟨t, ht, rfl⟩ | rfl
    · exact hCY' _ (rim_mem hn hD t)
    · exact hvY'
  have hcnt := cycCount_bigHole (v := v) hn hD hnn hL2 (Z := Y') hvZ
  have hnc := ncard_yEdges_eq_cycCount (Y := Y') hH
  have hoddset : Odd {e : Sym2 V | ∃ u ∈ rimArcHole C k L v, ∃ w ∈ rimArcHole C k L v,
      e = s(u, w) ∧ EdgeComplete G Y' u w}.ncard := by
    rw [hnc, hcnt]; exact hodd
  rcases (completeEdge_parity G hBerge Y' hY'anti (rimArcHole C k L v)
      hHY').2 hH with heven | ⟨a, b, hset, hab, hadjab⟩
  · exact absurd heven (by simpa [Nat.odd_iff, Nat.even_iff] using hoddset)
  · have ha : a ∈ rimArcHole C k L v ∧ VertexComplete G a Y' := by
      have : a ∈ ({a, b} : Set V) := Set.mem_insert _ _
      rw [← hset] at this; exact this
    have hb : b ∈ rimArcHole C k L v ∧ VertexComplete G b Y' := by
      have : b ∈ ({a, b} : Set V) := Set.mem_insert_of_mem _ rfl
      rw [← hset] at this; exact this
    obtain ⟨ta, hta, rfl⟩ : ∃ t, t ≤ L ∧ a = D t := by
      rcases (hmem a).mp ha.1 with h | rfl
      · exact h
      · exact absurd ha.2 hvZ
    obtain ⟨tb, htb, rfl⟩ : ∃ t, t ≤ L ∧ b = D t := by
      rcases (hmem b).mp hb.1 with h | rfl
      · exact h
      · exact absurd hb.2 hvZ
    have hcase := (rim_adj hC hn hD hnn (show ta < n by omega) (show tb < n by omega)).mp hadjab
    have honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = ta ∨ t = tb) := by
      intro t ht hcomp
      have hin : D t ∈ ({D ta, D tb} : Set V) := by
        rw [← hset]; exact ⟨(hmem (D t)).mpr (Or.inl ⟨t, ht, rfl⟩), hcomp⟩
      rcases hin with h | h
      · exact Or.inl (rim_inj hC hn hD hnn (by omega) (by omega) h)
      · exact Or.inr (rim_inj hC hn hD hnn (by omega) (by omega) h)
    rcases hcase with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ta, by omega, ha.2, by rw [← h]; exact hb.2, fun t h1 h2 => by
        rcases honly t h1 h2 with hh | hh
        · exact Or.inl hh
        · exact Or.inr (by omega)⟩
    · exact ⟨tb, by omega, hb.2, by rw [← h]; exact ha.2, fun t h1 h2 => by
        rcases honly t h1 h2 with hh | hh
        · exact Or.inr (by omega)
        · exact Or.inl hh⟩
    · omega
    · omega

/-- Let `(C, Y)` be a wheel in a Berge graph and `Y' ⊆ Y`. Suppose an arc from `D 0` to `D L` with
`L` even has exactly two `Y'`-complete vertices `D s` and `D (s + 1)` with `s` even. Then `L + 4 ≤
n`, and some vertex `D q` with `L + 2 ≤ q ≤ n - 2` is `Y'`-complete. The wheel has two disjoint
`Y'`-complete edges, and one of them lies away from the arc. -/
theorem exists_far_complete_vertex [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y Y' : Set V} {D : ℕ → V} {k n L s : ℕ}
    (hw : IsWheel G C Y) (hY'Y : Y' ⊆ Y)
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hL1 : 2 ≤ L) (hL2 : L + 2 ≤ n) (hLeven : Even L) (hseven : Even s) (hsL : s + 1 ≤ L)
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1)) :
    L + 4 ≤ n ∧ ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y' := by
  classical
  have := Fintype.ofFinite V
  have hneven : Even n := by
    have := hBerge.even_of_isHoleList hC
    rw [holeLength, hnn] at this
    exact this
  have hsL' : s + 1 < L := by
    rcases hLeven with ⟨r, hr⟩; rcases hseven with ⟨r', hr'⟩; omega
  obtain ⟨a, b, c, d, haC, hbC, hcC, hdC, hEab, hEcd, hac, had, hbc, hbd⟩ := hw.exists_edges
  have hmono : ∀ u : V, VertexComplete G u Y → VertexComplete G u Y' :=
    fun u hu z hz => hu z (hY'Y hz)
  -- index the four ends
  obtain ⟨ia, hia, rfl⟩ := rim_surj hC hn hD hnn haC
  obtain ⟨ib, hib, rfl⟩ := rim_surj hC hn hD hnn hbC
  obtain ⟨ic, hic, rfl⟩ := rim_surj hC hn hD hnn hcC
  obtain ⟨id', hid, rfl⟩ := rim_surj hC hn hD hnn hdC
  have hiac : ia ≠ ic := fun h => hac (by rw [h])
  have hiad : ia ≠ id' := fun h => had (by rw [h])
  have hibc : ib ≠ ic := fun h => hbc (by rw [h])
  have hibd : ib ≠ id' := fun h => hbd (by rw [h])
  -- the key: an edge whose two ends are `Y'`-complete and whose indices avoid `s` lies beyond `L`
  have key : ∀ p q : ℕ, p < n → q < n → G.Adj (D p) (D q) →
      VertexComplete G (D p) Y' → VertexComplete G (D q) Y' → p ≠ s → q ≠ s →
      (L + 1 ≤ p ∧ L + 1 ≤ q) := by
    intro p q hp hq hadj hcp hcq hps hqs
    have hcase := (rim_adj hC hn hD hnn hp hq).mp hadj
    constructor
    · by_contra hcon
      have hpL : p ≤ L := by omega
      have := honly p hpL hcp
      have hp1 : p = s + 1 := by omega
      -- the other end is `s` or `s+2`, both impossible
      have hq2 : q = s + 2 := by omega
      have := honly q (by omega) hcq
      omega
    · by_contra hcon
      have hqL : q ≤ L := by omega
      have := honly q hqL hcq
      have hq1 : q = s + 1 := by omega
      have hp2 : p = s + 2 := by omega
      have := honly p (by omega) hcp
      omega
  -- one of the two edges avoids `D s`
  have hpair : ∃ p q : ℕ, p < n ∧ q < n ∧ G.Adj (D p) (D q) ∧
      VertexComplete G (D p) Y' ∧ VertexComplete G (D q) Y' ∧ p ≠ s ∧ q ≠ s := by
    by_cases h1 : ia = s
    · exact ⟨ic, id', hic, hid, hEcd.1, hmono _ hEcd.2.1, hmono _ hEcd.2.2,
        fun h => hiac (h1.trans h.symm), fun h => hiad (h1.trans h.symm)⟩
    · by_cases h2 : ib = s
      · exact ⟨ic, id', hic, hid, hEcd.1, hmono _ hEcd.2.1, hmono _ hEcd.2.2,
          fun h => hibc (h2.trans h.symm), fun h => hibd (h2.trans h.symm)⟩
      · exact ⟨ia, ib, hia, hib, hEab.1, hmono _ hEab.2.1, hmono _ hEab.2.2, h1, h2⟩
  obtain ⟨p, q, hp, hq, hadj, hcp, hcq, hps, hqs⟩ := hpair
  obtain ⟨hpL, hqL⟩ := key p q hp hq hadj hcp hcq hps hqs
  have hcase := (rim_adj hC hn hD hnn hp hq).mp hadj
  have hpq : p ≠ q := by rintro rfl; exact G.irrefl hadj
  have hn3 : L + 3 ≤ n := by omega
  have hn4 : L + 4 ≤ n := by
    rcases hLeven with ⟨r, hr⟩; rcases hneven with ⟨r', hr'⟩; omega
  refine ⟨hn4, ?_⟩
  rcases hcase with hc | hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rcases (show L + 2 ≤ p ∨ p = L + 1 by omega) with h | h
    · exact ⟨p, h, by omega, hcp⟩
    · exact ⟨q, by omega, by omega, hcq⟩
  · rcases (show L + 2 ≤ q ∨ q = L + 1 by omega) with h | h
    · exact ⟨q, h, by omega, hcq⟩
    · exact ⟨p, by omega, by omega, hcp⟩
  · omega
  · omega

end Config

end PaperLib.PerfectGraph
