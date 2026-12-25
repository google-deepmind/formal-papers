/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CoveringSubpath
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import Mathlib.Tactic.TypeStar

/-!
# Shortcuts of the path of a pseudowheel

Let `P = p₁-⋯-pₙ` be a path. This file glues the first or the last vertices of `P` to another path
`S`. Mostly `S` starts at a vertex `v` outside `P`, its other vertices are on `P`, and `P` is left
at the first neighbour of `v` or entered at the last neighbour of `v`.

Suppose that `P` is the path of an optimal pseudowheel `(X, Y, P)` and that `p₁-⋯-pₐ-S` is again a
path with complete ends for `X` and `Y`. If it misses some `Y`-complete vertex of `P`, then it
cannot be the path of a pseudowheel, because it would have fewer `Y`-complete vertices. So `p₁` is
its only `Y`-complete vertex. In particular, let a path outside the pseudowheel leave `P` at
position `a` and enter `P` at position `b`. If some `Y`-complete vertex is strictly between these
positions, then all `Y`-complete vertices except `p₁` are.

## Main results

* `IsPathFrom.take_append`, `IsPathFrom.append_drop`: paths made of a part of `P` and a path `S`
* `adj_iff_of_isLeast`, `adj_iff_of_isGreatest`: the only edge between `S` and a part of `P`
* `OptimalPseudowheel.not_vertexComplete_of_shortcut`: the complete vertices of a shortcut
* `OptimalPseudowheel.lt_and_lt_of_shortcut`: the complete vertices between the ends of a shortcut

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y F : Set V} {P S : List V} {p₁ pₙ v f g e : V}
  {a b : ℕ}

/-- Let `S` be a path that starts at `f`. If it misses the vertices of the path `P` up to position
`a`, and the only edge between them and `S` joins `f` to the last of them, then these vertices
followed by `S` form a path. -/
theorem IsPathFrom.take_append (hP : IsPathFrom G P p₁ pₙ) (ha : a < P.length)
    (hS : IsPathFrom G S f e)
    (hcross : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), t ≤ a →
      u ≠ P[t] ∧ (G.Adj u P[t] ↔ u = f ∧ t = a)) :
    IsPathFrom G (P.take (a + 1) ++ S) p₁ e := by
  refine (hP.take_succ ha).append hS (fun x hx hxS => ?_) fun x hx u hu => ?_
  · obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
    exact (hcross _ hxS t ht hta).1 rfl
  · obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
    rw [G.adj_comm, (hcross u hu t ht hta).2, hP.nodup.getElem_inj_iff, and_comm]

/-- Let `S` be a path that ends at `g`. If it misses the vertices of the path `P` from position `b`
on, and the only edge between `S` and them joins `g` to the first of them, then `S` followed by
these vertices forms a path. -/
theorem IsPathFrom.append_drop (hP : IsPathFrom G P p₁ pₙ) (hb : b < P.length)
    (hS : IsPathFrom G S e g)
    (hcross : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), b ≤ t →
      u ≠ P[t] ∧ (G.Adj u P[t] ↔ u = g ∧ t = b)) :
    IsPathFrom G (S ++ P.drop b) e pₙ := by
  refine hS.append (hP.drop hb) (fun u hu hum => ?_) fun u hu x hx => ?_
  · obtain ⟨t, ht, hbt, he⟩ := mem_drop_iff_exists_le_getElem.mp hum
    exact (hcross u hu t ht hbt).1 he.symm
  · obtain ⟨t, ht, hbt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hx
    rw [(hcross u hu t ht hbt).2, hP.nodup.getElem_inj_iff]

/-- Let the first neighbour of `f` on the list `P` be at position `a`. If `u` is `f`, or all
neighbours of `u` on `P` are after position `a`, then the only possible neighbour of `u` up to
position `a` is the one at position `a`, for `u = f`. -/
theorem adj_iff_of_isLeast (ha : IsLeast (positions P (G.Adj f)) a) {u : V}
    (hu : u ≠ f → ∀ t ∈ positions P (G.Adj u), a < t) {t : ℕ} (ht : t < P.length) (hta : t ≤ a) :
    G.Adj u P[t] ↔ u = f ∧ t = a := by
  by_cases huf : u = f
  · rw [huf, getElem_iff_eq_of_isLeast ha ht hta, and_iff_right rfl]
  · exact iff_of_false (fun hadj => (hu huf t ⟨ht, hadj⟩).not_ge hta) fun he => huf he.1

/-- Let the last neighbour of `g` on the list `P` be at position `b`. If `u` is `g`, or all
neighbours of `u` on `P` are before position `b`, then the only possible neighbour of `u` from
position `b` on is the one at position `b`, for `u = g`. -/
theorem adj_iff_of_isGreatest (hb : IsGreatest (positions P (G.Adj g)) b) {u : V}
    (hu : u ≠ g → ∀ t ∈ positions P (G.Adj u), t < b) {t : ℕ} (ht : t < P.length) (hbt : b ≤ t) :
    G.Adj u P[t] ↔ u = g ∧ t = b := by
  by_cases hug : u = g
  · rw [hug, getElem_iff_eq_of_isGreatest hb ht hbt, and_iff_right rfl]
  · exact iff_of_false (fun hadj => (hu hug t ⟨ht, hadj⟩).not_ge hbt) fun he => hug he.1

/-- Let `v` be a vertex outside the path `P` that is adjacent to the vertex at position `t` exactly
when `t = a`. If `u` is `v` or a vertex of `P` that is not next to this position, then `u` is not
the vertex at position `t`, and it is adjacent to this vertex exactly when `u = v` and `t = a`. -/
private theorem ne_and_adj_iff (hP : IsPathList G P) (hvP : v ∉ P) {t : ℕ} (ht : t < P.length)
    (hvt : G.Adj v P[t] ↔ t = a) {u : V}
    (hu : u = v ∨ ∃ (r : ℕ) (hr : r < P.length), (t + 2 ≤ r ∨ r + 2 ≤ t) ∧ P[r] = u) :
    u ≠ P[t] ∧ (G.Adj u P[t] ↔ u = v ∧ t = a) := by
  rcases hu with rfl | ⟨r, hr, hrt, rfl⟩
  · exact ⟨fun he => hvP (he ▸ List.getElem_mem ht), hvt.trans (and_iff_right rfl).symm⟩
  · exact ⟨hP.ne_of_ne_index hr ht (by omega),
      iff_of_false (hP.not_adj_of_gap hr ht (by omega) (by omega))
        fun he => hvP (he.1 ▸ List.getElem_mem hr)⟩

/-- Let `v` be a vertex outside the path `P` whose first neighbour on `P` is at position `a`. Let
`S` be a path that starts at `v` and whose other vertices are on `P` after position `a + 1`. Then
the vertices of `P` up to position `a` followed by `S` form a path. -/
theorem IsPathFrom.take_append_of_isLeast (hP : IsPathFrom G P p₁ pₙ) (hvP : v ∉ P)
    (ha : IsLeast (positions P (G.Adj v)) a) (hS : IsPathFrom G S v e)
    (hSP : ∀ u ∈ S, u = v ∨ ∃ (r : ℕ) (hr : r < P.length), a + 2 ≤ r ∧ P[r] = u) :
    IsPathFrom G (P.take (a + 1) ++ S) p₁ e :=
  hP.take_append (lt_length_of_mem_positions ha.1) hS fun u hu _ ht hta =>
    ne_and_adj_iff hP.isPathList hvP ht (getElem_iff_eq_of_isLeast ha ht hta)
      ((hSP u hu).imp_right fun ⟨r, hr, har, he⟩ => ⟨r, hr, Or.inl (by omega), he⟩)

/-- Let `v` be a vertex outside the path `P` whose last neighbour on `P` is at position `b`. Let `S`
be a path that ends at `v` and whose other vertices are on `P` before position `b - 1`. Then `S`
followed by the vertices of `P` from position `b` on forms a path. -/
theorem IsPathFrom.append_drop_of_isGreatest (hP : IsPathFrom G P p₁ pₙ) (hvP : v ∉ P)
    (hb : IsGreatest (positions P (G.Adj v)) b) (hS : IsPathFrom G S e v)
    (hSP : ∀ u ∈ S, u = v ∨ ∃ (r : ℕ) (hr : r < P.length), r + 2 ≤ b ∧ P[r] = u) :
    IsPathFrom G (S ++ P.drop b) e pₙ :=
  hP.append_drop (lt_length_of_mem_positions hb.1) hS fun u hu _ ht hbt =>
    ne_and_adj_iff hP.isPathList hvP ht (getElem_iff_eq_of_isGreatest hb ht hbt)
      ((hSP u hu).imp_right fun ⟨r, hr, hrb, he⟩ => ⟨r, hr, Or.inr (by omega), he⟩)

/-- The path made of the first `a + 1` vertices of `P` and a nonempty list `S` has `a + 1` more
edges than `S`. -/
theorem pathLength_take_append (ha : a < P.length) (hS : S ≠ []) :
    pathLength (P.take (a + 1) ++ S) = a + 1 + pathLength S := by
  have := List.length_pos_iff.mpr hS
  simp only [pathLength, List.length_append, List.length_take_of_le ha]
  omega

/-- Suppose that the vertices of the path `P` up to position `a` followed by `S` form a path from
`p₁` to `e`. Each internal vertex of the new path is a vertex of `P` at a position from `1` to `a`,
or a vertex of `S` other than `e`. -/
theorem IsPathFrom.mem_interior_take_append (hP : IsPathFrom G P p₁ pₙ)
    (hpath : IsPathFrom G (P.take (a + 1) ++ S) p₁ e) {u : V}
    (hu : u ∈ interior (P.take (a + 1) ++ S)) :
    (∃ (t : ℕ) (ht : t < P.length), 0 < t ∧ t ≤ a ∧ P[t] = u) ∨ u ∈ S ∧ u ≠ e := by
  obtain ⟨hu, hne₁, hne⟩ := hpath.mem_interior_iff.mp hu
  refine (List.mem_append.mp hu).imp (fun hu => ?_) fun hu => ⟨hu, hne⟩
  obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
  exact ⟨t, ht, hP.pos_of_getElem_ne ht hne₁, hta, rfl⟩

/-- Let `P` be a path from `p₁` with complete ends, and let `F` be an attaching set. Let `S` be a
path from `f ∈ F` to `e` whose vertices are in `F` or on `P` from position `b` on, and whose only
`X`-complete vertex is `e`. Suppose that the only edge between the vertices of `P` up to position
`a` and the vertices of `S` in `F` joins `f` to the vertex at position `a`, where `a + 2 ≤ b`. Then
`p₁-⋯-pₐ-S` is a path with complete ends if it has at least five vertices. -/
private theorem IsCompleteEndsPath.shortcut (h : IsCompleteEndsPath G X Y P p₁ pₙ)
    (hF : IsAttachingSet G X Y P F) (hS : IsPathFrom G S f e) (hf : f ∈ F)
    (hSF : ∀ u ∈ S, u ∈ F ∨ u ∈ P.drop b)
    (hadj : ∀ u ∈ S, u ∈ F → ∀ (t : ℕ) (ht : t < P.length), t ≤ a →
      (G.Adj u P[t] ↔ u = f ∧ t = a))
    (hSX : ∀ u ∈ S, VertexComplete G u X ↔ u = e) (h4 : 4 ≤ a + S.length)
    (ha : a + 1 < P.length) (hab : a + 2 ≤ b) :
    IsCompleteEndsPath G X Y (P.take (a + 1) ++ S) p₁ e := by
  have hP := h.isPathFrom
  have hal : a < P.length := Nat.lt_of_succ_lt ha
  have hcross : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), t ≤ a →
      u ≠ P[t] ∧ (G.Adj u P[t] ↔ u = f ∧ t = a) := fun u hu t ht hta => by
    by_cases huF : u ∈ F
    · exact ⟨fun he => hF.notMem_path u huF (he ▸ List.getElem_mem ht), hadj u hu huF t ht hta⟩
    · obtain ⟨r, hr, hbr, rfl⟩ :=
        mem_drop_iff_exists_le_getElem.mp ((hSF u hu).resolve_left huF)
      exact ⟨hP.isPathList.ne_of_ne_index hr ht (by omega), iff_of_false
        (hP.isPathList.not_adj_of_gap hr ht (by omega) (by omega)) fun he => huF (he.1 ▸ hf)⟩
  exact { h with
    isPathFrom := hP.take_append hal hS hcross
    five_le_length := by rw [List.length_append, List.length_take_of_le hal]; omega
    notMem := fun u hu => (List.mem_append.mp hu).elim
      (fun hu => h.notMem u (List.mem_of_mem_take hu)) fun hu => (hSF u hu).elim
        (hF.notMem_sets u) fun hu => h.notMem u (List.mem_of_mem_drop hu)
    vertexComplete_left_iff := fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
        rw [h.vertexComplete_left_getElem_iff ht, hP.getElem_eq_first_iff]
        refine or_congr_right ⟨fun he => by omega, fun he => ?_⟩
        exact absurd he.symm (hcross e hS.ends_mem.2 t ht hta).1
      · rw [hSX u hu]
        refine ⟨Or.inr, fun he => he.resolve_left fun he => ?_⟩
        exact (hcross u hu 0 (by omega) a.zero_le).1 (he.trans hP.getElem_zero.symm) }

/-- Let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁`, and let `F` be an attaching
set. Let `S` be a path from `f ∈ F` to `e` whose vertices are in `F` or on `P` from position `b` on,
and whose only `X`-complete vertex is `e`. Suppose that the only edge between the vertices of `P` up
to position `a < b` and the vertices of `S` in `F` joins `f` to the vertex at position `a`. Suppose
also that some `Y`-complete vertex of `P` is strictly between the positions `a` and `b`. Then `p₁`
is the only `Y`-complete vertex of `p₁-⋯-pₐ-S`, since otherwise there is a pseudowheel with fewer
complete vertices. -/
theorem OptimalPseudowheel.not_vertexComplete_of_shortcut [Finite V]
    (h : OptimalPseudowheel G X Y P p₁ pₙ) (hF : IsAttachingSet G X Y P F)
    (hS : IsPathFrom G S f e) (hf : f ∈ F) (hSF : ∀ u ∈ S, u ∈ F ∨ u ∈ P.drop b)
    (hadj : ∀ u ∈ S, u ∈ F → ∀ (t : ℕ) (ht : t < P.length), t ≤ a →
      (G.Adj u P[t] ↔ u = f ∧ t = a))
    (hSX : ∀ u ∈ S, VertexComplete G u X ↔ u = e) (h4 : 4 ≤ a + S.length) {s : ℕ}
    (hs : s < P.length) (has : a < s) (hsb : s < b) (hsY : VertexComplete G P[s] Y) :
    (∀ (t : ℕ) (ht : t < P.length), t ≤ a → VertexComplete G P[t] Y → t = 0) ∧
      ∀ u ∈ S, ¬ VertexComplete G u Y := by
  have hP := h.isPathFrom
  have ha : a < P.length := has.trans hs
  -- the path `p₁-⋯-pₐ-S` satisfies `IsCompleteEndsPath`
  have hends := h.toIsCompleteEndsPath.shortcut hF hS hf hSF hadj hSX h4 (by omega) (by omega)
  -- no vertex of `S` is on `P` before position `b`
  have hSP : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), t < b → u ≠ P[t] := by
    rintro _ hu t ht htb rfl
    obtain ⟨r, hr, hbr, he⟩ := mem_drop_iff_exists_le_getElem.mp
      ((hSF _ hu).resolve_left fun hF' => hF.notMem_path _ hF' (List.getElem_mem ht))
    have := hP.nodup.getElem_inj_iff.mp he
    omega
  have hp₁S : p₁ ∉ S := fun hp => hSP p₁ hp 0 (by omega) (by omega) hP.getElem_zero.symm
  have heS := hS.ends_mem.2
  -- neither the last vertex nor the second vertex of this path is `Y`-complete
  have he : ¬ VertexComplete G e Y := by
    rcases hSF e heS with heF | heP
    · exact hF.not_vertexComplete e heF
    · exact (h.vertexComplete_left_iff_of_mem_drop (Nat.zero_lt_of_lt hsb) heP).mp
        ((hSX e heS).mpr rfl) ▸ h.not_vertexComplete_last
  have hsecond : ¬ VertexComplete G ((P.take (a + 1) ++ S)[1]'(by
      have := hends.five_le_length; omega)) Y := by
    have hlen : (P.take (a + 1)).length = a + 1 := List.length_take_of_le ha
    by_cases ha0 : a = 0
    · subst ha0
      rw [List.getElem_append_right (by rw [hlen])]
      have : S[1 - (P.take (0 + 1)).length]'(by rw [hlen]; omega) = f :=
        (getElem_congr_idx (by rw [hlen])).trans hS.getElem_zero
      exact this ▸ hF.not_vertexComplete f hf
    · rw [List.getElem_append_left (by omega), List.getElem_take]
      exact h.not_vertexComplete_second
  -- so `p₁` is its only `Y`-complete vertex, unless the path gives a pseudowheel
  have honly := hends.vertexComplete_right_iff (fun hpw => ?_) h.vertexComplete_first hsecond he
  · refine ⟨fun t ht hta hY => (hP.getElem_eq_first_iff ht).mp ((honly _ ?_).mp hY),
      fun u hu hY => hp₁S ((honly u (List.mem_append_right _ hu)).mp hY ▸ hu)⟩
    exact List.mem_append_left _ (mem_take_succ_iff_exists_getElem.mpr ⟨t, ht, hta, rfl⟩)
  · -- The path would give a pseudowheel that misses a complete vertex of `P`.
    have hsub : {u | u ∈ P.take (a + 1) ++ S ∧ VertexComplete G u Y} ⊆
        {u | u ∈ P ∧ VertexComplete G u Y} := fun u ⟨hu, huY⟩ =>
      ⟨(List.mem_append.mp hu).elim List.mem_of_mem_take fun hu => (hSF u hu).elim
        (fun huF => absurd huY (hF.not_vertexComplete u huF)) List.mem_of_mem_drop, huY⟩
    refine (h.le_ncard _ _ _ _ _ hpw).not_gt (Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset hsub).mpr
        ⟨P[s], ⟨List.getElem_mem hs, hsY⟩, fun ⟨hu, _⟩ => ?_⟩) (Set.toFinite _))
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨t, ht, hta, he⟩ := mem_take_succ_iff_exists_getElem.mp hu
      have := hP.nodup.getElem_inj_iff.mp he
      omega
    · exact hSP _ hu s hs hsb rfl

/-- Let `(X, Y, P)` be an optimal pseudowheel, and let `S` be a path from `f` to `g` whose vertices
are in an attaching set and are not `X`-complete. Suppose that the only edge between `S` and the
vertices of `P` up to position `a` joins `f` to the last of them, and that the only edge between `S`
and the vertices of `P` from position `b` on joins `g` to the first of them. If some `Y`-complete
vertex of `P` is strictly between the positions `a` and `b`, then all `Y`-complete vertices of `P`
other than the first vertex are strictly between them. -/
theorem OptimalPseudowheel.lt_and_lt_of_shortcut [Finite V] (h : OptimalPseudowheel G X Y P p₁ pₙ)
    (hF : IsAttachingSet G X Y P F) (hS : IsPathFrom G S f g) (hSF : ∀ u ∈ S, u ∈ F)
    (hSX : ∀ u ∈ S, ¬ VertexComplete G u X) (hb : b < P.length)
    (hleft : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), t ≤ a → (G.Adj u P[t] ↔ u = f ∧ t = a))
    (hright : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), b ≤ t → (G.Adj u P[t] ↔ u = g ∧ t = b))
    (h4 : b + 4 ≤ a + S.length + P.length) {s : ℕ} (hs : s < P.length) (has : a < s) (hsb : s < b)
    (hsY : VertexComplete G P[s] Y) {t : ℕ} (ht : t < P.length) (htY : VertexComplete G P[t] Y)
    (ht0 : t ≠ 0) : a < t ∧ t < b := by
  have hSP : ∀ u ∈ S, ∀ (t : ℕ) (ht : t < P.length), u ≠ P[t] := fun u hu t ht he =>
    hF.notMem_path u (hSF u hu) (he ▸ List.getElem_mem ht)
  obtain ⟨h1, h2⟩ := h.not_vertexComplete_of_shortcut hF
    (h.isPathFrom.append_drop hb hS fun u hu t ht hbt => ⟨hSP u hu t ht, hright u hu t ht hbt⟩)
    (hSF f hS.ends_mem.1) (fun u hu => (List.mem_append.mp hu).imp_left (hSF u))
    (fun u hu huF t ht hta => hleft u ((List.mem_append.mp hu).resolve_right fun hu =>
      hF.notMem_path u huF (List.mem_of_mem_drop hu)) t ht hta)
    (fun u hu => (List.mem_append.mp hu).elim
      (fun hu => iff_of_false (hSX u hu) fun he => hF.notMem_path u (hSF u hu) (he ▸ h.last_mem))
      (h.vertexComplete_left_iff_of_mem_drop (Nat.zero_lt_of_lt hsb)))
    (by rw [List.length_append, List.length_drop]; omega) hs has hsb hsY
  constructor
  · by_contra hta
    exact ht0 (h1 t ht (not_lt.mp hta) htY)
  · by_contra hbt
    exact h2 P[t] (List.mem_append_right _
      (mem_drop_iff_exists_le_getElem.mpr ⟨t, ht, not_lt.mp hbt, rfl⟩)) htY

end PaperLib.PerfectGraph
