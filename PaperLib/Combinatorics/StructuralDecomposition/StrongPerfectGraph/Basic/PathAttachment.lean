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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrefix

/-!
# The first and last vertex of a path with a property

Let some vertex of an induced path `p` have a property. This file finds the first such vertex and
the part of `p` up to it, and the last such vertex and the part of `p` from it on. A frequent case
is the neighbour of a vertex `v` that is closest to an end of `p`.

## Main results

* `exists_split_first`, `exists_split_last`: splitting a list at its first or last such entry
* `exists_slice_between`: a piece of a list from one set to another whose interior misses both
* `IsPathFrom.zero_mem_positions_iff`, `IsPathFrom.last_mem_positions_iff`: the first and the last
  position
* `IsPathFrom.take_of_isLeast`, `IsPathFrom.drop_of_isGreatest`: the parts of a path up to the first
  and from the last position
* `IsPathFrom.exists_prefix_to_first`, `IsPathFrom.exists_suffix_from_last`: the same parts without
  positions
* `IsPathFrom.exists_prefix_to_first_of_ne`, `IsPathFrom.exists_suffix_from_last_of_ne`: these parts
  avoid the other end of the path if a vertex other than this end has the property
* `IsPathFrom.exists_subpath_between`: the subpath between two vertices with given properties

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If some entry of a list satisfies `Q`, then the list splits at the first such entry. -/
theorem exists_split_first {p : List V} {Q : V → Prop} (hex : ∃ x ∈ p, Q x) :
    ∃ (l : List V) (x : V) (r : List V), p = l ++ x :: r ∧ Q x ∧ ∀ y ∈ l, ¬ Q y := by
  classical
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x => decide (Q x)).mpr (by simpa using hex))
  obtain ⟨hQ, l, r, hp, hl⟩ := List.find?_eq_some_iff_append.mp hx
  exact ⟨l, x, r, hp, by simpa using hQ, by simpa using hl⟩

/-- If some entry of a list satisfies `Q`, then the list splits at the last such entry. -/
theorem exists_split_last {p : List V} {Q : V → Prop} (hex : ∃ x ∈ p, Q x) :
    ∃ (l : List V) (x : V) (r : List V), p = l ++ x :: r ∧ Q x ∧ ∀ y ∈ r, ¬ Q y := by
  obtain ⟨l, x, r, hp, hQ, hl⟩ := exists_split_first (p := p.reverse) (by simpa using hex)
  exact ⟨r.reverse, x, l.reverse, by simpa using congrArg List.reverse hp, hQ, by simpa using hl⟩

/-- Let `l` be a list that starts in `A` and ends in a disjoint set `B`. Then there are positions
`i < j` with `l[i] ∈ A` and `l[j] ∈ B` such that no entry strictly between them lies in `A` or in
`B`. Take such a pair with `j - i` as small as possible. -/
theorem exists_slice_between {l : List V} {A B : Set V} {u v : V} (hu : l.head? = some u)
    (hv : l.getLast? = some v) (huA : u ∈ A) (hvB : v ∈ B) (hAB : Disjoint A B) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < l.length), l[i]'(hij.trans hj) ∈ A ∧ l[j]'hj ∈ B ∧
      ∀ w ∈ interior ((l.drop i).take (j - i + 1)), w ∉ A ∧ w ∉ B := by
  have hpos := List.length_pos_of_mem (List.mem_of_mem_head? hu)
  have h0 := getElem_zero_of_head? hu hpos
  have hl := getElem_last_of_getLast? hv hpos
  have h2 : 0 < l.length - 1 := Nat.pos_of_ne_zero fun h =>
    hAB.ne_of_mem huA hvB (h0 ▸ hl ▸ getElem_congr_idx h.symm)
  obtain ⟨⟨i, j⟩, ⟨hij, hj, hiA, hjB⟩, hmin⟩ := exists_min_nat (fun q : ℕ × ℕ =>
      ∃ (hij : q.1 < q.2) (hj : q.2 < l.length), l[q.1]'(hij.trans hj) ∈ A ∧ l[q.2]'hj ∈ B)
    (fun q => q.2 - q.1) ⟨(0, l.length - 1), h2, by omega, h0 ▸ huA, hl ▸ hvB⟩
  refine ⟨i, j, hij, hj, hiA, hjB, fun w hw => ?_⟩
  obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_interior_slice_iff l hij.le hj).mp hw
  refine ⟨fun hkA => ?_, fun hkB => ?_⟩
  · have := hmin (k, j) ⟨hkj, hj, hkA, hjB⟩
    omega
  · have := hmin (i, k) ⟨hik, hk, hiA, hkB⟩
    omega

/-- The first vertex of a path from `u` to `w` has the property `Q` exactly when `0` is one of the
positions of the vertices with this property. -/
theorem IsPathFrom.zero_mem_positions_iff {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {Q : V → Prop} : 0 ∈ positions p Q ↔ Q u :=
  ⟨fun ⟨_, h⟩ => hp.getElem_zero ▸ h,
    fun h => ⟨hp.isPathList.length_pos, hp.getElem_zero.symm ▸ h⟩⟩

/-- The last vertex of a path from `u` to `w` has the property `Q` exactly when the last position is
one of the positions of the vertices with this property. -/
theorem IsPathFrom.last_mem_positions_iff {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {Q : V → Prop} : p.length - 1 ∈ positions p Q ↔ Q w :=
  ⟨fun ⟨_, h⟩ => hp.getElem_last ▸ h,
    fun h => ⟨Nat.sub_one_lt_of_lt hp.isPathList.length_pos, hp.getElem_last.symm ▸ h⟩⟩

/-- A vertex of a path from `u` to `w` other than `u` has a positive position. -/
theorem IsPathFrom.pos_of_getElem_ne {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length) (hne : p[k]'hk ≠ u) : 0 < k :=
  Nat.pos_of_ne_zero (mt (hp.getElem_eq_first_iff hk).mpr hne)

/-- A vertex of a path from `u` to `w` other than `w` does not have the last position. -/
theorem IsPathFrom.succ_lt_of_getElem_ne {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length) (hne : p[k]'hk ≠ w) :
    k + 1 < p.length := by
  have := mt (hp.getElem_eq_last_iff hk).mpr hne
  omega

/-! ### The part of a path up to the first vertex with a property, or from the last one on -/

variable {G : SimpleGraph V} {p : List V} {u w : V} {Q : V → Prop} {k : ℕ}

/-- Let `k` be the first position of a vertex of a path with the property `Q`. Then the part of the
path up to this position is a path, and its last vertex is its only vertex with the property. -/
theorem IsPathFrom.take_of_isLeast (hp : IsPathFrom G p u w) (hk : IsLeast (positions p Q) k) :
    IsPathFrom G (p.take (k + 1)) u (p[k]'(lt_length_of_mem_positions hk.1)) ∧
      ∀ y ∈ p.take (k + 1), (Q y ↔ y = p[k]'(lt_length_of_mem_positions hk.1)) := by
  refine ⟨hp.take_succ _, fun y hy => ?_⟩
  obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hy
  rw [getElem_iff_eq_of_isLeast hk ht htk, hp.nodup.getElem_inj_iff]

/-- Let `k` be the last position of a vertex of a path with the property `Q`. Then the part of the
path from this position on is a path, and its first vertex is its only vertex with the property. -/
theorem IsPathFrom.drop_of_isGreatest (hp : IsPathFrom G p u w)
    (hk : IsGreatest (positions p Q) k) :
    IsPathFrom G (p.drop k) (p[k]'(lt_length_of_mem_positions hk.1)) w ∧
      ∀ y ∈ p.drop k, (Q y ↔ y = p[k]'(lt_length_of_mem_positions hk.1)) := by
  refine ⟨hp.drop _, fun y hy => ?_⟩
  obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hy
  rw [getElem_iff_eq_of_isGreatest hk ht hkt, hp.nodup.getElem_inj_iff]

/-- If some vertex of a path `p` has the property `Q`, then the part of `p` up to the first such
vertex `x` is a path, and `x` is its only vertex with the property. -/
theorem IsPathFrom.exists_prefix_to_first (hp : IsPathFrom G p u w) (hex : ∃ x ∈ p, Q x) :
    ∃ (q : List V) (x : V), q <+: p ∧ IsPathFrom G q u x ∧ ∀ y ∈ q, (Q y ↔ y = x) := by
  obtain ⟨k, hk⟩ := exists_isLeast_positions hex
  exact ⟨_, _, List.take_prefix _ p, hp.take_of_isLeast hk⟩

/-- If some vertex of a path `p` has the property `Q`, then the part of `p` from the last such
vertex `x` on is a path, and `x` is its only vertex with the property. -/
theorem IsPathFrom.exists_suffix_from_last (hp : IsPathFrom G p u w) (hex : ∃ x ∈ p, Q x) :
    ∃ (q : List V) (x : V), q <:+ p ∧ IsPathFrom G q x w ∧ ∀ y ∈ q, (Q y ↔ y = x) := by
  obtain ⟨k, hk⟩ := exists_isGreatest_positions hex
  exact ⟨_, _, List.drop_suffix k p, hp.drop_of_isGreatest hk⟩

/-- If some vertex of a path `p` other than its last vertex `w` has the property `Q`, then the part
of `p` up to the first vertex with the property does not contain `w`. -/
theorem IsPathFrom.exists_prefix_to_first_of_ne (hp : IsPathFrom G p u w)
    (hex : ∃ x ∈ p, x ≠ w ∧ Q x) :
    ∃ (q : List V) (x : V), q <+: p ∧ w ∉ q ∧ IsPathFrom G q u x ∧ ∀ y ∈ q, (Q y ↔ y = x) := by
  obtain ⟨x, hx, hxw, hQx⟩ := hex
  obtain ⟨q, y, hqp, hq, hQ⟩ := hp.exists_prefix_to_first ⟨x, hx, hQx⟩
  refine ⟨q, y, hqp, fun hw => ?_, hq, hQ⟩
  -- otherwise `q` is all of `p`, so it ends in `w`
  obtain rfl := hp.eq_of_isPrefix_of_mem hqp hw
  exact hxw (((hQ x hx).mp hQx).trans (hq.ends_unique hp).2)

/-- If some vertex of a path `p` other than its first vertex `u` has the property `Q`, then the part
of `p` from the last vertex with the property on does not contain `u`. -/
theorem IsPathFrom.exists_suffix_from_last_of_ne (hp : IsPathFrom G p u w)
    (hex : ∃ x ∈ p, x ≠ u ∧ Q x) :
    ∃ (q : List V) (x : V), q <:+ p ∧ u ∉ q ∧ IsPathFrom G q x w ∧ ∀ y ∈ q, (Q y ↔ y = x) := by
  obtain ⟨q, x, hqp, hu, hq, hQ⟩ :=
    hp.reverse.exists_prefix_to_first_of_ne (by simpa using hex)
  exact ⟨q.reverse, x, List.reverse_prefix.mp (by simpa using hqp), by simpa using hu,
    hq.reverse, by simpa using hQ⟩

/-- Let the first vertex of an induced path satisfy `L` and let the last one satisfy `R`. Then some
subpath starts at its only vertex with `L` and ends at its only vertex with `R`. It starts at the
last vertex with `L` and stops at the first vertex with `R` after that. -/
theorem IsPathFrom.exists_subpath_between (hp : IsPathFrom G p u w) {L R : V → Prop} (hL : L u)
    (hR : R w) : ∃ (q : List V) (x y : V), IsPathFrom G q x y ∧ (∀ z ∈ q, z ∈ p) ∧
      (∀ z ∈ q, (L z ↔ z = x)) ∧ ∀ z ∈ q, (R z ↔ z = y) := by
  obtain ⟨d, x, hdp, hd, hLd⟩ := hp.exists_suffix_from_last ⟨u, hp.ends_mem.1, hL⟩
  obtain ⟨q, y, hqd, hq, hRq⟩ := hd.exists_prefix_to_first ⟨w, hd.ends_mem.2, hR⟩
  exact ⟨q, x, y, hq, fun z hz => hdp.subset (hqd.subset hz), fun z hz => hLd z (hqd.subset hz),
    hRq⟩

end PaperLib.PerfectGraph
