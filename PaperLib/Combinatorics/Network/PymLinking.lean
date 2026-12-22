/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.FinCases

/-!
# Pym's Linking Theorem for Directed Walks and Directed Multigraphs

This module establishes **Pym's Linking Theorem (1969)** on arbitrary (possibly infinite or
uncountable) vertex types and arrow families without finiteness assumptions:

1. **Set-paths, prefix–suffix splitting, and gluing on `TauCeti.ArrowWalk`**:
   `ArrowWalk.IsSetPath A B p` formalizes directed `A`–`B` paths with no internal vertices in
   `A ∪ B`, together with constructive prefix–suffix decomposition (`ArrowWalk.prefixAt`,
   `ArrowWalk.suffixAt`, `ArrowWalk.exists_eq_comp_at`) and gluing theorems
   (`ArrowWalk.IsPath.comp_of_inter_eq`, `ArrowWalk.IsSetPath.comp_of_inter_eq`,
   `ArrowWalk.IsSetPath.prefixAt_comp_suffixAt`).
2. **Vertex-disjoint linking (`Combinatorics.Network.exists_pym_linking`)**:
   given two families of pairwise vertex-disjoint `A`–`B` set-paths `P₁` and `P₂` with
   `Disjoint A B`, Knaster–Tarski's least fixed point `OrderHom.lfp` on the complete lattice of
   prefix/suffix cutpoint tuples constructs a pairwise vertex-disjoint family `R` of `A`–`B`
   set-paths covering all initial vertices of `P₁` and all terminal vertices of `P₂` while drawing
   endpoints only from those of `P₁` and `P₂`. An unrestricted `IsPath`-only variant
   `Combinatorics.Network.exists_pym_linking_isPath` is also provided.
3. **Edge-disjoint rooted linking (`DirectedMultigraph.exists_edgeDisjoint_pym_linking`)**:
   separating direct `r`–`v` edges from non-direct edges and passing to the line digraph on
   non-direct edges yields the edge-disjoint `r`–`v` linking theorem for any `r`-rooted
   `DirectedMultigraph V E`.
4. **Non-vacuity, separation, and sharpness witnesses**:
   an infinite `ℕ`-shift graph producing a perfect matching `ℕ ≃ ℕ`, a strict separation witness
   where `Set.range a` strictly exceeds `Set.range a₁`, and a negative witness showing `IsSetPath`
   cannot be dropped when internal `A`-vertices are allowed.

## Main declarations

* `TauCeti.ArrowWalk.IsSetPath`, `TauCeti.ArrowWalk.isSetPath_def`,
  `TauCeti.ArrowWalk.isSetPath_iff`, `TauCeti.ArrowWalk.IsSetPath.eq_start_of_mem_left`,
  `TauCeti.ArrowWalk.IsSetPath.eq_end_of_mem_right`, `TauCeti.ArrowWalk.IsSetPath.start_ne_end`
* `TauCeti.ArrowWalk.castStart`, `TauCeti.ArrowWalk.prefixAt`, `TauCeti.ArrowWalk.suffixAt`,
  `TauCeti.ArrowWalk.exists_eq_comp_at`, `TauCeti.ArrowWalk.IsPath.comp_of_inter_eq`,
  `TauCeti.ArrowWalk.IsSetPath.comp_of_inter_eq`,
  `TauCeti.ArrowWalk.IsSetPath.prefixAt_comp_suffixAt`
* `Combinatorics.Network.exists_pym_linking_isPath`, `Combinatorics.Network.exists_pym_linking`
* `DirectedMultigraph.IsRooted`, `DirectedMultigraph.isRooted_def`,
  `DirectedMultigraph.isRooted_iff`, `DirectedMultigraph.ArrowHom`,
  `DirectedMultigraph.walkEdges`, `DirectedMultigraph.exists_edgeDisjoint_pym_linking`
* `Combinatorics.Network.exists_bijection_nat_shift_pym_linking`,
  `Combinatorics.Network.exists_range_ssubset_pym_linking`,
  `Combinatorics.Network.not_exists_isSetPath_linking_of_mem_A_interior`

## References

* Zsuzsanna Jankó, Attila Joó, *Well-order a flame*, arXiv:2602.01184 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace TauCeti.ArrowWalk

open TauCeti

/-! ### 1. Set-Paths, Splitting, and Gluing on `ArrowWalk` -/

section SetPath

variable {V : Type u} {Q : V → V → Type v}

/-- A directed walk `p : ArrowWalk Q s t` is an `A`–`B` set-path if it is a simple path
(`IsPath`) starting in `A`, ending in `B`, and visiting no internal vertex in `A` or `B`. -/
def IsSetPath (A B : Set V) {s t : V} (p : ArrowWalk Q s t) : Prop :=
  p.IsPath ∧ s ∈ A ∧ t ∈ B ∧ ∀ v ∈ p.vertices, v ≠ s → v ≠ t → v ∉ A ∧ v ∉ B

/-- Definitional unfolding of `TauCeti.ArrowWalk.IsSetPath`. -/
theorem isSetPath_def (A B : Set V) {s t : V} (p : ArrowWalk Q s t) :
    p.IsSetPath A B =
      (p.IsPath ∧ s ∈ A ∧ t ∈ B ∧ ∀ v ∈ p.vertices, v ≠ s → v ≠ t → v ∉ A ∧ v ∉ B) :=
  rfl

/-- Characterization of `TauCeti.ArrowWalk.IsSetPath`. -/
@[simp, grind =]
theorem isSetPath_iff {A B : Set V} {s t : V} {p : ArrowWalk Q s t} :
    p.IsSetPath A B ↔
      p.IsPath ∧ s ∈ A ∧ t ∈ B ∧ ∀ v ∈ p.vertices, v ≠ s → v ≠ t → v ∉ A ∧ v ∉ B :=
  Iff.rfl

/-- Underlying simple-path property of an `A`–`B` set-path. -/
theorem IsSetPath.isPath {A B : Set V} {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsSetPath A B) : p.IsPath := hp.1

/-- Membership of the initial vertex of an `A`–`B` set-path in `A`. -/
theorem IsSetPath.start_mem {A B : Set V} {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsSetPath A B) : s ∈ A := hp.2.1

/-- Membership of the terminal vertex of an `A`–`B` set-path in `B`. -/
theorem IsSetPath.end_mem {A B : Set V} {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsSetPath A B) : t ∈ B := hp.2.2.1

/-- Every vertex of an `A`–`B` set-path distinct from both endpoints avoids `A` and `B`. -/
theorem IsSetPath.interior_notMem {A B : Set V} {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsSetPath A B) {v : V} (hv : v ∈ p.vertices) (hvs : v ≠ s) (hvt : v ≠ t) :
    v ∉ A ∧ v ∉ B :=
  hp.2.2.2 v hv hvs hvt

/-- When `A` and `B` are disjoint, the only vertex of an `A`–`B` set-path belonging to `A` is its
start vertex. -/
theorem IsSetPath.eq_start_of_mem_left {A B : Set V} (hAB : Disjoint A B) {s t : V}
    {p : ArrowWalk Q s t} (hp : p.IsSetPath A B) {v : V} (hv : v ∈ p.vertices) (hvA : v ∈ A) :
    v = s := by
  by_contra hvs
  have hvt : v ≠ t := fun h ↦ Set.disjoint_left.mp hAB hvA (h ▸ hp.end_mem)
  exact (hp.interior_notMem hv hvs hvt).1 hvA

/-- When `A` and `B` are disjoint, the only vertex of an `A`–`B` set-path belonging to `B` is its
end vertex. -/
theorem IsSetPath.eq_end_of_mem_right {A B : Set V} (hAB : Disjoint A B) {s t : V}
    {p : ArrowWalk Q s t} (hp : p.IsSetPath A B) {v : V} (hv : v ∈ p.vertices) (hvB : v ∈ B) :
    v = t := by
  by_contra hvt
  have hvs : v ≠ s := fun h ↦ Set.disjoint_left.mp hAB (h ▸ hp.start_mem) hvB
  exact (hp.interior_notMem hv hvs hvt).2 hvB

/-- When `A` and `B` are disjoint, an `A`–`B` set-path has distinct endpoints. -/
theorem IsSetPath.start_ne_end {A B : Set V} (hAB : Disjoint A B) {s t : V}
    {p : ArrowWalk Q s t} (hp : p.IsSetPath A B) : s ≠ t :=
  fun h ↦ Set.disjoint_left.mp hAB hp.start_mem (h ▸ hp.end_mem)

/-- When `A` and `B` are disjoint, an `A`–`B` set-path has strictly positive length. -/
theorem IsSetPath.length_pos {A B : Set V} (hAB : Disjoint A B) {s t : V}
    {p : ArrowWalk Q s t} (hp : p.IsSetPath A B) : 0 < p.length := by
  by_contra hlen
  have h0 : p.length = 0 := Nat.eq_zero_of_not_pos hlen
  exact (hp.start_ne_end hAB) (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ s t p h0)

/-- A trivial walk at `s` is an `A`–`B` set-path iff `s ∈ A ∧ s ∈ B`. -/
theorem isSetPath_nil_iff {A B : Set V} (s : V) :
    (ArrowWalk.nil s : ArrowWalk Q s s).IsSetPath A B ↔ s ∈ A ∧ s ∈ B := by
  simp [isSetPath_iff]

/-- A single-arrow walk from `s ∈ A` to `t ∈ B` with `s ≠ t` is an `A`–`B` set-path. -/
theorem isSetPath_cons_nil {A B : Set V} {s t : V} (e : Q s t) (hs : s ∈ A) (ht : t ∈ B)
    (hst : s ≠ t) : ((ArrowWalk.nil s).cons e).IsSetPath A B := by
  refine ⟨?_, hs, ht, fun v hv hvs hvt ↦ ?_⟩
  · rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append, List.singleton_append]
    exact List.nodup_cons.mpr ⟨by simpa using hst, List.nodup_singleton t⟩
  · rw [vertices_cons, vertices_nil, List.concat_eq_append, List.mem_append,
      List.mem_singleton, List.mem_singleton] at hv
    exact (hv.elim hvs hvt).elim

end SetPath

section SplitAndGlue

variable {V : Type u} {Q : V → V → Type v}

/-- Transport the start endpoint of a directed walk along an equality `h : s₁ = s₂`. -/
def castStart {s₁ s₂ t : V} (h : s₁ = s₂) (p : ArrowWalk Q s₁ t) : ArrowWalk Q s₂ t :=
  h ▸ p

/-- Transporting along `rfl` leaves a directed walk unchanged. -/
@[simp]
theorem castStart_rfl {s t : V} (p : ArrowWalk Q s t) : castStart rfl p = p := rfl

/-- Transporting the start vertex preserves `ArrowWalk.vertices`. -/
@[simp]
theorem vertices_castStart {s₁ s₂ t : V} (h : s₁ = s₂) (p : ArrowWalk Q s₁ t) :
    (castStart h p).vertices = p.vertices := by cases h; rfl

/-- Transporting the start vertex preserves `ArrowWalk.arrows`. -/
@[simp]
theorem arrows_castStart {s₁ s₂ t : V} (h : s₁ = s₂) (p : ArrowWalk Q s₁ t) :
    (castStart h p).arrows = p.arrows := by cases h; rfl

/-- Transporting the start vertex preserves `ArrowWalk.IsPath`. -/
@[simp]
theorem isPath_castStart {s₁ s₂ t : V} (h : s₁ = s₂) (p : ArrowWalk Q s₁ t) :
    (castStart h p).IsPath ↔ p.IsPath := by cases h; rfl

/-- Transporting the start vertex preserves `ArrowWalk.IsSetPath`. -/
theorem isSetPath_castStart {A B : Set V} {s₁ s₂ t : V} (h : s₁ = s₂) (p : ArrowWalk Q s₁ t) :
    (castStart h p).IsSetPath A B ↔ p.IsSetPath A B := by cases h; rfl

/-- The vertex list of `p₁.comp p₂` equals `p₁.vertices ++ p₂.vertices.tail`. -/
theorem vertices_comp_tail {s z t : V} (p₁ : ArrowWalk Q s z) (p₂ : ArrowWalk Q z t) :
    (p₁.comp p₂).vertices = p₁.vertices ++ p₂.vertices.tail := by
  have hhead : p₂.vertices = z :: p₂.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ z t p₂)
  have hdrop : p₁.vertices.dropLast ++ [z] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s z p₁
  rw [vertices_comp, hhead, ← List.singleton_append, ← List.append_assoc, hdrop]
  simp

/-- Taking the first `p₁.length + 1` vertices of `p₁.comp p₂` recovers `p₁.vertices`. -/
theorem vertices_comp_left_eq_take {s z t : V} (p₁ : ArrowWalk Q s z) (p₂ : ArrowWalk Q z t) :
    (p₁.comp p₂).vertices.take (p₁.length + 1) = p₁.vertices := by
  rw [vertices_comp_tail]
  have hlen : p₁.vertices.length = p₁.length + 1 :=
    @Quiver.Path.vertices_length V ⟨Q⟩ s z p₁
  rw [← hlen, List.take_left]

/-- Dropping the first `p₁.length` vertices of `p₁.comp p₂` recovers `p₂.vertices`. -/
theorem vertices_comp_right_eq_drop {s z t : V} (p₁ : ArrowWalk Q s z) (p₂ : ArrowWalk Q z t) :
    (p₁.comp p₂).vertices.drop p₁.length = p₂.vertices := by
  rw [vertices_comp]
  have hlen : p₁.vertices.dropLast.length = p₁.length := by
    rw [List.length_dropLast, @Quiver.Path.vertices_length V ⟨Q⟩ s z p₁, Nat.add_sub_cancel]
  rw [← hlen, List.drop_left]

/-- Membership in `(p₁.comp p₂).vertices` splits into membership in `p₁.vertices` or
`p₂.vertices`. -/
theorem mem_vertices_comp_iff {s z t w : V} (p₁ : ArrowWalk Q s z) (p₂ : ArrowWalk Q z t) :
    w ∈ (p₁.comp p₂).vertices ↔ w ∈ p₁.vertices ∨ w ∈ p₂.vertices := by
  rw [vertices_comp_tail, List.mem_append]
  constructor
  · rintro (hw | hw)
    · exact Or.inl hw
    · exact Or.inr (List.mem_of_mem_tail hw)
  · rintro (hw | hw)
    · exact Or.inl hw
    · have hcons : p₂.vertices = z :: p₂.vertices.tail :=
        List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ z t p₂)
      rw [hcons, List.mem_cons] at hw
      exact hw.elim (fun h ↦ Or.inl (h ▸ @Quiver.Path.end_mem_vertices V ⟨Q⟩ s z p₁)) Or.inr

/-- Existence of a prefix–suffix decomposition of `p` at the vertex `p.vertices[k]` with prefix
length `k.1`. -/
theorem exists_eq_comp_and_length_eq_at {s t : V} (p : ArrowWalk Q s t)
    (k : Fin p.vertices.length) :
    ∃ (p₁ : ArrowWalk Q s p.vertices[k]) (p₂ : ArrowWalk Q p.vertices[k] t),
      p = p₁.comp p₂ ∧ p₁.length = k.val := by
  obtain ⟨v, p₁, p₂, hp, hlen, hv⟩ :=
    @Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length V ⟨Q⟩ s t p k.val k.isLt
  subst hv
  exact ⟨p₁, p₂, hp, hlen⟩

/-- The initial prefix of a directed walk `p` ending at vertex index `k`. -/
noncomputable def prefixAt {s t : V} (p : ArrowWalk Q s t)
    (k : Fin p.vertices.length) : ArrowWalk Q s p.vertices[k] :=
  (p.exists_eq_comp_and_length_eq_at k).choose

/-- The terminal suffix of a directed walk `p` starting at vertex index `k`. -/
noncomputable def suffixAt {s t : V} (p : ArrowWalk Q s t)
    (k : Fin p.vertices.length) : ArrowWalk Q p.vertices[k] t :=
  (p.exists_eq_comp_and_length_eq_at k).choose_spec.choose

/-- Concatenating `p.prefixAt k` and `p.suffixAt k` reconstructs `p`. -/
@[simp]
theorem prefixAt_comp_suffixAt {s t : V} (p : ArrowWalk Q s t) (k : Fin p.vertices.length) :
    (p.prefixAt k).comp (p.suffixAt k) = p :=
  (p.exists_eq_comp_and_length_eq_at k).choose_spec.choose_spec.1.symm

/-- The prefix `p.prefixAt k` has length `k.1`. -/
@[simp]
theorem length_prefixAt {s t : V} (p : ArrowWalk Q s t) (k : Fin p.vertices.length) :
    (p.prefixAt k).length = k.val :=
  (p.exists_eq_comp_and_length_eq_at k).choose_spec.choose_spec.2

/-- The vertex list of `p.prefixAt k` is `p.vertices.take (k.1 + 1)`. -/
@[simp]
theorem vertices_prefixAt {s t : V} (p : ArrowWalk Q s t) (k : Fin p.vertices.length) :
    (p.prefixAt k).vertices = p.vertices.take (k.val + 1) := by
  have h := vertices_comp_left_eq_take (p.prefixAt k) (p.suffixAt k)
  rw [prefixAt_comp_suffixAt, length_prefixAt] at h
  exact h.symm

/-- The vertex list of `p.suffixAt k` is `p.vertices.drop k.1`. -/
@[simp]
theorem vertices_suffixAt {s t : V} (p : ArrowWalk Q s t) (k : Fin p.vertices.length) :
    (p.suffixAt k).vertices = p.vertices.drop k.val := by
  have h := vertices_comp_right_eq_drop (p.prefixAt k) (p.suffixAt k)
  rw [prefixAt_comp_suffixAt, length_prefixAt] at h
  exact h.symm

/-- Concatenating `(p.prefixAt k).vertices` with `(p.suffixAt k).vertices.tail` recovers
`p.vertices`. -/
theorem prefixAt_vertices_append_suffixAt_tail {s t : V} (p : ArrowWalk Q s t)
    (k : Fin p.vertices.length) :
    (p.prefixAt k).vertices ++ (p.suffixAt k).vertices.tail = p.vertices := by
  rw [← vertices_comp_tail (p.prefixAt k) (p.suffixAt k), prefixAt_comp_suffixAt]

/-- Any prefix `p.prefixAt k` of a simple path `p` is a simple path. -/
theorem IsPath.prefixAt {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath)
    (k : Fin p.vertices.length) : (p.prefixAt k).IsPath :=
  (prefixAt_comp_suffixAt p k ▸ hp).of_comp_left

/-- Any suffix `p.suffixAt k` of a simple path `p` is a simple path. -/
theorem IsPath.suffixAt {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath)
    (k : Fin p.vertices.length) : (p.suffixAt k).IsPath :=
  (prefixAt_comp_suffixAt p k ▸ hp).of_comp_right

/-- Vertex membership characterization for `ArrowWalk.prefixAt`: `v` lies on `p.prefixAt k` iff
it appears at some index `r ≤ k` along `p.vertices`. -/
theorem mem_vertices_prefixAt_iff {s t : V} {p : ArrowWalk Q s t} {k : Fin p.vertices.length}
    {v : V} :
    v ∈ (p.prefixAt k).vertices ↔ ∃ r : Fin p.vertices.length, r ≤ k ∧ p.vertices[r] = v := by
  rw [vertices_prefixAt, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)] at hi
    refine ⟨⟨i, Nat.lt_of_lt_of_le hi (Nat.succ_le_of_lt k.isLt)⟩, Nat.le_of_lt_succ hi, ?_⟩
    exact (List.getElem_take).symm
  · rintro ⟨r, hr, rfl⟩
    have hlt : r.val < (p.vertices.take (k.val + 1)).length := by
      rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)]
      exact Nat.lt_succ_of_le hr
    exact ⟨r.val, hlt, List.getElem_take⟩

/-- Vertex membership characterization for `ArrowWalk.suffixAt`: `v` lies on `p.suffixAt k` iff
it appears at some index `l ≥ k` along `p.vertices`. -/
theorem mem_vertices_suffixAt_iff {s t : V} {p : ArrowWalk Q s t} {k : Fin p.vertices.length}
    {v : V} :
    v ∈ (p.suffixAt k).vertices ↔ ∃ l : Fin p.vertices.length, k ≤ l ∧ p.vertices[l] = v := by
  rw [vertices_suffixAt, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    refine ⟨⟨k.val + i, by omega⟩, Nat.le_add_right k.val i, ?_⟩
    exact (List.getElem_drop).symm
  · rintro ⟨l, hl, rfl⟩
    have hlt : l.val - k.val < (p.vertices.drop k.val).length := by
      rw [List.length_drop]; omega
    refine ⟨l.val - k.val, hlt, ?_⟩
    rw [List.getElem_drop]
    congr 1
    exact Nat.add_sub_cancel' hl

/-- Index-based decomposition of a directed walk `p` at `p.vertices[k]`: splits `p = p₁.comp p₂`
with exact prefix/suffix vertex lists. -/
theorem exists_eq_comp_at {s t : V} (p : ArrowWalk Q s t) (k : Fin p.vertices.length) :
    ∃ (p₁ : ArrowWalk Q s p.vertices[k]) (p₂ : ArrowWalk Q p.vertices[k] t),
      p = p₁.comp p₂ ∧ p₁.length = k.val ∧
      p₁.vertices ++ p₂.vertices.tail = p.vertices ∧
      p₁.vertices = p.vertices.take (k.val + 1) ∧
      p₂.vertices = p.vertices.drop k.val :=
  ⟨p.prefixAt k, p.suffixAt k, (p.prefixAt_comp_suffixAt k).symm, p.length_prefixAt k,
    p.prefixAt_vertices_append_suffixAt_tail k, p.vertices_prefixAt k, p.vertices_suffixAt k⟩

/-- Gluing two simple paths `p₁` and `p₂` whose vertex lists intersect only at the junction vertex
`z` yields a simple path `p₁.comp p₂`. -/
theorem IsPath.comp_of_inter_eq {a z b : V} {p₁ : ArrowWalk Q a z} {p₂ : ArrowWalk Q z b}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hmeet : ∀ v ∈ p₁.vertices, v ∈ p₂.vertices → v = z) :
    (p₁.comp p₂).IsPath := by
  rw [isPath_def, vertices_comp]
  have hdrop : p₁.vertices.dropLast ++ [z] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ a z p₁
  have hp₁' : (p₁.vertices.dropLast ++ [z]).Nodup := by
    rw [hdrop]; exact (isPath_def p₁).mp hp₁
  rw [List.nodup_append] at hp₁'
  refine List.Nodup.append hp₁'.1 ((isPath_def p₂).mp hp₂) fun v hv₁ hw₂ ↦ ?_
  have hv_mem : v ∈ p₁.vertices := by
    rw [← hdrop]; exact List.mem_append_left _ hv₁
  have hvz : v = z := hmeet v hv_mem hw₂
  subst hvz
  exact hp₁'.2.2 v hv₁ v (List.mem_singleton_self v) rfl

/-- Gluing two simple paths `p₁ : ArrowWalk Q a z` and `p₂ : ArrowWalk Q z b` meeting only at `z`
yields an `A`–`B` set-path whenever `a ∈ A`, `b ∈ B`, and neither piece contains internal vertices
in `A ∪ B` distinct from `a` and `b`. -/
theorem IsSetPath.comp_of_inter_eq {A B : Set V} {a z b : V}
    {p₁ : ArrowWalk Q a z} {p₂ : ArrowWalk Q z b}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hmeet : ∀ v ∈ p₁.vertices, v ∈ p₂.vertices → v = z)
    (ha : a ∈ A) (hb : b ∈ B)
    (h₁ : ∀ v ∈ p₁.vertices, v ≠ a → v ≠ b → v ∉ A ∧ v ∉ B)
    (h₂ : ∀ v ∈ p₂.vertices, v ≠ a → v ≠ b → v ∉ A ∧ v ∉ B) :
    (p₁.comp p₂).IsSetPath A B := by
  refine ⟨IsPath.comp_of_inter_eq hp₁ hp₂ hmeet, ha, hb, fun v hv hva hvb ↦ ?_⟩
  rcases (mem_vertices_comp_iff p₁ p₂).mp hv with hv₁ | hv₂
  · exact h₁ v hv₁ hva hvb
  · exact h₂ v hv₂ hva hvb

/-- Gluing a prefix of an `A`–`B` set-path `P₁` at `k` with a suffix of an `A`–`B` set-path `P₂`
at `l` meeting only at the shared vertex `P₁.vertices[k] = P₂.vertices[l]` yields an `A`–`B`
set-path (when `Disjoint A B`). -/
theorem IsSetPath.prefixAt_comp_suffixAt {A B : Set V} (hAB : Disjoint A B)
    {a₁ b₁ a₂ b₂ : V} {P₁ : ArrowWalk Q a₁ b₁} {P₂ : ArrowWalk Q a₂ b₂}
    (hP₁ : P₁.IsSetPath A B) (hP₂ : P₂.IsSetPath A B)
    {k : Fin P₁.vertices.length} {l : Fin P₂.vertices.length}
    (hz : P₁.vertices[k] = P₂.vertices[l])
    (hmeet : ∀ v ∈ (P₁.prefixAt k).vertices, v ∈ (P₂.suffixAt l).vertices → v = P₁.vertices[k]) :
    ((P₁.prefixAt k).comp (castStart hz.symm (P₂.suffixAt l))).IsSetPath A B := by
  refine IsSetPath.comp_of_inter_eq (hP₁.isPath.prefixAt k)
    ((isPath_castStart hz.symm _).mpr (hP₂.isPath.suffixAt l))
    (fun v hv₁ hv₂ ↦ hmeet v hv₁ (by simpa using hv₂)) hP₁.start_mem hP₂.end_mem
    (fun v hv₁ hva hvb ↦ ?_) (fun v hv₂ hva hvb ↦ ?_)
  · obtain ⟨r, hr, rfl⟩ := mem_vertices_prefixAt_iff.mp hv₁
    have hv_mem : P₁.vertices[r] ∈ P₁.vertices := List.getElem_mem r.isLt
    have hvb₁ : P₁.vertices[r] ≠ b₁ := by
      intro heq
      have hlast_idx : P₁.length < P₁.vertices.length := by
        rw [@Quiver.Path.vertices_length V ⟨Q⟩ a₁ b₁ P₁]; exact Nat.lt_succ_self _
      have hlast_val : P₁.vertices[P₁.length]'hlast_idx = b₁ := by
        have hg := @Quiver.Path.vertices_getLast V ⟨Q⟩ a₁ b₁ P₁
          (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ a₁ b₁ P₁)
        rw [List.getLast_eq_getElem] at hg
        have hidx : P₁.vertices.length - 1 = P₁.length := by
          rw [@Quiver.Path.vertices_length V ⟨Q⟩ a₁ b₁ P₁, Nat.add_sub_cancel]
        simpa [hidx] using hg
      have hr_len : r.val = P₁.length :=
        congrArg Fin.val (List.nodup_iff_injective_getElem.mp ((isPath_def P₁).mp hP₁.isPath)
          (a₁ := r) (a₂ := ⟨P₁.length, hlast_idx⟩) (heq.trans hlast_val.symm))
      have hk_len : k.val = P₁.length := by
        have hk_le : k.val ≤ P₁.length := by
          have hk_lt : k.val < P₁.length + 1 := by
            rw [← @Quiver.Path.vertices_length V ⟨Q⟩ a₁ b₁ P₁]; exact k.isLt
          omega
        exact le_antisymm hk_le (hr_len ▸ hr)
      have hv_eq : P₁.vertices[r] = P₂.vertices[l] := by
        have hrk : r = k := Fin.ext (hr_len.trans hk_len.symm)
        exact (congrArg (fun idx : Fin P₁.vertices.length ↦ P₁.vertices[idx]) hrk).trans hz
      have hv_in_P₂ : P₁.vertices[r] ∈ P₂.vertices := hv_eq ▸ List.getElem_mem l.isLt
      exact hvb (hP₂.eq_end_of_mem_right hAB hv_in_P₂ (heq.symm ▸ hP₁.end_mem))
    exact hP₁.interior_notMem hv_mem hva hvb₁
  · rw [vertices_castStart] at hv₂
    obtain ⟨m, hm, rfl⟩ := mem_vertices_suffixAt_iff.mp hv₂
    have hv_mem : P₂.vertices[m] ∈ P₂.vertices := List.getElem_mem m.isLt
    have hva₂ : P₂.vertices[m] ≠ a₂ := by
      intro heq
      have h0_idx : 0 < P₂.vertices.length := @Quiver.Path.length_vertices_pos V ⟨Q⟩ a₂ b₂ P₂
      have h0_val : P₂.vertices[0]'h0_idx = a₂ := @Quiver.Path.getElem_vertices_zero V ⟨Q⟩ a₂ b₂ P₂
      have hm0 : m.val = 0 :=
        congrArg Fin.val (List.nodup_iff_injective_getElem.mp ((isPath_def P₂).mp hP₂.isPath)
          (a₁ := m) (a₂ := ⟨0, h0_idx⟩) (heq.trans h0_val.symm))
      have hl0 : l.val = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ hm)
      have hv_eq : P₂.vertices[m] = P₁.vertices[k] := by
        have hml : m = l := Fin.ext (hm0.trans hl0.symm)
        exact (congrArg (fun idx : Fin P₂.vertices.length ↦ P₂.vertices[idx]) hml).trans hz.symm
      have hv_in_P₁ : P₂.vertices[m] ∈ P₁.vertices := hv_eq ▸ List.getElem_mem k.isLt
      exact hva (hP₁.eq_start_of_mem_left hAB hv_in_P₁ (heq.symm ▸ hP₂.start_mem))
    exact hP₂.interior_notMem hv_mem hva₂ hvb

end SplitAndGlue

end TauCeti.ArrowWalk

/-! ### 2. Pym's Linking Theorem via Knaster–Tarski Fixed Points -/

namespace Combinatorics.Network

open TauCeti TauCeti.ArrowWalk

section VertexPymLinking

private abbrev PymH₁ {V : Type u} {Q : V → V → Type v} {ι₁ ι₂ : Type w}
    {a₁ b₁ : ι₁ → V} {a₂ b₂ : ι₂ → V}
    (P₁ : ∀ i, ArrowWalk Q (a₁ i) (b₁ i)) (P₂ : ∀ j, ArrowWalk Q (a₂ j) (b₂ j))
    (y : ∀ j, Fin (P₂ j).vertices.length) (i : ι₁) : Set (Fin (P₁ i).vertices.length) :=
  {r | ∃ (j : ι₂) (l : Fin (P₂ j).vertices.length),
    y j ≤ l ∧ (P₁ i).vertices[r] = (P₂ j).vertices[l]}

private abbrev PymH₂ {V : Type u} {Q : V → V → Type v} {ι₁ ι₂ : Type w}
    {a₁ b₁ : ι₁ → V} {a₂ b₂ : ι₂ → V}
    (P₁ : ∀ i, ArrowWalk Q (a₁ i) (b₁ i)) (P₂ : ∀ j, ArrowWalk Q (a₂ j) (b₂ j))
    (x : ∀ i, WithBot (Fin (P₁ i).vertices.length)) (j : ι₂) : Set (Fin (P₂ j).vertices.length) :=
  {l | ∃ (i : ι₁) (r : Fin (P₁ i).vertices.length),
    (r : WithBot (Fin (P₁ i).vertices.length)) ≤ x i ∧
    (P₁ i).vertices[r] = (P₂ j).vertices[l]}

private lemma exists_pymCutpoints {V : Type u} {Q : V → V → Type v}
    {ι₁ ι₂ : Type w} {a₁ b₁ : ι₁ → V} {a₂ b₂ : ι₂ → V}
    (P₁ : ∀ i, ArrowWalk Q (a₁ i) (b₁ i)) (P₂ : ∀ j, ArrowWalk Q (a₂ j) (b₂ j)) :
    ∃ (x : ∀ i, WithBot (Fin (P₁ i).vertices.length))
      (y : ∀ j, Fin (P₂ j).vertices.length)
      (k : ∀ i, Fin (P₁ i).vertices.length),
      (∀ i, x i = ↑(k i)) ∧
      (∀ i, ¬ (PymH₁ P₁ P₂ y i).Nonempty → ∀ r : Fin (P₁ i).vertices.length, r ≤ k i) ∧
      (∀ j, ¬ (PymH₂ P₁ P₂ x j).Nonempty → ∀ l : Fin (P₂ j).vertices.length, y j ≤ l) ∧
      (∀ {i j r l}, r ≤ k i → y j ≤ l → (P₁ i).vertices[r] = (P₂ j).vertices[l] →
        r = k i ∧ l = y j) ∧
      (∀ {i}, (PymH₁ P₁ P₂ y i).Nonempty →
        ∃ j : ι₂, (P₁ i).vertices[k i] = (P₂ j).vertices[y j] ∧ (PymH₂ P₁ P₂ x j).Nonempty) ∧
      (∀ {j}, (PymH₂ P₁ P₂ x j).Nonempty →
        ∃ i : ι₁, (PymH₁ P₁ P₂ y i).Nonempty ∧ (P₁ i).vertices[k i] = (P₂ j).vertices[y j]) := by
  classical
  have (i : ι₁) : NeZero (P₁ i).vertices.length :=
    ⟨Nat.ne_of_gt (@Quiver.Path.length_vertices_pos V ⟨Q⟩ (a₁ i) (b₁ i) (P₁ i))⟩
  have (j : ι₂) : NeZero (P₂ j).vertices.length :=
    ⟨Nat.ne_of_gt (@Quiver.Path.length_vertices_pos V ⟨Q⟩ (a₂ j) (b₂ j) (P₂ j))⟩
  let L₁ : Type w := (i : ι₁) → WithBot (Fin (P₁ i).vertices.length)
  let L₂ : Type w := (j : ι₂) → Fin (P₂ j).vertices.length
  let Φ : (L₁ × L₂) →o (L₁ × L₂) :=
    { toFun := fun p ↦ (fun i ↦ ↑(sInf (PymH₁ P₁ P₂ p.2 i)), fun j ↦ sSup (PymH₂ P₁ P₂ p.1 j))
      monotone' := fun p q hpq ↦
        ⟨fun i ↦ WithBot.coe_le_coe.mpr (sInf_le_sInf fun _ ⟨j, l, hyl, heq⟩ ↦
            ⟨j, l, (hpq.2 j).trans hyl, heq⟩),
          fun j ↦ sSup_le_sSup fun _ ⟨i, r, hrx, heq⟩ ↦ ⟨i, r, hrx.trans (hpq.1 i), heq⟩⟩ }
  obtain ⟨⟨x, y⟩, hfp⟩ : ∃ fp : L₁ × L₂, Φ fp = fp := ⟨Φ.lfp, Φ.map_lfp⟩
  have hx : ∀ i, x i = ↑(sInf (PymH₁ P₁ P₂ y i)) := fun i ↦ congrFun (congrArg Prod.fst hfp.symm) i
  have hy : ∀ j, y j = sSup (PymH₂ P₁ P₂ x j) := fun j ↦ congrFun (congrArg Prod.snd hfp.symm) j
  obtain ⟨k, hk⟩ : ∃ k : (i : ι₁) → Fin (P₁ i).vertices.length, ∀ i, k i = sInf (PymH₁ P₁ P₂ y i) :=
    ⟨fun i ↦ sInf (PymH₁ P₁ P₂ y i), fun _ ↦ rfl⟩
  have hx_k : ∀ i, x i = ↑(k i) := fun i ↦ (hx i).trans (congrArg Coe.coe (hk i).symm)
  have hcross : ∀ {i : ι₁} {j : ι₂} {r : Fin (P₁ i).vertices.length}
      {l : Fin (P₂ j).vertices.length},
      r ≤ k i → y j ≤ l → (P₁ i).vertices[r] = (P₂ j).vertices[l] → r = k i ∧ l = y j := by
    intro i j r l hr hl heq
    have hr_ge : k i ≤ r := (hk i) ▸ sInf_le ⟨j, l, hl, heq⟩
    have hl_le : l ≤ y j := (hy j) ▸ le_sSup ⟨i, r, (hx_k i).symm ▸ WithBot.coe_le_coe.mpr hr, heq⟩
    exact ⟨le_antisymm hr hr_ge, le_antisymm hl_le hl⟩
  refine ⟨x, y, k, hx_k, fun i hi r ↦ ?_, fun j hj l ↦ ?_, hcross, fun {i} hi ↦ ?_,
    fun {j} hj ↦ ?_⟩
  · have hk_top : k i = ⊤ := by rw [hk i, Set.not_nonempty_iff_eq_empty.mp hi, sInf_empty]
    exact hk_top ▸ le_top
  · have hy_bot : y j = ⊥ := by rw [hy j, Set.not_nonempty_iff_eq_empty.mp hj, sSup_empty]
    exact hy_bot ▸ bot_le
  · obtain ⟨j, l, hyl, heq⟩ := (hk i) ▸ hi.csInf_mem (Set.toFinite _)
    obtain ⟨-, rfl⟩ := hcross le_rfl hyl heq
    exact ⟨j, heq, ⟨y j, i, k i, (hx_k i).symm ▸ le_rfl, heq⟩⟩
  · obtain ⟨i, r, hrx, heq⟩ := (hy j) ▸ hj.csSup_mem (Set.toFinite _)
    obtain ⟨rfl, -⟩ := hcross (WithBot.coe_le_coe.mp ((hx_k i) ▸ hrx)) le_rfl heq
    exact ⟨i, ⟨k i, j, y j, le_rfl, heq⟩, heq⟩

private lemma exists_pym_linking_core {V : Type u} {Q : V → V → Type v}
    {ι₁ ι₂ : Type w} {a₁ b₁ : ι₁ → V} {a₂ b₂ : ι₂ → V}
    (P₁ : ∀ i, ArrowWalk Q (a₁ i) (b₁ i)) (P₂ : ∀ j, ArrowWalk Q (a₂ j) (b₂ j))
    (hP₁ : ∀ i, (P₁ i).IsPath) (hP₂ : ∀ j, (P₂ j).IsPath)
    (hd₁ : Pairwise fun i i' ↦ (P₁ i).vertices.Disjoint (P₁ i').vertices)
    (hd₂ : Pairwise fun j j' ↦ (P₂ j).vertices.Disjoint (P₂ j').vertices) :
    ∃ (ι : Type w) (a b : ι → V) (R : ∀ s, ArrowWalk Q (a s) (b s)),
      (∀ s, (R s).IsPath) ∧
      Pairwise (fun s s' ↦ (R s).vertices.Disjoint (R s').vertices) ∧
      Set.range a₁ ⊆ Set.range a ∧ Set.range b₂ ⊆ Set.range b ∧
      Set.range a ⊆ Set.range a₁ ∪ Set.range a₂ ∧
      Set.range b ⊆ Set.range b₁ ∪ Set.range b₂ ∧
      (∀ (A B : Set V), Disjoint A B →
        (∀ i, (P₁ i).IsSetPath A B) → (∀ j, (P₂ j).IsSetPath A B) →
        ∀ s, (R s).IsSetPath A B) := by
  classical
  obtain ⟨x, y, k, hx_k, hk_top, hy_bot, hcross, hactive₁, hactive₂⟩ := exists_pymCutpoints P₁ P₂
  let walk₁ (i : ι₁) : Σ b' : V, ArrowWalk Q (a₁ i) b' :=
    if hi : (PymH₁ P₁ P₂ y i).Nonempty then
      let j := (hactive₁ hi).choose
      ⟨b₂ j, ((P₁ i).prefixAt (k i)).comp
        (castStart (hactive₁ hi).choose_spec.1.symm ((P₂ j).suffixAt (y j)))⟩
    else ⟨b₁ i, P₁ i⟩
  have hwalk₁_pos : ∀ {i : ι₁} (hi : (PymH₁ P₁ P₂ y i).Nonempty),
      walk₁ i = ⟨b₂ (hactive₁ hi).choose, ((P₁ i).prefixAt (k i)).comp
        (castStart (hactive₁ hi).choose_spec.1.symm
          ((P₂ (hactive₁ hi).choose).suffixAt (y (hactive₁ hi).choose)))⟩ := fun hi ↦ by
    dsimp only [walk₁]; rw [dite_eq_left_of_eq_true (eq_true hi)]
  have hwalk₁_neg : ∀ {i : ι₁} (hi : ¬ (PymH₁ P₁ P₂ y i).Nonempty),
      walk₁ i = ⟨b₁ i, P₁ i⟩ := fun hi ↦ by
    dsimp only [walk₁]; rw [dite_eq_right_of_eq_false (eq_false hi)]
  let ι : Type w := ι₁ ⊕ {j : ι₂ // ¬ (PymH₂ P₁ P₂ x j).Nonempty}
  let a : ι → V := Sum.elim a₁ fun j ↦ a₂ j.val
  let b : ι → V := Sum.elim (fun i ↦ (walk₁ i).1) fun j ↦ b₂ j.val
  let R : ∀ s : ι, ArrowWalk Q (a s) (b s)
    | .inl i => (walk₁ i).2
    | .inr j => P₂ j.val
  have hmeet : ∀ {i : ι₁} {j : ι₂} {v : V},
      v ∈ ((P₁ i).prefixAt (k i)).vertices → v ∈ ((P₂ j).suffixAt (y j)).vertices →
      v = (P₁ i).vertices[k i] ∧ v = (P₂ j).vertices[y j] := by
    intro i j v hv₁ hv₂
    obtain ⟨r, hr, rfl⟩ := mem_vertices_prefixAt_iff.mp hv₁
    obtain ⟨l, hl, heq⟩ := mem_vertices_suffixAt_iff.mp hv₂
    obtain ⟨rfl, rfl⟩ := hcross hr hl heq.symm
    exact ⟨rfl, heq.symm⟩
  have hmem_split : ∀ s v, v ∈ (R s).vertices →
      (∃ i : ι₁, s = .inl i ∧ v ∈ ((P₁ i).prefixAt (k i)).vertices) ∨
      (∃ j : ι₂, v ∈ ((P₂ j).suffixAt (y j)).vertices ∧
        ((∃ i : ι₁, ∃ hi : (PymH₁ P₁ P₂ y i).Nonempty,
            s = .inl i ∧ j = (hactive₁ hi).choose) ∨
          (∃ hj : ¬ (PymH₂ P₁ P₂ x j).Nonempty, s = .inr ⟨j, hj⟩))) := by
    intro s v hv
    cases s with
    | inl i =>
      dsimp only [R, a, b, Sum.elim_inl] at hv
      by_cases hi : (PymH₁ P₁ P₂ y i).Nonempty
      · rw [hwalk₁_pos hi] at hv
        rcases (mem_vertices_comp_iff _ _).mp hv with hv₁ | hv₂
        · exact Or.inl ⟨i, rfl, hv₁⟩
        · rw [vertices_castStart] at hv₂
          exact Or.inr ⟨(hactive₁ hi).choose, hv₂, Or.inl ⟨i, hi, rfl, rfl⟩⟩
      · rw [hwalk₁_neg hi] at hv
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
        exact Or.inl ⟨i, rfl, mem_vertices_prefixAt_iff.mpr
          ⟨⟨r, hr⟩, hk_top i hi ⟨r, hr⟩, rfl⟩⟩
    | inr j =>
      obtain ⟨j, hj⟩ := j
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hv
      exact Or.inr ⟨j, mem_vertices_suffixAt_iff.mpr
        ⟨⟨l, hl⟩, hy_bot j hj ⟨l, hl⟩, rfl⟩, Or.inr ⟨hj, rfl⟩⟩
  have hmem₁ : ∀ {i : ι₁} {v : V}, v ∈ ((P₁ i).prefixAt (k i)).vertices → v ∈ (P₁ i).vertices :=
    fun hv ↦ let ⟨r, _, h⟩ := mem_vertices_prefixAt_iff.mp hv; h ▸ List.getElem_mem r.isLt
  have hmem₂ : ∀ {j : ι₂} {v : V}, v ∈ ((P₂ j).suffixAt (y j)).vertices → v ∈ (P₂ j).vertices :=
    fun hv ↦ let ⟨l, _, h⟩ := mem_vertices_suffixAt_iff.mp hv; h ▸ List.getElem_mem l.isLt
  have hdisj : Pairwise fun s s' ↦ (R s).vertices.Disjoint (R s').vertices := by
    intro s s' hne v hvs hvs'
    have hpre_suf : ∀ {s₀ s₁ : ι} {i : ι₁} {j : ι₂}, s₀ ≠ s₁ → s₀ = .inl i →
        ((∃ i', ∃ hi' : (PymH₁ P₁ P₂ y i').Nonempty, s₁ = .inl i' ∧ j = (hactive₁ hi').choose) ∨
          (∃ hj : ¬ (PymH₂ P₁ P₂ x j).Nonempty, s₁ = .inr ⟨j, hj⟩)) →
        v ∈ ((P₁ i).prefixAt (k i)).vertices → v ∈ ((P₂ j).suffixAt (y j)).vertices → False := by
      intro s₀ s₁ i j hne₀₁ hs₀ hs₁ hv₁ hv₂
      obtain ⟨rfl, hv_eq⟩ := hmeet hv₁ hv₂
      rcases hs₁ with ⟨i', hi', rfl, hj_eq⟩ | ⟨hj, rfl⟩
      · have hi'_eq := (hactive₁ hi').choose_spec.1; rw [← hj_eq] at hi'_eq
        exact hd₁ (fun hii' ↦ hne₀₁ (by rw [hs₀, hii']))
          (List.getElem_mem (k i).isLt) ((hv_eq.trans hi'_eq.symm) ▸ List.getElem_mem (k i').isLt)
      · exact hj ⟨y j, i, k i, (hx_k i).symm ▸ le_rfl, hv_eq⟩
    rcases hmem_split s v hvs with ⟨i, hs, hv₁⟩ | ⟨j, hv₂, hs⟩ <;>
      rcases hmem_split s' v hvs' with ⟨i', hs', hv₁'⟩ | ⟨j', hv₂', hs'⟩
    · exact hd₁ (fun hii' ↦ hne (by rw [hs, hs', hii'])) (hmem₁ hv₁) (hmem₁ hv₁')
    · exact hpre_suf hne hs hs' hv₁ hv₂'
    · exact hpre_suf hne.symm hs' hs hv₁' hv₂
    · by_cases hjj' : j = j'
      · subst hjj'
        rcases hs with ⟨i, hi, rfl, hj_eq⟩ | ⟨hj, rfl⟩ <;>
          rcases hs' with ⟨i', hi', rfl, hj_eq'⟩ | ⟨hj', rfl⟩
        · have h1 := (hactive₁ hi).choose_spec.1; rw [← hj_eq] at h1
          have h2 := (hactive₁ hi').choose_spec.1; rw [← hj_eq'] at h2
          exact hd₁ (fun hii' ↦ hne (congrArg Sum.inl hii'))
            (List.getElem_mem (k i).isLt) ((h1.trans h2.symm) ▸ List.getElem_mem (k i').isLt)
        · exact hj' (hj_eq ▸ (hactive₁ hi).choose_spec.2)
        · exact hj (hj_eq' ▸ (hactive₁ hi').choose_spec.2)
        · exact hne rfl
      · exact hd₂ hjj' (hmem₂ hv₂) (hmem₂ hv₂')
  refine ⟨ι, a, b, R, ?_, hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; cases s with
    | inl i =>
      dsimp only [R, a, b, Sum.elim_inl]
      by_cases hi : (PymH₁ P₁ P₂ y i).Nonempty
      · rw [hwalk₁_pos hi]
        exact IsPath.comp_of_inter_eq ((hP₁ i).prefixAt (k i))
          ((isPath_castStart _ _).mpr ((hP₂ _).suffixAt _))
          fun v hv₁ hv₂ ↦ (hmeet hv₁ (vertices_castStart _ _ ▸ hv₂)).1
      · rw [hwalk₁_neg hi]; exact hP₁ i
    | inr j => exact hP₂ j.val
  · rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
  · rintro _ ⟨j, rfl⟩
    by_cases hj : (PymH₂ P₁ P₂ x j).Nonempty
    · obtain ⟨i, hi, heq⟩ := hactive₂ hj
      refine ⟨.inl i, ?_⟩
      dsimp only [b]; rw [Sum.elim_inl, hwalk₁_pos hi]
      have hj_eq : (hactive₁ hi).choose = j := by
        by_contra hne_j
        exact hd₂ hne_j (List.getElem_mem (y _).isLt)
          (((hactive₁ hi).choose_spec.1.symm.trans heq) ▸ List.getElem_mem (y j).isLt)
      exact congrArg b₂ hj_eq
    · exact ⟨.inr ⟨j, hj⟩, rfl⟩
  · rintro _ ⟨s, rfl⟩
    cases s with | inl i => exact Or.inl ⟨i, rfl⟩ | inr j => exact Or.inr ⟨j.val, rfl⟩
  · rintro _ ⟨s, rfl⟩
    cases s with
    | inl i =>
      dsimp only [b]; rw [Sum.elim_inl]
      by_cases hi : (PymH₁ P₁ P₂ y i).Nonempty
      · rw [hwalk₁_pos hi]; exact Or.inr ⟨_, rfl⟩
      · rw [hwalk₁_neg hi]; exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j.val, rfl⟩
  · intro A B hAB hSP₁ hSP₂ s
    cases s with
    | inl i =>
      dsimp only [R, a, b, Sum.elim_inl]
      by_cases hi : (PymH₁ P₁ P₂ y i).Nonempty
      · rw [hwalk₁_pos hi]
        exact IsSetPath.prefixAt_comp_suffixAt hAB (hSP₁ i) (hSP₂ _)
          (hactive₁ hi).choose_spec.1 (fun v hv₁ hv₂ ↦ (hmeet hv₁ hv₂).1)
      · rw [hwalk₁_neg hi]; exact hSP₁ i
    | inr j => exact hSP₂ j.val

/-- **Pym's Linking Theorem (general `IsPath` form)** on arbitrary vertex types and arrow families:
given two families of pairwise vertex-disjoint directed paths `P₁` and `P₂`, there exists a family
`R` of pairwise vertex-disjoint directed paths covering every start vertex of `P₁` and every end
vertex of `P₂`, with start vertices in `Set.range a₁ ∪ Set.range a₂` and end vertices in
`Set.range b₁ ∪ Set.range b₂`. -/
theorem exists_pym_linking_isPath {V : Type u} {Q : V → V → Type v} {ι₁ ι₂ : Type w}
    {a₁ b₁ : ι₁ → V} {a₂ b₂ : ι₂ → V}
    (P₁ : ∀ i, ArrowWalk Q (a₁ i) (b₁ i)) (P₂ : ∀ j, ArrowWalk Q (a₂ j) (b₂ j))
    (hP₁ : ∀ i, (P₁ i).IsPath) (hP₂ : ∀ j, (P₂ j).IsPath)
    (hd₁ : Pairwise fun i i' ↦ (P₁ i).vertices.Disjoint (P₁ i').vertices)
    (hd₂ : Pairwise fun j j' ↦ (P₂ j).vertices.Disjoint (P₂ j').vertices) :
    ∃ (ι : Type w) (a b : ι → V) (R : ∀ k, ArrowWalk Q (a k) (b k)),
      (∀ k, (R k).IsPath) ∧
      Pairwise (fun k k' ↦ (R k).vertices.Disjoint (R k').vertices) ∧
      Set.range a₁ ⊆ Set.range a ∧ Set.range b₂ ⊆ Set.range b ∧
      Set.range a ⊆ Set.range a₁ ∪ Set.range a₂ ∧
      Set.range b ⊆ Set.range b₁ ∪ Set.range b₂ := by
  obtain ⟨ι, a, b, R, h1, h2, h3, h4, h5, h6, -⟩ :=
    exists_pym_linking_core P₁ P₂ hP₁ hP₂ hd₁ hd₂
  exact ⟨ι, a, b, R, h1, h2, h3, h4, h5, h6⟩

/-- **Pym's Linking Theorem (1969)** for vertex-disjoint `A`–`B` set-paths on arbitrary (possibly
infinite or uncountable) vertex types and arrow families: given disjoint sets `A, B : Set V` and
two families `P₁`, `P₂` of pairwise vertex-disjoint `A`–`B` set-paths, there exists a pairwise
vertex-disjoint family `R` of `A`–`B` set-paths covering `Set.range a₁` as starts and
`Set.range b₂` as ends, with starts in `Set.range a₁ ∪ Set.range a₂` and ends in
`Set.range b₁ ∪ Set.range b₂`. -/
theorem exists_pym_linking {V : Type u} {Q : V → V → Type v} {A B : Set V}
    (hAB : Disjoint A B) {ι₁ ι₂ : Type w} {a₁ b₁ : ι₁ → V} {a₂ b₂ : ι₂ → V}
    (P₁ : ∀ i, ArrowWalk Q (a₁ i) (b₁ i)) (P₂ : ∀ j, ArrowWalk Q (a₂ j) (b₂ j))
    (hP₁ : ∀ i, (P₁ i).IsSetPath A B) (hP₂ : ∀ j, (P₂ j).IsSetPath A B)
    (hd₁ : Pairwise fun i i' ↦ (P₁ i).vertices.Disjoint (P₁ i').vertices)
    (hd₂ : Pairwise fun j j' ↦ (P₂ j).vertices.Disjoint (P₂ j').vertices) :
    ∃ (ι : Type w) (a b : ι → V) (R : ∀ k, ArrowWalk Q (a k) (b k)),
      (∀ k, (R k).IsSetPath A B) ∧
      Pairwise (fun k k' ↦ (R k).vertices.Disjoint (R k').vertices) ∧
      Set.range a₁ ⊆ Set.range a ∧ Set.range b₂ ⊆ Set.range b ∧
      Set.range a ⊆ Set.range a₁ ∪ Set.range a₂ ∧
      Set.range b ⊆ Set.range b₁ ∪ Set.range b₂ := by
  obtain ⟨ι, a, b, R, -, h2, h3, h4, h5, h6, hsp⟩ :=
    exists_pym_linking_core P₁ P₂ (fun i ↦ (hP₁ i).isPath) (fun j ↦ (hP₂ j).isPath)
      hd₁ hd₂
  exact ⟨ι, a, b, R, hsp A B hAB hP₁ hP₂, h2, h3, h4, h5, h6⟩

end VertexPymLinking

end Combinatorics.Network

/-! ### 3. Edge-Disjoint Rooted Linking on `DirectedMultigraph` -/

namespace DirectedMultigraph

section EdgePymLinking

variable {V : Type u} {E : Type v}

/-- A directed multigraph `G` is `r`-rooted if no edge of `G` has target `r`. -/
def IsRooted (G : DirectedMultigraph V E) (r : V) : Prop :=
  ∀ e : E, G.tgt e ≠ r

/-- Definitional unfolding of `DirectedMultigraph.IsRooted`. -/
theorem isRooted_def (G : DirectedMultigraph V E) (r : V) :
    G.IsRooted r = ∀ e : E, G.tgt e ≠ r := rfl

/-- Characterization of `DirectedMultigraph.IsRooted`. -/
@[simp, grind =]
theorem isRooted_iff {G : DirectedMultigraph V E} {r : V} :
    G.IsRooted r ↔ ∀ e : E, G.tgt e ≠ r := Iff.rfl

/-- The explicit arrow family induced by a directed multigraph `G`: arrows from `u` to `v` are
edges `e : E` with `G.src e = u` and `G.tgt e = v`. -/
abbrev ArrowHom (G : DirectedMultigraph V E) (u v : V) : Type v :=
  {e : E // G.src e = u ∧ G.tgt e = v}

/-- The list of multigraph edges traversed by a walk in `G.ArrowHom`. -/
def walkEdges {G : DirectedMultigraph V E} {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) : List E :=
  p.arrows.map fun a ↦ a.2.2.val

/-- Definitional unfolding of `DirectedMultigraph.walkEdges`. -/
theorem walkEdges_def {G : DirectedMultigraph V E} {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) :
    G.walkEdges p = p.arrows.map fun a ↦ a.2.2.val := rfl

/-- The edge list of a trivial walk is empty. -/
@[simp, grind =]
theorem walkEdges_nil (G : DirectedMultigraph V E) (s : V) :
    G.walkEdges (TauCeti.ArrowWalk.nil s) = [] := by
  simp [walkEdges_def]

/-- Appending an arrow to a walk appends its underlying edge to `walkEdges`. -/
@[simp, grind =]
theorem walkEdges_cons {G : DirectedMultigraph V E} {s t x : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) (e : G.ArrowHom t x) :
    G.walkEdges (p.cons e) = G.walkEdges p ++ [e.val] := by
  simp [walkEdges_def]

/-- Concatenating two walks concatenates their `walkEdges` lists. -/
@[simp, grind =]
theorem walkEdges_comp {G : DirectedMultigraph V E} {s t x : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) (q : TauCeti.ArrowWalk G.ArrowHom t x) :
    G.walkEdges (p.comp q) = G.walkEdges p ++ G.walkEdges q := by
  simp [walkEdges_def]

/-- Membership of a multigraph edge `e` in `G.walkEdges p`. -/
theorem mem_walkEdges_iff {G : DirectedMultigraph V E} {s t : V}
    {p : TauCeti.ArrowWalk G.ArrowHom s t} {e : E} :
    e ∈ G.walkEdges p ↔ ∃ (x y : V) (h : G.src e = x ∧ G.tgt e = y), ⟨x, y, ⟨e, h⟩⟩ ∈ p.arrows := by
  rw [walkEdges_def, List.mem_map]
  constructor
  · rintro ⟨⟨x, y, ⟨e', h'⟩⟩, ha, rfl⟩
    exact ⟨x, y, h', ha⟩
  · rintro ⟨x, y, h, ha⟩
    exact ⟨⟨x, y, ⟨e, h⟩⟩, ha, rfl⟩

/-- Two walks in `G.ArrowHom` have disjoint `walkEdges` lists iff their arrow lists are
disjoint. -/
theorem walkEdges_disjoint_iff_arrows_disjoint {G : DirectedMultigraph V E}
    {s₁ t₁ s₂ t₂ : V} {p : TauCeti.ArrowWalk G.ArrowHom s₁ t₁}
    {q : TauCeti.ArrowWalk G.ArrowHom s₂ t₂} :
    (G.walkEdges p).Disjoint (G.walkEdges q) ↔ p.arrows.Disjoint q.arrows := by
  constructor
  · intro hdisj ⟨x, y, ⟨e, h⟩⟩ hp hq
    exact hdisj (mem_walkEdges_iff.mpr ⟨x, y, h, hp⟩) (mem_walkEdges_iff.mpr ⟨x, y, h, hq⟩)
  · intro hdisj e hp hq
    obtain ⟨x₁, y₁, h₁, ha₁⟩ := mem_walkEdges_iff.mp hp
    obtain ⟨x₂, y₂, h₂, ha₂⟩ := mem_walkEdges_iff.mp hq
    have hx : x₁ = x₂ := h₁.1.symm.trans h₂.1
    have hy : y₁ = y₂ := h₁.2.symm.trans h₂.2
    subst hx hy
    exact hdisj ha₁ ha₂

private lemma walkEdges_nodup_of_isPath {G : DirectedMultigraph V E} {s t : V}
    {p : TauCeti.ArrowWalk G.ArrowHom s t} (hp : p.IsPath) :
    (G.walkEdges p).Nodup := by
  rw [walkEdges_def]
  refine List.Nodup.map ?_ hp.nodup_arrows
  rintro ⟨x₁, y₁, ⟨e₁, h₁⟩⟩ ⟨x₂, y₂, ⟨e₂, h₂⟩⟩ heq
  dsimp only at heq
  subst heq
  cases h₁.1.symm.trans h₂.1
  cases h₁.2.symm.trans h₂.2
  rfl

private lemma exists_src_eq_of_ne {G : DirectedMultigraph V E} {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) (hst : s ≠ t) :
    ∃ e ∈ G.walkEdges p, G.src e = s := by
  induction p with
  | nil => exact absurd rfl hst
  | @cons y z q e ih =>
    by_cases hsy : s = y
    · subst hsy
      exact ⟨e.val, by simp, e.property.1⟩
    · obtain ⟨e', he', hs'⟩ := ih hsy
      exact ⟨e', by simp [he'], hs'⟩

private lemma exists_tgt_eq_of_ne {G : DirectedMultigraph V E} {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) (hst : s ≠ t) :
    ∃ e ∈ G.walkEdges p, G.tgt e = t := by
  cases p with
  | nil => exact absurd rfl hst
  | cons q e => exact ⟨e.val, by simp, e.property.2⟩

private lemma eq_of_mem_walkEdges_src_of_isRooted {G : DirectedMultigraph V E} {r : V}
    (hr : G.IsRooted r) :
    ∀ {s t : V} (p : TauCeti.ArrowWalk G.ArrowHom s t) {e₁ e₂ : E},
      e₁ ∈ G.walkEdges p → e₂ ∈ G.walkEdges p → G.src e₁ = r → G.src e₂ = r → e₁ = e₂ := by
  intro s t p
  induction p with
  | nil => intro _ _ h1; simp at h1
  | @cons y z q e ih =>
    intro e₁ e₂ h1 h2 hs1 hs2
    have htgt_ne : ∀ {e' : E}, e' ∈ G.walkEdges q → G.src e.val ≠ r := fun {e'} he' ↦ by
      cases q with
      | nil => simp at he'
      | cons q' f => exact e.property.1.symm ▸ (f.property.2.symm ▸ hr f.val)
    rw [walkEdges_cons, List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
    · exact ih h1 h2 hs1 hs2
    · exact absurd hs2 (htgt_ne h1)
    · exact absurd hs1 (htgt_ne h2)
    · rfl

private lemma eq_of_mem_walkEdges_tgt_of_isPath {G : DirectedMultigraph V E} {s t : V}
    {p : TauCeti.ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e₁ e₂ : E}
    (h1 : e₁ ∈ G.walkEdges p) (h2 : e₂ ∈ G.walkEdges p)
    (ht1 : G.tgt e₁ = t) (ht2 : G.tgt e₂ = t) : e₁ = e₂ := by
  cases p with
  | nil => simp at h1
  | @cons y _ q e =>
    have hnot_mem : ∀ {e' : E}, e' ∈ G.walkEdges q → G.tgt e' ≠ t := by
      intro e' he' hte'
      obtain ⟨x, z, h, ha⟩ := mem_walkEdges_iff.mp he'
      have hz : z = t := h.2.symm.trans hte'
      subst z
      have ht_mem : t ∈ TauCeti.ArrowWalk.vertices (Q := G.ArrowHom) q := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ha, rfl⟩)
      exact hp.target_notMem_vertices_of_cons ht_mem
    rw [walkEdges_cons, List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
    · exact absurd ht1 (hnot_mem h1)
    · exact absurd ht1 (hnot_mem h1)
    · exact absurd ht2 (hnot_mem h2)
    · rfl

private lemma walkEdges_eq_singleton_of_direct {G : DirectedMultigraph V E} {r v : V}
    {p : TauCeti.ArrowWalk G.ArrowHom r v} (hp : p.IsPath) {e : E}
    (he : e ∈ G.walkEdges p) (hs : G.src e = r) (ht : G.tgt e = v) :
    G.walkEdges p = [e] := by
  obtain ⟨x, y, h, ha⟩ := mem_walkEdges_iff.mp he
  have hxr : x = r := h.1.symm.trans hs
  have hyv : y = v := h.2.symm.trans ht
  subst hxr hyv
  rw [hp.eq_cons_of_mem_arrows ha]
  simp

private lemma eq_of_mem_walkEdges_of_direct {G : DirectedMultigraph V E} {r v : V}
    {p : TauCeti.ArrowWalk G.ArrowHom r v} (hp : p.IsPath)
    (hdir : ∃ e ∈ G.walkEdges p, G.src e = r ∧ G.tgt e = v)
    {e₁ e₂ : E} (h1 : e₁ ∈ G.walkEdges p) (h2 : e₂ ∈ G.walkEdges p) :
    e₁ = e₂ ∧ G.src e₁ = r ∧ G.tgt e₁ = v := by
  obtain ⟨ed, hed, hs, ht⟩ := hdir
  have hsingle := walkEdges_eq_singleton_of_direct hp hed hs ht
  rw [hsingle, List.mem_singleton] at h1 h2
  subst h1 h2
  exact ⟨rfl, hs, ht⟩

private abbrev LineHom (G : DirectedMultigraph V E) (S : E → Prop)
    (e₁ e₂ : {e : E // S e}) : Type 0 :=
  PLift (G.tgt e₁.val = G.src e₂.val)

private lemma exists_lineWalk_of_arrowWalk {G : DirectedMultigraph V E} {S : E → Prop}
    {s t : V} (p : TauCeti.ArrowWalk G.ArrowHom s t) (hlen : 0 < p.length)
    (hpS : ∀ e ∈ G.walkEdges p, S e) :
    ∃ (e₀ eₘ : {e : E // S e}) (q : TauCeti.ArrowWalk (LineHom G S) e₀ eₘ),
      G.src e₀.val = s ∧ G.tgt eₘ.val = t ∧ q.vertices.map Subtype.val = G.walkEdges p := by
  induction p with
  | nil => simp at hlen
  | @cons y z q e ih =>
    have heS : S e.val := hpS e.val (by simp)
    let e' : {e : E // S e} := ⟨e.val, heS⟩
    cases q with
    | nil =>
      refine ⟨e', e', TauCeti.ArrowWalk.nil e', e.property.1, e.property.2, ?_⟩
      simp [e']
    | @cons w _ q' f =>
      let qf : TauCeti.ArrowWalk G.ArrowHom s y := @Quiver.Path.cons V ⟨G.ArrowHom⟩ s w y q' f
      have hqS : ∀ a ∈ G.walkEdges qf, S a := fun a ha ↦ by
        apply hpS a
        change a ∈ G.walkEdges (TauCeti.ArrowWalk.cons qf e)
        simp [ha]
      have hq_len : 0 < qf.length := by simp [qf]
      obtain ⟨e₀, eₘ, lq, hs₀, htₘ, hverts⟩ := ih hq_len hqS
      refine ⟨e₀, e', lq.cons ⟨htₘ.trans e.property.1.symm⟩, hs₀, e.property.2, ?_⟩
      change (TauCeti.ArrowWalk.cons lq _).vertices.map Subtype.val =
        G.walkEdges (TauCeti.ArrowWalk.cons qf e)
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.map_append, hverts]
      simp [qf, walkEdges_cons, e']

private noncomputable def liftLineWalk {G : DirectedMultigraph V E} {S : E → Prop} :
    ∀ {e₀ eₘ : {e : E // S e}}, TauCeti.ArrowWalk (LineHom G S) e₀ eₘ →
      TauCeti.ArrowWalk G.ArrowHom (G.src e₀.val) (G.tgt eₘ.val)
  | e₀, _, .nil _ => (TauCeti.ArrowWalk.nil (G.src e₀.val)).cons ⟨e₀.val, rfl, rfl⟩
  | _, eₘ, .cons q h => (liftLineWalk q).cons ⟨eₘ.val, h.down.symm, rfl⟩

private lemma walkEdges_liftLineWalk {G : DirectedMultigraph V E} {S : E → Prop}
    {e₀ eₘ : {e : E // S e}} (q : TauCeti.ArrowWalk (LineHom G S) e₀ eₘ) :
    G.walkEdges (liftLineWalk q) = q.vertices.map Subtype.val := by
  induction q with
  | nil => simp [liftLineWalk]
  | @cons y eₘ q h ih =>
    simp only [liftLineWalk, walkEdges_cons, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.map_append]
    rfl

private def castWalkEndpoints {G : DirectedMultigraph V E} {s₁ s₂ t₁ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (p : TauCeti.ArrowWalk G.ArrowHom s₁ t₁) :
    TauCeti.ArrowWalk G.ArrowHom s₂ t₂ :=
  hs ▸ ht ▸ p

@[simp]
private lemma walkEdges_castWalkEndpoints {G : DirectedMultigraph V E} {s₁ s₂ t₁ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (p : TauCeti.ArrowWalk G.ArrowHom s₁ t₁) :
    G.walkEdges (castWalkEndpoints hs ht p) = G.walkEdges p := by
  cases hs; cases ht; rfl

private lemma exists_lineSetPath_of_nonDirect {G : DirectedMultigraph V E} {r v : V}
    (hvr : v ≠ r) (hr : G.IsRooted r) {p : TauCeti.ArrowWalk G.ArrowHom r v} (hp : p.IsPath)
    (hndir : ¬ ∃ e ∈ G.walkEdges p, G.src e = r ∧ G.tgt e = v) :
    let S (e : E) : Prop := ¬ (G.src e = r ∧ G.tgt e = v)
    let V' := {e : E // S e}
    let A : Set V' := {e | G.src e.val = r}
    let B : Set V' := {e | G.tgt e.val = v}
    ∃ (a b : V') (q : TauCeti.ArrowWalk (LineHom G S) a b),
      q.IsSetPath A B ∧ q.vertices.map Subtype.val = G.walkEdges p := by
  intro S V' A B
  have hlen : 0 < p.length := by
    by_contra h0
    exact hvr.symm (@Quiver.Path.eq_of_length_zero V ⟨G.ArrowHom⟩ r v p
      (Nat.eq_zero_of_not_pos h0))
  have hpS : ∀ e ∈ G.walkEdges p, S e := fun e he ⟨hs, ht⟩ ↦ hndir ⟨e, he, hs, ht⟩
  obtain ⟨e₀, eₘ, q, hs₀, htₘ, hverts⟩ := exists_lineWalk_of_arrowWalk p hlen hpS
  have hq_path : q.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def]
    refine List.Nodup.of_map Subtype.val ?_
    rw [hverts]
    exact walkEdges_nodup_of_isPath hp
  refine ⟨e₀, eₘ, q, ⟨hq_path, hs₀, htₘ, fun e he he₀ heₘ ↦ ?_⟩, hverts⟩
  constructor
  · intro heA
    have he_mem : e.val ∈ G.walkEdges p := hverts ▸ List.mem_map_of_mem he
    have he₀_mem : e₀.val ∈ G.walkEdges p :=
      hverts ▸ List.mem_map_of_mem (@Quiver.Path.start_mem_vertices V' ⟨LineHom G S⟩ e₀ eₘ q)
    exact he₀ (Subtype.ext (eq_of_mem_walkEdges_src_of_isRooted hr p he_mem he₀_mem heA hs₀))
  · intro heB
    have he_mem : e.val ∈ G.walkEdges p := hverts ▸ List.mem_map_of_mem he
    have heₘ_mem : eₘ.val ∈ G.walkEdges p :=
      hverts ▸ List.mem_map_of_mem (@Quiver.Path.end_mem_vertices V' ⟨LineHom G S⟩ e₀ eₘ q)
    exact heₘ (Subtype.ext (eq_of_mem_walkEdges_tgt_of_isPath hp he_mem heₘ_mem heB htₘ))

private lemma exists_trimmed_walk_of_lineSetPath {G : DirectedMultigraph V E} {r v : V}
    (hvr : v ≠ r) {S : E → Prop} {A B : Set {e : E // S e}} (hAB : Disjoint A B)
    (hA : ∀ e : {e : E // S e}, e ∈ A ↔ G.src e.val = r)
    (hB : ∀ e : {e : E // S e}, e ∈ B ↔ G.tgt e.val = v)
    {a b : {e : E // S e}} (q : TauCeti.ArrowWalk (LineHom G S) a b) (hq : q.IsSetPath A B) :
    ∃ w : TauCeti.ArrowWalk G.ArrowHom r v,
      w.IsPath ∧ G.walkEdges w ⊆ q.vertices.map Subtype.val ∧
      a.val ∈ G.walkEdges w ∧ b.val ∈ G.walkEdges w := by
  let w₀ : TauCeti.ArrowWalk G.ArrowHom r v :=
    castWalkEndpoints ((hA a).mp hq.start_mem) ((hB b).mp hq.end_mem) (liftLineWalk q)
  obtain ⟨w, hw_path, hw_sub⟩ := w₀.exists_isPath_arrows_subset
  have hw_edges_sub : G.walkEdges w ⊆ q.vertices.map Subtype.val := by
    intro e he
    obtain ⟨x, y, h, ha⟩ := mem_walkEdges_iff.mp he
    have he₀ : e ∈ G.walkEdges w₀ := mem_walkEdges_iff.mpr ⟨x, y, h, hw_sub ha⟩
    rwa [walkEdges_castWalkEndpoints, walkEdges_liftLineWalk] at he₀
  refine ⟨w, hw_path, hw_edges_sub, ?_, ?_⟩
  · obtain ⟨e, he, hes⟩ := exists_src_eq_of_ne w hvr.symm
    obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp (hw_edges_sub he)
    have h_eq : e' = a :=
      hq.eq_start_of_mem_left hAB he'_mem ((hA e').mpr (by rw [he'_eq, hes]))
    rwa [← he'_eq, h_eq] at he
  · obtain ⟨e, he, het⟩ := exists_tgt_eq_of_ne w hvr.symm
    obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp (hw_edges_sub he)
    have h_eq : e' = b :=
      hq.eq_end_of_mem_right hAB he'_mem ((hB e').mpr (by rw [he'_eq, het]))
    rwa [← he'_eq, h_eq] at he

/-- **Pym's Linking Theorem (1969), edge-disjoint rooted form**: for any `r`-rooted
`DirectedMultigraph V E` and distinct target `v ≠ r`, given two families `P₁`, `P₂` of pairwise
edge-disjoint simple `r`–`v` paths, there exists a family `R` of pairwise edge-disjoint simple
`r`–`v` paths covering every `src = r` edge traversed by `P₁` and every `tgt = v` edge traversed by
`P₂`, using only `src = r` and `tgt = v` edges from `P₁` and `P₂`. -/
theorem exists_edgeDisjoint_pym_linking {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hvr : v ≠ r) (hr : G.IsRooted r)
    {ι₁ ι₂ : Type w}
    (P₁ : ι₁ → TauCeti.ArrowWalk G.ArrowHom r v)
    (P₂ : ι₂ → TauCeti.ArrowWalk G.ArrowHom r v)
    (hP₁ : ∀ i, (P₁ i).IsPath) (hP₂ : ∀ j, (P₂ j).IsPath)
    (hd₁ : Pairwise fun i i' ↦ (P₁ i).arrows.Disjoint (P₁ i').arrows)
    (hd₂ : Pairwise fun j j' ↦ (P₂ j).arrows.Disjoint (P₂ j').arrows) :
    ∃ (ι : Type w) (R : ι → TauCeti.ArrowWalk G.ArrowHom r v),
      (∀ k, (R k).IsPath) ∧
      Pairwise (fun k k' ↦ (R k).arrows.Disjoint (R k').arrows) ∧
      (∀ i (e : E), e ∈ G.walkEdges (P₁ i) → G.src e = r → ∃ k, e ∈ G.walkEdges (R k)) ∧
      (∀ j (e : E), e ∈ G.walkEdges (P₂ j) → G.tgt e = v → ∃ k, e ∈ G.walkEdges (R k)) ∧
      (∀ k (e : E), e ∈ G.walkEdges (R k) → G.src e = r →
        (∃ i, e ∈ G.walkEdges (P₁ i)) ∨ (∃ j, e ∈ G.walkEdges (P₂ j))) ∧
      (∀ k (e : E), e ∈ G.walkEdges (R k) → G.tgt e = v →
        (∃ i, e ∈ G.walkEdges (P₁ i)) ∨ (∃ j, e ∈ G.walkEdges (P₂ j))) := by
  classical
  let IsDir (p : TauCeti.ArrowWalk G.ArrowHom r v) : Prop :=
    ∃ e ∈ G.walkEdges p, G.src e = r ∧ G.tgt e = v
  let S (e : E) : Prop := ¬ (G.src e = r ∧ G.tgt e = v)
  let V' := {e : E // S e}
  let A : Set V' := {e | G.src e.val = r}
  let B : Set V' := {e | G.tgt e.val = v}
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun e heA heB ↦ e.property ⟨heA, heB⟩
  let ι₁' : Type w := {i : ι₁ // ¬ IsDir (P₁ i)}
  let ι₂' : Type w := {j : ι₂ // ¬ IsDir (P₂ j)}
  have hline₁ : ∀ i : ι₁', ∃ (a b : V') (q : TauCeti.ArrowWalk (LineHom G S) a b),
      q.IsSetPath A B ∧ q.vertices.map Subtype.val = G.walkEdges (P₁ i.val) :=
    fun i ↦ exists_lineSetPath_of_nonDirect hvr hr (hP₁ i.val) i.property
  have hline₂ : ∀ j : ι₂', ∃ (a b : V') (q : TauCeti.ArrowWalk (LineHom G S) a b),
      q.IsSetPath A B ∧ q.vertices.map Subtype.val = G.walkEdges (P₂ j.val) :=
    fun j ↦ exists_lineSetPath_of_nonDirect hvr hr (hP₂ j.val) j.property
  let a₁L (i : ι₁') : V' := (hline₁ i).choose
  let b₁L (i : ι₁') : V' := (hline₁ i).choose_spec.choose
  let P₁L (i : ι₁') : TauCeti.ArrowWalk (LineHom G S) (a₁L i) (b₁L i) :=
    (hline₁ i).choose_spec.choose_spec.choose
  have hP₁L : ∀ i, (P₁L i).IsSetPath A B :=
    fun i ↦ (hline₁ i).choose_spec.choose_spec.choose_spec.1
  have hvP₁L : ∀ i, (P₁L i).vertices.map Subtype.val = G.walkEdges (P₁ i.val) :=
    fun i ↦ (hline₁ i).choose_spec.choose_spec.choose_spec.2
  let a₂L (j : ι₂') : V' := (hline₂ j).choose
  let b₂L (j : ι₂') : V' := (hline₂ j).choose_spec.choose
  let P₂L (j : ι₂') : TauCeti.ArrowWalk (LineHom G S) (a₂L j) (b₂L j) :=
    (hline₂ j).choose_spec.choose_spec.choose
  have hP₂L : ∀ j, (P₂L j).IsSetPath A B :=
    fun j ↦ (hline₂ j).choose_spec.choose_spec.choose_spec.1
  have hvP₂L : ∀ j, (P₂L j).vertices.map Subtype.val = G.walkEdges (P₂ j.val) :=
    fun j ↦ (hline₂ j).choose_spec.choose_spec.choose_spec.2
  have hd₁L : Pairwise fun i i' ↦ (P₁L i).vertices.Disjoint (P₁L i').vertices := by
    intro i i' hii' e he₁ he₂
    have hdisj := walkEdges_disjoint_iff_arrows_disjoint.mpr
      (hd₁ (fun h ↦ hii' (Subtype.ext h)))
    exact hdisj (hvP₁L i ▸ List.mem_map_of_mem he₁) (hvP₁L i' ▸ List.mem_map_of_mem he₂)
  have hd₂L : Pairwise fun j j' ↦ (P₂L j).vertices.Disjoint (P₂L j').vertices := by
    intro j j' hjj' e he₁ he₂
    have hdisj := walkEdges_disjoint_iff_arrows_disjoint.mpr
      (hd₂ (fun h ↦ hjj' (Subtype.ext h)))
    exact hdisj (hvP₂L j ▸ List.mem_map_of_mem he₁) (hvP₂L j' ▸ List.mem_map_of_mem he₂)
  obtain ⟨ιL, aL, bL, RL, hRL_set, hRL_disj, ha₁L, hb₂L, haL_sub, hbL_sub⟩ :=
    Combinatorics.Network.exists_pym_linking hAB P₁L P₂L hP₁L hP₂L hd₁L hd₂L
  have htrim : ∀ k : ιL, ∃ w : TauCeti.ArrowWalk G.ArrowHom r v,
      w.IsPath ∧ G.walkEdges w ⊆ (RL k).vertices.map Subtype.val ∧
      (aL k).val ∈ G.walkEdges w ∧ (bL k).val ∈ G.walkEdges w := fun k ↦
    exists_trimmed_walk_of_lineSetPath hvr hAB (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (RL k)
      (hRL_set k)
  let RL_G (k : ιL) : TauCeti.ArrowWalk G.ArrowHom r v := (htrim k).choose
  have hRL_G_spec (k : ιL) := (htrim k).choose_spec
  let ιDir₁ : Type w := {i : ι₁ // IsDir (P₁ i)}
  let ιDir₂ : Type w :=
    {j : ι₂ // IsDir (P₂ j) ∧ ∀ i : ι₁, ¬ ∃ e : E, e ∈ G.walkEdges (P₁ i) ∧ e ∈ G.walkEdges (P₂ j)}
  let ι : Type w := (ιDir₁ ⊕ ιDir₂) ⊕ ιL
  let R : ι → TauCeti.ArrowWalk G.ArrowHom r v
    | .inl (.inl i) => P₁ i.val
    | .inl (.inr j) => P₂ j.val
    | .inr k => RL_G k
  have hdir_not_mem_S : ∀ {k₁ : ιDir₁ ⊕ ιDir₂} {k₂ : ιL} {e : E},
      e ∈ G.walkEdges (R (.inl k₁)) → e ∈ G.walkEdges (R (.inr k₂)) → False := by
    intro k₁ k₂ e he₁ he₂
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp ((hRL_G_spec k₂).2.1 he₂)
    cases k₁ with
    | inl i => exact e'.property (eq_of_mem_walkEdges_of_direct (hP₁ i.val) i.property he₁ he₁).2
    | inr j => exact e'.property (eq_of_mem_walkEdges_of_direct (hP₂ j.val) j.property.1 he₁ he₁).2
  refine ⟨ι, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rcases s with (⟨i, _⟩ | ⟨j, _⟩) | k
    · exact hP₁ i
    · exact hP₂ j
    · exact (hRL_G_spec k).1
  · intro s s' hne
    rw [← walkEdges_disjoint_iff_arrows_disjoint]
    intro e hes hes'
    rcases s with (i | j) | k <;> rcases s' with (i' | j') | k'
    · exact walkEdges_disjoint_iff_arrows_disjoint.mpr
        (hd₁ (fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)))) hes hes'
    · exact j'.property.2 i.val ⟨e, hes, hes'⟩
    · exact hdir_not_mem_S (k₁ := .inl i) (k₂ := k') hes hes'
    · exact j.property.2 i'.val ⟨e, hes', hes⟩
    · exact walkEdges_disjoint_iff_arrows_disjoint.mpr
        (hd₂ (fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)))) hes hes'
    · exact hdir_not_mem_S (k₁ := .inr j) (k₂ := k') hes hes'
    · exact hdir_not_mem_S (k₁ := .inl i') (k₂ := k) hes' hes
    · exact hdir_not_mem_S (k₁ := .inr j') (k₂ := k) hes' hes
    · have hk : k ≠ k' := fun h ↦ hne (congrArg Sum.inr h)
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp ((hRL_G_spec k).2.1 hes)
      obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp ((hRL_G_spec k').2.1 hes')
      exact hRL_disj hk he₁ (Subtype.ext heq ▸ he₂)
  · intro i e he hsr
    by_cases hdir : IsDir (P₁ i)
    · exact ⟨.inl (.inl ⟨i, hdir⟩), he⟩
    · let i' : ι₁' := ⟨i, hdir⟩
      have he_mem_walk : (a₁L i').val ∈ G.walkEdges (P₁ i) := hvP₁L i' ▸ List.mem_map_of_mem
        (@Quiver.Path.start_mem_vertices V' ⟨LineHom G S⟩ _ _ (P₁L i'))
      have he_eq : e = (a₁L i').val :=
        eq_of_mem_walkEdges_src_of_isRooted hr (P₁ i) he he_mem_walk hsr (hP₁L i').start_mem
      obtain ⟨k, hk⟩ := ha₁L ⟨i', rfl⟩
      exact ⟨.inr k, (he_eq.trans (congrArg Subtype.val hk.symm)) ▸ (hRL_G_spec k).2.2.1⟩
  · intro j e he htv
    by_cases hdir : IsDir (P₂ j)
    · by_cases hex : ∃ i : ι₁, ∃ e₀ : E, e₀ ∈ G.walkEdges (P₁ i) ∧ e₀ ∈ G.walkEdges (P₂ j)
      · obtain ⟨i, e₀, he₀₁, he₀₂⟩ := hex
        obtain ⟨rfl, hs, ht⟩ := eq_of_mem_walkEdges_of_direct (hP₂ j) hdir he he₀₂
        exact ⟨.inl (.inl ⟨i, ⟨e, he₀₁, hs, ht⟩⟩), he₀₁⟩
      · exact ⟨.inl (.inr ⟨j, hdir, not_exists.mp hex⟩), he⟩
    · let j' : ι₂' := ⟨j, hdir⟩
      have he_mem_walk : (b₂L j').val ∈ G.walkEdges (P₂ j) := hvP₂L j' ▸ List.mem_map_of_mem
        (@Quiver.Path.end_mem_vertices V' ⟨LineHom G S⟩ _ _ (P₂L j'))
      have he_eq : e = (b₂L j').val :=
        eq_of_mem_walkEdges_tgt_of_isPath (hP₂ j) he he_mem_walk htv (hP₂L j').end_mem
      obtain ⟨k, hk⟩ := hb₂L ⟨j', rfl⟩
      exact ⟨.inr k, (he_eq.trans (congrArg Subtype.val hk.symm)) ▸ (hRL_G_spec k).2.2.2⟩
  · intro s e he hsr
    rcases s with (⟨i, _⟩ | ⟨j, _⟩) | k
    · exact Or.inl ⟨i, he⟩
    · exact Or.inr ⟨j, he⟩
    · obtain ⟨e', he'_mem, rfl⟩ := List.mem_map.mp ((hRL_G_spec k).2.1 he)
      have he'_eq : e' = aL k := (hRL_set k).eq_start_of_mem_left hAB he'_mem hsr
      rcases haL_sub ⟨k, rfl⟩ with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · refine Or.inl ⟨i'.val, hvP₁L i' ▸ List.mem_map_of_mem ?_⟩
        rw [he'_eq, ← hi']
        exact @Quiver.Path.start_mem_vertices V' ⟨LineHom G S⟩ _ _ (P₁L i')
      · refine Or.inr ⟨j'.val, hvP₂L j' ▸ List.mem_map_of_mem ?_⟩
        rw [he'_eq, ← hj']
        exact @Quiver.Path.start_mem_vertices V' ⟨LineHom G S⟩ _ _ (P₂L j')
  · intro s e he htv
    rcases s with (⟨i, _⟩ | ⟨j, _⟩) | k
    · exact Or.inl ⟨i, he⟩
    · exact Or.inr ⟨j, he⟩
    · obtain ⟨e', he'_mem, rfl⟩ := List.mem_map.mp ((hRL_G_spec k).2.1 he)
      have he'_eq : e' = bL k := (hRL_set k).eq_end_of_mem_right hAB he'_mem htv
      rcases hbL_sub ⟨k, rfl⟩ with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · refine Or.inl ⟨i'.val, hvP₁L i' ▸ List.mem_map_of_mem ?_⟩
        rw [he'_eq, ← hi']
        exact @Quiver.Path.end_mem_vertices V' ⟨LineHom G S⟩ _ _ (P₁L i')
      · refine Or.inr ⟨j'.val, hvP₂L j' ▸ List.mem_map_of_mem ?_⟩
        rw [he'_eq, ← hj']
        exact @Quiver.Path.end_mem_vertices V' ⟨LineHom G S⟩ _ _ (P₂L j')

end EdgePymLinking

end DirectedMultigraph

/-! ### 4. Concrete Non-Vacuity, Separation, and Sharpness Witnesses -/

namespace Combinatorics.Network

open TauCeti

section Witnesses

/-- Arrow family on `ℕ ⊕ ℕ` connecting `.inl m` to `.inr n` whenever `n = m + 1` or
`m = n + 1`. -/
abbrev NatShiftHom (u v : ℕ ⊕ ℕ) : Type :=
  PLift (∃ m n : ℕ, u = Sum.inl m ∧ v = Sum.inr n ∧ (n = m + 1 ∨ m = n + 1))

/-- Infinite `ℕ`-shift witness: applying `exists_pym_linking` to the shifted matchings
`i ↦ i + 1` (`P₁`) and `j + 1 ↦ j` (`P₂`) on `ℕ ⊕ ℕ` produces a pairwise vertex-disjoint linking
whose endpoint correspondences yield a bijection `e : ℕ ≃ ℕ` with an arrow from `.inl n` to
`.inr (e n)` for every `n : ℕ`. -/
theorem exists_bijection_nat_shift_pym_linking :
    ∃ (e : ℕ ≃ ℕ),
      ∀ n : ℕ, Nonempty (ArrowWalk NatShiftHom (Sum.inl n) (Sum.inr (e n))) := by
  let A : Set (ℕ ⊕ ℕ) := Set.range Sum.inl
  let B : Set (ℕ ⊕ ℕ) := Set.range Sum.inr
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
    cases h1.trans h2.symm
  let P₁ : ∀ i : ℕ, ArrowWalk NatShiftHom (.inl i) (.inr (i + 1)) :=
    fun i ↦ (ArrowWalk.nil (Q := NatShiftHom) (.inl i)).cons ⟨⟨i, i + 1, rfl, rfl, Or.inl rfl⟩⟩
  let P₂ : ∀ j : ℕ, ArrowWalk NatShiftHom (.inl (j + 1)) (.inr j) :=
    fun j ↦ (ArrowWalk.nil (Q := NatShiftHom) (.inl (j + 1))).cons
      ⟨⟨j + 1, j, rfl, rfl, Or.inr rfl⟩⟩
  have hP₁ : ∀ i, (P₁ i).IsSetPath A B := fun i ↦
    ArrowWalk.isSetPath_cons_nil _ ⟨i, rfl⟩ ⟨i + 1, rfl⟩ (by simp)
  have hP₂ : ∀ j, (P₂ j).IsSetPath A B := fun j ↦
    ArrowWalk.isSetPath_cons_nil _ ⟨j + 1, rfl⟩ ⟨j, rfl⟩ (by simp)
  have hd₁ : Pairwise fun i i' ↦ (P₁ i).vertices.Disjoint (P₁ i').vertices := by
    intro i i' hii' v hv hv'
    simp only [P₁, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp_all
  have hd₂ : Pairwise fun j j' ↦ (P₂ j).vertices.Disjoint (P₂ j').vertices := by
    intro j j' hjj' v hv hv'
    simp only [P₂, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp_all
  obtain ⟨ι, a, b, R, -, hdisj, ha₁, hb₂, ha_sub, hb_sub⟩ :=
    exists_pym_linking hAB P₁ P₂ hP₁ hP₂ hd₁ hd₂
  have ha_inj : Function.Injective a := fun k k' hk ↦ by
    by_contra hne
    let l : List (ℕ ⊕ ℕ) := (R k').vertices
    have hmem' : a k' ∈ l := @Quiver.Path.start_mem_vertices _ ⟨NatShiftHom⟩ _ _ (R k')
    rw [← hk] at hmem'
    exact hdisj hne (@Quiver.Path.start_mem_vertices _ ⟨NatShiftHom⟩ _ _ (R k)) hmem'
  have hb_inj : Function.Injective b := fun k k' hk ↦ by
    by_contra hne
    let l : List (ℕ ⊕ ℕ) := (R k').vertices
    have hmem' : b k' ∈ l := @Quiver.Path.end_mem_vertices _ ⟨NatShiftHom⟩ _ _ (R k')
    rw [← hk] at hmem'
    exact hdisj hne (@Quiver.Path.end_mem_vertices _ ⟨NatShiftHom⟩ _ _ (R k)) hmem'
  have ha_surj : ∀ n : ℕ, ∃ k : ι, a k = .inl n := fun n ↦ ha₁ ⟨n, rfl⟩
  have hb_surj : ∀ m : ℕ, ∃ k : ι, b k = .inr m := fun m ↦ hb₂ ⟨m, rfl⟩
  have ha_inl : ∀ k : ι, ∃ n : ℕ, a k = .inl n := fun k ↦ by
    rcases ha_sub ⟨k, rfl⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨i, hi.symm⟩
    · exact ⟨j + 1, hj.symm⟩
  have hb_inr : ∀ k : ι, ∃ m : ℕ, b k = .inr m := fun k ↦ by
    rcases hb_sub ⟨k, rfl⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨i + 1, hi.symm⟩
    · exact ⟨j, hj.symm⟩
  classical
  let fa (k : ι) : ℕ := (ha_inl k).choose
  let ga (n : ℕ) : ι := (ha_surj n).choose
  let fb (k : ι) : ℕ := (hb_inr k).choose
  let gb (m : ℕ) : ι := (hb_surj m).choose
  let ea : ι ≃ ℕ :=
    { toFun := fa
      invFun := ga
      left_inv := fun k ↦ ha_inj ((ha_surj (fa k)).choose_spec.trans (ha_inl k).choose_spec.symm)
      right_inv := fun n ↦ Sum.inl.inj ((ha_inl (ga n)).choose_spec.symm.trans
        (ha_surj n).choose_spec) }
  let eb : ι ≃ ℕ :=
    { toFun := fb
      invFun := gb
      left_inv := fun k ↦ hb_inj ((hb_surj (fb k)).choose_spec.trans (hb_inr k).choose_spec.symm)
      right_inv := fun m ↦ Sum.inr.inj ((hb_inr (gb m)).choose_spec.symm.trans
        (hb_surj m).choose_spec) }
  refine ⟨ea.symm.trans eb, fun n ↦ ?_⟩
  let k := ga n
  have hka : a k = .inl n := (ha_surj n).choose_spec
  have hkb : b k = .inr ((ea.symm.trans eb) n) := by
    change b k = .inr (fb (ga n))
    exact (hb_inr (ga n)).choose_spec
  have hw : Nonempty (ArrowWalk NatShiftHom (a k) (b k)) := ⟨R k⟩
  rwa [hka, hkb] at hw

/-- Four-vertex arrow family with two disjoint arcs `0 → 2` and `1 → 3`. -/
abbrev SeparationFourHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3))

/-- Separation witness: when `P₂` has an extra terminal vertex `3` unreachable from
`Set.range a₁`, `exists_pym_linking` produces a valid linking with
`Set.range a₁ ⊂ Set.range a`, and in fact every valid linking on this instance satisfies
`Set.range a₁ ⊂ Set.range a`. -/
theorem exists_range_ssubset_pym_linking :
    let A : Set (Fin 4) := {0, 1}
    let B : Set (Fin 4) := {2, 3}
    let P₁ : Fin 1 → ArrowWalk SeparationFourHom 0 2 :=
      fun _ ↦ (ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩
    let P₂ : Fin 1 → ArrowWalk SeparationFourHom 1 3 :=
      fun _ ↦ (ArrowWalk.nil 1).cons ⟨Or.inr ⟨rfl, rfl⟩⟩
    Disjoint A B ∧
      (∀ i, (P₁ i).IsSetPath A B) ∧ (∀ j, (P₂ j).IsSetPath A B) ∧
      (Pairwise fun i i' ↦ (P₁ i).vertices.Disjoint (P₁ i').vertices) ∧
      (Pairwise fun j j' ↦ (P₂ j).vertices.Disjoint (P₂ j').vertices) ∧
      (∃ (ι : Type) (a b : ι → Fin 4) (R : ∀ k, ArrowWalk SeparationFourHom (a k) (b k)),
        (∀ k, (R k).IsSetPath A B) ∧
        Pairwise (fun k k' ↦ (R k).vertices.Disjoint (R k').vertices) ∧
        Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ⊂ Set.range a ∧
        Set.range (fun _ : Fin 1 ↦ (3 : Fin 4)) ⊆ Set.range b) ∧
      (∀ (ι : Type) (a b : ι → Fin 4) (R : ∀ k, ArrowWalk SeparationFourHom (a k) (b k)),
        (∀ k, (R k).IsSetPath A B) →
        Pairwise (fun k k' ↦ (R k).vertices.Disjoint (R k').vertices) →
        Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ⊆ Set.range a →
        Set.range (fun _ : Fin 1 ↦ (3 : Fin 4)) ⊆ Set.range b →
        Set.range a ⊆ Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ∪
          Set.range (fun _ : Fin 1 ↦ (1 : Fin 4)) →
        Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ⊂ Set.range a) := by
  intro A B P₁ P₂
  have hAB : Disjoint A B :=
    Set.disjoint_left.mpr fun x hxA hxB ↦ by fin_cases x <;> simp_all [A, B]
  have hP₁ : ∀ i, (P₁ i).IsSetPath A B := fun i ↦
    ArrowWalk.isSetPath_cons_nil _ (by simp [A]) (by simp [B]) (by decide)
  have hP₂ : ∀ j, (P₂ j).IsSetPath A B := fun j ↦
    ArrowWalk.isSetPath_cons_nil _ (by simp [A]) (by simp [B]) (by decide)
  have hd₁ : Pairwise fun i i' ↦ (P₁ i).vertices.Disjoint (P₁ i').vertices :=
    fun i i' h ↦ absurd (Subsingleton.elim i i') h
  have hd₂ : Pairwise fun j j' ↦ (P₂ j).vertices.Disjoint (P₂ j').vertices :=
    fun j j' h ↦ absurd (Subsingleton.elim j j') h
  have hno03 : IsEmpty (ArrowWalk SeparationFourHom 0 3) := ⟨fun p ↦ by
    have hmem : ∀ {s t : Fin 4} (q : ArrowWalk SeparationFourHom s t),
        s = 0 → t = 2 ∨ t = 0 := by
      intro s t q hs
      induction q with
      | nil => exact Or.inr hs
      | @cons y z q' e ih =>
        rcases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact absurd ih (by decide)
    rcases hmem p rfl with h | h <;> exact absurd h (by decide)⟩
  have hstrict : ∀ (ι : Type) (a b : ι → Fin 4) (R : ∀ k, ArrowWalk SeparationFourHom (a k) (b k)),
      (∀ k, (R k).IsSetPath A B) →
      Pairwise (fun k k' ↦ (R k).vertices.Disjoint (R k').vertices) →
      Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ⊆ Set.range a →
      Set.range (fun _ : Fin 1 ↦ (3 : Fin 4)) ⊆ Set.range b →
      Set.range a ⊆ Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ∪
        Set.range (fun _ : Fin 1 ↦ (1 : Fin 4)) →
      Set.range (fun _ : Fin 1 ↦ (0 : Fin 4)) ⊂ Set.range a := by
    intro ι a b R _ _ ha₁ hb₂ ha_sub
    refine ⟨ha₁, fun hsub ↦ ?_⟩
    obtain ⟨k₃, hk₃⟩ := hb₂ ⟨0, rfl⟩
    rcases ha_sub ⟨k₃, rfl⟩ with ⟨_, h0⟩ | ⟨_, h1⟩
    · have hw : Nonempty (ArrowWalk SeparationFourHom (a k₃) (b k₃)) := ⟨R k₃⟩
      rw [h0.symm, hk₃] at hw
      exact hno03.false hw.some
    · obtain ⟨_, h0⟩ := hsub ⟨k₃, rfl⟩
      dsimp only at h1 h0
      exact absurd (h1.trans h0.symm) (by decide)
  obtain ⟨ι, a, b, R, hR, hdisj, ha₁, hb₂, ha_sub, -⟩ :=
    exists_pym_linking hAB P₁ P₂ hP₁ hP₂ hd₁ hd₂
  exact ⟨hAB, hP₁, hP₂, hd₁, hd₂,
    ⟨ι, a, b, R, hR, hdisj, hstrict ι a b R hR hdisj ha₁ hb₂ ha_sub, hb₂⟩, hstrict⟩

/-- Four-vertex arrow family with arcs `0 → 1`, `1 → 2`, and `1 → 3`, witnessing an internal
`A`-vertex along `0 → 1 → 2` when `A = {0, 1}` and `B = {2, 3}`. -/
abbrev InternalAHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3))

/-- Negative sharpness witness: dropping `ArrowWalk.IsSetPath` to allow an internal `A`-vertex
(`0 → 1 → 2` with `1 ∈ A`) breaks `exists_pym_linking`, and in fact no two
vertex-disjoint walks can separately start at `0` (in `A`) and end at `3` (in `B`). -/
theorem not_exists_isSetPath_linking_of_mem_A_interior :
    let A : Set (Fin 4) := {0, 1}
    let B : Set (Fin 4) := {2, 3}
    let a₁ : Fin 1 → Fin 4 := fun _ ↦ 0
    let b₁ : Fin 1 → Fin 4 := fun _ ↦ 2
    let a₂ : Fin 1 → Fin 4 := fun _ ↦ 1
    let b₂ : Fin 1 → Fin 4 := fun _ ↦ 3
    let P₁ : ∀ i : Fin 1, ArrowWalk InternalAHom (a₁ i) (b₁ i) :=
      fun _ ↦ ((ArrowWalk.nil (0 : Fin 4)).cons (x := (1 : Fin 4))
        ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    let P₂ : ∀ j : Fin 1, ArrowWalk InternalAHom (a₂ j) (b₂ j) :=
      fun _ ↦ (ArrowWalk.nil (1 : Fin 4)).cons ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    Disjoint A B ∧
      (∀ i, (P₁ i).IsPath ∧ a₁ i ∈ A ∧ b₁ i ∈ B ∧ ¬ (P₁ i).IsSetPath A B) ∧
      (∀ j, (P₂ j).IsSetPath A B) ∧
      (¬ ∃ (ι : Type) (a b : ι → Fin 4) (R : ∀ k, ArrowWalk InternalAHom (a k) (b k)),
        (∀ k, (R k).IsSetPath A B) ∧
        Pairwise (fun k k' ↦ (R k).vertices.Disjoint (R k').vertices) ∧
        Set.range a₁ ⊆ Set.range a ∧ Set.range b₂ ⊆ Set.range b ∧
        Set.range a ⊆ Set.range a₁ ∪ Set.range a₂ ∧
        Set.range b ⊆ Set.range b₁ ∪ Set.range b₂) ∧
      (∀ (b' a' : Fin 4) (q₁ : ArrowWalk InternalAHom 0 b') (q₂ : ArrowWalk InternalAHom a' 3),
        b' ∈ B → a' ∈ A → ¬ q₁.vertices.Disjoint q₂.vertices) := by
  intro A B a₁ b₁ a₂ b₂ P₁ P₂
  have hAB : Disjoint A B :=
    Set.disjoint_left.mpr fun x hxA hxB ↦ by fin_cases x <;> simp_all [A, B]
  have hone_of_zero : ∀ {s t : Fin 4} (q : ArrowWalk InternalAHom s t),
      s = 0 → t ∈ B → (1 : Fin 4) ∈ q.vertices := by
    intro s t q hs htB
    subst hs
    induction q with
    | nil => simp [B] at htB
    | @cons y z q' e _ =>
      rcases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact @Quiver.Path.end_mem_vertices _ ⟨InternalAHom⟩ _ _
          (ArrowWalk.cons (Q := InternalAHom) q' ⟨Or.inl ⟨rfl, rfl⟩⟩)
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact Or.inl (@Quiver.Path.end_mem_vertices _ ⟨InternalAHom⟩ _ _ q')
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact Or.inl (@Quiver.Path.end_mem_vertices _ ⟨InternalAHom⟩ _ _ q')
  have hone_of_three : ∀ {s : Fin 4} (q : ArrowWalk InternalAHom s 3),
      s ∈ A → (1 : Fin 4) ∈ q.vertices := by
    intro s q hsA
    cases q with
    | nil => simp [A] at hsA
    | @cons y _ q' e =>
      rcases e.down with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
      · cases h
      · cases h
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact Or.inl (@Quiver.Path.end_mem_vertices _ ⟨InternalAHom⟩ _ _ q')
  refine ⟨hAB, fun i ↦ ⟨?_, by simp [A, a₁], by simp [B, b₁], ?_⟩, fun j ↦ ?_, ?_, ?_⟩
  · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_nil]
    dsimp only [a₁, b₁]
    decide
  · intro hset
    have h1 : (1 : Fin 4) ∈ (P₁ i).vertices := by simp [P₁]
    exact (hset.interior_notMem h1 (by dsimp only [a₁]; decide)
      (by dsimp only [b₁]; decide)).1 (by simp [A])
  · exact ArrowWalk.isSetPath_cons_nil _ (by simp [A, a₂]) (by simp [B, b₂])
      (by dsimp only [a₂, b₂]; decide)
  · rintro ⟨ι, a, b, R, hR, -, ha₁, -, ha_sub, -⟩
    obtain ⟨k, hk⟩ := ha₁ ⟨0, rfl⟩
    have hRk := hR k
    have h1_mem : (1 : Fin 4) ∈ (R k).vertices := hone_of_zero (R k) hk hRk.end_mem
    have hb_ne1 : (1 : Fin 4) ≠ b k := fun h ↦ by
      have hbB := hRk.end_mem
      rw [← h] at hbB
      simp [B] at hbB
    have ha_ne1 : (1 : Fin 4) ≠ a k := by dsimp only [a₁] at hk; exact hk ▸ by decide
    exact (hRk.interior_notMem h1_mem ha_ne1 hb_ne1).1 (by simp [A])
  · intro b' a' q₁ q₂ hb' ha' hdisj
    exact hdisj (hone_of_zero q₁ rfl hb') (hone_of_three q₂ ha')

end Witnesses

end Combinatorics.Network
