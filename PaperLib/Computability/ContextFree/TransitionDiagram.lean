/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Labeled Transition Diagrams, Path-Cycle Decomposition, and Kleene Walk Families

This module develops reusable combinatorics for labeled transition diagrams over monoids and
finite vertex sets, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Multiplicative walk labels `ArrowWalk.prodLabel` along an arrow assignment into a monoid,
  together with label sets of walk families (`ArrowWalk.walkSetLabels`), all walks
  (`ArrowWalk.walkLabelSet`), simple paths (`ArrowWalk.pathLabelSet`), and cycles
  (`ArrowWalk.cycleLabelSet`).
- Path-cycle decomposition (`ArrowWalk.isPath_or_exists_cycle_decomp`) and non-final target
  avoidance (`ArrowWalk.target_notMem_dropLast_of_isEmpty_out`,
  `ArrowWalk.isPath_or_exists_cycle_decomp_of_notMem_dropLast`).
- Kleene-style inductive walk hierarchy `ArrowWalk.kleeneWalks` ($\mathcal{K}_{ij}^k$) on
  `Fin m`, establishing monotonicity, positive length, the exponential length bound $2^k$,
  finiteness for finite-multiplicity arc families, containment of every nontrivial simple path and
  every directed cycle in $\mathcal{K}_{ij}^m$, and pointwise monoid multiplication identities for
  `ArrowWalk.walkSetLabels`.
- The twisted/conjugation set product `Set.twistedMul` (`inv w * v * w`) and a concrete
  two-vertex directed cycle witness (`ArrowWalk.twoVertex_witness`).

## Main definitions

* `ArrowWalk.prodLabel`: multiplicative label of a walk along `TauCeti.Assignment`.
* `ArrowWalk.walkSetLabels`, `ArrowWalk.walkLabelSet`, `ArrowWalk.pathLabelSet`,
  `ArrowWalk.cycleLabelSet`: label sets of walk families, all walks, simple paths, and cycles.
* `ArrowWalk.kleeneWalks`: Kleene inductive walk hierarchy $\mathcal{K}_{ij}^k$ on `Fin m`.
* `Set.twistedMul`: twisted conjugation product `inv w * v * w` of subsets of a magma.
* `ArrowWalk.twoVertexHom`, `ArrowWalk.twoVertexLabel`: concrete two-vertex directed cycle
  transition diagram on `Fin 2`.

## Main results

* `ArrowWalk.prodLabel_nil`, `ArrowWalk.prodLabel_cons`, `ArrowWalk.prodLabel_single`,
  `ArrowWalk.prodLabel_comp`: structural identities for monoid-valued walk labels.
* `ArrowWalk.isPath_or_exists_cycle_decomp`, `ArrowWalk.target_notMem_dropLast_of_isEmpty_out`,
  `ArrowWalk.isPath_or_exists_cycle_decomp_of_notMem_dropLast`: path-cycle decomposition and
  non-final target avoidance.
* `ArrowWalk.kleeneWalks_mono`, `ArrowWalk.length_pos_of_mem_kleeneWalks`,
  `ArrowWalk.length_le_two_pow_of_mem_kleeneWalks`, `ArrowWalk.interior_mem_lt_of_mem_kleeneWalks`,
  `ArrowWalk.finite_kleeneWalks`, `ArrowWalk.mem_kleeneWalks_of_interior_lt`,
  `ArrowWalk.isPath_mem_kleeneWalks`, `ArrowWalk.isCycle_mem_kleeneWalks`,
  `ArrowWalk.walkSetLabels_kleeneWalks_zero`, `ArrowWalk.walkSetLabels_kleeneWalks_succ`,
  `ArrowWalk.pathLabelSet_subset_walkSetLabels_kleeneWalks`,
  `ArrowWalk.cycleLabelSet_subset_walkSetLabels_kleeneWalks`,
  `ArrowWalk.walkSetLabels_kleeneWalks_subset_walkLabelSet`: length bounds, finiteness, path/cycle
  capture, and semiring recurrences for Kleene walk sets.
* `Set.twistedMul_mono`, `Set.twistedMul_empty_left`, `Set.twistedMul_empty_right`,
  `Set.twistedMul_union_left`, `Set.twistedMul_singleton_one`: algebraic properties of the twisted
  conjugation product.
* `ArrowWalk.twoVertex_witness`: non-vacuity witness exercising path-cycle decomposition and
  level-$2$ Kleene walk labels on `Fin 2`.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics **173**,
  Springer, Ch. 1 (§1.3), doi:10.1007/978-3-662-70107-2.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts **88**, Cambridge University Press, Cambridge,
  Ch. 2 and Ch. 4, ISBN 978-1-107-15235-9, doi:10.1017/9781316588246.
* [D. Kozen, *A Completeness Theorem for Kleene Algebras and the Algebra of Regular
  Events*][kozen1994] (1994), *Information and Computation* **110**(2), 366--390, Sections 1--3,
  doi:10.1006/inco.1994.1037.
* Krasimir Yordzhev, *On A. V. Anisimov's problem for finding a polynomial algorithm checking
  inclusion of context-free languages in group languages*, arXiv:2602.18305 (2026) (source
  licensed under CC BY 4.0).

## Tags

transition diagram, directed walk, path-cycle decomposition, Kleene walk hierarchy,
power-set semiring
-/

public section

namespace ArrowWalk

open TauCeti (Assignment ArrowWalk)
open TauCeti.ArrowWalk (nil cons comp isPath_nil isPath_def isCycle_def vertices_cons
  vertices_comp vertices_nil)

section WalkLabels

variable {V M : Type*} [Monoid M] {Hom : V → V → Type*}

/-- Product of arrow labels along a directed walk in a monoid `M`. -/
@[expose]
def prodLabel (l : Assignment Hom M) {s : V} : ∀ {t : V}, ArrowWalk Hom s t → M
  | _, @Quiver.Path.nil _ .(_) .(s) => 1
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e => prodLabel l p * l e

/-- Definitional unfolding of `ArrowWalk.prodLabel`. -/
theorem prodLabel_def (l : Assignment Hom M) {s : V} :
    ∀ {t : V} (p : ArrowWalk Hom s t),
      prodLabel l p = match p with
        | @Quiver.Path.nil _ .(_) _ => 1
        | @Quiver.Path.cons _ .(_) _ _ _ q e => prodLabel l q * l e
  | _, @Quiver.Path.nil _ .(_) .(s) => rfl
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ _ _ => rfl

/-- The product label of the empty walk `nil s` is `1`. -/
@[simp, grind =]
theorem prodLabel_nil (l : Assignment Hom M) (s : V) :
    prodLabel l (nil s : ArrowWalk Hom s s) = 1 :=
  rfl

/-- Appending an arrow `e` multiplies the walk product label on the right by `l e`. -/
@[simp, grind =]
theorem prodLabel_cons (l : Assignment Hom M) {s t x : V} (p : ArrowWalk Hom s t) (e : Hom t x) :
    prodLabel l (p.cons e) = prodLabel l p * l e :=
  rfl

/-- The product label of a single-arrow walk `(nil s).cons e` is `l e`. -/
@[simp high, grind =]
theorem prodLabel_single (l : Assignment Hom M) {s t : V} (e : Hom s t) :
    prodLabel l ((nil s).cons e) = l e :=
  one_mul (l e)

/-- The product label of a concatenated walk is the product of the two walk labels. -/
@[simp, grind =]
theorem prodLabel_comp (l : Assignment Hom M) {s t x : V}
    (p : ArrowWalk Hom s t) (q : ArrowWalk Hom t x) :
    prodLabel l (p.comp q) = prodLabel l p * prodLabel l q := by
  induction q with
  | nil => simp [comp]
  | cons q e ih => simp [comp, ih, mul_assoc]

/-- The set of monoid labels realized by walks in a set `W : Set (ArrowWalk Hom s t)`. -/
@[expose]
def walkSetLabels (l : Assignment Hom M) {s t : V} (W : Set (ArrowWalk Hom s t)) : Set M :=
  prodLabel l '' W

/-- Definitional unfolding of `ArrowWalk.walkSetLabels`. -/
theorem walkSetLabels_def (l : Assignment Hom M) {s t : V} (W : Set (ArrowWalk Hom s t)) :
    walkSetLabels l W = prodLabel l '' W :=
  rfl

/-- Membership characterization for `ArrowWalk.walkSetLabels`. -/
@[simp, grind =]
theorem mem_walkSetLabels (l : Assignment Hom M) {s t : V}
    (W : Set (ArrowWalk Hom s t)) (m : M) :
    m ∈ walkSetLabels l W ↔ ∃ p ∈ W, prodLabel l p = m :=
  Set.mem_image _ _ _

/-- `walkSetLabels` distributes over binary unions of walk sets. -/
theorem walkSetLabels_union (l : Assignment Hom M) {s t : V}
    (W₁ W₂ : Set (ArrowWalk Hom s t)) :
    walkSetLabels l (W₁ ∪ W₂) = walkSetLabels l W₁ ∪ walkSetLabels l W₂ :=
  Set.image_union _ _ _

/-- `walkSetLabels` is monotone with respect to inclusion of walk sets. -/
@[gcongr]
theorem walkSetLabels_mono (l : Assignment Hom M) {s t : V}
    {W₁ W₂ : Set (ArrowWalk Hom s t)} (h : W₁ ⊆ W₂) :
    walkSetLabels l W₁ ⊆ walkSetLabels l W₂ :=
  Set.image_mono h

/-- The set of monoid labels realized by all walks from `s` to `t`. -/
@[expose]
def walkLabelSet (l : Assignment Hom M) (s t : V) : Set M :=
  Set.range (prodLabel l (s := s) (t := t))

/-- Definitional unfolding of `ArrowWalk.walkLabelSet`. -/
theorem walkLabelSet_def (l : Assignment Hom M) (s t : V) :
    walkLabelSet l s t = Set.range (prodLabel l (s := s) (t := t)) :=
  rfl

/-- Membership characterization for `ArrowWalk.walkLabelSet`. -/
@[simp, grind =]
theorem mem_walkLabelSet (l : Assignment Hom M) (s t : V) (m : M) :
    m ∈ walkLabelSet l s t ↔ ∃ p : ArrowWalk Hom s t, prodLabel l p = m :=
  Set.mem_range

/-- `walkLabelSet` equals `walkSetLabels` applied to `Set.univ`. -/
theorem walkLabelSet_eq_walkSetLabels_univ (l : Assignment Hom M) (s t : V) :
    walkLabelSet l s t = walkSetLabels l (Set.univ : Set (ArrowWalk Hom s t)) := by
  simp [walkLabelSet_def, walkSetLabels_def]

/-- The set of monoid labels realized by simple directed paths from `s` to `t`. -/
@[expose]
def pathLabelSet (l : Assignment Hom M) (s t : V) : Set M :=
  { m | ∃ p : ArrowWalk Hom s t, p.IsPath ∧ prodLabel l p = m }

/-- Definitional unfolding of `ArrowWalk.pathLabelSet`. -/
theorem pathLabelSet_def (l : Assignment Hom M) (s t : V) :
    pathLabelSet l s t = { m | ∃ p : ArrowWalk Hom s t, p.IsPath ∧ prodLabel l p = m } :=
  rfl

/-- Membership characterization for `ArrowWalk.pathLabelSet`. -/
@[simp, grind =]
theorem mem_pathLabelSet (l : Assignment Hom M) (s t : V) (m : M) :
    m ∈ pathLabelSet l s t ↔ ∃ p : ArrowWalk Hom s t, p.IsPath ∧ prodLabel l p = m :=
  Iff.rfl

/-- Every path label is a walk label between the same endpoints. -/
theorem pathLabelSet_subset_walkLabelSet (l : Assignment Hom M) (s t : V) :
    pathLabelSet l s t ⊆ walkLabelSet l s t :=
  fun _ ⟨p, _, hp⟩ ↦ ⟨p, hp⟩

/-- The set of monoid labels realized by directed cycles based at `s`. -/
@[expose]
def cycleLabelSet (l : Assignment Hom M) (s : V) : Set M :=
  { m | ∃ c : ArrowWalk Hom s s, c.IsCycle ∧ prodLabel l c = m }

/-- Definitional unfolding of `ArrowWalk.cycleLabelSet`. -/
theorem cycleLabelSet_def (l : Assignment Hom M) (s : V) :
    cycleLabelSet l s = { m | ∃ c : ArrowWalk Hom s s, c.IsCycle ∧ prodLabel l c = m } :=
  rfl

/-- Membership characterization for `ArrowWalk.cycleLabelSet`. -/
@[simp, grind =]
theorem mem_cycleLabelSet (l : Assignment Hom M) (s : V) (m : M) :
    m ∈ cycleLabelSet l s ↔ ∃ c : ArrowWalk Hom s s, c.IsCycle ∧ prodLabel l c = m :=
  Iff.rfl

/-- Every cycle label is a closed-walk label at the base vertex. -/
theorem cycleLabelSet_subset_walkLabelSet (l : Assignment Hom M) (s : V) :
    cycleLabelSet l s ⊆ walkLabelSet l s s :=
  fun _ ⟨c, _, hc⟩ ↦ ⟨c, hc⟩

end WalkLabels

section PathCycleDecomp

private lemma isPath_cons_of_notMem {V : Type*} {Hom : V → V → Type*} {s t x : V}
    {p : ArrowWalk Hom s t} (hp : p.IsPath) (e : Hom t x) (hx : x ∉ p.vertices) :
    (p.cons e).IsPath := by
  rw [isPath_def, vertices_cons]
  exact (isPath_def p |>.mp hp).concat hx

/-- **Path-cycle decomposition**: every directed walk is either a simple path or factors as
`p₁.comp (p₂.comp p₃)` where `p₂` is a directed cycle and `p₃` is a simple path. -/
theorem isPath_or_exists_cycle_decomp {V : Type*} {Hom : V → V → Type*} {s t : V}
    (p : ArrowWalk Hom s t) :
    p.IsPath ∨
      ∃ (v : V) (p₁ : ArrowWalk Hom s v) (p₂ : ArrowWalk Hom v v)
        (p₃ : ArrowWalk Hom v t),
        p₂.IsCycle ∧ p₃.IsPath ∧ p = p₁.comp (p₂.comp p₃) := by
  let : Quiver V := ⟨Hom⟩
  induction p with
  | nil => exact Or.inl (isPath_nil s)
  | @cons u x p e ih =>
    change Hom u x at e
    rcases ih with hp | ⟨v, p₁, p₂, p₃, hp₂, hp₃, rfl⟩
    · by_cases hx : x ∈ p.vertices
      · obtain ⟨q₁, q₂, hq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Hom⟩ _ _ p _ hx
        have hq' : p = comp q₁ q₂ := hq
        subst hq'
        refine Or.inr ⟨x, q₁, q₂.cons e, nil x, hp.of_comp_right.isCycle_cons e, isPath_nil x, ?_⟩
        rfl
      · exact Or.inl (isPath_cons_of_notMem hp e hx)
    · by_cases hx : x ∈ p₃.vertices
      · obtain ⟨q₁, q₂, hq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Hom⟩ _ _ p₃ _ hx
        have hq' : p₃ = comp q₁ q₂ := hq
        subst hq'
        refine Or.inr
          ⟨x, p₁.comp (p₂.comp q₁), q₂.cons e, nil x, hp₃.of_comp_right.isCycle_cons e,
            isPath_nil x, ?_⟩
        calc
          ((p₁.comp (p₂.comp (q₁.comp q₂))).cons e)
              = ((p₁.comp (p₂.comp q₁)).comp q₂).cons e := by
                simp only [Quiver.Path.comp_assoc]
          _ = (p₁.comp (p₂.comp q₁)).comp ((q₂.cons e).comp (nil x)) := rfl
      · refine Or.inr ⟨v, p₁, p₂, p₃.cons e, hp₂, isPath_cons_of_notMem hp₃ e hx, rfl⟩

private theorem eq_end_or_exists_arrow_of_mem_vertices {V : Type*} {Hom : V → V → Type*} :
    ∀ {s u : V} (q : ArrowWalk Hom s u) {x : V}, x ∈ q.vertices →
      x = u ∨ ∃ y : V, Nonempty (Hom x y)
  | s, _, @Quiver.Path.nil _ .(_) _, x => by
    rw [vertices_nil, List.mem_singleton]
    exact fun h ↦ Or.inl h
  | _, _, @Quiver.Path.cons _ .(_) _ u w q e, x => by
    rw [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hx | rfl)
    · rcases eq_end_or_exists_arrow_of_mem_vertices q hx with rfl | ⟨y, hy⟩
      · exact Or.inr ⟨w, ⟨e⟩⟩
      · exact Or.inr ⟨y, hy⟩
    · exact Or.inl rfl

/-- If `s ≠ t` and `t` has no outgoing arcs, then `t` does not occur among the non-final vertices
`p.vertices.dropLast` of any walk `p : ArrowWalk Hom s t`. -/
theorem target_notMem_dropLast_of_isEmpty_out {V : Type*} {Hom : V → V → Type*} {s t : V}
    (hst : s ≠ t) (hout : ∀ x : V, IsEmpty (Hom t x)) (p : ArrowWalk Hom s t) :
    t ∉ p.vertices.dropLast := by
  match p with
  | @Quiver.Path.nil _ .(_) _ => exact absurd rfl hst
  | @Quiver.Path.cons _ .(_) _ _ u q e =>
    rw [vertices_cons, List.concat_eq_append, List.dropLast_concat]
    intro ht
    rcases eq_end_or_exists_arrow_of_mem_vertices q ht with rfl | ⟨y, ⟨hy⟩⟩
    · exact (hout _).false e
    · exact (hout y).false hy

/-- **Path-cycle decomposition with non-final target avoidance**: if `t` does not occur among the
non-final vertices `p.vertices.dropLast` (for instance when `s ≠ t` and `t` has no outgoing arcs),
then either `p` is a simple path or the cycle base `v` satisfies `v ≠ t` and the suffix `p₃` is
nonempty (`0 < p₃.length`). -/
theorem isPath_or_exists_cycle_decomp_of_notMem_dropLast {V : Type*} {Hom : V → V → Type*}
    {s t : V} (p : ArrowWalk Hom s t) (ht : t ∉ p.vertices.dropLast) :
    p.IsPath ∨
      ∃ (v : V) (p₁ : ArrowWalk Hom s v) (p₂ : ArrowWalk Hom v v)
        (p₃ : ArrowWalk Hom v t),
        v ≠ t ∧ p₂.IsCycle ∧ p₃.IsPath ∧ 0 < p₃.length ∧
          p = p₁.comp (p₂.comp p₃) := by
  let : Quiver V := ⟨Hom⟩
  rcases isPath_or_exists_cycle_decomp p with hp | ⟨v, p₁, p₂, p₃, hp₂, hp₃, rfl⟩
  · exact Or.inl hp
  · have hvne : v ≠ t := by
      intro hvt
      subst hvt
      have hp₂_pos : 0 < p₂.length := ((isCycle_def p₂).mp hp₂).1
      have hlen_vert : (p₁.comp (p₂.comp p₃)).vertices.length =
          (@Quiver.Path.length V ⟨Hom⟩ s v (p₁.comp (p₂.comp p₃))) + 1 :=
        @Quiver.Path.vertices_length V ⟨Hom⟩ s v (p₁.comp (p₂.comp p₃))
      have hlen_123 : (@Quiver.Path.length V ⟨Hom⟩ s v (p₁.comp (p₂.comp p₃))) =
          p₁.length + (@Quiver.Path.length V ⟨Hom⟩ v v (p₂.comp p₃)) :=
        @Quiver.Path.length_comp V ⟨Hom⟩ s v p₁ v (p₂.comp p₃)
      have hlen_23 : (@Quiver.Path.length V ⟨Hom⟩ v v (p₂.comp p₃)) = p₂.length + p₃.length :=
        @Quiver.Path.length_comp V ⟨Hom⟩ v v p₂ v p₃
      have hlt_vert : p₁.length < (p₁.comp (p₂.comp p₃)).vertices.length := by
        rw [hlen_vert, hlen_123, hlen_23]
        omega
      have hlt_drop : p₁.length < (p₁.comp (p₂.comp p₃)).vertices.dropLast.length := by
        rw [List.length_dropLast, hlen_vert, hlen_123, hlen_23]
        omega
      have hget : (p₁.comp (p₂.comp p₃)).vertices.dropLast[p₁.length]'hlt_drop = v := by
        rw [List.getElem_dropLast]
        exact @Quiver.Path.vertices_comp_get_length_eq V ⟨Hom⟩ s v v p₁ (p₂.comp p₃) hlt_vert
      exact ht (Eq.subst (motive := fun z ↦ z ∈ (p₁.comp (p₂.comp p₃)).vertices.dropLast)
        hget (List.getElem_mem hlt_drop))
    have hp₃_pos : 0 < p₃.length := by
      cases p₃ with
      | nil => exact absurd rfl hvne
      | cons _ _ => simp
    exact Or.inr ⟨v, p₁, p₂, p₃, hvne, hp₂, hp₃, hp₃_pos, rfl⟩

end PathCycleDecomp

section KleeneWalks

/-- Kleene-style inductive hierarchy $\mathcal{K}_{ij}^k$ of nonempty directed walks from `i` to
`j` in a finite vertex set `Fin m`, allowing internal repetitions only up to index `< k`. -/
@[expose]
def kleeneWalks {m : ℕ} (Hom : Fin m → Fin m → Type*) :
    ℕ → ∀ i j : Fin m, Set (ArrowWalk Hom i j)
  | 0, i, j => { p | ∃ e : Hom i j, p = (nil i).cons e }
  | k + 1, i, j =>
    if hk : k < m then
      kleeneWalks Hom k i j ∪
        { p | ∃ (p₁ : ArrowWalk Hom i ⟨k, hk⟩) (p₂ : ArrowWalk Hom ⟨k, hk⟩ j),
          p₁ ∈ kleeneWalks Hom k i ⟨k, hk⟩ ∧ p₂ ∈ kleeneWalks Hom k ⟨k, hk⟩ j ∧
          p = p₁.comp p₂ }
    else
      kleeneWalks Hom k i j

/-- Definitional unfolding of `ArrowWalk.kleeneWalks`. -/
theorem kleeneWalks_def {m : ℕ} (Hom : Fin m → Fin m → Type*) (k : ℕ) (i j : Fin m) :
    kleeneWalks Hom k i j =
      match k with
      | 0 => { p | ∃ e : Hom i j, p = (nil i).cons e }
      | k + 1 =>
        if hk : k < m then
          kleeneWalks Hom k i j ∪
            { p | ∃ (p₁ : ArrowWalk Hom i ⟨k, hk⟩) (p₂ : ArrowWalk Hom ⟨k, hk⟩ j),
              p₁ ∈ kleeneWalks Hom k i ⟨k, hk⟩ ∧ p₂ ∈ kleeneWalks Hom k ⟨k, hk⟩ j ∧
              p = p₁.comp p₂ }
        else
          kleeneWalks Hom k i j := by
  cases k <;> rfl

/-- Base equation for `kleeneWalks` at `k = 0`. -/
@[simp, grind =]
theorem mem_kleeneWalks_zero {m : ℕ} (Hom : Fin m → Fin m → Type*) (i j : Fin m)
    (p : ArrowWalk Hom i j) :
    p ∈ kleeneWalks Hom 0 i j ↔ ∃ e : Hom i j, p = (nil i).cons e :=
  Iff.rfl

/-- Successor equation for `kleeneWalks` when `k < m`. -/
theorem mem_kleeneWalks_succ_of_lt {m : ℕ} (Hom : Fin m → Fin m → Type*) {k : ℕ} (hk : k < m)
    (i j : Fin m) (p : ArrowWalk Hom i j) :
    p ∈ kleeneWalks Hom (k + 1) i j ↔
      p ∈ kleeneWalks Hom k i j ∨
        ∃ (p₁ : ArrowWalk Hom i ⟨k, hk⟩) (p₂ : ArrowWalk Hom ⟨k, hk⟩ j),
          p₁ ∈ kleeneWalks Hom k i ⟨k, hk⟩ ∧ p₂ ∈ kleeneWalks Hom k ⟨k, hk⟩ j ∧
          p = p₁.comp p₂ := by
  simp [kleeneWalks, hk]

/-- Successor equation for `kleeneWalks` when `m ≤ k`. -/
theorem mem_kleeneWalks_succ_of_le {m : ℕ} (Hom : Fin m → Fin m → Type*) {k : ℕ} (hk : m ≤ k)
    (i j : Fin m) (p : ArrowWalk Hom i j) :
    p ∈ kleeneWalks Hom (k + 1) i j ↔ p ∈ kleeneWalks Hom k i j := by
  have hnot : ¬ k < m := not_lt.mpr hk
  simp [kleeneWalks, hnot]

/-- A single step yields a walk in `kleeneWalks Hom k i j`. -/
theorem kleeneWalks_subset_succ {m : ℕ} (Hom : Fin m → Fin m → Type*) (k : ℕ) (i j : Fin m) :
    kleeneWalks Hom k i j ⊆ kleeneWalks Hom (k + 1) i j := by
  intro p hp
  by_cases hk : k < m
  · exact (mem_kleeneWalks_succ_of_lt Hom hk i j p).mpr (Or.inl hp)
  · exact (mem_kleeneWalks_succ_of_le Hom (not_lt.mp hk) i j p).mpr hp

/-- `kleeneWalks Hom k i j` is monotone in the level `k`. -/
theorem kleeneWalks_mono {m : ℕ} {Hom : Fin m → Fin m → Type*} {k₁ k₂ : ℕ}
    {i j : Fin m} (hk : k₁ ≤ k₂) :
    kleeneWalks Hom k₁ i j ⊆ kleeneWalks Hom k₂ i j := by
  induction hk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (kleeneWalks_subset_succ Hom _ i j)

/-- Every walk in `kleeneWalks Hom k i j` has positive length. -/
theorem length_pos_of_mem_kleeneWalks {m : ℕ} {Hom : Fin m → Fin m → Type*}
    {k : ℕ} {i j : Fin m} {p : ArrowWalk Hom i j} (hp : p ∈ kleeneWalks Hom k i j) :
    0 < p.length := by
  induction k generalizing i j p with
  | zero =>
    obtain ⟨_, rfl⟩ := (mem_kleeneWalks_zero Hom i j p).mp hp
    simp
  | succ k ih =>
    by_cases hk : k < m
    · rcases (mem_kleeneWalks_succ_of_lt Hom hk i j p).mp hp with h | ⟨p₁, p₂, hp₁, _, rfl⟩
      · exact ih h
      · have h₁ : 0 < p₁.length := ih hp₁
        have hlen : (p₁.comp p₂).length = p₁.length + p₂.length :=
          @Quiver.Path.length_comp _ ⟨Hom⟩ _ _ p₁ _ p₂
        omega
    · exact ih ((mem_kleeneWalks_succ_of_le Hom (not_lt.mp hk) i j p).mp hp)

/-- Every walk in `kleeneWalks Hom k i j` has length at most `2 ^ k`. -/
theorem length_le_two_pow_of_mem_kleeneWalks {m : ℕ} {Hom : Fin m → Fin m → Type*}
    {k : ℕ} {i j : Fin m} {p : ArrowWalk Hom i j} (hp : p ∈ kleeneWalks Hom k i j) :
    p.length ≤ 2 ^ k := by
  induction k generalizing i j p with
  | zero =>
    obtain ⟨_, rfl⟩ := (mem_kleeneWalks_zero Hom i j p).mp hp
    simp
  | succ k ih =>
    by_cases hk : k < m
    · rcases (mem_kleeneWalks_succ_of_lt Hom hk i j p).mp hp with
          h | ⟨p₁, p₂, hp₁, hp₂, rfl⟩
      · exact (ih h).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
      · have h₁ : p₁.length ≤ 2 ^ k := ih hp₁
        have h₂ : p₂.length ≤ 2 ^ k := ih hp₂
        have hlen : (p₁.comp p₂).length = p₁.length + p₂.length :=
          @Quiver.Path.length_comp _ ⟨Hom⟩ _ _ p₁ _ p₂
        rw [hlen, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add h₁ h₂
    · exact (ih ((mem_kleeneWalks_succ_of_le Hom (not_lt.mp hk) i j p).mp hp)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))

/-- Each Kleene walk set `kleeneWalks Hom k i j` is finite when all hom-types `Hom u v` are
finite. -/
theorem finite_kleeneWalks {m : ℕ} (Hom : Fin m → Fin m → Type*)
    [∀ u v : Fin m, Finite (Hom u v)] (k : ℕ) (i j : Fin m) :
    (kleeneWalks Hom k i j).Finite := by
  induction k generalizing i j with
  | zero =>
    have hEq : kleeneWalks Hom 0 i j = Set.range (fun e : Hom i j ↦ (nil i).cons e) := by
      ext p
      simp only [mem_kleeneWalks_zero, Set.mem_range, eq_comm]
    rw [hEq]
    exact Set.finite_range _
  | succ k ih =>
    by_cases hk : k < m
    · have h₁ := (ih i ⟨k, hk⟩).to_subtype
      have h₂ := (ih ⟨k, hk⟩ j).to_subtype
      have himg : ((fun x : kleeneWalks Hom k i ⟨k, hk⟩ × kleeneWalks Hom k ⟨k, hk⟩ j ↦
          x.1.val.comp x.2.val) '' Set.univ).Finite :=
        Set.finite_univ.image _
      have hEq : kleeneWalks Hom (k + 1) i j =
          kleeneWalks Hom k i j ∪
            (fun x : kleeneWalks Hom k i ⟨k, hk⟩ × kleeneWalks Hom k ⟨k, hk⟩ j ↦
              x.1.val.comp x.2.val) '' Set.univ := by
        ext p
        rw [mem_kleeneWalks_succ_of_lt Hom hk i j p, Set.mem_union, Set.mem_image]
        constructor
        · rintro (h | ⟨p₁, p₂, hp₁, hp₂, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨(⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩), Set.mem_univ _, rfl⟩
        · rintro (h | ⟨⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩, _, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨p₁, p₂, hp₁, hp₂, rfl⟩
      rw [hEq]
      exact (ih i j).union himg
    · have hEq : kleeneWalks Hom (k + 1) i j = kleeneWalks Hom k i j := by
        ext p
        exact mem_kleeneWalks_succ_of_le Hom (not_lt.mp hk) i j p
      rw [hEq]
      exact ih i j

private theorem exists_split_of_two_le_length {V : Type*} {Hom : V → V → Type*} {s t : V}
    (p : ArrowWalk Hom s t) (hp : 2 ≤ p.length) :
    ∃ (v : V) (p₁ : ArrowWalk Hom s v) (p₂ : ArrowWalk Hom v t),
      p = p₁.comp p₂ ∧ 0 < p₁.length ∧ 0 < p₂.length ∧
        p₁.length + 1 < p.vertices.length ∧
        ∃ hlt : p₁.length < p.vertices.length, v = p.vertices[p₁.length]'hlt := by
  let : Quiver V := ⟨Hom⟩
  have hle : 1 ≤ p.length := Nat.le_of_lt hp
  obtain ⟨v, p₁, p₂, hp_eq, h₁⟩ :=
    @Quiver.Path.exists_eq_comp_of_le_length V ⟨Hom⟩ s t p 1 hle
  subst hp_eq
  have hlen : (p₁.comp p₂).length = p₁.length + p₂.length :=
    @Quiver.Path.length_comp V ⟨Hom⟩ _ _ p₁ _ p₂
  have hvlen : (@TauCeti.ArrowWalk.vertices V Hom s t (p₁.comp p₂)).length =
      p₁.length + p₂.length + 1 := by
    simp [Nat.add_assoc]
  have h₁' : TauCeti.ArrowWalk.length p₁ = 1 := h₁
  have hp' : 2 ≤ (p₁.comp p₂).length := hp
  have hp₂_pos : 0 < p₂.length := by omega
  have hlt : p₁.length < (TauCeti.ArrowWalk.vertices (p₁.comp p₂)).length := by omega
  have hv : (@Quiver.Path.vertices V ⟨Hom⟩ _ _ (p₁.comp p₂))[p₁.length]'hlt = v :=
    @Quiver.Path.vertices_comp_get_length_eq V ⟨Hom⟩ _ _ _ p₁ p₂ hlt
  exact ⟨v, p₁, p₂, rfl, by omega, hp₂_pos, by omega, hlt, hv.symm⟩

private lemma vertices_tail_dropLast_comp {V : Type*} {Hom : V → V → Type*} {s v t : V}
    (p₁ : ArrowWalk Hom s v) (p₂ : ArrowWalk Hom v t)
    (hp₁_pos : 0 < p₁.length) (hp₂_pos : 0 < p₂.length) :
    (p₁.comp p₂).vertices.tail.dropLast =
      p₁.vertices.tail.dropLast ++ [v] ++ p₂.vertices.tail.dropLast := by
  let : Quiver V := ⟨Hom⟩
  have hverts : (p₁.comp p₂).vertices = p₁.vertices.dropLast ++ p₂.vertices :=
    vertices_comp p₁ p₂
  have hp₁_ne : p₁.vertices ≠ [] := @Quiver.Path.vertices_ne_nil _ ⟨Hom⟩ _ _ p₁
  have hp₂_ne : p₂.vertices ≠ [] := @Quiver.Path.vertices_ne_nil _ ⟨Hom⟩ _ _ p₂
  have hp₁_lenv : p₁.vertices.length = p₁.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨Hom⟩ _ _ p₁
  have hp₂_lenv : p₂.vertices.length = p₂.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨Hom⟩ _ _ p₂
  have hp₁_tail_drop : p₁.vertices.dropLast.tail = p₁.vertices.tail.dropLast := by
    cases hpv : p₁.vertices with
    | nil => exact (hp₁_ne hpv).elim
    | cons a l =>
      cases l with
      | nil => simp [hpv] at hp₁_lenv; omega
      | cons b l' => rfl
  have hp₂_head : p₂.vertices = v :: p₂.vertices.tail := by
    conv_lhs => rw [← List.cons_head_tail hp₂_ne]
    rw [@Quiver.Path.vertices_head_eq _ ⟨Hom⟩ _ _ p₂ hp₂_ne]
  have htail_comp : (p₁.comp p₂).vertices.tail =
      p₁.vertices.tail.dropLast ++ [v] ++ p₂.vertices.tail := by
    rw [hverts]
    have hdrop_ne : p₁.vertices.dropLast ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [hp₁_lenv] at this
      omega
    rw [List.tail_append_of_ne_nil hdrop_ne, hp₁_tail_drop, List.append_assoc, hp₂_head]
    simp
  rw [htail_comp]
  have hp₂_tail_ne : p₂.vertices.tail ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hp₂_lenv] at this
    omega
  exact List.dropLast_append_of_ne_nil hp₂_tail_ne

private lemma length_vertices_tail_dropLast {V : Type*} {Hom : V → V → Type*} {s t : V}
    (p : ArrowWalk Hom s t) :
    p.vertices.tail.dropLast.length = p.length - 1 := by
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨Hom⟩ _ _ p
  simp [hvlen]

private lemma interior_lt_of_notMem {m k : ℕ} {Hom : Fin m → Fin m → Type*}
    {i j : Fin m} {p : ArrowWalk Hom i j} (hk : k < m)
    (hinter : ∀ w ∈ p.vertices.tail.dropLast, (w : ℕ) < k + 1)
    (hnot : (⟨k, hk⟩ : Fin m) ∉ p.vertices.tail.dropLast) :
    ∀ w ∈ p.vertices.tail.dropLast, (w : ℕ) < k := by
  intro w hw
  have hlt : (w : ℕ) < k + 1 := hinter w hw
  have hne : w ≠ ⟨k, hk⟩ := fun h ↦ hnot (h ▸ hw)
  have hne_val : (w : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
  omega

/-- Every interior vertex of a walk `p ∈ kleeneWalks Hom k i j` has index strictly less than `k`
(in particular, walks at level `0` have no interior vertices). -/
theorem interior_mem_lt_of_mem_kleeneWalks {m : ℕ} {Hom : Fin m → Fin m → Type*}
    {k : ℕ} {i j : Fin m} {p : ArrowWalk Hom i j} (hp : p ∈ kleeneWalks Hom k i j) :
    ∀ v ∈ p.vertices.tail.dropLast, (v : ℕ) < k := by
  induction k generalizing i j p with
  | zero =>
    obtain ⟨_, rfl⟩ := (mem_kleeneWalks_zero Hom i j p).mp hp
    simp
  | succ k ih =>
    by_cases hk : k < m
    · rcases (mem_kleeneWalks_succ_of_lt Hom hk i j p).mp hp with h | ⟨p₁, p₂, hp₁, hp₂, rfl⟩
      · exact fun v hv ↦ Nat.lt_trans (ih h v hv) (Nat.lt_succ_self k)
      · rw [vertices_tail_dropLast_comp p₁ p₂
          (length_pos_of_mem_kleeneWalks hp₁) (length_pos_of_mem_kleeneWalks hp₂)]
        intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with (hv | rfl) | hv
        · exact Nat.lt_trans (ih hp₁ v hv) (Nat.lt_succ_self k)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_trans (ih hp₂ v hv) (Nat.lt_succ_self k)
    · have h := (mem_kleeneWalks_succ_of_le Hom (not_lt.mp hk) i j p).mp hp
      exact fun v hv ↦ Nat.lt_trans (ih h v hv) (Nat.lt_succ_self k)

/-- General interior-vertex capture theorem for `kleeneWalks`: for any `k ≤ m`, every nonempty walk
whose interior vertices are pairwise distinct and have indices `< k` belongs to
`kleeneWalks Hom k i j`. -/
theorem mem_kleeneWalks_of_interior_lt {m : ℕ} {Hom : Fin m → Fin m → Type*} :
    ∀ (k : ℕ), k ≤ m → ∀ {i j : Fin m} (p : ArrowWalk Hom i j),
      0 < p.length → p.vertices.tail.dropLast.Nodup →
      (∀ v ∈ p.vertices.tail.dropLast, (v : ℕ) < k) →
      p ∈ kleeneWalks Hom k i j := by
  let : Quiver (Fin m) := ⟨Hom⟩
  intro k
  induction k with
  | zero =>
    intro _ i j p hpos _ hinter
    rcases Nat.lt_or_ge p.length 2 with hlt | hge
    · have hlen1 : p.length = 1 := by omega
      obtain ⟨c, e, q, hqlen, hp⟩ :=
        @Quiver.Path.eq_toPath_comp_of_length_eq_succ _ ⟨Hom⟩ _ _ p 0 hlen1
      have hc : c = j := @Quiver.Path.eq_of_length_zero _ ⟨Hom⟩ c j q hqlen
      subst hc
      have hqnil : q = nil c := @Quiver.Path.eq_nil_of_length_zero _ ⟨Hom⟩ c q hqlen
      rw [hqnil] at hp
      have hp' : p = (nil i).cons e := by
        simpa [comp, Quiver.Hom.toPath] using hp
      exact (mem_kleeneWalks_zero Hom i c p).mpr ⟨e, hp'⟩
    · obtain ⟨v, p₁, p₂, _, h₁, _, hvlt, hlt, hv⟩ := exists_split_of_two_le_length p hge
      have hvlen : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨Hom⟩ _ _ p
      have hdrop_len : p.vertices.tail.dropLast.length = p.length - 1 :=
        length_vertices_tail_dropLast p
      have hmem : v ∈ p.vertices.tail.dropLast := by
        have idx_lt : p₁.length - 1 < p.vertices.tail.dropLast.length := by omega
        have heq : p.vertices.tail.dropLast[p₁.length - 1]'idx_lt = v := by
          rw [List.getElem_dropLast, List.getElem_tail]
          have hsub : p₁.length - 1 + 1 = p₁.length := by omega
          simpa [hsub] using hv.symm
        exact heq ▸ List.getElem_mem idx_lt
      exact absurd (hinter v hmem) (Nat.not_lt_zero _)
  | succ k ih =>
    intro hkm i j p hpos hnodup hinter
    have hk : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkm
    by_cases hmemk : (⟨k, hk⟩ : Fin m) ∈ p.vertices.tail.dropLast
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmemk
      have hvlen : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨Hom⟩ _ _ p
      have hdrop_len : p.vertices.tail.dropLast.length = p.length - 1 :=
        length_vertices_tail_dropLast p
      have hidx_vert : idx + 1 < p.vertices.length := by omega
      have hget_vert : p.vertices[idx + 1]'hidx_vert = ⟨k, hk⟩ := by
        have := hget
        rw [List.getElem_dropLast, List.getElem_tail] at this
        exact this
      obtain ⟨v, p₁, p₂, hp_comp, hp₁_len, hv_eq⟩ :=
        @Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length _ ⟨Hom⟩ _ _ p
          (idx + 1) hidx_vert
      have hv_k : v = ⟨k, hk⟩ := hv_eq.trans hget_vert
      subst hv_k
      have hlen_p : p.length = p₁.length + p₂.length := by
        rw [hp_comp]
        exact @Quiver.Path.length_comp _ ⟨Hom⟩ _ _ p₁ _ p₂
      have hp₁_pos : 0 < p₁.length := by omega
      have hp₂_pos : 0 < p₂.length := by omega
      subst hp_comp
      have hdrop_eq := vertices_tail_dropLast_comp p₁ p₂ hp₁_pos hp₂_pos
      rw [hdrop_eq] at hnodup hinter
      have hnodup₁' : p₁.vertices.tail.dropLast.Nodup :=
        (hnodup.of_append_left).of_append_left
      have hnodup₂' : p₂.vertices.tail.dropLast.Nodup := hnodup.of_append_right
      have hnotk₁ : (⟨k, hk⟩ : Fin m) ∉ p₁.vertices.tail.dropLast := by
        have hn12 : (p₁.vertices.tail.dropLast ++ [(⟨k, hk⟩ : Fin m)]).Nodup :=
          hnodup.of_append_left
        rw [List.nodup_append] at hn12
        intro hmem
        exact hn12.2.2 ⟨k, hk⟩ hmem ⟨k, hk⟩ (by simp) rfl
      have hnotk₂ : (⟨k, hk⟩ : Fin m) ∉ p₂.vertices.tail.dropLast := by
        have hn' : ([(⟨k, hk⟩ : Fin m)] ++ p₂.vertices.tail.dropLast).Nodup := by
          rw [List.append_assoc] at hnodup
          exact hnodup.of_append_right
        rw [List.nodup_append] at hn'
        intro hmem
        exact hn'.2.2 ⟨k, hk⟩ (by simp) ⟨k, hk⟩ hmem rfl
      have hinter₁ : ∀ w ∈ p₁.vertices.tail.dropLast, (w : ℕ) < k :=
        interior_lt_of_notMem hk (fun w hw ↦ hinter w (by simp [hw])) hnotk₁
      have hinter₂ : ∀ w ∈ p₂.vertices.tail.dropLast, (w : ℕ) < k :=
        interior_lt_of_notMem hk (fun w hw ↦ hinter w (by simp [hw])) hnotk₂
      have hp₁_mem : p₁ ∈ kleeneWalks Hom k i ⟨k, hk⟩ :=
        ih (Nat.le_of_lt hk) p₁ hp₁_pos hnodup₁' hinter₁
      have hp₂_mem : p₂ ∈ kleeneWalks Hom k ⟨k, hk⟩ j :=
        ih (Nat.le_of_lt hk) p₂ hp₂_pos hnodup₂' hinter₂
      exact (mem_kleeneWalks_succ_of_lt Hom hk i j (p₁.comp p₂)).mpr
        (Or.inr ⟨p₁, p₂, hp₁_mem, hp₂_mem, rfl⟩)
    · have hinter' : ∀ v ∈ p.vertices.tail.dropLast, (v : ℕ) < k :=
        interior_lt_of_notMem hk hinter hmemk
      exact (mem_kleeneWalks_succ_of_lt Hom hk i j p).mpr
        (Or.inl (ih (Nat.le_of_lt hk) p hpos hnodup hinter'))

/-- Every nontrivial simple path in a finite vertex set `Fin m` belongs to `kleeneWalks Hom m i j`.
-/
theorem isPath_mem_kleeneWalks {m : ℕ} {Hom : Fin m → Fin m → Type*} {i j : Fin m}
    {p : ArrowWalk Hom i j} (hp : p.IsPath) (hpos : 0 < p.length) :
    p ∈ kleeneWalks Hom m i j := by
  have hnodup : p.vertices.tail.dropLast.Nodup :=
    (isPath_def p |>.mp hp).tail.sublist (List.dropLast_sublist _)
  exact mem_kleeneWalks_of_interior_lt m le_rfl p hpos hnodup fun v _ ↦ v.isLt

/-- Every directed cycle in a finite vertex set `Fin m` belongs to `kleeneWalks Hom m i i`. -/
theorem isCycle_mem_kleeneWalks {m : ℕ} {Hom : Fin m → Fin m → Type*} {i : Fin m}
    {c : ArrowWalk Hom i i} (hc : c.IsCycle) :
    c ∈ kleeneWalks Hom m i i := by
  rw [isCycle_def] at hc
  have hnodup : c.vertices.tail.dropLast.Nodup := hc.2.sublist (List.dropLast_sublist _)
  exact mem_kleeneWalks_of_interior_lt m le_rfl c hc.1 hnodup fun v _ ↦ v.isLt

section WalkSetLabelsKleene

open scoped Pointwise

/-- At level `0`, `walkSetLabels l (kleeneWalks Hom 0 i j)` is the range of edge labels from `i`
to `j`. -/
theorem walkSetLabels_kleeneWalks_zero {m : ℕ} {M : Type*} [Monoid M]
    {Hom : Fin m → Fin m → Type*} (l : Assignment Hom M) (i j : Fin m) :
    walkSetLabels l (kleeneWalks Hom 0 i j) = Set.range (fun e : Hom i j ↦ l e) := by
  ext x
  simp only [mem_walkSetLabels, mem_kleeneWalks_zero, Set.mem_range]
  constructor
  · rintro ⟨p, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, (prodLabel_single l e).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨(nil i).cons e, ⟨e, rfl⟩, prodLabel_single l e⟩

/-- At successor level `k + 1` with `hk : k < m`, `walkSetLabels l (kleeneWalks Hom (k + 1) i j)`
is the union of the level-`k` label set and the pointwise product of level-`k` label sets through
vertex `k`. -/
theorem walkSetLabels_kleeneWalks_succ {m : ℕ} {M : Type*} [Monoid M]
    {Hom : Fin m → Fin m → Type*} (l : Assignment Hom M) {k : ℕ} (hk : k < m)
    (i j : Fin m) :
    walkSetLabels l (kleeneWalks Hom (k + 1) i j) =
      walkSetLabels l (kleeneWalks Hom k i j) ∪
        (walkSetLabels l (kleeneWalks Hom k i ⟨k, hk⟩) *
          walkSetLabels l (kleeneWalks Hom k ⟨k, hk⟩ j)) := by
  ext x
  simp only [mem_walkSetLabels, mem_kleeneWalks_succ_of_lt Hom hk i j, Set.mem_union,
    Set.mem_mul]
  constructor
  · rintro ⟨p, h | ⟨p₁, p₂, hp₁, hp₂, rfl⟩, rfl⟩
    · exact Or.inl ⟨p, h, rfl⟩
    · exact Or.inr ⟨prodLabel l p₁, ⟨p₁, hp₁, rfl⟩, prodLabel l p₂, ⟨p₂, hp₂, rfl⟩,
        (prodLabel_comp l p₁ p₂).symm⟩
  · rintro (⟨p, h, rfl⟩ | ⟨a, ⟨p₁, hp₁, rfl⟩, b, ⟨p₂, hp₂, rfl⟩, rfl⟩)
    · exact ⟨p, Or.inl h, rfl⟩
    · exact ⟨p₁.comp p₂, Or.inr ⟨p₁, p₂, hp₁, hp₂, rfl⟩, prodLabel_comp l p₁ p₂⟩

/-- For distinct vertices `i ≠ j`, every simple-path label from `i` to `j` belongs to the
level-`m` Kleene walk label set `walkSetLabels l (kleeneWalks Hom m i j)`. -/
theorem pathLabelSet_subset_walkSetLabels_kleeneWalks {m : ℕ} {M : Type*} [Monoid M]
    {Hom : Fin m → Fin m → Type*} (l : Assignment Hom M) {i j : Fin m} (hij : i ≠ j) :
    pathLabelSet l i j ⊆ walkSetLabels l (kleeneWalks Hom m i j) := by
  rintro x ⟨p, hp, rfl⟩
  have hpos : 0 < p.length := by
    cases p with
    | nil => exact absurd rfl hij
    | cons _ _ => simp
  exact ⟨p, isPath_mem_kleeneWalks hp hpos, rfl⟩

/-- Every cycle label at `i` belongs to the level-`m` Kleene walk label set
`walkSetLabels l (kleeneWalks Hom m i i)`. -/
theorem cycleLabelSet_subset_walkSetLabels_kleeneWalks {m : ℕ} {M : Type*} [Monoid M]
    {Hom : Fin m → Fin m → Type*} (l : Assignment Hom M) (i : Fin m) :
    cycleLabelSet l i ⊆ walkSetLabels l (kleeneWalks Hom m i i) :=
  fun _ ⟨c, hc, h⟩ ↦ ⟨c, isCycle_mem_kleeneWalks hc, h⟩

/-- Every Kleene walk label set `walkSetLabels l (kleeneWalks Hom k i j)` is contained in the
full walk label set `walkLabelSet l i j`. -/
theorem walkSetLabels_kleeneWalks_subset_walkLabelSet {m : ℕ} {M : Type*} [Monoid M]
    {Hom : Fin m → Fin m → Type*} (l : Assignment Hom M) (k : ℕ) (i j : Fin m) :
    walkSetLabels l (kleeneWalks Hom k i j) ⊆ walkLabelSet l i j :=
  fun _ ⟨p, _, hp⟩ ↦ ⟨p, hp⟩

end WalkSetLabelsKleene

end KleeneWalks

end ArrowWalk

namespace Set

section TwistedMul

variable {U : Type*} [Mul U]

/-- Twisted (conjugation) product `inv w * v * w` of two subsets `M₁ M₂ : Set U`. -/
@[expose] def twistedMul (inv : U → U) (M₁ M₂ : Set U) : Set U :=
  { x | ∃ v ∈ M₁, ∃ w ∈ M₂, x = inv w * v * w }

/-- Definitional unfolding of `Set.twistedMul`. -/
theorem twistedMul_def (inv : U → U) (M₁ M₂ : Set U) :
    twistedMul inv M₁ M₂ = { x | ∃ v ∈ M₁, ∃ w ∈ M₂, x = inv w * v * w } :=
  rfl

/-- Membership characterization for `Set.twistedMul`. -/
@[simp, grind =]
theorem mem_twistedMul (inv : U → U) (M₁ M₂ : Set U) (x : U) :
    x ∈ twistedMul inv M₁ M₂ ↔ ∃ v ∈ M₁, ∃ w ∈ M₂, x = inv w * v * w :=
  Iff.rfl

/-- `Set.twistedMul` is monotone in both set arguments. -/
@[gcongr]
theorem twistedMul_mono {inv : U → U} {M₁ M₁' M₂ M₂' : Set U}
    (h₁ : M₁ ⊆ M₁') (h₂ : M₂ ⊆ M₂') :
    twistedMul inv M₁ M₂ ⊆ twistedMul inv M₁' M₂' := by
  rintro x ⟨v, hv, w, hw, rfl⟩
  exact ⟨v, h₁ hv, w, h₂ hw, rfl⟩

/-- `Set.twistedMul` with `∅` on the left is `∅`. -/
@[simp, grind =]
theorem twistedMul_empty_left (inv : U → U) (M₂ : Set U) :
    twistedMul inv ∅ M₂ = ∅ := by
  ext x
  simp

/-- `Set.twistedMul` with `∅` on the right is `∅`. -/
@[simp, grind =]
theorem twistedMul_empty_right (inv : U → U) (M₁ : Set U) :
    twistedMul inv M₁ ∅ = ∅ := by
  ext x
  simp

/-- `Set.twistedMul` distributes over binary unions in its first argument. -/
theorem twistedMul_union_left (inv : U → U) (M₁ M₂ M₃ : Set U) :
    twistedMul inv (M₁ ∪ M₂) M₃ = twistedMul inv M₁ M₃ ∪ twistedMul inv M₂ M₃ := by
  ext x
  simp only [mem_twistedMul, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, w, hw, rfl⟩
    · exact Or.inl ⟨v, hv, w, hw, rfl⟩
    · exact Or.inr ⟨v, hv, w, hw, rfl⟩
  · rintro (⟨v, hv, w, hw, rfl⟩ | ⟨v, hv, w, hw, rfl⟩)
    · exact ⟨v, Or.inl hv, w, hw, rfl⟩
    · exact ⟨v, Or.inr hv, w, hw, rfl⟩

/-- `Set.twistedMul` on `{1}` and `{1}` equals `{1}` whenever `inv 1 = 1`. -/
@[simp, grind =]
theorem twistedMul_singleton_one {U : Type*} [MulOneClass U] {inv : U → U}
    (hinv : inv 1 = 1) :
    twistedMul inv ({1} : Set U) ({1} : Set U) = {1} := by
  ext x
  simp [hinv]

end TwistedMul

end Set

namespace ArrowWalk

open TauCeti (Assignment ArrowWalk)
open TauCeti.ArrowWalk (nil cons isCycle_def vertices_cons vertices_nil)

section Witness

/-- Two-vertex directed cycle arrow family on `Fin 2`. -/
@[expose] def twoVertexHom : Fin 2 → Fin 2 → Type
  | 0, 1 => Unit
  | 1, 0 => Unit
  | _, _ => Empty

/-- Every arc type `twoVertexHom u v` is finite. -/
instance instFiniteTwoVertexHom (u v : Fin 2) : Finite (twoVertexHom u v) := by
  fin_cases u <;> fin_cases v
  · exact inferInstanceAs (Finite Empty)
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Empty)

/-- Multiplicative `ℕ`-valued edge assignment on `twoVertexHom`. -/
@[expose] def twoVertexLabel : Assignment twoVertexHom (Multiplicative ℕ)
  | 0, 1, () => Multiplicative.ofAdd 1
  | 1, 0, () => Multiplicative.ofAdd 2
  | 0, 0, e | 1, 1, e => Empty.elim e

open scoped Pointwise in
/-- Concrete two-vertex digraph witness exercising `kleeneWalks`, `finite_kleeneWalks`,
`isPath_or_exists_cycle_decomp`, `isCycle_mem_kleeneWalks`, and
`walkSetLabels_kleeneWalks_succ`. -/
theorem twoVertex_witness :
    (kleeneWalks twoVertexHom 2 0 0).Finite ∧
      (∀ p : ArrowWalk twoVertexHom 0 0,
        p.IsPath ∨
          ∃ (v : Fin 2) (p₁ : ArrowWalk twoVertexHom 0 v)
            (p₂ : ArrowWalk twoVertexHom v v) (p₃ : ArrowWalk twoVertexHom v 0),
            p₂.IsCycle ∧ p₃.IsPath ∧ p = p₁.comp (p₂.comp p₃)) ∧
      cons (t := (1 : Fin 2)) ((nil 0).cons ()) () ∈
        kleeneWalks twoVertexHom 2 0 0 ∧
      Multiplicative.ofAdd (3 : ℕ) ∈
        walkSetLabels twoVertexLabel (kleeneWalks twoVertexHom 2 0 0) := by
  let e01 : twoVertexHom 0 1 := ()
  let e10 : twoVertexHom 1 0 := ()
  have hcyc : (((nil 0).cons e01).cons e10).IsCycle := by
    rw [isCycle_def, vertices_cons, vertices_cons, vertices_nil]
    decide
  refine ⟨finite_kleeneWalks twoVertexHom 2 0 0, fun p ↦ isPath_or_exists_cycle_decomp p,
    isCycle_mem_kleeneWalks hcyc, ?_⟩
  have hk1 : (1 : ℕ) < 2 := by decide
  rw [walkSetLabels_kleeneWalks_succ twoVertexLabel hk1 0 0]
  refine Or.inr ?_
  rw [Set.mem_mul]
  have h01 : Multiplicative.ofAdd (1 : ℕ) ∈
      walkSetLabels twoVertexLabel (kleeneWalks twoVertexHom 1 0 1) := by
    refine ⟨(nil 0).cons e01, ?_, ?_⟩
    · exact kleeneWalks_mono (by decide : 0 ≤ 1) ⟨e01, rfl⟩
    · exact prodLabel_single twoVertexLabel e01
  have h10 : Multiplicative.ofAdd (2 : ℕ) ∈
      walkSetLabels twoVertexLabel (kleeneWalks twoVertexHom 1 1 0) := by
    refine ⟨(nil 1).cons e10, ?_, ?_⟩
    · exact kleeneWalks_mono (by decide : 0 ≤ 1) ⟨e10, rfl⟩
    · exact prodLabel_single twoVertexLabel e10
  exact ⟨_, h01, _, h10, rfl⟩

end Witness

end ArrowWalk

namespace TauCeti.ArrowWalk

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
export _root_.ArrowWalk (prodLabel prodLabel_def prodLabel_nil prodLabel_cons prodLabel_single
  prodLabel_comp walkSetLabels walkSetLabels_def mem_walkSetLabels walkSetLabels_union
  walkSetLabels_mono walkLabelSet walkLabelSet_def mem_walkLabelSet
  walkLabelSet_eq_walkSetLabels_univ pathLabelSet pathLabelSet_def mem_pathLabelSet
  pathLabelSet_subset_walkLabelSet cycleLabelSet cycleLabelSet_def mem_cycleLabelSet
  cycleLabelSet_subset_walkLabelSet isPath_or_exists_cycle_decomp kleeneWalks kleeneWalks_def
  mem_kleeneWalks_zero mem_kleeneWalks_succ_of_lt mem_kleeneWalks_succ_of_le
  kleeneWalks_subset_succ kleeneWalks_mono length_pos_of_mem_kleeneWalks
  length_le_two_pow_of_mem_kleeneWalks finite_kleeneWalks isPath_mem_kleeneWalks
  isCycle_mem_kleeneWalks walkSetLabels_kleeneWalks_zero walkSetLabels_kleeneWalks_succ
  twoVertexHom twoVertexLabel twoVertex_witness)

end TauCeti.ArrowWalk
