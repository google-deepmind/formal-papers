/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Acyclic

import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Critical Walks, Longest-Walk Weights, and Topological Dynamic Programming on Acyclic Digraphs

This module develops vertex-weighted directed walks, walk finiteness, critical (maximum-weight)
walks, `WithBot`-valued and finite-valued longest-walk weights, list-based topological orderings,
and single-source topological dynamic-programming relaxations on directed acyclic graphs, proved
unconditionally under standard Lean axioms atop `PaperLib.Combinatorics.Digraph.Acyclic` and
`TauCeti.Combinatorics.Quiver.BoundedPaths`:

1. **Vertex-weighted walks (`Digraph.walkVertexWeight`)**: monotonicity, nonnegativity, subdigraph
   pushforward `Digraph.mapArrowWalkOfLe`, and single-arc subdivision bounds.
2. **Walk finiteness**: `Digraph.IsAcyclic.length_arrowWalk_lt_card` and
   `Digraph.IsAcyclic.finite_arrowWalk` via `TauCeti.Quiver.finite_boundedPaths`.
3. **Critical walks and longest-walk invariants**: `Digraph.IsCriticalWalk`,
   `Digraph.longestWalkWeight : WithBot R`, `Digraph.criticalWalkWeight : R`, attainment, and
   monotonicity under subdigraph inclusion, vertex-weight dominance, and arc subdivision.
4. **Topological orderings and longest-path dynamic programming**: `Digraph.IsTopologicalOrder`,
   `Digraph.isAcyclic_iff_exists_isTopologicalOrder`, and head- and tail-weighted relaxations
   `Digraph.topoLongestDist` and `Digraph.topoTailLongestDist`.

## Main definitions

- `Digraph.walkVertexWeight`, `Digraph.mapArrowWalkOfLe`: total vertex weight of a directed walk
  and subdigraph pushforward.
- `Digraph.IsCriticalWalk`, `Digraph.longestWalkWeight`, `Digraph.criticalWalkWeight`: critical
  walks, extended `WithBot R` longest-walk weights, and finite `R`-valued critical-walk weights.
- `Digraph.IsTopologicalOrder`, `Digraph.topoInitDist`, `Digraph.topoRelaxStep`,
  `Digraph.topoLongestDist`, `Digraph.topoTailRelaxStep`, `Digraph.topoTailLongestDist`:
  list-based topological orderings and head- and tail-weighted dynamic-programming relaxations.

## Main results

- `Digraph.walkVertexWeight_mono_weight`, `Digraph.walkVertexWeight_nonneg`,
  `Digraph.reflTransGen_of_subdivide`, `Digraph.exists_arrowWalk_of_subdivide`: weight monotonicity
  and single-arc subdivision lower bounds.
- `Digraph.IsAcyclic.length_arrowWalk_lt_card`, `Digraph.IsAcyclic.finite_arrowWalk`: strict
  walk-length bound and walk-space finiteness on finite acyclic digraphs.
- `Digraph.longestWalkWeight_eq_bot_iff`, `Digraph.coe_criticalWalkWeight`,
  `Digraph.exists_isCriticalWalk`, `Digraph.isCriticalWalk_iff_walkVertexWeight_eq`,
  `Digraph.criticalWalkWeight_mono_subdigraph`, `Digraph.criticalWalkWeight_mono_weight`,
  `Digraph.criticalWalkWeight_le_of_subdivide`: extremal characterizations, attainment, and
  monotonicity of critical-walk weights.
- `Digraph.isAcyclic_iff_exists_isTopologicalOrder`,
  `Digraph.topoLongestDist_eq_longestWalkWeight`,
  `Digraph.topoTailLongestDist_add_eq_longestWalkWeight`,
  `Digraph.topoTailLongestDist_eq_longestWalkWeight`,
  `Digraph.foldl_topoTailRelaxStep_topoInitDist_eq_longestWalkWeight`: topological sort
  characterization and exactness of single-source dynamic-programming relaxations.

## Implementation notes

When `t` is unreachable from `s`, `Digraph.longestWalkWeight` evaluates to `⊥ : WithBot R` without
totalized default values in `R`, whereas `Digraph.criticalWalkWeight` requires
`Relation.ReflTransGen D.Adj s t` and coerces to `Digraph.longestWalkWeight` via
`Digraph.coe_criticalWalkWeight`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to
  Algorithms*][cormen2009] (2009), 3rd ed., MIT Press, Sections 22.2 and 24.2,
  ISBN 978-0-262-03384-8.
* Kennedy A. G. Araújo, Ernesto G. Birgin, Débora P. Ronconi, *Local search and trajectory
  metaheuristics for the flexible job shop scheduling problem with sequencing flexibility and
  position-based learning effect*, arXiv:2403.16787 (2024) (source licensed under CC BY 4.0).

## Tags

directed acyclic graph, critical path, longest path, topological sort, dynamic programming
-/

public section

open Function Relation

namespace Digraph

universe u v

section WalkVertexWeight
variable {V : Type u} {R : Type v}

/-- Total vertex weight of a directed walk `p` in `D`, summing `w` over `p.vertices`. -/
@[expose] def walkVertexWeight (D : Digraph V) [AddCommMonoid R] (w : V → R) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : R := (p.vertices.map w).sum

lemma walkVertexWeight_def (D : Digraph V) [AddCommMonoid R] (w : V → R) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : D.walkVertexWeight w p = (p.vertices.map w).sum := rfl

@[simp, grind =] theorem walkVertexWeight_nil (D : Digraph V) [AddCommMonoid R] (w : V → R)
    (s : V) : D.walkVertexWeight w (.nil s) = w s := by simp [walkVertexWeight_def]

@[simp, grind =] theorem walkVertexWeight_cons (D : Digraph V) [AddCommMonoid R] (w : V → R)
    {s u v : V} (p : TauCeti.ArrowWalk D.AdjHom s u) (e : D.AdjHom u v) :
    D.walkVertexWeight w (p.cons e) = D.walkVertexWeight w p + w v := by simp [walkVertexWeight_def]

/-- Pointwise vertex-weight dominance along `p.vertices` preserves `walkVertexWeight` order. -/
theorem walkVertexWeight_mono_weight (D : Digraph V) [AddCommMonoid R] [Preorder R]
    [AddLeftMono R] {w₁ w₂ : V → R} {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hw : ∀ x ∈ p.vertices, w₁ x ≤ w₂ x) :
    D.walkVertexWeight w₁ p ≤ D.walkVertexWeight w₂ p := by
  rw [walkVertexWeight_def, walkVertexWeight_def]
  revert hw
  induction p.vertices with
  | nil => intro _; exact le_rfl
  | cons x l ih =>
    intro hw; simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hw x List.mem_cons_self) (ih fun y hy ↦ hw y (List.mem_cons_of_mem x hy))

/-- Nonnegativity of `walkVertexWeight` when all visited vertices of `p` have nonnegative weight. -/
theorem walkVertexWeight_nonneg (D : Digraph V) [AddCommMonoid R] [Preorder R] [AddLeftMono R]
    {w : V → R} {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hw : ∀ x ∈ p.vertices, 0 ≤ w x) : 0 ≤ D.walkVertexWeight w p :=
  List.sum_nonneg <| by simpa only [List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using hw

/-- Push a directed walk forward along a spanning subdigraph inclusion `D₁ ≤ D₂`. -/
@[expose] def mapArrowWalkOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) : TauCeti.ArrowWalk D₂.AdjHom s t :=
  Hom.mapArrowWalk ⟨id, @hle⟩ p

lemma mapArrowWalkOfLe_def {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) :
    mapArrowWalkOfLe hle p = Hom.mapArrowWalk ⟨id, @hle⟩ p := rfl

@[simp] theorem length_mapArrowWalkOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) : (mapArrowWalkOfLe hle p).length = p.length :=
  Hom.length_mapArrowWalk ⟨id, @hle⟩ p

@[simp] theorem vertices_mapArrowWalkOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) : (mapArrowWalkOfLe hle p).vertices = p.vertices :=
  (Hom.vertices_mapArrowWalk ⟨id, @hle⟩ p).trans (List.map_id _)

@[simp] theorem walkVertexWeight_mapArrowWalkOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    [AddCommMonoid R] (w : V → R) {s t : V} (p : TauCeti.ArrowWalk D₁.AdjHom s t) :
    D₂.walkVertexWeight w (mapArrowWalkOfLe hle p) = D₁.walkVertexWeight w p := by
  simp [walkVertexWeight_def]

/-- Reachability transfers from `D₁` to `D₂` when every arc of `D₁` either lies in `D₂` or equals a
fixed arc `(a, b)` subdivided in `D₂` into `(a, m)` followed by `(m, b)`. -/
theorem reflTransGen_of_subdivide {D₁ D₂ : Digraph V} {a b m : V}
    (ham : D₂.Adj a m) (hmb : D₂.Adj m b)
    (hsub : ∀ x y, D₁.Adj x y → (x = a ∧ y = b) ∨ D₂.Adj x y) {s t : V}
    (hreach : ReflTransGen D₁.Adj s t) : ReflTransGen D₂.Adj s t := by
  induction hreach with
  | refl => exact .refl
  | tail _ hxy ih =>
    rcases hsub _ _ hxy with ⟨rfl, rfl⟩ | hxy₂
    · exact (ih.tail ham).tail hmb
    · exact ih.tail hxy₂

/-- **Single-arc subdivision walk-weight lower bound**: if every arc of `D₁` either belongs to `D₂`
or equals `(a, b)` with `D₂.Adj a m` and `D₂.Adj m b`, and if `0 ≤ w₂ m` while `w₁ x ≤ w₂ x` on all
vertices of `p`, then `D₂` admits a walk from `s` to `t` of weight at least `walkVertexWeight`. -/
theorem exists_arrowWalk_of_subdivide {D₁ D₂ : Digraph V} {a b m : V}
    (ham : D₂.Adj a m) (hmb : D₂.Adj m b)
    (hsub : ∀ x y, D₁.Adj x y → (x = a ∧ y = b) ∨ D₂.Adj x y)
    [AddCommMonoid R] [Preorder R] [AddLeftMono R] {w₁ w₂ : V → R} {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) (hm : 0 ≤ w₂ m)
    (hw : ∀ x ∈ p.vertices, w₁ x ≤ w₂ x) :
    ∃ q : TauCeti.ArrowWalk D₂.AdjHom s t,
      D₁.walkVertexWeight w₁ p ≤ D₂.walkVertexWeight w₂ q := by
  induction p with
  | nil => exact ⟨.nil s, by simpa only [walkVertexWeight_nil] using hw s (by simp)⟩
  | @cons u v p' e ih =>
    let p₀ : TauCeti.ArrowWalk D₁.AdjHom s u := p'
    have hmem : (p₀.cons e).vertices = p₀.vertices ++ [v] :=
      (TauCeti.ArrowWalk.vertices_cons p₀ e).trans List.concat_eq_append
    have hp₀ : ∀ x ∈ p₀.vertices, w₁ x ≤ w₂ x :=
      fun x hx ↦ hw x (hmem ▸ List.mem_append.mpr (.inl hx))
    have hv : w₁ v ≤ w₂ v := hw v (hmem ▸ List.mem_append.mpr (.inr (List.mem_singleton_self v)))
    obtain ⟨q', hq'⟩ := ih hp₀
    rcases hsub u v e.down with ⟨rfl, rfl⟩ | huv₂
    · refine ⟨(q'.cons ⟨ham⟩).cons ⟨hmb⟩, ?_⟩
      change D₁.walkVertexWeight w₁ (p₀.cons e) ≤ _
      simp only [walkVertexWeight_cons]
      exact add_le_add (hq'.trans (le_add_of_nonneg_right hm)) hv
    · refine ⟨q'.cons ⟨huv₂⟩, ?_⟩
      change D₁.walkVertexWeight w₁ (p₀.cons e) ≤ _
      simpa only [walkVertexWeight_cons] using add_le_add hq' hv

end WalkVertexWeight

section FiniteAcyclicWalks
variable {V : Type u}

/-- Every directed walk in an acyclic digraph on `[Fintype V]` has length `< Fintype.card V`. -/
theorem IsAcyclic.length_arrowWalk_lt_card [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) : p.length < Fintype.card V := by
  have hle : p.vertices.length ≤ Fintype.card V :=
    ((TauCeti.ArrowWalk.isPath_def p).mp (hD.isPath_arrowWalk p)).length_le_card
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p
  omega

/-- On `[Finite V]`, an acyclic digraph `D` has finitely many walks from `s` to `t`. -/
theorem IsAcyclic.finite_arrowWalk [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (s t : V) :
    Finite (TauCeti.ArrowWalk D.AdjHom s t) := by
  cases nonempty_fintype V
  have hin : ∀ b : V, Finite (Σ c : V, D.AdjHom c b) := fun _ ↦ Finite.instSigma
  have hbp := @TauCeti.Quiver.finite_boundedPaths V ⟨D.AdjHom⟩ hin (Nat.card V) s t
  exact @Finite.of_injective _ _ hbp
    (fun p ↦ ⟨p, (hD.length_arrowWalk_lt_card p).le.trans_eq Nat.card_eq_fintype_card.symm⟩)
    fun _ _ h ↦ congrArg Subtype.val h

end FiniteAcyclicWalks

section CriticalWalks
variable {V : Type u} {R : Type v}

/-- A directed walk `p` from `s` to `t` in `D` is *critical* with respect to `w` if its vertex
weight dominates that of every directed walk from `s` to `t` in `D`. -/
@[expose] def IsCriticalWalk (D : Digraph V) [AddCommMonoid R] [Preorder R] (w : V → R) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : Prop :=
  ∀ q : TauCeti.ArrowWalk D.AdjHom s t, D.walkVertexWeight w q ≤ D.walkVertexWeight w p

lemma isCriticalWalk_def (D : Digraph V) [AddCommMonoid R] [Preorder R] (w : V → R) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    D.IsCriticalWalk w p =
      ∀ q : TauCeti.ArrowWalk D.AdjHom s t, D.walkVertexWeight w q ≤ D.walkVertexWeight w p := rfl

theorem isCriticalWalk_iff {D : Digraph V} [AddCommMonoid R] [Preorder R]
    {w : V → R} {s t : V} {p : TauCeti.ArrowWalk D.AdjHom s t} :
    D.IsCriticalWalk w p ↔
      ∀ q : TauCeti.ArrowWalk D.AdjHom s t, D.walkVertexWeight w q ≤ D.walkVertexWeight w p := .rfl

/-- Extended maximum vertex weight in `WithBot R` over all directed walks from `s` to `t` in a
finite acyclic digraph `D`, equal to `⊥` when `t` is unreachable from `s`. -/
@[expose] noncomputable def longestWalkWeight [Finite V] (D : Digraph V) (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] (w : V → R) (s t : V) : WithBot R :=
  let ft : Fintype (TauCeti.ArrowWalk D.AdjHom s t) := @Fintype.ofFinite _ (hD.finite_arrowWalk s t)
  (@Finset.univ _ ft).sup fun p ↦ ((D.walkVertexWeight w p : R) : WithBot R)

/-- Universal upper-bound characterization of `Digraph.longestWalkWeight`. -/
theorem longestWalkWeight_le_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] {w : V → R} {s t : V} {x : WithBot R} :
    D.longestWalkWeight hD w s t ≤ x ↔
      ∀ p : TauCeti.ArrowWalk D.AdjHom s t, ((D.walkVertexWeight w p : R) : WithBot R) ≤ x := by
  simp only [longestWalkWeight, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

/-- Every directed walk `p` from `s` to `t` has coerced weight at most `longestWalkWeight`. -/
theorem coe_walkVertexWeight_le_longestWalkWeight [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] (w : V → R) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    ((D.walkVertexWeight w p : R) : WithBot R) ≤ D.longestWalkWeight hD w s t :=
  (longestWalkWeight_le_iff hD).mp le_rfl p

/-- `D.longestWalkWeight hD w s t` equals `⊥` if and only if `t` is not reachable from `s` in `D`.
-/
@[simp, grind =] theorem longestWalkWeight_eq_bot_iff [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) [AddCommMonoid R] [LinearOrder R] {w : V → R} {s t : V} :
    D.longestWalkWeight hD w s t = ⊥ ↔ ¬ ReflTransGen D.Adj s t := by
  rw [← le_bot_iff, longestWalkWeight_le_iff, ← nonempty_arrowWalk_iff_reflTransGen]
  exact ⟨fun h ⟨p⟩ ↦ WithBot.coe_ne_bot (le_bot_iff.mp (h p)), fun h p ↦ (h ⟨p⟩).elim⟩

/-- `D.longestWalkWeight hD w s t` is not `⊥` if and only if `t` is reachable from `s` in `D`. -/
theorem longestWalkWeight_ne_bot_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] {w : V → R} {s t : V} :
    D.longestWalkWeight hD w s t ≠ ⊥ ↔ ReflTransGen D.Adj s t :=
  (longestWalkWeight_eq_bot_iff hD).not.trans Classical.not_not

/-- Monotonicity of `longestWalkWeight` under spanning subdigraph inclusion `D₁ ≤ D₂`. -/
theorem longestWalkWeight_mono_subdigraph [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) [AddCommMonoid R] [LinearOrder R]
    (w : V → R) (s t : V) :
    D₁.longestWalkWeight hD₁ w s t ≤ D₂.longestWalkWeight hD₂ w s t :=
  (longestWalkWeight_le_iff hD₁).mpr fun p ↦ by
    rw [← walkVertexWeight_mapArrowWalkOfLe hle]
    exact coe_walkVertexWeight_le_longestWalkWeight hD₂ w (mapArrowWalkOfLe hle p)

/-- Maximum vertex weight in `R` over the nonempty finite type of directed walks from `s` to `t` in
a finite acyclic digraph `D` when `t` is reachable from `s`. -/
@[expose] noncomputable def criticalWalkWeight [Finite V] (D : Digraph V) (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] (w : V → R) {s t : V}
    (hreach : ReflTransGen D.Adj s t) : R :=
  let ft : Fintype (TauCeti.ArrowWalk D.AdjHom s t) := @Fintype.ofFinite _ (hD.finite_arrowWalk s t)
  have hne : Nonempty (TauCeti.ArrowWalk D.AdjHom s t) :=
    nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  (@Finset.univ _ ft).sup' (@Finset.univ_nonempty _ ft hne) (D.walkVertexWeight w)

/-- Coercing `D.criticalWalkWeight hD w hreach` into `WithBot R` recovers `D.longestWalkWeight`. -/
@[simp, grind =] theorem coe_criticalWalkWeight [Finite V] (D : Digraph V) (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] (w : V → R) {s t : V}
    (hreach : ReflTransGen D.Adj s t) :
    ((D.criticalWalkWeight hD w hreach : R) : WithBot R) = D.longestWalkWeight hD w s t := by
  rw [criticalWalkWeight, longestWalkWeight, Finset.coe_sup']; rfl

/-- Every directed walk from `s` to `t` has vertex weight at most `criticalWalkWeight`. -/
theorem walkVertexWeight_le_criticalWalkWeight [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] (w : V → R) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hreach : ReflTransGen D.Adj s t) :
    D.walkVertexWeight w p ≤ D.criticalWalkWeight hD w hreach := by
  rw [← WithBot.coe_le_coe, coe_criticalWalkWeight]
  exact coe_walkVertexWeight_le_longestWalkWeight hD w p

/-- Upper-bound characterization of `Digraph.criticalWalkWeight`. -/
theorem criticalWalkWeight_le_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] {w : V → R} {s t : V}
    (hreach : ReflTransGen D.Adj s t) {r : R} :
    D.criticalWalkWeight hD w hreach ≤ r ↔
      ∀ p : TauCeti.ArrowWalk D.AdjHom s t, D.walkVertexWeight w p ≤ r := by
  rw [← WithBot.coe_le_coe, coe_criticalWalkWeight, longestWalkWeight_le_iff]
  exact forall_congr' fun _ ↦ WithBot.coe_le_coe

/-- Lower-bound characterization of `Digraph.criticalWalkWeight` via existence of a witness walk. -/
theorem le_criticalWalkWeight_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] {w : V → R} {s t : V}
    (hreach : ReflTransGen D.Adj s t) {r : R} :
    r ≤ D.criticalWalkWeight hD w hreach ↔
      ∃ p : TauCeti.ArrowWalk D.AdjHom s t, r ≤ D.walkVertexWeight w p := by
  let ft : Fintype (TauCeti.ArrowWalk D.AdjHom s t) := @Fintype.ofFinite _ (hD.finite_arrowWalk s t)
  have hne : Nonempty (TauCeti.ArrowWalk D.AdjHom s t) :=
    nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  simpa only [criticalWalkWeight, Finset.mem_univ, true_and] using
    Finset.le_sup'_iff (s := @Finset.univ _ ft) (@Finset.univ_nonempty _ ft hne)
      (f := D.walkVertexWeight w) (a := r)

/-- Every reachable pair `(s, t)` in a finite acyclic digraph admits a critical walk. -/
theorem exists_isCriticalWalk [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] (w : V → R) {s t : V}
    (hreach : ReflTransGen D.Adj s t) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom s t, D.IsCriticalWalk w p := by
  obtain ⟨p, hp⟩ :=
    (le_criticalWalkWeight_iff hD hreach (r := D.criticalWalkWeight hD w hreach)).mp le_rfl
  exact ⟨p, fun q ↦ (walkVertexWeight_le_criticalWalkWeight hD w q hreach).trans hp⟩

/-- Every critical walk from `s` to `t` attains `D.criticalWalkWeight hD w hreach`. -/
theorem IsCriticalWalk.walkVertexWeight_eq [Finite V] {D : Digraph V} {w : V → R}
    [AddCommMonoid R] [LinearOrder R] {s t : V} {p : TauCeti.ArrowWalk D.AdjHom s t}
    (hp : D.IsCriticalWalk w p) (hD : D.IsAcyclic) (hreach : ReflTransGen D.Adj s t) :
    D.walkVertexWeight w p = D.criticalWalkWeight hD w hreach :=
  le_antisymm (walkVertexWeight_le_criticalWalkWeight hD w p hreach)
    ((criticalWalkWeight_le_iff hD hreach).mpr hp)

/-- On a finite acyclic digraph, a walk from `s` to `t` is critical if and only if its vertex weight
equals `D.criticalWalkWeight hD w hreach`. -/
theorem isCriticalWalk_iff_walkVertexWeight_eq [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] {w : V → R} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hreach : ReflTransGen D.Adj s t) :
    D.IsCriticalWalk w p ↔ D.walkVertexWeight w p = D.criticalWalkWeight hD w hreach :=
  ⟨fun hp ↦ hp.walkVertexWeight_eq hD hreach,
    fun heq q ↦ heq ▸ walkVertexWeight_le_criticalWalkWeight hD w q hreach⟩

/-- Monotonicity of `criticalWalkWeight` under spanning subdigraph inclusion `D₁ ≤ D₂`. -/
theorem criticalWalkWeight_mono_subdigraph [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) [AddCommMonoid R] [LinearOrder R]
    (w : V → R) {s t : V} (hreach : ReflTransGen D₁.Adj s t) :
    D₁.criticalWalkWeight hD₁ w hreach ≤
      D₂.criticalWalkWeight hD₂ w (ReflTransGen.mono hle s t hreach) := by
  rw [← WithBot.coe_le_coe, coe_criticalWalkWeight, coe_criticalWalkWeight]
  exact longestWalkWeight_mono_subdigraph hle hD₁ hD₂ w s t

/-- Monotonicity of `criticalWalkWeight` with respect to pointwise vertex-weight dominance. -/
theorem criticalWalkWeight_mono_weight [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    [AddCommMonoid R] [LinearOrder R] [AddLeftMono R] {w₁ w₂ : V → R}
    (hw : ∀ v : V, w₁ v ≤ w₂ v) {s t : V} (hreach : ReflTransGen D.Adj s t) :
    D.criticalWalkWeight hD w₁ hreach ≤ D.criticalWalkWeight hD w₂ hreach :=
  (criticalWalkWeight_le_iff hD hreach).mpr fun p ↦
    (D.walkVertexWeight_mono_weight p fun x _ ↦ hw x).trans
      (walkVertexWeight_le_criticalWalkWeight hD w₂ p hreach)

/-- Nonnegative single-arc subdivision does not decrease `criticalWalkWeight`. -/
theorem criticalWalkWeight_le_of_subdivide [Finite V] {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) {a b m : V}
    (ham : D₂.Adj a m) (hmb : D₂.Adj m b)
    (hsub : ∀ x y, D₁.Adj x y → (x = a ∧ y = b) ∨ D₂.Adj x y)
    [AddCommMonoid R] [LinearOrder R] [AddLeftMono R] {w₁ w₂ : V → R}
    (hm : 0 ≤ w₂ m) (hw : ∀ v : V, w₁ v ≤ w₂ v) {s t : V}
    (hreach : ReflTransGen D₁.Adj s t) :
    D₁.criticalWalkWeight hD₁ w₁ hreach ≤
      D₂.criticalWalkWeight hD₂ w₂ (reflTransGen_of_subdivide ham hmb hsub hreach) :=
  (criticalWalkWeight_le_iff hD₁ hreach).mpr fun p ↦ by
    obtain ⟨q, hq⟩ := exists_arrowWalk_of_subdivide ham hmb hsub p hm fun x _ ↦ hw x
    exact hq.trans (walkVertexWeight_le_criticalWalkWeight hD₂ w₂ q _)

end CriticalWalks

section TopologicalDP
variable {V : Type u} {R : Type v}

/-- A duplicate-free list `U : List V` enumerating all vertices of `V` is a *topological ordering*
of `D` if every directed arc `D.Adj U[i] U[j]` satisfies `i < j`. -/
@[expose] def IsTopologicalOrder (D : Digraph V) (U : List V) : Prop :=
  U.Nodup ∧ (∀ v : V, v ∈ U) ∧
    ∀ ⦃i j : ℕ⦄ (hi : i < U.length) (hj : j < U.length), D.Adj U[i] U[j] → i < j

lemma isTopologicalOrder_def (D : Digraph V) (U : List V) :
    D.IsTopologicalOrder U = (U.Nodup ∧ (∀ v : V, v ∈ U) ∧
      ∀ ⦃i j : ℕ⦄ (hi : i < U.length) (hj : j < U.length), D.Adj U[i] U[j] → i < j) := rfl

theorem isTopologicalOrder_iff {D : Digraph V} {U : List V} :
    D.IsTopologicalOrder U ↔ U.Nodup ∧ (∀ v : V, v ∈ U) ∧
      ∀ ⦃i j : ℕ⦄ (hi : i < U.length) (hj : j < U.length), D.Adj U[i] U[j] → i < j := .rfl

theorem IsTopologicalOrder.nodup {D : Digraph V} {U : List V} (hU : D.IsTopologicalOrder U) :
    U.Nodup := hU.1

theorem IsTopologicalOrder.mem {D : Digraph V} {U : List V} (hU : D.IsTopologicalOrder U)
    (v : V) : v ∈ U := hU.2.1 v

theorem IsTopologicalOrder.lt_of_adj {D : Digraph V} {U : List V} (hU : D.IsTopologicalOrder U)
    {i j : ℕ} (hi : i < U.length) (hj : j < U.length) (hadj : D.Adj U[i] U[j]) : i < j :=
  hU.2.2 hi hj hadj

/-- Every topological ordering `U` of a finite digraph `D` has length `Fintype.card V`. -/
theorem IsTopologicalOrder.length_eq_card [Fintype V] {D : Digraph V} {U : List V}
    (hU : D.IsTopologicalOrder U) : U.length = Fintype.card V := by
  classical
  have htoFinset : U.toFinset = Finset.univ := Finset.ext fun v ↦ by simp [hU.mem v]
  rw [← List.toFinset_card_of_nodup hU.nodup, htoFinset, Finset.card_univ]

/-- Any digraph admitting a topological ordering `U` is acyclic. -/
theorem IsTopologicalOrder.isAcyclic {D : Digraph V} {U : List V} (hU : D.IsTopologicalOrder U) :
    D.IsAcyclic := by
  have htr : ∀ {u v : V}, TransGen D.Adj u v →
      ∀ {i j : ℕ} (hi : i < U.length) (hj : j < U.length), U[i] = u → U[j] = v → i < j := by
    intro u v ht
    induction ht with
    | single hadj => intro i j hi hj rfl rfl; exact hU.lt_of_adj hi hj hadj
    | @tail w z _ hwz ih =>
      intro i j hi hj hui hvj
      obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp (hU.mem w)
      exact (ih hi hk hui hwk).trans (hU.lt_of_adj hk hj (hwk.symm ▸ hvj.symm ▸ hwz))
  intro v hvv
  obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp (hU.mem v)
  exact Nat.lt_irrefl i (htr hvv hi hi hvi hvi)

/-- **Topological sort characterization**: a digraph `D` on a finite vertex type `V` is acyclic if
and only if `D` admits a topological ordering `U : List V`. -/
theorem isAcyclic_iff_exists_isTopologicalOrder [Finite V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ U : List V, D.IsTopologicalOrder U := by
  refine ⟨fun hD ↦ ?_, fun ⟨_, hU⟩ ↦ hU.isAcyclic⟩
  cases nonempty_fintype V
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hD
  refine ⟨(List.finRange (Fintype.card V)).map σ.symm,
    (List.nodup_finRange _).map σ.symm.injective,
    fun v ↦ List.mem_map.mpr ⟨σ v, List.mem_finRange _, σ.symm_apply_apply v⟩, ?_⟩
  intro i j hi hj hadj
  simp only [List.getElem_map, List.getElem_finRange] at hadj
  simpa [Fin.lt_def] using hσ hadj

/-- Initial vertex-distance table from `s`, setting `d s = (w s : WithBot R)` and `⊥` elsewhere. -/
@[expose] def topoInitDist [DecidableEq V] (w : V → R) (s : V) : V → WithBot R :=
  fun v ↦ if v = s then ((w s : R) : WithBot R) else ⊥

lemma topoInitDist_def [DecidableEq V] (w : V → R) (s : V) :
    topoInitDist w s = fun v ↦ if v = s then ((w s : R) : WithBot R) else ⊥ := rfl

@[simp, grind =] theorem topoInitDist_self [DecidableEq V] (w : V → R) (s : V) :
    topoInitDist w s s = ((w s : R) : WithBot R) := by simp [topoInitDist_def]

@[simp] theorem topoInitDist_of_ne [DecidableEq V] (w : V → R) {s v : V} (hne : v ≠ s) :
    topoInitDist w s v = ⊥ := by simp [topoInitDist_def, hne]

/-- Single-vertex head-weighted relaxation step on `D`: relaxes every outgoing arc `(u, v)` via
`d v ↦ max (d v) (d u + (w v : WithBot R))`. -/
@[expose] noncomputable def topoRelaxStep (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) (u : V) : V → WithBot R :=
  have := Classical.decPred (D.Adj u)
  fun v ↦ if D.Adj u v then max (d v) (d u + ((w v : R) : WithBot R)) else d v

lemma topoRelaxStep_def (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) (u : V) : D.topoRelaxStep w d u =
      have := Classical.decPred (D.Adj u)
      fun v ↦ if D.Adj u v then max (d v) (d u + ((w v : R) : WithBot R)) else d v := rfl

@[simp] theorem topoRelaxStep_of_adj (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) {u v : V} (h : D.Adj u v) :
    D.topoRelaxStep w d u v = max (d v) (d u + ((w v : R) : WithBot R)) := by
  classical simp [topoRelaxStep, h]

@[simp] theorem topoRelaxStep_of_not_adj (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) {u v : V} (h : ¬ D.Adj u v) : D.topoRelaxStep w d u v = d v := by
  classical simp [topoRelaxStep, h]

/-- Topological dynamic-programming relaxation for vertex-weighted longest walks from `s`. -/
@[expose] noncomputable def topoLongestDist [DecidableEq V] (D : Digraph V) [Add R] [LinearOrder R]
    (w : V → R) (s : V) (U : List V) : V → WithBot R :=
  U.foldl (D.topoRelaxStep w) (topoInitDist w s)

lemma topoLongestDist_def [DecidableEq V] (D : Digraph V) [Add R] [LinearOrder R]
    (w : V → R) (s : V) (U : List V) :
    D.topoLongestDist w s U = U.foldl (D.topoRelaxStep w) (topoInitDist w s) := rfl

@[simp] theorem topoLongestDist_nil [DecidableEq V] (D : Digraph V) [Add R] [LinearOrder R]
    (w : V → R) (s : V) : D.topoLongestDist w s [] = topoInitDist w s := rfl

@[simp] theorem topoLongestDist_cons [DecidableEq V] (D : Digraph V) [Add R] [LinearOrder R]
    (w : V → R) (s u : V) (U : List V) : D.topoLongestDist w s (u :: U) =
      U.foldl (D.topoRelaxStep w) (D.topoRelaxStep w (topoInitDist w s) u) := rfl

private theorem le_foldl_topoRelaxStep (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) (L : List V) (v : V) : d v ≤ L.foldl (D.topoRelaxStep w) d v := by
  induction L generalizing d with
  | nil => exact le_rfl
  | cons u L ih =>
    exact le_trans (by by_cases hadj : D.Adj u v <;> simp [hadj]) (ih (D.topoRelaxStep w d u))

/-- Along any vertex sequence `U`, `topoLongestDist` never exceeds `longestWalkWeight`. -/
theorem topoLongestDist_le_longestWalkWeight [Finite V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (w : V → R) (s : V) (U : List V) (t : V) :
    D.topoLongestDist w s U t ≤ D.longestWalkWeight hD w s t := by
  rw [topoLongestDist_def]
  induction U using List.reverseRecOn generalizing t with
  | nil =>
    rcases eq_or_ne t s with rfl | hts
    · simpa only [List.foldl_nil, topoInitDist_self, ← walkVertexWeight_nil D w t] using
        coe_walkVertexWeight_le_longestWalkWeight hD w (.nil t)
    · simp [hts]
  | append_singleton L u ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hadj : D.Adj u t
    · rw [topoRelaxStep_of_adj _ _ _ hadj, max_le_iff]
      refine ⟨ih t, ?_⟩
      have hu := ih u
      cases hdu : L.foldl (D.topoRelaxStep w) (topoInitDist w s) u with
      | bot => simp
      | coe r =>
        rw [hdu] at hu
        have hru : ReflTransGen D.Adj s u := (longestWalkWeight_ne_bot_iff hD).mp
          fun hb ↦ WithBot.coe_ne_bot (le_bot_iff.mp (hb ▸ hu))
        rw [← coe_criticalWalkWeight D hD w hru, WithBot.coe_le_coe] at hu
        obtain ⟨p, hp⟩ := (le_criticalWalkWeight_iff hD hru).mp hu
        rw [← WithBot.coe_add]
        exact (WithBot.coe_le_coe.mpr <| by
          simpa only [walkVertexWeight_cons] using add_le_add_left hp (w t)).trans
          (coe_walkVertexWeight_le_longestWalkWeight hD w (p.cons ⟨hadj⟩))
    · rw [topoRelaxStep_of_not_adj _ _ _ hadj]; exact ih t

/-- **Correctness of topological longest-walk dynamic programming**: for any topological ordering
`U` of a finite acyclic digraph `D`, `D.topoLongestDist w s U t` equals `longestWalkWeight`. -/
theorem topoLongestDist_eq_longestWalkWeight [Finite V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (w : V → R) (s : V) {U : List V} (hU : D.IsTopologicalOrder U) (t : V) :
    D.topoLongestDist w s U t = D.longestWalkWeight hD w s t := by
  refine le_antisymm (topoLongestDist_le_longestWalkWeight hD w s U t) ?_
  have hprefix : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ v : V,
      (U.take k₁).foldl (D.topoRelaxStep w) (topoInitDist w s) v ≤
        (U.take k₂).foldl (D.topoRelaxStep w) (topoInitDist w s) v := by
    intro k₁ k₂ hle v
    have hsplit : U.take k₂ = U.take k₁ ++ (U.drop k₁).take (k₂ - k₁) := by
      simpa only [Nat.add_sub_of_le hle] using List.take_add (i := k₁) (j := k₂ - k₁) (l := U)
    rw [hsplit, List.foldl_append]; exact le_foldl_topoRelaxStep D w _ _ v
  have hwalk : ∀ {x : V} (p : TauCeti.ArrowWalk D.AdjHom s x) (j : ℕ) (hj : j < U.length),
      U[j] = x → ((D.walkVertexWeight w p : R) : WithBot R) ≤
        (U.take j).foldl (D.topoRelaxStep w) (topoInitDist w s) x := by
    intro x p
    induction p with
    | nil =>
      intro j _ _
      simpa only [walkVertexWeight_nil, List.take_zero, List.foldl_nil, topoInitDist_self] using
        hprefix (Nat.zero_le j) s
    | @cons u v p' e ih =>
      let p₀ : TauCeti.ArrowWalk D.AdjHom s u := p'
      intro j hj hvj
      obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp (hU.mem u)
      have hij : i < j := hU.lt_of_adj hi hj (hui.symm ▸ hvj.symm ▸ e.down)
      have hstep : (U.take i).foldl (D.topoRelaxStep w) (topoInitDist w s) u +
          ((w v : R) : WithBot R) ≤
            (U.take (i + 1)).foldl (D.topoRelaxStep w) (topoInitDist w s) v := by
        rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
          List.foldl_nil, hui, topoRelaxStep_of_adj _ _ _ e.down]
        exact le_max_right _ _
      change ((D.walkVertexWeight w (p₀.cons e) : R) : WithBot R) ≤ _
      rw [walkVertexWeight_cons, WithBot.coe_add]
      exact (add_le_add_left (ih i hi hui) _).trans (hstep.trans (hprefix hij v))
  rw [longestWalkWeight_le_iff]; intro p
  obtain ⟨j, hj, htj⟩ := List.mem_iff_getElem.mp (hU.mem t)
  exact (hwalk p j hj htj).trans <| by
    simpa only [List.take_length, topoLongestDist_def] using hprefix hj.le t

/-- Single-vertex tail-weighted relaxation step on `D`: relaxes every outgoing arc `(u, v)` using
the tail weight `w u` via `d v ↦ max (d v) (d u + (w u : WithBot R))`. -/
@[expose] noncomputable def topoTailRelaxStep (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) (u : V) : V → WithBot R :=
  have := Classical.decPred (D.Adj u)
  fun v ↦ if D.Adj u v then max (d v) (d u + ((w u : R) : WithBot R)) else d v

lemma topoTailRelaxStep_def (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) (u : V) : D.topoTailRelaxStep w d u =
      have := Classical.decPred (D.Adj u)
      fun v ↦ if D.Adj u v then max (d v) (d u + ((w u : R) : WithBot R)) else d v := rfl

@[simp] theorem topoTailRelaxStep_of_adj (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) {u v : V} (h : D.Adj u v) :
    D.topoTailRelaxStep w d u v = max (d v) (d u + ((w u : R) : WithBot R)) := by
  classical simp [topoTailRelaxStep, h]

@[simp] theorem topoTailRelaxStep_of_not_adj (D : Digraph V) [Add R] [LinearOrder R] (w : V → R)
    (d : V → WithBot R) {u v : V} (h : ¬ D.Adj u v) : D.topoTailRelaxStep w d u v = d v := by
  classical simp [topoTailRelaxStep, h]

/-- Tail-weighted topological dynamic-programming relaxation from `s` along `U`, initialized with
`0` at `s` and `⊥` elsewhere. -/
@[expose] noncomputable def topoTailLongestDist [DecidableEq V] (D : Digraph V) [AddZeroClass R]
    [LinearOrder R] (w : V → R) (s : V) (U : List V) : V → WithBot R :=
  U.foldl (D.topoTailRelaxStep w) (fun v ↦ if v = s then ((0 : R) : WithBot R) else ⊥)

lemma topoTailLongestDist_def [DecidableEq V] (D : Digraph V) [AddZeroClass R] [LinearOrder R]
    (w : V → R) (s : V) (U : List V) : D.topoTailLongestDist w s U =
      U.foldl (D.topoTailRelaxStep w) (fun v ↦ if v = s then ((0 : R) : WithBot R) else ⊥) := rfl

private theorem foldl_topoTailRelaxStep_add_eq (D : Digraph V) [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] (w : V → R) (d : V → WithBot R) (L : List V) (t : V) :
    L.foldl (D.topoTailRelaxStep w) d t + ((w t : R) : WithBot R) =
      L.foldl (D.topoRelaxStep w) (fun v ↦ d v + ((w v : R) : WithBot R)) t := by
  induction L generalizing d with
  | nil => rfl
  | cons u L ih =>
    have hstep : (fun v ↦ D.topoTailRelaxStep w d u v + ((w v : R) : WithBot R)) =
        D.topoRelaxStep w (fun v ↦ d v + ((w v : R) : WithBot R)) u := by
      funext v
      by_cases hadj : D.Adj u v
      · simp only [topoTailRelaxStep_of_adj _ _ _ hadj, topoRelaxStep_of_adj _ _ _ hadj]
        cases d v with
        | bot => cases d u <;> simp [← WithBot.coe_add, add_assoc, add_comm (w u) (w v)]
        | coe a =>
          cases d u with
          | bot => simp
          | coe b =>
            simp only [← WithBot.coe_add, ← WithBot.coe_max, WithBot.coe_eq_coe]
            rcases le_total a (b + w u) with h | h
            · rw [max_eq_right h, max_eq_right (add_le_add_left h (w v))]
            · rw [max_eq_left h, max_eq_left (add_le_add_left h (w v))]
      · rw [topoTailRelaxStep_of_not_adj _ _ _ hadj, topoRelaxStep_of_not_adj _ _ _ hadj]
    simp only [List.foldl_cons]; rw [ih, hstep]

/-- Adding `(w t : WithBot R)` to `topoTailLongestDist` recovers `longestWalkWeight`. -/
theorem topoTailLongestDist_add_eq_longestWalkWeight [Finite V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (w : V → R) (s : V) {U : List V} (hU : D.IsTopologicalOrder U) (t : V) :
    D.topoTailLongestDist w s U t + ((w t : R) : WithBot R) = D.longestWalkWeight hD w s t := by
  rw [topoTailLongestDist_def, foldl_topoTailRelaxStep_add_eq]
  have hinit : (fun v ↦ (if v = s then ((0 : R) : WithBot R) else ⊥) + ((w v : R) : WithBot R)) =
      topoInitDist w s := by
    funext v; rcases eq_or_ne v s with rfl | hvs
    · simp
    · simp [hvs]
  rw [hinit, ← topoLongestDist_def, topoLongestDist_eq_longestWalkWeight hD w s hU t]

/-- When `w t = 0`, `topoTailLongestDist` coincides directly with `longestWalkWeight`. -/
theorem topoTailLongestDist_eq_longestWalkWeight [Finite V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (w : V → R) (s : V) {U : List V} (hU : D.IsTopologicalOrder U) {t : V} (ht : w t = 0) :
    D.topoTailLongestDist w s U t = D.longestWalkWeight hD w s t := by
  have h := topoTailLongestDist_add_eq_longestWalkWeight hD w s hU t
  rw [ht] at h
  cases hdt : D.topoTailLongestDist w s U t
  · simpa [hdt] using h
  · simpa [hdt, ← WithBot.coe_add] using h

/-- Tail-weighted relaxation from `topoInitDist w s` equals `longestWalkWeight` when `w s = 0` and
`w t = 0`. -/
theorem foldl_topoTailRelaxStep_topoInitDist_eq_longestWalkWeight [Finite V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (w : V → R) {s t : V} (hs : w s = 0) (ht : w t = 0) {U : List V}
    (hU : D.IsTopologicalOrder U) :
    U.foldl (D.topoTailRelaxStep w) (topoInitDist w s) t = D.longestWalkWeight hD w s t := by
  have hinit : topoInitDist w s = fun v ↦ if v = s then ((0 : R) : WithBot R) else ⊥ := by
    funext v; simp [topoInitDist_def, hs]
  rw [hinit, ← topoTailLongestDist_def]
  exact topoTailLongestDist_eq_longestWalkWeight hD w s hU ht

end TopologicalDP

end Digraph
