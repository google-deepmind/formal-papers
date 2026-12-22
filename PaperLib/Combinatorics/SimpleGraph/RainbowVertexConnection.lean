module

public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Rainbow-Vertex Walks, Colorings, and Rainbow Vertex Connection Number

This module develops the foundational theory of rainbow-vertex walks, rainbow-vertex colorings,
and the rainbow vertex connection number $\mathrm{rvc}(G)$ of simple graphs (`SimpleGraph V`),
built on `SimpleGraph.Walk.internalVertices`:

1. **Rainbow-vertex walks (`SimpleGraph.Walk.IsRainbowVertex`)**: a walk `p : G.Walk u v` is
   rainbow-vertex under `c : V → α` if `(p.internalVertices.map c).Nodup`. Establishes
   simplifications for `nil`, single-edge, length-$2$, `reverse`, `map`, `mapLe`, path bypassing
   (`bypass`, `toPath`), injective color relabeling (`comp_injective`), and the finite-palette
   walk-length bound `p.length ≤ Fintype.card α + 1`.
2. **Rainbow-vertex colorings (`SimpleGraph.IsRainbowVertexColoring`)**: a coloring `c : V → α`
   is rainbow-vertex if every pair of distinct vertices is joined by a rainbow-vertex simple path
   (equivalently, by any rainbow-vertex walk). Establishes connectivity implications, supergraph
   monotonicity, injective color relabeling, isomorphism transport, and `⊤` / subsingleton cases.
3. **$k$-rainbow-vertex colorability and rainbow vertex connection number
   (`SimpleGraph.IsKRainbowVertexColored`, `SimpleGraph.rainbowVertexConnectionNumber`)**:
   $\mathbb{N}\cup\{\infty\}$-valued infimum
   $\mathrm{rvc}(G) = \inf \{k \in \mathbb{N} \mid G \text{ is } k\text{-rainbow-vertex colored}\}$,
   returning `⊤` on non-preconnected graphs and matching the positive-integer convention on
   nonempty graphs. Proves threshold equivalences, finite upper bound `≤ Nat.card V`, isomorphism
   invariance, the diameter-$2$ characterization `rvc(G) = 1 ↔ G.ediam ≤ 2` on nonempty graphs,
   and the diameter lower bound `G.ediam ≤ G.rainbowVertexConnectionNumber + 1`.
4. **Nontrivial witnesses**: exact evaluations and separation witnesses on `⊤ : SimpleGraph (Fin 3)`
   (`rvc = 1`), `pathGraph 3` (`rvc = 1`), `pathGraph 4` (`rvc = 2`), and
   `⊥ : SimpleGraph (Fin 2)` (`rvc = ⊤`).

## Main declarations

- `SimpleGraph.Walk.IsRainbowVertex`, `SimpleGraph.Walk.isRainbowVertex_def`,
  `SimpleGraph.Walk.isRainbowVertex_iff`, `SimpleGraph.Walk.internalVertices_bypass_sublist`,
  `SimpleGraph.Walk.IsRainbowVertex.toPath`,
  `SimpleGraph.Walk.IsRainbowVertex.length_le_card_add_one`
- `SimpleGraph.IsRainbowVertexColoring`, `SimpleGraph.isRainbowVertexColoring_iff_exists_walk`,
  `SimpleGraph.IsRainbowVertexColoring.connected`,
  `SimpleGraph.IsRainbowVertexColoring.mono`,
  `SimpleGraph.Iso.isRainbowVertexColoring_comp_iff`
- `SimpleGraph.IsKRainbowVertexColored`, `SimpleGraph.rainbowVertexConnectionNumber`,
  `SimpleGraph.rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored`,
  `SimpleGraph.rainbowVertexConnectionNumber_eq_top_iff_not_preconnected`,
  `SimpleGraph.one_le_rainbowVertexConnectionNumber_of_nonempty`,
  `SimpleGraph.isKRainbowVertexColored_one_iff_ediam_le_two`,
  `SimpleGraph.rainbowVertexConnectionNumber_eq_one_iff_ediam_le_two`,
  `SimpleGraph.Iso.rainbowVertexConnectionNumber_eq`,
  `SimpleGraph.ediam_le_rainbowVertexConnectionNumber_add_one`,
  `SimpleGraph.Connected.diam_sub_one_le_toNat_rainbowVertexConnectionNumber`

## References

* Ariestha Widyastuty Bustan, ANM Salman, Pritta Etriana Putri, *Determining the Locating
  Rainbow Connection Number of Vertex-Transitive Graphs*, arXiv:2403.06004 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Rainbow-Vertex Walks -/

namespace Walk

section IsRainbowVertex

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A walk `p : G.Walk u v` is *rainbow-vertex* under a vertex coloring `c : V → α` if the
colors assigned to its internal vertices (`p.internalVertices`) are pairwise distinct. -/
def IsRainbowVertex {u v : V} (p : G.Walk u v) (c : V → α) : Prop :=
  (p.internalVertices.map c).Nodup

/-- Definitional expansion of `SimpleGraph.Walk.IsRainbowVertex`. -/
lemma isRainbowVertex_def {u v : V} (p : G.Walk u v) (c : V → α) :
    p.IsRainbowVertex c = (p.internalVertices.map c).Nodup := by
  unfold IsRainbowVertex
  rfl

/-- Logical equivalence characterizing `SimpleGraph.Walk.IsRainbowVertex`. -/
@[grind =]
theorem isRainbowVertex_iff {u v : V} {p : G.Walk u v} {c : V → α} :
    p.IsRainbowVertex c ↔ (p.internalVertices.map c).Nodup := by
  unfold IsRainbowVertex
  rfl

@[simp]
theorem isRainbowVertex_nil {u : V} (c : V → α) :
    (Walk.nil : G.Walk u u).IsRainbowVertex c := by
  simp [isRainbowVertex_iff]

@[simp]
theorem isRainbowVertex_cons_nil {u v : V} (h : G.Adj u v) (c : V → α) :
    (Walk.cons h Walk.nil).IsRainbowVertex c := by
  simp [isRainbowVertex_iff]

/-- Every single-edge walk `h.toWalk` is rainbow-vertex under every coloring. -/
theorem isRainbowVertex_toWalk {u v : V} (h : G.Adj u v) (c : V → α) :
    h.toWalk.IsRainbowVertex c := by
  simp [isRainbowVertex_iff]

@[simp]
theorem isRainbowVertex_cons_cons_nil {u v w : V} (h₁ : G.Adj u v) (h₂ : G.Adj v w)
    (c : V → α) : (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsRainbowVertex c := by
  simp [isRainbowVertex_iff]

@[simp]
theorem isRainbowVertex_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (c : V → α) : (p.copy hu hv).IsRainbowVertex c ↔ p.IsRainbowVertex c := by
  subst_vars
  rfl

/-- Reversing a rainbow-vertex walk yields a rainbow-vertex walk. -/
theorem IsRainbowVertex.reverse {u v : V} {p : G.Walk u v} {c : V → α}
    (hp : p.IsRainbowVertex c) : p.reverse.IsRainbowVertex c := by
  rw [isRainbowVertex_iff, internalVertices_reverse, List.map_reverse, List.nodup_reverse]
  exact hp

@[simp]
theorem isRainbowVertex_reverse_iff {u v : V} (p : G.Walk u v) (c : V → α) :
    p.reverse.IsRainbowVertex c ↔ p.IsRainbowVertex c :=
  ⟨fun h ↦ by simpa using h.reverse, IsRainbowVertex.reverse⟩

/-- Postcomposing a rainbow-vertex walk's coloring with an injective map preserves
rainbow-vertexness. -/
theorem IsRainbowVertex.comp_injective {u v : V} {p : G.Walk u v} {c : V → α}
    (hp : p.IsRainbowVertex c) {f : α → β} (hf : Function.Injective f) :
    p.IsRainbowVertex (f ∘ c) := by
  rw [isRainbowVertex_iff, ← List.map_map]
  exact hp.map hf

@[simp]
theorem isRainbowVertex_comp_iff_of_injective {u v : V} (p : G.Walk u v) (c : V → α)
    {f : α → β} (hf : Function.Injective f) :
    p.IsRainbowVertex (f ∘ c) ↔ p.IsRainbowVertex c := by
  rw [isRainbowVertex_iff, isRainbowVertex_iff, ← List.map_map, List.nodup_map_iff hf]

@[simp]
theorem isRainbowVertex_map_iff (f : G →g H) {u v : V} (p : G.Walk u v) (c : W → α) :
    (p.map f).IsRainbowVertex c ↔ p.IsRainbowVertex (c ∘ f) := by
  rw [isRainbowVertex_iff, isRainbowVertex_iff, internalVertices_map, List.map_map]

/-- Mapping a walk along a graph homomorphism preserves rainbow-vertexness relative to the
pulled-back coloring. -/
theorem IsRainbowVertex.map {f : G →g H} {u v : V} {p : G.Walk u v} {c : W → α}
    (hp : p.IsRainbowVertex (c ∘ f)) : (p.map f).IsRainbowVertex c :=
  (isRainbowVertex_map_iff f p c).mpr hp

/-- Embedding a walk into a supergraph `G ≤ H` preserves rainbow-vertexness. -/
theorem IsRainbowVertex.mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} {p : G.Walk u v}
    {c : V → α} (hp : p.IsRainbowVertex c) : (p.mapLe h).IsRainbowVertex c :=
  (isRainbowVertex_map_iff (Hom.ofLE h) p c).mpr hp

private lemma list_sublist_tail {γ : Type*} :
    ∀ {l₁ l₂ : List γ}, List.Sublist l₁ l₂ → List.Sublist l₁.tail l₂.tail
  | _, _, .slnil => .slnil
  | [], _ :: _, .cons _ _ => List.nil_sublist _
  | _ :: l₁, _ :: _, .cons _ h => (List.sublist_cons_self _ l₁).trans h
  | _ :: _, _ :: _, .cons_cons _ h => h

private lemma list_sublist_dropLast {γ : Type*} {l₁ l₂ : List γ} (h : List.Sublist l₁ l₂) :
    List.Sublist l₁.dropLast l₂.dropLast := by
  simpa only [List.tail_reverse, List.reverse_reverse] using (list_sublist_tail h.reverse).reverse

/-- Bypassing repeated vertices produces a walk whose internal vertices form a sublist of the
original walk's internal vertices. -/
theorem internalVertices_bypass_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    List.Sublist p.bypass.internalVertices p.internalVertices := by
  rw [internalVertices_def, internalVertices_def]
  exact list_sublist_dropLast (list_sublist_tail p.support_bypass_sublist_support)

/-- Bypassing repeated vertices in a rainbow-vertex walk yields a rainbow-vertex path. -/
theorem IsRainbowVertex.bypass [DecidableEq V] {u v : V} {p : G.Walk u v} {c : V → α}
    (hp : p.IsRainbowVertex c) : p.bypass.IsRainbowVertex c :=
  hp.sublist ((internalVertices_bypass_sublist p).map c)

/-- Converting a rainbow-vertex walk to a path via `Walk.toPath` preserves rainbow-vertexness. -/
theorem IsRainbowVertex.toPath [DecidableEq V] {u v : V} {p : G.Walk u v} {c : V → α}
    (hp : p.IsRainbowVertex c) : (p.toPath : G.Walk u v).IsRainbowVertex c :=
  hp.bypass

private lemma length_internalVertices {u v : V} (p : G.Walk u v) :
    p.internalVertices.length = p.length - 1 := by
  rw [internalVertices_def, List.length_dropLast, List.length_tail, length_support]
  omega

/-- Any walk `p` that is rainbow-vertex under a coloring with finite palette `α` has length at
most `Fintype.card α + 1`. -/
theorem IsRainbowVertex.length_le_card_add_one [Fintype α] {u v : V} {p : G.Walk u v}
    {c : V → α} (hp : p.IsRainbowVertex c) : p.length ≤ Fintype.card α + 1 := by
  have hlen : (p.internalVertices.map c).length ≤ Fintype.card α :=
    (isRainbowVertex_iff.mp hp).length_le_card
  rw [List.length_map, length_internalVertices] at hlen
  omega

/-- Any walk of length at most `2` is vacuously rainbow-vertex under every coloring. -/
theorem isRainbowVertex_of_length_le_two {u v : V} {p : G.Walk u v} (hp : p.length ≤ 2)
    (c : V → α) : p.IsRainbowVertex c := by
  rw [isRainbowVertex_iff]
  have hlen : (p.internalVertices.map c).length ≤ 1 := by
    rw [List.length_map, length_internalVertices]
    omega
  match hl : p.internalVertices.map c with
  | [] => exact List.nodup_nil
  | [_] => exact List.nodup_singleton _
  | _ :: _ :: _ =>
    rw [hl, List.length_cons, List.length_cons] at hlen
    omega

/-- Any path `p` whose vertices are injectively colored is rainbow-vertex. -/
theorem IsPath.isRainbowVertex_of_injective {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {c : V → α} (hc : Function.Injective c) : p.IsRainbowVertex c := by
  rw [isRainbowVertex_iff, List.nodup_map_iff hc, internalVertices_def]
  exact hp.support_nodup.tail.sublist (List.dropLast_sublist _)

end IsRainbowVertex

end Walk

/-! ### 2. Rainbow-Vertex Colorings -/

section RainbowVertexColoring

variable {V W α β : Type*} {G H : SimpleGraph V}

/-- A vertex coloring `c : V → α` is a *rainbow-vertex coloring* of `G` if every pair of distinct
vertices `u ≠ v` is joined by a simple path in `G` whose internal vertices have pairwise distinct
colors. -/
def IsRainbowVertexColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbowVertex c

/-- Definitional expansion of `SimpleGraph.IsRainbowVertexColoring`. -/
lemma isRainbowVertexColoring_def (G : SimpleGraph V) (c : V → α) :
    G.IsRainbowVertexColoring c =
      (∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbowVertex c) := by
  unfold IsRainbowVertexColoring
  rfl

/-- Logical equivalence characterizing `SimpleGraph.IsRainbowVertexColoring`. -/
@[grind =]
theorem isRainbowVertexColoring_iff {G : SimpleGraph V} {c : V → α} :
    G.IsRainbowVertexColoring c ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbowVertex c := by
  unfold IsRainbowVertexColoring
  rfl

/-- A vertex coloring is rainbow-vertex if and only if every pair of distinct vertices is joined by
some rainbow-vertex walk (shortcutting repeated vertices via `Walk.toPath`). -/
theorem isRainbowVertexColoring_iff_exists_walk {G : SimpleGraph V} {c : V → α} :
    G.IsRainbowVertexColoring c ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsRainbowVertex c := by
  classical
  refine ⟨fun hc u v huv ↦ let ⟨p, _, hp⟩ := hc huv; ⟨p, hp⟩, fun hc u v huv ↦ ?_⟩
  obtain ⟨p, hp⟩ := hc huv
  exact ⟨p.toPath, p.toPath.isPath, hp.toPath⟩

/-- Equivalent characterization dropping the `u ≠ v` guard, since `Walk.nil` is vacuously
rainbow-vertex. -/
theorem isRainbowVertexColoring_iff_forall {G : SimpleGraph V} {c : V → α} :
    G.IsRainbowVertexColoring c ↔
      ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbowVertex c := by
  refine ⟨fun hc u v ↦ ?_, fun h u v _ ↦ h u v⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨Walk.nil, Walk.IsPath.nil, Walk.isRainbowVertex_nil c⟩
  · exact hc huv

/-- Any graph admitting a rainbow-vertex coloring is preconnected. -/
theorem IsRainbowVertexColoring.preconnected {c : V → α}
    (hc : G.IsRainbowVertexColoring c) : G.Preconnected := fun u v ↦
  let ⟨p, _, _⟩ := isRainbowVertexColoring_iff_forall.mp hc u v
  ⟨p⟩

/-- Any graph on a nonempty vertex type admitting a rainbow-vertex coloring is connected. -/
theorem IsRainbowVertexColoring.connected [Nonempty V] {c : V → α}
    (hc : G.IsRainbowVertexColoring c) : G.Connected :=
  ⟨hc.preconnected⟩

/-- Every coloring of a graph on a subsingleton vertex type is vacuously rainbow-vertex. -/
theorem isRainbowVertexColoring_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (c : V → α) : G.IsRainbowVertexColoring c := fun u v huv ↦
  (huv (Subsingleton.elim u v)).elim

/-- Every coloring of the complete graph `⊤` is rainbow-vertex (via one-edge paths). -/
theorem isRainbowVertexColoring_top (c : V → α) :
    (⊤ : SimpleGraph V).IsRainbowVertexColoring c := fun u v huv ↦
  ⟨((top_adj u v).mpr huv).toWalk, ((top_adj u v).mpr huv).isPath_toWalk,
    Walk.isRainbowVertex_toWalk _ c⟩

/-- If every pair of vertices has extended distance at most `2`, then every vertex coloring is
rainbow-vertex. -/
theorem isRainbowVertexColoring_of_ediam_le_two (hd : G.ediam ≤ 2) (c : V → α) :
    G.IsRainbowVertexColoring c := by
  intro u v _
  have hle : G.edist u v ≤ 2 := edist_le_ediam.trans hd
  have hne : G.edist u v ≠ ⊤ := (hle.trans_lt (by decide : (2 : ℕ∞) < ⊤)).ne
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  have hlen : p.length ≤ 2 := by
    rw [← Nat.cast_le (α := ℕ∞), hp]
    exact hle
  exact ⟨p, p.isPath_of_length_eq_edist hp, Walk.isRainbowVertex_of_length_le_two hlen c⟩

/-- Adding edges preserves rainbow-vertex colorings. -/
theorem IsRainbowVertexColoring.mono (h : G ≤ H) {c : V → α}
    (hc : G.IsRainbowVertexColoring c) : H.IsRainbowVertexColoring c := by
  rw [isRainbowVertexColoring_iff_exists_walk]
  intro u v huv
  obtain ⟨p, _, hp⟩ := hc huv
  exact ⟨p.mapLe h, hp.mapLe h⟩

/-- Postcomposing a rainbow-vertex coloring with an injective color map preserves the property. -/
theorem IsRainbowVertexColoring.comp_injective {c : V → α}
    (hc : G.IsRainbowVertexColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowVertexColoring (f ∘ c) := fun _ _ huv ↦
  let ⟨p, hp, hrb⟩ := hc huv
  ⟨p, hp, hrb.comp_injective hf⟩

/-- Postcomposing with an injective map preserves and reflects rainbow-vertex colorings. -/
@[simp]
theorem isRainbowVertexColoring_comp_iff_of_injective {c : V → α} {f : α → β}
    (hf : Function.Injective f) :
    G.IsRainbowVertexColoring (f ∘ c) ↔ G.IsRainbowVertexColoring c := by
  simp only [isRainbowVertexColoring_iff, Walk.isRainbowVertex_comp_iff_of_injective _ _ hf]

/-- On a preconnected graph, any injective vertex coloring is rainbow-vertex. -/
theorem Preconnected.isRainbowVertexColoring_of_injective (hG : G.Preconnected)
    {c : V → α} (hc : Function.Injective c) : G.IsRainbowVertexColoring c := by
  intro u v _
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  exact ⟨p, hp, hp.isRainbowVertex_of_injective hc⟩

/-- Graph isomorphisms preserve and reflect rainbow-vertex colorings under precomposition. -/
theorem Iso.isRainbowVertexColoring_comp_iff {G' : SimpleGraph W} (e : G ≃g G') (c : W → α) :
    G.IsRainbowVertexColoring (c ∘ e) ↔ G'.IsRainbowVertexColoring c := by
  refine ⟨fun h u' v' huv' ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hne : e.symm u' ≠ e.symm v' := fun heq ↦ huv' (e.symm.injective heq)
    obtain ⟨p, hp, hrb⟩ := h hne
    refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u') (e.apply_symm_apply v'), ?_, ?_⟩
    · simpa [Walk.isPath_copy] using hp.map e.injective
    · rw [Walk.isRainbowVertex_copy]
      exact hrb.map
  · obtain ⟨p, hp, hrb⟩ := h (e.injective.ne huv)
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_, ?_⟩
    · simpa [Walk.isPath_copy] using hp.map e.symm.injective
    · rw [Walk.isRainbowVertex_copy, Walk.isRainbowVertex_map_iff]
      have hsub : (c ∘ e) ∘ (e.symm.toHom : W → V) = c := by
        ext x
        simp
      rwa [hsub]

end RainbowVertexColoring

/-! ### 3. `k`-Rainbow-Vertex Colorability and Rainbow Vertex Connection Number -/

section RainbowVertexConnectionNumber

variable {V W : Type*} {G H : SimpleGraph V}

/-- A simple graph `G` is *`k`-rainbow-vertex colored* if it admits a rainbow-vertex coloring
using `Fin k` as its color palette. -/
def IsKRainbowVertexColored (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, G.IsRainbowVertexColoring c

/-- Definitional expansion of `SimpleGraph.IsKRainbowVertexColored`. -/
lemma isKRainbowVertexColored_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKRainbowVertexColored k = (∃ c : V → Fin k, G.IsRainbowVertexColoring c) := by
  unfold IsKRainbowVertexColored
  rfl

/-- Logical equivalence characterizing `SimpleGraph.IsKRainbowVertexColored`. -/
@[grind =]
theorem isKRainbowVertexColored_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKRainbowVertexColored k ↔ ∃ c : V → Fin k, G.IsRainbowVertexColoring c := by
  unfold IsKRainbowVertexColored
  rfl

/-- Increasing the color budget preserves `k`-rainbow-vertex colorability. -/
theorem IsKRainbowVertexColored.mono {k l : ℕ} (hkl : k ≤ l)
    (h : G.IsKRainbowVertexColored k) : G.IsKRainbowVertexColored l :=
  let ⟨c, hc⟩ := h
  ⟨Fin.castLE hkl ∘ c, hc.comp_injective (Fin.castLE_injective hkl)⟩

/-- Every `k`-rainbow-vertex colored graph is preconnected. -/
theorem IsKRainbowVertexColored.preconnected {k : ℕ} (h : G.IsKRainbowVertexColored k) :
    G.Preconnected :=
  let ⟨_, hc⟩ := h
  hc.preconnected

/-- Every `k`-rainbow-vertex colored graph on a nonempty vertex type is connected. -/
theorem IsKRainbowVertexColored.connected [Nonempty V] {k : ℕ}
    (h : G.IsKRainbowVertexColored k) : G.Connected :=
  ⟨h.preconnected⟩

/-- A graph is `0`-rainbow-vertex colored if and only if its vertex type is empty. -/
@[simp]
theorem isKRainbowVertexColored_zero_iff : G.IsKRainbowVertexColored 0 ↔ IsEmpty V := by
  refine ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ Fin.elim0 (c v)⟩, fun _ ↦ ?_⟩
  exact ⟨isEmptyElim, fun u _ _ ↦ (isEmptyElim u)⟩

/-- A graph admitting a rainbow-vertex coloring with a finite color type `α` is
`Fintype.card α`-rainbow-vertex colored. -/
theorem IsRainbowVertexColoring.isKRainbowVertexColored {α : Type*} [Fintype α]
    {c : V → α} (hc : G.IsRainbowVertexColoring c) :
    G.IsKRainbowVertexColored (Fintype.card α) :=
  ⟨Fintype.equivFin α ∘ c, hc.comp_injective (Fintype.equivFin α).injective⟩

/-- Any preconnected finite graph is `Nat.card V`-rainbow-vertex colored. -/
theorem Preconnected.isKRainbowVertexColored_natCard [Finite V] (hG : G.Preconnected) :
    G.IsKRainbowVertexColored (Nat.card V) :=
  ⟨Finite.equivFin V, hG.isRainbowVertexColoring_of_injective (Finite.equivFin V).injective⟩

/-- Adding edges preserves `k`-rainbow-vertex colorability. -/
theorem IsKRainbowVertexColored.mono_graph (h : G ≤ H) {k : ℕ}
    (hk : G.IsKRainbowVertexColored k) : H.IsKRainbowVertexColored k :=
  let ⟨c, hc⟩ := hk
  ⟨c, hc.mono h⟩

/-- Graph isomorphisms preserve `k`-rainbow-vertex colorability. -/
theorem Iso.isKRainbowVertexColored_iff {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} :
    G.IsKRainbowVertexColored k ↔ G'.IsKRainbowVertexColored k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (e.symm.isRainbowVertexColoring_comp_iff c).mpr hc⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c' ∘ e, (e.isRainbowVertexColoring_comp_iff c').mpr hc'⟩⟩

/-- A graph is `1`-rainbow-vertex colored if and only if its extended diameter is at most `2`. -/
theorem isKRainbowVertexColored_one_iff_ediam_le_two :
    G.IsKRainbowVertexColored 1 ↔ G.ediam ≤ 2 := by
  refine ⟨fun ⟨c, hc⟩ ↦ ediam_le_of_edist_le fun u v ↦ ?_, fun hd ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨p, _, hrb⟩ := hc huv
      have hlen : p.length ≤ 2 := by simpa using hrb.length_le_card_add_one
      exact (edist_le p).trans (by exact_mod_cast hlen)
  · exact ⟨fun _ ↦ 0, isRainbowVertexColoring_of_ediam_le_two hd _⟩

/-- Every `k`-rainbow-vertex colored graph has extended diameter at most `k + 1`. -/
theorem IsKRainbowVertexColored.ediam_le_add_one {k : ℕ} (hk : G.IsKRainbowVertexColored k) :
    G.ediam ≤ (k : ℕ∞) + 1 := by
  obtain ⟨c, hc⟩ := hk
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨p, _, hrb⟩ := hc huv
    have hlen : p.length ≤ k + 1 := by simpa using hrb.length_le_card_add_one
    exact (edist_le p).trans (by exact_mod_cast hlen)

/-- The *rainbow vertex connection number* $\mathrm{rvc}(G) \in \mathbb{N}\cup\{\infty\}$ of a
simple graph `G`, defined as the infimum of all `k : ℕ` for which `G` is `k`-rainbow-vertex
colored (returning `⊤` when no finite rainbow-vertex coloring exists, and matching the smallest
positive integer convention on nonempty connected graphs). -/
noncomputable def rainbowVertexConnectionNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred G.IsKRainbowVertexColored, (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.rainbowVertexConnectionNumber`. -/
lemma rainbowVertexConnectionNumber_def (G : SimpleGraph V) :
    G.rainbowVertexConnectionNumber = ⨅ k ∈ Set.ofPred G.IsKRainbowVertexColored, (k : ℕ∞) := by
  unfold rainbowVertexConnectionNumber
  rfl

/-- Characterization of `G.rainbowVertexConnectionNumber = sInf {k | G.IsKRainbowVertexColored k}`
whenever `G` is `k`-rainbow-vertex colored for some `k`. -/
theorem IsKRainbowVertexColored.rainbowVertexConnectionNumber_eq_sInf {k : ℕ}
    (hk : G.IsKRainbowVertexColored k) :
    G.rainbowVertexConnectionNumber = sInf {n : ℕ | G.IsKRainbowVertexColored n} := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, rainbowVertexConnectionNumber]

/-- A `k`-rainbow-vertex colored graph satisfies `G.rainbowVertexConnectionNumber ≤ k`. -/
theorem IsKRainbowVertexColored.rainbowVertexConnectionNumber_le {k : ℕ}
    (hk : G.IsKRainbowVertexColored k) : G.rainbowVertexConnectionNumber ≤ k := by
  rw [hk.rainbowVertexConnectionNumber_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- `G.rainbowVertexConnectionNumber` is finite iff `G` is `k`-rainbow-vertex colored for some
`k : ℕ`. -/
theorem rainbowVertexConnectionNumber_ne_top_iff_exists :
    G.rainbowVertexConnectionNumber ≠ ⊤ ↔ ∃ k : ℕ, G.IsKRainbowVertexColored k := by
  simp [rainbowVertexConnectionNumber]

/-- Lower-bound characterization of `SimpleGraph.rainbowVertexConnectionNumber`. -/
theorem le_rainbowVertexConnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.rainbowVertexConnectionNumber ↔
      ∀ m : ℕ, G.IsKRainbowVertexColored m → k ≤ m := by
  simp [rainbowVertexConnectionNumber]

/-- Upper-bound threshold characterization: `G.rainbowVertexConnectionNumber ≤ k` iff
`G.IsKRainbowVertexColored k`. -/
theorem rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored {k : ℕ} :
    G.rainbowVertexConnectionNumber ≤ k ↔ G.IsKRainbowVertexColored k := by
  refine ⟨fun h ↦ ?_, IsKRainbowVertexColored.rainbowVertexConnectionNumber_le⟩
  have hne : G.rainbowVertexConnectionNumber ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := rainbowVertexConnectionNumber_ne_top_iff_exists.mp hne
  rw [hm.rainbowVertexConnectionNumber_eq_sInf, Nat.cast_le] at h
  have hmem : G.IsKRainbowVertexColored (sInf {n : ℕ | G.IsKRainbowVertexColored n}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | G.IsKRainbowVertexColored n}.Nonempty)
  exact hmem.mono h

/-- `G.rainbowVertexConnectionNumber = k + 1` iff `G` is `(k + 1)`-rainbow-vertex colored and not
`k`-rainbow-vertex colored. -/
theorem rainbowVertexConnectionNumber_eq_add_one_iff {k : ℕ} :
    G.rainbowVertexConnectionNumber = k + 1 ↔
      G.IsKRainbowVertexColored (k + 1) ∧ ¬ G.IsKRainbowVertexColored k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored, ← Nat.cast_add_one,
    rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored]

/-- `G.rainbowVertexConnectionNumber = 0` iff `V` is empty. -/
@[simp]
theorem rainbowVertexConnectionNumber_eq_zero_iff :
    G.rainbowVertexConnectionNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored, isKRainbowVertexColored_zero_iff]

/-- On any nonempty vertex type, `1 ≤ G.rainbowVertexConnectionNumber`. -/
theorem one_le_rainbowVertexConnectionNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.rainbowVertexConnectionNumber := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero]
  exact rainbowVertexConnectionNumber_eq_zero_iff.not.mpr (not_isEmpty_of_nonempty V)

/-- On any nonempty vertex type, `G.rainbowVertexConnectionNumber = 1 ↔ G.ediam ≤ 2`. -/
theorem rainbowVertexConnectionNumber_eq_one_iff_ediam_le_two [Nonempty V] :
    G.rainbowVertexConnectionNumber = 1 ↔ G.ediam ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : G.rainbowVertexConnectionNumber ≤ (1 : ℕ) := h.le
    exact isKRainbowVertexColored_one_iff_ediam_le_two.mp
      (rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored.mp hle)
  · exact le_antisymm
      (rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored.mpr
        (isKRainbowVertexColored_one_iff_ediam_le_two.mpr h))
      (one_le_rainbowVertexConnectionNumber_of_nonempty G)

/-- Any graph that is not preconnected has rainbow vertex connection number `⊤`. -/
theorem rainbowVertexConnectionNumber_eq_top_of_not_preconnected (h : ¬ G.Preconnected) :
    G.rainbowVertexConnectionNumber = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := rainbowVertexConnectionNumber_ne_top_iff_exists.mp hne
  exact h hk.preconnected

/-- On a preconnected finite graph, `G.rainbowVertexConnectionNumber ≤ Nat.card V`. -/
theorem Preconnected.rainbowVertexConnectionNumber_le_natCard [Finite V] (hG : G.Preconnected) :
    G.rainbowVertexConnectionNumber ≤ Nat.card V :=
  hG.isKRainbowVertexColored_natCard.rainbowVertexConnectionNumber_le

/-- On a finite graph, `G.rainbowVertexConnectionNumber ≠ ⊤` iff `G.Preconnected`. -/
theorem rainbowVertexConnectionNumber_ne_top_iff_preconnected [Finite V] :
    G.rainbowVertexConnectionNumber ≠ ⊤ ↔ G.Preconnected :=
  ⟨fun hne ↦ let ⟨_, hk⟩ := rainbowVertexConnectionNumber_ne_top_iff_exists.mp hne; hk.preconnected,
    fun hG ↦ (hG.rainbowVertexConnectionNumber_le_natCard.trans_lt (ENat.natCast_lt_top _)).ne⟩

/-- On a finite graph, `G.rainbowVertexConnectionNumber = ⊤` iff `¬ G.Preconnected`. -/
theorem rainbowVertexConnectionNumber_eq_top_iff_not_preconnected [Finite V] :
    G.rainbowVertexConnectionNumber = ⊤ ↔ ¬ G.Preconnected := by
  rw [← not_iff_not, not_not]
  exact rainbowVertexConnectionNumber_ne_top_iff_preconnected

/-- Whenever `G.rainbowVertexConnectionNumber ≠ ⊤`, `G` is
`G.rainbowVertexConnectionNumber.toNat`-rainbow-vertex colored. -/
theorem isKRainbowVertexColored_toNat_of_ne_top (h : G.rainbowVertexConnectionNumber ≠ ⊤) :
    G.IsKRainbowVertexColored G.rainbowVertexConnectionNumber.toNat := by
  obtain ⟨k, hk⟩ := rainbowVertexConnectionNumber_ne_top_iff_exists.mp h
  have hmem : G.IsKRainbowVertexColored (sInf {n : ℕ | G.IsKRainbowVertexColored n}) :=
    Nat.sInf_mem (⟨k, hk⟩ : {n : ℕ | G.IsKRainbowVertexColored n}.Nonempty)
  rwa [hk.rainbowVertexConnectionNumber_eq_sInf, ENat.toNat_natCast]

/-- On a connected finite graph, `1 ≤ G.rainbowVertexConnectionNumber.toNat`. -/
theorem Connected.one_le_toNat_rainbowVertexConnectionNumber [Finite V] (hG : G.Connected) :
    1 ≤ G.rainbowVertexConnectionNumber.toNat := by
  have hne : G.rainbowVertexConnectionNumber ≠ ⊤ :=
    rainbowVertexConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have h1 : (1 : ℕ∞) ≤ G.rainbowVertexConnectionNumber :=
    @one_le_rainbowVertexConnectionNumber_of_nonempty _ hG.nonempty G
  rw [← ENat.natCast_toNat hne, ← Nat.cast_one, Nat.cast_le] at h1
  exact h1

/-- Adding edges cannot increase the rainbow vertex connection number. -/
@[gcongr]
theorem rainbowVertexConnectionNumber_anti (h : G ≤ H) :
    H.rainbowVertexConnectionNumber ≤ G.rainbowVertexConnectionNumber := by
  rw [rainbowVertexConnectionNumber, rainbowVertexConnectionNumber]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact (hk.mono_graph h).rainbowVertexConnectionNumber_le

/-- Graph isomorphisms preserve the rainbow vertex connection number. -/
theorem Iso.rainbowVertexConnectionNumber_eq {G' : SimpleGraph W} (e : G ≃g G') :
    G.rainbowVertexConnectionNumber = G'.rainbowVertexConnectionNumber := by
  refine le_antisymm ?_ ?_
  · rw [rainbowVertexConnectionNumber, rainbowVertexConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isKRainbowVertexColored_iff.mpr hk).rainbowVertexConnectionNumber_le
  · rw [rainbowVertexConnectionNumber, rainbowVertexConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isKRainbowVertexColored_iff.mp hk).rainbowVertexConnectionNumber_le

/-- General diameter lower bound in `ℕ∞`: `G.ediam ≤ G.rainbowVertexConnectionNumber + 1`. -/
theorem ediam_le_rainbowVertexConnectionNumber_add_one (G : SimpleGraph V) :
    G.ediam ≤ G.rainbowVertexConnectionNumber + 1 := by
  by_cases htop : G.rainbowVertexConnectionNumber = ⊤
  · rw [htop, top_add]
    exact le_top
  · have hle := (isKRainbowVertexColored_toNat_of_ne_top htop).ediam_le_add_one
    rwa [ENat.natCast_toNat htop] at hle

/-- On a connected finite graph, `G.diam - 1 ≤ G.rainbowVertexConnectionNumber.toNat`. -/
theorem Connected.diam_sub_one_le_toNat_rainbowVertexConnectionNumber [Finite V]
    (hG : G.Connected) : G.diam - 1 ≤ G.rainbowVertexConnectionNumber.toNat := by
  have hne : G.rainbowVertexConnectionNumber ≠ ⊤ :=
    rainbowVertexConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have : Nonempty V := hG.nonempty
  have hdiam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have h := ediam_le_rainbowVertexConnectionNumber_add_one G
  rw [← ENat.natCast_toNat hne, ← ENat.natCast_toNat hdiam_ne, ← diam] at h
  have hnat : G.diam ≤ G.rainbowVertexConnectionNumber.toNat + 1 := by exact_mod_cast h
  omega

end RainbowVertexConnectionNumber

/-! ### 4. Exact Evaluations and `[Nontrivial]` Witnesses -/

section Witnesses

/-- Every nonempty complete graph `⊤` has rainbow vertex connection number `1`. -/
theorem rainbowVertexConnectionNumber_top_of_nonempty {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).rainbowVertexConnectionNumber = 1 := by
  refine rainbowVertexConnectionNumber_eq_one_iff_ediam_le_two.mpr ?_
  refine ediam_le_of_edist_le fun u v ↦ ?_
  rcases eq_or_ne u v with rfl | hne
  · simp
  · simp [edist_top_of_ne hne]

/-- `K₃` (`⊤ : SimpleGraph (Fin 3)`) has rainbow vertex connection number `1`. -/
theorem rainbowVertexConnectionNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).rainbowVertexConnectionNumber = 1 :=
  rainbowVertexConnectionNumber_top_of_nonempty

/-- `P₃` (`pathGraph 3`) has rainbow vertex connection number `1`. -/
theorem rainbowVertexConnectionNumber_pathGraph_three :
    (pathGraph 3).rainbowVertexConnectionNumber = 1 := by
  rw [rainbowVertexConnectionNumber_eq_one_iff_ediam_le_two]
  have h01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj (1 : Fin 3) 2 := by simp [pathGraph_adj]
  refine ediam_le_of_edist_le fun u v ↦ ?_
  fin_cases u <;> fin_cases v
  · simp
  · exact (edist_le h01.toWalk).trans (by simp)
  · exact (edist_le (Walk.cons h01 h12.toWalk)).trans (by simp)
  · exact (edist_le h01.symm.toWalk).trans (by simp)
  · simp
  · exact (edist_le h12.toWalk).trans (by simp)
  · exact (edist_le (Walk.cons h01 h12.toWalk).reverse).trans (by simp)
  · exact (edist_le h12.symm.toWalk).trans (by simp)
  · simp

/-- `P₄` (`pathGraph 4`) has rainbow vertex connection number `2`. -/
theorem rainbowVertexConnectionNumber_pathGraph_four :
    (pathGraph 4).rainbowVertexConnectionNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, rainbowVertexConnectionNumber_eq_add_one_iff]
  let c : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have h01 : (pathGraph 4).Adj (0 : Fin 4) 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj (1 : Fin 4) 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj (2 : Fin 4) 3 := by simp [pathGraph_adj]
  let p02 : (pathGraph 4).Walk (0 : Fin 4) 2 := Walk.cons h01 h12.toWalk
  let p13 : (pathGraph 4).Walk (1 : Fin 4) 3 := Walk.cons h12 h23.toWalk
  let p03 : (pathGraph 4).Walk (0 : Fin 4) 3 := Walk.cons h01 p13
  have hp02_path : p02.IsPath := by refine Walk.IsPath.mk' ?_; simp [p02]
  have hp13_path : p13.IsPath := by refine Walk.IsPath.mk' ?_; simp [p13]
  have hp03_path : p03.IsPath := by refine Walk.IsPath.mk' ?_; simp [p03, p13]
  have hp03_rb : p03.IsRainbowVertex c := by
    simp [p03, p13, c, Walk.isRainbowVertex_iff, Walk.internalVertices_def]
  refine ⟨⟨c, fun u v huv ↦ ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact ⟨h01.toWalk, h01.isPath_toWalk, Walk.isRainbowVertex_toWalk h01 c⟩
    · exact ⟨p02, hp02_path, Walk.isRainbowVertex_of_length_le_two (by simp [p02]) c⟩
    · exact ⟨p03, hp03_path, hp03_rb⟩
    · exact ⟨h01.symm.toWalk, h01.symm.isPath_toWalk, Walk.isRainbowVertex_toWalk h01.symm c⟩
    · exact absurd rfl huv
    · exact ⟨h12.toWalk, h12.isPath_toWalk, Walk.isRainbowVertex_toWalk h12 c⟩
    · exact ⟨p13, hp13_path, Walk.isRainbowVertex_of_length_le_two (by simp [p13]) c⟩
    · exact ⟨p02.reverse, hp02_path.reverse,
        Walk.isRainbowVertex_of_length_le_two (by simp [p02]) c⟩
    · exact ⟨h12.symm.toWalk, h12.symm.isPath_toWalk, Walk.isRainbowVertex_toWalk h12.symm c⟩
    · exact absurd rfl huv
    · exact ⟨h23.toWalk, h23.isPath_toWalk, Walk.isRainbowVertex_toWalk h23 c⟩
    · exact ⟨p03.reverse, hp03_path.reverse, hp03_rb.reverse⟩
    · exact ⟨p13.reverse, hp13_path.reverse,
        Walk.isRainbowVertex_of_length_le_two (by simp [p13]) c⟩
    · exact ⟨h23.symm.toWalk, h23.symm.isPath_toWalk, Walk.isRainbowVertex_toWalk h23.symm c⟩
    · exact absurd rfl huv
  · rw [isKRainbowVertexColored_one_iff_ediam_le_two]
    intro hd
    have hle : (pathGraph 4).edist (0 : Fin 4) 3 ≤ 2 := edist_le_ediam.trans hd
    have hne : (pathGraph 4).edist (0 : Fin 4) 3 ≠ ⊤ :=
      (hle.trans_lt (by decide : (2 : ℕ∞) < ⊤)).ne
    obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
    have hqlen : q.length ≤ 2 := by rw [← Nat.cast_le (α := ℕ∞), hq]; exact hle
    cases q with
    | cons h0x q' =>
      cases q' with
      | nil =>
        simp only [pathGraph_adj] at h0x
        omega
      | cons hxy q'' =>
        cases q'' with
        | nil =>
          simp only [pathGraph_adj] at h0x hxy
          omega
        | cons _ _ =>
          simp only [Walk.length_cons] at hqlen
          omega

/-- The edgeless graph on `Fin 2` has rainbow vertex connection number `⊤`. -/
theorem rainbowVertexConnectionNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).rainbowVertexConnectionNumber = ⊤ := by
  refine rainbowVertexConnectionNumber_eq_top_of_not_preconnected fun h ↦ ?_
  obtain ⟨p⟩ := h 0 1
  cases p with
  | cons hadj _ => exact hadj

/-- `P₄` separates `rvc = 2` from `1` on a nontrivial finite graph, witnessing a rainbow-vertex
`2`-coloring without admitting any `1`-coloring. -/
theorem exists_nontrivial_isRainbowVertexColoring_separation :
    Nontrivial (Fin 4) ∧
      (pathGraph 4).rainbowVertexConnectionNumber = 2 ∧
      ¬ (pathGraph 4).IsKRainbowVertexColored 1 :=
  ⟨inferInstance, rainbowVertexConnectionNumber_pathGraph_four, by
    have h := rainbowVertexConnectionNumber_pathGraph_four
    rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl,
      rainbowVertexConnectionNumber_eq_add_one_iff] at h
    exact h.2⟩

end Witnesses

end SimpleGraph
