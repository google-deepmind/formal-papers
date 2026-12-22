module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Copy

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Per-Tree Erdős–Sós Conjecture and Extremal Clique-Union Predicates

This module defines the Erdős–Sós conjecture and its extremal clique-union characterization
specialized to a fixed finite tree `T` as pure `Prop` predicates under standard Lean axioms,
together with their bridge from the global `SimpleGraph.ErdosSosConjecture`
(`PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos`), universe-polymorphic transfer lemmas,
and unconditional base-case verifications for `2`-vertex trees.

1. **Per-tree Erdős–Sós conjecture (`SimpleGraph.ErdosSosConjectureFor`)**: for a finite tree `T`
   on `W` with `|W| ≥ 2`, every finite simple graph `G` with `(|W| - 2) |V(G)| < 2 |E(G)|`
   contains a copy of `T`.
2. **Global-to-per-tree specialization (`SimpleGraph.ErdosSosConjecture.for_tree`)**: the global
   `SimpleGraph.ErdosSosConjecture` implies `ErdosSosConjectureFor T` for every finite graph `T`.
3. **Per-tree Erdős–Sós extremal characterization (`SimpleGraph.ErdosSosExtremalConjectureFor`)**:
   for a finite tree `T` on `W` with `|W| ≥ 2`, every `T`-free finite simple graph `G` attaining
   `(|W| - 2) |V(G)| ≤ 2 |E(G)|` has every connected component a clique of order `|W| - 1`.
4. **Base case `|V(T)| = 2`**: both `ErdosSosConjectureFor T` and
   `ErdosSosExtremalConjectureFor T` hold unconditionally for every `2`-vertex tree `T`.

## Main declarations

- `SimpleGraph.ErdosSosConjectureFor`, `SimpleGraph.ErdosSosConjectureFor_def`,
  `SimpleGraph.ErdosSosConjectureFor_iff`, `SimpleGraph.ErdosSosConjectureFor.isContained`,
  `SimpleGraph.ErdosSosConjecture.for_tree`
- `SimpleGraph.ErdosSosExtremalConjectureFor`, `SimpleGraph.ErdosSosExtremalConjectureFor_def`,
  `SimpleGraph.ErdosSosExtremalConjectureFor_iff`,
  `SimpleGraph.ErdosSosExtremalConjectureFor.connectedComponent_isClique`
- `SimpleGraph.erdosSosConjectureFor_of_card_eq_two`,
  `SimpleGraph.erdosSosExtremalConjectureFor_of_card_eq_two`

## References

- P. Erdős, *Extremal problems in graph theory*, in Theory of Graphs and its Applications
  (Proc. Sympos. Smolenice, 1963), Publ. House Czechoslovak Acad. Sci., Prague (1964), 29–36.
* Xiutao Zhu, Yaojun Chen, *Extremal problems for a matching and any other graph*,
  arXiv:2307.11983 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

section ErdosSosConjectureDefs

/-- The Erdős–Sós conjecture (Erdős 1964) specialized to a fixed finite graph `T`: if `T` is a
tree on at least `2` vertices, then every finite simple graph `G` with
`(|V(T)| - 2) * |V(G)| < 2 * |E(G)|` contains a copy of `T`. -/
def ErdosSosConjectureFor {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop :=
  T.IsTree → 2 ≤ Fintype.card W →
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset → T ⊑ G

/-- Definitional unfolding of `SimpleGraph.ErdosSosConjectureFor`. -/
theorem ErdosSosConjectureFor_def {W : Type*} [Fintype W] (T : SimpleGraph W) :
    ErdosSosConjectureFor T =
      (T.IsTree → 2 ≤ Fintype.card W →
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset → T ⊑ G) := by
  rfl

/-- Logical equivalence unfolding `SimpleGraph.ErdosSosConjectureFor`. -/
@[simp]
theorem ErdosSosConjectureFor_iff {W : Type*} [Fintype W] {T : SimpleGraph W} :
    ErdosSosConjectureFor T ↔
      (T.IsTree → 2 ≤ Fintype.card W →
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset → T ⊑ G) := by
  rfl

/-- The global Erdős–Sós conjecture (`SimpleGraph.ErdosSosConjecture`) implies the per-tree
predicate `SimpleGraph.ErdosSosConjectureFor T` for every finite graph `T`. -/
theorem ErdosSosConjecture.for_tree (hES : ErdosSosConjecture) {W : Type*} [Fintype W]
    (T : SimpleGraph W) : ErdosSosConjectureFor T := by
  intro hT hcard V _ G _ hedges
  exact isContained_of_isTree_of_mul_card_lt_two_mul_edgeFinset hES T hT hcard hedges

/-- Extremal clique-union characterization for the Erdős–Sós conjecture specialized to a fixed
finite graph `T`: if `T` is a tree on at least `2` vertices, then every `T`-free finite simple
graph `G` attaining `(|V(T)| - 2) * |V(G)| ≤ 2 * |E(G)|` has every connected component a complete
graph of order `|V(T)| - 1`. -/
def ErdosSosExtremalConjectureFor {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop :=
  T.IsTree → 2 ≤ Fintype.card W →
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      T.Free G → (Fintype.card W - 2) * Fintype.card V ≤ 2 * #G.edgeFinset →
        ∀ D : G.ConnectedComponent,
          Nat.card D.supp = Fintype.card W - 1 ∧
            ∀ a b : D.supp, a ≠ b → (G.induce D.supp).Adj a b

/-- Definitional unfolding of `SimpleGraph.ErdosSosExtremalConjectureFor`. -/
theorem ErdosSosExtremalConjectureFor_def {W : Type*} [Fintype W] (T : SimpleGraph W) :
    ErdosSosExtremalConjectureFor T =
      (T.IsTree → 2 ≤ Fintype.card W →
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          T.Free G → (Fintype.card W - 2) * Fintype.card V ≤ 2 * #G.edgeFinset →
            ∀ D : G.ConnectedComponent,
              Nat.card D.supp = Fintype.card W - 1 ∧
                ∀ a b : D.supp, a ≠ b → (G.induce D.supp).Adj a b) := by
  rfl

/-- Logical equivalence unfolding `SimpleGraph.ErdosSosExtremalConjectureFor`. -/
@[simp]
theorem ErdosSosExtremalConjectureFor_iff {W : Type*} [Fintype W] {T : SimpleGraph W} :
    ErdosSosExtremalConjectureFor T ↔
      (T.IsTree → 2 ≤ Fintype.card W →
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          T.Free G → (Fintype.card W - 2) * Fintype.card V ≤ 2 * #G.edgeFinset →
            ∀ D : G.ConnectedComponent,
              Nat.card D.supp = Fintype.card W - 1 ∧
                ∀ a b : D.supp, a ≠ b → (G.induce D.supp).Adj a b) := by
  rfl

private lemma card_edgeFinset_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : #G₁.edgeFinset = #G₂.edgeFinset := by
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ by
      induction a using Sym2.ind with
      | _ u v =>
        simpa [mem_edgeFinset, e.map_rel_iff] using mem_edgeFinset.mp ha)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ by
      induction b using Sym2.ind with
      | _ u v =>
        refine ⟨s(e.symm u, e.symm v), mem_edgeFinset.mpr ?_, by simp⟩
        exact (e.map_rel_iff).mp (by simpa using mem_edgeFinset.mp hb))

/-- Universe-polymorphic application of `SimpleGraph.ErdosSosConjectureFor` to any finite host
graph `G`. -/
theorem ErdosSosConjectureFor.isContained {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} (hES : ErdosSosConjectureFor T) (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedges : (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset) :
    T ⊑ G := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g G₀ := Iso.map e G
  have hedge : #G.edgeFinset = #G₀.edgeFinset := card_edgeFinset_iso hiso
  obtain ⟨f⟩ := hES hT hcard G₀ (by simpa [Fintype.card_fin, ← hedge] using hedges)
  exact ⟨hiso.symm.toCopy.comp f⟩

/-- Universe-polymorphic application of `SimpleGraph.ErdosSosExtremalConjectureFor` to any finite
`T`-free host graph `G`. -/
theorem ErdosSosExtremalConjectureFor.connectedComponent_isClique {W V : Type*}
    [Fintype W] [Fintype V] {T : SimpleGraph W} (hExt : ErdosSosExtremalConjectureFor T)
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : T.Free G) (hedges : (Fintype.card W - 2) * Fintype.card V ≤ 2 * #G.edgeFinset)
    (D : G.ConnectedComponent) :
    Nat.card D.supp = Fintype.card W - 1 ∧
      ∀ a b : D.supp, a ≠ b → (G.induce D.supp).Adj a b := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g G₀ := Iso.map e G
  have hedge : #G.edgeFinset = #G₀.edgeFinset := card_edgeFinset_iso hiso
  have hfree₀ : T.Free G₀ := (free_congr .refl hiso).mp hfree
  let D₀ : G₀.ConnectedComponent := ConnectedComponent.map hiso.toHom D
  have hD₀ := hExt hT hcard G₀ hfree₀ (by simpa [Fintype.card_fin, ← hedge] using hedges) D₀
  have hmem : ∀ v : V, v ∈ D.supp ↔ hiso v ∈ D₀.supp := fun v ↦ by
    constructor
    · intro hv
      change G₀.connectedComponentMk (hiso v) = ConnectedComponent.map hiso.toHom D
      have h1 : G.connectedComponentMk v = D := hv
      rw [← h1]
      rfl
    · intro hv
      change G.connectedComponentMk v = D
      have h1 : G₀.connectedComponentMk (hiso v) = ConnectedComponent.map hiso.toHom D := hv
      obtain ⟨w, hw⟩ := D.exists_rep
      rw [← hw] at h1 ⊢
      change G₀.connectedComponentMk (hiso v) = G₀.connectedComponentMk (hiso w) at h1
      have hreach : G₀.Reachable (hiso v) (hiso w) := ConnectedComponent.exact h1
      have hreach' : G.Reachable v w := by
        simpa [hiso.symm_apply_apply] using hreach.map hiso.symm.toHom
      exact ConnectedComponent.sound hreach'
  let eD : D.supp ≃ D₀.supp :=
    { toFun := fun x ↦ ⟨hiso x.val, (hmem x.val).mp x.property⟩
      invFun := fun y ↦ ⟨hiso.symm y.val, (hmem (hiso.symm y.val)).mpr (by simp [y.property])⟩
      left_inv := fun x ↦ Subtype.ext (hiso.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (hiso.apply_symm_apply y.val) }
  refine ⟨(Nat.card_congr eD).trans hD₀.1, fun a b hab ↦ ?_⟩
  have hadj₀ : G₀.Adj (hiso a.val) (hiso b.val) :=
    hD₀.2 (eD a) (eD b) (fun h ↦ hab (eD.injective h))
  exact (hiso.map_rel_iff).mp hadj₀

/-- Base case `|V(T)| = 2`: `SimpleGraph.ErdosSosConjectureFor T` holds unconditionally for every
`2`-vertex graph `T`. -/
theorem erdosSosConjectureFor_of_card_eq_two {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hcard : Fintype.card W = 2) : ErdosSosConjectureFor T := by
  intro hT _ V _ G _ hedges
  classical
  have hedge : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hedge
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    obtain ⟨w₀⟩ := hT.connected.nonempty
    let f : W → V := fun w ↦ if w = w₀ then u else v
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x = w₀ <;> by_cases hy : y = w₀
      · exact hx.trans hy.symm
      · exfalso; simp only [f, hx, ↓reduceIte, hy] at hxy; exact huv.ne hxy
      · exfalso; simp only [f, hx, ↓reduceIte, hy] at hxy; exact huv.ne hxy.symm
      · have hcard_erase : #(Finset.univ.erase w₀) = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hcard]
        obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp hcard_erase
        have hx1 : x = w₁ := Finset.mem_singleton.mp (hw₁ ▸ Finset.mem_erase.mpr
          ⟨hx, Finset.mem_univ x⟩)
        have hy1 : y = w₁ := Finset.mem_singleton.mp (hw₁ ▸ Finset.mem_erase.mpr
          ⟨hy, Finset.mem_univ y⟩)
        exact hx1.trans hy1.symm
    refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩⟩
    by_cases hx : x = w₀
    · have hy : y ≠ w₀ := fun hy0 ↦ hxy.ne (hx.trans hy0.symm)
      simp only [f, hx, ↓reduceIte, hy]; exact huv
    · by_cases hy : y = w₀
      · simp only [f, hx, ↓reduceIte, hy]; exact huv.symm
      · exact absurd (hf_inj (by simp [f, hx, hy])) hxy.ne

/-- Base case `|V(T)| = 2`: `SimpleGraph.ErdosSosExtremalConjectureFor T` holds unconditionally for
every `2`-vertex tree `T` (every `K₂`-free graph is edgeless, so every connected component is a
singleton clique `K₁`). -/
theorem erdosSosExtremalConjectureFor_of_card_eq_two {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hcard : Fintype.card W = 2) : ErdosSosExtremalConjectureFor T := by
  intro hT _ V _ G _ hfree _ D
  have hno_adj : ∀ x y : V, ¬ G.Adj x y := fun x y hxy ↦ by
    have hpos : (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset := by
      have h1 : 0 < #G.edgeFinset := Finset.card_pos.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy⟩
      rw [hcard]
      omega
    exact hfree (erdosSosConjectureFor_of_card_eq_two T hcard hT (by omega) G hpos)
  obtain ⟨v₀, hv₀⟩ := D.exists_rep
  have hsub : ∀ x : D.supp, x.val = v₀ := by
    intro ⟨x, hx⟩
    have hreach : G.Reachable x v₀ := ConnectedComponent.exact (hx.trans hv₀.symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => rfl
    | @cons _ b _ hab _ => exact (hno_adj x b hab).elim
  have huniq : Unique D.supp :=
    { default := ⟨v₀, hv₀⟩
      uniq := fun x ↦ Subtype.ext (hsub x) }
  refine ⟨by rw [Nat.card_unique, hcard], fun a b hab ↦ ?_⟩
  exact (hab ((huniq.uniq a).trans (huniq.uniq b).symm)).elim

end ErdosSosConjectureDefs

end SimpleGraph
