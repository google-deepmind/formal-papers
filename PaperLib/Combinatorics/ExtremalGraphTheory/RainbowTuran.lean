/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import PaperLib.Combinatorics.EdgeColoring.Vizing

/-!
# Rainbow Subgraphs and Rainbow Turán Numbers

This module develops rainbow edge colorings, rainbow subgraph copies, rainbow-free proper edge
colorings, and the rainbow Turán number `PaperLib.SimpleGraph.rainbowExtremalNumber` (denoted
`ex^*(n, F)` in extremal graph theory, introduced by Keevash, Mubayi, Sudakov, and Verstraëte)
on Mathlib's canonical `SimpleGraph` and `SimpleGraph.EdgeLabeling` types. All public declarations
live in `namespace PaperLib.SimpleGraph` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.IsRainbowEdgeColoring`: predicate that an edge labeling
  `c : G.EdgeLabeling α` is injective on `G.edgeSet`.
* `PaperLib.SimpleGraph.IsRainbowCopy`: predicate that a subgraph copy `f : Copy F G` is rainbow
  under `c : G.EdgeLabeling α`.
* `PaperLib.SimpleGraph.IsRainbowFree`: predicate that no copy of `F` in `G` is rainbow under `c`.
* `PaperLib.SimpleGraph.HasRainbowFreeProperColoring`: predicate that `G` admits a proper edge
  coloring `c : G.EdgeLabeling ℕ` under which `G` is rainbow-`F`-free.
* `PaperLib.SimpleGraph.rainbowExtremalNumber`: maximum number of edges in an `n`-vertex simple
  graph admitting a rainbow-`F`-free proper edge coloring.

## Main results

* **Rainbow colorings, copies, and freeness**:
  `PaperLib.SimpleGraph.IsRainbowEdgeColoring.isProperEdgeColoring`,
  `PaperLib.SimpleGraph.IsRainbowEdgeColoring.compRight_of_injective`,
  `PaperLib.SimpleGraph.IsRainbowEdgeColoring.pullback_of_injective`,
  `PaperLib.SimpleGraph.isRainbowCopy_compRight_iff`,
  `PaperLib.SimpleGraph.IsRainbowCopy.ncard_edgeSet_le_card`,
  `PaperLib.SimpleGraph.isRainbowFree_of_free`,
  `PaperLib.SimpleGraph.isRainbowFree_compRight_iff`,
  `PaperLib.SimpleGraph.IsRainbowFree.pullback_copy`,
  `PaperLib.SimpleGraph.IsRainbowFree.of_isContained`,
  `PaperLib.SimpleGraph.isRainbowFree_of_card_lt_ncard_edgeSet`.
* **Existence, monotonicity, and component transfer**:
  `PaperLib.SimpleGraph.hasRainbowFreeProperColoring_of_color`,
  `PaperLib.SimpleGraph.hasRainbowFreeProperColoring_of_free`,
  `PaperLib.SimpleGraph.hasRainbowFreeProperColoring_of_colorable_lineGraph_lt`,
  `PaperLib.SimpleGraph.HasRainbowFreeProperColoring.of_copy`,
  `PaperLib.SimpleGraph.HasRainbowFreeProperColoring.mono_right`,
  `PaperLib.SimpleGraph.HasRainbowFreeProperColoring.of_isContained`,
  `PaperLib.SimpleGraph.hasRainbowFreeProperColoring_congr`,
  `PaperLib.SimpleGraph.HasRainbowFreeProperColoring.connectedComponent`,
  `PaperLib.SimpleGraph.hasRainbowFreeProperColoring_of_connectedComponents`.
* **Rainbow Turán number bounds and invariance**:
  `PaperLib.SimpleGraph.rainbowExtremalNumber_of_fintypeCard_eq`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_rainbowExtremalNumber`,
  `PaperLib.SimpleGraph.rainbowExtremalNumber_le_iff`,
  `PaperLib.SimpleGraph.lt_rainbowExtremalNumber_iff`,
  `PaperLib.SimpleGraph.extremalNumber_le_rainbowExtremalNumber`,
  `PaperLib.SimpleGraph.IsContained.rainbowExtremalNumber_le`,
  `PaperLib.SimpleGraph.rainbowExtremalNumber_congr`,
  `PaperLib.SimpleGraph.rainbowExtremalNumber_congr_right`,
  `PaperLib.SimpleGraph.div_mul_card_edgeFinset_le_rainbowExtremalNumber`.
* **Exact separation for `C_4` on `4` vertices**:
  `PaperLib.SimpleGraph.hasRainbowFreeProperColoring_top_fin_four_cycleGraph_four`,
  `PaperLib.SimpleGraph.rainbowExtremalNumber_four_cycleGraph_four`,
  `PaperLib.SimpleGraph.extremalNumber_lt_rainbowExtremalNumber_four_cycleGraph_four`.

## References

* P. Keevash, D. Mubayi, B. Sudakov, and J. Verstraëte, *Rainbow Turán problems*, Combin. Probab.
  Comput. **16** (2007), no. 1, 109–126, `doi:10.1017/s0963548306007760`.
* N. Alon, T. Jiang, Z. Miller, and D. Pritikin, *Properly colored subgraphs and rainbow subgraphs
  in edge-colorings with local constraints*, Random Structures Algorithms **23** (2003), no. 4,
  409–433, `doi:10.1002/rsa.10102`.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  `doi:10.1017/9781009310956`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000,
  `doi:10.1002/0471722154`.
* Anastasia Halfpap, *A note on the rainbow Turán number of brooms with length 2 handles*,
  arXiv:2512.15978 (2025) (source licensed under CC BY 4.0).

## Tags

rainbow Turan number, rainbow subgraph, proper edge coloring, extremal graph theory
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Fintype

section RainbowDefinitions

variable {V W V' W' α β : Type*}

/-- An edge labeling `c : G.EdgeLabeling α` is a *rainbow edge coloring* of `G` if all edges of
`G` receive distinct colors under `c` (that is, `c` is injective). -/
@[expose] def IsRainbowEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  Function.Injective c

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRainbowEdgeColoring`. -/
lemma isRainbowEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsRainbowEdgeColoring G c = Function.Injective c :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsRainbowEdgeColoring` as injectivity of `c`. -/
@[simp]
lemma isRainbowEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    IsRainbowEdgeColoring G c ↔ Function.Injective c :=
  Iff.rfl

/-- Every rainbow edge coloring of `G` is in particular a proper edge coloring of `G`. -/
theorem IsRainbowEdgeColoring.isProperEdgeColoring {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : IsRainbowEdgeColoring G c) : G.IsProperEdgeColoring c := by
  rw [isProperEdgeColoring_iff]
  intro e₁ e₂ hadj heq
  exact hadj.ne (hc heq)

/-- Post-composing a rainbow edge coloring with an injective map preserves rainbowness. -/
theorem IsRainbowEdgeColoring.compRight_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : IsRainbowEdgeColoring G c) {g : α → β} (hg : Function.Injective g) :
    IsRainbowEdgeColoring G (c.compRight g) :=
  hg.comp hc

/-- Pulling back a rainbow edge coloring along an injective graph homomorphism preserves
rainbowness. -/
theorem IsRainbowEdgeColoring.pullback_of_injective {G : SimpleGraph V} {H : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : IsRainbowEdgeColoring G c) (f : H →g G)
    (hf : Function.Injective f) : IsRainbowEdgeColoring H (c.pullback f) := by
  intro e₁ e₂ h
  apply Subtype.ext
  have hmap : f.mapEdgeSet e₁ = f.mapEdgeSet e₂ := hc h
  have hval : Sym2.map f e₁.val = Sym2.map f e₂.val := congrArg Subtype.val hmap
  exact Sym2.map.injective hf hval

/-- A subgraph copy `f : Copy F G` is *rainbow* under `c : G.EdgeLabeling α` if the pulled-back
edge labeling `c.pullback f.toHom` assigns distinct colors to distinct edges of `F`. -/
@[expose] def IsRainbowCopy {G : SimpleGraph V} {F : SimpleGraph W}
    (c : G.EdgeLabeling α) (f : Copy F G) : Prop :=
  IsRainbowEdgeColoring F (c.pullback f.toHom)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRainbowCopy`. -/
lemma isRainbowCopy_def {G : SimpleGraph V} {F : SimpleGraph W}
    (c : G.EdgeLabeling α) (f : Copy F G) :
    IsRainbowCopy c f = IsRainbowEdgeColoring F (c.pullback f.toHom) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsRainbowCopy`. -/
@[simp]
lemma isRainbowCopy_iff {G : SimpleGraph V} {F : SimpleGraph W}
    {c : G.EdgeLabeling α} {f : Copy F G} :
    IsRainbowCopy c f ↔ Function.Injective (c.pullback f.toHom) :=
  Iff.rfl

/-- Post-composing an edge coloring with an injective map preserves whether a copy is rainbow. -/
theorem isRainbowCopy_compRight_iff {G : SimpleGraph V} {F : SimpleGraph W}
    {c : G.EdgeLabeling α} {f : Copy F G} {g : α → β} (hg : Function.Injective g) :
    IsRainbowCopy (c.compRight g) f ↔ IsRainbowCopy c f := by
  constructor
  · intro h e₁ e₂ heq
    exact h (congrArg g heq)
  · intro h e₁ e₂ heq
    exact h (hg heq)

/-- If a finite graph `F` admits a rainbow copy in `G` under a coloring into a finite color type
`α`, then `F.edgeSet.ncard ≤ Fintype.card α`. -/
theorem IsRainbowCopy.ncard_edgeSet_le_card {G : SimpleGraph V} {F : SimpleGraph W}
    [Finite F.edgeSet] [Fintype α] {c : G.EdgeLabeling α} {f : Copy F G}
    (hf : IsRainbowCopy c f) : F.edgeSet.ncard ≤ Fintype.card α := by
  classical
  let inst : Fintype F.edgeSet := Fintype.ofFinite F.edgeSet
  rw [Set.ncard_eq_toFinset_card' F.edgeSet]
  have h1 : Fintype.card F.edgeSet ≤ Fintype.card α := Fintype.card_le_of_injective _ hf
  simpa [Set.toFinset_card] using h1

/-- A graph `G` with edge labeling `c` is *rainbow-`F`-free* if `G` contains no rainbow copy of
`F` under `c`. -/
@[expose] def IsRainbowFree (F : SimpleGraph W) (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    Prop :=
  ∀ f : Copy F G, ¬ IsRainbowCopy c f

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRainbowFree`. -/
lemma isRainbowFree_def (F : SimpleGraph W) (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsRainbowFree F G c = ∀ f : Copy F G, ¬ IsRainbowCopy c f :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsRainbowFree`. -/
lemma isRainbowFree_iff {F : SimpleGraph W} {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    IsRainbowFree F G c ↔ ∀ f : Copy F G, ¬ IsRainbowCopy c f :=
  Iff.rfl

/-- An `F`-free graph is rainbow-`F`-free under every edge coloring. -/
theorem isRainbowFree_of_free {F : SimpleGraph W} {G : SimpleGraph V}
    (hfree : F.Free G) (c : G.EdgeLabeling α) : IsRainbowFree F G c :=
  fun f _ ↦ hfree ⟨f⟩

/-- Post-composing an edge coloring with an injective map preserves rainbow-`F`-freeness. -/
theorem isRainbowFree_compRight_iff {F : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {g : α → β} (hg : Function.Injective g) :
    IsRainbowFree F G (c.compRight g) ↔ IsRainbowFree F G c := by
  simp only [isRainbowFree_iff, isRainbowCopy_compRight_iff hg]

private lemma mapEdgeSet_comp {H₁ : SimpleGraph W} {H₂ : SimpleGraph V'} {H₃ : SimpleGraph V}
    (g : Copy H₂ H₃) (f : Copy H₁ H₂) (e : H₁.edgeSet) :
    g.toHom.mapEdgeSet (f.toHom.mapEdgeSet e) = (g.comp f).toHom.mapEdgeSet e :=
  let ⟨e, he⟩ := e
  Subtype.ext (Sym2.ind (fun _ _ _ ↦ rfl) e he)

/-- Pulling back a rainbow-`F`-free edge coloring along a subgraph copy preserves
rainbow-`F`-freeness. -/
theorem IsRainbowFree.pullback_copy {F : SimpleGraph W} {G : SimpleGraph V} {H : SimpleGraph V'}
    {c : G.EdgeLabeling α} (hc : IsRainbowFree F G c) (g : Copy H G) :
    IsRainbowFree F H (c.pullback g.toHom) := by
  intro f hf
  refine hc (g.comp f) ?_
  intro e₁ e₂ heq
  apply hf
  change c (g.toHom.mapEdgeSet (f.toHom.mapEdgeSet e₁)) =
    c (g.toHom.mapEdgeSet (f.toHom.mapEdgeSet e₂))
  rw [mapEdgeSet_comp g f e₁, mapEdgeSet_comp g f e₂]
  exact heq

/-- If `F' ⊑ F`, then every rainbow-`F'`-free edge coloring is rainbow-`F`-free. -/
theorem IsRainbowFree.of_isContained {F' : SimpleGraph W'} {F : SimpleGraph W}
    {G : SimpleGraph V} {c : G.EdgeLabeling α} (hsub : F' ⊑ F) (hc : IsRainbowFree F' G c) :
    IsRainbowFree F G c := by
  obtain ⟨g⟩ := hsub
  intro f hf
  refine hc (f.comp g) ?_
  intro e₁ e₂ heq
  have h1 : g.toHom.mapEdgeSet e₁ = g.toHom.mapEdgeSet e₂ := by
    apply hf
    change c (f.toHom.mapEdgeSet (g.toHom.mapEdgeSet e₁)) =
      c (f.toHom.mapEdgeSet (g.toHom.mapEdgeSet e₂))
    rw [mapEdgeSet_comp f g e₁, mapEdgeSet_comp f g e₂]
    exact heq
  apply Subtype.ext
  exact Sym2.map.injective g.injective (congrArg Subtype.val h1)

/-- If the color palette `α` has fewer colors than `F` has edges, then every coloring of `G` with
colors in `α` is automatically rainbow-`F`-free. -/
theorem isRainbowFree_of_card_lt_ncard_edgeSet {F : SimpleGraph W} {G : SimpleGraph V}
    [Finite F.edgeSet] [Fintype α] (c : G.EdgeLabeling α)
    (hlt : Fintype.card α < F.edgeSet.ncard) : IsRainbowFree F G c := by
  intro f hf
  exact (not_le_of_gt hlt) hf.ncard_edgeSet_le_card

/-- A graph `G` admits a *rainbow-`F`-free proper edge coloring* if there exists a proper edge
coloring `c : G.EdgeLabeling ℕ` under which `G` is rainbow-`F`-free. -/
@[expose] def HasRainbowFreeProperColoring (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ IsRainbowFree F G c

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasRainbowFreeProperColoring`. -/
lemma hasRainbowFreeProperColoring_def (F : SimpleGraph W) (G : SimpleGraph V) :
    HasRainbowFreeProperColoring F G =
      ∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ IsRainbowFree F G c :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.HasRainbowFreeProperColoring`. -/
lemma hasRainbowFreeProperColoring_iff {F : SimpleGraph W} {G : SimpleGraph V} :
    HasRainbowFreeProperColoring F G ↔
      ∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ IsRainbowFree F G c :=
  Iff.rfl

/-- For a graph with finitely many edges, any proper rainbow-`F`-free edge coloring into an
arbitrary color type `α` yields `HasRainbowFreeProperColoring F G`. -/
theorem hasRainbowFreeProperColoring_of_color {F : SimpleGraph W} {G : SimpleGraph V}
    [Finite G.edgeSet] {c : G.EdgeLabeling α}
    (hprop : G.IsProperEdgeColoring c) (hrf : IsRainbowFree F G c) :
    HasRainbowFreeProperColoring F G := by
  classical
  have : Finite (Set.range c) := Set.finite_range c
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range c)
  let emb : Set.range c → ℕ := fun x ↦ (e x).val
  have hemb : Function.Injective emb := Fin.val_injective.comp e.injective
  let c' : G.EdgeLabeling ℕ := fun x ↦ emb ⟨c x, x, rfl⟩
  have hprop' : G.IsProperEdgeColoring c' := by
    rw [isProperEdgeColoring_iff] at hprop ⊢
    intro e₁ e₂ hadj heq
    exact hprop hadj (congrArg Subtype.val (hemb heq))
  have hrf' : IsRainbowFree F G c' := by
    intro f hf
    refine hrf f ?_
    intro x₁ x₂ heq
    apply hf
    change emb ⟨c (f.toHom.mapEdgeSet x₁), _, rfl⟩ = emb ⟨c (f.toHom.mapEdgeSet x₂), _, rfl⟩
    congr 1
    exact Subtype.ext heq
  exact ⟨c', hprop', hrf'⟩

/-- Every finite `F`-free simple graph admits a rainbow-`F`-free proper edge coloring. -/
theorem hasRainbowFreeProperColoring_of_free {F : SimpleGraph W} {G : SimpleGraph V}
    [Finite G.edgeSet] (hfree : F.Free G) :
    HasRainbowFreeProperColoring F G := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  let c : G.EdgeLabeling ℕ := fun x ↦ (e x).val
  have hinj : IsRainbowEdgeColoring G c := Fin.val_injective.comp e.injective
  exact ⟨c, hinj.isProperEdgeColoring, isRainbowFree_of_free hfree c⟩

/-- If `G` has a proper `m`-edge-coloring with `m < |E(F)|`, then `G` admits a rainbow-`F`-free
proper edge coloring. -/
theorem hasRainbowFreeProperColoring_of_colorable_lineGraph_lt {F : SimpleGraph W}
    {G : SimpleGraph V} [Finite F.edgeSet] {m : ℕ}
    (hcol : G.lineGraph.Colorable m) (hlt : m < F.edgeSet.ncard) :
    HasRainbowFreeProperColoring F G := by
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring] at hcol
  obtain ⟨c, hprop⟩ := hcol
  have hrf : IsRainbowFree F G c := by
    refine isRainbowFree_of_card_lt_ncard_edgeSet c ?_
    simpa using hlt
  exact ⟨c.compRight Fin.val, hprop.compRight_of_injective Fin.val_injective,
    (isRainbowFree_compRight_iff Fin.val_injective).2 hrf⟩

/-- Transfer of `HasRainbowFreeProperColoring` along a subgraph copy into `G`. -/
theorem HasRainbowFreeProperColoring.of_copy {F : SimpleGraph W} {G : SimpleGraph V}
    {H : SimpleGraph V'} (hG : HasRainbowFreeProperColoring F G) (g : Copy H G) :
    HasRainbowFreeProperColoring F H := by
  obtain ⟨c, hprop, hrf⟩ := hG
  exact ⟨c.pullback g.toHom, hprop.pullback_of_injective g.toHom g.injective, hrf.pullback_copy g⟩

/-- Transfer of `HasRainbowFreeProperColoring` along `H ≤ G`. -/
theorem HasRainbowFreeProperColoring.mono_right {F : SimpleGraph W} {G H : SimpleGraph V}
    (hG : HasRainbowFreeProperColoring F G) (hHG : H ≤ G) :
    HasRainbowFreeProperColoring F H :=
  hG.of_copy ⟨Hom.ofLE hHG, Function.injective_id⟩

/-- Monotonicity of `HasRainbowFreeProperColoring` in the forbidden graph `F`. -/
theorem HasRainbowFreeProperColoring.of_isContained {F' : SimpleGraph W'} {F : SimpleGraph W}
    {G : SimpleGraph V} (hsub : F' ⊑ F) (hG : HasRainbowFreeProperColoring F' G) :
    HasRainbowFreeProperColoring F G := by
  obtain ⟨c, hprop, hrf⟩ := hG
  exact ⟨c, hprop, hrf.of_isContained hsub⟩

/-- Isomorphism invariance of `HasRainbowFreeProperColoring`. -/
theorem hasRainbowFreeProperColoring_congr {F : SimpleGraph W} {F' : SimpleGraph W'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (eF : F ≃g F') (eG : G ≃g G') :
    HasRainbowFreeProperColoring F G ↔ HasRainbowFreeProperColoring F' G' :=
  ⟨fun h ↦ (h.of_isContained ⟨eF.toCopy⟩).of_copy eG.symm.toCopy,
   fun h ↦ (h.of_isContained ⟨eF.symm.toCopy⟩).of_copy eG.toCopy⟩

/-- Every connected component of a graph admitting a rainbow-`F`-free proper edge coloring inherits
a rainbow-`F`-free proper edge coloring. -/
theorem HasRainbowFreeProperColoring.connectedComponent {F : SimpleGraph W} {G : SimpleGraph V}
    (hG : HasRainbowFreeProperColoring F G) (C : G.ConnectedComponent) :
    HasRainbowFreeProperColoring F C.toSimpleGraph :=
  hG.of_copy ⟨C.toSimpleGraph_hom, Subtype.val_injective⟩

private lemma edgeColor_component_congr {G : SimpleGraph V}
    (cC : ∀ C : G.ConnectedComponent, C.toSimpleGraph.EdgeLabeling ℕ)
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂)
    {u₁ v₁ : C₁} {u₂ v₂ : C₂} (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val)
    (h₁ : G.Adj u₁.val v₁.val) (h₂ : G.Adj u₂.val v₂.val) :
    cC C₁ ⟨s(u₁, v₁), h₁⟩ = cC C₂ ⟨s(u₂, v₂), h₂⟩ := by
  subst hC
  have hu' : u₁ = u₂ := Subtype.ext hu
  have hv' : v₁ = v₂ := Subtype.ext hv
  subst hu'
  subst hv'
  rfl

/-- If `F` is connected and every connected component of `G` admits a rainbow-`F`-free proper edge
coloring, then `G` admits a rainbow-`F`-free proper edge coloring. -/
theorem hasRainbowFreeProperColoring_of_connectedComponents {F : SimpleGraph W} {G : SimpleGraph V}
    (hF : F.Connected) (hcomp : ∀ C : G.ConnectedComponent,
      HasRainbowFreeProperColoring F C.toSimpleGraph) :
    HasRainbowFreeProperColoring F G := by
  classical
  -- Step 1: Choose componentwise colorings and glue them along connected components.
  choose cC hpropC hrfC using hcomp
  let c : G.EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v hadj ↦ cC (G.connectedComponentMk u)
      ⟨s(⟨u, rfl⟩, ⟨v, ConnectedComponent.eq.2 hadj.reachable.symm⟩), hadj⟩)
    (fun u v hadj ↦ by
      have hsym : cC (G.connectedComponentMk v)
          ⟨s(⟨v, rfl⟩, ⟨u, ConnectedComponent.eq.2 hadj.reachable⟩), hadj.symm⟩ =
          cC (G.connectedComponentMk v)
          ⟨s(⟨u, ConnectedComponent.eq.2 hadj.reachable⟩, ⟨v, rfl⟩), hadj⟩ := by
        congr 1
        exact Subtype.ext Sym2.eq_swap
      exact hsym.trans (edgeColor_component_congr cC
        (ConnectedComponent.eq.2 hadj.reachable.symm) rfl rfl hadj hadj))
  have hc_get : ∀ (C : G.ConnectedComponent) (u v : C) (hadj : G.Adj u.val v.val),
      c.get u.val v.val hadj = cC C ⟨s(u, v), hadj⟩ := by
    intro C u v hadj
    rw [EdgeLabeling.get_mk]
    exact edgeColor_component_congr cC u.property rfl rfl hadj hadj
  refine ⟨c, ?_, ?_⟩
  -- Step 2: Verify properness from componentwise properness.
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    let C := G.connectedComponentMk v
    let v' : C := ⟨v, rfl⟩
    let w₁' : C := ⟨w₁, ConnectedComponent.eq.2 h₁.reachable.symm⟩
    let w₂' : C := ⟨w₂, ConnectedComponent.eq.2 h₂.reachable.symm⟩
    have hp := (isProperEdgeColoring_iff_forall_adj.1 (hpropC C)) v' w₁' w₂' h₁ h₂
    have heq' : cC C ⟨s(v', w₁'), h₁⟩ = cC C ⟨s(v', w₂'), h₂⟩ := by
      rw [← hc_get C v' w₁' h₁, ← hc_get C v' w₂' h₂]
      exact heq
    exact congrArg Subtype.val (hp heq')
  -- Step 3: Factor any copy of connected `F` through a single component to rule out rainbows.
  · intro f hf
    obtain ⟨w₀⟩ := hF.nonempty
    let C := G.connectedComponentMk (f w₀)
    have hmem : ∀ w : W, f w ∈ C := fun w ↦
      ConnectedComponent.eq.2 ((hF w w₀).map f.toHom)
    let fHom : F →g C.toSimpleGraph :=
      { toFun := fun w ↦ ⟨f w, hmem w⟩
        map_rel' := fun hadj ↦ f.toHom.map_rel hadj }
    let fC : Copy F C.toSimpleGraph := ⟨fHom, fun w₁ w₂ h ↦ f.injective (congrArg Subtype.val h)⟩
    refine hrfC C fC ?_
    intro e₁ e₂ heq
    apply hf
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    revert heq
    refine Sym2.ind (fun a₁ b₁ he₁ ↦ ?_) e₁ he₁
    refine Sym2.ind (fun a₂ b₂ he₂ ↦ ?_) e₂ he₂
    intro heq
    have hadj₁ : F.Adj a₁ b₁ := he₁
    have hadj₂ : F.Adj a₂ b₂ := he₂
    have hG₁ : G.Adj (fC a₁).val (fC b₁).val := f.toHom.map_rel hadj₁
    have hG₂ : G.Adj (fC a₂).val (fC b₂).val := f.toHom.map_rel hadj₂
    change c.get (fC a₁).val (fC b₁).val hG₁ = c.get (fC a₂).val (fC b₂).val hG₂
    rw [hc_get C (fC a₁) (fC b₁) hG₁, hc_get C (fC a₂) (fC b₂) hG₂]
    exact heq

end RainbowDefinitions

section RainbowExtremalNumber

variable {n : ℕ} {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}

/-- The rainbow Turán number `ex^*(n, F)` is the maximum number of edges in an `n`-vertex simple
graph admitting a rainbow-`F`-free proper edge coloring. -/
@[expose] noncomputable def rainbowExtremalNumber (n : ℕ) {W : Type*} (F : SimpleGraph W) : ℕ := by
  classical
  exact Finset.sup (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
    HasRainbowFreeProperColoring F G) (#·.edgeFinset)

/-- Definitional unfolding of `PaperLib.SimpleGraph.rainbowExtremalNumber`. -/
lemma rainbowExtremalNumber_def (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    rainbowExtremalNumber n F = (by
      classical
      exact Finset.sup (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        HasRainbowFreeProperColoring F G) (#·.edgeFinset)) :=
  rfl

/-- Transfer of `rainbowExtremalNumber` to any finite vertex type `V` of cardinality `n`. -/
theorem rainbowExtremalNumber_of_fintypeCard_eq [Fintype V] (hc : Fintype.card V = n) :
    rainbowExtremalNumber n F = (by
      classical
      exact Finset.sup (Finset.univ.filter fun G : SimpleGraph V ↦
        HasRainbowFreeProperColoring F G) (#·.edgeFinset)) := by
  classical
  let e := Fintype.equivFinOfCardEq hc
  rw [rainbowExtremalNumber, le_antisymm_iff]
  and_intros
  on_goal 1 =>
    replace e := e.symm
  all_goals
  rw [Finset.sup_le_iff]
  intro G h
  have h' : G.map e.toEmbedding ∈ Finset.univ.filter (HasRainbowFreeProperColoring F ·) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (hasRainbowFreeProperColoring_congr .refl (Iso.map e G)).1 (Finset.mem_filter.1 h).2
  rw [Iso.card_edgeFinset_eq (Iso.map e G)]
  convert @Finset.le_sup _ _ _ _ {G | HasRainbowFreeProperColoring F G} (#·.edgeFinset) _ h'

/-- If `G` admits a rainbow-`F`-free proper edge coloring, then `G` has at most
`rainbowExtremalNumber (Fintype.card V) F` edges. -/
theorem card_edgeFinset_le_rainbowExtremalNumber [Fintype V] [DecidableRel G.Adj]
    (h : HasRainbowFreeProperColoring F G) :
    #G.edgeFinset ≤ rainbowExtremalNumber (Fintype.card V) F := by
  classical
  rw [rainbowExtremalNumber_of_fintypeCard_eq rfl]
  convert @Finset.le_sup _ _ _ _ {G | HasRainbowFreeProperColoring F G} (#·.edgeFinset) G
    (by simpa using h)

/-- Upper-bound characterization of `rainbowExtremalNumber`. -/
theorem rainbowExtremalNumber_le_iff [Fintype V] (F : SimpleGraph W) (m : ℕ) :
    rainbowExtremalNumber (Fintype.card V) F ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        HasRainbowFreeProperColoring F G → #G.edgeFinset ≤ m := by
  classical
  simp_rw [rainbowExtremalNumber_of_fintypeCard_eq rfl, Finset.sup_le_iff, Finset.mem_filter_univ]
  exact ⟨fun h _ _ h' ↦ by convert h _ h', fun h _ h' ↦ by convert h h'⟩

/-- Strict lower-bound characterization of `rainbowExtremalNumber`. -/
theorem lt_rainbowExtremalNumber_iff [Fintype V] (F : SimpleGraph W) (m : ℕ) :
    m < rainbowExtremalNumber (Fintype.card V) F ↔
      ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
        HasRainbowFreeProperColoring F G ∧ m < #G.edgeFinset := by
  classical
  simp_rw [rainbowExtremalNumber_of_fintypeCard_eq rfl, Finset.lt_sup_iff, Finset.mem_filter_univ]
  exact ⟨fun ⟨_, h, h'⟩ ↦ ⟨_, _, h, h'⟩, fun ⟨_, _, h, h'⟩ ↦ ⟨_, h, by convert h'⟩⟩

/-- For every `n` and `F`, the classical Turán number is at most the rainbow Turán number:
`ex(n, F) ≤ ex^*(n, F)` (Keevash–Mubayi–Sudakov–Verstraëte). -/
theorem extremalNumber_le_rainbowExtremalNumber (n : ℕ) (F : SimpleGraph W) :
    extremalNumber n F ≤ rainbowExtremalNumber n F := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  exact card_edgeFinset_le_rainbowExtremalNumber (hasRainbowFreeProperColoring_of_free hfree)

/-- Monotonicity of `rainbowExtremalNumber` in the forbidden graph `F`. -/
theorem IsContained.rainbowExtremalNumber_le {W' : Type*} {F' : SimpleGraph W'} (h : F' ⊑ F) :
    rainbowExtremalNumber n F' ≤ rainbowExtremalNumber n F := by
  rw [← Fintype.card_fin n, rainbowExtremalNumber_le_iff]
  intro G _ hG
  exact card_edgeFinset_le_rainbowExtremalNumber (hG.of_isContained h)

/-- Congruence of `rainbowExtremalNumber` under graph isomorphism. -/
theorem rainbowExtremalNumber_congr {n₁ n₂ : ℕ} {W₁ W₂ : Type*} {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (hn : n₁ = n₂) (e : F₁ ≃g F₂) :
    rainbowExtremalNumber n₁ F₁ = rainbowExtremalNumber n₂ F₂ := by
  subst hn
  exact le_antisymm (IsContained.rainbowExtremalNumber_le ⟨e.toCopy⟩)
    (IsContained.rainbowExtremalNumber_le ⟨e.symm.toCopy⟩)

/-- Right congruence of `rainbowExtremalNumber` under graph isomorphism. -/
theorem rainbowExtremalNumber_congr_right {W₁ W₂ : Type*} {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) :
    rainbowExtremalNumber n F₁ = rainbowExtremalNumber n F₂ :=
  rainbowExtremalNumber_congr rfl e

private def disjointCopiesGraph {U : Type*} (q r : ℕ) (H : SimpleGraph U) :
    SimpleGraph ((Fin q × U) ⊕ Fin r) where
  Adj x y := match x, y with
    | .inl p₁, .inl p₂ => p₁.1 = p₂.1 ∧ H.Adj p₁.2 p₂.2
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl p => exact H.loopless.irrefl p.2 h.2
    | inr _ => exact False.elim h⟩

private def disjointCopiesColoring {U : Type*} (q r : ℕ) {H : SimpleGraph U}
    (cH : H.EdgeLabeling ℕ) : (disjointCopiesGraph q r H).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y hadj ↦ match x, y, hadj with
      | .inl p₁, .inl p₂, ⟨_, h⟩ => cH ⟨s(p₁.2, p₂.2), h⟩)
    (fun x y hadj ↦ by
      cases x with
      | inr _ => exact False.elim hadj
      | inl p₁ =>
        cases y with
        | inr _ => exact False.elim hadj
        | inl p₂ =>
          change cH ⟨s(p₂.2, p₁.2), hadj.2.symm⟩ = cH ⟨s(p₁.2, p₂.2), hadj.2⟩
          congr 1
          exact Subtype.ext Sym2.eq_swap)

private lemma isProperEdgeColoring_disjointCopiesColoring {U : Type*} (q r : ℕ)
    {H : SimpleGraph U} {cH : H.EdgeLabeling ℕ} (hpropH : H.IsProperEdgeColoring cH) :
    (disjointCopiesGraph q r H).IsProperEdgeColoring (disjointCopiesColoring q r cH) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ heq
  cases v with
  | inr _ => exact False.elim h₁
  | inl pv =>
    cases w₁ with
    | inr _ => exact False.elim h₁
    | inl pw₁ =>
      cases w₂ with
      | inr _ => exact False.elim h₂
      | inl pw₂ =>
        have heqH : cH ⟨s(pv.2, pw₁.2), h₁.2⟩ = cH ⟨s(pv.2, pw₂.2), h₂.2⟩ := by
          change (disjointCopiesColoring q r cH).get (.inl pv) (.inl pw₁) h₁ =
            (disjointCopiesColoring q r cH).get (.inl pv) (.inl pw₂) h₂ at heq
          simpa [disjointCopiesColoring, EdgeLabeling.get_mk] using heq
        have hu := (isProperEdgeColoring_iff_forall_adj.1 hpropH) pv.2 pw₁.2 pw₂.2 h₁.2 h₂.2 heqH
        exact congrArg Sum.inl (Prod.ext (h₁.1.symm.trans h₂.1) hu)

private lemma reachable_inr_eq {U : Type*} {q r : ℕ} {H : SimpleGraph U}
    {j : Fin r} {x y : (Fin q × U) ⊕ Fin r}
    (hreach : (disjointCopiesGraph q r H).Reachable x y) (hx : x = .inr j) : y = .inr j := by
  obtain ⟨pw⟩ := hreach
  induction pw with
  | nil => exact hx
  | cons hadj _ _ =>
    subst hx
    exact False.elim hadj

private lemma reachable_inl_fst_eq {U : Type*} {q r : ℕ} {H : SimpleGraph U}
    {x y : (Fin q × U) ⊕ Fin r} (hreach : (disjointCopiesGraph q r H).Reachable x y)
    {i : Fin q} {u : U} (hx : x = .inl (i, u)) : ∃ u' : U, y = .inl (i, u') := by
  obtain ⟨pw⟩ := hreach
  revert i u
  induction pw with
  | nil =>
    intro i u hx
    exact ⟨u, hx⟩
  | @cons x₁ x₂ x₃ hadj _ ih =>
    intro i u hx₁
    subst hx₁
    cases x₂ with
    | inr _ => exact False.elim hadj
    | inl p₂ =>
      have hi : p₂.1 = i := hadj.1.symm
      exact ih (congrArg Sum.inl (Prod.ext hi rfl))

private lemma isRainbowFree_disjointCopiesColoring {U W : Type*} {q r : ℕ}
    {F : SimpleGraph W} {H : SimpleGraph U} (u₀ : U) (hF : F.Connected)
    {cH : H.EdgeLabeling ℕ} (hrfH : IsRainbowFree F H cH) :
    IsRainbowFree F (disjointCopiesGraph q r H) (disjointCopiesColoring q r cH) := by
  classical
  intro f hf
  obtain ⟨w₀⟩ := hF.nonempty
  cases hfw₀ : f w₀ with
  | inr j =>
    have hall : ∀ w : W, f w = .inr j := fun w ↦
      reachable_inr_eq ((hF w₀ w).map f.toHom) hfw₀
    have hsub : Subsingleton W :=
      ⟨fun w₁ w₂ ↦ f.injective ((hall w₁).trans (hall w₂).symm)⟩
    let fHom : F →g H :=
      { toFun := fun _ ↦ u₀
        map_rel' := fun {w₁ w₂} hadj ↦ False.elim (hadj.ne (Subsingleton.elim w₁ w₂)) }
    let fH : Copy F H := ⟨fHom, fun w₁ w₂ _ ↦ Subsingleton.elim w₁ w₂⟩
    refine hrfH fH ?_
    intro e₁ _ _
    rcases e₁ with ⟨e₁, he₁⟩
    exact Sym2.ind (fun a₁ b₁ he₁ ↦ False.elim (he₁.ne (Subsingleton.elim a₁ b₁))) e₁ he₁
  | inl p₀ =>
    have hall : ∀ w : W, ∃ u : U, f w = .inl (p₀.1, u) := fun w ↦
      reachable_inl_fst_eq ((hF w₀ w).map f.toHom) hfw₀
    choose ufn hufn using hall
    let fHom : F →g H :=
      { toFun := ufn
        map_rel' := fun {w₁ w₂} hadj ↦ by
          have h := f.toHom.map_rel hadj
          rw [Copy.toHom_apply, Copy.toHom_apply, hufn w₁, hufn w₂] at h
          exact h.2 }
    let fH : Copy F H := ⟨fHom, fun w₁ w₂ heq ↦ f.injective <| by
      have hEq : ufn w₁ = ufn w₂ := heq
      change f w₁ = f w₂
      rw [hufn w₁, hufn w₂, hEq]⟩
    refine hrfH fH ?_
    intro e₁ e₂ heq
    apply hf
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    revert heq
    refine Sym2.ind (fun a₁ b₁ he₁ ↦ ?_) e₁ he₁
    refine Sym2.ind (fun a₂ b₂ he₂ ↦ ?_) e₂ he₂
    intro heq
    have hc_eq : ∀ {a b : W} (hab : F.Adj a b),
        (disjointCopiesColoring q r cH) (f.toHom.mapEdgeSet ⟨s(a, b), hab⟩) =
          cH (fH.toHom.mapEdgeSet ⟨s(a, b), hab⟩) := by
      intro a b hab
      have hG : (disjointCopiesGraph q r H).Adj (f a) (f b) := f.toHom.map_rel hab
      change (disjointCopiesColoring q r cH).get (f a) (f b) hG =
        cH ⟨s(ufn a, ufn b), fH.toHom.map_rel hab⟩
      revert hG
      rw [hufn a, hufn b]
      intro hG
      simp [disjointCopiesColoring, EdgeLabeling.get_mk]
    exact (hc_eq he₁).trans (heq.trans (hc_eq he₂).symm)

private lemma mul_card_edgeFinset_le_disjointCopiesGraph {U : Type*} [Fintype U]
    {q r : ℕ} {H : SimpleGraph U} [DecidableRel H.Adj]
    [DecidableRel (disjointCopiesGraph q r H).Adj] :
    q * #H.edgeFinset ≤ #(disjointCopiesGraph q r H).edgeFinset := by
  let emb : Fin q × Sym2 U → Sym2 ((Fin q × U) ⊕ Fin r) :=
    fun p ↦ Sym2.map (fun u ↦ Sum.inl (p.1, u)) p.2
  have hmaps : Set.MapsTo emb
      ((Finset.univ ×ˢ H.edgeFinset : Finset (Fin q × Sym2 U)) : Set (Fin q × Sym2 U))
      ((disjointCopiesGraph q r H).edgeFinset : Set (Sym2 ((Fin q × U) ⊕ Fin r))) := by
    rintro ⟨i, e⟩ hp
    have he : e ∈ H.edgeFinset := (Finset.mem_product.1 hp).2
    rw [mem_edgeFinset] at he
    rw [Finset.mem_coe, mem_edgeFinset]
    exact Sym2.ind (fun u v huv ↦ ⟨rfl, huv⟩) e he
  have hinj : Set.InjOn emb
      ((Finset.univ ×ˢ H.edgeFinset : Finset (Fin q × Sym2 U)) : Set (Fin q × Sym2 U)) := by
    rintro ⟨i₁, e₁⟩ _ ⟨i₂, e₂⟩ _ hval
    revert hval
    refine Sym2.ind (fun u₁ v₁ ↦ ?_) e₁
    refine Sym2.ind (fun u₂ v₂ ↦ ?_) e₂
    intro hval
    change s(Sum.inl (i₁, u₁), Sum.inl (i₁, v₁)) =
      s(Sum.inl (i₂, u₂), Sum.inl (i₂, v₂)) at hval
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
      cases h2
      rfl
    · cases h1
      cases h2
      exact Prod.ext rfl Sym2.eq_swap
  have hcard := Finset.card_le_card_of_injOn emb hmaps hinj
  simpa [Finset.card_product, Finset.card_univ, Fintype.card_fin] using hcard

/-- If `F` is connected and an `a`-vertex graph `H` admits a rainbow-`F`-free proper edge
coloring, then taking `n / a` disjoint copies of `H` together with `n % a` isolated vertices yields
`(n / Fintype.card U) * #H.edgeFinset ≤ rainbowExtremalNumber n F`. -/
theorem div_mul_card_edgeFinset_le_rainbowExtremalNumber {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] (hF : F.Connected)
    (hH : HasRainbowFreeProperColoring F H) (n : ℕ) :
    (n / Fintype.card U) * #H.edgeFinset ≤ rainbowExtremalNumber n F := by
  classical
  -- Step 1: Handle the degenerate empty-vertex case and pick a basepoint `u₀ : U`.
  by_cases hU : Fintype.card U = 0
  · simp [hU]
  have hU_nonempty : Nonempty U := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hU)
  obtain ⟨u₀⟩ := hU_nonempty
  obtain ⟨cH, hpropH, hrfH⟩ := hH
  -- Step 2: Form `q` disjoint copies of `H` plus `r` isolated vertices of total order `n`.
  let q := n / Fintype.card U
  let r := n % Fintype.card U
  have hcard_eq : Fintype.card ((Fin q × U) ⊕ Fin r) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm q (Fintype.card U)]
    exact Nat.div_add_mod n (Fintype.card U)
  let G := disjointCopiesGraph q r H
  let cG := disjointCopiesColoring q r cH
  -- Step 3: Combine properness, rainbow-`F`-freeness, and the edge count lower bound.
  have hpropG : G.IsProperEdgeColoring cG := isProperEdgeColoring_disjointCopiesColoring q r hpropH
  have hrfG : IsRainbowFree F G cG := isRainbowFree_disjointCopiesColoring u₀ hF hrfH
  have hle := card_edgeFinset_le_rainbowExtremalNumber (G := G) ⟨cG, hpropG, hrfG⟩
  rw [hcard_eq] at hle
  exact le_trans mul_card_edgeFinset_le_disjointCopiesGraph hle

end RainbowExtremalNumber

/-! ### Non-vacuity and strict-gap witness (`C_4` on `4` vertices) -/

section Witnesses

private theorem ncard_edgeSet_cycleGraph_four : (cycleGraph 4).edgeSet.ncard = 4 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_ofFinset]
  change #(cycleGraph 4).edgeFinset = 4
  decide

/-- The complete graph `⊤ : SimpleGraph (Fin 4)` admits a proper rainbow-`(cycleGraph 4)`-free
edge coloring (obtained from its proper `3`-edge-coloring into `Fin 3`). -/
theorem hasRainbowFreeProperColoring_top_fin_four_cycleGraph_four :
    HasRainbowFreeProperColoring (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) := by
  apply hasRainbowFreeProperColoring_of_colorable_lineGraph_lt (m := 3)
  · rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
    exact ⟨topFinFourEdgeColoring, isProperEdgeColoring_topFinFour⟩
  · rw [ncard_edgeSet_cycleGraph_four]
    omega

/-- On `4` vertices, `rainbowExtremalNumber 4 (cycleGraph 4) = 6`. -/
theorem rainbowExtremalNumber_four_cycleGraph_four :
    rainbowExtremalNumber 4 (cycleGraph 4) = 6 := by
  apply le_antisymm
  · rw [← Fintype.card_fin 4, rainbowExtremalNumber_le_iff]
    intro G _ _
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
      edgeFinset_subset_edgeFinset.2 le_top
    have htop : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
    exact (Finset.card_le_card hsub).trans (le_of_eq htop)
  · have hle := card_edgeFinset_le_rainbowExtremalNumber
      hasRainbowFreeProperColoring_top_fin_four_cycleGraph_four
    have htop : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
    rw [Fintype.card_fin, htop] at hle
    exact hle

private lemma exists_inj_avoiding_pair_fin_four (a b : Fin 4) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ i : Fin 4, s(f i, f (i + 1)) ≠ s(a, b) := by
  revert a b
  decide

private lemma exists_inj_avoiding_edge_fin_four (e : Sym2 (Fin 4)) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ i : Fin 4, s(f i, f (i + 1)) ≠ e :=
  Sym2.ind exists_inj_avoiding_pair_fin_four e

private lemma cycleGraph_four_adj_step {i j : Fin 4} (hadj : (cycleGraph 4).Adj i j) :
    j = i + 1 ∨ i = j + 1 := by
  revert i j hadj
  decide

/-- On `4` vertices, `extremalNumber 4 (cycleGraph 4) < rainbowExtremalNumber 4 (cycleGraph 4)`:
every `5`- or `6`-edge graph on `Fin 4` contains `cycleGraph 4`, whereas `K_4` has a proper
`3`-edge-coloring with zero rainbow `4`-cycles. -/
theorem extremalNumber_lt_rainbowExtremalNumber_four_cycleGraph_four :
    extremalNumber 4 (cycleGraph 4) < rainbowExtremalNumber 4 (cycleGraph 4) := by
  rw [rainbowExtremalNumber_four_cycleGraph_four]
  have hex : extremalNumber 4 (cycleGraph 4) ≤ 4 := by
    rw [← Fintype.card_fin 4, extremalNumber_le_iff]
    intro G _ hfree
    by_contra! hgt
    have hgt' : 4 < #G.edgeFinset := hgt
    have htop_edges : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
      edgeFinset_subset_edgeFinset.2 le_top
    have hadd : #((⊤ : SimpleGraph (Fin 4)).edgeFinset \ G.edgeFinset) + #G.edgeFinset = 6 := by
      rw [Finset.card_sdiff_add_card_eq_card hsub, htop_edges]
    have hdiff : #((⊤ : SimpleGraph (Fin 4)).edgeFinset \ G.edgeFinset) ≤ 1 := by
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdiff with h0 | h1
    · have heq : G = ⊤ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact edgeFinset_inj.1 (Finset.Subset.antisymm hsub h0)
      subst heq
      exact hfree ⟨⟨Hom.ofLE le_top, Function.injective_id⟩⟩
    · obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
      obtain ⟨σ, hσ_inj, hσ⟩ := exists_inj_avoiding_edge_fin_four e
      let fHom : cycleGraph 4 →g G :=
        { toFun := σ
          map_rel' := fun {i j} hadj ↦ by
            have hne : σ i ≠ σ j := hσ_inj.ne hadj.ne
            have htop_mem : s(σ i, σ j) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
              rw [mem_edgeFinset]; exact hne
            have hnot_e : s(σ i, σ j) ≠ e := by
              rcases cycleGraph_four_adj_step hadj with rfl | rfl
              · exact hσ i
              · rw [Sym2.eq_swap]; exact hσ j
            have hmemG : s(σ i, σ j) ∈ G.edgeFinset := by
              by_contra hnotG
              have hmem_sdiff : s(σ i, σ j) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset \ G.edgeFinset :=
                Finset.mem_sdiff.2 ⟨htop_mem, hnotG⟩
              rw [he, Finset.mem_singleton] at hmem_sdiff
              exact hnot_e hmem_sdiff
            exact mem_edgeFinset.1 hmemG }
      exact hfree ⟨⟨fHom, hσ_inj⟩⟩
  omega

end Witnesses

end PaperLib.SimpleGraph
