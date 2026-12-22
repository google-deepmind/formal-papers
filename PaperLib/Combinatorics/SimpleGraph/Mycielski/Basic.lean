module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Mycielskian of a Simple Graph: Construction, Degrees, and Connectedness

This module defines the Mycielskian `PaperLib.SimpleGraph.mycielski G` (`μ(G)`, Mycielski 1955)
of an arbitrary simple graph `G : SimpleGraph V` on the three-part vertex carrier
`PaperLib.SimpleGraph.MycielskiVert V` consisting of original vertices `.orig v`, shadow vertices
`.shadow v`, and the universal shadow neighbor `.apex`, and develops its structural, enumerative,
and connectivity properties.

## Main declarations

* `PaperLib.SimpleGraph.MycielskiVert`: vertex type of the Mycielskian, with constructors `.orig`,
  `.shadow`, and `.apex`.
* `PaperLib.SimpleGraph.MycielskiVert.equivSumOption`,
  `PaperLib.SimpleGraph.card_mycielskiVert`, `PaperLib.SimpleGraph.natCard_mycielskiVert`:
  canonical equivalence `MycielskiVert V ≃ V ⊕ Option V` and vertex cardinality `2 * |V| + 1`.
* `PaperLib.SimpleGraph.MycielskiVert.origEmbedding`,
  `PaperLib.SimpleGraph.MycielskiVert.shadowEmbedding`: canonical injective embeddings
  `V ↪ MycielskiVert V`.
* `PaperLib.SimpleGraph.mycielski`: the Mycielskian simple graph `μ(G)` on `MycielskiVert V`.
* `PaperLib.SimpleGraph.mycielskiOrigEmbedding`, `PaperLib.SimpleGraph.isIndepSet_range_shadow`,
  `PaperLib.SimpleGraph.mycielski_mono`, `PaperLib.SimpleGraph.Iso.mycielski`: canonical induced
  embedding `G ↪g mycielski G`, independence of shadow vertices, subgraph monotonicity, and
  isomorphism functoriality.
* `PaperLib.SimpleGraph.degree_mycielski_orig`, `PaperLib.SimpleGraph.degree_mycielski_shadow`,
  `PaperLib.SimpleGraph.degree_mycielski_apex`, `PaperLib.SimpleGraph.card_edgeFinset_mycielski`:
  exact degree formulas (`2 * deg v`, `deg v + 1`, `|V|`) and edge count `3 * |E(G)| + |V|`.
* `PaperLib.SimpleGraph.mycielski_connected_iff`,
  `PaperLib.SimpleGraph.mycielski_connected_of_forall_exists_adj`,
  `PaperLib.SimpleGraph.Connected.mycielski_of_nontrivial`,
  `PaperLib.SimpleGraph.Connected.mycielski_of_two_le_card`,
  `PaperLib.SimpleGraph.connected_bot_fin_one_and_not_mycielski_connected`: exact
  isolated-vertex-free characterization of connectedness of `μ(G)` and sharpness at `|V| = 1`.
* `PaperLib.SimpleGraph.mycielskiTopFinTwoIsoCycleFive`,
  `PaperLib.SimpleGraph.card_edgeFinset_mycielski_cycleGraph_five`,
  `PaperLib.SimpleGraph.connected_mycielski_cycleGraph_five`: explicit graph isomorphism
  `μ(K₂) ≃g C₅`, together with the edge count (`20`) and connectedness of the Grötzsch graph
  `μ(C₅)`.

## References

* J. Mycielski, *Sur le coloriage des graphes*, Colloq. Math. **3** (1955), no. 2, 161–162,
  `doi:10.4064/cm-3-2-161-162`.
* D. C. Fisher, P. A. McKenna, and E. D. Boyer, *Hamiltonicity, diameter, domination, packing, and
  biclique partitions of Mycielski's graphs*, Discrete Appl. Math. **84** (1998), no. 1–3, 93–105,
  `doi:10.1016/s0166-218x(97)00126-1`.
* R. Balakrishnan and S. Francis Raj, *Connectivity of the Mycielskian of a graph*, Discrete Math.
  **308** (2007), no. 12, 2607–2610, `doi:10.1016/j.disc.2007.05.004`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
* Johan Kok, Susanth C, Sunny Joseph Kalayathankal, *A note on the Brush Numbers of Mycielski
  Graphs, $\mu(G)$*, arXiv:1501.03623 (2015) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open Finset

/-! ### 1. Vertex Carrier `MycielskiVert` and Cardinalities -/

/-- Vertex carrier of the Mycielskian `mycielski G` of a simple graph on `V`, consisting of an
original copy `.orig v` of each vertex `v : V`, a shadow copy `.shadow v` mirroring the original
neighborhood of `v`, and a single `.apex` vertex adjacent to all shadow vertices. -/
inductive MycielskiVert (V : Type*) : Type _
  | /-- Original copy of a vertex `v : V` inside `MycielskiVert V`. -/
    orig (v : V)
  | /-- Shadow copy of a vertex `v : V` inside `MycielskiVert V`. -/
    shadow (v : V)
  | /-- Universal apex vertex adjacent to every shadow vertex in `MycielskiVert V`. -/
    apex
  deriving DecidableEq

/-- `MycielskiVert V` is canonically inhabited by `.apex`. -/
instance instInhabitedMycielskiVert (V : Type*) : Inhabited (MycielskiVert V) := ⟨.apex⟩

/-- When `V` is empty, `.apex` is the unique vertex of `MycielskiVert V`. -/
instance instUniqueMycielskiVert (V : Type*) [IsEmpty V] : Unique (MycielskiVert V) where
  default := .apex
  uniq
    | .orig v => isEmptyElim v
    | .shadow v => isEmptyElim v
    | .apex => rfl

/-- Canonical equivalence `MycielskiVert V ≃ V ⊕ Option V` sending `.orig v` to `.inl v`,
`.shadow v` to `.inr (some v)`, and `.apex` to `.inr none`. -/
@[expose]
def MycielskiVert.equivSumOption (V : Type*) : MycielskiVert V ≃ V ⊕ Option V where
  toFun
    | .orig v => .inl v
    | .shadow v => .inr (some v)
    | .apex => .inr none
  invFun
    | .inl v => .orig v
    | .inr (some v) => .shadow v
    | .inr none => .apex
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with v | (_ | v) <;> rfl

theorem MycielskiVert.equivSumOption_def (V : Type*) :
    MycielskiVert.equivSumOption V =
      { toFun := fun
          | .orig v => .inl v
          | .shadow v => .inr (some v)
          | .apex => .inr none
        invFun := fun
          | .inl v => .orig v
          | .inr (some v) => .shadow v
          | .inr none => .apex
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun y ↦ by rcases y with v | (_ | v) <;> rfl } :=
  rfl

@[simp, grind =]
theorem MycielskiVert.equivSumOption_apply_orig {V : Type*} (v : V) :
    MycielskiVert.equivSumOption V (.orig v) = .inl v :=
  rfl

@[simp, grind =]
theorem MycielskiVert.equivSumOption_apply_shadow {V : Type*} (v : V) :
    MycielskiVert.equivSumOption V (.shadow v) = .inr (some v) :=
  rfl

@[simp, grind =]
theorem MycielskiVert.equivSumOption_apply_apex {V : Type*} :
    MycielskiVert.equivSumOption V .apex = .inr none :=
  rfl

@[simp, grind =]
theorem MycielskiVert.equivSumOption_symm_apply_inl {V : Type*} (v : V) :
    (MycielskiVert.equivSumOption V).symm (.inl v) = .orig v :=
  rfl

@[simp, grind =]
theorem MycielskiVert.equivSumOption_symm_apply_inr_some {V : Type*} (v : V) :
    (MycielskiVert.equivSumOption V).symm (.inr (some v)) = .shadow v :=
  rfl

@[simp, grind =]
theorem MycielskiVert.equivSumOption_symm_apply_inr_none {V : Type*} :
    (MycielskiVert.equivSumOption V).symm (.inr none) = .apex :=
  rfl

/-- `Fintype` structure on `MycielskiVert V` transported from `V ⊕ Option V`. -/
instance instFintypeMycielskiVert (V : Type*) [Fintype V] : Fintype (MycielskiVert V) :=
  Fintype.ofEquiv (V ⊕ Option V) (MycielskiVert.equivSumOption V).symm

/-- `Finite` structure on `MycielskiVert V` transported from `V ⊕ Option V`. -/
instance instFiniteMycielskiVert (V : Type*) [Finite V] : Finite (MycielskiVert V) := by
  cases nonempty_fintype V
  infer_instance

/-- The Mycielskian vertex carrier over a finite type `V` has `2 * Fintype.card V + 1` vertices. -/
@[simp]
theorem card_mycielskiVert {V : Type*} [Fintype V] :
    Fintype.card (MycielskiVert V) = 2 * Fintype.card V + 1 := by
  rw [Fintype.card_congr (MycielskiVert.equivSumOption V), Fintype.card_sum, Fintype.card_option]
  omega

/-- `Nat.card` of `MycielskiVert V` over a finite type `V` equals `2 * Nat.card V + 1`. -/
@[simp]
theorem natCard_mycielskiVert {V : Type*} [Finite V] :
    Nat.card (MycielskiVert V) = 2 * Nat.card V + 1 := by
  cases nonempty_fintype V
  simp only [Nat.card_eq_fintype_card, card_mycielskiVert]

/-- The original-vertex constructor `MycielskiVert.orig` is injective. -/
theorem MycielskiVert.orig_injective (V : Type*) :
    Function.Injective (MycielskiVert.orig : V → MycielskiVert V) :=
  fun _ _ h ↦ by injection h

/-- The shadow-vertex constructor `MycielskiVert.shadow` is injective. -/
theorem MycielskiVert.shadow_injective (V : Type*) :
    Function.Injective (MycielskiVert.shadow : V → MycielskiVert V) :=
  fun _ _ h ↦ by injection h

/-- Canonical embedding `v ↦ .orig v` of `V` into `MycielskiVert V`. -/
@[expose]
def MycielskiVert.origEmbedding (V : Type*) : V ↪ MycielskiVert V :=
  ⟨MycielskiVert.orig, MycielskiVert.orig_injective V⟩

@[simp, grind =]
theorem MycielskiVert.origEmbedding_apply {V : Type*} (v : V) :
    MycielskiVert.origEmbedding V v = .orig v :=
  rfl

/-- Canonical embedding `v ↦ .shadow v` of `V` into `MycielskiVert V`. -/
@[expose]
def MycielskiVert.shadowEmbedding (V : Type*) : V ↪ MycielskiVert V :=
  ⟨MycielskiVert.shadow, MycielskiVert.shadow_injective V⟩

@[simp, grind =]
theorem MycielskiVert.shadowEmbedding_apply {V : Type*} (v : V) :
    MycielskiVert.shadowEmbedding V v = .shadow v :=
  rfl

/-! ### 2. The Mycielskian `PaperLib.SimpleGraph.mycielski` and Basic Adjacency API -/

/-- The Mycielskian simple graph `μ(G)` on `MycielskiVert V`: original vertices induce `G`, each
shadow vertex `.shadow v` is adjacent to `.orig u` iff `G.Adj u v`, `.apex` is adjacent to every
`.shadow v`, and all remaining pairs are non-adjacent. -/
@[expose]
def mycielski {V : Type*} (G : SimpleGraph V) : SimpleGraph (MycielskiVert V) where
  Adj
    | .orig u, .orig v => G.Adj u v
    | .orig u, .shadow v => G.Adj u v
    | .shadow u, .orig v => G.Adj u v
    | .apex, .shadow _ => True
    | .shadow _, .apex => True
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | orig u => exact G.loopless.irrefl u h
    | shadow _ => exact h
    | apex => exact h⟩

theorem mycielski_def {V : Type*} (G : SimpleGraph V) :
    mycielski G =
      { Adj := fun
          | .orig u, .orig v => G.Adj u v
          | .orig u, .shadow v => G.Adj u v
          | .shadow u, .orig v => G.Adj u v
          | .apex, .shadow _ => True
          | .shadow _, .apex => True
          | _, _ => False
        symm := ⟨fun x y h ↦ by
          cases x <;> cases y <;> first | exact h.symm | exact h⟩
        loopless := ⟨fun x h ↦ by
          cases x with
          | orig u => exact G.loopless.irrefl u h
          | shadow _ => exact h
          | apex => exact h⟩ } :=
  rfl

/-- Decidable adjacency on `mycielski G` inherited from decidable adjacency on `G`. -/
instance instDecidableRelMycielskiAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mycielski G).Adj
  | .orig u, .orig v => inferInstanceAs (Decidable (G.Adj u v))
  | .orig u, .shadow v => inferInstanceAs (Decidable (G.Adj u v))
  | .shadow u, .orig v => inferInstanceAs (Decidable (G.Adj u v))
  | .apex, .shadow _ => isTrue trivial
  | .shadow _, .apex => isTrue trivial
  | .shadow _, .shadow _ => isFalse not_false
  | .orig _, .apex => isFalse not_false
  | .apex, .orig _ => isFalse not_false
  | .apex, .apex => isFalse not_false

section AdjAPI

variable {V : Type*} {G : SimpleGraph V}

@[simp, grind =]
theorem mycielski_adj_orig_orig {u v : V} :
    (mycielski G).Adj (.orig u) (.orig v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem mycielski_adj_orig_shadow {u v : V} :
    (mycielski G).Adj (.orig u) (.shadow v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem mycielski_adj_shadow_orig {u v : V} :
    (mycielski G).Adj (.shadow u) (.orig v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind .]
theorem not_mycielski_adj_shadow_shadow {u v : V} :
    ¬ (mycielski G).Adj (.shadow u) (.shadow v) :=
  not_false

@[simp, grind .]
theorem not_mycielski_adj_orig_apex {u : V} :
    ¬ (mycielski G).Adj (.orig u) .apex :=
  not_false

@[simp, grind .]
theorem not_mycielski_adj_apex_orig {u : V} :
    ¬ (mycielski G).Adj .apex (.orig u) :=
  not_false

@[simp, grind .]
theorem mycielski_adj_apex_shadow {v : V} :
    (mycielski G).Adj .apex (.shadow v) :=
  trivial

@[simp, grind .]
theorem mycielski_adj_shadow_apex {v : V} :
    (mycielski G).Adj (.shadow v) .apex :=
  trivial

/-- The apex vertex is not adjacent to itself in `mycielski G`. -/
@[grind .]
theorem not_mycielski_adj_apex_apex :
    ¬ (mycielski G).Adj .apex .apex :=
  not_false

/-- Complete existential characterization of adjacency in `mycielski G`. -/
theorem mycielski_adj_iff {x y : MycielskiVert V} :
    (mycielski G).Adj x y ↔
      (∃ u v : V, G.Adj u v ∧
        ((x = .orig u ∧ y = .orig v) ∨
          (x = .orig u ∧ y = .shadow v) ∨
          (x = .shadow u ∧ y = .orig v))) ∨
      (∃ v : V, (x = .apex ∧ y = .shadow v) ∨ (x = .shadow v ∧ y = .apex)) := by
  cases x <;> cases y <;> simp

/-- `mycielski G` is edgeless if and only if `V` is empty. -/
@[simp]
theorem mycielski_eq_bot_iff : mycielski G = ⊥ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hadj : (mycielski G).Adj .apex (.shadow v) := mycielski_adj_apex_shadow
  rw [h] at hadj
  exact hadj

end AdjAPI

/-! ### 3. Induced Embedding, Shadow Independence, Monotonicity, and Isomorphism Lift -/

/-- The original vertices `v ↦ .orig v` form an induced copy `G ↪g mycielski G` of `G`. -/
@[expose]
def mycielskiOrigEmbedding {V : Type*} (G : SimpleGraph V) : G ↪g mycielski G where
  toEmbedding := MycielskiVert.origEmbedding V
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem mycielskiOrigEmbedding_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    mycielskiOrigEmbedding G v = .orig v :=
  rfl

/-- The set of all shadow vertices `Set.range MycielskiVert.shadow` is independent in
`mycielski G`. -/
theorem isIndepSet_range_shadow {V : Type*} (G : SimpleGraph V) :
    (mycielski G).IsIndepSet (Set.range MycielskiVert.shadow) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ h
  exact not_mycielski_adj_shadow_shadow h

/-- Adding `.apex` to the original copy of any independent set of `G` yields an independent set in
`mycielski G`. -/
theorem IsIndepSet.insert_apex_image_orig {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) :
    (mycielski G).IsIndepSet (insert .apex (MycielskiVert.orig '' s)) := by
  rintro x (rfl | ⟨u, hu, rfl⟩) y (rfl | ⟨v, hv, rfl⟩) hxy hadj
  · exact not_mycielski_adj_apex_apex hadj
  · exact not_mycielski_adj_apex_orig hadj
  · exact not_mycielski_adj_orig_apex hadj
  · exact hs hu hv (fun huv ↦ hxy (congrArg MycielskiVert.orig huv)) hadj

/-- The Mycielskian construction is monotone with respect to the subgraph relation on `V`. -/
@[gcongr, mono]
theorem mycielski_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    mycielski G₁ ≤ mycielski G₂ := by
  intro x y hadj
  cases x <;> cases y <;> first | exact h hadj | exact hadj

/-- Graph isomorphisms `G₁ ≃g G₂` lift functorially to `mycielski G₁ ≃g mycielski G₂`. -/
@[expose]
def Iso.mycielski {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : mycielski G₁ ≃g mycielski G₂ where
  toFun
    | .orig v => .orig (e v)
    | .shadow v => .shadow (e v)
    | .apex => .apex
  invFun
    | .orig w => .orig (e.symm w)
    | .shadow w => .shadow (e.symm w)
    | .apex => .apex
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [e.map_rel_iff]

@[simp, grind =]
theorem Iso.mycielski_apply_orig {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (v : V₁) :
    Iso.mycielski e (.orig v) = .orig (e v) :=
  rfl

@[simp, grind =]
theorem Iso.mycielski_apply_shadow {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (v : V₁) :
    Iso.mycielski e (.shadow v) = .shadow (e v) :=
  rfl

@[simp, grind =]
theorem Iso.mycielski_apply_apex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    Iso.mycielski e .apex = .apex :=
  rfl

@[simp, grind =]
theorem Iso.mycielski_symm_apply_orig {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (w : V₂) :
    (Iso.mycielski e).symm (.orig w) = .orig (e.symm w) :=
  rfl

@[simp, grind =]
theorem Iso.mycielski_symm_apply_shadow {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (w : V₂) :
    (Iso.mycielski e).symm (.shadow w) = .shadow (e.symm w) :=
  rfl

@[simp, grind =]
theorem Iso.mycielski_symm_apply_apex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    (Iso.mycielski e).symm .apex = .apex :=
  rfl

theorem Iso.mycielski_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    (Iso.mycielski e).symm = Iso.mycielski e.symm := by
  ext x
  cases x <;> rfl

/-! ### 4. Finite Vertex Degrees and Handshaking Edge Formula -/

section DegreesAndEdges

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In `mycielski G`, the neighbor finset of `.orig v` is the disjoint union of the original and
shadow copies of `G.neighborFinset v`. -/
theorem neighborFinset_mycielski_orig (v : V) :
    (mycielski G).neighborFinset (.orig v) =
      ((G.neighborFinset v).map (MycielskiVert.origEmbedding V)).disjUnion
        ((G.neighborFinset v).map (MycielskiVert.shadowEmbedding V))
        (by
          rw [Finset.disjoint_left]
          rintro _ h₁ h₂
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h) := by
  ext x
  cases x <;> simp

/-- In `mycielski G`, the neighbor finset of `.shadow v` consists of `.apex` together with the
original copy of `G.neighborFinset v`. -/
theorem neighborFinset_mycielski_shadow (v : V) :
    (mycielski G).neighborFinset (.shadow v) =
      Finset.cons .apex ((G.neighborFinset v).map (MycielskiVert.origEmbedding V))
        (by simp) := by
  ext x
  cases x <;> simp

/-- In `mycielski G`, the neighbor finset of `.apex` is the set of all shadow vertices. -/
theorem neighborFinset_mycielski_apex :
    (mycielski G).neighborFinset .apex =
      (Finset.univ : Finset V).map (MycielskiVert.shadowEmbedding V) := by
  ext x
  cases x <;> simp

/-- Every original vertex `.orig v` in `mycielski G` has degree `2 * G.degree v`. -/
@[simp]
theorem degree_mycielski_orig (v : V) :
    (mycielski G).degree (.orig v) = 2 * G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_mycielski_orig, Finset.card_disjUnion,
    Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree]
  omega

/-- Every shadow vertex `.shadow v` in `mycielski G` has degree `G.degree v + 1`. -/
@[simp]
theorem degree_mycielski_shadow (v : V) :
    (mycielski G).degree (.shadow v) = G.degree v + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_mycielski_shadow, Finset.card_cons,
    Finset.card_map, card_neighborFinset_eq_degree]

/-- The apex vertex `.apex` in `mycielski G` has degree `Fintype.card V`. -/
@[simp]
theorem degree_mycielski_apex :
    (mycielski G).degree .apex = Fintype.card V := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_mycielski_apex, Finset.card_map,
    Finset.card_univ]

/-- Handshaking edge-count formula: `|E(μ(G))| = 3 * |E(G)| + |V|`. -/
theorem card_edgeFinset_mycielski :
    (mycielski G).edgeFinset.card = 3 * G.edgeFinset.card + Fintype.card V := by
  have hsum := (mycielski G).sum_degrees_eq_twice_card_edges
  have heq : ∑ x : MycielskiVert V, (mycielski G).degree x =
      ∑ y : V ⊕ Option V,
        Sum.elim (fun v ↦ (mycielski G).degree (.orig v))
          (fun o ↦ Option.casesOn o ((mycielski G).degree .apex)
            (fun v ↦ (mycielski G).degree (.shadow v))) y :=
    Fintype.sum_equiv (MycielskiVert.equivSumOption V) _ _ (fun x ↦ by cases x <;> rfl)
  rw [heq, Fintype.sum_sum_type, Fintype.sum_option] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr, degree_mycielski_orig, degree_mycielski_apex,
    degree_mycielski_shadow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hsum
  omega

end DegreesAndEdges

/-! ### 5. Connectedness and Sharpness -/

section Connectedness

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` has no isolated vertices (`∀ v, ∃ w, G.Adj v w`), then `mycielski G` is connected:
every vertex lies at distance at most `2` from `.apex`. -/
theorem mycielski_connected_of_forall_exists_adj (h : ∀ v : V, ∃ w : V, G.Adj v w) :
    (mycielski G).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.apex, fun x ↦ ?_⟩
  cases x with
  | apex => exact Reachable.rfl
  | shadow v => exact mycielski_adj_apex_shadow.reachable
  | orig v =>
    obtain ⟨w, hvw⟩ := h v
    exact mycielski_adj_apex_shadow.reachable.trans
      (mycielski_adj_shadow_orig.mpr hvw.symm).reachable

/-- Exact connectedness characterization: `mycielski G` is connected if and only if `G` has no
isolated vertices (`∀ v, ∃ w, G.Adj v w`). -/
theorem mycielski_connected_iff :
    (mycielski G).Connected ↔ ∀ v : V, ∃ w : V, G.Adj v w := by
  refine ⟨fun hconn v ↦ ?_, mycielski_connected_of_forall_exists_adj⟩
  have hne : (MycielskiVert.orig v : MycielskiVert V) ≠ .apex := fun h ↦ by cases h
  obtain ⟨y, hy⟩ := Reachable.nonempty_neighborSet_left hne (hconn.preconnected (.orig v) .apex)
  cases y with
  | orig w => exact ⟨w, hy⟩
  | shadow w => exact ⟨w, hy⟩
  | apex => exact False.elim hy

/-- If `G` is connected on a nontrivial vertex type `V`, then `mycielski G` is connected. -/
theorem Connected.mycielski_of_nontrivial [Nontrivial V] (hG : G.Connected) :
    (mycielski G).Connected :=
  mycielski_connected_of_forall_exists_adj fun v ↦ by
    simpa only [IsIsolated, Set.eq_empty_iff_forall_notMem, mem_neighborSet, not_forall,
      not_not] using hG.preconnected.not_isIsolated v

/-- If `G` is a connected finite graph on at least `2` vertices, then `mycielski G` is
connected. -/
theorem Connected.mycielski_of_two_le_card [Fintype V] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) : (mycielski G).Connected := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Connected.mycielski_of_nontrivial hG

/-- Sharpness of the `|V| ≥ 2` hypothesis in `Connected.mycielski_of_two_le_card`: the
single-vertex graph `⊥ : SimpleGraph (Fin 1)` (`K₁`) is connected, whereas its Mycielskian
`μ(K₁) ≅ K₂ ⊔ K₁` is disconnected because `.orig 0` is isolated. -/
theorem connected_bot_fin_one_and_not_mycielski_connected :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧ ¬ (mycielski (⊥ : SimpleGraph (Fin 1))).Connected := by
  refine ⟨⟨Preconnected.of_subsingleton⟩, ?_⟩
  rw [mycielski_connected_iff]
  push Not
  exact ⟨0, fun _ h ↦ h⟩

end Connectedness

/-! ### 6. Benchmark Isomorphism: `μ(K₂) ≃g C₅` -/

/-- Explicit graph isomorphism `mycielski (⊤ : SimpleGraph (Fin 2)) ≃g cycleGraph 5` identifying
the Mycielskian of `K₂` with the `5`-cycle `.orig 0 - .orig 1 - .shadow 0 - .apex - .shadow 1`. -/
@[expose]
def mycielskiTopFinTwoIsoCycleFive : mycielski (⊤ : SimpleGraph (Fin 2)) ≃g cycleGraph 5 where
  toFun
    | .orig 0 => 0
    | .orig 1 => 1
    | .shadow 0 => 2
    | .apex => 3
    | .shadow 1 => 4
  invFun
    | 0 => .orig 0
    | 1 => .orig 1
    | 2 => .shadow 0
    | 3 => .apex
    | 4 => .shadow 1
  left_inv x := by
    rcases x with u | u | _
    · fin_cases u <;> rfl
    · fin_cases u <;> rfl
    · rfl
  right_inv i := by
    fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    revert x y
    decide

/-- The Grötzsch graph `mycielski (cycleGraph 5)` has `20` edges. -/
theorem card_edgeFinset_mycielski_cycleGraph_five :
    (mycielski (cycleGraph 5)).edgeFinset.card = 20 := by
  have hc5 : (cycleGraph 5).edgeFinset.card = 5 := by
    have hdeg : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)
    have hsum := (cycleGraph 5).sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  rw [card_edgeFinset_mycielski, hc5, Fintype.card_fin]

/-- The Grötzsch graph `mycielski (cycleGraph 5)` is connected. -/
theorem connected_mycielski_cycleGraph_five : (mycielski (cycleGraph 5)).Connected :=
  Connected.mycielski_of_nontrivial (connected_cycleGraph_add_one (n := 4))

end PaperLib.SimpleGraph
