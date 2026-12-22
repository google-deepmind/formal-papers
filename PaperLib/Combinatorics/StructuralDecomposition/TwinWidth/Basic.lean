module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Embedding

/-!
# Trigraphs, Vertex Contractions, and Twin-Width

Formalization of trigraphs, vertex contractions, contraction sequences, and twin-width for finite
and arbitrary (possibly infinite) simple graphs over universe-polymorphic vertex types:

* **Trigraphs**: `Trigraph`, `Trigraph.Union`, `Trigraph.blackGraph`, `Trigraph.redGraph`,
  `Trigraph.unionGraph`, `Trigraph.compl`, `Trigraph.Iso` (scoped `≃ₜ`), `Trigraph.comap`,
  `Trigraph.induce`, `Trigraph.sum`, and `SimpleGraph.toTrigraph`.
* **Red degree and contraction**: `Trigraph.redNeighborSet`, `Trigraph.IsRedDegBounded`
  (with `.Finite` guard), `Trigraph.contract`, `Trigraph.compl_contract`, `Trigraph.contractSwap`.
* **Contraction sequences and refinements**: `Trigraph.HasContractionSeq`, `Trigraph.IsRefinement`,
  `Trigraph.HasContractionSeq.induce`, and `Trigraph.twinWidth`.
* **Simple-graph twin-width**: `SimpleGraph.HasTrigraphTwwLe`, `SimpleGraph.trigraphTww`,
  `SimpleGraph.HasBoundedTwinWidth`, `SimpleGraph.twinWidthInf : ℕ∞`, invariance under
  isomorphism, induced subgraphs, complementation, `⊕g`, `join`, connected components, and
  isolated/universal vertices; exact values (`completeGraph`, `⊥`, `completeBipartiteGraph`);
  small-order bounds (`card ≤ 4`, `≤ 5`); verified `Fin` checker (`Trigraph.contractFin`,
  `Trigraph.checkFinSeq`); and witnesses (`cycleGraph 4`, `pathGraph 4`, `cycleGraph 5`).

## References

* Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with 6 vertices*,
  arXiv:2309.05297 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

universe u v

/-! ### Trigraphs and basic operations -/

/-- A *trigraph* on `V` consists of symmetric, irreflexive, disjoint black (`Adj`) and red
(`Red`) adjacency relations. -/
@[ext]
structure Trigraph (V : Type*) where
  /-- Black adjacency relation. -/
  Adj : V → V → Prop
  /-- Red (error) adjacency relation. -/
  Red : V → V → Prop
  /-- Black adjacency is symmetric. -/
  symm_adj : Std.Symm Adj
  /-- Black adjacency is irreflexive. -/
  loopless_adj : Std.Irrefl Adj
  /-- Red adjacency is symmetric. -/
  symm_red : Std.Symm Red
  /-- Red adjacency is irreflexive. -/
  loopless_red : Std.Irrefl Red
  /-- No pair of vertices is simultaneously black- and red-adjacent. -/
  disjoint : ∀ u v : V, ¬ (Adj u v ∧ Red u v)

namespace Trigraph

section BasicOps

variable {V W U : Type*}

@[simp] theorem adj_irrefl (T : Trigraph V) (v : V) : ¬ T.Adj v v := T.loopless_adj.irrefl v
@[simp] theorem red_irrefl (T : Trigraph V) (v : V) : ¬ T.Red v v := T.loopless_red.irrefl v
theorem adj_comm (T : Trigraph V) {u v : V} : T.Adj u v ↔ T.Adj v u := T.symm_adj.iff u v
theorem red_comm (T : Trigraph V) {u v : V} : T.Red u v ↔ T.Red v u := T.symm_red.iff u v
theorem adj_ne (T : Trigraph V) {u v : V} (h : T.Adj u v) : u ≠ v :=
  fun he ↦ T.adj_irrefl u (he ▸ h)
theorem red_ne (T : Trigraph V) {u v : V} (h : T.Red u v) : u ≠ v :=
  fun he ↦ T.red_irrefl u (he ▸ h)
theorem not_red_of_adj (T : Trigraph V) {u v : V} (h : T.Adj u v) : ¬ T.Red u v :=
  fun hr ↦ T.disjoint u v ⟨h, hr⟩
theorem not_adj_of_red (T : Trigraph V) {u v : V} (h : T.Red u v) : ¬ T.Adj u v :=
  fun ha ↦ T.disjoint u v ⟨ha, h⟩

/-- The *union adjacency* `T.Union u v` holds if `u` and `v` are black- or red-adjacent. -/
def Union (T : Trigraph V) (u v : V) : Prop := T.Adj u v ∨ T.Red u v
lemma union_def (T : Trigraph V) (u v : V) : T.Union u v = (T.Adj u v ∨ T.Red u v) := rfl
@[simp, grind =] theorem union_iff (T : Trigraph V) {u v : V} :
    T.Union u v ↔ T.Adj u v ∨ T.Red u v := Iff.rfl

/-- Decidable union adjacency on a trigraph with decidable black and red relations. -/
instance instDecidableRelUnion (T : Trigraph V) [DecidableRel T.Adj] [DecidableRel T.Red] :
    DecidableRel T.Union := fun u v ↦ inferInstanceAs (Decidable (T.Adj u v ∨ T.Red u v))

/-- The simple graph of black edges of `T`. -/
def blackGraph (T : Trigraph V) : SimpleGraph V :=
  { Adj := T.Adj, symm := T.symm_adj, loopless := T.loopless_adj }
@[simp, grind =] theorem blackGraph_adj (T : Trigraph V) (u v : V) :
    T.blackGraph.Adj u v ↔ T.Adj u v := Iff.rfl

/-- The simple graph of red edges of `T`. -/
def redGraph (T : Trigraph V) : SimpleGraph V :=
  { Adj := T.Red, symm := T.symm_red, loopless := T.loopless_red }
@[simp, grind =] theorem redGraph_adj (T : Trigraph V) (u v : V) :
    T.redGraph.Adj u v ↔ T.Red u v := Iff.rfl
/-- Decidable adjacency for the red graph of `T`. -/
instance instDecidableRelRedGraphAdj (T : Trigraph V) [DecidableRel T.Red] :
    DecidableRel T.redGraph.Adj := ‹DecidableRel T.Red›

/-- The simple graph of all (black or red) edges of `T`. -/
def unionGraph (T : Trigraph V) : SimpleGraph V where
  Adj u v := T.Adj u v ∨ T.Red u v
  symm := ⟨fun _ _ ↦ Or.imp (T.symm_adj.symm _ _) (T.symm_red.symm _ _)⟩
  loopless := ⟨fun v ↦ not_or_intro (T.adj_irrefl v) (T.red_irrefl v)⟩
@[simp, grind =] theorem unionGraph_adj (T : Trigraph V) (u v : V) :
    T.unionGraph.Adj u v ↔ T.Adj u v ∨ T.Red u v := Iff.rfl

/-- The *complement* `T.compl` keeps red edges unchanged and swaps black edges with non-edges. -/
def compl (T : Trigraph V) : Trigraph V where
  Adj u v := u ≠ v ∧ ¬ T.Adj u v ∧ ¬ T.Red u v
  Red := T.Red
  symm_adj := ⟨fun _ _ h ↦
    ⟨h.1.symm, fun ha ↦ h.2.1 (T.adj_comm.mpr ha), fun hr ↦ h.2.2 (T.red_comm.mpr hr)⟩⟩
  loopless_adj := ⟨fun _ h ↦ h.1 rfl⟩
  symm_red := T.symm_red; loopless_red := T.loopless_red; disjoint _ _ h := h.1.2.2 h.2

@[simp, grind =] theorem compl_adj (T : Trigraph V) (u v : V) :
    T.compl.Adj u v ↔ u ≠ v ∧ ¬ T.Adj u v ∧ ¬ T.Red u v := Iff.rfl
@[simp, grind =] theorem compl_red (T : Trigraph V) (u v : V) :
    T.compl.Red u v ↔ T.Red u v := Iff.rfl
@[simp] theorem compl_compl (T : Trigraph V) : T.compl.compl = T := by
  ext u v
  · exact ⟨fun ⟨hne, hna, hnr⟩ ↦ by_contra fun h ↦ hna ⟨hne, h, hnr⟩,
      fun h ↦ ⟨T.adj_ne h, fun hc ↦ hc.2.1 h, T.not_red_of_adj h⟩⟩
  · rfl

/-- An isomorphism between trigraphs preserves and reflects both black and red adjacency. -/
structure Iso (T₁ : Trigraph V) (T₂ : Trigraph W) where
  /-- Underlying vertex bijection. -/
  equiv : V ≃ W
  /-- Black adjacency preservation. -/
  map_adj_iff' : ∀ {u v : V}, T₂.Adj (equiv u) (equiv v) ↔ T₁.Adj u v
  /-- Red adjacency preservation. -/
  map_red_iff' : ∀ {u v : V}, T₂.Red (equiv u) (equiv v) ↔ T₁.Red u v

/-- Scoped notation `T₁ ≃ₜ T₂` for the type `Trigraph.Iso T₁ T₂` of trigraph isomorphisms. -/
scoped infixl:25 " ≃ₜ " => Trigraph.Iso

/-- Trigraph isomorphisms coerce to vertex equivalences. -/
instance instEquivLikeIso {T₁ : Trigraph V} {T₂ : Trigraph W} : EquivLike (T₁ ≃ₜ T₂) V W where
  coe e := e.equiv; inv e := e.equiv.symm
  left_inv e := e.equiv.left_inv; right_inv e := e.equiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h

@[ext] theorem Iso.ext {T₁ : Trigraph V} {T₂ : Trigraph W} {e₁ e₂ : T₁ ≃ₜ T₂}
    (h : ∀ x : V, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp] theorem Iso.coe_equiv {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) :
    (e.equiv : V → W) = e := rfl
/-- The underlying map of a trigraph isomorphism is injective. -/
theorem Iso.injective {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) : Injective e :=
  e.equiv.injective
theorem Iso.map_adj_iff {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) {u v : V} :
    T₂.Adj (e u) (e v) ↔ T₁.Adj u v := e.map_adj_iff'
theorem Iso.map_red_iff {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) {u v : V} :
    T₂.Red (e u) (e v) ↔ T₁.Red u v := e.map_red_iff'
theorem Iso.map_union_iff {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) {u v : V} :
    T₂.Union (e u) (e v) ↔ T₁.Union u v := by simp [union_iff, e.map_adj_iff, e.map_red_iff]

/-- The identity trigraph isomorphism. -/
def Iso.refl (T : Trigraph V) : T ≃ₜ T := ⟨Equiv.refl V, Iff.rfl, Iff.rfl⟩
@[simp] theorem Iso.refl_apply (T : Trigraph V) (x : V) : Iso.refl T x = x := rfl

/-- The inverse of a trigraph isomorphism. -/
def Iso.symm {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) : T₂ ≃ₜ T₁ where
  equiv := e.equiv.symm
  map_adj_iff' {u v} := by
    simpa using (e.map_adj_iff' (u := e.equiv.symm u) (v := e.equiv.symm v)).symm
  map_red_iff' {u v} := by
    simpa using (e.map_red_iff' (u := e.equiv.symm u) (v := e.equiv.symm v)).symm
@[simp] theorem Iso.symm_apply {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) (y : W) :
    e.symm y = e.equiv.symm y := rfl

/-- Composition of trigraph isomorphisms. -/
def Iso.trans {T₁ : Trigraph V} {T₂ : Trigraph W} {T₃ : Trigraph U}
    (e₁ : T₁ ≃ₜ T₂) (e₂ : T₂ ≃ₜ T₃) : T₁ ≃ₜ T₃ :=
  ⟨e₁.equiv.trans e₂.equiv, fun {_ _} ↦ (e₂.map_adj_iff).trans e₁.map_adj_iff,
    fun {_ _} ↦ (e₂.map_red_iff).trans e₁.map_red_iff⟩
@[simp] theorem Iso.trans_apply {T₁ : Trigraph V} {T₂ : Trigraph W} {T₃ : Trigraph U}
    (e₁ : T₁ ≃ₜ T₂) (e₂ : T₂ ≃ₜ T₃) (x : V) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Trigraph isomorphism commutes with complementation. -/
def Iso.compl {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) : T₁.compl ≃ₜ T₂.compl where
  equiv := e.equiv
  map_adj_iff' := by simp [compl_adj, e.injective.ne_iff, e.map_adj_iff, e.map_red_iff]
  map_red_iff' := e.map_red_iff'

/-- Pullback of a trigraph along `f : W → V`. -/
def comap (T : Trigraph V) (f : W → V) : Trigraph W where
  Adj x y := T.Adj (f x) (f y); Red x y := T.Red (f x) (f y)
  symm_adj := ⟨fun _ _ h ↦ T.symm_adj.symm _ _ h⟩; loopless_adj := ⟨fun _ h ↦ T.adj_irrefl _ h⟩
  symm_red := ⟨fun _ _ h ↦ T.symm_red.symm _ _ h⟩; loopless_red := ⟨fun _ h ↦ T.red_irrefl _ h⟩
  disjoint _ _ h := T.disjoint _ _ h

/-- Induced subtrigraph on `s : Set V`. -/
def induce (T : Trigraph V) (s : Set V) : Trigraph s := T.comap Subtype.val
@[simp, grind =] theorem induce_adj (T : Trigraph V) (s : Set V) (x y : s) :
    (T.induce s).Adj x y ↔ T.Adj x.val y.val := Iff.rfl
@[simp, grind =] theorem induce_red (T : Trigraph V) (s : Set V) (x y : s) :
    (T.induce s).Red x y ↔ T.Red x.val y.val := Iff.rfl

/-- Disjoint union of two trigraphs on `V ⊕ W`. -/
def sum (T₁ : Trigraph V) (T₂ : Trigraph W) : Trigraph (V ⊕ W) where
  Adj | .inl u, .inl v => T₁.Adj u v | .inr u, .inr v => T₂.Adj u v | _, _ => False
  Red | .inl u, .inl v => T₁.Red u v | .inr u, .inr v => T₂.Red u v | _, _ => False
  symm_adj := ⟨by rintro (u | u) (v | v) h <;>
    first | exact T₁.symm_adj.symm _ _ h | exact T₂.symm_adj.symm _ _ h | exact h⟩
  loopless_adj := ⟨by rintro (u | u) h <;> [exact T₁.adj_irrefl u h; exact T₂.adj_irrefl u h]⟩
  symm_red := ⟨by rintro (u | u) (v | v) h <;>
    first | exact T₁.symm_red.symm _ _ h | exact T₂.symm_red.symm _ _ h | exact h⟩
  loopless_red := ⟨by rintro (u | u) h <;> [exact T₁.red_irrefl u h; exact T₂.red_irrefl u h]⟩
  disjoint x y h := by
    rcases x with u | u <;> rcases y with v | v <;>
      first | exact T₁.disjoint u v h | exact T₂.disjoint u v h | exact h.1

section SumSimp
variable (T₁ : Trigraph V) (T₂ : Trigraph W)
@[simp, grind =] theorem sum_adj_inl (u v : V) :
    (T₁.sum T₂).Adj (.inl u) (.inl v) ↔ T₁.Adj u v := Iff.rfl
@[simp, grind =] theorem sum_adj_inr (u v : W) :
    (T₁.sum T₂).Adj (.inr u) (.inr v) ↔ T₂.Adj u v := Iff.rfl
@[simp] theorem sum_adj_inl_inr (u : V) (w : W) : ¬ (T₁.sum T₂).Adj (.inl u) (.inr w) := id
@[simp] theorem sum_adj_inr_inl (w : W) (u : V) : ¬ (T₁.sum T₂).Adj (.inr w) (.inl u) := id
@[simp, grind =] theorem sum_red_inl (u v : V) :
    (T₁.sum T₂).Red (.inl u) (.inl v) ↔ T₁.Red u v := Iff.rfl
@[simp, grind =] theorem sum_red_inr (u v : W) :
    (T₁.sum T₂).Red (.inr u) (.inr v) ↔ T₂.Red u v := Iff.rfl
@[simp] theorem sum_red_inl_inr (u : V) (w : W) : ¬ (T₁.sum T₂).Red (.inl u) (.inr w) := id
@[simp] theorem sum_red_inr_inl (w : W) (u : V) : ¬ (T₁.sum T₂).Red (.inr w) (.inl u) := id
end SumSimp

end BasicOps

end Trigraph

namespace SimpleGraph

open scoped Trigraph

variable {V W : Type*}

/-- Coerces a simple graph `G : SimpleGraph V` into a trigraph with no red edges. -/
def toTrigraph (G : SimpleGraph V) : Trigraph V where
  Adj := G.Adj; Red _ _ := False; symm_adj := G.symm; loopless_adj := G.loopless
  symm_red := ⟨fun _ _ ↦ id⟩; loopless_red := ⟨fun _ ↦ id⟩; disjoint _ _ h := h.2

/-- Decidable black adjacency for `G.toTrigraph`. -/
instance instDecidableRelToTrigraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.toTrigraph.Adj := ‹DecidableRel G.Adj›
/-- Decidable red adjacency (always `False`) for `G.toTrigraph`. -/
instance instDecidableRelToTrigraphRed (G : SimpleGraph V) :
    DecidableRel G.toTrigraph.Red := fun _ _ ↦ isFalse id

@[simp, grind =] theorem toTrigraph_adj (G : SimpleGraph V) (u v : V) :
    G.toTrigraph.Adj u v ↔ G.Adj u v := Iff.rfl
@[simp] theorem toTrigraph_red (G : SimpleGraph V) (u v : V) : ¬ G.toTrigraph.Red u v := id
@[simp] theorem blackGraph_toTrigraph (G : SimpleGraph V) : G.toTrigraph.blackGraph = G := by
  ext; rfl
@[simp] theorem redGraph_toTrigraph (G : SimpleGraph V) : G.toTrigraph.redGraph = ⊥ := by ext; simp
@[simp] theorem unionGraph_toTrigraph (G : SimpleGraph V) : G.toTrigraph.unionGraph = G := by
  ext; simp
@[simp] theorem toTrigraph_compl (G : SimpleGraph V) : G.toTrigraph.compl = Gᶜ.toTrigraph := by
  ext u v <;> simp [Trigraph.compl_adj]
/-- Induced subgraphs correspond to induced subtrigraphs under `toTrigraph`. -/
theorem toTrigraph_induce (G : SimpleGraph V) (s : Set V) :
    (G.induce s).toTrigraph = G.toTrigraph.induce s := rfl
/-- Disjoint graph sums correspond to disjoint trigraph sums under `toTrigraph`. -/
theorem toTrigraph_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).toTrigraph = G.toTrigraph.sum H.toTrigraph := by
  ext x y <;> cases x <;> cases y <;> simp

/-- Every simple-graph isomorphism induces a trigraph isomorphism on `toTrigraph`. -/
def Iso.toTrigraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.toTrigraph ≃ₜ H.toTrigraph :=
  ⟨e.toEquiv, fun {_ _} ↦ e.map_rel_iff, fun {_ _} ↦ Iff.rfl⟩

end SimpleGraph

namespace Trigraph

/-! ### Red degree and vertex contraction -/

section RedDegree

variable {V W : Type*} {T : Trigraph V} {d d₁ d₂ : ℕ}

/-- The set of red neighbors of `v` in `T`. -/
def redNeighborSet (T : Trigraph V) (v : V) : Set V := {w : V | T.Red v w}
lemma redNeighborSet_def (T : Trigraph V) (v : V) : T.redNeighborSet v = {w : V | T.Red v w} := rfl
@[simp, grind =] theorem mem_redNeighborSet (T : Trigraph V) {v w : V} :
    w ∈ T.redNeighborSet v ↔ T.Red v w := Iff.rfl
@[simp] theorem redNeighborSet_toTrigraph (G : SimpleGraph V) (v : V) :
    G.toTrigraph.redNeighborSet v = ∅ := by ext; simp
@[simp] theorem redNeighborSet_compl (T : Trigraph V) (v : V) :
    T.compl.redNeighborSet v = T.redNeighborSet v := rfl

/-- `T` has *red degree bounded by `d`* if every vertex has finitely many and at most `d` red
neighbors (guarded against totalized infinite `Set.ncard = 0`). -/
def IsRedDegBounded (T : Trigraph V) (d : ℕ) : Prop :=
  ∀ v : V, (T.redNeighborSet v).Finite ∧ (T.redNeighborSet v).ncard ≤ d

lemma isRedDegBounded_def (T : Trigraph V) (d : ℕ) :
    T.IsRedDegBounded d = ∀ v : V, (T.redNeighborSet v).Finite ∧ (T.redNeighborSet v).ncard ≤ d :=
  rfl
@[grind =] theorem isRedDegBounded_iff :
    T.IsRedDegBounded d ↔ ∀ v : V, (T.redNeighborSet v).Finite ∧ (T.redNeighborSet v).ncard ≤ d :=
  Iff.rfl
theorem isRedDegBounded_iff_ncard_le [Finite V] :
    T.IsRedDegBounded d ↔ ∀ v : V, (T.redNeighborSet v).ncard ≤ d :=
  ⟨fun h v ↦ (h v).2, fun h v ↦ ⟨Set.toFinite _, h v⟩⟩

/-- Equivalent characterization of bounded red degree using `redGraph.degree` on `Fintype V`. -/
theorem isRedDegBounded_iff_degree_le [Fintype V] [DecidableRel T.Red] :
    T.IsRedDegBounded d ↔ ∀ v : V, T.redGraph.degree v ≤ d := by
  classical
  simp only [isRedDegBounded_iff_ncard_le]
  exact forall_congr' fun v ↦ by
    rw [show T.redNeighborSet v = T.redGraph.neighborSet v from rfl, SimpleGraph.ncard_neighborSet]

/-- Decidable bounded red degree on finite trigraphs with decidable red adjacency. -/
instance instDecidableIsRedDegBounded [Fintype V] [DecidableRel T.Red] :
    Decidable (T.IsRedDegBounded d) :=
  decidable_of_iff (∀ v : V, (Finset.univ.filter fun w ↦ T.Red v w).card ≤ d) (by
    rw [isRedDegBounded_iff_ncard_le]
    refine forall_congr' fun v ↦ ?_
    have h : T.redNeighborSet v = ((Finset.univ.filter fun w ↦ T.Red v w) : Set V) := by
      ext w; simp
    rw [h, Set.ncard_coe_finset])

/-- Monotonicity of `IsRedDegBounded` in the degree bound `d`. -/
theorem IsRedDegBounded.mono (hle : d₁ ≤ d₂) (h : T.IsRedDegBounded d₁) :
    T.IsRedDegBounded d₂ := fun v ↦ ⟨(h v).1, (h v).2.trans hle⟩
@[simp] theorem isRedDegBounded_toTrigraph (G : SimpleGraph V) (d : ℕ) :
    G.toTrigraph.IsRedDegBounded d := fun v ↦ by simp
@[simp] theorem isRedDegBounded_compl_iff : T.compl.IsRedDegBounded d ↔ T.IsRedDegBounded d :=
  Iff.rfl

/-- Any trigraph on a subsingleton vertex type has red degree bounded by any `d`. -/
theorem isRedDegBounded_of_subsingleton [Subsingleton V] (T : Trigraph V) (d : ℕ) :
    T.IsRedDegBounded d := fun v ↦ by
  have hsub : T.redNeighborSet v = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦
    T.red_irrefl v (Subsingleton.elim w v ▸ hw)
  simp [hsub]

/-- Any trigraph on at most `d + 1` vertices has red degree bounded by `d`. -/
theorem isRedDegBounded_of_card_le_add_one [Finite V] (T : Trigraph V)
    (hcard : Nat.card V ≤ d + 1) : T.IsRedDegBounded d := fun v ↦ by
  refine ⟨Set.toFinite _, ?_⟩
  have hsub : T.redNeighborSet v ⊆ (Set.univ : Set V) \ {v} := fun w hw ↦
    ⟨Set.mem_univ w, fun hmem ↦ (T.red_ne hw).symm (Set.mem_singleton_iff.mp hmem)⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ] at hle; omega

private theorem Iso.isRedDegBounded_mp {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂)
    (h : T₁.IsRedDegBounded d) : T₂.IsRedDegBounded d := fun w ↦ by
  obtain ⟨v, rfl⟩ := e.equiv.surjective w
  have himg : e '' T₁.redNeighborSet v = T₂.redNeighborSet (e v) := by
    ext z; refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ e.map_red_iff.mpr hx, fun hz ↦
      ⟨e.equiv.symm z, e.map_red_iff'.mp (by simpa using hz), e.equiv.apply_symm_apply z⟩⟩
  change (T₂.redNeighborSet (e v)).Finite ∧ (T₂.redNeighborSet (e v)).ncard ≤ d
  rw [← himg]
  exact ⟨(h v).1.image e, by rw [Set.ncard_image_of_injective _ e.injective]; exact (h v).2⟩

theorem Iso.isRedDegBounded_iff {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) :
    T₁.IsRedDegBounded d ↔ T₂.IsRedDegBounded d :=
  ⟨e.isRedDegBounded_mp, e.symm.isRedDegBounded_mp⟩

/-- Induced subtrigraphs preserve red-degree bounds. -/
theorem IsRedDegBounded.induce (s : Set V) (h : T.IsRedDegBounded d) :
    (T.induce s).IsRedDegBounded d := fun v ↦ by
  have hsub : Subtype.val '' (T.induce s).redNeighborSet v ⊆ T.redNeighborSet v.val := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  refine ⟨((h v.val).1.subset hsub).of_finite_image Subtype.val_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub (h v.val).1).trans (h v.val).2

/-- Disjoint union of trigraphs preserves red-degree bounds. -/
theorem IsRedDegBounded.sum {T₁ : Trigraph V} {T₂ : Trigraph W}
    (h₁ : T₁.IsRedDegBounded d) (h₂ : T₂.IsRedDegBounded d) : (T₁.sum T₂).IsRedDegBounded d := by
  rintro (v | w)
  · have heq : (T₁.sum T₂).redNeighborSet (.inl v) = Sum.inl '' T₁.redNeighborSet v := by
      ext z; cases z <;> simp [mem_redNeighborSet]
    rw [heq]; exact ⟨(h₁ v).1.image _, by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]; exact (h₁ v).2⟩
  · have heq : (T₁.sum T₂).redNeighborSet (.inr w) = Sum.inr '' T₂.redNeighborSet w := by
      ext z; cases z <;> simp [mem_redNeighborSet]
    rw [heq]; exact ⟨(h₂ w).1.image _, by
      rw [Set.ncard_image_of_injective _ Sum.inr_injective]; exact (h₂ w).2⟩

end RedDegree

section Contraction

variable {V W : Type*}

/-- Vertex contraction `T.contract huv` merges `v` into `u` (`huv : u ≠ v`) on `{x : V // x ≠ v}`,
using `⟨u, huv⟩` as the contracted representative. -/
def contract (T : Trigraph V) {u v : V} (_huv : u ≠ v) : Trigraph {x : V // x ≠ v} where
  Adj x y :=
    (x.val = u ∧ y.val ≠ u ∧ T.Adj u y.val ∧ T.Adj v y.val) ∨
    (y.val = u ∧ x.val ≠ u ∧ T.Adj u x.val ∧ T.Adj v x.val) ∨
    (x.val ≠ u ∧ y.val ≠ u ∧ T.Adj x.val y.val)
  Red x y :=
    (x.val = u ∧ y.val ≠ u ∧ (T.Union u y.val ∨ T.Union v y.val) ∧ ¬ (T.Adj u y.val ∧
        T.Adj v y.val)) ∨
    (y.val = u ∧ x.val ≠ u ∧ (T.Union u x.val ∨ T.Union v x.val) ∧ ¬ (T.Adj u x.val ∧
        T.Adj v x.val)) ∨
    (x.val ≠ u ∧ y.val ≠ u ∧ T.Red x.val y.val)
  symm_adj := ⟨fun _ _ ↦ by
    rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨h.2.1, h.1, T.symm_adj.symm _ _ h.2.2⟩)⟩
  loopless_adj := ⟨fun x ↦ by
    rintro (h | h | h) <;> first | exact h.2.1 h.1 | exact T.adj_irrefl x.val h.2.2⟩
  symm_red := ⟨fun _ _ ↦ by
    rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨h.2.1, h.1, T.symm_red.symm _ _ h.2.2⟩)⟩
  loopless_red := ⟨fun x ↦ by
    rintro (h | h | h) <;> first | exact h.2.1 h.1 | exact T.red_irrefl x.val h.2.2⟩
  disjoint x y := by
    rintro ⟨ha, hr⟩
    rcases ha with ⟨hx, hy, ha⟩ | ⟨hy, hx, ha⟩ | ⟨hx, hy, ha⟩ <;>
      rcases hr with ⟨hx', hy', hr⟩ | ⟨hy', hx', hr⟩ | ⟨hx', hy', hr⟩ <;>
      first | exact hr.2 ha | exact T.disjoint _ _ ⟨ha, hr⟩ | exact (hx hx').elim |
        exact (hy hy').elim | exact (hx' hx).elim | exact (hy' hy).elim

section ContractLemmas

variable {T : Trigraph V} {u v : V} (huv : u ≠ v)

@[simp] theorem contract_adj_left {x y : {z : V // z ≠ v}} (hx : x.val = u) (hy : y.val ≠ u) :
    (T.contract huv).Adj x y ↔ T.Adj u y.val ∧ T.Adj v y.val := by simp [contract, hx, hy]
@[simp] theorem contract_adj_right {x y : {z : V // z ≠ v}} (hx : x.val ≠ u) (hy : y.val = u) :
    (T.contract huv).Adj x y ↔ T.Adj u x.val ∧ T.Adj v x.val := by simp [contract, hx, hy]
@[simp] theorem contract_adj_other {x y : {z : V // z ≠ v}} (hx : x.val ≠ u) (hy : y.val ≠ u) :
    (T.contract huv).Adj x y ↔ T.Adj x.val y.val := by simp [contract, hx, hy]
@[simp] theorem contract_red_left {x y : {z : V // z ≠ v}} (hx : x.val = u) (hy : y.val ≠ u) :
    (T.contract huv).Red x y ↔
      (T.Union u y.val ∨ T.Union v y.val) ∧ ¬ (T.Adj u y.val ∧ T.Adj v y.val) := by
  simp [contract, hx, hy]
@[simp] theorem contract_red_right {x y : {z : V // z ≠ v}} (hx : x.val ≠ u) (hy : y.val = u) :
    (T.contract huv).Red x y ↔
      (T.Union u x.val ∨ T.Union v x.val) ∧ ¬ (T.Adj u x.val ∧ T.Adj v x.val) := by
  simp [contract, hx, hy]
@[simp] theorem contract_red_other {x y : {z : V // z ≠ v}} (hx : x.val ≠ u) (hy : y.val ≠ u) :
    (T.contract huv).Red x y ↔ T.Red x.val y.val := by simp [contract, hx, hy]

/-- Union adjacency incident to the contracted vertex `u`. -/
theorem contract_union_left {x y : {z : V // z ≠ v}} (hx : x.val = u) (hy : y.val ≠ u) :
    (T.contract huv).Union x y ↔ T.Union u y.val ∨ T.Union v y.val := by
  simp only [union_iff, contract_adj_left huv hx hy, contract_red_left huv hx hy]
  refine ⟨fun | .inl h => .inl (.inl h.1) | .inr h => h.1, fun hu ↦ ?_⟩
  by_cases ha : T.Adj u y.val ∧ T.Adj v y.val <;> [exact .inl ha; exact .inr ⟨hu, ha⟩]

/-- Decidable black adjacency for `T.contract huv`. -/
instance instDecidableRelContractAdj [DecidableEq V] (T : Trigraph V)
    [DecidableRel T.Adj] {u v : V} (huv : u ≠ v) : DecidableRel (T.contract huv).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((x.val = u ∧ y.val ≠ u ∧ T.Adj u y.val ∧ T.Adj v y.val) ∨
     (y.val = u ∧ x.val ≠ u ∧ T.Adj u x.val ∧ T.Adj v x.val) ∨
     (x.val ≠ u ∧ y.val ≠ u ∧ T.Adj x.val y.val)))

/-- Decidable red adjacency for `T.contract huv`. -/
instance instDecidableRelContractRed [DecidableEq V] (T : Trigraph V)
    [DecidableRel T.Adj] [DecidableRel T.Red] {u v : V} (huv : u ≠ v) :
    DecidableRel (T.contract huv).Red :=
  fun x y ↦ inferInstanceAs (Decidable
    ((x.val = u ∧ y.val ≠ u ∧ (T.Union u y.val ∨ T.Union v y.val) ∧ ¬ (T.Adj u y.val ∧
        T.Adj v y.val)) ∨
     (y.val = u ∧ x.val ≠ u ∧ (T.Union u x.val ∨ T.Union v x.val) ∧ ¬ (T.Adj u x.val ∧
         T.Adj v x.val)) ∨
     (x.val ≠ u ∧ y.val ≠ u ∧ T.Red x.val y.val)))

/-- Complementation commutes with vertex contraction. -/
theorem compl_contract (T : Trigraph V) {u v : V} (huv : u ≠ v) :
    (T.contract huv).compl = (T.compl).contract huv := by
  have aux {x y : {z : V // z ≠ v}} (hx : x.val = u) (hy : y.val ≠ u) :
      ((T.contract huv).compl.Adj x y ↔ (T.compl.contract huv).Adj x y) ∧
      ((T.contract huv).compl.Red x y ↔ (T.compl.contract huv).Red x y) := by
    have hxy : x ≠ y := fun h ↦ hy (hx ▸ congrArg Subtype.val h.symm)
    have hd1 := T.disjoint u y.val; have hd2 := T.disjoint v y.val
    simp only [compl_adj, compl_red, contract_adj_left huv hx hy, contract_red_left huv hx hy,
      union_iff, ne_eq, hxy, hy.symm, y.property.symm, not_false_eq_true, true_and]
    exact ⟨by tauto, by tauto⟩
  ext x y <;> by_cases hx : x.val = u <;> by_cases hy : y.val = u
  · have heq := Subtype.ext (hx.trans hy.symm); subst heq; simp
  · exact (aux hx hy).1
  · rw [adj_comm, (T.compl.contract huv).adj_comm]; exact (aux hy hx).1
  · simp [compl_adj, hx, hy, Subtype.coe_ne_coe]
  · have heq := Subtype.ext (hx.trans hy.symm); subst heq; simp
  · exact (aux hx hy).2
  · rw [red_comm, (T.compl.contract huv).red_comm]; exact (aux hy hx).2
  · simp [hx, hy]

/-- Swapping `u` and `v` in `T.contract huv` yields an isomorphic trigraph. -/
noncomputable def contractSwap (T : Trigraph V) {u v : V} (huv : u ≠ v) :
    T.contract huv ≃ₜ T.contract huv.symm := by
  let _ := Classical.decEq V
  let f : {x : V // x ≠ v} → {x : V // x ≠ u} := fun x ↦
    if hx : x.val = u then ⟨v, huv.symm⟩ else ⟨x.val, hx⟩
  let g : {x : V // x ≠ u} → {x : V // x ≠ v} := fun y ↦
    if hy : y.val = v then ⟨u, huv⟩ else ⟨y.val, hy⟩
  have hf (z : {x : V // x ≠ v}) : (f z).val = if z.val = u then v else z.val := by
    by_cases h : z.val = u <;> simp [f, h]
  refine ⟨⟨f, g, fun ⟨x, hxv⟩ ↦ by dsimp [f, g]; by_cases hx : x = u <;> simp [hx, hxv],
    fun ⟨y, hyu⟩ ↦ by dsimp [f, g]; by_cases hy : y = v <;> simp [hy, hyu]⟩,
    fun {x y} ↦ ?_, fun {x y} ↦ ?_⟩ <;> by_cases hx : x.val = u <;> by_cases hy : y.val = u
  all_goals first
    | (have heq := Subtype.ext (hx.trans hy.symm); subst heq; simp)
    | simp [hf, hx, hy, x.property, y.property, and_comm, or_comm]

/-- Isomorphic trigraphs have isomorphic contractions. -/
def Iso.contract {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) {u v : V} (huv : u ≠ v) :
    T₁.contract huv ≃ₜ T₂.contract (e.injective.ne huv) where
  equiv :=
    ⟨fun ⟨x, hxv⟩ ↦ ⟨e x, e.injective.ne hxv⟩,
      fun ⟨y, hyv⟩ ↦ ⟨e.equiv.symm y, fun h ↦ hyv (e.equiv.symm_apply_eq.mp h)⟩,
      fun ⟨x, _⟩ ↦ Subtype.ext (e.equiv.symm_apply_apply x),
      fun ⟨y, _⟩ ↦ Subtype.ext (e.equiv.apply_symm_apply y)⟩
  map_adj_iff' {x y} := by
    by_cases hx : x.val = u <;> by_cases hy : y.val = u
    · have heq := Subtype.ext (hx.trans hy.symm); subst heq; simp
    all_goals simp [hx, hy, e.injective.ne_iff, e.map_adj_iff]
  map_red_iff' {x y} := by
    by_cases hx : x.val = u <;> by_cases hy : y.val = u
    · have heq := Subtype.ext (hx.trans hy.symm); subst heq; simp
    all_goals simp [hx, hy, e.injective.ne_iff, e.map_red_iff, e.map_adj_iff]

/-- Contracting two vertices inside the left summand of `T₁.sum T₂`. -/
def sumContractLeft {T₁ : Trigraph V} (T₂ : Trigraph W) {u v : V} (huv : u ≠ v) :
    (T₁.sum T₂).contract (Sum.inl_injective.ne huv) ≃ₜ (T₁.contract huv).sum T₂ where
  equiv :=
    ⟨fun | ⟨.inl x, hx⟩ => .inl ⟨x, fun h ↦ hx (congrArg Sum.inl h)⟩ | ⟨.inr w, _⟩ => .inr w,
      fun | .inl ⟨x, hx⟩ => ⟨.inl x, fun h ↦ hx (Sum.inl.inj h)⟩
          | .inr w => ⟨.inr w, Sum.inr_ne_inl⟩,
      fun ⟨z, _⟩ ↦ by cases z <;> rfl, fun z ↦ by rcases z with ⟨_, _⟩ | _ <;> rfl⟩
  map_adj_iff' {x y} := by
    rcases x with ⟨x | x, _⟩ <;> rcases y with ⟨y | y, _⟩ <;>
      [by_cases h1 : x = u <;> by_cases h2 : y = u <;> simp [h1, h2];
       by_cases h1 : x = u <;> simp [h1]; by_cases h2 : y = u <;> simp [h2]; simp]
  map_red_iff' {x y} := by
    rcases x with ⟨x | x, _⟩ <;> rcases y with ⟨y | y, _⟩ <;>
      [by_cases h1 : x = u <;> by_cases h2 : y = u <;> simp [h1, h2];
       by_cases h1 : x = u <;> simp [h1]; by_cases h2 : y = u <;> simp [h2]; simp]

/-- Contracting two vertices inside the right summand of `T₁.sum T₂`. -/
def sumContractRight (T₁ : Trigraph V) {T₂ : Trigraph W} {u v : W} (huv : u ≠ v) :
    (T₁.sum T₂).contract (Sum.inr_injective.ne huv) ≃ₜ T₁.sum (T₂.contract huv) where
  equiv :=
    ⟨fun | ⟨.inl a, _⟩ => .inl a | ⟨.inr x, hx⟩ => .inr ⟨x, fun h ↦ hx (congrArg Sum.inr h)⟩,
      fun | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
          | .inr ⟨x, hx⟩ => ⟨.inr x, fun h ↦ hx (Sum.inr.inj h)⟩,
      fun ⟨z, _⟩ ↦ by cases z <;> rfl, fun z ↦ by rcases z with _ | ⟨_, _⟩ <;> rfl⟩
  map_adj_iff' {x y} := by
    rcases x with ⟨x | x, _⟩ <;> rcases y with ⟨y | y, _⟩ <;>
      [simp; by_cases h2 : y = u <;> simp [h2]; by_cases h1 : x = u <;> simp [h1];
       by_cases h1 : x = u <;> by_cases h2 : y = u <;> simp [h1, h2]]
  map_red_iff' {x y} := by
    rcases x with ⟨x | x, _⟩ <;> rcases y with ⟨y | y, _⟩ <;>
      [simp; by_cases h2 : y = u <;> simp [h2]; by_cases h1 : x = u <;> simp [h1];
       by_cases h1 : x = u <;> by_cases h2 : y = u <;> simp [h1, h2]]

end ContractLemmas

end Contraction

/-! ### Contraction sequences, refinements, and trigraph twin-width -/

section ContractionSeq

/-- A trigraph `T` admits a *`d`-contraction sequence* if it can be contracted to a single vertex
with red degree at most `d` at every step. -/
inductive HasContractionSeq : ∀ {V : Type u}, Trigraph V → ℕ → Prop
  | single {V : Type u} [Nonempty V] [Subsingleton V] (T : Trigraph V) (d : ℕ) :
      HasContractionSeq T d
  | step {V : Type u} {T : Trigraph V} {d : ℕ} (hT : T.IsRedDegBounded d)
      {u v : V} (huv : u ≠ v) (hnext : (T.contract huv).HasContractionSeq d) :
      HasContractionSeq T d

/-- Every vertex in a trigraph admitting a `d`-contraction sequence has red degree at most `d`. -/
theorem HasContractionSeq.isRedDegBounded {V : Type u} {T : Trigraph V} {d : ℕ}
    (h : T.HasContractionSeq d) : T.IsRedDegBounded d := by
  cases h with | single => exact isRedDegBounded_of_subsingleton _ _ | step hT => exact hT

/-- Any trigraph admitting a contraction sequence has a finite nonempty vertex type. -/
theorem HasContractionSeq.finite_nonempty {V : Type u} {T : Trigraph V} {d : ℕ}
    (h : T.HasContractionSeq d) : Finite V ∧ Nonempty V := by
  induction h with
  | single => exact ⟨inferInstance, inferInstance⟩
  | @step V' _ _ _ u v _ _ ih =>
    let _ := ih.1; classical
    exact ⟨Finite.of_equiv (Option {x : V' // x ≠ v})
      ⟨fun | none => v | some x => x.val,
       fun z ↦ if hz : z = v then none else some ⟨z, hz⟩,
       fun | none => by simp | some ⟨x, hx⟩ => by simp [hx],
       fun z ↦ by by_cases hz : z = v <;> simp [hz]⟩, ⟨u⟩⟩

/-- Monotonicity of `HasContractionSeq` in the degree bound `d`. -/
theorem HasContractionSeq.mono {V : Type u} {T : Trigraph V} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) (h : T.HasContractionSeq d₁) : T.HasContractionSeq d₂ := by
  revert hle
  induction h with
  | single T' _ => intro _; exact .single T' d₂
  | step hT huv _ ih => intro hle; exact .step (hT.mono hle) huv (ih hle)

private theorem hasContractionSeq_mp_iso {V : Type u} {W : Type v} {T₁ : Trigraph V}
    {T₂ : Trigraph W} {d : ℕ} (hseq : T₁.HasContractionSeq d) (e : T₁ ≃ₜ T₂) :
    T₂.HasContractionSeq d := by
  induction hseq generalizing W with
  | @single V' _ _ T' d =>
    have : Nonempty W := ⟨e (Classical.arbitrary V')⟩
    have : Subsingleton W := e.equiv.symm.injective.subsingleton
    exact .single T₂ d
  | @step V' T' d hT' u v huv _ ih =>
    exact .step (e.isRedDegBounded_iff.mp hT') (e.injective.ne huv) (ih (e.contract huv))

theorem Iso.hasContractionSeq_iff {V : Type u} {W : Type v} {T₁ : Trigraph V} {T₂ : Trigraph W}
    (e : T₁ ≃ₜ T₂) {d : ℕ} : T₁.HasContractionSeq d ↔ T₂.HasContractionSeq d :=
  ⟨fun h ↦ hasContractionSeq_mp_iso h e, fun h ↦ hasContractionSeq_mp_iso h e.symm⟩

/-- Complementation preserves the existence of a `d`-contraction sequence. -/
theorem hasContractionSeq_compl_iff {V : Type u} {T : Trigraph V} {d : ℕ} :
    T.compl.HasContractionSeq d ↔ T.HasContractionSeq d := by
  have forward {V' : Type u} {T' : Trigraph V'} {d : ℕ} (h : T'.HasContractionSeq d) :
      T'.compl.HasContractionSeq d := by
    induction h with
    | single T' d => exact .single T'.compl d
    | step hT' huv _ ih =>
      exact .step (isRedDegBounded_compl_iff.mpr hT') huv (compl_contract _ huv ▸ ih)
  exact ⟨fun h ↦ by simpa only [compl_compl] using forward h, forward⟩

/-- Disjoint union preserves `d`-contraction sequences. -/
theorem HasContractionSeq.sum {V : Type u} {W : Type v} {T₁ : Trigraph V} {T₂ : Trigraph W}
    {d : ℕ} (h₁ : T₁.HasContractionSeq d) (h₂ : T₂.HasContractionSeq d) :
    (T₁.sum T₂).HasContractionSeq d := by
  induction h₁ with
  | @single V' _ _ T' d =>
    induction h₂ with
    | @single W' _ _ S' d =>
      let v₀ : V' := Classical.arbitrary V'; let w₀ : W' := Classical.arbitrary W'
      have hsub : Subsingleton {z : V' ⊕ W' // z ≠ .inr w₀} := ⟨by
        rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
        · exact Subtype.ext (congrArg Sum.inl (Subsingleton.elim a b))
        all_goals exfalso; first
          | exact hb (congrArg Sum.inr (Subsingleton.elim _ w₀))
          | exact ha (congrArg Sum.inr (Subsingleton.elim _ w₀))⟩
      have hne : Nonempty {z : V' ⊕ W' // z ≠ .inr w₀} := ⟨⟨.inl v₀, Sum.inl_ne_inr⟩⟩
      exact .step ((isRedDegBounded_of_subsingleton T' d).sum
        (isRedDegBounded_of_subsingleton S' d)) (Sum.inl_ne_inr (a := v₀) (b := w₀)) (.single _ d)
    | @step W' S' d hS' u w huw _ ih₂ =>
      exact .step ((isRedDegBounded_of_subsingleton T' d).sum hS') (Sum.inr_injective.ne huw)
        ((sumContractRight T' huw).hasContractionSeq_iff.mpr ih₂)
  | @step V' T' d hT' u v huv _ ih₁ =>
    exact .step (hT'.sum h₂.isRedDegBounded) (Sum.inl_injective.ne huv)
      ((sumContractLeft T₂ huv).hasContractionSeq_iff.mpr (ih₁ h₂))

/-- `T₁` is a *refinement* of `T₂` if every black edge of `T₂` is black in `T₁`, and every
non-edge of `T₂` (neither black nor red) is a non-edge of `T₁`. -/
def IsRefinement {V : Type*} (T₁ T₂ : Trigraph V) : Prop :=
  ∀ u v : V, (T₂.Adj u v → T₁.Adj u v) ∧ (¬ T₂.Adj u v → ¬ T₂.Red u v → ¬ T₁.Adj u v ∧ ¬ T₁.Red u v)

lemma isRefinement_def {V : Type*} (T₁ T₂ : Trigraph V) :
    T₁.IsRefinement T₂ = ∀ u v : V, (T₂.Adj u v → T₁.Adj u v) ∧
      (¬ T₂.Adj u v → ¬ T₂.Red u v → ¬ T₁.Adj u v ∧ ¬ T₁.Red u v) := rfl

/-- If `T₁` refines `T₂`, every red edge of `T₁` is red in `T₂`. -/
theorem IsRefinement.red_subset {V : Type*} {T₁ T₂ : Trigraph V} (h : T₁.IsRefinement T₂)
    {u v : V} (hr : T₁.Red u v) : T₂.Red u v := by
  by_contra hnr
  by_cases ha : T₂.Adj u v
  · exact T₁.disjoint u v ⟨(h u v).1 ha, hr⟩
  · exact ((h u v).2 ha hnr).2 hr

/-- If `T₁` refines `T₂`, every union edge of `T₁` is a union edge of `T₂`. -/
theorem IsRefinement.union_subset {V : Type*} {T₁ T₂ : Trigraph V} (h : T₁.IsRefinement T₂)
    {u v : V} (hu : T₁.Union u v) : T₂.Union u v := by
  by_contra hnu; simp only [union_iff, not_or] at hu hnu
  have := (h u v).2 hnu.1 hnu.2; exact hu.elim this.1 this.2

/-- Refinements inherit red-degree upper bounds. -/
theorem IsRefinement.isRedDegBounded {V : Type*} {T₁ T₂ : Trigraph V} {d : ℕ}
    (h : T₁.IsRefinement T₂) (hT₂ : T₂.IsRedDegBounded d) : T₁.IsRedDegBounded d := fun v ↦ by
  have hsub : T₁.redNeighborSet v ⊆ T₂.redNeighborSet v := fun _ hw ↦ h.red_subset hw
  exact ⟨(hT₂ v).1.subset hsub, (Set.ncard_le_ncard hsub (hT₂ v).1).trans (hT₂ v).2⟩

/-- Refinement is preserved under contracting the same pair of vertices. -/
theorem IsRefinement.contract {V : Type*} {T₁ T₂ : Trigraph V} (h : T₁.IsRefinement T₂)
    {u v : V} (huv : u ≠ v) : (T₁.contract huv).IsRefinement (T₂.contract huv) := by
  have aux : ∀ x y : {z : V // z ≠ v}, x.val = u → y.val ≠ u →
      ((T₂.contract huv).Adj x y → (T₁.contract huv).Adj x y) ∧
      (¬ (T₂.contract huv).Adj x y → ¬ (T₂.contract huv).Red x y →
        ¬ (T₁.contract huv).Adj x y ∧ ¬ (T₁.contract huv).Red x y) := by
    intro x y hx hy; refine ⟨fun ha ↦ ?_, fun hna hnr ↦ ?_⟩
    · rw [contract_adj_left huv hx hy] at ha ⊢; exact ⟨(h u y.val).1 ha.1, (h v y.val).1 ha.2⟩
    · have hnu : ¬ (T₂.contract huv).Union x y := fun hu ↦ hu.elim hna hnr
      rw [contract_union_left huv hx hy, not_or] at hnu
      rw [← not_or, ← union_iff, contract_union_left huv hx hy, not_or]
      exact ⟨fun hu ↦ hnu.1 (h.union_subset hu), fun hu ↦ hnu.2 (h.union_subset hu)⟩
  intro x y; by_cases hx : x.val = u <;> by_cases hy : y.val = u
  · have heq := Subtype.ext (hx.trans hy.symm); subst heq; simp
  · exact aux x y hx hy
  · have := aux y x hy hx
    exact ⟨fun ha ↦ (adj_comm _).mp (this.1 ((adj_comm _).mp ha)), fun hna hnr ↦ by
      have := this.2 (fun h' ↦ hna ((adj_comm _).mp h')) (fun h' ↦ hnr ((red_comm _).mp h'))
      exact ⟨fun h' ↦ this.1 ((adj_comm _).mp h'), fun h' ↦ this.2 ((red_comm _).mp h')⟩⟩
  · simpa [hx, hy] using h x.val y.val

/-- Refinements inherit `d`-contraction sequences. -/
theorem IsRefinement.hasContractionSeq {V : Type u} {T₁ T₂ : Trigraph V} {d : ℕ}
    (h : T₁.IsRefinement T₂) (hseq : T₂.HasContractionSeq d) : T₁.HasContractionSeq d := by
  induction hseq with
  | single T₂' d => exact .single T₁ d
  | step hT₂ huv _ ih => exact .step (h.isRedDegBounded hT₂) huv (ih (h.contract huv))

private lemma induce_isRefinement_contract_comap {V : Type u} (T : Trigraph V) {u v : V}
    (huv : u ≠ v) (s : Set V) {s' : Set {x : V // x ≠ v}} (eqv : s ≃ s')
    (h_left : ∀ a b : s, (eqv a).val.val = u → (eqv b).val.val ≠ u →
      (T.Adj u (eqv b).val.val ∧ T.Adj v (eqv b).val.val → T.Adj a.val b.val) ∧
      (¬ T.Union u (eqv b).val.val → ¬ T.Union v (eqv b).val.val → ¬ T.Union a.val b.val))
    (h_other : ∀ a b : s, (eqv a).val.val ≠ u → (eqv b).val.val ≠ u →
      (eqv a).val.val = a.val ∧ (eqv b).val.val = b.val) :
    (T.induce s).IsRefinement (((T.contract huv).induce s').comap eqv) := by
  have step_left : ∀ a b : s, (eqv a).val.val = u → (eqv b).val.val ≠ u →
      ((((T.contract huv).induce s').comap eqv).Adj a b → (T.induce s).Adj a b) ∧
      (¬ (((T.contract huv).induce s').comap eqv).Adj a b →
       ¬ (((T.contract huv).induce s').comap eqv).Red a b →
        ¬ (T.induce s).Adj a b ∧ ¬ (T.induce s).Red a b) := by
    intro a b ha hb; have hl := h_left a b ha hb
    refine ⟨fun hadj ↦ hl.1 ((contract_adj_left huv ha hb).mp hadj), fun hna hnr ↦ ?_⟩
    have hnu : ¬ (T.Union u (eqv b).val.val ∨ T.Union v (eqv b).val.val) := fun hu ↦
      by_cases (fun ha' ↦ hna ((contract_adj_left huv ha hb).mpr ha'))
        fun hna' ↦ hnr ((contract_red_left huv ha hb).mpr ⟨hu, hna'⟩)
    rw [not_or] at hnu; have := hl.2 hnu.1 hnu.2; rwa [union_iff, not_or] at this
  intro a b; by_cases ha : (eqv a).val.val = u <;> by_cases hb : (eqv b).val.val = u
  · have : a = b := eqv.injective (Subtype.ext (Subtype.ext (ha.trans hb.symm))); subst this; simp
  · exact step_left a b ha hb
  · have hl := step_left b a hb ha
    exact ⟨fun h ↦ T.adj_comm.mp (hl.1 ((adj_comm _).mp h)), fun h1 h2 ↦
      let p := hl.2 (fun h ↦ h1 ((adj_comm _).mp h)) (fun h ↦ h2 ((red_comm _).mp h))
      ⟨fun h ↦ p.1 (T.adj_comm.mp h), fun h ↦ p.2 (T.red_comm.mp h)⟩⟩
  · obtain ⟨ea, eb⟩ := h_other a b ha hb
    simp only [comap, induce, contract_adj_other huv ha hb, contract_red_other huv ha hb, ea, eb]
    exact ⟨id, fun h1 h2 ↦ ⟨h1, h2⟩⟩

/-- Induced subtrigraphs inherit `d`-contraction sequences. -/
theorem HasContractionSeq.induce {V : Type u} {T : Trigraph V} {d : ℕ}
    (hseq : T.HasContractionSeq d) (s : Set V) (hs : s.Nonempty) :
    (T.induce s).HasContractionSeq d := by
  induction hseq with
  | single T' d => have : Nonempty s := hs.to_subtype; exact .single (T'.induce s) d
  | @step V' T' d hT' u v huv _ ih =>
    classical
    by_cases hvs : v ∈ s
    · by_cases hus : u ∈ s
      · let s' : Set {x : V' // x ≠ v} := {x | x.val ∈ s}
        have hu' : (⟨u, hus⟩ : s) ≠ ⟨v, hvs⟩ := fun h ↦ huv (congrArg Subtype.val h)
        let iso : (T'.induce s).contract hu' ≃ₜ (T'.contract huv).induce s' :=
          ⟨⟨fun ⟨⟨z, hzs⟩, hzv⟩ ↦ ⟨⟨z, fun h ↦ hzv (Subtype.ext h)⟩, hzs⟩,
            fun ⟨⟨z, hzv⟩, hzs⟩ ↦ ⟨⟨z, hzs⟩, fun h ↦ hzv (congrArg Subtype.val h)⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩,
           fun {x y} ↦ by
             by_cases hx : x.val.val = u <;> by_cases hy : y.val.val = u
             · have heq := Subtype.ext (Subtype.ext (hx.trans hy.symm)); subst heq; simp
             all_goals simp [Subtype.ext_iff, hx, hy],
           fun {x y} ↦ by
             by_cases hx : x.val.val = u <;> by_cases hy : y.val.val = u
             · have heq := Subtype.ext (Subtype.ext (hx.trans hy.symm)); subst heq; simp
             all_goals simp [Subtype.ext_iff, hx, hy, union_iff]⟩
        exact .step (hT'.induce s) hu' (iso.hasContractionSeq_iff.mpr (ih s' ⟨⟨u, huv⟩, hus⟩))
      · let s' : Set {x : V' // x ≠ v} := insert ⟨u, huv⟩ {x | x.val ∈ s}
        let eqv : s ≃ s' :=
          { toFun := fun x ↦ if hx : x.val = v then ⟨⟨u, huv⟩, Set.mem_insert _ _⟩
              else ⟨⟨x.val, hx⟩, Set.mem_insert_of_mem _ x.property⟩
            invFun := fun ⟨⟨z, _⟩, hz⟩ ↦ if hzu : z = u then ⟨v, hvs⟩
              else ⟨z, (Set.mem_insert_iff.mp hz).resolve_left fun h ↦
                hzu (congrArg Subtype.val h)⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              dsimp only; have h2 : x ≠ u := fun h ↦ hus (h ▸ hx)
              by_cases h1 : x = v <;> simp [h1, h2]
            right_inv := fun ⟨⟨z, hzv⟩, hz⟩ ↦ by
              dsimp only; by_cases h1 : z = u <;> simp [h1, hzv] }
        have hval (a : s) : (eqv a).val.val = if a.val = v then u else a.val := by
          dsimp [eqv]; split_ifs <;> rfl
        have hne (a : s) (h : (eqv a).val.val ≠ u) : a.val ≠ v ∧ (eqv a).val.val = a.val := by
          by_cases ha : a.val = v
          · simp [hval, ha] at h
          · exact ⟨ha, by simp [hval, ha]⟩
        have href := induce_isRefinement_contract_comap T' huv s eqv
          (fun a b ha hb ↦ by
            have hav : a.val = v := by_contra fun h ↦ by
              simp only [hval, h, ite_false] at ha; exact hus (ha ▸ a.property)
            obtain ⟨_, eb⟩ := hne b hb
            exact ⟨fun h ↦ hav ▸ eb ▸ h.2, fun _ h2 ↦ hav ▸ eb ▸ h2⟩)
          (fun a b ha hb ↦ ⟨(hne a ha).2, (hne b hb).2⟩)
        exact href.hasContractionSeq ((⟨eqv, Iff.rfl, Iff.rfl⟩ :
          ((T'.contract huv).induce s').comap eqv ≃ₜ _).hasContractionSeq_iff.mpr
          (ih s' ⟨⟨u, huv⟩, Set.mem_insert _ _⟩))
    · let s' : Set {x : V' // x ≠ v} := {x | x.val ∈ s}
      obtain ⟨z₀, hz₀⟩ := hs
      let eqv : s ≃ s' :=
        ⟨fun ⟨z, hzs⟩ ↦ ⟨⟨z, fun h ↦ hvs (h ▸ hzs)⟩, hzs⟩, fun ⟨⟨z, _⟩, hzs⟩ ↦ ⟨z, hzs⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
      have href := induce_isRefinement_contract_comap T' huv s eqv
        (fun a b ha _ ↦ ⟨fun h ↦ ha ▸ h.1, fun h1 _ ↦ ha ▸ h1⟩) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
      exact href.hasContractionSeq ((⟨eqv, Iff.rfl, Iff.rfl⟩ :
        ((T'.contract huv).induce s').comap eqv ≃ₜ _).hasContractionSeq_iff.mpr
        (ih s' ⟨⟨z₀, fun h ↦ hvs (h ▸ hz₀)⟩, hz₀⟩))

private lemma card_subtype_ne {V : Type*} [Finite V] (v : V) :
    Nat.card {x : V // x ≠ v} = Nat.card V - 1 := by
  let _ : Fintype V := Fintype.ofFinite V; classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

private theorem hasContractionSeq_of_card_eq :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] [Nonempty V] (T : Trigraph V) {d : ℕ},
      Nat.card V = n → Nat.card V ≤ d + 1 → T.HasContractionSeq d := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ T d hcard hle
    by_cases hsub : Subsingleton V
    · exact .single T d
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      have hcard_lt : Nat.card {x : V // x ≠ v} < n := by
        rw [card_subtype_ne, hcard]; have hpos : 0 < Nat.card V := Nat.card_pos; omega
      have hne' : Nonempty {x : V // x ≠ v} := ⟨⟨u, huv⟩⟩
      exact .step (isRedDegBounded_of_card_le_add_one T hle) huv
        (ih _ hcard_lt (T.contract huv) rfl (by omega))

/-- Every finite nonempty trigraph on at most `d + 1` vertices has a `d`-contraction sequence. -/
theorem hasContractionSeq_of_card_le_add_one {V : Type u} [Finite V] [Nonempty V]
    (T : Trigraph V) {d : ℕ} (hcard : Nat.card V ≤ d + 1) : T.HasContractionSeq d :=
  hasContractionSeq_of_card_eq (Nat.card V) T rfl hcard

/-- Every finite nonempty trigraph on at most `d + 2` vertices of red degree at most `d` has a
`d`-contraction sequence. -/
theorem hasContractionSeq_of_isRedDegBounded_of_card_le_add_two {V : Type u} [Finite V]
    [Nonempty V] {T : Trigraph V} {d : ℕ} (hT : T.IsRedDegBounded d)
    (hcard : Nat.card V ≤ d + 2) : T.HasContractionSeq d := by
  by_cases hsub : Subsingleton V
  · exact .single T d
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hne' : Nonempty {x : V // x ≠ v} := ⟨⟨u, huv⟩⟩
    exact .step hT huv (hasContractionSeq_of_card_le_add_one (T.contract huv)
      (by rw [card_subtype_ne]; omega))

/-- Every finite nonempty trigraph admits a contraction sequence of width at most `Nat.card V`. -/
theorem exists_hasContractionSeq {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) :
    ∃ d : ℕ, T.HasContractionSeq d :=
  ⟨Nat.card V, hasContractionSeq_of_card_le_add_one T (Nat.le_succ _)⟩

/-- The *twin-width* `T.twinWidth` of a finite nonempty trigraph `T`. -/
noncomputable def twinWidth {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) : ℕ := by
  classical exact Nat.find (exists_hasContractionSeq T)
/-- Every finite nonempty trigraph admits a contraction sequence of width `T.twinWidth`. -/
theorem hasContractionSeq_twinWidth {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) :
    T.HasContractionSeq T.twinWidth := by
  classical exact Nat.find_spec (exists_hasContractionSeq T)
theorem twinWidth_le_iff {V : Type*} [Finite V] [Nonempty V] {T : Trigraph V} {d : ℕ} :
    T.twinWidth ≤ d ↔ T.HasContractionSeq d :=
  ⟨fun h ↦ (hasContractionSeq_twinWidth T).mono h, fun h ↦ by classical exact Nat.find_min' _ h⟩
theorem twinWidth_eq_sInf {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) :
    T.twinWidth = sInf {d : ℕ | T.HasContractionSeq d} :=
  le_antisymm (le_csInf (exists_hasContractionSeq T) fun _ hd ↦ twinWidth_le_iff.mpr hd)
    (Nat.sInf_le (hasContractionSeq_twinWidth T))

/-- The twin-width of a finite nonempty trigraph is at most `Nat.card V - 1`. -/
theorem twinWidth_le_card_sub_one {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) :
    T.twinWidth ≤ Nat.card V - 1 := by
  rw [twinWidth_le_iff]; apply hasContractionSeq_of_card_le_add_one
  have hpos : 0 < Nat.card V := Nat.card_pos; omega

@[simp] theorem twinWidth_compl {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) :
    T.compl.twinWidth = T.twinWidth := by
  apply le_antisymm <;> rw [twinWidth_le_iff]
  · rw [hasContractionSeq_compl_iff, ← twinWidth_le_iff]
  · rw [← hasContractionSeq_compl_iff, ← twinWidth_le_iff]

/-- Isomorphic finite nonempty trigraphs have equal twin-width. -/
theorem Iso.twinWidth_eq {V : Type u} {W : Type v} [Finite V] [Nonempty V]
    [Finite W] [Nonempty W] {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) :
    T₁.twinWidth = T₂.twinWidth := by
  apply le_antisymm <;> rw [twinWidth_le_iff]
  · rw [e.hasContractionSeq_iff, ← twinWidth_le_iff]
  · rw [← e.hasContractionSeq_iff, ← twinWidth_le_iff]

/-- Induced subtrigraphs have twin-width at most that of the ambient trigraph. -/
theorem twinWidth_induce_le {V : Type*} [Finite V] [Nonempty V] (T : Trigraph V) (s : Set V)
    [Nonempty s] : (T.induce s).twinWidth ≤ T.twinWidth := by
  rw [twinWidth_le_iff]; exact (hasContractionSeq_twinWidth T).induce s Set.Nonempty.of_subtype

end ContractionSeq

end Trigraph

/-! ### Twin-width of simple graphs (finite and arbitrary vertex types) -/

namespace SimpleGraph

section TwinWidthAPI
variable {V : Type u} {W : Type v}

/-- A simple graph `G` has *twin-width at most `d`* if `G.toTrigraph` admits a `d`-contraction
sequence. -/
def HasTrigraphTwwLe (G : SimpleGraph V) (d : ℕ) : Prop := G.toTrigraph.HasContractionSeq d
lemma hasTrigraphTwwLe_def (G : SimpleGraph V) (d : ℕ) :
    G.HasTrigraphTwwLe d = G.toTrigraph.HasContractionSeq d := rfl
/-- Any graph with bounded-width contraction sequence has a finite nonempty vertex type. -/
theorem HasTrigraphTwwLe.finite_nonempty {G : SimpleGraph V} {d : ℕ} (h : G.HasTrigraphTwwLe d) :
    Finite V ∧ Nonempty V := Trigraph.HasContractionSeq.finite_nonempty h
/-- Monotonicity of `HasTrigraphTwwLe` in the width bound `d`. -/
theorem HasTrigraphTwwLe.mono {G : SimpleGraph V} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (h : G.HasTrigraphTwwLe d₁) : G.HasTrigraphTwwLe d₂ := Trigraph.HasContractionSeq.mono hle h

/-- The *twin-width* `G.trigraphTww` of a finite nonempty simple graph `G`. -/
noncomputable def trigraphTww [Finite V] [Nonempty V] (G : SimpleGraph V) : ℕ :=
  G.toTrigraph.twinWidth
/-- Every finite nonempty simple graph has twin-width at most `G.trigraphTww`. -/
theorem hasTrigraphTwwLe_trigraphTww [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.HasTrigraphTwwLe G.trigraphTww := Trigraph.hasContractionSeq_twinWidth G.toTrigraph
theorem trigraphTww_le_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} :
    G.trigraphTww ≤ d ↔ G.HasTrigraphTwwLe d := Trigraph.twinWidth_le_iff

/-- An arbitrary simple graph `G` has *bounded twin-width `≤ d`* if every nonempty finite induced
subgraph has twin-width at most `d`. -/
def HasBoundedTwinWidth (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).HasTrigraphTwwLe d
lemma hasBoundedTwinWidth_def (G : SimpleGraph V) (d : ℕ) :
    G.HasBoundedTwinWidth d =
      ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).HasTrigraphTwwLe d := rfl
/-- Monotonicity of `HasBoundedTwinWidth` in the width bound `d`. -/
theorem HasBoundedTwinWidth.mono {G : SimpleGraph V} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (h : G.HasBoundedTwinWidth d₁) : G.HasBoundedTwinWidth d₂ := fun S hS ↦ (h S hS).mono hle

/-- The extended-natural *twin-width* `G.twinWidthInf : ℕ∞` of an arbitrary simple graph `G`. -/
noncomputable def twinWidthInf (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : G.HasBoundedTwinWidth d), (d : ℕ∞)

theorem Iso.hasTrigraphTwwLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.HasTrigraphTwwLe d ↔ H.HasTrigraphTwwLe d := e.toTrigraph.hasContractionSeq_iff
/-- Isomorphic finite nonempty simple graphs have equal twin-width. -/
theorem Iso.trigraphTww_eq [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.trigraphTww = H.trigraphTww :=
  e.toTrigraph.twinWidth_eq
/-- Induced subgraphs on nonempty subsets inherit `HasTrigraphTwwLe`. -/
theorem HasTrigraphTwwLe.induce {G : SimpleGraph V} (s : Set V) [Nonempty s] {d : ℕ}
    (h : G.HasTrigraphTwwLe d) : (G.induce s).HasTrigraphTwwLe d :=
  Trigraph.HasContractionSeq.induce h s Set.Nonempty.of_subtype
/-- Twin-width does not increase when passing to a nonempty induced subgraph. -/
theorem trigraphTww_induce_le [Finite V] [Nonempty V] (G : SimpleGraph V) (s : Set V)
    [Nonempty s] : (G.induce s).trigraphTww ≤ G.trigraphTww := by
  rw [trigraphTww_le_iff]; exact G.hasTrigraphTwwLe_trigraphTww.induce s

theorem hasBoundedTwinWidth_iff_hasTrigraphTwwLe [Finite V] [Nonempty V] {G : SimpleGraph V}
    {d : ℕ} : G.HasBoundedTwinWidth d ↔ G.HasTrigraphTwwLe d := by
  refine ⟨fun h ↦ ?_, fun h S hS ↦ have : Nonempty (S : Set V) := hS.to_subtype; h.induce _⟩
  let _ : Fintype V := Fintype.ofFinite V
  let iso : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  exact iso.hasTrigraphTwwLe_iff.mpr (h Finset.univ Finset.univ_nonempty)

/-- On finite nonempty graphs, `G.twinWidthInf` agrees with `G.trigraphTww`. -/
theorem twinWidthInf_eq_coe [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.twinWidthInf = (G.trigraphTww : ℕ∞) := by
  have heq : {d : ℕ | G.HasBoundedTwinWidth d} = {d : ℕ | G.HasTrigraphTwwLe d} := by
    ext d; exact hasBoundedTwinWidth_iff_hasTrigraphTwwLe
  have hne : {d : ℕ | G.HasTrigraphTwwLe d}.Nonempty :=
    ⟨G.trigraphTww, G.hasTrigraphTwwLe_trigraphTww⟩
  rw [twinWidthInf, trigraphTww, Trigraph.twinWidth_eq_sInf]
  change (⨅ d ∈ {d : ℕ | G.HasBoundedTwinWidth d}, (d : ℕ∞)) = _
  rw [heq, ← ENat.natCast_sInf hne]; rfl

theorem twinWidthInf_le_coe_iff {G : SimpleGraph V} {d : ℕ} :
    G.twinWidthInf ≤ d ↔ G.HasBoundedTwinWidth d := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le d h⟩
  by_cases hne : ∃ k : ℕ, G.HasBoundedTwinWidth k
  · have hne' : ({k : ℕ | G.HasBoundedTwinWidth k} : Set ℕ).Nonempty := hne
    have hinf : G.twinWidthInf = ((sInf ({k : ℕ | G.HasBoundedTwinWidth k} : Set ℕ) : ℕ) : ℕ∞) := by
      change (⨅ k ∈ ({k : ℕ | G.HasBoundedTwinWidth k} : Set ℕ), (k : ℕ∞)) = _
      exact (ENat.natCast_sInf hne').symm
    rw [hinf, Nat.cast_le] at h; exact (Nat.sInf_mem hne').mono h
  · push Not at hne
    have htop : G.twinWidthInf = ⊤ := by simp [twinWidthInf, hne]
    rw [htop] at h; exact absurd h (not_le_of_gt (WithTop.coe_lt_top d))

private theorem Iso.hasBoundedTwinWidth_mp {A : Type u} {B : Type v}
    {GA : SimpleGraph A} {GB : SimpleGraph B} (φ : GA ≃g GB) {d : ℕ}
    (hGB : GB.HasBoundedTwinWidth d) : GA.HasBoundedTwinWidth d := by
  intro S hS
  let S' : Finset B := S.map φ.toEquiv.toEmbedding
  let iso : GA.induce (S : Set A) ≃g GB.induce (S' : Set B) :=
    ⟨⟨fun ⟨x, hx⟩ ↦ ⟨φ x, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)⟩,
      fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, S'] at hy
        obtain ⟨a, ha, rfl⟩ := hy; simpa using ha⟩,
      fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x),
      fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)⟩, φ.map_rel_iff⟩
  exact iso.hasTrigraphTwwLe_iff.mpr (hGB S' hS.map)

theorem Iso.hasBoundedTwinWidth_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d : ℕ} : G.HasBoundedTwinWidth d ↔ H.HasBoundedTwinWidth d :=
  ⟨fun hG ↦ e.symm.hasBoundedTwinWidth_mp hG, fun hH ↦ e.hasBoundedTwinWidth_mp hH⟩

/-- Isomorphic simple graphs have equal extended twin-width `twinWidthInf`. -/
theorem Iso.twinWidthInf_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.twinWidthInf = H.twinWidthInf := by simp only [twinWidthInf, e.hasBoundedTwinWidth_iff]

/-- Induced subgraphs inherit `HasBoundedTwinWidth`. -/
theorem HasBoundedTwinWidth.induce {G : SimpleGraph V} (s : Set V) {d : ℕ}
    (h : G.HasBoundedTwinWidth d) : (G.induce s).HasBoundedTwinWidth d := by
  intro S hS
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem (v : V) (hv : v ∈ (S' : Set V)) : ∃ hv' : v ∈ s, ⟨v, hv'⟩ ∈ S := by
    obtain ⟨⟨w, hws⟩, hwS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv); exact ⟨hws, hwS⟩
  let iso : (G.induce s).induce (S : Set s) ≃g G.induce (S' : Set V) :=
    ⟨⟨fun ⟨x, hx⟩ ↦ ⟨x.val, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)⟩,
      fun ⟨v, hv⟩ ↦ ⟨⟨v, (hmem v hv).choose⟩, (hmem v hv).choose_spec⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  exact iso.hasTrigraphTwwLe_iff.mpr (h S' hS.map)

@[simp] theorem hasTrigraphTwwLe_compl_iff {G : SimpleGraph V} {d : ℕ} :
    Gᶜ.HasTrigraphTwwLe d ↔ G.HasTrigraphTwwLe d := by
  rw [HasTrigraphTwwLe, ← toTrigraph_compl, Trigraph.hasContractionSeq_compl_iff, HasTrigraphTwwLe]
/-- Graph complementation preserves `trigraphTww`. -/
@[simp] theorem trigraphTww_compl [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.trigraphTww = G.trigraphTww := by
  simp only [trigraphTww, ← toTrigraph_compl, Trigraph.twinWidth_compl]
private lemma induce_compl_eq {G : SimpleGraph V} (s : Set V) : Gᶜ.induce s = (G.induce s)ᶜ := by
  ext x y; simp [compl_adj, Subtype.coe_ne_coe]
@[simp] theorem hasBoundedTwinWidth_compl_iff {G : SimpleGraph V} {d : ℕ} :
    Gᶜ.HasBoundedTwinWidth d ↔ G.HasBoundedTwinWidth d := by
  simp only [HasBoundedTwinWidth, induce_compl_eq, hasTrigraphTwwLe_compl_iff]
/-- Graph complementation preserves `twinWidthInf`. -/
@[simp] theorem twinWidthInf_compl (G : SimpleGraph V) : Gᶜ.twinWidthInf = G.twinWidthInf := by
  simp only [twinWidthInf, hasBoundedTwinWidth_compl_iff]

end TwinWidthAPI

section StructuralOps
variable {V W : Type*}

private def sumIsoRightOfIsEmpty [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H ≃g H :=
  ⟨⟨fun | .inl a => (IsEmpty.false a).elim | .inr b => b, .inr,
    fun | .inl a => (IsEmpty.false a).elim | .inr _ => rfl, fun _ ↦ rfl⟩,
   fun {x y} ↦ by rcases x with a | a <;> rcases y with b | b <;>
     first | exact (IsEmpty.false a).elim | exact (IsEmpty.false b).elim | simp⟩

private def sumIsoLeftOfIsEmpty [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H ≃g G :=
  ⟨⟨fun | .inl a => a | .inr b => (IsEmpty.false b).elim, .inl,
    fun | .inl _ => rfl | .inr b => (IsEmpty.false b).elim, fun _ ↦ rfl⟩,
   fun {x y} ↦ by rcases x with a | a <;> rcases y with b | b <;>
     first | exact (IsEmpty.false a).elim | exact (IsEmpty.false b).elim | simp⟩

/-- Disjoint union of graphs preserves `HasTrigraphTwwLe`. -/
theorem HasTrigraphTwwLe.sum {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : G.HasTrigraphTwwLe d) (hH : H.HasTrigraphTwwLe d) : (G ⊕g H).HasTrigraphTwwLe d := by
  rw [HasTrigraphTwwLe, toTrigraph_sum]; exact Trigraph.HasContractionSeq.sum hG hH

/-- Complete join of graphs preserves `HasTrigraphTwwLe`. -/
theorem HasTrigraphTwwLe.join {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : G.HasTrigraphTwwLe d) (hH : H.HasTrigraphTwwLe d) : (G.join H).HasTrigraphTwwLe d := by
  rw [← hasTrigraphTwwLe_compl_iff, compl_join_eq_sum_compl]
  exact (hasTrigraphTwwLe_compl_iff.mpr hG).sum (hasTrigraphTwwLe_compl_iff.mpr hH)

/-- Disjoint union of graphs preserves `HasBoundedTwinWidth`. -/
theorem HasBoundedTwinWidth.sum {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : G.HasBoundedTwinWidth d) (hH : H.HasBoundedTwinWidth d) :
    (G ⊕g H).HasBoundedTwinWidth d := by
  classical
  intro S hS
  let S₁ : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset W := S.preimage Sum.inr Sum.inr_injective.injOn
  have hsum_iso : (G ⊕g H).induce (S : Set (V ⊕ W)) ≃g
      (G.induce (S₁ : Set V)) ⊕g (H.induce (S₂ : Set W)) :=
    ⟨⟨fun | ⟨.inl v, hv⟩ => .inl ⟨v, by simpa [S₁] using hv⟩
          | ⟨.inr w, hw⟩ => .inr ⟨w, by simpa [S₂] using hw⟩,
      fun | .inl ⟨v, hv⟩ => ⟨.inl v, by simpa [S₁] using hv⟩
          | .inr ⟨w, hw⟩ => ⟨.inr w, by simpa [S₂] using hw⟩,
      fun ⟨z, _⟩ ↦ by cases z <;> rfl, fun z ↦ by rcases z with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl⟩,
     fun {x y} ↦ by rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp⟩
  rcases S₁.eq_empty_or_nonempty with h1 | h1 <;> rcases S₂.eq_empty_or_nonempty with h2 | h2
  · obtain ⟨v | w, hz⟩ := hS
    · exact (Finset.notMem_empty v (h1 ▸ Finset.mem_preimage.mpr hz)).elim
    · exact (Finset.notMem_empty w (h2 ▸ Finset.mem_preimage.mpr hz)).elim
  · have : IsEmpty (S₁ : Set V) := ⟨fun ⟨v, hv⟩ ↦ Finset.notMem_empty v (h1 ▸ hv)⟩
    exact (Iso.hasTrigraphTwwLe_iff (hsum_iso.trans (sumIsoRightOfIsEmpty _ _))).mpr (hH S₂ h2)
  · have : IsEmpty (S₂ : Set W) := ⟨fun ⟨w, hw⟩ ↦ Finset.notMem_empty w (h2 ▸ hw)⟩
    exact (Iso.hasTrigraphTwwLe_iff (hsum_iso.trans (sumIsoLeftOfIsEmpty _ _))).mpr (hG S₁ h1)
  · exact hsum_iso.hasTrigraphTwwLe_iff.mpr ((hG S₁ h1).sum (hH S₂ h2))

/-- Complete join of graphs preserves `HasBoundedTwinWidth`. -/
theorem HasBoundedTwinWidth.join {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : G.HasBoundedTwinWidth d) (hH : H.HasBoundedTwinWidth d) :
    (G.join H).HasBoundedTwinWidth d := by
  rw [← hasBoundedTwinWidth_compl_iff, compl_join_eq_sum_compl]
  exact (hasBoundedTwinWidth_compl_iff.mpr hG).sum (hasBoundedTwinWidth_compl_iff.mpr hH)

private lemma hasTrigraphTwwLe_induce_union_components {G : SimpleGraph V} {d : ℕ}
    (hC : ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasTrigraphTwwLe d)
    (F : Finset G.ConnectedComponent) (hF : F.Nonempty) :
    (G.induce (⋃ C ∈ F, C.supp)).HasTrigraphTwwLe d := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton C =>
    let iso : G.induce (⋃ C' ∈ ({C} : Finset G.ConnectedComponent), C'.supp) ≃g C.toSimpleGraph :=
      ⟨⟨fun ⟨v, hv⟩ ↦ ⟨v, by
          simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left] at hv
          exact hv⟩,
        fun ⟨v, hv⟩ ↦ ⟨v, Set.mem_iUnion₂.mpr ⟨C, Finset.mem_singleton_self C, hv⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
    exact iso.hasTrigraphTwwLe_iff.mpr (hC C)
  | cons C F hCF _ ih =>
    let S : Set V := ⋃ C' ∈ F, C'.supp
    have hU : (⋃ C' ∈ F.cons C hCF, C'.supp) = C.supp ∪ S := by ext v; simp [S]
    have hdisj : Disjoint C.supp S := Set.disjoint_iUnion₂_right.mpr fun C' hC' ↦
      Set.disjoint_left.mpr fun _ hvC hvC' ↦
        hCF ((ConnectedComponent.eq_of_common_vertex hvC hvC') ▸ hC')
    have hiso : G.induce (⋃ C' ∈ F.cons C hCF, C'.supp) ≃g C.toSimpleGraph ⊕g G.induce S :=
      ⟨⟨fun ⟨v, hv⟩ ↦
          if hvC : v ∈ C.supp then .inl ⟨v, hvC⟩ else .inr ⟨v, (hU ▸ hv).resolve_left hvC⟩,
        fun | .inl ⟨v, hv⟩ => ⟨v, hU ▸ Or.inl hv⟩ | .inr ⟨v, hv⟩ => ⟨v, hU ▸ Or.inr hv⟩,
        fun ⟨v, _⟩ ↦ by dsimp only; split_ifs <;> rfl,
        fun | .inl ⟨v, hv⟩ => by dsimp only; split_ifs with h <;> [rfl; exact absurd hv h]
            | .inr ⟨v, hv⟩ => by
                dsimp only; split_ifs with h <;>
                  [exact absurd h (Set.disjoint_right.mp hdisj hv); rfl]⟩,
       fun {x y} ↦ by
         simp only [Equiv.coe_fn_mk]; split_ifs with hx hy hy
         · rfl
         · exact ⟨fun h ↦ by simp at h, fun hadj ↦ (hy (C.mem_supp_of_adj_mem_supp hx hadj)).elim⟩
         · exact ⟨fun h ↦ by simp at h,
             fun hadj ↦ (hx (C.mem_supp_of_adj_mem_supp hy hadj.symm)).elim⟩
         · rfl⟩
    exact hiso.hasTrigraphTwwLe_iff.mpr ((hC C).sum ih)

/-- A finite nonempty graph has twin-width at most `d` if every connected component does. -/
theorem HasTrigraphTwwLe.of_forall_connectedComponent [Finite V] [Nonempty V] {G : SimpleGraph V}
    {d : ℕ} (hC : ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasTrigraphTwwLe d) :
    G.HasTrigraphTwwLe d := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hiso : G ≃g G.induce (⋃ C ∈ (Finset.univ : Finset G.ConnectedComponent), C.supp) :=
    ⟨⟨fun v ↦ ⟨v, Set.mem_iUnion₂.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _, rfl⟩⟩,
      Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  exact hiso.hasTrigraphTwwLe_iff.mpr
    (hasTrigraphTwwLe_induce_union_components hC Finset.univ Finset.univ_nonempty)

/-- An arbitrary graph has bounded twin-width `≤ d` if every connected component does. -/
theorem HasBoundedTwinWidth.of_forall_connectedComponent {G : SimpleGraph V} {d : ℕ}
    (hC : ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasBoundedTwinWidth d) :
    G.HasBoundedTwinWidth d := by
  classical
  intro S hS
  have hsub (C' : (G.induce (S : Set V)).ConnectedComponent) :
      C'.toSimpleGraph.HasTrigraphTwwLe d := by
    obtain ⟨⟨v, hvS⟩, hvC'⟩ := C'.nonempty_supp
    let CG : G.ConnectedComponent := G.connectedComponentMk v
    let S_sub : Finset CG := S.subtype (· ∈ CG.supp)
    have hS_sub : S_sub.Nonempty := ⟨⟨v, rfl⟩, Finset.mem_subtype.mpr hvS⟩
    let subSet : Set S_sub := {x | ⟨x.val.val, Finset.mem_subtype.mp x.property⟩ ∈ C'.supp}
    have : Nonempty subSet := ⟨⟨⟨⟨v, rfl⟩, Finset.mem_subtype.mpr hvS⟩, hvC'⟩⟩
    have hiso : C'.toSimpleGraph ≃g (CG.toSimpleGraph.induce (S_sub : Set CG)).induce subSet :=
      ⟨⟨fun ⟨⟨w, hwS⟩, hwC'⟩ ↦
          ⟨⟨⟨w, ConnectedComponent.sound (C'.reachable_of_mem_supp hwC' hvC' |>.map
            (Embedding.induce (S : Set V) : G.induce (S : Set V) ↪g G).toHom)⟩,
            Finset.mem_subtype.mpr hwS⟩, hwC'⟩,
        fun ⟨⟨⟨w, _⟩, hwS⟩, hwC'⟩ ↦ ⟨⟨w, Finset.mem_subtype.mp hwS⟩, hwC'⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl⟩, Iff.rfl⟩
    exact hiso.hasTrigraphTwwLe_iff.mpr ((hC CG S_sub hS_sub).induce subSet)
  have : Finite (S : Set V) := S.finite_toSet; have : Nonempty (S : Set V) := hS.to_subtype
  exact HasTrigraphTwwLe.of_forall_connectedComponent hsub

/-- Deleting an isolated vertex preserves `HasTrigraphTwwLe`. -/
theorem HasTrigraphTwwLe.of_isolated {G : SimpleGraph V} {v : V} {d : ℕ}
    (hv : G.IsIsolated v) (hdel : (G.induce ({v}ᶜ : Set V)).HasTrigraphTwwLe d) :
    G.HasTrigraphTwwLe d := by
  classical
  let iso : G ≃g (⊥ : SimpleGraph Unit) ⊕g G.induce ({v}ᶜ : Set V) :=
    ⟨⟨fun x ↦ if hx : x = v then .inl () else .inr ⟨x, hx⟩,
      fun | .inl () => v | .inr x => x.val,
      fun x ↦ by by_cases hx : x = v <;> simp [hx],
      fun | .inl () => by simp | .inr ⟨x, hx⟩ => by simp [show x ≠ v from hx]⟩,
     fun {x y} ↦ by
       by_cases hx : x = v <;> by_cases hy : y = v
       · subst hx hy; simp
       · subst hx; simp [hy, hv y]
       · subst hy; rw [G.adj_comm]; simp [hx, hv x]
       · simp [hx, hy]⟩
  exact iso.hasTrigraphTwwLe_iff.mpr (HasTrigraphTwwLe.sum
    (Trigraph.HasContractionSeq.single (⊥ : SimpleGraph Unit).toTrigraph d) hdel)

/-- Removing an isolated vertex does not change the twin-width of a finite graph. -/
theorem trigraphTww_eq_induce_compl_of_isolated [Finite V] [Nonempty V] {G : SimpleGraph V}
    {v : V} (hv : G.IsIsolated v) [Nonempty ↥({v}ᶜ : Set V)] :
    G.trigraphTww = (G.induce ({v}ᶜ : Set V)).trigraphTww :=
  le_antisymm
    (trigraphTww_le_iff.mpr (HasTrigraphTwwLe.of_isolated hv (hasTrigraphTwwLe_trigraphTww _)))
    (G.trigraphTww_induce_le _)

/-- Deleting a universal vertex preserves `HasTrigraphTwwLe`. -/
theorem HasTrigraphTwwLe.of_universal {G : SimpleGraph V} {v : V} {d : ℕ}
    (hv : G.IsUniversal v) (hdel : (G.induce ({v}ᶜ : Set V)).HasTrigraphTwwLe d) :
    G.HasTrigraphTwwLe d := by
  rw [← hasTrigraphTwwLe_compl_iff]
  refine HasTrigraphTwwLe.of_isolated (isIsolated_compl_iff_isUniversal.mpr hv) ?_
  rwa [induce_compl_eq, hasTrigraphTwwLe_compl_iff]

/-- Removing a universal vertex does not change the twin-width of a finite graph. -/
theorem trigraphTww_eq_induce_compl_of_universal [Finite V] [Nonempty V] {G : SimpleGraph V}
    {v : V} (hv : G.IsUniversal v) [Nonempty ↥({v}ᶜ : Set V)] :
    G.trigraphTww = (G.induce ({v}ᶜ : Set V)).trigraphTww := by
  rw [← G.trigraphTww_compl, trigraphTww_eq_induce_compl_of_isolated
    (isIsolated_compl_iff_isUniversal.mpr hv), induce_compl_eq, trigraphTww_compl]

end StructuralOps

section SpecialGraphsAndBounds
variable {V W : Type*}

private theorem hasTrigraphTwwLe_zero_completeGraph_of_card :
    ∀ n : ℕ, ∀ {U : Type*} [Finite U] [Nonempty U], Nat.card U = n →
      (completeGraph U).HasTrigraphTwwLe 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U _ _ hcard
    by_cases hsub : Subsingleton U
    · exact Trigraph.HasContractionSeq.single _ 0
    · have : Nontrivial U := not_subsingleton_iff_nontrivial.mp hsub
      let v : U := Classical.arbitrary U; obtain ⟨w, hw⟩ := exists_ne v
      have hne' : Nonempty ↥({v}ᶜ : Set U) := ⟨⟨w, hw⟩⟩
      have hcard_lt : Nat.card ↥({v}ᶜ : Set U) < n := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff),
          Trigraph.card_subtype_ne, hcard]
        have hpos : 0 < Nat.card U := Nat.card_pos; omega
      have hsub_iso : (completeGraph U).induce ({v}ᶜ : Set U) ≃g completeGraph ↥({v}ᶜ : Set U) :=
        ⟨Equiv.refl _, fun {a b} ↦ by simp⟩
      exact HasTrigraphTwwLe.of_universal (by rw [completeGraph_eq_top]; exact IsUniversal.top)
        (hsub_iso.hasTrigraphTwwLe_iff.mpr (ih _ hcard_lt rfl))

/-- Complete graphs have twin-width `0`. -/
@[simp] theorem trigraphTww_completeGraph [Finite V] [Nonempty V] :
    (completeGraph V).trigraphTww = 0 :=
  Nat.le_zero.mp
    (trigraphTww_le_iff.mpr (hasTrigraphTwwLe_zero_completeGraph_of_card (Nat.card V) rfl))

/-- Edgeless graphs have twin-width `0`. -/
@[simp] theorem trigraphTww_bot [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).trigraphTww = 0 := by
  rw [← trigraphTww_compl, compl_bot, ← completeGraph_eq_top, trigraphTww_completeGraph]

/-- Complete bipartite graphs have twin-width `0`. -/
@[simp] theorem trigraphTww_completeBipartiteGraph [Finite V] [Finite W] [Nonempty (V ⊕ W)] :
    (completeBipartiteGraph V W).trigraphTww = 0 := by
  apply Nat.le_zero.mp; rw [trigraphTww_le_iff, ← hasTrigraphTwwLe_compl_iff,
    show (completeBipartiteGraph V W)ᶜ = completeGraph V ⊕g completeGraph W from by
      ext x y; rcases x with u | u <;> rcases y with v | v <;> simp [compl_adj]]
  rcases isEmpty_or_nonempty V with hV | hV <;> rcases isEmpty_or_nonempty W with hW | hW
  · exact False.elim
      (‹Nonempty (V ⊕ W)›.elim fun | .inl a => hV.false a | .inr b => hW.false b)
  · exact (Iso.hasTrigraphTwwLe_iff (sumIsoRightOfIsEmpty _ _)).mpr
      (hasTrigraphTwwLe_zero_completeGraph_of_card (Nat.card W) rfl)
  · exact (Iso.hasTrigraphTwwLe_iff (sumIsoLeftOfIsEmpty _ _)).mpr
      (hasTrigraphTwwLe_zero_completeGraph_of_card (Nat.card V) rfl)
  · exact (hasTrigraphTwwLe_zero_completeGraph_of_card (Nat.card V) rfl).sum
      (hasTrigraphTwwLe_zero_completeGraph_of_card (Nat.card W) rfl)

private lemma exists_pair_agree_of_four_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 4 ≤ Fintype.card V) :
    ∃ u v d : V, u ≠ v ∧ d ≠ u ∧ d ≠ v ∧ (G.Adj u d ↔ G.Adj v d) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a⟩ := ‹Nontrivial V›.to_nonempty; obtain ⟨b, hba⟩ := exists_ne a
  have find (S : Finset V) (hS : S.card < Fintype.card V) : ∃ z, z ∉ S := by
    by_contra h; push Not at h
    exact absurd (Finset.card_le_card fun x _ ↦ h x) (by rw [Finset.card_univ]; omega)
  obtain ⟨c, hc⟩ := find {a, b} (Finset.card_le_two.trans_lt (by omega))
  have hle3 : ({a, b, c} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  obtain ⟨d, hd⟩ := find {a, b, c} (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  by_cases h1 : G.Adj a d ↔ G.Adj b d
  · exact ⟨a, b, d, hba.symm, hd.1, hd.2.1, h1⟩
  · by_cases h2 : G.Adj a d ↔ G.Adj c d
    · exact ⟨a, c, d, Ne.symm hc.1, hd.1, hd.2.2, h2⟩
    · exact ⟨b, c, d, Ne.symm hc.2, hd.2.1, hd.2.2, by tauto⟩

private lemma hasTrigraphTwwLe_of_card_le_add_three [Finite V] [Nonempty V] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Nat.card V ≤ k + 3) (G : SimpleGraph V) : G.HasTrigraphTwwLe k := by
  let _ : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at hcard
  by_cases hle : Fintype.card V ≤ 3
  · exact Trigraph.hasContractionSeq_of_isRedDegBounded_of_card_le_add_two
      (Trigraph.isRedDegBounded_toTrigraph G k) (by rw [Nat.card_eq_fintype_card]; omega)
  · obtain ⟨u, v, d, huv, hdu, hdv, hadj⟩ := exists_pair_agree_of_four_le G (by omega)
    classical
    have hbd : (G.toTrigraph.contract huv).IsRedDegBounded k := by
      rintro ⟨x, hxv⟩; refine ⟨Set.toFinite _, ?_⟩
      by_cases hxu : x = u
      · subst hxu
        have hsub : (G.toTrigraph.contract huv).redNeighborSet ⟨x, huv⟩ ⊆
            ((Finset.univ : Finset {z : V // z ≠ v}) \ {⟨x, huv⟩, ⟨d, hdv⟩} : Finset _) := by
          intro y hy; simp only [Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
            Set.mem_singleton_iff, true_and, not_or]
          rw [Trigraph.mem_redNeighborSet] at hy
          refine ⟨fun h ↦ ((G.toTrigraph.contract huv).red_ne hy).symm h, fun h ↦ ?_⟩
          subst h; rw [Trigraph.contract_red_left huv rfl hdu] at hy
          simp only [Trigraph.union_iff, toTrigraph_adj, toTrigraph_red, or_false] at hy; tauto
        have hle' := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Finset.card_pair (fun h ↦ hdu (congrArg Subtype.val h).symm)] at hle'
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
      · have hsub : (G.toTrigraph.contract huv).redNeighborSet ⟨x, hxv⟩ ⊆ {⟨u, huv⟩} := by
          intro y hy; rw [Trigraph.mem_redNeighborSet] at hy; by_contra hyu
          rw [Trigraph.contract_red_other huv hxu (fun h ↦ hyu (Subtype.ext h))] at hy; exact hy
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton]; omega)
    have hne' : Nonempty {x : V // x ≠ v} := ⟨⟨u, huv⟩⟩
    exact Trigraph.HasContractionSeq.step (Trigraph.isRedDegBounded_toTrigraph G k) huv
      (Trigraph.hasContractionSeq_of_isRedDegBounded_of_card_le_add_two hbd
        (by rw [Trigraph.card_subtype_ne, Nat.card_eq_fintype_card]; omega))

/-- Every nonempty simple graph on at most `4` vertices has twin-width at most `1`. -/
theorem hasTrigraphTwwLe_one_of_card_le_four [Finite V] [Nonempty V]
    (h : Nat.card V ≤ 4) (G : SimpleGraph V) : G.HasTrigraphTwwLe 1 :=
  hasTrigraphTwwLe_of_card_le_add_three (by omega) h G

/-- Every nonempty simple graph on at most `5` vertices has twin-width at most `2`. -/
theorem hasTrigraphTwwLe_two_of_card_le_five [Finite V] [Nonempty V]
    (h : Nat.card V ≤ 5) (G : SimpleGraph V) : G.HasTrigraphTwwLe 2 :=
  hasTrigraphTwwLe_of_card_le_add_three (by omega) h G

end SpecialGraphsAndBounds

end SimpleGraph

/-! ### Finite trace verification and concrete witnesses -/

namespace Trigraph

section FinTrace
/-- Structural counter of indices `i : Fin n` satisfying a Boolean predicate `p`. -/
def countPredFin : ∀ (n : ℕ), (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p => (if p 0 then 1 else 0) + countPredFin n (fun i ↦ p i.succ)

private lemma countPredFin_eq_card_filter : ∀ (n : ℕ) (p : Fin n → Bool),
    countPredFin n p = (Finset.univ.filter fun i : Fin n ↦ p i = true).card
  | 0, p => by simp [countPredFin]
  | n + 1, p => by
    rw [countPredFin, countPredFin_eq_card_filter n (fun i ↦ p i.succ),
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

theorem isRedDegBounded_fin_iff {n : ℕ} (T : Trigraph (Fin n)) [DecidableRel T.Red] {d : ℕ} :
    T.IsRedDegBounded d ↔ ∀ v : Fin n, countPredFin n (fun w ↦ decide (T.Red v w)) ≤ d := by
  rw [isRedDegBounded_iff_ncard_le]; refine forall_congr' fun v ↦ ?_
  have heq : T.redNeighborSet v = ((Finset.univ.filter fun w : Fin n ↦
      decide (T.Red v w) = true) : Set (Fin n)) := by ext w; simp
  rw [countPredFin_eq_card_filter, heq, Set.ncard_coe_finset]

/-- Computes the vertex contraction of a trigraph on `Fin (n + 1)` on `Fin n` via
`v.succAboveEmb`. -/
def contractFin {n : ℕ} (T : Trigraph (Fin (n + 1))) (u v : Fin (n + 1)) (huv : u ≠ v) :
    Trigraph (Fin n) :=
  (T.contract huv).comap (fun i ↦ ⟨v.succAboveEmb i, Fin.succAbove_ne v i⟩)

/-- Decidable black adjacency for `T.contractFin u v huv`. -/
instance instDecidableRelContractFinAdj {n : ℕ} (T : Trigraph (Fin (n + 1)))
    [DecidableRel T.Adj] (u v : Fin (n + 1)) (huv : u ≠ v) :
    DecidableRel (T.contractFin u v huv).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((T.contract huv).Adj
    ⟨v.succAboveEmb i, Fin.succAbove_ne v i⟩ ⟨v.succAboveEmb j, Fin.succAbove_ne v j⟩))

/-- Decidable red adjacency for `T.contractFin u v huv`. -/
instance instDecidableRelContractFinRed {n : ℕ} (T : Trigraph (Fin (n + 1)))
    [DecidableRel T.Adj] [DecidableRel T.Red] (u v : Fin (n + 1)) (huv : u ≠ v) :
    DecidableRel (T.contractFin u v huv).Red :=
  fun i j ↦ inferInstanceAs (Decidable ((T.contract huv).Red
    ⟨v.succAboveEmb i, Fin.succAbove_ne v i⟩ ⟨v.succAboveEmb j, Fin.succAbove_ne v j⟩))

/-- Isomorphism identifying `T.contractFin u v huv` with `T.contract huv`. -/
noncomputable def contractFinIso {n : ℕ} (T : Trigraph (Fin (n + 1)))
    (u v : Fin (n + 1)) (huv : u ≠ v) : T.contractFin u v huv ≃ₜ T.contract huv :=
  { equiv := Equiv.ofBijective (fun i ↦ ⟨v.succAboveEmb i, Fin.succAbove_ne v i⟩)
      ⟨fun _ _ hij ↦ v.succAboveEmb.injective (congrArg Subtype.val hij),
       fun ⟨_, hx⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hx; ⟨i, Subtype.ext hi⟩⟩
    map_adj_iff' := Iff.rfl, map_red_iff' := Iff.rfl }

/-- Computable verifier checking whether `seq` witnesses a `d`-contraction sequence of `T`. -/
def checkFinSeq : ∀ {n : ℕ}, (T : Trigraph (Fin (n + 1))) →
    [DecidableRel T.Adj] → [DecidableRel T.Red] → ℕ → List (ℕ × ℕ) → Bool
  | 0, T, _, _, d, [] =>
    decide (∀ v : Fin 1, countPredFin 1 (fun w ↦ decide (T.Red v w)) ≤ d)
  | 0, _, _, _, _, _ :: _ => false
  | _ + 1, _, _, _, _, [] => false
  | m + 1, T, _, _, d, (a, b) :: rest =>
    if h : a < m + 2 ∧ b < m + 2 ∧ a ≠ b then
      let u : Fin (m + 2) := ⟨a, h.1⟩; let v : Fin (m + 2) := ⟨b, h.2.1⟩
      have huv : u ≠ v := fun he ↦ h.2.2 (congrArg Fin.val he)
      decide (∀ v : Fin (m + 2), countPredFin (m + 2) (fun w ↦ decide (T.Red v w)) ≤ d) &&
        checkFinSeq (T.contractFin u v huv) d rest
    else false

/-- Soundness of `Trigraph.checkFinSeq`. -/
theorem hasContractionSeq_of_checkFinSeq : ∀ {n : ℕ} {T : Trigraph (Fin (n + 1))}
    [DecidableRel T.Adj] [DecidableRel T.Red] {d : ℕ} {seq : List (ℕ × ℕ)},
    checkFinSeq T d seq = true → T.HasContractionSeq d
  | 0, T, _, _, d, _, _ =>
    have : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩; .single T d
  | _ + 1, _, _, _, _, [], h => by simp [checkFinSeq] at h
  | m + 1, T, _, _, d, (a, b) :: rest, h => by
    dsimp [checkFinSeq] at h; split_ifs at h with hlt
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      let u : Fin (m + 2) := ⟨a, hlt.1⟩; let v : Fin (m + 2) := ⟨b, hlt.2.1⟩
      have huv : u ≠ v := fun he ↦ hlt.2.2 (congrArg Fin.val he)
      exact .step ((isRedDegBounded_fin_iff T).mpr h.1) huv
        ((T.contractFinIso u v huv).hasContractionSeq_iff.mp (hasContractionSeq_of_checkFinSeq h.2))

end FinTrace

end Trigraph

namespace SimpleGraph

section Witnesses

private theorem exists_pair_ncard_differ_le_of_hasTrigraphTwwLe {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.HasTrigraphTwwLe d) :
    ∃ u v : V, u ≠ v ∧
      (Finset.univ.filter fun w : V ↦ w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)).card ≤ d := by
  classical
  cases h with
  | single => obtain ⟨a, b, hab⟩ := exists_pair_ne V; exact (hab (Subsingleton.elim a b)).elim
  | @step _ _ _ _ u v huv hnext =>
    refine ⟨u, v, huv, le_trans ?_ (hnext.isRedDegBounded ⟨u, huv⟩).2⟩
    let S := Finset.univ.filter fun w : V ↦ w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)
    let T := ((G.toTrigraph.contract huv).redNeighborSet ⟨u, huv⟩).toFinset
    have hsub : S ⊆ T.image Subtype.val := by
      intro w hw; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine Finset.mem_image.mpr ⟨⟨w, hw.2.1⟩, Set.mem_toFinset.mpr ?_, rfl⟩
      rw [Trigraph.mem_redNeighborSet, Trigraph.contract_red_left huv rfl hw.1]
      simp only [Trigraph.union_iff, toTrigraph_adj, toTrigraph_red, or_false]
      have hnot := hw.2.2; tauto
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]))

/-- Positive witness: `cycleGraph 4` has twin-width `0`, verified via `checkFinSeq`. -/
theorem trigraphTww_cycleGraph_four : (cycleGraph 4).trigraphTww = 0 := by
  apply Nat.le_zero.mp; rw [trigraphTww_le_iff, HasTrigraphTwwLe]
  exact Trigraph.hasContractionSeq_of_checkFinSeq
    (by decide : Trigraph.checkFinSeq (cycleGraph 4).toTrigraph 0 [(0, 2), (1, 2), (0, 1)] = true)

/-- Negative witness: `pathGraph 4` does not have twin-width `0`. -/
theorem not_hasTrigraphTwwLe_zero_pathGraph_four : ¬ (pathGraph 4).HasTrigraphTwwLe 0 := by
  intro h; obtain ⟨u, v, huv, hc⟩ := exists_pair_ncard_differ_le_of_hasTrigraphTwwLe h
  revert u v huv hc; decide

/-- Nontrivial witness: `pathGraph 4` has twin-width `1`. -/
theorem trigraphTww_pathGraph_four : (pathGraph 4).trigraphTww = 1 := by
  have hle := trigraphTww_le_iff.mpr (hasTrigraphTwwLe_one_of_card_le_four (by simp) (pathGraph 4))
  have hne0 : (pathGraph 4).trigraphTww ≠ 0 := fun h ↦
    not_hasTrigraphTwwLe_zero_pathGraph_four (trigraphTww_le_iff.mp h.le)
  omega

/-- Negative witness: `cycleGraph 5` does not have twin-width `≤ 1`. -/
theorem not_hasTrigraphTwwLe_one_cycleGraph_five : ¬ (cycleGraph 5).HasTrigraphTwwLe 1 := by
  intro h; obtain ⟨u, v, huv, hc⟩ := exists_pair_ncard_differ_le_of_hasTrigraphTwwLe h
  revert u v huv hc; decide

/-- Sharpness witness: `cycleGraph 5` has twin-width `2`. -/
theorem trigraphTww_cycleGraph_five : (cycleGraph 5).trigraphTww = 2 := by
  have hle := trigraphTww_le_iff.mpr (hasTrigraphTwwLe_two_of_card_le_five (by simp) (cycleGraph 5))
  have hne1 : ¬ (cycleGraph 5).trigraphTww ≤ 1 := fun h ↦
    not_hasTrigraphTwwLe_one_cycleGraph_five (trigraphTww_le_iff.mp h)
  omega

end Witnesses

end SimpleGraph
