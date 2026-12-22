module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.SubgraphLattice
public import Mathlib.Data.ENat.Lattice

import Mathlib.Topology.Compactness.Compact
import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Infinite Digraph Rays, Double Rays, Infinite Menger Duality, and Zuther Ends

Foundational infinite directed graph theory on `Digraph V` for arbitrary universe-polymorphic
vertex types, building on `PaperLib.Combinatorics.Digraph.Connectivity`,
`PaperLib.Combinatorics.Digraph.SubgraphLattice` (canonical `Digraph.Subgraph` and
`Digraph.Copy`), and `TauCeti`'s network Menger framework:

1. **Subdigraph deletion, converse order isomorphism, disjointness, and weak connectivity**
:
   `Subgraph.adj_verts`, `Subgraph.deleteVertices`, `Subgraph.reverseOrderIso`,
   `Subgraph.VertexDisjoint`, `Subgraph.ArcDisjoint`, and `Subgraph.IsWeaklyConnected`.
2. **Rays, anti-rays, double rays, tails, and ubiquity**
   (
  ): `Subgraph.IsRay`,
   `Subgraph.IsAntiRay`, `Subgraph.IsDoubleRay`, `ParamRay`, `ParamAntiRay`, `ParamDoubleRay`,
   `paramRayEquiv`, `paramAntiRayEquiv`, `Subgraph.segment`, `Subgraph.rayTail`,
   `Subgraph.antiRayTail`, `IsUbiquitous`, `doubleRayDigraph`,
   `GutKrillReichDoubleRayUbiquityConjecture`, `IsUbiquitous.of_finite`, `Iso.isUbiquitous_iff`,
   and `isUbiquitous_reverse_iff`.
3. **Directed paths, infinite fans, and infinite set-to-set Menger duality**
:
   `ParamDipath`, `Subgraph.IsDipath`, `Subgraph.IsABDipath`, `SeparatesVertices`,
   `IsInfiniteFan`, `exists_disjoint_abDipaths_iff_forall_le_encard_separator` (via Tychonoff
   compactness on `V → Bool`), `exists_infinite_disjoint_abDipaths_iff`, and
   `exists_infiniteFan_iff`.
4. **Zuther ends, dominance partial order, and end degrees**
   (
 ):
   `RayDominates`, `RayEquiv`, `Digraph.End`, `PartialOrder (Digraph.End D)`, `End.inDegree`,
   `End.outDegree`, `End.arcInDegree`, `End.arcOutDegree`, `End.IsInCountable`,
   `End.IsOutCountable`, `End.reverse`, and `End.reverseOrderIso`.

## References

* Matthias Hamann, Karl Heuer, *An End Degree for Digraphs*, arXiv:2412.01514 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation Set

namespace Digraph

/-! ### 1. Subgraph Deletion, Converse Order Isomorphism, Disjointness, and Weak Connectivity -/

section SubgraphExtensions
variable {V : Type*} {D : Digraph V}

namespace Subgraph

/-- Both endpoints of every arc in a subdigraph `H` lie in `H.verts`. -/
theorem adj_verts (H : D.Subgraph) {u v : V} (h : H.Adj u v) : u ∈ H.verts ∧ v ∈ H.verts :=
  ⟨H.head_vert h, H.tail_vert h⟩

/-- Deleting a vertex subset `S : Set V` from `D` gives the induced subdigraph on `Sᶜ`. -/
def deleteVertices (D : Digraph V) (S : Set V) : D.Subgraph := D.induceSubgraph Sᶜ
lemma deleteVertices_def (D : Digraph V) (S : Set V) :
    deleteVertices D S = D.induceSubgraph Sᶜ := rfl
@[simp, grind =] theorem deleteVertices_verts (D : Digraph V) (S : Set V) :
    (deleteVertices D S).verts = Sᶜ := rfl
@[simp, grind =] theorem deleteVertices_adj (D : Digraph V) (S : Set V) (u v : V) :
    (deleteVertices D S).Adj u v ↔ u ∉ S ∧ v ∉ S ∧ D.Adj u v := .rfl

/-- Arc reversal as an order isomorphism `D.Subgraph ≃o D.reverse.Subgraph`. -/
def reverseOrderIso (D : Digraph V) : D.Subgraph ≃o D.reverse.Subgraph where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  map_rel_iff' := reverse_le_reverse_iff

/-- Two subdigraphs are vertex-disjoint if their vertex sets are disjoint. -/
def VertexDisjoint (H₁ H₂ : D.Subgraph) : Prop := Disjoint H₁.verts H₂.verts
lemma vertexDisjoint_def (H₁ H₂ : D.Subgraph) :
    H₁.VertexDisjoint H₂ ↔ Disjoint H₁.verts H₂.verts := .rfl

/-- Two subdigraphs are arc-disjoint if they share no directed arc. -/
def ArcDisjoint (H₁ H₂ : D.Subgraph) : Prop := ∀ u v, ¬(H₁.Adj u v ∧ H₂.Adj u v)
lemma arcDisjoint_def (H₁ H₂ : D.Subgraph) :
    H₁.ArcDisjoint H₂ ↔ ∀ u v, ¬(H₁.Adj u v ∧ H₂.Adj u v) := .rfl

/-- Vertex-disjoint subdigraphs are automatically arc-disjoint. -/
theorem VertexDisjoint.arcDisjoint {H₁ H₂ : D.Subgraph} (h : H₁.VertexDisjoint H₂) :
    H₁.ArcDisjoint H₂ := fun _ _ ⟨h₁, h₂⟩ ↦
  Set.disjoint_left.mp h (H₁.head_vert h₁) (H₂.head_vert h₂)

/-- Two subdigraphs are vertex-disjoint if and only if their meet is `⊥`. -/
theorem vertexDisjoint_iff_inf_eq_bot {H₁ H₂ : D.Subgraph} :
    H₁.VertexDisjoint H₂ ↔ H₁ ⊓ H₂ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    · simp [Set.disjoint_iff_inter_eq_empty.mp h]
    · simp only [adj_inf, bot_adj, iff_false, not_and]
      exact fun h₁ h₂ ↦ Set.disjoint_left.mp h (H₁.head_vert h₁) (H₂.head_vert h₂)
  · rw [vertexDisjoint_def, Set.disjoint_iff_inter_eq_empty]
    exact congrArg verts h

/-- A subdigraph `H` is weakly connected if `H.verts` is nonempty and every two vertices of `H` are
joined by an undirected walk in `H`. -/
def IsWeaklyConnected (H : D.Subgraph) : Prop :=
  H.verts.Nonempty ∧ ∀ ⦃u v⦄, u ∈ H.verts → v ∈ H.verts → EqvGen H.Adj u v
lemma isWeaklyConnected_def (H : D.Subgraph) : H.IsWeaklyConnected ↔
    H.verts.Nonempty ∧ ∀ ⦃u v⦄, u ∈ H.verts → v ∈ H.verts → EqvGen H.Adj u v := .rfl

/-- Arc reversal preserves and reflects weak connectivity. -/
@[simp] theorem isWeaklyConnected_reverse_iff (H : D.Subgraph) :
    H.reverse.IsWeaklyConnected ↔ H.IsWeaklyConnected := by
  have flip : ∀ {R : V → V → Prop} {u v : V}, EqvGen R u v → EqvGen (fun a b ↦ R b a) u v := by
    intro R u v h
    induction h with
    | rel _ _ hadj => exact .symm _ _ (.rel _ _ hadj)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact EqvGen.trans a b c ih₁ ih₂
  exact and_congr_right fun _ ↦ ⟨fun h _ _ hu hv ↦ flip (h hu hv), fun h _ _ hu hv ↦ flip (h hu hv)⟩

end Subgraph
end SubgraphExtensions

/-! ### 2. Rays, Anti-Rays, Double Rays, Tails, and Digraph Ubiquity -/

section RaysAndUbiquity
variable {V : Type*} {D : Digraph V}

namespace Subgraph

/-- A subdigraph `R` is a ray if it is weakly connected with a starting vertex of in-degree `0` and
out-degree `1` and all other vertices of in-degree `1` and out-degree `1`. -/
def IsRay (R : D.Subgraph) : Prop :=
  R.IsWeaklyConnected ∧ ∃ v₀ ∈ R.verts, R.inNeighborSet v₀ = ∅ ∧ (∃ w, R.outNeighborSet v₀ = {w}) ∧
    ∀ x ∈ R.verts, x ≠ v₀ → (∃ u, R.inNeighborSet x = {u}) ∧ (∃ w, R.outNeighborSet x = {w})
lemma isRay_def (R : D.Subgraph) : R.IsRay ↔
    R.IsWeaklyConnected ∧ ∃ v₀ ∈ R.verts, R.inNeighborSet v₀ = ∅ ∧
      (∃ w, R.outNeighborSet v₀ = {w}) ∧
      ∀ x ∈ R.verts, x ≠ v₀ →
        (∃ u, R.inNeighborSet x = {u}) ∧ (∃ w, R.outNeighborSet x = {w}) := .rfl

/-- A subdigraph `Q` is an anti-ray if `Q.reverse` is a ray in `D.reverse`. -/
def IsAntiRay (Q : D.Subgraph) : Prop := Q.reverse.IsRay
lemma isAntiRay_def (Q : D.Subgraph) : Q.IsAntiRay ↔ Q.reverse.IsRay := .rfl
@[simp] theorem isRay_reverse_iff (Q : D.Subgraph) : Q.reverse.IsRay ↔ Q.IsAntiRay := .rfl
@[simp] theorem isAntiRay_reverse_iff (R : D.Subgraph) : R.reverse.IsAntiRay ↔ R.IsRay := .rfl

/-- A subdigraph `L` is a consistently oriented double ray if it is weakly connected, has infinite
vertex set, and every vertex has unique in-neighbor and unique out-neighbor. -/
def IsDoubleRay (L : D.Subgraph) : Prop :=
  L.IsWeaklyConnected ∧ L.verts.Infinite ∧
    ∀ x ∈ L.verts, (∃ u, L.inNeighborSet x = {u}) ∧ (∃ w, L.outNeighborSet x = {w})
lemma isDoubleRay_def (L : D.Subgraph) : L.IsDoubleRay ↔ L.IsWeaklyConnected ∧ L.verts.Infinite ∧
    ∀ x ∈ L.verts, (∃ u, L.inNeighborSet x = {u}) ∧ (∃ w, L.outNeighborSet x = {w}) := .rfl
@[simp] theorem isDoubleRay_reverse_iff (L : D.Subgraph) :
    L.reverse.IsDoubleRay ↔ L.IsDoubleRay := by
  simp only [isDoubleRay_def, isWeaklyConnected_reverse_iff, reverse_verts,
    inNeighborSet_reverse, outNeighborSet_reverse, and_comm]

end Subgraph

/-- A parameterized forward-infinite ray `r : ℕ → V` in `D`. -/
@[ext]
structure ParamRay (D : Digraph V) where
  /-- Underlying vertex sequence of the ray. -/ toFun : ℕ → V
  /-- Injectivity of the vertex sequence. -/ injective' : Function.Injective toFun
  /-- Consecutive forward arcs in `D`. -/ adj' : ∀ n, D.Adj (toFun n) (toFun (n + 1))

instance : CoeFun (ParamRay D) (fun _ ↦ ℕ → V) := ⟨ParamRay.toFun⟩

/-- The image subdigraph of a parameterized ray `r`. -/
def ParamRay.toSubgraph (r : ParamRay D) : D.Subgraph where
  verts := range r.toFun
  arcs := {p | ∃ n, r.toFun n = p.1 ∧ r.toFun (n + 1) = p.2}
  adj_sub := by rintro u v ⟨n, rfl, rfl⟩; exact r.adj' n
  head_vert := by rintro u v ⟨n, rfl, rfl⟩; exact ⟨n, rfl⟩
  tail_vert := by rintro u v ⟨n, rfl, rfl⟩; exact ⟨n + 1, rfl⟩

@[simp] theorem ParamRay.toSubgraph_verts (r : ParamRay D) :
    r.toSubgraph.verts = range r.toFun := rfl
@[simp] theorem ParamRay.toSubgraph_adj (r : ParamRay D) (u v : V) :
    r.toSubgraph.Adj u v ↔ ∃ n, r.toFun n = u ∧ r.toFun (n + 1) = v := .rfl

/-- A parameterized backward-infinite anti-ray `q : ℕ → V` in `D`. -/
@[ext]
structure ParamAntiRay (D : Digraph V) where
  /-- Underlying vertex sequence of the anti-ray. -/ toFun : ℕ → V
  /-- Injectivity of the vertex sequence. -/ injective' : Function.Injective toFun
  /-- Consecutive backward arcs in `D`. -/ adj' : ∀ n, D.Adj (toFun (n + 1)) (toFun n)

instance : CoeFun (ParamAntiRay D) (fun _ ↦ ℕ → V) := ⟨ParamAntiRay.toFun⟩

/-- Reverse a parameterized anti-ray into a parameterized ray in `D.reverse`. -/
def ParamAntiRay.reverse (q : ParamAntiRay D) : ParamRay D.reverse where
  toFun := q.toFun; injective' := q.injective'; adj' := q.adj'

/-- The image subdigraph of a parameterized anti-ray `q`. -/
def ParamAntiRay.toSubgraph (q : ParamAntiRay D) : D.Subgraph := q.reverse.toSubgraph.reverse
@[simp] theorem ParamAntiRay.toSubgraph_verts (q : ParamAntiRay D) :
    q.toSubgraph.verts = range q.toFun := rfl
@[simp] theorem ParamAntiRay.toSubgraph_adj (q : ParamAntiRay D) (u v : V) :
    q.toSubgraph.Adj u v ↔ ∃ n, q.toFun (n + 1) = u ∧ q.toFun n = v := by
  exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨n, h2, h1⟩, fun ⟨n, h1, h2⟩ ↦ ⟨n, h2, h1⟩⟩

/-- A parameterized consistently oriented double ray `ℓ : ℤ → V` in `D`. -/
@[ext]
structure ParamDoubleRay (D : Digraph V) where
  /-- Underlying vertex sequence of the double ray. -/ toFun : ℤ → V
  /-- Injectivity of the vertex sequence. -/ injective' : Function.Injective toFun
  /-- Consecutive forward arcs in `D`. -/ adj' : ∀ n, D.Adj (toFun n) (toFun (n + 1))

instance : CoeFun (ParamDoubleRay D) (fun _ ↦ ℤ → V) := ⟨ParamDoubleRay.toFun⟩

/-- The image subdigraph of a parameterized double ray `ℓ`. -/
def ParamDoubleRay.toSubgraph (ℓ : ParamDoubleRay D) : D.Subgraph where
  verts := range ℓ.toFun
  arcs := {p | ∃ n, ℓ.toFun n = p.1 ∧ ℓ.toFun (n + 1) = p.2}
  adj_sub := by rintro u v ⟨n, rfl, rfl⟩; exact ℓ.adj' n
  head_vert := by rintro u v ⟨n, rfl, rfl⟩; exact ⟨n, rfl⟩
  tail_vert := by rintro u v ⟨n, rfl, rfl⟩; exact ⟨n + 1, rfl⟩

@[simp] theorem ParamDoubleRay.toSubgraph_verts (ℓ : ParamDoubleRay D) :
    ℓ.toSubgraph.verts = range ℓ.toFun := rfl
@[simp] theorem ParamDoubleRay.toSubgraph_adj (ℓ : ParamDoubleRay D) (u v : V) :
    ℓ.toSubgraph.Adj u v ↔ ∃ n, ℓ.toFun n = u ∧ ℓ.toFun (n + 1) = v := .rfl

/-- Every parameterized ray yields a ray subdigraph. -/
theorem ParamRay.isRay_toSubgraph (r : ParamRay D) : r.toSubgraph.IsRay := by
  have walk0 : ∀ k, EqvGen r.toSubgraph.Adj (r 0) (r k) :=
    Nat.rec (.refl _) (fun k ih ↦ ih.trans _ _ _ (.rel _ _ ⟨k, rfl, rfl⟩))
  refine ⟨⟨⟨r 0, 0, rfl⟩, ?_⟩, r 0, ⟨0, rfl⟩, ?_, ⟨r 1, ?_⟩, fun x hx hne ↦ ?_⟩
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact (walk0 m).symm.trans _ _ _ (walk0 n)
  · ext u; simp only [Subgraph.mem_inNeighborSet_iff, ParamRay.toSubgraph_adj,
      mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun n _ h ↦ Nat.succ_ne_zero n (r.injective' h)
  · ext w; simp only [Subgraph.mem_outNeighborSet_iff, ParamRay.toSubgraph_adj,
      mem_singleton_iff]
    exact ⟨by rintro ⟨n, hn, rfl⟩; cases r.injective' hn; rfl, by rintro rfl; exact ⟨0, rfl, rfl⟩⟩
  · rcases hx with ⟨k, rfl⟩
    cases k with
    | zero => exact (hne rfl).elim
    | succ m =>
      refine ⟨⟨r m, ?_⟩, ⟨r (m + 2), ?_⟩⟩
      · ext u; simp only [Subgraph.mem_inNeighborSet_iff, ParamRay.toSubgraph_adj,
          mem_singleton_iff]
        exact ⟨by rintro ⟨n, rfl, hn⟩; cases Nat.succ.inj (r.injective' hn); rfl,
          by rintro rfl; exact ⟨m, rfl, rfl⟩⟩
      · ext w; simp only [Subgraph.mem_outNeighborSet_iff, ParamRay.toSubgraph_adj,
          mem_singleton_iff]
        exact ⟨by rintro ⟨n, hn, rfl⟩; cases r.injective' hn; rfl,
          by rintro rfl; exact ⟨m + 1, rfl, rfl⟩⟩

/-- Canonical bijection between parameterized rays and ray subdigraphs in `D`. -/
noncomputable def paramRayEquiv (D : Digraph V) : ParamRay D ≃ {R : D.Subgraph // R.IsRay} := by
  classical
  refine Equiv.ofBijective (fun r ↦ ⟨r.toSubgraph, r.isRay_toSubgraph⟩) ⟨?_, ?_⟩
  · intro r₁ r₂ h
    have hv : r₁.toSubgraph = r₂.toSubgraph := congrArg Subtype.val h
    ext n
    induction n with
    | zero =>
      rcases (hv ▸ ⟨0, rfl⟩ : r₁ 0 ∈ r₂.toSubgraph.verts) with ⟨k, hk⟩
      cases k with
      | zero => exact hk.symm
      | succ m =>
        have hadj : r₁.toSubgraph.Adj (r₂ m) (r₁ 0) := by rw [hv]; exact ⟨m, rfl, hk⟩
        rcases hadj with ⟨j, _, hj⟩
        exact (Nat.succ_ne_zero j (r₁.injective' hj)).elim
    | succ n ih =>
      have hadj : r₂.toSubgraph.Adj (r₂ n) (r₁ (n + 1)) := by
        rw [← hv, ← ih]; exact ⟨n, rfl, rfl⟩
      rcases hadj with ⟨k, hk, hsucc⟩
      cases r₂.injective' hk
      exact hsucc.symm
  · rintro ⟨R, hwc, v₀, hv₀, hin₀, ⟨w₀, hout₀⟩, hrest⟩
    have hex_out : ∀ x ∈ R.verts, ∃! w, R.Adj x w := by
      intro x hx
      by_cases hxv : x = v₀
      · subst hxv
        have hw₀ : w₀ ∈ R.outNeighborSet x := hout₀ ▸ mem_singleton w₀
        exact ⟨w₀, hw₀, fun w hw ↦ mem_singleton_iff.mp (hout₀ ▸ (hw : w ∈ R.outNeighborSet x))⟩
      · obtain ⟨_, ⟨w, hw⟩⟩ := hrest x hx hxv
        have hw_mem : w ∈ R.outNeighborSet x := hw ▸ mem_singleton w
        exact ⟨w, hw_mem, fun w' hw' ↦ mem_singleton_iff.mp (hw ▸ (hw' : w' ∈ R.outNeighborSet x))⟩
    choose σ hσ_adj hσ_uniq using fun x : R.verts ↦ hex_out x.val x.property
    let f : ℕ → R.verts := Nat.rec ⟨v₀, hv₀⟩ (fun _ cur ↦ ⟨σ cur, R.tail_vert (hσ_adj cur)⟩)
    have hf0 : (f 0).val = v₀ := rfl
    have hf_adj : ∀ n, R.Adj (f n).val (f (n + 1)).val := fun n ↦ hσ_adj (f n)
    have hnot_v0 : ∀ k, (f (k + 1)).val ≠ v₀ := fun k hk ↦ by
      have : (f k).val ∈ R.inNeighborSet v₀ := hk ▸ hf_adj k
      rw [hin₀] at this; exact this
    have hpred : ∀ m a, R.Adj a (f (m + 1)).val → a = (f m).val := by
      intro m a hab
      obtain ⟨⟨u, hu⟩, _⟩ := hrest (f (m + 1)).val (f (m + 1)).property (hnot_v0 m)
      have ha_mem : a ∈ R.inNeighborSet (f (m + 1)).val := hab
      have hm_mem : (f m).val ∈ R.inNeighborSet (f (m + 1)).val := hf_adj m
      rw [hu] at ha_mem hm_mem
      exact (mem_singleton_iff.mp ha_mem).trans (mem_singleton_iff.mp hm_mem).symm
    have hf_inj : Function.Injective (fun n ↦ (f n).val) := by
      intro m n hmn
      induction m generalizing n with
      | zero =>
        cases n with
        | zero => rfl
        | succ k => exact (hnot_v0 k (hf0.symm.trans hmn).symm).elim
      | succ m ih =>
        cases n with
        | zero => exact (hnot_v0 m (hmn.trans hf0)).elim
        | succ k =>
          congr 1
          have hmn' : (f (m + 1)).val = (f (k + 1)).val := hmn
          exact ih (hpred m (f k).val (hmn' ▸ hf_adj k)).symm
    let r : ParamRay D := ⟨fun n ↦ (f n).val, hf_inj, fun n ↦ R.adj_sub (hf_adj n)⟩
    have ray_mem_iff : ∀ {a b : V}, EqvGen R.Adj a b → (a ∈ range r.toFun ↔ b ∈ range r.toFun) := by
      intro a b h
      induction h with
      | refl => exact Iff.rfl
      | rel a b hab =>
        refine ⟨by rintro ⟨n, rfl⟩; exact ⟨n + 1, (hσ_uniq (f n) b hab).symm⟩, ?_⟩
        rintro ⟨k, rfl⟩
        cases k with
        | zero => have : a ∈ R.inNeighborSet v₀ := hf0 ▸ hab; rw [hin₀] at this; exact this.elim
        | succ m => exact ⟨m, (hpred m a hab).symm⟩
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hverts : R.verts = range r.toFun := by
      ext x
      exact ⟨fun hx ↦ (ray_mem_iff (hwc.2 hv₀ hx)).mp ⟨0, hf0⟩,
        by rintro ⟨n, rfl⟩; exact (f n).property⟩
    refine ⟨r, Subtype.ext (Subgraph.ext hverts.symm (funext₂ fun u v ↦ propext ?_))⟩
    refine ⟨by rintro ⟨n, rfl, rfl⟩; exact hf_adj n, fun huv ↦ ?_⟩
    rcases (hverts ▸ R.head_vert huv : u ∈ range r.toFun) with ⟨n, rfl⟩
    exact ⟨n, rfl, (hσ_uniq (f n) v huv).symm⟩

/-- Canonical bijection between parameterized anti-rays and anti-ray subdigraphs in `D`. -/
noncomputable def paramAntiRayEquiv (D : Digraph V) :
    ParamAntiRay D ≃ {Q : D.Subgraph // Q.IsAntiRay} where
  toFun q := ⟨q.toSubgraph, (paramRayEquiv D.reverse q.reverse).property⟩
  invFun Q :=
    let r : ParamRay D.reverse := (paramRayEquiv D.reverse).symm ⟨Q.val.reverse, Q.property⟩
    ⟨r.toFun, r.injective', r.adj'⟩
  left_inv q := by
    ext n
    exact congrFun
      (congrArg ParamRay.toFun ((paramRayEquiv D.reverse).symm_apply_apply q.reverse)) n
  right_inv Q := by
    have h :
        ((paramRayEquiv D.reverse) ((paramRayEquiv D.reverse).symm ⟨Q.val.reverse, Q.property⟩)).val
          = Q.val.reverse :=
      congrArg Subtype.val ((paramRayEquiv D.reverse).apply_symm_apply ⟨Q.val.reverse, Q.property⟩)
    exact Subtype.ext (congrArg Subgraph.reverse h)

/-- Every parameterized double ray yields a double-ray subdigraph. -/
theorem ParamDoubleRay.isDoubleRay_toSubgraph (ℓ : ParamDoubleRay D) :
    ℓ.toSubgraph.IsDoubleRay := by
  have walkZ : ∀ n : ℤ, EqvGen ℓ.toSubgraph.Adj (ℓ 0) (ℓ n) := by
    intro n
    cases n with
    | ofNat m =>
      induction m with
      | zero => exact .refl _
      | succ m ih => exact ih.trans _ _ _ (.rel _ _ ⟨m, rfl, rfl⟩)
    | negSucc m =>
      induction m with
      | zero => exact .symm _ _ (.rel _ _ ⟨-1, rfl, by norm_num⟩)
      | succ m ih =>
        refine ih.trans _ _ _ (.symm _ _ (.rel _ _ ⟨-(m + 2 : ℕ), rfl, ?_⟩))
        congr 1
  refine ⟨⟨⟨ℓ 0, 0, rfl⟩, ?_⟩, Set.infinite_range_of_injective ℓ.injective', ?_⟩
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact (walkZ m).symm.trans _ _ _ (walkZ n)
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨ℓ (k - 1), ?_⟩, ⟨ℓ (k + 1), ?_⟩⟩
    · ext u; simp only [Subgraph.mem_inNeighborSet_iff, ParamDoubleRay.toSubgraph_adj,
        mem_singleton_iff]
      exact ⟨by rintro ⟨n, rfl, hn⟩; have := ℓ.injective' hn; congr 1; omega,
        by rintro rfl; exact ⟨k - 1, rfl, by ring_nf⟩⟩
    · ext w; simp only [Subgraph.mem_outNeighborSet_iff, ParamDoubleRay.toSubgraph_adj,
        mem_singleton_iff]
      exact ⟨by rintro ⟨n, hn, rfl⟩; cases ℓ.injective' hn; rfl, by rintro rfl; exact ⟨k, rfl, rfl⟩⟩

/-- Directed segment `xHy` between `x` and `y` in `H`. -/
def Subgraph.segment (H : D.Subgraph) (x y : V) : D.Subgraph :=
  H ⊓ D.induceSubgraph {z ∈ H.verts | ReflTransGen H.Adj x z ∧ ReflTransGen H.Adj z y}

/-- Tail `xR` of a ray `R` starting at `x`. -/
def Subgraph.rayTail (R : D.Subgraph) (x : V) : D.Subgraph :=
  R ⊓ D.induceSubgraph {z ∈ R.verts | ReflTransGen R.Adj x z}

/-- Initial prefix `Rx` of a ray `R` ending at `x`. -/
def Subgraph.rayInit (R : D.Subgraph) (x : V) : D.Subgraph :=
  R ⊓ D.induceSubgraph {z ∈ R.verts | ReflTransGen R.Adj z x}

/-- Tail `Qx` of an anti-ray `Q` ending at `x`. -/
def Subgraph.antiRayTail (Q : D.Subgraph) (x : V) : D.Subgraph :=
  (Q.reverse.rayTail x).reverse

/-- Terminal suffix `xQ` of an anti-ray `Q` starting at `x`. -/
def Subgraph.antiRayTerm (Q : D.Subgraph) (x : V) : D.Subgraph :=
  (Q.reverse.rayInit x).reverse

theorem Subgraph.rayTail_le (R : D.Subgraph) (x : V) : R.rayTail x ≤ R :=
  inf_le_left (a := R) (b := D.induceSubgraph _)

theorem Subgraph.antiRayTail_le (Q : D.Subgraph) (x : V) : Q.antiRayTail x ≤ Q :=
  ⟨(Q.reverse.rayTail_le x).1, fun _ _ h ↦ (Q.reverse.rayTail_le x).2 h⟩

/-- Every vertex of a ray is reachable from its starting vertex, and `r.toSubgraph.rayTail (r k)`
is the ray `(n ↦ r (n + k)).toSubgraph`. -/
theorem ParamRay.rayTail_eq (r : ParamRay D) (k : ℕ) :
    r.toSubgraph.rayTail (r k) =
      (⟨fun n ↦ r (n + k), fun _ _ h ↦ Nat.add_right_cancel (r.injective' h),
        fun n ↦ by simpa [Nat.add_right_comm] using r.adj' (n + k)⟩ : ParamRay D).toSubgraph := by
  have hreach : ∀ a b : ℕ, ReflTransGen r.toSubgraph.Adj (r a) (r b) ↔ a ≤ b := by
    intro a b
    refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
    · generalize hx : r a = x, hy : r b = y at h
      induction h generalizing a b with
      | refl => cases r.injective' (hx.trans hy.symm); exact le_rfl
      | tail _ hadj ih =>
        rcases hadj with ⟨n, hn, hm⟩; cases r.injective' (hm.trans hy.symm)
        exact (ih a n hx hn).trans (Nat.le_succ _)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact .refl
      | succ d ih => exact (ih (Nat.le_add_right a d)).tail ⟨a + d, rfl, by ring_nf⟩
  ext u v
  · simp only [Subgraph.rayTail, Subgraph.verts_inf, induceSubgraph_verts,
      ParamRay.toSubgraph_verts, mem_inter_iff, mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, -, hkm⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((hreach k m).mp hkm); exact ⟨n, by ring_nf⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n + k, rfl⟩, ⟨n + k, rfl⟩, (hreach k (n + k)).mpr (Nat.le_add_left k n)⟩
  · simp only [Subgraph.rayTail, Subgraph.adj_inf, induceSubgraph_adj,
      ParamRay.toSubgraph_adj, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl, rfl⟩, ⟨-, hkm⟩, -, _⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((hreach k m).mp hkm)
      exact ⟨n, by ring_nf, by ring_nf⟩
    · rintro ⟨n, rfl, rfl⟩
      refine ⟨⟨n + k, rfl, by ring_nf⟩,
        ⟨⟨n + k, rfl⟩, (hreach k (n + k)).mpr (Nat.le_add_left k n)⟩,
        ⟨⟨n + 1 + k, rfl⟩, (hreach k (n + 1 + k)).mpr (Nat.le_add_left k (n + 1))⟩,
        by simpa [Nat.add_right_comm] using r.adj' (n + k)⟩

/-- Any tail `R.rayTail x` for `x ∈ R.verts` of a ray `R` is itself a ray. -/
theorem Subgraph.isRay_rayTail {R : D.Subgraph} (hR : R.IsRay) {x : V} (hx : x ∈ R.verts) :
    (R.rayTail x).IsRay := by
  let r := (paramRayEquiv D).symm ⟨R, hR⟩
  have hr : r.toSubgraph = R := congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR⟩)
  rw [← hr] at hx ⊢; rcases hx with ⟨k, rfl⟩
  rw [ParamRay.rayTail_eq]; exact ParamRay.isRay_toSubgraph _

/-- Any tail `Q.antiRayTail x` for `x ∈ Q.verts` of an anti-ray `Q` is itself an anti-ray. -/
theorem Subgraph.isAntiRay_antiRayTail {Q : D.Subgraph} (hQ : Q.IsAntiRay) {x : V}
    (hx : x ∈ Q.verts) : (Q.antiRayTail x).IsAntiRay :=
  Subgraph.isRay_rayTail hQ hx

/-- Every ray has an infinite vertex set. -/
theorem Subgraph.IsRay.verts_infinite {R : D.Subgraph} (hR : R.IsRay) : R.verts.Infinite := by
  let r := (paramRayEquiv D).symm ⟨R, hR⟩
  have hr : r.toSubgraph = R := congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR⟩)
  rw [← hr, ParamRay.toSubgraph_verts]; exact Set.infinite_range_of_injective r.injective'

/-- Every anti-ray has an infinite vertex set. -/
theorem Subgraph.IsAntiRay.verts_infinite {Q : D.Subgraph} (hQ : Q.IsAntiRay) :
    Q.verts.Infinite :=
  Subgraph.IsRay.verts_infinite (R := Q.reverse) hQ

/-- A digraph `H` is ubiquitous if whenever every `n : ℕ` admits `n` pairwise vertex-disjoint
copies `H.Copy D` in `D`, there exists a countably infinite family of pairwise vertex-disjoint
copies `H.Copy D` in `D`. -/
def IsUbiquitous.{u₁, v₁} {W : Type u₁} (H : Digraph W) : Prop :=
  ∀ {V : Type v₁} (D : Digraph V),
    (∀ n : ℕ, ∃ f : Fin n → H.Copy D,
      Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j))) →
    ∃ f : ℕ → H.Copy D,
      Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j))

/-- The canonical consistently oriented double ray on `ℤ`. -/
def doubleRayDigraph : Digraph ℤ where Adj m n := n = m + 1

/-- Definitional unfolding of `Digraph.doubleRayDigraph`. -/
lemma doubleRayDigraph_def : doubleRayDigraph = ⟨fun m n ↦ n = m + 1⟩ := rfl

/-- **Gut–Krill–Reich Double-Ray Ubiquity Problem** (Gut, Krill, and Reich 2024, Problem 1.3):
whether the consistently oriented double ray `doubleRayDigraph` is ubiquitous. -/
def GutKrillReichDoubleRayUbiquityConjecture.{v₁} : Prop :=
  IsUbiquitous.{0, v₁} doubleRayDigraph

/-- Definitional unfolding of `Digraph.GutKrillReichDoubleRayUbiquityConjecture`. -/
lemma gutKrillReichDoubleRayUbiquityConjecture_def.{v₁} :
    GutKrillReichDoubleRayUbiquityConjecture.{v₁} ↔ IsUbiquitous.{0, v₁} doubleRayDigraph := .rfl

private theorem exists_infinite_pairwise_of_step {α : Type*} (P : α → Prop)
    (R : α → α → Prop) (hR_symm : ∀ ⦃x y⦄, R x y → R y x)
    (hstep : ∀ (m : ℕ) (g : Fin m → α), (∀ i, P (g i)) → Pairwise (fun i j ↦ R (g i) (g j)) →
      ∃ x, P x ∧ ∀ i, R (g i) x) :
    ∃ f : ℕ → α, (∀ n, P (f n)) ∧ Pairwise (fun i j ↦ R (f i) (f j)) := by
  let seq : ∀ m : ℕ, {g : Fin m → α // (∀ i, P (g i)) ∧ Pairwise (fun i j ↦ R (g i) (g j))} :=
    Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ fun m prev ↦
      let x := Classical.choose (hstep m prev.val prev.property.1 prev.property.2)
      let hx := Classical.choose_spec (hstep m prev.val prev.property.1 prev.property.2)
      ⟨Fin.snoc prev.val x,
        fun i ↦ Fin.lastCases (by simpa using hx.1) (fun i' ↦ by simpa using prev.property.1 i') i,
        fun i j hij ↦ by
          cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => exact (hij rfl).elim
            | cast j' => simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hR_symm (hx.2 j')
          | cast i' =>
            cases j using Fin.lastCases with
            | last => simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hx.2 i'
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact prev.property.2 fun h ↦ hij (congrArg Fin.castSucc h)⟩
  let getOpt (m k : ℕ) : Option α := if h : k < m then some ((seq m).val ⟨k, h⟩) else none
  have hprefix : ∀ (i d : ℕ), getOpt (i + 1) i = getOpt (i + d + 1) i := by
    intro i d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [congrArg (fun m ↦ getOpt m i) (show i + (d + 1) + 1 = (i + d + 1) + 1 by omega)]
      simp only [getOpt, show i < i + d + 1 by omega, show i < (i + d + 1) + 1 by omega,
        ↓reduceDIte] at ih ⊢
      have hsnoc :
          (seq (i + d + 1 + 1)).val ⟨i, by omega⟩ = (seq (i + d + 1)).val ⟨i, by omega⟩ := by
        change Fin.snoc (α := fun _ ↦ α) (seq (i + d + 1)).val _
          (⟨i, by omega⟩ : Fin (i + d + 1)).castSucc = _
        exact Fin.snoc_castSucc (α := fun _ ↦ α) _ (seq (i + d + 1)).val ⟨i, by omega⟩
      exact ih.trans (congrArg some hsnoc.symm)
  let out : ℕ → α := fun n ↦ (seq (n + 1)).val (Fin.last n)
  refine ⟨out, fun n ↦ (seq (n + 1)).property.1 _, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ (le_of_lt hlt))
    have h1 := hprefix i d
    simp only [getOpt, show i < i + 1 by omega, show i < i + d + 1 by omega, ↓reduceDIte,
      Option.some.injEq] at h1
    have h2 : out j = (seq (i + d + 1)).val ⟨j, by omega⟩ := by
      have hj_eq : j = i + d := by omega
      subst hj_eq; rfl
    change R (out i) (out j)
    rw [show out i = (seq (i + 1)).val ⟨i, by omega⟩ from rfl, h1, h2]
    exact (seq (i + d + 1)).property.2
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  · exact (hij rfl).elim
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ (le_of_lt hgt))
    have h1 := hprefix j d
    simp only [getOpt, show j < j + 1 by omega, show j < j + d + 1 by omega, ↓reduceDIte,
      Option.some.injEq] at h1
    have h2 : out i = (seq (j + d + 1)).val ⟨i, by omega⟩ := by
      have hi_eq : i = j + d := by omega
      subst hi_eq; rfl
    change R (out i) (out j)
    rw [show out j = (seq (j + 1)).val ⟨j, by omega⟩ from rfl, h1, h2]
    exact (seq (j + d + 1)).property.2
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

/-- Every finite digraph `H` is ubiquitous (by the finite pigeonhole principle). -/
theorem IsUbiquitous.of_finite {W : Type*} [Finite W] (H : Digraph W) : IsUbiquitous H := by
  classical
  cases nonempty_fintype W
  intro V D hall
  let k := Fintype.card W
  by_cases hk : k = 0
  · have hemp : IsEmpty W := Fintype.card_eq_zero_iff.mp hk
    let emptyCopy : H.Copy D :=
      { toHom := ⟨isEmptyElim, fun {u} ↦ hemp.elim u⟩
        injective' := Function.injective_of_subsingleton _ }
    refine ⟨fun _ ↦ emptyCopy, fun _ _ _ ↦ ?_⟩
    simp [range_eq_empty]
  · obtain ⟨f, -, hf_disj⟩ := exists_infinite_pairwise_of_step (fun _ : H.Copy D ↦ True)
      (fun f₁ f₂ ↦ Disjoint (range f₁) (range f₂)) (fun _ _ h ↦ h.symm) fun m g _ _ ↦ by
      obtain ⟨h, hh_disj⟩ := hall (m * k + 1)
      let bad : Finset (Fin (m * k + 1)) :=
        Finset.univ.filter fun j ↦ ∃ i : Fin m, ¬Disjoint (range (g i)) (range (h j))
      have hbad_le : bad.card ≤ m * k := by
        let φ : bad → Fin m × W := fun b ↦
          let ex := (Finset.mem_filter.mp b.property).2
          let hex_v := Set.not_disjoint_iff.mp (Classical.choose_spec ex)
          ⟨Classical.choose ex, Classical.choose (Classical.choose_spec hex_v).1⟩
        have hφ_inj : Function.Injective φ := by
          intro b₁ b₂ heq
          have ex₁ := (Finset.mem_filter.mp b₁.property).2
          have ex₂ := (Finset.mem_filter.mp b₂.property).2
          have hex₁ := Set.not_disjoint_iff.mp (Classical.choose_spec ex₁)
          have hex₂ := Set.not_disjoint_iff.mp (Classical.choose_spec ex₂)
          have hv_eq : Classical.choose hex₁ = Classical.choose hex₂ := by
            calc
              Classical.choose hex₁ = g (φ b₁).1 (φ b₁).2 :=
                (Classical.choose_spec (Classical.choose_spec hex₁).1).symm
              _ = g (φ b₂).1 (φ b₂).2 := by rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
              _ = Classical.choose hex₂ := Classical.choose_spec (Classical.choose_spec hex₂).1
          apply Subtype.ext
          by_contra hne
          exact Set.disjoint_left.mp (hh_disj hne)
            (Classical.choose_spec hex₁).2 (hv_eq ▸ (Classical.choose_spec hex₂).2)
        simpa [k] using Fintype.card_le_of_injective φ hφ_inj
      have hlt : bad.card < Fintype.card (Fin (m * k + 1)) := by simp; omega
      obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hj
      exact ⟨h j, trivial, hj⟩
    exact ⟨f, hf_disj⟩

/-- Ubiquity is invariant under digraph isomorphism. -/
theorem Iso.isUbiquitous_iff.{u₁, u₂, v₁} {W₁ : Type u₁} {W₂ : Type u₂}
    {H₁ : Digraph W₁} {H₂ : Digraph W₂} (φ : H₁.Iso H₂) :
    IsUbiquitous.{u₁, v₁} H₁ ↔ IsUbiquitous.{u₂, v₁} H₂ := by
  have hrange : ∀ {V : Type v₁} {D : Digraph V} (f : H₂.Copy D),
      range (f.comp (Copy.ofIso φ)) = range f := fun f ↦ by
    ext v
    refine ⟨by rintro ⟨w, rfl⟩; exact ⟨φ w, rfl⟩,
      by rintro ⟨w, rfl⟩; exact ⟨φ.symm w, by simp⟩⟩
  have hrange' : ∀ {V : Type v₁} {D : Digraph V} (f : H₁.Copy D),
      range (f.comp (Copy.ofIso φ.symm)) = range f := fun f ↦ by
    ext v
    refine ⟨by rintro ⟨w, rfl⟩; exact ⟨φ.symm w, rfl⟩,
      by rintro ⟨w, rfl⟩; exact ⟨φ w, by simp⟩⟩
  refine ⟨fun h1 V D hall ↦ ?_, fun h2 V D hall ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h1 D fun n ↦ by
      obtain ⟨g, hg⟩ := hall n
      exact ⟨fun i ↦ (g i).comp (Copy.ofIso φ), fun i j hij ↦ by
        simpa [hrange] using hg hij⟩
    exact ⟨fun n ↦ (f n).comp (Copy.ofIso φ.symm), fun i j hij ↦ by
      simpa [hrange'] using hf hij⟩
  · obtain ⟨f, hf⟩ := h2 D fun n ↦ by
      obtain ⟨g, hg⟩ := hall n
      exact ⟨fun i ↦ (g i).comp (Copy.ofIso φ.symm), fun i j hij ↦ by
        simpa [hrange'] using hg hij⟩
    exact ⟨fun n ↦ (f n).comp (Copy.ofIso φ), fun i j hij ↦ by
      simpa [hrange] using hf hij⟩

/-- Ubiquity is invariant under arc reversal. -/
theorem isUbiquitous_reverse_iff.{u₁, v₁} {W : Type u₁} (H : Digraph W) :
    IsUbiquitous.{u₁, v₁} H.reverse ↔ IsUbiquitous.{u₁, v₁} H := by
  refine ⟨fun hrev V D hall ↦ ?_, fun h V D hall ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hrev D.reverse fun n ↦ by
      obtain ⟨g, hg⟩ := hall n; exact ⟨fun i ↦ (g i).reverse, fun i j hij ↦ hg hij⟩
    exact ⟨fun n ↦ (f n).reverse, fun i j hij ↦ hf hij⟩
  · obtain ⟨f, hf⟩ := h D.reverse fun n ↦ by
      obtain ⟨g, hg⟩ := hall n; exact ⟨fun i ↦ (g i).reverse, fun i j hij ↦ hg hij⟩
    exact ⟨fun n ↦ (f n).reverse, fun i j hij ↦ hf hij⟩

end RaysAndUbiquity

/-! ### 3. Directed Paths, Infinite Fans, and Infinite Set-to-Set Menger Duality -/

section DipathsAndInfiniteMenger
variable {V : Type*} {D : Digraph V}

/-- A parameterized finite directed path `(x₀, …, x_len)` of length `len` in `D`. -/
@[ext]
structure ParamDipath (D : Digraph V) where
  /-- Number of arcs in the dipath. -/
  len : ℕ
  /-- Underlying vertex sequence of the dipath. -/
  toFun : Fin (len + 1) → V
  /-- Injectivity of the vertex sequence. -/
  injective' : Function.Injective toFun
  /-- Consecutive vertices are joined by a directed arc in `D`. -/
  adj' : ∀ i : Fin len, D.Adj (toFun i.castSucc) (toFun i.succ)

/-- Starting vertex of a parameterized dipath `p`. -/
def ParamDipath.startVertex (p : ParamDipath D) : V := p.toFun 0

/-- Ending vertex of a parameterized dipath `p`. -/
def ParamDipath.endVertex (p : ParamDipath D) : V := p.toFun (Fin.last p.len)

/-- The image subdigraph of a parameterized dipath `p`. -/
def ParamDipath.toSubgraph (p : ParamDipath D) : D.Subgraph where
  verts := range p.toFun
  arcs := {q | ∃ i : Fin p.len, p.toFun i.castSucc = q.1 ∧ p.toFun i.succ = q.2}
  adj_sub := by rintro u v ⟨i, rfl, rfl⟩; exact p.adj' i
  head_vert := by rintro u v ⟨i, rfl, rfl⟩; exact ⟨i.castSucc, rfl⟩
  tail_vert := by rintro u v ⟨i, rfl, rfl⟩; exact ⟨i.succ, rfl⟩

@[simp] theorem ParamDipath.toSubgraph_verts (p : ParamDipath D) :
    p.toSubgraph.verts = range p.toFun := rfl
@[simp] theorem ParamDipath.toSubgraph_adj (p : ParamDipath D) (u v : V) :
    p.toSubgraph.Adj u v ↔ ∃ i : Fin p.len, p.toFun i.castSucc = u ∧ p.toFun i.succ = v := .rfl

/-- Reverse a parameterized dipath in `D` into a parameterized dipath in `D.reverse`. -/
def ParamDipath.reverse (p : ParamDipath D) : ParamDipath D.reverse where
  len := p.len
  toFun i := p.toFun i.rev
  injective' := p.injective'.comp Fin.rev_injective
  adj' i := by rw [Fin.rev_castSucc, Fin.rev_succ]; exact p.adj' i.rev

@[simp] theorem ParamDipath.reverse_toSubgraph (p : ParamDipath D) :
    p.reverse.toSubgraph = p.toSubgraph.reverse := by
  ext u v
  · simp only [ParamDipath.toSubgraph_verts, Subgraph.reverse_verts, ParamDipath.reverse,
      Set.mem_range]
    exact (Fin.rev_surjective.exists (p := fun y ↦ p.toFun y = u)).symm
  · simp only [ParamDipath.toSubgraph_adj, Subgraph.reverse_adj, ParamDipath.reverse]
    exact ⟨by rintro ⟨i, hi, hj⟩; exact ⟨i.rev, by simpa [Fin.rev_succ] using hj,
        by simpa [Fin.rev_castSucc] using hi⟩,
      by rintro ⟨i, hi, hj⟩; exact ⟨i.rev, by simpa [Fin.rev_castSucc] using hj,
        by simpa [Fin.rev_succ] using hi⟩⟩

/-- A subdigraph `P` is a directed path (dipath) if it is the image of a `ParamDipath`. -/
def Subgraph.IsDipath (P : D.Subgraph) : Prop := ∃ p : ParamDipath D, p.toSubgraph = P

/-- Definitional unfolding of `Digraph.Subgraph.IsDipath`. -/
lemma Subgraph.isDipath_def (P : D.Subgraph) :
    P.IsDipath ↔ ∃ p : ParamDipath D, p.toSubgraph = P := .rfl

theorem Subgraph.IsDipath.verts_finite {P : D.Subgraph} (hP : P.IsDipath) : P.verts.Finite := by
  rcases hP with ⟨p, rfl⟩; exact Set.finite_range p.toFun

/-- A subdigraph `P` is an `A`--`B` dipath if it is a dipath starting in `A`, ending in `B`, and
having no internal vertex in `A ∪ B`. -/
def Subgraph.IsABDipath (P : D.Subgraph) (A B : Set V) : Prop :=
  ∃ p : ParamDipath D, p.toSubgraph = P ∧ p.startVertex ∈ A ∧ p.endVertex ∈ B ∧
    ∀ i : Fin (p.len + 1), i ≠ 0 → i ≠ Fin.last p.len → p.toFun i ∉ A ∧ p.toFun i ∉ B

/-- Definitional unfolding of `Digraph.Subgraph.IsABDipath`. -/
lemma Subgraph.isABDipath_def (P : D.Subgraph) (A B : Set V) :
    P.IsABDipath A B ↔
      ∃ p : ParamDipath D, p.toSubgraph = P ∧ p.startVertex ∈ A ∧ p.endVertex ∈ B ∧
        ∀ i : Fin (p.len + 1), i ≠ 0 → i ≠ Fin.last p.len → p.toFun i ∉ A ∧ p.toFun i ∉ B := .rfl

theorem Subgraph.IsABDipath.isDipath {P : D.Subgraph} {A B : Set V} (hP : P.IsABDipath A B) :
    P.IsDipath := let ⟨p, hp, _⟩ := hP; ⟨p, hp⟩

theorem Subgraph.IsABDipath.reverse {P : D.Subgraph} {A B : Set V} (hP : P.IsABDipath A B) :
    P.reverse.IsABDipath B A := by
  rcases hP with ⟨p, rfl, ha, hb, hint⟩
  refine ⟨p.reverse, p.reverse_toSubgraph, ?_, ?_, fun i hi0 hil ↦ ?_⟩
  · change p.toFun (Fin.rev 0) ∈ B; rw [Fin.rev_zero]; exact hb
  · change p.toFun (Fin.rev (Fin.last p.len)) ∈ A; rw [Fin.rev_last]; exact ha
  · have h0 : i.rev ≠ 0 := fun h ↦ hil (Fin.rev_injective (h.trans (Fin.rev_last p.len).symm))
    have hl : i.rev ≠ Fin.last p.len :=
      fun h ↦ hi0 (Fin.rev_injective (h.trans (Fin.rev_zero p.len).symm))
    exact (hint i.rev h0 hl).symm

/-- A set `S : Set V` separates `A` from `B` in `D` if every `A`--`B` dipath meets `S`. -/
def SeparatesVertices (D : Digraph V) (A B S : Set V) : Prop :=
  ∀ P : D.Subgraph, P.IsABDipath A B → (P.verts ∩ S).Nonempty

/-- Definitional unfolding of `Digraph.SeparatesVertices`. -/
lemma separatesVertices_def (D : Digraph V) (A B S : Set V) :
    SeparatesVertices D A B S ↔
      ∀ P : D.Subgraph, P.IsABDipath A B → (P.verts ∩ S).Nonempty := .rfl

private lemma arrowWalk_length_vertices {V' : Type*} {Q' : V' → V' → Type*} {a b : V'}
    (w : TauCeti.ArrowWalk Q' a b) : w.vertices.length = w.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
    List.length_map, TauCeti.ArrowWalk.length_arrows]

private def arrowWalkToParamDipath {a b : V} (w : TauCeti.ArrowWalk D.AdjHom a b)
    (hw : w.IsPath) : ParamDipath D where
  len := w.length
  toFun i := w.vertices[i.val]'(by rw [arrowWalk_length_vertices]; exact i.isLt)
  injective' i j hij := by
    rw [TauCeti.ArrowWalk.isPath_def] at hw
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw).mp hij)
  adj' i := by
    have hch := List.isChain_iff_getElem.mp (@Quiver.Path.isChain_vertices V ⟨D.AdjHom⟩ _ _ w)
    have hi : i.val + 1 < w.vertices.length := by
      rw [arrowWalk_length_vertices]; exact Nat.succ_lt_succ i.isLt
    exact (hch i.val hi).some.down

private lemma arrowWalkToParamDipath_verts {a b : V} (w : TauCeti.ArrowWalk D.AdjHom a b)
    (hw : w.IsPath) :
    (arrowWalkToParamDipath w hw).toSubgraph.verts = {x | x ∈ w.vertices} := by
  ext x
  simp only [ParamDipath.toSubgraph_verts, Set.mem_range, mem_ofPred_eq, arrowWalkToParamDipath]
  refine ⟨by rintro ⟨i, rfl⟩; exact List.getElem_mem _, fun hx ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨⟨k, by rwa [arrowWalk_length_vertices] at hk⟩, rfl⟩

private lemma arrowWalkToParamDipath_start {a b : V} (w : TauCeti.ArrowWalk D.AdjHom a b)
    (hw : w.IsPath) : (arrowWalkToParamDipath w hw).startVertex = a := by
  have hhead := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ a b w
  have hne : w.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ a b w
  rw [List.head?_eq_some_head hne, Option.some_inj, List.head_eq_getElem] at hhead
  exact hhead

private lemma arrowWalkToParamDipath_end {a b : V} (w : TauCeti.ArrowWalk D.AdjHom a b)
    (hw : w.IsPath) : (arrowWalkToParamDipath w hw).endVertex = b := by
  have hne : w.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ a b w
  have hlast := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans w.vertices_getLast?)
  rw [List.getLast_eq_getElem] at hlast
  have hlen : w.vertices.length - 1 = w.length := by rw [arrowWalk_length_vertices]; omega
  simp only [ParamDipath.endVertex, arrowWalkToParamDipath, Fin.val_last, ← hlen]
  exact hlast

private lemma exists_arrowWalk_of_paramDipath (p : ParamDipath D) :
    ∃ w : TauCeti.ArrowWalk D.AdjHom p.startVertex p.endVertex,
      {x | x ∈ w.vertices} = p.toSubgraph.verts := by
  let l : List V := List.ofFn p.toFun
  have hl_ne : l ≠ [] := by simp [l]
  have hhead : l.head? = some p.startVertex := by
    rw [List.head?_eq_some_head hl_ne, List.head_eq_getElem]; simp [l, ParamDipath.startVertex]
  have hlast : l.getLast? = some p.endVertex := by
    rw [List.getLast?_eq_some_getLast hl_ne, List.getLast_eq_getElem]
    simp only [l, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]; rfl
  have hchain : l.IsChain fun u v ↦ Nonempty (D.AdjHom u v) := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [l, List.length_ofFn, List.getElem_ofFn] at hi ⊢
    exact ⟨⟨p.adj' ⟨i, Nat.lt_of_succ_lt_succ hi⟩⟩⟩
  obtain ⟨w, hw⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain hhead hlast
  refine ⟨w, ?_⟩
  ext x
  simp only [mem_ofPred_eq, hw, l, List.mem_ofFn, ParamDipath.toSubgraph_verts, Set.mem_range]

/-- `S` separates `A` from `B` in `D` if and only if no vertex of `B` is reachable from `A`
avoiding `S`. -/
theorem separatesVertices_iff_not_reachableAvoiding (D : Digraph V) (A B S : Set V) :
    SeparatesVertices D A B S ↔ ∀ a ∈ A, ∀ b ∈ B, ¬TauCeti.ReachableAvoiding D.AdjHom S a b := by
  refine ⟨fun hsep a ha b hb hreach ↦ ?_, fun hnot P hP ↦ ?_⟩
  · rw [TauCeti.reachableAvoiding_def] at hreach
    rcases hreach with ⟨w, hwS⟩
    obtain ⟨a', ha', b', hb', q, hq, hqsub, -, hint⟩ :=
      TauCeti.ArrowWalk.exists_isPath_interior_notMem w ha hb
    let p := arrowWalkToParamDipath q hq
    have hpAB : p.toSubgraph.IsABDipath A B := by
      refine ⟨p, rfl, by rw [arrowWalkToParamDipath_start]; exact ha',
        by rw [arrowWalkToParamDipath_end]; exact hb', fun i hi0 hil ↦ ?_⟩
      have hmem : p.toFun i ∈ q.vertices := by
        have : p.toFun i ∈ p.toSubgraph.verts := ⟨i, rfl⟩
        rwa [arrowWalkToParamDipath_verts] at this
      exact hint (p.toFun i) hmem
        (fun h ↦ hi0 (p.injective' (h.trans (arrowWalkToParamDipath_start q hq).symm)))
        (fun h ↦ hil (p.injective' (h.trans (arrowWalkToParamDipath_end q hq).symm)))
    obtain ⟨v, hvP, hvS⟩ := hsep p.toSubgraph hpAB
    rw [arrowWalkToParamDipath_verts] at hvP
    exact hwS v (hqsub hvP) hvS
  · rcases hP with ⟨p, rfl, ha, hb, _⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
    obtain ⟨w, hwv⟩ := exists_arrowWalk_of_paramDipath p
    apply hnot p.startVertex ha p.endVertex hb
    rw [TauCeti.reachableAvoiding_def]
    exact ⟨w, fun z hz hzS ↦ Set.disjoint_left.mp hempty (hwv ▸ hz) hzS⟩

/-- An infinite `v`--`X` fan in `D` is an infinite set of `{v}`--`X` dipaths pairwise intersecting
only at `v`. -/
def IsInfiniteFan (D : Digraph V) (v : V) (X : Set V) (ℱ : Set D.Subgraph) : Prop :=
  ℱ.Infinite ∧ (∀ P ∈ ℱ, P.IsABDipath {v} X) ∧
    ℱ.Pairwise fun P Q ↦ P.verts ∩ Q.verts = {v}

/-- Definitional unfolding of `Digraph.IsInfiniteFan`. -/
lemma isInfiniteFan_def (D : Digraph V) (v : V) (X : Set V) (ℱ : Set D.Subgraph) :
    IsInfiniteFan D v X ℱ ↔ ℱ.Infinite ∧ (∀ P ∈ ℱ, P.IsABDipath {v} X) ∧
      ℱ.Pairwise fun P Q ↦ P.verts ∩ Q.verts = {v} := .rfl

private lemma exists_arrowWalk_map {V₁ V₂ : Type*} {Q₁ : V₁ → V₁ → Type*} {Q₂ : V₂ → V₂ → Type*}
    (φ : V₁ → V₂) (hφ : ∀ ⦃u v⦄, Nonempty (Q₁ u v) → Nonempty (Q₂ (φ u) (φ v)))
    {a b : V₁} (w : TauCeti.ArrowWalk Q₁ a b) :
    ∃ w' : TauCeti.ArrowWalk Q₂ (φ a) (φ b), w'.vertices = w.vertices.map φ := by
  have hchain : (w.vertices.map φ).IsChain fun u v ↦ Nonempty (Q₂ u v) := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [List.length_map, List.getElem_map] at hi ⊢
    exact hφ ((List.isChain_iff_getElem.mp (@Quiver.Path.isChain_vertices V₁ ⟨Q₁⟩ _ _ w)) i hi)
  refine TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain ?_ ?_
  · rw [List.head?_map, @Quiver.Path.vertices_head? V₁ ⟨Q₁⟩ a b w]; rfl
  · rw [List.getLast?_map, w.vertices_getLast?]; rfl

/-- **Infinite Set-to-Set Menger Theorem**: on an arbitrary (possibly infinite) digraph `D`, there
exist `k` pairwise vertex-disjoint `A`--`B` dipaths if and only if every `A`--`B` vertex separator
has extended cardinality at least `k`. -/
theorem exists_disjoint_abDipaths_iff_forall_le_encard_separator (D : Digraph V) (A B : Set V)
    (k : ℕ) :
    (∃ P : Fin k → D.Subgraph,
      (∀ i, (P i).IsABDipath A B) ∧ Pairwise fun i j ↦ (P i).VertexDisjoint (P j)) ↔
    ∀ S : Set V, SeparatesVertices D A B S → (k : ℕ∞) ≤ S.encard := by
  classical
  refine ⟨fun ⟨P, hP, hdisj⟩ S hsep ↦ ?_, fun hmin ↦ ?_⟩
  · choose s hsP hsS using fun i ↦ hsep (P i) (hP i)
    have hinj : InjOn s Set.univ := fun i _ j _ hij ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hsP i) (hij ▸ hsP j)
    simpa using Set.encard_le_encard_of_injOn (fun i _ ↦ hsS i) hinj
  · by_contra hno
    let DF (F : Finset V) : Digraph F := (D.induceSubgraph (F : Set V)).coe
    have hfin_sep : ∀ F : Finset V, ∃ SF : Finset F, #SF < k ∧
        ∀ a ∈ ({x : F | x.val ∈ A} : Finset F), ∀ b ∈ ({x : F | x.val ∈ B} : Finset F),
          ¬TauCeti.ReachableAvoiding (DF F).AdjHom (SF : Set F) a b := by
      intro F
      by_contra hnone; push Not at hnone
      obtain ⟨a, b, P', ha', hb', hP', hint', hdisj'⟩ :=
        (TauCeti.forall_exists_reachableAvoiding_iff_exists_paths
          (Q := (DF F).AdjHom) ({x : F | x.val ∈ A} : Finset F)
          ({x : F | x.val ∈ B} : Finset F) k).mp hnone
      apply hno
      have hlift : ∀ i : Fin k, ∃ w : TauCeti.ArrowWalk D.AdjHom (a i).val (b i).val,
          w.vertices = (P' i).vertices.map Subtype.val :=
        fun i ↦ exists_arrowWalk_map Subtype.val (fun _ _ ⟨f⟩ ↦ ⟨⟨f.down.2.2⟩⟩) (P' i)
      choose liftWalk hlift_verts using hlift
      have hlift_path : ∀ i, (liftWalk i).IsPath := fun i ↦ by
        rw [TauCeti.ArrowWalk.isPath_def, hlift_verts]
        exact List.Nodup.map Subtype.val_injective ((TauCeti.ArrowWalk.isPath_def _).mp (hP' i))
      refine ⟨fun i ↦ (arrowWalkToParamDipath (liftWalk i) (hlift_path i)).toSubgraph,
        fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine ⟨arrowWalkToParamDipath (liftWalk i) (hlift_path i), rfl,
          by rw [arrowWalkToParamDipath_start]; exact (Finset.mem_filter.mp (ha' i)).2,
          by rw [arrowWalkToParamDipath_end]; exact (Finset.mem_filter.mp (hb' i)).2,
          fun m hm0 hml ↦ ?_⟩
        have hmem : (arrowWalkToParamDipath (liftWalk i) (hlift_path i)).toFun m ∈
            (liftWalk i).vertices := by
          have : (arrowWalkToParamDipath (liftWalk i) (hlift_path i)).toFun m ∈
              (arrowWalkToParamDipath (liftWalk i) (hlift_path i)).toSubgraph.verts := ⟨m, rfl⟩
          rwa [arrowWalkToParamDipath_verts] at this
        rw [hlift_verts, List.mem_map] at hmem
        rcases hmem with ⟨z, hzP, hzeq⟩
        have hz_out := hint' i z hzP
          (fun h ↦ hm0 ((arrowWalkToParamDipath (liftWalk i) (hlift_path i)).injective'
            (hzeq.symm.trans ((congrArg Subtype.val h).trans
              (arrowWalkToParamDipath_start (liftWalk i) (hlift_path i)).symm))))
          (fun h ↦ hml ((arrowWalkToParamDipath (liftWalk i) (hlift_path i)).injective'
            (hzeq.symm.trans ((congrArg Subtype.val h).trans
              (arrowWalkToParamDipath_end (liftWalk i) (hlift_path i)).symm))))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz_out
        simpa [hzeq] using hz_out
      · dsimp only
        rw [Subgraph.vertexDisjoint_def, arrowWalkToParamDipath_verts,
          arrowWalkToParamDipath_verts, hlift_verts, hlift_verts, Set.disjoint_left]
        intro v hvi hvj
        simp only [mem_ofPred_eq, List.mem_map] at hvi hvj
        rcases hvi with ⟨z₁, hz₁, rfl⟩; rcases hvj with ⟨z₂, hz₂, hzeq⟩
        exact List.disjoint_left.mp (hdisj' hij) hz₁ ((Subtype.ext hzeq) ▸ hz₂)
    let K_lt : Set (V → Bool) :=
      (⋃ (T : Finset V) (_ : #T = k), {χ : V → Bool | ∀ v ∈ T, χ v = true})ᶜ
    have hK_closed : IsClosed K_lt := by
      have hopen :
          IsOpen (⋃ (T : Finset V) (_ : #T = k), {χ : V → Bool | ∀ v ∈ T, χ v = true}) := by
        refine isOpen_iUnion fun T ↦ isOpen_iUnion fun _ ↦ ?_
        have hfin : IsOpen (⋂ v ∈ T, {χ : V → Bool | χ v = true}) :=
          T.finite_toSet.isOpen_biInter fun v _ ↦ by
            have h1 : IsOpen ((fun p : V → Bool ↦ p v) ⁻¹' ({true} : Set Bool)) :=
              (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply v)
            exact h1
        convert hfin using 1; ext χ; simp
      exact hopen.isClosed_compl
    let E_F (F : Finset V) : Set (V → Bool) :=
      {χ : V → Bool | ∀ (a b : F), a.val ∈ A → b.val ∈ B →
        ¬TauCeti.ReachableAvoiding (DF F).AdjHom {x : F | χ x.val = true} a b}
    have hE_closed : ∀ F : Finset V, IsClosed (E_F F) := fun F ↦
      (isClosed_discrete {ψ : F → Bool | ∀ (a b : F), a.val ∈ A → b.val ∈ B →
        ¬TauCeti.ReachableAvoiding (DF F).AdjHom {x : F | ψ x = true} a b}).preimage
        (continuous_pi fun x ↦ continuous_apply x.val)
    let C (F : Finset V) : Set (V → Bool) := K_lt ∩ E_F F
    have hne_inter : (Set.univ ∩ ⋂ F : Finset V, C F).Nonempty := by
      refine isCompact_univ.inter_iInter_nonempty C (fun F ↦ hK_closed.inter (hE_closed F))
        fun ℱ ↦ ?_
      let F₀ : Finset V := ℱ.biUnion id
      obtain ⟨SF, hSF_lt, hSF_sep⟩ := hfin_sep F₀
      let χ : V → Bool := fun v ↦ if hv : v ∈ F₀ then decide (⟨v, hv⟩ ∈ SF) else false
      refine ⟨χ, trivial, mem_iInter₂.mpr fun F hF ↦ ⟨?_, ?_⟩⟩
      · simp only [K_lt, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
        intro T hT hallT
        have hsub : T ⊆ SF.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro v hvT; have hχv := hallT v hvT; simp only [χ] at hχv
          split_ifs at hχv with hvF
          exact Finset.mem_map.mpr ⟨⟨v, hvF⟩, decide_eq_true_eq.mp hχv, rfl⟩
        have hcard := Finset.card_le_card hsub; rw [Finset.card_map, hT] at hcard; omega
      · intro a b ha hb hreach
        have hsubF : F ⊆ F₀ := Finset.subset_biUnion_of_mem id hF
        apply hSF_sep ⟨a.val, hsubF a.property⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          ⟨b.val, hsubF b.property⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        rw [TauCeti.reachableAvoiding_def] at hreach ⊢
        rcases hreach with ⟨w, hw⟩
        have hmap_adj : ∀ ⦃u v : F⦄, Nonempty ((DF F).AdjHom u v) →
            Nonempty ((DF F₀).AdjHom ⟨u.val, hsubF u.property⟩ ⟨v.val, hsubF v.property⟩) :=
          fun u v ⟨f⟩ ↦ ⟨⟨hsubF u.property, hsubF v.property, f.down.2.2⟩⟩
        obtain ⟨w', hw'⟩ := exists_arrowWalk_map
          (fun x : F ↦ (⟨x.val, hsubF x.property⟩ : F₀)) hmap_adj w
        refine ⟨w', fun z hz hzSF ↦ ?_⟩
        rw [hw', List.mem_map] at hz; rcases hz with ⟨z', hz', rfl⟩
        apply hw z' hz'
        simp only [mem_ofPred_eq, χ, hsubF z'.property, ↓reduceDIte, decide_eq_true_eq]; exact hzSF
    rcases hne_inter with ⟨χ, -, hχ⟩
    let S : Set V := {v | χ v = true}
    have hS_sep : SeparatesVertices D A B S := by
      rw [separatesVertices_iff_not_reachableAvoiding]
      intro a ha b hb hreach
      rw [TauCeti.reachableAvoiding_def] at hreach
      rcases hreach with ⟨w, hw⟩
      let F : Finset V := w.vertices.toFinset
      have haF : a ∈ F := List.mem_toFinset.mpr (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ w)
      have hbF : b ∈ F := List.mem_toFinset.mpr (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ w)
      let l : List F := w.vertices.pmap (fun z hz ↦ ⟨z, List.mem_toFinset.mpr hz⟩) fun _ h ↦ h
      have hhead : l.head? = some ⟨a, haF⟩ := by
        have hne : w.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ _ _ w
        rw [List.head?_eq_some_head (by simp [l, hne])]; congr 1; ext
        have hhd := Option.some.inj ((List.head?_eq_some_head hne).symm.trans
          (@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ _ _ w))
        simp [l, hhd]
      have hlast : l.getLast? = some ⟨b, hbF⟩ := by
        have hl_ne : l ≠ [] := by simp [l, @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ _ _ w]
        rw [List.getLast?_eq_some_getLast hl_ne]; congr 1; ext
        have hgl := Option.some.inj ((List.getLast?_eq_some_getLast
          (@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ _ _ w)).symm.trans w.vertices_getLast?)
        simp [l, hgl]
      have hchain : l.IsChain fun u v : F ↦ Nonempty ((DF F).AdjHom u v) := by
        rw [List.isChain_iff_getElem]; intro i hi
        have hch := List.isChain_iff_getElem.mp (@Quiver.Path.isChain_vertices V ⟨D.AdjHom⟩ _ _ w)
        simp only [l, List.length_pmap] at hi; simp only [l, List.getElem_pmap]
        exact ⟨⟨⟨List.mem_toFinset.mpr (List.getElem_mem _),
          List.mem_toFinset.mpr (List.getElem_mem _), (hch i hi).some.down⟩⟩⟩
      obtain ⟨w', hw'⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain hhead hlast
      apply (mem_iInter.mp hχ F).2 ⟨a, haF⟩ ⟨b, hbF⟩ ha hb
      rw [TauCeti.reachableAvoiding_def]
      refine ⟨w', fun z hz hzχ ↦ hw z.val ?_ hzχ⟩
      rw [hw', List.mem_pmap] at hz; rcases hz with ⟨u, hu, rfl⟩; exact hu
    obtain ⟨T, hTS, hTk⟩ := Set.exists_subset_encard_eq (hmin S hS_sep)
    have hT_fin : T.Finite := Set.encard_lt_top_iff.mp (hTk ▸ ENat.natCast_lt_top k)
    obtain ⟨Tf, rfl⟩ := hT_fin.exists_finset_coe
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hTk
    have hK_mem := (mem_iInter.mp hχ ∅).1
    simp only [K_lt, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hK_mem
    exact hK_mem Tf hTk fun v hvT ↦ hTS hvT

/-- Countably infinite `A`--`B` dipath packings are equivalent to arbitrarily large finite packings.
-/
theorem exists_infinite_disjoint_abDipaths_iff (D : Digraph V) (A B : Set V) :
    (∃ P : ℕ → D.Subgraph,
      (∀ n, (P n).IsABDipath A B) ∧ Pairwise fun i j ↦ (P i).VertexDisjoint (P j)) ↔
    (∀ k : ℕ, ∃ P : Fin k → D.Subgraph,
      (∀ i, (P i).IsABDipath A B) ∧ Pairwise fun i j ↦ (P i).VertexDisjoint (P j)) := by
  refine ⟨fun ⟨P, hP, hdisj⟩ k ↦ ⟨fun i ↦ P i.val, fun i ↦ hP i.val,
    fun i j hij ↦ hdisj (Fin.val_ne_of_ne hij)⟩, fun hfin ↦ ?_⟩
  refine exists_infinite_pairwise_of_step (fun P : D.Subgraph ↦ P.IsABDipath A B)
    Subgraph.VertexDisjoint (fun _ _ h ↦ h.symm) fun m g hg _ ↦ ?_
  let S : Set V := ⋃ i : Fin m, (g i).verts
  have hS_fin : S.Finite := Set.finite_iUnion fun i ↦ (hg i).isDipath.verts_finite
  obtain ⟨S_fin, hS_eq⟩ := hS_fin.exists_finset_coe
  have hnot_sep : ¬SeparatesVertices D A B S := by
    intro hsep
    have hle := (exists_disjoint_abDipaths_iff_forall_le_encard_separator D A B
      (#S_fin + 1)).mp (hfin _) S hsep
    rw [← hS_eq, Set.encard_coe_eq_coe_finsetCard] at hle
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp hle)
  rw [separatesVertices_def] at hnot_sep; push Not at hnot_sep
  rcases hnot_sep with ⟨P, hP, hempty⟩
  rw [← Set.disjoint_iff_inter_eq_empty] at hempty
  refine ⟨P, hP, fun i ↦ ?_⟩
  rw [Subgraph.vertexDisjoint_def]
  exact Set.disjoint_left.mpr fun v hvi hvP ↦
    Set.disjoint_left.mp hempty hvP (Set.mem_iUnion.mpr ⟨i, hvi⟩)

/-- Finite-separator characterization of infinite `v`--`X` fans. -/
theorem exists_infiniteFan_iff (D : Digraph V) (v : V) (X : Set V) :
    (∃ ℱ : Set D.Subgraph, IsInfiniteFan D v X ℱ) ↔
      ∀ S : Set V, S.Finite → v ∉ S → ∃ y ∈ X \ {v}, TauCeti.ReachableAvoiding D.AdjHom S v y := by
  classical
  refine ⟨fun ⟨ℱ, hℱ_inf, hℱ_ab, hℱ_pair⟩ S hS_fin hvS ↦ ?_, fun hreach ↦ ?_⟩
  · let triv : D.Subgraph := ⟨{v}, ∅, False.elim, False.elim, False.elim⟩
    have hpos_inf : (ℱ \ {triv}).Infinite := hℱ_inf.sdiff (Set.finite_singleton triv)
    have hpos_of_mem : ∀ P ∈ ℱ \ {triv}, ∃ p : ParamDipath D,
        p.toSubgraph = P ∧ p.startVertex = v ∧ p.endVertex ∈ X \ {v} := by
      intro P hP
      rcases hℱ_ab P hP.1 with ⟨p, rfl, hp0, hpl, _⟩
      have hp0_eq : p.startVertex = v := Set.mem_singleton_iff.mp hp0
      have hlen_pos : 1 ≤ p.len := by
        by_contra h0; have hlen0 : p.len = 0 := by omega
        apply hP.2; ext u w
        · simp only [triv, ParamDipath.toSubgraph_verts, mem_singleton_iff, Set.mem_range]
          refine ⟨?_, by rintro rfl; exact ⟨0, hp0_eq⟩⟩
          rintro ⟨i, rfl⟩; have : i = 0 := Fin.ext (by omega); subst this; exact hp0_eq
        · simp only [ParamDipath.toSubgraph_adj]
          change _ ↔ False
          simp only [iff_false, not_exists]
          intro i _; exact absurd i.isLt (by omega)
      refine ⟨p, rfl, hp0_eq, hpl, fun h ↦ ?_⟩
      have hidx := congrArg Fin.val (p.injective' (h.trans hp0_eq.symm))
      dsimp [Fin.last] at hidx; omega
    let bad : Set D.Subgraph := {P ∈ ℱ \ {triv} | ∃ s ∈ S, s ∈ P.verts \ {v}}
    have hbad_fin : bad.Finite := by
      let hit : S → Set D.Subgraph := fun s ↦ {P ∈ ℱ \ {triv} | s.val ∈ P.verts \ {v}}
      have hsub : bad ⊆ ⋃ s : S, hit s := by
        rintro P ⟨hP, s, hsS, hsP⟩; exact Set.mem_iUnion.mpr ⟨⟨s, hsS⟩, hP, hsP⟩
      have hsubsing : ∀ s : S, (hit s).Subsingleton := by
        rintro s P ⟨hP, hsP⟩ Q ⟨hQ, hsQ⟩
        by_contra hne
        have hPQ : P.verts ∩ Q.verts = {v} := hℱ_pair hP.1 hQ.1 hne
        have hs_in : s.val ∈ ({v} : Set V) := by rw [← hPQ]; exact ⟨hsP.1, hsQ.1⟩
        exact hsP.2 hs_in
      let _ : Finite S := hS_fin
      exact (Set.finite_iUnion fun s ↦ (hsubsing s).finite).subset hsub
    obtain ⟨P, hP_not⟩ := (hpos_inf.sdiff hbad_fin).nonempty
    obtain ⟨p, rfl, hp0_eq, hpl_ne⟩ := hpos_of_mem P hP_not.1
    refine ⟨p.endVertex, hpl_ne, ?_⟩
    rw [TauCeti.reachableAvoiding_def]
    obtain ⟨w, hwv⟩ := exists_arrowWalk_of_paramDipath p
    subst hp0_eq
    refine ⟨w, fun z hz hzS ↦ ?_⟩
    by_cases hzv : z = p.startVertex
    · exact hvS (hzv ▸ hzS)
    · exact hP_not.2 ⟨hP_not.1, z, hzS, hwv ▸ hz, hzv⟩
  · let IsFanMember (P : D.Subgraph) : Prop :=
      P.IsABDipath {v} X ∧ ∃ y ∈ X \ {v}, y ∈ P.verts
    have hstep : ∀ (m : ℕ) (g : Fin m → D.Subgraph),
        (∀ i, IsFanMember (g i)) → Pairwise (fun i j ↦ (g i).verts ∩ (g j).verts = {v}) →
        ∃ P, IsFanMember P ∧ ∀ i, (g i).verts ∩ P.verts = {v} := by
      intro m g hg _
      let S : Set V := ⋃ i : Fin m, ((g i).verts \ {v})
      have hS_fin : S.Finite := Set.finite_iUnion fun i ↦ (hg i).1.isDipath.verts_finite.sdiff
      have hvS : v ∉ S := by
        simp only [S, mem_iUnion, Set.mem_sdiff, mem_singleton_iff, not_exists]
        intro i hi; exact hi.2 trivial
      obtain ⟨y, hyX, hr⟩ := hreach S hS_fin hvS
      rw [TauCeti.reachableAvoiding_def] at hr
      rcases hr with ⟨w, hwS⟩
      obtain ⟨a', ha', b', hb', q, hq, hqsub, -, hint⟩ :=
        TauCeti.ArrowWalk.exists_isPath_interior_notMem w (mem_singleton v) hyX
      have ha'_eq : a' = v := mem_singleton_iff.mp ha'
      subst ha'_eq
      let p := arrowWalkToParamDipath q hq
      have hp_verts : p.toSubgraph.verts = {z | z ∈ q.vertices} :=
        arrowWalkToParamDipath_verts q hq
      have hp_start : p.startVertex = a' := arrowWalkToParamDipath_start q hq
      have hp_end : p.endVertex = b' := arrowWalkToParamDipath_end q hq
      refine ⟨p.toSubgraph, ?_, fun i ↦ ?_⟩
      · refine ⟨⟨p, rfl, hp_start, hp_end.symm ▸ hb'.1, fun k hk0 hkl ↦ ?_⟩,
          b', hb', ⟨Fin.last p.len, hp_end⟩⟩
        have hmem : p.toFun k ∈ q.vertices := by
          have : p.toFun k ∈ p.toSubgraph.verts := ⟨k, rfl⟩; rwa [hp_verts] at this
        have hne1 : p.toFun k ≠ a' := fun h ↦ hk0 (p.injective' (h.trans hp_start.symm))
        have hint' := hint (p.toFun k) hmem hne1 (fun h ↦ hkl (p.injective' (h.trans hp_end.symm)))
        exact ⟨hint'.1, fun hxB ↦ hint'.2 ⟨hxB, hne1⟩⟩
      · ext z; simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hzg, hzp⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_contra hzne
          have hzp' : z ∈ q.vertices := by rwa [hp_verts] at hzp
          exact hwS z (hqsub hzp') (mem_iUnion.mpr ⟨i, hzg, hzne⟩)
        · subst h
          rcases (hg i).1 with ⟨pi, hpi, hpi0, _⟩
          exact ⟨by rw [← hpi]; exact ⟨0, Set.mem_singleton_iff.mp hpi0⟩, ⟨0, hp_start⟩⟩
    obtain ⟨f, hf_mem, hf_pair⟩ := exists_infinite_pairwise_of_step (α := D.Subgraph)
      IsFanMember (fun P Q ↦ P.verts ∩ Q.verts = {v}) (fun _ _ h ↦ by rwa [Set.inter_comm]) hstep
    have hf_inj : Function.Injective f := by
      intro i j hij; by_contra hne
      obtain ⟨y, hyX, hyP⟩ := (hf_mem i).2
      have hpair := hf_pair hne; dsimp only at hpair
      exact hyX.2 (hpair ▸ ⟨hyP, hij ▸ hyP⟩)
    refine ⟨range f, Set.infinite_range_of_injective hf_inj,
      by rintro _ ⟨n, rfl⟩; exact (hf_mem n).1,
      by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hf_pair fun hij ↦ hne (congrArg f hij)⟩

end DipathsAndInfiniteMenger

/-! ### 4. Zuther Ends, Dominance Partial Order, and End Degrees -/

section ZutherEnds
variable {V : Type*} {D : Digraph V}

/-- Subdigraphs that are either a ray or an anti-ray in `D`. -/
abbrev RayOrAntiRay (D : Digraph V) := {H : D.Subgraph // H.IsRay ∨ H.IsAntiRay}

/-- Zuther dominance `Q ≤ R`: there exist infinitely many pairwise vertex-disjoint
`V(Q)`--`V(R)` dipaths in `D`. -/
def RayDominates (D : Digraph V) (Q R : D.Subgraph) : Prop :=
  ∃ P : ℕ → D.Subgraph,
    (∀ n, (P n).IsABDipath Q.verts R.verts) ∧ Pairwise fun i j ↦ (P i).VertexDisjoint (P j)

/-- Definitional unfolding of `Digraph.RayDominates`. -/
lemma rayDominates_def (D : Digraph V) (Q R : D.Subgraph) :
    RayDominates D Q R ↔
      ∃ P : ℕ → D.Subgraph,
        (∀ n, (P n).IsABDipath Q.verts R.verts) ∧ Pairwise fun i j ↦ (P i).VertexDisjoint (P j) :=
  .rfl

theorem rayDominates_iff_forall_fin (D : Digraph V) (Q R : D.Subgraph) :
    RayDominates D Q R ↔ ∀ k : ℕ, ∃ P : Fin k → D.Subgraph,
      (∀ i, (P i).IsABDipath Q.verts R.verts) ∧ Pairwise fun i j ↦ (P i).VertexDisjoint (P j) :=
  exists_infinite_disjoint_abDipaths_iff D Q.verts R.verts

theorem rayDominates_iff_not_finite_separator (D : Digraph V) (Q R : D.Subgraph) :
    RayDominates D Q R ↔ ∀ S : Set V, S.Finite → ¬SeparatesVertices D Q.verts R.verts S := by
  rw [rayDominates_iff_forall_fin]
  refine ⟨fun hfin S hS hsep ↦ ?_, fun hnot k ↦ ?_⟩
  · obtain ⟨Sf, rfl⟩ := hS.exists_finset_coe
    have hle := (exists_disjoint_abDipaths_iff_forall_le_encard_separator D Q.verts R.verts
      (#Sf + 1)).mp (hfin _) Sf hsep
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp hle)
  · rw [exists_disjoint_abDipaths_iff_forall_le_encard_separator]
    intro S hsep; by_contra hlt
    exact hnot S (Set.encard_lt_top_iff.mp (lt_of_lt_of_le (not_le.mp hlt) le_top)) hsep

theorem rayDominates_iff_forall_finite_reachableAvoiding (D : Digraph V) (Q R : D.Subgraph) :
    RayDominates D Q R ↔ ∀ S : Set V, S.Finite →
      ∃ a ∈ Q.verts \ S, ∃ b ∈ R.verts \ S, TauCeti.ReachableAvoiding D.AdjHom S a b := by
  rw [rayDominates_iff_not_finite_separator]
  refine forall₂_congr fun S _ ↦ ?_
  rw [separatesVertices_iff_not_reachableAvoiding]; push Not
  refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha.1, b, hb.1, h⟩⟩
  rcases TauCeti.reachableAvoiding_def.mp h with ⟨w, hw⟩
  exact ⟨a, ⟨ha, fun haS ↦ hw a (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ w) haS⟩,
    b, ⟨hb, fun hbS ↦ hw b (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ w) hbS⟩, h⟩

@[simp] theorem rayDominates_reverse_iff (D : Digraph V) (Q R : D.Subgraph) :
    RayDominates D.reverse R.reverse Q.reverse ↔ RayDominates D Q R := by
  rw [rayDominates_def, rayDominates_def]
  refine ⟨fun ⟨P, hP, hd⟩ ↦ ⟨fun n ↦ (P n).reverse, fun n ↦ (hP n).reverse, fun i j h ↦ hd h⟩,
    fun ⟨P, hP, hd⟩ ↦ ⟨fun n ↦ (P n).reverse, fun n ↦ (hP n).reverse, fun i j h ↦ hd h⟩⟩

theorem RayDominates.of_infinite_inter {D : Digraph V} {Q R : D.Subgraph}
    (hinf : (Q.verts ∩ R.verts).Infinite) : RayDominates D Q R := by
  rw [rayDominates_iff_forall_finite_reachableAvoiding]
  intro S hS
  obtain ⟨x, hxQR, hxS⟩ := (hinf.sdiff hS).nonempty
  exact ⟨x, ⟨hxQR.1, hxS⟩, x, ⟨hxQR.2, hxS⟩, TauCeti.ReachableAvoiding.refl hxS⟩

theorem RayDominates.refl_of_infinite {D : Digraph V} {Q : D.Subgraph} (hinf : Q.verts.Infinite) :
    RayDominates D Q Q :=
  RayDominates.of_infinite_inter (by simpa using hinf)

theorem RayDominates.trans {D : Digraph V} {P Q R : D.Subgraph}
    (hPQ : RayDominates D P Q) (hQ : Q.IsRay ∨ Q.IsAntiRay) (hQR : RayDominates D Q R) :
    RayDominates D P R := by
  suffices hray : ∀ {D' : Digraph V} {P' Q' R' : D'.Subgraph},
      RayDominates D' P' Q' → Q'.IsRay → RayDominates D' Q' R' → RayDominates D' P' R' by
    rcases hQ with hQ | hQ
    · exact hray hPQ hQ hQR
    · exact (rayDominates_reverse_iff D P R).mp
        (hray ((rayDominates_reverse_iff D Q R).mpr hQR) hQ
          ((rayDominates_reverse_iff D P Q).mpr hPQ))
  intro D' P' Q' R' h1 hQ' h2
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at h1 h2 ⊢
  intro S hS
  let q := (paramRayEquiv D').symm ⟨Q', hQ'⟩
  have hq : q.toSubgraph = Q' :=
    congrArg Subtype.val ((paramRayEquiv D').apply_symm_apply ⟨Q', hQ'⟩)
  obtain ⟨N, hN⟩ := bddAbove_def.mp (hS.preimage q.injective'.injOn).bddAbove
  obtain ⟨a, ha, x, hx, hax⟩ := h1 (S ∪ q.toFun '' {n | n ≤ N})
    (hS.union ((Set.finite_le_nat N).image q.toFun))
  have hxQ : x ∈ q.toSubgraph.verts := by rw [hq]; exact hx.1
  rcases hxQ with ⟨m, rfl⟩
  have hmN : N < m := by by_contra hle; exact hx.2 (.inr ⟨m, not_lt.mp hle, rfl⟩)
  obtain ⟨y, hy, b, hb, hyb⟩ := h2 (S ∪ q.toFun '' {n | n ≤ m})
    (hS.union ((Set.finite_le_nat m).image q.toFun))
  have hyQ : y ∈ q.toSubgraph.verts := by rw [hq]; exact hy.1
  rcases hyQ with ⟨r, rfl⟩
  have hmr : m < r := by by_contra hle; exact hy.2 (.inr ⟨r, not_lt.mp hle, rfl⟩)
  have hseg : TauCeti.ReachableAvoiding D'.AdjHom S (q m) (q r) := by
    have hle_mr : m ≤ r := le_of_lt hmr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle_mr
    clear hy hyb hmr hle_mr
    induction d with
    | zero => exact TauCeti.ReachableAvoiding.refl fun hS_mem ↦ not_le.mpr hmN (hN m hS_mem)
    | succ d ih =>
      exact ih.tail ⟨q.adj' (m + d)⟩ fun hS_mem ↦
        not_le.mpr (show N < m + d + 1 by omega) (hN (m + d + 1) hS_mem)
  exact ⟨a, ⟨ha.1, fun h ↦ ha.2 (.inl h)⟩, b, ⟨hb.1, fun h ↦ hb.2 (.inl h)⟩,
    ((hax.mono Set.subset_union_left).trans hseg).trans (hyb.mono Set.subset_union_left)⟩

/-- Zuther end-equivalence `Q ∼ R`: `Q ≤ R` and `R ≤ Q`. -/
def RayEquiv (D : Digraph V) (Q R : D.Subgraph) : Prop :=
  RayDominates D Q R ∧ RayDominates D R Q
lemma rayEquiv_def (D : Digraph V) (Q R : D.Subgraph) :
    RayEquiv D Q R ↔ RayDominates D Q R ∧ RayDominates D R Q := .rfl

/-- Setoid of Zuther end-equivalence on rays and anti-rays. -/
abbrev raySetoid (D : Digraph V) : Setoid (RayOrAntiRay D) where
  r Q R := RayEquiv D Q.val R.val
  iseqv :=
    { refl := fun Q ↦ by
        have hinf := Q.property.elim Subgraph.IsRay.verts_infinite Subgraph.IsAntiRay.verts_infinite
        exact ⟨.refl_of_infinite hinf, .refl_of_infinite hinf⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun {x y z} h₁₂ h₂₃ ↦ ⟨h₁₂.1.trans y.property h₂₃.1, h₂₃.2.trans y.property h₁₂.2⟩ }

/-- The space `Ω(D)` of Zuther ends of a digraph `D`. -/
def End (D : Digraph V) : Type _ := Quotient (raySetoid D)
/-- The end `[Q]` represented by a ray or anti-ray `Q`. -/
def End.mk {D : Digraph V} (Q : D.Subgraph) (hQ : Q.IsRay ∨ Q.IsAntiRay) : End D :=
  Quotient.mk (raySetoid D) ⟨Q, hQ⟩
/-- The set of rays belonging to the end `ω`. -/
def End.rays (ω : End D) : Set D.Subgraph :=
  {R | R.IsRay ∧ ∃ h : R.IsRay ∨ R.IsAntiRay, End.mk R h = ω}
/-- The set of anti-rays belonging to the end `ω`. -/
def End.antiRays (ω : End D) : Set D.Subgraph :=
  {Q | Q.IsAntiRay ∧ ∃ h : Q.IsRay ∨ Q.IsAntiRay, End.mk Q h = ω}

instance : PartialOrder (End D) where
  le := Quotient.lift₂ (fun Q R ↦ RayDominates D Q.val R.val) fun Q₁ R₁ Q₂ R₂ hQ hR ↦
    propext ⟨fun h ↦ (hQ.2.trans Q₁.property h).trans R₁.property hR.1,
      fun h ↦ (hQ.1.trans Q₂.property h).trans R₂.property hR.2⟩
  le_refl := Quotient.ind fun Q ↦ ((raySetoid D).refl Q).1
  le_trans := Quotient.ind fun P ↦ Quotient.ind fun Q ↦ Quotient.ind fun R hPQ hQR ↦
    hPQ.trans Q.property hQR
  le_antisymm := Quotient.ind fun Q ↦ Quotient.ind fun R hQR hRQ ↦ Quotient.sound ⟨hQR, hRQ⟩

theorem End.mk_le_mk_iff {Q R : D.Subgraph} (hQ : Q.IsRay ∨ Q.IsAntiRay)
    (hR : R.IsRay ∨ R.IsAntiRay) : End.mk Q hQ ≤ End.mk R hR ↔ RayDominates D Q R := .rfl

theorem End.le_iff_forall (η ω : End D) :
    η ≤ ω ↔ ∀ Q ∈ η.rays ∪ η.antiRays, ∀ R ∈ ω.rays ∪ ω.antiRays, RayDominates D Q R := by
  refine ⟨fun hle Q hQ R hR ↦ ?_, fun hall ↦ ?_⟩
  · have hQ' : ∃ h : Q.IsRay ∨ Q.IsAntiRay, End.mk Q h = η := hQ.elim (fun h ↦ h.2) (fun h ↦ h.2)
    have hR' : ∃ h : R.IsRay ∨ R.IsAntiRay, End.mk R h = ω := hR.elim (fun h ↦ h.2) (fun h ↦ h.2)
    rcases hQ' with ⟨hq, rfl⟩; rcases hR' with ⟨hr, rfl⟩; exact hle
  · induction η using Quotient.ind with | _ Q =>
    induction ω using Quotient.ind with | _ R =>
    refine hall Q.val ?_ R.val ?_
    · rcases Q.property with hQ | hQ
      · exact .inl ⟨hQ, Q.property, rfl⟩
      · exact .inr ⟨hQ, Q.property, rfl⟩
    · rcases R.property with hR | hR
      · exact .inl ⟨hR, R.property, rfl⟩
      · exact .inr ⟨hR, R.property, rfl⟩

/-- Any tail `R.rayTail x` of a ray `R` lies in the same end as `R`. -/
theorem End.rayTail_mk {R : D.Subgraph} (hR : R.IsRay) {x : V} (hx : x ∈ R.verts) :
    End.mk (R.rayTail x) (.inl (R.isRay_rayTail hR hx)) = End.mk R (.inl hR) := by
  apply Quotient.sound
  have hsub : (R.rayTail x).verts ∩ R.verts = (R.rayTail x).verts :=
    Set.inter_eq_left.mpr (R.rayTail_le x).1
  have hinf₁ : ((R.rayTail x).verts ∩ R.verts).Infinite := by
    rw [hsub]; exact (R.isRay_rayTail hR hx).verts_infinite
  exact ⟨RayDominates.of_infinite_inter hinf₁,
    RayDominates.of_infinite_inter (by rwa [Set.inter_comm])⟩

/-- Any tail `Q.antiRayTail x` of an anti-ray `Q` lies in the same end as `Q`. -/
theorem End.antiRayTail_mk {Q : D.Subgraph} (hQ : Q.IsAntiRay) {x : V} (hx : x ∈ Q.verts) :
    End.mk (Q.antiRayTail x) (.inr (Q.isAntiRay_antiRayTail hQ hx)) = End.mk Q (.inr hQ) := by
  apply Quotient.sound
  have hsub : (Q.antiRayTail x).verts ∩ Q.verts = (Q.antiRayTail x).verts :=
    Set.inter_eq_left.mpr (Q.antiRayTail_le x).1
  have hinf₁ : ((Q.antiRayTail x).verts ∩ Q.verts).Infinite := by
    rw [hsub]; exact (Q.isAntiRay_antiRayTail hQ hx).verts_infinite
  exact ⟨RayDominates.of_infinite_inter hinf₁,
    RayDominates.of_infinite_inter (by rwa [Set.inter_comm])⟩

/-- Vertex in-degree `d⁻(ω)` in `ℕ∞`. -/
noncomputable def End.inDegree (ω : End D) : ℕ∞ :=
  ⨆ (ℱ : Set D.Subgraph) (_ : ℱ ⊆ ω.rays) (_ : ℱ.Pairwise Subgraph.VertexDisjoint), ℱ.encard
/-- Vertex out-degree `d⁺(ω)` in `ℕ∞`. -/
noncomputable def End.outDegree (ω : End D) : ℕ∞ :=
  ⨆ (ℱ : Set D.Subgraph) (_ : ℱ ⊆ ω.antiRays) (_ : ℱ.Pairwise Subgraph.VertexDisjoint), ℱ.encard
/-- Arc in-degree `d⁻_arc(ω)` in `ℕ∞`. -/
noncomputable def End.arcInDegree (ω : End D) : ℕ∞ :=
  ⨆ (ℱ : Set D.Subgraph) (_ : ℱ ⊆ ω.rays) (_ : ℱ.Pairwise Subgraph.ArcDisjoint), ℱ.encard
/-- Arc out-degree `d⁺_arc(ω)` in `ℕ∞`. -/
noncomputable def End.arcOutDegree (ω : End D) : ℕ∞ :=
  ⨆ (ℱ : Set D.Subgraph) (_ : ℱ ⊆ ω.antiRays) (_ : ℱ.Pairwise Subgraph.ArcDisjoint), ℱ.encard
/-- In-countability of a Zuther end `ω`. -/
def End.IsInCountable (ω : End D) : Prop :=
  ∀ ℱ : Set D.Subgraph, ℱ ⊆ ω.rays → ℱ.Pairwise Subgraph.VertexDisjoint → ℱ.Countable
/-- Out-countability of a Zuther end `ω`. -/
def End.IsOutCountable (ω : End D) : Prop :=
  ∀ ℱ : Set D.Subgraph, ℱ ⊆ ω.antiRays → ℱ.Pairwise Subgraph.VertexDisjoint → ℱ.Countable

theorem End.inDegree_le_arcInDegree (ω : End D) : ω.inDegree ≤ ω.arcInDegree :=
  iSup₂_mono' fun ℱ hℱ ↦ ⟨ℱ, hℱ, iSup_mono' fun hdisj ↦
    ⟨fun _ hx _ hy hne ↦ (hdisj hx hy hne).arcDisjoint, le_rfl⟩⟩
theorem End.outDegree_le_arcOutDegree (ω : End D) : ω.outDegree ≤ ω.arcOutDegree :=
  iSup₂_mono' fun ℱ hℱ ↦ ⟨ℱ, hℱ, iSup_mono' fun hdisj ↦
    ⟨fun _ hx _ hy hne ↦ (hdisj hx hy hne).arcDisjoint, le_rfl⟩⟩

theorem End.one_le_max_inDegree_outDegree (ω : End D) : 1 ≤ max ω.inDegree ω.outDegree := by
  induction ω using Quotient.ind with
  | _ Q =>
    change 1 ≤ max (End.mk Q.val Q.property).inDegree (End.mk Q.val Q.property).outDegree
    rcases Q.property with hQ | hQ
    · refine le_max_of_le_left ?_
      have hsub : ({Q.val} : Set D.Subgraph) ⊆ (End.mk Q.val Q.property).rays := by
        rintro _ rfl; exact ⟨hQ, Q.property, rfl⟩
      have h1 : ({Q.val} : Set D.Subgraph).encard ≤ (End.mk Q.val Q.property).inDegree :=
        le_iSup₂_of_le {Q.val} hsub (le_iSup_of_le (Set.pairwise_singleton _ _) le_rfl)
      simpa using h1
    · refine le_max_of_le_right ?_
      have hsub : ({Q.val} : Set D.Subgraph) ⊆ (End.mk Q.val Q.property).antiRays := by
        rintro _ rfl; exact ⟨hQ, Q.property, rfl⟩
      have h1 : ({Q.val} : Set D.Subgraph).encard ≤ (End.mk Q.val Q.property).outDegree :=
        le_iSup₂_of_le {Q.val} hsub (le_iSup_of_le (Set.pairwise_singleton _ _) le_rfl)
      simpa using h1

/-- Converse of a Zuther end `ω ∈ Ω(D)` as an end `ω.reverse ∈ Ω(D.reverse)`. -/
def End.reverse (ω : End D) : End D.reverse :=
  Quotient.map (fun Q : RayOrAntiRay D ↦ ⟨Q.val.reverse, Q.property.symm⟩)
    (fun Q R (hQR : RayEquiv D Q.val R.val) ↦
      ⟨(rayDominates_reverse_iff D R.val Q.val).mpr hQR.2,
       (rayDominates_reverse_iff D Q.val R.val).mpr hQR.1⟩) ω

@[simp] theorem End.reverse_mk {Q : D.Subgraph} (hQ : Q.IsRay ∨ Q.IsAntiRay) :
    (End.mk Q hQ).reverse = End.mk Q.reverse hQ.symm := rfl

@[simp] theorem End.reverse_reverse (ω : End D) : ω.reverse.reverse = ω := by
  induction ω using Quotient.ind with
  | _ Q => exact Quotient.sound ((raySetoid D).refl Q)

/-- Converse order anti-isomorphism `Ω(D) ≃o (Ω(D.reverse))ᵒᵈ`. -/
def End.reverseOrderIso (D : Digraph V) : End D ≃o (End D.reverse)ᵒᵈ where
  toFun ω := OrderDual.toDual ω.reverse
  invFun ω := (OrderDual.ofDual ω).reverse
  left_inv := End.reverse_reverse
  right_inv ω := by
    induction ω using OrderDual.rec with
    | toDual ω₀ => exact congrArg OrderDual.toDual (End.reverse_reverse ω₀)
  map_rel_iff' := by
    intro η ω
    induction η using Quotient.ind with | _ Q =>
    induction ω using Quotient.ind with | _ R =>
    exact rayDominates_reverse_iff D Q.val R.val

private lemma End.mem_rays_reverse_iff (ω : End D) (H : D.reverse.Subgraph) :
    H ∈ ω.reverse.rays ↔ H.reverse ∈ ω.antiRays := by
  refine ⟨fun ⟨hR, h, heq⟩ ↦ ⟨hR, h.symm, ?_⟩, fun ⟨hA, h, heq⟩ ↦ ⟨hA, h.symm, ?_⟩⟩
  · simpa [← heq] using End.reverse_reverse ω
  · exact (End.reverse_mk h).symm.trans (congrArg End.reverse heq)

private lemma Subgraph.reverse_injective (D : Digraph V) :
    Function.Injective (Subgraph.reverse (D := D)) :=
  Function.LeftInverse.injective Subgraph.reverse_reverse

/-- Arc reversal exchanges vertex in-degree and vertex out-degree of Zuther ends. -/
@[simp] theorem End.inDegree_reverse (ω : End D) : ω.reverse.inDegree = ω.outDegree := by
  have hle : ∀ {D' : Digraph V} (η : End D'), η.reverse.inDegree ≤ η.outDegree := fun η ↦
    iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ by
      have hsub : Subgraph.reverse '' ℱ ⊆ η.antiRays := by
        rintro _ ⟨H, hH, rfl⟩; exact (End.mem_rays_reverse_iff η H).mp (hℱ hH)
      have hpair : (Subgraph.reverse '' ℱ).Pairwise Subgraph.VertexDisjoint := by
        rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ hne
        exact hdisj h₁ h₂ (fun h ↦ hne (congrArg Subgraph.reverse h))
      rw [← (Subgraph.reverse_injective _).injOn.encard_image]
      exact le_iSup₂_of_le _ hsub (le_iSup_of_le hpair le_rfl)
  have hge : ∀ {D' : Digraph V} (η : End D'), η.outDegree ≤ η.reverse.inDegree := fun η ↦
    iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ by
      have hsub : Subgraph.reverse '' ℱ ⊆ η.reverse.rays := by
        rintro _ ⟨H, hH, rfl⟩; exact (End.mem_rays_reverse_iff η H.reverse).mpr (hℱ hH)
      have hpair : (Subgraph.reverse '' ℱ).Pairwise Subgraph.VertexDisjoint := by
        rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ hne
        exact hdisj h₁ h₂ (fun h ↦ hne (congrArg Subgraph.reverse h))
      rw [← (Subgraph.reverse_injective _).injOn.encard_image]
      exact le_iSup₂_of_le _ hsub (le_iSup_of_le hpair le_rfl)
  exact le_antisymm (hle ω) (hge ω)

/-- Arc reversal exchanges vertex out-degree and vertex in-degree of Zuther ends. -/
@[simp] theorem End.outDegree_reverse (ω : End D) : ω.reverse.outDegree = ω.inDegree := by
  simpa using (End.inDegree_reverse ω.reverse).symm

/-- Arc reversal exchanges arc in-degree and arc out-degree of Zuther ends. -/
@[simp] theorem End.arcInDegree_reverse (ω : End D) : ω.reverse.arcInDegree = ω.arcOutDegree := by
  refine le_antisymm
    (iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ by
      have hsub : Subgraph.reverse '' ℱ ⊆ ω.antiRays := by
        rintro _ ⟨H, hH, rfl⟩; exact (End.mem_rays_reverse_iff ω H).mp (hℱ hH)
      have hpair : (Subgraph.reverse '' ℱ).Pairwise Subgraph.ArcDisjoint := by
        rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ hne u v ⟨ha₁, ha₂⟩
        exact hdisj h₁ h₂ (fun h ↦ hne (congrArg Subgraph.reverse h)) v u ⟨ha₁, ha₂⟩
      rw [← (Subgraph.reverse_injective D.reverse).injOn.encard_image]
      exact le_iSup₂_of_le _ hsub (le_iSup_of_le hpair le_rfl))
    (iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ by
      have hsub : Subgraph.reverse '' ℱ ⊆ ω.reverse.rays := by
        rintro _ ⟨H, hH, rfl⟩; exact (End.mem_rays_reverse_iff ω H.reverse).mpr (hℱ hH)
      have hpair : (Subgraph.reverse '' ℱ).Pairwise Subgraph.ArcDisjoint := by
        rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ hne u v ⟨ha₁, ha₂⟩
        exact hdisj h₁ h₂ (fun h ↦ hne (congrArg Subgraph.reverse h)) v u ⟨ha₁, ha₂⟩
      rw [← (Subgraph.reverse_injective D).injOn.encard_image]
      exact le_iSup₂_of_le _ hsub (le_iSup_of_le hpair le_rfl))

/-- Arc reversal exchanges arc out-degree and arc in-degree of Zuther ends. -/
@[simp] theorem End.arcOutDegree_reverse (ω : End D) :
    ω.reverse.arcOutDegree = ω.arcInDegree := by
  simpa using (End.arcInDegree_reverse ω.reverse).symm

/-- Arc reversal exchanges in-countability and out-countability of Zuther ends. -/
@[simp] theorem End.isInCountable_reverse_iff (ω : End D) :
    ω.reverse.IsInCountable ↔ ω.IsOutCountable := by
  refine ⟨fun h ℱ hℱ hdisj ↦ ?_, fun h ℱ hℱ hdisj ↦ ?_⟩
  · have hsub : Subgraph.reverse '' ℱ ⊆ ω.reverse.rays := by
      rintro _ ⟨H, hH, rfl⟩; exact (End.mem_rays_reverse_iff ω H.reverse).mpr (hℱ hH)
    have hpair : (Subgraph.reverse '' ℱ).Pairwise Subgraph.VertexDisjoint := by
      rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ hne
      exact hdisj h₁ h₂ (fun h ↦ hne (congrArg Subgraph.reverse h))
    exact ((h _ hsub hpair).image Subgraph.reverse).mono
      (show ℱ ⊆ Subgraph.reverse '' (Subgraph.reverse '' ℱ) from
        fun H hH ↦ ⟨H.reverse, ⟨H, hH, rfl⟩, Subgraph.reverse_reverse H⟩)
  · have hsub : Subgraph.reverse '' ℱ ⊆ ω.antiRays := by
      rintro _ ⟨H, hH, rfl⟩; exact (End.mem_rays_reverse_iff ω H).mp (hℱ hH)
    have hpair : (Subgraph.reverse '' ℱ).Pairwise Subgraph.VertexDisjoint := by
      rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ hne
      exact hdisj h₁ h₂ (fun h ↦ hne (congrArg Subgraph.reverse h))
    exact ((h _ hsub hpair).image Subgraph.reverse).mono
      (show ℱ ⊆ Subgraph.reverse '' (Subgraph.reverse '' ℱ) from
        fun H hH ↦ ⟨H.reverse, ⟨H, hH, rfl⟩, Subgraph.reverse_reverse H⟩)

/-- Arc reversal exchanges out-countability and in-countability of Zuther ends. -/
@[simp] theorem End.isOutCountable_reverse_iff (ω : End D) :
    ω.reverse.IsOutCountable ↔ ω.IsInCountable := by
  simpa using (End.isInCountable_reverse_iff ω.reverse).symm

end ZutherEnds
end Digraph
