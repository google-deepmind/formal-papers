module

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Antimagic Graphs, the Hartsfield--Ringel Conjecture, and Structural Constructions

Reusable Layer-3 theory of globally antimagic edge labelings on canonical Mathlib `SimpleGraph`,
`SimpleGraph.EdgeLabeling`, and `SimpleGraph.sigmaSum` carriers.

## Main declarations

- **Subsingleton case, `K₂` obstruction, and Hartsfield--Ringel conjecture
  (`def:sg_hartsfield_ringel_conjecture`, `prop:sg_hartsfield_ringel_equiv`)**:
  `SimpleGraph.isAntimagic_of_subsingleton`, `SimpleGraph.not_isAntimagic_completeGraph_fin_two`,
  `SimpleGraph.AntimagicConjecture`, `SimpleGraph.antimagicConjecture_def`,
  `SimpleGraph.antimagicConjecture_iff_finite`,
  `SimpleGraph.antimagicConjecture_iff_three_le_natCard`,
  `SimpleGraph.AntimagicConjecture.isAntimagic`.
- **Incident edge-label swap calculus (`prop:sg_edge_swap_weight`)**:
  `SimpleGraph.EdgeLabeling.swap`, `SimpleGraph.EdgeLabeling.swap_def`,
  `SimpleGraph.EdgeLabeling.swap_apply_left`, `SimpleGraph.EdgeLabeling.swap_apply_right`,
  `SimpleGraph.EdgeLabeling.swap_apply_of_ne`, `SimpleGraph.EdgeLabeling.swap_comm`,
  `SimpleGraph.EdgeLabeling.swap_self`, `SimpleGraph.EdgeLabeling.swap_swap`,
  `SimpleGraph.IsBijectiveEdgeLabeling.swap`, `SimpleGraph.inducedWeight_swap_incident_of_ne`,
  `SimpleGraph.inducedWeight_swap_incident_left_add`,
  `SimpleGraph.inducedWeight_swap_incident_right_add`.
- **Universal-vertex antimagic theorem & isolated-vertex extension
  (`thm:sg_universal_vertex_antimagic`)**:
  `SimpleGraph.instFiniteEdgeSetBot`, `SimpleGraph.instFiniteEdgeSetSum`,
  `SimpleGraph.isAntimagic_of_exists_forall_adj`,
  `SimpleGraph.isAntimagic_of_maxDegree_eq_card_sub_one`,
  `SimpleGraph.isAntimagic_sum_bot_subsingleton`.
- **Monotone regular disjoint sums & clique unions (`thm:sg_sigma_sum_regular_antimagic`)**:
  `SimpleGraph.isAntimagic_sigmaSum_of_isRegularOfDegree`,
  `SimpleGraph.isAntimagic_sigmaSum_completeGraph`.
- **Concrete `[Nontrivial]` witnesses (`rem:sg_antimagic_witnesses`)**:
  `SimpleGraph.isAntimagic_cycleGraph_four`,
  `SimpleGraph.not_isAntimagic_sum_completeGraph_fin_two_unit`.

## References

* Grégoire Beaudoire, Cédric Bentz, Christophe Picouleau, *Antimagicness of join graphs*,
  arXiv:2609.35245 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Subsingleton Antimagicness and the Hartsfield--Ringel Conjecture -/

section Conjecture

/-- Every simple graph on a subsingleton vertex type (`|V| ≤ 1`) is vacuously antimagic. -/
theorem isAntimagic_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    G.IsAntimagic := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim u v)⟩
  have hncard : G.edgeSet.ncard = 0 := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_of_isEmpty
  refine ⟨fun _ ↦ 0, ⟨?_, fun u v _ ↦ Subsingleton.elim u v⟩⟩
  refine ⟨fun e _ ↦ False.elim (hempty.false e), fun e₁ _ ↦ False.elim (hempty.false e₁),
    fun k hk ↦ ?_⟩
  rw [hncard] at hk
  exact absurd hk.1 (by have := hk.2; omega)

/-- The complete graph `K₂` on two vertices is not antimagic. -/
theorem not_isAntimagic_completeGraph_fin_two : ¬ (completeGraph (Fin 2)).IsAntimagic := by
  let φ : pathGraph 2 ≃g completeGraph (Fin 2) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by
        change (completeGraph (Fin 2)).Adj a b ↔ (pathGraph 2).Adj a b
        rw [pathGraph_two_eq_top] }
  exact fun h ↦ not_isAntimagic_pathGraph_two (φ.isAntimagic_iff.mpr h)

/-- The **Hartsfield--Ringel (1990) antimagic graph conjecture** (N. Hartsfield and G. Ringel,
*Pearls in Graph Theory: A Comprehensive Introduction*, Dover Publications, 1990): every finite
connected simple graph not isomorphic to `K₂` is antimagic. -/
def AntimagicConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.Connected → IsEmpty (G ≃g completeGraph (Fin 2)) → G.IsAntimagic

lemma antimagicConjecture_def :
    AntimagicConjecture =
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → IsEmpty (G ≃g completeGraph (Fin 2)) → G.IsAntimagic) := rfl

private lemma nonempty_iso_completeGraph_fin_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Nat.card V = 2) : Nonempty (G ≃g completeGraph (Fin 2)) := by
  let e : V ≃ Fin 2 := Finite.equivFinOfCardEq hcard
  have hne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  obtain ⟨w, hw⟩ := (hconn (e.symm 0) (e.symm 1)).nonempty_neighborSet_left hne
  have hw1 : w = e.symm 1 := by
    obtain ⟨iw, hiw⟩ : ∃ iw : Fin 2, e w = iw := ⟨e w, rfl⟩
    fin_cases iw
    · exact absurd (by rw [← e.symm_apply_apply w, hiw]; rfl) hw.ne.symm
    · rw [← e.symm_apply_apply w, hiw]; rfl
  have hadj : G.Adj (e.symm 0) (e.symm 1) := hw1 ▸ hw
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (completeGraph (Fin 2)).Adj (e u) (e v) ↔ G.Adj u v
  rw [← e.symm_apply_apply u, ← e.symm_apply_apply v]
  generalize e u = iu; generalize e v = iv
  fin_cases iu <;> fin_cases iv
  · simp
  · simpa using hadj
  · simpa using hadj.symm
  · simp

/-- Universe-polymorphic characterization of `AntimagicConjecture` over arbitrary `[Finite V]`
vertex types in any universe `u`. -/
theorem antimagicConjecture_iff_finite.{u} :
    AntimagicConjecture ↔
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → IsEmpty (G ≃g completeGraph (Fin 2)) → G.IsAntimagic := by
  refine ⟨fun h V _ G hconn hne ↦ ?_, fun h V _ G hconn hne ↦ ?_⟩
  · let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    exact φ.isAntimagic_iff.mpr
      (h _ (φ.connected_iff.mp hconn) ⟨fun ψ ↦ hne.false (φ.trans ψ)⟩)
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    exact φ.isAntimagic_iff.mpr
      (h _ (φ.connected_iff.mp hconn) ⟨fun ψ ↦ hne.false (φ.trans ψ)⟩)

/-- Equivalence between `AntimagicConjecture` and antimagicness of every finite connected simple
graph on at least `3` vertices (in any universe `u`). -/
theorem antimagicConjecture_iff_three_le_natCard.{u} :
    AntimagicConjecture ↔
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → 3 ≤ Nat.card V → G.IsAntimagic := by
  rw [antimagicConjecture_iff_finite.{u}]
  refine ⟨fun h V _ G hconn hcard ↦ h G hconn ⟨fun φ ↦ ?_⟩, fun h V _ G hconn hne ↦ ?_⟩
  · have h2 : Nat.card V = 2 := by
      rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · have : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Nat.card V := Nat.card_pos
    rcases (by omega : Nat.card V = 1 ∨ Nat.card V = 2 ∨ 3 ≤ Nat.card V) with h1 | h2 | h3
    · have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact isAntimagic_of_subsingleton G
    · obtain ⟨φ⟩ := nonempty_iso_completeGraph_fin_two hconn h2
      exact (hne.false φ).elim
    · exact h G hconn h3

/-- Assuming the Hartsfield--Ringel conjecture, every finite connected simple graph not isomorphic
to `K₂` is antimagic. -/
theorem AntimagicConjecture.isAntimagic (h : AntimagicConjecture) {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : IsEmpty (G ≃g completeGraph (Fin 2))) :
    G.IsAntimagic :=
  antimagicConjecture_iff_finite.mp h G hconn hne

end Conjecture

/-! ### 2. Incident Edge-Label Swap Calculus -/

section EdgeSwap

variable {V M : Type*} {G : SimpleGraph V}

/-- Swap the labels assigned by `f : G.EdgeLabeling M` to two edges `e₁, e₂ : G.edgeSet`. -/
noncomputable def EdgeLabeling.swap (f : G.EdgeLabeling M) (e₁ e₂ : G.edgeSet) :
    G.EdgeLabeling M := by
  classical exact f ∘ Equiv.swap e₁ e₂

lemma EdgeLabeling.swap_def (f : G.EdgeLabeling M) (e₁ e₂ : G.edgeSet) :
    f.swap e₁ e₂ = by classical exact f ∘ Equiv.swap e₁ e₂ := rfl

@[simp]
lemma EdgeLabeling.swap_apply_left (f : G.EdgeLabeling M) (e₁ e₂ : G.edgeSet) :
    f.swap e₁ e₂ e₁ = f e₂ := by
  classical
  change f (Equiv.swap e₁ e₂ e₁) = f e₂
  simp

@[simp]
lemma EdgeLabeling.swap_apply_right (f : G.EdgeLabeling M) (e₁ e₂ : G.edgeSet) :
    f.swap e₁ e₂ e₂ = f e₁ := by
  classical
  change f (Equiv.swap e₁ e₂ e₂) = f e₁
  simp

lemma EdgeLabeling.swap_apply_of_ne (f : G.EdgeLabeling M) {e₁ e₂ e : G.edgeSet}
    (h₁ : e ≠ e₁) (h₂ : e ≠ e₂) : f.swap e₁ e₂ e = f e := by
  classical
  change f (Equiv.swap e₁ e₂ e) = f e
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma EdgeLabeling.swap_comm (f : G.EdgeLabeling M) (e₁ e₂ : G.edgeSet) :
    f.swap e₁ e₂ = f.swap e₂ e₁ := by
  classical
  funext e
  change f (Equiv.swap e₁ e₂ e) = f (Equiv.swap e₂ e₁ e)
  rw [Equiv.swap_comm]

@[simp]
lemma EdgeLabeling.swap_self (f : G.EdgeLabeling M) (e : G.edgeSet) :
    f.swap e e = f := by
  classical
  funext e'
  change f (Equiv.swap e e e') = f e'
  simp

@[simp]
lemma EdgeLabeling.swap_swap (f : G.EdgeLabeling M) (e₁ e₂ : G.edgeSet) :
    (f.swap e₁ e₂).swap e₁ e₂ = f := by
  classical
  funext e
  change f (Equiv.swap e₁ e₂ (Equiv.swap e₁ e₂ e)) = f e
  simp

/-- Swapping the labels of two edges preserves bijectivity of an edge labeling onto
`{1, ..., |E(G)|}`. -/
theorem IsBijectiveEdgeLabeling.swap [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (e₁ e₂ : G.edgeSet) :
    G.IsBijectiveEdgeLabeling (f.swap e₁ e₂) := by
  classical
  rw [isBijectiveEdgeLabeling_iff, EdgeLabeling.swap_def]
  exact hf.comp (Equiv.swap e₁ e₂).bijective.bijOn_univ

private lemma inducedWeight_swap_of_mem_iff [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) {e₁ e₂ : G.edgeSet} {z : V} (hiff : z ∈ e₁.val ↔ z ∈ e₂.val) :
    G.inducedWeight (f.swap e₁ e₂) z = G.inducedWeight f z := by
  classical
  have hmem : ∀ e : G.edgeSet, Equiv.swap e₁ e₂ e ∈
      (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet z}).toFinset ↔
      e ∈ (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet z}).toFinset := fun e ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_cases h1 : e = e₁
    · rw [h1, Equiv.swap_apply_left]
      change (e₂.val ∈ G.edgeSet ∧ z ∈ e₂.val) ↔ (e₁.val ∈ G.edgeSet ∧ z ∈ e₁.val)
      exact ⟨fun ⟨_, hz⟩ ↦ ⟨e₁.property, hiff.mpr hz⟩, fun ⟨_, hz⟩ ↦ ⟨e₂.property, hiff.mp hz⟩⟩
    · by_cases h2 : e = e₂
      · rw [h2, Equiv.swap_apply_right]
        change (e₁.val ∈ G.edgeSet ∧ z ∈ e₁.val) ↔ (e₂.val ∈ G.edgeSet ∧ z ∈ e₂.val)
        exact ⟨fun ⟨_, hz⟩ ↦ ⟨e₂.property, hiff.mp hz⟩, fun ⟨_, hz⟩ ↦ ⟨e₁.property, hiff.mpr hz⟩⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [inducedWeight_def, inducedWeight_def]
  refine Finset.sum_bij (fun e _ ↦ Equiv.swap e₁ e₂ e)
    (fun e he ↦ (hmem e).mpr he) (fun _ _ _ _ h ↦ (Equiv.swap e₁ e₂).injective h)
    (fun e he ↦ ⟨Equiv.swap e₁ e₂ e, (hmem e).mpr he, (Equiv.swap e₁ e₂).apply_symm_apply e⟩)
    (fun _ _ ↦ rfl)

/-- Swapping the labels of two edges `s(u, w₁)` and `s(u, w₂)` sharing a pivot `u` preserves the
induced vertex weight at every vertex `z ∉ {w₁, w₂}` (including `z = u`). -/
theorem inducedWeight_swap_incident_of_ne [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) {u w₁ w₂ : V} (hw₁ : G.Adj u w₁) (hw₂ : G.Adj u w₂)
    {z : V} (hz₁ : z ≠ w₁) (hz₂ : z ≠ w₂) :
    G.inducedWeight
        (f.swap ⟨s(u, w₁), G.mem_edgeSet.mpr hw₁⟩ ⟨s(u, w₂), G.mem_edgeSet.mpr hw₂⟩) z =
      G.inducedWeight f z :=
  inducedWeight_swap_of_mem_iff f (by simp [Sym2.mem_iff, hz₁, hz₂])

/-- Left endpoint weight-balance identity for swapping two distinct edges `s(u, w₁)` and `s(u, w₂)`
sharing a pivot `u`. -/
theorem inducedWeight_swap_incident_left_add [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) {u w₁ w₂ : V} (hw₁ : G.Adj u w₁) (hw₂ : G.Adj u w₂) (hne : w₁ ≠ w₂) :
    G.inducedWeight
          (f.swap ⟨s(u, w₁), G.mem_edgeSet.mpr hw₁⟩ ⟨s(u, w₂), G.mem_edgeSet.mpr hw₂⟩) w₁ +
        f ⟨s(u, w₁), G.mem_edgeSet.mpr hw₁⟩ =
      G.inducedWeight f w₁ + f ⟨s(u, w₂), G.mem_edgeSet.mpr hw₂⟩ := by
  classical
  let e₁ : G.edgeSet := ⟨s(u, w₁), G.mem_edgeSet.mpr hw₁⟩
  let e₂ : G.edgeSet := ⟨s(u, w₂), G.mem_edgeSet.mpr hw₂⟩
  let I : Finset G.edgeSet := (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet w₁}).toFinset
  have he₁ : e₁ ∈ I := by
    simp only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact G.mk'_mem_incidenceSet_right_iff.mpr hw₁
  have he₂ : e₂ ∉ I := by
    simp only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, e₂]
    rintro ⟨_, hmem⟩
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact hw₁.ne h.symm
    · exact hne h
  have hsum_er : ∑ e ∈ I.erase e₁, (f.swap e₁ e₂) e = ∑ e ∈ I.erase e₁, f e :=
    Finset.sum_congr rfl fun e he ↦ EdgeLabeling.swap_apply_of_ne f
      (Finset.ne_of_mem_erase he) (fun h ↦ he₂ (h ▸ Finset.mem_of_mem_erase he))
  rw [inducedWeight_def, inducedWeight_def]
  change (∑ e ∈ I, (f.swap e₁ e₂) e) + f e₁ = (∑ e ∈ I, f e) + f e₂
  rw [← Finset.add_sum_erase I (f.swap e₁ e₂) he₁, ← Finset.add_sum_erase I f he₁,
    EdgeLabeling.swap_apply_left, hsum_er, add_right_comm (f e₂) _ (f e₁),
    add_comm (f e₂) (f e₁), add_right_comm (f e₁) (f e₂) _]

/-- Right endpoint weight-balance identity for swapping two distinct edges `s(u, w₁)` and
`s(u, w₂)` sharing a pivot `u`. -/
theorem inducedWeight_swap_incident_right_add [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) {u w₁ w₂ : V} (hw₁ : G.Adj u w₁) (hw₂ : G.Adj u w₂) (hne : w₁ ≠ w₂) :
    G.inducedWeight
          (f.swap ⟨s(u, w₁), G.mem_edgeSet.mpr hw₁⟩ ⟨s(u, w₂), G.mem_edgeSet.mpr hw₂⟩) w₂ +
        f ⟨s(u, w₂), G.mem_edgeSet.mpr hw₂⟩ =
      G.inducedWeight f w₂ + f ⟨s(u, w₁), G.mem_edgeSet.mpr hw₁⟩ := by
  rw [EdgeLabeling.swap_comm]
  exact inducedWeight_swap_incident_left_add f hw₂ hw₁ hne.symm

end EdgeSwap

/-! ### 3. Universal-Vertex Antimagic Theorem and Isolated-Vertex Extension -/

section UniversalAndBot

/-- The edge set of an edgeless graph is finite. -/
instance instFiniteEdgeSetBot {W : Type*} : Finite (⊥ : SimpleGraph W).edgeSet := by
  have : IsEmpty (⊥ : SimpleGraph W).edgeSet := ⟨fun e ↦ by simpa [edgeSet_bot] using e.property⟩
  exact inferInstance

/-- The edge set of a disjoint sum of two finite-edge simple graphs is finite. -/
instance instFiniteEdgeSetSum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite G.edgeSet] [Finite H.edgeSet] : Finite (G ⊕g H).edgeSet :=
  Finite.of_equiv _ edgeSetSumEquiv.symm

private noncomputable def universalEdgeEquiv {V : Type*} {G : SimpleGraph V} (u : V)
    (hu : ∀ v : V, v ≠ u → G.Adj u v) {k : ℕ} (eU : Fin k ≃ ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).edgeSet ⊕ Fin k ≃ G.edgeSet :=
  let emb : (G.induce ({u}ᶜ : Set V)).edgeSet → G.edgeSet := fun e ↦
    ⟨Sym2.map Subtype.val e.val, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b => exact he⟩
  let starEdge : Fin k → G.edgeSet := fun i ↦
    ⟨s(u, (eU i).val), G.mem_edgeSet.mpr (hu (eU i).val (eU i).property)⟩
  Equiv.ofBijective (Sum.elim emb starEdge)
    ⟨fun a b hab ↦ by
      rcases a with ⟨e₁, _⟩ | i₁ <;> rcases b with ⟨e₂, _⟩ | i₂
      · exact congrArg Sum.inl (Subtype.ext
          (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab)))
      · exfalso; induction e₁ using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hab : s(a.val, b.val) =
              s(u, (eU i₂).val)) with
            ⟨h1, _⟩ | ⟨_, h2⟩
          · exact a.property h1
          · exact b.property h2
      · exfalso; induction e₂ using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hab : s(u, (eU i₁).val) =
              s(a.val, b.val)) with
            ⟨h1, _⟩ | ⟨h1, _⟩
          · exact a.property h1.symm
          · exact b.property h1.symm
      · refine congrArg Sum.inr (eU.injective (Subtype.ext ?_))
        have hs : s(u, (eU i₁).val) = s(u, (eU i₂).val) := congrArg Subtype.val hab
        exact ((Sym2.eq_iff.mp hs).resolve_right fun h' ↦ (eU i₂).property h'.1.symm).2,
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp he
        rcases eq_or_ne a u with rfl | ha
        · refine ⟨.inr (eU.symm ⟨b, hab.ne.symm⟩), Subtype.ext ?_⟩
          change s(a, (eU (eU.symm ⟨b, hab.ne.symm⟩)).val) = s(a, b)
          rw [eU.apply_symm_apply]
        · rcases eq_or_ne b u with rfl | hb
          · refine ⟨.inr (eU.symm ⟨a, ha⟩), Subtype.ext ?_⟩
            change s(b, (eU (eU.symm ⟨a, ha⟩)).val) = s(a, b)
            rw [eU.apply_symm_apply, Sym2.eq_swap]
          · exact ⟨.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩, rfl⟩⟩

private lemma sum_fin_val_add_one_eq (k : ℕ) :
    ∑ i : Fin k, (i.val + 1) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self d).two_dvd
    have h1 : (d + 1) * (d + 1 + 1) = 2 * (q + (d + 1)) := by nlinarith
    rw [hq, h1]; omega

/-- Every finite simple graph on at least `3` vertices having a universal vertex
(`∀ v ≠ u, G.Adj u v`) is antimagic. -/
theorem isAntimagic_of_exists_forall_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (h : ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v) : G.IsAntimagic := by
  classical
  obtain ⟨u, hu⟩ := h
  let _ : Fintype V := Fintype.ofFinite V
  set n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := by rw [Nat.card_eq_fintype_card] at hcard; exact hcard
  let U : Set V := {u}ᶜ
  let G_U : SimpleGraph U := G.induce U
  have hk_card : Fintype.card U = n - 1 := by
    have hdiff : (Set.univ : Set V) \ {u} = U := by ext x; simp [U]
    have hsub := Set.ncard_sdiff_singleton_add_one (Set.mem_univ u)
      (Set.toFinite (Set.univ : Set V))
    rw [hdiff, Set.ncard_univ, Nat.card_eq_fintype_card] at hsub
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  set k : ℕ := n - 1
  have hk2 : 2 ≤ k := by omega
  set m₀ : ℕ := G_U.edgeSet.ncard
  have hm₀ : G_U.edgeSet.ncard = m₀ := rfl
  let _ : Fintype G_U.edgeSet := Fintype.ofFinite _
  let e₀ : G_U.edgeSet ≃ Fin m₀ :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let f₀ : G_U.EdgeLabeling ℕ := fun e ↦ (e₀ e).val + 1
  have hf₀ : G_U.IsBijectiveEdgeLabeling f₀ := by
    rw [isBijectiveEdgeLabeling_iff, hm₀]
    refine ⟨fun e _ ↦ ⟨by dsimp [f₀]; omega, by dsimp [f₀]; exact (e₀ e).isLt⟩,
      fun a _ b _ hab ↦ e₀.injective (Fin.ext (by dsimp [f₀] at hab; omega)),
      fun t ht ↦ ?_⟩
    obtain ⟨ht1, htm⟩ := ht
    refine ⟨e₀.symm ⟨t - 1, by omega⟩, Set.mem_univ _, ?_⟩
    dsimp only [f₀]
    rw [e₀.apply_symm_apply]
    dsimp only
    omega
  let eU₀ : Fin k ≃ U := (Fintype.equivFinOfCardEq hk_card).symm
  let eU : Fin k ≃ U := (Tuple.sort fun i : Fin k ↦ G_U.inducedWeight f₀ (eU₀ i)).trans eU₀
  have hmono_U : Monotone fun i : Fin k ↦ G_U.inducedWeight f₀ (eU i) :=
    Tuple.monotone_sort fun i : Fin k ↦ G_U.inducedWeight f₀ (eU₀ i)
  let eEdge : G_U.edgeSet ⊕ Fin k ≃ G.edgeSet := universalEdgeEquiv u hu eU
  have hedge_card : G.edgeSet.ncard = m₀ + k := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr eEdge, Nat.card_sum, Nat.card_coe_set_eq, hm₀,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  let gSum : G_U.edgeSet ⊕ Fin k → ℕ := Sum.elim f₀ fun i ↦ m₀ + i.val + 1
  let f : G.EdgeLabeling ℕ := gSum ∘ eEdge.symm
  have hf_emb : ∀ (x y : U) (hxy : G_U.Adj x y),
      f ⟨s(x.val, y.val), G.mem_edgeSet.mpr hxy⟩ = f₀ ⟨s(x, y), G_U.mem_edgeSet.mpr hxy⟩ :=
    fun x y hxy ↦ by
      change gSum (eEdge.symm (eEdge (.inl ⟨s(x, y), G_U.mem_edgeSet.mpr hxy⟩))) = _
      rw [eEdge.symm_apply_apply]; rfl
  have hf_star : ∀ i : Fin k,
      f ⟨s(u, (eU i).val), G.mem_edgeSet.mpr (hu (eU i).val (eU i).property)⟩ =
          m₀ + i.val + 1 := fun i ↦ by
    change gSum (eEdge.symm (eEdge (.inr i))) = m₀ + i.val + 1
    rw [eEdge.symm_apply_apply]; rfl
  have hf_bij : G.IsBijectiveEdgeLabeling f := by
    rw [isBijectiveEdgeLabeling_iff, hedge_card]
    refine (?_ : Set.BijOn gSum Set.univ (Set.Icc 1 (m₀ + k))).comp
      eEdge.symm.bijective.bijOn_univ
    refine ⟨fun x _ ↦ ?_, fun x₁ _ x₂ _ hx ↦ ?_, fun t ht ↦ ?_⟩
    · rcases x with e' | i
      · have h1 : 1 ≤ f₀ e' := hf₀.one_le e'
        have h2 : f₀ e' ≤ m₀ := by simpa [hm₀] using hf₀.le_ncard_edgeSet e'
        change 1 ≤ f₀ e' ∧ f₀ e' ≤ m₀ + k
        exact ⟨h1, h2.trans (Nat.le_add_right m₀ k)⟩
      · have hi : i.val < k := i.isLt
        change 1 ≤ m₀ + i.val + 1 ∧ m₀ + i.val + 1 ≤ m₀ + k
        exact ⟨by omega, by omega⟩
    · rcases x₁ with e₁ | i₁ <;> rcases x₂ with e₂ | i₂
      · exact congrArg Sum.inl (hf₀.injective hx)
      · have hle : f₀ e₁ ≤ m₀ := by simpa [hm₀] using hf₀.le_ncard_edgeSet e₁
        change f₀ e₁ = m₀ + i₂.val + 1 at hx
        omega
      · have hle : f₀ e₂ ≤ m₀ := by simpa [hm₀] using hf₀.le_ncard_edgeSet e₂
        change m₀ + i₁.val + 1 = f₀ e₂ at hx
        omega
      · change m₀ + i₁.val + 1 = m₀ + i₂.val + 1 at hx
        exact congrArg Sum.inr (Fin.ext (by omega))
    · by_cases htm : t ≤ m₀
      · obtain ⟨e', he'⟩ := hf₀.exists_edge_eq ht.1 (by rw [hm₀]; exact htm)
        exact ⟨.inl e', Set.mem_univ _, he'⟩
      · obtain ⟨ht1, htk⟩ := ht
        refine ⟨.inr ⟨t - m₀ - 1, by omega⟩, Set.mem_univ _, ?_⟩
        change m₀ + (t - m₀ - 1) + 1 = t
        omega
  have hw_U : ∀ i : Fin k,
      G.inducedWeight f (eU i).val = G_U.inducedWeight f₀ (eU i) + (m₀ + i.val + 1) := fun i ↦ by
    rw [inducedWeight_eq_sum_neighborFinset, inducedWeight_eq_sum_neighborFinset]
    have hu_mem : u ∈ G.neighborFinset (eU i).val :=
      (mem_neighborFinset G _ _).mpr (hu (eU i).val (eU i).property).symm
    let au : G.neighborFinset (eU i).val := ⟨u, hu_mem⟩
    have hsum_er : ∑ w ∈ ((G.neighborFinset (eU i).val).attach).erase au,
        f ⟨s((eU i).val, w.val), G.mem_edgeSet.mpr ((mem_neighborFinset G _ _).mp w.property)⟩ =
        ∑ w ∈ (G_U.neighborFinset (eU i)).attach,
          f₀ ⟨s(eU i, w.val), G_U.mem_edgeSet.mpr
              ((mem_neighborFinset G_U _ _).mp w.property)⟩ := by
      symm
      refine Finset.sum_bij
        (fun w _ ↦ (⟨w.val.val, (mem_neighborFinset G _ _).mpr
          (show G.Adj (eU i).val w.val.val from (mem_neighborFinset G_U
              (eU i) w.val).mp w.property)⟩ :
          G.neighborFinset (eU i).val))
        (fun w _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ w.val.property (congrArg Subtype.val h),
          Finset.mem_attach _ _⟩)
        (fun _ _ _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborFinset (eU i).val ↦ x.val) h)))
        (fun w hw ↦ ?_)
        (fun w _ ↦ (hf_emb (eU i) w.val ((mem_neighborFinset G_U _ _).mp w.property)).symm)
      have hw_ne : w.val ≠ u := fun h ↦ Finset.ne_of_mem_erase hw (Subtype.ext h)
      have hadj : G_U.Adj (eU i) ⟨w.val, hw_ne⟩ := (mem_neighborFinset G _ _).mp w.property
      exact ⟨⟨⟨w.val, hw_ne⟩, (mem_neighborFinset G_U _ _).mpr hadj⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩
    rw [← Finset.add_sum_erase ((G.neighborFinset (eU i).val).attach) _ (Finset.mem_attach _ au),
      hsum_er, add_comm]
    congr 1
    exact (congrArg f (Subtype.ext Sym2.eq_swap)).trans (hf_star i)
  have hw_u : G.inducedWeight f u = k * m₀ + k * (k + 1) / 2 := by
    rw [inducedWeight_eq_sum_neighborFinset]
    have hsum_u : ∑ w ∈ (G.neighborFinset u).attach,
        f ⟨s(u, w.val), G.mem_edgeSet.mpr ((mem_neighborFinset G u w.val).mp w.property)⟩ =
        ∑ i : Fin k, (m₀ + i.val + 1) := by
      refine (Finset.sum_bij
        (fun i _ ↦ (⟨(eU i).val, (mem_neighborFinset G u _).mpr (hu (eU i).val (eU i).property)⟩ :
          G.neighborFinset u))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ eU.injective
          (Subtype.ext (congrArg (fun x : G.neighborFinset u ↦ x.val) h)))
        (fun w _ ↦ ⟨eU.symm ⟨w.val,
            ((mem_neighborFinset G u _).mp w.property).ne.symm⟩, Finset.mem_univ _,
          Subtype.ext (show (eU (eU.symm ⟨w.val, _⟩)).val = w.val from
            congrArg Subtype.val (eU.apply_symm_apply _))⟩)
        (fun i _ ↦ (hf_star i).symm)).symm
    have hsplit : ∑ i : Fin k, (m₀ + i.val + 1) =
        ∑ _ : Fin k, m₀ + ∑ i : Fin k, (i.val + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hsum_u, hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_fin_val_add_one_eq]
  have hw_U_lt_u : ∀ i : Fin k, G.inducedWeight f (eU i).val < G.inducedWeight f u := fun i ↦ by
    have hdeg_le : G_U.degree (eU i) ≤ k - 1 := by
      have hlt := G_U.degree_lt_card_verts (eU i); omega
    have hle_m₀ : G_U.inducedWeight f₀ (eU i) ≤ (k - 1) * m₀ := by
      rw [inducedWeight_eq_sum_neighborFinset]
      calc ∑ w ∈ (G_U.neighborFinset (eU i)).attach,
              f₀ ⟨s(eU i, w.val), G_U.mem_edgeSet.mpr ((mem_neighborFinset G_U
                  (eU i) w.val).mp w.property)⟩
          ≤ ∑ _ ∈ (G_U.neighborFinset (eU i)).attach, m₀ :=
            Finset.sum_le_sum fun w _ ↦ by
              have hle := hf₀.le_ncard_edgeSet
                ⟨s(eU i, w.val), G_U.mem_edgeSet.mpr ((mem_neighborFinset G_U
                    (eU i) w.val).mp w.property)⟩
              rwa [hm₀] at hle
        _ = G_U.degree (eU i) * m₀ := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]; rfl
        _ ≤ (k - 1) * m₀ := Nat.mul_le_mul_right m₀ hdeg_le
    have hle_km : G_U.inducedWeight f₀ (eU i) + m₀ ≤ k * m₀ := by
      calc G_U.inducedWeight f₀ (eU i) + m₀
          ≤ (k - 1) * m₀ + m₀ := Nat.add_le_add_right hle_m₀ m₀
        _ = (k - 1 + 1) * m₀ := by ring
        _ = k * m₀ := by rw [Nat.sub_add_cancel (by omega)]
    have htri_gt : k < k * (k + 1) / 2 := by
      obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self k).two_dvd
      have hmul : 2 * k < k * (k + 1) := by nlinarith
      rw [hq] at hmul ⊢
      omega
    calc G.inducedWeight f (eU i).val
        = (G_U.inducedWeight f₀ (eU i) + m₀) + (i.val + 1) := by
          rw [hw_U i, add_assoc, add_assoc]
      _ ≤ k * m₀ + k := Nat.add_le_add hle_km i.isLt
      _ < k * m₀ + k * (k + 1) / 2 := Nat.add_lt_add_left htri_gt (k * m₀)
      _ = G.inducedWeight f u := hw_u.symm
  refine ⟨f, hf_bij, fun a b hab ↦ ?_⟩
  by_cases hau : a = u <;> by_cases hbu : b = u
  · exact hau.trans hbu.symm
  · exfalso
    have hlt := hw_U_lt_u (eU.symm ⟨b, hbu⟩)
    have heq_b : (eU (eU.symm ⟨b, hbu⟩)).val = b := congrArg Subtype.val (eU.apply_symm_apply _)
    rw [heq_b, ← hab, hau] at hlt
    exact hlt.false
  · exfalso
    have hlt := hw_U_lt_u (eU.symm ⟨a, hau⟩)
    have heq_a : (eU (eU.symm ⟨a, hau⟩)).val = a := congrArg Subtype.val (eU.apply_symm_apply _)
    rw [heq_a, hab, hbu] at hlt
    exact hlt.false
  · have hstrict : StrictMono fun i : Fin k ↦ G.inducedWeight f (eU i).val := fun i j hij ↦ by
      dsimp only; rw [hw_U i, hw_U j]
      have hm := hmono_U hij.le; dsimp only at hm
      have hv : i.val < j.val := hij; omega
    have hij := hstrict.injective (by
      simpa only [Equiv.apply_symm_apply] using hab :
        G.inducedWeight f (eU (eU.symm ⟨a, hau⟩)).val =
          G.inducedWeight f (eU (eU.symm ⟨b, hbu⟩)).val)
    exact congrArg Subtype.val (eU.symm.injective hij)

/-- Every finite simple graph on at least `3` vertices whose maximum degree equals `|V| - 1` is
antimagic. -/
theorem isAntimagic_of_maxDegree_eq_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) (hmax : G.maxDegree = Fintype.card V - 1) :
    G.IsAntimagic := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  have hdeg : G.degree u = Fintype.card V - 1 := hu.symm.trans hmax
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G u v).mp hv)).symm, Finset.mem_univ v⟩
  have heq : G.neighborFinset u = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ← hdeg]; rfl)
  refine isAntimagic_of_exists_forall_adj (by simpa [Nat.card_eq_fintype_card] using hcard)
    ⟨u, fun v hv ↦ (mem_neighborFinset G u v).mp ?_⟩
  rw [heq]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩

private noncomputable def sumBotEdgeEquiv {V W : Type*} (G : SimpleGraph V) :
    G.edgeSet ≃ (G ⊕g (⊥ : SimpleGraph W)).edgeSet :=
  Equiv.ofBijective
    (fun ⟨e, he⟩ ↦ ⟨Sym2.map Sum.inl e, by
      induction e using Sym2.ind with
      | _ a b => exact (sum_adj_inl (H := (⊥ : SimpleGraph W))).mpr he⟩)
    ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦
      Subtype.ext (Sym2.map.injective Sum.inl_injective (congrArg Subtype.val h)),
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with vx | wx <;> rcases y with vy | wy
        · exact ⟨⟨s(vx, vy), (sum_adj_inl (H := (⊥ : SimpleGraph W))).mp he⟩, Subtype.ext rfl⟩
        · exact absurd he (by simp)
        · exact absurd he (by simp)
        · exact absurd he (by simp)⟩

/-- Adding at most one isolated vertex to an antimagic graph without isolated vertices preserves
antimagicness. -/
theorem isAntimagic_sum_bot_subsingleton {V W : Type*} {G : SimpleGraph V}
    [Finite G.edgeSet] [Subsingleton W] (hG : G.IsAntimagic)
    (hact : ∀ v : V, ∃ u : V, G.Adj v u) : (G ⊕g (⊥ : SimpleGraph W)).IsAntimagic := by
  classical
  obtain ⟨f, hf_bij, hf_inj⟩ := hG
  let H := G ⊕g (⊥ : SimpleGraph W)
  let eEquiv : G.edgeSet ≃ H.edgeSet := sumBotEdgeEquiv G
  have hedge_card : H.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eEquiv.symm
  let f' : H.EdgeLabeling ℕ := f ∘ eEquiv.symm
  have hf'_bij : H.IsBijectiveEdgeLabeling f' := by
    rw [isBijectiveEdgeLabeling_iff, hedge_card]
    exact hf_bij.comp eEquiv.symm.bijective.bijOn_univ
  have hf'_inl : ∀ v : V, H.inducedWeight f' (.inl v) = G.inducedWeight f v := fun v ↦ by
    rw [inducedWeight_def, inducedWeight_def]
    refine (Finset.sum_bij (fun e _ ↦ eEquiv e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ eEquiv.injective h) (fun e' he' ↦ ?_)
      (fun e _ ↦ (congrArg f (eEquiv.symm_apply_apply e)).symm)).symm
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rcases e with ⟨e, heG⟩
      induction e using Sym2.ind with
      | _ a b => exact ⟨(eEquiv _).property, Sym2.mem_map.mpr ⟨v, he.2, rfl⟩⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he'
      rcases e' with ⟨e', heH⟩
      induction e' using Sym2.ind with
      | _ x y =>
        rcases x with vx | wx <;> rcases y with vy | wy
        · refine ⟨⟨s(vx, vy), (sum_adj_inl (H := (⊥ : SimpleGraph W))).mp heH⟩, ?_,
            Subtype.ext rfl⟩
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          refine ⟨(sum_adj_inl (H := (⊥ : SimpleGraph W))).mp heH, ?_⟩
          rcases Sym2.mem_iff.mp he'.2 with h1 | h2
          · exact (Sum.inl_injective h1) ▸ Sym2.mem_mk_left vx vy
          · exact (Sum.inl_injective h2) ▸ Sym2.mem_mk_right vx vy
        · exact absurd heH (by simp [H])
        · exact absurd heH (by simp [H])
        · exact absurd heH (by simp [H])
  have hf'_inr : ∀ w : W, H.inducedWeight f' (.inr w) = 0 := fun w ↦
    inducedWeight_eq_zero_of_forall_not_adj f' fun z ↦ by
      rcases z with v | w' <;> simp [H]
  have hf_pos : ∀ v : V, 1 ≤ G.inducedWeight f v := fun v ↦ by
    obtain ⟨u, huv⟩ := hact v
    let e₀ : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr huv⟩
    let Iv : Finset G.edgeSet :=
      (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset
    have he₀ : e₀ ∈ Iv := by simp [Iv, e₀, G.mem_incidenceSet, huv]
    have hle : f e₀ ≤ G.inducedWeight f v := by
      rw [inducedWeight_def]
      exact Finset.single_le_sum (f := (f : G.edgeSet → ℕ)) (fun _ _ ↦ Nat.zero_le _) he₀
    exact (hf_bij.one_le e₀).trans hle
  refine ⟨f', hf'_bij, fun x y hxy ↦ ?_⟩
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
  · rw [hf'_inl, hf'_inl] at hxy; exact congrArg Sum.inl (hf_inj hxy)
  · rw [hf'_inl, hf'_inr] at hxy; have := hf_pos v₁; omega
  · rw [hf'_inr, hf'_inl] at hxy; have := hf_pos v₂; omega
  · exact congrArg Sum.inr (Subsingleton.elim w₁ w₂)

end UniversalAndBot

/-! ### 4. Monotone Regular Disjoint Sums and Clique Unions -/

section MonotoneRegularSum

private noncomputable def sigmaSumEdgeEquiv {ι : Type*} {V : ι → Type*}
    (K : ∀ i, SimpleGraph (V i)) :
    (sigmaSum K).edgeSet ≃ Σ i : ι, (K i).edgeSet :=
  (Equiv.ofBijective
    (fun ⟨i, ⟨e, he⟩⟩ ↦ (⟨Sym2.map (Sigma.mk i) e, by
      induction e using Sym2.ind with
      | _ u v => exact sigmaSum_adj_mk_same.mpr he⟩ : (sigmaSum K).edgeSet))
    ⟨fun ⟨i₁, ⟨e₁, _⟩⟩ ⟨i₂, ⟨e₂, _⟩⟩ h ↦ by
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hs : (s(⟨i₁, u₁⟩, ⟨i₁, v₁⟩) : Sym2 (Σ i, V i)) = s(⟨i₂, u₂⟩, ⟨i₂, v₂⟩) := by
            simpa only [Sym2.map_mk] using congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hi : i₁ = i₂ := congrArg Sigma.fst h1; subst hi
            have hu : u₁ = u₂ := eq_of_heq (Sigma.ext_iff.mp h1).2
            have hv : v₁ = v₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
            subst hu hv; rfl
          · have hi : i₁ = i₂ := congrArg Sigma.fst h1; subst hi
            have hu : u₁ = v₂ := eq_of_heq (Sigma.ext_iff.mp h1).2
            have hv : v₁ = u₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
            subst hu hv; exact Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap)),
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
        rw [mem_edgeSet, sigmaSum_adj] at he
        dsimp only at he
        rcases he with ⟨rfl, huv⟩
        exact ⟨⟨i, ⟨s(u, v), huv⟩⟩, Subtype.ext rfl⟩⟩).symm

/-- Disjoint sum of antimagic regular graphs with nondecreasing degrees `d q ≥ 2` is antimagic. -/
theorem isAntimagic_sigmaSum_of_isRegularOfDegree {p : ℕ} {V : Fin p → Type*}
    [∀ q, Finite (V q)] {K : ∀ q, SimpleGraph (V q)} [∀ q, (K q).LocallyFinite]
    {d : Fin p → ℕ} (hd_mono : Monotone d) (hd_two : ∀ q, 2 ≤ d q)
    (hreg : ∀ q, (K q).IsRegularOfDegree (d q)) (hant : ∀ q, (K q).IsAntimagic) :
    (sigmaSum K).IsAntimagic := by
  classical
  choose g hg using hant
  let g₀ : ∀ q : Fin p, (K q).edgeSet → ℕ := fun q e ↦ g q e
  let m : Fin p → ℕ := fun q ↦ (K q).edgeSet.ncard
  let a : Fin p → ℕ := fun q ↦ ∑ r ∈ Finset.univ.filter (· < q), m r
  have ha_step : ∀ {q₁ q₂ : Fin p}, q₁ < q₂ → a q₁ + m q₁ ≤ a q₂ := fun {q₁ q₂} hlt ↦ by
    have hsub : insert q₁ (Finset.univ.filter (· < q₁)) ⊆ Finset.univ.filter (· < q₂) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr').2.trans hlt⟩
    have hnot : q₁ ∉ Finset.univ.filter (· < q₁) := fun h ↦ (Finset.mem_filter.mp h).2.false
    calc a q₁ + m q₁ = ∑ r ∈ insert q₁ (Finset.univ.filter (· < q₁)), m r := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ a q₂ := Finset.sum_le_sum_of_subset hsub
  have ha_le_sum : ∀ q : Fin p, a q + m q ≤ ∑ r : Fin p, m r := fun q ↦ by
    have hnot : q ∉ Finset.univ.filter (· < q) := fun h ↦ (Finset.mem_filter.mp h).2.false
    calc a q + m q = ∑ r ∈ insert q (Finset.univ.filter (· < q)), m r := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ r : Fin p, m r := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  let eSigma := sigmaSumEdgeEquiv K
  have hedge_card : (sigmaSum K).edgeSet.ncard = ∑ q : Fin p, m q := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr eSigma, Nat.card_sigma]
    exact Finset.sum_congr rfl fun q _ ↦ Nat.card_coe_set_eq _
  let f : (sigmaSum K).EdgeLabeling ℕ := fun e ↦
    let ⟨q, eq⟩ := eSigma e
    a q + g₀ q eq
  have hf_bij : (sigmaSum K).IsBijectiveEdgeLabeling f := by
    rw [isBijectiveEdgeLabeling_iff, hedge_card]
    refine (?_ : Set.BijOn (fun x : Σ q : Fin p, (K q).edgeSet ↦ a x.1 + g₀ x.1 x.2)
        Set.univ (Set.Icc 1 (∑ q : Fin p, m q))).comp eSigma.bijective.bijOn_univ
    refine ⟨fun ⟨q, eq⟩ _ ↦ ?_, fun ⟨q₁, e₁⟩ _ ⟨q₂, e₂⟩ _ hx ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 : 1 ≤ g₀ q eq := (hg q).1.one_le eq
      have h2 : g₀ q eq ≤ m q := (hg q).1.le_ncard_edgeSet eq
      change 1 ≤ a q + g₀ q eq ∧ a q + g₀ q eq ≤ ∑ r, m r
      exact ⟨by omega, (Nat.add_le_add_left h2 (a q)).trans (ha_le_sum q)⟩
    · rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
      · have hstep := ha_step hlt
        have h1 : g₀ q₁ e₁ ≤ m q₁ := (hg q₁).1.le_ncard_edgeSet e₁
        have h2 : 1 ≤ g₀ q₂ e₂ := (hg q₂).1.one_le e₂
        dsimp at hx; omega
      · exact Sigma.ext rfl (heq_of_eq ((hg q₁).1.injective (Nat.add_left_cancel hx)))
      · have hstep := ha_step hgt
        have h1 : 1 ≤ g₀ q₁ e₁ := (hg q₁).1.one_le e₁
        have h2 : g₀ q₂ e₂ ≤ m q₂ := (hg q₂).1.le_ncard_edgeSet e₂
        dsimp at hx; omega
    · have hp : 0 < p := by
        by_contra hp0
        have hpz : p = 0 := by omega
        subst hpz
        have ht1 := ht.1; have ht2 := ht.2
        rw [Fin.sum_univ_zero] at ht2; omega
      let S : Finset (Fin p) := Finset.univ.filter fun q : Fin p ↦ a q < t
      have hSne : S.Nonempty := ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 : Finset.univ.filter (· < (⟨0, hp⟩ : Fin p)) = ∅ := by
          ext r; simp [Fin.lt_def]
        have ha0 : a ⟨0, hp⟩ = 0 := by simp [a, h0]
        have := ht.1; omega⟩⟩
      let q := S.max' hSne
      have haq_lt : a q < t := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hle_aqm : t ≤ a q + m q := by
        by_cases hlast : q.val + 1 = p
        · have hsub_le : Finset.univ ⊆ insert q (Finset.univ.filter (· < q)) := fun r _ ↦ by
            rcases lt_or_eq_of_le (show r ≤ q from Fin.le_def.mpr (by omega)) with hlt | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            · exact Finset.mem_insert_self _ _
          have hnot : q ∉ Finset.univ.filter (· < q) := fun h ↦ (Finset.mem_filter.mp h).2.false
          have hsum_eq : ∑ r : Fin p, m r = a q + m q := le_antisymm
            ((Finset.sum_le_sum_of_subset hsub_le).trans_eq
              (by rw [Finset.sum_insert hnot, add_comm]))
            (ha_le_sum q)
          linarith [ht.2]
        · let q' : Fin p := ⟨q.val + 1, by omega⟩
          have hq'_not : q' ∉ S := fun h ↦
            absurd (show q' ≤ q from S.le_max' q' h) (not_le_of_gt (Fin.lt_def.mpr (by simp [q'])))
          have ht_le : t ≤ a q' := not_lt.mp fun h ↦
            hq'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hfilt : Finset.univ.filter (· < q') = insert q (Finset.univ.filter (· < q)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.lt_def, Fin.ext_iff, q']; omega
          have hnot : q ∉ Finset.univ.filter (· < q) := fun h ↦ (Finset.mem_filter.mp h).2.false
          have haq' : a q' = a q + m q := by
            dsimp [a]; rw [hfilt, Finset.sum_insert hnot, add_comm]
          omega
      have hm : m q = (K q).edgeSet.ncard := rfl
      have hkm : t - a q ≤ (K q).edgeSet.ncard := by rw [← hm]; omega
      obtain ⟨eq, heq⟩ := (hg q).1.exists_edge_eq (k := t - a q) (by omega) hkm
      refine ⟨⟨q, eq⟩, Set.mem_univ _, ?_⟩
      change a q + g₀ q eq = t
      change g₀ q eq = t - a q at heq
      omega
  have hw_eq : ∀ (q : Fin p) (v : V q),
      (sigmaSum K).inducedWeight f ⟨q, v⟩ = d q * a q + (K q).inducedWeight (g q) v := fun q v ↦ by
    let _ : ∀ r : Fin p, Fintype (V r) := fun r ↦ Fintype.ofFinite (V r)
    rw [inducedWeight_eq_sum_neighborFinset, inducedWeight_eq_sum_neighborFinset]
    have hsum_eq : ∑ w ∈ ((K q).neighborFinset v).attach, (a q + g₀ q
        ⟨s(v, w.val), (K q).mem_edgeSet.mpr ((mem_neighborFinset (K q) v w.val).mp w.property)⟩) =
        ∑ w ∈ ((sigmaSum K).neighborFinset ⟨q, v⟩).attach, f
          ⟨s(⟨q, v⟩, w.val), (sigmaSum K).mem_edgeSet.mpr
            ((mem_neighborFinset (sigmaSum K) ⟨q, v⟩ w.val).mp w.property)⟩ := by
      refine Finset.sum_bij (fun w _ ↦
        (⟨⟨q, w.val⟩, (mem_neighborFinset _ _ _).mpr
          (sigmaSum_adj_mk_same.mpr ((mem_neighborFinset (K q) v w.val).mp w.property))⟩ :
          (sigmaSum K).neighborFinset ⟨q, v⟩))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2))
        (fun w _ ↦ by
          rcases w with ⟨⟨i, u⟩, hu⟩
          have hadj := (mem_neighborFinset _ _ _).mp hu
          rw [sigmaSum_adj] at hadj
          dsimp only at hadj
          rcases hadj with ⟨rfl, hvu⟩
          exact ⟨⟨u, (mem_neighborFinset _ _ _).mpr hvu⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun w _ ↦ by
          have hadj : (K q).Adj v w.val := (mem_neighborFinset (K q) v w.val).mp w.property
          change a q + g₀ q ⟨s(v, w.val), (K q).mem_edgeSet.mpr hadj⟩ =
            (fun x : Σ r : Fin p, (K r).edgeSet ↦ a x.1 + g₀ x.1 x.2)
              (eSigma (eSigma.symm ⟨q, ⟨s(v, w.val), (K q).mem_edgeSet.mpr hadj⟩⟩))
          rw [eSigma.apply_symm_apply])
    have hdeg : ((K q).neighborFinset v).card = d q := (hreg q).degree_eq v
    have hrhs : (∑ w ∈ ((K q).neighborFinset v).attach, (a q + g₀ q
        ⟨s(v, w.val), (K q).mem_edgeSet.mpr ((mem_neighborFinset (K q) v w.val).mp w.property)⟩)) =
        d q * a q + ∑ w ∈ ((K q).neighborFinset v).attach,
          g q ⟨s(v, w.val), (K q).mem_edgeSet.mpr ((mem_neighborFinset
              (K q) v w.val).mp w.property)⟩ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul, hdeg]
    exact hsum_eq.symm.trans hrhs
  have hlt_between : ∀ {q₁ q₂ : Fin p} (v₁ : V q₁) (v₂ : V q₂),
      q₁ < q₂ → (sigmaSum K).inducedWeight f ⟨q₁, v₁⟩ < (sigmaSum K).inducedWeight f ⟨q₂, v₂⟩ := by
    intro q₁ q₂ v₁ v₂ hq
    have h1_le : (K q₁).inducedWeight (g q₁) v₁ ≤ d q₁ * m q₁ := by
      rw [inducedWeight_eq_sum_neighborFinset]
      have hdeg1 : (K q₁).degree v₁ = d q₁ := (hreg q₁).degree_eq v₁
      calc ∑ w ∈ ((K q₁).neighborFinset v₁).attach,
              g q₁ ⟨s(v₁, w.val), (K q₁).mem_edgeSet.mpr ((mem_neighborFinset
                  (K q₁) v₁ w.val).mp w.property)⟩
          ≤ ∑ _ ∈ ((K q₁).neighborFinset v₁).attach, m q₁ :=
            Finset.sum_le_sum fun w _ ↦ (hg q₁).1.le_ncard_edgeSet _
        _ = (K q₁).degree v₁ * m q₁ := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]; rfl
        _ = d q₁ * m q₁ := by rw [hdeg1]
    have h2_ge : weightLowerBound (d q₂) ≤ (K q₂).inducedWeight (g q₂) v₂ := by
      rw [← (hreg q₂).degree_eq v₂]
      exact weightLowerBound_le_inducedWeight (hg q₂).1 v₂
    have hlb2 : 3 ≤ weightLowerBound (d q₂) :=
      (by decide : 3 ≤ weightLowerBound 2).trans (weightLowerBound_mono (hd_two q₂))
    have hstep : a q₁ + m q₁ ≤ a q₂ := ha_step hq
    have hd_le : d q₁ ≤ d q₂ := hd_mono hq.le
    have hupper : (sigmaSum K).inducedWeight f ⟨q₁, v₁⟩ ≤ d q₁ * a q₂ := by
      rw [hw_eq]
      calc d q₁ * a q₁ + (K q₁).inducedWeight (g q₁) v₁
          ≤ d q₁ * a q₁ + d q₁ * m q₁ := Nat.add_le_add_left h1_le _
        _ = d q₁ * (a q₁ + m q₁) := (Nat.mul_add _ _ _).symm
        _ ≤ d q₁ * a q₂ := Nat.mul_le_mul_left _ hstep
    have hmul : d q₁ * a q₂ ≤ d q₂ * a q₂ := Nat.mul_le_mul_right _ hd_le
    rw [hw_eq q₂ v₂]
    omega
  refine ⟨f, hf_bij, fun ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ heq ↦ ?_⟩
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_between v₁ v₂ hlt).ne
  · rw [hw_eq, hw_eq] at heq
    exact Sigma.ext rfl (heq_of_eq ((hg q₁).2 (Nat.add_left_cancel heq)))
  · exact absurd heq.symm (hlt_between v₂ v₁ hgt).ne

/-- Every disjoint union of complete graphs `K_{sz q}` of nondecreasing orders `3 ≤ sz 0 ≤ ⋯` is
antimagic. -/
theorem isAntimagic_sigmaSum_completeGraph {p : ℕ} {sz : Fin p → ℕ} (hmono : Monotone sz)
    (h3 : ∀ q, 3 ≤ sz q) :
    (sigmaSum (fun q : Fin p ↦ completeGraph (Fin (sz q)))).IsAntimagic :=
  isAntimagic_sigmaSum_of_isRegularOfDegree
    (d := fun q ↦ sz q - 1)
    (fun _ _ h ↦ Nat.sub_le_sub_right (hmono h) 1)
    (fun q ↦ by have := h3 q; omega)
    (fun q ↦ by simpa using IsRegularOfDegree.top (V := Fin (sz q)))
    (fun q ↦ isAntimagic_of_exists_forall_adj (by simpa using h3 q)
      ⟨⟨0, by have := h3 q; omega⟩, fun v hv ↦ (top_adj _ _).mpr hv.symm⟩)

end MonotoneRegularSum

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def cycleFourLabel : (cycleGraph 4).EdgeLabeling ℕ := by
  classical exact fun e ↦
    if e.val = s(0, 1) then 1
    else if e.val = s(1, 2) then 2
    else if e.val = s(2, 3) then 4
    else 3

private lemma cycleFourEdge_cases (e : (cycleGraph 4).edgeSet) :
    e.val = s(0, 1) ∨ e.val = s(1, 2) ∨ e.val = s(2, 3) ∨ e.val = s(3, 0) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab := (cycleGraph 4).mem_edgeSet.mp he
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
        exact Or.inl Sym2.eq_swap | exact Or.inr (Or.inl Sym2.eq_swap) |
        exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)) | exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))

private lemma cycleGraph_four_edgeSet_ncard : (cycleGraph 4).edgeSet.ncard = 4 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide

private lemma inducedWeight_cycleFourLabel (v : Fin 4) :
    (cycleGraph 4).inducedWeight cycleFourLabel v =
      match v with | 0 => 4 | 1 => 3 | 2 => 6 | 3 => 7 := by
  rw [inducedWeight_eq_sum_neighborFinset]
  have hsum : ∀ (u w : Fin 4) (hu : (cycleGraph 4).Adj v u) (hw : (cycleGraph 4).Adj v w),
      u ≠ w → (cycleGraph 4).neighborFinset v = {u, w} →
      (∑ x ∈ ((cycleGraph 4).neighborFinset v).attach,
        cycleFourLabel ⟨s(v, x.val), (cycleGraph 4).mem_edgeSet.mpr
          ((mem_neighborFinset (cycleGraph 4) v x.val).mp x.property)⟩) =
        cycleFourLabel ⟨s(v, u), (cycleGraph 4).mem_edgeSet.mpr hu⟩ +
          cycleFourLabel ⟨s(v, w), (cycleGraph 4).mem_edgeSet.mpr hw⟩ := by
    intro u w hu hw huw hpair
    let au : (cycleGraph 4).neighborFinset v := ⟨u, (mem_neighborFinset _ _ _).mpr hu⟩
    let aw : (cycleGraph 4).neighborFinset v := ⟨w, (mem_neighborFinset _ _ _).mpr hw⟩
    have hauw : au ≠ aw := fun h ↦ huw (congrArg Subtype.val h)
    have hattach : ((cycleGraph 4).neighborFinset v).attach = {au, aw} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff, au, aw]
      have hx' := hx; rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hx'; exact hx'
    rw [hattach, Finset.sum_pair hauw]
  fin_cases v
  · rw [hsum 1 3 (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [hsum 0 2 (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [hsum 1 3 (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [hsum 2 0 (by decide) (by decide) (by decide) (by decide)]; decide

/-- The `4`-cycle `C₄` (`2`-regular on `4` vertices, without any universal vertex) is antimagic. -/
theorem isAntimagic_cycleGraph_four : (cycleGraph 4).IsAntimagic := by
  refine ⟨cycleFourLabel, ⟨?_, fun u v huv ↦ ?_⟩⟩
  · rw [isBijectiveEdgeLabeling_iff, cycleGraph_four_edgeSet_ncard]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · rcases cycleFourEdge_cases e with h | h | h | h <;>
        simp [cycleFourLabel, h]
    · rcases cycleFourEdge_cases e₁ with h₁ | h₁ | h₁ | h₁ <;>
        rcases cycleFourEdge_cases e₂ with h₂ | h₂ | h₂ | h₂
      all_goals
        apply Subtype.ext
        simp only [cycleFourLabel, h₁, h₂] at heq
        first
        | exact absurd heq (by decide)
        | rw [h₁, h₂]
    · rcases hk with ⟨hk1, hk4⟩
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
      · exact ⟨⟨s(0, 1), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _,
          by simp [cycleFourLabel]⟩
      · exact ⟨⟨s(1, 2), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _,
          by simp [cycleFourLabel]⟩
      · exact ⟨⟨s(3, 0), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _,
          by simp [cycleFourLabel]⟩
      · exact ⟨⟨s(2, 3), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _,
          by simp [cycleFourLabel]⟩
  · rw [inducedWeight_cycleFourLabel u, inducedWeight_cycleFourLabel v] at huv
    fin_cases u <;> fin_cases v <;> first | rfl | exact absurd huv (by decide)

/-- The `3`-vertex disconnected graph `K₂ ⊕ K₁` is not antimagic, demonstrating sharpness of both
connectedness in `AntimagicConjecture` and antimagicness of `G` in
`isAntimagic_sum_bot_subsingleton`. -/
theorem not_isAntimagic_sum_completeGraph_fin_two_unit :
    ¬ (completeGraph (Fin 2) ⊕g (⊥ : SimpleGraph Unit)).IsAntimagic := by
  rintro ⟨f, _, hinj⟩
  let G := completeGraph (Fin 2) ⊕g (⊥ : SimpleGraph Unit)
  have h01 : G.Adj (.inl 0) (.inl 1) := sum_adj_inl.mpr (by decide)
  have hl0 : G.IsLeaf (.inl 0) := ⟨.inl 1, h01, fun w hw ↦ by
    rcases w with i | u
    · fin_cases i
      · exact absurd (sum_adj_inl.mp hw) (by decide)
      · rfl
    · exact absurd hw (by simp [G])⟩
  have hl1 : G.IsLeaf (.inl 1) := ⟨.inl 0, h01.symm, fun w hw ↦ by
    rcases w with i | u
    · fin_cases i
      · rfl
      · exact absurd (sum_adj_inl.mp hw) (by decide)
    · exact absurd hw (by simp [G])⟩
  have heq : G.inducedWeight f (.inl 0) = G.inducedWeight f (.inl 1) :=
    (inducedWeight_of_isLeaf f hl0 h01).trans
      ((congrArg f (Subtype.ext Sym2.eq_swap)).trans (inducedWeight_of_isLeaf f hl1 h01.symm).symm)
  exact absurd (hinj heq) (by decide)

end Witnesses

end SimpleGraph

