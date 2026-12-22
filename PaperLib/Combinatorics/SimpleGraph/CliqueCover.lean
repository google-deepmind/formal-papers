module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectPolytope

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Clique Coverings, Complete-Join Chromatic Additivity, and Critical Induction

This module develops clique-covering invariants, complete-join chromatic additivity, and
hereditary induction to vertex-critical graphs with connected complements:

1. **Clique coverings and clique cover number** (`PaperLib.SimpleGraph.IsCliqueCoverable`,
   `PaperLib.SimpleGraph.cliqueCoverNumber`): `k`-clique-coverability `Gᶜ.Colorable k` and the
   clique cover number `θ(G) = Gᶜ.chromaticNumber`, bridging to
   `PaperLib.SimpleGraph.IsCliquePartition` and establishing `α(G) ≤ θ(G)`, monotonicity,
   isomorphism invariance, finiteness, and witnesses.
2. **Complete-join chromatic additivity & hereditary critical induction**
   (`PaperLib.SimpleGraph.chromaticNumber_eq_add_of_isCompleteBetween`,
   `PaperLib.SimpleGraph.exists_finset_induce_isVertexCritical_of_finite`,
   `PaperLib.SimpleGraph.induction_on_critical_connected_compl`): chromatic number adds across a
   complete
   join (`G.IsCompleteBetween A B`), every finite graph contains a vertex-critical induced subgraph
   of the same chromatic number, and any property preserved by chromatic-number-preserving
   supersets and nonempty complete joins reduces to vertex-critical graphs with connected
   complement.

## Main declarations

- `PaperLib.SimpleGraph.IsCliqueCoverable`, `PaperLib.SimpleGraph.cliqueCoverNumber`:
  clique-covering predicate and clique cover number `θ(G) : ℕ∞`, with `_def`, `@[simp]` `_iff`,
  clique-partition equivalence, monotonicity, isomorphism invariance, and
  `indepNum_le_cliqueCoverNumber`.
- `PaperLib.SimpleGraph.colorable_add_of_union_eq_univ`,
  `PaperLib.SimpleGraph.chromaticNumber_eq_add_of_isCompleteBetween`,
  `PaperLib.SimpleGraph.toNat_chromaticNumber_eq_add_of_isCompleteBetween`: additivity of
  chromatic number across complete joins.
- `PaperLib.SimpleGraph.exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl`:
  disconnected complement yields a nonempty complete join decomposition.
- `PaperLib.SimpleGraph.exists_finset_induce_isVertexCritical_of_finite`,
  `PaperLib.SimpleGraph.exists_induce_isVertexCritical_of_finite`: extraction of a
  vertex-critical induced subgraph preserving chromatic number.
- `PaperLib.SimpleGraph.induction_on_critical_connected_compl_of_nonempty`,
  `PaperLib.SimpleGraph.induction_on_critical_connected_compl`: hereditary induction principle
  reducing to vertex-critical induced subgraphs with connected complement.

## References

* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Clique Coverings and Clique Cover Number -/

section CliqueCovering

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **`k`-clique-coverable** if its vertex set can be partitioned into `k`
cliques (equivalently, its complement `Gᶜ` is `k`-colorable). -/
@[expose]
def IsCliqueCoverable (G : SimpleGraph V) (k : ℕ) : Prop := Gᶜ.Colorable k

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCliqueCoverable`. -/
lemma isCliqueCoverable_def (G : SimpleGraph V) (k : ℕ) :
    (IsCliqueCoverable G) k = Gᶜ.Colorable k := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCliqueCoverable`. -/
@[simp, grind =]
theorem isCliqueCoverable_iff {k : ℕ} : IsCliqueCoverable G k ↔ Gᶜ.Colorable k := Iff.rfl

/-- A graph `G` is `k`-clique-coverable if and only if it admits a partition into `k` cliques. -/
theorem isCliqueCoverable_iff_exists_isCliquePartition (G : SimpleGraph V) (k : ℕ) :
    (IsCliqueCoverable G) k ↔ ∃ P : Fin k → Set V, (IsCliquePartition G) P :=
  colorable_compl_iff_exists_isCliquePartition G k

/-- Clique coverability is upward monotone in the number of cliques. -/
theorem IsCliqueCoverable.mono {k l : ℕ} (h : IsCliqueCoverable G k) (hkl : k ≤ l) :
    (IsCliqueCoverable G) l := Colorable.mono hkl h

/-- Graph isomorphisms preserve `k`-clique-coverability. -/
theorem Iso.isCliqueCoverable_iff (e : G ≃g H) {k : ℕ} :
    (IsCliqueCoverable G) k ↔ IsCliqueCoverable H k := colorable_congr e.compl

/-- Every `k`-clique-coverable graph has independence number at most `k`. -/
theorem IsCliqueCoverable.indepNum_le {k : ℕ} (h : IsCliqueCoverable G k) : G.indepNum ≤ k := by
  obtain ⟨P, hP⟩ := (isCliqueCoverable_iff_exists_isCliquePartition G k).mp h
  exact indepNum_le_of_isCliquePartition hP

/-- The **clique cover number** `θ(G) : ℕ∞` of `G`, defined as `Gᶜ.chromaticNumber`. -/
@[expose]
noncomputable def cliqueCoverNumber (G : SimpleGraph V) : ℕ∞ := Gᶜ.chromaticNumber

/-- Definitional expansion of `PaperLib.SimpleGraph.cliqueCoverNumber`. -/
lemma cliqueCoverNumber_def (G : SimpleGraph V) :
    (cliqueCoverNumber G) = Gᶜ.chromaticNumber := rfl

/-- `G.cliqueCoverNumber ≤ k` if and only if `G` is `k`-clique-coverable. -/
theorem cliqueCoverNumber_le_iff_isCliqueCoverable {k : ℕ} :
    (cliqueCoverNumber G) ≤ k ↔ IsCliqueCoverable G k := chromaticNumber_le_iff_colorable

/-- Every finite simple graph has finite clique cover number. -/
theorem cliqueCoverNumber_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    (cliqueCoverNumber G) ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩

/-- A finite simple graph is clique-coverable by `G.cliqueCoverNumber.toNat` cliques. -/
theorem isCliqueCoverable_toNat_cliqueCoverNumber [Finite V] (G : SimpleGraph V) :
    (IsCliqueCoverable G) (cliqueCoverNumber G).toNat := by
  rw [← cliqueCoverNumber_le_iff_isCliqueCoverable,
    ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite G)]

/-- The independence number of any graph is at most its clique cover number. -/
theorem indepNum_le_cliqueCoverNumber (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) ≤ (cliqueCoverNumber G) := by
  rw [cliqueCoverNumber_def, ← cliqueNum_compl]; exact Gᶜ.cliqueNum_le_chromaticNumber

/-- Graph isomorphisms preserve the clique cover number. -/
theorem Iso.cliqueCoverNumber_eq (e : G ≃g H) : cliqueCoverNumber G = cliqueCoverNumber H :=
  chromaticNumber_congr e.compl

/-- On `Fin 2`, the complete graph `K₂` has clique cover number `1`. -/
theorem cliqueCoverNumber_top_fin_two : cliqueCoverNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [cliqueCoverNumber_def, compl_top, chromaticNumber_bot]

/-- On `Fin 2`, the empty graph `⊥` has clique cover number `2`. -/
theorem cliqueCoverNumber_bot_fin_two : cliqueCoverNumber (⊥ : SimpleGraph (Fin 2)) = 2 := by
  rw [cliqueCoverNumber_def, compl_bot, chromaticNumber_top]; simp

/-- Non-vacuity witness for `PaperLib.SimpleGraph.IsCliqueCoverable` on a nontrivial vertex
type. -/
theorem exists_nontrivial_isCliqueCoverable :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), (IsCliqueCoverable G) 1 := by
  refine ⟨Fin 2, inferInstance, ⊤, ?_⟩
  rw [← cliqueCoverNumber_le_iff_isCliqueCoverable, cliqueCoverNumber_top_fin_two]; simp

/-- Non-tautology witness for `PaperLib.SimpleGraph.IsCliqueCoverable` on a nontrivial vertex
type. -/
theorem exists_nontrivial_not_isCliqueCoverable :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ IsCliqueCoverable G 1 := by
  refine ⟨Fin 2, inferInstance, ⊥, ?_⟩
  rw [← cliqueCoverNumber_le_iff_isCliqueCoverable, cliqueCoverNumber_bot_fin_two]; decide

end CliqueCovering

/-! ### 2. Complete-Join Chromatic Additivity and Critical Connected-Complement Induction -/

section CriticalInduction

variable {V : Type*}

/-- If `A ∪ B = Set.univ`, `G.induce A` is `k₁`-colorable, and `G.induce B` is `k₂`-colorable,
then `G` is `(k₁ + k₂)`-colorable. -/
theorem colorable_add_of_union_eq_univ {G : SimpleGraph V} {A B : Set V} {k₁ k₂ : ℕ}
    (huniv : A ∪ B = Set.univ)
    (hA : (G.induce A).Colorable k₁) (hB : (G.induce B).Colorable k₂) :
    G.Colorable (k₁ + k₂) := by
  classical
  obtain ⟨c₁⟩ := hA; obtain ⟨c₂⟩ := hB
  have hmemB : ∀ {v : V}, v ∉ A → v ∈ B := fun {v} hv ↦
    (huniv ▸ Set.mem_univ v : v ∈ A ∪ B).resolve_left hv
  refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ A then (c₁ ⟨v, hv⟩).castAdd k₂
    else (c₂ ⟨v, hmemB hv⟩).natAdd k₁) ?_⟩
  intro u v huv; split_ifs with hu hv hv
  · exact (Fin.castAdd_injective k₁ k₂).ne (c₁.valid huv)
  · intro h; have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := (c₁ ⟨u, hu⟩).isLt; omega
  · intro h; have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := (c₁ ⟨v, hv⟩).isLt; omega
  · exact (Fin.natAdd_injective k₂ k₁).ne (c₂.valid huv)

/-- Chromatic number additivity across a complete join: if `A ∪ B = Set.univ` and
`G.IsCompleteBetween A B`, then `G.chromaticNumber = (G.induce A).chromaticNumber +
(G.induce B).chromaticNumber`. -/
theorem chromaticNumber_eq_add_of_isCompleteBetween {G : SimpleGraph V} {A B : Set V}
    (huniv : A ∪ B = Set.univ) (hcomp : G.IsCompleteBetween A B) :
    G.chromaticNumber = (G.induce A).chromaticNumber + (G.induce B).chromaticNumber := by
  refine le_antisymm ?_ ?_
  · by_cases hA : (G.induce A).chromaticNumber = ⊤
    · simp [hA]
    · by_cases hB : (G.induce B).chromaticNumber = ⊤
      · simp [hB]
      · obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hA
        obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hB
        rw [← hk₁, ← hk₂, ← Nat.cast_add, chromaticNumber_le_iff_colorable]
        exact colorable_add_of_union_eq_univ huniv
          (chromaticNumber_le_iff_colorable.mp hk₁.symm.le)
          (chromaticNumber_le_iff_colorable.mp hk₂.symm.le)
  · by_cases hG : G.chromaticNumber = ⊤
    · simp [hG]
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hG
      obtain ⟨c⟩ : G.Colorable k := chromaticNumber_le_iff_colorable.mp hk.symm.le
      classical
      let SA : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ v ∈ A, c v = i
      let SB : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ v ∈ B, c v = i
      have hdisj : Disjoint SA SB := Finset.disjoint_left.mpr fun _ hiA hiB ↦ by
        obtain ⟨u, huA, rfl⟩ := (Finset.mem_filter.mp hiA).2
        obtain ⟨v, hvB, hvEq⟩ := (Finset.mem_filter.mp hiB).2
        exact c.valid (hcomp huA hvB) hvEq.symm
      have hcol : ∀ (X : Set V) (SX : Finset (Fin k)),
          (∀ v ∈ X, c v ∈ SX) → (G.induce X).Colorable SX.card := fun X SX hSX ↦ by
        let e := Fintype.equivFinOfCardEq (Fintype.card_coe SX)
        exact ⟨Coloring.mk (fun x ↦ e ⟨c x.val, hSX x.val x.property⟩) fun hxy heq ↦
          c.valid hxy (congrArg Subtype.val (e.injective heq))⟩
      have hcolA := hcol A SA fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩
      have hcolB := hcol B SB fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩
      have hsum : SA.card + SB.card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ (SA ∪ SB)).trans_eq (Fintype.card_fin k)
      calc (G.induce A).chromaticNumber + (G.induce B).chromaticNumber
          ≤ (SA.card : ℕ∞) + (SB.card : ℕ∞) :=
            add_le_add hcolA.chromaticNumber_le hcolB.chromaticNumber_le
        _ = ((SA.card + SB.card : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
        _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hsum
        _ = G.chromaticNumber := hk

/-- `ENat.toNat` chromatic number additivity across a complete join on a finite vertex type. -/
theorem toNat_chromaticNumber_eq_add_of_isCompleteBetween [Finite V] {G : SimpleGraph V}
    {A B : Set V} (huniv : A ∪ B = Set.univ) (hcomp : G.IsCompleteBetween A B) :
    G.chromaticNumber.toNat =
      (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat := by
  have hfin : ∀ X : Set V, (G.induce X).chromaticNumber ≠ ⊤ := fun X ↦ by
    have := Fintype.ofFinite X
    exact chromaticNumber_ne_top_iff_exists.mpr
      ⟨Fintype.card X, (G.induce X).colorable_of_fintype⟩
  rw [chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp, ENat.toNat_add (hfin A) (hfin B)]

/-- If `V` is nonempty and `Gᶜ` is disconnected, then `V` partitions into two nonempty subsets
`A, B` with `G.IsCompleteBetween A B`. -/
theorem exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl [Nonempty V]
    {G : SimpleGraph V} (hnc : ¬ Gᶜ.Connected) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      G.IsCompleteBetween A B := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let A : Set V := {v : V | Gᶜ.Reachable v₀ v}
  have hBne : Aᶜ.Nonempty := by
    by_contra hBe; rw [Set.not_nonempty_iff_eq_empty] at hBe
    refine hnc (Connected.mk fun u v ↦ ?_)
    have hmem : ∀ w : V, w ∈ A := fun w ↦ by_contra fun hw ↦ by
      have : w ∈ Aᶜ := hw; rw [hBe] at this; exact this
    exact (hmem u).symm.trans (hmem v)
  refine ⟨A, Aᶜ, ⟨v₀, Reachable.refl v₀⟩, hBne, disjoint_compl_right,
    Set.union_compl_self A, fun u hu v hv ↦ by_contra fun hnadj ↦
      hv (hu.trans (Adj.reachable ⟨fun h ↦ hv (h ▸ hu), hnadj⟩))⟩

private def isoInduceEraseOfComplSingleton [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
  invFun y := ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
    (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every finite simple graph `G` has a finite subset `S : Finset V` whose induced subgraph has
the same chromatic number as `G` and is `G.chromaticNumber.toNat`-vertex-critical. -/
theorem exists_finset_induce_isVertexCritical_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      (G.induce (S : Set V)).chromaticNumber = G.chromaticNumber ∧
      (G.induce (S : Set V)).IsVertexCritical G.chromaticNumber.toNat := by
  classical
  have := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hP : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧
      (G.induce (S : Set V)).chromaticNumber = G.chromaticNumber :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      rw [Finset.coe_univ]; exact chromaticNumber_congr (induceUnivIso G)⟩
  obtain ⟨S, hScard, hSch⟩ := Nat.find_spec hP
  refine ⟨S, hSch, hSch.trans (ENat.natCast_toNat hne_top).symm, fun v ↦ ?_⟩
  rw [chromaticNumber_congr (isoInduceEraseOfComplSingleton S v), ENat.natCast_toNat hne_top]
  refine lt_of_le_of_ne (chromaticNumber_mono_of_hom (Embedding.induce _).toHom) fun heq ↦ ?_
  have hlt : (S.erase v.val).card < Nat.find hP := by
    rw [Finset.card_erase_of_mem v.property, hScard]; have :=
        Finset.card_pos.mpr ⟨v.val, v.property⟩; omega
  exact Nat.find_min hP hlt ⟨S.erase v.val, rfl, heq⟩

/-- Every finite simple graph `G` contains an induced subgraph `G.induce S` that is
`G.chromaticNumber.toNat`-vertex-critical. -/
theorem exists_induce_isVertexCritical_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, (G.induce S).IsVertexCritical G.chromaticNumber.toNat := by
  obtain ⟨S, _, hcrit⟩ := exists_finset_induce_isVertexCritical_of_finite G
  exact ⟨S, hcrit⟩

private def isoInduceImage [DecidableEq V] (G : SimpleGraph V) {T : Finset V}
    (S₀ : Finset (T : Set V)) :
    (G.induce (T : Set V)).induce (S₀ : Set (T : Set V)) ≃g
      G.induce ((S₀.image Subtype.val : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_image_of_mem Subtype.val x.property⟩
  invFun y :=
    ⟨⟨y.val, by obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property; exact hx ▸ x.property⟩, by
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp y.property
      exact (Subtype.ext hEq : x = ⟨y.val, _⟩) ▸ hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Hereditary induction principle reducing a property `P` of nonempty finite induced subgraphs of
`G` to vertex-critical induced subgraphs with connected complements, provided `P` is preserved by
(a) chromatic-number-preserving supersets and (b) nonempty complete joins. -/
theorem induction_on_critical_connected_compl_of_nonempty [DecidableEq V] (G : SimpleGraph V)
    (P : Finset V → Prop)
    (hmono : ∀ ⦃S T : Finset V⦄, S ⊆ T →
      (G.induce (S : Set V)).chromaticNumber = (G.induce (T : Set V)).chromaticNumber →
      P S → P T)
    (hjoin : ∀ ⦃A B : Finset V⦄, Disjoint A B → A.Nonempty → B.Nonempty →
      G.IsCompleteBetween (A : Set V) (B : Set V) → P A → P B → P (A ∪ B))
    (hcrit : ∀ ⦃S : Finset V⦄,
      (G.induce (S : Set V)).IsVertexCritical (G.induce (S : Set V)).chromaticNumber.toNat →
      (G.induce (S : Set V))ᶜ.Connected → P S) :
    ∀ T : Finset V, T.Nonempty → P T := by
  classical
  have haux : ∀ n : ℕ, ∀ T : Finset V, T.card = n → T.Nonempty → P T := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTcard hTne
      obtain ⟨S₀, hS₀ch, hS₀crit⟩ :=
        exists_finset_induce_isVertexCritical_of_finite (G.induce (T : Set V))
      let S : Finset V := S₀.image Subtype.val
      have hST : S ⊆ T := fun _ hv ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.property
      let eS := isoInduceImage G S₀
      have hSch : (G.induce (S : Set V)).chromaticNumber =
          (G.induce (T : Set V)).chromaticNumber :=
        (chromaticNumber_congr eS.symm).trans hS₀ch
      refine hmono hST hSch ?_
      by_cases hconn : (G.induce (S : Set V))ᶜ.Connected
      · exact hcrit (hSch ▸ hS₀crit.of_iso eS) hconn
      · have hSne : S.Nonempty := by_contra fun hSe ↦ by
          rw [Finset.not_nonempty_iff_eq_empty] at hSe
          have hch0 : (G.induce (T : Set V)).chromaticNumber = 0 := by
            rw [← hSch, hSe, Finset.coe_empty, chromaticNumber_eq_zero_iff]; exact inferInstance
          obtain ⟨v, hv⟩ := hTne; exact (chromaticNumber_eq_zero_iff.mp hch0).false ⟨v, hv⟩
        have : Nonempty (S : Set V) := hSne.to_subtype
        obtain ⟨A₀, B₀, hA₀ne, hB₀ne, hABdisj, hABuniv, hABcomp⟩ :=
          exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl hconn
        let A : Finset V := S.filter fun v ↦ ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ A₀
        let B : Finset V := S.filter fun v ↦ ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ B₀
        have hAne : A.Nonempty := by
          obtain ⟨⟨v, hv⟩, hA⟩ := hA₀ne
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, hA⟩⟩
        have hBne : B.Nonempty := by
          obtain ⟨⟨v, hv⟩, hB⟩ := hB₀ne
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, hB⟩⟩
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hvA hvB ↦
          Set.disjoint_left.mp hABdisj (Finset.mem_filter.mp hvA).2.2
            (Finset.mem_filter.mp hvB).2.2
        have hunion : A ∪ B = S := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, A, B]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
          have hU : (⟨v, hv⟩ : S) ∈ A₀ ∪ B₀ := hABuniv ▸ Set.mem_univ _
          exact hU.elim (fun h ↦ Or.inl ⟨hv, hv, h⟩) (fun h ↦ Or.inr ⟨hv, hv, h⟩)
        have hcomp : G.IsCompleteBetween (A : Set V) (B : Set V) := fun _ hu _ hv ↦
          hABcomp (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2
        have hcardAB : A.card + B.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, ← hTcard]
          exact Finset.card_le_card hST
        rw [← hunion]
        exact hjoin hdisj hAne hBne hcomp
          (ih A.card (by have := hBne.card_pos; omega) A rfl hAne)
          (ih B.card (by have := hAne.card_pos; omega) B rfl hBne)
  exact fun T hTne ↦ haux T.card T rfl hTne

/-- Global specialization of
`PaperLib.SimpleGraph.induction_on_critical_connected_compl_of_nonempty` to `Finset.univ` on a
nonempty `Fintype`. -/
theorem induction_on_critical_connected_compl [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (P : Finset V → Prop)
    (hmono : ∀ ⦃S T : Finset V⦄, S ⊆ T →
      (G.induce (S : Set V)).chromaticNumber = (G.induce (T : Set V)).chromaticNumber →
      P S → P T)
    (hjoin : ∀ ⦃A B : Finset V⦄, Disjoint A B → A.Nonempty → B.Nonempty →
      G.IsCompleteBetween (A : Set V) (B : Set V) → P A → P B → P (A ∪ B))
    (hcrit : ∀ ⦃S : Finset V⦄,
      (G.induce (S : Set V)).IsVertexCritical (G.induce (S : Set V)).chromaticNumber.toNat →
      (G.induce (S : Set V))ᶜ.Connected → P S) :
    P Finset.univ :=
  induction_on_critical_connected_compl_of_nonempty G P hmono hjoin hcrit Finset.univ
    Finset.univ_nonempty

end CriticalInduction

end PaperLib.SimpleGraph
