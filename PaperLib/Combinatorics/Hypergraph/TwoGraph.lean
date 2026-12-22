module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Graph

import Mathlib.Tactic.Ring

/-!
# Two-Graphs, Seidel Switching, and Vertex Rooting

Combinatorial, algebraic, and first-order theory of **two-graphs**, **Seidel switching**, and
**vertex rooting** on `TauCeti.UniformHypergraph`, `SimpleGraph`, and `FirstOrder.Language`:
1. Complementation (`edgeCompl`) and subtype induction (`subtypeInduce`).
2. Two-graphs (`IsTwoGraph`) and closure under `empty`, `complete`, `edgeCompl`, `induce`,
   `IsInducedEmbed`, `subtypeInduce`, `Iso`, and `ZMod 2` four-set parity.
3. Seidel switching (`SimpleGraph.seidelSwitch`, `IsSeidelSwitchingEquiv`) and associated
   two-graphs (`adjIndicator`, `toTwoGraph`, triple parity, `toTwoGraph_compl`, invariance).
4. Cut coboundary (`exists_eq_add_of_triple_sum_zero`), rooting (`descendantGraph`,
   `IsTwoGraph.toTwoGraph_descendantGraph`), `isTwoGraph_iff_exists_toTwoGraph`, and
   `SimpleGraph.toTwoGraph_eq_iff_isSeidelSwitchingEquiv`.
5. First-order bridge (`FirstOrder.Language.threeGraph`, `edge3`, `threeGraphStructure`,
   `Iso.toThreeGraphEquiv`, `IsInducedEmbed.toThreeGraphEmbedding`).
6. Non-vacuity witnesses on `Fin 4` and `Fin 3`.
-/

@[expose] public section

open Finset

private lemma zmod2_eq_zero_or_one (w : ZMod 2) : w = 0 ∨ w = 1 := by
  fin_cases w <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_add_self (w : ZMod 2) : w + w = 0 := by
  rcases zmod2_eq_zero_or_one w with rfl | rfl <;> decide

/-! ### 1. Hypergraph complementation and subtype induction -/

namespace TauCeti.UniformHypergraph

section Compl
variable {r : ℕ} {U V : Type*}

/-- The **complement** `H.edgeCompl` of an `r`-uniform hypergraph `H` on a finite vertex type `V`:
its hyperedges are the `r`-element subsets of `V` not belonging to `H.edges`. -/
def edgeCompl [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) : UniformHypergraph r V where
  edges := univ.powersetCard r \ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_sdiff.mp he).1).2

lemma edgeCompl_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) : H.edgeCompl =
    ⟨univ.powersetCard r \ H.edges, fun _ he ↦ (mem_powersetCard.mp (mem_sdiff.mp he).1).2⟩ := by
  rfl

lemma edges_edgeCompl [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.edgeCompl.edges = univ.powersetCard r \ H.edges := by rfl

@[simp, grind =] lemma mem_edgeCompl_edges_iff [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {e : Finset V} :
    e ∈ H.edgeCompl.edges ↔ #e = r ∧ e ∉ H.edges := by simp [edges_edgeCompl, mem_powersetCard]

/-- Taking the hypergraph complement twice recovers `H`. -/
@[simp, grind =] lemma edgeCompl_edgeCompl [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.edgeCompl.edgeCompl = H := by
  ext e; by_cases her : #e = r
  · simp [her]
  · simp only [mem_edgeCompl_edges_iff, her, false_and, false_iff]
    exact fun h ↦ her (H.edge_card e h)

@[simp, grind =] lemma edgeCompl_empty [Fintype V] [DecidableEq V] :
    (empty r V).edgeCompl = complete r V := by ext; simp

@[simp, grind =] lemma edgeCompl_complete [Fintype V] [DecidableEq V] :
    (complete r V).edgeCompl = empty r V := by ext; simp

/-- Partition of `r`-subsets between `H` and `H.edgeCompl`. -/
theorem card_edges_compl_add_card_edges [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    #H.edgeCompl.edges + #H.edges = (Fintype.card V).choose r := by
  rw [edges_edgeCompl, card_sdiff_add_card_eq_card H.edges_subset_powersetCard,
    card_powersetCard, card_univ]

lemma edges_induce_compl [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    (H.edgeCompl.induce S).edges = S.powersetCard r \ (H.induce S).edges := by
  ext; simp only [mem_induce_edges_iff, mem_edgeCompl_edges_iff, mem_sdiff, mem_powersetCard]; tauto

/-- On any `S : Finset V`, `#(H.edgeCompl.induce S).edges + #(H.induce S).edges = (#S).choose r`. -/
theorem card_edges_induce_compl_add [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) : #(H.edgeCompl.induce S).edges + #(H.induce S).edges = (#S).choose r := by
  have hsub : (H.induce S).edges ⊆ S.powersetCard r := fun e he ↦ mem_powersetCard.mpr
    ⟨(mem_induce_edges_iff.mp he).2, H.edge_card e (mem_induce_edges_iff.mp he).1⟩
  rw [edges_induce_compl, card_sdiff_add_card_eq_card hsub, card_powersetCard]

/-- Pushing forward along `φ : U ≃ V` commutes with hypergraph complementation. -/
theorem mapEquiv_compl [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (φ : U ≃ V) (F : UniformHypergraph r U) :
    F.edgeCompl.mapEquiv φ = (F.mapEquiv φ).edgeCompl := by ext; simp

/-- An isomorphism `φ : F.Iso H` induces an isomorphism `F.edgeCompl.Iso H.edgeCompl`. -/
def Iso.compl [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.edgeCompl.Iso H.edgeCompl where
  toEquiv := φ.toEquiv
  mem_edges_iff _ he := by simp [he]

@[simp] lemma Iso.compl_toEquiv [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    φ.compl.toEquiv = φ.toEquiv := by rfl

@[simp] lemma Iso.compl_apply [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) (u : U) :
    φ.compl u = φ u := by rfl

end Compl

section SubtypeInduce

variable {r : ℕ} {V : Type*}

private lemma map_preimage_subtype {p : V → Prop} {e : Finset V} (hp : ∀ x ∈ e, p x) :
    (e.preimage Subtype.val Subtype.val_injective.injOn).map
      (Function.Embedding.subtype p) = e := by
  ext x; simp only [mem_map, mem_preimage, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hp x hx, hx, rfl⟩⟩

/-- The subtype-induced `r`-uniform subhypergraph `H.subtypeInduce p` on `{v : V // p v}`. -/
noncomputable def subtypeInduce (H : UniformHypergraph r V) (p : V → Prop) :
    UniformHypergraph r {v : V // p v} := by
  classical
  refine ⟨(H.edges.filter fun e ↦ ∀ x ∈ e, p x).image
    fun e ↦ e.preimage Subtype.val Subtype.val_injective.injOn, fun f hf ↦ ?_⟩
  rcases mem_image.mp hf with ⟨e, he, rfl⟩
  rcases mem_filter.mp he with ⟨heH, hp⟩
  have hmap : (e.preimage Subtype.val Subtype.val_injective.injOn).map
      (Function.Embedding.subtype p) = e := by
    ext x; simp only [mem_map, mem_preimage, Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hp x hx, hx, rfl⟩⟩
  rw [← card_map (Function.Embedding.subtype p), hmap, H.edge_card e heH]

@[simp, grind =] lemma mem_induceSubtype_edges_iff {H : UniformHypergraph r V} {p : V → Prop}
    {f : Finset {v : V // p v}} :
    f ∈ (H.subtypeInduce p).edges ↔ f.map (Function.Embedding.subtype p) ∈ H.edges := by
  classical
  change f ∈ (H.edges.filter fun e ↦ ∀ x ∈ e, p x).image
    (fun e ↦ e.preimage Subtype.val Subtype.val_injective.injOn) ↔ _
  simp only [mem_image, mem_filter]
  refine ⟨fun ⟨e, ⟨heH, hp⟩, hfe⟩ ↦ hfe ▸ (map_preimage_subtype hp).symm ▸ heH,
    fun hf ↦ ⟨f.map (Function.Embedding.subtype p),
      ⟨hf, fun x hx ↦ by rcases mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property⟩, ?_⟩⟩
  ext ⟨x, hx⟩; simp only [mem_preimage, mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, hmem, hax⟩ ↦ by subst hax; exact hmem, fun hmem ↦ ⟨x, hx, hmem, rfl⟩⟩

/-- Under `[DecidableEq V]`, `Subtype.val` is an induced embedding of `H.subtypeInduce p` in `H`. -/
theorem isInducedEmbed_induceSubtype_val [DecidableEq V] (H : UniformHypergraph r V)
    (p : V → Prop) : (H.subtypeInduce p).IsInducedEmbed H Subtype.val :=
  isInducedEmbed_iff.mpr ⟨Subtype.val_injective, fun _ _ ↦ by
    rw [mem_induceSubtype_edges_iff, map_eq_image]; rfl⟩

end SubtypeInduce

/-! ### 2. Two-graphs and closure properties -/

section TwoGraph

variable {U V : Type*}

/-- A `3`-uniform hypergraph `H` on `V` is a **two-graph** (`H.IsTwoGraph`) if every `4`-element
subset `S : Finset V` contains an even number of hyperedges of `H` (without `[DecidableEq V]`). -/
def IsTwoGraph (H : UniformHypergraph 3 V) : Prop :=
  ∀ S : Finset V, #S = 4 → Even (Nat.card {e : H.edges // (e.val : Set V) ⊆ (S : Set V)})

lemma isTwoGraph_def (H : UniformHypergraph 3 V) : H.IsTwoGraph =
    ∀ S : Finset V, #S = 4 → Even (Nat.card {e : H.edges // (e.val : Set V) ⊆ (S : Set V)}) := by
        rfl

lemma isTwoGraph_iff {H : UniformHypergraph 3 V} : H.IsTwoGraph ↔
    ∀ S : Finset V, #S = 4 → Even (Nat.card {e : H.edges // (e.val : Set V) ⊆ (S : Set V)}) :=
        Iff.rfl

private lemma natCard_edges_subset_eq_card_induce [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) :
    Nat.card {e : H.edges // (e.val : Set V) ⊆ (S : Set V)} = #(H.induce S).edges := by
  have hequiv : {e : H.edges // (e.val : Set V) ⊆ (S : Set V)} ≃ (H.induce S).edges :=
    ⟨fun x ↦ ⟨x.val.val, mem_induce_edges_iff.mpr ⟨x.val.property, Finset.coe_subset.mp
        x.property⟩⟩,
      fun y ↦ ⟨⟨y.val, (mem_induce_edges_iff.mp y.property).1⟩,
        Finset.coe_subset.mpr (mem_induce_edges_iff.mp y.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Under `[DecidableEq V]`, `H.IsTwoGraph` iff `#(H.induce S).edges` is even whenever `#S = 4`. -/
@[grind =] lemma isTwoGraph_iff_induce [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsTwoGraph ↔ ∀ S : Finset V, #S = 4 → Even #(H.induce S).edges := by
  simp_rw [isTwoGraph_iff, natCard_edges_subset_eq_card_induce]

/-- The empty `3`-uniform hypergraph on any vertex type is a two-graph. -/
@[simp] theorem isTwoGraph_empty : (empty 3 V).IsTwoGraph := by
  classical
  rw [isTwoGraph_iff_induce]; intro S _
  rw [show ((empty 3 V).induce S).edges = ∅ by ext; simp]; simp

/-- The complete `3`-uniform hypergraph on any finite vertex type is a two-graph. -/
@[simp] theorem isTwoGraph_complete [Fintype V] : (complete 3 V).IsTwoGraph := by
  classical
  rw [isTwoGraph_iff_induce]; intro S hS
  rw [show ((complete 3 V).induce S).edges = S.powersetCard 3 by
    ext; simp [mem_powersetCard, and_comm], card_powersetCard, hS]; decide

/-- `H.edgeCompl` is a two-graph iff `H` is a two-graph
(`#(H.edgeCompl.induce S).edges + ... = 4`). -/
@[simp, grind =] theorem isTwoGraph_compl_iff [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} : H.edgeCompl.IsTwoGraph ↔ H.IsTwoGraph := by
  simp only [isTwoGraph_iff_induce]; refine forall₂_congr fun S hS ↦ ?_
  have hsum := H.card_edges_induce_compl_add S
  rw [hS, show Nat.choose 4 3 = 4 by decide] at hsum; simp only [Nat.even_iff]; omega

/-- Any induced subhypergraph along `f : U → V` of a two-graph `H` is a two-graph. -/
theorem IsInducedEmbed.isTwoGraph [DecidableEq V] {F : UniformHypergraph 3 U}
    {H : UniformHypergraph 3 V} {f : U → V} (hf : F.IsInducedEmbed H f) (hH : H.IsTwoGraph) :
    F.IsTwoGraph := by
  classical
  rw [isTwoGraph_iff_induce] at hH ⊢
  rcases isInducedEmbed_iff.mp hf with ⟨hinj, hiff⟩
  intro S hS
  have hbij : #(F.induce S).edges = #(H.induce (S.image f)).edges := by
    refine card_bij (fun e _ ↦ e.image f)
      (fun e he ↦ mem_induce_edges_iff.mpr
        ⟨(hiff (F.edge_card e (mem_induce_edges_iff.mp he).1)).mp (mem_induce_edges_iff.mp he).1,
          image_subset_image (mem_induce_edges_iff.mp he).2⟩)
      (fun e₁ _ e₂ _ hEq ↦ by
        ext u; constructor <;> intro hu
        · rcases mem_image.mp (hEq ▸ mem_image_of_mem f hu) with ⟨u', hu', hfu⟩
          exact hinj hfu ▸ hu'
        · rcases mem_image.mp (hEq.symm ▸ mem_image_of_mem f hu) with ⟨u', hu', hfu⟩
          exact hinj hfu ▸ hu')
      (fun e' he' ↦ ?_)
    rcases mem_induce_edges_iff.mp he' with ⟨he'H, he'Sub⟩
    let e : Finset U := S.filter fun u ↦ f u ∈ e'
    have himg : e.image f = e' := by
      ext v; simp only [e, mem_image, mem_filter]
      refine ⟨fun ⟨u, ⟨_, hfu⟩, huv⟩ ↦ huv ▸ hfu, fun hv ↦ ?_⟩
      rcases mem_image.mp (he'Sub hv) with ⟨u, huS, huv⟩; exact ⟨u, ⟨huS, huv.symm ▸ hv⟩, huv⟩
    have hecard : #e = 3 := by
      have h := H.edge_card e' he'H; rwa [← himg, card_image_of_injective e hinj] at h
    exact ⟨e, mem_induce_edges_iff.mpr ⟨(hiff hecard).mpr (himg ▸ he'H), filter_subset _ _⟩, himg⟩
  rw [hbij]; exact hH (S.image f) (by rwa [card_image_of_injective S hinj])

/-- Isomorphism preserves and reflects the two-graph property. -/
theorem Iso.isTwoGraph_iff {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V}
    (φ : F.Iso H) : F.IsTwoGraph ↔ H.IsTwoGraph := by
  classical
  exact ⟨fun hF ↦ φ.symm.isInducedEmbed.isTwoGraph hF, fun hH ↦ φ.isInducedEmbed.isTwoGraph hH⟩

@[simp, grind =] theorem isTwoGraph_mapEquiv_iff (φ : U ≃ V) (F : UniformHypergraph 3 U) :
    (F.mapEquiv φ).IsTwoGraph ↔ F.IsTwoGraph := (F.isoMapEquiv φ).isTwoGraph_iff.symm

/-- Any subtype-induced subhypergraph `H.subtypeInduce p` of a two-graph `H` is a two-graph. -/
theorem IsTwoGraph.induceSubtype {H : UniformHypergraph 3 V} (hH : H.IsTwoGraph)
    (p : V → Prop) : (H.subtypeInduce p).IsTwoGraph := by
  classical exact (H.isInducedEmbed_induceSubtype_val p).isTwoGraph hH

/-- Inducing a two-graph `H` on `T : Finset V` preserves evenness on every `4`-subset `S ⊆ T`. -/
theorem IsTwoGraph.induce [DecidableEq V] {H : UniformHypergraph 3 V} (hH : H.IsTwoGraph)
    {T S : Finset V} (hST : S ⊆ T) (hS : #S = 4) : Even #((H.induce T).induce S).edges := by
  rw [induce_induce, inter_eq_right.mpr hST]; exact isTwoGraph_iff_induce.mp hH S hS

private lemma triple_distinct [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c} : Finset V) ≠ {a, b, d} ∧ ({a, b, c} : Finset V) ≠ {a, c, d} ∧
    ({a, b, c} : Finset V) ≠ {b, c, d} ∧ ({a, b, d} : Finset V) ≠ {a, c, d} ∧
    ({a, b, d} : Finset V) ≠ {b, c, d} ∧ ({a, c, d} : Finset V) ≠ {b, c, d} := by
  have ne_of {s t : Finset V} {x : V} (hx : x ∈ s) (hnx : x ∉ t) : s ≠ t := fun h ↦ hnx (h ▸ hx)
  exact ⟨ne_of (x := c) (by simp) (by simp [hac.symm, hbc.symm, hcd]),
    ne_of (x := b) (by simp) (by simp [hab.symm, hbc, hbd]),
    ne_of (x := a) (by simp) (by simp [hab, hac, had]),
    ne_of (x := b) (by simp) (by simp [hab.symm, hbc, hbd]),
    ne_of (x := a) (by simp) (by simp [hab, hac, had]),
    ne_of (x := a) (by simp) (by simp [hab, hac, had])⟩

/-- **Four-set `ZMod 2` parity characterization of two-graphs**: under `[DecidableEq V]`, `H` is a
two-graph iff on every four pairwise distinct vertices the four `ZMod 2` triple indicators sum to
`0`. -/
theorem isTwoGraph_iff_zmod2_four_sum [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsTwoGraph ↔
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (if ({a, b, c} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
        (if ({a, b, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
        (if ({a, c, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
        (if ({b, c, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) = 0 := by
  rw [isTwoGraph_iff_induce]
  have hind_sum {a b c d : V}
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      ((#(H.induce {a, b, c, d}).edges : ℕ) : ZMod 2) =
        (if ({a, b, c} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
        (if ({a, b, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
        (if ({a, c, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
        (if ({b, c, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) := by
    rcases triple_distinct hab hac had hbc hbd hcd with ⟨h12, h13, h14, h23, h24, h34⟩
    have hpow : ({a, b, c, d} : Finset V).powersetCard 3 =
        {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} := by
      symm; refine eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
      · simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact mem_powersetCard.mpr
          ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto,
           by simp [hab, hac, had, hbc, hbd, hcd]⟩
      · rw [card_powersetCard,
          show #({a, b, c, d} : Finset V) = 4 by simp [hab, hac, had, hbc, hbd, hcd]]
        simp [h12, h13, h14, h23, h24, h34]
    have hfilt : (H.induce {a, b, c, d}).edges =
        (({a, b, c, d} : Finset V).powersetCard 3).filter (· ∈ H.edges) := by
      ext e; simp only [mem_induce_edges_iff, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨he, hsub⟩ ↦ ⟨⟨hsub, H.edge_card e he⟩, he⟩, fun ⟨⟨hsub, _⟩, he⟩ ↦ ⟨he, hsub⟩⟩
    rw [hfilt, hpow, card_eq_sum_ones, sum_filter, sum_insert (by simp [h12, h13, h14]),
      sum_insert (by simp [h23, h24]), sum_insert (by simp [h34]), sum_singleton]
    push_cast; ring
  refine ⟨fun hH a b c d hab hac had hbc hbd hcd ↦ ?_, fun hsum S hS ↦ ?_⟩
  · rw [← hind_sum hab hac had hbc hbd hcd, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (hH {a, b, c, d} (by simp [hab, hac, had, hbc, hbd, hcd]))
  · rcases card_eq_succ.mp hS with ⟨a, t₁, ha, rfl, ht₁⟩
    rcases card_eq_succ.mp ht₁ with ⟨b, t₂, hb, rfl, ht₂⟩
    rcases card_eq_succ.mp ht₂ with ⟨c, t₃, hc, rfl, ht₃⟩
    rcases card_eq_one.mp ht₃ with ⟨d, rfl⟩
    simp only [mem_insert, mem_singleton, not_or] at ha hb hc
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff,
      hind_sum ha.1 ha.2.1 ha.2.2 hb.1 hb.2 hc]
    exact hsum a b c d ha.1 ha.2.1 ha.2.2 hb.1 hb.2 hc

/-- On a two-graph `H`, the four `ZMod 2` triple indicators on four distinct vertices sum to `0`. -/
theorem IsTwoGraph.zmod2_four_sum_eq_zero [DecidableEq V] {H : UniformHypergraph 3 V}
    (hH : H.IsTwoGraph) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (if ({a, b, c} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
    (if ({a, b, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
    (if ({a, c, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) +
    (if ({b, c, d} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) = 0 :=
  isTwoGraph_iff_zmod2_four_sum.mp hH a b c d hab hac had hbc hbd hcd

end TwoGraph

end TauCeti.UniformHypergraph

/-! ### 3. Seidel switching and the two-graph of a simple graph -/

namespace SimpleGraph

section SeidelSwitching

variable {V : Type*}

/-- **Seidel switching** of a simple graph `G` with respect to a vertex subset `U : Set V`:
adjacencies inside `U` and outside `U` are preserved, while adjacencies crossing between `U` and
`Uᶜ` are complemented. -/
def seidelSwitch (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ U ↔ v ∈ U) ↔ G.Adj u v)
  symm := ⟨fun u v h ↦ ⟨h.1.symm, iff_comm.trans (h.2.trans (G.adj_comm u v))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma seidelSwitch_def (G : SimpleGraph V) (U : Set V) (u v : V) :
    (G.seidelSwitch U).Adj u v = (u ≠ v ∧ ((u ∈ U ↔ v ∈ U) ↔ G.Adj u v)) := by rfl

@[simp, grind =] lemma seidelSwitch_adj {G : SimpleGraph V} {U : Set V} {u v : V} :
    (G.seidelSwitch U).Adj u v ↔ u ≠ v ∧ ((u ∈ U ↔ v ∈ U) ↔ G.Adj u v) := Iff.rfl

@[simp, grind =] lemma seidelSwitch_empty (G : SimpleGraph V) : G.seidelSwitch ∅ = G := by
  ext u v; simp only [seidelSwitch_adj, Set.mem_empty_iff_false, iff_self, true_iff]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

@[simp, grind =] lemma seidelSwitch_univ (G : SimpleGraph V) : G.seidelSwitch Set.univ = G := by
  ext u v; simp only [seidelSwitch_adj, Set.mem_univ, iff_self, true_iff]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

@[simp] lemma seidelSwitch_compl_set (G : SimpleGraph V) (U : Set V) :
    G.seidelSwitch Uᶜ = G.seidelSwitch U := by ext u v; simp [not_iff_not]

/-- Seidel switching commutes with graph complementation. -/
theorem seidelSwitch_compl_graph (G : SimpleGraph V) (U : Set V) :
    Gᶜ.seidelSwitch U = (G.seidelSwitch U)ᶜ := by
  ext u v; simp only [seidelSwitch_adj, compl_adj]; by_cases huv : u = v <;> simp [huv]; tauto

/-- Composition of Seidel switchings corresponds to `symmDiff` of vertex subsets. -/
@[simp, grind =] theorem seidelSwitch_seidelSwitch (G : SimpleGraph V) (U₁ U₂ : Set V) :
    (G.seidelSwitch U₁).seidelSwitch U₂ = G.seidelSwitch (symmDiff U₁ U₂) := by
  ext u v; simp only [seidelSwitch_adj, Set.mem_symmDiff]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    by_cases hu1 : u ∈ U₁ <;> by_cases hv1 : v ∈ U₁ <;>
      by_cases hu2 : u ∈ U₂ <;> by_cases hv2 : v ∈ U₂ <;> simp [hu1, hv1, hu2, hv2]

/-- **Seidel switching equivalence** (`G₁.IsSeidelSwitchingEquiv G₂`): `G₂ = G₁.seidelSwitch U`
for some `U : Set V`. -/
def IsSeidelSwitchingEquiv (G₁ G₂ : SimpleGraph V) : Prop := ∃ U : Set V, G₂ = G₁.seidelSwitch U

lemma isSeidelSwitchingEquiv_def (G₁ G₂ : SimpleGraph V) :
    G₁.IsSeidelSwitchingEquiv G₂ = ∃ U : Set V, G₂ = G₁.seidelSwitch U := by rfl

@[simp, grind =] lemma isSeidelSwitchingEquiv_iff {G₁ G₂ : SimpleGraph V} :
    G₁.IsSeidelSwitchingEquiv G₂ ↔ ∃ U : Set V, G₂ = G₁.seidelSwitch U := Iff.rfl

lemma isSeidelSwitchingEquiv_refl (G : SimpleGraph V) : G.IsSeidelSwitchingEquiv G :=
  ⟨∅, (G.seidelSwitch_empty).symm⟩

lemma IsSeidelSwitchingEquiv.symm {G₁ G₂ : SimpleGraph V}
    (h : G₁.IsSeidelSwitchingEquiv G₂) : G₂.IsSeidelSwitchingEquiv G₁ := by
  rcases h with ⟨U, rfl⟩
  exact ⟨U, by rw [seidelSwitch_seidelSwitch, symmDiff_self, Set.bot_eq_empty, seidelSwitch_empty]⟩

lemma IsSeidelSwitchingEquiv.trans {G₁ G₂ G₃ : SimpleGraph V}
    (h₁ : G₁.IsSeidelSwitchingEquiv G₂) (h₂ : G₂.IsSeidelSwitchingEquiv G₃) :
    G₁.IsSeidelSwitchingEquiv G₃ := by
  rcases h₁ with ⟨U₁, rfl⟩; rcases h₂ with ⟨U₂, rfl⟩
  exact ⟨symmDiff U₁ U₂, seidelSwitch_seidelSwitch G₁ U₁ U₂⟩

/-- `SimpleGraph.IsSeidelSwitchingEquiv` is an equivalence relation on `SimpleGraph V`. -/
theorem isSeidelSwitchingEquiv_equivalence : Equivalence (@IsSeidelSwitchingEquiv V) :=
  ⟨isSeidelSwitchingEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma IsSeidelSwitchingEquiv.compl {G₁ G₂ : SimpleGraph V}
    (h : G₁.IsSeidelSwitchingEquiv G₂) : G₁ᶜ.IsSeidelSwitchingEquiv G₂ᶜ := by
  rcases h with ⟨U, rfl⟩; exact ⟨U, (G₁.seidelSwitch_compl_graph U).symm⟩

end SeidelSwitching

section ToTwoGraph

variable {V : Type*}

/-- The `ZMod 2` **adjacency indicator** `G.adjIndicator x y` (`1` if `G.Adj x y`, `0` otherwise),
defined without `[DecidableRel G.Adj]`. -/
noncomputable def adjIndicator (G : SimpleGraph V) (x y : V) : ZMod 2 :=
  @ite (ZMod 2) (G.Adj x y) (Classical.propDecidable _) 1 0

lemma adjIndicator_def (G : SimpleGraph V) (x y : V) :
    G.adjIndicator x y = @ite (ZMod 2) (G.Adj x y) (Classical.propDecidable _) 1 0 := by rfl

lemma adjIndicator_eq_ite (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.adjIndicator x y = if G.Adj x y then 1 else 0 := by rw [adjIndicator_def]; split_ifs <;> rfl

@[simp, grind =] lemma adjIndicator_eq_one_iff {G : SimpleGraph V} {x y : V} :
    G.adjIndicator x y = 1 ↔ G.Adj x y := by rw [adjIndicator_def]; split_ifs <;> simp_all

@[simp, grind =] lemma adjIndicator_eq_zero_iff {G : SimpleGraph V} {x y : V} :
    G.adjIndicator x y = 0 ↔ ¬ G.Adj x y := by rw [adjIndicator_def]; split_ifs <;> simp_all

lemma adjIndicator_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.adjIndicator x y = 1 := adjIndicator_eq_one_iff.mpr h

lemma adjIndicator_of_not_adj {G : SimpleGraph V} {x y : V} (h : ¬ G.Adj x y) :
    G.adjIndicator x y = 0 := adjIndicator_eq_zero_iff.mpr h

@[simp] lemma adjIndicator_self (G : SimpleGraph V) (x : V) : G.adjIndicator x x = 0 :=
  adjIndicator_of_not_adj (G.loopless.irrefl x)

lemma adjIndicator_comm (G : SimpleGraph V) (x y : V) :
    G.adjIndicator x y = G.adjIndicator y x := by
  by_cases h : G.Adj x y
  · rw [adjIndicator_of_adj h, adjIndicator_of_adj h.symm]
  · rw [adjIndicator_of_not_adj h, adjIndicator_of_not_adj (fun h' ↦ h h'.symm)]

@[simp] lemma adjIndicator_bot (x y : V) : (⊥ : SimpleGraph V).adjIndicator x y = 0 :=
  adjIndicator_of_not_adj (by simp)

lemma adjIndicator_compl (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    Gᶜ.adjIndicator x y = G.adjIndicator x y + 1 := by
  by_cases h : G.Adj x y
  · rw [adjIndicator_of_adj h, adjIndicator_of_not_adj (by simp [h])]; decide
  · rw [adjIndicator_of_not_adj h, adjIndicator_of_adj (by simp [hxy, h])]; decide

/-- The **associated two-graph** `G.toTwoGraph : TauCeti.UniformHypergraph 3 V` of a simple graph
`G` on finite `V`: the `3`-subsets `t : Finset V` spanning an odd number of edges of `G`. -/
noncomputable def toTwoGraph [Fintype V] (G : SimpleGraph V) : TauCeti.UniformHypergraph 3 V := by
  classical
  exact ⟨(univ.powersetCard 3).filter fun t ↦
    Odd (Nat.card {e : Sym2 V // e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ t}),
    fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

lemma mem_toTwoGraph_edges_iff [Fintype V] {G : SimpleGraph V} {t : Finset V} :
    t ∈ G.toTwoGraph.edges ↔
      #t = 3 ∧ Odd (Nat.card {e : Sym2 V // e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ t}) := by
  classical
  change t ∈ (univ.powersetCard 3).filter _ ↔ _
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]

private lemma card_edges_in_triple [DecidableEq V] (G : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((Nat.card {e : Sym2 V // e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ ({x, y, z} : Finset V)} : ℕ) :
      ZMod 2) = G.adjIndicator x y + G.adjIndicator x z + G.adjIndicator y z := by
  classical
  let P : Finset (Sym2 V) := {s(x, y), s(x, z), s(y, z)}
  have hequiv : {e : Sym2 V // e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ ({x, y, z} : Finset V)} ≃
      (P.filter fun e ↦ e ∈ G.edgeSet) :=
    ⟨fun ⟨e, heG, het⟩ ↦ ⟨e, mem_filter.mpr ⟨by
        induction e using Sym2.ind with | _ a b =>
          have ha := het a (Sym2.mem_mk_left a b); have hb := het b (Sym2.mem_mk_right a b)
          have hab : a ≠ b := G.ne_of_adj heG
          simp only [mem_insert, mem_singleton] at ha hb
          simp only [P, mem_insert, mem_singleton, Sym2.eq_iff]
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> tauto, heG⟩⟩,
      fun ⟨e, he⟩ ↦ ⟨e, (mem_filter.mp he).2, fun v hv ↦ by
        have heP := (mem_filter.mp he).1; simp only [P, mem_insert, mem_singleton] at heP
        rcases heP with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hv <;>
          simp only [mem_insert, mem_singleton] <;> tauto⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_eq_sum_ones, sum_filter]
  dsimp only [P]
  rw [sum_insert (by simp [hxy, hxz, hyz]), sum_insert (by simp [hxy, hxz]), sum_singleton]
  simp only [mem_edgeSet]; push_cast
  rw [adjIndicator_eq_ite, adjIndicator_eq_ite, adjIndicator_eq_ite]; ring

/-- **`ZMod 2` triple-sum characterization** of `G.toTwoGraph` on pairwise distinct `x, y, z`. -/
theorem mem_toTwoGraph_edges_triple_iff_zmod2 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges ↔
      G.adjIndicator x y + G.adjIndicator x z + G.adjIndicator y z = 1 := by
  rw [mem_toTwoGraph_edges_iff]
  simp only [show #({x, y, z} : Finset V) = 3 by simp [hxy, hxz, hyz], true_and]
  have hodd (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
    rw [Nat.odd_iff]; have hval : (m : ZMod 2).val = m % 2 := ZMod.val_natCast (n := 2) m
    exact ⟨fun h ↦ @ZMod.val_injective 2 _ (m : ZMod 2) 1 (by rw [hval, h]; rfl),
      fun h ↦ by rw [← hval, h]; rfl⟩
  rw [hodd, card_edges_in_triple G hxy hxz hyz]

/-- Decidable `if`-indicator version of `mem_toTwoGraph_edges_triple_iff_zmod2`. -/
theorem mem_toTwoGraph_edges_triple_iff_ite_zmod2 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges ↔
      (if G.Adj x y then (1 : ZMod 2) else 0) + (if G.Adj x z then (1 : ZMod 2) else 0) +
      (if G.Adj y z then (1 : ZMod 2) else 0) = 1 := by
  rw [mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz,
    adjIndicator_eq_ite, adjIndicator_eq_ite, adjIndicator_eq_ite]

lemma toTwoGraph_indicator_eq_zmod2 [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (if ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges then (1 : ZMod 2) else 0) =
      G.adjIndicator x y + G.adjIndicator x z + G.adjIndicator y z := by
  have hiff := G.mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz
  by_cases hm : ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges
  · simp only [hm, ↓reduceIte, hiff.mp hm]
  · simp only [hm, ↓reduceIte]
    rcases zmod2_eq_zero_or_one
        (G.adjIndicator x y + G.adjIndicator x z + G.adjIndicator y z) with h0 | h1
    · exact h0.symm
    · exact absurd (hiff.mpr h1) hm

private lemma zmod2_three_odd_iff {a b c : ZMod 2} {P Q R : Prop}
    (ha : a = 1 ↔ P) (hb : b = 1 ↔ Q) (hc : c = 1 ↔ R) :
    a + b + c = 1 ↔
      (P ∧ Q ∧ R) ∨ (P ∧ ¬ Q ∧ ¬ R) ∨ (¬ P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R) := by
  rw [← ha, ← hb, ← hc]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

/-- Boolean parity characterization of `G.toTwoGraph` on pairwise distinct `x, y, z`:
`{x, y, z} ∈ G.toTwoGraph.edges` iff `1` or `3` of `{x, y}, {x, z}, {y, z}` are edges of `G`. -/
theorem mem_toTwoGraph_edges_triple_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges ↔
      (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∨ (G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) ∨
      (¬ G.Adj x y ∧ G.Adj x z ∧ ¬ G.Adj y z) ∨ (¬ G.Adj x y ∧ ¬ G.Adj x z ∧ G.Adj y z) :=
  (mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz).trans <|
    zmod2_three_odd_iff adjIndicator_eq_one_iff adjIndicator_eq_one_iff adjIndicator_eq_one_iff

/-- For every simple graph `G` on a finite vertex type `V`, `G.toTwoGraph` is a two-graph. -/
@[simp] theorem isTwoGraph_toTwoGraph [Fintype V] (G : SimpleGraph V) :
    G.toTwoGraph.IsTwoGraph := by
  classical
  rw [TauCeti.UniformHypergraph.isTwoGraph_iff_zmod2_four_sum]
  intro a b c d hab hac had hbc hbd hcd
  rw [G.toTwoGraph_indicator_eq_zmod2 hab hac hbc, G.toTwoGraph_indicator_eq_zmod2 hab had hbd,
    G.toTwoGraph_indicator_eq_zmod2 hac had hcd, G.toTwoGraph_indicator_eq_zmod2 hbc hbd hcd]
  rw [show
    (G.adjIndicator a b + G.adjIndicator a c + G.adjIndicator b c) +
    (G.adjIndicator a b + G.adjIndicator a d + G.adjIndicator b d) +
    (G.adjIndicator a c + G.adjIndicator a d + G.adjIndicator c d) +
    (G.adjIndicator b c + G.adjIndicator b d + G.adjIndicator c d) =
    (G.adjIndicator a b + G.adjIndicator a b) + (G.adjIndicator a c + G.adjIndicator a c) +
    (G.adjIndicator a d + G.adjIndicator a d) + (G.adjIndicator b c + G.adjIndicator b c) +
    (G.adjIndicator b d + G.adjIndicator b d) + (G.adjIndicator c d + G.adjIndicator c d) by ring]
  simp [zmod2_add_self]

@[simp] theorem toTwoGraph_bot [Fintype V] :
    (⊥ : SimpleGraph V).toTwoGraph = TauCeti.UniformHypergraph.empty 3 V := by
  classical
  ext t; by_cases ht : #t = 3
  · rcases card_eq_three.mp ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz]; simp
  · simp only [TauCeti.UniformHypergraph.edges_empty, notMem_empty, iff_false]
    exact fun h ↦ ht ((⊥ : SimpleGraph V).toTwoGraph.edge_card t h)

/-- Complementing a simple graph complements its associated two-graph. -/
@[simp] theorem toTwoGraph_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Gᶜ.toTwoGraph = G.toTwoGraph.edgeCompl := by
  ext t; by_cases ht : #t = 3
  · rcases card_eq_three.mp ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff,
      mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz,
      mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz,
      G.adjIndicator_compl hxy, G.adjIndicator_compl hxz, G.adjIndicator_compl hyz]
    simp only [ht, true_and]
    rw [show G.adjIndicator x y + 1 + (G.adjIndicator x z + 1) + (G.adjIndicator y z + 1) =
      (G.adjIndicator x y + G.adjIndicator x z + G.adjIndicator y z) + (1 + 1 + 1) by ring]
    rcases zmod2_eq_zero_or_one
        (G.adjIndicator x y + G.adjIndicator x z + G.adjIndicator y z) with h0 | h1 <;>
      [rw [h0]; rw [h1]] <;> decide
  · simp only [TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff, ht, false_and, iff_false]
    exact fun h ↦ ht (Gᶜ.toTwoGraph.edge_card t h)

@[simp] theorem toTwoGraph_top [Fintype V] :
    (⊤ : SimpleGraph V).toTwoGraph = TauCeti.UniformHypergraph.complete 3 V := by
  classical
  rw [show (⊤ : SimpleGraph V) = (⊥ : SimpleGraph V)ᶜ from compl_bot.symm,
    toTwoGraph_compl, toTwoGraph_bot, TauCeti.UniformHypergraph.edgeCompl_empty]

private lemma adjIndicator_seidelSwitch (G : SimpleGraph V) (U : Set V) {x y : V} (hxy : x ≠ y) :
    (G.seidelSwitch U).adjIndicator x y = G.adjIndicator x y +
      (@ite (ZMod 2) (x ∈ U) (Classical.propDecidable _) 1 0 +
       @ite (ZMod 2) (y ∈ U) (Classical.propDecidable _) 1 0) := by
  classical
  rw [adjIndicator_eq_ite, adjIndicator_eq_ite]
  simp only [seidelSwitch_adj, hxy, ne_eq, not_false_eq_true, true_and]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> by_cases h : G.Adj x y
  all_goals
    simp only [hx, hy, h, iff_self, iff_true, iff_false, not_true_eq_false, ↓reduceIte]; decide

/-- **Seidel switching invariance**: `(G.seidelSwitch U).toTwoGraph = G.toTwoGraph`. -/
@[simp] theorem toTwoGraph_seidelSwitch [Fintype V] (G : SimpleGraph V) (U : Set V) :
    (G.seidelSwitch U).toTwoGraph = G.toTwoGraph := by
  classical
  ext t; by_cases ht : #t = 3
  · rcases card_eq_three.mp ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz,
      mem_toTwoGraph_edges_triple_iff_zmod2 hxy hxz hyz, G.adjIndicator_seidelSwitch U hxy,
      G.adjIndicator_seidelSwitch U hxz, G.adjIndicator_seidelSwitch U hyz]
    set ux : ZMod 2 := @ite (ZMod 2) (x ∈ U) (Classical.propDecidable _) 1 0
    set uy : ZMod 2 := @ite (ZMod 2) (y ∈ U) (Classical.propDecidable _) 1 0
    set uz : ZMod 2 := @ite (ZMod 2) (z ∈ U) (Classical.propDecidable _) 1 0
    rw [show (G.adjIndicator x y + (ux + uy)) + (G.adjIndicator x z + (ux + uz)) +
        (G.adjIndicator y z + (uy + uz)) = G.adjIndicator x y + G.adjIndicator x z +
          G.adjIndicator y z + ((ux + ux) + (uy + uy) + (uz + uz)) by ring,
      zmod2_add_self ux, zmod2_add_self uy, zmod2_add_self uz]; simp
  · exact ⟨fun h ↦ absurd ((G.seidelSwitch U).toTwoGraph.edge_card t h) ht,
      fun h ↦ absurd (G.toTwoGraph.edge_card t h) ht⟩

end ToTwoGraph

end SimpleGraph

/-! ### 4. Cut coboundary lemma, vertex rooting, and switching representation -/

namespace TauCeti.UniformHypergraph

section CutAndRooting

variable {D V : Type*}

/-- **Cut / `2`-cocycle coboundary lemma** over `ZMod 2`: any symmetric off-diagonal function
`δ : D → D → ZMod 2` satisfying `δ x y + δ x z + δ y z = 0` on pairwise distinct triples is of the
form `δ x y = c x + c y` (`x ≠ y`) for some `c : D → ZMod 2`. -/
theorem exists_eq_add_of_triple_sum_zero {δ : D → D → ZMod 2}
    (hsym : ∀ x y : D, x ≠ y → δ x y = δ y x)
    (htriple : ∀ x y z : D, x ≠ y → x ≠ z → y ≠ z → δ x y + δ x z + δ y z = 0) :
    ∃ c : D → ZMod 2, ∀ x y : D, x ≠ y → δ x y = c x + c y := by
  classical
  by_cases hne : Nonempty D
  · rcases hne with ⟨x₀⟩
    refine ⟨fun x ↦ if x = x₀ then 0 else δ x₀ x, fun x y hxy ↦ ?_⟩
    by_cases hx : x = x₀
    · subst hx; simp [hxy.symm]
    · by_cases hy : y = x₀
      · subst hy; simp [hx, hsym x y hxy]
      · simp only [hx, hy, ↓reduceIte]
        have h0 := htriple x₀ x y (Ne.symm hx) (Ne.symm hy) hxy
        have hsum : (δ x₀ x + δ x₀ y + δ x y) + (δ x₀ x + δ x₀ y) =
            (δ x₀ x + δ x₀ x) + (δ x₀ y + δ x₀ y) + δ x y := by ring
        calc δ x y = (δ x₀ x + δ x₀ y + δ x y) + (δ x₀ x + δ x₀ y) := by
              rw [hsum, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
          _ = δ x₀ x + δ x₀ y := by rw [h0, zero_add]
  · exact ⟨fun x ↦ False.elim (hne ⟨x⟩), fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- The **descendant (rooted) simple graph** `H.descendantGraph v₀` of `H` at root `v₀ : V`:
`v₀` is isolated, and distinct `x, y ≠ v₀` are adjacent iff `{v₀, x, y}` is a hyperedge of `H`. -/
def descendantGraph (H : UniformHypergraph 3 V) (v₀ : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ v₀ ∧ y ≠ v₀ ∧ ∃ e ∈ H.edges, (e : Set V) = {v₀, x, y}
  symm := ⟨fun x y ⟨hxy, hxv, hyv, e, he, hset⟩ ↦ ⟨hxy.symm, hyv, hxv, e, he, hset.trans <| by
    ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma descendantGraph_def (H : UniformHypergraph 3 V) (v₀ : V) (x y : V) :
    (H.descendantGraph v₀).Adj x y =
      (x ≠ y ∧ x ≠ v₀ ∧ y ≠ v₀ ∧ ∃ e ∈ H.edges, (e : Set V) = {v₀, x, y}) := by rfl

@[simp] lemma not_descendantGraph_adj_left (H : UniformHypergraph 3 V) (v₀ y : V) :
    ¬ (H.descendantGraph v₀).Adj v₀ y := fun h ↦ h.2.1 rfl

@[simp] lemma not_descendantGraph_adj_right (H : UniformHypergraph 3 V) (v₀ x : V) :
    ¬ (H.descendantGraph v₀).Adj x v₀ := fun h ↦ h.2.2.1 rfl

@[simp, grind =] lemma descendantGraph_adj [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₀ x y : V} : (H.descendantGraph v₀).Adj x y ↔
      x ≠ y ∧ x ≠ v₀ ∧ y ≠ v₀ ∧ ({v₀, x, y} : Finset V) ∈ H.edges := by
  rw [descendantGraph_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨e, he, hset⟩ ↦ ?_, fun hmem ↦ ⟨{v₀, x, y}, hmem, by simp⟩⟩
  have heq : e = ({v₀, x, y} : Finset V) :=
    Finset.coe_injective (by simpa [Finset.coe_insert, Finset.coe_singleton] using hset)
  exact heq ▸ he

/-- **Vertex rooting recovery**: if `H` is a two-graph on finite `V`, then
`(H.descendantGraph v₀).toTwoGraph = H` for every `v₀ : V`. -/
theorem IsTwoGraph.toTwoGraph_descendantGraph [Fintype V] {H : UniformHypergraph 3 V}
    (hH : H.IsTwoGraph) (v₀ : V) : (H.descendantGraph v₀).toTwoGraph = H := by
  classical
  ext t; by_cases ht : #t = 3
  · rcases card_eq_three.mp ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff_ite_zmod2 hxy hxz hyz]
    by_cases hvx : v₀ = x
    · subst hvx; simp only [not_descendantGraph_adj_left, ↓reduceIte, zero_add, descendantGraph_adj,
        hyz, hxy.symm, hxz.symm, ne_eq, not_false_eq_true, true_and]
      by_cases hm : ({v₀, y, z} : Finset V) ∈ H.edges <;> simp [hm]
    · by_cases hvy : v₀ = y
      · subst hvy
        rw [show ({x, v₀, z} : Finset V) = {v₀, x, z} by ext; simp [or_left_comm]]
        simp only [not_descendantGraph_adj_right, not_descendantGraph_adj_left, ↓reduceIte,
          zero_add, add_zero, descendantGraph_adj, hxz, hxy, hyz.symm, ne_eq,
          not_false_eq_true, true_and]
        by_cases hm : ({v₀, x, z} : Finset V) ∈ H.edges <;> simp [hm]
      · by_cases hvz : v₀ = z
        · subst hvz
          rw [show ({x, y, v₀} : Finset V) = {v₀, x, y} by ext; simp [or_comm, or_left_comm]]
          simp only [not_descendantGraph_adj_right, ↓reduceIte, add_zero, descendantGraph_adj,
            hxy, hxz, hyz, ne_eq, not_false_eq_true, true_and]
          by_cases hm : ({v₀, x, y} : Finset V) ∈ H.edges <;> simp [hm]
        · have h4 := hH.zmod2_four_sum_eq_zero hvx hvy hvz hxy hxz hyz
          simp only [descendantGraph_adj, hxy, hxz, hyz, Ne.symm hvx, Ne.symm hvy, Ne.symm hvz,
            ne_eq, not_false_eq_true, true_and]
          have heq := congrArg (· + if ({x, y, z} : Finset V) ∈ H.edges then (1 : ZMod 2) else 0) h4
          simp only [add_assoc, zmod2_add_self, add_zero, zero_add] at heq
          rw [add_assoc, heq]; by_cases hm : ({x, y, z} : Finset V) ∈ H.edges <;> simp [hm]
  · exact ⟨fun h ↦ absurd ((H.descendantGraph v₀).toTwoGraph.edge_card t h) ht,
      fun h ↦ absurd (H.edge_card t h) ht⟩

/-- **Representation theorem for finite two-graphs**: `H` is a two-graph iff `H = G.toTwoGraph`
for some simple graph `G` on `V` (unconditional, including when `V` is empty). -/
theorem isTwoGraph_iff_exists_toTwoGraph [Fintype V] {H : UniformHypergraph 3 V} :
    H.IsTwoGraph ↔ ∃ G : SimpleGraph V, G.toTwoGraph = H := by
  refine ⟨fun hH ↦ ?_, fun ⟨G, hG⟩ ↦ hG ▸ G.isTwoGraph_toTwoGraph⟩
  by_cases hne : Nonempty V
  · rcases hne with ⟨v₀⟩; exact ⟨H.descendantGraph v₀, hH.toTwoGraph_descendantGraph v₀⟩
  · refine ⟨⊥, ?_⟩; ext t
    have hnot : t ∉ H.edges := fun ht ↦ by
      have hcard : #t = 3 := H.edge_card t ht
      rcases card_pos.mp (by omega : 0 < #t) with ⟨v, _⟩; exact hne ⟨v⟩
    simp [hnot]

end CutAndRooting

end TauCeti.UniformHypergraph

namespace SimpleGraph

private lemma zmod2_switch_iff {a b x y : ZMod 2}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : a + b = x + y) : (b = 1) ↔ ((x = 1 ↔ y = 1) ↔ a = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | decide | exact absurd h (by decide)

/-- **Seidel switching classification**: `G₁.toTwoGraph = G₂.toTwoGraph` iff `G₁` and `G₂` are
Seidel switching equivalent. -/
theorem toTwoGraph_eq_iff_isSeidelSwitchingEquiv {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} : G₁.toTwoGraph = G₂.toTwoGraph ↔ G₁.IsSeidelSwitchingEquiv G₂ := by
  classical
  refine ⟨fun hEq ↦ ?_, fun ⟨U, hU⟩ ↦ hU ▸ (G₁.toTwoGraph_seidelSwitch U).symm⟩
  let δ : V → V → ZMod 2 := fun x y ↦ G₁.adjIndicator x y + G₂.adjIndicator x y
  have hsym (x y : V) (_ : x ≠ y) : δ x y = δ y x := by
    simp only [δ, G₁.adjIndicator_comm x y, G₂.adjIndicator_comm x y]
  have htriple (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      δ x y + δ x z + δ y z = 0 := by
    have hind : (if ({x, y, z} : Finset V) ∈ G₁.toTwoGraph.edges then (1 : ZMod 2) else 0) =
        (if ({x, y, z} : Finset V) ∈ G₂.toTwoGraph.edges then (1 : ZMod 2) else 0) := by rw [hEq]
    rw [G₁.toTwoGraph_indicator_eq_zmod2 hxy hxz hyz,
      G₂.toTwoGraph_indicator_eq_zmod2 hxy hxz hyz] at hind
    rw [show δ x y + δ x z + δ y z =
      (G₁.adjIndicator x y + G₁.adjIndicator x z + G₁.adjIndicator y z) +
      (G₂.adjIndicator x y + G₂.adjIndicator x z + G₂.adjIndicator y z) by dsimp [δ]; ring,
      hind, zmod2_add_self]
  rcases TauCeti.UniformHypergraph.exists_eq_add_of_triple_sum_zero hsym htriple with ⟨c, hc⟩
  refine ⟨{v : V | c v = 1}, ?_⟩; ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp only [seidelSwitch_adj, huv, ne_eq, not_false_eq_true, true_and, Set.mem_ofPred_eq,
      ← G₂.adjIndicator_eq_one_iff, ← G₁.adjIndicator_eq_one_iff]
    exact zmod2_switch_iff (zmod2_eq_zero_or_one _) (zmod2_eq_zero_or_one _)
      (zmod2_eq_zero_or_one _) (zmod2_eq_zero_or_one _) (hc u v huv)

end SimpleGraph

/-! ### 5. First-order relational language bridge for `3`-uniform hypergraphs -/

namespace FirstOrder.Language

open FirstOrder Structure

/-- Relation symbols for `Language.threeGraph`: a single ternary relation symbol `edge3`. -/
inductive threeGraphRel : ℕ → Type
  | edge3 : threeGraphRel 3
  deriving DecidableEq

/-- The relational first-order language `Language.threeGraph` of `3`-uniform hypergraphs. -/
protected def threeGraph : Language := ⟨fun _ ↦ Empty, threeGraphRel⟩
  deriving IsRelational

/-- The ternary hyperedge relation symbol in `Language.threeGraph`. -/
abbrev edge3 : Language.threeGraph.Relations 3 := threeGraphRel.edge3

namespace threeGraph

/-- Every arity in `Language.threeGraph` has at most one relation symbol. -/
instance instSubsingleton {n : ℕ} : Subsingleton (Language.threeGraph.Relations n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

end threeGraph

end FirstOrder.Language

namespace TauCeti.UniformHypergraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section FirstOrderBridge

variable {U V : Type*}

/-- Canonical `Language.threeGraph` structure on `V` associated to `H : UniformHypergraph 3 V`:
`edge3 (x, y, z)` holds iff `x, y, z` are pairwise distinct and `{x, y, z} ∈ H.edges`. -/
@[instance_reducible]
def threeGraphStructure (H : UniformHypergraph 3 V) : Language.threeGraph.Structure V where
  RelMap
    | .edge3 => fun x ↦
        x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 ∧ ∃ e ∈ H.edges, (e : Set V) = {x 0, x 1, x 2}

@[simp] lemma relMap_edge3_threeGraphStructure (H : UniformHypergraph 3 V) (x : Fin 3 → V) :
    @RelMap Language.threeGraph V H.threeGraphStructure 3 Language.edge3 x ↔
      x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 ∧ ∃ e ∈ H.edges, (e : Set V) = {x 0, x 1, x 2} := Iff.rfl

/-- Tuple characterization of `RelMap edge3` under `[DecidableEq V]`. -/
lemma relMap_edge3_threeGraphStructure_tuple [DecidableEq V]
    (H : UniformHypergraph 3 V) (x : Fin 3 → V) :
    @RelMap Language.threeGraph V H.threeGraphStructure 3 Language.edge3 x ↔
      x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 ∧ ({x 0, x 1, x 2} : Finset V) ∈ H.edges := by
  rw [relMap_edge3_threeGraphStructure]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨e, he, hset⟩ ↦ ?_, fun hm ↦ ⟨{x 0, x 1, x 2}, hm, by simp⟩⟩
  have heq : e = ({x 0, x 1, x 2} : Finset V) :=
    Finset.coe_injective (by simpa [Finset.coe_insert, Finset.coe_singleton] using hset)
  exact heq ▸ he

/-- Characterization of `RelMap edge3 ![a, b, c]` under `[DecidableEq V]`. -/
lemma relMap_edge3_threeGraphStructure_iff [DecidableEq V]
    (H : UniformHypergraph 3 V) (a b c : V) :
    @RelMap Language.threeGraph V H.threeGraphStructure 3 Language.edge3 ![a, b, c] ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Finset V) ∈ H.edges :=
  relMap_edge3_threeGraphStructure_tuple H ![a, b, c]

private lemma map_edge3_iff {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V} (f : U ↪ V)
    (hiff : ∀ {e : Finset U}, #e = 3 → (e.map f ∈ H.edges ↔ e ∈ F.edges))
    {n : ℕ} (r : Language.threeGraph.Relations n) (x : Fin n → U) :
    @RelMap Language.threeGraph V H.threeGraphStructure n r (f ∘ x) ↔
      @RelMap Language.threeGraph U F.threeGraphStructure n r x := by
  classical
  cases r
  change @RelMap Language.threeGraph V H.threeGraphStructure 3 Language.edge3 (f ∘ x) ↔
    @RelMap Language.threeGraph U F.threeGraphStructure 3 Language.edge3 x
  rw [relMap_edge3_threeGraphStructure_tuple, relMap_edge3_threeGraphStructure_tuple]
  simp only [Function.comp_apply, f.injective.ne_iff]
  refine and_congr_right fun h01 ↦ and_congr_right fun h02 ↦ and_congr_right fun h12 ↦ ?_
  have hmap : ({x 0, x 1, x 2} : Finset U).map f = {f (x 0), f (x 1), f (x 2)} := by
    simp [map_insert, map_singleton]
  rw [← hmap]; exact hiff (by simp [h01, h02, h12])

/-- An induced hypergraph embedding `f : U → V` yields a `Language.threeGraph`-embedding. -/
def IsInducedEmbed.toThreeGraphEmbedding [DecidableEq V]
    {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V} {f : U → V}
    (hf : F.IsInducedEmbed H f) :
    @Language.Embedding Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure :=
  @Language.Embedding.mk Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure
    ⟨f, (isInducedEmbed_iff.mp hf).1⟩ (fun {n} g _ ↦ Empty.elim g) (fun {n} r x ↦ by
      exact map_edge3_iff ⟨f, (isInducedEmbed_iff.mp hf).1⟩
        (fun h ↦ by rw [map_eq_image]; exact ((isInducedEmbed_iff.mp hf).2 h).symm) r x)

/-- Canonical equivalence between hypergraph isomorphisms `F.Iso H` and first-order
`Language.threeGraph`-isomorphisms `U ≃[Language.threeGraph] V`. -/
def Iso.toThreeGraphEquiv (F : UniformHypergraph 3 U) (H : UniformHypergraph 3 V) :
    F.Iso H ≃
      @Language.Equiv Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure where
  toFun φ :=
    @Language.Equiv.mk Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure
      φ.toEquiv (fun {n} g _ ↦ Empty.elim g) (fun {n} r x ↦ by
        exact map_edge3_iff φ.toEquiv.toEmbedding (fun h ↦ (φ.mem_edges_iff h).symm) r x)
  invFun ψ :=
    ⟨@Language.Equiv.toEquiv Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure ψ,
      fun e he ↦ by
        classical
        let eEq : U ≃ V := @Language.Equiv.toEquiv Language.threeGraph U V F.threeGraphStructure
          H.threeGraphStructure ψ
        rcases card_eq_three.mp he with ⟨a, b, c, hab, hac, hbc, rfl⟩
        have hmap := @Language.Equiv.map_rel Language.threeGraph U V F.threeGraphStructure
          H.threeGraphStructure ψ 3 Language.edge3 ![a, b, c]
        change @RelMap Language.threeGraph V H.threeGraphStructure 3 Language.edge3
            (eEq ∘ ![a, b, c]) ↔
          @RelMap Language.threeGraph U F.threeGraphStructure 3 Language.edge3 ![a, b, c] at hmap
        rw [relMap_edge3_threeGraphStructure_tuple, relMap_edge3_threeGraphStructure_iff] at hmap
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, eEq.injective.ne_iff, hab, hac, hbc, ne_eq,
          not_false_eq_true, true_and] at hmap
        have hmap_eq : ({a, b, c} : Finset U).map eEq.toEmbedding = {eEq a, eEq b, eEq c} := by
          simp [map_insert, map_singleton]
        change ({a, b, c} : Finset U) ∈ F.edges ↔
          ({a, b, c} : Finset U).map eEq.toEmbedding ∈ H.edges
        rw [hmap_eq]; exact hmap.symm⟩
  left_inv _ := DFunLike.coe_injective rfl
  right_inv ψ := by cases ψ; rfl

@[simp] lemma Iso.toThreeGraphEquiv_toEquiv (F : UniformHypergraph 3 U)
    (H : UniformHypergraph 3 V) (φ : F.Iso H) :
    @Language.Equiv.toEquiv Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure
      (Iso.toThreeGraphEquiv F H φ) = φ.toEquiv := by rfl

@[simp] lemma Iso.toThreeGraphEquiv_symm_toEquiv (F : UniformHypergraph 3 U)
    (H : UniformHypergraph 3 V)
    (ψ : @Language.Equiv Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure) :
    ((Iso.toThreeGraphEquiv F H).symm ψ).toEquiv =
      @Language.Equiv.toEquiv Language.threeGraph U V F.threeGraphStructure H.threeGraphStructure
        ψ := by rfl

end FirstOrderBridge

/-! ### 6. Non-vacuity and separation witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- The single-triple `3`-uniform hypergraph `{{0, 1, 2}}` on `Fin 4`. -/
def singleEdgeThreeGraphFin4 : UniformHypergraph 3 (Fin 4) :=
  ⟨{{0, 1, 2}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

@[simp] lemma edges_singleEdgeThreeGraphFin4 :
    singleEdgeThreeGraphFin4.edges = {{0, 1, 2}} := by rfl

/-- Positive and negative witnesses on `Fin 4` for `IsTwoGraph`. -/
theorem exists_nontrivial_isTwoGraph_witnesses :
    (complete 3 (Fin 4)).IsTwoGraph ∧ ¬ singleEdgeThreeGraphFin4.IsTwoGraph := by
  refine ⟨isTwoGraph_complete, fun h ↦ (by decide : ¬ Even 1) ?_⟩
  simpa [induce_univ, edges_singleEdgeThreeGraphFin4] using
    isTwoGraph_iff_induce.mp h univ (by decide)

end Witnesses

end TauCeti.UniformHypergraph

namespace SimpleGraph

/-- Positive and negative witnesses on `Fin 3` for `IsSeidelSwitchingEquiv`. -/
theorem exists_nontrivial_isSeidelSwitchingEquiv_witnesses :
    let G_star : SimpleGraph (Fin 3) := (⊥ : SimpleGraph (Fin 3)).seidelSwitch {0}
    let G_edge : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    G_star ≠ (⊥ : SimpleGraph (Fin 3)) ∧
      (⊥ : SimpleGraph (Fin 3)).IsSeidelSwitchingEquiv G_star ∧
      ¬ (⊥ : SimpleGraph (Fin 3)).IsSeidelSwitchingEquiv G_edge := by
  intro G_star G_edge
  refine ⟨fun hEq ↦ ?_, ⟨{0}, rfl⟩, fun hEq ↦ ?_⟩
  · have hadj : G_star.Adj 0 1 := by simp [G_star]
    rw [hEq] at hadj; exact hadj
  · have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ G_edge.toTwoGraph.edges := by
      rw [mem_toTwoGraph_edges_triple_iff_zmod2 (by decide) (by decide) (by decide),
        adjIndicator_of_adj (by simp [G_edge]), adjIndicator_of_not_adj (by simp [G_edge]),
        adjIndicator_of_not_adj (by simp [G_edge])]
      decide
    rw [← toTwoGraph_eq_iff_isSeidelSwitchingEquiv.mpr hEq, toTwoGraph_bot,
      TauCeti.UniformHypergraph.edges_empty] at hmem
    exact notMem_empty _ hmem

end SimpleGraph
