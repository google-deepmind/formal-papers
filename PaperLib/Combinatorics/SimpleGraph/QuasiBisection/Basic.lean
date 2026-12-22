/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

/-!
# Quasi-Bisections, Monochromatic Components, and Switching

Reusable foundation for $2$-colorings (`c : V → Bool`) with bounded monochromatic
connected components ($|C| \le 2$), switching, color-difference balance, $2$-bisections,
$2$-quasi-bisections, the Ban–Linial and Quasi-Bisection conjectures, and canonical small
witnesses ($K_4$ and the Petersen graph).

## Main declarations

- **Monochromatic/bichromatic graphs & switching**: `PaperLib.SimpleGraph.monoGraph`,
  `PaperLib.SimpleGraph.bichromaticGraph`, `PaperLib.SimpleGraph.monoMatchingSubgraph`,
  `PaperLib.SimpleGraph.forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one`,
  `PaperLib.SimpleGraph.forall_ncard_supp_le_two_iff_forall_degree_le_one`,
  `PaperLib.SimpleGraph.isMatching_monoMatchingSubgraph_iff`,
  `PaperLib.SimpleGraph.forall_ncard_monoComponent_le_two_iff_isMatching`,
  `PaperLib.SimpleGraph.forall_ncard_monoComponent_le_two_iff_induce`,
  `PaperLib.SimpleGraph.switchVertices`.
- **Color difference, $2$-bisections, and $2$-quasi-bisections**: `PaperLib.SimpleGraph.colorDiff`,
  `PaperLib.SimpleGraph.IsTwoBisection`, `PaperLib.SimpleGraph.HasTwoBisection`,
  `PaperLib.SimpleGraph.IsTwoQuasiBisection`, `PaperLib.SimpleGraph.HasTwoQuasiBisection`,
  together with component/neighbor-degree/matching/isomorphism/switching APIs.
- **Conjectures & witnesses**: `PaperLib.SimpleGraph.BanLinialConjecture`,
  `PaperLib.SimpleGraph.banLinialConjecture_iff`, `PaperLib.SimpleGraph.QuasiBisectionConjecture`,
  `PaperLib.SimpleGraph.quasiBisectionConjecture_iff`,
  `PaperLib.SimpleGraph.hasTwoBisection_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.not_hasTwoBisection_petersenGraph`,
  `PaperLib.SimpleGraph.hasTwoQuasiBisection_petersenGraph`.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Monochromatic and Bichromatic Graphs, Matchings, and Switching -/

section MonoBichromatic
variable {V W : Type*}

/-- The **monochromatic subgraph** of `G` under a `2`-coloring `c : V → Bool`, retaining edges
whose endpoints share the same color. -/
@[expose] def monoGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.monoGraph`. -/
instance instDecidableRelMonoGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) :
    DecidableRel (monoGraph G c).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (G.Adj _ _ ∧ _ = _))

lemma monoGraph_def (G : SimpleGraph V) (c : V → Bool) (u v : V) :
    (monoGraph G c).Adj u v = (G.Adj u v ∧ c u = c v) := rfl

@[simp, grind =]
lemma monoGraph_adj {G : SimpleGraph V} {c : V → Bool} {u v : V} :
    (monoGraph G c).Adj u v ↔ G.Adj u v ∧ c u = c v := Iff.rfl

/-- The monochromatic graph of `G` under `c` is a spanning subgraph of `G`. -/
theorem monoGraph_le (G : SimpleGraph V) (c : V → Bool) : monoGraph G c ≤ G :=
  fun _ _ h ↦ h.1

/-- Inverting all colors leaves the monochromatic graph unchanged. -/
theorem monoGraph_not (G : SimpleGraph V) (c : V → Bool) :
    monoGraph G (fun v ↦ !c v) = monoGraph G c := by
  ext u v
  simp

/-- The **bichromatic subgraph** of `G` under a `2`-coloring `c : V → Bool`, retaining edges whose
endpoints have opposite colors. -/
@[expose] def bichromaticGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.bichromaticGraph`. -/
instance instDecidableRelBichromaticGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) : DecidableRel (bichromaticGraph G c).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (G.Adj _ _ ∧ _ ≠ _))

lemma bichromaticGraph_def (G : SimpleGraph V) (c : V → Bool) (u v : V) :
    (bichromaticGraph G c).Adj u v = (G.Adj u v ∧ c u ≠ c v) := rfl

@[simp, grind =]
lemma bichromaticGraph_adj {G : SimpleGraph V} {c : V → Bool} {u v : V} :
    (bichromaticGraph G c).Adj u v ↔ G.Adj u v ∧ c u ≠ c v := Iff.rfl

/-- The bichromatic graph of `G` under `c` is a spanning subgraph of `G`. -/
theorem bichromaticGraph_le (G : SimpleGraph V) (c : V → Bool) : bichromaticGraph G c ≤ G :=
  fun _ _ h ↦ h.1

/-- Inverting all colors leaves the bichromatic graph unchanged. -/
theorem bichromaticGraph_not (G : SimpleGraph V) (c : V → Bool) :
    bichromaticGraph G (fun v ↦ !c v) = bichromaticGraph G c := by
  ext u v
  simp

/-- The monochromatic and bichromatic graphs of `G` under `c` together cover all edges of `G`. -/
theorem monoGraph_sup_bichromaticGraph (G : SimpleGraph V) (c : V → Bool) :
    monoGraph G c ⊔ bichromaticGraph G c = G := by
  ext u v
  simp only [sup_adj, monoGraph_adj, bichromaticGraph_adj]
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by by_cases hc : c u = c v <;> simp [h, hc]⟩

/-- The monochromatic and bichromatic graphs of `G` under `c` are edge-disjoint. -/
theorem disjoint_monoGraph_bichromaticGraph (G : SimpleGraph V) (c : V → Bool) :
    Disjoint (monoGraph G c) (bichromaticGraph G c) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h₁, h₂⟩
  exact h₂.2 h₁.2

/-- The subgraph of `G` formed by all monochromatic edges and their incident vertices under `c`. -/
def monoMatchingSubgraph (G : SimpleGraph V) (c : V → Bool) : G.Subgraph where
  verts := {v : V | ∃ w, (monoGraph G c).Adj v w}
  Adj := (monoGraph G c).Adj
  adj_sub h := h.1
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

lemma monoMatchingSubgraph_def (G : SimpleGraph V) (c : V → Bool) :
    monoMatchingSubgraph G c =
      ⟨{v : V | ∃ w, (monoGraph G c).Adj v w}, (monoGraph G c).Adj,
        fun h ↦ h.1, fun h ↦ ⟨_, h⟩, ⟨fun _ _ h ↦ h.symm⟩⟩ := by rfl

@[simp, grind =]
lemma monoMatchingSubgraph_adj {G : SimpleGraph V} {c : V → Bool} {u v : V} :
    (monoMatchingSubgraph G c).Adj u v ↔ (monoGraph G c).Adj u v := by rfl

@[simp, grind =]
lemma mem_monoMatchingSubgraph_verts {G : SimpleGraph V} {c : V → Bool} {v : V} :
    v ∈ (monoMatchingSubgraph G c).verts ↔ ∃ w, (monoGraph G c).Adj v w := by rfl

private lemma supp_subset_pair_of_forall_ncard_neighborSet_le_one [Finite V]
    {H : SimpleGraph V} (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 1) {v u : V}
    (hvu : H.Adj v u) : (H.connectedComponentMk v).supp ⊆ {v, u} := by
  intro w hw
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm] at hw
  have hwalk : ∀ {x : V}, H.Reachable v x → x ∈ ({v, u} : Set V) := by
    intro x hx
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact Set.mem_insert v {u}
    | @tail y z _ hyz hy =>
      rcases hy with hy | hy
      · rw [hy] at hyz
        have hsub : (H.neighborSet v).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (hdeg v)
        exact Set.mem_insert_of_mem v (hsub hyz hvu)
      · rw [hy] at hyz
        have hsub : (H.neighborSet u).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (hdeg u)
        exact Set.mem_insert_iff.mpr (Or.inl (hsub hyz hvu.symm))
  exact hwalk hw

/-- On a finite simple graph `H`, every connected component has size at most `2` if and only if
every vertex has at most `1` neighbor. -/
theorem forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one [Finite V]
    (H : SimpleGraph V) :
    (∀ C : H.ConnectedComponent, C.supp.ncard ≤ 2) ↔
      ∀ v : V, (H.neighborSet v).ncard ≤ 1 := by
  refine ⟨fun hcomp v ↦ ?_, fun hdeg C ↦ ?_⟩
  · have hsub : insert v (H.neighborSet v) ⊆ (H.connectedComponentMk v).supp := by
      intro w hw
      rcases hw with rfl | hw
      · exact ConnectedComponent.connectedComponentMk_mem
      · exact ConnectedComponent.connectedComponentMk_eq_of_adj hw.symm
    have hnot : v ∉ H.neighborSet v := by simp
    have hcard : (insert v (H.neighborSet v)).ncard ≤ (H.connectedComponentMk v).supp.ncard :=
      Set.ncard_le_ncard hsub
    rw [Set.ncard_insert_of_notMem hnot] at hcard
    have hle := hcomp (H.connectedComponentMk v)
    omega
  · obtain ⟨v, rfl⟩ := C.exists_rep
    by_cases hne : (H.neighborSet v).Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hsub := supp_subset_pair_of_forall_ncard_neighborSet_le_one hdeg hu
      calc (H.connectedComponentMk v).supp.ncard
          ≤ ({v, u} : Set V).ncard := Set.ncard_le_ncard hsub
        _ ≤ ({u} : Set V).ncard + 1 := Set.ncard_insert_le v {u}
        _ = 2 := by rw [Set.ncard_singleton]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : (H.connectedComponentMk v).supp ⊆ {v} := by
        intro w hw
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm,
          reachable_iff_reflTransGen] at hw
        cases hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Set.mem_singleton v
        | head hadj _ =>
          have : _ ∈ H.neighborSet v := hadj
          rw [hne] at this
          exact False.elim this
      calc (H.connectedComponentMk v).supp.ncard
          ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub
        _ = 1 := Set.ncard_singleton v
        _ ≤ 2 := by omega

/-- On a finite simple graph `H`, every connected component has size at most `2` if and only if
every vertex has degree at most `1`. -/
theorem forall_ncard_supp_le_two_iff_forall_degree_le_one [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    (∀ C : H.ConnectedComponent, C.supp.ncard ≤ 2) ↔ ∀ v : V, H.degree v ≤ 1 := by
  simp_rw [forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one, H.ncard_neighborSet]

/-- On a finite graph, `monoMatchingSubgraph G c` is a matching if and only if every vertex has
at most `1` monochromatic neighbor under `c`. -/
theorem isMatching_monoMatchingSubgraph_iff [Finite V] (G : SimpleGraph V) (c : V → Bool) :
    (monoMatchingSubgraph G c).IsMatching ↔
      ∀ v : V, ((monoGraph G c).neighborSet v).ncard ≤ 1 := by
  refine ⟨fun hm v ↦ ?_, fun hdeg v hv ↦ ?_⟩
  · rw [Set.ncard_le_one_iff]
    intro w₁ w₂ hw₁ hw₂
    exact hm.eq_of_adj_left hw₁ hw₂
  · obtain ⟨w, hw⟩ := hv
    have hsub : ((monoGraph G c).neighborSet v).Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp (hdeg v)
    exact ⟨w, hw, fun w' hw' ↦ hsub hw' hw⟩

/-- On a finite graph, every monochromatic connected component under `c` has size at most `2` if
and only if `monoMatchingSubgraph G c` is a matching. -/
theorem forall_ncard_monoComponent_le_two_iff_isMatching [Finite V] (G : SimpleGraph V)
    (c : V → Bool) :
    (∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2) ↔
      (monoMatchingSubgraph G c).IsMatching := by
  rw [forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one,
    isMatching_monoMatchingSubgraph_iff]

private lemma ncard_neighborSet_induce_color_eq (G : SimpleGraph V) (c : V → Bool)
    {b : Bool} (v : c ⁻¹' {b}) :
    ((G.induce (c ⁻¹' {b})).neighborSet v).ncard = ((monoGraph G c).neighborSet v.val).ncard := by
  have hv : c v.val = b := v.property
  have himg : Subtype.val '' (G.induce (c ⁻¹' {b})).neighborSet v =
      (monoGraph G c).neighborSet v.val := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Set.mem_preimage,
      Set.mem_singleton_iff, exists_and_right, exists_eq_right, monoGraph_adj]
    exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hadj, hv.trans hw.symm⟩,
      fun ⟨hadj, heq⟩ ↦ ⟨heq.symm.trans hv, hadj⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Every monochromatic connected component of `G` under `c` has size at most `2` if and only if
every connected component of both induced color-class subgraphs `G.induce (c ⁻¹' {true})` and
`G.induce (c ⁻¹' {false})` has size at most `2`. -/
theorem forall_ncard_monoComponent_le_two_iff_induce [Finite V] (G : SimpleGraph V)
    (c : V → Bool) :
    (∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2) ↔
      (∀ C : (G.induce (c ⁻¹' {true})).ConnectedComponent, C.supp.ncard ≤ 2) ∧
      (∀ C : (G.induce (c ⁻¹' {false})).ConnectedComponent, C.supp.ncard ≤ 2) := by
  rw [forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one,
    forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one,
    forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one]
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [ncard_neighborSet_induce_color_eq]; exact h v.val
    · rw [ncard_neighborSet_induce_color_eq]; exact h v.val
  · rintro ⟨ht, hf⟩ v
    cases hcv : c v
    · rw [← ncard_neighborSet_induce_color_eq G c ⟨v, hcv⟩]; exact hf ⟨v, hcv⟩
    · rw [← ncard_neighborSet_induce_color_eq G c ⟨v, hcv⟩]; exact ht ⟨v, hcv⟩

/-- Flip the colors of all vertices in `S : Finset V` under `c : V → Bool`. -/
@[expose] def switchVertices [DecidableEq V] (c : V → Bool) (S : Finset V) (v : V) : Bool :=
  if v ∈ S then !c v else c v

lemma switchVertices_def [DecidableEq V] (c : V → Bool) (S : Finset V) (v : V) :
    switchVertices c S v = if v ∈ S then !c v else c v := rfl

@[simp, grind =]
lemma switchVertices_apply_mem [DecidableEq V] {c : V → Bool} {S : Finset V} {v : V}
    (hv : v ∈ S) : switchVertices c S v = !c v := by
  simp [switchVertices_def, hv]

@[simp, grind =]
lemma switchVertices_apply_notMem [DecidableEq V] {c : V → Bool} {S : Finset V} {v : V}
    (hv : v ∉ S) : switchVertices c S v = c v := by
  simp [switchVertices_def, hv]

/-- Switching the colors on `S` preserves bichromatic edges inside `S` or outside `S`, and turns
monochromatic edges crossing between `S` and `Sᶜ` into bichromatic edges. -/
theorem bichromaticGraph_switchVertices_adj_iff [DecidableEq V] {G : SimpleGraph V}
    {c : V → Bool} {S : Finset V} {u v : V} :
    (bichromaticGraph G (switchVertices c S)).Adj u v ↔
      ((u ∈ S ↔ v ∈ S) ∧ (bichromaticGraph G c).Adj u v) ∨
      (¬ (u ∈ S ↔ v ∈ S) ∧ (monoGraph G c).Adj u v) := by
  simp only [bichromaticGraph_adj, monoGraph_adj, switchVertices_def]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    cases c u <;> cases c v <;> simp [hu, hv]

/-- Switching the colors on `S` preserves monochromatic edges inside `S` or outside `S`, and turns
bichromatic edges crossing between `S` and `Sᶜ` into monochromatic edges. -/
theorem monoGraph_switchVertices_adj_iff [DecidableEq V] {G : SimpleGraph V}
    {c : V → Bool} {S : Finset V} {u v : V} :
    (monoGraph G (switchVertices c S)).Adj u v ↔
      ((u ∈ S ↔ v ∈ S) ∧ (monoGraph G c).Adj u v) ∨
      (¬ (u ∈ S ↔ v ∈ S) ∧ (bichromaticGraph G c).Adj u v) := by
  simp only [monoGraph_adj, bichromaticGraph_adj, switchVertices_def]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    cases c u <;> cases c v <;> simp [hu, hv]

end MonoBichromatic

/-! ### 2. Color Difference, 2-Bisections, and 2-Quasi-Bisections -/

section BisectionDefs
variable {V W : Type*}

/-- The **color difference** `|c⁻¹(true)| - |c⁻¹(false)|` of a `2`-coloring on a finite vertex
type. -/
noncomputable def colorDiff [Finite V] (c : V → Bool) : ℤ :=
  let _ : Fintype V := Fintype.ofFinite V
  ((Finset.univ.filter fun v ↦ c v = true).card : ℤ) -
    ((Finset.univ.filter fun v ↦ c v = false).card : ℤ)

private lemma ncard_preimage_bool_eq_card_filter [Fintype V] (c : V → Bool) (b : Bool) :
    (c ⁻¹' {b}).ncard = (Finset.univ.filter fun v ↦ c v = b).card := by
  have hcoe : ((Finset.univ.filter fun v ↦ c v = b : Finset V) : Set V) = c ⁻¹' {b} := by
    ext v
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- On a `Fintype`, `colorDiff c` equals the difference of filtered `Finset.card` counts. -/
theorem colorDiff_eq_card_filter [Fintype V] (c : V → Bool) :
    colorDiff c =
      ((Finset.univ.filter fun v ↦ c v = true).card : ℤ) -
      ((Finset.univ.filter fun v ↦ c v = false).card : ℤ) := by
  rw [colorDiff]
  convert rfl

lemma colorDiff_def [Finite V] (c : V → Bool) :
    colorDiff c = ((c ⁻¹' {true}).ncard : ℤ) - ((c ⁻¹' {false}).ncard : ℤ) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [colorDiff_eq_card_filter, ncard_preimage_bool_eq_card_filter,
    ncard_preimage_bool_eq_card_filter]

/-- Inverting all colors negates the color difference. -/
theorem colorDiff_not [Finite V] (c : V → Bool) :
    colorDiff (fun v ↦ !c v) = -colorDiff c := by
  have ht : (fun v ↦ !c v) ⁻¹' {true} = c ⁻¹' {false} := by ext v; simp
  have hf : (fun v ↦ !c v) ⁻¹' {false} = c ⁻¹' {true} := by ext v; simp
  rw [colorDiff_def, colorDiff_def, ht, hf]
  omega

/-- Precomposing a `2`-coloring with an equivalence preserves its color difference. -/
theorem colorDiff_comp_equiv [Finite V] [Finite W] (e : V ≃ W) (c : W → Bool) :
    colorDiff (c ∘ e) = colorDiff c := by
  have hnc : ∀ b : Bool, ((c ∘ e) ⁻¹' {b}).ncard = (c ⁻¹' {b}).ncard := fun b ↦ by
    rw [Set.ncard_def, Set.ncard_def]
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa using hw⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
  rw [colorDiff_def, colorDiff_def, hnc true, hnc false]

/-- On a finite vertex type, the color difference is even if and only if the total number of
vertices is even. -/
theorem even_colorDiff_iff_even_card [Finite V] (c : V → Bool) :
    Even (colorDiff c) ↔ Even (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [colorDiff_eq_card_filter, Nat.card_eq_fintype_card]
  have hsum :
      (Finset.univ.filter fun v ↦ c v = true).card +
      (Finset.univ.filter fun v ↦ c v = false).card = Fintype.card V := by
    simpa [Bool.not_eq_true] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v ↦ c v = true)
  have hparity :
      Even (((Finset.univ.filter fun v ↦ c v = true).card : ℤ) -
        ((Finset.univ.filter fun v ↦ c v = false).card : ℤ)) ↔
      Even ((Fintype.card V : ℕ) : ℤ) := by
    have hdiff :
        ((Finset.univ.filter fun v ↦ c v = true).card : ℤ) -
        ((Finset.univ.filter fun v ↦ c v = false).card : ℤ) =
        2 * ((Finset.univ.filter fun v ↦ c v = true).card : ℤ) - (Fintype.card V : ℤ) := by
      omega
    rw [hdiff, Int.even_sub, even_iff_exists_two_nsmul]
    simp
  simpa [Int.even_natCast] using hparity

/-- Switching `S : Finset V` updates the count of `true`-colored vertices by adding
`|S ∩ c⁻¹(false)|` and subtracting `|S ∩ c⁻¹(true)|`. -/
theorem card_filter_switchVertices_true [Fintype V] [DecidableEq V] (c : V → Bool)
    (S : Finset V) :
    ((Finset.univ.filter fun v ↦ switchVertices c S v = true).card : ℤ) =
      ((Finset.univ.filter fun v ↦ c v = true).card : ℤ) +
      ((S.filter fun v ↦ c v = false).card : ℤ) -
      ((S.filter fun v ↦ c v = true).card : ℤ) := by
  have hsw :
      Finset.univ.filter (fun v ↦ switchVertices c S v = true) =
        ((Finset.univ.filter fun v ↦ c v = true) \ (S.filter fun v ↦ c v = true)) ∪
        (S.filter fun v ↦ c v = false) := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv, switchVertices_def]
  have hdisj : Disjoint
      ((Finset.univ.filter fun v ↦ c v = true) \ (S.filter fun v ↦ c v = true))
      (S.filter fun v ↦ c v = false) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hv₁ hv₂
    exact Bool.false_ne_true (hv₂.2.symm.trans hv₁.1.2)
  have hsub : (S.filter fun v ↦ c v = true) ⊆ Finset.univ.filter (fun v ↦ c v = true) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2
  rw [hsw, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
  have hle : (S.filter fun v ↦ c v = true).card ≤ (Finset.univ.filter fun v ↦ c v = true).card :=
    Finset.card_le_card hsub
  omega

/-- Switching `S : Finset V` updates the count of `false`-colored vertices by adding
`|S ∩ c⁻¹(true)|` and subtracting `|S ∩ c⁻¹(false)|`. -/
theorem card_filter_switchVertices_false [Fintype V] [DecidableEq V] (c : V → Bool)
    (S : Finset V) :
    ((Finset.univ.filter fun v ↦ switchVertices c S v = false).card : ℤ) =
      ((Finset.univ.filter fun v ↦ c v = false).card : ℤ) +
      ((S.filter fun v ↦ c v = true).card : ℤ) -
      ((S.filter fun v ↦ c v = false).card : ℤ) := by
  have hneg : ∀ v, (switchVertices c S v = false) ↔ (switchVertices (fun x ↦ !c x) S v = true) :=
    fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
  have h1 : (Finset.univ.filter fun v ↦ switchVertices c S v = false) =
      Finset.univ.filter (fun v ↦ switchVertices (fun x ↦ !c x) S v = true) := by
    ext v; simp [hneg]
  have h2 : (Finset.univ.filter fun v ↦ c v = false) =
      Finset.univ.filter (fun v ↦ (!c v) = true) := by
    ext v; simp
  have h3 : (S.filter fun v ↦ c v = true) = S.filter (fun v ↦ (!c v) = false) := by
    ext v; simp
  have h4 : (S.filter fun v ↦ c v = false) = S.filter (fun v ↦ (!c v) = true) := by
    ext v; simp
  rw [h1, h2, h3, h4]
  exact card_filter_switchVertices_true (fun x ↦ !c x) S

/-- Switching the colors on `S : Finset V` changes the color difference by
`2 * (|S ∩ c⁻¹(false)| - |S ∩ c⁻¹(true)|)`. -/
theorem colorDiff_switchVertices [Finite V] [DecidableEq V] (c : V → Bool) (S : Finset V) :
    colorDiff (switchVertices c S) =
      colorDiff c +
        2 * (((S.filter fun v ↦ c v = false).card : ℤ) -
          ((S.filter fun v ↦ c v = true).card : ℤ)) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [colorDiff_eq_card_filter, colorDiff_eq_card_filter,
    card_filter_switchVertices_true, card_filter_switchVertices_false]
  omega

/-- A `2`-coloring `c : V → Bool` is a **$2$-bisection** of `G` if both color classes have equal
size (`colorDiff c = 0`) and every monochromatic connected component has size at most `2`. -/
def IsTwoBisection [Finite V] (G : SimpleGraph V) (c : V → Bool) : Prop :=
  colorDiff c = 0 ∧ ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2

lemma isTwoBisection_def [Finite V] (G : SimpleGraph V) (c : V → Bool) :
    IsTwoBisection G c =
      (colorDiff c = 0 ∧ ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2) := by rfl

@[grind =]
lemma isTwoBisection_iff [Finite V] {G : SimpleGraph V} {c : V → Bool} :
    IsTwoBisection G c ↔
      colorDiff c = 0 ∧ ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2 := by rfl

/-- A finite simple graph `G` **has a $2$-bisection** if there exists a $2$-bisection
`c : V → Bool`. -/
def HasTwoBisection [Finite V] (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, IsTwoBisection G c

lemma hasTwoBisection_def [Finite V] (G : SimpleGraph V) :
    HasTwoBisection G = ∃ c : V → Bool, IsTwoBisection G c := by rfl

@[grind =]
lemma hasTwoBisection_iff [Finite V] {G : SimpleGraph V} :
    HasTwoBisection G ↔ ∃ c : V → Bool, IsTwoBisection G c := by rfl

/-- A `2`-coloring `c : V → Bool` is a **$2$-quasi-bisection** of `G` if the color classes differ
in size by at most `2` (`|colorDiff c| ≤ 2`) and every monochromatic connected component has size at
most `2`. -/
def IsTwoQuasiBisection [Finite V] (G : SimpleGraph V) (c : V → Bool) : Prop :=
  |colorDiff c| ≤ 2 ∧ ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2

lemma isTwoQuasiBisection_def [Finite V] (G : SimpleGraph V) (c : V → Bool) :
    IsTwoQuasiBisection G c =
      (|colorDiff c| ≤ 2 ∧ ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2) := by rfl

@[grind =]
lemma isTwoQuasiBisection_iff [Finite V] {G : SimpleGraph V} {c : V → Bool} :
    IsTwoQuasiBisection G c ↔
      |colorDiff c| ≤ 2 ∧ ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2 := by rfl

/-- A finite simple graph `G` **has a $2$-quasi-bisection** if there exists a $2$-quasi-bisection
`c : V → Bool`. -/
def HasTwoQuasiBisection [Finite V] (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, IsTwoQuasiBisection G c

lemma hasTwoQuasiBisection_def [Finite V] (G : SimpleGraph V) :
    HasTwoQuasiBisection G = ∃ c : V → Bool, IsTwoQuasiBisection G c := by rfl

@[grind =]
lemma hasTwoQuasiBisection_iff [Finite V] {G : SimpleGraph V} :
    HasTwoQuasiBisection G ↔ ∃ c : V → Bool, IsTwoQuasiBisection G c := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTwoBisection` via monochromatic neighborhood
sizes. -/
theorem isTwoBisection_iff_forall_ncard_neighborSet_le_one [Finite V] {G : SimpleGraph V}
    {c : V → Bool} :
    IsTwoBisection G c ↔
      colorDiff c = 0 ∧ ∀ v : V, ((monoGraph G c).neighborSet v).ncard ≤ 1 := by
  rw [isTwoBisection_iff, forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one]

/-- Characterization of `PaperLib.SimpleGraph.IsTwoQuasiBisection` via monochromatic neighborhood
sizes. -/
theorem isTwoQuasiBisection_iff_forall_ncard_neighborSet_le_one [Finite V] {G : SimpleGraph V}
    {c : V → Bool} :
    IsTwoQuasiBisection G c ↔
      |colorDiff c| ≤ 2 ∧ ∀ v : V, ((monoGraph G c).neighborSet v).ncard ≤ 1 := by
  rw [isTwoQuasiBisection_iff, forall_ncard_supp_le_two_iff_forall_ncard_neighborSet_le_one]

/-- Characterization of `PaperLib.SimpleGraph.IsTwoBisection` via monochromatic vertex degrees. -/
theorem isTwoBisection_iff_forall_degree_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} :
    IsTwoBisection G c ↔ colorDiff c = 0 ∧ ∀ v : V, (monoGraph G c).degree v ≤ 1 := by
  rw [isTwoBisection_iff, forall_ncard_supp_le_two_iff_forall_degree_le_one]

/-- Characterization of `PaperLib.SimpleGraph.IsTwoQuasiBisection` via monochromatic vertex
degrees. -/
theorem isTwoQuasiBisection_iff_forall_degree_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} :
    IsTwoQuasiBisection G c ↔ |colorDiff c| ≤ 2 ∧ ∀ v : V, (monoGraph G c).degree v ≤ 1 := by
  rw [isTwoQuasiBisection_iff, forall_ncard_supp_le_two_iff_forall_degree_le_one]

/-- Every $2$-bisection is a $2$-quasi-bisection. -/
theorem IsTwoBisection.isTwoQuasiBisection [Finite V] {G : SimpleGraph V} {c : V → Bool}
    (hc : IsTwoBisection G c) : IsTwoQuasiBisection G c :=
  ⟨by rw [hc.1, abs_zero]; omega, hc.2⟩

/-- Every finite graph admitting a $2$-bisection admits a $2$-quasi-bisection. -/
theorem HasTwoBisection.hasTwoQuasiBisection [Finite V] {G : SimpleGraph V}
    (h : HasTwoBisection G) : HasTwoQuasiBisection G :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.isTwoQuasiBisection⟩

/-- Inverting all colors preserves `PaperLib.SimpleGraph.IsTwoBisection`. -/
theorem IsTwoBisection.not [Finite V] {G : SimpleGraph V} {c : V → Bool}
    (hc : IsTwoBisection G c) : IsTwoBisection G (fun v ↦ !c v) := by
  rw [isTwoBisection_iff, colorDiff_not, monoGraph_not, hc.1, neg_zero]
  exact ⟨rfl, hc.2⟩

/-- Inverting all colors preserves `PaperLib.SimpleGraph.IsTwoQuasiBisection`. -/
theorem IsTwoQuasiBisection.not [Finite V] {G : SimpleGraph V} {c : V → Bool}
    (hc : IsTwoQuasiBisection G c) : IsTwoQuasiBisection G (fun v ↦ !c v) := by
  rw [isTwoQuasiBisection_iff, colorDiff_not, monoGraph_not, abs_neg]
  exact hc

private def isoMonoGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (c : W → Bool) :
    monoGraph G (c ∘ e) ≃g monoGraph H c where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    exact and_congr_left' e.map_rel_iff

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsTwoBisection`. -/
theorem Iso.isTwoBisection_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → Bool) :
    IsTwoBisection G (c ∘ e) ↔ IsTwoBisection H c := by
  let em := isoMonoGraph e c
  have hcd : colorDiff (c ∘ e) = colorDiff c := colorDiff_comp_equiv e.toEquiv c
  rw [PaperLib.SimpleGraph.isTwoBisection_iff, PaperLib.SimpleGraph.isTwoBisection_iff, hcd]
  refine and_congr_right fun _ ↦ ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · have heq := Nat.card_congr (ConnectedComponent.isoEquivSupp em.symm C)
    have hcard : C.supp.ncard = (em.symm.connectedComponentEquiv C).supp.ncard := by
      simpa [ConnectedComponent.ncard_supp] using heq
    rw [hcard]
    exact h _
  · have heq := Nat.card_congr (ConnectedComponent.isoEquivSupp em C)
    have hcard : C.supp.ncard = (em.connectedComponentEquiv C).supp.ncard := by
      simpa [ConnectedComponent.ncard_supp] using heq
    rw [hcard]
    exact h _

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasTwoBisection`. -/
theorem Iso.hasTwoBisection_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasTwoBisection G ↔ HasTwoBisection H := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (Iso.isTwoBisection_iff e c).mpr hc⟩⟩
  exact (Iso.isTwoBisection_iff e (c ∘ e.symm)).mp (by simpa [Function.comp_assoc] using hc)

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsTwoQuasiBisection`. -/
theorem Iso.isTwoQuasiBisection_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → Bool) :
    IsTwoQuasiBisection G (c ∘ e) ↔ IsTwoQuasiBisection H c := by
  let em := isoMonoGraph e c
  have hcd : colorDiff (c ∘ e) = colorDiff c := colorDiff_comp_equiv e.toEquiv c
  rw [PaperLib.SimpleGraph.isTwoQuasiBisection_iff, PaperLib.SimpleGraph.isTwoQuasiBisection_iff,
    hcd]
  refine and_congr_right fun _ ↦ ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · have heq := Nat.card_congr (ConnectedComponent.isoEquivSupp em.symm C)
    have hcard : C.supp.ncard = (em.symm.connectedComponentEquiv C).supp.ncard := by
      simpa [ConnectedComponent.ncard_supp] using heq
    rw [hcard]
    exact h _
  · have heq := Nat.card_congr (ConnectedComponent.isoEquivSupp em C)
    have hcard : C.supp.ncard = (em.connectedComponentEquiv C).supp.ncard := by
      simpa [ConnectedComponent.ncard_supp] using heq
    rw [hcard]
    exact h _

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasTwoQuasiBisection`. -/
theorem Iso.hasTwoQuasiBisection_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasTwoQuasiBisection G ↔ HasTwoQuasiBisection H := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (Iso.isTwoQuasiBisection_iff e c).mpr hc⟩⟩
  exact (Iso.isTwoQuasiBisection_iff e (c ∘ e.symm)).mp (by simpa [Function.comp_assoc] using hc)

end BisectionDefs

/-! ### 3. Conjectures and Canonical Witnesses -/

section ConjecturesAndWitnesses

private lemma iso_isRegularOfDegree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (H.neighborSet w)] (d : ℕ) :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  have hdeg : ∀ v : V, G.degree v = H.degree (e v) := fun v ↦ by
    rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.mapNeighborSet v)
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · rw [← e.apply_symm_apply w, ← hdeg (e.symm w)]
    exact h (e.symm w)
  · rw [hdeg v]
    exact h (e v)

private lemma iso_forall_not_isBridge_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (∀ s : Sym2 V, ¬ G.IsBridge s) ↔ (∀ s : Sym2 W, ¬ H.IsBridge s) := by
  have hbr : ∀ u v : V, G.IsBridge s(u, v) ↔ H.IsBridge s(e u, e v) := by
    intro u v
    rw [isBridge_iff_forall_walk_mem_edges, isBridge_iff_forall_walk_mem_edges]
    refine ⟨fun h q ↦ ?_, fun h p ↦ ?_⟩
    · have hmem := h ((q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v))
      rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e', he', hmap⟩ := hmem
      have : e' = s(e u, e v) := by
        have := congrArg (Sym2.map e) hmap
        simpa [Sym2.map_map] using this
      exact this ▸ he'
    · have hmem := h (p.map e.toHom)
      rw [Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e', he', hmap⟩ := hmem
      have : e' = s(u, v) := by
        have := congrArg (Sym2.map e.symm) hmap
        simpa [Sym2.map_map] using this
      exact this ▸ he'
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · obtain ⟨u, v⟩ := s
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, ← hbr]
    exact h s(e.symm u, e.symm v)
  · obtain ⟨u, v⟩ := s
    rw [hbr]
    exact h s(e u, e v)

/-- **Ban–Linial Conjecture**: every finite connected bridgeless $3$-regular simple graph not
isomorphic to the Petersen graph admits a $2$-bisection. Formulated canonically on `Fin n`
(see `PaperLib.SimpleGraph.banLinialConjecture_iff` for the universe-polymorphic
characterization). -/
def BanLinialConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)],
    G.Connected → (∀ e : Sym2 (Fin n), ¬ G.IsBridge e) → G.IsRegularOfDegree 3 →
      IsEmpty (G ≃g petersenGraph) → HasTwoBisection G

lemma banLinialConjecture_def :
    BanLinialConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)],
        G.Connected → (∀ e : Sym2 (Fin n), ¬ G.IsBridge e) → G.IsRegularOfDegree 3 →
          IsEmpty (G ≃g petersenGraph) → HasTwoBisection G := by rfl

@[grind =]
lemma banLinialConjecture_iff_fin :
    BanLinialConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)],
        G.Connected → (∀ e : Sym2 (Fin n), ¬ G.IsBridge e) → G.IsRegularOfDegree 3 →
          IsEmpty (G ≃g petersenGraph) → HasTwoBisection G := by rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.BanLinialConjecture` over
arbitrary finite vertex types. -/
theorem banLinialConjecture_iff.{u} :
    BanLinialConjecture ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
        G.Connected → (∀ e : Sym2 V, ¬ G.IsBridge e) → G.IsRegularOfDegree 3 →
          IsEmpty (G ≃g petersenGraph) → HasTwoBisection G := by
  classical
  refine ⟨fun h V _ G _ hconn hbr hreg hne ↦ ?_, fun h n G _ hconn hbr hreg hne ↦ ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    let iso : G.comap (Fintype.equivFin V).symm ≃g G := Iso.comap (Fintype.equivFin V).symm G
    exact (Iso.hasTwoBisection_iff iso).mp
      (h (Fintype.card V) _ (iso.symm.connected_iff.mp hconn)
        ((iso_forall_not_isBridge_iff iso).mpr hbr)
        ((iso_isRegularOfDegree_iff iso 3).mpr hreg)
        ⟨fun f ↦ hne.false (iso.symm.trans f)⟩)
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    exact (Iso.hasTwoBisection_iff iso).mp
      (h (ULift.{u} (Fin n)) _ (iso.symm.connected_iff.mp hconn)
        ((iso_forall_not_isBridge_iff iso).mpr hbr)
        ((iso_isRegularOfDegree_iff iso 3).mpr hreg)
        ⟨fun f ↦ hne.false (iso.symm.trans f)⟩)

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.BanLinialConjecture`. -/
theorem BanLinialConjecture.hasTwoBisection.{u} (h : BanLinialConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (hbr : ∀ e : Sym2 V, ¬ G.IsBridge e) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g petersenGraph)) : HasTwoBisection G :=
  banLinialConjecture_iff.{u}.mp h V G hconn hbr hreg hne

/-- **Quasi-Bisection Conjecture**: every finite $3$-regular simple graph admits a
$2$-quasi-bisection. Formulated canonically on `Fin n` (see
`PaperLib.SimpleGraph.quasiBisectionConjecture_iff` for the universe-polymorphic
characterization). -/
def QuasiBisectionConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)],
    G.IsRegularOfDegree 3 → HasTwoQuasiBisection G

lemma quasiBisectionConjecture_def :
    QuasiBisectionConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)],
        G.IsRegularOfDegree 3 → HasTwoQuasiBisection G := by rfl

@[grind =]
lemma quasiBisectionConjecture_iff_fin :
    QuasiBisectionConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)],
        G.IsRegularOfDegree 3 → HasTwoQuasiBisection G := by rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.QuasiBisectionConjecture` over
arbitrary finite vertex types. -/
theorem quasiBisectionConjecture_iff.{u} :
    QuasiBisectionConjecture ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
        G.IsRegularOfDegree 3 → HasTwoQuasiBisection G := by
  classical
  refine ⟨fun h V _ G _ hreg ↦ ?_, fun h n G _ hreg ↦ ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    let iso : G.comap (Fintype.equivFin V).symm ≃g G := Iso.comap (Fintype.equivFin V).symm G
    exact (Iso.hasTwoQuasiBisection_iff iso).mp
      (h (Fintype.card V) _ ((iso_isRegularOfDegree_iff iso 3).mpr hreg))
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    exact (Iso.hasTwoQuasiBisection_iff iso).mp
      (h (ULift.{u} (Fin n)) _ ((iso_isRegularOfDegree_iff iso 3).mpr hreg))

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.QuasiBisectionConjecture`. -/
theorem QuasiBisectionConjecture.hasTwoQuasiBisection.{u} (h : QuasiBisectionConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (hreg : G.IsRegularOfDegree 3) : HasTwoQuasiBisection G :=
  quasiBisectionConjecture_iff.{u}.mp h V G hreg

/-- Positive witness: the complete graph $K_4$ admits a $2$-bisection (`0, 1 ↦ true`,
`2, 3 ↦ false`). -/
theorem hasTwoBisection_completeGraph_fin_four : HasTwoBisection (completeGraph (Fin 4)) := by
  refine ⟨fun i ↦ decide (i.val < 2), ?_⟩
  rw [isTwoBisection_iff_forall_degree_le_one, colorDiff_eq_card_filter]
  refine ⟨by decide, fun v ↦ ?_⟩
  fin_cases v <;> decide

private lemma exists_adj_pair_true_of_card_ge_three (f : Fin 5 → Bool)
    (hc : 3 ≤ (Finset.univ.filter fun i ↦ f i = true).card) :
    ∃ i : Fin 5, f i = true ∧ f (i + 1) = true := by
  by_contra! h
  let ind (i : Fin 5) : ℕ := if f i = true then 1 else 0
  have hpair : ∀ i : Fin 5, ind i + ind (i + 1) ≤ 1 := fun i ↦ by
    by_cases h0 : f i = true <;> by_cases h1 : f (i + 1) = true
    · exact absurd h1 (h i h0)
    · simp [ind, h0, h1]
    · simp [ind, h0, h1]
    · simp [ind, h0, h1]
  have hcard : (Finset.univ.filter fun i ↦ f i = true).card = ∑ i : Fin 5, ind i := by
    rw [Finset.card_filter]
  have hsum : ∑ i : Fin 5, ind i = ind 0 + ind 1 + ind 2 + ind 3 + ind 4 :=
    Fin.sum_univ_five ind
  have h01 : ind 0 + ind 1 ≤ 1 := hpair 0
  have h12 : ind 1 + ind 2 ≤ 1 := hpair 1
  have h23 : ind 2 + ind 3 ≤ 1 := hpair 2
  have h34 : ind 3 + ind 4 ≤ 1 := hpair 3
  have h40 : ind 4 + ind 0 ≤ 1 := by simpa using hpair 4
  omega

/-- Negative witness: the Petersen graph admits no $2$-bisection. -/
theorem not_hasTwoBisection_petersenGraph : ¬ HasTwoBisection petersenGraph := by
  rintro ⟨c₀, hc₀⟩
  have hmaj : ∃ c : Fin 5 × Bool → Bool, IsTwoBisection petersenGraph c ∧
      3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ c (i, false) = true).card := by
    by_cases h : 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ c₀ (i, false) = true).card
    · exact ⟨c₀, hc₀, h⟩
    · refine ⟨fun v ↦ !c₀ v, hc₀.not, ?_⟩
      have hflt : (Finset.univ.filter fun i : Fin 5 ↦ (fun v ↦ !c₀ v) (i, false) = true) =
          Finset.univ.filter fun i : Fin 5 ↦ ¬(c₀ (i, false) = true) := by
        ext i; simp
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin 5 ↦ c₀ (i, false) = true)
      rw [Finset.card_univ, Fintype.card_fin, ← hflt] at hsum
      omega
  obtain ⟨c, hc, hout⟩ := hmaj
  obtain ⟨hdiff, hdeg⟩ := isTwoBisection_iff_forall_degree_le_one.mp hc
  have hfalse5 : (Finset.univ.filter fun v : Fin 5 × Bool ↦ c v = false).card = 5 := by
    rw [colorDiff_eq_card_filter] at hdiff
    have hsum : (Finset.univ.filter fun v : Fin 5 × Bool ↦ c v = true).card +
        (Finset.univ.filter fun v : Fin 5 × Bool ↦ c v = false).card = 10 := by
      simpa [Bool.not_eq_true] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun v : Fin 5 × Bool ↦ c v = true)
    omega
  have hadj_mono : ∀ {u v w : Fin 5 × Bool}, v ≠ w →
      (monoGraph petersenGraph c).Adj u v → ¬ (monoGraph petersenGraph c).Adj u w := by
    intro u v w hne huv huw
    have hle := hdeg u
    have hsub : {v, w} ⊆ (monoGraph petersenGraph c).neighborFinset u := by
      intro x hx
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact huv
      · rw [Finset.mem_singleton.mp hx]; exact huw
    have hcard : 2 ≤ ((monoGraph petersenGraph c).neighborFinset u).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hcard
    omega
  obtain ⟨i, hi0, hi1⟩ := exists_adj_pair_true_of_card_ge_three (fun j ↦ c (j, false)) hout
  have hm01 : (monoGraph petersenGraph c).Adj (i, false) (i + 1, false) :=
    ⟨by simp, hi0.trans hi1.symm⟩
  have hf_o4 : c (i + 4, false) = false := by
    by_contra ht
    have ht' := Bool.eq_true_of_not_eq_false ht
    have heq : (i + 4) + 1 = i := by rw [add_assoc, show (4 + 1 : Fin 5) = 0 from rfl, add_zero]
    refine hadj_mono (by fin_cases i <;> decide) hm01
      ⟨by simp [heq], hi0.trans ht'.symm⟩
  have hf_n0 : c (i, true) = false := by
    by_contra ht
    have ht' := Bool.eq_true_of_not_eq_false ht
    refine hadj_mono (by simp) hm01 ⟨by simp, hi0.trans ht'.symm⟩
  have hf_o2 : c (i + 2, false) = false := by
    by_contra ht
    have ht' := Bool.eq_true_of_not_eq_false ht
    have heq : (i + 1) + 1 = i + 2 := by
      rw [add_assoc, show (1 + 1 : Fin 5) = 2 from rfl]
    refine hadj_mono (by fin_cases i <;> decide) hm01.symm
      ⟨by simp [heq], hi1.trans ht'.symm⟩
  have hf_n1 : c (i + 1, true) = false := by
    by_contra ht
    have ht' := Bool.eq_true_of_not_eq_false ht
    refine hadj_mono (by simp) hm01.symm ⟨by simp, hi1.trans ht'.symm⟩
  have ht_o3 : c (i + 3, false) = true := by
    by_contra hf
    have hf' := Bool.eq_false_of_not_eq_true hf
    have hsub : (Finset.univ.filter fun j : Fin 5 ↦ c (j, false) = true) ⊆ {i, i + 1} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hj5 : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
        fin_cases i <;> fin_cases j <;> decide
      rcases hj5 with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd (hj.2.symm.trans hf_o2) (by decide)
      · exact absurd (hj.2.symm.trans hf') (by decide)
      · exact absurd (hj.2.symm.trans hf_o4) (by decide)
    have hcard := Finset.card_le_card hsub
    have h2 : ({i, i + 1} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    omega
  let forced : Finset (Fin 5 × Bool) :=
    {(i + 2, false), (i + 4, false), (i, true), (i + 1, true)}
  have hforced_card : forced.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    exact Nat.succ_le_succ Finset.card_le_two
  have hex : ∃ v ∈ Finset.univ.filter (fun v : Fin 5 × Bool ↦ c v = false), v ∉ forced := by
    by_contra! hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv_f, hv_nf⟩ := hex
  rw [Finset.mem_filter] at hv_f
  have hcases : v = (i + 2, true) ∨ v = (i + 3, true) ∨ v = (i + 4, true) := by
    rcases v with ⟨j, b⟩
    have hj5 : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;> decide
    cases b
    · rcases hj5 with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hv_f.2.symm.trans hi0) (by decide)
      · exact absurd (hv_f.2.symm.trans hi1) (by decide)
      · exact absurd (by simp [forced]) hv_nf
      · exact absurd (hv_f.2.symm.trans ht_o3) (by decide)
      · exact absurd (by simp [forced]) hv_nf
    · rcases hj5 with rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp [forced]) hv_nf
      · exact absurd (by simp [forced]) hv_nf
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rcases hcases with rfl | rfl | rfl
  · exact hadj_mono (by simp)
      ⟨by simp, hv_f.2.trans hf_o2.symm⟩
      ⟨by simp, hv_f.2.trans hf_n0.symm⟩
  · have heq1 : (i + 3) + 2 = i := by rw [add_assoc, show (3 + 2 : Fin 5) = 0 from rfl, add_zero]
    have heq2 : (i + 1) + 2 = i + 3 := by rw [add_assoc, show (1 + 2 : Fin 5) = 3 from rfl]
    exact hadj_mono (by fin_cases i <;> decide)
      ⟨by simp [heq1], hv_f.2.trans hf_n0.symm⟩
      ⟨by simp [heq2], hv_f.2.trans hf_n1.symm⟩
  · have heq : (i + 4) + 2 = i + 1 := by rw [add_assoc, show (4 + 2 : Fin 5) = 1 from rfl]
    exact hadj_mono (by simp)
      ⟨by simp, hv_f.2.trans hf_o4.symm⟩
      ⟨by simp [heq], hv_f.2.trans hf_n1.symm⟩

/-- Positive witness: the Petersen graph admits a $2$-quasi-bisection with color-class sizes
`6` and `4` (`|colorDiff| = 2`). -/
theorem hasTwoQuasiBisection_petersenGraph : HasTwoQuasiBisection petersenGraph := by
  refine ⟨fun (i, b) ↦ !(decide ((b = false ∧ (i = 0 ∨ i = 2)) ∨
    (b = true ∧ (i = 3 ∨ i = 4)))), ?_⟩
  rw [isTwoQuasiBisection_iff_forall_degree_le_one, colorDiff_eq_card_filter]
  refine ⟨by decide, fun v ↦ ?_⟩
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

end ConjecturesAndWitnesses

end PaperLib.SimpleGraph
