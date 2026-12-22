module

public import PaperLib.Combinatorics.EdgeColoring.MultigraphVizing
public import PaperLib.Combinatorics.Graph.Biadjacency

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Multigraph Equitable Edge Coloring and List-Shannon Theorem

This module develops multigraph degree and multiplicity maxima, equitable proper edge colorings via
two-color Kempe component swaps, multigraph list edge coloring and greedy bounds, and the
Borodin–Kostochka–Woodall list-Shannon theorem (with Shannon's bound as a corollary).

Edge multiplicities `Graph.edgeMultiplicity` are reused from
`PaperLib.Combinatorics.Graph.Biadjacency`, and the fat-triangle sharpness witness
`Graph.fatTriangle` is reused from `PaperLib.Combinatorics.EdgeColoring.MultigraphVizing`.

## Main declarations

- `Graph.maxIncidenceCount`, `Graph.maxMultiplicity`: maximum vertex incidence count and edge
  multiplicity of a finite multigraph, with `≤`-iff characterizations and monotonicity.
- `Graph.IsEquitableEdgeColoring`, `Graph.IsKempeBalanceStep`,
  `Graph.exists_kempeBalanceStep_transfer`, `Graph.exists_isEquitableEdgeColoring_within_steps`,
  `Graph.exists_isEquitableEdgeColoring`: equitable proper edge colorings reached in at most `2k`
  Kempe balancing steps.
- `Graph.IsListEdgeColoring`, `Graph.exists_isListEdgeColoring_greedy`,
  `Graph.exists_isListEdgeColoring_greedy_of_maxDegree`, `Graph.nonempty_edgeColoring_greedy`:
  multigraph list edge coloring and greedy bounds.
- `Graph.exists_isListEdgeColoring_shannon`, `Graph.nonempty_edgeColoring_shannon`,
  `Graph.chromaticNumber_lineGraph_le_shannon`: Borodin–Kostochka–Woodall list-Shannon theorem and
  Shannon's `Δ + ⌊Δ / 2⌋` edge-coloring theorem.
- `Graph.witness_isEquitableEdgeColoring_twoMatchingFinFour`,
  `Graph.witness_isKempeBalanceStep_twoMatchingFinFour`, `Graph.fatTriangle_shannon_sharp`,
  `Graph.witness_isListEdgeColoring_fatTriangle`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Finset Set
open scoped Graph

namespace Graph

/-! ### 1. Multigraph Degree and Multiplicity API -/

section DegreeMultiplicity

variable {α β : Type*} {G H : Graph α β}

/-- The edge multiplicity between `x` and `y` is at most the incidence count at `x`. -/
theorem edgeMultiplicity_le_incidenceCount_left [Finite E(G)] (x y : α) :
    G.edgeMultiplicity x y ≤ G.incidenceCount x := by
  rw [G.edgeMultiplicity_def, G.incidenceCount_def]
  exact Set.ncard_le_ncard (G.linkEdgeSet_subset_incidenceSet_left x y) (G.finite_incidenceSet x)

/-- The edge multiplicity between `x` and `y` is at most the incidence count at `y`. -/
theorem edgeMultiplicity_le_incidenceCount_right [Finite E(G)] (x y : α) :
    G.edgeMultiplicity x y ≤ G.incidenceCount y := by
  rw [G.edgeMultiplicity_symm]; exact G.edgeMultiplicity_le_incidenceCount_left y x

/-- In a loopless multigraph, every diagonal edge multiplicity is zero. -/
@[simp] theorem edgeMultiplicity_self_eq_zero [G.Loopless] (x : α) :
    G.edgeMultiplicity x x = 0 := by
  rw [G.edgeMultiplicity_def, show G.linkEdgeSet x x = ∅ by
    ext e; simp only [mem_linkEdgeSet_iff, mem_empty_iff_false, iff_false]
    exact fun h ↦ G.not_isLoopAt e x h, Set.ncard_empty]

/-- In a simple graph (loopless with no parallel edges), every edge multiplicity is at most `1`. -/
theorem edgeMultiplicity_le_one [G.Simple] (x y : α) : G.edgeMultiplicity x y ≤ 1 := by
  rw [G.edgeMultiplicity_def]
  by_cases hne : (G.linkEdgeSet x y).Nonempty
  · obtain ⟨e, he⟩ := hne
    rw [show G.linkEdgeSet x y = {e} by
      ext f; exact ⟨fun hf ↦ ((G.mem_linkEdgeSet_iff x y f).mp hf).eq
        ((G.mem_linkEdgeSet_iff x y e).mp he), fun hf ↦ hf ▸ he⟩, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le 1

/-- On a multigraph with `Fintype E(G)`, the filtered count of edges incident to `x` equals
`G.incidenceCount x`. -/
theorem card_filter_inc_eq_incidenceCount (G : Graph α β) (x : α)
    [Fintype E(G)] [DecidablePred (fun e : E(G) ↦ G.Inc e.val x)] :
    (Finset.univ.filter fun f : E(G) ↦ G.Inc f.val x).card = G.incidenceCount x := by
  classical
  rw [G.incidenceCount_def, ← Set.ncard_coe_finset]
  have hbij : (Finset.univ.filter fun f : E(G) ↦ G.Inc f.val x).card =
      (G.finite_incidenceSet x).toFinset.card :=
    Finset.card_bij (fun f _ ↦ f.val)
      (fun f hf ↦ (G.finite_incidenceSet x).mem_toFinset.mpr (Finset.mem_filter.mp hf).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ have hinc := (G.finite_incidenceSet x).mem_toFinset.mp hb;
        ⟨⟨b, hinc.edge_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩)
  rw [Set.ncard_coe_finset, hbij, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Maximum incidence count (maximum degree) of a multigraph over `V(G)` (`0` if `V(G)` is empty
or degrees are unbounded). -/
noncomputable def maxIncidenceCount (G : Graph α β) : ℕ := sSup (G.incidenceCount '' V(G))

/-- Definitional expansion of `Graph.maxIncidenceCount`. -/
theorem maxIncidenceCount_def (G : Graph α β) :
    G.maxIncidenceCount = sSup (G.incidenceCount '' V(G)) := rfl

private theorem incidenceCount_eq_zero_of_not_mem (G : Graph α β) {x : α} (hx : x ∉ V(G)) :
    G.incidenceCount x = 0 := by
  rw [G.incidenceCount_def, show G.incidenceSet x = ∅ by
    ext e; simp only [mem_incidenceSet, mem_empty_iff_false, iff_false]
    exact fun h ↦ hx h.vertex_mem, Set.ncard_empty]

/-- On a finite-vertex multigraph, every vertex's incidence count is at most
`G.maxIncidenceCount`. -/
theorem incidenceCount_le_maxIncidenceCount [Finite V(G)] (x : α) :
    G.incidenceCount x ≤ G.maxIncidenceCount := by
  by_cases hx : x ∈ V(G)
  · rw [maxIncidenceCount_def]
    exact le_csSup ((Set.finite_coe_iff.mp inferInstance).image _).bddAbove ⟨x, hx, rfl⟩
  · rw [incidenceCount_eq_zero_of_not_mem G hx]; exact Nat.zero_le _

/-- Characterization of upper bounds on `G.maxIncidenceCount` when `V(G)` is finite. -/
theorem maxIncidenceCount_le_iff [Finite V(G)] {d : ℕ} :
    G.maxIncidenceCount ≤ d ↔ ∀ x ∈ V(G), G.incidenceCount x ≤ d :=
  ⟨fun hd x _ ↦ (G.incidenceCount_le_maxIncidenceCount x).trans hd, fun h ↦
    csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)⟩

/-- Monotonicity of `Graph.maxIncidenceCount` under the subgraph order `H ≤ G`. -/
theorem maxIncidenceCount_ofLE [Finite V(G)] [Finite E(G)] (hHG : H ≤ G) :
    H.maxIncidenceCount ≤ G.maxIncidenceCount := by
  have : Finite V(H) := Set.finite_coe_iff.mpr
    ((Set.finite_coe_iff.mp inferInstance).subset hHG.vertexSet_mono)
  rw [H.maxIncidenceCount_le_iff]; intro x _
  refine (?_ : H.incidenceCount x ≤ G.incidenceCount x).trans
    (G.incidenceCount_le_maxIncidenceCount x)
  rw [H.incidenceCount_def, G.incidenceCount_def]
  exact Set.ncard_le_ncard (fun _ he ↦ he.mono hHG) (G.finite_incidenceSet x)

/-- Maximum edge multiplicity of a multigraph over `V(G) × V(G)` (`0` if `V(G)` is empty or
multiplicities are unbounded). -/
noncomputable def maxMultiplicity (G : Graph α β) : ℕ :=
  sSup ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' (V(G) ×ˢ V(G)))

/-- Definitional expansion of `Graph.maxMultiplicity`. -/
theorem maxMultiplicity_def (G : Graph α β) :
    G.maxMultiplicity = sSup ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' (V(G) ×ˢ V(G))) :=
  rfl

private theorem edgeMultiplicity_eq_zero_of_not_mem (G : Graph α β) {x y : α}
    (h : x ∉ V(G) ∨ y ∉ V(G)) : G.edgeMultiplicity x y = 0 := by
  rw [G.edgeMultiplicity_def, show G.linkEdgeSet x y = ∅ by
    ext e; simp only [mem_linkEdgeSet_iff, mem_empty_iff_false, iff_false]
    exact fun hlink ↦ h.elim (fun hx ↦ hx hlink.left_mem) (fun hy ↦ hy hlink.right_mem),
    Set.ncard_empty]

/-- On a finite-vertex multigraph, every edge multiplicity is at most `G.maxMultiplicity`. -/
theorem edgeMultiplicity_le_maxMultiplicity [Finite V(G)] (x y : α) :
    G.edgeMultiplicity x y ≤ G.maxMultiplicity := by
  by_cases hxy : x ∈ V(G) ∧ y ∈ V(G)
  · rw [maxMultiplicity_def]; have hV : V(G).Finite := Set.finite_coe_iff.mp inferInstance
    exact le_csSup ((hV.prod hV).image _).bddAbove ⟨(x, y), hxy, rfl⟩
  · rw [not_and_or] at hxy; rw [edgeMultiplicity_eq_zero_of_not_mem G hxy]; exact Nat.zero_le _

/-- Characterization of upper bounds on `G.maxMultiplicity` when `V(G)` is finite. -/
theorem maxMultiplicity_le_iff [Finite V(G)] {m : ℕ} :
    G.maxMultiplicity ≤ m ↔ ∀ x ∈ V(G), ∀ y ∈ V(G), G.edgeMultiplicity x y ≤ m :=
  ⟨fun hm x _ y _ ↦ (G.edgeMultiplicity_le_maxMultiplicity x y).trans hm, fun h ↦
    csSup_le' (by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact h x hx y hy)⟩

end DegreeMultiplicity

/-! ### 2. Equitable Edge Colorings and Kempe Component Balancing -/

section EquitableColoring

variable {α β ι : Type*} {G : Graph α β}

/-- A proper edge coloring `c : G.EdgeColoring ι` is **equitable** if the cardinalities of any two
color classes differ by at most one. -/
def IsEquitableEdgeColoring (G : Graph α β) (c : G.EdgeColoring ι) : Prop :=
  ∀ i j : ι, (c ⁻¹' {i}).ncard ≤ (c ⁻¹' {j}).ncard + 1

/-- Definitional expansion of `Graph.IsEquitableEdgeColoring`. -/
theorem isEquitableEdgeColoring_def (G : Graph α β) (c : G.EdgeColoring ι) :
    G.IsEquitableEdgeColoring c = ∀ i j : ι, (c ⁻¹' {i}).ncard ≤ (c ⁻¹' {j}).ncard + 1 := rfl

/-- Logical characterization of `Graph.IsEquitableEdgeColoring`. -/
@[simp, grind =] theorem isEquitableEdgeColoring_iff {G : Graph α β} {c : G.EdgeColoring ι} :
    G.IsEquitableEdgeColoring c ↔ ∀ i j : ι, (c ⁻¹' {i}).ncard ≤ (c ⁻¹' {j}).ncard + 1 := Iff.rfl

private theorem ncard_preimage_eq_card_filter [Fintype E(G)] [DecidableEq ι]
    (c : G.EdgeColoring ι) (i : ι) :
    (c ⁻¹' {i}).ncard = (Finset.univ.filter fun e : E(G) ↦ c e = i).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext e; simp

private theorem sum_ncard_preimage_eq_natCard [Finite E(G)] [Fintype ι] (c : G.EdgeColoring ι) :
    ∑ i : ι, (c ⁻¹' {i}).ncard = Nat.card E(G) := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  simp_rw [ncard_preimage_eq_card_filter, Nat.card_eq_fintype_card]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun e : E(G) ↦ c e)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

/-- In an equitable edge coloring of a finite-edge multigraph with `Fintype ι`, every color class
`i` satisfies `|ι| * |c⁻¹(i)| ≤ |E(G)| + |ι| - 1`. -/
theorem IsEquitableEdgeColoring.card_colorClass_mul_le [Finite E(G)] [Fintype ι]
    {c : G.EdgeColoring ι} (hc : G.IsEquitableEdgeColoring c) (i : ι) :
    Fintype.card ι * (c ⁻¹' {i}).ncard ≤ Nat.card E(G) + Fintype.card ι - 1 := by
  classical
  have hsum := sum_ncard_preimage_eq_natCard c
  have h1 : ∑ _j ∈ Finset.univ.erase i, (c ⁻¹' {i}).ncard ≤
      ∑ j ∈ Finset.univ.erase i, ((c ⁻¹' {j}).ncard + 1) := Finset.sum_le_sum fun j _ ↦ hc i j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    mul_one] at h1
  have hl := Finset.add_sum_erase Finset.univ (fun _ : ι ↦ (c ⁻¹' {i}).ncard) (Finset.mem_univ i)
  have hr := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (c ⁻¹' {j}).ncard) (Finset.mem_univ i)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul] at hl
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1 hl
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩; omega

/-- In an equitable edge coloring of a finite-edge multigraph with `Fintype ι`, every color class
has cardinality at most `⌈|E(G)| / |ι|⌉ = (|E(G)| + |ι| - 1) / |ι|`. -/
theorem IsEquitableEdgeColoring.card_colorClass_le_ceil [Finite E(G)] [Fintype ι]
    {c : G.EdgeColoring ι} (hc : G.IsEquitableEdgeColoring c) (i : ι) :
    (c ⁻¹' {i}).ncard ≤ (Nat.card E(G) + Fintype.card ι - 1) / Fintype.card ι :=
  (Nat.le_div_iff_mul_le (Fintype.card_pos_iff.mpr ⟨i⟩)).mpr
    (by rw [mul_comm]; exact hc.card_colorClass_mul_le i)

/-- Two proper edge colorings `c, c'` of `G` are related by a single **Kempe balancing step** if
there exist distinct colors `i ≠ j` such that `c'` fixes all edges outside `c ⁻¹' {i, j}`, maps
`c ⁻¹' {i, j}` into `{i, j}`, flips `i ↔ j` uniformly on each connected component of the
`(i, j)`-colored subgraph of `G.lineGraph`, and strictly decreases `(c ⁻¹' {i}).ncard` while
strictly increasing `(c ⁻¹' {j}).ncard`. -/
def IsKempeBalanceStep (G : Graph α β) (c c' : G.EdgeColoring ι) : Prop :=
  ∃ i j : ι, i ≠ j ∧
    (∀ e : E(G), c e ≠ i → c e ≠ j → c' e = c e) ∧
    (∀ e : E(G), (c e = i ∨ c e = j) → (c' e = i ∨ c' e = j)) ∧
    (∀ e₁ e₂ : E(G), G.lineGraph.Adj e₁ e₂ → (c e₁ = i ∨ c e₁ = j) → (c e₂ = i ∨ c e₂ = j) →
      (c' e₁ = c e₁ ↔ c' e₂ = c e₂)) ∧
    (c' ⁻¹' {i}).ncard < (c ⁻¹' {i}).ncard ∧
    (c ⁻¹' {j}).ncard < (c' ⁻¹' {j}).ncard

/-- Definitional expansion of `Graph.IsKempeBalanceStep`. -/
theorem isKempeBalanceStep_def (G : Graph α β) (c c' : G.EdgeColoring ι) :
    G.IsKempeBalanceStep c c' = (∃ i j : ι, i ≠ j ∧
      (∀ e : E(G), c e ≠ i → c e ≠ j → c' e = c e) ∧
      (∀ e : E(G), (c e = i ∨ c e = j) → (c' e = i ∨ c' e = j)) ∧
      (∀ e₁ e₂ : E(G), G.lineGraph.Adj e₁ e₂ → (c e₁ = i ∨ c e₁ = j) → (c e₂ = i ∨ c e₂ = j) →
        (c' e₁ = c e₁ ↔ c' e₂ = c e₂)) ∧
      (c' ⁻¹' {i}).ncard < (c ⁻¹' {i}).ncard ∧ (c ⁻¹' {j}).ncard < (c' ⁻¹' {j}).ncard) := rfl

/-- Logical characterization of `Graph.IsKempeBalanceStep`. -/
@[simp, grind =]
theorem isKempeBalanceStep_iff {G : Graph α β} {c c' : G.EdgeColoring ι} :
    G.IsKempeBalanceStep c c' ↔ ∃ i j : ι, i ≠ j ∧
      (∀ e : E(G), c e ≠ i → c e ≠ j → c' e = c e) ∧
      (∀ e : E(G), (c e = i ∨ c e = j) → (c' e = i ∨ c' e = j)) ∧
      (∀ e₁ e₂ : E(G), G.lineGraph.Adj e₁ e₂ → (c e₁ = i ∨ c e₁ = j) → (c e₂ = i ∨ c e₂ = j) →
        (c' e₁ = c e₁ ↔ c' e₂ = c e₂)) ∧
      (c' ⁻¹' {i}).ncard < (c ⁻¹' {i}).ncard ∧ (c ⁻¹' {j}).ncard < (c' ⁻¹' {j}).ncard := Iff.rfl

private theorem card_le_card_connectedComponent_add_card_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.ConnectedComponent] :
    Fintype.card V ≤ Fintype.card H.ConnectedComponent + H.edgeFinset.card := by
  classical
  suffices ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.ConnectedComponent],
      H.edgeFinset.card = m → Fintype.card V ≤ Fintype.card H.ConnectedComponent + m from
    this _ H rfl
  intro m; induction m with
  | zero =>
    intro H _ _ hm
    have hbot : H = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro h
      have hm0 : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr h)
      rw [Finset.card_eq_zero.mp hm] at hm0; exact Finset.notMem_empty _ hm0
    subst hbot
    exact (Fintype.card_le_of_injective (⊥ : SimpleGraph V).connectedComponentMk fun _ _ h ↦ by
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
      cases p with | nil => rfl | cons h _ => exact False.elim h).trans (Nat.le_add_right _ _)
  | succ m ih =>
    intro H _ _ hm
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
    induction e using Sym2.ind with | _ u v =>
    let H' : SimpleGraph V := H.deleteEdges {s(u, v)}
    have hIH := ih H' (by
      rw [show H'.edgeFinset = H.edgeFinset.erase s(u, v) by
          ext x; simp [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm],
        Finset.card_erase_of_mem he, hm, Nat.add_sub_cancel])
    have hkey : ∀ (x y : V), H.Reachable x y → H'.Reachable x y ∨
        ((H'.Reachable x u ∨ H'.Reachable x v) ∧ (H'.Reachable y u ∨ H'.Reachable y v)) := by
      intro x y ⟨w⟩; induction w with
      | @nil a => exact Or.inl (.refl a)
      | @cons a b c hab _ ihp =>
        by_cases hstep : s(a, b) = s(u, v)
        · have hab' := Sym2.eq_iff.mp hstep
          have ha : H'.Reachable a u ∨ H'.Reachable a v :=
            hab'.imp (fun ⟨h, _⟩ ↦ h ▸ .refl a) (fun ⟨h, _⟩ ↦ h ▸ .refl a)
          have hb : H'.Reachable b u ∨ H'.Reachable b v :=
            hab'.symm.imp (fun ⟨_, h⟩ ↦ h ▸ .refl b) (fun ⟨_, h⟩ ↦ h ▸ .refl b)
          exact ihp.elim (fun hbc ↦ Or.inr ⟨ha, hb.imp (hbc.symm.trans ·) (hbc.symm.trans ·)⟩)
            (fun ⟨_, hc⟩ ↦ Or.inr ⟨ha, hc⟩)
        · have hab' : H'.Adj a b := ⟨hab, fun h ↦ hstep (Set.mem_singleton_iff.mp h.1)⟩
          exact ihp.elim (fun hbc ↦ Or.inl (hab'.reachable.trans hbc))
            (fun ⟨hb, hc⟩ ↦ Or.inr ⟨hb.imp (hab'.reachable.trans ·) (hab'.reachable.trans ·), hc⟩)
    let f := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (H.deleteEdges_le {s(u, v)}))
    let S : Finset H'.ConnectedComponent := Finset.univ.erase (H'.connectedComponentMk v)
    have hcardS : S.card ≤ Fintype.card H.ConnectedComponent := by
      refine (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
        fun K₁ hK₁ K₂ hK₂ hf ↦ ?_).trans_eq Finset.card_univ
      rcases K₁.exists_rep with ⟨x, rfl⟩; rcases K₂.exists_rep with ⟨y, rfl⟩
      rcases hkey x y (SimpleGraph.ConnectedComponent.exact hf) with hxy' | ⟨hx, hy⟩
      · exact SimpleGraph.ConnectedComponent.sound hxy'
      · exact SimpleGraph.ConnectedComponent.sound
          ((hx.resolve_right fun h ↦
              (Finset.mem_erase.mp hK₁).1 (SimpleGraph.ConnectedComponent.sound h)).trans
            (hy.resolve_right fun h ↦
              (Finset.mem_erase.mp hK₂).1 (SimpleGraph.ConnectedComponent.sound h)).symm)
    have hpos : 1 ≤ Fintype.card H'.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨H'.connectedComponentMk v⟩
    have hS : S.card = Fintype.card H'.ConnectedComponent - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega

private theorem bipartite_maxDegree_le_two_component_balance {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent] (p : W → Bool)
    (hbip : ∀ u v : W, H.Adj u v → p u ≠ p v)
    (hdeg : ∀ v : W, H.degree v ≤ 2) (K : H.ConnectedComponent) :
    (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = true).card ≤
      (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = false).card + 1 ∧
    (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = false).card ≤
      (Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = true).card + 1 := by
  classical
  let C : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K
  let CA : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = true
  let CB : Finset W := Finset.univ.filter fun v : W ↦ H.connectedComponentMk v = K ∧ p v = false
  have hdisj : Disjoint CA CB := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have h := (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2; cases h
  have hunion : CA ∪ CB = C := by
    ext v; simp only [CA, CB, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p v <;> simp
  have hCA_CB : CA.card + CB.card = C.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let HC : SimpleGraph C := H.induce (C : Set W)
  have hreachC : ∀ {a b : W}, H.Reachable a b → ∀ (ha : a ∈ C) (hb : b ∈ C),
      HC.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ⟨w⟩ ha hb; induction w with
    | @nil x => exact SimpleGraph.Reachable.refl (⟨x, ha⟩ : C)
    | @cons x y z hxy _ ihq =>
      have hy : y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (SimpleGraph.ConnectedComponent.sound hxy.reachable.symm).trans (Finset.mem_filter.mp ha).2⟩
      exact (SimpleGraph.Adj.reachable (G := HC) (u := ⟨x, ha⟩) (v := ⟨y, hy⟩) hxy).trans
        (ihq hy hb)
  obtain ⟨v₀, hv₀⟩ := K.exists_rep
  let x₀ : C := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  have hcomp_one : Fintype.card HC.ConnectedComponent = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨HC.connectedComponentMk x₀, fun L ↦ by
      rcases L.exists_rep with ⟨x, rfl⟩
      exact SimpleGraph.ConnectedComponent.sound (hreachC (SimpleGraph.ConnectedComponent.exact
        ((Finset.mem_filter.mp x.property).2.trans
            (Finset.mem_filter.mp x₀.property).2.symm)) x.property x₀.property)⟩
  have hV_le_E : C.card ≤ 1 + HC.edgeFinset.card := by
    have h1 := card_le_card_connectedComponent_add_card_edgeFinset HC
    rwa [hcomp_one, Fintype.card_coe] at h1
  have hdeg_eq : ∀ v : C, HC.degree v = H.degree v.val := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.val)
      (fun w hw ↦ (SimpleGraph.mem_neighborFinset H v.val w.val).mpr
        ((SimpleGraph.mem_neighborFinset HC v w).mp hw))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ by
        have hadj := (SimpleGraph.mem_neighborFinset H v.val w).mp hw
        have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          (SimpleGraph.ConnectedComponent.sound hadj.reachable.symm).trans
            (Finset.mem_filter.mp v.property).2⟩
        exact ⟨⟨w, hwC⟩, (SimpleGraph.mem_neighborFinset HC v ⟨w, hwC⟩).mpr hadj, rfl⟩
  have hflip : ∀ (b : Bool) (u v : W), H.Adj u v → H.connectedComponentMk u = K → p u = b →
      H.connectedComponentMk v = K ∧ p v = !b := fun b u v huv huK hup ↦
    ⟨(SimpleGraph.ConnectedComponent.sound huv.reachable.symm).trans huK, by
      have hne := hbip u v huv; rw [hup] at hne; cases b <;> cases hp : p v <;> simp_all⟩
  have hsum_A_eq_B : ∑ v ∈ CA, H.degree v = ∑ v ∈ CB, H.degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_sigma]
    refine Finset.card_bij (fun q _ ↦ ⟨q.2, q.1⟩) (fun ⟨v, w⟩ h ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun ⟨w, v⟩ h ↦ ?_)
    · rcases Finset.mem_sigma.mp h with ⟨hv, hw⟩
      have hadj := (SimpleGraph.mem_neighborFinset H v w).mp hw
      have ⟨hvK, hvp⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        hflip true v w hadj hvK hvp⟩, (SimpleGraph.mem_neighborFinset H w v).mpr hadj.symm⟩
    · rcases Finset.mem_sigma.mp h with ⟨hw, hv⟩
      have hadj := (SimpleGraph.mem_neighborFinset H w v).mp hv
      have ⟨hwK, hwp⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨⟨v, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        hflip false w v hadj hwK hwp⟩, (SimpleGraph.mem_neighborFinset H v w).mpr hadj.symm⟩, rfl⟩
  have hsum_split : ∑ v ∈ CA, H.degree v + ∑ v ∈ CB, H.degree v = 2 * HC.edgeFinset.card := by
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_coe_sort C (fun v ↦ H.degree v)]
    simpa only [hdeg_eq] using HC.sum_degrees_eq_twice_card_edges
  have hle : ∀ S : Finset W, ∑ v ∈ S, H.degree v ≤ 2 * S.card := fun S ↦
    (Finset.sum_le_sum fun v _ ↦ hdeg v).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have := hle CA; have := hle CB
  change CA.card ≤ CB.card + 1 ∧ CB.card ≤ CA.card + 1; omega

private theorem kempe_twoColor_degree_le_two (c : G.EdgeColoring ι) {i j : ι}
    (hij : i ≠ j) {S : Finset E(G)} (hS : ∀ e : E(G), e ∈ S ↔ c e = i ∨ c e = j) (v : S)
    [DecidableRel (G.lineGraph.induce (S : Set E(G))).Adj] :
    (G.lineGraph.induce (S : Set E(G))).degree v ≤ 2 := by
  classical
  let H : SimpleGraph S := G.lineGraph.induce (S : Set E(G))
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet v.val.property
  let opp : ι := if c v.val = i then j else i
  have h_opp : ∀ w : S, H.Adj v w → c w.val = opp := fun w hvw ↦ by
    have hne := c.valid hvw
    rcases (hS v.val).mp v.property with hvi | hvj
    · simp only [opp, hvi, ↓reduceIte]; exact ((hS w.val).mp w.property).resolve_left
        (hvi ▸ hne.symm)
    · simp only [opp, hvj, hij.symm, ↓reduceIte]
      exact ((hS w.val).mp w.property).resolve_right (hvj ▸ hne.symm)
  have hinc_le : ∀ z : α, ((H.neighborFinset v).filter fun w ↦ G.Inc w.val.val z).card ≤ 1 :=
    fun z ↦ Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
      have hc1 := h_opp w₁ ((SimpleGraph.mem_neighborFinset H v w₁).mp (Finset.mem_filter.mp hw₁).1)
      have hc2 := h_opp w₂ ((SimpleGraph.mem_neighborFinset H v w₂).mp (Finset.mem_filter.mp hw₂).1)
      by_contra hne
      exact c.ne_of_inc (fun h ↦ hne (Subtype.ext h)) (Finset.mem_filter.mp hw₁).2
        (Finset.mem_filter.mp hw₂).2 (hc1.trans hc2.symm)
  have hsub : H.neighborFinset v ⊆
      ((H.neighborFinset v).filter fun w ↦ G.Inc w.val.val x) ∪
      ((H.neighborFinset v).filter fun w ↦ G.Inc w.val.val y) := fun w hw ↦ by
    obtain ⟨_, z, hvz, hwz⟩ := Graph.lineGraph_adj.mp ((SimpleGraph.mem_neighborFinset H v w).mp hw)
    rcases hvz.eq_or_eq_of_isLink hxy with rfl | rfl
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwz⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwz⟩)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hinc_le x) (hinc_le y)))

private theorem kempe_swapFun_valid [DecidableEq ι] (c : G.EdgeColoring ι) {i j : ι}
    (hij : i ≠ j) (P : E(G) → Bool)
    (hP : ∀ e₁ e₂ : E(G), G.lineGraph.Adj e₁ e₂ →
      (c e₁ = i ∨ c e₁ = j) → (c e₂ = i ∨ c e₂ = j) → P e₁ = P e₂)
    {e₁ e₂ : E(G)} {x : α} (hne : e₁ ≠ e₂) (he₁ : G.Inc e₁ x) (he₂ : G.Inc e₂ x) :
    (let swap : E(G) → ι := fun e ↦
       if (c e = i ∨ c e = j) ∧ P e = true then (if c e = i then j else i) else c e
     swap e₁ ≠ swap e₂) := by
  dsimp only
  have hadj : G.lineGraph.Adj e₁ e₂ := Graph.lineGraph_adj.mpr ⟨hne, x, he₁, he₂⟩
  have hcne := c.valid hadj
  by_cases h1 : c e₁ = i ∨ c e₁ = j <;> by_cases h2 : c e₂ = i ∨ c e₂ = j
  · have hPeq := hP e₁ e₂ hadj h1 h2
    by_cases hP1 : P e₁ = true
    · have hP2 : P e₂ = true := hPeq ▸ hP1
      simp only [h1, h2, hP1, hP2, and_self, ↓reduceIte]
      by_cases h1i : c e₁ = i
      · have h2j : c e₂ = j := h2.resolve_left (h1i ▸ hcne.symm)
        simp only [h1i, h2j, hij.symm, ↓reduceIte]; exact hij.symm
      · have h1j : c e₁ = j := h1.resolve_left h1i
        have h2i : c e₂ = i := h2.resolve_right (h1j ▸ hcne.symm)
        simp only [h1i, h2i, ↓reduceIte]; exact hij
    · have hP2 : P e₂ ≠ true := hPeq ▸ hP1; simp [hP1, hP2, hcne]
  · simp only [h2, false_and, ↓reduceIte]; rw [not_or] at h2
    split_ifs; exacts [Ne.symm h2.2, Ne.symm h2.1, hcne]
  · simp only [h1, false_and, ↓reduceIte]; rw [not_or] at h1
    split_ifs; exacts [h1.2, h1.1, hcne]
  · simp only [h1, h2, false_and, ↓reduceIte]; exact hcne

private theorem kempe_sum_part_eq_ncard [Finite E(G)] (c : G.EdgeColoring ι) {i j : ι}
    {S : Finset E(G)} (hS : ∀ e, e ∈ S ↔ c e = i ∨ c e = j) (H : SimpleGraph S)
    [Fintype H.ConnectedComponent] [DecidableEq H.ConnectedComponent]
    (p : S → Bool) (b : Bool) (col0 : ι) (hcol0 : col0 = i ∨ col0 = j)
    (hiff : ∀ v : S, p v = b ↔ c v.val = col0) :
    ∑ K : H.ConnectedComponent,
      (Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = b).card =
      (c ⁻¹' {col0}).ncard := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  rw [ncard_preimage_eq_card_filter, show ∑ K : H.ConnectedComponent,
      (Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = b).card =
      (Finset.univ.filter fun v : S ↦ p v = b).card by
    rw [Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun K _ ↦ by congr 1; ext v; simp [and_comm]]
  refine Finset.card_bij (fun v _ ↦ v.val)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff v).mp (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
  have hce := (Finset.mem_filter.mp he).2
  have heS : e ∈ S := (hS e).mpr (hcol0.imp (hce.trans ·) (hce.trans ·))
  exact ⟨⟨e, heS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ⟨e, heS⟩).mpr hce⟩, rfl⟩

/-- **Kempe transfer lemma**: given a proper edge coloring `c : G.EdgeColoring ι` of a finite-edge
multigraph `G` and two colors `i, j : ι` with `(c ⁻¹' {j}).ncard + r ≤ (c ⁻¹' {i}).ncard`
and `1 ≤ r`, there exists a proper edge coloring `c'` obtained from `c` by a single Kempe
balancing step on `(i, j)` that transfers exactly `r` edges from color class `i` to color class `j`
and leaves all other color classes unchanged. -/
theorem exists_kempeBalanceStep_transfer [Finite E(G)]
    (c : G.EdgeColoring ι) (i j : ι) {r : ℕ} (hr_pos : 1 ≤ r)
    (hr_le : (c ⁻¹' {j}).ncard + r ≤ (c ⁻¹' {i}).ncard) :
    ∃ c' : G.EdgeColoring ι, G.IsKempeBalanceStep c c' ∧
      (c' ⁻¹' {i}).ncard = (c ⁻¹' {i}).ncard - r ∧ (c' ⁻¹' {j}).ncard = (c ⁻¹' {j}).ncard + r ∧
      ∀ k : ι, k ≠ i → k ≠ j → (c' ⁻¹' {k}).ncard = (c ⁻¹' {k}).ncard := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G); have hij : i ≠ j := fun h ↦ by subst h; omega
  let S : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ c e = i ∨ c e = j
  have hS : ∀ e : E(G), e ∈ S ↔ c e = i ∨ c e = j := fun e ↦ by simp [S]
  let H : SimpleGraph S := G.lineGraph.induce (S : Set E(G))
  let p : S → Bool := fun e ↦ decide (c e.val = i)
  have hbip : ∀ u v : S, H.Adj u v → p u ≠ p v := fun u v huv ↦ by
    have hne := c.valid huv
    rcases (hS u.val).mp u.property with hui | huj <;> rcases
        (hS v.val).mp v.property with hvi | hvj
    exacts [absurd (hui.trans hvi.symm) hne, by simp [p, hui, hvj, hij.symm],
      by simp [p, huj, hvi, hij.symm], absurd (huj.trans hvj.symm) hne]
  let CA (K : H.ConnectedComponent) :=
    Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = true
  let CB (K : H.ConnectedComponent) :=
    Finset.univ.filter fun v : S ↦ H.connectedComponentMk v = K ∧ p v = false
  have hbal := bipartite_maxDegree_le_two_component_balance H p hbip
    (fun v ↦ kempe_twoColor_degree_le_two c hij hS v)
  have hsumA : ∑ K : H.ConnectedComponent, (CA K).card = (c ⁻¹' {i}).ncard :=
    kempe_sum_part_eq_ncard c hS H p true i (Or.inl rfl) (fun v ↦ by simp [p])
  have hsumB : ∑ K : H.ConnectedComponent, (CB K).card = (c ⁻¹' {j}).ncard :=
    kempe_sum_part_eq_ncard c hS H p false j (Or.inr rfl) (fun v ↦ by
      simp only [p, decide_eq_false_iff_not]
      exact ⟨fun h ↦ ((hS v.val).mp v.property).resolve_left h, fun h hci ↦ hij (hci.symm.trans h)⟩)
  let D : Finset H.ConnectedComponent := Finset.univ.filter fun K ↦ (CA K).card = (CB K).card + 1
  have hr_le_D : r ≤ D.card := by
    have hsum_le := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) ↦ (by
      have hK : (CA K).card ≤ (CB K).card + 1 := (hbal K).1
      by_cases hKD : K ∈ D
      · simp only [hKD, ↓reduceIte]; exact hK
      · simp only [hKD, ↓reduceIte, add_zero]
        have hne : (CA K).card ≠ (CB K).card + 1 :=
          fun h ↦ hKD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega : (CA K).card ≤ (CB K).card + (if K ∈ D then 1 else 0))
    rw [Finset.sum_add_distrib, Finset.sum_boole, hsumA, hsumB] at hsum_le; simp at hsum_le; omega
  obtain ⟨U, hUD, hUcard⟩ := Finset.exists_subset_card_eq hr_le_D
  let P : E(G) → Bool := fun e ↦
    if he : e ∈ S then decide (H.connectedComponentMk ⟨e, he⟩ ∈ U) else false
  have hP : ∀ e₁ e₂ : E(G), G.lineGraph.Adj e₁ e₂ →
      (c e₁ = i ∨ c e₁ = j) → (c e₂ = i ∨ c e₂ = j) → P e₁ = P e₂ := fun e₁ e₂ hadj h1 h2 ↦ by
    have h1S := (hS e₁).mpr h1; have h2S := (hS e₂).mpr h2
    have hcomp : H.connectedComponentMk ⟨e₁, h1S⟩ = H.connectedComponentMk ⟨e₂, h2S⟩ :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
    simp only [P, h1S, h2S, ↓reduceDIte, hcomp]
  let swapFun : E(G) → ι := fun e ↦
    if (c e = i ∨ c e = j) ∧ P e = true then (if c e = i then j else i) else c e
  let c' : G.EdgeColoring ι :=
    Graph.EdgeColoring.mk swapFun (fun _ _ _ hne h1 h2 ↦ kempe_swapFun_valid c hij P hP hne h1 h2)
  have hc'_def : ∀ e : E(G), c' e = swapFun e := fun e ↦ by simp [c']
  have hc'_mem : ∀ e : E(G), (c' e = i ∨ c' e = j) ↔ e ∈ S := fun e ↦ by
    simp only [hc'_def, swapFun, hS]; by_cases h : c e = i ∨ c e = j
    · simp only [h, true_and, iff_true]; split_ifs <;> simp [h]
    · simp only [h, false_and, ↓reduceIte]
  have hcard_i : (c' ⁻¹' {i}).ncard = (c ⁻¹' {i}).ncard - r := by
    rw [ncard_preimage_eq_card_filter,
      Finset.card_bij (fun e he ↦ ⟨e, (hc'_mem e).mp (Or.inl (Finset.mem_filter.mp he).2)⟩)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun v hv ↦
          ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩),
      Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ K : H.ConnectedComponent,
        ((Finset.univ.filter fun v : S ↦ c' v.val = i).filter
          fun v ↦ H.connectedComponentMk v = K).card =
        if K ∈ U then (CB K).card else (CA K).card := fun K ↦ by
      by_cases hKU : K ∈ U <;> (simp only [hKU, ↓reduceIte]; congr 1; ext v)
      · simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_false_iff_not,
          hc'_def, swapFun, P, v.property, (hS v.val).mp v.property, true_and, ↓reduceDIte]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun hci ↦ hij (by simpa [h2, hKU, hci] using h1.symm)⟩,
          fun ⟨h2, hne⟩ ↦ ⟨by simp [h2, hKU, hne], h2⟩⟩
      · simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_true_eq,
          hc'_def, swapFun, P, v.property, (hS v.val).mp v.property, true_and, ↓reduceDIte]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [h2, hKU] using h1⟩,
          fun ⟨h2, hci⟩ ↦ ⟨by simp [h2, hKU, hci], h2⟩⟩
    simp_rw [hfib]
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun K _ ↦ (by
      by_cases hKU : K ∈ U
      · simp [hKU, (Finset.mem_filter.mp (hUD hKU)).2]
      · simp [hKU] :
      (if K ∈ U then (CB K).card else (CA K).card) + (if K ∈ U then 1 else 0) = (CA K).card)
    rw [Finset.sum_add_distrib, Finset.sum_boole] at htot
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, hUcard] at htot
    rw [← hsumA]; omega
  have hsum_ij :
      (c' ⁻¹' {i}).ncard + (c' ⁻¹' {j}).ncard = (c ⁻¹' {i}).ncard + (c ⁻¹' {j}).ncard := by
    have hpart : ∀ col : G.EdgeColoring ι, (∀ e, (col e = i ∨ col e = j) ↔ e ∈ S) →
        (col ⁻¹' {i}).ncard + (col ⁻¹' {j}).ncard = S.card := fun col hS' ↦ by
      rw [ncard_preimage_eq_card_filter, ncard_preimage_eq_card_filter,
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦
          hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext e; simp [hS']
    rw [hpart c' hc'_mem, hpart c (fun e ↦ (hS e).symm)]
  have hcard_other :
      ∀ k : ι, k ≠ i → k ≠ j → (c' ⁻¹' {k}).ncard = (c ⁻¹' {k}).ncard := fun k hki hkj ↦ by
    congr 1; ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff, hc'_def, swapFun]
    split_ifs with h1 h2
    · exact ⟨fun h ↦ absurd h.symm hkj, fun h ↦ absurd (h.symm.trans h2) hki⟩
    · exact ⟨fun h ↦ absurd h.symm hki, fun h ↦ h1.1.elim
        (fun h' ↦ absurd (h.symm.trans h') hki) (fun h' ↦ absurd (h.symm.trans h') hkj)⟩
    · rfl
  refine ⟨c', ⟨i, j, hij, fun e h1 h2 ↦ by rw [hc'_def]; simp [swapFun, h1, h2],
    fun e he ↦ (hc'_mem e).mpr ((hS e).mpr he), fun e₁ e₂ hadj h1 h2 ↦ ?_, by omega, by omega⟩,
    hcard_i, by omega, hcard_other⟩
  have hPeq := hP e₁ e₂ hadj h1 h2; simp only [hc'_def, swapFun, h1, h2, true_and, hPeq]
  by_cases hP2 : P e₂ = true
  · simp only [hP2, ↓reduceIte]; rcases h1 with h1i | h1j <;> rcases h2 with h2i | h2j <;>
      simp [*, hij.symm]
  · simp [hP2]

private theorem exists_kempeChain_of_measure (P : G.EdgeColoring ι → Prop)
    (Φ : G.EdgeColoring ι → ℕ)
    (hstep : ∀ col : G.EdgeColoring ι, P col → 0 < Φ col →
      ∃ col' : G.EdgeColoring ι, G.IsKempeBalanceStep col col' ∧ P col' ∧ Φ col' < Φ col)
    {d : ℕ} (c : G.EdgeColoring ι) (hP : P c) (hΦ : Φ c ≤ d) :
    ∃ (s : ℕ) (seq : Fin (s + 1) → G.EdgeColoring ι), s ≤ d ∧ seq 0 = c ∧
      (∀ t : Fin s, G.IsKempeBalanceStep (seq t.castSucc) (seq t.succ)) ∧
      P (seq (Fin.last s)) ∧ Φ (seq (Fin.last s)) = 0 := by
  induction d generalizing c with
  | zero => exact ⟨0, fun _ ↦ c, le_rfl, rfl, fun t ↦ Fin.elim0 t, hP, Nat.le_zero.mp hΦ⟩
  | succ d ih =>
    by_cases h0 : Φ c = 0
    · exact ⟨0, fun _ ↦ c, Nat.zero_le _, rfl, fun t ↦ Fin.elim0 t, hP, h0⟩
    · obtain ⟨c', hkc, hP', hdrop⟩ := hstep c hP (Nat.pos_of_ne_zero h0)
      obtain ⟨s, seq, hs, hseq0, hsteps, hPend, hΦend⟩ := ih c' hP' (by omega)
      exact ⟨s + 1, Fin.cons c seq, by omega, rfl, fun t ↦
        Fin.cases (by simpa [hseq0] using hkc) (fun t' ↦ by simpa using hsteps t') t, hPend, hΦend⟩

private theorem kempeChain_append {c₀ c₁ c₂ : G.EdgeColoring ι} {s₁ s₂ : ℕ}
    (seq₁ : Fin (s₁ + 1) → G.EdgeColoring ι) (h0₁ : seq₁ 0 = c₀)
    (hsteps₁ : ∀ t : Fin s₁, G.IsKempeBalanceStep (seq₁ t.castSucc) (seq₁ t.succ))
    (hend₁ : seq₁ (Fin.last s₁) = c₁) (seq₂ : Fin (s₂ + 1) → G.EdgeColoring ι) (h0₂ : seq₂ 0 = c₁)
    (hsteps₂ : ∀ t : Fin s₂, G.IsKempeBalanceStep (seq₂ t.castSucc) (seq₂ t.succ))
    (hend₂ : seq₂ (Fin.last s₂) = c₂) :
    ∃ seq : Fin (s₁ + s₂ + 1) → G.EdgeColoring ι, seq 0 = c₀ ∧
      (∀ t : Fin (s₁ + s₂), G.IsKempeBalanceStep (seq t.castSucc) (seq t.succ)) ∧
      seq (Fin.last (s₁ + s₂)) = c₂ := by
  let seq : Fin (s₁ + s₂ + 1) → G.EdgeColoring ι := fun t ↦
    if ht : t.val ≤ s₁ then seq₁ ⟨t.val, by omega⟩ else seq₂ ⟨t.val - s₁, by omega⟩
  refine ⟨seq, by simp [seq, h0₁], fun t ↦ ?_, ?_⟩
  · by_cases ht1 : t.val < s₁
    · simp only [seq, Fin.val_castSucc, Fin.val_succ, show t.val ≤ s₁ by omega,
        show t.val + 1 ≤ s₁ by omega, ↓reduceDIte]; exact hsteps₁ ⟨t.val, ht1⟩
    · by_cases ht2 : t.val = s₁
      · simp only [seq, Fin.val_castSucc, Fin.val_succ, show t.val ≤ s₁ by omega,
          show ¬ (t.val + 1 ≤ s₁) by omega, ↓reduceDIte]
        rw [show (⟨t.val, by omega⟩ : Fin (s₁ + 1)) = Fin.last s₁ from Fin.ext ht2, hend₁, ← h0₂,
          show (⟨t.val + 1 - s₁, by omega⟩ : Fin (s₂ + 1)) = (⟨0, by omega⟩ : Fin s₂).succ from
            Fin.ext (by simp [ht2])]; exact hsteps₂ ⟨0, by omega⟩
      · simp only [seq, Fin.val_castSucc, Fin.val_succ, show ¬ (t.val ≤ s₁) by omega,
          show ¬ (t.val + 1 ≤ s₁) by omega, ↓reduceDIte]
        rw [show (⟨t.val + 1 - s₁, by omega⟩ : Fin (s₂ + 1)) =
          (⟨t.val - s₁, by omega⟩ : Fin s₂).succ from Fin.ext (by simp; omega)]
        exact hsteps₂ ⟨t.val - s₁, by omega⟩
  · by_cases hs₂ : s₂ = 0
    · subst hs₂; simp only [seq, show (Fin.last (s₁ + 0)).val ≤ s₁ by simp, ↓reduceDIte]
      rw [show (⟨(Fin.last (s₁ + 0)).val, by omega⟩ : Fin (s₁ + 1)) = Fin.last s₁ from
          Fin.ext (by simp), hend₁, ← h0₂, show (0 : Fin 1) = Fin.last 0 from rfl, hend₂]
    · simp only [seq, show ¬ ((Fin.last (s₁ + s₂)).val ≤ s₁) by simp; omega, ↓reduceDIte]
      rw [show (⟨(Fin.last (s₁ + s₂)).val - s₁, by omega⟩ : Fin (s₂ + 1)) = Fin.last s₂ from
        Fin.ext (by simp), hend₂]

private theorem sum_drop_one_of_update {k : ℕ} {i j : Fin k} (f f' : Fin k → ℕ)
    (hoth : ∀ l, l ≠ i → l ≠ j → f' l = f l) (hfj : f' j = f j) (hfi : f' i + 1 = f i) :
    (∑ l : Fin k, f' l) + 1 = ∑ l : Fin k, f l := by
  have := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ i)
  have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have : ∑ l ∈ Finset.univ.erase i, f' l = ∑ l ∈ Finset.univ.erase i, f l :=
    Finset.sum_congr rfl fun l hl ↦
      if hlj : l = j then hlj ▸ hfj else hoth l (Finset.mem_erase.mp hl).1 hlj
  omega

private theorem kempe_phase1_bound [Finite E(G)] {k : ℕ} (q : ℕ)
    (c : G.EdgeColoring (Fin k)) :
    ∃ (s₁ : ℕ) (seq₁ : Fin (s₁ + 1) → G.EdgeColoring (Fin k)), s₁ ≤ k ∧ seq₁ 0 = c ∧
      (∀ t : Fin s₁, G.IsKempeBalanceStep (seq₁ t.castSucc) (seq₁ t.succ)) ∧
      ((∀ l : Fin k, q ≤ ((seq₁ (Fin.last s₁)) ⁻¹' {l}).ncard) ∨
        (∀ l : Fin k, ((seq₁ (Fin.last s₁)) ⁻¹' {l}).ncard ≤ q + 1)) := by
  classical
  let goodSet (col : G.EdgeColoring (Fin k)) :=
    Finset.univ.filter fun l : Fin k ↦ q ≤ (col ⁻¹' {l}).ncard ∧ (col ⁻¹' {l}).ncard ≤ q + 1
  let Φ₁ (col : G.EdgeColoring (Fin k)) : ℕ :=
    if (∀ l : Fin k, q ≤ (col ⁻¹' {l}).ncard) ∨ (∀ l : Fin k, (col ⁻¹' {l}).ncard ≤ q + 1) then 0
    else k - (goodSet col).card
  obtain ⟨s₁, seq₁, hs₁, h0₁, hsteps₁, _, hΦ₁⟩ := exists_kempeChain_of_measure (d := k)
    (fun _ ↦ True) Φ₁ (fun col _ hpos ↦ by
      have hnot : ¬ ((∀ l : Fin k, q ≤ (col ⁻¹' {l}).ncard) ∨
          (∀ l : Fin k, (col ⁻¹' {l}).ncard ≤ q + 1)) := fun h ↦ by simp [Φ₁, h] at hpos
      have hnot' := hnot; rw [not_or] at hnot'; push Not at hnot'
      obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := hnot'
      let a := (col ⁻¹' {i}).ncard - (q + 1); let b := q - (col ⁻¹' {j}).ncard
      obtain ⟨col', hstep, hi', hj', hother⟩ :=
        exists_kempeBalanceStep_transfer col i j (by omega : 1 ≤ min a b) (by omega)
      have hlt : (goodSet col).card < (goodSet col').card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun l hl ↦ by
          have hlg := (Finset.mem_filter.mp hl).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hother l (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)]; exact hlg,
        fun heq ↦ by
          by_cases hab : a ≤ b
          · have hm : i ∈ goodSet col' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
            have := (Finset.mem_filter.mp (heq ▸ hm : i ∈ goodSet col)).2; omega
          · have hm : j ∈ goodSet col' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
            have := (Finset.mem_filter.mp (heq ▸ hm : j ∈ goodSet col)).2; omega⟩)
      refine ⟨col', hstep, trivial, ?_⟩
      by_cases hdone' : (∀ l : Fin k, q ≤ (col' ⁻¹' {l}).ncard) ∨
          (∀ l : Fin k, (col' ⁻¹' {l}).ncard ≤ q + 1)
      · simp [Φ₁, hdone', hpos]
      · simp only [Φ₁, hdone', hnot, ↓reduceIte] at hpos ⊢; omega)
    c trivial (by simp only [Φ₁]; split_ifs <;> omega)
  refine ⟨s₁, seq₁, hs₁, h0₁, hsteps₁, ?_⟩; by_contra hnot
  have hcard_le : (goodSet (seq₁ (Fin.last s₁))).card ≤ k := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _
  have hΦ₁' : Φ₁ (seq₁ (Fin.last s₁)) = 0 := hΦ₁; simp only [Φ₁, hnot, ↓reduceIte] at hΦ₁'
  have heq := Finset.eq_univ_of_card (goodSet (seq₁ (Fin.last s₁)))
    (by simpa [Fintype.card_fin] using by omega)
  exact hnot (Or.inl fun l ↦ (Finset.mem_filter.mp (heq ▸ Finset.mem_univ l)).2.1)

private theorem kempe_phase2_ge [Finite E(G)] {k : ℕ} (hk_pos : 0 < k)
    (colMid : G.EdgeColoring (Fin k))
    (hge : ∀ l : Fin k, Nat.card E(G) / k ≤ (colMid ⁻¹' {l}).ncard) :
    ∃ (s₂ : ℕ) (seq₂ : Fin (s₂ + 1) → G.EdgeColoring (Fin k)), s₂ ≤ k ∧ seq₂ 0 = colMid ∧
      (∀ t : Fin s₂, G.IsKempeBalanceStep (seq₂ t.castSucc) (seq₂ t.succ)) ∧
      G.IsEquitableEdgeColoring (seq₂ (Fin.last s₂)) := by
  classical
  let m : ℕ := Nat.card E(G); let q : ℕ := m / k
  have hm_eq : k * q + m % k = m := Nat.div_add_mod m k
  have hrem_lt := Nat.mod_lt m hk_pos; have hkq1 := Nat.mul_add_one k q
  let Φ₂ (col : G.EdgeColoring (Fin k)) := ∑ l : Fin k, ((col ⁻¹' {l}).ncard - (q + 1))
  have hbound : Φ₂ colMid ≤ k := by
    have htotMid : ∑ l : Fin k, (colMid ⁻¹' {l}).ncard = m := sum_ncard_preimage_eq_natCard colMid
    have hadd : ∑ l : Fin k, ((colMid ⁻¹' {l}).ncard - q) + k * q = m := by
      rw [← htotMid, ← (by simp [Finset.sum_const] : ∑ _l : Fin k, q = k * q),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hge l)
    exact (Finset.sum_le_sum fun l _ ↦ by omega :
      Φ₂ colMid ≤ ∑ l : Fin k, ((colMid ⁻¹' {l}).ncard - q)).trans (by omega)
  obtain ⟨s₂, seq₂, hs₂, h0₂, hsteps₂, hge_end, hΦ₂_end⟩ := exists_kempeChain_of_measure (d := k)
    (fun col ↦ ∀ l : Fin k, q ≤ (col ⁻¹' {l}).ncard) Φ₂ (fun col hcol hpos ↦ by
      have ⟨i, hi⟩ : ∃ i : Fin k, q + 1 < (col ⁻¹' {i}).ncard := by
        by_contra hno; push Not at hno
        have : Φ₂ col = 0 := Finset.sum_eq_zero fun l _ ↦ by have := hno l; omega
        omega
      have ⟨j, hj⟩ : ∃ j : Fin k, (col ⁻¹' {j}).ncard = q := by
        by_contra hno; push Not at hno; have htot := sum_ncard_preimage_eq_natCard col
        have hlb : k * (q + 1) ≤ ∑ l : Fin k, (col ⁻¹' {l}).ncard :=
          (by simp [Finset.sum_const] : k * (q + 1) = ∑ _l : Fin k, (q + 1)).trans_le
            (Finset.sum_le_sum fun l _ ↦ by have := hcol l; have := hno l; omega)
        omega
      obtain ⟨col', hstep, hi', hj', hother⟩ :=
        exists_kempeBalanceStep_transfer col i j le_rfl (by omega)
      have hdrop := sum_drop_one_of_update (fun l ↦ (col ⁻¹' {l}).ncard - (q + 1))
        (fun l ↦ (col' ⁻¹' {l}).ncard - (q + 1))
        (fun l hl1 hl2 ↦ by rw [hother l hl1 hl2]) (by omega) (by omega)
      exact ⟨col', hstep, fun l ↦ if hli : l = i then by subst hli; omega
        else if hlj : l = j then by subst hlj; omega else by rw [hother l hli hlj]; exact hcol l,
        by dsimp only [Φ₂]; omega⟩) colMid hge hbound
  refine ⟨s₂, seq₂, hs₂, h0₂, hsteps₂, fun l₁ l₂ ↦ ?_⟩
  have h1 := Finset.single_le_sum
    (f := fun x : Fin k ↦ ((seq₂ (Fin.last s₂)) ⁻¹' {x}).ncard - (q + 1))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l₁)
  have h2 := hge_end l₂; dsimp only [Φ₂] at hΦ₂_end; omega

private theorem kempe_phase2_le [Finite E(G)] {k : ℕ} (hk_pos : 0 < k)
    (colMid : G.EdgeColoring (Fin k))
    (hle : ∀ l : Fin k, (colMid ⁻¹' {l}).ncard ≤ Nat.card E(G) / k + 1) :
    ∃ (s₂ : ℕ) (seq₂ : Fin (s₂ + 1) → G.EdgeColoring (Fin k)), s₂ ≤ k ∧ seq₂ 0 = colMid ∧
      (∀ t : Fin s₂, G.IsKempeBalanceStep (seq₂ t.castSucc) (seq₂ t.succ)) ∧
      G.IsEquitableEdgeColoring (seq₂ (Fin.last s₂)) := by
  classical
  let m : ℕ := Nat.card E(G); let q : ℕ := m / k
  have hm_eq : k * q + m % k = m := Nat.div_add_mod m k
  have hrem_lt := Nat.mod_lt m hk_pos; have hkq1 := Nat.mul_add_one k q
  let Ψ₂ (col : G.EdgeColoring (Fin k)) := ∑ l : Fin k, (q - (col ⁻¹' {l}).ncard)
  have hbound : Ψ₂ colMid ≤ k := by
    have htotMid : ∑ l : Fin k, (colMid ⁻¹' {l}).ncard = m := sum_ncard_preimage_eq_natCard colMid
    have hadd : ∑ l : Fin k, ((q + 1) - (colMid ⁻¹' {l}).ncard) + m = k * (q + 1) := by
      rw [← htotMid, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hle l)).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    exact (Finset.sum_le_sum fun l _ ↦ by omega :
      Ψ₂ colMid ≤ ∑ l : Fin k, ((q + 1) - (colMid ⁻¹' {l}).ncard)).trans (by omega)
  obtain ⟨s₂, seq₂, hs₂, h0₂, hsteps₂, hle_end, hΨ₂_end⟩ := exists_kempeChain_of_measure (d := k)
    (fun col ↦ ∀ l : Fin k, (col ⁻¹' {l}).ncard ≤ q + 1) Ψ₂ (fun col hcol hpos ↦ by
      have ⟨j, hj⟩ : ∃ j : Fin k, (col ⁻¹' {j}).ncard < q := by
        by_contra hno; push Not at hno
        have : Ψ₂ col = 0 := Finset.sum_eq_zero fun l _ ↦ by have := hno l; omega
        omega
      have ⟨i, hi⟩ : ∃ i : Fin k, (col ⁻¹' {i}).ncard = q + 1 := by
        by_contra hno; push Not at hno; have htot := sum_ncard_preimage_eq_natCard col
        have h1 := Finset.add_sum_erase Finset.univ
          (fun l : Fin k ↦ (col ⁻¹' {l}).ncard) (Finset.mem_univ j)
        have h2 : ∑ l ∈ Finset.univ.erase j, (col ⁻¹' {l}).ncard ≤ (k - 1) * q :=
          (Finset.sum_le_sum fun l _ ↦ (by have := hcol l; have := hno l; omega :
            (col ⁻¹' {l}).ncard ≤ q)).trans (by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul])
        have hmul : (k - 1) * q + q = k * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
        omega
      obtain ⟨col', hstep, hi', hj', hother⟩ :=
        exists_kempeBalanceStep_transfer col i j le_rfl (by omega)
      have hdrop := sum_drop_one_of_update (fun l ↦ q - (col ⁻¹' {l}).ncard)
        (fun l ↦ q - (col' ⁻¹' {l}).ncard)
        (fun l hl1 hl2 ↦ by rw [hother l hl2 hl1]) (by omega) (by omega)
      exact ⟨col', hstep, fun l ↦ if hli : l = i then by subst hli; omega
        else if hlj : l = j then by subst hlj; omega else by rw [hother l hli hlj]; exact hcol l,
        by dsimp only [Ψ₂]; omega⟩) colMid hle hbound
  refine ⟨s₂, seq₂, hs₂, h0₂, hsteps₂, fun l₁ l₂ ↦ ?_⟩
  have h1 := Finset.single_le_sum (f := fun x : Fin k ↦ q - ((seq₂ (Fin.last s₂)) ⁻¹' {x}).ncard)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l₂)
  have h2 := hle_end l₁; dsimp only [Ψ₂] at hΨ₂_end; omega

/-- **Algorithmic equitable edge coloring bound**: starting from any proper `k`-edge-coloring `c`
of a finite-edge multigraph `G`, at most `2 * k` single Kempe balancing steps suffice to reach
an equitable proper `k`-edge-coloring. -/
theorem exists_isEquitableEdgeColoring_within_steps [Finite E(G)] {k : ℕ}
    (c : G.EdgeColoring (Fin k)) :
    ∃ (s : ℕ) (seq : Fin (s + 1) → G.EdgeColoring (Fin k)), s ≤ 2 * k ∧ seq 0 = c ∧
      (∀ t : Fin s, G.IsKempeBalanceStep (seq t.castSucc) (seq t.succ)) ∧
      G.IsEquitableEdgeColoring (seq (Fin.last s)) := by
  by_cases hk : k = 0
  · subst hk; exact ⟨0, fun _ ↦ c, by omega, rfl, fun t ↦ Fin.elim0 t, fun i ↦ Fin.elim0 i⟩
  obtain ⟨s₁, seq₁, hs₁, h0₁, hsteps₁, hmid⟩ := kempe_phase1_bound (Nat.card E(G) / k) c
  obtain ⟨s₂, seq₂, hs₂, h0₂, hsteps₂, heq⟩ :=
    hmid.elim (kempe_phase2_ge (Nat.pos_of_ne_zero hk) (seq₁ (Fin.last s₁)))
      (kempe_phase2_le (Nat.pos_of_ne_zero hk) (seq₁ (Fin.last s₁)))
  obtain ⟨seq, h0, hsteps, hend⟩ := kempeChain_append seq₁ h0₁ hsteps₁ rfl seq₂ h0₂ hsteps₂ rfl
  exact ⟨s₁ + s₂, seq, by omega, h0, hsteps, hend ▸ heq⟩

/-- **Equitable edge coloring theorem**: any finite-edge multigraph admitting a proper
edge coloring by a finite color type `ι` admits an equitable proper edge coloring by `ι`. -/
theorem exists_isEquitableEdgeColoring [Finite E(G)] [Finite ι]
    (hcol : Nonempty (G.EdgeColoring ι)) : ∃ c : G.EdgeColoring ι, G.IsEquitableEdgeColoring c := by
  have : Fintype ι := Fintype.ofFinite ι; obtain ⟨c₀⟩ := hcol
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨s, seq, _, _, _, heq⟩ := exists_isEquitableEdgeColoring_within_steps
    (SimpleGraph.Coloring.mk (fun x ↦ e (c₀ x)) fun h ↦ e.injective.ne (c₀.valid h))
  let cFinal : G.EdgeColoring ι :=
    SimpleGraph.Coloring.mk (fun x ↦ e.symm (seq (Fin.last s) x))
      fun h ↦ e.symm.injective.ne ((seq (Fin.last s)).valid h)
  refine ⟨cFinal, fun i j ↦ ?_⟩
  have hpre : ∀ k : ι, (cFinal ⁻¹' {k}).ncard = ((seq (Fin.last s)) ⁻¹' {e k}).ncard := fun k ↦ by
    congr 1; ext x; exact e.symm_apply_eq
  rw [hpre i, hpre j]; exact heq (e i) (e j)

end EquitableColoring

/-! ### 3. List Edge Coloring and Greedy Bound -/

section ListEdgeColoring

variable {α β γ : Type*} {G : Graph α β}

/-- A function `c : E(G) → γ` is a proper **`L`-list edge coloring** of `G` if every edge `e`
receives a color from `L e` and any two adjacent edges in `G.lineGraph` receive distinct colors. -/
def IsListEdgeColoring (G : Graph α β) (L : E(G) → Finset γ) (c : E(G) → γ) : Prop :=
  (∀ e : E(G), c e ∈ L e) ∧ ∀ ⦃e₁ e₂ : E(G)⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional expansion of `Graph.IsListEdgeColoring`. -/
theorem isListEdgeColoring_def (G : Graph α β) (L : E(G) → Finset γ) (c : E(G) → γ) :
    G.IsListEdgeColoring L c =
      ((∀ e : E(G), c e ∈ L e) ∧ ∀ ⦃e₁ e₂ : E(G)⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂) := rfl

/-- Logical characterization of `Graph.IsListEdgeColoring`. -/
@[simp, grind =] theorem isListEdgeColoring_iff {G : Graph α β} {L : E(G) → Finset γ}
    {c : E(G) → γ} : G.IsListEdgeColoring L c ↔
      (∀ e : E(G), c e ∈ L e) ∧ ∀ ⦃e₁ e₂ : E(G)⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ := Iff.rfl

/-- Convert a list edge coloring to a proper `Graph.EdgeColoring`. -/
def IsListEdgeColoring.toEdgeColoring {L : E(G) → Finset γ} {c : E(G) → γ}
    (hc : G.IsListEdgeColoring L c) : G.EdgeColoring γ := SimpleGraph.Coloring.mk c fun h ↦ hc.2 h

/-- Evaluation of `Graph.IsListEdgeColoring.toEdgeColoring`. -/
@[simp, grind =] theorem IsListEdgeColoring.toEdgeColoring_apply {L : E(G) → Finset γ}
    {c : E(G) → γ} (hc : G.IsListEdgeColoring L c) (e : E(G)) : hc.toEdgeColoring e = c e := rfl

/-- Enlarging every edge's color list preserves `Graph.IsListEdgeColoring`. -/
theorem IsListEdgeColoring.mono_list {L L' : E(G) → Finset γ} {c : E(G) → γ}
    (hc : G.IsListEdgeColoring L c) (hsub : ∀ e : E(G), L e ⊆ L' e) :
    G.IsListEdgeColoring L' c := ⟨fun e ↦ hsub e (hc.1 e), hc.2⟩

private theorem exists_simpleGraph_list_coloring_of_degree_lt {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset γ)
    (hL : ∀ v : V, H.degree v < (L v).card) :
    ∃ c : V → γ, (∀ v : V, c v ∈ L v) ∧ ∀ ⦃u v : V⦄, H.Adj u v → c u ≠ c v := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩
  | inr hNE =>
    obtain ⟨v₀⟩ := hNE
    obtain ⟨c₀, _⟩ := Finset.card_pos.mp ((Nat.zero_le (H.degree v₀)).trans_lt (hL v₀))
    suffices ∀ S : Finset V, ∃ c : V → γ,
        (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → c u ≠ c v by
      obtain ⟨c, hcL, hcA⟩ := this Finset.univ
      exact ⟨c, fun v ↦ hcL v (Finset.mem_univ v), fun u v huv ↦ hcA u (by simp) v (by simp) huv⟩
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ c₀, by simp, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c, hcL, hcA⟩ := ih
      let used : Finset γ := (S.filter (H.Adj a)).image c
      have hused_le : used.card ≤ H.degree a := Finset.card_image_le.trans <|
        (Finset.card_le_card fun w hw ↦ (SimpleGraph.mem_neighborFinset H a w).mpr
          (Finset.mem_filter.mp hw).2).trans_eq (SimpleGraph.card_neighborFinset_eq_degree H a)
      obtain ⟨col, hcol⟩ : (L a \ used).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
        have := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans hused_le
        have := hL a; omega
      have ⟨hcolL, hcolU⟩ := Finset.mem_sdiff.mp hcol
      refine ⟨Function.update c a col, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | hvS
        exacts [by simp [hcolL], by simp [ne_of_mem_of_not_mem hvS ha, hcL v hvS]]
      · rcases Finset.mem_insert.mp hu with rfl | huS <;>
          rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact absurd huv H.irrefl
        · simp only [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hvS ha)]
          exact fun heq ↦ hcolU
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩, heq.symm⟩)
        · simp only [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem huS ha)]
          exact fun heq ↦ hcolU
            (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, huv.symm⟩, heq⟩)
        · simp only [Function.update_of_ne (ne_of_mem_of_not_mem huS ha),
            Function.update_of_ne (ne_of_mem_of_not_mem hvS ha)]; exact hcA u huS v hvS huv

/-- Greedy list edge coloring on any subset `{e : E(G) // P e}` of edges of a finite-edge
multigraph: if every edge `e` has strictly fewer `G.lineGraph`-neighbors inside `P` than
`(L e).card`, then `{e : E(G) // P e}` admits a proper `L`-list coloring. -/
theorem exists_lineGraph_induce_listColoring [Finite E(G)] (P : E(G) → Prop)
    (L : {e : E(G) // P e} → Finset γ)
    (hL : ∀ e : {e : E(G) // P e},
      ∃ S : Finset {e : E(G) // P e},
        (∀ f : {e : E(G) // P e}, G.lineGraph.Adj e.val f.val → f ∈ S) ∧ S.card < (L e).card) :
    ∃ c : {e : E(G) // P e} → γ,
      (∀ e, c e ∈ L e) ∧ ∀ ⦃e₁ e₂⦄, G.lineGraph.Adj e₁.val e₂.val → c e₁ ≠ c e₂ := by
  classical
  have : Fintype {e : E(G) // P e} := Fintype.ofFinite _
  let H : SimpleGraph {e : E(G) // P e} := G.lineGraph.induce {e : E(G) | P e}
  refine exists_simpleGraph_list_coloring_of_degree_lt H L fun e ↦ ?_
  obtain ⟨S, hS, hScard⟩ := hL e; rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card fun f hf ↦
    hS f ((SimpleGraph.mem_neighborFinset H e f).mp hf)).trans_lt hScard

/-- **Greedy list edge-coloring theorem**: if `G` is a finite-edge multigraph and every edge
`e` with endpoints `x, y` has list size at least `G.incidenceCount x + G.incidenceCount y - 1`,
then `G` admits a proper `L`-list edge coloring. -/
theorem exists_isListEdgeColoring_greedy [Finite E(G)]
    (L : E(G) → Finset γ)
    (hL : ∀ (e : E(G)) (x y : α), G.IsLink e.val x y →
      G.incidenceCount x + G.incidenceCount y - 1 ≤ (L e).card) :
    ∃ c : E(G) → γ, G.IsListEdgeColoring L c := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  refine exists_simpleGraph_list_coloring_of_degree_lt G.lineGraph L fun e ↦ ?_
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
  let Nx : Finset E(G) := (Finset.univ.filter fun f : E(G) ↦ G.Inc f.val x).erase e
  let Ny : Finset E(G) := (Finset.univ.filter fun f : E(G) ↦ G.Inc f.val y).erase e
  have hsub : G.lineGraph.neighborFinset e ⊆ Nx ∪ Ny := fun f hf ↦ by
    obtain ⟨hne, z, hez, hfz⟩ := Graph.lineGraph_adj.mp ((SimpleGraph.mem_neighborFinset ..).mp hf)
    rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
    exacts [Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩),
      Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩)]
  have hcard : ∀ z : α, G.Inc e.val z →
      ((Finset.univ.filter fun f : E(G) ↦ G.Inc f.val z).erase e).card = G.incidenceCount z - 1 ∧
      1 ≤ G.incidenceCount z := fun z hz ↦ by
    have hmem : e ∈ Finset.univ.filter (fun f : E(G) ↦ G.Inc f.val z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    exact ⟨by rw [Finset.card_erase_of_mem hmem, card_filter_inc_eq_incidenceCount G z],
      by rw [← card_filter_inc_eq_incidenceCount G z]; exact Finset.card_pos.mpr ⟨e, hmem⟩⟩
  have hdeg_le : G.lineGraph.degree e ≤ Nx.card + Ny.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Nx Ny)
  have hx := hcard x hxy.inc_left; have hy := hcard y hxy.inc_right; have := hL e x y hxy
  dsimp only [Nx, Ny] at hdeg_le; omega

/-- Greedy list edge-coloring bound in terms of a uniform maximum degree bound `Δ`: if every vertex
has incidence count at most `Δ` and every edge has list size at least `2 * Δ - 1`, then `G` admits
a proper `L`-list edge coloring. -/
theorem exists_isListEdgeColoring_greedy_of_maxDegree [Finite E(G)]
    (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) (L : E(G) → Finset γ)
    (hL : ∀ e : E(G), 2 * Δ - 1 ≤ (L e).card) :
    ∃ c : E(G) → γ, G.IsListEdgeColoring L c := by
  refine G.exists_isListEdgeColoring_greedy L fun e x y hxy ↦ ?_
  have := hΔ x hxy.left_mem; have := hΔ y hxy.right_mem; have := hL e; omega

/-- Greedy proper edge coloring with `2 * Δ - 1` colors. -/
theorem nonempty_edgeColoring_greedy [Finite E(G)]
    (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    Nonempty (G.EdgeColoring (Fin (2 * Δ - 1))) :=
  let ⟨_, hc⟩ :=
    G.exists_isListEdgeColoring_greedy_of_maxDegree Δ hΔ (fun _ ↦ Finset.univ) (fun _ ↦ by simp)
  ⟨hc.toEdgeColoring⟩

end ListEdgeColoring

/-! ### 4. Borodin–Kostochka–Woodall List-Shannon Theorem and Shannon's Theorem -/

section ListShannon

variable {α β γ : Type*} {G : Graph α β}

private theorem maxCut_internal_incidence_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    ∃ (X : Finset V(G)) (cutEdges : Finset E(G)) (incCut incInt : V(G) → Finset E(G)),
      (∀ e : E(G), e ∈ cutEdges ↔ ∃ u ∈ X, ∃ v : V(G), v ∉ X ∧ G.IsLink e.val u.val v.val) ∧
      (∀ (x : V(G)) (e : E(G)), e ∈ incCut x ↔ e ∈ cutEdges ∧ G.Inc e.val x.val) ∧
      (∀ (x : V(G)) (e : E(G)), e ∈ incInt x ↔ e ∉ cutEdges ∧ G.Inc e.val x.val) ∧
      ∀ x : V(G), (incCut x).card + (incInt x).card = G.incidenceCount x.val ∧
        (incInt x).card ≤ Δ / 2 := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G); have : Fintype E(G) := Fintype.ofFinite E(G)
  let cutEdges : Finset V(G) → Finset E(G) := fun Y ↦
    Finset.univ.filter fun e : E(G) ↦ ∃ u ∈ Y, ∃ v ∈ Yᶜ, G.IsLink e.val u.val v.val
  obtain ⟨X, _, hXmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V(G)))
    (fun Y ↦ (cutEdges Y).card) Finset.univ_nonempty
  let incCut : V(G) → Finset E(G) := fun x ↦ (cutEdges X).filter fun e ↦ G.Inc e.val x.val
  let incInt : V(G) → Finset E(G) := fun x ↦ (cutEdges X)ᶜ.filter fun e ↦ G.Inc e.val x.val
  have hmem_cut : ∀ (Y : Finset V(G)) (e : E(G)) (u v : V(G)), G.IsLink e.val u.val v.val →
      (e ∈ cutEdges Y ↔ (u ∈ Y ∧ v ∉ Y) ∨ (v ∈ Y ∧ u ∉ Y)) := fun Y e u v huv ↦ by
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_, fun h ↦
      h.elim (fun ⟨hu, hv⟩ ↦ ⟨u, hu, v, hv, huv⟩) (fun ⟨hv, hu⟩ ↦ ⟨v, hv, u, hu, huv.symm⟩)⟩
    rcases huv.eq_and_eq_or_eq_and_eq hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨Subtype.ext h1 ▸ ha, Subtype.ext h2 ▸ hb⟩,
      Or.inr ⟨Subtype.ext h2 ▸ ha, Subtype.ext h1 ▸ hb⟩]
  refine ⟨X, cutEdges X, incCut, incInt, fun e ↦ by simp [cutEdges], fun x e ↦ by simp [incCut],
    fun x e ↦ by simp [incInt], fun x ↦ ?_⟩
  have hinc_split : (incCut x).card + (incInt x).card = G.incidenceCount x.val := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1),
      ← card_filter_inc_eq_incidenceCount G x.val]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  refine ⟨hinc_split, ?_⟩
  let X' : Finset V(G) := if x ∈ X then X.erase x else insert x X
  have hX'_self : x ∈ X' ↔ x ∉ X := by by_cases hx : x ∈ X <;> simp [X', hx]
  have hX'_ne : ∀ z : V(G), z ≠ x → (z ∈ X' ↔ z ∈ X) := fun z hz ↦ by
    by_cases hx : x ∈ X <;> simp [X', hx, hz]
  have hcut' : cutEdges X' = (cutEdges X \ incCut x) ∪ incInt x := by
    ext e; obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.property
    let u' : V(G) := ⟨u, huv.left_mem⟩; let v' : V(G) := ⟨v, huv.right_mem⟩
    have hne_uv : u' ≠ v' := fun h ↦ by
      have h' : u = v := congrArg Subtype.val h; exact G.not_isLoopAt e.val u (h' ▸ huv)
    rw [hmem_cut X' e u' v' huv]
    simp only [incCut, incInt, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_compl, hmem_cut X e u' v' huv]
    by_cases hinc : G.Inc e.val x.val
    · rcases hinc.eq_or_eq_of_isLink huv with hxu | hxv
      · have hx : u' = x := Subtype.ext hxu.symm
        rw [hx, hX'_self, hX'_ne v' (hx ▸ hne_uv.symm)]; simp only [hinc, and_true]; tauto
      · have hx : v' = x := Subtype.ext hxv.symm
        rw [hx, hX'_self, hX'_ne u' (hx ▸ hne_uv)]; simp only [hinc, and_true]; tauto
    · rw [hX'_ne u' (fun h ↦ hinc (congrArg Subtype.val h ▸ huv.inc_left)),
        hX'_ne v' (fun h ↦ hinc (congrArg Subtype.val h ▸ huv.inc_right))]
      simp only [hinc, and_false, not_false_eq_true, and_true, or_false]
  have hcard' : (cutEdges X').card + (incCut x).card = (cutEdges X).card + (incInt x).card := by
    rw [hcut', Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_sdiff.mp h1).1),
      add_right_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  have hmax := hXmax X' (Finset.mem_univ X'); have := hΔ x.val x.property; omega

private theorem exists_shannon_internal_coloring [Finite E(G)]
    (Δ : ℕ) (cutEdges : Finset E(G)) (incInt : V(G) → Finset E(G))
    (hincInt_iff : ∀ (x : V(G)) (e : E(G)), e ∈ incInt x ↔ e ∉ cutEdges ∧ G.Inc e.val x.val)
    (hincInt_le : ∀ x : V(G), (incInt x).card ≤ Δ / 2)
    (L : E(G) → Finset γ) (hL : ∀ e : E(G), Δ + Δ / 2 ≤ (L e).card) :
    ∃ cInt : {e : E(G) // e ∉ cutEdges} → γ, (∀ e, cInt e ∈ L e.val) ∧
      ∀ ⦃e₁ e₂ : {e : E(G) // e ∉ cutEdges}⦄, G.lineGraph.Adj e₁.val e₂.val →
          cInt e₁ ≠ cInt e₂ := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  refine G.exists_lineGraph_induce_listColoring (fun e ↦ e ∉ cutEdges) (fun e ↦ L e.val) fun e ↦ ?_
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.val.property
  let x' : V(G) := ⟨x, hxy.left_mem⟩; let y' : V(G) := ⟨y, hxy.right_mem⟩
  let Sx := (Finset.univ.filter fun f : {e : E(G) // e ∉ cutEdges} ↦ G.Inc f.val.val x).erase e
  let Sy := (Finset.univ.filter fun f : {e : E(G) // e ∉ cutEdges} ↦ G.Inc f.val.val y).erase e
  refine ⟨Sx ∪ Sy, fun f hf ↦ ?_, ?_⟩
  · obtain ⟨hne, z, hez, hfz⟩ := Graph.lineGraph_adj.mp hf
    have hne' : f ≠ e := fun h ↦ hne (congrArg Subtype.val h.symm)
    rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
    exacts [Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩),
      Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩)]
  · have hbound : ∀ (z : V(G)), G.Inc e.val.val z.val →
        ((Finset.univ.filter fun f : {e : E(G) // e ∉ cutEdges} ↦ G.Inc f.val.val z.val).erase
            e).card ≤
          (incInt z).card - 1 ∧ 1 ≤ (incInt z).card := fun z hz ↦ by
      have he_mem : e.val ∈ incInt z := (hincInt_iff z e.val).mpr ⟨e.property, hz⟩
      refine ⟨?_, Finset.card_pos.mpr ⟨e.val, he_mem⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine (Finset.card_le_card fun f hf ↦ ?_).trans_eq (Finset.card_erase_of_mem he_mem)
      rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
      rcases Finset.mem_erase.mp hf' with ⟨hne, hfilt⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h),
        (hincInt_iff z f'.val).mpr ⟨f'.property, (Finset.mem_filter.mp hfilt).2⟩⟩
    have hx := hbound x' hxy.inc_left; have hy := hbound y' hxy.inc_right
    have h1 := (Finset.card_union_le Sx Sy).trans (Nat.add_le_add hx.1 hy.1)
    have := hincInt_le x'; have := hincInt_le y'; have := hL e.val; omega

/-- **Borodin–Kostochka–Woodall List-Shannon Theorem**: every finite loopless multigraph `G` with
maximum incidence count at most `Δ` admits a proper `L`-list edge coloring whenever every edge
list has cardinality at least `Δ + Δ / 2`. -/
theorem exists_isListEdgeColoring_shannon [G.Loopless] [Finite V(G)] [Finite E(G)]
    (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (L : E(G) → Finset γ) (hL : ∀ e : E(G), Δ + Δ / 2 ≤ (L e).card) :
    ∃ c : E(G) → γ, G.IsListEdgeColoring L c := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G); have : Fintype E(G) := Fintype.ofFinite E(G)
  obtain ⟨X, cutEdges, incCut, incInt, hcut_iff, hincCut_iff, hincInt_iff, hX⟩ :=
    maxCut_internal_incidence_le (G := G) Δ hΔ
  let EInt := {e : E(G) // e ∉ cutEdges}; let ECut := {e : E(G) // e ∈ cutEdges}
  obtain ⟨cInt, hcIntL, hcIntA⟩ :=
    exists_shannon_internal_coloring Δ cutEdges incInt hincInt_iff (fun x ↦ (hX x).2) L hL
  have hex_pq : ∀ e : ECut, ∃ u : V(G), ∃ v : V(G), u ∈ X ∧ v ∉ X ∧
      G.IsLink e.val.val u.val v.val :=
    fun e ↦ by obtain ⟨u, hu, v, hv, huv⟩ :=
        (hcut_iff e.val).mp e.property; exact ⟨u, v, hu, hv, huv⟩
  let p : ECut → V(G) := fun e ↦ (hex_pq e).choose
  let q : ECut → V(G) := fun e ↦ (hex_pq e).choose_spec.choose
  have hp_mem : ∀ e : ECut, p e ∈ X := fun e ↦ (hex_pq e).choose_spec.choose_spec.1
  have hq_mem : ∀ e : ECut, q e ∉ X := fun e ↦ (hex_pq e).choose_spec.choose_spec.2.1
  have hpq_link : ∀ e : ECut, G.IsLink e.val.val (p e).val (q e).val :=
    fun e ↦ (hex_pq e).choose_spec.choose_spec.2.2
  let forbid : ECut → Finset γ := fun e ↦
    (Finset.univ.filter fun f : EInt ↦ G.Inc f.val.val (p e).val ∨
        G.Inc f.val.val (q e).val).image cInt
  let L' : ECut → Finset γ := fun e ↦ L e.val \ forbid e
  have hforbid_le : ∀ e : ECut, (forbid e).card ≤ (incInt (p e)).card + (incInt (q e)).card :=
    fun e ↦ Finset.card_image_le.trans <| by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine (Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_union_le _ _)
      rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
      exact (Finset.mem_filter.mp hf').2.elim
        (fun hp ↦ Finset.mem_union_left _ ((hincInt_iff (p e) f'.val).mpr ⟨f'.property, hp⟩))
        (fun hq ↦ Finset.mem_union_right _ ((hincInt_iff (q e) f'.val).mpr ⟨f'.property, hq⟩))
  have hfib : ∀ (endp : ECut → V(G)), (∀ f : ECut, G.Inc f.val.val (endp f).val) →
      ∀ e : ECut, (Digraph.fiber Finset.univ endp (endp e)).card ≤ (incCut (endp e)).card :=
    fun endp hinc e ↦ by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine Finset.card_le_card fun f hf ↦ ?_
      rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
      exact (hincCut_iff (endp e) f'.val).mpr ⟨f'.property,
          (Digraph.mem_fiber_iff.mp hf').2 ▸ hinc f'⟩
  obtain ⟨cCut, hcCutL, hcCutA⟩ := SimpleGraph.exists_bipartite_edge_list_coloring_univ p q L'
    fun e ↦ by
      have := hforbid_le e; have := Finset.le_card_sdiff (forbid e) (L e.val)
      have := hfib p (fun f ↦ (hpq_link f).inc_left) e
      have := hfib q (fun f ↦ (hpq_link f).inc_right) e
      have := (hX (p e)).1; have := (hX (q e)).1; have := hΔ (p e).val (p e).property
      have := hΔ (q e).val (q e).property; have := (hX (p e)).2; have := (hX (q e)).2; have :=
          hL e.val
      dsimp only [L']; rw [max_le_iff]; omega
  refine ⟨fun e ↦ if he : e ∈ cutEdges then cCut ⟨e, he⟩ else cInt ⟨e, he⟩,
    fun e ↦ by by_cases he : e ∈ cutEdges <;> simp only [he, ↓reduceDIte]
               exacts [(Finset.mem_sdiff.mp (hcCutL ⟨e, he⟩)).1, hcIntL ⟨e, he⟩],
    fun e₁ e₂ hadj ↦ ?_⟩
  obtain ⟨hne, z, hz1, hz2⟩ := Graph.lineGraph_adj.mp hadj
  by_cases h1 : e₁ ∈ cutEdges <;> by_cases h2 : e₂ ∈ cutEdges <;> simp only [h1, h2, ↓reduceDIte]
  · refine hcCutA ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h ↦ hne (congrArg Subtype.val h)) ?_
    rcases hz1.eq_or_eq_of_isLink (hpq_link ⟨e₁, h1⟩) with hzp1 | hzq1 <;>
      rcases hz2.eq_or_eq_of_isLink (hpq_link ⟨e₂, h2⟩) with hzp2 | hzq2
    exacts [Or.inl (Subtype.ext (hzp1.symm.trans hzp2)),
      absurd (Subtype.ext (hzp1.symm.trans hzq2) ▸ hp_mem ⟨e₁, h1⟩) (hq_mem ⟨e₂, h2⟩),
      absurd (Subtype.ext (hzq1.symm.trans hzp2) ▸ hp_mem ⟨e₂, h2⟩) (hq_mem ⟨e₁, h1⟩),
      Or.inr (Subtype.ext (hzq1.symm.trans hzq2))]
  · intro heq; apply (Finset.mem_sdiff.mp (hcCutL ⟨e₁, h1⟩)).2
    refine Finset.mem_image.mpr ⟨⟨e₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq.symm⟩
    rcases hz1.eq_or_eq_of_isLink (hpq_link ⟨e₁, h1⟩) with hzp | hzq
    exacts [Or.inl (hzp ▸ hz2), Or.inr (hzq ▸ hz2)]
  · intro heq; apply (Finset.mem_sdiff.mp (hcCutL ⟨e₂, h2⟩)).2
    refine Finset.mem_image.mpr ⟨⟨e₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    rcases hz2.eq_or_eq_of_isLink (hpq_link ⟨e₂, h2⟩) with hzp | hzq
    exacts [Or.inl (hzp ▸ hz1), Or.inr (hzq ▸ hz1)]
  · exact hcIntA hadj

/-- **Shannon's theorem**: every finite loopless multigraph with maximum incidence count at most `Δ`
admits a proper edge coloring with `Δ + Δ / 2` colors. -/
theorem nonempty_edgeColoring_shannon [G.Loopless] [Finite V(G)] [Finite E(G)]
    (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    Nonempty (G.EdgeColoring (Fin (Δ + Δ / 2))) :=
  let ⟨_, hc⟩ := G.exists_isListEdgeColoring_shannon Δ hΔ (fun _ ↦ Finset.univ) (fun _ ↦ by simp)
  ⟨hc.toEdgeColoring⟩

/-- **Shannon's chromatic-index bound**: the chromatic number of `G.lineGraph` is at most
`Δ + Δ / 2` for any finite loopless multigraph `G` with maximum incidence count at most `Δ`. -/
theorem chromaticNumber_lineGraph_le_shannon [G.Loopless] [Finite V(G)] [Finite E(G)]
    (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    G.lineGraph.chromaticNumber ≤ ((Δ + Δ / 2 : ℕ) : ℕ∞) :=
  SimpleGraph.Colorable.chromaticNumber_le (G.nonempty_edgeColoring_shannon Δ hΔ)

end ListShannon

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Obstructions -/

section Witnesses

/-- Two-edge matching on `Fin 4` (edges `0` linking `0, 1` and `1` linking `2, 3`), providing
witnesses for `Graph.IsEquitableEdgeColoring` and `Graph.IsKempeBalanceStep`. -/
def twoMatchingFinFour : Graph (Fin 4) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (e = 0 ∧ s(x, y) = s(0, 1)) ∨ (e = 1 ∧ s(x, y) = s(2, 3))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · have := Sym2.eq_iff.mp (h1.trans h2.symm); tauto
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · have := Sym2.eq_iff.mp (h1.trans h2.symm); tauto
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by fin_cases e; exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, ⟨2, 3, Or.inr ⟨rfl, rfl⟩⟩],
      fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Vertex set of `Graph.twoMatchingFinFour`. -/
@[simp] theorem twoMatchingFinFour_vertexSet : V(twoMatchingFinFour) = Set.univ := rfl

/-- Edge set of `Graph.twoMatchingFinFour`. -/
@[simp] theorem twoMatchingFinFour_edgeSet : E(twoMatchingFinFour) = Set.univ := rfl

/-- Link characterization of `Graph.twoMatchingFinFour`. -/
@[simp] theorem twoMatchingFinFour_isLink_iff (e : Fin 2) (x y : Fin 4) :
    twoMatchingFinFour.IsLink e x y ↔
      (e = 0 ∧ s(x, y) = s(0, 1)) ∨ (e = 1 ∧ s(x, y) = s(2, 3)) := Iff.rfl

/-- `Graph.twoMatchingFinFour` is loopless. -/
instance : twoMatchingFinFour.Loopless where
  not_isLoopAt e x := (by decide : ∀ (e : Fin 2) (x : Fin 4),
    ¬ ((e = 0 ∧ s(x, x) = s(0, 1)) ∨ (e = 1 ∧ s(x, x) = s(2, 3)))) e x

private theorem twoMatchingFinFour_not_lineGraph_adj (e₁ e₂ : E(twoMatchingFinFour)) :
    ¬ twoMatchingFinFour.lineGraph.Adj e₁ e₂ := by
  intro hadj; obtain ⟨hne, z, ⟨w₁, h1⟩, ⟨w₂, h2⟩⟩ := Graph.lineGraph_adj.mp hadj
  exact (by decide : ∀ (a b : Fin 2), a ≠ b → ¬ ∃ z : Fin 4,
      (∃ w₁ : Fin 4, (a = 0 ∧ s(z, w₁) = s(0, 1)) ∨ (a = 1 ∧ s(z, w₁) = s(2, 3))) ∧
      (∃ w₂ : Fin 4, (b = 0 ∧ s(z, w₂) = s(0, 1)) ∨ (b = 1 ∧ s(z, w₂) = s(2, 3))))
    e₁.val e₂.val (fun h ↦ hne (Subtype.ext h)) ⟨z, ⟨w₁, h1⟩, ⟨w₂, h2⟩⟩

private def twoMatchingFinFourConstZero : twoMatchingFinFour.EdgeColoring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun _ ↦ 0) fun h ↦ absurd h (twoMatchingFinFour_not_lineGraph_adj _ _)

private theorem twoMatchingFinFour_constZero_cards :
    (twoMatchingFinFourConstZero ⁻¹' {(0 : Fin 2)}).ncard = 2 ∧
    (twoMatchingFinFourConstZero ⁻¹' {(1 : Fin 2)}).ncard = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show twoMatchingFinFourConstZero ⁻¹' {(0 : Fin 2)} =
        {⟨0, Set.mem_univ 0⟩, ⟨1, Set.mem_univ 1⟩} by
      ext ⟨e, _⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
      exact ⟨fun _ ↦ by fin_cases e <;> simp, fun _ ↦ rfl⟩,
      Set.ncard_pair (fun h ↦ by injection h with h'; exact absurd h' (by decide))]
  · rw [show twoMatchingFinFourConstZero ⁻¹' {(1 : Fin 2)} = ∅ by
      ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; change (0 : Fin 2) ≠ 1; decide, Set.ncard_empty]

/-- Positive and negative witnesses for `Graph.IsEquitableEdgeColoring` on
`Graph.twoMatchingFinFour`: coloring edges `{0, 1}` is equitable, while coloring both edges `0` in
`Fin 2` is proper yet not equitable. -/
theorem witness_isEquitableEdgeColoring_twoMatchingFinFour :
    (∃ c : twoMatchingFinFour.EdgeColoring (Fin 2), twoMatchingFinFour.IsEquitableEdgeColoring c) ∧
    (∃ c : twoMatchingFinFour.EdgeColoring (Fin 2),
      ¬ twoMatchingFinFour.IsEquitableEdgeColoring c) := by
  let cEq : twoMatchingFinFour.EdgeColoring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun e ↦ e.val)
      fun h ↦ absurd h (twoMatchingFinFour_not_lineGraph_adj _ _)
  refine ⟨⟨cEq, fun i j ↦ ?_⟩, ⟨twoMatchingFinFourConstZero, fun h ↦ ?_⟩⟩
  · have hc : ∀ k : Fin 2, (cEq ⁻¹' {k}).ncard = 1 := fun k ↦ by
      rw [show cEq ⁻¹' {k} = {⟨k, Set.mem_univ k⟩} by
        ext ⟨e, _⟩; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
          Subtype.ext_iff]; rfl, Set.ncard_singleton]
    rw [hc i, hc j]; omega
  · obtain ⟨h0, h1⟩ := twoMatchingFinFour_constZero_cards; have := h 0 1; omega

/-- Positive and negative witnesses for `Graph.IsKempeBalanceStep` on `Graph.twoMatchingFinFour`. -/
theorem witness_isKempeBalanceStep_twoMatchingFinFour :
    (∃ c c' : twoMatchingFinFour.EdgeColoring (Fin 2), twoMatchingFinFour.IsKempeBalanceStep c c') ∧
    (∃ c : twoMatchingFinFour.EdgeColoring (Fin 2),
      ¬ twoMatchingFinFour.IsKempeBalanceStep c c) := by
  obtain ⟨h0, h1⟩ := twoMatchingFinFour_constZero_cards
  obtain ⟨c', hstep, _, _, _⟩ :=
    twoMatchingFinFour.exists_kempeBalanceStep_transfer twoMatchingFinFourConstZero 0 1 le_rfl
      (by omega)
  exact ⟨⟨twoMatchingFinFourConstZero, c', hstep⟩,
    ⟨twoMatchingFinFourConstZero, fun ⟨_, _, _, _, _, _, hlt, _⟩ ↦ lt_irrefl _ hlt⟩⟩

/-- `Graph.fatTriangle` attains Shannon's bound sharply: `maxIncidenceCount = 4`,
`maxMultiplicity = 2`, `lineGraph.chromaticNumber = 6 = Δ + Δ / 2`, and it admits no
`5`-edge-coloring. -/
theorem fatTriangle_shannon_sharp :
    fatTriangle.maxIncidenceCount = 4 ∧ fatTriangle.maxMultiplicity = 2 ∧
    fatTriangle.lineGraph.chromaticNumber = 6 ∧
    ¬ Nonempty (fatTriangle.EdgeColoring (Fin 5)) := by
  have hmult_le : ∀ x y : Fin 3, fatTriangle.edgeMultiplicity x y ≤ 2 := fun x y ↦ by
    rw [fatTriangle.edgeMultiplicity_def, fatTriangle.linkEdgeSet_def]
    exact fatTriangle_multiplicity_le x y
  have hmult01 : fatTriangle.edgeMultiplicity 0 1 = 2 := by
    rw [fatTriangle.edgeMultiplicity_def, fatTriangle.linkEdgeSet_def,
      show {e : Fin 3 × Fin 2 | fatTriangle.IsLink e 0 1} =
        (↑(Finset.univ.filter fun e : Fin 3 × Fin 2 ↦ (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ e.1 ∧
          (1 : Fin 3) ≠ e.1) : Set (Fin 3 × Fin 2)) by ext e; simp,
      Set.ncard_coe_finset]
    decide
  refine ⟨le_antisymm
      (fatTriangle.maxIncidenceCount_le_iff.mpr fun x _ ↦ (fatTriangle_incidenceCount x).le)
      ((fatTriangle_incidenceCount 0).symm.le.trans
        (fatTriangle.incidenceCount_le_maxIncidenceCount 0)),
    le_antisymm
      (fatTriangle.maxMultiplicity_le_iff.mpr fun x _ y _ ↦ hmult_le x y)
      (hmult01.symm.le.trans (fatTriangle.edgeMultiplicity_le_maxMultiplicity 0 1)),
    chromaticNumber_lineGraph_fatTriangle, not_nonempty_edgeColoring_fatTriangle_five⟩

/-- Non-vacuity and non-tautology witnesses for `Graph.IsListEdgeColoring` on `Graph.fatTriangle`:
list size `6` succeeds while list size `5` fails. -/
theorem witness_isListEdgeColoring_fatTriangle :
    (∃ c : E(fatTriangle) → Fin 6,
      fatTriangle.IsListEdgeColoring (fun _ ↦ Finset.univ) c) ∧
    (¬ ∃ c : E(fatTriangle) → Fin 5,
      fatTriangle.IsListEdgeColoring (fun _ ↦ Finset.univ) c) :=
  ⟨fatTriangle.exists_isListEdgeColoring_shannon 4
      (fun x _ ↦ (fatTriangle_incidenceCount x).le)
      (fun _ ↦ Finset.univ) (fun _ ↦ by decide),
    fun ⟨_, hc⟩ ↦ not_nonempty_edgeColoring_fatTriangle_five ⟨hc.toEdgeColoring⟩⟩

end Witnesses

end Graph
