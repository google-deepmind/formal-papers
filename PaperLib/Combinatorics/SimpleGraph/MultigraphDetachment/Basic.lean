module

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Equitable Rounding and One-Vertex Multigraph Detachment

This module develops equitable integer division (`PaperLib.Nat.IsApproxDiv`), color-class subgraphs
of edge-colored multigraphs (`PaperLib.Graph.colorSubgraph`), and the one-vertex equitable
detachment theorem (`PaperLib.Graph.exists_oneVertex_detachment`), proved via Kőnig's bipartite
edge-coloring theorem.

Given a finite loopless multigraph `G`, an edge coloring `c : E(G) → κ` with finitely many colors,
an actual vertex `a : V(G)`, and `p > 0`, detaching `a` into `p` new vertices splits every
color-degree `(colorSubgraph G c ℓ).degree a` and every edge multiplicity `G.edgeMultiplicity a u`
to within `⌊· / p⌋` and `⌈· / p⌉` while preserving all non-incident edge multiplicities, degrees
at other vertices, and color-class edge counts.

## Main definitions

* `PaperLib.Nat.IsApproxDiv`: equitable rounding predicate `a / p ≤ x ∧ x ≤ (a + p - 1) / p`.
* `PaperLib.Graph.colorSubgraph`: color-class spanning subgraph of an edge-colored multigraph.

## Main results

* `PaperLib.Nat.isApproxDiv_def`, `PaperLib.Nat.isApproxDiv_iff`,
  `PaperLib.Nat.isApproxDiv_one_iff`, `PaperLib.Nat.isApproxDiv_zero_left`,
  `PaperLib.Nat.isApproxDiv_le_one_of_le`, `PaperLib.Nat.IsApproxDiv.trans_div`,
  `PaperLib.Nat.isApproxDiv_iff_floor_ceil_real`: arithmetic calculus and real floor/ceiling
  equivalence for `PaperLib.Nat.IsApproxDiv`.
* `PaperLib.Graph.colorSubgraph_def`, `PaperLib.Graph.colorSubgraph_isSpanningSubgraph`,
  `PaperLib.Graph.colorSubgraph_loopless`, `PaperLib.Graph.mem_edgeSet_colorSubgraph_iff`,
  `PaperLib.Graph.colorSubgraph_isLink_iff`, `PaperLib.Graph.finite_edgeSet_colorSubgraph`:
  structural properties of color-class spanning subgraphs.
* `PaperLib.Graph.sum_degree_colorSubgraph_eq`,
  `PaperLib.Graph.sum_edgeMultiplicity_colorSubgraph_eq`,
  `PaperLib.Graph.sum_ncard_edgeSet_colorSubgraph_eq`: additive decompositions of vertex degrees,
  edge multiplicities, and edge counts across color classes.
* `PaperLib.Graph.exists_oneVertex_detachment`: one-vertex equitable detachment theorem for finite
  loopless edge-colored multigraphs.

## References

* C. St. J. A. Nash-Williams, *Connected Detachments of Graphs and Generalized Euler Trails*,
  J. London Math. Soc. (2) 31 (1985), no. 1, 17–29, `doi:10.1112/jlms/s2-31.1.17`.
* M. A. Bahmanian and C. A. Rodger, *Multiply balanced edge colorings of multigraphs*,
  J. Graph Theory 70 (2012), no. 3, 297–317, `doi:10.1002/jgt.20617`.
* T. Jordán and Z. Szigeti, *Detachments Preserving Local Edge-Connectivity of Graphs*,
  SIAM J. Discrete Math. 17 (2003), no. 1, 72–87, `doi:10.1137/s0895480199363933`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017,
  `doi:10.1007/978-3-662-53622-3`.
* Amin Bahmanian, *Ryser's Theorem for $\rho$-latin Rectangles*, arXiv:2201.04793 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

/-! ### 1. Equitable Integer Division (`PaperLib.Nat.IsApproxDiv`) -/

namespace PaperLib.Nat

/-- Equitable integer division: `x` lies between the floor quotient `a / p` and the ceiling
quotient `(a + p - 1) / p`. -/
@[expose] def IsApproxDiv (x a p : ℕ) : Prop :=
  a / p ≤ x ∧ x ≤ (a + p - 1) / p

/-- Definitional expansion of `PaperLib.Nat.IsApproxDiv`. -/
theorem isApproxDiv_def (x a p : ℕ) :
    IsApproxDiv x a p = (a / p ≤ x ∧ x ≤ (a + p - 1) / p) :=
  rfl

/-- Logical characterization of `PaperLib.Nat.IsApproxDiv`. -/
@[simp, grind =]
theorem isApproxDiv_iff {x a p : ℕ} :
    IsApproxDiv x a p ↔ a / p ≤ x ∧ x ≤ (a + p - 1) / p :=
  Iff.rfl

/-- Dividing by `1` forces `x = a`. -/
theorem isApproxDiv_one_iff {x a : ℕ} : IsApproxDiv x a 1 ↔ x = a := by
  simp only [isApproxDiv_iff, _root_.Nat.div_one, add_tsub_cancel_right]
  omega

/-- Equitable division of `0` by any positive divisor `p` forces `x = 0`. -/
theorem isApproxDiv_zero_left {x p : ℕ} (hp : 0 < p) :
    IsApproxDiv x 0 p ↔ x = 0 := by
  simp only [isApproxDiv_iff, _root_.Nat.zero_div, zero_add]
  have hlt : (p - 1) / p = 0 := _root_.Nat.div_eq_of_lt (_root_.Nat.sub_lt hp _root_.Nat.one_pos)
  rw [hlt]
  omega

/-- When `a ≤ p` and `0 < p`, any equitable quotient `x` satisfies `x ≤ 1`. -/
theorem isApproxDiv_le_one_of_le {x a p : ℕ} (hp : 0 < p) (hap : a ≤ p)
    (h : IsApproxDiv x a p) : x ≤ 1 := by
  have hlt : (a + p - 1) / p < 2 := (_root_.Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  exact _root_.Nat.le_of_lt_succ (lt_of_le_of_lt h.2 hlt)

/-- Transitivity of equitable integer division across successive divisors `p` and `q`. -/
theorem IsApproxDiv.trans_div {x y a p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : IsApproxDiv x a p) (hy : IsApproxDiv y x q) :
    IsApproxDiv y a (p * q) := by
  refine ⟨?_, ?_⟩
  · rw [← _root_.Nat.div_div_eq_div_mul]
    exact (_root_.Nat.div_le_div_right hx.1).trans hy.1
  · cases p with
    | zero => exact absurd hp (lt_irrefl 0)
    | succ p' =>
      cases q with
      | zero => exact absurd hq (lt_irrefl 0)
      | succ q' =>
        have hxp : x * (p' + 1) ≤ a + p' := by
          have h1 := (_root_.Nat.le_div_iff_mul_le hp).mp hx.2
          omega
        have hyq : y * (q' + 1) ≤ x + q' := by
          have h1 := (_root_.Nat.le_div_iff_mul_le hq).mp hy.2
          omega
        have hmul : y * ((p' + 1) * (q' + 1)) ≤ a + (p' + 1) * (q' + 1) - 1 := by
          calc
            y * ((p' + 1) * (q' + 1)) = (y * (q' + 1)) * (p' + 1) := by ring
            _ ≤ (x + q') * (p' + 1) := _root_.Nat.mul_le_mul_right _ hyq
            _ = x * (p' + 1) + q' * (p' + 1) := by ring
            _ ≤ (a + p') + q' * (p' + 1) := _root_.Nat.add_le_add_right hxp _
            _ = a + (p' + 1) * (q' + 1) - 1 := by
              have hprod : (p' + 1) * (q' + 1) = p' + q' * (p' + 1) + 1 := by ring
              omega
        exact (_root_.Nat.le_div_iff_mul_le (_root_.Nat.mul_pos hp hq)).mpr hmul

/-- Real-valued floor/ceiling characterization of `PaperLib.Nat.IsApproxDiv` for `0 < p`. -/
theorem isApproxDiv_iff_floor_ceil_real {x a p : ℕ} (hp : 0 < p) :
    IsApproxDiv x a p ↔ (⌊(a : ℝ) / p⌋ : ℤ) ≤ x ∧ (x : ℤ) ≤ ⌈(a : ℝ) / p⌉ := by
  have hpR : (0 : ℝ) < p := _root_.Nat.cast_pos.mpr hp
  have hfloor : ⌊(a : ℝ) / p⌋ = ((a / p : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv]
  rw [isApproxDiv_iff, hfloor, Int.ofNat_le]
  refine and_congr_right fun _ ↦ ?_
  cases x with
  | zero =>
    have h0 : (0 : ℤ) ≤ ⌈(a : ℝ) / p⌉ := Int.le_ceil_iff.mpr (by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / p := by positivity
      linarith)
    simp [h0]
  | succ k =>
    have hnat : k + 1 ≤ (a + p - 1) / p ↔ k * p < a := by
      rw [_root_.Nat.le_div_iff_mul_le hp]
      have : (k + 1) * p = k * p + p := by ring
      omega
    have hreal : ((k + 1 : ℕ) : ℤ) ≤ ⌈(a : ℝ) / p⌉ ↔ k * p < a := by
      have hceil : ((k + 1 : ℕ) : ℤ) ≤ ⌈(a : ℝ) / p⌉ ↔ (k : ℝ) < (a : ℝ) / p := by
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl,
          ← Int.lt_iff_add_one_le, Int.lt_ceil]
        push_cast
        rfl
      rw [hceil, lt_div_iff₀ hpR]
      norm_cast
    rw [hnat, hreal]

end PaperLib.Nat

/-! ### 2. Edge-Colored Multigraph Color Classes (`PaperLib.Graph.colorSubgraph`) -/

namespace PaperLib.Graph

open _root_.Graph

section ColorSubgraph

variable {α β κ : Type*}

/-- The spanning subgraph of `G` retaining precisely the edges assigned color `ℓ` by `c`. -/
def colorSubgraph (G : Graph α β) (c : E(G) → κ) (ℓ : κ) : Graph α β :=
  G.deleteEdges {e | ∃ he : e ∈ E(G), c ⟨e, he⟩ ≠ ℓ}

/-- Definitional expansion of `PaperLib.Graph.colorSubgraph`. -/
theorem colorSubgraph_def (G : Graph α β) (c : E(G) → κ) (ℓ : κ) :
    colorSubgraph G c ℓ = G.deleteEdges {e | ∃ he : e ∈ E(G), c ⟨e, he⟩ ≠ ℓ} := by
  rfl

/-- Every color-class subgraph is a spanning subgraph of `G`. -/
@[simp]
theorem colorSubgraph_isSpanningSubgraph (G : Graph α β) (c : E(G) → κ) (ℓ : κ) :
    colorSubgraph G c ℓ ≤s G := by
  rw [colorSubgraph_def]
  exact G.deleteEdges_isSpanningSubgraph _

/-- Every color-class subgraph of a loopless multigraph is loopless. -/
theorem colorSubgraph_loopless (G : Graph α β) [G.Loopless] (c : E(G) → κ) (ℓ : κ) :
    (colorSubgraph G c ℓ).Loopless :=
  Loopless.anti (colorSubgraph_isSpanningSubgraph G c ℓ).le

/-- An edge belongs to `colorSubgraph G c ℓ` if and only if it belongs to `E(G)` and has color
`ℓ`. -/
@[grind =]
theorem mem_edgeSet_colorSubgraph_iff (G : Graph α β) (c : E(G) → κ) (ℓ : κ) (e : β) :
    e ∈ E(colorSubgraph G c ℓ) ↔ ∃ he : e ∈ E(G), c ⟨e, he⟩ = ℓ := by
  rw [colorSubgraph_def, edgeSet_deleteEdges]
  simp only [mem_sdiff, mem_ofPred_eq, not_exists, not_ne_iff]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, h he⟩, fun ⟨he, h⟩ ↦ ⟨he, fun _ ↦ h⟩⟩

/-- Link characterization of `colorSubgraph G c ℓ`. -/
@[grind =]
theorem colorSubgraph_isLink_iff (G : Graph α β) (c : E(G) → κ) (ℓ : κ) (e : β) (x y : α) :
    (colorSubgraph G c ℓ).IsLink e x y ↔ ∃ h : G.IsLink e x y, c ⟨e, h.edge_mem⟩ = ℓ := by
  rw [colorSubgraph_def, deleteEdges_isLink]
  simp only [mem_ofPred_eq, not_exists, not_ne_iff]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, hc h.edge_mem⟩, fun ⟨h, hc⟩ ↦ ⟨h, fun _ ↦ hc⟩⟩

private theorem colorSubgraph_inc_iff (G : Graph α β) (c : E(G) → κ) (ℓ : κ) (e : β) (x : α) :
    (colorSubgraph G c ℓ).Inc e x ↔ ∃ h : G.Inc e x, c ⟨e, h.edge_mem⟩ = ℓ := by
  rw [colorSubgraph_def, deleteEdges_inc]
  simp only [mem_ofPred_eq, not_exists, not_ne_iff]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, hc h.edge_mem⟩, fun ⟨h, hc⟩ ↦ ⟨h, fun _ ↦ hc⟩⟩

/-- When `E(G)` is finite, every color-class subgraph has finitely many edges. -/
theorem finite_edgeSet_colorSubgraph (G : Graph α β) [Finite E(G)] (c : E(G) → κ) (ℓ : κ) :
    E(colorSubgraph G c ℓ).Finite :=
  (Set.finite_coe_iff.mp inferInstance).subset
    (colorSubgraph_isSpanningSubgraph G c ℓ).le.edgeSet_mono

private lemma sum_ncard_inter_colorSubgraph_eq {G : Graph α β} [Fintype κ] [Finite E(G)]
    (c : E(G) → κ) {S : Set β} (hS : S ⊆ E(G)) :
    ∑ ℓ : κ, (S ∩ E(colorSubgraph G c ℓ)).ncard = S.ncard := by
  classical
  cases nonempty_fintype E(G)
  let t : Finset E(G) := Finset.univ.filter fun e ↦ e.val ∈ S
  have ht : t.card = S.ncard := by
    have hfin : S.Finite := (Set.finite_coe_iff.mp inferInstance).subset hS
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, hS (hfin.mem_toFinset.mp he)⟩, ?_, rfl⟩)
    · exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp he).2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin.mem_toFinset.mp he⟩
  have hfib (ℓ : κ) : (t.filter fun e ↦ c e = ℓ).card =
      (S ∩ E(colorSubgraph G c ℓ)).ncard := by
    have hfin : (S ∩ E(colorSubgraph G c ℓ)).Finite :=
      ((Set.finite_coe_iff.mp inferInstance).subset hS).subset inter_subset_left
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, t] at he
      exact hfin.mem_toFinset.mpr ⟨he.1,
          (mem_edgeSet_colorSubgraph_iff G c ℓ e.val).mpr ⟨e.property, he.2⟩⟩
    · obtain ⟨heS, heC⟩ := hfin.mem_toFinset.mp he
      obtain ⟨heG, hc⟩ := (mem_edgeSet_colorSubgraph_iff G c ℓ e).mp heC
      exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩, hc⟩,
        rfl⟩
  simp_rw [← hfib, ← ht]
  exact (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- On a loopless multigraph with finitely many edges and colors, the degrees of any vertex across
all color classes sum to its degree in `G`. -/
theorem sum_degree_colorSubgraph_eq (G : Graph α β) [Fintype κ] [Finite E(G)] [G.Loopless]
    (c : E(G) → κ) (x : α) :
    ∑ ℓ : κ, (colorSubgraph G c ℓ).degree x = G.degree x := by
  have hsub : ∀ ℓ : κ, (colorSubgraph G c ℓ).incidenceSet x =
      G.incidenceSet x ∩ E(colorSubgraph G c ℓ) := by
    intro ℓ
    ext e
    simp only [mem_incidenceSet, colorSubgraph_inc_iff, mem_inter_iff,
      mem_edgeSet_colorSubgraph_iff]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, h.edge_mem, hc⟩, fun ⟨h, _, hc⟩ ↦ ⟨h, hc⟩⟩
  have hdeg : ∀ ℓ : κ, (colorSubgraph G c ℓ).degree x =
      (G.incidenceSet x ∩ E(colorSubgraph G c ℓ)).ncard := by
    intro ℓ
    have hloop : (colorSubgraph G c ℓ).Loopless := colorSubgraph_loopless G c ℓ
    rw [(colorSubgraph G c ℓ).degree_eq_incidenceCount, incidenceCount_def, hsub ℓ]
  simp_rw [hdeg, G.degree_eq_incidenceCount, incidenceCount_def]
  exact sum_ncard_inter_colorSubgraph_eq c (G.incidenceSet_subset_edgeSet x)

/-- On a multigraph with finitely many edges and colors, the edge multiplicities between any two
vertices across all color classes sum to the edge multiplicity in `G`. -/
theorem sum_edgeMultiplicity_colorSubgraph_eq (G : Graph α β) [Fintype κ] [Finite E(G)]
    (c : E(G) → κ) (x y : α) :
    ∑ ℓ : κ, (colorSubgraph G c ℓ).edgeMultiplicity x y = G.edgeMultiplicity x y := by
  have hsub : ∀ ℓ : κ, (colorSubgraph G c ℓ).linkEdgeSet x y =
      G.linkEdgeSet x y ∩ E(colorSubgraph G c ℓ) := by
    intro ℓ
    ext e
    simp only [mem_linkEdgeSet_iff, colorSubgraph_isLink_iff, mem_inter_iff,
      mem_edgeSet_colorSubgraph_iff]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, h.edge_mem, hc⟩, fun ⟨h, _, hc⟩ ↦ ⟨h, hc⟩⟩
  simp_rw [edgeMultiplicity_def, hsub]
  exact sum_ncard_inter_colorSubgraph_eq c (G.linkEdgeSet_subset_edgeSet x y)

/-- On a multigraph with finitely many edges and colors, the edge counts of all color classes sum
to `E(G).ncard`. -/
theorem sum_ncard_edgeSet_colorSubgraph_eq (G : Graph α β) [Fintype κ] [Finite E(G)]
    (c : E(G) → κ) :
    ∑ ℓ : κ, E(colorSubgraph G c ℓ).ncard = E(G).ncard := by
  have hsub : ∀ ℓ : κ, E(colorSubgraph G c ℓ) = E(G) ∩ E(colorSubgraph G c ℓ) :=
    fun ℓ ↦ (inter_eq_right.mpr (colorSubgraph_isSpanningSubgraph G c ℓ).le.edgeSet_mono).symm
  rw [Finset.sum_congr rfl fun ℓ _ ↦ congrArg Set.ncard (hsub ℓ)]
  exact sum_ncard_inter_colorSubgraph_eq c Subset.rfl

end ColorSubgraph

/-! ### 3. One-Vertex Equitable Detachment Theorem -/

section OneVertexDetachment

private lemma div_eq_iff_mul_le_lt {m p k : ℕ} (hp : 0 < p) :
    m / p = k ↔ k * p ≤ m ∧ m < (k + 1) * p := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨_root_.Nat.div_mul_le_self m p, by rw [mul_comm]; exact _root_.Nat.lt_mul_div_succ m hp⟩
  · rintro ⟨h1, h2⟩
    exact _root_.Nat.le_antisymm
      (_root_.Nat.lt_succ_iff.mp ((_root_.Nat.div_lt_iff_lt_mul hp).mpr h2))
      ((_root_.Nat.le_div_iff_mul_le hp).mpr h1)

private lemma card_filter_div_le {T : Type*} [Fintype T] {d p : ℕ} (e : T ≃ Fin d)
    (hp : 0 < p) (k : ℕ) :
    (Finset.univ.filter fun t : T ↦ (e t).val / p = k).card ≤ p := by
  classical
  have hbij : (Finset.univ.filter fun t : T ↦ (e t).val / p = k).card ≤
      (Finset.Ico (k * p) ((k + 1) * p)).card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ (e t).val) (fun t ht ↦ ?_) ?_
    · rw [Finset.coe_filter, mem_ofPred_eq] at ht
      rw [Finset.coe_Ico, mem_Ico]
      exact (div_eq_iff_mul_le_lt hp).mp ht.2
    · intro t₁ _ t₂ _ h
      exact e.injective (Fin.ext h)
  rw [_root_.Nat.card_Ico, add_mul, one_mul, _root_.Nat.add_sub_cancel_left] at hbij
  exact hbij

private lemma card_filter_div_eq_of_lt {T : Type*} [Fintype T] {d p : ℕ} (e : T ≃ Fin d)
    (hp : 0 < p) {k : ℕ} (hk : k < d / p) :
    (Finset.univ.filter fun t : T ↦ (e t).val / p = k).card = p := by
  classical
  have hk_mul : (k + 1) * p ≤ d :=
    (_root_.Nat.mul_le_mul_right p hk).trans (_root_.Nat.div_mul_le_self d p)
  have hbij : (Finset.univ.filter fun t : T ↦ (e t).val / p = k).card =
      (Finset.Ico (k * p) ((k + 1) * p)).card := by
    refine Finset.card_bij (fun t _ ↦ (e t).val) (fun t ht ↦ ?_)
      (fun t₁ _ t₂ _ h ↦ e.injective (Fin.ext h)) (fun m hm ↦ ?_)
    · rw [Finset.mem_filter] at ht
      rw [Finset.mem_Ico]
      exact (div_eq_iff_mul_le_lt hp).mp ht.2
    · rw [Finset.mem_Ico] at hm
      refine ⟨e.symm ⟨m, hm.2.trans_le hk_mul⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (div_eq_iff_mul_le_lt hp).mpr (by simpa using hm)⟩
  rw [hbij, _root_.Nat.card_Ico, add_mul, one_mul, _root_.Nat.add_sub_cancel_left]

private lemma isApproxDiv_filter_eq_of_buckets {ι : Type*} {p d : ℕ}
    (hp : 0 < p) (S : Finset ι) (bkt : ι → ℕ) (col : ι → Fin p)
    (hcard : S.card = d) (hle : ∀ x ∈ S, bkt x ≤ d / p)
    (hfull : ∀ k < d / p, (S.filter fun x ↦ bkt x = k).card = p)
    (hinj : ∀ k x₁ x₂, x₁ ∈ S → x₂ ∈ S → bkt x₁ = k → bkt x₂ = k → col x₁ = col x₂ → x₁ = x₂)
    (i : Fin p) :
    PaperLib.Nat.IsApproxDiv (S.filter fun x ↦ col x = i).card d p := by
  classical
  have hpart (T : Finset ι) (hTS : T ⊆ S) :
      T.card = ∑ k ∈ Finset.range (d / p + 1), (T.filter fun x ↦ bkt x = k).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := bkt) (t := Finset.range (d / p + 1)) ?_
    intro x hx
    exact Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le (hle x (hTS hx)))
  have hsplit := hpart (S.filter fun x ↦ col x = i) (Finset.filter_subset _ _)
  have hfilter_comm (k : ℕ) :
      ((S.filter fun x ↦ col x = i).filter fun x ↦ bkt x = k) =
        ((S.filter fun x ↦ bkt x = k).filter fun x ↦ col x = i) := by
    ext x
    simp only [Finset.mem_filter, and_right_comm]
  have hfull_one : ∀ k ∈ Finset.range (d / p),
      ((S.filter fun x ↦ bkt x = k).filter fun x ↦ col x = i).card = 1 := by
    intro k hk
    let Bk := S.filter fun x ↦ bkt x = k
    have hBk_card : Bk.card = p := hfull k (Finset.mem_range.mp hk)
    have hBk_inj : Set.InjOn col (Bk : Set ι) := by
      intro x₁ hx₁ x₂ hx₂ hc
      rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      exact hinj k x₁ x₂ hx₁.1 hx₂.1 hx₁.2 hx₂.2 hc
    have himg_card : (Bk.image col).card = (Finset.univ : Finset (Fin p)).card := by
      rw [Finset.card_image_of_injOn hBk_inj, hBk_card, Finset.card_fin]
    have himg_eq : Bk.image col = Finset.univ := Finset.eq_univ_of_card _ himg_card
    have hi_mem : i ∈ Bk.image col := by rw [himg_eq]; exact Finset.mem_univ i
    obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.mem_image.mp hi_mem
    refine Finset.card_eq_one.mpr ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hx₀, hx₀c⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact hBk_inj hx.1 hx₀ (hx.2.trans hx₀c.symm)
  have hrem_le : ((S.filter fun x ↦ bkt x = d / p).filter fun x ↦ col x = i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    exact hinj (d / p) x₁ x₂ hx₁.1.1 hx₂.1.1 hx₁.1.2 hx₂.1.2 (hx₁.2.trans hx₂.2.symm)
  rw [Finset.sum_range_succ] at hsplit
  simp_rw [hfilter_comm] at hsplit
  have hsum_full : ∑ k ∈ Finset.range (d / p),
      ((S.filter fun x ↦ bkt x = k).filter fun x ↦ col x = i).card = d / p := by
    rw [Finset.sum_congr rfl hfull_one, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hsum_full] at hsplit
  refine ⟨by omega, ?_⟩
  have hS_split := hpart S Subset.rfl
  rw [Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ hfull k (Finset.mem_range.mp hk),
    Finset.sum_const, Finset.card_range, smul_eq_mul, hcard] at hS_split
  by_cases hmod : d % p = 0
  · have hdiv : d / p * p = d := _root_.Nat.div_mul_cancel (_root_.Nat.dvd_of_mod_eq_zero hmod)
    have hrem_zero : (S.filter fun x ↦ bkt x = d / p).card = 0 := by omega
    have hrem_filter_zero :
        ((S.filter fun x ↦ bkt x = d / p).filter fun x ↦ col x = i).card = 0 :=
      _root_.Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq hrem_zero)
    have hdiv_eq : (d + p - 1) / p = d / p := by
      nth_rw 1 [← hdiv]
      have hcalc : d / p * p + p - 1 = p * (d / p) + (p - 1) := by rw [mul_comm]; omega
      rw [hcalc, _root_.Nat.mul_add_div hp,
        _root_.Nat.div_eq_of_lt (_root_.Nat.sub_lt hp _root_.Nat.one_pos), add_zero]
    rw [hdiv_eq]
    omega
  · have hceil_eq : (d + p - 1) / p = d / p + 1 := by
      have hd : d = d / p * p + d % p := by
        rw [mul_comm]; exact (_root_.Nat.div_add_mod d p).symm
      have hmod_pos : 0 < d % p := _root_.Nat.pos_of_ne_zero hmod
      have hmod_lt : d % p < p := _root_.Nat.mod_lt d hp
      have hcalc : d + p - 1 = p * (d / p) + (d % p + p - 1) := by rw [mul_comm]; omega
      rw [hcalc, _root_.Nat.mul_add_div hp]
      have h1 : (d % p + p - 1) / p = 1 := by
        apply _root_.Nat.le_antisymm
        · exact _root_.Nat.le_of_lt_succ ((_root_.Nat.div_lt_iff_lt_mul hp).mpr (by omega))
        · exact (_root_.Nat.le_div_iff_mul_le hp).mpr (by omega)
      rw [h1]
    omega

private lemma card_filter_fiberBucket_le {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    {f : ι → γ} {p : ℕ} (hp : 0 < p)
    (idx : ∀ y : γ, {x : ι // f x = y} ≃ Fin (Fintype.card {x : ι // f x = y}))
    (bkt : ι → γ × ℕ)
    (hbkt : ∀ (x : ι) (y : γ) (h : f x = y), bkt x = (y, (idx y ⟨x, h⟩).val / p))
    (z : γ × ℕ) :
    (Finset.univ.filter fun x : ι ↦ bkt x = z).card ≤ p := by
  classical
  rcases z with ⟨y, k⟩
  have hcard : (Finset.univ.filter fun t : {x : ι // f x = y} ↦ (idx y t).val / p = k).card =
      (Finset.univ.filter fun x : ι ↦ bkt x = (y, k)).card := by
    refine Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, by rw [hbkt t.val y t.property, ht.2]⟩
    · rw [Finset.mem_filter] at hx
      have hfx : f x = y := by
        have h1 : (bkt x).1 = y := congrArg Prod.fst hx.2
        rwa [hbkt x (f x) rfl] at h1
      refine ⟨⟨x, hfx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have h2 : (bkt x).2 = k := congrArg Prod.snd hx.2
      rwa [hbkt x y hfx] at h2
  rw [← hcard]
  exact card_filter_div_le (idx y) hp k

private lemma exists_bipartite_edge_coloring_finset {E X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {p : ℕ} (hp : 0 < p) (S : Finset E) (f : E → X) (g : E → Y)
    (hf : ∀ x : X, (S.filter fun e ↦ f e = x).card ≤ p)
    (hg : ∀ y : Y, (S.filter fun e ↦ g e = y).card ≤ p) :
    ∃ col : E → Fin p,
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, f e₁ = f e₂ → col e₁ = col e₂ → e₁ = e₂) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, g e₁ = g e₂ → col e₁ = col e₂ → e₁ = e₂) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ⟨0, hp⟩, by simp, by simp⟩
  | @insert e₀ S he₀ ih =>
    have hfS : ∀ x : X, (S.filter fun e ↦ f e = x).card ≤ p := fun x ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hf x)
    have hgS : ∀ y : Y, (S.filter fun e ↦ g e = y).card ≤ p := fun y ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hg y)
    obtain ⟨col, hcol_f, hcol_g⟩ := ih hfS hgS
    have hex_color (T : Finset E) (hT : T.card < p) : ∃ c : Fin p, ∀ e ∈ T, col e ≠ c := by
      by_contra h
      push Not at h
      have himg : T.image col = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun c ↦ by
          obtain ⟨e, he, rfl⟩ := h c
          exact Finset.mem_image_of_mem col he
      have hcard : p ≤ T.card := by
        calc p = (Finset.univ : Finset (Fin p)).card := (Finset.card_fin p).symm
          _ = (T.image col).card := congrArg Finset.card himg.symm
          _ ≤ T.card := Finset.card_image_le
      omega
    have hS_f_lt : (S.filter fun e ↦ f e = f e₀).card < p := by
      have hmem : e₀ ∈ (insert e₀ S).filter fun e ↦ f e = f e₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
      have hnot : e₀ ∉ S.filter fun e ↦ f e = f e₀ := fun h ↦ he₀ (Finset.mem_filter.mp h).1
      have hssub : (S.filter fun e ↦ f e = f e₀) ⊂ (insert e₀ S).filter fun e ↦ f e = f e₀ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ (Finset.subset_insert _ _), fun h ↦ hnot (h ▸ hmem)⟩
      exact (Finset.card_lt_card hssub).trans_le (hf (f e₀))
    have hS_g_lt : (S.filter fun e ↦ g e = g e₀).card < p := by
      have hmem : e₀ ∈ (insert e₀ S).filter fun e ↦ g e = g e₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
      have hnot : e₀ ∉ S.filter fun e ↦ g e = g e₀ := fun h ↦ he₀ (Finset.mem_filter.mp h).1
      have hssub : (S.filter fun e ↦ g e = g e₀) ⊂ (insert e₀ S).filter fun e ↦ g e = g e₀ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ (Finset.subset_insert _ _), fun h ↦ hnot (h ▸ hmem)⟩
      exact (Finset.card_lt_card hssub).trans_le (hg (g e₀))
    obtain ⟨c₁, hc₁'⟩ := hex_color (S.filter fun e ↦ f e = f e₀) hS_f_lt
    obtain ⟨c₂, hc₂'⟩ := hex_color (S.filter fun e ↦ g e = g e₀) hS_g_lt
    have hc₁ : ∀ e ∈ S, f e = f e₀ → col e ≠ c₁ :=
      fun e he hfe ↦ hc₁' e (Finset.mem_filter.mpr ⟨he, hfe⟩)
    have hc₂ : ∀ e ∈ S, g e = g e₀ → col e ≠ c₂ :=
      fun e he hge ↦ hc₂' e (Finset.mem_filter.mpr ⟨he, hge⟩)
    let Step (u v : X ⊕ Y) : Prop :=
      (∃ e ∈ S, col e = c₁ ∧ u = .inr (g e) ∧ v = .inl (f e)) ∨
      (∃ e ∈ S, col e = c₂ ∧ u = .inl (f e) ∧ v = .inr (g e))
    have hStep_left_uniq : ∀ {u₁ u₂ v}, Step u₁ v → Step u₂ v → u₁ = u₂ := by
      intro u₁ u₂ v h₁ h₂
      rcases h₁ with ⟨e₁, he₁, hcol₁, rfl, rfl⟩ | ⟨e₁, he₁, hcol₁, rfl, rfl⟩ <;>
        rcases h₂ with ⟨e₂, he₂, hcol₂, rfl, hv⟩ | ⟨e₂, he₂, hcol₂, rfl, hv⟩
      · have hfeq : f e₁ = f e₂ := Sum.inl.inj hv
        have heq : e₁ = e₂ := hcol_f e₁ he₁ e₂ he₂ hfeq (hcol₁.trans hcol₂.symm)
        rw [heq]
      · exact absurd hv Sum.inl_ne_inr
      · exact absurd hv Sum.inr_ne_inl
      · have hgeq : g e₁ = g e₂ := Sum.inr.inj hv
        have heq : e₁ = e₂ := hcol_g e₁ he₁ e₂ he₂ hgeq (hcol₁.trans hcol₂.symm)
        rw [heq]
    let Reach (u : X ⊕ Y) : Prop := Relation.ReflTransGen Step (.inr (g e₀)) u
    have hnot_reach_x₀ : ¬ Reach (.inl (f e₀)) := by
      intro hr
      rcases Relation.ReflTransGen.cases_tail hr with h | ⟨u, _, hstep⟩
      · exact Sum.inl_ne_inr h
      · rcases hstep with ⟨e, he, hcol, _, hf_eq⟩ | ⟨_, _, _, _, hbad⟩
        · exact hc₁ e he (Sum.inl.inj hf_eq).symm hcol
        · exact Sum.inl_ne_inr hbad
    have hreach_iff_c₁ : ∀ e ∈ S, col e = c₁ → (Reach (.inl (f e)) ↔ Reach (.inr (g e))) := by
      intro e he hcol
      have hstep : Step (.inr (g e)) (.inl (f e)) := Or.inl ⟨e, he, hcol, rfl, rfl⟩
      refine ⟨fun hr ↦ ?_, fun hr ↦ hr.tail hstep⟩
      rcases Relation.ReflTransGen.cases_tail hr with h | ⟨u, hu, hstep'⟩
      · exact absurd h Sum.inl_ne_inr
      · rwa [hStep_left_uniq hstep' hstep] at hu
    have hreach_iff_c₂ : ∀ e ∈ S, col e = c₂ → (Reach (.inl (f e)) ↔ Reach (.inr (g e))) := by
      intro e he hcol
      have hstep : Step (.inl (f e)) (.inr (g e)) := Or.inr ⟨e, he, hcol, rfl, rfl⟩
      refine ⟨fun hr ↦ hr.tail hstep, fun hr ↦ ?_⟩
      rcases Relation.ReflTransGen.cases_tail hr with h | ⟨u, hu, hstep'⟩
      · exact absurd hcol (hc₂ e he (Sum.inr.inj h))
      · rwa [hStep_left_uniq hstep' hstep] at hu
    let swapColor (c : Fin p) : Fin p := if c = c₁ then c₂ else if c = c₂ then c₁ else c
    have hswap_invol : Function.Involutive swapColor := by
      intro c
      dsimp only [swapColor]
      by_cases h1 : c = c₁
      · rw [ite_eq_left h1]
        by_cases h21 : c₂ = c₁
        · rw [ite_eq_left h21, h1, h21]
        · rw [ite_eq_right h21, ite_eq_left rfl, h1]
      · rw [ite_eq_right h1]
        by_cases h2 : c = c₂
        · rw [ite_eq_left h2, ite_eq_left rfl, h2]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
    have hswap_inj : Function.Injective swapColor := hswap_invol.injective
    let col' (e : E) : Fin p := if Reach (.inl (f e)) then swapColor (col e) else col e
    have hcol'_eq_right : ∀ e ∈ S,
        col' e = if Reach (.inr (g e)) then swapColor (col e) else col e := by
      intro e he
      dsimp only [col']
      by_cases h1 : col e = c₁
      · simp only [hreach_iff_c₁ e he h1]
      · by_cases h2 : col e = c₂
        · simp only [hreach_iff_c₂ e he h2]
        · have hfix : swapColor (col e) = col e := by
            dsimp only [swapColor]
            rw [ite_eq_right h1, ite_eq_right h2]
          rw [hfix, ite_self, ite_self]
    have hcol'_f : ∀ e₁ ∈ S, ∀ e₂ ∈ S, f e₁ = f e₂ → col' e₁ = col' e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hfeq hceq
      dsimp only [col'] at hceq
      rw [hfeq] at hceq
      by_cases hr : Reach (.inl (f e₂))
      · simp only [hr, ↓reduceIte] at hceq
        exact hcol_f e₁ he₁ e₂ he₂ hfeq (hswap_inj hceq)
      · simp only [hr, ↓reduceIte] at hceq
        exact hcol_f e₁ he₁ e₂ he₂ hfeq hceq
    have hcol'_g : ∀ e₁ ∈ S, ∀ e₂ ∈ S, g e₁ = g e₂ → col' e₁ = col' e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hgeq hceq
      rw [hcol'_eq_right e₁ he₁, hcol'_eq_right e₂ he₂, hgeq] at hceq
      by_cases hr : Reach (.inr (g e₂))
      · simp only [hr, ↓reduceIte] at hceq
        exact hcol_g e₁ he₁ e₂ he₂ hgeq (hswap_inj hceq)
      · simp only [hr, ↓reduceIte] at hceq
        exact hcol_g e₁ he₁ e₂ he₂ hgeq hceq
    have hcol'_free_f : ∀ e ∈ S, f e = f e₀ → col' e ≠ c₁ := by
      intro e he hfe
      dsimp only [col']
      rw [hfe, ite_eq_right hnot_reach_x₀]
      exact hc₁ e he hfe
    have hcol'_free_g : ∀ e ∈ S, g e = g e₀ → col' e ≠ c₁ := by
      intro e he hge
      rw [hcol'_eq_right e he, hge, ite_eq_left Relation.ReflTransGen.refl]
      dsimp only [swapColor]
      by_cases h1 : col e = c₁
      · rw [ite_eq_left h1]
        intro h21
        exact hc₂ e he hge (h1.trans h21.symm)
      · rw [ite_eq_right h1, ite_eq_right (hc₂ e he hge)]
        exact h1
    refine ⟨Function.update col' e₀ c₁, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hfeq hceq
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · exfalso
        have hne : e₂ ≠ e₁ := fun h ↦ he₀ (h ▸ he₂')
        rw [Function.update_self, Function.update_of_ne hne] at hceq
        exact hcol'_free_f e₂ he₂' hfeq.symm hceq.symm
      · exfalso
        have hne : e₁ ≠ e₂ := fun h ↦ he₀ (h ▸ he₁')
        rw [Function.update_self, Function.update_of_ne hne] at hceq
        exact hcol'_free_f e₁ he₁' hfeq hceq
      · have hne₁ : e₁ ≠ e₀ := fun h ↦ he₀ (h ▸ he₁')
        have hne₂ : e₂ ≠ e₀ := fun h ↦ he₀ (h ▸ he₂')
        rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hceq
        exact hcol'_f e₁ he₁' e₂ he₂' hfeq hceq
    · intro e₁ he₁ e₂ he₂ hgeq hceq
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · exfalso
        have hne : e₂ ≠ e₁ := fun h ↦ he₀ (h ▸ he₂')
        rw [Function.update_self, Function.update_of_ne hne] at hceq
        exact hcol'_free_g e₂ he₂' hgeq.symm hceq.symm
      · exfalso
        have hne : e₁ ≠ e₂ := fun h ↦ he₀ (h ▸ he₁')
        rw [Function.update_self, Function.update_of_ne hne] at hceq
        exact hcol'_free_g e₁ he₁' hgeq hceq
      · have hne₁ : e₁ ≠ e₀ := fun h ↦ he₀ (h ▸ he₁')
        have hne₂ : e₂ ≠ e₀ := fun h ↦ he₀ (h ▸ he₂')
        rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hceq
        exact hcol'_g e₁ he₁' e₂ he₂' hgeq hceq

private lemma exists_bipartite_edge_coloring {E X Y : Type*} [Fintype E]
    [DecidableEq X] [DecidableEq Y] {p : ℕ} (hp : 0 < p)
    (f : E → X) (g : E → Y)
    (hf : ∀ x : X, (Finset.univ.filter fun e : E ↦ f e = x).card ≤ p)
    (hg : ∀ y : Y, (Finset.univ.filter fun e : E ↦ g e = y).card ≤ p) :
    ∃ col : E → Fin p,
      (∀ e₁ e₂ : E, f e₁ = f e₂ → col e₁ = col e₂ → e₁ = e₂) ∧
      (∀ e₁ e₂ : E, g e₁ = g e₂ → col e₁ = col e₂ → e₁ = e₂) := by
  obtain ⟨col, hcol_f, hcol_g⟩ :=
    exists_bipartite_edge_coloring_finset hp Finset.univ f g hf hg
  exact ⟨col, fun e₁ e₂ ↦ hcol_f e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _),
    fun e₁ e₂ ↦ hcol_g e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _)⟩

private lemma isApproxDiv_fiber_filter {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    {f : ι → γ} {p d : ℕ} (hp : 0 < p)
    (idx : ∀ y : γ, {x : ι // f x = y} ≃ Fin (Fintype.card {x : ι // f x = y}))
    (bkt : ι → γ × ℕ)
    (hbkt : ∀ (x : ι) (y : γ) (h : f x = y), bkt x = (y, (idx y ⟨x, h⟩).val / p))
    (col : ι → Fin p) (y : γ)
    (hcard : (Finset.univ.filter fun x : ι ↦ f x = y).card = d)
    (hinj : ∀ k x₁ x₂, bkt x₁ = (y, k) → bkt x₂ = (y, k) → col x₁ = col x₂ → x₁ = x₂)
    (i : Fin p) :
    PaperLib.Nat.IsApproxDiv (Finset.univ.filter fun x : ι ↦ f x = y ∧ col x = i).card d p := by
  let S : Finset ι := Finset.univ.filter fun x : ι ↦ f x = y
  have hS_filter : (Finset.univ.filter fun x : ι ↦ f x = y ∧ col x = i) =
      S.filter fun x ↦ col x = i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
  have hcard_T : Fintype.card {x : ι // f x = y} = d := by
    rw [← hcard, Fintype.card_subtype]
  have hfilter_eq (k : ℕ) :
      (S.filter fun x ↦ (bkt x).2 = k).card =
        (Finset.univ.filter fun t : {x : ι // f x = y} ↦ (idx y t).val / p = k).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp
      (Finset.mem_filter.mp hx).1).2⟩) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun t ht ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      have hfx : f x = y := (Finset.mem_filter.mp hx.1).2
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [hbkt x y hfx] using hx.2
    · rw [Finset.mem_filter] at ht
      refine ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.property⟩,
          ?_⟩, rfl⟩
      simpa only [hbkt t.val y t.property] using ht.2
  rw [hS_filter]
  refine isApproxDiv_filter_eq_of_buckets hp S (fun x ↦ (bkt x).2) col hcard
    (fun x hx ↦ ?_) (fun k hk ↦ ?_) (fun k x₁ x₂ h₁ h₂ hb₁ hb₂ hc ↦ ?_) i
  · have hfx : f x = y := (Finset.mem_filter.mp hx).2
    rw [hbkt x y hfx]
    have hlt : (idx y ⟨x, hfx⟩).val < d := hcard_T ▸ (idx y ⟨x, hfx⟩).isLt
    exact _root_.Nat.div_le_div_right hlt.le
  · rw [hfilter_eq k]
    have hk' : k < Fintype.card {x : ι // f x = y} / p := hcard_T ▸ hk
    exact card_filter_div_eq_of_lt (idx y) hp hk'
  · have hfx₁ : f x₁ = y := (Finset.mem_filter.mp h₁).2
    have hfx₂ : f x₂ = y := (Finset.mem_filter.mp h₂).2
    have hbkt₁ : bkt x₁ = (y, k) := by rw [hbkt x₁ y hfx₁]; exact Prod.ext rfl (by
      have := hb₁; rwa [hbkt x₁ y hfx₁] at this)
    have hbkt₂ : bkt x₂ = (y, k) := by rw [hbkt x₂ y hfx₂]; exact Prod.ext rfl (by
      have := hb₂; rwa [hbkt x₂ y hfx₂] at this)
    exact hinj k x₁ x₂ hbkt₁ hbkt₂ hc

/-- **One-Vertex Equitable Detachment Theorem**: given a finite loopless multigraph `G`, an edge
coloring `c : E(G) → κ` with finitely many colors, an actual vertex `a : V(G)`, and `p > 0`,
there exists a loopless multigraph `F` on `{v : V(G) // v ≠ a} ⊕ Fin p` with `V(F) = Set.univ`,
`E(F) = E(G)`, and matching coloring `c' : E(F) → κ` splitting `a` into `p` vertices such that:
1. Amalgamation along `Sum.elim (fun u ↦ u.1.1) (fun _ ↦ a.1)` recovers every incidence of `G`:
   every link `F.IsLink e x y` maps to `G.IsLink e (proj x) (proj y)`.
2. For every copy `i : Fin p` and color `ℓ : κ`, `(colorSubgraph F c' ℓ).degree (.inr i)`
   equitably divides `(colorSubgraph G c ℓ).degree a.1` by `p`.
3. For every copy `i : Fin p` and vertex `u ≠ a`, `F.edgeMultiplicity (.inr i) (.inl u)` equitably
   divides `G.edgeMultiplicity a.1 u.1.1` by `p`.
4. Every edge multiplicity between vertices `u, w ≠ a` and every color-degree at `u ≠ a` is
   preserved, and every color class preserves its total edge count. -/
theorem exists_oneVertex_detachment {α β κ : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] [Finite κ]
    (c : E(G) → κ) (a : V(G)) {p : ℕ} (hp : 0 < p) :
    ∃ (F : Graph ({v : V(G) // v ≠ a} ⊕ Fin p) β) (c' : E(F) → κ),
      F.Loopless ∧
      V(F) = Set.univ ∧
      E(F) = E(G) ∧
      (∀ e x y, F.IsLink e x y →
        G.IsLink e (Sum.elim (fun u ↦ u.val.val) (fun _ ↦ a.val) x)
          (Sum.elim (fun u ↦ u.val.val) (fun _ ↦ a.val) y)) ∧
      (∀ (e : β) (heF : e ∈ E(F)) (heG : e ∈ E(G)), c' ⟨e, heF⟩ = c ⟨e, heG⟩) ∧
      (∀ (i : Fin p) (ℓ : κ),
        PaperLib.Nat.IsApproxDiv ((colorSubgraph F c' ℓ).degree (.inr i))
          ((colorSubgraph G c ℓ).degree a.val) p) ∧
      (∀ (i : Fin p) (u : {v : V(G) // v ≠ a}),
        PaperLib.Nat.IsApproxDiv (F.edgeMultiplicity (.inr i) (.inl u))
          (G.edgeMultiplicity a.val u.val.val) p) ∧
      (∀ u w : {v : V(G) // v ≠ a},
        F.edgeMultiplicity (.inl u) (.inl w) = G.edgeMultiplicity u.val.val w.val.val) ∧
      (∀ (u : {v : V(G) // v ≠ a}) (ℓ : κ),
        (colorSubgraph F c' ℓ).degree (.inl u) = (colorSubgraph G c ℓ).degree u.val.val) ∧
      (∀ ℓ : κ, E(colorSubgraph F c' ℓ).ncard = E(colorSubgraph G c ℓ).ncard) := by
  classical
  cases nonempty_fintype V(G)
  cases nonempty_fintype E(G)
  cases nonempty_fintype κ
  let Ea := {e : E(G) // G.Inc e.val a.val}
  let otherEnd (e : Ea) : {v : V(G) // v ≠ a} :=
    ⟨⟨e.property.other, e.property.isLink_other.right_mem⟩,
      fun h ↦ e.property.isLink_other.ne (congrArg Subtype.val h).symm⟩
  have hotherEnd_isLink : ∀ e : Ea, G.IsLink e.val.val a.val (otherEnd e).val.val :=
    fun e ↦ e.property.isLink_other
  have hotherEnd_eq_iff : ∀ (e : Ea) (u : {v : V(G) // v ≠ a}),
      otherEnd e = u ↔ G.IsLink e.val.val a.val u.val.val := by
    intro e u
    refine ⟨fun h ↦ h ▸ hotherEnd_isLink e, fun h ↦ ?_⟩
    exact Subtype.ext (Subtype.ext ((hotherEnd_isLink e).right_unique h))
  let idxColor (ℓ : κ) : {e : Ea // c e.val = ℓ} ≃ Fin (Fintype.card {e : Ea // c e.val = ℓ}) :=
    Fintype.equivFin _
  let idxNeighbor (u : {v : V(G) // v ≠ a}) :
      {e : Ea // otherEnd e = u} ≃ Fin (Fintype.card {e : Ea // otherEnd e = u}) :=
    Fintype.equivFin _
  let colorBucket (e : Ea) : κ × ℕ := (c e.val, (idxColor (c e.val) ⟨e, rfl⟩).val / p)
  let neighborBucket (e : Ea) : {v : V(G) // v ≠ a} × ℕ :=
    (otherEnd e, (idxNeighbor (otherEnd e) ⟨e, rfl⟩).val / p)
  have hcolorBucket_eq : ∀ (e : Ea) (ℓ : κ) (h : c e.val = ℓ),
      colorBucket e = (ℓ, (idxColor ℓ ⟨e, h⟩).val / p) := by
    intro e ℓ h; dsimp only [colorBucket]; subst h; rfl
  have hneighborBucket_eq : ∀ (e : Ea) (u : {v : V(G) // v ≠ a}) (h : otherEnd e = u),
      neighborBucket e = (u, (idxNeighbor u ⟨e, h⟩).val / p) := by
    intro e u h; dsimp only [neighborBucket]; subst h; rfl
  obtain ⟨assign, hassign_color_inj', hassign_neighbor_inj'⟩ :=
    exists_bipartite_edge_coloring hp colorBucket neighborBucket
      (card_filter_fiberBucket_le hp idxColor colorBucket hcolorBucket_eq)
      (card_filter_fiberBucket_le hp idxNeighbor neighborBucket hneighborBucket_eq)
  have hassign_color_inj : ∀ ℓ k e₁ e₂,
      colorBucket e₁ = (ℓ, k) → colorBucket e₂ = (ℓ, k) → assign e₁ = assign e₂ → e₁ = e₂ :=
    fun _ _ _ _ h₁ h₂ hc ↦ hassign_color_inj' _ _ (h₁.trans h₂.symm) hc
  have hassign_neighbor_inj : ∀ u k e₁ e₂,
      neighborBucket e₁ = (u, k) → neighborBucket e₂ = (u, k) →
        assign e₁ = assign e₂ → e₁ = e₂ :=
    fun _ _ _ _ h₁ h₂ hc ↦ hassign_neighbor_inj' _ _ (h₁.trans h₂.symm) hc
  let F : Graph ({v : V(G) // v ≠ a} ⊕ Fin p) β :=
    { vertexSet := Set.univ
      edgeSet := E(G)
      IsLink := fun e x y ↦
        (∃ u w : {v : V(G) // v ≠ a}, G.IsLink e u.val.val w.val.val ∧ x = .inl u ∧ y = .inl w) ∨
        (∃ ea : Ea, ea.val.val = e ∧
          ((x = .inr (assign ea) ∧ y = .inl (otherEnd ea)) ∨
           (x = .inl (otherEnd ea) ∧ y = .inr (assign ea))))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by
        rcases h with ⟨u, w, huw, rfl, rfl⟩ | ⟨ea, rfl, hxy⟩
        · exact Or.inl ⟨w, u, huw.symm, rfl, rfl⟩
        · exact Or.inr ⟨ea, rfl, hxy.symm.imp And.symm And.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun e x y x' y' h₁ h₂ ↦ by
        rcases h₁ with ⟨u, w, huw, rfl, rfl⟩ | ⟨ea, hea, hxy⟩ <;>
          rcases h₂ with ⟨u', w', huw', hx', hy'⟩ | ⟨ea', hea', hxy'⟩
        · rcases huw.left_eq_or_eq huw' with hu | hu
          · exact Or.inl (hx'.trans (congrArg Sum.inl (Subtype.ext (Subtype.ext hu.symm)))).symm
          · exact Or.inr (hy'.trans (congrArg Sum.inl (Subtype.ext (Subtype.ext hu.symm)))).symm
        · exfalso
          rcases ea'.property.eq_or_eq_of_isLink (hea' ▸ huw) with ha | ha
          · exact u.property (Subtype.ext ha.symm)
          · exact w.property (Subtype.ext ha.symm)
        · exfalso
          rcases ea.property.eq_or_eq_of_isLink (hea ▸ huw') with ha | ha
          · exact u'.property (Subtype.ext ha.symm)
          · exact w'.property (Subtype.ext ha.symm)
        · have hea_eq : ea = ea' := Subtype.ext (Subtype.ext (hea.trans hea'.symm))
          subst hea_eq
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
      edge_mem_iff_exists_isLink := fun e ↦ by
        constructor
        · intro he
          by_cases hinc : G.Inc e a.val
          · let ea : Ea := ⟨⟨e, he⟩, hinc⟩
            exact ⟨.inr (assign ea), .inl (otherEnd ea),
              Or.inr ⟨ea, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
          · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
            have hxa : (⟨x, hxy.left_mem⟩ : V(G)) ≠ a :=
              fun h ↦ hinc (Subtype.ext_iff.mp h ▸ hxy.inc_left)
            have hya : (⟨y, hxy.right_mem⟩ : V(G)) ≠ a :=
              fun h ↦ hinc (Subtype.ext_iff.mp h ▸ hxy.inc_right)
            exact ⟨.inl ⟨⟨x, hxy.left_mem⟩, hxa⟩, .inl ⟨⟨y, hxy.right_mem⟩, hya⟩,
              Or.inl ⟨_, _, hxy, rfl, rfl⟩⟩
        · rintro ⟨x, y, ⟨u, w, huw, -⟩ | ⟨ea, rfl, -⟩⟩
          · exact huw.edge_mem
          · exact ea.val.property
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  let c' : E(F) → κ := fun e ↦ c ⟨e.val, e.property⟩
  have hF_loop : F.Loopless :=
    ⟨fun e x h ↦ by
      rcases h with ⟨u, w, huw, hx1, hx2⟩ | ⟨ea, _, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩
      · have huw_eq : u = w := Sum.inl_injective (hx1.symm.trans hx2)
        exact G.not_isLoopAt e u.val.val (huw_eq ▸ huw)
      · exact Sum.inr_ne_inl (hx1.symm.trans hx2)
      · exact Sum.inl_ne_inr (hx1.symm.trans hx2)⟩
  have hF_isLink_inl_inl : ∀ e (u w : {v : V(G) // v ≠ a}),
      F.IsLink e (.inl u) (.inl w) ↔ G.IsLink e u.val.val w.val.val := by
    intro e u w
    constructor
    · rintro (⟨u', w', huw', hx, hy⟩ | ⟨_, _, ⟨hx, _⟩ | ⟨_, hy⟩⟩)
      · cases Sum.inl.inj hx; cases Sum.inl.inj hy; exact huw'
      · exact absurd hx Sum.inl_ne_inr
      · exact absurd hy Sum.inl_ne_inr
    · intro h; exact Or.inl ⟨u, w, h, rfl, rfl⟩
  have hF_isLink_inr_inl : ∀ e (i : Fin p) (u : {v : V(G) // v ≠ a}),
      F.IsLink e (.inr i) (.inl u) ↔
          ∃ ea : Ea, ea.val.val = e ∧ assign ea = i ∧ otherEnd ea = u := by
    intro e i u
    constructor
    · rintro (⟨_, _, _, hx, -⟩ | ⟨ea, rfl, ⟨hx, hy⟩ | ⟨hx, -⟩⟩)
      · exact absurd hx Sum.inr_ne_inl
      · exact ⟨ea, rfl, (Sum.inr.inj hx).symm, (Sum.inl.inj hy).symm⟩
      · exact absurd hx Sum.inr_ne_inl
    · rintro ⟨ea, rfl, rfl, rfl⟩; exact Or.inr ⟨ea, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hF_inc_inr : ∀ e (i : Fin p), F.Inc e (.inr i) ↔
      ∃ ea : Ea, ea.val.val = e ∧ assign ea = i := by
    intro e i
    constructor
    · rintro ⟨y, ⟨_, _, _, hx, -⟩ | ⟨ea, rfl, ⟨hx, -⟩ | ⟨hx, -⟩⟩⟩
      · exact absurd hx Sum.inr_ne_inl
      · exact ⟨ea, rfl, (Sum.inr.inj hx).symm⟩
      · exact absurd hx Sum.inr_ne_inl
    · rintro ⟨ea, rfl, rfl⟩; exact ⟨.inl (otherEnd ea), Or.inr ⟨ea, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hF_inc_inl : ∀ e (u : {v : V(G) // v ≠ a}), F.Inc e (.inl u) ↔ G.Inc e u.val.val := by
    intro e u
    constructor
    · rintro ⟨y, ⟨u', w', huw', hx, -⟩ | ⟨ea, rfl, ⟨hx, -⟩ | ⟨hx, -⟩⟩⟩
      · cases Sum.inl.inj hx; exact huw'.inc_left
      · exact absurd hx Sum.inl_ne_inr
      · cases Sum.inl.inj hx; exact (hotherEnd_isLink ea).inc_right
    · rintro ⟨y, hy⟩
      by_cases hya : y = a.val
      · subst hya
        let ea : Ea := ⟨⟨e, hy.edge_mem⟩, hy.symm.inc_left⟩
        have hother : otherEnd ea = u := (hotherEnd_eq_iff ea u).mpr hy.symm
        exact ⟨.inr (assign ea), Or.inr ⟨ea, rfl, Or.inr ⟨congrArg Sum.inl hother.symm, rfl⟩⟩⟩
      · let w : {v : V(G) // v ≠ a} := ⟨⟨y, hy.right_mem⟩, fun h ↦ hya (congrArg Subtype.val h)⟩
        exact ⟨.inl w, Or.inl ⟨u, w, hy, rfl, rfl⟩⟩
  have hfinEF : Finite E(F) := ‹Finite E(G)›
  refine ⟨F, c', hF_loop, rfl, rfl, ?_, fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e x y h
    rcases h with ⟨u, w, huw, rfl, rfl⟩ | ⟨ea, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact huw
    · exact hotherEnd_isLink ea
    · exact (hotherEnd_isLink ea).symm
  · intro i ℓ
    have hGloop : (colorSubgraph G c ℓ).Loopless := colorSubgraph_loopless G c ℓ
    have hFloop : (colorSubgraph F c' ℓ).Loopless := colorSubgraph_loopless F c' ℓ
    have hfinG : Finite E(colorSubgraph G c ℓ) :=
      Set.finite_coe_iff.mpr (finite_edgeSet_colorSubgraph G c ℓ)
    have hfinF : Finite E(colorSubgraph F c' ℓ) :=
      Set.finite_coe_iff.mpr (finite_edgeSet_colorSubgraph F c' ℓ)
    have hS_card : (Finset.univ.filter fun ea : Ea ↦ c ea.val = ℓ).card =
        (colorSubgraph G c ℓ).degree a.val := by
      rw [(colorSubgraph G c ℓ).degree_eq_incidenceCount, incidenceCount_def]
      have hfin := (colorSubgraph G c ℓ).finite_incidenceSet a.val
      rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun ea _ ↦ ea.val.val) (fun ea hea ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun e he ↦ ?_)
      · rw [Finset.mem_filter] at hea
        rw [hfin.mem_toFinset, mem_incidenceSet, colorSubgraph_inc_iff]
        exact ⟨ea.property, hea.2⟩
      · rw [hfin.mem_toFinset, mem_incidenceSet, colorSubgraph_inc_iff] at he
        obtain ⟨hinc, hc⟩ := he
        exact ⟨⟨⟨e, hinc.edge_mem⟩, hinc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    have hdeg_split : (colorSubgraph F c' ℓ).degree (.inr i) =
        (Finset.univ.filter fun ea : Ea ↦ c ea.val = ℓ ∧ assign ea = i).card := by
      rw [(colorSubgraph F c' ℓ).degree_eq_incidenceCount, incidenceCount_def]
      have hfin := (colorSubgraph F c' ℓ).finite_incidenceSet (.inr i)
      rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
      refine (Finset.card_bij (fun ea _ ↦ ea.val.val) (fun ea hea ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun e he ↦ ?_)).symm
      · rw [Finset.mem_filter] at hea
        rw [hfin.mem_toFinset, mem_incidenceSet, colorSubgraph_inc_iff]
        exact ⟨(hF_inc_inr ea.val.val i).mpr ⟨ea, rfl, hea.2.2⟩, hea.2.1⟩
      · rw [hfin.mem_toFinset, mem_incidenceSet, colorSubgraph_inc_iff] at he
        obtain ⟨hinc, hc⟩ := he
        obtain ⟨ea, rfl, hassign⟩ := (hF_inc_inr e i).mp hinc
        exact ⟨ea, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hassign⟩, rfl⟩
    rw [hdeg_split]
    exact isApproxDiv_fiber_filter hp idxColor colorBucket hcolorBucket_eq assign ℓ hS_card
      (fun k ea₁ ea₂ h₁ h₂ hc ↦ hassign_color_inj ℓ k ea₁ ea₂ h₁ h₂ hc) i
  · intro i u
    have hS_card : (Finset.univ.filter fun ea : Ea ↦ otherEnd ea = u).card =
        G.edgeMultiplicity a.val u.val.val := by
      rw [edgeMultiplicity_def]
      have hfin : (G.linkEdgeSet a.val u.val.val).Finite :=
        finite_linkEdgeSet (Set.finite_coe_iff.mp inferInstance) a.val u.val.val
      rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun ea _ ↦ ea.val.val) (fun ea hea ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun e he ↦ ?_)
      · rw [Finset.mem_filter] at hea
        rw [hfin.mem_toFinset, mem_linkEdgeSet_iff]
        exact (hotherEnd_eq_iff ea u).mp hea.2
      · rw [hfin.mem_toFinset, mem_linkEdgeSet_iff] at he
        exact ⟨⟨⟨e, he.edge_mem⟩, he.inc_left⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hotherEnd_eq_iff _ u).mpr he⟩, rfl⟩
    have hmult_split : F.edgeMultiplicity (.inr i) (.inl u) =
        (Finset.univ.filter fun ea : Ea ↦ otherEnd ea = u ∧ assign ea = i).card := by
      rw [edgeMultiplicity_def]
      have hfin : (F.linkEdgeSet (.inr i) (.inl u)).Finite :=
        finite_linkEdgeSet (Set.finite_coe_iff.mp hfinEF) (.inr i) (.inl u)
      rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
      refine (Finset.card_bij (fun ea _ ↦ ea.val.val) (fun ea hea ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun e he ↦ ?_)).symm
      · rw [Finset.mem_filter] at hea
        rw [hfin.mem_toFinset, mem_linkEdgeSet_iff]
        exact (hF_isLink_inr_inl ea.val.val i u).mpr ⟨ea, rfl, hea.2.2, hea.2.1⟩
      · rw [hfin.mem_toFinset, mem_linkEdgeSet_iff] at he
        obtain ⟨ea, rfl, hassign, hother⟩ := (hF_isLink_inr_inl e i u).mp he
        exact ⟨ea, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother, hassign⟩, rfl⟩
    rw [hmult_split]
    exact isApproxDiv_fiber_filter hp idxNeighbor neighborBucket hneighborBucket_eq assign u
      hS_card (fun k ea₁ ea₂ h₁ h₂ hc ↦ hassign_neighbor_inj u k ea₁ ea₂ h₁ h₂ hc) i
  · intro u w
    rw [edgeMultiplicity_def, edgeMultiplicity_def]
    congr 1
    ext e
    simp only [mem_linkEdgeSet_iff, hF_isLink_inl_inl]
  · intro u ℓ
    have hGloop : (colorSubgraph G c ℓ).Loopless := colorSubgraph_loopless G c ℓ
    have hFloop : (colorSubgraph F c' ℓ).Loopless := colorSubgraph_loopless F c' ℓ
    rw [(colorSubgraph F c' ℓ).degree_eq_incidenceCount, incidenceCount_def,
      (colorSubgraph G c ℓ).degree_eq_incidenceCount, incidenceCount_def]
    congr 1
    ext e
    simp only [mem_incidenceSet, colorSubgraph_inc_iff, hF_inc_inl]
    rfl
  · intro ℓ
    rfl

end OneVertexDetachment

/-! ### 4. Concrete Non-Vacuity Examples on `Fin 2` -/

section Examples

/- Positive and negative sanity checks for `PaperLib.Nat.IsApproxDiv` on concrete parameters. -/
example :
    PaperLib.Nat.IsApproxDiv 1 3 2 ∧ PaperLib.Nat.IsApproxDiv 2 3 2 ∧
      ¬ PaperLib.Nat.IsApproxDiv 0 3 2 ∧ ¬ PaperLib.Nat.IsApproxDiv 3 3 2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_⟩ <;> simp

/- Concrete non-vacuity example on `Fin 2`: detaching vertex `0` of the `2`-vertex multigraph
with `3` parallel edges (`2` of color `0`, `1` of color `1`) into `2` vertices splits color-`0`
degree `2` into `(1, 1)`, color-`1` degree `1` into `≤ 1`, and edge multiplicity `3` into
`{1, 2}` while preserving degrees at vertex `1` and color-class edge counts. -/
example :
    let G := banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
    let c : E(G) → Fin 2 := fun e ↦ if e.val = 2 then 1 else 0
    let a : V(G) := ⟨0, by simp [G]⟩
    ∃ (F : Graph ({v : V(G) // v ≠ a} ⊕ Fin 2) (Fin 3)) (c' : E(F) → Fin 2),
      F.Loopless ∧
      (∀ (e : Fin 3) (heF : e ∈ E(F)) (heG : e ∈ E(G)), c' ⟨e, heF⟩ = c ⟨e, heG⟩) ∧
      (∀ i : Fin 2, (colorSubgraph F c' 0).degree (.inr i) = 1) ∧
      (∀ i : Fin 2, (colorSubgraph F c' 1).degree (.inr i) ≤ 1) ∧
      (∀ (i : Fin 2) (u : {v : V(G) // v ≠ a}),
        1 ≤ F.edgeMultiplicity (.inr i) (.inl u) ∧ F.edgeMultiplicity (.inr i) (.inl u) ≤ 2) ∧
      (∀ u : {v : V(G) // v ≠ a},
        (colorSubgraph F c' 0).degree (.inl u) = 2 ∧
        (colorSubgraph F c' 1).degree (.inl u) = 1) ∧
      E(colorSubgraph F c' 0).ncard = 2 ∧
      E(colorSubgraph F c' 1).ncard = 1 := by
  classical
  dsimp only
  let G := banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
  let c : E(G) → Fin 2 := fun e ↦ if e.val = 2 then 1 else 0
  let a : V(G) := ⟨0, by simp [G]⟩
  have hGloop : G.Loopless :=
    ⟨fun e x hx ↦ by
      simp only [G, banana_isLoopAt] at hx
      exact absurd hx.2.2 (by decide)⟩
  obtain ⟨F, c', hF_loop, _, _, _, hc', hF_deg_split, hF_mult_split, _, hF_deg_other, hF_edges⟩ :=
    exists_oneVertex_detachment G c a (p := 2) (by decide)
  have hmult01 : G.edgeMultiplicity 0 1 = 3 := by
    rw [edgeMultiplicity_def]
    have hlink : G.linkEdgeSet 0 1 = Set.univ := by
      ext e
      simp [G]
    rw [hlink]
    simp
  have hdeg0 : ∀ v : Fin 2, (colorSubgraph G c 0).degree v = 2 := by
    intro v
    have hloop0 : (colorSubgraph G c 0).Loopless := colorSubgraph_loopless G c 0
    rw [(colorSubgraph G c 0).degree_eq_incidenceCount, incidenceCount_def]
    have hinc : (colorSubgraph G c 0).incidenceSet v = ({0, 1} : Finset (Fin 3)) := by
      ext e
      simp only [mem_incidenceSet, colorSubgraph_inc_iff, G, banana_inc, mem_univ, true_and,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, c]
      fin_cases v <;> fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have hdeg1 : ∀ v : Fin 2, (colorSubgraph G c 1).degree v = 1 := by
    intro v
    have hloop1 : (colorSubgraph G c 1).Loopless := colorSubgraph_loopless G c 1
    rw [(colorSubgraph G c 1).degree_eq_incidenceCount, incidenceCount_def]
    have hinc : (colorSubgraph G c 1).incidenceSet v = ({2} : Finset (Fin 3)) := by
      ext e
      simp only [mem_incidenceSet, colorSubgraph_inc_iff, G, banana_inc, mem_univ, true_and,
        Finset.mem_coe, Finset.mem_singleton, c]
      fin_cases v <;> fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have he0 : E(colorSubgraph G c 0).ncard = 2 := by
    have hset : E(colorSubgraph G c 0) = ({0, 1} : Finset (Fin 3)) := by
      ext e
      simp only [mem_edgeSet_colorSubgraph_iff, G, edgeSet_banana, mem_univ, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton, c]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have he1 : E(colorSubgraph G c 1).ncard = 1 := by
    have hset : E(colorSubgraph G c 1) = ({2} : Finset (Fin 3)) := by
      ext e
      simp only [mem_edgeSet_colorSubgraph_iff, G, edgeSet_banana, mem_univ, Finset.mem_coe,
        Finset.mem_singleton, c]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  refine ⟨F, c', hF_loop, hc', fun i ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · have h := hF_deg_split i 0
    rw [hdeg0 a.val, PaperLib.Nat.isApproxDiv_iff] at h
    omega
  · have h := hF_deg_split i 1
    rw [hdeg1 a.val] at h
    exact PaperLib.Nat.isApproxDiv_le_one_of_le (by decide) (by decide) h
  · have h := hF_mult_split i u
    have hu1 : u.val.val = 1 := by
      have hval : u.val.val.val = 0 ∨ u.val.val.val = 1 := by omega
      rcases hval with hu0 | hu1
      · exfalso; exact u.property (Subtype.ext (Fin.ext hu0))
      · exact Fin.ext hu1
    rw [hu1, hmult01, PaperLib.Nat.isApproxDiv_iff] at h
    omega
  · exact ⟨(hF_deg_other u 0).trans (hdeg0 u.val.val), (hF_deg_other u 1).trans (hdeg1 u.val.val)⟩
  · exact (hF_edges 0).trans he0
  · exact (hF_edges 1).trans he1

end Examples

end PaperLib.Graph
