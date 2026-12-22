module

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Basic

/-!
# Planar Point–Box Incidence Graphs and 3D Box Realization

Planar point–box incidence graphs (`PaperLib.SimpleGraph.pointBoxIncidenceGraph`,
`PaperLib.SimpleGraph.IsPointBoxIncidenceGraph`, `PaperLib.SimpleGraph.pointBoxIncidenceClass`),
bipartiteness, triangle-freeness, hereditary closure, lifting of finite planar point–box incidence
graphs to 3-dimensional axis-parallel box intersection graphs, and concrete 2D vs. 1D separations
on `cycleGraph 4` under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.pointBoxIncidenceGraph`,
  `PaperLib.SimpleGraph.isBipartiteWith_pointBoxIncidenceGraph`,
  `PaperLib.SimpleGraph.isBipartite_pointBoxIncidenceGraph`,
  `PaperLib.SimpleGraph.IsPointBoxIncidenceGraph`,
  `PaperLib.SimpleGraph.isPointBoxIncidenceGraph_pointBoxIncidenceGraph`,
  `PaperLib.SimpleGraph.IsPointBoxIncidenceGraph.isBipartite`,
  `PaperLib.SimpleGraph.IsPointBoxIncidenceGraph.cliqueFree_three`,
  `PaperLib.SimpleGraph.IsPointBoxIncidenceGraph.of_embedding`,
  `PaperLib.SimpleGraph.IsPointBoxIncidenceGraph.induce`,
  `PaperLib.SimpleGraph.Iso.isPointBoxIncidenceGraph_iff`,
  `PaperLib.SimpleGraph.pointBoxIncidenceClass`,
  `PaperLib.SimpleGraph.isHereditaryGraphClass_pointBoxIncidenceClass`,
  `PaperLib.SimpleGraph.IsPointBoxIncidenceGraph.isBoxIntersectionGraph_three`,
  `PaperLib.SimpleGraph.isUnitBoxIntersectionGraph_two_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isClosedIntervalGraph_cycleGraph_four`.

## References

* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
* C. Thomassen, *Interval representations of planar graphs*, Journal of Combinatorial Theory,
  Series B (1986), doi:10.1016/0095-8956(86)90061-4.
* L. S. Chandran, M. C. Francis, and N. Sivadasan, *Boxicity and maximum degree*, Journal of
  Combinatorial Theory, Series B (2007), doi:10.1016/j.jctb.2007.08.002.
* Clément Dallard, Vadim Lozin, Martin Milanič, Kenny Štorgel, Viktor Zamaraev, *Functionality
  of box intersection graphs*, arXiv:2301.09493 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanSpace

private lemma exists_pos_le_sub_of_lt (S : Finset ℝ) :
    ∃ g > 0, ∀ a ∈ S, ∀ b ∈ S, b < a → g ≤ a - b := by
  classical
  let gaps : Finset ℝ := ((S ×ˢ S).image fun ab ↦ ab.1 - ab.2).filter (0 < ·)
  by_cases hne : gaps.Nonempty
  · refine ⟨gaps.min' hne, (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2,
      fun a ha b hb hlt ↦ Finset.min'_le gaps _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hlt⟩)⟩
  · refine ⟨1, zero_lt_one, fun a ha b hb hlt ↦ absurd ⟨a - b, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hlt⟩⟩ hne⟩

private lemma injective_perturb_fin {α : Type*} (x : α → ℝ) {k : ℕ} (e : α ≃ Fin k)
    {g δ s : ℝ} (hδ : 0 < δ) (h_lt : (k : ℝ) * δ < g)
    (hgap : ∀ a b : α, x a < x b → g ≤ x b - x a) (hs : s = 1 ∨ s = -1) :
    Function.Injective (fun a ↦ x a + s * ((e a : ℝ) + 1) * δ) := by
  intro a b hab
  dsimp only at hab
  have ha_pos : 0 < ((e a : ℝ) + 1) * δ := mul_pos (by positivity) hδ
  have hb_pos : 0 < ((e b : ℝ) + 1) * δ := mul_pos (by positivity) hδ
  have ha_le : ((e a : ℝ) + 1) * δ ≤ (k : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (e a).isLt) hδ.le
  have hb_le : ((e b : ℝ) + 1) * δ ≤ (k : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (e b).isLt) hδ.le
  rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
  · have hgab := hgap a b hlt
    rcases hs with rfl | rfl <;> linarith
  · have hcast : (e a : ℝ) = (e b : ℝ) := by
      rcases hs with rfl | rfl
      · have hmul : (((e a : ℝ) + 1) - ((e b : ℝ) + 1)) * δ = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0 <;> linarith
      · have hmul : (((e b : ℝ) + 1) - ((e a : ℝ) + 1)) * δ = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0 <;> linarith
    exact e.injective (Fin.ext (Nat.cast_injective hcast))
  · have hgba := hgap b a hgt
    rcases hs with rfl | rfl <;> linarith

/-- The **point–box incidence graph** on `P ⊕ B` associated to points
`pt : P → EuclideanSpace ℝ (Fin 2)` and planar boxes `bx : B → PaperLib.EuclideanSpace.AxisBox 2`,
where `Sum.inl p` and `Sum.inr b` are adjacent if and only if `pt p ∈ (bx b).toSet`. -/
def pointBoxIncidenceGraph {P B : Type*} (pt : P → _root_.EuclideanSpace ℝ (Fin 2))
    (bx : B → AxisBox 2) : SimpleGraph (P ⊕ B) where
  Adj u v :=
    match u, v with
    | .inl p, .inr b => pt p ∈ (bx b).toSet
    | .inr b, .inl p => pt p ∈ (bx b).toSet
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

lemma pointBoxIncidenceGraph_def {P B : Type*} (pt : P → _root_.EuclideanSpace ℝ (Fin 2))
    (bx : B → AxisBox 2) :
    pointBoxIncidenceGraph pt bx =
      { Adj := fun u v ↦
          match u, v with
          | .inl p, .inr b => pt p ∈ (bx b).toSet
          | .inr b, .inl p => pt p ∈ (bx b).toSet
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
        loopless := ⟨fun u ↦ by cases u <;> exact id⟩ } := by
  ext u v
  cases u <;> cases v <;> rfl

@[simp] lemma pointBoxIncidenceGraph_adj_inl_inl {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) (p₁ p₂ : P) :
    ¬ (pointBoxIncidenceGraph pt bx).Adj (.inl p₁) (.inl p₂) := id

@[simp] lemma pointBoxIncidenceGraph_adj_inr_inr {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) (b₁ b₂ : B) :
    ¬ (pointBoxIncidenceGraph pt bx).Adj (.inr b₁) (.inr b₂) := id

@[simp, grind =] lemma pointBoxIncidenceGraph_adj_inl_inr {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) (p : P) (b : B) :
    (pointBoxIncidenceGraph pt bx).Adj (.inl p) (.inr b) ↔ pt p ∈ (bx b).toSet := Iff.rfl

@[simp, grind =] lemma pointBoxIncidenceGraph_adj_inr_inl {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) (b : B) (p : P) :
    (pointBoxIncidenceGraph pt bx).Adj (.inr b) (.inl p) ↔ pt p ∈ (bx b).toSet := Iff.rfl

/-- Canonical bipartition of `pointBoxIncidenceGraph pt bx` into `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_pointBoxIncidenceGraph {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) :
    (pointBoxIncidenceGraph pt bx).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj u v hadj := by
    cases u <;> cases v
    · exact absurd hadj id
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact absurd hadj id

/-- Every `pointBoxIncidenceGraph pt bx` is bipartite. -/
theorem isBipartite_pointBoxIncidenceGraph {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) :
    (pointBoxIncidenceGraph pt bx).IsBipartite :=
  (isBipartiteWith_pointBoxIncidenceGraph pt bx).isBipartite

/-- A simple graph `G` on `V` is a **point–box incidence graph** in $\mathbb{R}^2$ if `V` admits a
bipartition `V = P ∪ B` (`Disjoint P B`) such that `P` carries planar points, `B` carries planar
axis-parallel boxes, and cross-edges record point–box containment. -/
@[expose] def IsPointBoxIncidenceGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (P B : Set V), Disjoint P B ∧ P ∪ B = Set.univ ∧ G.IsBipartiteWith P B ∧
    ∃ (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2),
      ∀ (p : P) (b : B), G.Adj p.val b.val ↔ pt p ∈ (bx b).toSet

lemma isPointBoxIncidenceGraph_def {V : Type*} (G : SimpleGraph V) :
    IsPointBoxIncidenceGraph G ↔
      ∃ (P B : Set V), Disjoint P B ∧ P ∪ B = Set.univ ∧ G.IsBipartiteWith P B ∧
        ∃ (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2),
          ∀ (p : P) (b : B), G.Adj p.val b.val ↔ pt p ∈ (bx b).toSet := Iff.rfl

@[grind =] lemma isPointBoxIncidenceGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsPointBoxIncidenceGraph G ↔
      ∃ (P B : Set V), Disjoint P B ∧ P ∪ B = Set.univ ∧ G.IsBipartiteWith P B ∧
        ∃ (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2),
          ∀ (p : P) (b : B), G.Adj p.val b.val ↔ pt p ∈ (bx b).toSet := Iff.rfl

/-- Every `pointBoxIncidenceGraph pt bx` satisfies `IsPointBoxIncidenceGraph`. -/
theorem isPointBoxIncidenceGraph_pointBoxIncidenceGraph {P B : Type*}
    (pt : P → _root_.EuclideanSpace ℝ (Fin 2)) (bx : B → AxisBox 2) :
    IsPointBoxIncidenceGraph (pointBoxIncidenceGraph pt bx) := by
  classical
  let eP : P ≃ Set.range (Sum.inl : P → P ⊕ B) := Equiv.ofInjective Sum.inl Sum.inl_injective
  let eB : B ≃ Set.range (Sum.inr : B → P ⊕ B) := Equiv.ofInjective Sum.inr Sum.inr_injective
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, Set.isCompl_range_inl_range_inr.disjoint,
    Set.isCompl_range_inl_range_inr.sup_eq_top, isBipartiteWith_pointBoxIncidenceGraph pt bx,
    fun p ↦ pt (eP.symm p), fun b ↦ bx (eB.symm b), fun p b ↦ ?_⟩
  have hp : Sum.inl (eP.symm p) = p.val := congrArg Subtype.val (eP.apply_symm_apply p)
  have hb : Sum.inr (eB.symm b) = b.val := congrArg Subtype.val (eB.apply_symm_apply b)
  rw [← hp, ← hb, pointBoxIncidenceGraph_adj_inl_inr]

/-- Every point–box incidence graph is bipartite. -/
theorem IsPointBoxIncidenceGraph.isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : IsPointBoxIncidenceGraph G) : G.IsBipartite :=
  let ⟨_, _, _, _, hbip, _⟩ := hG
  hbip.isBipartite

/-- Every point–box incidence graph is triangle-free (`CliqueFree 3`). -/
theorem IsPointBoxIncidenceGraph.cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : IsPointBoxIncidenceGraph G) : G.CliqueFree 3 :=
  hG.isBipartite.cliqueFree (by decide)

/-- Pulling back a planar point–box incidence representation along an induced graph embedding
preserves `IsPointBoxIncidenceGraph`. -/
theorem IsPointBoxIncidenceGraph.of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsPointBoxIncidenceGraph G) (f : H ↪g G) :
    IsPointBoxIncidenceGraph H := by
  obtain ⟨P, B, hdisj, huniv, hbip, pt, bx, hadj⟩ := hG
  refine ⟨f ⁻¹' P, f ⁻¹' B, hdisj.preimage f,
    by rw [← Set.preimage_union, huniv, Set.preimage_univ],
    ⟨hdisj.preimage f, fun u v huv ↦ hbip.mem_of_adj (f.map_adj_iff.mpr huv)⟩,
    fun p ↦ pt ⟨f p.val, p.property⟩, fun b ↦ bx ⟨f b.val, b.property⟩, fun p b ↦ ?_⟩
  rw [← f.map_adj_iff, hadj ⟨f p.val, p.property⟩ ⟨f b.val, b.property⟩]

/-- Induced subgraphs of point–box incidence graphs are point–box incidence graphs. -/
theorem IsPointBoxIncidenceGraph.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsPointBoxIncidenceGraph G) (s : Set V) : IsPointBoxIncidenceGraph (G.induce s) :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphism invariance of `IsPointBoxIncidenceGraph`. -/
theorem Iso.isPointBoxIncidenceGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsPointBoxIncidenceGraph G ↔ IsPointBoxIncidenceGraph H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The graph class of planar point–box incidence graphs. -/
@[expose] def pointBoxIncidenceClass : GraphClass := fun ⦃_⦄ G ↦ IsPointBoxIncidenceGraph G

lemma pointBoxIncidenceClass_def :
    pointBoxIncidenceClass = fun ⦃_⦄ G ↦ IsPointBoxIncidenceGraph G := rfl

@[simp, grind =] lemma pointBoxIncidenceClass_apply {V : Type} (G : SimpleGraph V) :
    pointBoxIncidenceClass G ↔ IsPointBoxIncidenceGraph G := Iff.rfl

/-- The class of planar point–box incidence graphs is a hereditary graph class. -/
theorem isHereditaryGraphClass_pointBoxIncidenceClass :
    IsHereditaryGraphClass pointBoxIncidenceClass :=
  ⟨fun _ _ _ _ e hG ↦ (Iso.isPointBoxIncidenceGraph_iff e).mp hG, fun _ _ s hG ↦ hG.induce s⟩

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Every finite planar point–box incidence graph is a box intersection graph in $\mathbb{R}^3$:
perturbing the first coordinate separates all point-vertices while preserving planar point–box
incidences, after which points lift to vertical segments $\{x'_p\} \times \{y_p\} \times [0, |B|]$
and boxes lift to disjoint horizontal slabs $[l'_{b,0}, r'_{b,0}] \times [l_{b,1}, r_{b,1}]
\times \{z_b\}$. -/
theorem IsPointBoxIncidenceGraph.isBoxIntersectionGraph_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPointBoxIncidenceGraph G) : IsBoxIntersectionGraph G 3 := by
  classical
  cases nonempty_fintype V
  obtain ⟨P, B, hdisj, huniv, hbip, pt, bx, hadj⟩ := hG
  let mP : ℕ := Fintype.card P
  let mB : ℕ := Fintype.card B
  let eP : P ≃ Fin mP := Fintype.equivFin P
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let coords : Finset ℝ :=
    (Finset.univ.image fun p : P ↦ pt p 0) ∪ (Finset.univ.image fun b : B ↦ (bx b).lower 0) ∪
      (Finset.univ.image fun b : B ↦ (bx b).upper 0)
  obtain ⟨g, hg_pos, hg_le⟩ := exists_pos_le_sub_of_lt coords
  let δ : ℝ := g / (2 * (mP : ℝ) + 4)
  have hden_pos : (0 : ℝ) < 2 * (mP : ℝ) + 4 := by positivity
  have hδ_pos : 0 < δ := div_pos hg_pos hden_pos
  have h_budget : (2 * (mP : ℝ) + 2) * δ < g := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
    nlinarith [hg_pos]
  have hmP_lt : (mP : ℝ) * δ < g := by
    have _hnonneg : 0 ≤ ((mP : ℝ) + 2) * δ := mul_nonneg (by positivity) hδ_pos.le
    linarith
  have hm1_pos : 0 < ((mP : ℝ) + 1) * δ := mul_pos (by positivity) hδ_pos
  let x' : P → ℝ := fun p ↦ pt p 0 + (1 : ℝ) * ((eP p : ℝ) + 1) * δ
  let l₀' : B → ℝ := fun b ↦ (bx b).lower 0 - ((mP : ℝ) + 1) * δ
  let r₀' : B → ℝ := fun b ↦ (bx b).upper 0 + ((mP : ℝ) + 1) * δ
  have hp_pos : ∀ p : P, 0 < ((eP p : ℝ) + 1) * δ := fun p ↦ mul_pos (by positivity) hδ_pos
  have hp_le : ∀ p : P, ((eP p : ℝ) + 1) * δ ≤ (mP : ℝ) * δ := fun p ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast (eP p).isLt) hδ_pos.le
  have hpt_mem : ∀ p : P, pt p 0 ∈ coords := fun p ↦
    Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  have hlow_mem : ∀ b : B, (bx b).lower 0 ∈ coords := fun b ↦
    Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hupp_mem : ∀ b : B, (bx b).upper 0 ∈ coords := fun b ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hx'_inj : Function.Injective x' :=
    injective_perturb_fin (fun p : P ↦ pt p 0) eP hδ_pos hmP_lt
      (fun p₁ p₂ hlt ↦ hg_le _ (hpt_mem p₂) _ (hpt_mem p₁) hlt) (Or.inl rfl)
  have hcoord0_iff : ∀ (p : P) (b : B),
      (l₀' b ≤ x' p ∧ x' p ≤ r₀' b) ↔ ((bx b).lower 0 ≤ pt p 0 ∧ pt p 0 ≤ (bx b).upper 0) := by
    intro p b
    dsimp only [x', l₀', r₀']
    refine ⟨fun ⟨_hl, _hr⟩ ↦ ⟨?_, ?_⟩, fun ⟨_hl, _hr⟩ ↦ ⟨by linarith [hp_pos p, hm1_pos],
      by linarith [hp_le p, hδ_pos]⟩⟩
    · by_contra hnot
      have hg_pb := hg_le _ (hlow_mem b) _ (hpt_mem p) (lt_of_not_ge hnot)
      linarith [hp_le p, hm1_pos, h_budget]
    · by_contra hnot
      have hg_bp := hg_le _ (hpt_mem p) _ (hupp_mem b) (lt_of_not_ge hnot)
      linarith [hp_pos p, hm1_pos, h_budget]
  have hmemB_of_not_P : ∀ v : V, v ∉ P → v ∈ B := fun v hvP ↦
    (huniv ▸ Set.mem_univ v).resolve_left hvP
  let ptBox3 : P → AxisBox 3 := fun p ↦
    { lower := WithLp.toLp 2 ![x' p, pt p 1, 0]
      upper := WithLp.toLp 2 ![x' p, pt p 1, (mB : ℝ)]
      lower_le_upper := fun i ↦ by fin_cases i <;> simp }
  let bxBox3 : B → AxisBox 3 := fun b ↦
    { lower := WithLp.toLp 2 ![l₀' b, (bx b).lower 1, (eB b : ℝ) + 1]
      upper := WithLp.toLp 2 ![r₀' b, (bx b).upper 1, (eB b : ℝ) + 1]
      lower_le_upper := fun i ↦ by
        fin_cases i
        · change l₀' b ≤ r₀' b
          dsimp only [l₀', r₀']
          linarith [(bx b).lower_le_upper 0, hm1_pos]
        · exact (bx b).lower_le_upper 1
        · exact le_rfl }
  let Φ : V → AxisBox 3 := fun v ↦
    if hv : v ∈ P then ptBox3 ⟨v, hv⟩ else bxBox3 ⟨v, hmemB_of_not_P v hv⟩
  have hpt_bx_iff : ∀ (p : P) (b : B),
      (ptBox3 p).Intersects (bxBox3 b) ↔ pt p ∈ (bx b).toSet := by
    intro p b
    rw [AxisBox.intersects_iff, forall_fin_three]
    have hb_le : (eB b : ℝ) + 1 ≤ (mB : ℝ) := by exact_mod_cast (eB b).isLt
    have hb_ge : (0 : ℝ) ≤ (eB b : ℝ) + 1 := by positivity
    have h0 : ((ptBox3 p).lower 0 ≤ (bxBox3 b).upper 0 ∧
        (bxBox3 b).lower 0 ≤ (ptBox3 p).upper 0) ↔
        ((bx b).lower 0 ≤ pt p 0 ∧ pt p 0 ≤ (bx b).upper 0) := by
      change (x' p ≤ r₀' b ∧ l₀' b ≤ x' p) ↔ _
      rw [and_comm, hcoord0_iff p b]
    have h1 : ((ptBox3 p).lower 1 ≤ (bxBox3 b).upper 1 ∧
        (bxBox3 b).lower 1 ≤ (ptBox3 p).upper 1) ↔
        ((bx b).lower 1 ≤ pt p 1 ∧ pt p 1 ≤ (bx b).upper 1) := by
      change (pt p 1 ≤ (bx b).upper 1 ∧ (bx b).lower 1 ≤ pt p 1) ↔ _
      exact and_comm
    have h2 : (ptBox3 p).lower 2 ≤ (bxBox3 b).upper 2 ∧
        (bxBox3 b).lower 2 ≤ (ptBox3 p).upper 2 := ⟨hb_ge, hb_le⟩
    rw [h0, h1, and_iff_left h2, AxisBox.mem_toSet, Fin.forall_fin_two]
  refine ⟨Φ, fun u v huv ↦ ?_⟩
  dsimp only [Φ]
  split_ifs with hu hv hv
  · have hnotAdj : ¬ G.Adj u v := fun hadj ↦
      Set.disjoint_left.mp hdisj hv (hbip.mem_of_mem_adj hu hadj)
    refine iff_of_false hnotAdj fun hint ↦ huv ?_
    have h0 := (AxisBox.intersects_iff.mp hint) 0
    exact congrArg Subtype.val (hx'_inj (le_antisymm h0.1 h0.2))
  · rw [hadj ⟨u, hu⟩ ⟨v, hmemB_of_not_P v hv⟩, hpt_bx_iff]
  · rw [adj_comm, hadj ⟨v, hv⟩ ⟨u, hmemB_of_not_P u hu⟩,
      AxisBox.intersects_comm, hpt_bx_iff]
  · have huB := hmemB_of_not_P u hu
    have hvB := hmemB_of_not_P v hv
    have hnotAdj : ¬ G.Adj u v := fun hadj ↦
      Set.disjoint_left.mp hdisj.symm hvB (hbip.symm.mem_of_mem_adj huB hadj)
    refine iff_of_false hnotAdj fun hint ↦ huv ?_
    have h2 := (AxisBox.intersects_iff.mp hint) 2
    change (eB ⟨u, huB⟩ : ℝ) + 1 ≤ (eB ⟨v, hvB⟩ : ℝ) + 1 ∧
      (eB ⟨v, hvB⟩ : ℝ) + 1 ≤ (eB ⟨u, huB⟩ : ℝ) + 1 at h2
    have hcast : (eB ⟨u, huB⟩ : ℝ) = (eB ⟨v, hvB⟩ : ℝ) := by linarith
    exact congrArg Subtype.val (eB.injective (Fin.ext (Nat.cast_injective hcast)))

/-- The four-cycle `cycleGraph 4` is a unit box intersection graph in $\mathbb{R}^2$, realized by
four unit squares with lower corners `(0, 0)`, `(1, 1)`, `(0, 2)`, and `(-1, 1)`. -/
theorem isUnitBoxIntersectionGraph_two_cycleGraph_four :
    IsUnitBoxIntersectionGraph (cycleGraph 4) 2 := by
  let a : Fin 4 → _root_.EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![-1, 1]]
  refine ⟨fun v ↦ AxisBox.unitOfLower (a v),
    fun v ↦ AxisBox.isUnit_unitOfLower (a v), fun u v huv ↦ ?_⟩
  rw [(AxisBox.isUnit_unitOfLower (a u)).intersects_iff
    (AxisBox.isUnit_unitOfLower (a v)), Fin.forall_fin_two]
  fin_cases u <;> fin_cases v
  all_goals
    first
    | exact absurd rfl huv
    | exact iff_of_true (by decide) (by dsimp [a]; norm_num)
    | exact iff_of_false (by decide) (by dsimp [a]; norm_num)

/-- The four-cycle `cycleGraph 4` is not a closed-interval graph (separating
`IsUnitBoxIntersectionGraph _ 2` and `IsBoxIntersectionGraph _ 2` from
`IsClosedIntervalGraph`). -/
theorem not_isClosedIntervalGraph_cycleGraph_four : ¬ IsClosedIntervalGraph (cycleGraph 4) := by
  rw [isClosedIntervalGraph_iff_le]
  rintro ⟨l, r, _, hadj⟩
  have h01 : l 0 ≤ r 1 ∧ l 1 ≤ r 0 := (hadj 0 1 (by decide)).mp (by decide)
  have h12 : l 1 ≤ r 2 ∧ l 2 ≤ r 1 := (hadj 1 2 (by decide)).mp (by decide)
  have h23 : l 2 ≤ r 3 ∧ l 3 ≤ r 2 := (hadj 2 3 (by decide)).mp (by decide)
  have h30 : l 3 ≤ r 0 ∧ l 0 ≤ r 3 := (hadj 3 0 (by decide)).mp (by decide)
  have h02 : ¬ (l 0 ≤ r 2 ∧ l 2 ≤ r 0) := mt (hadj 0 2 (by decide)).mpr (by decide)
  have h13 : ¬ (l 1 ≤ r 3 ∧ l 3 ≤ r 1) := mt (hadj 1 3 (by decide)).mpr (by decide)
  rcases not_and_or.mp h02 with h02' | h02' <;> rcases not_and_or.mp h13 with h13' | h13' <;>
    linarith

end PaperLib.SimpleGraph
