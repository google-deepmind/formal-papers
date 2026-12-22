module

public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Probability.Percolation.Isoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs

/-!
# Finitely Frozen Graph Colorings, Edge-Isoperimetric Constant, and Kempe Nonexistence Bounds

This module develops finitely frozen proper graph colorings
(`SimpleGraph.Coloring.IsFinitelyFrozen`), boundary escape of Kempe components using
`SimpleGraph.Coloring.kempeSwap`, the edge-isoperimetric constant
(`SimpleGraph.infEdgeIsoperimetricConst`), the Alon–Bencs–Csikvári / Peled–Spinka Kempe-component
nonexistence theorem (`SimpleGraph.not_isFinitelyFrozen_of_gt_half_degree_add_isoperimetric`),
bounded-degree extension of finite partial proper colorings via greedy extension and Tychonoff
compactness (`SimpleGraph.exists_coloring_extend_of_degree_le`), and concrete `[Nontrivial]`
separation witnesses on `SimpleGraph.completeGraph (Fin 2)` and the bi-infinite path
`SimpleGraph.addCayley ({(1 : ℤ)} : Set ℤ)`.

## Main declarations

- Finitely frozen colorings and Kempe-component boundary escape:
  `SimpleGraph.Coloring.IsFinitelyFrozen`, `SimpleGraph.Coloring.isFinitelyFrozen_def`,
  `SimpleGraph.Coloring.isFinitelyFrozen_iff`,
  `SimpleGraph.Coloring.isFinitelyFrozen_iff_finite_diff`,
  `SimpleGraph.Coloring.isFinitelyFrozen_iff_exists_nonempty_finset`,
  `SimpleGraph.Iso.isFinitelyFrozen_iff`, `SimpleGraph.Coloring.IsFinitelyFrozen.isFrozen`,
  `SimpleGraph.Coloring.isFinitelyFrozen_of_connected_infinite_fin_two`,
  `SimpleGraph.Coloring.IsFinitelyFrozen.exists_adj_mem_notMem_of_kempe`,
  `SimpleGraph.Coloring.IsFinitelyFrozen.exists_boundary_edge_of_kempe_component`.
- Edge-isoperimetric constant: `SimpleGraph.infEdgeIsoperimetricConst`,
  `SimpleGraph.infEdgeIsoperimetricConst_def`, `SimpleGraph.infEdgeIsoperimetricConst_nonneg`,
  `SimpleGraph.infEdgeIsoperimetricConst_le`, `SimpleGraph.le_infEdgeIsoperimetricConst`,
  `SimpleGraph.infEdgeIsoperimetricConst_eq_zero_of_tendsto`,
  `SimpleGraph.infEdgeIsoperimetricConst_eq_zero_of_finite`,
  `SimpleGraph.infEdgeIsoperimetricConst_le_of_degree_le`,
  `SimpleGraph.Iso.ncard_edgeBoundarySet_image`, `SimpleGraph.Iso.infEdgeIsoperimetricConst_eq`.
- Handshaking and Kempe-component nonexistence theorem:
  `SimpleGraph.two_mul_ncard_edgeSet_induce_add_ncard_edgeBoundarySet`,
  `SimpleGraph.Coloring.IsFinitelyFrozen.two_mul_pred_card_le_sum_degree`,
  `SimpleGraph.Coloring.IsFinitelyFrozen.two_mul_pred_card_le`,
  `SimpleGraph.not_isFinitelyFrozen_of_gt_half_degree_add_isoperimetric`.
- Bounded-degree partial coloring extension: `SimpleGraph.exists_finset_extend_of_degree_le`,
  `SimpleGraph.exists_coloring_extend_of_degree_le`.
- Concrete `[Nontrivial]` separation witnesses:
  `SimpleGraph.Coloring.not_isFinitelyFrozen_selfColoring_completeGraph_fin_two`,
  `SimpleGraph.exists_isFrozen_not_isFinitelyFrozen_completeGraph_fin_two`,
  `SimpleGraph.instLocallyFiniteAddCayleyIntSingletonOne`,
  `SimpleGraph.degree_addCayley_int_singleton_one`,
  `SimpleGraph.infEdgeIsoperimetricConst_addCayley_int_singleton_one`,
  `SimpleGraph.alternatingColoringAddCayleyInt`,
  `SimpleGraph.alternatingColoringAddCayleyInt_def`,
  `SimpleGraph.alternatingColoringAddCayleyInt_apply`,
  `SimpleGraph.isFinitelyFrozen_alternatingColoringAddCayleyInt`,
  `SimpleGraph.not_isFinitelyFrozen_addCayley_int_singleton_one`.

## References

* Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated
  abelian groups*, arXiv:2103.04414 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Finitely Frozen Colorings and Kempe-Component Boundary Escape -/

section FinitelyFrozen

variable {V W α β : Type*}

/-- A proper coloring `c : G.Coloring α` is *finitely frozen* if every proper coloring agreeing
with `c` outside a finite set of vertices equals `c`. -/
def Coloring.IsFinitelyFrozen {G : SimpleGraph V} (c : G.Coloring α) : Prop :=
  ∀ c' : G.Coloring α, (∃ F : Finset V, ∀ v ∉ F, c v = c' v) → c' = c

/-- Definitional expansion of `SimpleGraph.Coloring.IsFinitelyFrozen`. -/
theorem Coloring.isFinitelyFrozen_def {G : SimpleGraph V} (c : G.Coloring α) :
    c.IsFinitelyFrozen =
      ∀ c' : G.Coloring α, (∃ F : Finset V, ∀ v ∉ F, c v = c' v) → c' = c := rfl

/-- Logical characterization of `SimpleGraph.Coloring.IsFinitelyFrozen`. -/
@[simp, grind =]
theorem Coloring.isFinitelyFrozen_iff {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsFinitelyFrozen ↔
      ∀ c' : G.Coloring α, (∃ F : Finset V, ∀ v ∉ F, c v = c' v) → c' = c := Iff.rfl

/-- A coloring is finitely frozen iff no distinct proper coloring differs from it on a finite set
of vertices. -/
theorem Coloring.isFinitelyFrozen_iff_finite_diff {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsFinitelyFrozen ↔ ∀ c' : G.Coloring α, {v : V | c v ≠ c' v}.Finite → c' = c := by
  refine ⟨fun hc c' hfin ↦ hc c' ⟨hfin.toFinset, fun v hv ↦ ?_⟩, fun h c' ⟨F, hF⟩ ↦ h c' ?_⟩
  · by_contra hne; exact hv (hfin.mem_toFinset.mpr hne)
  · exact (Finset.finite_toSet F).subset fun v hv ↦ by by_contra hvF; exact hv (hF v hvF)

/-- On a nonempty vertex type, `c.IsFinitelyFrozen` is equivalent to rigidity under recolorings
supported on nonempty finite subsets. -/
theorem Coloring.isFinitelyFrozen_iff_exists_nonempty_finset {G : SimpleGraph V} [Nonempty V]
    {c : G.Coloring α} :
    c.IsFinitelyFrozen ↔
      ∀ c' : G.Coloring α, (∃ F : Finset V, F.Nonempty ∧ ∀ v ∉ F, c v = c' v) → c' = c := by
  refine ⟨fun hc c' ⟨F, _, hF⟩ ↦ hc c' ⟨F, hF⟩, fun h c' ⟨F, hF⟩ ↦ ?_⟩
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact h c' ⟨insert v₀ F, Finset.insert_nonempty v₀ F,
    fun v hv ↦ hF v fun hvF ↦ hv (Finset.mem_insert_of_mem hvF)⟩

/-- Graph and palette isomorphisms preserve and reflect finitely frozen colorings. -/
theorem Iso.isFinitelyFrozen_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) (c : G.Coloring α) :
    (coloringCongr e eα c).IsFinitelyFrozen ↔ c.IsFinitelyFrozen := by
  constructor
  · intro h c' ⟨F, hF⟩
    refine (coloringCongr e eα).injective <|
      h (coloringCongr e eα c') ⟨F.map e.toEquiv.toEmbedding, fun w hw ↦ ?_⟩
    have hvw : e.symm w ∉ F := fun hmem ↦
      hw (Finset.mem_map.mpr ⟨e.symm w, hmem, e.apply_symm_apply w⟩)
    simpa [coloringCongr, RelIso.relHomCongr_apply_apply] using congrArg eα (hF (e.symm w) hvw)
  · intro h c' ⟨F', hF'⟩
    refine (coloringCongr e eα).symm_apply_eq.mp <|
      h ((coloringCongr e eα).symm c') ⟨F'.map e.symm.toEquiv.toEmbedding, fun v hv ↦ ?_⟩
    have hvw : e v ∉ F' := fun hmem ↦
      hv (Finset.mem_map.mpr ⟨e v, hmem, e.symm_apply_apply v⟩)
    have hval := hF' (e v) hvw
    simp only [coloringCongr, RelIso.relHomCongr_apply_apply,
      RelIso.symm_apply_apply] at hval ⊢
    exact eα.eq_symm_apply.mpr hval

/-- Every finitely frozen coloring is single-vertex frozen (`SimpleGraph.Coloring.IsFrozen`). -/
theorem Coloring.IsFinitelyFrozen.isFrozen {G : SimpleGraph V} {c : G.Coloring α}
    (hc : c.IsFinitelyFrozen) : c.IsFrozen := by
  rw [Coloring.isFrozen_iff_forall_not_adj]
  intro c' hadj
  obtain ⟨hne, v, hv⟩ := recoloringGraph_adj.mp hadj
  exact hne (hc c' ⟨{v}, fun w hw ↦ hv w (Finset.notMem_singleton.mp hw)⟩).symm

private lemma eq_of_walk_fin_two {G : SimpleGraph V} {c c' : G.Coloring (Fin 2)} :
    ∀ {u v : V}, G.Walk u v → c' u = c u → c' v = c v
  | _, _, .nil, h => h
  | u, _, .cons hadj q, h => by
    apply eq_of_walk_fin_two q
    have h1 : c' _ ≠ c' u := (c'.valid hadj).symm
    have h2 : c _ ≠ c u := (c.valid hadj).symm
    rw [h] at h1
    omega

/-- Every `2`-coloring of an infinite connected simple graph is finitely frozen. -/
theorem Coloring.isFinitelyFrozen_of_connected_infinite_fin_two {G : SimpleGraph V} [Infinite V]
    (hconn : G.Connected) (c : G.Coloring (Fin 2)) : c.IsFinitelyFrozen := by
  intro c' ⟨F, hF⟩
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset F
  refine DFunLike.ext _ _ fun v ↦ ?_
  obtain ⟨p⟩ := hconn v₀ v
  exact eq_of_walk_fin_two p (hF v₀ hv₀).symm

/-- In a finitely frozen coloring, no finite nonempty `{a, b}`-colored subset (`a ≠ b`) is
Kempe-isolated: it must send an edge to a vertex outside the subset colored `a` or `b`. -/
theorem Coloring.IsFinitelyFrozen.exists_adj_mem_notMem_of_kempe {G : SimpleGraph V}
    {c : G.Coloring α} (hc : c.IsFinitelyFrozen) {a b : α} (hab : a ≠ b)
    {K : Set V} (hKfin : K.Finite) (hKne : K.Nonempty)
    (hK : ∀ v ∈ K, c v = a ∨ c v = b) :
    ∃ u ∈ K, ∃ w ∉ K, G.Adj u w ∧ (c w = a ∨ c w = b) := by
  by_contra hno
  push Not at hno
  obtain ⟨v₀, hv₀⟩ := hKne
  have hsub : c.kempeComponent a b v₀ ⊆ K := by
    intro u hu
    obtain ⟨_, _, ⟨p⟩⟩ := c.mem_kempeComponent_iff.mp hu
    have hwalk : ∀ {x y : {x : V | c x = a ∨ c x = b}},
        (G.induce {x : V | c x = a ∨ c x = b}).Walk x y → x.val ∈ K → y.val ∈ K := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z y hadj _ ih =>
        intro hx
        apply ih
        by_contra hz
        exact z.property.elim (hno x.val hx z.val hz hadj).1 (hno x.val hx z.val hz hadj).2
    exact hwalk p hv₀
  have hswap_eq : c.kempeSwap a b v₀ = c :=
    hc (c.kempeSwap a b v₀) ⟨hKfin.toFinset, fun v hv ↦ by
      have hvK : v ∉ c.kempeComponent a b v₀ := fun hmem ↦
        hv (hKfin.mem_toFinset.mpr (hsub hmem))
      exact (c.kempeSwap_apply_of_notMem hvK).symm⟩
  have hv₀_mem : v₀ ∈ c.kempeComponent a b v₀ :=
    c.mem_kempeComponent_self_iff.mpr (hK v₀ hv₀)
  have hv_eq := DFunLike.congr_fun hswap_eq v₀
  rcases hK v₀ hv₀ with hca | hcb
  · rw [c.kempeSwap_apply_of_mem_left hv₀_mem hca] at hv_eq
    exact hab (hca.symm.trans hv_eq.symm)
  · rw [c.kempeSwap_apply_of_mem_right hv₀_mem hcb] at hv_eq
    exact hab (hv_eq.trans hcb)

/-- If `c` is finitely frozen, then for every finite subset `F`, every pair of distinct colors
`a ≠ b`, and every connected component `C` of the induced subgraph on
`{v ∈ F | c v = a ∨ c v = b}`, there is a boundary edge `s(u, w) ∈ G.edgeBoundarySet F` with
`u ∈ C`, `w ∉ F`, and `c w ∈ {a, b}`. -/
theorem Coloring.IsFinitelyFrozen.exists_boundary_edge_of_kempe_component {G : SimpleGraph V}
    {c : G.Coloring α} (hc : c.IsFinitelyFrozen) (F : Finset V) {a b : α} (hab : a ≠ b)
    (C : (G.induce {v : V | v ∈ F ∧ (c v = a ∨ c v = b)}).ConnectedComponent) :
    ∃ u : {v : V | v ∈ F ∧ (c v = a ∨ c v = b)}, ∃ w : V,
      u ∈ C.supp ∧ w ∉ F ∧ s(u.val, w) ∈ G.edgeBoundarySet (F : Set V) ∧
        (c w = a ∨ c w = b) := by
  let S : Set V := {v : V | v ∈ F ∧ (c v = a ∨ c v = b)}
  let K : Set V := Subtype.val '' C.supp
  have hKfin : K.Finite := (Finset.finite_toSet F).subset fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property.1
  have hKne : K.Nonempty := C.nonempty_supp.image Subtype.val
  have hK : ∀ v ∈ K, c v = a ∨ c v = b := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property.2
  obtain ⟨_, ⟨u, huC, rfl⟩, w, hwK, hadj, hcw⟩ :=
    hc.exists_adj_mem_notMem_of_kempe hab hKfin hKne hK
  have hwF : w ∉ F := by
    intro hwF
    let w' : S := ⟨w, hwF, hcw⟩
    have hw'C : w' ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at huC ⊢
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (G.induce S).Adj u w' from hadj)).symm.trans huC
    exact hwK ⟨w', hw'C, rfl⟩
  exact ⟨u, w, huC, hwF, (G.mem_edgeBoundarySet_mk (F : Set V) u.val w).mpr
    ⟨hadj, Or.inl ⟨u.property.1, hwF⟩⟩, hcw⟩

end FinitelyFrozen

/-! ### 2. Edge-Isoperimetric Constant -/

section EdgeIsoperimetricConst

variable {V W : Type*}

/-- The *edge-isoperimetric constant* (Cheeger constant) of a locally finite simple graph `G`:
$$i_e(G) = \inf \{ |\partial_E^G F| / |F| : F \subseteq V \text{ finite nonempty} \}.$$ -/
noncomputable def infEdgeIsoperimetricConst (G : SimpleGraph V) [G.LocallyFinite] : ℝ :=
  sInf { (((G.finite_edgeBoundarySet_of_finite (Finset.finite_toSet F)).toFinset.card : ℕ) : ℝ) /
      (F.card : ℝ) | (F : Finset V) (_ : F.Nonempty) }

/-- Expansion of `SimpleGraph.infEdgeIsoperimetricConst` via `Set.ncard`. -/
theorem infEdgeIsoperimetricConst_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.infEdgeIsoperimetricConst =
      sInf { ((G.edgeBoundarySet (F : Set V)).ncard : ℝ) / (F.card : ℝ) |
        (F : Finset V) (_ : F.Nonempty) } := by
  simp only [infEdgeIsoperimetricConst, ← Set.ncard_eq_toFinset_card]

private lemma bddBelow_edgeIsoperimetricSet (G : SimpleGraph V) :
    BddBelow { ((G.edgeBoundarySet (F : Set V)).ncard : ℝ) / (F.card : ℝ) |
      (F : Finset V) (_ : F.Nonempty) } :=
  ⟨0, by rintro _ ⟨F, _, rfl⟩; positivity⟩

/-- The edge-isoperimetric constant is nonnegative. -/
theorem infEdgeIsoperimetricConst_nonneg (G : SimpleGraph V) [G.LocallyFinite] :
    0 ≤ G.infEdgeIsoperimetricConst := by
  rw [infEdgeIsoperimetricConst_def]
  exact Real.sInf_nonneg (by rintro _ ⟨F, _, rfl⟩; positivity)

/-- Every nonempty finite vertex subset `F` gives an upper bound on
`G.infEdgeIsoperimetricConst`. -/
theorem infEdgeIsoperimetricConst_le (G : SimpleGraph V) [G.LocallyFinite] {F : Finset V}
    (hF : F.Nonempty) :
    G.infEdgeIsoperimetricConst ≤ ((G.edgeBoundarySet (F : Set V)).ncard : ℝ) / (F.card : ℝ) := by
  rw [infEdgeIsoperimetricConst_def]
  exact csInf_le (bddBelow_edgeIsoperimetricSet G) ⟨F, hF, rfl⟩

/-- On a nonempty locally finite graph, any uniform lower bound on `|∂_E F| / |F|` over nonempty
finite sets bounds `G.infEdgeIsoperimetricConst` from below. -/
theorem le_infEdgeIsoperimetricConst (G : SimpleGraph V) [Nonempty V] [G.LocallyFinite] {c : ℝ}
    (h : ∀ F : Finset V, F.Nonempty →
      c ≤ ((G.edgeBoundarySet (F : Set V)).ncard : ℝ) / (F.card : ℝ)) :
    c ≤ G.infEdgeIsoperimetricConst := by
  rw [infEdgeIsoperimetricConst_def]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_csInf ⟨_, {v₀}, Finset.singleton_nonempty v₀, rfl⟩ ?_
  rintro _ ⟨F, hF, rfl⟩
  exact h F hF

/-- If a sequence of nonempty finite subsets has edge-boundary ratios tending to `0`, then
`G.infEdgeIsoperimetricConst = 0`. -/
theorem infEdgeIsoperimetricConst_eq_zero_of_tendsto (G : SimpleGraph V) [G.LocallyFinite]
    {F : ℕ → Finset V} (hF : ∀ m, (F m).Nonempty)
    (htend : Filter.Tendsto
      (fun m ↦ ((G.edgeBoundarySet (F m : Set V)).ncard : ℝ) / ((F m).card : ℝ))
      Filter.atTop (nhds 0)) :
    G.infEdgeIsoperimetricConst = 0 :=
  le_antisymm (ge_of_tendsto' htend fun m ↦ G.infEdgeIsoperimetricConst_le (hF m))
    G.infEdgeIsoperimetricConst_nonneg

/-- Every finite nonempty simple graph has edge-isoperimetric constant `0`. -/
theorem infEdgeIsoperimetricConst_eq_zero_of_finite (G : SimpleGraph V) [Finite V] [Nonempty V]
    [G.LocallyFinite] : G.infEdgeIsoperimetricConst = 0 := by
  have := Fintype.ofFinite V
  refine le_antisymm ?_ G.infEdgeIsoperimetricConst_nonneg
  simpa using G.infEdgeIsoperimetricConst_le (Finset.univ_nonempty (α := V))

/-- On a nonempty locally finite graph with maximum degree at most `Δ`,
`G.infEdgeIsoperimetricConst ≤ Δ`. -/
theorem infEdgeIsoperimetricConst_le_of_degree_le (G : SimpleGraph V) [Nonempty V] [G.LocallyFinite]
    {Δ : ℕ} (hΔ : ∀ v : V, G.degree v ≤ Δ) : G.infEdgeIsoperimetricConst ≤ (Δ : ℝ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hle := G.infEdgeIsoperimetricConst_le (Finset.singleton_nonempty v₀)
  have hbd : (G.edgeBoundarySet ({v₀} : Set V)).ncard ≤ Δ := by
    simpa using G.ncard_edgeBoundarySet_le_mul_degree hΔ (Set.finite_singleton v₀)
  have hbdR : ((G.edgeBoundarySet (({v₀} : Finset V) : Set V)).ncard : ℝ) ≤ (Δ : ℝ) := by
    simpa [Finset.coe_singleton] using Nat.cast_le (α := ℝ).mpr hbd
  simpa using hle.trans (by simpa using hbdR)

/-- Graph isomorphisms preserve the `ncard` of edge boundaries. -/
theorem Iso.ncard_edgeBoundarySet_image {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (S : Set V) :
    (G'.edgeBoundarySet (e '' S)).ncard = (G.edgeBoundarySet S).ncard := by
  have himg : Sym2.map e '' G.edgeBoundarySet S = G'.edgeBoundarySet (e '' S) := by
    ext x
    refine Sym2.ind (fun u' v' ↦ ?_) x
    simp only [Set.mem_image, mem_edgeBoundarySet_mk]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine Sym2.ind (fun u v huv hmap ↦ ?_) y hy hyx
      rw [mem_edgeBoundarySet_mk] at huv
      rw [Sym2.map_mk] at hmap
      have hcr : (e u ∈ e '' S ∧ e v ∉ e '' S) ∨ (e v ∈ e '' S ∧ e u ∉ e '' S) := by
        simpa [e.injective.mem_set_image] using huv.2
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨e.map_adj_iff.mpr huv.1, hcr⟩
      · exact ⟨(e.map_adj_iff.mpr huv.1).symm, hcr.symm⟩
    · rintro ⟨hadj, hcr⟩
      refine ⟨s(e.symm u', e.symm v'), (G.mem_edgeBoundarySet_mk S _ _).mpr
        ⟨e.symm.map_adj_iff.mpr hadj, ?_⟩, by simp⟩
      have hmem : ∀ w : W, w ∈ e '' S ↔ e.symm w ∈ S := fun w ↦ by
        simp [Set.mem_image, ← e.eq_symm_apply]
      rw [← hmem u', ← hmem v']
      exact hcr
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Isomorphic locally finite graphs have equal edge-isoperimetric constants. -/
theorem Iso.infEdgeIsoperimetricConst_eq {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (e : G ≃g G') :
    G.infEdgeIsoperimetricConst = G'.infEdgeIsoperimetricConst := by
  rw [infEdgeIsoperimetricConst_def, infEdgeIsoperimetricConst_def]
  congr 1
  ext r
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F.map e.toEquiv.toEmbedding, hF.map, ?_⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.ncard_edgeBoundarySet_image, Finset.card_map]
  · rintro ⟨F', hF', rfl⟩
    refine ⟨F'.map e.symm.toEquiv.toEmbedding, hF'.map, ?_⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.symm.ncard_edgeBoundarySet_image, Finset.card_map]

end EdgeIsoperimetricConst

/-! ### 3. Handshaking on Finite Subsets and Kempe-Component Nonexistence Bound -/

section KempeNonexistence

variable {V : Type*}

/-- Handshaking identity for a finite vertex subset `F` in a locally finite graph `G`:
twice the number of internal edges of `G[F]` plus the number of boundary edges of `F` equals
the sum of degrees of vertices in `F`. -/
theorem two_mul_ncard_edgeSet_induce_add_ncard_edgeBoundarySet
    (G : SimpleGraph V) [G.LocallyFinite] (F : Finset V) :
    2 * (G.induce (F : Set V)).edgeSet.ncard + (G.edgeBoundarySet (F : Set V)).ncard =
      ∑ v ∈ F, G.degree v := by
  classical
  let H := G.induce (F : Set V)
  have hsum_split : ∑ v ∈ F, G.degree v =
      (∑ v ∈ F, ((G.neighborFinset v).filter (· ∈ F)).card) +
      (∑ v ∈ F, ((G.neighborFinset v).filter (· ∉ F)).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := (· ∈ F))]
  have hint_deg : ∑ v ∈ F, ((G.neighborFinset v).filter (· ∈ F)).card =
      ∑ x : (F : Set V), H.degree x := by
    rw [← Finset.sum_coe_sort F (fun v ↦ ((G.neighborFinset v).filter (· ∈ F)).card)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
    · intro w hw; exact (mem_neighborFinset H x _).mpr ((mem_neighborFinset G x.val w).mp
        (Finset.mem_filter.mp hw).1)
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro y hy
      rw [mem_neighborFinset] at hy
      exact ⟨y.val, Finset.mem_filter.mpr ⟨(mem_neighborFinset G x.val y.val).mpr hy, y.property⟩,
          rfl⟩
  have hint : ∑ v ∈ F, ((G.neighborFinset v).filter (· ∈ F)).card = 2 * H.edgeSet.ncard := by
    rw [hint_deg, H.sum_degrees_eq_twice_card_edges, ← H.coe_edgeFinset, Set.ncard_coe_finset]
  let hBfin := G.finite_edgeBoundarySet_of_finite (Finset.finite_toSet F)
  let B : Finset (Sym2 V) := hBfin.toFinset
  let outPairs : Finset (V × V) := F.biUnion fun v ↦
    ((G.neighborFinset v).filter (· ∉ F)).image fun w ↦ (v, w)
  have hout_card : outPairs.card = ∑ v ∈ F, ((G.neighborFinset v).filter (· ∉ F)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ Finset.card_image_of_injective _
        fun _ _ h ↦ (Prod.mk.inj h).2
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
  have hbij : outPairs.card = B.card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨v, hvF, hpv⟩
      rcases Finset.mem_image.mp hpv with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hadj, hwF⟩
      exact hBfin.mem_toFinset.mpr ((G.mem_edgeBoundarySet_mk (F : Set V) v w).mpr
        ⟨(mem_neighborFinset G v w).mp hadj, Or.inl ⟨hvF, hwF⟩⟩)
    · intro p₁ hp₁ p₂ hp₂ hEq
      rcases Finset.mem_biUnion.mp hp₁ with ⟨v₁, hv₁F, hp₁v⟩
      rcases Finset.mem_image.mp hp₁v with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_biUnion.mp hp₂ with ⟨v₂, _, hp₂v⟩
      rcases Finset.mem_image.mp hp₂v with ⟨w₂, hw₂, rfl⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact ((Finset.mem_filter.mp hw₂).2 hv₁F).elim
    · intro e he
      refine Sym2.ind (fun u w huw ↦ ?_) e (hBfin.mem_toFinset.mp he)
      rw [mem_edgeBoundarySet_mk] at huw
      rcases huw with ⟨hadj, ⟨huF, hwF⟩ | ⟨hwF, huF⟩⟩
      · exact ⟨(u, w), Finset.mem_biUnion.mpr ⟨u, huF, Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨(mem_neighborFinset G u w).mpr hadj, hwF⟩, rfl⟩⟩, rfl⟩
      · exact ⟨(w, u), Finset.mem_biUnion.mpr ⟨w, hwF, Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨(mem_neighborFinset G w u).mpr hadj.symm, huF⟩, rfl⟩⟩,
          Sym2.eq_swap⟩
  rw [hsum_split, hint, ← hout_card, hbij, ← Set.ncard_eq_toFinset_card _ hBfin]

private lemma pair_filter_card_eq_pred {n : ℕ} (x : Fin n) :
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
      fun p ↦ x = p.1 ∨ x = p.2).card = n - 1 := by
  have hcard : (Finset.univ.erase x : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  rw [← hcard]; symm
  refine Finset.card_bij (fun y _ ↦ (min x y, max x y)) ?_ ?_ ?_
  · intro y hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hyx with h | h
    · exact ⟨by simpa [min_eq_right h.le, max_eq_left h.le] using h,
        Or.inr (max_eq_left h.le).symm⟩
    · exact ⟨by simpa [min_eq_left h.le, max_eq_right h.le] using h,
        Or.inl (min_eq_left h.le).symm⟩
  · intro y₁ hy₁ y₂ hy₂ hEq
    have hy₁x : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
    have hy₂x : y₂ ≠ x := (Finset.mem_erase.mp hy₂).1
    have hmin := (Prod.mk.inj hEq).1
    have hmax := (Prod.mk.inj hEq).2
    rcases lt_or_gt_of_ne hy₁x with h₁ | h₁ <;> rcases lt_or_gt_of_ne hy₂x with h₂ | h₂
    · rwa [min_eq_right h₁.le, min_eq_right h₂.le] at hmin
    · rw [min_eq_right h₁.le, min_eq_left h₂.le] at hmin; exact (hy₁x hmin).elim
    · rw [min_eq_left h₁.le, min_eq_right h₂.le] at hmin; exact (hy₂x hmin.symm).elim
    · rwa [max_eq_right h₁.le, max_eq_right h₂.le] at hmax
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rcases hab with ⟨hlt, rfl | rfl⟩
    · exact ⟨b, Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ b⟩,
        by simp [min_eq_left hlt.le, max_eq_right hlt.le]⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ a⟩,
        by simp [min_eq_right hlt.le, max_eq_left hlt.le]⟩

private lemma edgeColorPair_eq_iff {n : ℕ} {x y a b : Fin n} (hxy : x ≠ y) (hab : a < b) :
    (min x y, max x y) = (a, b) ↔ (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
  constructor
  · intro h
    have hmin := (Prod.mk.inj h).1; have hmax := (Prod.mk.inj h).2
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
      exact ⟨Or.inl hmin, Or.inr hmax⟩
    · rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax
      exact ⟨Or.inr hmax, Or.inl hmin⟩
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact (hxy rfl).elim
    · simp [min_eq_left hab.le, max_eq_right hab.le]
    · simp [min_eq_right hab.le, max_eq_left hab.le]
    · exact (hxy rfl).elim

/-- Degree-sum Kempe inequality for a finitely frozen `n`-coloring on any finite vertex subset `F`:
$$2 (n - 1) |F| \le \sum_{v \in F} \deg_G(v) + |\partial_E^G F|.$$ -/
theorem Coloring.IsFinitelyFrozen.two_mul_pred_card_le_sum_degree
    {G : SimpleGraph V} [G.LocallyFinite] {n : ℕ}
    {c : G.Coloring (Fin n)} (hc : c.IsFinitelyFrozen) (F : Finset V) :
    2 * (n - 1) * F.card ≤ (∑ v ∈ F, G.degree v) + (G.edgeBoundarySet (F : Set V)).ncard := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let edgePair : Sym2 V → Fin n × Fin n :=
    Sym2.lift ⟨fun u v ↦ (min (c u) (c v), max (c u) (c v)),
      fun u v ↦ by simp [min_comm, max_comm]⟩
  let Vp (p : Fin n × Fin n) : Set V := {v : V | v ∈ F ∧ (c v = p.1 ∨ c v = p.2)}
  have hVp_fin (p : Fin n × Fin n) : (Vp p).Finite :=
    (Finset.finite_toSet F).subset fun _ h ↦ h.1
  have (p : Fin n × Fin n) : Fintype (Vp p) := (hVp_fin p).fintype
  let Hp (p : Fin n × Fin n) : SimpleGraph (Vp p) := G.induce (Vp p)
  let Eint : Finset (Sym2 V) :=
    (G.induce (F : Set V)).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let hBfin := G.finite_edgeBoundarySet_of_finite (Finset.finite_toSet F)
  let B : Finset (Sym2 V) := hBfin.toFinset
  have hsum_verts : ∑ p ∈ pairs, Fintype.card (Vp p) = (n - 1) * F.card := by
    have hcard_p : ∀ p ∈ pairs,
        Fintype.card (Vp p) = (F.filter fun v ↦ c v = p.1 ∨ c v = p.2).card := fun p _ ↦ by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr x.property⟩
          invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mp x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Finset.sum_congr rfl hcard_p]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ v ∈ F,
        (∑ p ∈ pairs, if c v = p.1 ∨ c v = p.2 then 1 else 0) = n - 1 := fun v _ ↦ by
      rw [← Finset.card_filter]
      exact pair_filter_card_eq_pred (c v)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomp_le : ∀ p ∈ pairs,
      Nat.card (Hp p).ConnectedComponent ≤ (B.filter fun e ↦ edgePair e = p).card := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hpick : ∀ C : (Hp p).ConnectedComponent,
        ∃ u : Vp p, ∃ w : V,
          u ∈ C.supp ∧ w ∉ F ∧ s(u.val, w) ∈ G.edgeBoundarySet (F : Set V) ∧
            (c w = p.1 ∨ c w = p.2) :=
      fun C ↦ hc.exists_boundary_edge_of_kempe_component F hlt.ne C
    let uOf (C : (Hp p).ConnectedComponent) : Vp p := (hpick C).choose
    let wOf (C : (Hp p).ConnectedComponent) : V := (hpick C).choose_spec.choose
    have hspec (C : (Hp p).ConnectedComponent) :
        uOf C ∈ C.supp ∧ wOf C ∉ F ∧ s((uOf C).val, wOf C) ∈ G.edgeBoundarySet (F : Set V) ∧
          (c (wOf C) = p.1 ∨ c (wOf C) = p.2) := (hpick C).choose_spec.choose_spec
    have : Fintype (Hp p).ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun C ↦ s((uOf C).val, wOf C)) ?_ ?_
    · intro C _
      obtain ⟨_, _, hbd, hcw⟩ := hspec C
      have hadj : G.Adj (uOf C).val (wOf C) := ((G.mem_edgeBoundarySet_mk _ _ _).mp hbd).1
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hBfin.mem_toFinset.mpr hbd,
        (edgeColorPair_eq_iff (c.valid hadj) hlt).mpr ⟨(uOf C).property.2, hcw⟩⟩
    · intro C₁ _ C₂ _ hEq
      have hu₁ : (Hp p).connectedComponentMk (uOf C₁) = C₁ := by
        simpa [ConnectedComponent.mem_supp_iff] using (hspec C₁).1
      have hu₂ : (Hp p).connectedComponentMk (uOf C₂) = C₂ := by
        simpa [ConnectedComponent.mem_supp_iff] using (hspec C₂).1
      have hw₂ : wOf C₂ ∉ F := (hspec C₂).2.1
      rcases Sym2.eq_iff.mp hEq with ⟨huEq, _⟩ | ⟨hbad, _⟩
      · rw [← hu₁, ← hu₂, Subtype.ext huEq]
      · exact (hw₂ (hbad ▸ (uOf C₁).property.1)).elim
  have hedge_eq : ∀ p ∈ pairs,
      (Hp p).edgeFinset.card = (Eint.filter fun e ↦ edgePair e = p).card := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      refine Sym2.ind (fun x y hxy ↦ ?_) e he
      have hadj : G.Adj x.val y.val := mem_edgeFinset.mp hxy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨s(⟨x.val, x.property.1⟩, ⟨y.val, y.property.1⟩), mem_edgeFinset.mpr
            hadj, rfl⟩,
          (edgeColorPair_eq_iff (c.valid hadj) hlt).mpr ⟨x.property.2, y.property.2⟩⟩
    · intro _ _ _ _ hEq; exact Sym2.map.injective Subtype.val_injective hEq
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hep⟩
      rcases Finset.mem_map.mp heE with ⟨e', he', rfl⟩
      refine Sym2.ind (fun x y hxy hp' ↦ ?_) e' he' hep
      have hadj : G.Adj x.val y.val := mem_edgeFinset.mp hxy
      have hcol := (edgeColorPair_eq_iff (c.valid hadj) hlt).mp hp'
      exact ⟨s(⟨x.val, x.property, hcol.1⟩, ⟨y.val, y.property, hcol.2⟩), mem_edgeFinset.mpr hadj,
          rfl⟩
  have hsum_step : (n - 1) * F.card ≤
      (∑ p ∈ pairs, (Eint.filter fun e ↦ edgePair e = p).card) +
      (∑ p ∈ pairs, (B.filter fun e ↦ edgePair e = p).card) := by
    rw [← hsum_verts, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have heuler := card_verts_le_card_edgeFinset_add_card_connectedComponent (Hp p)
    rw [hedge_eq p hp] at heuler
    exact heuler.trans (Nat.add_le_add_left (hcomp_le p hp) _)
  have hsum_Eint : ∑ p ∈ pairs, (Eint.filter fun e ↦ edgePair e = p).card =
      (G.induce (F : Set V)).edgeSet.ncard := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := edgePair) (s := Eint) (t := pairs)]
    · rw [Finset.card_map, ← (G.induce (F : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
    · intro e he
      rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      refine Sym2.ind (fun x y hxy ↦ ?_) e' he'
      have hne : c x.val ≠ c y.val := c.valid (mem_edgeFinset.mp hxy)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr hne⟩)
  have hsum_B : ∑ p ∈ pairs, (B.filter fun e ↦ edgePair e = p).card =
      (G.edgeBoundarySet (F : Set V)).ncard := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := edgePair) (s := B) (t := pairs)]
    · rw [← Set.ncard_eq_toFinset_card _ hBfin]
    · intro e he
      refine Sym2.ind (fun u v huv ↦ ?_) e (hBfin.mem_toFinset.mp he)
      have hne : c u ≠ c v := c.valid ((G.mem_edgeBoundarySet_mk _ _ _).mp huv).1
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr hne⟩)
  rw [hsum_Eint, hsum_B] at hsum_step
  have hhand := G.two_mul_ncard_edgeSet_induce_add_ncard_edgeBoundarySet F
  have hmul : 2 * (n - 1) * F.card = 2 * ((n - 1) * F.card) := mul_assoc 2 (n - 1) F.card
  omega

/-- Pure `ℕ` Kempe-component inequality for a finitely frozen `n`-coloring on a graph of maximum
degree at most `Δ`: for every finite vertex subset `F`,
$$2 (n - 1) |F| \le \Delta |F| + |\partial_E^G F|.$$ -/
theorem Coloring.IsFinitelyFrozen.two_mul_pred_card_le
    {G : SimpleGraph V} [G.LocallyFinite] {Δ n : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) {c : G.Coloring (Fin n)} (hc : c.IsFinitelyFrozen)
    (F : Finset V) :
    2 * (n - 1) * F.card ≤ Δ * F.card + (G.edgeBoundarySet (F : Set V)).ncard := by
  have hdeg : ∑ v ∈ F, G.degree v ≤ Δ * F.card := by
    calc ∑ v ∈ F, G.degree v ≤ ∑ _v ∈ F, Δ := Finset.sum_le_sum fun v _ ↦ hΔ v
      _ = Δ * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (hc.two_mul_pred_card_le_sum_degree F).trans (Nat.add_le_add_right hdeg _)

/-- **Alon–Bencs–Csikvári / Peled–Spinka Kempe-component nonexistence theorem**:
on a nonempty locally finite graph `G` of maximum degree at most `Δ`, if
`Δ / 2 + G.infEdgeIsoperimetricConst / 2 + 1 < n`, then no proper `n`-coloring of `G` is
finitely frozen. -/
theorem not_isFinitelyFrozen_of_gt_half_degree_add_isoperimetric
    {G : SimpleGraph V} [Nonempty V] [G.LocallyFinite] {Δ n : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ)
    (hn : (Δ : ℝ) / 2 + G.infEdgeIsoperimetricConst / 2 + 1 < (n : ℝ))
    (c : G.Coloring (Fin n)) : ¬ c.IsFinitelyFrozen := by
  intro hc
  have hie_nonneg : 0 ≤ G.infEdgeIsoperimetricConst := G.infEdgeIsoperimetricConst_nonneg
  have h1n : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    exact_mod_cast this.le
  have hlb : 2 * ((n : ℝ) - 1) - (Δ : ℝ) ≤ G.infEdgeIsoperimetricConst := by
    refine G.le_infEdgeIsoperimetricConst fun F hF ↦ ?_
    have hreal : (2 * (n - 1) * F.card : ℝ) ≤
        (Δ : ℝ) * (F.card : ℝ) + ((G.edgeBoundarySet (F : Set V)).ncard : ℝ) := by
      exact_mod_cast hc.two_mul_pred_card_le hΔ F
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) h1n
    have hreal' : 2 * ((n : ℝ) - 1) * (F.card : ℝ) ≤
        (Δ : ℝ) * (F.card : ℝ) + ((G.edgeBoundarySet (F : Set V)).ncard : ℝ) := by
      simpa [hsub] using hreal
    rw [le_div_iff₀ (Nat.cast_pos.mpr hF.card_pos)]
    linarith
  linarith

end KempeNonexistence

/-! ### 4. Bounded-Degree Greedy Extension of Partial Proper Colorings -/

section GreedyExtension

variable {V : Type*}

private lemma exists_finset_extend_of_subset [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {Δ n : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hn : Δ + 1 ≤ n)
    (F : Finset V) (p : V → Fin n)
    (hp : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → p u ≠ p v) :
    ∀ k : ℕ, ∀ S : Finset V, F ⊆ S → (S \ F).card = k →
      ∃ q : V → Fin n,
        (∀ v ∈ F, q v = p v) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → q u ≠ q v) := by
  intro k
  induction k with
  | zero =>
    intro S _ hcard
    have hSF : S ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    exact ⟨p, fun _ _ ↦ rfl, fun u hu v hv hadj ↦ hp u (hSF hu) v (hSF hv) hadj⟩
  | succ k ih =>
    intro S hFS hcard
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S \ F).card)
    rcases Finset.mem_sdiff.mp hw with ⟨_, hwF⟩
    let S' : Finset V := S.erase w
    have hFS' : F ⊆ S' := fun v hv ↦ Finset.mem_erase.mpr ⟨fun hvw ↦ hwF (hvw ▸ hv), hFS hv⟩
    have hdiff : S' \ F = (S \ F).erase w := by
      ext x; simp only [S', Finset.mem_sdiff, Finset.mem_erase]; tauto
    obtain ⟨q', hq'F, hq'S'⟩ :=
      ih S' hFS' (by rw [hdiff, Finset.card_erase_of_mem hw, hcard]; omega)
    let used : Finset (Fin n) := (G.neighborFinset w).image q'
    have hused_lt : used.card < (Finset.univ : Finset (Fin n)).card := by
      calc used.card ≤ (G.neighborFinset w).card := Finset.card_image_le
        _ = G.degree w := G.card_neighborFinset_eq_degree w
        _ ≤ Δ := hΔ w
        _ < n := by omega
        _ = (Finset.univ : Finset (Fin n)).card := by simp
    have hfree : (Finset.univ \ used).Nonempty :=
      Finset.nonempty_of_ne_empty fun hemp ↦
        (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).not_gt hused_lt
    obtain ⟨a, ha⟩ := hfree
    have ha_notMem : a ∉ used := (Finset.mem_sdiff.mp ha).2
    refine ⟨Function.update q' w a, fun v hv ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
    · rw [Function.update_of_ne (show v ≠ w from fun hvw ↦ hwF (hvw ▸ hv)), hq'F v hv]
    · by_cases huw : u = w <;> by_cases hvw : v = w
      · exact (G.irrefl (huw ▸ hvw ▸ hadj)).elim
      · rw [huw, Function.update_self, Function.update_of_ne hvw]
        intro hEq
        exact ha_notMem (Finset.mem_image.mpr
          ⟨v, (mem_neighborFinset G w v).mpr (huw ▸ hadj), hEq.symm⟩)
      · rw [hvw, Function.update_of_ne huw, Function.update_self]
        intro hEq
        exact ha_notMem (Finset.mem_image.mpr
          ⟨u, (mem_neighborFinset G w u).mpr (hvw ▸ hadj.symm), hEq⟩)
      · rw [Function.update_of_ne huw, Function.update_of_ne hvw]
        exact hq'S' u (Finset.mem_erase.mpr ⟨huw, hu⟩) v (Finset.mem_erase.mpr ⟨hvw, hv⟩) hadj

/-- **Finite greedy extension of partial proper colorings**: on a locally finite graph of maximum
degree at most `Δ`, any proper `n`-coloring (`Δ + 1 ≤ n`) on a finite set `F` extends to a proper
coloring on `F ∪ S` for every finite set `S`. -/
theorem exists_finset_extend_of_degree_le
    {G : SimpleGraph V} [G.LocallyFinite] {Δ n : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hn : Δ + 1 ≤ n)
    (F S : Finset V) (p : V → Fin n)
    (hp : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → p u ≠ p v) :
    ∃ q : V → Fin n,
      (∀ v ∈ F, q v = p v) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → q u ≠ q v) := by
  classical
  obtain ⟨q, hqF, hqU⟩ := exists_finset_extend_of_subset hΔ hn F p hp ((F ∪ S) \ F).card (F ∪ S)
    Finset.subset_union_left rfl
  exact ⟨q, hqF, fun u hu v hv hadj ↦
    hqU u (Finset.mem_union_right F hu) v (Finset.mem_union_right F hv) hadj⟩

/-- **Global bounded-degree extension of partial proper colorings**: on any locally finite graph
of maximum degree at most `Δ` with `Δ + 1 ≤ n`, every partial proper `n`-coloring on a finite set
`F` extends to a global proper coloring `c : G.Coloring (Fin n)`. -/
theorem exists_coloring_extend_of_degree_le
    {G : SimpleGraph V} [G.LocallyFinite] {Δ n : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hn : Δ + 1 ≤ n)
    (F : Finset V) (p : V → Fin n)
    (hp : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → p u ≠ p v) :
    ∃ c : G.Coloring (Fin n), ∀ v ∈ F, c v = p v := by
  classical
  let K : Finset V → Set (V → Fin n) := fun S ↦
    {q : V → Fin n | (∀ v ∈ F, q v = p v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → q u ≠ q v}
  have hdir : Directed (· ⊇ ·) K := fun S₁ S₂ ↦
    ⟨S₁ ∪ S₂,
      fun _ ⟨hqF, hqU⟩ ↦ ⟨hqF, fun u hu v hv ↦
        hqU u (Finset.mem_union_left S₂ hu) v (Finset.mem_union_left S₂ hv)⟩,
      fun _ ⟨hqF, hqU⟩ ↦ ⟨hqF, fun u hu v hv ↦
        hqU u (Finset.mem_union_right S₁ hu) v (Finset.mem_union_right S₁ hv)⟩⟩
  have hclosed : ∀ S : Finset V, IsClosed (K S) := fun S ↦ by
    have hKeq : K S =
        (⋂ v ∈ F, {q : V → Fin n | q v = p v}) ∩
        (⋂ u ∈ S, ⋂ v ∈ S, ⋂ (_ : G.Adj u v), {q : V → Fin n | q u ≠ q v}) := by
      ext q; simp [K]
    rw [hKeq]
    refine IsClosed.inter
      (isClosed_biInter fun v _ ↦ isClosed_eq (continuous_apply v) continuous_const)
      (isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦ isClosed_iInter fun _ ↦ ?_)
    have hpre : {q : V → Fin n | q u ≠ q v} =
        (fun q : V → Fin n ↦ (q u, q v)) ⁻¹' {x : Fin n × Fin n | x.1 ≠ x.2} := rfl
    rw [hpre]
    exact (isClosed_discrete _).preimage ((continuous_apply u).prodMk (continuous_apply v))
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir
    (fun S ↦ exists_finset_extend_of_degree_le hΔ hn F S p hp)
    (fun S ↦ (hclosed S).isCompact) hclosed
  rw [Set.mem_iInter] at hq
  refine ⟨Coloring.mk q fun {u v} hadj ↦ ?_, (hq ∅).1⟩
  exact (hq {u, v}).2 u (Finset.mem_insert_self u {v}) v
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hadj

end GreedyExtension

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- On `completeGraph (Fin 2)`, the tautological `2`-coloring is NOT finitely frozen (swapping the
two colors on `Finset.univ` yields a distinct proper coloring). -/
theorem Coloring.not_isFinitelyFrozen_selfColoring_completeGraph_fin_two :
    ¬ ((completeGraph (Fin 2)).selfColoring).IsFinitelyFrozen := by
  intro hc
  let c' : (completeGraph (Fin 2)).Coloring (Fin 2) :=
    Coloring.mk (fun v : Fin 2 ↦ 1 - v) fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all
  have hEq : c' = (completeGraph (Fin 2)).selfColoring :=
    hc c' ⟨Finset.univ, fun v hv ↦ (hv (Finset.mem_univ v)).elim⟩
  exact absurd (DFunLike.congr_fun hEq 0) (by decide)

/-- Separation witness on `[Nontrivial (Fin 2)]`: single-vertex frozenness (`Coloring.IsFrozen`)
does NOT imply finite frozenness (`Coloring.IsFinitelyFrozen`). -/
theorem exists_isFrozen_not_isFinitelyFrozen_completeGraph_fin_two :
    Nontrivial (Fin 2) ∧
      ∃ c : (completeGraph (Fin 2)).Coloring (Fin 2), c.IsFrozen ∧ ¬ c.IsFinitelyFrozen :=
  ⟨inferInstance, (completeGraph (Fin 2)).selfColoring,
    Coloring.isFrozen_selfColoring_completeGraph (Fin 2),
    Coloring.not_isFinitelyFrozen_selfColoring_completeGraph_fin_two⟩

/-- The bi-infinite path `SimpleGraph.addCayley ({(1 : ℤ)} : Set ℤ)` is locally finite. -/
local instance instLocallyFiniteAddCayleyIntSingletonOne :
    (addCayley ({(1 : ℤ)} : Set ℤ)).LocallyFinite := fun a ↦
  Fintype.ofFinset {a - 1, a + 1} fun b ↦ by
    simp only [mem_neighborSet, addCayley_adj, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Every vertex in `SimpleGraph.addCayley ({(1 : ℤ)} : Set ℤ)` has degree `2`. -/
theorem degree_addCayley_int_singleton_one (a : ℤ) :
    (addCayley ({(1 : ℤ)} : Set ℤ)).degree a = 2 := by
  have hnf : (addCayley ({(1 : ℤ)} : Set ℤ)).neighborFinset a = {a - 1, a + 1} := by
    ext b
    simp only [mem_neighborFinset, addCayley_adj, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair (by omega)]

private lemma addCayley_int_singleton_one_reachable_add_nat (a : ℤ) :
    ∀ k : ℕ, (addCayley ({(1 : ℤ)} : Set ℤ)).Reachable a (a + k)
  | 0 => by simp
  | k + 1 =>
    (addCayley_int_singleton_one_reachable_add_nat a k).trans <|
      (show (addCayley ({(1 : ℤ)} : Set ℤ)).Adj (a + k) (a + (k + 1 : ℕ)) by
        rw [addCayley_adj]
        refine ⟨by omega, Or.inl ?_⟩
        simp only [Set.mem_singleton_iff]; omega).reachable

private lemma connected_addCayley_int_singleton_one :
    (addCayley ({(1 : ℤ)} : Set ℤ)).Connected := by
  refine Connected.mk fun u v ↦ ?_
  by_cases huv : u ≤ v
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr huv)
    rw [show v = u + k by omega]
    exact addCayley_int_singleton_one_reachable_add_nat u k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge huv))
    rw [show u = v + k by omega]
    exact (addCayley_int_singleton_one_reachable_add_nat v k).symm

/-- The bi-infinite path `SimpleGraph.addCayley ({(1 : ℤ)} : Set ℤ)` has edge-isoperimetric
constant `0`. -/
theorem infEdgeIsoperimetricConst_addCayley_int_singleton_one :
    (addCayley ({(1 : ℤ)} : Set ℤ)).infEdgeIsoperimetricConst = 0 := by
  let G := addCayley ({(1 : ℤ)} : Set ℤ)
  let F : ℕ → Finset ℤ := fun m ↦ Finset.Icc (0 : ℤ) (m : ℤ)
  have hFne : ∀ m : ℕ, (F m).Nonempty := fun m ↦
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg m⟩⟩
  have hcard : ∀ m : ℕ, (F m).card = m + 1 := fun m ↦ by
    simp only [F, Int.card_Icc, sub_zero]; omega
  have hbd_le : ∀ m : ℕ, (G.edgeBoundarySet (F m : Set ℤ)).ncard ≤ 2 := fun m ↦ by
    let T : Set (Sym2 ℤ) := {s((0 : ℤ), (-1 : ℤ)), s((m : ℤ), (m : ℤ) + 1)}
    have hsub : G.edgeBoundarySet (F m : Set ℤ) ⊆ T := by
      intro e he
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      rw [mem_edgeBoundarySet_mk] at huv
      rcases huv with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ <;>
        (simp only [G, addCayley_adj, Set.mem_singleton_iff] at hadj
         simp only [F, Finset.mem_coe, Finset.mem_Icc] at hu hv
         simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
         rcases hadj.2 with h1 | h1)
      · right; rw [show u = m by omega, show v = m + 1 by omega]
      · left; rw [show u = 0 by omega, show v = -1 by omega]
      · left; rw [show v = 0 by omega, show u = -1 by omega, Sym2.eq_swap]
      · right; rw [show v = m by omega, show u = m + 1 by omega, Sym2.eq_swap]
    calc (G.edgeBoundarySet (F m : Set ℤ)).ncard
        ≤ T.ncard := Set.ncard_le_ncard hsub (Set.toFinite T)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  refine G.infEdgeIsoperimetricConst_eq_zero_of_tendsto hFne ?_
  refine squeeze_zero (g := fun m : ℕ ↦ (2 : ℝ) / ((m + 1 : ℕ) : ℝ))
    (fun m ↦ by positivity) (fun m ↦ ?_) ?_
  · rw [hcard m]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbd_le m)) (by positivity)
  · exact (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)

/-- The alternating `2`-coloring of the bi-infinite path
`SimpleGraph.addCayley ({(1 : ℤ)} : Set ℤ)`: even integers receive `0`, odd integers receive `1`. -/
def alternatingColoringAddCayleyInt :
    (addCayley ({(1 : ℤ)} : Set ℤ)).Coloring (Fin 2) :=
  Coloring.mk (fun z : ℤ ↦ if Even z then 0 else 1) fun {u v} huv ↦ by
    rw [addCayley_adj] at huv
    simp only [Set.mem_singleton_iff] at huv
    rcases huv.2 with h | h
    · have hv : v = u + 1 := by omega
      simp only [hv, Int.even_add_one]
      split_ifs <;> simp_all
    · have hu : u = v + 1 := by omega
      simp only [hu, Int.even_add_one]
      split_ifs <;> simp_all

/-- Definitional expansion of `SimpleGraph.alternatingColoringAddCayleyInt`. -/
theorem alternatingColoringAddCayleyInt_def :
    alternatingColoringAddCayleyInt =
      Coloring.mk (fun z : ℤ ↦ if Even z then 0 else 1) (fun {u v} huv ↦ by
        rw [addCayley_adj] at huv
        simp only [Set.mem_singleton_iff] at huv
        rcases huv.2 with h | h
        · have hv : v = u + 1 := by omega
          simp only [hv, Int.even_add_one]
          split_ifs <;> simp_all
        · have hu : u = v + 1 := by omega
          simp only [hu, Int.even_add_one]
          split_ifs <;> simp_all) :=
  rfl

/-- Evaluation of `SimpleGraph.alternatingColoringAddCayleyInt` at an integer vertex. -/
@[simp, grind =]
theorem alternatingColoringAddCayleyInt_apply (z : ℤ) :
    alternatingColoringAddCayleyInt z = if Even z then 0 else 1 := rfl

/-- Positive witness on the bi-infinite path `ℤ`: the alternating `2`-coloring is finitely
frozen. -/
theorem isFinitelyFrozen_alternatingColoringAddCayleyInt :
    alternatingColoringAddCayleyInt.IsFinitelyFrozen :=
  Coloring.isFinitelyFrozen_of_connected_infinite_fin_two
    connected_addCayley_int_singleton_one alternatingColoringAddCayleyInt

/-- Negative witness on the bi-infinite path `ℤ`: for every `n ≥ 3`, no proper `n`-coloring is
finitely frozen (sharp against the `2`-coloring positive witness). -/
theorem not_isFinitelyFrozen_addCayley_int_singleton_one {n : ℕ} (hn : 3 ≤ n)
    (c : (addCayley ({(1 : ℤ)} : Set ℤ)).Coloring (Fin n)) : ¬ c.IsFinitelyFrozen := by
  refine not_isFinitelyFrozen_of_gt_half_degree_add_isoperimetric (Δ := 2)
    (fun a ↦ (degree_addCayley_int_singleton_one a).le) ?_ c
  rw [infEdgeIsoperimetricConst_addCayley_int_singleton_one]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end Witnesses

end SimpleGraph
