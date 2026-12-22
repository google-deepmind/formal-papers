module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import PaperLib.Topology.Path.Arc

/-!
# Topological Graph Drawings, Crossing Numbers, and the Crossing Lemma

Develops good and simple (general-position) topological drawings of simple graphs in `ℂ` directly
on the canonical carrier `(ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v))` shared
with `SimpleGraph.IsPlanarDrawing`, defines pair-crossing and classical topological crossing
numbers, proves their equivalence with `SimpleGraph.IsTopologicallyPlanar`, establishes existence
via unit-circle straight-line chord drawings, proves greedy edge-deletion planarity reduction and
exact $K_4$/$K_5$ crossing numbers under standard Lean axioms, and derives linear crossing lower
bounds and the
Ajtai–Chvátal–Newborn–Szemerédi–Leighton Crossing Lemma under standard Lean axioms from
`SimpleGraph.IsTopologicallyPlanar.satisfiesEulerPlanarBound`.

## Main declarations

- Good drawings, crossings, and pair-crossing number (under standard Lean axioms):
  `SimpleGraph.IsGoodDrawing`,
  `SimpleGraph.isGoodDrawing_def`, `SimpleGraph.isGoodDrawing_iff`,
  `SimpleGraph.IsGoodDrawing.mono`, `SimpleGraph.IsGoodDrawing.comap`,
  `SimpleGraph.IsGoodDrawing.induce`, `SimpleGraph.IsGoodDrawing.comap_copy`,
  `SimpleGraph.IsPlanarDrawing.isGoodDrawing`, `SimpleGraph.EdgePairCrosses`,
  `SimpleGraph.edgePairCrosses_def`, `SimpleGraph.edgePairCrosses_iff`,
  `SimpleGraph.IsGoodDrawing.edgePairCrosses_mk_iff`,
  `SimpleGraph.IsGoodDrawing.disjoint_of_edgePairCrosses`,
  `SimpleGraph.IsGoodDrawing.ncard_endpoints_of_edgePairCrosses`,
  `SimpleGraph.pairCrossingCount`, `SimpleGraph.pairCrossingNumber`,
  `SimpleGraph.unitCirclePoint`, `SimpleGraph.isGoodDrawing_segment_of_norm_eq_one`,
  `SimpleGraph.exists_isGoodDrawing`, `SimpleGraph.exists_isGoodDrawing_pairCrossingCount_eq`,
  `SimpleGraph.isTopologicallyPlanar_iff_pairCrossingNumber_eq_zero`.
- Simple drawings and classical crossing number (under standard Lean axioms):
  `SimpleGraph.IsSimpleDrawing`,
  `SimpleGraph.isSimpleDrawing_def`, `SimpleGraph.isSimpleDrawing_iff`,
  `SimpleGraph.IsPlanarDrawing.isSimpleDrawing`, `SimpleGraph.exists_isSimpleDrawing`,
  `SimpleGraph.crossingCount`, `SimpleGraph.topologicalCrossingNumber`,
  `SimpleGraph.exists_isSimpleDrawing_crossingCount_eq`,
  `SimpleGraph.pairCrossingNumber_le_topologicalCrossingNumber`,
  `SimpleGraph.isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero`.
- Planarity reduction and witnesses under standard Lean axioms:
  `SimpleGraph.exists_le_isTopologicallyPlanar_of_isGoodDrawing`,
  `SimpleGraph.exists_le_isTopologicallyPlanar_ncard_edgeSet`,
  `SimpleGraph.pairCrossingNumber_completeGraph_fin4_eq_zero`,
  `SimpleGraph.topologicalCrossingNumber_completeGraph_fin4_eq_zero`,
  `SimpleGraph.one_le_pairCrossingNumber_completeGraph_fin5`,
  `SimpleGraph.one_le_topologicalCrossingNumber_completeGraph_fin5`,
  `SimpleGraph.pairCrossingNumber_completeGraph_fin5`,
  `SimpleGraph.topologicalCrossingNumber_completeGraph_fin5`, and `[Nontrivial]` witnesses for
  `IsGoodDrawing`, `IsSimpleDrawing`, and `EdgePairCrosses`.
- Linear crossing bounds and Crossing Lemma (under standard Lean axioms):
  `SimpleGraph.ncard_edgeSet_add_six_le_pairCrossingNumber`,
  `SimpleGraph.ncard_edgeSet_le_pairCrossingNumber_add_three_mul`,
  `SimpleGraph.sub_three_mul_le_pairCrossingNumber`,
  `SimpleGraph.sub_three_mul_add_six_le_pairCrossingNumber`,
  `SimpleGraph.ncard_edgeSet_le_topologicalCrossingNumber_add`,
  `SimpleGraph.ncard_edgeSet_add_six_le_topologicalCrossingNumber`,
  `SimpleGraph.sub_three_mul_le_topologicalCrossingNumber`,
  `SimpleGraph.sub_three_mul_add_six_le_topologicalCrossingNumber`,
  `SimpleGraph.bernoulli_pairCrossingNumber_ineq`,
  `SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber`,
  `SimpleGraph.ncard_edgeSet_pow_three_le_topologicalCrossingNumber`,
  `SimpleGraph.cast_ncard_edgeSet_pow_three_le_topologicalCrossingNumber`,
  `SimpleGraph.div_le_pairCrossingNumber`, `SimpleGraph.div_le_topologicalCrossingNumber`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set
open scoped unitInterval

/-! ### 1. Good Topological Drawings, Edge-Pair Crossings, and Pair-Crossing Number -/

section GoodDrawings

variable {V W : Type*}

/-- A **good topological drawing** of `G` in `ℂ` consists of an injective placement `ν : V → ℂ`
and injective, reversal-symmetric paths `γ h : Path (ν u) (ν v)` whose open interiors avoid all
placed vertices and are pairwise disjoint across distinct incident edges. -/
def IsGoodDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

/-- Definitional expansion of `SimpleGraph.IsGoodDrawing`. -/
theorem isGoodDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.IsGoodDrawing ν γ = (Injective ν ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
        s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
          Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)) := rfl

@[simp, grind =]
theorem isGoodDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsGoodDrawing ν γ ↔ Injective ν ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
        s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
          Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := Iff.rfl

section GoodDrawingAccessors

variable {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- Vertex placement injectivity in a good drawing. -/
theorem IsGoodDrawing.injective_vertex (hD : G.IsGoodDrawing ν γ) : Injective ν := hD.1

/-- Edge-arc injectivity in a good drawing. -/
theorem IsGoodDrawing.injective_arc (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    Injective (γ h) := hD.2.1 h

/-- Reversal symmetry of closed edge-arc traces in a good drawing. -/
theorem IsGoodDrawing.range_symm (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    range (γ h.symm) = range (γ h) := hD.2.2.1 h

/-- Reversal symmetry of open edge-arc interiors in a good drawing. -/
theorem IsGoodDrawing.image_Ioo_symm (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    γ h.symm '' Ioo (0 : I) 1 = γ h '' Ioo (0 : I) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h.symm),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h), hD.range_symm h,
    pair_comm]

/-- Open edge-arc interiors in a good drawing depend only on the unordered edge. -/
theorem IsGoodDrawing.image_Ioo_eq_of_mk_eq (hD : G.IsGoodDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (heq : s(u, v) = s(u', v')) :
    γ h '' Ioo (0 : I) 1 = γ h' '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hD.image_Ioo_symm h).symm

/-- No placed vertex lies in any open edge interior of a good drawing. -/
theorem IsGoodDrawing.vertex_notMem_image_Ioo (hD : G.IsGoodDrawing ν γ) {u v : V}
    (h : G.Adj u v) (w : V) : ν w ∉ γ h '' Ioo (0 : I) 1 := hD.2.2.2.1 h w

/-- Distinct incident edges in a good drawing have disjoint open interiors. -/
theorem IsGoodDrawing.disjoint_image_Ioo_of_incident (hD : G.IsGoodDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    (hinc : ∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) :
    Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := hD.2.2.2.2 h h' hne hinc

/-- Every topological planar drawing is a good topological drawing. -/
theorem IsPlanarDrawing.isGoodDrawing (hD : G.IsPlanarDrawing ν γ) : G.IsGoodDrawing ν γ :=
  ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc h, fun _ _ h ↦ hD.range_symm h,
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h w,
    fun _ _ _ _ h h' hne _ ↦ hD.disjoint_image_Ioo h h' hne⟩

/-- Restricting a good drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsGoodDrawing.mono {H : SimpleGraph V} (hle : H ≤ G) (hD : G.IsGoodDrawing ν γ) :
    H.IsGoodDrawing ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc (hle h), fun _ _ h ↦ hD.range_symm (hle h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (hle h) w,
    fun _ _ _ _ h h' hne hinc ↦ hD.disjoint_image_Ioo_of_incident (hle h) (hle h') hne hinc⟩

/-- Pulling a good drawing of `G` back along an injective map `f : W → V`. -/
theorem IsGoodDrawing.comap (hD : G.IsGoodDrawing ν γ) {f : W → V} (hf : Injective f) :
    (G.comap f).IsGoodDrawing (ν ∘ f) (fun _ _ h ↦ γ h) := by
  refine ⟨hD.injective_vertex.comp hf, fun _ _ h ↦ hD.injective_arc h,
    fun _ _ h ↦ hD.range_symm h, fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h (f w), ?_⟩
  intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
  refine hD.disjoint_image_Ioo_of_incident h h' (fun heq ↦ hne ?_)
    ⟨f w, by simpa using Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩,
      by simpa using Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

/-- Restricting a good drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsGoodDrawing.induce (hD : G.IsGoodDrawing ν γ) (s : Set V) :
    (G.induce s).IsGoodDrawing (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
  hD.comap Subtype.val_injective

/-- Pulling a good drawing of `G` back along a subgraph copy `f : Copy H G`. -/
theorem IsGoodDrawing.comap_copy {H : SimpleGraph W} (f : Copy H G) (hD : G.IsGoodDrawing ν γ) :
    H.IsGoodDrawing (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) :=
  (hD.comap f.injective).mono fun _ _ h ↦ f.toHom.map_adj h

end GoodDrawingAccessors

/-- Symmetric crossing relation on unordered pairs of edges of `G` in a drawing `(ν, γ)`. -/
def EdgePairCrosses (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty

/-- Definitional expansion of `SimpleGraph.EdgePairCrosses`. -/
theorem edgePairCrosses_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) :
    G.EdgePairCrosses ν γ p = (∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty) := rfl

@[simp, grind =]
theorem edgePairCrosses_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {p : Sym2 (Sym2 V)} :
    G.EdgePairCrosses ν γ p ↔ ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty := Iff.rfl

/-- Characterization of `EdgePairCrosses` on explicit edge pairs in a good drawing. -/
theorem IsGoodDrawing.edgePairCrosses_mk_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') :
    G.EdgePairCrosses ν γ s(s(u, v), s(u', v')) ↔ s(u, v) ≠ s(u', v') ∧
      ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty := by
  refine ⟨?_, fun ⟨hne, hint⟩ ↦ ⟨u, v, u', v', h, h', rfl, hne, hint⟩⟩
  rintro ⟨a, b, c, d, hab, hcd, hp, hne, hint⟩
  rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨by rwa [← h1, ← h2] at hne, ?_⟩
    rwa [hD.image_Ioo_eq_of_mk_eq h hab h1, hD.image_Ioo_eq_of_mk_eq h' hcd h2]
  · refine ⟨by rwa [← h1, ← h2, ne_comm] at hne, ?_⟩
    rw [hD.image_Ioo_eq_of_mk_eq h hcd h1, hD.image_Ioo_eq_of_mk_eq h' hab h2, inter_comm]
    exact hint

/-- In a good drawing of `G`, any two crossing edges have disjoint endpoint sets. -/
theorem IsGoodDrawing.disjoint_of_edgePairCrosses {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgePairCrosses ν γ s(e₁, e₂)) (w : V) :
    ¬ (w ∈ e₁ ∧ w ∈ e₂) := by
  rintro ⟨hw₁, hw₂⟩
  obtain ⟨u, v, u', v', h, h', hp, hne, hint⟩ := hcross
  have hinc : ∃ x : V, x ∈ s(u, v) ∧ x ∈ s(u', v') := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, hw₁, hw₂⟩
    · exact ⟨w, hw₂, hw₁⟩
  exact Set.not_nonempty_empty
    (Set.disjoint_iff_inter_eq_empty.mp (hD.disjoint_image_Ioo_of_incident h h' hne hinc) ▸ hint)

/-- In a good drawing of `G`, the union of endpoints of any crossing edge pair has size `4`. -/
theorem IsGoodDrawing.ncard_endpoints_of_edgePairCrosses {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgePairCrosses ν γ s(e₁, e₂)) :
    {w : V | w ∈ e₁ ∨ w ∈ e₂}.ncard = 4 := by
  classical
  have hdisj := hD.disjoint_of_edgePairCrosses hcross
  obtain ⟨u, v, u', v', h, h', hp, -, -⟩ := hcross
  have he : e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, h'⟩
    · exact ⟨h', h⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := G.ne_of_adj he.1; have hcd : c ≠ d := G.ne_of_adj he.2
  have hac : a ≠ c := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_left c d⟩
  have had : a ≠ d := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_right c d⟩
  have hbc : b ≠ c := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_left c d⟩
  have hbd : b ≠ d := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_right c d⟩
  have hset : {w : V | w ∈ s(a, b) ∨ w ∈ s(c, d)} = ({a, b, c, d} : Finset V) := by
    ext w; simp [or_assoc]
  rw [hset, Set.ncard_coe_finset]; simp [hab, hac, had, hbc, hbd, hcd]

/-- Number of unordered pairs of distinct edges of `G` whose open interior arcs intersect. -/
noncomputable def pairCrossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p}.ncard

/-- Definitional expansion of `SimpleGraph.pairCrossingCount`. -/
theorem pairCrossingCount_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.pairCrossingCount ν γ = {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p}.ncard := rfl

@[simp]
theorem pairCrossingCount_bot (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, (⊥ : SimpleGraph V).Adj u v → _root_.Path (ν u) (ν v)) :
    (⊥ : SimpleGraph V).pairCrossingCount ν γ = 0 := by simp [pairCrossingCount]

/-- Pairwise disjoint open edge interiors imply `pairCrossingCount = 0`. -/
theorem pairCrossingCount_eq_zero_of_disjoint (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (hdisj : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'), s(u, v) ≠ s(u', v') →
      Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)) :
    G.pairCrossingCount ν γ = 0 := by
  have hempty : {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨u, v, u', v', h, h', -, hne, hint⟩
    exact Set.not_nonempty_empty (Set.disjoint_iff_inter_eq_empty.mp (hdisj h h' hne) ▸ hint)
  rw [pairCrossingCount, hempty, Set.ncard_empty]

/-- On a finite vertex type, `pairCrossingCount = 0` iff distinct edges have disjoint interiors. -/
theorem pairCrossingCount_eq_zero_iff [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.pairCrossingCount ν γ = 0 ↔
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'), s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := by
  refine ⟨fun h0 u v u' v' h h' hne ↦ ?_, G.pairCrossingCount_eq_zero_of_disjoint ν γ⟩
  have hempty := (Set.ncard_eq_zero (s := {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p})).mp h0
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hint
  have hmem : s(s(u, v), s(u', v')) ∈ {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} :=
    ⟨u, v, u', v', h, h', rfl, hne, hint⟩
  rw [hempty] at hmem; exact hmem

/-- On a finite vertex type, a good drawing is planar iff its pair-crossing count is `0`. -/
theorem IsGoodDrawing.isPlanarDrawing_iff_pairCrossingCount_eq_zero [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsGoodDrawing ν γ) :
    G.IsPlanarDrawing ν γ ↔ G.pairCrossingCount ν γ = 0 := by
  rw [pairCrossingCount_eq_zero_iff]
  exact ⟨fun hP _ _ _ _ h h' hne ↦ hP.disjoint_image_Ioo h h' hne, fun hdisj ↦
    isPlanarDrawing_iff.mpr ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc h,
      fun _ _ h ↦ hD.range_symm h, fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h w, hdisj⟩⟩

/-- **Pair-crossing number** $\mathrm{cr}_{\mathrm{pair}}(G) \in \mathbb{N}$ of `G`, defined as the
infimum of `G.pairCrossingCount ν γ` over all good topological drawings `(ν, γ)` in `ℂ`. -/
noncomputable def pairCrossingNumber (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = c}

/-- Definitional expansion of `SimpleGraph.pairCrossingNumber`. -/
theorem pairCrossingNumber_def (G : SimpleGraph V) :
    G.pairCrossingNumber =
      sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = c} := rfl

/-- `G.pairCrossingNumber` is at most `G.pairCrossingCount ν γ` for any good drawing `(ν, γ)`. -/
theorem IsGoodDrawing.pairCrossingNumber_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    G.pairCrossingNumber ≤ G.pairCrossingCount ν γ := Nat.sInf_le ⟨ν, γ, hD, rfl⟩

@[simp]
theorem pairCrossingNumber_bot : (⊥ : SimpleGraph V).pairCrossingNumber = 0 := by
  rw [pairCrossingNumber, Nat.sInf_eq_zero, or_iff_not_imp_right]
  intro hne; obtain ⟨_, ν, γ, hD, _⟩ := Set.ne_empty_iff_nonempty.mp hne
  exact ⟨ν, γ, hD, by simp⟩

end GoodDrawings

/-! ### 2. Unit-Circle Straight-Line Chord Drawings and Planarity Equivalence -/

section UnitCircleDrawings

variable {V : Type*}

/-- Rational stereographic parameterization $t \mapsto \frac{1 - t^2}{1 + t^2} +
\frac{2t}{1 + t^2} i$ of the unit circle $S^1 \subseteq \mathbb{C}$. -/
noncomputable def unitCirclePoint (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

/-- Definitional expansion of `SimpleGraph.unitCirclePoint`. -/
theorem unitCirclePoint_def (t : ℝ) :
    unitCirclePoint t = ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ := rfl

@[simp, grind =]
theorem unitCirclePoint_re (t : ℝ) : (unitCirclePoint t).re = (1 - t ^ 2) / (1 + t ^ 2) := rfl

@[simp, grind =]
theorem unitCirclePoint_im (t : ℝ) : (unitCirclePoint t).im = 2 * t / (1 + t ^ 2) := rfl

@[simp]
theorem norm_unitCirclePoint (t : ℝ) : ‖unitCirclePoint t‖ = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : ‖unitCirclePoint t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [unitCirclePoint_re, unitCirclePoint_im]
    field_simp; ring
  nlinarith [norm_nonneg (unitCirclePoint t)]

/-- The stereographic parameterization `SimpleGraph.unitCirclePoint` is injective on `ℝ`. -/
theorem unitCirclePoint_injective : Injective unitCirclePoint := by
  intro s t h
  have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
  simp only [unitCirclePoint_re, unitCirclePoint_im] at h0 h1
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp at h0 h1
  rcases mul_eq_zero.mp (show (s - t) * (s + t) = 0 by linarith) with hst | hst
  · linarith
  · have : s = -t := by linarith
    subst this; nlinarith

private lemma mem_segment_image_Ioo_iff (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma segment_image_Ioo_symm (p q : ℂ) :
    _root_.Path.segment p q '' Ioo (0 : I) 1 = _root_.Path.segment q p '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_segment_image_Ioo_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩ <;>
    rwa [sub_sub_cancel, add_comm]

private lemma segment_image_Ioo_eq_of_mk_eq {ν : V → ℂ} {u v u' v' : V}
    (heq : s(u, v) = s(u', v')) :
    _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
      _root_.Path.segment (ν u') (ν v') '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_image_Ioo_symm (ν u) (ν v)

private lemma norm_sq_affine_comb (p q : ℂ) (t : ℝ) :
    ‖(1 - t) • p + t • q‖ ^ 2 =
      (1 - t) * ‖p‖ ^ 2 + t * ‖q‖ ^ 2 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_lt_one_of_norm_eq_one_ioo {p q : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - t) • p + t • q‖ < 1 := by
  have hdiff : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hpq)
  have htpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq : ‖(1 - t) • p + t • q‖ ^ 2 < 1 := by rw [norm_sq_affine_comb, hp, hq]; nlinarith
  nlinarith [norm_nonneg ((1 - t) • p + t • q)]

private lemma mem_pair_of_norm_eq_one_affine_comb {p q r : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hpq : p ≠ q)
    (hr_eq : (1 - t) • p + t • q = r) : r = p ∨ r = q := by
  have hdiff : ‖p - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  have hsq : t * (1 - t) * ‖p - q‖ ^ 2 = 0 := by
    have h := norm_sq_affine_comb p q t; rw [hr_eq, hr, hp, hq] at h; linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hdiff) with rfl | h1
  · exact Or.inl (by simpa using hr_eq.symm)
  · exact Or.inr (by simpa [show t = 1 by linarith] using hr_eq.symm)

private lemma disjoint_segment_image_Ioo_incident {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {v u w : V} (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    Disjoint (_root_.Path.segment (ν v) (ν u) '' Ioo (0 : I) 1)
      (_root_.Path.segment (ν v) (ν w) '' Ioo (0 : I) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rw [mem_segment_image_Ioo_iff] at hz₁ hz₂
  rcases hz₁ with ⟨s, hs, rfl⟩; rcases hz₂ with ⟨t, ht, heq⟩
  have hsub : s • (ν u - ν v) = t • (ν w - ν v) := by
    have h1 := congrArg (fun x ↦ x - ν v) heq
    calc s • (ν u - ν v) = (1 - s) • ν v + s • ν u - ν v := by module
      _ = (1 - t) • ν v + t • ν w - ν v := h1.symm
      _ = t • (ν w - ν v) := by module
  have hu_eq : (1 - s⁻¹ * t) • ν v + (s⁻¹ * t) • ν w = ν u := by
    have hsmul := congrArg (fun x ↦ s⁻¹ • x) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs.1), one_smul, smul_smul] at hsmul
    calc (1 - s⁻¹ * t) • ν v + (s⁻¹ * t) • ν w = ν v + (s⁻¹ * t) • (ν w - ν v) := by module
      _ = ν v + (ν u - ν v) := by rw [← hsmul]
      _ = ν u := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb (hnorm v) (hnorm w) (hnorm u) (hν.ne hvw) hu_eq with
    h1 | h2
  · exact hvu (hν h1).symm
  · exact huw (hν h2)

/-- Placing vertices injectively on `S¹ ⊆ ℂ` and drawing edges via `Path.segment` yields a good
topological drawing of `G`. -/
theorem isGoodDrawing_segment_of_norm_eq_one (G : SimpleGraph V) {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ v, ‖ν v‖ = 1) :
    G.IsGoodDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨hν, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne), ?_, ?_, ?_⟩
  · intro _ _ _; dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w hmem
    rcases (mem_segment_image_Ioo_iff (ν u) (ν v) (ν w)).mp hmem with ⟨t, ht, htw⟩
    have hlt := norm_lt_one_of_norm_eq_one_ioo (hnorm u) (hnorm v) (hν.ne h.ne) ht
    rw [htw, hnorm w] at hlt; exact lt_irrefl 1 hlt
  · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hw₁; obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw₂
    rw [segment_image_Ioo_eq_of_mk_eq ha, segment_image_Ioo_eq_of_mk_eq hb]
    have hwa : w ≠ a := fun hEq ↦ by subst hEq; exact h.ne (Sym2.mk_isDiag_iff.mp (by simp [ha]))
    have hwb : w ≠ b := fun hEq ↦ by subst hEq; exact h'.ne (Sym2.mk_isDiag_iff.mp (by simp [hb]))
    exact disjoint_segment_image_Ioo_incident hν hnorm hwa hwb
      fun hEq ↦ hne (ha.trans (hEq ▸ hb.symm))

/-- Every finite simple graph admits a good topological drawing in `ℂ`. -/
theorem exists_isGoodDrawing [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsGoodDrawing ν γ := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨fun v ↦ unitCirclePoint (e v : ℕ), fun u v _ ↦ _root_.Path.segment _ _,
    G.isGoodDrawing_segment_of_norm_eq_one ?_ (fun _ ↦ norm_unitCirclePoint _)⟩
  exact fun u v huv ↦ e.injective (Fin.ext (Nat.cast_injective (unitCirclePoint_injective huv)))

/-- Every finite simple graph admits a good drawing attaining its pair-crossing number. -/
theorem exists_isGoodDrawing_pairCrossingCount_eq [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = G.pairCrossingNumber := by
  obtain ⟨ν₀, γ₀, hD₀⟩ := G.exists_isGoodDrawing
  have hne : {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = c}.Nonempty := ⟨_, ν₀, γ₀, hD₀, rfl⟩
  exact Nat.sInf_mem hne

/-- On a finite vertex type, pair-crossing number is monotone under spanning subgraphs. -/
theorem pairCrossingNumber_mono [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.pairCrossingNumber ≤ G.pairCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
  rw [← hcount]
  refine (hD.mono hle).pairCrossingNumber_le.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro p ⟨u, v, u', v', h, h', rfl, hne, hint⟩
  exact ⟨u, v, u', v', hle h, hle h', rfl, hne, hint⟩

/-- **Planarity–zero pair-crossing equivalence**: a finite simple graph `G` is topologically planar
if and only if `G.pairCrossingNumber = 0`. -/
theorem isTopologicallyPlanar_iff_pairCrossingNumber_eq_zero [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ G.pairCrossingNumber = 0 := by
  refine ⟨fun hplan ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨ν, γ, hP⟩ := isTopologicallyPlanar_iff.mp hplan
    have hD := hP.isGoodDrawing
    have hc := (hD.isPlanarDrawing_iff_pairCrossingCount_eq_zero).mp hP
    exact Nat.eq_zero_of_le_zero (hc ▸ hD.pairCrossingNumber_le)
  · obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
    have hP := (hD.isPlanarDrawing_iff_pairCrossingCount_eq_zero).mpr (hcount.trans h0)
    exact hP.isTopologicallyPlanar

end UnitCircleDrawings

/-! ### 3. Simple (General-Position) Drawings and Classical Topological Crossing Number -/

section SimpleDrawings

variable {V : Type*}

/-- A good drawing `(ν, γ)` of `G` in `ℂ` is a **simple (general-position) drawing** when every
pair of distinct edges meets in finitely many interior points and no three distinct edges share a
common interior crossing point. -/
def IsSimpleDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsGoodDrawing ν γ ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Finite) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅

/-- Definitional expansion of `SimpleGraph.IsSimpleDrawing`. -/
theorem isSimpleDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.IsSimpleDrawing ν γ = (G.IsGoodDrawing ν γ ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Finite) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
          (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅) := rfl

@[simp, grind =]
theorem isSimpleDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsSimpleDrawing ν γ ↔ G.IsGoodDrawing ν γ ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Finite) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
          (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅ :=
  Iff.rfl

/-- Every simple topological drawing is a good topological drawing. -/
theorem IsSimpleDrawing.isGoodDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    G.IsGoodDrawing ν γ := hD.1

/-- Every topological planar drawing is a simple topological drawing. -/
theorem IsPlanarDrawing.isSimpleDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    G.IsSimpleDrawing ν γ := by
  refine ⟨hD.isGoodDrawing, fun _ _ _ _ h₁ h₂ hne ↦ ?_, fun _ _ _ _ _ _ h₁ h₂ _ h12 _ _ ↦ ?_⟩
  · rw [Set.disjoint_iff_inter_eq_empty.mp (hD.disjoint_image_Ioo h₁ h₂ hne)]
    exact Set.finite_empty
  · rw [Set.disjoint_iff_inter_eq_empty.mp (hD.disjoint_image_Ioo h₁ h₂ h12), Set.empty_inter]

/-- Number of interior crossing incidences `(p, z)` of `G` in `(ν, γ)`. -/
noncomputable def crossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard

/-- Definitional expansion of `SimpleGraph.crossingCount`. -/
theorem crossingCount_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.crossingCount ν γ =
      {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
        q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
          q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard := rfl

@[simp]
theorem crossingCount_bot (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, (⊥ : SimpleGraph V).Adj u v → _root_.Path (ν u) (ν v)) :
    (⊥ : SimpleGraph V).crossingCount ν γ = 0 := by simp [crossingCount]

/-- Pairwise disjoint open edge interiors imply `crossingCount = 0`. -/
theorem crossingCount_eq_zero_of_disjoint (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (hdisj : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'), s(u, v) ≠ s(u', v') →
      Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)) :
    G.crossingCount ν γ = 0 := by
  have hempty : {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨_, z⟩ ⟨u, v, u', v', h, h', -, hne, hz⟩
    exact Set.disjoint_left.mp (hdisj h h' hne) hz.1 hz.2
  rw [crossingCount, hempty, Set.ncard_empty]

/-- **Classical topological crossing number** $\mathrm{cr}(G) \in \mathbb{N}$ of `G`, defined as
the infimum of `G.crossingCount ν γ` over all simple topological drawings `(ν, γ)` in `ℂ`. -/
noncomputable def topologicalCrossingNumber (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = c}

/-- Definitional expansion of `SimpleGraph.topologicalCrossingNumber`. -/
theorem topologicalCrossingNumber_def (G : SimpleGraph V) :
    G.topologicalCrossingNumber =
      sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = c} := rfl

/-- `G.topologicalCrossingNumber` is at most `G.crossingCount ν γ` for any simple drawing. -/
theorem IsSimpleDrawing.topologicalCrossingNumber_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    G.topologicalCrossingNumber ≤ G.crossingCount ν γ := Nat.sInf_le ⟨ν, γ, hD, rfl⟩

@[simp]
theorem topologicalCrossingNumber_bot : (⊥ : SimpleGraph V).topologicalCrossingNumber = 0 := by
  rw [topologicalCrossingNumber, Nat.sInf_eq_zero, or_iff_not_imp_right]
  intro hne; obtain ⟨_, ν, γ, hD, _⟩ := Set.ne_empty_iff_nonempty.mp hne
  exact ⟨ν, γ, hD, by simp⟩

private lemma subsingleton_inter_segment_image_Ioo {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {u₁ v₁ u₂ v₂ : V} (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ((_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1)).Subsingleton := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩; by_contra hxy
  rcases (mem_segment_image_Ioo_iff (ν u₁) (ν v₁) x).mp hx₁ with ⟨a₁, -, hxa₁⟩
  rcases (mem_segment_image_Ioo_iff (ν u₁) (ν v₁) y).mp hy₁ with ⟨b₁, -, hyb₁⟩
  rcases (mem_segment_image_Ioo_iff (ν u₂) (ν v₂) x).mp hx₂ with ⟨a₂, -, hxa₂⟩
  rcases (mem_segment_image_Ioo_iff (ν u₂) (ν v₂) y).mp hy₂ with ⟨b₂, -, hyb₂⟩
  have hdiff₁ : y - x = (b₁ - a₁) • (ν v₁ - ν u₁) := by rw [← hxa₁, ← hyb₁]; module
  have hdiff₂ : y - x = (b₂ - a₂) • (ν v₂ - ν u₂) := by rw [← hxa₂, ← hyb₂]; module
  have hb₂a₂ : b₂ - a₂ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr (Ne.symm hxy) (by rw [hdiff₂, h0, zero_smul])
  let c : ℝ := (b₂ - a₂)⁻¹ * (b₁ - a₁)
  have hrel : ν v₂ - ν u₂ = c • (ν v₁ - ν u₁) := by
    have hsmul := congrArg (fun z ↦ (b₂ - a₂)⁻¹ • z) (hdiff₂.symm.trans hdiff₁)
    rw [smul_smul, inv_mul_cancel₀ hb₂a₂, one_smul, smul_smul] at hsmul; exact hsmul
  have hp₂ : (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ = ν u₂ := by
    have hx_eq : (1 - a₁) • ν u₁ + a₁ • ν v₁ = ν u₂ + a₂ • (c • (ν v₁ - ν u₁)) := by
      rw [← hrel]
      calc (1 - a₁) • ν u₁ + a₁ • ν v₁ = (1 - a₂) • ν u₂ + a₂ • ν v₂ := hxa₁.trans hxa₂.symm
        _ = ν u₂ + a₂ • (ν v₂ - ν u₂) := by module
    calc (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ =
        ((1 - a₁) • ν u₁ + a₁ • ν v₁) - a₂ • (c • (ν v₁ - ν u₁)) := by module
      _ = ν u₂ := by rw [hx_eq, add_sub_cancel_right]
  have hq₂ : (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ = ν v₂ := by
    calc (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ =
        ((1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁) + c • (ν v₁ - ν u₁) := by module
      _ = ν u₂ + (ν v₂ - ν u₂) := by rw [hp₂, ← hrel]
      _ = ν v₂ := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb (hnorm u₁) (hnorm v₁) (hnorm u₂) (hν.ne huv₁) hp₂ with
    hu₂ | hu₂ <;> rcases mem_pair_of_norm_eq_one_affine_comb (hnorm u₁) (hnorm v₁) (hnorm v₂)
      (hν.ne huv₁) hq₂ with hv₂ | hv₂
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)
  · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨(hν hu₂).symm, (hν hv₂).symm⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨(hν hv₂).symm, (hν hu₂).symm⟩))
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)

private lemma eq_of_same_ray_unitCirclePoint {p x : ℂ} (hp : ‖p‖ = 1) (hx : ‖x‖ < 1)
    {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (heq₁ : (1 - s₁) • p + s₁ • unitCirclePoint t₁ = x)
    (heq₂ : (1 - s₂) • p + s₂ • unitCirclePoint t₂ = x) : t₁ = t₂ := by
  have hpz₂ : p ≠ unitCirclePoint t₂ := fun h ↦ by
    rw [← h, ← add_smul, sub_add_cancel, one_smul] at heq₂
    rw [← heq₂, hp] at hx; exact lt_irrefl 1 hx
  have hz₁ : (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • unitCirclePoint t₂ = unitCirclePoint t₁ := by
    have hsub : s₁ • (unitCirclePoint t₁ - p) = s₂ • (unitCirclePoint t₂ - p) := by
      calc s₁ • (unitCirclePoint t₁ - p) = (1 - s₁) • p + s₁ • unitCirclePoint t₁ - p := by module
        _ = (1 - s₂) • p + s₂ • unitCirclePoint t₂ - p := by rw [heq₁, heq₂]
        _ = s₂ • (unitCirclePoint t₂ - p) := by module
    have hsmul := congrArg (fun z ↦ s₁⁻¹ • z) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs₁.1), one_smul, smul_smul] at hsmul
    calc (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • unitCirclePoint t₂ =
        p + (s₁⁻¹ * s₂) • (unitCirclePoint t₂ - p) := by module
      _ = p + (unitCirclePoint t₁ - p) := by rw [← hsmul]
      _ = unitCirclePoint t₁ := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb hp (norm_unitCirclePoint t₂)
      (norm_unitCirclePoint t₁) hpz₂ hz₁ with htp | htt
  · rw [htp, ← add_smul, sub_add_cancel, one_smul] at heq₁
    rw [← heq₁, hp] at hx; exact (lt_irrefl 1 hx).elim
  · exact unitCirclePoint_injective htt

private lemma fin_succ_pair_cases {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b) :
    (∃ i : Fin n, s(a, b) = s(i.castSucc, Fin.last n)) ∨
      ∃ i j : Fin n, i ≠ j ∧ s(a, b) = s(i.castSucc, j.castSucc) := by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  · exact Or.inr ⟨i, j, fun h ↦ hab (congrArg Fin.castSucc h), rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨j, Sym2.eq_swap⟩
  · exact (hab rfl).elim

private def unitCircleBadRay {n : ℕ} (ν₀ : Fin n → ℂ)
    (q : Fin n × Fin n × Fin n × Fin n × Fin n) : Set ℝ :=
  {t : ℝ | q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2.1 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2.1) ∧
    ∃ x ∈ (_root_.Path.segment (ν₀ q.1) (ν₀ q.2.1) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν₀ q.2.2.1) (ν₀ q.2.2.2.1) '' Ioo (0 : I) 1),
      ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) • ν₀ q.2.2.2.2 + s • unitCirclePoint t = x}

private lemma exists_generalPosition_unitCircle :
    ∀ n : ℕ, ∃ ν : Fin n → ℂ, Injective ν ∧ (∀ i, ‖ν i‖ = 1) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : Fin n⦄, u₁ ≠ v₁ → u₂ ≠ v₂ → u₃ ≠ v₃ →
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1) = ∅
  | 0 => ⟨Fin.elim0, injective_of_subsingleton _, fun i ↦ i.elim0, fun u₁ ↦ u₁.elim0⟩
  | n + 1 => by
    obtain ⟨ν₀, hν₀, hnorm₀, hno3⟩ := exists_generalPosition_unitCircle n
    have hbad₁ : (⋃ i : Fin n, {t : ℝ | unitCirclePoint t = ν₀ i}).Finite :=
      Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun _ ht₁ _ ht₂ ↦
        unitCirclePoint_injective (ht₁.trans ht₂.symm)
    have hbad₂ : (⋃ q : Fin n × Fin n × Fin n × Fin n × Fin n, unitCircleBadRay ν₀ q).Finite :=
      Set.finite_iUnion fun ⟨a₁, b₁, a₂, b₂, i⟩ ↦ Set.Subsingleton.finite fun _
          ⟨hab₁, hab₂, hne, x₁, hx₁, s₁, hs₁, heq₁⟩ _ ⟨_, _, _, x₂, hx₂, _, _, heq₂⟩ ↦ by
        rcases (mem_segment_image_Ioo_iff (ν₀ a₁) (ν₀ b₁) x₁).mp hx₁.1 with ⟨r, hr, rfl⟩
        exact eq_of_same_ray_unitCirclePoint (hnorm₀ i)
          (norm_lt_one_of_norm_eq_one_ioo (hnorm₀ a₁) (hnorm₀ b₁) (hν₀.ne hab₁) hr) hs₁ heq₁
          (subsingleton_inter_segment_image_Ioo hν₀ hnorm₀ hab₁ hab₂ hne hx₁ hx₂ ▸ heq₂)
    obtain ⟨t₀, -, ht₀⟩ := (Set.infinite_univ.sdiff (hbad₁.union hbad₂)).nonempty
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at ht₀
    let ν : Fin (n + 1) → ℂ := Fin.snoc ν₀ (unitCirclePoint t₀)
    have hnorm : ∀ i, ‖ν i‖ = 1 :=
      Fin.lastCases (by simp [ν]) fun i ↦ by simpa [ν] using hnorm₀ i
    have hν : Injective ν :=
      Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j h ↦ (ht₀.1 j (by simpa [ν] using h)).elim)
        fun i ↦ Fin.lastCases (fun h ↦ (ht₀.1 i (by simpa [ν] using h.symm)).elim)
          fun j h ↦ congrArg Fin.castSucc (hν₀ (by simpa [ν] using h))
    have hsc : ∀ i : Fin n, ν i.castSucc = ν₀ i := fun i ↦ by simp [ν]
    have hsl : ν (Fin.last n) = unitCirclePoint t₀ := by simp [ν]
    have h2last : ∀ {a b c d : Fin (n + 1)} {i j : Fin n} {x : ℂ},
        s(a, b) ≠ s(c, d) → s(a, b) = s(i.castSucc, Fin.last n) →
        s(c, d) = s(j.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν c) (ν d) '' Ioo (0 : I) 1 → False := by
      intro a b c d i j x hne ha hb hx₁ hx₂
      rw [segment_image_Ioo_eq_of_mk_eq ha, segment_image_Ioo_symm] at hx₁
      rw [segment_image_Ioo_eq_of_mk_eq hb, segment_image_Ioo_symm] at hx₂
      have hij : i ≠ j := fun h ↦ hne (ha.trans (by rw [h]; exact hb.symm))
      exact Set.disjoint_left.mp (disjoint_segment_image_Ioo_incident hν hnorm
        (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm
        ((Fin.castSucc_injective _).ne hij)) hx₁ hx₂
    have hmk_ne : ∀ {a₁ b₁ a₂ b₂ : Fin n},
        s(a₁.castSucc, b₁.castSucc) ≠ s(a₂.castSucc, b₂.castSucc) → s(a₁, b₁) ≠ s(a₂, b₂) :=
      fun h hEq ↦ h (by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap)
    have h1last : ∀ {u₁ v₁ u₂ v₂ u₃ v₃ : Fin (n + 1)} {a₁ b₁ a₂ b₂ i : Fin n} {x : ℂ},
        a₁ ≠ b₁ → a₂ ≠ b₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        s(u₁, v₁) = s(a₁.castSucc, b₁.castSucc) → s(u₂, v₂) = s(a₂.castSucc, b₂.castSucc) →
        s(u₃, v₃) = s(i.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1 → False := by
      intro u₁ v₁ u₂ v₂ u₃ v₃ a₁ b₁ a₂ b₂ i x hab₁ hab₂ hne he₁ he₂ he₃ hx₁ hx₂ hx₃
      rw [segment_image_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_image_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_image_Ioo_eq_of_mk_eq he₃, hsc, hsl, mem_segment_image_Ioo_iff] at hx₃
      exact ht₀.2 (a₁, b₁, a₂, b₂, i) ⟨hab₁, hab₂, hmk_ne (he₁ ▸ he₂ ▸ hne), x, ⟨hx₁, hx₂⟩, hx₃⟩
    refine ⟨ν, hν, hnorm, fun u₁ v₁ u₂ v₂ u₃ v₃ huv₁ huv₂ huv₃ h12 h13 h23 ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    rcases fin_succ_pair_cases huv₁ with ⟨i₁, he₁⟩ | ⟨a₁, b₁, hab₁, he₁⟩ <;>
      rcases fin_succ_pair_cases huv₂ with ⟨i₂, he₂⟩ | ⟨a₂, b₂, hab₂, he₂⟩ <;>
      rcases fin_succ_pair_cases huv₃ with ⟨i₃, he₃⟩ | ⟨a₃, b₃, hab₃, he₃⟩
    · exact h2last h12 he₁ he₂ hx₁ hx₂
    · exact h2last h12 he₁ he₂ hx₁ hx₂
    · exact h2last h13 he₁ he₃ hx₁ hx₃
    · exact h1last hab₂ hab₃ h23 he₂ he₃ he₁ hx₂ hx₃ hx₁
    · exact h2last h23 he₂ he₃ hx₂ hx₃
    · exact h1last hab₁ hab₃ h13 he₁ he₃ he₂ hx₁ hx₃ hx₂
    · exact h1last hab₁ hab₂ h12 he₁ he₂ he₃ hx₁ hx₂ hx₃
    · rw [segment_image_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_image_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_image_Ioo_eq_of_mk_eq he₃, hsc, hsc] at hx₃
      exact (hno3 hab₁ hab₂ hab₃ (hmk_ne (he₁ ▸ he₂ ▸ h12)) (hmk_ne (he₁ ▸ he₃ ▸ h13))
        (hmk_ne (he₂ ▸ he₃ ▸ h23))).subset ⟨⟨hx₁, hx₂⟩, hx₃⟩

/-- Every finite simple graph admits a simple (general-position) topological drawing in `ℂ`. -/
theorem exists_isSimpleDrawing [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsSimpleDrawing ν γ := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  obtain ⟨ν₀, hν₀, hnorm₀, hno3⟩ := exists_generalPosition_unitCircle (Nat.card V)
  let ν : V → ℂ := ν₀ ∘ e
  have hν : Injective ν := hν₀.comp e.injective
  have hnorm : ∀ v, ‖ν v‖ = 1 := fun v ↦ hnorm₀ (e v)
  refine ⟨ν, fun u v _ ↦ _root_.Path.segment (ν u) (ν v),
    G.isGoodDrawing_segment_of_norm_eq_one hν hnorm,
    fun _ _ _ _ h₁ h₂ hne ↦ (subsingleton_inter_segment_image_Ioo hν hnorm h₁.ne h₂.ne hne).finite,
    fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
  have hmap : ∀ {a b c d : V}, s(a, b) ≠ s(c, d) → s(e a, e b) ≠ s(e c, e d) := fun h hEq ↦ h (by
    rcases Sym2.eq_iff.mp hEq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [e.injective r1, e.injective r2]
    · rw [e.injective r1, e.injective r2, Sym2.eq_swap])
  exact hno3 (e.injective.ne h₁.ne) (e.injective.ne h₂.ne) (e.injective.ne h₃.ne)
    (hmap h12) (hmap h13) (hmap h23)

/-- Every finite simple graph admits a simple drawing attaining `G.topologicalCrossingNumber`. -/
theorem exists_isSimpleDrawing_crossingCount_eq [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = G.topologicalCrossingNumber := by
  obtain ⟨ν₀, γ₀, hD₀⟩ := G.exists_isSimpleDrawing
  have hne : {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = c}.Nonempty := ⟨_, ν₀, γ₀, hD₀, rfl⟩
  exact Nat.sInf_mem hne

/-- In any simple drawing of a finite graph, crossing pairs are at most crossing incidences. -/
theorem IsSimpleDrawing.pairCrossingCount_le_crossingCount [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) :
    G.pairCrossingCount ν γ ≤ G.crossingCount ν γ := by
  classical
  let S := {q : Sym2 (Sym2 V) × ℂ |
    ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ ⋃ p₁ : V × V, ⋃ p₂ : V × V,
        if h : G.Adj p₁.1 p₁.2 ∧ G.Adj p₂.1 p₂.2 ∧ s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) then
          ({s(s(p₁.1, p₁.2), s(p₂.1, p₂.2))} : Set (Sym2 (Sym2 V))) ×ˢ
            ((γ h.1 '' Ioo (0 : I) 1) ∩ (γ h.2.1 '' Ioo (0 : I) 1))
        else ∅ := by
      rintro ⟨p, z⟩ ⟨u, v, u', v', h, h', rfl, hne, hz⟩
      refine Set.mem_iUnion.mpr ⟨(u, v), Set.mem_iUnion.mpr ⟨(u', v'), ?_⟩⟩
      have hc : G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') := ⟨h, h', hne⟩
      rw [dite_eq_left hc]; exact ⟨rfl, hz⟩
    refine (Set.finite_iUnion fun p₁ ↦ Set.finite_iUnion fun p₂ ↦ ?_).subset hsub
    split_ifs with hc
    · exact (Set.finite_singleton _).prod (hD.2.1 hc.1 hc.2.1 hc.2.2)
    · exact Set.finite_empty
  have himg : {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} = Prod.fst '' S := by
    ext p; simp only [Set.mem_ofPred_eq, edgePairCrosses_iff, Set.mem_image, Prod.exists, S]
    exact ⟨fun ⟨u, v, u', v', h, h', hp, hne, z, hz⟩ ↦
        ⟨p, z, ⟨u, v, u', v', h, h', hp, hne, hz⟩, rfl⟩,
      fun ⟨_, z, ⟨u, v, u', v', h, h', hp, hne, hz⟩, hq⟩ ↦
        ⟨u, v, u', v', h, h', hq ▸ hp, hne, z, hz⟩⟩
  rw [pairCrossingCount, crossingCount, himg]
  exact Set.ncard_image_le hS_fin

/-- For a simple drawing of a finite graph, `crossingCount = 0` iff edges are pairwise disjoint. -/
theorem IsSimpleDrawing.crossingCount_eq_zero_iff [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    G.crossingCount ν γ = 0 ↔
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'), s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) :=
  ⟨fun h0 ↦ (G.pairCrossingCount_eq_zero_iff ν γ).mp
      (Nat.eq_zero_of_le_zero (h0 ▸ hD.pairCrossingCount_le_crossingCount)),
    G.crossingCount_eq_zero_of_disjoint ν γ⟩

/-- On any finite simple graph, $\mathrm{cr}_{\mathrm{pair}}(G) \le \mathrm{cr}(G)$. -/
theorem pairCrossingNumber_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V) :
    G.pairCrossingNumber ≤ G.topologicalCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isSimpleDrawing_crossingCount_eq
  exact hcount ▸ hD.isGoodDrawing.pairCrossingNumber_le.trans hD.pairCrossingCount_le_crossingCount

/-- **Planarity–zero classical crossing equivalence**: a finite simple graph `G` is topologically
planar if and only if `G.topologicalCrossingNumber = 0`. -/
theorem isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero [Finite V]
    (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ G.topologicalCrossingNumber = 0 := by
  refine ⟨fun hplan ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨ν, γ, hP⟩ := isTopologicallyPlanar_iff.mp hplan
    have hc : G.crossingCount ν γ = 0 :=
      G.crossingCount_eq_zero_of_disjoint ν γ fun _ _ _ _ h h' hne ↦ hP.disjoint_image_Ioo h h' hne
    exact Nat.eq_zero_of_le_zero (hc ▸ hP.isSimpleDrawing.topologicalCrossingNumber_le)
  · rw [isTopologicallyPlanar_iff_pairCrossingNumber_eq_zero]
    exact Nat.eq_zero_of_le_zero (h0 ▸ G.pairCrossingNumber_le_topologicalCrossingNumber)

end SimpleDrawings

/-! ### 4. Greedy Planarity Reduction and Concrete/Nontrivial Witnesses (under standard Lean axioms)
-/

section ReductionAndWitnesses

variable {V : Type*}

/-- **Greedy crossing-edge deletion**: given a good drawing `(ν, γ)` of a finite simple graph `G`,
iteratively deleting one edge from each crossing pair produces a topologically planar spanning
subgraph `H ≤ G` with $|E(G)| \le |E(H)| + \mathrm{cr}_{\mathrm{pair}}(\nu, \gamma)$. -/
theorem exists_le_isTopologicallyPlanar_of_isGoodDrawing [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsGoodDrawing ν γ) :
    ∃ H ≤ G, H.IsTopologicallyPlanar ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard + G.pairCrossingCount ν γ := by
  suffices hind : ∀ c : ℕ, ∀ (G' : SimpleGraph V) (hG' : G' ≤ G),
      G'.pairCrossingCount ν (fun _ _ h ↦ γ (hG' h)) = c →
      ∃ H ≤ G', H.IsTopologicallyPlanar ∧ G'.edgeSet.ncard ≤ H.edgeSet.ncard + c from
    hind (G.pairCrossingCount ν γ) G le_rfl rfl
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro G' hG' hc
    let γ' : ∀ ⦃u v : V⦄, G'.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hG' h)
    have hD' : G'.IsGoodDrawing ν γ' := hD.mono hG'
    by_cases hne : {p : Sym2 (Sym2 V) | G'.EdgePairCrosses ν γ' p}.Nonempty
    · obtain ⟨_, u, v, u', v', h, h', rfl, hne_e, hint⟩ := hne
      let e₁ : Sym2 V := s(u, v)
      let G'' : SimpleGraph V := G'.deleteEdges {e₁}
      have hle'' : G'' ≤ G' := G'.deleteEdges_le {e₁}
      have hG'' : G'' ≤ G := hle''.trans hG'
      have hcross : G'.EdgePairCrosses ν γ' s(e₁, s(u', v')) :=
        ⟨u, v, u', v', h, h', rfl, hne_e, hint⟩
      have hlt : G''.pairCrossingCount ν (fun _ _ h ↦ γ (hG'' h)) < c := by
        rw [← hc]
        refine Set.ncard_lt_ncard ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩ (Set.toFinite _)
        · rcases hp with ⟨a, b, c', d, hab, hcd, rfl, hne_f, hint_f⟩
          exact ⟨a, b, c', d, hle'' hab, hle'' hcd, rfl, hne_f, hint_f⟩
        · obtain ⟨a, b, c', d, hab, hcd, hp, -, -⟩ := hsub hcross
          have he₁'' : e₁ ∈ G''.edgeSet := by
            rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ hab
            · exact h1 ▸ hcd
          rw [edgeSet_deleteEdges] at he₁''; exact he₁''.2 rfl
      obtain ⟨H, hHG'', hHplan, hHcard⟩ := ih _ hlt G'' hG'' rfl
      have hdel : G''.edgeSet.ncard + 1 = G'.edgeSet.ncard := by
        rw [edgeSet_deleteEdges]
        exact Set.ncard_sdiff_singleton_add_one (show e₁ ∈ G'.edgeSet from h) (Set.toFinite _)
      exact ⟨H, hHG''.trans hle'', hHplan, by omega⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : G'.pairCrossingCount ν γ' = 0 := by rw [pairCrossingCount, hne, Set.ncard_empty]
      exact ⟨G', le_rfl,
        ((hD'.isPlanarDrawing_iff_pairCrossingCount_eq_zero).mpr h0).isTopologicallyPlanar,
        Nat.le_add_right _ _⟩

/-- Every finite simple graph `G` contains a topologically planar spanning subgraph `H ≤ G` with
$|E(G)| \le |E(H)| + \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem exists_le_isTopologicallyPlanar_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    ∃ H ≤ G, H.IsTopologicallyPlanar ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard + G.pairCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
  rw [← hcount]; exact exists_le_isTopologicallyPlanar_of_isGoodDrawing hD

/-- The complete graph $K_4$ has pair-crossing number `0`. -/
theorem pairCrossingNumber_completeGraph_fin4_eq_zero :
    (completeGraph (Fin 4)).pairCrossingNumber = 0 :=
  (isTopologicallyPlanar_iff_pairCrossingNumber_eq_zero _).mp
    isTopologicallyPlanar_completeGraph_fin4

/-- The complete graph $K_4$ has classical topological crossing number `0`. -/
theorem topologicalCrossingNumber_completeGraph_fin4_eq_zero :
    (completeGraph (Fin 4)).topologicalCrossingNumber = 0 :=
  (isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero _).mp
    isTopologicallyPlanar_completeGraph_fin4

/-- Under standard Lean axioms, lower bound: the complete graph $K_5$ has pair-crossing number at
least `1`. -/
theorem one_le_pairCrossingNumber_completeGraph_fin5 :
    1 ≤ (completeGraph (Fin 5)).pairCrossingNumber := by
  have hne : (completeGraph (Fin 5)).pairCrossingNumber ≠ 0 := fun h0 ↦
    not_isTopologicallyPlanar_completeGraph_fin5
      ((isTopologicallyPlanar_iff_pairCrossingNumber_eq_zero _).mpr h0)
  omega

/-- Under standard Lean axioms, lower bound: the complete graph $K_5$ has classical crossing
number at least `1`. -/
theorem one_le_topologicalCrossingNumber_completeGraph_fin5 :
    1 ≤ (completeGraph (Fin 5)).topologicalCrossingNumber :=
  one_le_pairCrossingNumber_completeGraph_fin5.trans
    (completeGraph (Fin 5)).pairCrossingNumber_le_topologicalCrossingNumber

private def k5Vertex : Fin 5 → ℂ
  | 0 => 0 | 1 => 6 | 2 => 6 * Complex.I | 3 => 2 + 2 * Complex.I | 4 => 2 + Complex.I

private lemma k5Vertex_re_im (i : Fin 5) :
    (k5Vertex i).re = (match i with | 0 => 0 | 1 => 6 | 2 => 0 | 3 => 2 | 4 => 2) ∧
      (k5Vertex i).im = (match i with | 0 => 0 | 1 => 0 | 2 => 6 | 3 => 2 | 4 => 1) := by
  fin_cases i <;> simp [k5Vertex]

private lemma injective_k5Vertex : Injective k5Vertex := by
  intro i j hij
  have hre := (k5Vertex_re_im i).1.symm.trans ((congrArg Complex.re hij).trans (k5Vertex_re_im j).1)
  have him := (k5Vertex_re_im i).2.symm.trans ((congrArg Complex.im hij).trans (k5Vertex_re_im j).2)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; linarith)

private lemma k5Vertex_inter_eq {u v u' v' : Fin 5} (huv : u < v) (huv' : u' < v')
    (hne : (u, v) ≠ (u', v')) {z : ℂ}
    (hz₁ : z ∈ _root_.Path.segment (k5Vertex u) (k5Vertex v) '' Ioo (0 : I) 1)
    (hz₂ : z ∈ _root_.Path.segment (k5Vertex u') (k5Vertex v') '' Ioo (0 : I) 1) :
    s(s(u, v), s(u', v')) = s(s(0, 3), s(2, 4)) ∧ z = (12 / 7 : ℂ) + (12 / 7 : ℂ) * Complex.I := by
  rcases (mem_segment_image_Ioo_iff (k5Vertex u) (k5Vertex v) z).mp hz₁ with ⟨s, hs, rfl⟩
  rcases (mem_segment_image_Ioo_iff (k5Vertex u') (k5Vertex v') _).mp hz₂ with ⟨t, ht, hst⟩
  have hre : (1 - t) * (k5Vertex u').re + t * (k5Vertex v').re =
      (1 - s) * (k5Vertex u).re + s * (k5Vertex v).re := by
    simpa [Complex.real_smul] using congrArg Complex.re hst
  have him : (1 - t) * (k5Vertex u').im + t * (k5Vertex v').im =
      (1 - s) * (k5Vertex u).im + s * (k5Vertex v).im := by
    simpa [Complex.real_smul] using congrArg Complex.im hst
  rw [(k5Vertex_re_im u).1, (k5Vertex_re_im v).1,
    (k5Vertex_re_im u').1, (k5Vertex_re_im v').1] at hre
  rw [(k5Vertex_re_im u).2, (k5Vertex_re_im v).2,
    (k5Vertex_re_im u').2, (k5Vertex_re_im v').2] at him
  have hs0 : (0 : ℝ) < s := hs.1; have hs1 : s < 1 := hs.2
  have ht0 : (0 : ℝ) < t := ht.1; have ht1 : t < 1 := ht.2
  fin_cases u <;> fin_cases v
  all_goals first
    | exact (not_lt.mpr (by decide) huv).elim
    | (fin_cases u' <;> fin_cases v' <;> first
        | exact (not_lt.mpr (by decide) huv').elim | exact (hne rfl).elim | (exfalso; linarith)
        | (refine ⟨by decide, Complex.ext ?_ ?_⟩ <;>
            simp [k5Vertex, Complex.real_smul] <;> linarith))

private lemma k5Vertex_inter_unordered {u v u' v' : Fin 5} (huv : u ≠ v) (huv' : u' ≠ v')
    (hne : s(u, v) ≠ s(u', v')) {z : ℂ}
    (hz₁ : z ∈ _root_.Path.segment (k5Vertex u) (k5Vertex v) '' Ioo (0 : I) 1)
    (hz₂ : z ∈ _root_.Path.segment (k5Vertex u') (k5Vertex v') '' Ioo (0 : I) 1) :
    s(s(u, v), s(u', v')) = s(s(0, 3), s(2, 4)) ∧ z = (12 / 7 : ℂ) + (12 / 7 : ℂ) * Complex.I := by
  have hord : ∀ {a b : Fin 5}, a ≠ b → ∃ x y : Fin 5, x < y ∧ s(a, b) = s(x, y) := fun hab ↦
    (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨_, _, h, rfl⟩) (fun h ↦ ⟨_, _, h, Sym2.eq_swap⟩)
  obtain ⟨a, b, hab, he1⟩ := hord huv; obtain ⟨c, d, hcd, he2⟩ := hord huv'
  rw [segment_image_Ioo_eq_of_mk_eq he1] at hz₁; rw [segment_image_Ioo_eq_of_mk_eq he2] at hz₂
  have hpair : (a, b) ≠ (c, d) := fun hp ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hne (he1.trans he2.symm)
  simpa [he1, he2] using k5Vertex_inter_eq hab hcd hpair hz₁ hz₂

private lemma isSimpleDrawing_k5Vertex :
    (completeGraph (Fin 5)).IsSimpleDrawing k5Vertex
      (fun u v _ ↦ _root_.Path.segment (k5Vertex u) (k5Vertex v)) := by
  refine ⟨⟨injective_k5Vertex,
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne (injective_k5Vertex.ne h),
      fun _ _ _ ↦ by dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      ?_, ?_⟩, ?_, ?_⟩
  · intro u v h w hmem
    rcases (mem_segment_image_Ioo_iff (k5Vertex u) (k5Vertex v) (k5Vertex w)).mp hmem with
      ⟨t, ht, htw⟩
    have hre : (1 - t) * (k5Vertex u).re + t * (k5Vertex v).re = (k5Vertex w).re := by
      simpa [Complex.real_smul] using congrArg Complex.re htw
    have him : (1 - t) * (k5Vertex u).im + t * (k5Vertex v).im = (k5Vertex w).im := by
      simpa [Complex.real_smul] using congrArg Complex.im htw
    rw [(k5Vertex_re_im u).1, (k5Vertex_re_im v).1, (k5Vertex_re_im w).1] at hre
    rw [(k5Vertex_re_im u).2, (k5Vertex_re_im v).2, (k5Vertex_re_im w).2] at him
    have ht0 : (0 : ℝ) < t := ht.1; have ht1 : t < 1 := ht.2
    fin_cases u <;> fin_cases v <;> first | exact h rfl | (fin_cases w <;> linarith)
  · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Sym2.eq_iff.mp (k5Vertex_inter_unordered h h' hne hz₁ hz₂).1 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      · rw [e₁] at hw₁; rw [e₂] at hw₂; fin_cases w <;> simp at hw₁ hw₂
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    exact (Set.finite_singleton _).subset fun z hz ↦
      (k5Vertex_inter_unordered h₁ h₂ hne hz.1 hz.2).2
  · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
    rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    rcases Sym2.eq_iff.mp (k5Vertex_inter_unordered h₁ h₂ h12 hz₁ hz₂).1 with
        ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases Sym2.eq_iff.mp (k5Vertex_inter_unordered h₁ h₃ h13 hz₁ hz₃).1 with
        ⟨e1', e3⟩ | ⟨e1', e3⟩
    · exact h23 (e2.trans e3.symm)
    · exact absurd (e1.symm.trans e1') (by decide)
    · exact absurd (e1.symm.trans e1') (by decide)
    · exact h23 (e2.trans e3.symm)

/-- Under standard Lean axioms, exact classical topological crossing number of $K_5$:
$\mathrm{cr}(K_5) = 1$. -/
theorem topologicalCrossingNumber_completeGraph_fin5 :
    (completeGraph (Fin 5)).topologicalCrossingNumber = 1 := by
  refine le_antisymm ?_ one_le_topologicalCrossingNumber_completeGraph_fin5
  refine isSimpleDrawing_k5Vertex.topologicalCrossingNumber_le.trans ?_
  have hsub : {q : Sym2 (Sym2 (Fin 5)) × ℂ |
      ∃ (u v u' v' : Fin 5) (h : (completeGraph (Fin 5)).Adj u v)
        (h' : (completeGraph (Fin 5)).Adj u' v'), q.1 = s(s(u, v), s(u', v')) ∧
          s(u, v) ≠ s(u', v') ∧
          q.2 ∈ (_root_.Path.segment (k5Vertex u) (k5Vertex v) '' Ioo (0 : I) 1) ∩
            (_root_.Path.segment (k5Vertex u') (k5Vertex v') '' Ioo (0 : I) 1)} ⊆
      {(s(s(0, 3), s(2, 4)), (12 / 7 : ℂ) + (12 / 7 : ℂ) * Complex.I)} := by
    rintro ⟨p, z⟩ ⟨u, v, u', v', h, h', rfl, hne, hz⟩
    obtain ⟨hp, hzeq⟩ := k5Vertex_inter_unordered h h' hne hz.1 hz.2
    exact Prod.ext hp hzeq
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

/-- Under standard Lean axioms, exact pair-crossing number of $K_5$:
$\mathrm{cr}_{\mathrm{pair}}(K_5) = 1$. -/
theorem pairCrossingNumber_completeGraph_fin5 :
    (completeGraph (Fin 5)).pairCrossingNumber = 1 :=
  le_antisymm
    ((completeGraph (Fin 5)).pairCrossingNumber_le_topologicalCrossingNumber.trans_eq
      topologicalCrossingNumber_completeGraph_fin5)
    one_le_pairCrossingNumber_completeGraph_fin5

/-- Nontrivial positive witness for `SimpleGraph.IsGoodDrawing`. -/
theorem exists_nontrivial_isGoodDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsGoodDrawing ν γ :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), k4PlanarVertex,
    fun u v _ ↦ _root_.Path.segment (k4PlanarVertex u) (k4PlanarVertex v),
    isPlanarDrawing_completeGraph_fin4.isGoodDrawing⟩

/-- Nontrivial negative witness for `SimpleGraph.IsGoodDrawing`. -/
theorem exists_nontrivial_not_isGoodDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), ¬ G.IsGoodDrawing ν γ :=
  ⟨Fin 2, inferInstance, completeGraph (Fin 2), fun _ ↦ 0, fun _ _ _ ↦ _root_.Path.refl 0,
    fun h ↦ Fin.zero_ne_one (h.injective_vertex rfl)⟩

/-- Nontrivial positive witness for `SimpleGraph.IsSimpleDrawing`. -/
theorem exists_nontrivial_isSimpleDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsSimpleDrawing ν γ :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5), k5Vertex,
    fun u v _ ↦ _root_.Path.segment (k5Vertex u) (k5Vertex v), isSimpleDrawing_k5Vertex⟩

/-- Nontrivial negative witness for `SimpleGraph.IsSimpleDrawing`. -/
theorem exists_nontrivial_not_isSimpleDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), ¬ G.IsSimpleDrawing ν γ := by
  obtain ⟨V, hnt, G, ν, γ, hnot⟩ := exists_nontrivial_not_isGoodDrawing
  exact ⟨V, hnt, G, ν, γ, fun h ↦ hnot h.isGoodDrawing⟩

/-- Nontrivial positive witness for `SimpleGraph.EdgePairCrosses` in a good drawing. -/
theorem exists_nontrivial_edgePairCrosses :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)),
      G.IsGoodDrawing ν γ ∧ G.EdgePairCrosses ν γ p := by
  refine ⟨Fin 5, inferInstance, completeGraph (Fin 5), k5Vertex,
    fun u v _ ↦ _root_.Path.segment (k5Vertex u) (k5Vertex v), s(s(0, 3), s(2, 4)),
    isSimpleDrawing_k5Vertex.isGoodDrawing, 0, 3, 2, 4, by decide, by decide, rfl, by decide,
    (12 / 7 : ℂ) + (12 / 7 : ℂ) * Complex.I, ?_, ?_⟩
  · refine (mem_segment_image_Ioo_iff (k5Vertex 0) (k5Vertex 3) _).mpr
      ⟨6 / 7, ⟨by norm_num, by norm_num⟩, Complex.ext ?_ ?_⟩ <;>
      simp [k5Vertex, Complex.real_smul] <;> norm_num
  · refine (mem_segment_image_Ioo_iff (k5Vertex 2) (k5Vertex 4) _).mpr
      ⟨6 / 7, ⟨by norm_num, by norm_num⟩, Complex.ext ?_ ?_⟩ <;>
      simp [k5Vertex, Complex.real_smul] <;> norm_num

/-- Nontrivial negative witness for `SimpleGraph.EdgePairCrosses`. -/
theorem exists_nontrivial_not_edgePairCrosses :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)),
      G.IsGoodDrawing ν γ ∧ ¬ G.EdgePairCrosses ν γ p := by
  refine ⟨Fin 4, inferInstance, completeGraph (Fin 4), k4PlanarVertex,
    fun u v _ ↦ _root_.Path.segment (k4PlanarVertex u) (k4PlanarVertex v), s(s(0, 1), s(2, 3)),
    isPlanarDrawing_completeGraph_fin4.isGoodDrawing, ?_⟩
  rintro ⟨u, v, u', v', h, h', -, hne, z, hz₁, hz₂⟩
  exact Set.disjoint_left.mp
    (isPlanarDrawing_completeGraph_fin4.disjoint_image_Ioo h h' hne) hz₁ hz₂

end ReductionAndWitnesses

/-! ### 5. Linear Crossing Bounds and the Crossing Lemma -/

section BernoulliHelpers

private lemma sum_powerset_bernoulli_eq_one {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_powerset_insert hx, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun A hA ↦ ?_) ih
    have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hnot : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
    have h2 : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hnot
    have h1 : (insert x s).card - A.card = s.card - A.card + 1 := by
      rw [Finset.card_insert_of_notMem hx]; omega
    have h3 : (insert x s).card - (insert x A).card = s.card - A.card := by
      rw [Finset.card_insert_of_notMem hx, h2]; omega
    rw [h3, h1, h2, pow_add, pow_add]; ring

private lemma sum_powerset_superset_bernoulli {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (T : Finset V) :
    (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) = p ^ T.card := by
  let U : Finset V := Finset.univ \ T
  have hUcard : U.card = Fintype.card V - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij : (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) =
      ∑ A ∈ U.powerset, p ^ T.card * (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (subset_refl T))
    · intro S₁ hS₁ S₂ hS₂ heq; rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁.2, heq, Finset.union_sdiff_of_subset hS₂.2]
    · intro A hA
      have hdisj : Disjoint T A :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hA) disjoint_sdiff_self_right
      exact ⟨T ∪ A, by simp, Finset.union_sdiff_cancel_left hdisj⟩
    · intro S hS; rw [Finset.mem_filter] at hS
      have hcard : S.card = T.card + (S \ T).card := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hS.2]
        exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      have hsub : Fintype.card V - S.card = U.card - (S \ T).card := by omega
      rw [hsub, hcard, pow_add]; ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernoulli_eq_one, mul_one]

private lemma sum_powerset_bernoulli_mul_card_filter {V ι : Type*} [Fintype V] [DecidableEq V]
    (F : Finset ι) (T : ι → Finset V) (k : ℕ) (hk : ∀ i ∈ F, (T i).card = k) (p : ℝ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
        ((F.filter fun i ↦ T i ⊆ S).card : ℝ) = p ^ k * (F.card : ℝ) := by
  calc
    ∑ S ∈ (Finset.univ : Finset V).powerset,
        p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
          ((F.filter fun i ↦ T i ⊆ S).card : ℝ) =
        ∑ S ∈ (Finset.univ : Finset V).powerset, ∑ i ∈ F,
          if T i ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∑ i ∈ F, ∑ S ∈ (Finset.univ : Finset V).powerset with T i ⊆ S,
          p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ F, p ^ k :=
      Finset.sum_congr rfl fun i hi ↦ by rw [sum_powerset_superset_bernoulli, hk i hi]
    _ = p ^ k * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma bernoulli_induce_crossing_le_of_linear {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    (crossFinset : Finset (Sym2 (Sym2 V)))
    (hcross : ∀ q, q ∈ crossFinset ↔ G.EdgePairCrosses ν γ q) (S : Finset V)
    (hlin : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 3 * (Nat.card (S : Set V) : ℝ) ≤
      ((G.induce (S : Set V)).pairCrossingNumber : ℝ)) :
    ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
        3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ) ≤
      ((crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) := by
  have hval : Injective (Subtype.val : ↑(S : Set V) → V) := Subtype.val_injective
  have hedge : (G.induce (S : Set V)).edgeSet.ncard =
      (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hval), ← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨fun ⟨e', he', hme⟩ ↦ by
      subst hme; induction e' using Sym2.ind with | _ a b =>
      refine ⟨he', fun v hv ↦ ?_⟩
      obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hv); exact x.property,
      fun ⟨he, hsub⟩ ↦ by
        induction e using Sym2.ind with | _ u v =>
        exact ⟨s(⟨u, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))⟩,
          ⟨v, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩), he, rfl⟩⟩
  have hvert : Nat.card (S : Set V) =
      ((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; congr 1; ext v; simp
  have hcr : (G.induce (S : Set V)).pairCrossingCount (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) ≤
      (crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card := by
    have hf := Sym2.map.injective (Sym2.map.injective hval)
    rw [pairCrossingCount, ← Set.ncard_coe_finset]
    refine (Set.ncard_image_of_injective _ hf).symm.trans_le
      (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
    rintro _ ⟨_, ⟨u, v, u', v', h, h', rfl, hne, hint⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, hcross]
    have hne' : s(u.val, v.val) ≠ s(u'.val, v'.val) := fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [Subtype.ext r1, Subtype.ext r2]
      · rw [Subtype.ext r1, Subtype.ext r2, Sym2.eq_swap])
    refine ⟨⟨u.val, v.val, u'.val, v'.val, h, h', by simp, hne', hint⟩, fun w hw ↦ ?_⟩
    simp only [Finset.mem_biUnion, Sym2.mem_toFinset] at hw
    rcases hw with ⟨e, he, hwe⟩
    obtain ⟨_, -, rfl⟩ := Sym2.mem_map.mp he; obtain ⟨x, -, rfl⟩ :=
        Sym2.mem_map.mp hwe; exact x.property
  rw [← hedge, ← hvert]
  exact hlin.trans
    ((Nat.cast_le.mpr (hD.induce (S : Set V)).pairCrossingNumber_le).trans (Nat.cast_le.mpr hcr))

end BernoulliHelpers

section CrossingLemma

variable {V : Type*}

/-- Every finite simple graph `G` with `3 ≤ Nat.card V` satisfies
$|E(G)| + 6 \le \mathrm{cr}_{\mathrm{pair}}(G) + 3 |V|$. -/
theorem ncard_edgeSet_add_six_le_pairCrossingNumber [Finite V] (G : SimpleGraph V)
    (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ G.pairCrossingNumber + 3 * Nat.card V := by
  obtain ⟨H, -, hHplan, hHcard⟩ := G.exists_le_isTopologicallyPlanar_ncard_edgeSet
  have hEuler := hHplan.ncard_edgeSet_add_six_le hV; omega

/-- Every finite simple graph `G` satisfies $|E(G)| \le \mathrm{cr}_{\mathrm{pair}}(G) + 3 |V|$. -/
theorem ncard_edgeSet_le_pairCrossingNumber_add_three_mul [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ G.pairCrossingNumber + 3 * Nat.card V := by
  by_cases hV : 3 ≤ Nat.card V
  · have h6 := ncard_edgeSet_add_six_le_pairCrossingNumber G hV; omega
  · cases nonempty_fintype V; classical
    have hle : G.edgeSet.ncard ≤
        ((Finset.univ : Finset (V × V)).image fun p ↦ s(p.1, p.2)).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun e _ ↦ ?_) (Finset.finite_toSet _)
      induction e using Sym2.ind with | _ u v =>
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
    have hcard : G.edgeSet.ncard ≤ Nat.card V * Nat.card V :=
      hle.trans (Finset.card_image_le.trans (by simp [Nat.card_eq_fintype_card]))
    have hmul : Nat.card V * Nat.card V ≤ 3 * Nat.card V := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Real-valued linear pair-crossing bound: $|E(G)| - 3 |V| \le \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem sub_three_mul_le_pairCrossingNumber [Finite V] (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) - 3 * (Nat.card V : ℝ) ≤ (G.pairCrossingNumber : ℝ) := by
  have hcast : (G.edgeSet.ncard : ℝ) ≤ (G.pairCrossingNumber : ℝ) + 3 * (Nat.card V : ℝ) := by
    exact_mod_cast ncard_edgeSet_le_pairCrossingNumber_add_three_mul G
  linarith

/-- Strengthened linear pair-crossing lower bound
$|E(G)| - 3 |V| + 6 \le \mathrm{cr}_{\mathrm{pair}}(G)$ when `3 ≤ Nat.card V`. -/
theorem sub_three_mul_add_six_le_pairCrossingNumber [Finite V] (G : SimpleGraph V)
    (hV : 3 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℝ) - 3 * (Nat.card V : ℝ) + 6 ≤ (G.pairCrossingNumber : ℝ) := by
  have hcast : (G.edgeSet.ncard : ℝ) + 6 ≤ (G.pairCrossingNumber : ℝ) + 3 * (Nat.card V : ℝ) := by
    exact_mod_cast ncard_edgeSet_add_six_le_pairCrossingNumber G hV
  linarith

/-- Every finite simple graph `G` satisfies $|E(G)| \le \mathrm{cr}(G) + 3 |V|$. -/
theorem ncard_edgeSet_le_topologicalCrossingNumber_add [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ G.topologicalCrossingNumber + 3 * Nat.card V :=
  (ncard_edgeSet_le_pairCrossingNumber_add_three_mul G).trans
    (Nat.add_le_add_right G.pairCrossingNumber_le_topologicalCrossingNumber _)

/-- Every finite simple graph `G` with `3 ≤ Nat.card V` satisfies
$|E(G)| + 6 \le \mathrm{cr}(G) + 3 |V|$. -/
theorem ncard_edgeSet_add_six_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V)
    (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ G.topologicalCrossingNumber + 3 * Nat.card V :=
  (ncard_edgeSet_add_six_le_pairCrossingNumber G hV).trans
    (Nat.add_le_add_right G.pairCrossingNumber_le_topologicalCrossingNumber _)

/-- Real-valued linear topological crossing lower bound $|E(G)| - 3 |V| \le \mathrm{cr}(G)$. -/
theorem sub_three_mul_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) - 3 * (Nat.card V : ℝ) ≤ (G.topologicalCrossingNumber : ℝ) :=
  (sub_three_mul_le_pairCrossingNumber G).trans
    (Nat.cast_le.mpr G.pairCrossingNumber_le_topologicalCrossingNumber)

/-- Strengthened linear topological crossing lower bound
$|E(G)| - 3 |V| + 6 \le \mathrm{cr}(G)$ when `3 ≤ Nat.card V`. -/
theorem sub_three_mul_add_six_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V)
    (hV : 3 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℝ) - 3 * (Nat.card V : ℝ) + 6 ≤ (G.topologicalCrossingNumber : ℝ) :=
  (sub_three_mul_add_six_le_pairCrossingNumber G hV).trans
    (Nat.cast_le.mpr G.pairCrossingNumber_le_topologicalCrossingNumber)

/-- **Bernoulli random-induced-subgraph crossing inequality**: for every finite simple graph `G`
and sampling probability `p ∈ [0, 1]`,
$p^2 |E(G)| - 3 p |V| \le p^4 \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem bernoulli_pairCrossingNumber_ineq [Finite V] (G : SimpleGraph V)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ) ≤
      p ^ 4 * (G.pairCrossingNumber : ℝ) := by
  cases nonempty_fintype V; classical
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
  let crossFinset : Finset (Sym2 (Sym2 V)) :=
    (Set.toFinite {q : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ q}).toFinset
  have hcross : ∀ q, q ∈ crossFinset ↔ G.EdgePairCrosses ν γ q := fun q ↦ Set.Finite.mem_toFinset _
  have hcr_card : crossFinset.card = G.pairCrossingNumber :=
    (Set.ncard_coe_finset crossFinset).symm.trans
      ((congrArg Set.ncard (Set.Finite.coe_toFinset _)).trans hcount)
  let w : Finset V → ℝ := fun S ↦ p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)
  have hsum : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) ≤
      ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        ((crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) :=
    Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
      (bernoulli_induce_crossing_le_of_linear hD crossFinset hcross S
        (sub_three_mul_le_pairCrossingNumber (G.induce (S : Set V))))
      (mul_nonneg (pow_nonneg hp₀ S.card) (pow_nonneg (sub_nonneg.mpr hp₁) _))
  have he2 := sum_powerset_bernoulli_mul_card_filter G.edgeFinset Sym2.toFinset 2
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hset : s(u, v).toFinset = {u, v} := by ext x; simp
      rw [hset, Finset.card_pair (G.ne_of_adj (mem_edgeFinset.mp he))]) p
  have hv1 := sum_powerset_bernoulli_mul_card_filter (Finset.univ : Finset V)
    (fun v ↦ ({v} : Finset V)) 1 (fun _ _ ↦ Finset.card_singleton _) p
  have hq4 := sum_powerset_bernoulli_mul_card_filter crossFinset
    (fun q ↦ q.toFinset.biUnion Sym2.toFinset) 4
    (fun q hq ↦ by
      obtain ⟨u, v, u', v', h, h', rfl, hne, hint⟩ := (hcross q).mp hq
      have hc : G.EdgePairCrosses ν γ s(s(u, v), s(u', v')) := ⟨u, v, u', v', h, h', rfl, hne, hint⟩
      rw [← Set.ncard_coe_finset, ← hD.ncard_endpoints_of_edgePairCrosses hc]
      congr 1; ext x; simp) p
  have hm : G.edgeSet.ncard = G.edgeFinset.card := by rw [← coe_edgeFinset G, Set.ncard_coe_finset]
  have hn : Nat.card V = (Finset.univ : Finset V).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hsub : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) =
      p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ) := by
    rw [pow_one] at hv1
    rw [hm, hn, mul_assoc (3 : ℝ) p, ← he2, ← hv1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp [w]; ring
  dsimp [w] at hsum hsub; rw [hsub, hq4, hcr_card] at hsum; exact hsum

/-- **Crossing Lemma (integral pair-crossing form)**: if $|E(G)| \ge 4 |V|$ on a finite simple
graph `G`, then $|E(G)|^3 \le 64 \, \mathrm{cr}_{\mathrm{pair}}(G) \, |V|^2$. -/
theorem ncard_edgeSet_pow_three_le_pairCrossingNumber [Finite V] (G : SimpleGraph V)
    (h : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * Nat.card V ^ 2 := by
  by_cases hn : Nat.card V = 0
  · cases nonempty_fintype V
    have : IsEmpty V := by rwa [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hn
    have hempty : G.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    simp [hempty]
  · have hn_pos : (0 : ℝ) < Nat.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_ge : 4 * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast h
    have hm_pos : (0 : ℝ) < G.edgeSet.ncard := by linarith
    let p : ℝ := 4 * (Nat.card V : ℝ) / (G.edgeSet.ncard : ℝ)
    have hp_mul : p * (G.edgeSet.ncard : ℝ) = 4 * (Nat.card V : ℝ) :=
      div_mul_cancel₀ _ hm_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right
      (bernoulli_pairCrossingNumber_ineq G (by positivity) ((div_le_one hm_pos).mpr hm_ge))
      (pow_nonneg hm_pos.le 4)
    have hpoly : 4 * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 ≤
        4 * (Nat.card V : ℝ) ^ 2 * (64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2) := by
      calc 4 * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 =
            (4 * (Nat.card V : ℝ)) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 -
              3 * (4 * (Nat.card V : ℝ)) * (Nat.card V : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 := by ring
        _ = (p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ)) *
              (G.edgeSet.ncard : ℝ) ^ 4 := by rw [← hp_mul]; ring
        _ ≤ p ^ 4 * (G.pairCrossingNumber : ℝ) * (G.edgeSet.ncard : ℝ) ^ 4 := hmul
        _ = (p * (G.edgeSet.ncard : ℝ)) ^ 4 * (G.pairCrossingNumber : ℝ) := by ring
        _ = 4 * (Nat.card V : ℝ) ^ 2 *
              (64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2) := by rw [hp_mul]; ring
    have hreal : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hpoly (by positivity)
    exact_mod_cast hreal

/-- **Crossing Lemma (integral classical form)**: if $|E(G)| \ge 4 |V|$ on a finite simple graph
`G`, then $|E(G)|^3 \le 64 \, \mathrm{cr}(G) \, |V|^2$. -/
theorem ncard_edgeSet_pow_three_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V)
    (h : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard ^ 3 ≤ 64 * G.topologicalCrossingNumber * Nat.card V ^ 2 :=
  (ncard_edgeSet_pow_three_le_pairCrossingNumber G h).trans
    (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 64 G.pairCrossingNumber_le_topologicalCrossingNumber))

/-- Real-valued cleared Crossing Lemma: $|E(G)|^3 \le 64 \, \mathrm{cr}(G) \, |V|^2$. -/
theorem cast_ncard_edgeSet_pow_three_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V)
    (h : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    (G.edgeSet.ncard : ℝ) ^ 3 ≤ 64 * (G.topologicalCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2 := by
  exact_mod_cast ncard_edgeSet_pow_three_le_topologicalCrossingNumber G h

/-- Fractional Crossing Lemma for pair-crossing number on nonempty finite simple graphs with
$|E(G)| \ge 4 |V|$: $\frac{1}{64} |E(G)|^3 / |V|^2 \le \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem div_le_pairCrossingNumber [Finite V] (G : SimpleGraph V)
    (h : 4 * Nat.card V ≤ G.edgeSet.ncard) (hn : 0 < Nat.card V) :
    (1 / 64 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.pairCrossingNumber : ℝ) := by
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2)]
  have hreal : (G.edgeSet.ncard : ℝ) ^ 3 ≤
      64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2 := by
    exact_mod_cast ncard_edgeSet_pow_three_le_pairCrossingNumber G h
  linarith

/-- Fractional Crossing Lemma for classical topological crossing number on nonempty finite simple
graphs with $|E(G)| \ge 4 |V|$: $\frac{1}{64} |E(G)|^3 / |V|^2 \le \mathrm{cr}(G)$. -/
theorem div_le_topologicalCrossingNumber [Finite V] (G : SimpleGraph V)
    (h : 4 * Nat.card V ≤ G.edgeSet.ncard) (hn : 0 < Nat.card V) :
    (1 / 64 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) :=
  (div_le_pairCrossingNumber G h hn).trans
    (Nat.cast_le.mpr G.pairCrossingNumber_le_topologicalCrossingNumber)

end CrossingLemma

end SimpleGraph
