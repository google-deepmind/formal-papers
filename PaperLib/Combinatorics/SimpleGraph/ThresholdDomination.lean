module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Domination Orderings and Active Twin-Class Decompositions of Threshold Graphs

General theory of the neighborhood-domination preorder (`SimpleGraph.Dominates`), the
reflexive twin equivalence relation (`SimpleGraph.IsTwinEquiv`, `SimpleGraph.twinEquivSetoid`),
domination-ordering and degree-comparability characterizations of threshold graphs, canonical
active-vertex maximal twin-class decompositions (`SimpleGraph.numActiveClasses`,
`SimpleGraph.activeClass`, `SimpleGraph.activeClassPartialSum`), the staircase degree identity,
and `[Nontrivial]` separation witnesses on `diamondGraph` and `pathGraph 4`.

## Main declarations

* `SimpleGraph.Dominates`, `SimpleGraph.dominates_iff_neighborSet_sdiff_subset`,
  `SimpleGraph.dominates_refl`, `SimpleGraph.dominates_trans`,
  `SimpleGraph.instDecidableDominates`
* `SimpleGraph.IsTwinEquiv`, `SimpleGraph.isTwinEquiv_iff_neighborSet_sdiff_eq`,
  `SimpleGraph.equivalence_isTwinEquiv`, `SimpleGraph.twinEquivSetoid`,
  `SimpleGraph.IsTwinEquiv.degree_eq`, `SimpleGraph.instDecidableIsTwinEquiv`
* `SimpleGraph.isThresholdGraph_iff_exists_dominates_ordering`,
  `SimpleGraph.IsThresholdGraph.areTwins_of_degree_eq`,
  `SimpleGraph.IsThresholdGraph.isTwinEquiv_of_degree_eq`,
  `SimpleGraph.IsThresholdGraph.dominates_of_degree_le`,
  `SimpleGraph.IsThresholdGraph.ssubset_neighborSet_of_degree_lt`
* `SimpleGraph.numActiveClasses`, `SimpleGraph.activeClass`, `SimpleGraph.activeClassPartialSum`,
  `SimpleGraph.activeClass_nonempty`, `SimpleGraph.activeClass_pairwiseDisjoint`,
  `SimpleGraph.biUnion_activeClass_eq_filter_degree_pos`, `SimpleGraph.sum_card_activeClass_le`
* `SimpleGraph.IsThresholdGraph.activeClass_isTwinEquiv`,
  `SimpleGraph.IsThresholdGraph.activeClass_degree_strictAnti`,
  `SimpleGraph.IsThresholdGraph.activeClass_isClique_or_isIndepSet`,
  `SimpleGraph.IsThresholdGraph.activeClass_adj_iff_of_ne`,
  `SimpleGraph.IsThresholdGraph.activeClass_isClique_of_le`,
  `SimpleGraph.IsThresholdGraph.activeClass_isIndepSet_of_gt`,
  `SimpleGraph.IsThresholdGraph.degree_of_mem_activeClass`,
  `SimpleGraph.IsThresholdGraph.exists_activeStaircase`
* Concrete witnesses on `diamondGraph` and `pathGraph 4`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Neighborhood domination preorder and reflexive twin equivalence -/

section DominationAndTwinEquiv

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y z : V}

/-- Vertex `y` *dominates* vertex `x` in `G` (`G.Dominates x y`) if every neighbor of `x` distinct
from `y` is adjacent to `y`, i.e. `G.neighborSet x \ {y} ⊆ G.neighborSet y \ {x}`. -/
def Dominates (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ w : V, w ≠ y → G.Adj x w → G.Adj y w

/-- Definitional expansion of `SimpleGraph.Dominates`. -/
lemma dominates_def (G : SimpleGraph V) (x y : V) :
    G.Dominates x y = (∀ w : V, w ≠ y → G.Adj x w → G.Adj y w) := rfl

/-- Logical characterization of `SimpleGraph.Dominates`. -/
@[simp, grind =]
theorem dominates_iff :
    G.Dominates x y ↔ ∀ w : V, w ≠ y → G.Adj x w → G.Adj y w := Iff.rfl

/-- Set-theoretic neighborhood characterization of `SimpleGraph.Dominates`: `G.Dominates x y` holds
if and only if `G.neighborSet x \ {y} ⊆ G.neighborSet y \ {x}`. -/
theorem dominates_iff_neighborSet_sdiff_subset :
    G.Dominates x y ↔ G.neighborSet x \ {y} ⊆ G.neighborSet y \ {x} := by
  refine ⟨fun h w hw ↦ ?_, fun h w hwy hxw ↦ ?_⟩
  · obtain ⟨hxw, hwy⟩ := Set.mem_sdiff_singleton.mp hw
    have hyw : G.Adj y w := h w hwy hxw
    exact Set.mem_sdiff_singleton.mpr ⟨hyw, fun hwx ↦ G.loopless.irrefl w (hwx ▸ hxw)⟩
  · exact (Set.mem_sdiff_singleton.mp (h (Set.mem_sdiff_singleton.mpr ⟨hxw, hwy⟩))).1

/-- Reflexivity of `SimpleGraph.Dominates`. -/
theorem dominates_refl (G : SimpleGraph V) (x : V) : G.Dominates x x :=
  fun _ _ h ↦ h

/-- Transitivity of `SimpleGraph.Dominates` on arbitrary simple graphs. -/
theorem dominates_trans (hxy : G.Dominates x y) (hyz : G.Dominates y z) : G.Dominates x z := by
  intro w hwz hxw
  by_cases hwy : w = y
  · subst hwy
    by_cases hxz : x = z
    · exact hxz ▸ hxw
    · exact (hxy z hwz.symm (hyz x hxz hxw.symm).symm).symm
  · exact hyz w hwz (hxy w hwy hxw)

/-- Decidability of `SimpleGraph.Dominates` on finite vertex types. -/
instance instDecidableDominates [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) : Decidable (G.Dominates x y) :=
  decidable_of_iff' _ dominates_iff

/-- Graph isomorphisms preserve and reflect `SimpleGraph.Dominates`. -/
theorem Iso.dominates_iff (e : G ≃g H) :
    H.Dominates (e x) (e y) ↔ G.Dominates x y := by
  refine ⟨fun h w hwy hxw ↦ ?_, fun h w hwy hxw ↦ ?_⟩
  · exact e.map_adj_iff.mp (h (e w) (e.injective.ne hwy) (e.map_adj_iff.mpr hxw))
  · obtain ⟨u, rfl⟩ := e.surjective w
    exact e.map_adj_iff.mpr (h u (e.injective.ne_iff.mp hwy) (e.map_adj_iff.mp hxw))

private lemma ncard_neighborSet_eq_sdiff_add {u v : V} (hfin : (G.neighborSet u).Finite)
    [Decidable (G.Adj u v)] :
    (G.neighborSet u).ncard =
      (G.neighborSet u \ {v}).ncard + (if G.Adj u v then 1 else 0) := by
  split_ifs with hadj
  · have hv : v ∈ G.neighborSet u := hadj
    have hpos : 0 < (G.neighborSet u).ncard :=
      (Set.ncard_pos hfin).mpr ⟨v, hv⟩
    rw [Set.ncard_sdiff_singleton_of_mem hv]
    omega
  · have hv : v ∉ G.neighborSet u := hadj
    rw [Set.sdiff_singleton_eq_self hv, add_zero]

/-- If `y` dominates `x` in `G`, then `G.degree x ≤ G.degree y`. -/
theorem Dominates.degree_le {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (h : G.Dominates u v) : G.degree u ≤ G.degree v := by
  classical
  rw [← G.ncard_neighborSet u, ← G.ncard_neighborSet v,
    ncard_neighborSet_eq_sdiff_add (v := v) (Set.toFinite (G.neighborSet u)),
    ncard_neighborSet_eq_sdiff_add (v := u) (Set.toFinite (G.neighborSet v)),
    show (if G.Adj u v then 1 else 0) = (if G.Adj v u then 1 else 0) by simp [G.adj_comm]]
  have hle : (G.neighborSet u \ {v}).ncard ≤ (G.neighborSet v \ {u}).ncard :=
    Set.ncard_le_ncard (dominates_iff_neighborSet_sdiff_subset.mp h)
      (Set.toFinite (G.neighborSet v)).sdiff
  omega

/-- Reflexive twin equivalence on `V`: `G.IsTwinEquiv x y` holds iff `x = y` or `G.AreTwins x y`.
-/
def IsTwinEquiv (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ G.AreTwins x y

/-- Definitional expansion of `SimpleGraph.IsTwinEquiv`. -/
lemma isTwinEquiv_def (G : SimpleGraph V) (x y : V) :
    G.IsTwinEquiv x y = (x = y ∨ G.AreTwins x y) := rfl

/-- Logical characterization of `SimpleGraph.IsTwinEquiv`. -/
@[simp, grind =]
theorem isTwinEquiv_iff : G.IsTwinEquiv x y ↔ x = y ∨ G.AreTwins x y := Iff.rfl

/-- Two vertices `x` and `y` satisfy `G.IsTwinEquiv x y` iff they are mutually dominating in `G`. -/
theorem isTwinEquiv_iff_dominates_and_dominates :
    G.IsTwinEquiv x y ↔ G.Dominates x y ∧ G.Dominates y x := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | h)
    · exact ⟨G.dominates_refl x, G.dominates_refl x⟩
    · exact ⟨fun w hwy hxw ↦
          (h.adj_iff (fun hwx ↦ by subst hwx; exact G.loopless.irrefl w hxw) hwy).mp hxw,
        fun w hwx hyw ↦
          (h.adj_iff hwx (fun hwy ↦ by subst hwy; exact G.loopless.irrefl w hyw)).mpr hyw⟩
  · rintro ⟨hxy, hyx⟩
    by_cases heq : x = y
    · exact Or.inl heq
    · exact Or.inr ⟨heq, fun w hwx hwy ↦ ⟨hxy w hwy, hyx w hwx⟩⟩

/-- Neighborhood-equality characterization of `SimpleGraph.IsTwinEquiv`: `G.IsTwinEquiv x y` holds
if and only if `G.neighborSet x \ {y} = G.neighborSet y \ {x}`. -/
theorem isTwinEquiv_iff_neighborSet_sdiff_eq :
    G.IsTwinEquiv x y ↔ G.neighborSet x \ {y} = G.neighborSet y \ {x} := by
  rw [isTwinEquiv_iff_dominates_and_dominates, dominates_iff_neighborSet_sdiff_subset,
    dominates_iff_neighborSet_sdiff_subset, Set.Subset.antisymm_iff]

/-- Reflexivity of `SimpleGraph.IsTwinEquiv`. -/
theorem isTwinEquiv_refl (G : SimpleGraph V) (x : V) : G.IsTwinEquiv x x :=
  Or.inl rfl

/-- Symmetry of `SimpleGraph.IsTwinEquiv`. -/
theorem isTwinEquiv_symm (h : G.IsTwinEquiv x y) : G.IsTwinEquiv y x :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun htw ↦ Or.inr htw.symm)

/-- Transitivity of `SimpleGraph.IsTwinEquiv`. -/
theorem isTwinEquiv_trans (hxy : G.IsTwinEquiv x y) (hyz : G.IsTwinEquiv y z) :
    G.IsTwinEquiv x z := by
  rw [isTwinEquiv_iff_dominates_and_dominates] at hxy hyz ⊢
  exact ⟨dominates_trans hxy.1 hyz.1, dominates_trans hyz.2 hxy.2⟩

/-- `SimpleGraph.IsTwinEquiv` is an equivalence relation on `V`. -/
theorem equivalence_isTwinEquiv (G : SimpleGraph V) : Equivalence G.IsTwinEquiv :=
  ⟨G.isTwinEquiv_refl, fun h ↦ G.isTwinEquiv_symm h, fun h1 h2 ↦ G.isTwinEquiv_trans h1 h2⟩

/-- The canonical setoid on `V` induced by `SimpleGraph.IsTwinEquiv`. -/
def twinEquivSetoid (G : SimpleGraph V) : Setoid V where
  r := G.IsTwinEquiv
  iseqv := G.equivalence_isTwinEquiv

/-- Twin-equivalent vertices have equal degree. -/
theorem IsTwinEquiv.degree_eq {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (h : G.IsTwinEquiv u v) : G.degree u = G.degree v := by
  obtain ⟨huv, hvu⟩ := isTwinEquiv_iff_dominates_and_dominates.mp h
  exact le_antisymm huv.degree_le hvu.degree_le

/-- Decidability of `SimpleGraph.IsTwinEquiv` on finite vertex types. -/
instance instDecidableIsTwinEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) : Decidable (G.IsTwinEquiv x y) :=
  decidable_of_iff' _ isTwinEquiv_iff

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTwinEquiv`. -/
theorem Iso.isTwinEquiv_iff (e : G ≃g H) :
    H.IsTwinEquiv (e x) (e y) ↔ G.IsTwinEquiv x y := by
  simp only [isTwinEquiv_iff_dominates_and_dominates, e.dominates_iff]

end DominationAndTwinEquiv

/-! ### Domination orderings and degree comparability in threshold graphs -/

section ThresholdDominationAndDegrees

variable {V : Type*} {G : SimpleGraph V}

/-- In any threshold graph `G` on an arbitrary vertex type `V`, every pair of vertices is
comparable under `SimpleGraph.Dominates`. -/
theorem IsThresholdGraph.dominates_or_dominates (hG : G.IsThresholdGraph) (x y : V) :
    G.Dominates x y ∨ G.Dominates y x := by
  obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  rcases le_total (w x) (w y) with h | h
  · exact Or.inl fun z hzy hxz ↦ weightedThresholdGraph_neighbor_mono hxz h hzy.symm
  · exact Or.inr fun z hzx hyz ↦ weightedThresholdGraph_neighbor_mono hyz h hzx.symm

/-- **Domination-ordering characterization of finite threshold graphs**: a finite simple graph `G`
is a threshold graph if and only if its vertices admit a linear enumeration
`v : Fin (Fintype.card V) ≃ V` that is monotone with respect to `SimpleGraph.Dominates`. -/
theorem isThresholdGraph_iff_exists_dominates_ordering [Fintype V] :
    G.IsThresholdGraph ↔
      ∃ v : Fin (Fintype.card V) ≃ V,
        ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j → G.Dominates (v i) (v j) := by
  constructor
  · intro hG
    obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    refine ⟨(Tuple.sort (w ∘ e)).trans e, fun i j hij z hzj hiz ↦ ?_⟩
    exact weightedThresholdGraph_neighbor_mono hiz (Tuple.monotone_sort (w ∘ e) hij.le) hzj.symm
  · rintro ⟨v, hv⟩
    classical
    refine ((tfae_isThresholdGraph G).out 3 1).mp fun S hS ↦ ?_
    let T : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ v i ∈ S
    have hT : T.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      exact ⟨v.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
    let i₀ : Fin (Fintype.card V) := T.min' hT
    let i₁ : Fin (Fintype.card V) := T.max' hT
    have hv₀ : v i₀ ∈ S := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hv₁ : v i₁ ∈ S := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    have hmin : ∀ z ∈ S, i₀ ≤ v.symm z := fun z hz ↦
      Finset.min'_le T _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩)
    have hmax : ∀ z ∈ S, v.symm z ≤ i₁ := fun z hz ↦
      Finset.le_max' T _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩)
    by_cases hiso : ∀ y ∈ S, ¬ G.Adj (v i₀) y
    · exact Or.inl ⟨⟨v i₀, hv₀⟩, fun ⟨u, hu⟩ ↦ hiso u hu⟩
    · push Not at hiso
      obtain ⟨y, hyS, hy_adj⟩ := hiso
      have h01 : G.Adj (v i₀) (v i₁) := by
        have hy_ne : y ≠ v i₀ := hy_adj.ne.symm
        have hlt0 : i₀ < v.symm y := lt_of_le_of_ne (hmin y hyS)
          fun h ↦ hy_ne ((v.apply_symm_apply y).symm.trans (congrArg v h.symm))
        rcases lt_or_eq_of_le (hmax y hyS) with hlt1 | heq1
        · have hne01 : v i₀ ≠ v i₁ := v.injective.ne (lt_trans hlt0 hlt1).ne
          have hdom : G.Dominates y (v i₁) := by simpa using hv hlt1
          exact (hdom (v i₀) hne01 hy_adj.symm).symm
        · exact ((v.apply_symm_apply y).symm.trans (congrArg v heq1)) ▸ hy_adj
      refine Or.inr ⟨⟨v i₁, hv₁⟩, fun ⟨u, huS⟩ hne ↦ ?_⟩
      have hne' : u ≠ v i₁ := Subtype.coe_ne_coe.mpr hne
      have hlt1 : v.symm u < i₁ :=
        lt_of_le_of_ne (hmax u huS) fun h ↦ hne' ((v.apply_symm_apply u).symm.trans (congrArg v h))
      rcases lt_or_eq_of_le (hmin u huS) with hlt0 | heq0
      · have hdom : G.Dominates (v i₀) u := by simpa using hv hlt0
        exact (hdom (v i₁) hne'.symm h01).symm
      · exact ((v.apply_symm_apply u).symm.trans (congrArg v heq0.symm)) ▸ h01.symm

/-- In a threshold graph `G`, distinct vertices of equal degree are twins (`G.AreTwins u v`). -/
theorem IsThresholdGraph.areTwins_of_degree_eq {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hG : G.IsThresholdGraph) (hne : u ≠ v) (hdeg : G.degree u = G.degree v) :
    G.AreTwins u v := by
  classical
  have hcard : (G.neighborFinset u \ {v}).card = (G.neighborFinset v \ {u}).card := by
    have h1 : (G.neighborFinset u).card =
        (G.neighborFinset u \ {v}).card + (if G.Adj u v then 1 else 0) := by
      split_ifs with hadj
      · have hm : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hadj
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one hm]
      · have hm : v ∉ G.neighborFinset u := fun h ↦ hadj ((mem_neighborFinset G u v).mp h)
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm, add_zero]
    have h2 : (G.neighborFinset v).card =
        (G.neighborFinset v \ {u}).card + (if G.Adj v u then 1 else 0) := by
      split_ifs with hadj
      · have hm : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one hm]
      · have hm : u ∉ G.neighborFinset v := fun h ↦ hadj ((mem_neighborFinset G v u).mp h)
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm, add_zero]
    simp only [card_neighborFinset_eq_degree] at h1 h2
    have hadj_iff : (if G.Adj u v then 1 else 0) = (if G.Adj v u then 1 else 0) := by
      simp [G.adj_comm]
    omega
  have hfin_eq : G.neighborFinset u \ {v} = G.neighborFinset v \ {u} := by
    rcases hG.dominates_or_dominates u v with huv | hvu
    · refine Finset.eq_of_subset_of_card_le ?_ hcard.ge
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset] at hw ⊢
      have hyw := huv w hw.2 hw.1
      exact ⟨hyw, fun hwu ↦ G.loopless.irrefl u (hwu ▸ hw.1)⟩
    · refine (Finset.eq_of_subset_of_card_le ?_ hcard.le).symm
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset] at hw ⊢
      have hxw := hvu w hw.2 hw.1
      exact ⟨hxw, fun hwv ↦ G.loopless.irrefl v (hwv ▸ hw.1)⟩
  refine ⟨hne, fun w hwu hwv ↦ ?_⟩
  have hmem := Finset.ext_iff.mp hfin_eq w
  simpa only [Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset, hwu, hwv,
    not_false_eq_true, and_true] using hmem

/-- In a threshold graph `G`, vertices of equal degree are twin-equivalent (`G.IsTwinEquiv u v`).
-/
theorem IsThresholdGraph.isTwinEquiv_of_degree_eq {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hG : G.IsThresholdGraph) (hdeg : G.degree u = G.degree v) :
    G.IsTwinEquiv u v := by
  by_cases huv : u = v
  · exact Or.inl huv
  · exact Or.inr (hG.areTwins_of_degree_eq huv hdeg)

/-- In a threshold graph `G`, degree ordering implies neighborhood domination:
`G.degree u ≤ G.degree v → G.Dominates u v`. -/
theorem IsThresholdGraph.dominates_of_degree_le {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hG : G.IsThresholdGraph) (hdeg : G.degree u ≤ G.degree v) :
    G.Dominates u v := by
  rcases hG.dominates_or_dominates u v with huv | hvu
  · exact huv
  · exact (isTwinEquiv_iff_dominates_and_dominates.mp
      (hG.isTwinEquiv_of_degree_eq (le_antisymm hdeg hvu.degree_le))).1

/-- In a threshold graph `G`, strict degree inequality `G.degree u < G.degree v` implies strict
inclusion of deleted neighborhoods `G.neighborSet u \ {v} ⊂ G.neighborSet v \ {u}`. -/
theorem IsThresholdGraph.ssubset_neighborSet_of_degree_lt {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hG : G.IsThresholdGraph) (hdeg : G.degree u < G.degree v) :
    G.neighborSet u \ {v} ⊂ G.neighborSet v \ {u} := by
  refine ssubset_iff_subset_ne.mpr
    ⟨dominates_iff_neighborSet_sdiff_subset.mp (hG.dominates_of_degree_le hdeg.le), fun heq ↦ ?_⟩
  have htw : G.IsTwinEquiv u v := isTwinEquiv_iff_neighborSet_sdiff_eq.mpr heq
  exact hdeg.ne htw.degree_eq

end ThresholdDominationAndDegrees

/-! ### Canonical active-vertex maximal twin-class decomposition -/

section ActiveTwinClasses

open Function

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of distinct positive vertex degrees (active twin classes in threshold graphs) of a
finite simple graph `G`. -/
def numActiveClasses : ℕ :=
  ((Finset.univ.filter fun v : V ↦ 0 < G.degree v).image fun v ↦ G.degree v).card

/-- Definitional expansion of `SimpleGraph.numActiveClasses`. -/
lemma numActiveClasses_def :
    numActiveClasses G =
      ((Finset.univ.filter fun v : V ↦ 0 < G.degree v).image fun v ↦ G.degree v).card := rfl

private lemma lt_length_sort_activeDegrees (i : Fin (numActiveClasses G)) :
    i.val < (((Finset.univ.filter fun u : V ↦ 0 < G.degree u).image
      fun u ↦ G.degree u).sort (· ≥ ·)).length := by
  rw [Finset.length_sort]; exact i.isLt

/-- The `i`-th largest positive vertex degree of `G`. -/
def activeDegree (i : Fin (numActiveClasses G)) : ℕ :=
  (((Finset.univ.filter fun u : V ↦ 0 < G.degree u).image fun u ↦ G.degree u).sort
    (· ≥ ·))[i.val]'(by rw [Finset.length_sort]; exact i.isLt)

/-- The `i`-th active degree class of `G`, ordered by strictly decreasing vertex degree. -/
def activeClass (i : Fin (numActiveClasses G)) : Finset V :=
  Finset.univ.filter fun v : V ↦ G.degree v = activeDegree G i

/-- Definitional expansion of `SimpleGraph.activeClass`. -/
lemma activeClass_def (i : Fin (numActiveClasses G)) :
    activeClass G i = Finset.univ.filter fun v : V ↦ G.degree v = activeDegree G i := rfl

/-- Cumulative vertex count `∑_{j < k} |activeClass G j|` across the first `k` active classes.
-/
def activeClassPartialSum (k : ℕ) : ℕ :=
  ∑ i : Fin (numActiveClasses G), if i.val < k then (activeClass G i).card else 0

/-- Definitional expansion of `SimpleGraph.activeClassPartialSum`. -/
lemma activeClassPartialSum_def (k : ℕ) :
    activeClassPartialSum G k =
      ∑ i : Fin (numActiveClasses G), if i.val < k then (activeClass G i).card else 0 := rfl

/-- At `k = 0`, `activeClassPartialSum G 0` equals `0`. -/
@[simp]
theorem activeClassPartialSum_zero : activeClassPartialSum G 0 = 0 := by
  simp [activeClassPartialSum]

/-- Membership characterization for `SimpleGraph.activeClass`. -/
theorem mem_activeClass_iff (i : Fin (numActiveClasses G)) (v : V) :
    v ∈ activeClass G i ↔ G.degree v = activeDegree G i := by
  simp [activeClass]

/-- Every active degree `activeDegree G i` is positive. -/
theorem activeDegree_pos (i : Fin (numActiveClasses G)) : 0 < activeDegree G i := by
  have hmem := (Finset.mem_sort (α := ℕ) (· ≥ ·)).mp
    (List.getElem_mem (lt_length_sort_activeDegrees G i))
  obtain ⟨u, hu, hud⟩ := Finset.mem_image.mp hmem
  rw [activeDegree, ← hud]
  exact (Finset.mem_filter.mp hu).2

/-- `activeDegree G` is strictly decreasing on `Fin (numActiveClasses G)`. -/
theorem activeDegree_strictAnti : StrictAnti (activeDegree G) := by
  intro i j hij
  let s := (Finset.univ.filter fun u : V ↦ 0 < G.degree u).image fun u ↦ G.degree u
  have hge : (s.sort (· ≥ ·))[j.val]'(lt_length_sort_activeDegrees G j) ≤
      (s.sort (· ≥ ·))[i.val]'(lt_length_sort_activeDegrees G i) :=
    (s.pairwise_sort (· ≥ ·)).rel_get_of_le hij.le
  have hne : (s.sort (· ≥ ·))[i.val]'(lt_length_sort_activeDegrees G i) ≠
      (s.sort (· ≥ ·))[j.val]'(lt_length_sort_activeDegrees G j) :=
    fun heq ↦ hij.ne (Fin.ext ((s.sort_nodup (· ≥ ·)).getElem_inj_iff.mp heq))
  change activeDegree G j ≤ activeDegree G i at hge
  change activeDegree G i ≠ activeDegree G j at hne
  omega

/-- Every vertex belonging to an active class `activeClass G i` has positive degree in `G`. -/
theorem degree_pos_of_mem_activeClass {i : Fin (numActiveClasses G)} {v : V}
    (hv : v ∈ activeClass G i) : 0 < G.degree v := by
  rw [(mem_activeClass_iff G i v).mp hv]
  exact activeDegree_pos G i

/-- Vertices in the same active class `activeClass G i` have equal degree. -/
theorem degree_eq_of_mem_activeClass {i : Fin (numActiveClasses G)} {u v : V}
    (hu : u ∈ activeClass G i) (hv : v ∈ activeClass G i) : G.degree u = G.degree v := by
  rw [mem_activeClass_iff] at hu hv
  exact hu.trans hv.symm

/-- Across distinct active classes `i < j`, vertex degrees strictly decrease:
`G.degree v < G.degree u`. -/
theorem degree_lt_of_lt_mem_activeClass {i j : Fin (numActiveClasses G)} (hij : i < j)
    {u v : V} (hu : u ∈ activeClass G i) (hv : v ∈ activeClass G j) :
    G.degree v < G.degree u := by
  rw [(mem_activeClass_iff G i u).mp hu, (mem_activeClass_iff G j v).mp hv]
  exact activeDegree_strictAnti G hij

/-- Every active class `activeClass G i` is nonempty. -/
theorem activeClass_nonempty (i : Fin (numActiveClasses G)) :
    (activeClass G i).Nonempty := by
  have hmem := (Finset.mem_sort (α := ℕ) (· ≥ ·)).mp
    (List.getElem_mem (lt_length_sort_activeDegrees G i))
  obtain ⟨v, _, hvd⟩ := Finset.mem_image.mp hmem
  exact ⟨v, (mem_activeClass_iff G i v).mpr (by rw [activeDegree, ← hvd])⟩

/-- Distinct active classes `activeClass G i` and `activeClass G j` (`i ≠ j`) are disjoint. -/
theorem activeClass_pairwiseDisjoint : Pairwise (Disjoint on activeClass G) := by
  intro i j hij
  change Disjoint (activeClass G i) (activeClass G j)
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_activeClass_iff] at hvi hvj
  exact hij ((activeDegree_strictAnti G).injective (hvi.symm.trans hvj))

/-- The active classes `activeClass G i` partition the set of non-isolated vertices
`Finset.univ.filter (fun v ↦ 0 < G.degree v)`. -/
theorem biUnion_activeClass_eq_filter_degree_pos [DecidableEq V] :
    Finset.univ.biUnion (activeClass G) = Finset.univ.filter (fun v : V ↦ 0 < G.degree v) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_activeClass_iff, Finset.mem_filter]
  let s := (Finset.univ.filter fun u : V ↦ 0 < G.degree u).image fun u ↦ G.degree u
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rw [hi]; exact activeDegree_pos G i
  · have hmem : G.degree v ∈ s.sort (· ≥ ·) :=
      (Finset.mem_sort (α := ℕ) (· ≥ ·)).mpr
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
    obtain ⟨k, hk, hkd⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, hk.trans_eq (Finset.length_sort (s := s) (r := (· ≥ ·)))⟩, hkd.symm⟩

/-- The sum of cardinalities of all active classes is at most `Fintype.card V`. -/
theorem sum_card_activeClass_le :
    (∑ i : Fin (numActiveClasses G), (activeClass G i).card) ≤ Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ activeClass_pairwiseDisjoint G hij),
    biUnion_activeClass_eq_filter_degree_pos G]
  exact Finset.card_filter_le Finset.univ _

/-- Step identity for `activeClassPartialSum`: for `k < numActiveClasses G`,
`activeClassPartialSum G (k + 1) = activeClassPartialSum G k + (activeClass G ⟨k, hk⟩).card`. -/
theorem activeClassPartialSum_succ {k : ℕ} (hk : k < numActiveClasses G) :
    activeClassPartialSum G (k + 1) =
      activeClassPartialSum G k + (activeClass G ⟨k, hk⟩).card := by
  simp only [activeClassPartialSum]
  have hsplit (i : Fin (numActiveClasses G)) :
      (if i.val < k + 1 then (activeClass G i).card else 0) =
        (if i.val < k then (activeClass G i).card else 0) +
          (if i = ⟨k, hk⟩ then (activeClass G i).card else 0) := by
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hlt.ne (congrArg Fin.val h)
      have hlt1 : i.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp
      · have hne_val : i.val ≠ k := fun h ↦ heq (Fin.ext h)
        have hnlt1 : ¬ (i.val < k + 1) := by omega
        simp [hlt, hnlt1, heq]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For `numActiveClasses G ≤ k`, `activeClassPartialSum G k` equals the total active vertex count.
-/
theorem activeClassPartialSum_eq_sum {k : ℕ} (hk : numActiveClasses G ≤ k) :
    activeClassPartialSum G k = ∑ i : Fin (numActiveClasses G), (activeClass G i).card := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : i.val < k := lt_of_lt_of_le i.isLt hk
  simp [hlt]

end ActiveTwinClasses

section ActiveStaircase

private lemma strictAnti_fin_eq_rev {r : ℕ} (f : Fin r → Fin r) (hf : StrictAnti f) (i : Fin r) :
    (f i).val = r - 1 - i.val := by
  have hupper : ∀ k : ℕ, ∀ j : Fin r, j.val = k → (f j).val + k ≤ r - 1 := by
    intro k
    induction k with
    | zero =>
      intro j _
      have := (f j).isLt
      omega
    | succ k ih =>
      intro j hj
      have hk : k < r := by have := j.isLt; omega
      let j' : Fin r := ⟨k, hk⟩
      have hlt : j' < j := Fin.mk_lt_mk.mpr (by omega)
      have hflt : f j < f j' := hf hlt
      have hprev := ih j' rfl
      have : (f j).val < (f j').val := hflt
      omega
  have hlower : ∀ d : ℕ, ∀ j : Fin r, r - 1 - j.val = d → d ≤ (f j).val := by
    intro d
    induction d with
    | zero =>
      intro _ _
      exact Nat.zero_le _
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < r := by have := j.isLt; omega
      let j' : Fin r := ⟨j.val + 1, hj1⟩
      have hlt : j < j' := Fin.mk_lt_mk.mpr (by omega)
      have hflt : f j' < f j := hf hlt
      have hprev := ih j' (by dsimp [j']; omega)
      have : (f j').val < (f j).val := hflt
      omega
  have hu := hupper i.val i rfl
  have hl := hlower (r - 1 - i.val) i rfl
  have hi := i.isLt
  omega

private lemma exists_mem_activeClass_of_degree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v) :
    ∃ k : Fin (numActiveClasses G), v ∈ activeClass G k := by
  classical
  have hmem : v ∈ Finset.univ.biUnion (activeClass G) := by
    rw [biUnion_activeClass_eq_filter_degree_pos G]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨k, hk⟩

private lemma activeClass_index_unique {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : Fin (numActiveClasses G)} {v : V}
    (hi : v ∈ activeClass G i) (hj : v ∈ activeClass G j) : i = j := by
  rw [mem_activeClass_iff] at hi hj
  exact (activeDegree_strictAnti G).injective (hi.symm.trans hj)

private lemma activeClassPartialSum_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : ℕ} (hab : a ≤ b) :
    activeClassPartialSum G a ≤ activeClassPartialSum G b := by
  simp only [activeClassPartialSum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

private lemma activeClassPartialSum_add_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a : ℕ} {b : Fin (numActiveClasses G)} (hab : a ≤ b.val) :
    activeClassPartialSum G a + (activeClass G b).card ≤ activeClassPartialSum G (b.val + 1) := by
  rw [activeClassPartialSum_succ G b.isLt]
  have hle := activeClassPartialSum_mono G hab
  have hcast : (⟨b.val, b.isLt⟩ : Fin (numActiveClasses G)) = b := Fin.eta b b.isLt
  rw [hcast]
  omega

private noncomputable def maxNeighborClass {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (hu : 0 < G.degree u) : Fin (numActiveClasses G) := by
  classical
  let S : Finset (Fin (numActiveClasses G)) :=
    Finset.univ.filter fun k ↦ ∃ v ∈ activeClass G k, G.Adj u v
  have hS : S.Nonempty := by
    have hne : (G.neighborFinset u).Nonempty :=
      Finset.card_pos.mp (by rwa [card_neighborFinset_eq_degree])
    obtain ⟨v, hv⟩ := hne
    have hadj : G.Adj u v := (mem_neighborFinset G u v).mp hv
    have hvpos : 0 < G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hadj.symm⟩
    obtain ⟨k, hk⟩ := exists_mem_activeClass_of_degree_pos G hvpos
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hk, hadj⟩⟩
  exact S.max' hS

private lemma maxNeighborClass_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (hu : 0 < G.degree u) :
    (∃ v ∈ activeClass G (maxNeighborClass G u hu), G.Adj u v) ∧
      ∀ k : Fin (numActiveClasses G), (∃ v ∈ activeClass G k, G.Adj u v) →
        k ≤ maxNeighborClass G u hu := by
  classical
  dsimp [maxNeighborClass]
  refine ⟨?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem
      (Finset.univ.filter fun j : Fin (numActiveClasses G) ↦ ∃ v ∈ activeClass G j, G.Adj u v)
      _)).2
  · intro k hk
    exact Finset.le_max'
      (Finset.univ.filter fun j : Fin (numActiveClasses G) ↦ ∃ v ∈ activeClass G j, G.Adj u v)
      k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)

private lemma adj_iff_le_maxNeighborClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) {u w : V} (hu : 0 < G.degree u)
    {k : Fin (numActiveClasses G)} (hw : w ∈ activeClass G k) (hwu : w ≠ u) :
    G.Adj u w ↔ k ≤ maxNeighborClass G u hu := by
  obtain ⟨⟨v, hv_mem, huv⟩, hmax⟩ := maxNeighborClass_spec G u hu
  constructor
  · intro huw
    exact hmax k ⟨w, hw, huw⟩
  · intro hkm
    have hdeg_le : G.degree v ≤ G.degree w := by
      rw [mem_activeClass_iff] at hv_mem hw
      rw [hv_mem, hw]
      exact (activeDegree_strictAnti G).antitone hkm
    have hdom : G.Dominates v w := hG.dominates_of_degree_le hdeg_le
    exact (hdom u hwu.symm huv.symm).symm

private lemma degree_eq_partialSum_maxNeighborClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) {i : Fin (numActiveClasses G)} {u : V}
    (hu : u ∈ activeClass G i) :
    let m := maxNeighborClass G u (degree_pos_of_mem_activeClass G hu)
    G.degree u = activeClassPartialSum G (m.val + 1) - (if i ≤ m then 1 else 0) := by
  classical
  intro m
  have hu_pos : 0 < G.degree u := degree_pos_of_mem_activeClass G hu
  let K : Finset (Fin (numActiveClasses G)) := Finset.univ.filter fun k ↦ k ≤ m
  let B : Finset V := K.biUnion (activeClass G)
  have hNB : G.neighborFinset u = B.erase u := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase]
    constructor
    · intro huw
      have hwu : w ≠ u := (G.ne_of_adj huw).symm
      have hw_pos : 0 < G.degree w := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr huw.symm⟩
      obtain ⟨k, hk⟩ := exists_mem_activeClass_of_degree_pos G hw_pos
      have hkm : k ≤ m := (adj_iff_le_maxNeighborClass hG hu_pos hk hwu).mp huw
      exact ⟨hwu, Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, hk⟩⟩
    · rintro ⟨hwu, hwB⟩
      obtain ⟨k, hkK, hwk⟩ := Finset.mem_biUnion.mp hwB
      have hkm : k ≤ m := (Finset.mem_filter.mp hkK).2
      exact (adj_iff_le_maxNeighborClass hG hu_pos hwk hwu).mpr hkm
  have hB_card : B.card = activeClassPartialSum G (m.val + 1) := by
    rw [Finset.card_biUnion]
    · rw [activeClassPartialSum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
    · intro k₁ _ k₂ _ hne
      exact activeClass_pairwiseDisjoint G hne
  have huB : u ∈ B ↔ i ≤ m := by
    simp only [B, K, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hkm, huk⟩
      obtain rfl : i = k := activeClass_index_unique G hu huk
      exact hkm
    · intro him
      exact ⟨i, him, hu⟩
  rw [← card_neighborFinset_eq_degree, hNB]
  by_cases him : i ≤ m
  · simp only [him, ↓reduceIte, Finset.card_erase_of_mem (huB.mpr him), hB_card]
  · simp only [him, ↓reduceIte, Finset.erase_eq_of_notMem (mt huB.mp him), hB_card, Nat.sub_zero]

private lemma maxNeighborClass_val_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) {i : Fin (numActiveClasses G)} {u : V}
    (hu : u ∈ activeClass G i) :
    (maxNeighborClass G u (degree_pos_of_mem_activeClass G hu)).val =
      numActiveClasses G - 1 - i.val := by
  classical
  let rep : Fin (numActiveClasses G) → V := fun j ↦
    if j = i then u else (activeClass_nonempty G j).choose
  have hrep : ∀ j, rep j ∈ activeClass G j := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa [rep] using hu
    · simp only [rep, hji, ↓reduceIte]
      exact (activeClass_nonempty G j).choose_spec
  let f : Fin (numActiveClasses G) → Fin (numActiveClasses G) := fun j ↦
    maxNeighborClass G (rep j) (degree_pos_of_mem_activeClass G (hrep j))
  have hf_anti : StrictAnti f := by
    intro a b hab
    by_contra hnot
    have hle : f a ≤ f b := le_of_not_gt hnot
    have hda := degree_eq_partialSum_maxNeighborClass hG (hrep a)
    have hdb := degree_eq_partialSum_maxNeighborClass hG (hrep b)
    have hlt_deg : G.degree (rep b) < G.degree (rep a) :=
      degree_lt_of_lt_mem_activeClass G hab (hrep a) (hrep b)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hind : (if b ≤ f b then 1 else 0) ≤ (if a ≤ f b then 1 else 0) := by
        split_ifs with hb ha
        · exact le_rfl
        · exact absurd (hab.le.trans hb) ha
        · exact Nat.zero_le _
        · exact le_rfl
      change G.degree (rep a) =
          activeClassPartialSum G ((f a).val + 1) - (if a ≤ f a then 1 else 0) at hda
      change G.degree (rep b) =
          activeClassPartialSum G ((f b).val + 1) - (if b ≤ f b then 1 else 0) at hdb
      rw [heq] at hda
      omega
    · have hstep : activeClassPartialSum G ((f a).val + 1) + (activeClass G (f b)).card ≤
          activeClassPartialSum G ((f b).val + 1) :=
        activeClassPartialSum_add_card_le G (Nat.succ_le_of_lt hlt)
      have hcard_pos : 1 ≤ (activeClass G (f b)).card :=
        Finset.card_pos.mpr (activeClass_nonempty G (f b))
      change G.degree (rep a) =
          activeClassPartialSum G ((f a).val + 1) - (if a ≤ f a then 1 else 0) at hda
      change G.degree (rep b) =
          activeClassPartialSum G ((f b).val + 1) - (if b ≤ f b then 1 else 0) at hdb
      have h1 : G.degree (rep a) ≤ activeClassPartialSum G ((f a).val + 1) := by omega
      have h2 : activeClassPartialSum G ((f b).val + 1) - 1 ≤ G.degree (rep b) := by
        split_ifs at hdb <;> omega
      omega
  have hfi := strictAnti_fin_eq_rev f hf_anti i
  simpa [f, rep] using hfi

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a finite threshold graph, vertices in the same active degree class are twin-equivalent. -/
theorem IsThresholdGraph.activeClass_isTwinEquiv (hG : G.IsThresholdGraph)
    (i : Fin (numActiveClasses G)) {u v : V} (hu : u ∈ activeClass G i)
    (hv : v ∈ activeClass G i) : G.IsTwinEquiv u v :=
  hG.isTwinEquiv_of_degree_eq (degree_eq_of_mem_activeClass G hu hv)

/-- In a finite threshold graph, vertices in earlier active degree classes have strictly larger
degree than vertices in later active classes. -/
theorem IsThresholdGraph.activeClass_degree_strictAnti (_ : G.IsThresholdGraph)
    {i j : Fin (numActiveClasses G)} (hij : i < j) {u v : V}
    (hu : u ∈ activeClass G i) (hv : v ∈ activeClass G j) :
    G.degree v < G.degree u :=
  degree_lt_of_lt_mem_activeClass G hij hu hv

/-- Anti-diagonal adjacency rule between distinct active twin classes of a finite threshold graph:
for `i ≠ j`, `u ∈ activeClass G i`, and `v ∈ activeClass G j`, `G.Adj u v` holds if and only if
`i.1 + j.1 + 1 ≤ numActiveClasses G`. -/
theorem IsThresholdGraph.activeClass_adj_iff_of_ne (hG : G.IsThresholdGraph)
    {i j : Fin (numActiveClasses G)} (hij : i ≠ j) {u v : V}
    (hu : u ∈ activeClass G i) (hv : v ∈ activeClass G j) :
    G.Adj u v ↔ i.val + j.val + 1 ≤ numActiveClasses G := by
  have hvu : v ≠ u := fun h ↦ hij (activeClass_index_unique G hu (h ▸ hv))
  rw [adj_iff_le_maxNeighborClass hG (degree_pos_of_mem_activeClass G hu) hv hvu,
    Fin.le_def, maxNeighborClass_val_eq hG hu]
  have hi := i.isLt
  omega

/-- Every active twin class `activeClass G i` of a finite threshold graph with
`2 * i.1 + 1 ≤ numActiveClasses G` is a clique. -/
theorem IsThresholdGraph.activeClass_isClique_of_le (hG : G.IsThresholdGraph)
    (i : Fin (numActiveClasses G)) (hi : 2 * i.val + 1 ≤ numActiveClasses G) :
    G.IsClique (activeClass G i : Set V) := by
  intro u hu v hv huv
  rw [Finset.mem_coe] at hu hv
  rw [adj_iff_le_maxNeighborClass hG (degree_pos_of_mem_activeClass G hu) hv huv.symm,
    Fin.le_def, maxNeighborClass_val_eq hG hu]
  omega

/-- Every active twin class `activeClass G i` of a finite threshold graph with
`numActiveClasses G < 2 * i.1 + 1` is an independent set. -/
theorem IsThresholdGraph.activeClass_isIndepSet_of_gt (hG : G.IsThresholdGraph)
    (i : Fin (numActiveClasses G)) (hi : numActiveClasses G < 2 * i.val + 1) :
    G.IsIndepSet (activeClass G i : Set V) := by
  intro u hu v hv huv hadj
  rw [Finset.mem_coe] at hu hv
  have hle :=
    (adj_iff_le_maxNeighborClass hG (degree_pos_of_mem_activeClass G hu) hv huv.symm).mp hadj
  rw [Fin.le_def, maxNeighborClass_val_eq hG hu] at hle
  omega

/-- Every active twin class of a finite threshold graph is either a clique or an independent set. -/
theorem IsThresholdGraph.activeClass_isClique_or_isIndepSet (hG : G.IsThresholdGraph)
    (i : Fin (numActiveClasses G)) :
    G.IsClique (activeClass G i : Set V) ∨ G.IsIndepSet (activeClass G i : Set V) := by
  by_cases hi : 2 * i.val + 1 ≤ numActiveClasses G
  · exact Or.inl (hG.activeClass_isClique_of_le i hi)
  · exact Or.inr (hG.activeClass_isIndepSet_of_gt i (by omega))

/-- Exact staircase degree identity in a finite threshold graph: every vertex `v ∈ activeClass G i`
has degree `activeClassPartialSum G (numActiveClasses G - i.1) - 1_{2 * i + 1 ≤ r}`. -/
theorem IsThresholdGraph.degree_of_mem_activeClass (hG : G.IsThresholdGraph)
    (i : Fin (numActiveClasses G)) {v : V} (hv : v ∈ activeClass G i) :
    G.degree v = activeClassPartialSum G (numActiveClasses G - i.val) -
      (if 2 * i.val + 1 ≤ numActiveClasses G then 1 else 0) := by
  have hdeg := degree_eq_partialSum_maxNeighborClass hG hv
  dsimp only at hdeg
  have hm := maxNeighborClass_val_eq hG hv
  have hi := i.isLt
  have hidx : (maxNeighborClass G v (degree_pos_of_mem_activeClass G hv)).val + 1 =
      numActiveClasses G - i.val := by omega
  have hcond : i ≤ maxNeighborClass G v (degree_pos_of_mem_activeClass G hv) ↔
      2 * i.val + 1 ≤ numActiveClasses G := by
    rw [Fin.le_def, hm]
    omega
  simp only [hdeg, hidx, hcond]

/-- Combined active twin-class staircase decomposition theorem for finite threshold graphs. -/
theorem IsThresholdGraph.exists_activeStaircase (hG : G.IsThresholdGraph) :
    (∀ (i : Fin (numActiveClasses G)) {u v : V},
      u ∈ activeClass G i → v ∈ activeClass G i → G.IsTwinEquiv u v) ∧
    (∀ {i j : Fin (numActiveClasses G)}, i < j →
      ∀ u ∈ activeClass G i, ∀ v ∈ activeClass G j, G.degree v < G.degree u) ∧
    (∀ {i j : Fin (numActiveClasses G)}, i ≠ j →
      ∀ u ∈ activeClass G i, ∀ v ∈ activeClass G j,
        G.Adj u v ↔ i.val + j.val + 1 ≤ numActiveClasses G) ∧
    (∀ i : Fin (numActiveClasses G),
      2 * i.val + 1 ≤ numActiveClasses G → G.IsClique (activeClass G i : Set V)) ∧
    (∀ i : Fin (numActiveClasses G),
      numActiveClasses G < 2 * i.val + 1 → G.IsIndepSet (activeClass G i : Set V)) ∧
    (∀ (i : Fin (numActiveClasses G)) {v : V}, v ∈ activeClass G i →
      G.degree v = activeClassPartialSum G (numActiveClasses G - i.val) -
        (if 2 * i.val + 1 ≤ numActiveClasses G then 1 else 0)) :=
  ⟨fun i _ _ hu hv ↦ hG.activeClass_isTwinEquiv i hu hv,
   fun hij _ hu _ hv ↦ hG.activeClass_degree_strictAnti hij hu hv,
   fun hij _ hu _ hv ↦ hG.activeClass_adj_iff_of_ne hij hu hv,
   fun i hi ↦ hG.activeClass_isClique_of_le i hi,
   fun i hi ↦ hG.activeClass_isIndepSet_of_gt i hi,
   fun i _ hv ↦ hG.degree_of_mem_activeClass i hv⟩

end ActiveStaircase

/-! ### Concrete domination and active-class witnesses -/

section ConcreteWitnesses

/-- On the 4-vertex diamond graph `diamondGraph` (`K_4 - e`), there are `2` active twin classes:
`{1, 2}` (a clique of degree `3`) and `{0, 3}` (an independent set of degree `2`). -/
theorem numActiveClasses_diamondGraph : numActiveClasses diamondGraph = 2 := by
  decide

/-- The active twin classes of `diamondGraph` satisfy the staircase decomposition with degrees
`3` and `2` and sizes `2` and `2`. -/
theorem diamondGraph_activeClass_witness :
    diamondGraph.IsThresholdGraph ∧
    numActiveClasses diamondGraph = 2 ∧
    activeDegree diamondGraph ⟨0, by decide⟩ = 3 ∧
    activeDegree diamondGraph ⟨1, by decide⟩ = 2 ∧
    (activeClass diamondGraph ⟨0, by decide⟩).card = 2 ∧
    (activeClass diamondGraph ⟨1, by decide⟩).card = 2 := by
  have hthr : diamondGraph.IsThresholdGraph := by
    rw [diamondGraph_eq_weightedThresholdGraph]
    exact isThresholdGraph_weightedThresholdGraph _ _
  have hnum : numActiveClasses diamondGraph = 2 := numActiveClasses_diamondGraph
  let i0 : Fin (numActiveClasses diamondGraph) := ⟨0, by decide⟩
  let i1 : Fin (numActiveClasses diamondGraph) := ⟨1, by decide⟩
  have hlt : i0 < i1 := by decide
  have hd_lt : activeDegree diamondGraph i1 < activeDegree diamondGraph i0 :=
    activeDegree_strictAnti diamondGraph hlt
  have hmem_deg : ∀ i : Fin (numActiveClasses diamondGraph),
      activeDegree diamondGraph i = 2 ∨ activeDegree diamondGraph i = 3 := by
    intro i
    obtain ⟨v, hv⟩ := activeClass_nonempty diamondGraph i
    rw [mem_activeClass_iff] at hv
    rw [← hv]
    fin_cases v <;> decide
  have hd0 : activeDegree diamondGraph i0 = 3 := by
    rcases hmem_deg i0 with h0 | h0 <;> rcases hmem_deg i1 with h1 | h1 <;> omega
  have hd1 : activeDegree diamondGraph i1 = 2 := by
    rcases hmem_deg i0 with h0 | h0 <;> rcases hmem_deg i1 with h1 | h1 <;> omega
  have hC0 : activeClass diamondGraph i0 = ({1, 2} : Finset (Fin 4)) := by
    ext v
    rw [mem_activeClass_iff, hd0]
    fin_cases v <;> decide
  have hC1 : activeClass diamondGraph i1 = ({0, 3} : Finset (Fin 4)) := by
    ext v
    rw [mem_activeClass_iff, hd1]
    fin_cases v <;> decide
  refine ⟨hthr, hnum, hd0, hd1, ?_, ?_⟩
  · rw [hC0]; decide
  · rw [hC1]; decide

/-- On the non-threshold 4-vertex path `pathGraph 4`, the endpoints `0` and `3` have equal degree
`1` yet are not twins, and the internal vertices `1` and `2` are incomparable under domination. -/
theorem pathGraph_four_domination_counterexample :
    (pathGraph 4).degree 0 = (pathGraph 4).degree 3 ∧
    ¬ (pathGraph 4).AreTwins 0 3 ∧
    ¬ (pathGraph 4).Dominates 1 2 ∧
    ¬ (pathGraph 4).Dominates 2 1 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro h
    have h01 : (pathGraph 4).Adj 0 1 := by decide
    have h31 : (pathGraph 4).Adj 3 1 := (h.2 1 (by decide) (by decide)).mp h01
    exact absurd h31 (by decide)
  · intro h
    have h10 : (pathGraph 4).Adj 1 0 := by decide
    have h20 : (pathGraph 4).Adj 2 0 := h 0 (by decide) h10
    exact absurd h20 (by decide)
  · intro h
    have h23 : (pathGraph 4).Adj 2 3 := by decide
    have h13 : (pathGraph 4).Adj 1 3 := h 3 (by decide) h23
    exact absurd h13 (by decide)

end ConcreteWitnesses

end SimpleGraph
