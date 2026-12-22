/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphCurvature.WeightedForman
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lin–Lu–Yau Curvature of Conference Graphs and the Conference-Graph Curvature Conjecture

This module develops the isomorphism invariance and exclusive-neighborhood matching formula for
Lin–Lu–Yau Ricci curvature (`SimpleGraph.linLuYauRicci`), specializes them to strongly regular
conference graphs with parameters `(4 * β + 1, 2 * β, β - 1, β)`, states the open conjecture on
the exact Lin–Lu–Yau curvature of strongly regular conference graphs (`β ≥ 2`), and establishes
concrete base-case and sharpness witnesses on `cycleGraph 5` (`β = 1`) and `cycleGraph 4`
(`(4, 2, 0, 2)`).

## Main declarations

- **Isomorphism invariance of `rwDriftLaplacian` and `linLuYauRicci`**:
  `SimpleGraph.Iso.rwDriftLaplacian_eq`, `SimpleGraph.Iso.linLuYauRicci_eq`.
- **Exclusive-neighborhood bijection formula for regular graphs and conference graphs**:
  `SimpleGraph.IsRegularOfDegree.linLuYauRicci_eq_of_neighborEquiv`,
  `SimpleGraph.IsSRGWith.linLuYauRicci_conference_of_neighborEquiv`,
  `SimpleGraph.IsSRGWith.half_lt_linLuYauRicci_conference_of_neighborEquiv`.
- **Conference-graph Lin–Lu–Yau curvature conjecture**:
  `SimpleGraph.ConferenceGraphRicciConjectureAt`,
  `SimpleGraph.conferenceGraphRicciConjectureAt_iff`,
  `SimpleGraph.Iso.conferenceGraphRicciConjectureAt_iff`,
  `SimpleGraph.ConferenceGraphRicciConjecture`,
  `SimpleGraph.conferenceGraphRicciConjecture_iff`,
  `SimpleGraph.conferenceGraphRicciConjecture_iff_forall_fintype`,
  `SimpleGraph.IsSRGWith.half_lt_linLuYauRicci_of_conferenceGraphRicciConjecture`.
- **Base-case and sharpness witnesses**:
  `SimpleGraph.linLuYauRicci_cycleGraph_five`,
  `SimpleGraph.not_conferenceGraphRicciConjectureAt_cycleGraph_five`,
  `SimpleGraph.linLuYauRicci_cycleGraph_four`.

## References

* Vincent Bonini, Conor Carroll, Uyen Dinh, Sydney Dye, Joshua Frederick, et al., *Condensed
  Ricci Curvature of Complete and Strongly Regular Graphs*, arXiv:1907.06733 (2019) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Isomorphism Invariance of `rwDriftLaplacian` and `linLuYauRicci` -/

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms commute with the random-walk drift Laplacian `SimpleGraph.rwDriftLaplacian`
under pullback of real-valued functions. -/
theorem Iso.rwDriftLaplacian_eq [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (f : W → ℝ)
    (u : V) :
    H.rwDriftLaplacian f (e u) = G.rwDriftLaplacian (f ∘ e) u := by
  rw [H.rwDriftLaplacian_def, G.rwDriftLaplacian_def, e.degree_eq u]
  congr 1
  have hmap : H.neighborFinset (e u) = (G.neighborFinset u).map e.toEquiv.toEmbedding := by
    ext w
    obtain ⟨z, rfl⟩ := e.surjective w
    simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding, e.map_adj_iff]
    exact ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨a, ha, heq⟩ ↦ e.injective heq ▸ ha⟩
  rw [hmap, Finset.sum_map]
  rfl

/-- Graph isomorphisms preserve the Lin–Lu–Yau Ricci curvature `SimpleGraph.linLuYauRicci` on
every pair of vertices. -/
theorem Iso.linLuYauRicci_eq [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (u v : V) :
    H.linLuYauRicci (e u) (e v) = G.linLuYauRicci u v := by
  rw [H.linLuYauRicci_def, G.linLuYauRicci_def]
  congr 1
  ext r
  constructor
  · rintro ⟨f, hlip, hf1, rfl⟩
    refine ⟨f ∘ e, fun x y hxy ↦ hlip (e x) (e y) (e.map_adj_iff.mpr hxy), hf1, ?_⟩
    rw [e.rwDriftLaplacian_eq f v, e.rwDriftLaplacian_eq f u]
  · rintro ⟨g, hlip, hg1, rfl⟩
    refine ⟨g ∘ e.symm, fun x y hxy ↦ hlip (e.symm x) (e.symm y) (e.symm.map_adj_iff.mpr hxy), ?_,
      ?_⟩
    · simpa using hg1
    · have hcomp : (g ∘ e.symm) ∘ e = g := funext fun z ↦ by simp
      rw [e.rwDriftLaplacian_eq (g ∘ e.symm) v, e.rwDriftLaplacian_eq (g ∘ e.symm) u, hcomp]

end IsoInvariance

/-! ### 2. Exclusive-Neighborhood Matching Formula for Lin–Lu–Yau Curvature -/

section MatchingFormula

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma neighborFinset_sdiff_decomp {u v : V} (huv : G.Adj u v) :
    G.neighborFinset u =
      (G.neighborFinset u \ insert v (G.neighborFinset v)) ∪
        ((G.neighborFinset u ∩ G.neighborFinset v) ∪ {v}) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
    Finset.mem_singleton, mem_neighborFinset]
  constructor
  · intro huz
    by_cases hzv : z = v
    · exact Or.inr (Or.inr hzv)
    · by_cases hvz : G.Adj v z
      · exact Or.inr (Or.inl ⟨huz, hvz⟩)
      · exact Or.inl ⟨huz, fun h ↦ h.elim hzv hvz⟩
  · rintro (⟨huz, _⟩ | ⟨huz, _⟩ | rfl) <;> assumption

private lemma disjoint_excl_inter_singleton (u v : V) :
    Disjoint (G.neighborFinset u \ insert v (G.neighborFinset v))
      ((G.neighborFinset u ∩ G.neighborFinset v) ∪ {v}) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hz_not := (Finset.mem_sdiff.mp hz1).2
  rcases Finset.mem_union.mp hz2 with h1 | h2
  · exact hz_not (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)
  · exact hz_not (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h2)))

private lemma rwDriftLaplacian_diff_of_regular {d : ℕ} (hd : G.IsRegularOfDegree d) {u v : V}
    (huv : G.Adj u v) {f : V → ℝ} (hf1 : f u - f v = 1) :
    G.rwDriftLaplacian f v - G.rwDriftLaplacian f u =
      ((d : ℝ) + 1 -
        (∑ x ∈ G.neighborFinset u \ insert v (G.neighborFinset v), f x -
          ∑ y ∈ G.neighborFinset v \ insert u (G.neighborFinset u), f y)) / (d : ℝ) := by
  have hd_pos : 0 < d := by rw [← hd.degree_eq u]; exact G.degree_pos_of_adj huv
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have havg : ∀ w : V,
      G.rwDriftLaplacian f w = (d : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset w, f z) - f w := fun w ↦ by
    rw [G.rwDriftLaplacian_def, hd.degree_eq w, Finset.sum_sub_distrib, Finset.sum_const,
      G.card_neighborFinset_eq_degree, hd.degree_eq w, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hd_real.ne', one_mul]
  have hdisj_u : Disjoint (G.neighborFinset u ∩ G.neighborFinset v) {v} := by simp
  have hdisj_v : Disjoint (G.neighborFinset v ∩ G.neighborFinset u) {u} := by simp
  have hsum_u : ∑ z ∈ G.neighborFinset u, f z =
      (∑ x ∈ G.neighborFinset u \ insert v (G.neighborFinset v), f x) +
        (∑ z ∈ G.neighborFinset u ∩ G.neighborFinset v, f z) + f v := by
    conv_lhs => rw [neighborFinset_sdiff_decomp huv]
    rw [Finset.sum_union (disjoint_excl_inter_singleton u v), Finset.sum_union hdisj_u,
      Finset.sum_singleton, add_assoc]
  have hsum_v : ∑ z ∈ G.neighborFinset v, f z =
      (∑ y ∈ G.neighborFinset v \ insert u (G.neighborFinset u), f y) +
        (∑ z ∈ G.neighborFinset u ∩ G.neighborFinset v, f z) + f u := by
    conv_lhs => rw [neighborFinset_sdiff_decomp huv.symm]
    rw [Finset.sum_union (disjoint_excl_inter_singleton v u), Finset.sum_union hdisj_v,
      Finset.sum_singleton, Finset.inter_comm (G.neighborFinset v), add_assoc]
  have hfu : f u = f v + 1 := by linarith
  rw [havg v, havg u, hsum_u, hsum_v, hfu]
  field_simp [hd_real.ne']
  ring

/-- **Exclusive-neighborhood matching curvature formula (Smith 2014)**: on a finite `d`-regular
graph `G`, if across an edge `G.Adj u v` there is an adjacency-preserving bijection `σ` between
the exclusive neighborhoods `N_u = Γ(u) \ ({v} ∪ Γ(v))` and `N_v = Γ(v) \ ({u} ∪ Γ(u))`, then
`G.linLuYauRicci u v = (|Γ(u) ∩ Γ(v)| + 2) / d`. -/
theorem IsRegularOfDegree.linLuYauRicci_eq_of_neighborEquiv {d : ℕ} (hd : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v)
    (σ : ↥(G.neighborFinset u \ insert v (G.neighborFinset v)) ≃
      ↥(G.neighborFinset v \ insert u (G.neighborFinset u)))
    (hadj : ∀ x, G.Adj x.val (σ x).val) :
    G.linLuYauRicci u v = (((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) + 2) / (d : ℝ) := by
  let Nu := G.neighborFinset u \ insert v (G.neighborFinset v)
  let Nv := G.neighborFinset v \ insert u (G.neighborFinset u)
  let T := G.neighborFinset u ∩ G.neighborFinset v
  have hd_pos : 0 < d := by rw [← hd.degree_eq u]; exact G.degree_pos_of_adj huv
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hdisj_Tv : Disjoint T {v} := by
    rw [Finset.disjoint_singleton_right]
    simp [T]
  have hcard_u : d = Nu.card + T.card + 1 := by
    have hc := congrArg Finset.card (neighborFinset_sdiff_decomp huv)
    rw [G.card_neighborFinset_eq_degree, hd.degree_eq u,
      Finset.card_union_of_disjoint (disjoint_excl_inter_singleton u v),
      Finset.card_union_of_disjoint hdisj_Tv, Finset.card_singleton] at hc
    omega
  have hcast : ((d : ℝ) + 1 - (Nu.card : ℝ)) / (d : ℝ) = ((T.card : ℝ) + 2) / (d : ℝ) := by
    have hd_eq : (d : ℝ) = (Nu.card : ℝ) + (T.card : ℝ) + 1 := by exact_mod_cast hcard_u
    rw [hd_eq]
    ring
  let f₀ : V → ℝ := fun z ↦ if z = u ∨ z ∈ Nu then 1 else 0
  have hv_not : ¬ (v = u ∨ v ∈ Nu) := by
    rintro (rfl | hvNu)
    · exact huv.ne rfl
    · exact (Finset.mem_sdiff.mp hvNu).2 (Finset.mem_insert_self v _)
  have hf₀_lip : ∀ a b : V, G.Adj a b → |f₀ a - f₀ b| ≤ 1 := fun a b _ ↦ by
    dsimp only [f₀]
    split_ifs <;> norm_num
  have hf₀_uv : f₀ u - f₀ v = 1 := by
    have hfu : f₀ u = 1 := ite_eq_left (Or.inl rfl)
    have hfv : f₀ v = 0 := ite_eq_right fun h ↦ absurd h hv_not
    linarith
  have hf₀_val : G.rwDriftLaplacian f₀ v - G.rwDriftLaplacian f₀ u =
      ((T.card : ℝ) + 2) / (d : ℝ) := by
    rw [rwDriftLaplacian_diff_of_regular hd huv hf₀_uv]
    have hsum_Nu : ∑ x ∈ Nu, f₀ x = (Nu.card : ℝ) := by
      have hterm : ∀ x ∈ Nu, f₀ x = 1 := fun x hx ↦ ite_eq_left (Or.inr hx)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_Nv : ∑ y ∈ Nv, f₀ y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦ by
        rcases h with rfl | hyNu
        · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_self _ _)
        · exact (Finset.mem_sdiff.mp hyNu).2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hy).1)
    rw [hsum_Nu, hsum_Nv, sub_zero, hcast]
  rw [G.linLuYauRicci_def]
  refine IsLeast.csInf_eq ⟨⟨f₀, hf₀_lip, hf₀_uv, hf₀_val.symm⟩, ?_⟩
  rintro _ ⟨f, hlip, hf1, rfl⟩
  rw [rwDriftLaplacian_diff_of_regular hd huv hf1, ← hcast]
  have hdiff_le : ∑ x ∈ Nu, f x - ∑ y ∈ Nv, f y ≤ (Nu.card : ℝ) := by
    have h1 : ∑ x ∈ Nu, f x = ∑ x : Nu, f x.val := (Finset.sum_coe_sort Nu f).symm
    have h2 : ∑ y ∈ Nv, f y = ∑ x : Nu, f (σ x).val := by
      rw [← Finset.sum_coe_sort Nv f]
      exact (Equiv.sum_comp σ fun y : Nv ↦ f y.val).symm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    calc ∑ x : Nu, (f x.val - f (σ x).val)
        ≤ ∑ _x : Nu, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ (le_abs_self _).trans (hlip x.val (σ x).val (hadj x))
      _ = (Nu.card : ℝ) := by simp
  exact div_le_div_of_nonneg_right (by linarith) hd_real.le

/-- **Perfect-matching reduction for strongly regular conference graphs**: if `G` is a strongly
regular conference graph with parameters `(4 * β + 1, 2 * β, β - 1, β)` (`1 ≤ β`) and `σ` is an
adjacency-preserving bijection between the exclusive neighborhoods of an edge `G.Adj u v`, then
`G.linLuYauRicci u v = 1 / 2 + 1 / (2 * β)`. -/
theorem IsSRGWith.linLuYauRicci_conference_of_neighborEquiv {β : ℕ}
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) (hβ : 1 ≤ β) {u v : V} (huv : G.Adj u v)
    (σ : ↥(G.neighborFinset u \ insert v (G.neighborFinset v)) ≃
      ↥(G.neighborFinset v \ insert u (G.neighborFinset u)))
    (hadj : ∀ x, G.Adj x.val (σ x).val) :
    G.linLuYauRicci u v = 1 / 2 + 1 / (2 * (β : ℝ)) := by
  rw [hG.regular.linLuYauRicci_eq_of_neighborEquiv huv σ hadj,
    G.card_neighborFinset_inter_eq_card_commonNeighbors, hG.of_adj u v huv]
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.2 hβ
  rw [Nat.cast_sub hβ, Nat.cast_one]
  push_cast
  field_simp [hβ_pos.ne']
  ring

/-- Whenever a strongly regular conference graph with `1 ≤ β` admits an adjacency-preserving
bijection between the exclusive neighborhoods of an edge `G.Adj u v`, its Lin–Lu–Yau Ricci
curvature satisfies `1 / 2 < G.linLuYauRicci u v`. -/
theorem IsSRGWith.half_lt_linLuYauRicci_conference_of_neighborEquiv {β : ℕ}
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) (hβ : 1 ≤ β) {u v : V} (huv : G.Adj u v)
    (σ : ↥(G.neighborFinset u \ insert v (G.neighborFinset v)) ≃
      ↥(G.neighborFinset v \ insert u (G.neighborFinset u)))
    (hadj : ∀ x, G.Adj x.val (σ x).val) :
    1 / 2 < G.linLuYauRicci u v := by
  rw [hG.linLuYauRicci_conference_of_neighborEquiv hβ huv σ hadj]
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.2 hβ
  have hdiv_pos : 0 < 1 / (2 * (β : ℝ)) := by positivity
  linarith

end MatchingFormula

/-! ### 3. Open Conjecture on the Lin–Lu–Yau Curvature of Conference Graphs -/

section Conjecture

/-- Object-level statement of the **Bonini–Carroll–Dinh–Dye–Frederick–Pearse Conference-Graph
Curvature Conjecture** (2020) at `(G, β)`: if `G` is strongly regular with parameters
`(4 * β + 1, 2 * β, β - 1, β)`, then every edge `G.Adj x y` has Lin–Lu–Yau Ricci curvature
`G.linLuYauRicci x y = 1 / 2 + 1 / (2 * β)`. -/
def ConferenceGraphRicciConjectureAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℕ) : Prop :=
  G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β →
    ∀ x y : V, G.Adj x y → G.linLuYauRicci x y = 1 / 2 + 1 / (2 * (β : ℝ))

/-- Unfolding characterization of `SimpleGraph.ConferenceGraphRicciConjectureAt`. -/
@[simp, grind =]
theorem conferenceGraphRicciConjectureAt_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℕ) :
    G.ConferenceGraphRicciConjectureAt β ↔
      (G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β →
        ∀ x y : V, G.Adj x y → G.linLuYauRicci x y = 1 / 2 + 1 / (2 * (β : ℝ))) := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.ConferenceGraphRicciConjectureAt`. -/
theorem Iso.conferenceGraphRicciConjectureAt_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (β : ℕ) :
    H.ConferenceGraphRicciConjectureAt β ↔ G.ConferenceGraphRicciConjectureAt β := by
  rw [SimpleGraph.conferenceGraphRicciConjectureAt_iff,
    SimpleGraph.conferenceGraphRicciConjectureAt_iff]
  constructor
  · intro hH hG x y hxy
    rw [← e.linLuYauRicci_eq x y]
    exact hH (e.isSRGWith_iff.mp hG) (e x) (e y) (e.map_adj_iff.mpr hxy)
  · intro hG hH x y hxy
    rw [← e.symm.linLuYauRicci_eq x y]
    exact hG (e.symm.isSRGWith_iff.mp hH) (e.symm x) (e.symm y) (e.symm.map_adj_iff.mpr hxy)

/-- **Bonini–Carroll–Dinh–Dye–Frederick–Pearse Conference-Graph Curvature Conjecture** (*Involve*
13 (2020), 559–576, Conjecture 1.7): for every integer `β ≥ 2` and every strongly regular
conference graph `G` on `4 * β + 1` vertices with parameters `(4 * β + 1, 2 * β, β - 1, β)`,
every edge `x ~ y` satisfies `G.linLuYauRicci x y = 1 / 2 + 1 / (2 * β)`. -/
def ConferenceGraphRicciConjecture : Prop :=
  ∀ (β : ℕ), 2 ≤ β → ∀ (G : SimpleGraph (Fin (4 * β + 1))) [DecidableRel G.Adj],
    G.ConferenceGraphRicciConjectureAt β

/-- Unfolding characterization of `SimpleGraph.ConferenceGraphRicciConjecture`. -/
@[simp, grind =]
theorem conferenceGraphRicciConjecture_iff :
    ConferenceGraphRicciConjecture ↔
      ∀ (β : ℕ), 2 ≤ β → ∀ (G : SimpleGraph (Fin (4 * β + 1))) [DecidableRel G.Adj],
        G.ConferenceGraphRicciConjectureAt β := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.ConferenceGraphRicciConjecture` over
arbitrary finite vertex types `V : Type u`. -/
theorem conferenceGraphRicciConjecture_iff_forall_fintype.{u} :
    ConferenceGraphRicciConjecture ↔
      ∀ ⦃V : Type u⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℕ),
        2 ≤ β → G.ConferenceGraphRicciConjectureAt β := by
  refine ⟨fun h V _ G _ β hβ hG ↦ ?_, fun h β hβ G _ ↦ ?_⟩
  · classical
    have he : Fintype.card V = Fintype.card (Fin (4 * β + 1)) := by
      rw [hG.card, Fintype.card_fin]
    let e : V ≃ Fin (4 * β + 1) := Fintype.equivOfCardEq he
    let H : SimpleGraph (Fin (4 * β + 1)) :=
      { Adj a b := G.Adj (e.symm a) (e.symm b)
        symm := ⟨fun _ _ hab ↦ hab.symm⟩
        loopless := ⟨fun _ ha ↦ G.loopless.irrefl _ ha⟩ }
    let iso : G ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
          simp }
    exact ((iso.conferenceGraphRicciConjectureAt_iff β).mp
      (conferenceGraphRicciConjecture_iff.mp h β hβ H)) hG
  · classical
    let e : ULift.{u} (Fin (4 * β + 1)) ≃ Fin (4 * β + 1) := Equiv.ulift
    let H : SimpleGraph (ULift.{u} (Fin (4 * β + 1))) :=
      { Adj a b := G.Adj (e a) (e b)
        symm := ⟨fun _ _ hab ↦ hab.symm⟩
        loopless := ⟨fun _ ha ↦ G.loopless.irrefl _ ha⟩ }
    let iso : H ≃g G :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    exact (iso.conferenceGraphRicciConjectureAt_iff β).mpr (h H β hβ)

/-- Conditional consequence of `SimpleGraph.ConferenceGraphRicciConjecture`: assuming the
conjecture, every strongly regular conference graph with `2 ≤ β` on any finite vertex type has
Lin–Lu–Yau Ricci curvature strictly greater than `1 / 2` along every edge. -/
theorem IsSRGWith.half_lt_linLuYauRicci_of_conferenceGraphRicciConjecture
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconj : ConferenceGraphRicciConjecture) {β : ℕ} (hβ : 2 ≤ β)
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) {x y : V} (hxy : G.Adj x y) :
    1 / 2 < G.linLuYauRicci x y := by
  have heq :=
    (conferenceGraphRicciConjecture_iff_forall_fintype.mp hconj G β hβ) hG x y hxy
  rw [heq]
  have hβ_pos : (0 : ℝ) < β := by positivity
  have hdiv_pos : 0 < 1 / (2 * (β : ℝ)) := by positivity
  linarith

end Conjecture

/-! ### 4. Base-Case (`β = 1`, `C₅`) and Sharpness (`C₄`) Witnesses -/

section Witnesses

/-- Every edge of the `5`-cycle `cycleGraph 5` has Lin–Lu–Yau Ricci curvature `1 / 2`. -/
theorem linLuYauRicci_cycleGraph_five {x y : Fin 5} (hxy : (cycleGraph 5).Adj x y) :
    (cycleGraph 5).linLuYauRicci x y = 1 / 2 := by
  have hbase : (cycleGraph 5).linLuYauRicci 0 1 = 1 / 2 := by
    have h01 : (cycleGraph 5).Adj 0 1 := by decide
    have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    let f₀ : Fin 5 → ℝ := ![1, 0, -1, 0, 1]
    have hlip₀ : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → |f₀ a - f₀ b| ≤ 1 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        (try exact absurd hab (by decide)) <;>
        norm_num [f₀]
    have hf1₀ : f₀ 0 - f₀ 1 = 1 := by norm_num [f₀]
    have hL : (cycleGraph 5).neighborFinset 0 \ insert 1 ((cycleGraph 5).neighborFinset 1) =
        {4} := by decide
    have hR : (cycleGraph 5).neighborFinset 1 \ insert 0 ((cycleGraph 5).neighborFinset 0) =
        {2} := by decide
    have hval₀ : (cycleGraph 5).rwDriftLaplacian f₀ 1 - (cycleGraph 5).rwDriftLaplacian f₀ 0 =
        1 / 2 := by
      rw [rwDriftLaplacian_diff_of_regular hreg h01 hf1₀, hL, hR,
        Finset.sum_singleton, Finset.sum_singleton]
      have hf4 : f₀ 4 = 1 := rfl
      have hf2 : f₀ 2 = -1 := rfl
      rw [hf4, hf2]
      push_cast
      norm_num
    rw [(cycleGraph 5).linLuYauRicci_def]
    refine IsLeast.csInf_eq ⟨⟨f₀, hlip₀, hf1₀, hval₀.symm⟩, ?_⟩
    rintro _ ⟨f, hlip, hf1, rfl⟩
    rw [rwDriftLaplacian_diff_of_regular hreg h01 hf1, hL, hR,
      Finset.sum_singleton, Finset.sum_singleton]
    have h43 : f 4 - f 3 ≤ 1 := (le_abs_self _).trans (hlip 4 3 (by decide))
    have h32 : f 3 - f 2 ≤ 1 := (le_abs_self _).trans (hlip 3 2 (by decide))
    have h42 : f 4 - f 2 ≤ 2 := by linarith
    push_cast
    linarith
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | rfl
  · have hiso := (TauCeti.cycleGraphAddRightIso x).linLuYauRicci_eq 0 1
    have h0 : (TauCeti.cycleGraphAddRightIso x) 0 = x := by
      simp [TauCeti.cycleGraphAddRightIso_apply]
    have h1 : (TauCeti.cycleGraphAddRightIso x) 1 = x + 1 := by
      simp [TauCeti.cycleGraphAddRightIso_apply, add_comm]
    rw [h0, h1] at hiso
    exact hiso.trans hbase
  · have h10 : (cycleGraph 5).linLuYauRicci 1 0 = 1 / 2 := by
      have heq := (TauCeti.cycleGraphSubLeftIso (1 : Fin 5)).linLuYauRicci_eq 0 1
      have hr0 : (TauCeti.cycleGraphSubLeftIso (1 : Fin 5)) 0 = 1 := by
        simp [TauCeti.cycleGraphSubLeftIso_apply]
      have hr1 : (TauCeti.cycleGraphSubLeftIso (1 : Fin 5)) 1 = 0 := by
        simp [TauCeti.cycleGraphSubLeftIso_apply]
      rw [hr0, hr1] at heq
      exact heq.trans hbase
    have hiso := (TauCeti.cycleGraphAddRightIso y).linLuYauRicci_eq 1 0
    have hy1 : (TauCeti.cycleGraphAddRightIso y) 1 = y + 1 := by
      simp [TauCeti.cycleGraphAddRightIso_apply, add_comm]
    have hy0 : (TauCeti.cycleGraphAddRightIso y) 0 = y := by
      simp [TauCeti.cycleGraphAddRightIso_apply]
    rw [hy1, hy0] at hiso
    exact hiso.trans h10

/-- **Sharpness of `2 ≤ β` at `β = 1` (`cycleGraph 5`)**: the `5`-cycle `cycleGraph 5` is a
strongly regular graph with conference parameters `(5, 2, 0, 1)` (`β = 1`), yet its Lin–Lu–Yau
Ricci curvature is `1 / 2` rather than `1 / 2 + 1 / (2 * 1) = 1`, refuting
`ConferenceGraphRicciConjectureAt 1`. -/
theorem not_conferenceGraphRicciConjectureAt_cycleGraph_five :
    (cycleGraph 5).IsSRGWith (4 * 1 + 1) (2 * 1) (1 - 1) 1 ∧
      ¬ (cycleGraph 5).ConferenceGraphRicciConjectureAt 1 := by
  refine ⟨isSRGWith_cycleGraph_five, fun h ↦ ?_⟩
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have hval := (conferenceGraphRicciConjectureAt_iff (cycleGraph 5) 1).mp h
    isSRGWith_cycleGraph_five 0 1 h01
  rw [linLuYauRicci_cycleGraph_five h01] at hval
  norm_num at hval

/-- **Positive matching-formula witness (`cycleGraph 4`)**: every edge of the `4`-cycle
`cycleGraph 4` (`K_{2, 2}`) has Lin–Lu–Yau Ricci curvature `1`, matching the exclusive-neighborhood
bijection formula `(0 + 2) / 2 = 1`. -/
theorem linLuYauRicci_cycleGraph_four {x y : Fin 4} (hxy : (cycleGraph 4).Adj x y) :
    (cycleGraph 4).linLuYauRicci x y = 1 := by
  have hbase : (cycleGraph 4).linLuYauRicci 0 1 = 1 := by
    have h01 : (cycleGraph 4).Adj 0 1 := by decide
    have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    have hL : (cycleGraph 4).neighborFinset 0 \ insert 1 ((cycleGraph 4).neighborFinset 1) =
        {3} := by decide
    have hR : (cycleGraph 4).neighborFinset 1 \ insert 0 ((cycleGraph 4).neighborFinset 0) =
        {2} := by decide
    have hT : ((cycleGraph 4).neighborFinset 0 ∩ (cycleGraph 4).neighborFinset 1).card = 0 := by
      decide
    let σ : ↥((cycleGraph 4).neighborFinset 0 \ insert 1 ((cycleGraph 4).neighborFinset 1)) ≃
        ↥((cycleGraph 4).neighborFinset 1 \ insert 0 ((cycleGraph 4).neighborFinset 0)) :=
      { toFun := fun _ ↦ ⟨2, by rw [hR]; simp⟩
        invFun := fun _ ↦ ⟨3, by rw [hL]; simp⟩
        left_inv := fun ⟨a, ha⟩ ↦ by rw [hL, Finset.mem_singleton] at ha; subst ha; rfl
        right_inv := fun ⟨b, hb⟩ ↦ by rw [hR, Finset.mem_singleton] at hb; subst hb; rfl }
    have hadj : ∀ z, (cycleGraph 4).Adj z.val (σ z).val := by
      rintro ⟨a, ha⟩
      have ha3 : a = 3 := by rwa [hL, Finset.mem_singleton] at ha
      subst ha3
      change (cycleGraph 4).Adj 3 2
      decide
    rw [hreg.linLuYauRicci_eq_of_neighborEquiv h01 σ hadj, hT]
    norm_num
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | rfl
  · have hiso := (TauCeti.cycleGraphAddRightIso x).linLuYauRicci_eq 0 1
    have h0 : (TauCeti.cycleGraphAddRightIso x) 0 = x := by
      simp [TauCeti.cycleGraphAddRightIso_apply]
    have h1 : (TauCeti.cycleGraphAddRightIso x) 1 = x + 1 := by
      simp [TauCeti.cycleGraphAddRightIso_apply, add_comm]
    rw [h0, h1] at hiso
    exact hiso.trans hbase
  · have h10 : (cycleGraph 4).linLuYauRicci 1 0 = 1 := by
      have heq := (TauCeti.cycleGraphSubLeftIso (1 : Fin 4)).linLuYauRicci_eq 0 1
      have hr0 : (TauCeti.cycleGraphSubLeftIso (1 : Fin 4)) 0 = 1 := by
        simp [TauCeti.cycleGraphSubLeftIso_apply]
      have hr1 : (TauCeti.cycleGraphSubLeftIso (1 : Fin 4)) 1 = 0 := by
        simp [TauCeti.cycleGraphSubLeftIso_apply]
      rw [hr0, hr1] at heq
      exact heq.trans hbase
    have hiso := (TauCeti.cycleGraphAddRightIso y).linLuYauRicci_eq 1 0
    have hy1 : (TauCeti.cycleGraphAddRightIso y) 1 = y + 1 := by
      simp [TauCeti.cycleGraphAddRightIso_apply, add_comm]
    have hy0 : (TauCeti.cycleGraphAddRightIso y) 0 = y := by
      simp [TauCeti.cycleGraphAddRightIso_apply]
    rw [hy1, hy0] at hiso
    exact hiso.trans h10

end Witnesses

end SimpleGraph
