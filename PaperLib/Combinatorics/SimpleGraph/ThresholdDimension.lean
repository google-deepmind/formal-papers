module

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal
import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-!
# Threshold Dimension and Restricted Threshold Dimension of Simple Graphs

This module introduces the **threshold dimension** (`SimpleGraph.thresholdDim`) and **restricted
threshold dimension** (`SimpleGraph.restrictedThresholdDim`) of a simple graph on arbitrary
(possibly infinite) vertex types `V : Type*` and develops their core API:

1. **Threshold dimension (`def:sg_threshold_dim`, `prop:sg_threshold_dim_basic`)**:
   - `SimpleGraph.thresholdDim G` is the minimum metric dimension `H.metricDim` over all spanning
     supergraphs `H ≥ G` on the same vertex type `V`.
   - Unconditional attainment (`SimpleGraph.exists_supergraph_metricDim_eq_thresholdDim`),
     monotonicity in `G`, characterizations via `≤` and `≥`, bounds by `G.metricDim` and
     `Fintype.card V - 1`, subsingleton and nontrivial bounds, exact value on `⊤`, and graph
     isomorphism invariance.
2. **Restricted threshold dimension (`def:sg_restricted_threshold_dim`,
   `prop:sg_restricted_threshold_dim_basic`)**:
   - `SimpleGraph.restrictedThresholdDim G` is the minimum metric dimension `H.metricDim` over all
     threshold spanning supergraphs `H ≥ G`.
   - Unconditional attainment
     (`SimpleGraph.exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim`),
     monotonicity, threshold-graph upper bound, inequality `G.thresholdDim ≤
     G.restrictedThresholdDim`, nontrivial and subsingleton values, exact value on `⊤`, and graph
     isomorphism invariance.
3. **Connected threshold graph diameter and dimension bounds (`thm:sg_threshold_diam_two_bounds`)**:
   - Every finite connected threshold graph has extended diameter at most `2`
     (`SimpleGraph.IsThresholdGraph.ediam_le_two`).
   - Every finite connected threshold graph on at least `4` vertices has metric dimension at least
     `2` (`SimpleGraph.two_le_metricDim_of_isThresholdGraph`), and consequently every finite
     connected graph on at least `4` vertices has restricted threshold dimension at least `2`
     (`SimpleGraph.two_le_restrictedThresholdDim_of_connected`).
4. **Separation and reducibility witnesses (`rem:sg_threshold_dim_witnesses`)**:
   - On `Fin 4`, `pathGraph 4` separates threshold dimension from restricted threshold dimension:
     `(pathGraph 4).thresholdDim = 1 < 2 = (pathGraph 4).restrictedThresholdDim`.
   - On `Fin 5`, `starGraph (0 : Fin 5)` separates threshold dimension from metric dimension:
     `(starGraph (0 : Fin 5)).thresholdDim = 2 < 3 = (starGraph (0 : Fin 5)).metricDim`.

## Main declarations

* `SimpleGraph.thresholdDim`, `SimpleGraph.thresholdDim_def`,
  `SimpleGraph.exists_supergraph_metricDim_eq_thresholdDim`,
  `SimpleGraph.thresholdDim_le_metricDim`, `SimpleGraph.thresholdDim_mono`,
  `SimpleGraph.Iso.thresholdDim_eq`, `SimpleGraph.thresholdDim_top`.
* `SimpleGraph.restrictedThresholdDim`, `SimpleGraph.restrictedThresholdDim_def`,
  `SimpleGraph.exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim`,
  `SimpleGraph.restrictedThresholdDim_le_metricDim_of_isThresholdGraph`,
  `SimpleGraph.thresholdDim_le_restrictedThresholdDim`,
  `SimpleGraph.restrictedThresholdDim_mono`, `SimpleGraph.Iso.restrictedThresholdDim_eq`,
  `SimpleGraph.restrictedThresholdDim_top`.
* `SimpleGraph.IsThresholdGraph.ediam_le_two`, `SimpleGraph.two_le_metricDim_of_isThresholdGraph`,
  `SimpleGraph.two_le_restrictedThresholdDim_of_connected`.
* `SimpleGraph.thresholdDim_pathGraph_four`, `SimpleGraph.restrictedThresholdDim_pathGraph_four`,
  `SimpleGraph.thresholdDim_pathGraph_four_lt_restrictedThresholdDim`,
  `SimpleGraph.thresholdDim_starGraph_fin_five`,
  `SimpleGraph.thresholdDim_starGraph_fin_five_lt_metricDim`.

## References

* Rameez Raja, Samir Ahmad Wagay, *Some invariants related to threshold and chain graphs*,
  arXiv:2211.12309 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Threshold Dimension -/

section ThresholdDim

variable {V W : Type*}

/-- The **threshold dimension** `G.thresholdDim` of a simple graph `G`, defined as the minimum
metric dimension `H.metricDim` among all spanning supergraphs `H ≥ G` on the same vertex type. -/
noncomputable def thresholdDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ H.metricDim = k}

/-- Definitional expansion of `SimpleGraph.thresholdDim`. -/
theorem thresholdDim_def (G : SimpleGraph V) :
    G.thresholdDim = sInf {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ H.metricDim = k} := by
  rfl

/-- Every simple graph `G` admits a spanning supergraph `H ≥ G` attaining `G.thresholdDim`. -/
theorem exists_supergraph_metricDim_eq_thresholdDim (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.metricDim = G.thresholdDim :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ H.metricDim = k})
    ⟨G.metricDim, G, le_rfl, rfl⟩

/-- Any spanning supergraph `H ≥ G` bounds `G.thresholdDim ≤ H.metricDim`. -/
theorem thresholdDim_le_of_le {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.thresholdDim ≤ H.metricDim :=
  Nat.sInf_le ⟨H, hGH, rfl⟩

/-- The threshold dimension of `G` never exceeds its metric dimension `G.metricDim`. -/
theorem thresholdDim_le_metricDim (G : SimpleGraph V) : G.thresholdDim ≤ G.metricDim :=
  thresholdDim_le_of_le le_rfl

/-- Threshold dimension is monotone with respect to spanning subgraph inclusion: if `G ≤ H`, then
`G.thresholdDim ≤ H.thresholdDim`. -/
theorem thresholdDim_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.thresholdDim ≤ H.thresholdDim := by
  obtain ⟨K, hHK, hK⟩ := exists_supergraph_metricDim_eq_thresholdDim H
  exact hK ▸ thresholdDim_le_of_le (hGH.trans hHK)

/-- Universal lower-bound characterization for `G.thresholdDim`. -/
theorem le_thresholdDim_iff (G : SimpleGraph V) {m : ℕ} :
    m ≤ G.thresholdDim ↔ ∀ H : SimpleGraph V, G ≤ H → m ≤ H.metricDim := by
  constructor
  · intro hm H hGH; exact hm.trans (thresholdDim_le_of_le hGH)
  · intro h
    obtain ⟨H, hGH, hH⟩ := exists_supergraph_metricDim_eq_thresholdDim G
    exact hH ▸ h H hGH

/-- Existential upper-bound characterization for `G.thresholdDim`. -/
theorem thresholdDim_le_iff (G : SimpleGraph V) {m : ℕ} :
    G.thresholdDim ≤ m ↔ ∃ H : SimpleGraph V, G ≤ H ∧ H.metricDim ≤ m := by
  constructor
  · intro hm
    obtain ⟨H, hGH, hH⟩ := exists_supergraph_metricDim_eq_thresholdDim G
    exact ⟨H, hGH, hH ▸ hm⟩
  · rintro ⟨H, hGH, hH⟩; exact (thresholdDim_le_of_le hGH).trans hH

/-- On a finite nontrivial vertex type, `1 ≤ G.thresholdDim`. -/
theorem one_le_thresholdDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.thresholdDim := by
  obtain ⟨H, _, hH⟩ := exists_supergraph_metricDim_eq_thresholdDim G
  exact hH ▸ one_le_metricDim_of_nontrivial H

/-- On a subsingleton vertex type, `G.thresholdDim = 0`. -/
theorem thresholdDim_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.thresholdDim = 0 :=
  Nat.eq_zero_of_le_zero ((thresholdDim_le_metricDim G).trans_eq (metricDim_of_subsingleton G))

/-- The complete graph `⊤` on a finite vertex type has `thresholdDim = Fintype.card V - 1`. -/
theorem thresholdDim_top [Fintype V] : (⊤ : SimpleGraph V).thresholdDim = Fintype.card V - 1 := by
  refine le_antisymm ((thresholdDim_le_metricDim _).trans_eq metricDim_top) ?_
  obtain ⟨H, htop, hH⟩ := exists_supergraph_metricDim_eq_thresholdDim (⊤ : SimpleGraph V)
  rw [← hH, top_le_iff.mp htop, metricDim_top]

private lemma thresholdDim_le_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ ≃g G₂) : G₂.thresholdDim ≤ G₁.thresholdDim := by
  obtain ⟨G', hGG', hG'⟩ := exists_supergraph_metricDim_eq_thresholdDim G₁
  let H' : SimpleGraph B :=
    { Adj w₁ w₂ := G'.Adj (f.symm w₁) (f.symm w₂)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ G'.loopless.irrefl _ h⟩ }
  have hHH' : G₂ ≤ H' := fun _ _ hadj ↦ hGG' (f.symm.map_adj_iff.mpr hadj)
  let f' : G' ≃g H' := { toEquiv := f.toEquiv, map_rel_iff' := by simp [H'] }
  exact (thresholdDim_le_of_le hHH').trans_eq (f'.metricDim_eq.symm.trans hG')

/-- Graph isomorphisms preserve `SimpleGraph.thresholdDim`. -/
theorem Iso.thresholdDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.thresholdDim = H.thresholdDim :=
  le_antisymm (thresholdDim_le_of_iso e.symm) (thresholdDim_le_of_iso e)

end ThresholdDim

/-! ### 2. Restricted Threshold Dimension -/

section RestrictedThresholdDim

variable {V W : Type*}

/-- The **restricted threshold dimension** `G.restrictedThresholdDim` of a simple graph `G`,
defined as the minimum metric dimension `H.metricDim` among all threshold spanning supergraphs
`H ≥ G` on `V`. -/
noncomputable def restrictedThresholdDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ H.IsThresholdGraph ∧ H.metricDim = k}

/-- Definitional expansion of `SimpleGraph.restrictedThresholdDim`. -/
theorem restrictedThresholdDim_def (G : SimpleGraph V) :
    G.restrictedThresholdDim =
      sInf {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ H.IsThresholdGraph ∧ H.metricDim = k} := by
  rfl

/-- Every simple graph `G` admits a threshold spanning supergraph `H ≥ G` attaining
`G.restrictedThresholdDim`. -/
theorem exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsThresholdGraph ∧ H.metricDim = G.restrictedThresholdDim :=
  Nat.sInf_mem
    (s := {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ H.IsThresholdGraph ∧ H.metricDim = k})
    ⟨(⊤ : SimpleGraph V).metricDim, ⊤, le_top, isThresholdGraph_top, rfl⟩

/-- Any threshold spanning supergraph `H ≥ G` bounds `G.restrictedThresholdDim ≤ H.metricDim`. -/
theorem restrictedThresholdDim_le_of_le {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : H.IsThresholdGraph) : G.restrictedThresholdDim ≤ H.metricDim :=
  Nat.sInf_le ⟨H, hGH, hH, rfl⟩

/-- When `G` itself is a threshold graph, `G.restrictedThresholdDim ≤ G.metricDim`. -/
theorem restrictedThresholdDim_le_metricDim_of_isThresholdGraph {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : G.restrictedThresholdDim ≤ G.metricDim :=
  restrictedThresholdDim_le_of_le le_rfl hG

/-- The threshold dimension never exceeds the restricted threshold dimension. -/
theorem thresholdDim_le_restrictedThresholdDim (G : SimpleGraph V) :
    G.thresholdDim ≤ G.restrictedThresholdDim := by
  obtain ⟨H, hGH, _, hH⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim G
  exact hH ▸ thresholdDim_le_of_le hGH

/-- Restricted threshold dimension is monotone with respect to spanning subgraph inclusion. -/
theorem restrictedThresholdDim_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.restrictedThresholdDim ≤ H.restrictedThresholdDim := by
  obtain ⟨K, hHK, hKt, hK⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim H
  exact hK ▸ restrictedThresholdDim_le_of_le (hGH.trans hHK) hKt

/-- Universal lower-bound characterization for `G.restrictedThresholdDim`. -/
theorem le_restrictedThresholdDim_iff (G : SimpleGraph V) {m : ℕ} :
    m ≤ G.restrictedThresholdDim ↔
      ∀ H : SimpleGraph V, G ≤ H → H.IsThresholdGraph → m ≤ H.metricDim := by
  constructor
  · intro hm H hGH hHt; exact hm.trans (restrictedThresholdDim_le_of_le hGH hHt)
  · intro h
    obtain ⟨H, hGH, hHt, hH⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim G
    exact hH ▸ h H hGH hHt

/-- Existential upper-bound characterization for `G.restrictedThresholdDim`. -/
theorem restrictedThresholdDim_le_iff (G : SimpleGraph V) {m : ℕ} :
    G.restrictedThresholdDim ≤ m ↔
      ∃ H : SimpleGraph V, G ≤ H ∧ H.IsThresholdGraph ∧ H.metricDim ≤ m := by
  constructor
  · intro hm
    obtain ⟨H, hGH, hHt, hH⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim G
    exact ⟨H, hGH, hHt, hH ▸ hm⟩
  · rintro ⟨H, hGH, hHt, hH⟩; exact (restrictedThresholdDim_le_of_le hGH hHt).trans hH

/-- On a finite nontrivial vertex type, `1 ≤ G.restrictedThresholdDim`. -/
theorem one_le_restrictedThresholdDim_of_nontrivial [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : 1 ≤ G.restrictedThresholdDim :=
  (one_le_thresholdDim_of_nontrivial G).trans (thresholdDim_le_restrictedThresholdDim G)

/-- On a subsingleton vertex type, `G.restrictedThresholdDim = 0`. -/
theorem restrictedThresholdDim_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.restrictedThresholdDim = 0 := by
  have hG : G = ⊥ := by ext u v; simp [Subsingleton.elim u v]
  rw [hG]
  exact Nat.eq_zero_of_le_zero <|
    (restrictedThresholdDim_le_metricDim_of_isThresholdGraph isThresholdGraph_bot).trans_eq
      (metricDim_of_subsingleton ⊥)

/-- The complete graph `⊤` on a finite vertex type has
`restrictedThresholdDim = Fintype.card V - 1`. -/
theorem restrictedThresholdDim_top [Fintype V] :
    (⊤ : SimpleGraph V).restrictedThresholdDim = Fintype.card V - 1 := by
  refine le_antisymm
    ((restrictedThresholdDim_le_metricDim_of_isThresholdGraph isThresholdGraph_top).trans_eq
      metricDim_top) ?_
  exact thresholdDim_top.symm.le.trans (thresholdDim_le_restrictedThresholdDim ⊤)

private lemma restrictedThresholdDim_le_of_iso {A B : Type*} {G₁ : SimpleGraph A}
    {G₂ : SimpleGraph B} (f : G₁ ≃g G₂) :
    G₂.restrictedThresholdDim ≤ G₁.restrictedThresholdDim := by
  obtain ⟨G', hGG', hGt, hG'⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim G₁
  let H' : SimpleGraph B :=
    { Adj w₁ w₂ := G'.Adj (f.symm w₁) (f.symm w₂)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ G'.loopless.irrefl _ h⟩ }
  have hHH' : G₂ ≤ H' := fun _ _ hadj ↦ hGG' (f.symm.map_adj_iff.mpr hadj)
  let f' : G' ≃g H' := { toEquiv := f.toEquiv, map_rel_iff' := by simp [H'] }
  exact (restrictedThresholdDim_le_of_le hHH' (f'.isThresholdGraph_iff.mp hGt)).trans_eq
    (f'.metricDim_eq.symm.trans hG')

/-- Graph isomorphisms preserve `SimpleGraph.restrictedThresholdDim`. -/
theorem Iso.restrictedThresholdDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.restrictedThresholdDim = H.restrictedThresholdDim :=
  le_antisymm (restrictedThresholdDim_le_of_iso e.symm) (restrictedThresholdDim_le_of_iso e)

end RestrictedThresholdDim

/-! ### 3. Diameter-Two Bounds for Finite Connected Threshold Graphs -/

section DiamTwoBounds

private lemma exists_isUniversal_of_isThresholdGraph_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    ∃ u : V, G.IsUniversal u := by
  cases subsingleton_or_nontrivial V with
  | inl hsub =>
    obtain ⟨u⟩ := hconn.nonempty
    exact ⟨u, fun w hne ↦ False.elim (hne (Subsingleton.elim u w))⟩
  | inr hnt =>
    obtain ⟨b, _, ⟨e⟩⟩ := isThresholdGraph_iff_exists_creationThresholdGraph.mp hG
    have hcard : 2 ≤ b.length := by
      have : Fintype V := Fintype.ofFinite V
      have hle := Fintype.one_lt_card_iff_nontrivial.mpr hnt
      have hlen : Fintype.card V = b.length := by simpa using Fintype.card_congr e.toEquiv
      omega
    have hlast : b[b.length - 1]'(by omega) = true := by
      rcases (connected_creationThresholdGraph_iff (by omega)).mp (e.connected_iff.mp hconn) with
        h1 | hlast
      · omega
      · exact hlast
    let vLast : Fin b.length := ⟨b.length - 1, by omega⟩
    refine ⟨e.symm vLast, fun w hne ↦ ?_⟩
    have hew : vLast ≠ e w := fun h ↦ hne (by rw [← e.symm_apply_apply w, ← h])
    have hmax : max vLast.val (e w).val = b.length - 1 :=
      max_eq_left (by have := (e w).isLt; dsimp [vLast]; omega)
    have hadj : (creationThresholdGraph b).Adj vLast (e w) := by
      rw [creationThresholdGraph_adj]
      exact ⟨hew, by rw [show b[max vLast.val (e w).val]'(max_lt vLast.isLt (e w).isLt) =
        b[b.length - 1]'(by omega) by congr 1]; exact hlast⟩
    simpa [e.symm_apply_apply] using e.symm.map_adj_iff.mpr hadj

/-- Every finite connected threshold graph has extended diameter at most `2`. -/
theorem IsThresholdGraph.ediam_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hconn : G.Connected) : G.ediam ≤ 2 := by
  obtain ⟨u, hu⟩ := exists_isUniversal_of_isThresholdGraph_connected hG hconn
  refine ediam_le_of_edist_le fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hxu : x = u
    · subst hxu; exact (edist_eq_one_iff_adj.mpr (hu hxy)).le.trans (by decide)
    · by_cases hyu : y = u
      · subst hyu; exact (edist_eq_one_iff_adj.mpr (hu (Ne.symm hxu)).symm).le.trans (by decide)
      · calc G.edist x y ≤ G.edist x u + G.edist u y := G.edist_triangle
          _ = 1 + 1 := by
            rw [edist_eq_one_iff_adj.mpr (hu (Ne.symm hxu)).symm,
              edist_eq_one_iff_adj.mpr (hu (Ne.symm hyu))]
          _ = 2 := by norm_num

private lemma two_le_metricDim_of_isUniversal_of_four_le_card {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : 4 ≤ Nat.card V) {u : V} (hu : G.IsUniversal u) :
    2 ≤ G.metricDim := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : G.Connected := Connected.of_isUniversal hu
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
  have hpos : 1 ≤ G.metricDim := one_le_metricDim_of_nontrivial G
  by_contra hlt
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  let f : {v : V // v ≠ s} → Fin 2 := fun v ↦ if G.dist s v.val = 1 then 0 else 1
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hfeq
    have hd_pos (v : {v : V // v ≠ s}) : 1 ≤ G.dist s v.val :=
      hconn.pos_dist_of_ne (Ne.symm v.property)
    have hd_le (v : {v : V // v ≠ s}) : G.dist s v.val ≤ 2 := by
      by_cases hsu : s = u
      · subst hsu
        exact (dist_eq_one_iff_adj.mpr (hu (Ne.symm v.property))).le.trans (by decide)
      · by_cases hvu : v.val = u
        · subst hvu
          exact (dist_eq_one_iff_adj.mpr (hu (Ne.symm hsu)).symm).le.trans (by decide)
        · calc G.dist s v.val ≤ G.dist s u + G.dist u v.val := hconn.dist_triangle
            _ = 1 + 1 := by
              rw [dist_eq_one_iff_adj.mpr (hu (Ne.symm hsu)).symm,
                dist_eq_one_iff_adj.mpr (hu (Ne.symm hvu))]
    have hd12 (v : {v : V // v ≠ s}) : G.dist s v.val = 1 ∨ G.dist s v.val = 2 := by
      have h1 := hd_pos v; have h2 := hd_le v; omega
    have hdeq : G.dist s v₁.val = G.dist s v₂.val := by
      dsimp only [f] at hfeq
      by_cases h1 : G.dist s v₁.val = 1 <;> by_cases h2 : G.dist s v₂.val = 1
      · rw [h1, h2]
      · simp [h1, h2] at hfeq
      · simp [h1, h2] at hfeq
      · rcases hd12 v₁ with hv1 | hv1; · exact absurd hv1 h1
        rcases hd12 v₂ with hv2 | hv2; · exact absurd hv2 h2
        rw [hv1, hv2]
    by_contra hne
    obtain ⟨x, hx, hxne⟩ :=
      (hconn.isMetricGenerator_iff_dist _).mp hS (Subtype.coe_ne_coe.mpr hne)
    rw [Finset.mem_singleton.mp hx] at hxne
    exact hxne hdeq
  have : Fintype V := Fintype.ofFinite V
  classical
  have hle : Fintype.card {v : V // v ≠ s} ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_injective f hf_inj
  have hcard_sub : Fintype.card {v : V // v ≠ s} = Fintype.card V - 1 := by
    have heq : Fintype.card ({v : V // v ≠ s} ⊕ Unit) = Fintype.card V :=
      Fintype.card_congr
        { toFun := Sum.elim Subtype.val (fun _ ↦ s)
          invFun v := if hv : v = s then .inr () else .inl ⟨v, hv⟩
          left_inv
            | .inl ⟨v, hv⟩ => by simp [hv]
            | .inr () => by simp
          right_inv v := by by_cases hv : v = s <;> simp [hv] }
    rw [Fintype.card_sum, Fintype.card_unit] at heq
    omega
  rw [hcard_sub, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
  omega

/-- Every finite connected threshold graph on at least `4` vertices has metric dimension at least
`2`. -/
theorem two_le_metricDim_of_isThresholdGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 4 ≤ Nat.card V) (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    2 ≤ G.metricDim := by
  obtain ⟨u, hu⟩ := exists_isUniversal_of_isThresholdGraph_connected hG hconn
  exact two_le_metricDim_of_isUniversal_of_four_le_card hcard hu

/-- Every finite connected graph on at least `4` vertices has restricted threshold dimension at
least `2`. -/
theorem two_le_restrictedThresholdDim_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 4 ≤ Nat.card V) (hconn : G.Connected) :
    2 ≤ G.restrictedThresholdDim := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨H, hGH, hHt, hH⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim G
  have hHconn : H.Connected := ⟨fun x y ↦ (hconn x y).mono hGH⟩
  exact hH ▸ two_le_metricDim_of_isThresholdGraph hcard hHt hHconn

end DiamTwoBounds

/-! ### 4. Concrete Separation Witnesses -/

section Witnesses

/-- On `Fin 4`, `pathGraph 4` has threshold dimension `1`. -/
theorem thresholdDim_pathGraph_four : (pathGraph 4).thresholdDim = 1 :=
  le_antisymm ((thresholdDim_le_metricDim (pathGraph 4)).trans_eq (metricDim_pathGraph (by decide)))
    (one_le_thresholdDim_of_nontrivial (pathGraph 4))

private def diamondIsoCompleteJoinTwoTwo :
    diamondGraph ≃g completeJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) where
  toFun
    | 1 => .inl 0
    | 2 => .inl 1
    | 0 => .inr 0
    | 3 => .inr 1
  invFun
    | .inl 0 => 1
    | .inl 1 => 2
    | .inr 0 => 0
    | .inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> simp [diamondGraph_adj]

/-- On `Fin 4`, `pathGraph 4` has restricted threshold dimension `2`, realized by the diamond
supergraph `diamondGraph ≥ pathGraph 4`. -/
theorem restrictedThresholdDim_pathGraph_four : (pathGraph 4).restrictedThresholdDim = 2 := by
  refine le_antisymm ?_
    (two_le_restrictedThresholdDim_of_connected (by simp) (connected_pathGraph.mpr (by decide)))
  have hle : pathGraph 4 ≤ diamondGraph := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> revert h <;> decide
  have hdim : diamondGraph.metricDim = 2 :=
    diamondIsoCompleteJoinTwoTwo.metricDim_eq.trans
      (metricDim_completeJoin_top_bot_eq (by decide) (by decide))
  exact (restrictedThresholdDim_le_of_le hle isThresholdGraph_diamondGraph).trans_eq hdim

/-- Concrete separation between threshold dimension and restricted threshold dimension:
`(pathGraph 4).thresholdDim = 1 < 2 = (pathGraph 4).restrictedThresholdDim`. -/
theorem thresholdDim_pathGraph_four_lt_restrictedThresholdDim :
    (pathGraph 4).thresholdDim < (pathGraph 4).restrictedThresholdDim := by
  rw [thresholdDim_pathGraph_four, restrictedThresholdDim_pathGraph_four]; decide

private def starFiveSupergraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with rfl | rfl | heq | heq
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (.inl (by simpa [Sym2.eq_swap] using heq)))
    · exact .inr (.inr (.inr (by simpa [Sym2.eq_swap] using heq)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma starFiveSupergraph_connected : starFiveSupergraph.Connected :=
  Connected.of_isUniversal (v := 0) fun _ hw ↦ ⟨hw, .inl rfl⟩

private lemma dist_starFiveSupergraph_of_adj {u v : Fin 5} (hadj : starFiveSupergraph.Adj u v) :
    starFiveSupergraph.dist u v = 1 :=
  dist_eq_one_iff_adj.mpr hadj

private lemma dist_starFiveSupergraph_of_not_adj {u v : Fin 5} (heq : u ≠ v)
    (hadj : ¬ starFiveSupergraph.Adj u v) :
    starFiveSupergraph.dist u v = 2 := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hadj ⟨heq, .inl rfl⟩
  have hv0 : v ≠ 0 := by rintro rfl; exact hadj ⟨heq, .inr (.inl rfl)⟩
  have hle : starFiveSupergraph.dist u v ≤ 2 := by
    calc starFiveSupergraph.dist u v
        ≤ starFiveSupergraph.dist u 0 + starFiveSupergraph.dist 0 v :=
          starFiveSupergraph_connected.dist_triangle
      _ = 1 + 1 := by
        rw [dist_eq_one_iff_adj.mpr (show starFiveSupergraph.Adj u 0 from ⟨hu0, .inr (.inl rfl)⟩),
          dist_eq_one_iff_adj.mpr (show starFiveSupergraph.Adj 0 v from ⟨hv0.symm, .inl rfl⟩)]
  have hpos : 1 ≤ starFiveSupergraph.dist u v :=
    starFiveSupergraph_connected.pos_dist_of_ne heq
  have hne1 : starFiveSupergraph.dist u v ≠ 1 := fun h ↦ hadj (dist_eq_one_iff_adj.mp h)
  omega

private lemma starFiveSupergraph_dist_one (x : Fin 5) :
    starFiveSupergraph.dist 1 x = match x with | 1 => 0 | 0 | 3 => 1 | 2 | 4 => 2 := by
  fin_cases x
  · exact dist_starFiveSupergraph_of_adj (by simp [starFiveSupergraph])
  · simp
  · exact dist_starFiveSupergraph_of_not_adj (by decide) (by simp [starFiveSupergraph])
  · exact dist_starFiveSupergraph_of_adj (by simp [starFiveSupergraph])
  · exact dist_starFiveSupergraph_of_not_adj (by decide) (by simp [starFiveSupergraph])

private lemma starFiveSupergraph_dist_two (x : Fin 5) :
    starFiveSupergraph.dist 2 x = match x with | 2 => 0 | 0 | 4 => 1 | 1 | 3 => 2 := by
  fin_cases x
  · exact dist_starFiveSupergraph_of_adj (by simp [starFiveSupergraph])
  · exact dist_starFiveSupergraph_of_not_adj (by decide) (by simp [starFiveSupergraph])
  · simp
  · exact dist_starFiveSupergraph_of_not_adj (by decide) (by simp [starFiveSupergraph])
  · exact dist_starFiveSupergraph_of_adj (by simp [starFiveSupergraph])

/-- On `Fin 5`, `starGraph (0 : Fin 5)` has threshold dimension `2`, witnessing reducibility
compared with metric dimension `3`. -/
theorem thresholdDim_starGraph_fin_five : (starGraph (0 : Fin 5)).thresholdDim = 2 := by
  refine le_antisymm ?_ ?_
  · have hle : starGraph (0 : Fin 5) ≤ starFiveSupergraph := fun u v h ↦ by
      rw [starGraph_adj] at h
      rcases h with ⟨huv, rfl | rfl⟩
      · exact ⟨huv, .inl rfl⟩
      · exact ⟨huv, .inr (.inl rfl)⟩
    have hgen : starFiveSupergraph.IsMetricGenerator ({1, 2} : Set (Fin 5)) := by
      rw [starFiveSupergraph_connected.isMetricGenerator_iff_dist]
      intro x y hxy
      fin_cases x <;> fin_cases y <;> dsimp only
      all_goals
        first
        | exact absurd rfl hxy
        | exact ⟨1, by simp, by
            rw [starFiveSupergraph_dist_one, starFiveSupergraph_dist_one]; decide⟩
        | exact ⟨2, by simp, by
            rw [starFiveSupergraph_dist_two, starFiveSupergraph_dist_two]; decide⟩
    have hcard : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
    have hdim : starFiveSupergraph.metricDim ≤ 2 :=
      (metricDim_le_of_isMetricGenerator (by simpa using hgen)).trans_eq hcard
    exact (thresholdDim_le_of_le hle).trans hdim
  · obtain ⟨H, hGH, hH⟩ := exists_supergraph_metricDim_eq_thresholdDim (starGraph (0 : Fin 5))
    have hu0 : H.IsUniversal (0 : Fin 5) := fun w hw ↦
      hGH (starGraph_adj.mpr ⟨hw, .inl rfl⟩)
    exact hH ▸ two_le_metricDim_of_isUniversal_of_four_le_card (by simp) hu0

private def starFiveIsoCompleteJoinOneFour :
    starGraph (0 : Fin 5) ≃g completeJoin (⊤ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 4)) where
  toFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inr 1
    | 3 => .inr 2
    | 4 => .inr 3
  invFun
    | .inl _ => 0
    | .inr 0 => 1
    | .inr 1 => 2
    | .inr 2 => 3
    | .inr 3 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> simp [starGraph_adj]

/-- On `Fin 5`, `starGraph (0 : Fin 5)` witnesses strict reducibility under metric dimension:
`(starGraph (0 : Fin 5)).thresholdDim = 2 < 3 = (starGraph (0 : Fin 5)).metricDim`. -/
theorem thresholdDim_starGraph_fin_five_lt_metricDim :
    (starGraph (0 : Fin 5)).thresholdDim < (starGraph (0 : Fin 5)).metricDim := by
  have hdim : (starGraph (0 : Fin 5)).metricDim = 3 :=
    starFiveIsoCompleteJoinOneFour.metricDim_eq.trans
      (metricDim_completeJoin_top_bot_eq (by decide) (by decide))
  rw [thresholdDim_starGraph_fin_five, hdim]
  decide

end Witnesses

end SimpleGraph
