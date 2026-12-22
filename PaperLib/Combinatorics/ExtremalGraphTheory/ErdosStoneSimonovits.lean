module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
public import PaperLib.Combinatorics.Hypergraph.Blowup
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Erdős–Stone–Simonovits Turán Density Theorem and Two-Edge Hypergraph Partiteness

This module proves the classical **Erdős–Stone–Simonovits theorem** expressing the Turán density
`H.turanDensity` of any finite simple graph `H` in terms of its chromatic number
`H.chromaticNumber`, bridges Mathlib's `SimpleGraph` extremal numbers and Turán densities with the
`2`-uniform `TauCeti.UniformHypergraph` Turán API, and establishes that every `r`-uniform
hypergraph (`r ≥ 1`) with at most two hyperedges is `r`-partite (hence has zero Turán density for
all `r : ℕ`).

## Main results

1. **Erdős–Stone–Simonovits theorem** (`namespace SimpleGraph`):
   - `SimpleGraph.Colorable.isContained_completeEquipartiteGraph`: every `c`-colorable finite graph
     embeds into `completeEquipartiteGraph c (Fintype.card W)`.
   - `SimpleGraph.IsContained.chromaticNumber_le`,
     `SimpleGraph.free_turanGraph_of_lt_chromaticNumber`,
     `SimpleGraph.card_edgeFinset_turanGraph_le_extremalNumber`: monotonicity of chromatic number
     under subgraph containment and `H`-freeness of `turanGraph n r` for `r < H.chromaticNumber`.
   - `SimpleGraph.chromaticNumber_sub_div_le_turanDensity`,
     `SimpleGraph.turanDensity_le_chromaticNumber_sub_div`,
     `SimpleGraph.turanDensity_eq_chromaticNumber_sub_div`: for `2 ≤ H.chromaticNumber`,
     `H.turanDensity = (χ(H) - 2) / (χ(H) - 1)`.
   - `SimpleGraph.turanDensity_eq_zero_of_chromaticNumber_le_two`,
     `SimpleGraph.turanDensity_eq_ite_chromaticNumber`: bipartite/edgeless vanishing
     and piecewise unified formula.
   - `SimpleGraph.turanDensity_top`, `SimpleGraph.chromaticNumber_top_deleteEdges_singleton`,
     `SimpleGraph.turanDensity_top_deleteEdges_singleton`: exact chromatic numbers and Turán
     densities of `K_t` and `K_t - e`.
2. **`SimpleGraph`–`UniformHypergraph` Turán bridge** (`namespace SimpleGraph`):
   - `SimpleGraph.toUniformHypergraph_embeds_iff`:
     `F.toUniformHypergraph.Embeds G.toUniformHypergraph ↔ F ⊑ G`.
   - `SimpleGraph.singleTuranNumber_toUniformHypergraph` and
     `SimpleGraph.singleTuranDensity_toUniformHypergraph`: exact identification of `2`-uniform
     hypergraph single-forbidden Turán numbers and densities with `SimpleGraph.extremalNumber` and
     `SimpleGraph.turanDensity`.
3. **Two-edge hypergraphs are partite** (`namespace TauCeti.UniformHypergraph`):
   - `TauCeti.UniformHypergraph.isPartite_of_card_edges_le_two`: every `r`-uniform hypergraph
     (`1 ≤ r`) with `#F.edges ≤ 2` is `r`-partite.
   - `TauCeti.UniformHypergraph.singleTuranDensity_eq_zero_of_card_edges_le_two`: every finite
     `r`-uniform hypergraph (`r : ℕ`) with `#F.edges ≤ 2` has `singleTuranDensity F = 0`.
4. **Non-vacuity and sharpness witnesses**: concrete evaluations on `K_4 - e`, `K_3`, and a
   two-edge `3`-uniform hypergraph on `Fin 5`.

## References

* Weichan Liu, Xiangxiang Nie, Simón Piga, Bjarne Schülke, *Upper bounds on the running time of
  bootstrap percolation*, arXiv:2604.22630 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace SimpleGraph

/-! ### 1. Coloring embeddings, chromatic monotonicity, and Erdős–Stone–Simonovits -/

/-- Every `c`-colorable finite simple graph `H` on vertex type `W` embeds into the complete
equipartite graph `completeEquipartiteGraph c (Fintype.card W)`. -/
theorem Colorable.isContained_completeEquipartiteGraph {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c : ℕ} (h : H.Colorable c) :
    H ⊑ completeEquipartiteGraph c (Fintype.card W) := by
  obtain ⟨C⟩ := h
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  refine ⟨⟨⟨fun w ↦ (C w, e w), fun {_ _} hadj ↦ ?_⟩, ?_⟩⟩
  · rw [completeEquipartiteGraph_adj]
    exact C.valid hadj
  · intro w₁ w₂ hw
    exact e.injective (congrArg Prod.snd hw)

private lemma chromaticNumber_le_of_hom {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) : H.chromaticNumber ≤ G.chromaticNumber := by
  by_cases htop : G.chromaticNumber = ⊤
  · rw [htop]
    exact le_top
  · have hcolG : G.Colorable G.chromaticNumber.toNat :=
      chromaticNumber_le_iff_colorable.mp (by rw [ENat.natCast_toNat htop])
    have hle : H.chromaticNumber ≤ (G.chromaticNumber.toNat : ℕ∞) :=
      (hcolG.of_hom f).chromaticNumber_le
    rwa [ENat.natCast_toNat htop] at hle

/-- Subgraph containment is monotone with respect to chromatic number. -/
theorem IsContained.chromaticNumber_le {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : H.chromaticNumber ≤ G.chromaticNumber := by
  obtain ⟨f⟩ := h
  exact chromaticNumber_le_of_hom f.toHom

/-- If `1 ≤ r` and `r < H.chromaticNumber`, then the Turán graph `turanGraph n r` is `H`-free. -/
theorem free_turanGraph_of_lt_chromaticNumber {W : Type*} {H : SimpleGraph W} {r : ℕ}
    (hr : 1 ≤ r) (hχ : (r : ℕ∞) < H.chromaticNumber) (n : ℕ) :
    H.Free (turanGraph n r) := by
  intro hsub
  have : NeZero r := ⟨by omega⟩
  have hcol : (turanGraph n r).chromaticNumber ≤ r := (Colorable.turanGraph n r).chromaticNumber_le
  exact not_lt_of_ge (hsub.chromaticNumber_le.trans hcol) hχ

/-- If `1 ≤ r` and `r < H.chromaticNumber`, then `turanGraph n r` gives a lower bound on
`extremalNumber n H`. -/
theorem card_edgeFinset_turanGraph_le_extremalNumber {W : Type*} {H : SimpleGraph W} {r : ℕ}
    (hr : 1 ≤ r) (hχ : (r : ℕ∞) < H.chromaticNumber) (n : ℕ) :
    #(turanGraph n r).edgeFinset ≤ extremalNumber n H := by
  simpa using card_edgeFinset_le_extremalNumber (free_turanGraph_of_lt_chromaticNumber hr hχ n)

private lemma chromaticNumber_ne_top_of_finite {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.chromaticNumber ≠ ⊤ := by
  have := Fintype.ofFinite W
  have hcol : H.Colorable (Fintype.card W) :=
    ⟨Coloring.mk (Fintype.equivFin W) fun {_ _} h ↦ (Fintype.equivFin W).injective.ne h.ne⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol.chromaticNumber_le

private lemma colorable_chromaticNumber_toNat {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.Colorable H.chromaticNumber.toNat := by
  have hne := chromaticNumber_ne_top_of_finite H
  exact chromaticNumber_le_iff_colorable.mp (by rw [ENat.natCast_toNat hne])

private lemma tendsto_const_div_choose_two_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n.choose 2 : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsq : Tendsto (fun n : ℕ ↦ c * (2 * ((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / ((n : ℝ) - 1))))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    simpa using (tendsto_const_nhds (x := c)).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hinv).mul hsub)
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Nat.cast_choose_two]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

private lemma tendsto_half_sq_div_choose_two :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  have hinv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h1.inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Nat.cast_choose_two]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

private lemma turanDensity_le_of_colorable {W : Type*} [Finite W] {H : SimpleGraph W}
    {r : ℕ} (hr : 1 ≤ r) (hcol : H.Colorable (r + 1)) :
    H.turanDensity ≤ 1 - 1 / (r : ℝ) := by
  have := Fintype.ofFinite W
  have hsub : H ⊑ completeEquipartiteGraph (r + 1) (Fintype.card W) :=
    hcol.isContained_completeEquipartiteGraph
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨n₀, hn₀⟩ := erdos_stone_of_density (by omega : 0 < r) (Fintype.card W) hη
  have hconst_nonneg : 0 ≤ 1 - 1 / (r : ℝ) + η := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hinv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
    linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n H : ℝ) / (n.choose 2 : ℝ) ≤
        (1 - 1 / (r : ℝ) + η) * (((n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max n₀ 2)] with n hn
    have hn_ge : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hex : (extremalNumber n H : ℝ) ≤ (1 - 1 / (r : ℝ) + η) * ((n : ℝ) ^ 2 / 2) := by
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      rw [← hcard, extremalNumber_le_iff_of_nonneg H (by positivity)]
      intro G _ hfree
      by_contra hlt
      push Not at hlt
      have hG : completeEquipartiteGraph (r + 1) (Fintype.card W) ⊑ G :=
        hn₀ G (by simpa [hcard] using hn_ge) (by simpa [hcard] using le_of_lt hlt)
      exact hfree (hsub.trans hG)
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hn2
    calc
      (extremalNumber n H : ℝ) / (n.choose 2 : ℝ)
          ≤ ((1 - 1 / (r : ℝ) + η) * ((n : ℝ) ^ 2 / 2)) / (n.choose 2 : ℝ) :=
            div_le_div_of_nonneg_right hex (le_of_lt hch_pos)
      _ = (1 - 1 / (r : ℝ) + η) * (((n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ)) := mul_div_assoc _ _ _
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (r : ℝ) + η) * (((n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ)))
      atTop (𝓝 (1 - 1 / (r : ℝ) + η)) := by
    simpa using (tendsto_const_nhds (x := 1 - 1 / (r : ℝ) + η)).mul tendsto_half_sq_div_choose_two
  exact le_of_tendsto_of_tendsto (tendsto_turanDensity H) hlim hev

/-- Erdős–Stone–Simonovits lower bound: if `2 ≤ H.chromaticNumber`, then
`((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1) ≤ H.turanDensity`. -/
theorem chromaticNumber_sub_div_le_turanDensity {W : Type*} [Finite W] {H : SimpleGraph W}
    (hχ : 2 ≤ H.chromaticNumber) :
    ((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1) ≤ H.turanDensity := by
  have hne := chromaticNumber_ne_top_of_finite H
  set k : ℕ := H.chromaticNumber.toNat
  have hk_eq : H.chromaticNumber = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hk2 : 2 ≤ k := by
    rw [hk_eq] at hχ
    exact_mod_cast hχ
  set r : ℕ := k - 1
  have hr : 1 ≤ r := by omega
  have hlt : (r : ℕ∞) < H.chromaticNumber := by
    rw [hk_eq]
    exact_mod_cast (by omega : r < k)
  have hr_eq : (r : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hratio : 1 - 1 / (r : ℝ) = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
    rw [hr_eq]
    have hden : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    field_simp
    ring
  rw [← hratio]
  have hcoeff_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hinv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
    linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 - 1 / (r : ℝ)) - ((r : ℝ) / 8) / (n.choose 2 : ℝ) ≤
        (extremalNumber n H : ℝ) / (n.choose 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hch_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have htur : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (r : ℝ) / 8 ≤
        ((turanGraph n r).edgeFinset.card : ℝ) :=
      sub_le_card_edgeFinset_turanGraph_real n r (by omega)
    have hex : ((turanGraph n r).edgeFinset.card : ℝ) ≤ (extremalNumber n H : ℝ) := by
      exact_mod_cast card_edgeFinset_turanGraph_le_extremalNumber hr hlt n
    have hnum : (1 - 1 / (r : ℝ)) * (n.choose 2 : ℝ) - (r : ℝ) / 8 ≤ (extremalNumber n H : ℝ) := by
      have hmul : (1 - 1 / (r : ℝ)) * (n.choose 2 : ℝ) ≤
          (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hch_le hcoeff_nonneg
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hch_pos)
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hch_pos)] at hdiv
    exact hdiv
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (r : ℝ)) - ((r : ℝ) / 8) / (n.choose 2 : ℝ))
      atTop (𝓝 (1 - 1 / (r : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_choose_two_zero ((r : ℝ) / 8))
  exact le_of_tendsto_of_tendsto hlim (tendsto_turanDensity H) hev

/-- Erdős–Stone–Simonovits upper bound: if `2 ≤ H.chromaticNumber`, then
`H.turanDensity ≤ ((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1)`. -/
theorem turanDensity_le_chromaticNumber_sub_div {W : Type*} [Finite W] {H : SimpleGraph W}
    (hχ : 2 ≤ H.chromaticNumber) :
    H.turanDensity ≤ ((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1) := by
  have hne := chromaticNumber_ne_top_of_finite H
  set k : ℕ := H.chromaticNumber.toNat
  have hk_eq : H.chromaticNumber = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hk2 : 2 ≤ k := by
    rw [hk_eq] at hχ
    exact_mod_cast hχ
  set r : ℕ := k - 1
  have hr : 1 ≤ r := by omega
  have hr1 : r + 1 = k := by omega
  have hcol : H.Colorable (r + 1) := hr1 ▸ colorable_chromaticNumber_toNat H
  have hr_eq : (r : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hratio : 1 - 1 / (r : ℝ) = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
    rw [hr_eq]
    have hden : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    field_simp
    ring
  rw [← hratio]
  exact turanDensity_le_of_colorable hr hcol

/-- **Erdős–Stone–Simonovits Turán density theorem**: for every finite simple graph `H` with
`2 ≤ H.chromaticNumber`,
`H.turanDensity = ((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1)`. -/
theorem turanDensity_eq_chromaticNumber_sub_div {W : Type*} [Finite W] {H : SimpleGraph W}
    (hχ : 2 ≤ H.chromaticNumber) :
    H.turanDensity = ((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1) :=
  le_antisymm (turanDensity_le_chromaticNumber_sub_div hχ)
    (chromaticNumber_sub_div_le_turanDensity hχ)

/-- Every finite simple graph `H` with `H.chromaticNumber ≤ 2` (in particular, every bipartite or
edgeless finite graph) has zero Turán density. -/
theorem turanDensity_eq_zero_of_chromaticNumber_le_two {W : Type*} [Finite W] {H : SimpleGraph W}
    (hχ : H.chromaticNumber ≤ 2) : H.turanDensity = 0 := by
  have hnonneg : 0 ≤ H.turanDensity :=
    ge_of_tendsto' (tendsto_turanDensity H) fun _ ↦ by positivity
  have hcol : H.Colorable (1 + 1) := chromaticNumber_le_iff_colorable.mp (by simpa using hχ)
  have hle : H.turanDensity ≤ 0 := by
    simpa using turanDensity_le_of_colorable (r := 1) le_rfl hcol
  exact le_antisymm hle hnonneg

/-- Unified Erdős–Stone–Simonovits formula valid for all finite simple graphs `H` (including those
on an empty vertex set), avoiding division by zero at `H.chromaticNumber ≤ 1`. -/
theorem turanDensity_eq_ite_chromaticNumber {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.turanDensity =
      if 2 ≤ H.chromaticNumber then
        ((H.chromaticNumber.toNat : ℝ) - 2) / ((H.chromaticNumber.toNat : ℝ) - 1)
      else 0 := by
  split_ifs with hχ
  · exact turanDensity_eq_chromaticNumber_sub_div hχ
  · exact turanDensity_eq_zero_of_chromaticNumber_le_two (le_of_lt (lt_of_not_ge hχ))

/-- The Turán density of the complete graph `K_t` (`t ≥ 2`) is `(t - 2) / (t - 1)`. -/
theorem turanDensity_top (t : ℕ) (ht : 2 ≤ t) :
    (⊤ : SimpleGraph (Fin t)).turanDensity = ((t : ℝ) - 2) / ((t : ℝ) - 1) := by
  have hχ : (⊤ : SimpleGraph (Fin t)).chromaticNumber = (t : ℕ∞) := by
    rw [chromaticNumber_top, Fintype.card_fin]
  have hχ2 : 2 ≤ (⊤ : SimpleGraph (Fin t)).chromaticNumber := by
    rw [hχ]
    exact_mod_cast ht
  rw [turanDensity_eq_chromaticNumber_sub_div hχ2, hχ, ENat.toNat_natCast]

/-- Deleting a single edge from the complete graph `K_t` reduces its chromatic number to `t - 1`
(the hypothesis `he` forces `2 ≤ t`). -/
theorem chromaticNumber_top_deleteEdges_singleton {t : ℕ} {e : Sym2 (Fin t)}
    (he : e ∈ (⊤ : SimpleGraph (Fin t)).edgeSet) :
    ((⊤ : SimpleGraph (Fin t)).deleteEdges {e}).chromaticNumber = (t - 1 : ℕ) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    let S := {x : Fin t // x ≠ v}
    have hcardS : Fintype.card S = t - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle : ((⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)}).chromaticNumber ≤ (t - 1 : ℕ) := by
      let f : Fin t → S := fun x ↦ if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
      have hf : ∀ {x y : Fin t},
          ((⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)}).Adj x y → f x ≠ f y := by
        intro x y hadj hxy
        rw [deleteEdges_adj, top_adj, Set.mem_singleton_iff] at hadj
        rcases hadj with ⟨hne, hne_edge⟩
        have hval : (f x).val = (f y).val := congrArg Subtype.val hxy
        by_cases hx : x = v <;> by_cases hy : y = v
        · exact hne (hx.trans hy.symm)
        · simp only [f, hx, hy, ↓reduceDIte] at hval
          exact hne_edge (by rw [hx, ← hval, Sym2.eq_swap])
        · simp only [f, hx, hy, ↓reduceDIte] at hval
          exact hne_edge (by rw [hy, hval])
        · simp only [f, hx, hy, ↓reduceDIte] at hval
          exact hne hval
      let eS : S ≃ Fin (t - 1) := Fintype.equivFinOfCardEq hcardS
      have hcol : ((⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)}).Colorable (t - 1) :=
        ⟨Coloring.mk (fun x ↦ eS (f x)) fun hadj ↦ eS.injective.ne (hf hadj)⟩
      exact hcol.chromaticNumber_le
    have hge : ((t - 1 : ℕ) : ℕ∞) ≤
        ((⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)}).chromaticNumber := by
      let φ : (⊤ : SimpleGraph S) →g (⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)} :=
        ⟨Subtype.val, by
          intro x y hxy
          rw [deleteEdges_adj, top_adj, Set.mem_singleton_iff]
          refine ⟨Subtype.coe_ne_coe.mpr hxy, fun hmem ↦ ?_⟩
          have hv : v ∈ s(x.val, y.val) := by
            rw [hmem]
            exact Sym2.mem_mk_right u v
          rw [Sym2.mem_iff] at hv
          rcases hv with hvx | hvy
          · exact x.property hvx.symm
          · exact y.property hvy.symm⟩
      have htop : (⊤ : SimpleGraph S).chromaticNumber = ((t - 1 : ℕ) : ℕ∞) := by
        rw [chromaticNumber_top, hcardS]
      exact htop ▸ chromaticNumber_le_of_hom φ
    exact le_antisymm hle hge

/-- Deleting a single edge from the complete graph `K_t` (`t ≥ 3`) yields Turán density
`(t - 3) / (t - 2)`. -/
theorem turanDensity_top_deleteEdges_singleton {t : ℕ} (ht : 3 ≤ t) {e : Sym2 (Fin t)}
    (he : e ∈ (⊤ : SimpleGraph (Fin t)).edgeSet) :
    ((⊤ : SimpleGraph (Fin t)).deleteEdges {e}).turanDensity = ((t : ℝ) - 3) / ((t : ℝ) - 2) := by
  have hχ := chromaticNumber_top_deleteEdges_singleton he
  have hχ2 : 2 ≤ ((⊤ : SimpleGraph (Fin t)).deleteEdges {e}).chromaticNumber := by
    rw [hχ]
    exact_mod_cast (by omega : 2 ≤ t - 1)
  rw [turanDensity_eq_chromaticNumber_sub_div hχ2, hχ, ENat.toNat_natCast,
    Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  ring

/-! ### 2. Bridge between `SimpleGraph` and `TauCeti.UniformHypergraph` Turán invariants -/

/-- A simple graph `F` embeds into `G` if and only if its `2`-uniform hypergraph embeds into
`G.toUniformHypergraph`. -/
theorem toUniformHypergraph_embeds_iff {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {F : SimpleGraph W} [DecidableRel F.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    F.toUniformHypergraph.Embeds G.toUniformHypergraph ↔ F ⊑ G := by
  rw [TauCeti.UniformHypergraph.embeds_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [TauCeti.UniformHypergraph.isEmbed_iff, isHom_toUniformHypergraph_iff] at hf
    exact ⟨⟨⟨f, fun {_ _} hab ↦ hf.2 _ _ hab⟩, hf.1⟩⟩
  · rintro ⟨f⟩
    refine ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨f.injective, ?_⟩⟩
    exact isHom_toUniformHypergraph_iff.mpr fun _ _ hab ↦ f.toHom.map_rel hab

private lemma card_toUniformHypergraph_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.toUniformHypergraph.edges = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun (s : Sym2 V) _ ↦ s.toFinset) ?_ ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := by simpa [mem_edgeFinset] using hs
      simpa [Sym2.toFinset_mk_eq] using insert_mem_toUniformHypergraph_edges.mpr hadj
  · intro s₁ hs₁ s₂ hs₂ heq
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne₁ : u₁ ≠ v₁ := (by simpa [mem_edgeFinset] using hs₁ : G.Adj u₁ v₁).ne
        simp only [Sym2.toFinset_mk_eq] at heq
        have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := by rw [← heq]; simp
        have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hu₁ hv₁
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact (hne₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne₁ rfl).elim
  · intro e he
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card e he)
    have hadj : G.Adj u v := insert_mem_toUniformHypergraph_edges.mp he
    exact ⟨s(u, v), by simpa [mem_edgeFinset] using hadj, Sym2.toFinset_mk_eq⟩

private def uniformHypergraphToSimpleGraph {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := ({u, v} : Finset V) ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
  loopless := ⟨fun u hu ↦ by
    have hcard := H.edge_card {u, u} hu
    simp at hcard⟩

private lemma toUniformHypergraph_uniformHypergraphToSimpleGraph {V : Type*} [Fintype V]
    [DecidableEq V] (H : TauCeti.UniformHypergraph 2 V)
    [DecidableRel (uniformHypergraphToSimpleGraph H).Adj] :
    (uniformHypergraphToSimpleGraph H).toUniformHypergraph = H := by
  ext e
  constructor
  · intro he
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp
      ((uniformHypergraphToSimpleGraph H).toUniformHypergraph.edge_card e he)
    exact insert_mem_toUniformHypergraph_edges.mp he
  · intro he
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
    exact insert_mem_toUniformHypergraph_edges.mpr he

/-- The single-forbidden `2`-uniform hypergraph Turán number of `F.toUniformHypergraph` equals
Mathlib's simple-graph `extremalNumber n F`. -/
theorem singleTuranNumber_toUniformHypergraph {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (n : ℕ) :
    F.toUniformHypergraph.singleTuranNumber n = extremalNumber n F := by
  classical
  apply le_antisymm
  · by_cases hemp : F.toUniformHypergraph.Embeds (TauCeti.UniformHypergraph.empty 2 (Fin n))
    · have hzero : F.toUniformHypergraph.singleTuranNumber n = 0 := by
        rw [TauCeti.UniformHypergraph.singleTuranNumber_def,
          TauCeti.UniformHypergraph.turanNumber_def]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
        have hfree : H.IsFree (TauCeti.UniformHypergraph.singletonFamily F.toUniformHypergraph) :=
          TauCeti.UniformHypergraph.mem_freeHypergraphs_iff.mp hH
        have hnot : ¬ F.toUniformHypergraph.Embeds H :=
          TauCeti.UniformHypergraph.isFree_singletonFamily_iff.mp hfree
        obtain ⟨f, hf⟩ := TauCeti.UniformHypergraph.embeds_iff.mp hemp
        rw [TauCeti.UniformHypergraph.isEmbed_iff] at hf
        have hempty_hom : F.toUniformHypergraph.IsHom H f :=
          hf.2.mono_right (by rw [TauCeti.UniformHypergraph.edges_empty]; exact empty_subset _)
        exact (hnot (TauCeti.UniformHypergraph.embeds_iff.mpr
          ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hf.1, hempty_hom⟩⟩)).elim
      omega
    · obtain ⟨H, hHfree, hHcard⟩ :=
        TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber hemp
      let G : SimpleGraph (Fin n) := uniformHypergraphToSimpleGraph H
      have hGeq : G.toUniformHypergraph = H := toUniformHypergraph_uniformHypergraphToSimpleGraph H
      have hGfree : F.Free G := by
        intro hsub
        exact hHfree (hGeq ▸ toUniformHypergraph_embeds_iff.mpr hsub)
      calc
        F.toUniformHypergraph.singleTuranNumber n = #H.edges := hHcard.symm
        _ = #G.toUniformHypergraph.edges := by rw [hGeq]
        _ = #G.edgeFinset := card_toUniformHypergraph_edges G
        _ ≤ extremalNumber n F := by simpa using card_edgeFinset_le_extremalNumber hGfree
  · have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [← hcard, extremalNumber_le_iff]
    intro G _ hfree
    have hnot : ¬ F.toUniformHypergraph.Embeds G.toUniformHypergraph := by
      intro hemb
      exact hfree (toUniformHypergraph_embeds_iff.mp hemb)
    rw [← card_toUniformHypergraph_edges G, hcard]
    exact TauCeti.UniformHypergraph.card_edges_le_singleTuranNumber hnot

/-- The single-forbidden `2`-uniform hypergraph Turán density of `F.toUniformHypergraph` equals
Mathlib's simple-graph `F.turanDensity`. -/
theorem singleTuranDensity_toUniformHypergraph {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] :
    F.toUniformHypergraph.singleTuranDensity = F.turanDensity := by
  have h1 := TauCeti.UniformHypergraph.tendsto_singleTuranNumber_div_choose F.toUniformHypergraph
  have h2 := tendsto_turanDensity F
  have heq : (fun n : ℕ ↦ (F.toUniformHypergraph.singleTuranNumber n : ℝ) / (n.choose 2 : ℝ)) =
      (fun n : ℕ ↦ (extremalNumber n F : ℝ) / (n.choose 2 : ℝ)) := by
    funext n
    rw [singleTuranNumber_toUniformHypergraph]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### 3. Non-vacuity witnesses for `SimpleGraph` Turán densities -/

/-- Concrete witness: deleting a single edge from `K_4` yields Turán density `1 / 2`. -/
theorem turanDensity_top_fin4_deleteEdges_zero_one :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).turanDensity = 1 / 2 := by
  have he : s((0 : Fin 4), 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  rw [turanDensity_top_deleteEdges_singleton (by omega : 3 ≤ 4) he]
  norm_num

/-- Concrete witness linking the `SimpleGraph` and `2`-uniform `UniformHypergraph` Turán densities
on `K_3`. -/
theorem singleTuranDensity_toUniformHypergraph_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph.singleTuranDensity = 1 / 2 := by
  rw [singleTuranDensity_toUniformHypergraph, turanDensity_top 3 (by omega)]
  norm_num

end SimpleGraph

namespace TauCeti.UniformHypergraph

/-! ### 4. Two-edge uniform hypergraphs are partite and have zero Turán density -/

/-- Every `r`-uniform hypergraph (`1 ≤ r`) with at most two hyperedges is `r`-partite. -/
theorem isPartite_of_card_edges_le_two {r : ℕ} (hr : 1 ≤ r) {U : Type*}
    {F : UniformHypergraph r U} (hF : #F.edges ≤ 2) : F.IsPartite := by
  classical
  rw [isPartite_iff]
  by_cases hemp : F.edges = ∅
  · refine ⟨fun _ ↦ ⟨0, hr⟩, ?_⟩
    intro e he
    rw [hemp] at he
    exact (notMem_empty _ he).elim
  · obtain ⟨e₁, he₁⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    have hex : ∃ e₂ ∈ F.edges, F.edges ⊆ {e₁, e₂} := by
      by_cases hsub : F.edges ⊆ {e₁}
      · exact ⟨e₁, he₁, hsub.trans (by simp)⟩
      · obtain ⟨e₂, he₂, he₂_ne⟩ := Finset.not_subset.mp hsub
        have hne12 : e₁ ≠ e₂ := by
          intro h
          exact he₂_ne (by simp [h])
        have hpair_sub : ({e₁, e₂} : Finset (Finset U)) ⊆ F.edges := by
          intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact he₁
          · exact he₂
        have hcard_eq : #({e₁, e₂} : Finset (Finset U)) = #F.edges :=
          le_antisymm (Finset.card_le_card hpair_sub) (by rw [Finset.card_pair hne12]; exact hF)
        exact ⟨e₂, he₂,
          (Finset.eq_of_subset_of_card_le hpair_sub (le_of_eq hcard_eq.symm)).symm.subset⟩
    obtain ⟨e₂, he₂, hsub⟩ := hex
    have hcard₁ : #e₁ = r := F.edge_card e₁ he₁
    have hcard₂ : #e₂ = r := F.edge_card e₂ he₂
    have hsdiff : #(e₂ \ e₁) = #(e₁ \ e₂) := by
      have h1 : #(e₁ \ e₂) + #(e₁ ∩ e₂) = #e₁ := Finset.card_sdiff_add_card_inter e₁ e₂
      have h2 : #(e₂ \ e₁) + #(e₂ ∩ e₁) = #e₂ := Finset.card_sdiff_add_card_inter e₂ e₁
      rw [Finset.inter_comm] at h2
      omega
    let φ : ↥e₁ ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard₁])
    let ψ : ↥(e₂ \ e₁) ≃ ↥(e₁ \ e₂) := Fintype.equivOfCardEq (by simp [hsdiff])
    let c : U → Fin r := fun u ↦
      if hu₁ : u ∈ e₁ then φ ⟨u, hu₁⟩
      else if hu₂ : u ∈ e₂ then
        φ ⟨(ψ ⟨u, mem_sdiff.mpr ⟨hu₂, hu₁⟩⟩).val,
          (mem_sdiff.mp (ψ ⟨u, mem_sdiff.mpr ⟨hu₂, hu₁⟩⟩).property).1⟩
      else ⟨0, hr⟩
    have hc_of_mem₁ : ∀ {u : U} (hu₁ : u ∈ e₁), c u = φ ⟨u, hu₁⟩ := fun hu₁ ↦ by
      simp [c, hu₁]
    have hc_of_notMem₁ : ∀ {u : U} (hu₁ : u ∉ e₁) (hu₂ : u ∈ e₂),
        c u = φ ⟨(ψ ⟨u, mem_sdiff.mpr ⟨hu₂, hu₁⟩⟩).val,
          (mem_sdiff.mp (ψ ⟨u, mem_sdiff.mpr ⟨hu₂, hu₁⟩⟩).property).1⟩ := fun hu₁ hu₂ ↦ by
      simp [c, hu₁, hu₂]
    refine ⟨c, fun e he ↦ ?_⟩
    have hmem : e ∈ ({e₁, e₂} : Finset (Finset U)) := hsub he
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with he_eq | he_eq
    · rw [he_eq]
      intro x hx y hy hxy
      rw [hc_of_mem₁ hx, hc_of_mem₁ hy] at hxy
      exact congrArg (Subtype.val : ↥e₁ → U) (φ.injective hxy)
    · rw [he_eq]
      intro x hx y hy hxy
      by_cases hx₁ : x ∈ e₁ <;> by_cases hy₁ : y ∈ e₁
      · rw [hc_of_mem₁ hx₁, hc_of_mem₁ hy₁] at hxy
        exact congrArg (Subtype.val : ↥e₁ → U) (φ.injective hxy)
      · rw [hc_of_mem₁ hx₁, hc_of_notMem₁ hy₁ hy] at hxy
        have hval : x = (ψ ⟨y, mem_sdiff.mpr ⟨hy, hy₁⟩⟩).val :=
          congrArg (Subtype.val : ↥e₁ → U) (φ.injective hxy)
        have hnot : (ψ ⟨y, mem_sdiff.mpr ⟨hy, hy₁⟩⟩).val ∉ e₂ :=
          (mem_sdiff.mp (ψ ⟨y, mem_sdiff.mpr ⟨hy, hy₁⟩⟩).property).2
        exact (hnot (hval ▸ hx)).elim
      · rw [hc_of_notMem₁ hx₁ hx, hc_of_mem₁ hy₁] at hxy
        have hval : (ψ ⟨x, mem_sdiff.mpr ⟨hx, hx₁⟩⟩).val = y :=
          congrArg (Subtype.val : ↥e₁ → U) (φ.injective hxy)
        have hnot : (ψ ⟨x, mem_sdiff.mpr ⟨hx, hx₁⟩⟩).val ∉ e₂ :=
          (mem_sdiff.mp (ψ ⟨x, mem_sdiff.mpr ⟨hx, hx₁⟩⟩).property).2
        exact (hnot (hval ▸ hy)).elim
      · rw [hc_of_notMem₁ hx₁ hx, hc_of_notMem₁ hy₁ hy] at hxy
        have hval : (ψ ⟨x, mem_sdiff.mpr ⟨hx, hx₁⟩⟩).val = (ψ ⟨y, mem_sdiff.mpr ⟨hy, hy₁⟩⟩).val :=
          congrArg (Subtype.val : ↥e₁ → U) (φ.injective hxy)
        exact congrArg (Subtype.val : ↥(e₂ \ e₁) → U) (ψ.injective (Subtype.ext hval))

/-- Every finite `r`-uniform hypergraph (`r : ℕ`) with at most two hyperedges has zero Turán
density. -/
theorem singleTuranDensity_eq_zero_of_card_edges_le_two {r : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph r U} (hF : #F.edges ≤ 2) : singleTuranDensity F = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · classical
    have hnum : singleTuranNumber F (Fintype.card U) = 0 := by
      rw [singleTuranNumber_def, turanNumber_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
      have hfree : H.IsFree (singletonFamily F) := mem_freeHypergraphs_iff.mp hH
      have hnot : ¬ F.Embeds H := isFree_singletonFamily_iff.mp hfree
      have hemp : H.edges = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he0 : e = ∅ := Finset.card_eq_zero.mp (H.edge_card e he)
        have h0mem : (∅ : Finset (Fin (Fintype.card U))) ∈ H.edges := he0 ▸ he
        let ι : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
        refine hnot (embeds_iff.mpr ⟨ι, isEmbed_iff.mpr ⟨ι.injective, isHom_iff.mpr fun f hf ↦ ?_⟩⟩)
        have hf0 : f = ∅ := Finset.card_eq_zero.mp (F.edge_card f hf)
        simpa [hf0] using h0mem
      simp [hemp]
    have hle := singleTuranDensity_le_singleTuranNumber_div_choose F (Nat.zero_le (Fintype.card U))
    rw [hnum, Nat.cast_zero, zero_div] at hle
    exact le_antisymm hle (singleTuranDensity_nonneg F)
  · exact singleTuranDensity_eq_zero_of_isPartite (isPartite_of_card_edges_le_two hr hF)

/-- Concrete witness: a two-edge `3`-uniform hypergraph on `Fin 5` has zero Turán density. -/
theorem singleTuranDensity_twoEdgeFin5 :
    singleTuranDensity (⟨{{0, 1, 2}, {2, 3, 4}}, by decide⟩ : UniformHypergraph 3 (Fin 5)) = 0 :=
  singleTuranDensity_eq_zero_of_card_edges_le_two (by decide)

end TauCeti.UniformHypergraph
