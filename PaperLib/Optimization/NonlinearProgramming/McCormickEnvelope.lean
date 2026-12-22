/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Continuous McCormick Envelopes and Bilinear Interaction Multigraphs

Convex-hull theory for bounded continuous bilinear products `y = x₁ * x₂` over compact rectangles
`[l₁, u₁] × [l₂, u₂]` and graphical bilinear interaction models over axis-aligned hyperboxes
`[l, u]`:

1. **Single-product continuous McCormick envelope** (`Optimization.IsMcCormickPair`,
   `Optimization.HasBilinearCornerWeights`): the four-inequality affine relaxation of `y = x₁ * x₂`
   on `[l₁, u₁] × [l₂, u₂]`, factor symmetry, exactness on the bilinear graph and rectangle
   boundary, and the three-way equivalence (McCormick 1976; Al-Khayyal and Falk 1983) between
   `IsMcCormickPair`, four-corner convex weights `HasBilinearCornerWeights`, and membership in the
   convex hull of the bounded bilinear graph.
2. **Bilinear interaction multigraph on `SimpleGraph V`** (`Optimization.edgeBilinearEval`,
   `Optimization.bilinearMultigraph`, `Optimization.HasMultigraphVertexWeights`,
   `Optimization.mccormickGraphSet`): multilinear product-measure extremal representation of
   `convexHull ℝ (bilinearMultigraph G l u)` over hyperbox corners `V → Bool` using simple-graph
   irreflexivity (`G.ne_of_adj`), equivalence of `mccormickGraphSet` with edgewise
   `IsMcCormickPair`, convexity, and outer-relaxation inclusion
   `convexHull ℝ (bilinearMultigraph G l u) ⊆ mccormickGraphSet G l u`.

## Main declarations

- **Single bilinear McCormick envelope**: `Optimization.IsMcCormickPair`,
  `Optimization.isMcCormickPair_def`, `Optimization.isMcCormickPair_iff`,
  `Optimization.IsMcCormickPair.symm`, `Optimization.isMcCormickPair_comm`,
  `Optimization.isMcCormickPair_mul`, `Optimization.IsMcCormickPair.eq_mul_of_left`,
  `Optimization.IsMcCormickPair.eq_mul_of_right`, `Optimization.HasBilinearCornerWeights`,
  `Optimization.hasBilinearCornerWeights_def`, `Optimization.hasBilinearCornerWeights_iff`,
  `Optimization.HasBilinearCornerWeights.symm`, `Optimization.hasBilinearCornerWeights_comm`,
  `Optimization.IsMcCormickPair.hasBilinearCornerWeights`,
  `Optimization.HasBilinearCornerWeights.mem_convexHull`,
  `Optimization.isMcCormickPair_of_mem_convexHull`,
  `Optimization.HasBilinearCornerWeights.isMcCormickPair`,
  `Optimization.isMcCormickPair_iff_hasBilinearCornerWeights`,
  `Optimization.hasBilinearCornerWeights_iff_mem_convexHull`,
  `Optimization.isMcCormickPair_iff_mem_convexHull`, `Optimization.mccormick_envelope_tfae`,
  `Optimization.convexHull_bilinearGraph_eq_mccormickSet`.
- **Graphical bilinear multigraph and McCormick relaxation**: `Optimization.edgeBilinearEval`,
  `Optimization.edgeBilinearEval_def`, `Optimization.edgeBilinearEval_mk`,
  `Optimization.bilinearMultigraph`, `Optimization.bilinearMultigraph_def`,
  `Optimization.mem_bilinearMultigraph_iff`, `Optimization.HasMultigraphVertexWeights`,
  `Optimization.hasMultigraphVertexWeights_def`, `Optimization.hasMultigraphVertexWeights_iff`,
  `Optimization.mem_convexHull_bilinearMultigraph_iff_hasMultigraphVertexWeights`,
  `Optimization.mccormickGraphSet`, `Optimization.mccormickGraphSet_def`,
  `Optimization.mem_mccormickGraphSet_iff`,
  `Optimization.mem_mccormickGraphSet_iff_isMcCormickPair`,
  `Optimization.mem_mccormickGraphSet_iff_forall_adj_isMcCormickPair`,
  `Optimization.convex_mccormickGraphSet`,
  `Optimization.bilinearMultigraph_subset_mccormickGraphSet`,
  `Optimization.convexHull_bilinearMultigraph_subset_mccormickGraphSet`.

## References

* Gabor Riccardi, Ambrogio Maria Bernardelli, Stefano Gualandi, *Theoretical Perspectives on
  Jabr-Type Convex Relaxations for AC Optimal Power Flow*, arXiv:2604.00664 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Continuous McCormick Envelope for a Single Bilinear Product -/

section SingleProduct

/-- Continuous McCormick affine envelope inequalities for an auxiliary scalar `y` approximating the
bilinear product `x₁ * x₂` over `[l₁, u₁] × [l₂, u₂]`. -/
def IsMcCormickPair (l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ) : Prop :=
  x₁ ∈ Set.Icc l₁ u₁ ∧ x₂ ∈ Set.Icc l₂ u₂ ∧
    l₁ * x₂ + l₂ * x₁ - l₁ * l₂ ≤ y ∧
    u₁ * x₂ + u₂ * x₁ - u₁ * u₂ ≤ y ∧
    y ≤ u₁ * x₂ + l₂ * x₁ - u₁ * l₂ ∧
    y ≤ l₁ * x₂ + u₂ * x₁ - l₁ * u₂

/-- Definitional unfolding of `Optimization.IsMcCormickPair`. -/
theorem isMcCormickPair_def (l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ) :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y =
      (x₁ ∈ Set.Icc l₁ u₁ ∧ x₂ ∈ Set.Icc l₂ u₂ ∧
        l₁ * x₂ + l₂ * x₁ - l₁ * l₂ ≤ y ∧
        u₁ * x₂ + u₂ * x₁ - u₁ * u₂ ≤ y ∧
        y ≤ u₁ * x₂ + l₂ * x₁ - u₁ * l₂ ∧
        y ≤ l₁ * x₂ + u₂ * x₁ - l₁ * u₂) := by
  rfl

/-- Inequality characterization of `Optimization.IsMcCormickPair`. -/
theorem isMcCormickPair_iff {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ} :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y ↔
      x₁ ∈ Set.Icc l₁ u₁ ∧ x₂ ∈ Set.Icc l₂ u₂ ∧
        l₁ * x₂ + l₂ * x₁ - l₁ * l₂ ≤ y ∧
        u₁ * x₂ + u₂ * x₁ - u₁ * u₂ ≤ y ∧
        y ≤ u₁ * x₂ + l₂ * x₁ - u₁ * l₂ ∧
        y ≤ l₁ * x₂ + u₂ * x₁ - l₁ * u₂ := by
  rfl

/-- Symmetry of `Optimization.IsMcCormickPair` under swapping the two factor intervals and
variables. -/
theorem IsMcCormickPair.symm {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (h : IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y) :
    IsMcCormickPair l₂ u₂ l₁ u₁ x₂ x₁ y := by
  rcases h with ⟨hx₁, hx₂, hll, huu, hul, hlu⟩
  exact ⟨hx₂, hx₁, by linarith, by linarith, by linarith, by linarith⟩

/-- Equivalence of `Optimization.IsMcCormickPair` under swapping the two factors. -/
theorem isMcCormickPair_comm {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ} :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y ↔ IsMcCormickPair l₂ u₂ l₁ u₁ x₂ x₁ y :=
  ⟨IsMcCormickPair.symm, IsMcCormickPair.symm⟩

/-- Every exact bilinear product `y = x₁ * x₂` over `[l₁, u₁] × [l₂, u₂]` satisfies
`Optimization.IsMcCormickPair`. -/
theorem isMcCormickPair_mul {l₁ u₁ l₂ u₂ x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc l₁ u₁) (hx₂ : x₂ ∈ Set.Icc l₂ u₂) :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ (x₁ * x₂) := by
  rcases hx₁ with ⟨hlx₁, hxu₁⟩
  rcases hx₂ with ⟨hlx₂, hxu₂⟩
  refine ⟨⟨hlx₁, hxu₁⟩, ⟨hlx₂, hxu₂⟩, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlx₁) (sub_nonneg.mpr hlx₂)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxu₁) (sub_nonneg.mpr hxu₂)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxu₁) (sub_nonneg.mpr hlx₂)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlx₁) (sub_nonneg.mpr hxu₂)]

/-- On the left factor boundary `x₁ = l₁ ∨ x₁ = u₁`, `Optimization.IsMcCormickPair` forces exact
product equality `y = x₁ * x₂`. -/
theorem IsMcCormickPair.eq_mul_of_left {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (h : IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y) (hx₁ : x₁ = l₁ ∨ x₁ = u₁) :
    y = x₁ * x₂ := by
  rcases h with ⟨_, _, hll, huu, hul, hlu⟩
  rcases hx₁ with rfl | rfl <;> linarith

/-- On the right factor boundary `x₂ = l₂ ∨ x₂ = u₂`, `Optimization.IsMcCormickPair` forces exact
product equality `y = x₁ * x₂`. -/
theorem IsMcCormickPair.eq_mul_of_right {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (h : IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y) (hx₂ : x₂ = l₂ ∨ x₂ = u₂) :
    y = x₁ * x₂ := by
  simpa [mul_comm] using h.symm.eq_mul_of_left hx₂

/-- Dual convex-combination representation of `(x₁, x₂, y)` over the four corners of
`[l₁, u₁] × [l₂, u₂]` lifted to the bilinear graph `y = x₁ * x₂`. -/
def HasBilinearCornerWeights (l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ) : Prop :=
  ∃ lam : Bool × Bool → ℝ, (∀ b, 0 ≤ lam b) ∧ (∑ b, lam b = 1) ∧
    x₁ = ∑ b, lam b * (if b.1 then u₁ else l₁) ∧
    x₂ = ∑ b, lam b * (if b.2 then u₂ else l₂) ∧
    y = ∑ b, lam b * ((if b.1 then u₁ else l₁) * (if b.2 then u₂ else l₂))

/-- Definitional unfolding of `Optimization.HasBilinearCornerWeights`. -/
theorem hasBilinearCornerWeights_def (l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ) :
    HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y =
      (∃ lam : Bool × Bool → ℝ, (∀ b, 0 ≤ lam b) ∧ (∑ b, lam b = 1) ∧
        x₁ = ∑ b, lam b * (if b.1 then u₁ else l₁) ∧
        x₂ = ∑ b, lam b * (if b.2 then u₂ else l₂) ∧
        y = ∑ b, lam b * ((if b.1 then u₁ else l₁) * (if b.2 then u₂ else l₂))) := by
  rfl

/-- Existential characterization of `Optimization.HasBilinearCornerWeights`. -/
theorem hasBilinearCornerWeights_iff {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ} :
    HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y ↔
      ∃ lam : Bool × Bool → ℝ, (∀ b, 0 ≤ lam b) ∧ (∑ b, lam b = 1) ∧
        x₁ = ∑ b, lam b * (if b.1 then u₁ else l₁) ∧
        x₂ = ∑ b, lam b * (if b.2 then u₂ else l₂) ∧
        y = ∑ b, lam b * ((if b.1 then u₁ else l₁) * (if b.2 then u₂ else l₂)) := by
  rfl

/-- Symmetry of `Optimization.HasBilinearCornerWeights` under swapping the two factors. -/
theorem HasBilinearCornerWeights.symm {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (h : HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y) :
    HasBilinearCornerWeights l₂ u₂ l₁ u₁ x₂ x₁ y := by
  rcases h with ⟨lam, hnn, hsum, hx₁, hx₂, hy⟩
  refine ⟨lam ∘ Prod.swap, fun b ↦ hnn b.swap, ?_, ?_, ?_, ?_⟩
  · rw [← hsum]
    exact (Equiv.prodComm Bool Bool).sum_comp lam
  · rw [hx₂]
    exact ((Equiv.prodComm Bool Bool).sum_comp fun b ↦ lam b * if b.2 then u₂ else l₂).symm
  · rw [hx₁]
    exact ((Equiv.prodComm Bool Bool).sum_comp fun b ↦ lam b * if b.1 then u₁ else l₁).symm
  · rw [hy, ← (Equiv.prodComm Bool Bool).sum_comp fun b ↦
      lam b * ((if b.1 then u₁ else l₁) * (if b.2 then u₂ else l₂))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases b with ⟨_ | _, _ | _⟩ <;> dsimp <;> ring

/-- Equivalence of `Optimization.HasBilinearCornerWeights` under swapping the two factors. -/
theorem hasBilinearCornerWeights_comm {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ} :
    HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y ↔
      HasBilinearCornerWeights l₂ u₂ l₁ u₁ x₂ x₁ y :=
  ⟨HasBilinearCornerWeights.symm, HasBilinearCornerWeights.symm⟩

private lemma exists_unit_weight_of_mem_Icc {l u x : ℝ} (hx : x ∈ Set.Icc l u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * u + (1 - t) * l = x := by
  by_cases hlu : l = u
  · subst hlu
    have hxl : x = l := le_antisymm hx.2 hx.1
    exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hlt : l < u := lt_of_le_of_ne (hx.1.trans hx.2) hlu
    have hd : 0 < u - l := sub_pos.mpr hlt
    refine ⟨(x - l) / (u - l), div_nonneg (sub_nonneg.mpr hx.1) hd.le,
      (div_le_one hd).mpr (by linarith [hx.2]), ?_⟩
    field_simp [hd.ne']
    ring

/-- **McCormick primal-to-dual corner decomposition**: every triple `(x₁, x₂, y)` satisfying
`Optimization.IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y` is a convex combination of the four lifted
corners of `[l₁, u₁] × [l₂, u₂]`. -/
theorem IsMcCormickPair.hasBilinearCornerWeights {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (h : IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y) :
    HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y := by
  by_cases heq₁ : l₁ = u₁
  · subst heq₁
    have hx₁ : x₁ = l₁ := le_antisymm h.1.2 h.1.1
    have hy : y = l₁ * x₂ := by rw [h.eq_mul_of_left (Or.inl hx₁), hx₁]
    obtain ⟨t, ht0, ht1, htx₂⟩ := exists_unit_weight_of_mem_Icc h.2.1
    refine ⟨fun b ↦ if b.1 then 0 else if b.2 then t else 1 - t, fun b ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rcases b with ⟨_ | _, _ | _⟩ <;> simp <;> linarith
    · simp [Fintype.sum_prod_type]
    · simp [Fintype.sum_prod_type, hx₁]; ring
    · simp [Fintype.sum_prod_type]; linarith
    · simp [Fintype.sum_prod_type, hy]; linear_combination -l₁ * htx₂
  · by_cases heq₂ : l₂ = u₂
    · subst heq₂
      have hx₂ : x₂ = l₂ := le_antisymm h.2.1.2 h.2.1.1
      have hy : y = x₁ * l₂ := by rw [h.eq_mul_of_right (Or.inl hx₂), hx₂]
      obtain ⟨s, hs0, hs1, hsx₁⟩ := exists_unit_weight_of_mem_Icc h.1
      refine ⟨fun b ↦ if b.2 then 0 else if b.1 then s else 1 - s, fun b ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rcases b with ⟨_ | _, _ | _⟩ <;> simp <;> linarith
      · simp [Fintype.sum_prod_type]
      · simp [Fintype.sum_prod_type]; linarith
      · simp [Fintype.sum_prod_type, hx₂]; ring
      · simp [Fintype.sum_prod_type, hy]; linear_combination -l₂ * hsx₁
    · rcases h with ⟨hx₁, hx₂, hll, huu, hul, hlu⟩
      have hd₁ : 0 < u₁ - l₁ := sub_pos.mpr (lt_of_le_of_ne (hx₁.1.trans hx₁.2) heq₁)
      have hd₂ : 0 < u₂ - l₂ := sub_pos.mpr (lt_of_le_of_ne (hx₂.1.trans hx₂.2) heq₂)
      have hD : 0 < (u₁ - l₁) * (u₂ - l₂) := mul_pos hd₁ hd₂
      let s := (x₁ - l₁) / (u₁ - l₁)
      let t := (x₂ - l₂) / (u₂ - l₂)
      let z := (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂) / ((u₁ - l₁) * (u₂ - l₂))
      refine ⟨fun b ↦ match b with
        | (true, true) => z
        | (true, false) => s - z
        | (false, true) => t - z
        | (false, false) => 1 - s - t + z, fun b ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rcases b with ⟨_ | _, _ | _⟩
        · have hnum : 0 ≤ (u₁ - l₁) * (u₂ - l₂) - (x₁ - l₁) * (u₂ - l₂) -
              (u₁ - l₁) * (x₂ - l₂) + (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂) := by linarith
          have heq : 1 - s - t + z =
              ((u₁ - l₁) * (u₂ - l₂) - (x₁ - l₁) * (u₂ - l₂) -
                (u₁ - l₁) * (x₂ - l₂) + (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂)) /
                ((u₁ - l₁) * (u₂ - l₂)) := by
            dsimp [s, t, z]; field_simp [hd₁.ne', hd₂.ne']
          rw [heq]; exact div_nonneg hnum hD.le
        · have hnum : 0 ≤ (u₁ - l₁) * (x₂ - l₂) - (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂) := by
            linarith
          have heq : t - z =
              ((u₁ - l₁) * (x₂ - l₂) - (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂)) /
                ((u₁ - l₁) * (u₂ - l₂)) := by
            dsimp [t, z]; field_simp [hd₁.ne', hd₂.ne']
          rw [heq]; exact div_nonneg hnum hD.le
        · have hnum : 0 ≤ (x₁ - l₁) * (u₂ - l₂) - (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂) := by
            linarith
          have heq : s - z =
              ((x₁ - l₁) * (u₂ - l₂) - (y - l₁ * x₂ - l₂ * x₁ + l₁ * l₂)) /
                ((u₁ - l₁) * (u₂ - l₂)) := by
            dsimp [s, z]; field_simp [hd₁.ne', hd₂.ne']
          rw [heq]; exact div_nonneg hnum hD.le
        · exact div_nonneg (by linarith) hD.le
      · simp [Fintype.sum_prod_type]
      · simp [Fintype.sum_prod_type]
        dsimp [s, t, z]; field_simp [hd₁.ne', hd₂.ne']; ring
      · simp [Fintype.sum_prod_type]
        dsimp [s, t, z]; field_simp [hd₁.ne', hd₂.ne']; ring
      · simp [Fintype.sum_prod_type]
        dsimp [s, t, z]; field_simp [hd₁.ne', hd₂.ne']; ring

/-- Any point admitting four-corner bilinear convex weights over `l₁ ≤ u₁` and `l₂ ≤ u₂` lies in
the convex hull of the bounded bilinear graph. -/
theorem HasBilinearCornerWeights.mem_convexHull {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) (h : HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y) :
    ((x₁, x₂), y) ∈ convexHull ℝ
      {p : (ℝ × ℝ) × ℝ |
        p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2} := by
  rcases h with ⟨lam, hnn, hsum, hx₁, hx₂, hy⟩
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2}
  let c : Bool × Bool → (ℝ × ℝ) × ℝ := fun b ↦
    (((if b.1 then u₁ else l₁), (if b.2 then u₂ else l₂)),
      (if b.1 then u₁ else l₁) * (if b.2 then u₂ else l₂))
  have hc : ∀ b, c b ∈ convexHull ℝ S := fun b ↦ subset_convexHull ℝ S <| by
    dsimp [S, c]
    refine ⟨?_, ?_, rfl⟩
    · cases b.1 <;> simp [hl₁]
    · cases b.2 <;> simp [hl₂]
  have hmem := (convex_convexHull ℝ S).sum_mem (fun b _ ↦ hnn b) (by simpa using hsum)
    (fun b _ ↦ hc b)
  have hsum_eq : ∑ b, lam b • c b = ((x₁, x₂), y) := by
    ext
    · simp [c, Prod.fst_sum, hx₁]
    · simp [c, Prod.fst_sum, Prod.snd_sum, hx₂]
    · simp [c, Prod.snd_sum, hy]
  rwa [hsum_eq] at hmem

private lemma convex_mem_Icc {l u x₁ x₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : x₁ ∈ Set.Icc l u) (hx₂ : x₂ ∈ Set.Icc l u) :
    a * x₁ + b * x₂ ∈ Set.Icc l u :=
  ⟨calc l = a * l + b * l := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x₁ + b * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁.1 ha) (mul_le_mul_of_nonneg_left hx₂.1 hb),
   calc a * x₁ + b * x₂ ≤ a * u + b * u :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha) (mul_le_mul_of_nonneg_left hx₂.2 hb)
      _ = u := by rw [← add_mul, hab, one_mul]⟩

private lemma convex_isMcCormickPair_set (l₁ u₁ l₂ u₂ : ℝ) :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | IsMcCormickPair l₁ u₁ l₂ u₂ p.1.1 p.1.2 p.2} := by
  rintro ⟨⟨x₁, x₂⟩, y⟩ hx ⟨⟨x₁', x₂'⟩, y'⟩ hx' a b ha hb hab
  simp only [Set.mem_ofPred_eq, isMcCormickPair_iff] at hx hx' ⊢
  rcases hx with ⟨hx₁, hx₂, hll, huu, hul, hlu⟩
  rcases hx' with ⟨hx₁', hx₂', hll', huu', hul', hlu'⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨convex_mem_Icc ha hb hab hx₁ hx₁', convex_mem_Icc ha hb hab hx₂ hx₂', ?_, ?_, ?_, ?_⟩
  · linear_combination a * hll + b * hll' + l₁ * l₂ * hab
  · linear_combination a * huu + b * huu' + u₁ * u₂ * hab
  · linear_combination a * hul + b * hul' - u₁ * l₂ * hab
  · linear_combination a * hlu + b * hlu' - l₁ * u₂ * hab

/-- Every point in the convex hull of the bounded bilinear graph satisfies
`Optimization.IsMcCormickPair`. -/
theorem isMcCormickPair_of_mem_convexHull {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (h : ((x₁, x₂), y) ∈ convexHull ℝ
      {p : (ℝ × ℝ) × ℝ |
        p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2}) :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y := by
  refine convexHull_min (fun p hp ↦ ?_) (convex_isMcCormickPair_set l₁ u₁ l₂ u₂) h
  rcases hp with ⟨hp₁, hp₂, hp₃⟩
  rw [Set.mem_ofPred_eq, hp₃]
  exact isMcCormickPair_mul hp₁ hp₂

/-- Any point with four-corner bilinear convex weights over `l₁ ≤ u₁` and `l₂ ≤ u₂` satisfies
`Optimization.IsMcCormickPair`. -/
theorem HasBilinearCornerWeights.isMcCormickPair {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) (h : HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y) :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y :=
  isMcCormickPair_of_mem_convexHull (h.mem_convexHull hl₁ hl₂)

/-- Equivalence between `Optimization.IsMcCormickPair` and `Optimization.HasBilinearCornerWeights`
on `[l₁, u₁] × [l₂, u₂]` (McCormick 1976; Al-Khayyal and Falk 1983). -/
theorem isMcCormickPair_iff_hasBilinearCornerWeights {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y ↔ HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y :=
  ⟨IsMcCormickPair.hasBilinearCornerWeights, fun h ↦ h.isMcCormickPair hl₁ hl₂⟩

/-- Equivalence between `Optimization.HasBilinearCornerWeights` and membership in the convex hull
of the bounded bilinear graph on `[l₁, u₁] × [l₂, u₂]`. -/
theorem hasBilinearCornerWeights_iff_mem_convexHull {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) :
    HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y ↔
      ((x₁, x₂), y) ∈ convexHull ℝ
        {p : (ℝ × ℝ) × ℝ |
          p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2} :=
  ⟨fun h ↦ h.mem_convexHull hl₁ hl₂, fun h ↦
    (isMcCormickPair_of_mem_convexHull h).hasBilinearCornerWeights⟩

/-- **McCormick Envelope Theorem** (McCormick 1976; Al-Khayyal and Falk 1983): on a nonempty
rectangle `[l₁, u₁] × [l₂, u₂]`, the four McCormick inequalities cut out the exact convex hull of
the bilinear graph `y = x₁ * x₂`. -/
theorem isMcCormickPair_iff_mem_convexHull {l₁ u₁ l₂ u₂ x₁ x₂ y : ℝ}
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) :
    IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y ↔
      ((x₁, x₂), y) ∈ convexHull ℝ
        {p : (ℝ × ℝ) × ℝ |
          p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2} :=
  ⟨fun h ↦ h.hasBilinearCornerWeights.mem_convexHull hl₁ hl₂,
    isMcCormickPair_of_mem_convexHull⟩

/-- **McCormick Envelope Equivalence Theorem** (McCormick 1976; Al-Khayyal and Falk 1983): for
`l₁ ≤ u₁` and `l₂ ≤ u₂`, the McCormick inequality system, four-corner convex weights, and
membership in the convex hull of the bounded bilinear graph are pairwise equivalent. -/
theorem mccormick_envelope_tfae {l₁ u₁ l₂ u₂ : ℝ} (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂)
    (x₁ x₂ y : ℝ) :
    List.TFAE
      [IsMcCormickPair l₁ u₁ l₂ u₂ x₁ x₂ y,
        HasBilinearCornerWeights l₁ u₁ l₂ u₂ x₁ x₂ y,
        ((x₁, x₂), y) ∈ convexHull ℝ
          {p : (ℝ × ℝ) × ℝ |
            p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2}] := by
  tfae_have 1 → 2 := IsMcCormickPair.hasBilinearCornerWeights
  tfae_have 2 → 3 := fun h ↦ h.mem_convexHull hl₁ hl₂
  tfae_have 3 → 1 := isMcCormickPair_of_mem_convexHull
  tfae_finish

/-- Set-level equality of the convex hull of the bounded bilinear graph and the McCormick polytope
when `l₁ ≤ u₁` and `l₂ ≤ u₂`. -/
theorem convexHull_bilinearGraph_eq_mccormickSet {l₁ u₁ l₂ u₂ : ℝ}
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) :
    convexHull ℝ
        {p : (ℝ × ℝ) × ℝ |
          p.1.1 ∈ Set.Icc l₁ u₁ ∧ p.1.2 ∈ Set.Icc l₂ u₂ ∧ p.2 = p.1.1 * p.1.2} =
      {p : (ℝ × ℝ) × ℝ | IsMcCormickPair l₁ u₁ l₂ u₂ p.1.1 p.1.2 p.2} := by
  ext ⟨⟨x₁, x₂⟩, y⟩
  exact (isMcCormickPair_iff_mem_convexHull hl₁ hl₂).symm

end SingleProduct

/-! ### Bilinear Interaction Multigraph on `SimpleGraph V` -/

section Multigraph

/-- Symmetric bilinear evaluation `s(i, j) ↦ x i * x j` on unordered vertex pairs `Sym2 V`. -/
def edgeBilinearEval {V : Type*} (x : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦ x i * x j, fun i j ↦ mul_comm (x i) (x j)⟩ e

/-- Definitional unfolding of `Optimization.edgeBilinearEval`. -/
theorem edgeBilinearEval_def {V : Type*} (x : V → ℝ) (e : Sym2 V) :
    edgeBilinearEval x e =
      Sym2.lift ⟨fun i j ↦ x i * x j, fun i j ↦ mul_comm (x i) (x j)⟩ e := by
  rfl

@[simp, grind =]
theorem edgeBilinearEval_mk {V : Type*} (x : V → ℝ) (i j : V) :
    edgeBilinearEval x s(i, j) = x i * x j := by
  rfl

/-- Exact bilinear interaction multigraph over the hyperbox `[l, u]` associated with a simple graph
`G : SimpleGraph V`: pairs `(x, y)` with `x ∈ Set.Icc l u` and `y e = x i * x j` on every edge
`e = s(i, j) ∈ G.edgeSet`. -/
def bilinearMultigraph {V : Type*} (G : SimpleGraph V) (l u : V → ℝ) :
    Set ((V → ℝ) × (G.edgeSet → ℝ)) :=
  {p | p.1 ∈ Set.Icc l u ∧ ∀ e : G.edgeSet, p.2 e = edgeBilinearEval p.1 e.val}

/-- Definitional unfolding of `Optimization.bilinearMultigraph`. -/
theorem bilinearMultigraph_def {V : Type*} (G : SimpleGraph V) (l u : V → ℝ) :
    bilinearMultigraph G l u =
      {p | p.1 ∈ Set.Icc l u ∧ ∀ e : G.edgeSet, p.2 e = edgeBilinearEval p.1 e.val} := by
  rfl

@[simp, grind =]
theorem mem_bilinearMultigraph_iff {V : Type*} {G : SimpleGraph V} {l u : V → ℝ}
    {p : (V → ℝ) × (G.edgeSet → ℝ)} :
    p ∈ bilinearMultigraph G l u ↔
      p.1 ∈ Set.Icc l u ∧ ∀ e : G.edgeSet, p.2 e = edgeBilinearEval p.1 e.val := by
  rfl

/-- Finitely supported convex-combination representation of `(x, y)` over hyperbox corner lifts
`w : V → Bool` of `Optimization.bilinearMultigraph G l u`. Expressed with `∑ᶠ` so the signature
requires no `[Fintype V]` or `[DecidableEq V]`; under `[Fintype V] [DecidableEq V]`,
`hasMultigraphVertexWeights_iff` rewrites directly to standard `Finset.univ` sums `∑ w`. -/
def HasMultigraphVertexWeights {V : Type*} (G : SimpleGraph V) (l u : V → ℝ)
    (x : V → ℝ) (y : G.edgeSet → ℝ) : Prop :=
  ∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
    (∀ i, x i = ∑ᶠ w, lam w * (if w i then u i else l i)) ∧
    (∀ e : G.edgeSet, y e = ∑ᶠ w, lam w * edgeBilinearEval (fun i ↦ if w i then u i else l i) e.val)

/-- Definitional unfolding of `Optimization.HasMultigraphVertexWeights`. -/
theorem hasMultigraphVertexWeights_def {V : Type*} (G : SimpleGraph V) (l u : V → ℝ)
    (x : V → ℝ) (y : G.edgeSet → ℝ) :
    HasMultigraphVertexWeights G l u x y =
      (∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
        (∀ i, x i = ∑ᶠ w, lam w * (if w i then u i else l i)) ∧
        (∀ e : G.edgeSet,
          y e = ∑ᶠ w, lam w * edgeBilinearEval (fun i ↦ if w i then u i else l i) e.val)) := by
  rfl

/-- Finite-sum characterization of `Optimization.HasMultigraphVertexWeights` over a finite
vertex type. -/
theorem hasMultigraphVertexWeights_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l u : V → ℝ} {x : V → ℝ} {y : G.edgeSet → ℝ} :
    HasMultigraphVertexWeights G l u x y ↔
      ∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ w, lam w = 1) ∧
        (∀ i, x i = ∑ w, lam w * (if w i then u i else l i)) ∧
        (∀ e : G.edgeSet,
          y e = ∑ w, lam w * edgeBilinearEval (fun i ↦ if w i then u i else l i) e.val) := by
  simp only [hasMultigraphVertexWeights_def, finsum_eq_sum_of_fintype]

private lemma convex_hasMultigraphVertexWeights_set {V : Type*} [Finite V]
    (G : SimpleGraph V) (l u : V → ℝ) :
    Convex ℝ {p : (V → ℝ) × (G.edgeSet → ℝ) | HasMultigraphVertexWeights G l u p.1 p.2} := by
  cases nonempty_fintype V
  classical
  rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, hasMultigraphVertexWeights_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨lam₁, hnn₁, hsum₁, hxv₁, hyv₁⟩
  rcases hx₂ with ⟨lam₂, hnn₂, hsum₂, hxv₂, hyv₂⟩
  refine ⟨fun w ↦ a * lam₁ w + b * lam₂ w, fun w ↦ add_nonneg (mul_nonneg ha (hnn₁ w))
    (mul_nonneg hb (hnn₂ w)), ?_, fun i ↦ ?_, fun e ↦ ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
  · change a * x₁ i + b * x₂ i = _
    rw [hxv₁ i, hxv₂ i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  · change a * y₁ e + b * y₂ e = _
    rw [hyv₁ e, hyv₂ e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring

private lemma hasMultigraphVertexWeights_of_mem_bilinearMultigraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {l u : V → ℝ} {x : V → ℝ} {y : G.edgeSet → ℝ}
    (hp : (x, y) ∈ bilinearMultigraph G l u) :
    HasMultigraphVertexWeights G l u x y := by
  cases nonempty_fintype V
  classical
  rcases hp with ⟨hx, hy⟩
  have hθ_ex : ∀ i, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * u i + (1 - θ) * l i = x i :=
    fun i ↦ exists_unit_weight_of_mem_Icc ⟨hx.1 i, hx.2 i⟩
  choose θ hθ0 hθ1 hθx using hθ_ex
  let f : V → Bool → ℝ := fun i b ↦ if b then θ i else 1 - θ i
  rw [hasMultigraphVertexWeights_iff]
  refine ⟨fun w ↦ ∏ i : V, f i (w i), fun w ↦ Finset.prod_nonneg fun i _ ↦ ?_, ?_,
    fun a ↦ ?_, fun e ↦ ?_⟩
  · dsimp [f]; cases w i <;> simp <;> linarith [hθ0 i, hθ1 i]
  · rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ by simp [f]
  · let g : V → Bool → ℝ := fun i b ↦
      if i = a then f a b * (if b then u a else l a) else f i b
    have hprod : ∀ w : V → Bool,
        (∏ i : V, f i (w i)) * (if w a then u a else l a) = ∏ i : V, g i (w i) := by
      intro w
      have herase : (∏ i ∈ Finset.univ.erase a, g i (w i)) =
          ∏ i ∈ Finset.univ.erase a, f i (w i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a),
        ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a), herase]
      simp only [g, ↓reduceIte, mul_assoc]
    change x a = ∑ w : V → Bool, (∏ i : V, f i (w i)) * (if w a then u a else l a)
    rw [Finset.sum_congr rfl fun w _ ↦ hprod w, ← Fintype.prod_sum,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a)]
    have hrest : (∏ i ∈ Finset.univ.erase a, ∑ b : Bool, g i b) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi, f]
    rw [hrest, one_mul]
    simp only [g, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, f]
    linarith [hθx a]
  · rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he₀)
      have hyab : y ⟨s(a, b), he₀⟩ = x a * x b := hy ⟨s(a, b), he₀⟩
      rw [hyab]
      simp only [edgeBilinearEval_mk]
      let g : V → Bool → ℝ := fun i c ↦
        if i = a then f a c * (if c then u a else l a)
        else if i = b then f b c * (if c then u b else l b)
        else f i c
      have hprod : ∀ w : V → Bool,
          (∏ i : V, f i (w i)) * ((if w a then u a else l a) * (if w b then u b else l b)) =
            ∏ i : V, g i (w i) := by
        intro w
        have hb_mem : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a),
          ← Finset.prod_erase_mul (Finset.univ.erase a) _ hb_mem]
        conv_rhs =>
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a),
            ← Finset.prod_erase_mul (Finset.univ.erase a) _ hb_mem]
        have hrest : (∏ i ∈ (Finset.univ.erase a).erase b, f i (w i)) =
            ∏ i ∈ (Finset.univ.erase a).erase b, g i (w i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne_b : i ≠ b := (Finset.mem_erase.mp hi).1
          have hne_a : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [g, hne_a, hne_b]
        have hga : g a (w a) = f a (w a) * (if w a then u a else l a) := by simp [g]
        have hgb : g b (w b) = f b (w b) * (if w b then u b else l b) := by simp [g, hab.symm]
        rw [hrest, hga, hgb]
        ring
      simp_rw [hprod, ← Fintype.prod_sum]
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a),
        ← Finset.prod_erase_mul (Finset.univ.erase a) _ hb_mem]
      have hrest : (∏ i ∈ (Finset.univ.erase a).erase b, ∑ c : Bool, g i c) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne_b : i ≠ b := (Finset.mem_erase.mp hi).1
        have hne_a : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [g, hne_a, hne_b, f]
      rw [hrest, one_mul]
      have ha_sum : (∑ c : Bool, g a c) = x a := by
        simp only [g, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, f]
        linarith [hθx a]
      have hb_sum : (∑ c : Bool, g b c) = x b := by
        have hba : b ≠ a := hab.symm
        simp only [g, hba, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, f]
        linarith [hθx b]
      rw [ha_sum, hb_sum, mul_comm]

/-- **Extremal-Point Representation of the Bilinear Multigraph Convex Hull**: for any finite simple
graph `G : SimpleGraph V` and nonempty hyperbox `∀ i, l i ≤ u i`, a point `(x, y)` belongs to
`convexHull ℝ (bilinearMultigraph G l u)` if and only if it is a convex combination of the `2 ^ |V|`
hyperbox corner lifts `w : V → Bool`. -/
theorem mem_convexHull_bilinearMultigraph_iff_hasMultigraphVertexWeights
    {V : Type*} [Finite V] {G : SimpleGraph V} {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i)
    {x : V → ℝ} {y : G.edgeSet → ℝ} :
    (x, y) ∈ convexHull ℝ (bilinearMultigraph G l u) ↔ HasMultigraphVertexWeights G l u x y := by
  cases nonempty_fintype V
  classical
  refine ⟨fun h ↦ convexHull_min
    (fun p hp ↦ hasMultigraphVertexWeights_of_mem_bilinearMultigraph hp)
    (convex_hasMultigraphVertexWeights_set G l u) h, fun h ↦ ?_⟩
  rw [hasMultigraphVertexWeights_iff] at h
  rcases h with ⟨lam, hnn, hsum, hx, hy⟩
  let corner : (V → Bool) → (V → ℝ) × (G.edgeSet → ℝ) := fun w ↦
    (fun i ↦ if w i then u i else l i,
      fun e ↦ edgeBilinearEval (fun i ↦ if w i then u i else l i) e.val)
  have hcorner : ∀ w, corner w ∈ convexHull ℝ (bilinearMultigraph G l u) := fun w ↦
    subset_convexHull ℝ _ ⟨⟨fun i ↦ by dsimp [corner]; cases w i <;> simp [hlu i],
      fun i ↦ by dsimp [corner]; cases w i <;> simp [hlu i]⟩, fun _ ↦ rfl⟩
  have hmem := (convex_convexHull ℝ (bilinearMultigraph G l u)).sum_mem
    (fun w _ ↦ hnn w) (by simpa using hsum) (fun w _ ↦ hcorner w)
  have hsum_eq : ∑ w, lam w • corner w = (x, y) := by
    ext i
    · simp [corner, Prod.fst_sum, Finset.sum_apply, hx i]
    · simp [corner, Prod.snd_sum, Finset.sum_apply, hy i]
  rwa [hsum_eq] at hmem

/-- Pairwise McCormick relaxation of `Optimization.bilinearMultigraph G l u`, consisting of pairs
`(x, y)` with `x ∈ Set.Icc l u` and four-corner bilinear convex weights on every edge of `G`. -/
def mccormickGraphSet {V : Type*} (G : SimpleGraph V) (l u : V → ℝ) :
    Set ((V → ℝ) × (G.edgeSet → ℝ)) :=
  {p | p.1 ∈ Set.Icc l u ∧ ∀ i j (h : G.Adj i j),
    HasBilinearCornerWeights (l i) (u i) (l j) (u j) (p.1 i) (p.1 j)
      (p.2 ⟨s(i, j), G.mem_edgeSet.mpr h⟩)}

/-- Definitional unfolding of `Optimization.mccormickGraphSet`. -/
theorem mccormickGraphSet_def {V : Type*} (G : SimpleGraph V) (l u : V → ℝ) :
    mccormickGraphSet G l u =
      {p | p.1 ∈ Set.Icc l u ∧ ∀ i j (h : G.Adj i j),
        HasBilinearCornerWeights (l i) (u i) (l j) (u j) (p.1 i) (p.1 j)
          (p.2 ⟨s(i, j), G.mem_edgeSet.mpr h⟩)} := by
  rfl

@[simp, grind =]
theorem mem_mccormickGraphSet_iff {V : Type*} {G : SimpleGraph V} {l u : V → ℝ}
    {p : (V → ℝ) × (G.edgeSet → ℝ)} :
    p ∈ mccormickGraphSet G l u ↔
      p.1 ∈ Set.Icc l u ∧ ∀ i j (h : G.Adj i j),
        HasBilinearCornerWeights (l i) (u i) (l j) (u j) (p.1 i) (p.1 j)
          (p.2 ⟨s(i, j), G.mem_edgeSet.mpr h⟩) := by
  rfl

/-- Equivalence of membership in `Optimization.mccormickGraphSet G l u` with coordinatewise box
bounds and edgewise `Optimization.IsMcCormickPair` inequalities when `∀ i, l i ≤ u i`. -/
theorem mem_mccormickGraphSet_iff_isMcCormickPair {V : Type*} {G : SimpleGraph V}
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) {x : V → ℝ} {y : G.edgeSet → ℝ} :
    (x, y) ∈ mccormickGraphSet G l u ↔
      x ∈ Set.Icc l u ∧ ∀ i j (h : G.Adj i j),
        IsMcCormickPair (l i) (u i) (l j) (u j) (x i) (x j)
          (y ⟨s(i, j), G.mem_edgeSet.mpr h⟩) := by
  simp only [mem_mccormickGraphSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
    forall_congr' fun _ ↦ (isMcCormickPair_iff_hasBilinearCornerWeights (hlu i) (hlu j)).symm

/-- When every vertex of `G` has at least one incident edge and `∀ i, l i ≤ u i`, membership in
`Optimization.mccormickGraphSet G l u` is equivalent purely to edgewise
`Optimization.IsMcCormickPair`. -/
theorem mem_mccormickGraphSet_iff_forall_adj_isMcCormickPair {V : Type*} {G : SimpleGraph V}
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) (hnoiso : ∀ i, ∃ j, G.Adj i j)
    {x : V → ℝ} {y : G.edgeSet → ℝ} :
    (x, y) ∈ mccormickGraphSet G l u ↔
      ∀ i j (h : G.Adj i j),
        IsMcCormickPair (l i) (u i) (l j) (u j) (x i) (x j)
          (y ⟨s(i, j), G.mem_edgeSet.mpr h⟩) := by
  rw [mem_mccormickGraphSet_iff_isMcCormickPair hlu]
  refine ⟨And.right, fun h ↦ ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, h⟩⟩
  · obtain ⟨j, hij⟩ := hnoiso i
    exact (h i j hij).1.1
  · obtain ⟨j, hij⟩ := hnoiso i
    exact (h i j hij).1.2

/-- `Optimization.mccormickGraphSet G l u` is a convex subset of `(V → ℝ) × (G.edgeSet → ℝ)`. -/
theorem convex_mccormickGraphSet {V : Type*} (G : SimpleGraph V) (l u : V → ℝ) :
    Convex ℝ (mccormickGraphSet G l u) := by
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ a b ha hb hab
  refine ⟨⟨fun i ↦ (convex_mem_Icc ha hb hab ⟨hx₁.1 i, hx₁.2 i⟩ ⟨hx₂.1 i, hx₂.2 i⟩).1,
    fun i ↦ (convex_mem_Icc ha hb hab ⟨hx₁.1 i, hx₁.2 i⟩ ⟨hx₂.1 i, hx₂.2 i⟩).2⟩,
    fun i j hij ↦ ?_⟩
  rcases hy₁ i j hij with ⟨lam₁, hnn₁, hsum₁, hu₁, hv₁, hw₁⟩
  rcases hy₂ i j hij with ⟨lam₂, hnn₂, hsum₂, hu₂, hv₂, hw₂⟩
  dsimp only at hu₁ hv₁ hw₁ hu₂ hv₂ hw₂
  refine ⟨fun c ↦ a * lam₁ c + b * lam₂ c, fun c ↦ add_nonneg (mul_nonneg ha (hnn₁ c))
    (mul_nonneg hb (hnn₂ c)), ?_, ?_, ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
  · change a * x₁ i + b * x₂ i = _
    rw [hu₁, hu₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring
  · change a * x₁ j + b * x₂ j = _
    rw [hv₁, hv₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring
  · change a * y₁ ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ + b * y₂ ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = _
    rw [hw₁, hw₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

/-- The exact bilinear multigraph lies inside its pairwise McCormick relaxation whenever
`∀ i, l i ≤ u i`. -/
theorem bilinearMultigraph_subset_mccormickGraphSet {V : Type*} {G : SimpleGraph V}
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    bilinearMultigraph G l u ⊆ mccormickGraphSet G l u := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_mccormickGraphSet_iff_isMcCormickPair hlu]
  refine ⟨hx, fun i j hij ↦ ?_⟩
  have hyij : y ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = x i * x j := hy ⟨s(i, j), G.mem_edgeSet.mpr hij⟩
  rw [hyij]
  exact isMcCormickPair_mul ⟨hx.1 i, hx.2 i⟩ ⟨hx.1 j, hx.2 j⟩

/-- For every simple graph `G` and nonempty hyperbox `∀ i, l i ≤ u i`, the convex hull of
`Optimization.bilinearMultigraph G l u` is contained in `Optimization.mccormickGraphSet G l u`. -/
theorem convexHull_bilinearMultigraph_subset_mccormickGraphSet {V : Type*} {G : SimpleGraph V}
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph G l u) ⊆ mccormickGraphSet G l u :=
  convexHull_min (bilinearMultigraph_subset_mccormickGraphSet hlu) (convex_mccormickGraphSet G l u)

end Multigraph

end Optimization
