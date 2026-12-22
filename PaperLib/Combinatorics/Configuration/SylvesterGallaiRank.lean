/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Combinatorics.Configuration.SylvesterGallai

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Configuration.DesignMatrixRank

/-!
# Characteristic-Zero Rank Bounds for Linear Sylvester–Gallai Configurations

This module proves unconditionally under standard Lean axioms the characteristic-zero vector-space
dimension bound for `δ`-linear Sylvester–Gallai (`δ`-SG) configurations due to Dvir, Saraf, and
Wigderson (2014), together with a shared weighted-line design-matrix rank bound over `ℂ` and a
spanning-subset corollary.

The dimension bound is derived from the non-uniform three-sparse design-matrix rank bound
`PaperLib.Configuration.card_sub_rank_le_four_mul_sum_sq_of_three_sparse` and the low-codegree
line-triple packing `PaperLib.Configuration.exists_lineTriples_of_three_le` over `ℂ`, lifted to
arbitrary characteristic-zero fields via `PaperLib.Configuration.exists_subfield_ringHom_complex`.

## Main results

* `PaperLib.Configuration.finrank_le_of_weighted_lines`: weighted-line design-matrix rank bound
  over `ℂ` for pairwise non-collinear finite configurations covered by `≥ 3`-point lines.
* `PaperLib.Configuration.dvir_saraf_wigderson_linear_sg_finrank_le`: every `δ`-linear
  Sylvester–Gallai configuration `F` (`0 < δ ≤ 1`) over a field `K` of characteristic zero spans
  a subspace of dimension at most `13 / δ`.
* `PaperLib.Configuration.exists_finset_subset_span_of_isDeltaLinearSGConfig`: every `δ`-linear
  Sylvester–Gallai configuration `F` (`0 < δ ≤ 1`) over a field of characteristic zero contains a
  spanning subset `B ⊆ F` of cardinality at most `13 / δ`.

## References

* Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*, *Forum of Mathematics, Sigma* 2 (2014), e4, Theorem 1.9,
  doi:10.1017/fms.2014.4.
* Abhibhav Garg, Rafael Oliveira, Akash Kumar Sengupta, *Robust Radical Sylvester-Gallai Theorem
  for Quadratics*, arXiv:2203.05532 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.Configuration

open scoped BigOperators Matrix

section LineGeometry

private lemma linearIndependent_pair_of_ne_smul {K : Type*} [Field K] {E : Type*}
    [AddCommGroup E] [Module K E] {u v : E} (hv : v ≠ 0) (huv : ∀ c : K, u ≠ c • v) :
    LinearIndependent K ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg0 : g 0 = 0 := by
    by_contra hne
    apply huv (-(g 0)⁻¹ * g 1)
    have h1 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left h0
    calc u = (g 0)⁻¹ • (g 0 • u) := by rw [inv_smul_smul₀ hne]
      _ = (g 0)⁻¹ • (-(g 1 • v)) := by rw [h1]
      _ = (-(g 0)⁻¹ * g 1) • v := by rw [smul_neg, smul_smul]; simp [neg_mul]
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at h0
    exact (smul_eq_zero.mp h0).resolve_right hv
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma finrank_span_pair_eq_two {K : Type*} [Field K] {E : Type*}
    [AddCommGroup E] [Module K E] {u v : E} (hv : v ≠ 0) (huv : ∀ c : K, u ≠ c • v) :
    Module.finrank K (Submodule.span K ({u, v} : Set E)) = 2 := by
  have hli := linearIndependent_pair_of_ne_smul hv huv
  have hrng : Set.range ![u, v] = ({u, v} : Set E) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private lemma line_eq_span_pair_of_mem {K : Type*} [Field K] {E : Type*}
    [AddCommGroup E] [Module K E] {L : Submodule K E} {a b u v : E}
    (hL : L = Submodule.span K ({a, b} : Set E))
    (hv0 : v ≠ 0) (huv : ∀ c : K, u ≠ c • v) (huL : u ∈ L) (hvL : v ∈ L) :
    L = Submodule.span K ({u, v} : Set E) := by
  have hle : Submodule.span K ({u, v} : Set E) ≤ L := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hfin_L : Module.Finite K L := by
    rw [hL]
    exact Module.Finite.span_of_finite K (Set.toFinite _)
  have hL_le2 : Module.finrank K L ≤ 2 := by
    classical
    rw [hL]
    calc Module.finrank K (Submodule.span K ({a, b} : Set E))
        ≤ ({a, b} : Set E).toFinset.card := finrank_span_le_card ({a, b} : Set E)
      _ ≤ 2 := by
          simp only [Set.toFinset_insert, Set.toFinset_singleton]
          exact Finset.card_insert_le a {b}
  have huv_eq2 : Module.finrank K (Submodule.span K ({u, v} : Set E)) = 2 :=
    finrank_span_pair_eq_two hv0 huv
  have hle_rank : Module.finrank K (Submodule.span K ({u, v} : Set E)) ≤ Module.finrank K L :=
    Submodule.finrank_mono hle
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma exists_triple_relation {E : Type*} [AddCommGroup E] [Module ℂ E]
    {L : Submodule ℂ E} {a b u v w : E}
    (hL : L = Submodule.span ℂ ({a, b} : Set E))
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (huv : ∀ c : ℂ, u ≠ c • v) (huw : ∀ c : ℂ, u ≠ c • w) (hvw : ∀ c : ℂ, v ≠ c • w)
    (huL : u ∈ L) (hvL : v ∈ L) (hwL : w ∈ L) :
    ∃ α β γ : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ α • u + β • v + γ • w = 0 := by
  have hL_uv : L = Submodule.span ℂ ({u, v} : Set E) :=
    line_eq_span_pair_of_mem hL hv0 huv huL hvL
  have hw_uv : w ∈ Submodule.span ℂ ({u, v} : Set E) := hL_uv ▸ hwL
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hw_uv
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hab
    by_cases hβ0 : β = 0
    · rw [hβ0, zero_smul] at hab
      exact hw0 hab.symm
    · exact hvw β⁻¹ (by rw [← hab, inv_smul_smul₀ hβ0])
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hab
    exact huw α⁻¹ (by rw [← hab, inv_smul_smul₀ hα])
  refine ⟨α, β, -1, hα, hβ, by norm_num, ?_⟩
  rw [neg_one_smul, hab, add_neg_cancel]

/-- Shared weighted-line rank bound over `ℂ`: given a finite pairwise-non-collinear configuration
`F ⊆ ℂ^d`, a family `ActiveLines` of `≥ 3`-point lines covering every point of `F`, and a
degree-dependent positive weight function `w : ℕ → Line → Point → ℝ`, constructs a `3`-sparse
dependency matrix with pair codegree `≤ 2` and applies
`card_sub_rank_le_four_mul_sum_sq_of_three_sparse`. -/
theorem finrank_le_of_weighted_lines {d : ℕ}
    {F : Finset (Fin d → ℂ)}
    (hF0 : ∀ u ∈ F, u ≠ 0)
    (hF_indep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ c : ℂ, u ≠ c • v)
    (ActiveLines : Finset (Submodule ℂ (Fin d → ℂ)))
    (pts : Submodule ℂ (Fin d → ℂ) → Finset (Fin d → ℂ))
    (hpts : ∀ L ∈ ActiveLines, ∀ u, u ∈ pts L ↔ u ∈ F ∧ u ∈ L)
    (linesOf : (Fin d → ℂ) → Finset (Submodule ℂ (Fin d → ℂ)))
    (hlinesOf : ∀ u ∈ F, ∀ L, L ∈ linesOf u ↔ L ∈ ActiveLines ∧ u ∈ L)
    (hLines : ∀ L ∈ ActiveLines,
      (∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ L = Submodule.span ℂ ({a, b} : Set (Fin d → ℂ))) ∧
      3 ≤ (pts L).card)
    (w : ℕ → Submodule ℂ (Fin d → ℂ) → (Fin d → ℂ) → ℝ)
    (hw_pos : ∀ k, 0 < k → ∀ L ∈ ActiveLines, ∀ u ∈ F, u ∈ L → 0 < w k L u)
    (hcov : ∀ u ∈ F, ∃ L ∈ ActiveLines, u ∈ L) :
    ∃ (deg : Submodule ℂ (Fin d → ℂ) → (Fin d → ℂ) → ℕ),
      (∀ L ∈ ActiveLines, ∀ u ∈ F, u ∈ L →
        (pts L).card - 1 ≤ 2 * deg L u ∧
        (pts L).card ≤ 3 * deg L u) ∧
      (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ) ≤
        4 * ∑ u ∈ F,
          (∑ L ∈ linesOf u, w (deg L u) L u)⁻¹ ^ 2 *
          ∑ L ∈ linesOf u, (w (deg L u) L u) ^ 2 / (deg L u : ℝ) := by
  classical
  have hpts_eq : ∀ L ∈ ActiveLines, pts L = F.filter (· ∈ L) := fun L hL ↦ by
    ext u
    simp only [hpts L hL u, Finset.mem_filter]
  have hlinesOf_eq : ∀ u ∈ F, linesOf u = ActiveLines.filter (fun L ↦ u ∈ L) := fun u hu ↦ by
    ext L
    simp only [hlinesOf u hu L, Finset.mem_filter]
  have hLines' : ∀ L ∈ ActiveLines,
      (∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ L = Submodule.span ℂ ({a, b} : Set (Fin d → ℂ))) ∧
      3 ≤ (F.filter (· ∈ L)).card := fun L hL ↦ by
    simpa only [hpts_eq L hL] using hLines L hL
  -- Step 1: choose a low-codegree triple system on each active line `L`.
  have hpack : ∀ L : ActiveLines,
      ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset {u : Fin d → ℂ // u ∈ F.filter (· ∈ L.val)}),
        (∀ r, (T r).card = 3) ∧
        (∀ x y, x ≠ y → Nat.card {r : ι // x ∈ T r ∧ y ∈ T r} ≤ 2) ∧
        (∀ x, (F.filter (· ∈ L.val)).card - 1 ≤ 2 * Nat.card {r : ι // x ∈ T r}) ∧
        (∀ x, (F.filter (· ∈ L.val)).card ≤ 3 * Nat.card {r : ι // x ∈ T r}) := fun L ↦ by
    have hcard3 : 3 ≤ Fintype.card {u : Fin d → ℂ // u ∈ F.filter (· ∈ L.val)} := by
      rw [Fintype.card_coe]
      exact (hLines' L.val L.property).2
    simpa [Fintype.card_coe] using exists_lineTriples_of_three_le hcard3
  choose ιL hfinL TL hTL_card hTL_codeg hTL_deg2 hTL_deg3 using hpack
  have : ∀ L : ActiveLines, Fintype (ιL L) := hfinL
  let deg : Submodule ℂ (Fin d → ℂ) → (Fin d → ℂ) → ℕ := fun L u ↦
    if h : ∃ (hL : L ∈ ActiveLines), u ∈ F.filter (· ∈ L) then
      Nat.card {r : ιL ⟨L, h.1⟩ // ⟨u, h.2⟩ ∈ TL ⟨L, h.1⟩ r}
    else 0
  have hdeg_eq : ∀ (L : ActiveLines) (u : Fin d → ℂ) (hu : u ∈ F.filter (· ∈ L.val)),
      deg L.val u = Nat.card {r : ιL L // ⟨u, hu⟩ ∈ TL L r} := fun L u hu ↦ by
    dsimp only [deg]
    split_ifs with h
    · rfl
    · exact absurd ⟨L.property, hu⟩ h
  have hdeg_bounds : ∀ L ∈ ActiveLines, ∀ u ∈ F, u ∈ L →
      (F.filter (· ∈ L)).card - 1 ≤ 2 * deg L u ∧
      (F.filter (· ∈ L)).card ≤ 3 * deg L u := fun L hL u huF huL ↦ by
    have hu : u ∈ F.filter (· ∈ L) := Finset.mem_filter.mpr ⟨huF, huL⟩
    rw [hdeg_eq ⟨L, hL⟩ u hu]
    exact ⟨hTL_deg2 ⟨L, hL⟩ ⟨u, hu⟩, hTL_deg3 ⟨L, hL⟩ ⟨u, hu⟩⟩
  have hdeg_pos : ∀ L ∈ ActiveLines, ∀ u ∈ F, u ∈ L → 0 < deg L u := fun L hL u huF huL ↦ by
    have h3 := (hLines' L hL).2
    have hb := (hdeg_bounds L hL u huF huL).2
    omega
  -- Step 2: for each row `p = ⟨L, r⟩`, pick a 3-sparse linear relation supported on `TL L r`.
  let Row := (L : ActiveLines) × ιL L
  have hrow_rel : ∀ p : Row, ∃ f : {u : Fin d → ℂ // u ∈ F} → ℂ,
      (∀ u : {u : Fin d → ℂ // u ∈ F}, f u ≠ 0 ↔
        ∃ huL : u.val ∈ F.filter (· ∈ p.1.val), ⟨u.val, huL⟩ ∈ TL p.1 p.2) ∧
      ∑ u : {u : Fin d → ℂ // u ∈ F}, f u • u.val = 0 := fun ⟨L, r⟩ ↦ by
    obtain ⟨x, y, z, hxy, hxz, hyz, hT_eq⟩ := Finset.card_eq_three.mp (hTL_card L r)
    obtain ⟨a, haF, b, hbF, hab, hL_eq⟩ := (hLines' L.val L.property).1
    have hxF : x.val ∈ F := (Finset.mem_filter.mp x.property).1
    have hyF : y.val ∈ F := (Finset.mem_filter.mp y.property).1
    have hzF : z.val ∈ F := (Finset.mem_filter.mp z.property).1
    have hxL : x.val ∈ L.val := (Finset.mem_filter.mp x.property).2
    have hyL : y.val ∈ L.val := (Finset.mem_filter.mp y.property).2
    have hzL : z.val ∈ L.val := (Finset.mem_filter.mp z.property).2
    have hxy_val : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    have hxz_val : x.val ≠ z.val := fun h ↦ hxz (Subtype.ext h)
    have hyz_val : y.val ≠ z.val := fun h ↦ hyz (Subtype.ext h)
    obtain ⟨α, β, γ, hα, hβ, hγ, hlin⟩ := exists_triple_relation hL_eq
      (hF0 y.val hyF) (hF0 z.val hzF)
      (hF_indep x.val hxF y.val hyF hxy_val)
      (hF_indep x.val hxF z.val hzF hxz_val)
      (hF_indep y.val hyF z.val hzF hyz_val) hxL hyL hzL
    let f : {u : Fin d → ℂ // u ∈ F} → ℂ := fun u ↦
      if u.val = x.val then α else if u.val = y.val then β else if u.val = z.val then γ else 0
    refine ⟨f, ?_, ?_⟩
    · intro u
      constructor
      · intro hf0
        dsimp only [f] at hf0
        split_ifs at hf0 with h1 h2 h3
        · refine ⟨h1 ▸ x.property, ?_⟩
          rw [hT_eq]
          have hsub : (⟨u.val, h1 ▸ x.property⟩ : {v // v ∈ F.filter (· ∈ L.val)}) = x :=
              Subtype.ext h1
          simp [hsub]
        · refine ⟨h2 ▸ y.property, ?_⟩
          rw [hT_eq]
          have hsub : (⟨u.val, h2 ▸ y.property⟩ : {v // v ∈ F.filter (· ∈ L.val)}) = y :=
              Subtype.ext h2
          simp [hsub]
        · refine ⟨h3 ▸ z.property, ?_⟩
          rw [hT_eq]
          have hsub : (⟨u.val, h3 ▸ z.property⟩ : {v // v ∈ F.filter (· ∈ L.val)}) = z :=
              Subtype.ext h3
          simp [hsub]
        · exact absurd rfl hf0
      · rintro ⟨huL, hmem⟩
        rw [hT_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
        dsimp only [f]
        rcases hmem with h1 | h2 | h3
        · have h1' : u.val = x.val := congr_arg Subtype.val h1
          simp [h1', hα]
        · have h2' : u.val = y.val := congr_arg Subtype.val h2
          simp [h2', hxy_val.symm, hβ]
        · have h3' : u.val = z.val := congr_arg Subtype.val h3
          simp [h3', hxz_val.symm, hyz_val.symm, hγ]
    · let ux : {u : Fin d → ℂ // u ∈ F} := ⟨x.val, hxF⟩
      let uy : {u : Fin d → ℂ // u ∈ F} := ⟨y.val, hyF⟩
      let uz : {u : Fin d → ℂ // u ∈ F} := ⟨z.val, hzF⟩
      have hsub : ∑ u : {u : Fin d → ℂ // u ∈ F}, f u • u.val =
          ∑ u ∈ ({ux, uy, uz} : Finset {u : Fin d → ℂ // u ∈ F}), f u • u.val := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        have h1 : u.val ≠ x.val := fun h ↦ hu.1 (Subtype.ext h)
        have h2 : u.val ≠ y.val := fun h ↦ hu.2.1 (Subtype.ext h)
        have h3 : u.val ≠ z.val := fun h ↦ hu.2.2 (Subtype.ext h)
        simp [f, h1, h2, h3]
      rw [hsub,
        Finset.sum_insert (by simp [ux, uy, uz, hxy_val, hxz_val]),
        Finset.sum_insert (by simp [uy, uz, hyz_val]),
        Finset.sum_singleton]
      simp only [f, ux, uy, uz, ↓reduceIte, hxy_val.symm, hxz_val.symm, hyz_val.symm]
      rw [← add_assoc]
      exact hlin
  choose A_fn hA_supp hA_sum using hrow_rel
  let A : Matrix Row {u : Fin d → ℂ // u ∈ F} ℂ := Matrix.of A_fn
  -- Step 3: construct the column-stochastic scaling matrix `Q`.
  let S : (Fin d → ℂ) → ℝ := fun u ↦
    ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), w (deg L u) L u
  have hS_pos : ∀ u ∈ F, 0 < S u := fun u huF ↦ by
    obtain ⟨L₀, hL₀, huL₀⟩ := hcov u huF
    refine Finset.sum_pos (fun L hL ↦ ?_) ⟨L₀, Finset.mem_filter.mpr ⟨hL₀, huL₀⟩⟩
    obtain ⟨hLA, huL⟩ := Finset.mem_filter.mp hL
    exact hw_pos (deg L u) (hdeg_pos L hLA u huF huL) L hLA u huF huL
  let Q : Matrix Row {u : Fin d → ℂ // u ∈ F} ℝ := Matrix.of fun p u ↦
    if A p u ≠ 0 then
      w (deg p.1.val u.val) p.1.val u.val / (S u.val * (deg p.1.val u.val : ℝ))
    else 0
  have hQ_nonneg : ∀ p u, 0 ≤ Q p u := fun p u ↦ by
    dsimp only [Q, Matrix.of_apply]
    split_ifs with h
    · obtain ⟨huL, _⟩ := (hA_supp p u).mp h
      have huL' : u.val ∈ p.1.val := (Finset.mem_filter.mp huL).2
      have hdp := hdeg_pos p.1.val p.1.property u.val u.property huL'
      have hwp := hw_pos (deg p.1.val u.val) hdp p.1.val p.1.property u.val u.property huL'
      exact div_nonneg hwp.le (mul_nonneg (hS_pos u.val u.property).le (Nat.cast_nonneg _))
    · exact le_rfl
  have hQ_supp : ∀ p u, Q p u = 0 ↔ A p u = 0 := fun p u ↦ by
    dsimp only [Q, Matrix.of_apply]
    split_ifs with h
    · obtain ⟨huL, _⟩ := (hA_supp p u).mp h
      have huL' : u.val ∈ p.1.val := (Finset.mem_filter.mp huL).2
      have hdp := hdeg_pos p.1.val p.1.property u.val u.property huL'
      have hwp := hw_pos (deg p.1.val u.val) hdp p.1.val p.1.property u.val u.property huL'
      have hpos : 0 < w (deg p.1.val u.val) p.1.val u.val / (S u.val * (deg p.1.val u.val : ℝ)) :=
        div_pos hwp (mul_pos (hS_pos u.val u.property) (by exact_mod_cast hdp))
      exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun h0 ↦ absurd h0 h⟩
    · exact ⟨fun _ ↦ not_not.mp h, fun _ ↦ rfl⟩
  have hQ_col_fiber : ∀ (u : {u : Fin d → ℂ // u ∈ F}) (L : ActiveLines),
      (∑ r : ιL L, Q ⟨L, r⟩ u) =
        if u.val ∈ L.val then w (deg L.val u.val) L.val u.val / S u.val else 0 := fun u L ↦ by
    split_ifs with huL
    · have huF : u.val ∈ F.filter (· ∈ L.val) := Finset.mem_filter.mpr ⟨u.property, huL⟩
      let C : Finset (ιL L) := Finset.univ.filter fun r ↦ ⟨u.val, huF⟩ ∈ TL L r
      have hCcard : C.card = deg L.val u.val := by
        rw [hdeg_eq L u.val huF, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsum : ∑ r : ιL L, Q ⟨L, r⟩ u =
          ∑ _r ∈ C, w (deg L.val u.val) L.val u.val / (S u.val * (deg L.val u.val : ℝ)) := by
        have h0 : ∑ r : ιL L, Q ⟨L, r⟩ u = ∑ r ∈ C, Q ⟨L, r⟩ u := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          apply (hQ_supp ⟨L, r⟩ u).mpr
          by_contra hne
          obtain ⟨_, hmem⟩ := (hA_supp ⟨L, r⟩ u).mp hne
          exact hr hmem
        rw [h0]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hne : A ⟨L, r⟩ u ≠ 0 := (hA_supp ⟨L, r⟩ u).mpr ⟨huF, hr⟩
        simp [Q, hne]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, hCcard]
      have hd_ne : (deg L.val u.val : ℝ) ≠ 0 := by
        exact_mod_cast (hdeg_pos L.val L.property u.val u.property huL).ne'
      have hS_ne : S u.val ≠ 0 := (hS_pos u.val u.property).ne'
      field_simp
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      apply (hQ_supp ⟨L, r⟩ u).mpr
      by_contra hne
      obtain ⟨hmem, _⟩ := (hA_supp ⟨L, r⟩ u).mp hne
      exact huL (Finset.mem_filter.mp hmem).2
  have hQ_col : ∀ u : {u : Fin d → ℂ // u ∈ F}, ∑ p : Row, Q p u = 1 := fun u ↦ by
    have hsig : ∑ p : Row, Q p u = ∑ L : ActiveLines, ∑ r : ιL L, Q ⟨L, r⟩ u :=
      Fintype.sum_sigma (fun p : Row ↦ Q p u)
    rw [hsig]
    have h1 : (∑ L : ActiveLines, ∑ r : ιL L, Q ⟨L, r⟩ u) =
        ∑ L ∈ ActiveLines.filter (fun L ↦ u.val ∈ L), w (deg L u.val) L u.val / S u.val := by
      simp_rw [hQ_col_fiber u]
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := ActiveLines)
        (f := fun L ↦ if u.val ∈ L then w (deg L u.val) L u.val / S u.val else 0),
        ← Finset.sum_filter]
    rw [h1, ← Finset.sum_div]
    exact div_self (hS_pos u.val u.property).ne'
  -- Step 4: verify row sparsity ≤ 3 and column-pair codegree ≤ 2.
  have hrow3 : ∀ p : Row, Nat.card {u : {u : Fin d → ℂ // u ∈ F} // A p u ≠ 0} ≤ 3 :=
    fun ⟨L, r⟩ ↦ by
      let f : {u : {u : Fin d → ℂ // u ∈ F} // A ⟨L, r⟩ u ≠ 0} →
          {x : {x : Fin d → ℂ // x ∈ F.filter (· ∈ L.val)} // x ∈ TL L r} :=
        fun u ↦ ⟨⟨u.val.val, ((hA_supp ⟨L, r⟩ u.val).mp u.property).1⟩,
            ((hA_supp ⟨L, r⟩ u.val).mp u.property).2⟩
      have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
        have hval : u₁.val.val = u₂.val.val := congr_arg (fun z ↦ z.val.val) h
        exact Subtype.ext (Subtype.ext hval)
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card {u : {u : Fin d → ℂ // u ∈ F} // A ⟨L, r⟩ u ≠ 0}
          ≤ Fintype.card {x : {x : Fin d → ℂ // x ∈ F.filter (· ∈ L.val)} // x ∈ TL L r} :=
            Fintype.card_le_of_injective f hf_inj
        _ = (TL L r).card := Fintype.card_coe _
        _ = 3 := hTL_card L r
  have hcodeg2 : ∀ u₁ u₂ : {u : Fin d → ℂ // u ∈ F}, u₁ ≠ u₂ →
      Nat.card {p : Row // A p u₁ ≠ 0 ∧ A p u₂ ≠ 0} ≤ 2 := fun u₁ u₂ hne ↦ by
    have hval_ne : u₁.val ≠ u₂.val := fun h ↦ hne (Subtype.ext h)
    by_cases hL_ex : ∃ L : ActiveLines, u₁.val ∈ L.val ∧ u₂.val ∈ L.val
    · obtain ⟨L₀, hu₁L₀, hu₂L₀⟩ := hL_ex
      have hL_uniq : ∀ L : ActiveLines, u₁.val ∈ L.val → u₂.val ∈ L.val → L = L₀ := fun L h1 h2 ↦ by
        obtain ⟨a, haF, b, hbF, _, hL_eq⟩ := (hLines' L.val L.property).1
        obtain ⟨a₀, ha₀F, b₀, hb₀F, _, hL₀_eq⟩ := (hLines' L₀.val L₀.property).1
        apply Subtype.ext
        rw [line_eq_span_pair_of_mem hL_eq (hF0 u₂.val u₂.property)
              (hF_indep u₁.val u₁.property u₂.val u₂.property hval_ne) h1 h2,
            line_eq_span_pair_of_mem hL₀_eq (hF0 u₂.val u₂.property)
              (hF_indep u₁.val u₁.property u₂.val u₂.property hval_ne) hu₁L₀ hu₂L₀]
      have hu₁F : u₁.val ∈ F.filter (· ∈ L₀.val) := Finset.mem_filter.mpr ⟨u₁.property, hu₁L₀⟩
      have hu₂F : u₂.val ∈ F.filter (· ∈ L₀.val) := Finset.mem_filter.mpr ⟨u₂.property, hu₂L₀⟩
      have hsub_ne : (⟨u₁.val, hu₁F⟩ : {x // x ∈ F.filter (· ∈ L₀.val)}) ≠ ⟨u₂.val, hu₂F⟩ :=
        fun h ↦ hval_ne (congr_arg (fun z : {x // x ∈ F.filter (· ∈ L₀.val)} ↦ z.val) h)
      have hp_eq_L₀ : ∀ p : {p : Row // A p u₁ ≠ 0 ∧ A p u₂ ≠ 0}, p.val.1 = L₀ := fun p ↦
        hL_uniq p.val.1
          (Finset.mem_filter.mp ((hA_supp p.val u₁).mp p.property.1).1).2
          (Finset.mem_filter.mp ((hA_supp p.val u₂).mp p.property.2).1).2
      let g : {p : Row // A p u₁ ≠ 0 ∧ A p u₂ ≠ 0} →
          {r : ιL L₀ // ⟨u₁.val, hu₁F⟩ ∈ TL L₀ r ∧ ⟨u₂.val, hu₂F⟩ ∈ TL L₀ r} := fun p ↦
        ⟨hp_eq_L₀ p ▸ p.val.2,
          by
            have h1 := ((hA_supp p.val u₁).mp p.property.1).2
            have hL := hp_eq_L₀ p
            cases hL
            exact h1,
          by
            have h2 := ((hA_supp p.val u₂).mp p.property.2).2
            have hL := hp_eq_L₀ p
            cases hL
            exact h2⟩
      have hg_inj : Function.Injective g := by
        rintro ⟨⟨L₁, r₁⟩, hp₁⟩ ⟨⟨L₂, r₂⟩, hp₂⟩ hgeq
        have hL₁ : L₁ = L₀ := hp_eq_L₀ ⟨⟨L₁, r₁⟩, hp₁⟩
        have hL₂ : L₂ = L₀ := hp_eq_L₀ ⟨⟨L₂, r₂⟩, hp₂⟩
        subst hL₁; subst hL₂
        have hr : r₁ = r₂ := by
          have h := congr_arg Subtype.val hgeq
          simpa [g] using h
        subst hr
        rfl
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card {p : Row // A p u₁ ≠ 0 ∧ A p u₂ ≠ 0}
          ≤ Fintype.card {r : ιL L₀ // ⟨u₁.val, hu₁F⟩ ∈ TL L₀ r ∧ ⟨u₂.val, hu₂F⟩ ∈ TL L₀ r} :=
            Fintype.card_le_of_injective g hg_inj
        _ = Nat.card {r : ιL L₀ // ⟨u₁.val, hu₁F⟩ ∈ TL L₀ r ∧ ⟨u₂.val, hu₂F⟩ ∈ TL L₀ r} :=
            (Nat.card_eq_fintype_card).symm
        _ ≤ 2 := hTL_codeg L₀ ⟨u₁.val, hu₁F⟩ ⟨u₂.val, hu₂F⟩ hsub_ne
    · have : IsEmpty {p : Row // A p u₁ ≠ 0 ∧ A p u₂ ≠ 0} := ⟨fun p ↦ by
        obtain ⟨h1, _⟩ := (hA_supp p.val u₁).mp p.property.1
        obtain ⟨h2, _⟩ := (hA_supp p.val u₂).mp p.property.2
        exact hL_ex ⟨p.val.1, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      exact Nat.zero_le 2
  -- Step 5: link `finrank (span F)` to `card F - A.rank` via `A * V = 0`.
  let V : Matrix {u : Fin d → ℂ // u ∈ F} (Fin d) ℂ := Matrix.of fun u j ↦ u.val j
  have hAV : A * V = 0 := by
    ext p j
    simp only [Matrix.mul_apply, Matrix.zero_apply, A, V, Matrix.of_apply]
    have h := congr_fun (hA_sum p) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hV_rank : V.rank = Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) := by
    rw [← Matrix.finrank_span_range_row]
    have hrng : Set.range V.row = (F : Set (Fin d → ℂ)) := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact u.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrng]
  have hrank_sum : A.rank + V.rank ≤ Fintype.card {u : Fin d → ℂ // u ∈ F} :=
    Matrix.rank_add_rank_le_card_of_mul_eq_zero hAV
  have hfinrank_le : (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ) ≤
      (Fintype.card {u : Fin d → ℂ // u ∈ F} : ℝ) - (A.rank : ℝ) := by
    rw [← hV_rank]
    have : (A.rank : ℝ) + (V.rank : ℝ) ≤ (Fintype.card {u : Fin d → ℂ // u ∈ F} : ℝ) := by
      exact_mod_cast hrank_sum
    linarith
  -- Step 6: apply `card_sub_rank_le_four_mul_sum_sq_of_three_sparse` and compute `∑ Q^2`.
  have hdesign := card_sub_rank_le_four_mul_sum_sq_of_three_sparse A Q hQ_nonneg hQ_supp hQ_col
    hrow3 hcodeg2
  have hQ_sq_col : ∀ u : {u : Fin d → ℂ // u ∈ F},
      ∑ p : Row, Q p u ^ 2 =
        (S u.val)⁻¹ ^ 2 * ∑ L ∈ ActiveLines.filter (fun L ↦ u.val ∈ L),
          (w (deg L u.val) L u.val) ^ 2 / (deg L u.val : ℝ) := fun u ↦ by
    have hsig : ∑ p : Row, Q p u ^ 2 = ∑ L : ActiveLines, ∑ r : ιL L, Q ⟨L, r⟩ u ^ 2 :=
      Fintype.sum_sigma (fun p : Row ↦ Q p u ^ 2)
    rw [hsig]
    have hfib : ∀ L : ActiveLines, ∑ r : ιL L, Q ⟨L, r⟩ u ^ 2 =
        if u.val ∈ L.val then (S u.val)⁻¹ ^ 2 * ((w (deg L.val u.val) L.val u.val) ^ 2 /
            (deg L.val u.val : ℝ))
        else 0 := fun L ↦ by
      split_ifs with huL
      · have huF : u.val ∈ F.filter (· ∈ L.val) := Finset.mem_filter.mpr ⟨u.property, huL⟩
        let C : Finset (ιL L) := Finset.univ.filter fun r ↦ ⟨u.val, huF⟩ ∈ TL L r
        have hCcard : C.card = deg L.val u.val := by
          rw [hdeg_eq L u.val huF, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hsum : ∑ r : ιL L, Q ⟨L, r⟩ u ^ 2 =
            ∑ _r ∈ C, (w (deg L.val u.val) L.val u.val / (S u.val *
                (deg L.val u.val : ℝ))) ^ 2 := by
          have h0 : ∑ r : ιL L, Q ⟨L, r⟩ u ^ 2 = ∑ r ∈ C, Q ⟨L, r⟩ u ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have h0' : Q ⟨L, r⟩ u = 0 := by
              apply (hQ_supp ⟨L, r⟩ u).mpr
              by_contra hne
              obtain ⟨_, hmem⟩ := (hA_supp ⟨L, r⟩ u).mp hne
              exact hr hmem
            simp [h0']
          rw [h0]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hne : A ⟨L, r⟩ u ≠ 0 := (hA_supp ⟨L, r⟩ u).mpr ⟨huF, hr⟩
          simp [Q, hne]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hCcard]
        have hd_ne : (deg L.val u.val : ℝ) ≠ 0 := by
          exact_mod_cast (hdeg_pos L.val L.property u.val u.property huL).ne'
        have hS_ne : S u.val ≠ 0 := (hS_pos u.val u.property).ne'
        field_simp
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        have h0' : Q ⟨L, r⟩ u = 0 := by
          apply (hQ_supp ⟨L, r⟩ u).mpr
          by_contra hne
          obtain ⟨hmem, _⟩ := (hA_supp ⟨L, r⟩ u).mp hne
          exact huL (Finset.mem_filter.mp hmem).2
        simp [h0']
    simp_rw [hfib]
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := ActiveLines)
      (f := fun L ↦ if u.val ∈ L then
        (S u.val)⁻¹ ^ 2 * ((w (deg L u.val) L u.val) ^ 2 / (deg L u.val : ℝ)) else 0),
      ← Finset.sum_filter, ← Finset.mul_sum]
  refine ⟨deg, fun L hL u huF huL ↦ by simpa only [hpts_eq L hL] using hdeg_bounds L hL u huF huL,
    ?_⟩
  calc (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ)
      ≤ (Fintype.card {u : Fin d → ℂ // u ∈ F} : ℝ) - (A.rank : ℝ) := hfinrank_le
    _ ≤ 4 * ∑ u : {u : Fin d → ℂ // u ∈ F}, ∑ p : Row, Q p u ^ 2 := hdesign
    _ = 4 * ∑ u ∈ F, (S u)⁻¹ ^ 2 *
          ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
            (w (deg L u) L u) ^ 2 / (deg L u : ℝ) := by
        congr 1
        simp_rw [hQ_sq_col]
        rw [Finset.univ_eq_attach, Finset.sum_attach (s := F)
          (f := fun u ↦ (S u)⁻¹ ^ 2 *
            ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
              (w (deg L u) L u) ^ 2 / (deg L u : ℝ))]
    _ = 4 * ∑ u ∈ F, (∑ L ∈ linesOf u, w (deg L u) L u)⁻¹ ^ 2 *
          ∑ L ∈ linesOf u, (w (deg L u) L u) ^ 2 / (deg L u : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [S, hlinesOf_eq u hu]

end LineGeometry

section LinearSGRank

private lemma dsw_linear_sg_complex {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {F : Finset (Fin d → ℂ)} (hF : IsDeltaLinearSGConfig ℂ δ F) :
    (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ) ≤ 13 / δ := by
  classical
  by_cases hsmall : F.card ≤ 13
  · have hle : Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) ≤ F.card := by
      simpa using finrank_span_le_card (R := ℂ) (F : Set (Fin d → ℂ))
    have h13 : (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ) ≤ 13 := by
      exact_mod_cast hle.trans hsmall
    have hdiv : (13 : ℝ) ≤ 13 / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
    exact h13.trans hdiv
  · have hn14 : 14 ≤ F.card := by omega
    have hn14_r : (14 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hn14
    let allPairs : Finset ((Fin d → ℂ) × (Fin d → ℂ)) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
    let ActiveLines : Finset (Submodule ℂ (Fin d → ℂ)) :=
      (allPairs.image fun p ↦ Submodule.span ℂ ({p.1, p.2} : Set (Fin d → ℂ))).filter
        fun L ↦ 3 ≤ (F.filter (· ∈ L)).card
    have hLines : ∀ L ∈ ActiveLines,
        (∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ L = Submodule.span ℂ ({a, b} : Set (Fin d → ℂ))) ∧
        3 ≤ (F.filter (· ∈ L)).card := fun L hL ↦ by
      obtain ⟨himg, h3⟩ := Finset.mem_filter.mp hL
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp himg
      obtain ⟨hab_prod, hab_ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_prod
      exact ⟨⟨a, ha, b, hb, hab_ne, rfl⟩, h3⟩
    have hsum_deg_ge : ∀ u ∈ F,
        δ * ((F.card : ℝ) - 1) ≤
          ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), ((F.filter (· ∈ L)).card - 1 : ℝ) :=
      fun u huF ↦ by
        obtain ⟨S, hSF, huS, hScard, hSspan⟩ := hF.exists_subset huF
        have hS_sub : S ⊆ (ActiveLines.filter (fun L ↦ u ∈ L)).biUnion
            fun L ↦ (F.filter (· ∈ L)).erase u := by
          intro v hvS
          have hvF : v ∈ F := hSF hvS
          have hvu : v ≠ u := fun h ↦ huS (h ▸ hvS)
          obtain ⟨w, hwF, hwu, hwv, hw_span⟩ := hSspan v hvS
          let L : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ ({u, v} : Set (Fin d → ℂ))
          have hL_in : L ∈ ActiveLines := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huF, hvF⟩, hvu.symm⟩, rfl⟩, ?_⟩
            have hsub3 : ({u, v, w} : Finset (Fin d → ℂ)) ⊆ F.filter (· ∈ L) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              refine Finset.mem_filter.mpr ?_
              rcases hz with hzu | hzv | hzw
              · rw [hzu]; exact ⟨huF, Submodule.subset_span (Set.mem_insert u {v})⟩
              · rw [hzv]; exact ⟨hvF, Submodule.subset_span (Set.mem_insert_of_mem u rfl)⟩
              · rw [hzw]; exact ⟨hwF, hw_span⟩
            have h3 : ({u, v, w} : Finset (Fin d → ℂ)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hwu.symm]),
                Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
            exact h3 ▸ Finset.card_le_card hsub3
          exact Finset.mem_biUnion.mpr ⟨L,
            Finset.mem_filter.mpr ⟨hL_in, Submodule.subset_span (Set.mem_insert u {v})⟩,
            Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr
              ⟨hvF, Submodule.subset_span (Set.mem_insert_of_mem u rfl)⟩⟩⟩
        have hle_nat : S.card ≤ ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
            ((F.filter (· ∈ L)).card - 1) := by
          calc S.card
              ≤ ((ActiveLines.filter (fun L ↦ u ∈ L)).biUnion
                  fun L ↦ (F.filter (· ∈ L)).erase u).card := Finset.card_le_card hS_sub
            _ ≤ ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
                  ((F.filter (· ∈ L)).erase u).card := Finset.card_biUnion_le
            _ = ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), ((F.filter (· ∈ L)).card - 1) := by
                  refine Finset.sum_congr rfl fun L hL ↦ ?_
                  have huL : u ∈ F.filter (· ∈ L) :=
                    Finset.mem_filter.mpr ⟨huF, (Finset.mem_filter.mp hL).2⟩
                  exact Finset.card_erase_of_mem huL
        have hle_real : (S.card : ℝ) ≤
            ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), ((F.filter (· ∈ L)).card - 1 : ℝ) := by
          have hcast : ((∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
              ((F.filter (· ∈ L)).card - 1) : ℕ) : ℝ) =
              ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), ((F.filter (· ∈ L)).card - 1 : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            have h3 := (hLines L (Finset.mem_filter.mp hL).1).2
            have h1 : 1 ≤ (F.filter (· ∈ L)).card := by omega
            simpa using (Nat.cast_sub h1 : (((F.filter (· ∈ L)).card - 1 : ℕ) : ℝ) = _)
          rw [← hcast]
          exact_mod_cast hle_nat
        exact hScard.trans hle_real
    have hcov : ∀ u ∈ F, ∃ L ∈ ActiveLines, u ∈ L := fun u huF ↦ by
      have hpos : (0 : ℝ) < δ * ((F.card : ℝ) - 1) := mul_pos hδ0 (by linarith)
      have hsum_pos := lt_of_lt_of_le hpos (hsum_deg_ge u huF)
      by_contra hall
      push Not at hall
      have hemp : ActiveLines.filter (fun L ↦ u ∈ L) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact hall
      rw [hemp, Finset.sum_empty] at hsum_pos
      exact lt_irrefl 0 hsum_pos
    obtain ⟨deg, hdeg_b, hfin_le⟩ := finrank_le_of_weighted_lines
      (fun u hu ↦ hF.ne_zero hu) (fun u hu v hv huv ↦ hF.ne_smul hu hv huv) ActiveLines
      (fun L ↦ F.filter (· ∈ L)) (fun _ _ _ ↦ Finset.mem_filter)
      (fun u ↦ ActiveLines.filter (fun L ↦ u ∈ L)) (fun _ _ _ ↦ Finset.mem_filter) hLines
      (fun k _ _ ↦ (k : ℝ)) (fun k hk _ _ _ _ _ ↦ by exact_mod_cast hk) hcov
    have hterm_le : ∀ u ∈ F,
        (∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), (deg L u : ℝ))⁻¹ ^ 2 *
        ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), ((deg L u : ℝ) ^ 2 / (deg L u : ℝ)) ≤
          2 / (δ * ((F.card : ℝ) - 1)) := fun u huF ↦ by
      set Du : ℝ := ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), (deg L u : ℝ)
      have hDu_ge : δ * ((F.card : ℝ) - 1) / 2 ≤ Du := by
        have h2Du : ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
            ((F.filter (· ∈ L)).card - 1 : ℝ) ≤ 2 * Du := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun L hL ↦ ?_
          obtain ⟨hLA, huL⟩ := Finset.mem_filter.mp hL
          have hb := (hdeg_b L hLA u huF huL).1
          have h3 := (hLines L hLA).2
          have h1 : 1 ≤ (F.filter (· ∈ L)).card := by omega
          have hb_r : (((F.filter (· ∈ L)).card - 1 : ℕ) : ℝ) ≤ 2 * (deg L u : ℝ) := by
            exact_mod_cast hb
          rwa [Nat.cast_sub h1, Nat.cast_one] at hb_r
        linarith [hsum_deg_ge u huF]
      have hden_pos : 0 < δ * ((F.card : ℝ) - 1) := mul_pos hδ0 (by linarith)
      have hDu_pos : 0 < Du := lt_of_lt_of_le (by linarith) hDu_ge
      have hsq_eq : ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
          ((deg L u : ℝ) ^ 2 / (deg L u : ℝ)) = Du := by
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        obtain ⟨hLA, huL⟩ := Finset.mem_filter.mp hL
        have h3 := (hLines L hLA).2
        have hdp := (hdeg_b L hLA u huF huL).2
        have hd_ne : (deg L u : ℝ) ≠ 0 := by exact_mod_cast (show 0 < deg L u by omega).ne'
        field_simp
      rw [hsq_eq]
      have hsimp : Du⁻¹ ^ 2 * Du = Du⁻¹ := by
        have hne := hDu_pos.ne'
        field_simp
      rw [hsimp]
      have hinv : Du⁻¹ ≤ (δ * ((F.card : ℝ) - 1) / 2)⁻¹ :=
        inv_anti₀ (by linarith) hDu_ge
      simpa [inv_div] using hinv
    have hsum_le : (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ) ≤
        8 * (F.card : ℝ) / (δ * ((F.card : ℝ) - 1)) := by
      calc (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin d → ℂ))) : ℝ)
          ≤ 4 * ∑ u ∈ F, (∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L), (deg L u : ℝ))⁻¹ ^ 2 *
              ∑ L ∈ ActiveLines.filter (fun L ↦ u ∈ L),
                ((deg L u : ℝ) ^ 2 / (deg L u : ℝ)) := hfin_le
        _ ≤ 4 * ∑ _u ∈ F, (2 / (δ * ((F.card : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ hterm_le u hu) (by norm_num)
        _ = 8 * (F.card : ℝ) / (δ * ((F.card : ℝ) - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    have hden_pos : 0 < δ * ((F.card : ℝ) - 1) := mul_pos hδ0 (by linarith)
    have hfinal : 8 * (F.card : ℝ) / (δ * ((F.card : ℝ) - 1)) ≤ 13 / δ := by
      rw [div_le_div_iff₀ hden_pos hδ0]
      nlinarith
    exact hsum_le.trans hfinal

/-- **Dvir–Saraf–Wigderson Linear Sylvester–Gallai Rank Bound** (Z. Dvir, S. Saraf, and
A. Wigderson, "Improved rank bounds for design matrices and a new proof of Kelly's theorem",
*Forum of Mathematics, Sigma* 2 (2014), e4, Theorem 1.9, doi:10.1017/fms.2014.4):
every `δ`-linear Sylvester–Gallai configuration `F` (`0 < δ ≤ 1`) in a vector space over a field
`K` of characteristic zero spans a subspace of dimension at most `13 / δ`. -/
theorem dvir_saraf_wigderson_linear_sg_finrank_le
    {K : Type u} [Field K] [CharZero K] {E : Type v} [AddCommGroup E] [Module K E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {F : Finset E}
    (hF : IsDeltaLinearSGConfig K δ F) :
    (Module.finrank K (Submodule.span K (F : Set E)) : ℝ) ≤ 13 / δ := by
  classical
  let V := Submodule.span K (F : Set E)
  have : Module.Finite K V := Module.Finite.span_of_finite K F.finite_toSet
  let d := Module.finrank K V
  let b : Module.Basis (Fin d) K V := Module.finBasis K V
  let coord : E → Fin d → K := fun u i ↦
    if h : u ∈ V then b.repr ⟨u, h⟩ i else 0
  have hcoord_inj : ∀ u ∈ F, ∀ v ∈ F, coord u = coord v → u = v := fun u hu v hv hEq ↦ by
    have huV : u ∈ V := Submodule.subset_span hu
    have hvV : v ∈ V := Submodule.subset_span hv
    have hrepr : b.repr ⟨u, huV⟩ = b.repr ⟨v, hvV⟩ := by
      ext i
      have hi := congr_fun hEq i
      simpa [coord, huV, hvV] using hi
    exact congr_arg Subtype.val (b.repr.injective hrepr)
  -- Collect coordinates and triple coefficients into a finite subset `S ⊆ K`.
  let S_coord : Finset K := F.biUnion fun u ↦ Finset.univ.image (coord u)
  let S_rel : Finset K := (F ×ˢ (F ×ˢ F)).biUnion fun t ↦
    if h : t.2.2 ∈ Submodule.span K ({t.1, t.2.1} : Set E) then
      let ab := Submodule.mem_span_pair.mp h
      {ab.choose, ab.choose_spec.choose}
    else ∅
  obtain ⟨L, hSL, ⟨φ⟩⟩ := exists_subfield_ringHom_complex (S_coord ∪ S_rel)
  have hcoord_mem : ∀ u ∈ F, ∀ i : Fin d, coord u i ∈ L := fun u hu i ↦
    hSL (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)))
  let lift : E → (Fin d → ℂ) := fun u i ↦
    if h : coord u i ∈ L then φ ⟨coord u i, h⟩ else 0
  have hlift_eq : ∀ u (hu : u ∈ F), ∀ i : Fin d, lift u i = φ ⟨coord u i, hcoord_mem u hu i⟩ :=
    fun u hu i ↦ by simp [lift, hcoord_mem u hu i]
  have hlift_ne_zero : ∀ u ∈ F, lift u ≠ 0 := fun u hu h0 ↦ by
    have huV : u ∈ V := Submodule.subset_span hu
    apply hF.ne_zero hu
    have hrepr : b.repr ⟨u, huV⟩ = 0 := by
      ext i
      have hi := congr_fun h0 i
      rw [hlift_eq u hu i, Pi.zero_apply] at hi
      have hL0 : (⟨coord u i, hcoord_mem u hu i⟩ : L) = 0 := φ.injective (by simpa using hi)
      have hK0 : coord u i = 0 := congr_arg Subtype.val hL0
      simpa [coord, huV] using hK0
    have hsub : (⟨u, huV⟩ : V) = 0 := b.repr.injective (by simpa using hrepr)
    exact congr_arg Subtype.val hsub
  have hlift_indep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ c : ℂ, lift u ≠ c • lift v :=
    fun u hu v hv huv c hEq ↦ by
      -- Over `K`, `coord u` and `coord v` are linearly independent, so some 2×2 minor is nonzero.
      have hli_K : LinearIndependent K ![coord u, coord v] := by
        have huV : u ∈ V := Submodule.subset_span hu
        have hvV : v ∈ V := Submodule.subset_span hv
        have hli_V : LinearIndependent K ![⟨u, huV⟩, (⟨v, hvV⟩ : V)] := by
          refine linearIndependent_pair_of_ne_smul
            (fun h ↦ hF.ne_zero hv (congr_arg Subtype.val h))
            (fun a ha ↦ hF.ne_smul hu hv huv a (congr_arg Subtype.val ha))
        have hli_f := hli_V.map' (b.repr : V →ₗ[K] (Fin d →₀ K)) (LinearEquiv.ker _)
        have hli_pi := hli_f.map' (Finsupp.linearEquivFunOnFinite K K (Fin d) : (Fin d →₀ K) →ₗ[K]
          (Fin d → K)) (LinearEquiv.ker _)
        convert hli_pi using 1
        ext k i
        fin_cases k <;> simp [coord, huV, hvV]
      -- Find `i, j : Fin d` with `coord u i * coord v j - coord u j * coord v i ≠ 0`.
      have hdet_ex : ∃ i j : Fin d, coord u i * coord v j - coord u j * coord v i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hu_nz : ∃ i₀ : Fin d, coord u i₀ ≠ 0 := by
          by_contra h0
          push Not at h0
          have hfu : lift u = 0 := by
            ext i
            rw [hlift_eq u hu i, Pi.zero_apply]
            have hci : (⟨coord u i, hcoord_mem u hu i⟩ : L) = 0 := Subtype.ext (h0 i)
            rw [hci, map_zero]
          exact hlift_ne_zero u hu hfu
        obtain ⟨i₀, hi₀⟩ := hu_nz
        set c₀ : K := coord v i₀ / coord u i₀
        have hprop : coord v = c₀ • coord u := by
          ext j
          have h0 := hall i₀ j
          simp only [Pi.smul_apply, smul_eq_mul, c₀]
          rw [div_mul_eq_mul_div, eq_div_iff hi₀]
          linear_combination h0
        have hsum_zero : ∑ k : Fin 2, ![-c₀, 1] k • ![coord u, coord v] k = 0 := by
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
          rw [hprop, neg_smul, neg_add_cancel]
        have hdep := Fintype.linearIndependent_iff.mp hli_K ![-c₀, 1] hsum_zero
        exact one_ne_zero (hdep 1)
      obtain ⟨i, j, hdet⟩ := hdet_ex
      have hdet_L : (⟨coord u i, hcoord_mem u hu i⟩ : L) * ⟨coord v j, hcoord_mem v hv j⟩ -
          ⟨coord u j, hcoord_mem u hu j⟩ * ⟨coord v i, hcoord_mem v hv i⟩ ≠ 0 :=
        fun h0 ↦ hdet (congr_arg Subtype.val h0)
      have hdet_C : lift u i * lift v j - lift u j * lift v i ≠ 0 := by
        rw [hlift_eq u hu i, hlift_eq v hv j, hlift_eq u hu j, hlift_eq v hv i,
          ← map_mul, ← map_mul, ← map_sub]
        exact fun h0 ↦ hdet_L (φ.injective (by simpa using h0))
      have hi := congr_fun hEq i
      have hj := congr_fun hEq j
      simp only [Pi.smul_apply, smul_eq_mul] at hi hj
      apply hdet_C
      rw [hi, hj]
      ring
  have hlift_inj : Set.InjOn lift (F : Set E) := fun u hu v hv hEq ↦ by
    by_contra huv
    exact hlift_indep u hu v hv huv 1 (by simpa using hEq)
  let F_C : Finset (Fin d → ℂ) := F.image lift
  have hcard_FC : F_C.card = F.card := Finset.card_image_of_injOn hlift_inj
  have hFC_sg : IsDeltaLinearSGConfig ℂ δ F_C := by
    refine isDeltaLinearSGConfig_iff.mpr ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hx
      exact hlift_ne_zero u huF
    · intro x hx y hy hxy c
      obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hy
      exact hlift_indep u huF v hvF (fun h ↦ hxy (by rw [h])) c
    · intro x hx
      obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨S, hSF, huS, hScard, hSspan⟩ := hF.exists_subset huF
      refine ⟨S.image lift, Finset.image_subset_image hSF, ?_, ?_, ?_⟩
      · intro hmem
        obtain ⟨v, hvS, hv_eq⟩ := Finset.mem_image.mp hmem
        have hvu := hlift_inj (hSF hvS) huF hv_eq
        exact huS (hvu ▸ hvS)
      · rw [hcard_FC, Finset.card_image_of_injOn (hlift_inj.mono (by exact_mod_cast hSF))]
        exact hScard
      · intro y hy
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hy
        have hvF : v ∈ F := hSF hvS
        obtain ⟨w, hwF, hwu, hwv, hw_span⟩ := hSspan v hvS
        refine ⟨lift w, Finset.mem_image_of_mem lift hwF,
          fun h ↦ hwu (hlift_inj hwF huF h), fun h ↦ hwv (hlift_inj hwF hvF h), ?_⟩
        have hmem_pair : w ∈ Submodule.span K ({u, v} : Set E) := hw_span
        let ab := Submodule.mem_span_pair.mp hmem_pair
        let α := ab.choose
        let β := ab.choose_spec.choose
        have hab : α • u + β • v = w := ab.choose_spec.choose_spec
        have hαL : α ∈ L := hSL (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(u, v, w),
            Finset.mem_product.mpr ⟨huF, Finset.mem_product.mpr ⟨hvF, hwF⟩⟩, by
              simp [hmem_pair, α]⟩)))
        have hβL : β ∈ L := hSL (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(u, v, w),
            Finset.mem_product.mpr ⟨huF, Finset.mem_product.mpr ⟨hvF, hwF⟩⟩, by
              simp [hmem_pair, β]⟩)))
        refine Submodule.mem_span_pair.mpr ⟨φ ⟨α, hαL⟩, φ ⟨β, hβL⟩, ?_⟩
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hlift_eq u huF i, hlift_eq v hvF i, hlift_eq w hwF i,
          ← map_mul, ← map_mul, ← map_add]
        congr 1
        apply Subtype.ext
        change α * coord u i + β * coord v i = coord w i
        have huV : u ∈ V := Submodule.subset_span huF
        have hvV : v ∈ V := Submodule.subset_span hvF
        have hwV : w ∈ V := Submodule.subset_span hwF
        have hsub_eq : α • (⟨u, huV⟩ : V) + β • (⟨v, hvV⟩ : V) = ⟨w, hwV⟩ :=
          Subtype.ext hab
        have hrepr := congr_arg (fun z : V ↦ b.repr z i) hsub_eq
        simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at hrepr
        simpa [coord, huV, hvV, hwV] using hrepr
  -- Show `d ≤ finrank ℂ (span ℂ F_C)` using a basis extracted from `F`.
  obtain ⟨s, hsF, hs_span, hs_li⟩ := exists_linearIndependent K (F : Set E)
  have hs_fin : s.Finite := F.finite_toSet.subset hsF
  let B := hs_fin.toFinset
  have hBF : B ⊆ F := fun u hu ↦ hsF (hs_fin.mem_toFinset.mp hu)
  have hBcard : B.card = d := by
    have hBspan : Submodule.span K (B : Set E) = V := by
      simpa [V, B, hs_fin.coe_toFinset] using hs_span
    have hliB : LinearIndependent K (fun x : B ↦ (x : E)) :=
      hs_li.comp (fun x : B ↦ ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩)
        (fun x y h ↦ Subtype.ext (congr_arg (fun z : s ↦ z.val) h))
    have hrng : Set.range (fun x : B ↦ (x : E)) = (B : Set E) := Subtype.range_coe
    rw [← Fintype.card_coe, ← finrank_span_eq_card hliB, hrng, hBspan]
  let eB : Fin d ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
  let M_L : Matrix (Fin d) (Fin d) L :=
    Matrix.of fun r i ↦ ⟨coord (eB r).val i, hcoord_mem (eB r).val (hBF (eB r).property) i⟩
  have hML_det : M_L.det ≠ 0 := by
    intro h0
    have hMK_det : (M_L.map L.subtype).det = 0 := by
      have h := RingHom.map_det L.subtype M_L
      simpa [RingHom.mapMatrix_apply, h0] using h.symm
    have hli_row : LinearIndependent K (M_L.map L.subtype).row := by
      have hli_V : LinearIndependent K (fun r : Fin d ↦ (⟨(eB r).val,
          Submodule.subset_span (hBF (eB r).property)⟩ : V)) := by
        have hli_e : LinearIndependent K (fun r : Fin d ↦ (eB r).val) :=
          hs_li.comp (fun r : Fin d ↦ ⟨(eB r).val, hs_fin.mem_toFinset.mp (eB r).property⟩)
            (fun r₁ r₂ h ↦ eB.injective (Subtype.ext (congr_arg (fun z : s ↦ z.val) h)))
        exact hli_e.of_comp V.subtype
      have h1 := hli_V.map' (b.repr : V →ₗ[K] (Fin d →₀ K)) (LinearEquiv.ker _)
      have h2 := h1.map' (Finsupp.linearEquivFunOnFinite K K (Fin d) : (Fin d →₀ K) →ₗ[K]
        (Fin d → K)) (LinearEquiv.ker _)
      convert h2 using 1
      ext r i
      have hmem : (eB r).val ∈ V := Submodule.subset_span (hBF (eB r).property)
      simp [M_L, coord, hmem]
    have hdet_t : (M_L.map L.subtype)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_t
    have hsum0 : ∑ r : Fin d, v r • (M_L.map L.subtype).row r = 0 := by
      ext i
      have hi := congr_fun hMv i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
      calc ∑ r : Fin d, v r * (M_L.map L.subtype) r i
          = ∑ r : Fin d, (M_L.map L.subtype) r i * v r :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = 0 := hi
    have hv_zero := Fintype.linearIndependent_iff.mp hli_row v hsum0
    exact hv0 (funext hv_zero)
  have hMC_det : (M_L.map φ).det ≠ 0 := by
    have h := RingHom.map_det φ M_L
    simp only [RingHom.mapMatrix_apply] at h
    rw [← h]
    exact fun h0 ↦ hML_det (φ.injective (by simpa using h0))
  have hMC_li : LinearIndependent ℂ (M_L.map φ).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero hMC_det
  have hMC_sub : Set.range (M_L.map φ).row ⊆ (F_C : Set (Fin d → ℂ)) := by
    rintro _ ⟨r, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(eB r).val, hBF (eB r).property, ?_⟩)
    ext i
    simpa [M_L] using hlift_eq (eB r).val (hBF (eB r).property) i
  have hd_le_C : d ≤ Module.finrank ℂ (Submodule.span ℂ (F_C : Set (Fin d → ℂ))) := by
    calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (M_L.map φ).row)) :=
          (finrank_span_eq_card hMC_li).symm
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (F_C : Set (Fin d → ℂ))) :=
          Submodule.finrank_mono (Submodule.span_mono hMC_sub)
  have hd_le_real : (d : ℝ) ≤
      (Module.finrank ℂ (Submodule.span ℂ (F_C : Set (Fin d → ℂ))) : ℝ) := by
    exact_mod_cast hd_le_C
  exact hd_le_real.trans (dsw_linear_sg_complex hδ0 hδ1 hFC_sg)

/-- Every `δ`-linear Sylvester–Gallai configuration `F` (`0 < δ ≤ 1`) over a characteristic-zero
field contains a spanning subset `B ⊆ F` of cardinality at most `13 / δ`. -/
theorem exists_finset_subset_span_of_isDeltaLinearSGConfig
    {K : Type u} [Field K] [CharZero K] {E : Type v} [AddCommGroup E] [Module K E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {F : Finset E}
    (hF : IsDeltaLinearSGConfig K δ F) :
    ∃ B ⊆ F, (B.card : ℝ) ≤ 13 / δ ∧
      Submodule.span K (B : Set E) = Submodule.span K (F : Set E) := by
  classical
  obtain ⟨s, hsF, hspan, hlin⟩ := exists_linearIndependent K (F : Set E)
  have hs_fin : s.Finite := F.finite_toSet.subset hsF
  let B : Finset E := hs_fin.toFinset
  have hBF : B ⊆ F := fun v hv ↦ hsF (hs_fin.mem_toFinset.mp hv)
  have hBcoe : (B : Set E) = s := hs_fin.coe_toFinset
  have hspanB : Submodule.span K (B : Set E) = Submodule.span K (F : Set E) := by
    rw [hBcoe, hspan]
  have hfinrank_eq : Module.finrank K (Submodule.span K (F : Set E)) = B.card := by
    rw [← hspanB]
    let f : B → s := fun x ↦ ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩
    have hf_inj : Function.Injective f :=
      fun x y h ↦ Subtype.ext (by simpa [f] using congr_arg Subtype.val h)
    have hlin' : LinearIndependent K (fun x : B ↦ (x : E)) := hlin.comp f hf_inj
    have hrng : Set.range (fun x : B ↦ (x : E)) = (B : Set E) := Subtype.range_coe
    rw [← hrng, finrank_span_eq_card hlin', Fintype.card_coe]
  refine ⟨B, hBF, ?_, hspanB⟩
  rw [← hfinrank_eq]
  exact dvir_saraf_wigderson_linear_sg_finrank_le hδ0 hδ1 hF

end LinearSGRank

end PaperLib.Configuration
