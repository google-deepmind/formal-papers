/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Configuration.SylvesterGallai

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Configuration.DesignMatrixRank
import PaperLib.Combinatorics.Configuration.SylvesterGallaiRank

/-!
# Characteristic-Zero Rank Bounds for Locally Correctable Code Configurations

This module proves unconditionally under standard Lean axioms the characteristic-zero vector-space
dimension bound for `δ`-locally correctable code (`δ`-LCC) configurations due to Barak, Dvir,
Yehudayoff, and Wigderson (2011/2013), obtaining the sharp quadratic bound `56 / δ ^ 2` (and hence
`56 / δ ^ 9` for `0 < δ ≤ 1`).

The proof extracts a maximum-dimension dense subspace `W` of density at least `(δ / 8) * dim W`,
projects the remaining vectors modulo `W`, deduplicates collinearity classes with bounded mass
`μ u < δ / 8`, extracts a maximal disjoint matching of size `> (3 / 8) * δ * m` for each
representative, bounds line weights via the quadratic off-diagonal mass `ρ L`, and applies
`PaperLib.Configuration.finrank_le_of_weighted_lines` over `ℂ`, lifted to arbitrary
characteristic-zero fields via `PaperLib.Configuration.exists_subfield_ringHom_complex`.

## Main results

* `PaperLib.Configuration.barak_dvir_wigderson_yehudayoff_lcc_finrank_le_sq`: every `δ`-LCC
  configuration `x : Fin m → E` (`0 < δ ≤ 1`) over a field `K` of characteristic zero spans a
  subspace of dimension at most `56 / δ ^ 2`.
* `PaperLib.Configuration.barak_dvir_wigderson_yehudayoff_lcc_finrank_le`: there exists an
  absolute constant `C > 0` such that every `δ`-LCC configuration over a field of characteristic
  zero (`0 < δ ≤ 1`) spans a subspace of dimension at most `C / δ ^ 9`.

## References

* B. Barak, Z. Dvir, A. Yehudayoff, and A. Wigderson, *Rank bounds for design matrices with
  applications to combinatorial geometry and locally correctable codes*, in Proceedings of the
  43rd Annual ACM Symposium on Theory of Computing (STOC 2011), pp. 519–528, Theorem 7.6,
  doi:10.1145/1993636.1993705; *PNAS* 110 (2013), no. 48, pp. 1625–1629,
  doi:10.1073/pnas.1208009110.
* Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*, *Forum of Mathematics, Sigma* 2 (2014), e4, doi:10.1017/fms.2014.4.
* Abhibhav Garg, Rafael Oliveira, Akash Kumar Sengupta, *Robust Radical Sylvester-Gallai Theorem
  for Quadratics*, arXiv:2203.05532 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.Configuration

open scoped BigOperators Matrix

section LCCRank

private lemma line_eq_span_pair_of_mem_lcc {K : Type*} [Field K] {E : Type*}
    [AddCommGroup E] [Module K E] {L : Submodule K E} {a b u v : E}
    (hL : L = Submodule.span K ({a, b} : Set E))
    (hv0 : v ≠ 0) (huv : ∀ c : K, u ≠ c • v) (huL : u ∈ L) (hvL : v ∈ L) :
    L = Submodule.span K ({u, v} : Set E) := by
  have hle : Submodule.span K ({u, v} : Set E) ≤ L := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hli : LinearIndependent K ![u, v] := by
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
      exact (smul_eq_zero.mp h0).resolve_right hv0
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hdim_uv : Module.finrank K (Submodule.span K ({u, v} : Set E)) = 2 := by
    have hrng : Set.range ![u, v] = ({u, v} : Set E) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_L : Module.Finite K L := by
    rw [hL]
    exact Module.Finite.span_of_finite K (Set.toFinite ({a, b} : Set E))
  have hdim_L : Module.finrank K L ≤ 2 := by
    classical
    rw [hL]
    calc Module.finrank K (Submodule.span K ({a, b} : Set E))
        ≤ ({a, b} : Set E).toFinset.card := finrank_span_le_card ({a, b} : Set E)
      _ ≤ 2 := by
          simp only [Set.toFinset_insert, Set.toFinset_singleton]
          exact Finset.card_insert_le a {b}
  have hle_rank : Module.finrank K (Submodule.span K ({u, v} : Set E)) ≤ Module.finrank K L :=
    Submodule.finrank_mono hle
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Elementary quadratic off-diagonal bound relating a line's matched-pair weight to its pairwise
class-mass sum `ρ(L)`. -/
private lemma two_mul_sq_le_offDiagSum {α : Type*} [DecidableEq α] (s : Finset α)
    (μ : α → ℝ) (hμ : ∀ b ∈ s, 0 ≤ μ b) {m_val : ℝ} (hm0 : 0 ≤ m_val)
    (h2m : 2 * m_val ≤ ∑ b ∈ s, μ b)
    (hm_sub : ∀ b ∈ s, m_val ≤ (∑ c ∈ s, μ c) - μ b) :
    2 * m_val ^ 2 ≤ ∑ b ∈ s, ∑ c ∈ s.erase b, μ b * μ c := by
  set T : ℝ := ∑ b ∈ s, μ b
  by_cases hs : s.Nonempty
  · obtain ⟨b₁, hb₁, hmax⟩ := Finset.exists_max_image s μ hs
    set M : ℝ := μ b₁
    set S₂ : ℝ := T - M
    have hM0 : 0 ≤ M := hμ b₁ hb₁
    have hS₂_eq : S₂ = ∑ c ∈ s.erase b₁, μ c := by
      simp only [S₂, T, M, Finset.sum_erase_eq_sub hb₁]
    have hS₂0 : 0 ≤ S₂ := by
      rw [hS₂_eq]
      exact Finset.sum_nonneg fun c hc ↦ hμ c (Finset.mem_of_mem_erase hc)
    have hm_S₂ : m_val ≤ S₂ := hm_sub b₁ hb₁
    by_cases hcmp : S₂ ≤ M
    · have hge_2MS : 2 * M * S₂ ≤ ∑ b ∈ s, ∑ c ∈ s.erase b, μ b * μ c := by
        rw [← Finset.add_sum_erase s _ hb₁]
        have hfirst : ∑ c ∈ s.erase b₁, μ b₁ * μ c = M * S₂ := by
          rw [← Finset.mul_sum, ← hS₂_eq]
        have hrest : S₂ * M ≤ ∑ b ∈ s.erase b₁, ∑ c ∈ s.erase b, μ b * μ c := by
          rw [hS₂_eq, Finset.sum_mul]
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hb_ne : b ≠ b₁ := (Finset.mem_erase.mp hb).1
          have hb_s : b ∈ s := Finset.mem_of_mem_erase hb
          have hb₁_mem : b₁ ∈ s.erase b := Finset.mem_erase.mpr ⟨hb_ne.symm, hb₁⟩
          exact Finset.single_le_sum (fun c hc ↦ mul_nonneg (hμ b hb_s)
            (hμ c (Finset.mem_of_mem_erase hc))) hb₁_mem
        linarith
      nlinarith
    · push Not at hcmp
      have hsum_id : ∑ b ∈ s, ∑ c ∈ s.erase b, μ b * μ c = T ^ 2 - ∑ b ∈ s, μ b ^ 2 := by
        have hinner : ∀ b ∈ s, ∑ c ∈ s.erase b, μ b * μ c = μ b * T - μ b ^ 2 := fun b hb ↦ by
          rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hb]
          ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      have hsq_le : ∑ b ∈ s, μ b ^ 2 ≤ M * T := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hle := hmax b hb
        have h0 := hμ b hb
        nlinarith
      have h2M_lt : 2 * M < T := by linarith
      have hT0 : 0 ≤ T := Finset.sum_nonneg hμ
      nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp only [Finset.sum_empty] at h2m ⊢
    have hT0 : T = 0 := by simp [T]
    have hm_eq : m_val = 0 := by linarith
    simp [hm_eq]

private lemma lcc_complex {d m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {x : Fin m → (Fin d → ℂ)} (hLCC : IsDeltaLCCConfig ℂ δ x) :
    (Module.finrank ℂ (Submodule.span ℂ (Set.range x)) : ℝ) ≤ 56 / δ ^ 2 := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hrng : Set.range x = ∅ := Set.range_eq_empty x
    rw [hrng, Submodule.span_empty, finrank_bot, Nat.cast_zero]
    positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  -- Step 1: pick a maximum-dimension dense subspace `W` of density `≥ (δ / 8) * dim W`.
  let P : ℕ → Prop := fun k ↦
    ∃ W : Submodule ℂ (Fin d → ℂ),
      Module.finrank ℂ W = k ∧
      (k : ℝ) * (δ / 8) * (m : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m ↦ x i ∈ W).card : ℝ)
  have hP0 : P 0 := ⟨⊥, finrank_bot ℂ _, by simp⟩
  let k₀ : ℕ := Nat.findGreatest P d
  have hk₀_P : P k₀ := Nat.findGreatest_spec (Nat.zero_le d) hP0
  have hk₀_le_d : k₀ ≤ d := Nat.findGreatest_le d
  obtain ⟨W, hW_dim, hW_dens⟩ := hk₀_P
  have hk₀_bound : (k₀ : ℝ) ≤ 8 / δ := by
    have hcard_le : ((Finset.univ.filter fun i : Fin m ↦ x i ∈ W).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hprod : (k₀ : ℝ) * (δ / 8) ≤ 1 := by nlinarith
    rw [le_div_iff₀ hδ0]
    linarith
  let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ x i ∉ W
  by_cases hU_empty : U = ∅
  · have hsub : Submodule.span ℂ (Set.range x) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_contra hnot
      have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hU_empty] at hiU
      exact Finset.notMem_empty i hiU
    have hfin : (Module.finrank ℂ (Submodule.span ℂ (Set.range x)) : ℝ) ≤ (k₀ : ℝ) := by
      exact_mod_cast (Submodule.finrank_mono hsub).trans hW_dim.le
    have h8_le : 8 / δ ≤ 56 / δ ^ 2 := by
      have hsq : δ ^ 2 ≤ δ := by nlinarith
      rw [div_le_div_iff₀ hδ0 (pow_pos hδ0 2)]
      nlinarith
    exact hfin.trans (hk₀_bound.trans h8_le)
  have hU_nonempty : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hU_empty
  have hk₀_lt_d : k₀ < d := by
    obtain ⟨i₀, hi₀⟩ := hU_nonempty
    have hnotW : x i₀ ∉ W := (Finset.mem_filter.mp hi₀).2
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ hnotW (htop.symm ▸ Submodule.mem_top)
    have hlt := Submodule.finrank_lt hW_ne_top
    simpa [hW_dim, Module.finrank_fin_fun] using hlt
  have hnot_P_succ : ¬ P (k₀ + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self k₀) (Nat.succ_le_of_lt hk₀_lt_d)
  -- Step 2: project onto `(Fin d → ℂ) ⧸ W ≃ₗ[ℂ] (Fin q → ℂ)` and bound collinearity classes.
  let q : ℕ := Module.finrank ℂ ((Fin d → ℂ) ⧸ W)
  let eQ : ((Fin d → ℂ) ⧸ W) ≃ₗ[ℂ] (Fin q → ℂ) :=
    (Module.finBasis ℂ ((Fin d → ℂ) ⧸ W)).equivFun
  let proj : (Fin d → ℂ) →ₗ[ℂ] (Fin q → ℂ) := eQ.toLinearMap.comp W.mkQ
  let y : Fin m → (Fin q → ℂ) := fun i ↦ proj (x i)
  have hy_eq_zero_iff : ∀ i : Fin m, y i = 0 ↔ x i ∈ W := fun i ↦ by
    simp only [y, proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      map_eq_zero_iff _ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hy_ne_zero : ∀ i ∈ U, y i ≠ 0 := fun i hi h0 ↦
    (Finset.mem_filter.mp hi).2 ((hy_eq_zero_iff i).mp h0)
  have hcls_lt : ∀ i ∈ U,
      ((U.filter fun r ↦ y r ∈ Submodule.span ℂ ({y i} : Set (Fin q → ℂ))).card : ℝ) <
        (δ / 8) * (m : ℝ) := fun i hiU ↦ by
    by_contra hge
    push Not at hge
    apply hnot_P_succ
    let W' : Submodule ℂ (Fin d → ℂ) := W ⊔ Submodule.span ℂ ({x i} : Set (Fin d → ℂ))
    have hxi_notW : x i ∉ W := (Finset.mem_filter.mp hiU).2
    have hinf : W ⊓ Submodule.span ℂ ({x i} : Set (Fin d → ℂ)) = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvW, hvS⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvS
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hxi_notW
        have h1 : c⁻¹ • (c • x i) ∈ W := W.smul_mem c⁻¹ hvW
        simpa [inv_smul_smul₀ hc] using h1
    have hdim_W' : Module.finrank ℂ W' = k₀ + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W
        (Submodule.span ℂ ({x i} : Set (Fin d → ℂ)))
      rw [hW_dim, finrank_span_singleton (hLCC.ne_zero i), hinf, finrank_bot, add_zero] at hsup
      exact hsup
    let W_idx : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ x r ∈ W
    let cls_i : Finset (Fin m) :=
      U.filter fun r ↦ y r ∈ Submodule.span ℂ ({y i} : Set (Fin q → ℂ))
    have hdisj : Disjoint W_idx cls_i := by
      rw [Finset.disjoint_left]
      intro r hrW hrC
      have h1 : x r ∈ W := (Finset.mem_filter.mp hrW).2
      have h2 : x r ∉ W := (Finset.mem_filter.mp (Finset.mem_filter.mp hrC).1).2
      exact h2 h1
    have hsub_W' : W_idx ∪ cls_i ⊆ Finset.univ.filter fun r : Fin m ↦ x r ∈ W' := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      rcases Finset.mem_union.mp hr with hrW | hrC
      · exact Submodule.mem_sup_left (Finset.mem_filter.mp hrW).2
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hrC).2
        have hker : proj (x r - c • x i) = 0 := by
          simp only [map_sub, map_smul]
          change y r - c • y i = 0
          rw [hc, sub_self]
        have hsubW : x r - c • x i ∈ W := by
          have h0 : W.mkQ (x r - c • x i) = 0 := eQ.injective (by simpa [proj] using hker)
          exact (Submodule.Quotient.mk_eq_zero W).mp h0
        have hdecomp : x r = (x r - c • x i) + c • x i := by abel
        rw [hdecomp]
        exact Submodule.add_mem_sup hsubW (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    have hcard_W' :
        ((k₀ + 1 : ℕ) : ℝ) * (δ / 8) * (m : ℝ) ≤
          ((Finset.univ.filter fun r : Fin m ↦ x r ∈ W').card : ℝ) := by
      have hle : W_idx.card + cls_i.card ≤
          (Finset.univ.filter fun r : Fin m ↦ x r ∈ W').card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub_W'
      have hle_r : (W_idx.card : ℝ) + (cls_i.card : ℝ) ≤
          ((Finset.univ.filter fun r : Fin m ↦ x r ∈ W').card : ℝ) := by exact_mod_cast hle
      push_cast
      linarith
    exact ⟨W', hdim_W', hcard_W'⟩
  -- Step 3: deduplicate collinear vectors in `U` to obtain pairwise non-collinear `F ⊆ ℂ^q`.
  let Line1 : Fin m → Submodule ℂ (Fin q → ℂ) := fun r ↦ Submodule.span ℂ ({y r} : Set (Fin q → ℂ))
  let Lines1 : Finset (Submodule ℂ (Fin q → ℂ)) := U.image Line1
  have hrep_ex : ∀ ℓ ∈ Lines1, ∃ r ∈ U, Line1 r = ℓ := fun ℓ hℓ ↦ Finset.mem_image.mp hℓ
  let rep : Submodule ℂ (Fin q → ℂ) → Fin m := fun ℓ ↦
    if h : ℓ ∈ Lines1 then (hrep_ex ℓ h).choose else Classical.choice ⟨hU_nonempty.choose⟩
  have hrep_mem : ∀ ℓ ∈ Lines1, rep ℓ ∈ U := fun ℓ hℓ ↦ by
    simp only [rep, hℓ, ↓reduceDIte]
    exact (hrep_ex ℓ hℓ).choose_spec.1
  have hrep_line : ∀ ℓ ∈ Lines1, Line1 (rep ℓ) = ℓ := fun ℓ hℓ ↦ by
    simp only [rep, hℓ, ↓reduceDIte]
    exact (hrep_ex ℓ hℓ).choose_spec.2
  let F : Finset (Fin q → ℂ) := Lines1.image fun ℓ ↦ y (rep ℓ)
  have hF0 : ∀ u ∈ F, u ≠ 0 := fun u hu ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
    exact hy_ne_zero (rep ℓ) (hrep_mem ℓ hℓ)
  have hF_indep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ c : ℂ, u ≠ c • v := fun u hu v hv huv c hEq ↦ by
    obtain ⟨ℓ₁, hℓ₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ℓ₂, hℓ₂, rfl⟩ := Finset.mem_image.mp hv
    have hc0 : c ≠ 0 := fun hc ↦ hF0 _ hu (by simpa [hc] using hEq)
    have hspan_eq : Line1 (rep ℓ₁) = Line1 (rep ℓ₂) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ rfl
        rw [hEq]
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · refine Submodule.span_le.mpr ?_
        rintro _ rfl
        have hv_eq : y (rep ℓ₂) = c⁻¹ • y (rep ℓ₁) := by rw [hEq, inv_smul_smul₀ hc0]
        rw [hv_eq]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span rfl)
    have hℓ_eq : ℓ₁ = ℓ₂ := by rw [← hrep_line ℓ₁ hℓ₁, ← hrep_line ℓ₂ hℓ₂, hspan_eq]
    exact huv (by rw [hℓ_eq])
  let classOf : (Fin q → ℂ) → Finset (Fin m) := fun u ↦
    U.filter fun r ↦ y r ∈ Submodule.span ℂ ({u} : Set (Fin q → ℂ))
  have hmem_classOf_rep : ∀ r ∈ U, ∃ u ∈ F, r ∈ classOf u := fun r hrU ↦ by
    have hℓ : Line1 r ∈ Lines1 := Finset.mem_image_of_mem Line1 hrU
    refine ⟨y (rep (Line1 r)), Finset.mem_image_of_mem _ hℓ, Finset.mem_filter.mpr ⟨hrU, ?_⟩⟩
    have hline : Submodule.span ℂ ({y (rep (Line1 r))} : Set (Fin q → ℂ)) = Line1 r :=
      hrep_line (Line1 r) hℓ
    rw [hline]
    exact Submodule.subset_span rfl
  have hclassOf_nonempty : ∀ u ∈ F, (classOf u).Nonempty := fun u hu ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨rep ℓ, Finset.mem_filter.mpr ⟨hrep_mem ℓ hℓ, Submodule.subset_span rfl⟩⟩
  have hclassOf_disj : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (classOf u) (classOf v) :=
    fun u hu v hv huv ↦ by
      rw [Finset.disjoint_left]
      intro r hru hrv
      have hrU : r ∈ U := (Finset.mem_filter.mp hru).1
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hru).2
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hrv).2
      have ha0 : a ≠ 0 := fun h0 ↦ hy_ne_zero r hrU (by simpa [h0] using ha.symm)
      apply hF_indep u hu v hv huv (a⁻¹ * b)
      have h1 : a • u = b • v := ha.trans hb.symm
      calc u = a⁻¹ • (a • u) := by rw [inv_smul_smul₀ ha0]
        _ = a⁻¹ • (b • v) := by rw [h1]
        _ = (a⁻¹ * b) • v := by rw [smul_smul]
  have hclassOf_lt : ∀ u ∈ F, ((classOf u).card : ℝ) < (δ / 8) * (m : ℝ) := fun u hu ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
    exact hcls_lt (rep ℓ) (hrep_mem ℓ hℓ)
  let μ : (Fin q → ℂ) → ℝ := fun u ↦ ((classOf u).card : ℝ) / (m : ℝ)
  have hμ_pos : ∀ u ∈ F, 0 < μ u := fun u hu ↦
    div_pos (by exact_mod_cast (hclassOf_nonempty u hu).card_pos) hm_pos
  have hμ_sum_le : ∑ u ∈ F, μ u ≤ 1 := by
    have hbiU : F.biUnion classOf = U := by
      ext r
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨u, _, hr⟩
        exact (Finset.mem_filter.mp hr).1
      · exact hmem_classOf_rep r
    have hcard_sum : ∑ u ∈ F, (classOf u).card = U.card := by
      rw [← Finset.card_biUnion (fun u hu v hv huv ↦ hclassOf_disj u hu v hv huv), hbiU]
    have hU_le : (U.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    calc ∑ u ∈ F, μ u = (∑ u ∈ F, ((classOf u).card : ℝ)) / (m : ℝ) := by
          simp only [μ, Finset.sum_div]
      _ = (U.card : ℝ) / (m : ℝ) := by rw [← Nat.cast_sum, hcard_sum]
      _ ≤ (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hU_le hm_pos.le
      _ = 1 := div_self hm_pos.ne'
  -- Step 4: for each `u ∈ F`, extract a maximal disjoint matching `M_u` of size `> 3δm / 8`.
  let IsValidMatch : (Fin q → ℂ) → Finset (Fin m × Fin m) → Prop := fun u M ↦
    (∀ p ∈ M, p.1 ∈ U ∧ p.1 ∉ classOf u ∧ p.2 ∈ U ∧ p.2 ∉ classOf u ∧
      y p.2 ∉ Submodule.span ℂ ({y p.1} : Set (Fin q → ℂ)) ∧
      u ∈ Submodule.span ℂ ({y p.1, y p.2} : Set (Fin q → ℂ))) ∧
    (∀ p ∈ M, ∀ q' ∈ M, p ≠ q' →
      Disjoint ({p.1, p.2} : Finset (Fin m)) {q'.1, q'.2})
  have hMatch_ex : ∀ u ∈ F, ∃ M : Finset (Fin m × Fin m),
      IsValidMatch u M ∧ (3 / 8) * δ < (M.card : ℝ) / (m : ℝ) := fun u huF ↦ by
    let Valid : Finset (Finset (Fin m × Fin m)) := Finset.univ.filter (IsValidMatch u)
    have hValid_ne : Valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp [IsValidMatch]⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Valid Finset.card hValid_ne
    have hM_valid : IsValidMatch u M := (Finset.mem_filter.mp hM_mem).2
    let Γ : Finset (Fin m) := classOf u ∪ M.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m))
    have hΓ_gt : δ * (m : ℝ) < (Γ.card : ℝ) := by
      by_contra hle
      push Not at hle
      obtain ⟨i_u, hi_u⟩ := hclassOf_nonempty u huF
      have hi_u_U : i_u ∈ U := (Finset.mem_filter.mp hi_u).1
      obtain ⟨c_u, hc_u⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hi_u).2
      have hc_u0 : c_u ≠ 0 := fun h0 ↦ hy_ne_zero i_u hi_u_U (by simpa [h0] using hc_u.symm)
      obtain ⟨j, hjΓ, k, hkΓ, hspan_x⟩ := hLCC.exists_mem_span i_u hle
      have hj_cls : j ∉ classOf u := fun h ↦ hjΓ (Finset.mem_union_left _ h)
      have hk_cls : k ∉ classOf u := fun h ↦ hkΓ (Finset.mem_union_left _ h)
      have hj_M : j ∉ M.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m)) :=
        fun h ↦ hjΓ (Finset.mem_union_right _ h)
      have hk_M : k ∉ M.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m)) :=
        fun h ↦ hkΓ (Finset.mem_union_right _ h)
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hspan_x
      have hab_y : a • y j + b • y k = y i_u := by
        have h := congr_arg proj hab
        simpa [y, map_add, map_smul] using h
      have hjU : j ∈ U := by
        by_contra hj_notU
        have hjW : x j ∈ W := by simpa [U] using hj_notU
        have hyj0 : y j = 0 := (hy_eq_zero_iff j).mpr hjW
        have hbyk : b • y k = y i_u := by simpa [hyj0] using hab_y
        have hb0 : b ≠ 0 := fun h0 ↦ hy_ne_zero i_u hi_u_U (by simpa [h0] using hbyk.symm)
        have hkU : k ∈ U := by
          by_contra hk_notU
          have hkW : x k ∈ W := by simpa [U] using hk_notU
          exact hy_ne_zero i_u hi_u_U (by simpa [(hy_eq_zero_iff k).mpr hkW] using hbyk.symm)
        apply hk_cls
        refine Finset.mem_filter.mpr ⟨hkU, Submodule.mem_span_singleton.mpr ⟨b⁻¹ * c_u, ?_⟩⟩
        calc (b⁻¹ * c_u) • u = b⁻¹ • (c_u • u) := by rw [mul_smul]
          _ = b⁻¹ • y i_u := by rw [hc_u]
          _ = b⁻¹ • (b • y k) := by rw [hbyk]
          _ = y k := by rw [inv_smul_smul₀ hb0]
      have hkU : k ∈ U := by
        by_contra hk_notU
        have hkW : x k ∈ W := by simpa [U] using hk_notU
        have hyk0 : y k = 0 := (hy_eq_zero_iff k).mpr hkW
        have hayj : a • y j = y i_u := by simpa [hyk0] using hab_y
        have ha0 : a ≠ 0 := fun h0 ↦ hy_ne_zero i_u hi_u_U (by simpa [h0] using hayj.symm)
        apply hj_cls
        refine Finset.mem_filter.mpr ⟨hjU, Submodule.mem_span_singleton.mpr ⟨a⁻¹ * c_u, ?_⟩⟩
        calc (a⁻¹ * c_u) • u = a⁻¹ • (c_u • u) := by rw [mul_smul]
          _ = a⁻¹ • y i_u := by rw [hc_u]
          _ = a⁻¹ • (a • y j) := by rw [hayj]
          _ = y j := by rw [inv_smul_smul₀ ha0]
      have hyk_not_span : y k ∉ Submodule.span ℂ ({y j} : Set (Fin q → ℂ)) := by
        intro hmem
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have hcomb : (a + b * t) • y j = y i_u := by rw [add_smul, mul_smul, ht, hab_y]
        have hne : a + b * t ≠ 0 :=
          fun h0 ↦ hy_ne_zero i_u hi_u_U (by simpa [h0] using hcomb.symm)
        apply hj_cls
        refine Finset.mem_filter.mpr ⟨hjU, Submodule.mem_span_singleton.mpr
          ⟨(a + b * t)⁻¹ * c_u, ?_⟩⟩
        calc ((a + b * t)⁻¹ * c_u) • u = (a + b * t)⁻¹ • (c_u • u) := by rw [mul_smul]
          _ = (a + b * t)⁻¹ • y i_u := by rw [hc_u]
          _ = (a + b * t)⁻¹ • ((a + b * t) • y j) := by rw [hcomb]
          _ = y j := by rw [inv_smul_smul₀ hne]
      have hu_span_jk : u ∈ Submodule.span ℂ ({y j, y k} : Set (Fin q → ℂ)) := by
        refine Submodule.mem_span_pair.mpr ⟨c_u⁻¹ * a, c_u⁻¹ * b, ?_⟩
        calc (c_u⁻¹ * a) • y j + (c_u⁻¹ * b) • y k
            = c_u⁻¹ • (a • y j + b • y k) := by rw [smul_add, mul_smul, mul_smul]
          _ = c_u⁻¹ • y i_u := by rw [hab_y]
          _ = c_u⁻¹ • (c_u • u) := by rw [← hc_u]
          _ = u := by rw [inv_smul_smul₀ hc_u0]
      have hjk_not_M : (j, k) ∉ M := fun hmem ↦
        hj_M (Finset.mem_biUnion.mpr ⟨(j, k), hmem, by simp⟩)
      have hM'_valid : IsValidMatch u (insert (j, k) M) := by
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpM
          · exact ⟨hjU, hj_cls, hkU, hk_cls, hyk_not_span, hu_span_jk⟩
          · exact hM_valid.1 p hpM
        · intro p hp q' hq' hpq
          rcases Finset.mem_insert.mp hp with rfl | hpM <;>
            rcases Finset.mem_insert.mp hq' with rfl | hqM
          · exact absurd rfl hpq
          · rw [Finset.disjoint_left]
            intro r hr1 hr2
            rcases Finset.mem_insert.mp hr1 with rfl | hr1'
            · exact hj_M (Finset.mem_biUnion.mpr ⟨q', hqM, hr2⟩)
            · rw [Finset.mem_singleton] at hr1'
              subst hr1'
              exact hk_M (Finset.mem_biUnion.mpr ⟨q', hqM, hr2⟩)
          · rw [Finset.disjoint_right]
            intro r hr1 hr2
            rcases Finset.mem_insert.mp hr1 with rfl | hr1'
            · exact hj_M (Finset.mem_biUnion.mpr ⟨p, hpM, hr2⟩)
            · rw [Finset.mem_singleton] at hr1'
              subst hr1'
              exact hk_M (Finset.mem_biUnion.mpr ⟨p, hpM, hr2⟩)
          · exact hM_valid.2 p hpM q' hqM hpq
      have hcard_le := hM_max (insert (j, k) M)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_valid⟩)
      rw [Finset.card_insert_of_notMem hjk_not_M] at hcard_le
      omega
    have hΓ_le : (Γ.card : ℝ) ≤ ((classOf u).card : ℝ) + 2 * (M.card : ℝ) := by
      have h1 : Γ.card ≤ (classOf u).card +
          (M.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m))).card := Finset.card_union_le _ _
      have h2 : (M.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m))).card ≤ 2 * M.card := by
        calc (M.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m))).card
            ≤ ∑ p ∈ M, ({p.1, p.2} : Finset (Fin m)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ M, 2 := Finset.sum_le_sum fun p _ ↦ Finset.card_le_two
          _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h3 : Γ.card ≤ (classOf u).card + 2 * M.card := h1.trans (Nat.add_le_add_left h2 _)
      exact_mod_cast h3
    have hcls_u := hclassOf_lt u huF
    refine ⟨M, hM_valid, ?_⟩
    rw [lt_div_iff₀ hm_pos]
    linarith
  choose Mu hMu_valid hMu_card using hMatch_ex
  -- Step 5: collect all `≥ 3`-point lines of `F` and define pairwise mass `ρ L`.
  let AllPairs : Finset ((Fin q → ℂ) × (Fin q → ℂ)) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  let Lines : Finset (Submodule ℂ (Fin q → ℂ)) :=
    (AllPairs.image fun p ↦ Submodule.span ℂ ({p.1, p.2} : Set (Fin q → ℂ))).filter
      fun L ↦ 3 ≤ (F.filter (· ∈ L)).card
  have hLines_spec : ∀ L ∈ Lines,
      (∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ L = Submodule.span ℂ ({a, b} : Set (Fin q → ℂ))) ∧
      3 ≤ (F.filter (· ∈ L)).card := fun L hL ↦ by
    obtain ⟨himg, hcard⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp himg
    obtain ⟨habF, hab_ne⟩ := Finset.mem_filter.mp hab
    obtain ⟨haF, hbF⟩ := Finset.mem_product.mp habF
    exact ⟨⟨a, haF, b, hbF, hab_ne, rfl⟩, hcard⟩
  let ρ : Submodule ℂ (Fin q → ℂ) → ℝ := fun L ↦
    ∑ b ∈ F.filter (· ∈ L), ∑ c ∈ (F.filter (· ∈ L)).erase b, μ b * μ c
  have hρ_pos : ∀ L ∈ Lines, 0 < ρ L := fun L hL ↦ by
    have h3 := (hLines_spec L hL).2
    have h2 : 1 < (F.filter (· ∈ L)).card := by omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
    have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
    have hcF : c ∈ F := (Finset.mem_filter.mp hc).1
    have hterm_pos : 0 < μ b * μ c := mul_pos (hμ_pos b hbF) (hμ_pos c hcF)
    have hinner_le : μ b * μ c ≤ ∑ c' ∈ (F.filter (· ∈ L)).erase b, μ b * μ c' :=
      Finset.single_le_sum (fun c' hc' ↦ mul_nonneg (hμ_pos b hbF).le
        (hμ_pos c' (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc')).1).le)
        (Finset.mem_erase.mpr ⟨hbc.symm, hc⟩)
    have houter_le : ∑ c' ∈ (F.filter (· ∈ L)).erase b, μ b * μ c' ≤ ρ L := by
      dsimp only [ρ]
      exact Finset.single_le_sum
        (f := fun b' ↦ ∑ c' ∈ (F.filter (· ∈ L)).erase b', μ b' * μ c')
        (fun b' hb' ↦ Finset.sum_nonneg fun c' hc' ↦
          mul_nonneg (hμ_pos b' (Finset.mem_filter.mp hb').1).le
            (hμ_pos c' (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc')).1).le) hb
    linarith only [hterm_pos, hinner_le, houter_le]
  have hρ_sum_le : ∑ L ∈ Lines, ρ L ≤ 1 := by
    have hρ_rewrite : ∀ L ∈ Lines, ρ L = ∑ b ∈ F, ∑ c ∈ F.erase b,
        if b ∈ L ∧ c ∈ L then μ b * μ c else 0 := fun L _ ↦ by
      dsimp only [ρ]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbL : b ∈ L
      · simp only [hbL, true_and, ↓reduceIte]
        have hsub : (F.filter (· ∈ L)).erase b = (F.erase b).filter (· ∈ L) := by
          ext c
          simp only [Finset.mem_erase, Finset.mem_filter]
          tauto
        rw [hsub, Finset.sum_filter]
      · simp [hbL]
    rw [Finset.sum_congr rfl hρ_rewrite, Finset.sum_comm]
    have hswap : ∑ b ∈ F, ∑ L ∈ Lines, ∑ c ∈ F.erase b,
        (if b ∈ L ∧ c ∈ L then μ b * μ c else 0) =
        ∑ b ∈ F, ∑ c ∈ F.erase b, ∑ L ∈ Lines,
          (if b ∈ L ∧ c ∈ L then μ b * μ c else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hpair_le : ∀ b ∈ F, ∀ c ∈ F.erase b,
        ∑ L ∈ Lines, (if b ∈ L ∧ c ∈ L then μ b * μ c else 0) ≤ μ b * μ c := fun b hb c hc ↦ by
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hcF : c ∈ F := Finset.mem_of_mem_erase hc
      let Lbc : Submodule ℂ (Fin q → ℂ) := Submodule.span ℂ ({b, c} : Set (Fin q → ℂ))
      have huniq : ∀ L ∈ Lines, b ∈ L ∧ c ∈ L → L = Lbc := fun L hL ⟨hbL, hcL⟩ ↦ by
        obtain ⟨a₁, ha₁, a₂, ha₂, _, hL_eq⟩ := (hLines_spec L hL).1
        exact line_eq_span_pair_of_mem_lcc hL_eq (hF0 c hcF)
          (hF_indep b hb c hcF hcb.symm) hbL hcL
      calc ∑ L ∈ Lines, (if b ∈ L ∧ c ∈ L then μ b * μ c else 0)
          ≤ ∑ L ∈ Lines, (if L = Lbc then μ b * μ c else 0) := by
            refine Finset.sum_le_sum fun L hL ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (huniq L hL h1) h2
            · exact mul_nonneg (hμ_pos b hb).le (hμ_pos c hcF).le
            · exact le_rfl
        _ ≤ μ b * μ c := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hμ_pos b hb).le (hμ_pos c hcF).le
    have hle_sq : ∑ b ∈ F, ∑ c ∈ F.erase b,
        ∑ L ∈ Lines, (if b ∈ L ∧ c ∈ L then μ b * μ c else 0) ≤ (∑ b ∈ F, μ b) ^ 2 := by
      calc ∑ b ∈ F, ∑ c ∈ F.erase b,
            ∑ L ∈ Lines, (if b ∈ L ∧ c ∈ L then μ b * μ c else 0)
          ≤ ∑ b ∈ F, ∑ c ∈ F.erase b, μ b * μ c :=
            Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun c hc ↦ hpair_le b hb c hc
        _ ≤ ∑ b ∈ F, ∑ c ∈ F, μ b * μ c :=
            Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset b F) fun c hc _ ↦
                mul_nonneg (hμ_pos b hb).le (hμ_pos c hc).le
        _ = (∑ b ∈ F, μ b) ^ 2 := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hsum_nn : 0 ≤ ∑ b ∈ F, μ b := Finset.sum_nonneg fun b hb ↦ (hμ_pos b hb).le
    nlinarith
  -- Step 6: bound each line's matched pairs by `√(ρ L / 2)` and verify `S_u > δ / 2`.
  have hS_gt : ∀ u ∈ F,
      δ / 2 < ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L) := fun u huF ↦ by
    let M := Mu u huF
    have hMv := hMu_valid u huF
    have hMc := hMu_card u huF
    let ML : Submodule ℂ (Fin q → ℂ) → Finset (Fin m × Fin m) := fun L ↦
      M.filter fun p ↦ y p.1 ∈ L ∧ y p.2 ∈ L
    have hp_line : ∀ p ∈ M, ∃! L, L ∈ Lines.filter (fun L ↦ u ∈ L) ∧ p ∈ ML L := fun p hp ↦ by
      obtain ⟨hp1U, hp1c, hp2U, hp2c, hnot_col, hu_span⟩ := hMv.1 p hp
      obtain ⟨b₁, hb₁F, hb₁_mem⟩ := hmem_classOf_rep p.1 hp1U
      obtain ⟨b₂, hb₂F, hb₂_mem⟩ := hmem_classOf_rep p.2 hp2U
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hb₁_mem).2
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hb₂_mem).2
      have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hy_ne_zero p.1 hp1U (by simpa [h0] using hc₁.symm)
      have hc₂0 : c₂ ≠ 0 := fun h0 ↦ hy_ne_zero p.2 hp2U (by simpa [h0] using hc₂.symm)
      have hb₁_ne_u : b₁ ≠ u := fun h ↦ hp1c (h ▸ hb₁_mem)
      have hb₂_ne_u : b₂ ≠ u := fun h ↦ hp2c (h ▸ hb₂_mem)
      have hb₁_ne_b₂ : b₁ ≠ b₂ := by
        intro h
        subst h
        apply hnot_col
        refine Submodule.mem_span_singleton.mpr ⟨c₂ * c₁⁻¹, ?_⟩
        calc (c₂ * c₁⁻¹) • y p.1 = c₂ • (c₁⁻¹ • (c₁ • b₁)) := by rw [mul_smul, hc₁]
          _ = c₂ • b₁ := by rw [inv_smul_smul₀ hc₁0]
          _ = y p.2 := hc₂
      let L₀ : Submodule ℂ (Fin q → ℂ) := Submodule.span ℂ ({b₁, b₂} : Set (Fin q → ℂ))
      have hb₁L₀ : b₁ ∈ L₀ := Submodule.subset_span (by simp)
      have hb₂L₀ : b₂ ∈ L₀ := Submodule.subset_span (by simp)
      have hyp₁L₀ : y p.1 ∈ L₀ := by rw [← hc₁]; exact L₀.smul_mem c₁ hb₁L₀
      have hyp₂L₀ : y p.2 ∈ L₀ := by rw [← hc₂]; exact L₀.smul_mem c₂ hb₂L₀
      have huL₀ : u ∈ L₀ := by
        obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hu_span
        rw [← hαβ]
        exact L₀.add_mem (L₀.smul_mem α hyp₁L₀) (L₀.smul_mem β hyp₂L₀)
      have hL₀_Lines : L₀ ∈ Lines := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(b₁, b₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁F, hb₂F⟩, hb₁_ne_b₂⟩, rfl⟩, ?_⟩
        have hsub3 : ({u, b₁, b₂} : Finset (Fin q → ℂ)) ⊆ F.filter (· ∈ L₀) := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨huF, huL₀⟩
          · exact Finset.mem_filter.mpr ⟨hb₁F, hb₁L₀⟩
          · exact Finset.mem_filter.mpr ⟨hb₂F, hb₂L₀⟩
        have hcard3 : ({u, b₁, b₂} : Finset (Fin q → ℂ)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hb₁_ne_u.symm, hb₂_ne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hb₁_ne_b₂]), Finset.card_singleton]
        exact hcard3 ▸ Finset.card_le_card hsub3
      refine ⟨L₀, ⟨Finset.mem_filter.mpr ⟨hL₀_Lines, huL₀⟩,
        Finset.mem_filter.mpr ⟨hp, hyp₁L₀, hyp₂L₀⟩⟩, ?_⟩
      rintro L' ⟨hL'f, hpML'⟩
      have hL' : L' ∈ Lines := (Finset.mem_filter.mp hL'f).1
      obtain ⟨_, hyp1L', hyp2L'⟩ := Finset.mem_filter.mp hpML'
      have hb₁L' : b₁ ∈ L' := by
        have h1 := L'.smul_mem c₁⁻¹ hyp1L'
        rwa [← hc₁, inv_smul_smul₀ hc₁0] at h1
      have hb₂L' : b₂ ∈ L' := by
        have h2 := L'.smul_mem c₂⁻¹ hyp2L'
        rwa [← hc₂, inv_smul_smul₀ hc₂0] at h2
      obtain ⟨a₁, ha₁, a₂, ha₂, _, hL'_eq⟩ := (hLines_spec L' hL').1
      exact line_eq_span_pair_of_mem_lcc hL'_eq (hF0 b₂ hb₂F)
        (hF_indep b₁ hb₁F b₂ hb₂F hb₁_ne_b₂) hb₁L' hb₂L'
    have hM_part : (M.card : ℝ) / (m : ℝ) =
        ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), ((ML L).card : ℝ) / (m : ℝ) := by
      have hsum_nat : M.card = ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), (ML L).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion]
          constructor
          · intro hp
            obtain ⟨L, ⟨hLf, hpL⟩, _⟩ := hp_line p hp
            exact ⟨L, hLf, hpL⟩
          · rintro ⟨L, _, hpL⟩
            exact (Finset.mem_filter.mp hpL).1
        · intro L₁ hL₁ L₂ hL₂ hne
          change Disjoint (ML L₁) (ML L₂)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have hpM : p ∈ M := (Finset.mem_filter.mp hp1).1
          obtain ⟨L₀, _, huniq⟩ := hp_line p hpM
          exact hne ((huniq L₁ ⟨hL₁, hp1⟩).trans (huniq L₂ ⟨hL₂, hp2⟩).symm)
      rw [hsum_nat, Nat.cast_sum, Finset.sum_div]
    have hML_bound : ∀ L ∈ Lines.filter (fun L ↦ u ∈ L),
        Real.sqrt 2 * (((ML L).card : ℝ) / (m : ℝ)) ≤ Real.sqrt (ρ L) := fun L hLf ↦ by
      obtain ⟨hLL, huL⟩ := Finset.mem_filter.mp hLf
      let FL_u : Finset (Fin q → ℂ) := (F.filter (· ∈ L)).erase u
      have hmem_FLu : ∀ p ∈ ML L, ∀ r ∈ ({p.1, p.2} : Finset (Fin m)),
          r ∈ FL_u.biUnion classOf := fun p hp r hr ↦ by
        obtain ⟨hpM, hyp1L, hyp2L⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1U, hp1c, hp2U, hp2c, _, _⟩ := hMv.1 p hpM
        have hr_spec : r ∈ U ∧ r ∉ classOf u ∧ y r ∈ L := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact ⟨hp1U, hp1c, hyp1L⟩
          · exact ⟨hp2U, hp2c, hyp2L⟩
        obtain ⟨b, hbF, hrb⟩ := hmem_classOf_rep r hr_spec.1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hrb).2
        have hc0 : c ≠ 0 := fun h0 ↦ hy_ne_zero r hr_spec.1 (by simpa [h0] using hc.symm)
        have hbL : b ∈ L := by
          have h1 := L.smul_mem c⁻¹ hr_spec.2.2
          rwa [← hc, inv_smul_smul₀ hc0] at h1
        have hbu : b ≠ u := fun h ↦ hr_spec.2.1 (h ▸ hrb)
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr
          ⟨hbu, Finset.mem_filter.mpr ⟨hbF, hbL⟩⟩, hrb⟩
      have h2m_le : 2 * (((ML L).card : ℝ) / (m : ℝ)) ≤ ∑ b ∈ FL_u, μ b := by
        have hsub : (ML L).biUnion (fun p ↦ ({p.1, p.2} : Finset (Fin m))) ⊆
            FL_u.biUnion classOf := by
          intro r hr
          obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
          exact hmem_FLu p hp r hrp
        have hcard_lhs : ((ML L).biUnion fun p ↦ ({p.1, p.2} : Finset (Fin m))).card =
            2 * (ML L).card := by
          rw [Finset.card_biUnion]
          · have h2 : ∀ p ∈ ML L, ({p.1, p.2} : Finset (Fin m)).card = 2 := fun p hp ↦ by
              have hpM := (Finset.mem_filter.mp hp).1
              have hne : p.1 ≠ p.2 := fun h ↦
                (hMv.1 p hpM).2.2.2.2.1 (h ▸ Submodule.subset_span rfl)
              exact Finset.card_pair hne
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro p hp q' hq' hpq
            exact hMv.2 p (Finset.mem_filter.mp hp).1 q' (Finset.mem_filter.mp hq').1 hpq
        have hcard_rhs : (FL_u.biUnion classOf).card = ∑ b ∈ FL_u, (classOf b).card :=
          Finset.card_biUnion fun b₁ hb₁ b₂ hb₂ hne ↦
            hclassOf_disj b₁ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb₁)).1
              b₂ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb₂)).1 hne
        have hnat : 2 * (ML L).card ≤ ∑ b ∈ FL_u, (classOf b).card := by
          rw [← hcard_lhs, ← hcard_rhs]
          exact Finset.card_le_card hsub
        have hreal : 2 * ((ML L).card : ℝ) ≤ ∑ b ∈ FL_u, ((classOf b).card : ℝ) := by
          exact_mod_cast hnat
        calc 2 * (((ML L).card : ℝ) / (m : ℝ)) = (2 * ((ML L).card : ℝ)) / (m : ℝ) := by ring
          _ ≤ (∑ b ∈ FL_u, ((classOf b).card : ℝ)) / (m : ℝ) :=
              div_le_div_of_nonneg_right hreal hm_pos.le
          _ = ∑ b ∈ FL_u, μ b := by simp only [μ, Finset.sum_div]
      have hm_sub_le : ∀ b₁ ∈ FL_u,
          ((ML L).card : ℝ) / (m : ℝ) ≤ (∑ c ∈ FL_u, μ c) - μ b₁ := fun b₁ hb₁ ↦ by
        let pick : Fin m × Fin m → Fin m := fun p ↦ if p.1 ∈ classOf b₁ then p.2 else p.1
        have hpick_mem : ∀ p ∈ ML L, pick p ∈ (FL_u.erase b₁).biUnion classOf := fun p hp ↦ by
          have hpM := (Finset.mem_filter.mp hp).1
          have hpick_in_pair : pick p ∈ ({p.1, p.2} : Finset (Fin m)) := by
            dsimp only [pick]
            split_ifs <;> simp
          have hpick_not_b₁ : pick p ∉ classOf b₁ := by
            dsimp only [pick]
            split_ifs with h1
            · intro h2
              have hp1U := (hMv.1 p hpM).1
              obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp h1).2
              obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp h2).2
              have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hy_ne_zero p.1 hp1U (by simpa [h0] using hc₁.symm)
              apply (hMv.1 p hpM).2.2.2.2.1
              refine Submodule.mem_span_singleton.mpr ⟨c₂ * c₁⁻¹, ?_⟩
              calc (c₂ * c₁⁻¹) • y p.1 = c₂ • (c₁⁻¹ • (c₁ • b₁)) := by rw [mul_smul, hc₁]
                _ = c₂ • b₁ := by rw [inv_smul_smul₀ hc₁0]
                _ = y p.2 := hc₂
            · exact h1
          obtain ⟨b, hbFL, hrb⟩ := Finset.mem_biUnion.mp (hmem_FLu p hp (pick p) hpick_in_pair)
          have hbb₁ : b ≠ b₁ := fun h ↦ hpick_not_b₁ (h ▸ hrb)
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hbb₁, hbFL⟩, hrb⟩
        have hpick_inj : Set.InjOn pick (ML L : Set (Fin m × Fin m)) := fun p hp q' hq' hEq ↦ by
          by_contra hpq
          have hdisj := hMv.2 p (Finset.mem_filter.mp hp).1 q' (Finset.mem_filter.mp hq').1 hpq
          have hp_in : pick p ∈ ({p.1, p.2} : Finset (Fin m)) := by
            dsimp only [pick]; split_ifs <;> simp
          have hq_in : pick q' ∈ ({q'.1, q'.2} : Finset (Fin m)) := by
            dsimp only [pick]; split_ifs <;> simp
          exact (Finset.disjoint_left.mp hdisj) hp_in (hEq ▸ hq_in)
        have hcard_pick : (ML L).card ≤ ((FL_u.erase b₁).biUnion classOf).card := by
          calc (ML L).card = ((ML L).image pick).card :=
                (Finset.card_image_of_injOn hpick_inj).symm
            _ ≤ ((FL_u.erase b₁).biUnion classOf).card := Finset.card_le_card (by
                intro r hr
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
                exact hpick_mem p hp)
        have hcard_rhs : ((FL_u.erase b₁).biUnion classOf).card =
            ∑ c ∈ FL_u.erase b₁, (classOf c).card :=
          Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦
            hclassOf_disj c₁
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₁))).1
              c₂
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₂))).1 hne
        rw [hcard_rhs] at hcard_pick
        have hreal : ((ML L).card : ℝ) ≤ ∑ c ∈ FL_u.erase b₁, ((classOf c).card : ℝ) := by
          exact_mod_cast hcard_pick
        calc ((ML L).card : ℝ) / (m : ℝ)
            ≤ (∑ c ∈ FL_u.erase b₁, ((classOf c).card : ℝ)) / (m : ℝ) :=
              div_le_div_of_nonneg_right hreal hm_pos.le
          _ = ∑ c ∈ FL_u.erase b₁, μ c := by simp only [μ, Finset.sum_div]
          _ = (∑ c ∈ FL_u, μ c) - μ b₁ := Finset.sum_erase_eq_sub hb₁
      have hsq_bound : 2 * (((ML L).card : ℝ) / (m : ℝ)) ^ 2 ≤
          ∑ b ∈ FL_u, ∑ c ∈ FL_u.erase b, μ b * μ c :=
        two_mul_sq_le_offDiagSum FL_u μ
          (fun b hb ↦ (hμ_pos b (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1).le)
          (div_nonneg (Nat.cast_nonneg _) hm_pos.le) h2m_le hm_sub_le
      have hsub_ρ : ∑ b ∈ FL_u, ∑ c ∈ FL_u.erase b, μ b * μ c ≤ ρ L := by
        dsimp only [ρ]
        refine (Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase b (Finset.erase_subset u _)) fun c hc _ ↦
            mul_nonneg (hμ_pos b (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1).le
              (hμ_pos c (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1).le).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u _) fun b hb _ ↦
          Finset.sum_nonneg fun c hc ↦
            mul_nonneg (hμ_pos b (Finset.mem_filter.mp hb).1).le
              (hμ_pos c (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1).le
      have h2sq_le : 2 * (((ML L).card : ℝ) / (m : ℝ)) ^ 2 ≤ ρ L := hsq_bound.trans hsub_ρ
      have hnn : 0 ≤ ((ML L).card : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      calc Real.sqrt 2 * (((ML L).card : ℝ) / (m : ℝ))
          = Real.sqrt (2 * (((ML L).card : ℝ) / (m : ℝ)) ^ 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hnn]
        _ ≤ Real.sqrt (ρ L) := Real.sqrt_le_sqrt h2sq_le
    have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsum_ge : Real.sqrt 2 * ((M.card : ℝ) / (m : ℝ)) ≤
        ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L) := by
      rw [hM_part, Finset.mul_sum]
      exact Finset.sum_le_sum fun L hL ↦ hML_bound L hL
    have hprod_gt : δ / 2 < Real.sqrt 2 * ((M.card : ℝ) / (m : ℝ)) := by
      have h1 : (4 / 3 : ℝ) * ((3 / 8) * δ) < Real.sqrt 2 * ((M.card : ℝ) / (m : ℝ)) :=
        mul_lt_mul'' hsqrt2_gt hMc (by norm_num) (by linarith)
      linarith
    exact hprod_gt.trans_le hsum_ge
  have hcov : ∀ u ∈ F, ∃ L ∈ Lines, u ∈ L := fun u huF ↦ by
    by_contra hnone
    push Not at hnone
    have hemp : Lines.filter (fun L ↦ u ∈ L) = ∅ := by
      ext L
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hnone L
    have hgt := hS_gt u huF
    rw [hemp, Finset.sum_empty] at hgt
    linarith
  -- Step 7: apply `finrank_le_of_weighted_lines` with `w _ L _ = √(ρ L)`.
  obtain ⟨deg, hdeg_b, hfin_F⟩ := finrank_le_of_weighted_lines hF0 hF_indep Lines
    (fun L ↦ F.filter (· ∈ L)) (fun _ _ _ ↦ Finset.mem_filter)
    (fun u ↦ Lines.filter (fun L ↦ u ∈ L)) (fun _ _ _ ↦ Finset.mem_filter) hLines_spec
    (fun _ L _ ↦ Real.sqrt (ρ L))
    (fun _ _ L hLL _ _ _ ↦ Real.sqrt_pos.mpr (hρ_pos L hLL)) hcov
  have hfin_F_le : (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin q → ℂ))) : ℝ) ≤
      48 / δ ^ 2 := by
    have hterm_le : ∀ u ∈ F,
        (∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L))⁻¹ ^ 2 *
          ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), (Real.sqrt (ρ L)) ^ 2 / (deg L u : ℝ) ≤
        (4 / δ ^ 2) * ∑ L ∈ Lines.filter (fun L ↦ u ∈ L),
          3 * ρ L / ((F.filter (· ∈ L)).card : ℝ) := fun u huF ↦ by
      have hS_u := hS_gt u huF
      have hinv : (∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L))⁻¹ ≤ (δ / 2)⁻¹ :=
        inv_anti₀ (half_pos hδ0) hS_u.le
      have hinv_nn : 0 ≤ (∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L))⁻¹ :=
        inv_nonneg.mpr ((half_pos hδ0).le.trans hS_u.le)
      have hinv_sq :
          (∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L))⁻¹ ^ 2 ≤ 4 / δ ^ 2 := by
        have h1 : (∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L))⁻¹ ^ 2 ≤
            (δ / 2)⁻¹ ^ 2 := pow_le_pow_left₀ hinv_nn hinv 2
        have h2 : (δ / 2)⁻¹ ^ 2 = 4 / δ ^ 2 := by field_simp; ring
        exact h2 ▸ h1
      have hinner_le :
          ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), (Real.sqrt (ρ L)) ^ 2 / (deg L u : ℝ) ≤
            ∑ L ∈ Lines.filter (fun L ↦ u ∈ L),
              3 * ρ L / ((F.filter (· ∈ L)).card : ℝ) := by
        refine Finset.sum_le_sum fun L hLf ↦ ?_
        obtain ⟨hLL, huL⟩ := Finset.mem_filter.mp hLf
        have hρ0 := (hρ_pos L hLL).le
        rw [Real.sq_sqrt hρ0]
        have h3 := (hLines_spec L hLL).2
        have hdeg3 := (hdeg_b L hLL u huF huL).2
        have hFL_pos : (0 : ℝ) < ((F.filter (· ∈ L)).card : ℝ) := by
          exact_mod_cast (by omega : 0 < _)
        have hdeg_pos : (0 : ℝ) < (deg L u : ℝ) := by exact_mod_cast (by omega : 0 < deg L u)
        have hdeg3_r : ((F.filter (· ∈ L)).card : ℝ) ≤ 3 * (deg L u : ℝ) := by exact_mod_cast hdeg3
        rw [div_le_div_iff₀ hdeg_pos hFL_pos]
        calc ρ L * ((F.filter (· ∈ L)).card : ℝ)
            ≤ ρ L * (3 * (deg L u : ℝ)) := mul_le_mul_of_nonneg_left hdeg3_r hρ0
          _ = 3 * ρ L * (deg L u : ℝ) := by ring
      have hinner_nn : 0 ≤ ∑ L ∈ Lines.filter (fun L ↦ u ∈ L),
          (Real.sqrt (ρ L)) ^ 2 / (deg L u : ℝ) :=
        Finset.sum_nonneg fun L _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      exact mul_le_mul hinv_sq hinner_le hinner_nn (by positivity)
    have hsum_swap :
        ∑ u ∈ F, ∑ L ∈ Lines.filter (fun L ↦ u ∈ L),
          3 * ρ L / ((F.filter (· ∈ L)).card : ℝ) = 3 * ∑ L ∈ Lines, ρ L := by
      have h1 : ∀ u ∈ F,
          ∑ L ∈ Lines.filter (fun L ↦ u ∈ L), 3 * ρ L / ((F.filter (· ∈ L)).card : ℝ) =
            ∑ L ∈ Lines, if u ∈ L then 3 * ρ L / ((F.filter (· ∈ L)).card : ℝ) else 0 :=
        fun _ _ ↦ Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hLL ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h3 := (hLines_spec L hLL).2
      have hne : ((F.filter (· ∈ L)).card : ℝ) ≠ 0 := by exact_mod_cast (by omega : _ ≠ 0)
      field_simp
    calc (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin q → ℂ))) : ℝ)
        ≤ 4 * ∑ u ∈ F, (∑ L ∈ Lines.filter (fun L ↦ u ∈ L), Real.sqrt (ρ L))⁻¹ ^ 2 *
            ∑ L ∈ Lines.filter (fun L ↦ u ∈ L),
              (Real.sqrt (ρ L)) ^ 2 / (deg L u : ℝ) := hfin_F
      _ ≤ 4 * ∑ u ∈ F, (4 / δ ^ 2) * ∑ L ∈ Lines.filter (fun L ↦ u ∈ L),
            3 * ρ L / ((F.filter (· ∈ L)).card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ hterm_le u hu) (by norm_num)
      _ = 4 * ((4 / δ ^ 2) * (3 * ∑ L ∈ Lines, ρ L)) := by
          rw [← Finset.mul_sum, hsum_swap]
      _ ≤ 4 * ((4 / δ ^ 2) * (3 * 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hρ_sum_le (by norm_num)) (by positivity))
            (by norm_num)
      _ = 48 / δ ^ 2 := by ring
  -- Step 8: combine `W` (dim `k₀ ≤ 8 / δ`) and `span F` (dim `≤ 48 / δ^2`).
  let V := Submodule.span ℂ (Set.range x)
  let f : V →ₗ[ℂ] (Fin q → ℂ) := proj.domRestrict V
  have hker_le : Module.finrank ℂ (LinearMap.ker f) ≤ k₀ := by
    let g : LinearMap.ker f →ₗ[ℂ] W :=
      { toFun := fun v ↦ ⟨v.val.val, by
          have h0 : proj v.val.val = 0 := v.property
          exact (Submodule.Quotient.mk_eq_zero W).mp (eQ.injective (by simpa [proj] using h0))⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hg_inj : Function.Injective g := fun v₁ v₂ h ↦
      Subtype.ext (Subtype.ext (congr_arg (fun z : W ↦ z.val) h))
    exact (LinearMap.finrank_le_finrank_of_injective hg_inj).trans hW_dim.le
  have hrange_le : LinearMap.range f ≤ Submodule.span ℂ (F : Set (Fin q → ℂ)) := by
    rintro _ ⟨⟨v, hvV⟩, rfl⟩
    change proj v ∈ Submodule.span ℂ (F : Set (Fin q → ℂ))
    refine Submodule.span_induction
      (p := fun w _ ↦ proj w ∈ Submodule.span ℂ (F : Set (Fin q → ℂ)))
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hvV
    rintro _ ⟨i, rfl⟩
    by_cases hiW : x i ∈ W
    · change y i ∈ _
      rw [(hy_eq_zero_iff i).mpr hiW]
      exact Submodule.zero_mem _
    · have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiW⟩
      obtain ⟨u, huF, hiu⟩ := hmem_classOf_rep i hiU
      have hyi : y i ∈ Submodule.span ℂ ({u} : Set (Fin q → ℂ)) := (Finset.mem_filter.mp hiu).2
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr huF) hyi
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hV_le : Module.finrank ℂ V ≤
      Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin q → ℂ))) + k₀ := by
    have h1 := Submodule.finrank_mono hrange_le
    omega
  have hV_le_r : (Module.finrank ℂ V : ℝ) ≤
      (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin q → ℂ))) : ℝ) + (k₀ : ℝ) := by
    exact_mod_cast hV_le
  have h8_le : 8 / δ ≤ 8 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (pow_pos hδ0 2)]
    calc 8 * δ ^ 2 = (8 * δ) * δ := by ring
      _ ≤ (8 * δ) * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = 8 * δ := by ring
  calc (Module.finrank ℂ V : ℝ)
      ≤ (Module.finrank ℂ (Submodule.span ℂ (F : Set (Fin q → ℂ))) : ℝ) + (k₀ : ℝ) := hV_le_r
    _ ≤ 48 / δ ^ 2 + 8 / δ ^ 2 := add_le_add hfin_F_le (hk₀_bound.trans h8_le)
    _ = 56 / δ ^ 2 := by ring

/-- **Barak–Dvir–Yehudayoff–Wigderson Locally Correctable Code Rank Bound (quadratic form)**:
every `δ`-LCC configuration `x : Fin m → E` (`0 < δ ≤ 1`) over a field `K` of characteristic zero
spans a subspace of dimension at most `56 / δ ^ 2`. -/
theorem barak_dvir_wigderson_yehudayoff_lcc_finrank_le_sq
    {K : Type u} [Field K] [CharZero K] {E : Type v} [AddCommGroup E] [Module K E]
    {m : ℕ} {δ : ℝ} (x : Fin m → E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hLCC : IsDeltaLCCConfig K δ x) :
    (Module.finrank K (Submodule.span K (Set.range x)) : ℝ) ≤ 56 / δ ^ 2 := by
  classical
  let V := Submodule.span K (Set.range x)
  have : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range x)
  let d := Module.finrank K V
  let b : Module.Basis (Fin d) K V := Module.finBasis K V
  let coord : Fin m → Fin d → K := fun i r ↦
    b.repr ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ r
  let S_coord : Finset K := Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.image (coord i)
  let S_rel : Finset K :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).biUnion fun t : Fin m × Fin m × Fin m ↦
      if h : x t.1 ∈ Submodule.span K ({x t.2.1, x t.2.2} : Set E) then
        let ab := Submodule.mem_span_pair.mp h
        {ab.choose, ab.choose_spec.choose}
      else ∅
  obtain ⟨L, hSL, ⟨φ⟩⟩ := exists_subfield_ringHom_complex (S_coord ∪ S_rel)
  have hcoord_mem : ∀ (i : Fin m) (r : Fin d), coord i r ∈ L := fun i r ↦
    hSL (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)))
  let x_C : Fin m → (Fin d → ℂ) := fun i r ↦ φ ⟨coord i r, hcoord_mem i r⟩
  have hLCC_C : IsDeltaLCCConfig ℂ δ x_C := by
    refine isDeltaLCCConfig_iff.mpr ⟨?_, ?_⟩
    · intro i h0
      apply hLCC.ne_zero i
      have hrepr : b.repr ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ = 0 := by
        ext r
        have hr := congr_fun h0 r
        have hL0 : (⟨coord i r, hcoord_mem i r⟩ : L) = 0 := φ.injective (by simpa [x_C] using hr)
        exact congr_arg Subtype.val hL0
      have hsub : (⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ : V) = 0 :=
        b.repr.injective (by simpa using hrepr)
      exact congr_arg Subtype.val hsub
    · intro i Γ hΓ
      obtain ⟨j, hjΓ, k, hkΓ, hspan⟩ := hLCC.exists_mem_span i hΓ
      refine ⟨j, hjΓ, k, hkΓ, ?_⟩
      let ab := Submodule.mem_span_pair.mp hspan
      let α := ab.choose
      let β := ab.choose_spec.choose
      have hab : α • x j + β • x k = x i := ab.choose_spec.choose_spec
      have hαL : α ∈ L := hSL (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(i, j, k), by simp, by simp [hspan, α]⟩)))
      have hβL : β ∈ L := hSL (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(i, j, k), by simp, by simp [hspan, β]⟩)))
      refine Submodule.mem_span_pair.mpr ⟨φ ⟨α, hαL⟩, φ ⟨β, hβL⟩, ?_⟩
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x_C, ← map_mul, ← map_add]
      congr 1
      apply Subtype.ext
      change α * coord j r + β * coord k r = coord i r
      have hsub_eq :
          α • (⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩ : V) +
          β • (⟨x k, Submodule.subset_span (Set.mem_range_self k)⟩ : V) =
          ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ := Subtype.ext hab
      have hrepr := congr_arg (fun z : V ↦ b.repr z r) hsub_eq
      simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hrepr
      simpa [coord] using hrepr
  -- Show `d ≤ finrank ℂ (span ℂ (Set.range x_C))` by lifting a basis from `Set.range x`.
  obtain ⟨s, hsR, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range x)
  have hs_fin : s.Finite := (Set.finite_range x).subset hsR
  let B := hs_fin.toFinset
  have hBcard : B.card = d := by
    have hBspan : Submodule.span K (B : Set E) = V := by
      simpa [V, B, hs_fin.coe_toFinset] using hs_span
    have hliB : LinearIndependent K (fun v : B ↦ (v : E)) :=
      hs_li.comp (fun v : B ↦ ⟨v.val, hs_fin.mem_toFinset.mp v.property⟩)
        (fun v₁ v₂ h ↦ Subtype.ext (congr_arg (fun z : s ↦ z.val) h))
    have hrng : Set.range (fun v : B ↦ (v : E)) = (B : Set E) := Subtype.range_coe
    rw [← Fintype.card_coe, ← finrank_span_eq_card hliB, hrng, hBspan]
  let eB : Fin d ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
  have hidx_ex : ∀ r : Fin d, ∃ i : Fin m, x i = (eB r).val := fun r ↦
    hsR (hs_fin.mem_toFinset.mp (eB r).property)
  choose idx hidx using hidx_ex
  let M_L : Matrix (Fin d) (Fin d) L := Matrix.of fun r c ↦ ⟨coord (idx r) c, hcoord_mem (idx r) c⟩
  have hML_det : M_L.det ≠ 0 := by
    intro h0
    have hMK_det : (M_L.map L.subtype).det = 0 := by
      have h := RingHom.map_det L.subtype M_L
      simpa [RingHom.mapMatrix_apply, h0] using h.symm
    have hli_row : LinearIndependent K (M_L.map L.subtype).row := by
      have hli_V : LinearIndependent K (fun r : Fin d ↦
          (⟨x (idx r), Submodule.subset_span (Set.mem_range_self (idx r))⟩ : V)) := by
        have hli_e : LinearIndependent K (fun r : Fin d ↦ x (idx r)) := by
          have h1 : LinearIndependent K (fun r : Fin d ↦ (eB r).val) :=
            hs_li.comp (fun r : Fin d ↦ ⟨(eB r).val, hs_fin.mem_toFinset.mp (eB r).property⟩)
              (fun r₁ r₂ h ↦ eB.injective (Subtype.ext (congr_arg (fun z : s ↦ z.val) h)))
          convert h1 using 1
          ext r
          exact hidx r
        exact hli_e.of_comp V.subtype
      have h1 := hli_V.map' (b.repr : V →ₗ[K] (Fin d →₀ K)) (LinearEquiv.ker _)
      have h2 := h1.map' (Finsupp.linearEquivFunOnFinite K K (Fin d) :
        (Fin d →₀ K) →ₗ[K] (Fin d → K)) (LinearEquiv.ker _)
      convert h2 using 1
      ext r c
      simp [M_L, coord]
    have hdet_t : (M_L.map L.subtype)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_t
    have hsum0 : ∑ r : Fin d, v r • (M_L.map L.subtype).row r = 0 := by
      ext c
      have hc := congr_fun hMv c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
      calc ∑ r : Fin d, v r * (M_L.map L.subtype) r c
          = ∑ r : Fin d, (M_L.map L.subtype) r c * v r :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = 0 := hc
    exact hv0 (funext (Fintype.linearIndependent_iff.mp hli_row v hsum0))
  have hMC_det : (M_L.map φ).det ≠ 0 := by
    have h := RingHom.map_det φ M_L
    simp only [RingHom.mapMatrix_apply] at h
    rw [← h]
    exact fun h0 ↦ hML_det (φ.injective (by simpa using h0))
  have hMC_li : LinearIndependent ℂ (M_L.map φ).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero hMC_det
  have hMC_sub : Set.range (M_L.map φ).row ⊆ Set.range x_C := by
    rintro _ ⟨r, rfl⟩
    refine ⟨idx r, ?_⟩
    ext c
    simp [M_L, x_C]
  have hd_le_C : d ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range x_C)) := by
    calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (M_L.map φ).row)) :=
          (finrank_span_eq_card hMC_li).symm
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range x_C)) :=
          Submodule.finrank_mono (Submodule.span_mono hMC_sub)
  have hd_le_real : (d : ℝ) ≤ (Module.finrank ℂ (Submodule.span ℂ (Set.range x_C)) : ℝ) := by
    exact_mod_cast hd_le_C
  exact hd_le_real.trans (lcc_complex hδ0 hδ1 hLCC_C)

/-- **Barak–Dvir–Yehudayoff–Wigderson Locally Correctable Code Rank Bound** (B. Barak, Z. Dvir,
A. Yehudayoff, and A. Wigderson, "Rank bounds for design matrices with applications to
combinatorial geometry and locally correctable codes", *Proceedings of the 43rd Annual ACM
Symposium on Theory of Computing (STOC 2011)*, pp. 519–528, Theorem 7.6,
doi:10.1145/1993636.1993705; *PNAS* 110 (2013), pp. 1625–1629, doi:10.1073/pnas.1208009110):
there exists a universal constant `C > 0` such that every `δ`-LCC configuration `x : Fin m → E`
(`0 < δ ≤ 1`) over a field `K` of characteristic zero spans a subspace of dimension at most
`C / δ ^ 9`. -/
theorem barak_dvir_wigderson_yehudayoff_lcc_finrank_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [CharZero K] {E : Type v} [AddCommGroup E] [Module K E]
        {m : ℕ} {δ : ℝ} (x : Fin m → E),
        0 < δ → δ ≤ 1 → IsDeltaLCCConfig K δ x →
        (Module.finrank K (Submodule.span K (Set.range x)) : ℝ) ≤ C / δ ^ 9 := by
  refine ⟨56, by norm_num, ?_⟩
  intro K _ _ E _ _ m δ x hδ0 hδ1 hLCC
  have hsq := barak_dvir_wigderson_yehudayoff_lcc_finrank_le_sq x hδ0 hδ1 hLCC
  have hpow : δ ^ 9 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
  exact hsq.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ0 9) hpow)

end LCCRank

end PaperLib.Configuration
