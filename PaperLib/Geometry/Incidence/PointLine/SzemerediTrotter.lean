/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Incidence.PointLine.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szemerédi–Trotter Planar Incidence, Rich Lines, and $L^2$ Moment Bounds

Transfers the Szemerédi–Trotter point–line incidence theorem (proved under standard Lean axioms in
`PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter`) to arbitrary $2$-dimensional real
vector spaces, and derives $k$-rich line estimates, $k = 1$ infinitude witnesses, summation-by-parts
$L^2$ moment bounds, and standard square-grid witnesses:

- **Arbitrary $2$-dimensional real planes**:
  `AffineSubspace.incidences_le_szemerediTrotter` and
  `AffineSubspace.incidences_le_four_mul_szemerediTrotter`.
- **Rich-line bounds and $k = 1$ obstruction**:
  `AffineSubspace.card_richLinesFinset_le_szemerediTrotter`,
  `AffineSubspace.ncard_richLines_le_szemerediTrotter`, and
  `AffineSubspace.infinite_richLines_singleton_zero_one`.
- **Summation-by-parts $L^2$ moment truncation**:
  `AffineSubspace.sum_sq_card_exactRichLinesFinset_lt_szemerediTrotter`.
- **Square-grid configuration witnesses**:
  `AffineSubspace.gridPoints`, `AffineSubspace.gridLines`, and
  `AffineSubspace.incidences_gridPoints_gridLines`.

## Main declarations

- `AffineSubspace.incidences_le_szemerediTrotter`,
  `AffineSubspace.incidences_le_four_mul_szemerediTrotter`.
- `AffineSubspace.card_richLinesFinset_le_szemerediTrotter`,
  `AffineSubspace.ncard_richLines_le_szemerediTrotter`,
  `AffineSubspace.infinite_richLines_singleton_zero_one`.
- `AffineSubspace.sum_sq_card_exactRichLinesFinset_lt_szemerediTrotter`.
- `AffineSubspace.gridPt`, `AffineSubspace.horizGridLine`, `AffineSubspace.vertGridLine`,
  `AffineSubspace.gridPt_def`, `AffineSubspace.horizGridLine_def`,
  `AffineSubspace.vertGridLine_def`, `AffineSubspace.isLine_horizGridLine`,
  `AffineSubspace.isLine_vertGridLine`, `AffineSubspace.mem_horizGridLine_iff`,
  `AffineSubspace.mem_vertGridLine_iff`, `AffineSubspace.gridPoints`, `AffineSubspace.gridLines`,
  `AffineSubspace.gridPoints_def`, `AffineSubspace.gridLines_def`,
  `AffineSubspace.mem_gridPoints_iff`, `AffineSubspace.mem_gridLines_iff`,
  `AffineSubspace.card_gridPoints`, `AffineSubspace.card_gridLines`,
  `AffineSubspace.isLine_mem_gridLines`, `AffineSubspace.pointCount_gridPoints_mem_gridLines`,
  `AffineSubspace.incidences_gridPoints_gridLines`, `AffineSubspace.gridPt_apply_zero`,
  `AffineSubspace.gridPt_apply_one`, `AffineSubspace.gridPoints_zero`,
  `AffineSubspace.gridLines_zero`.

## References

* Ben Lund, Thang Pham, Vu Thi Huong Thu, *Radial projection theorems in finite spaces*,
  arXiv:2205.07431 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace AffineSubspace

/-! ### 1. Szemerédi–Trotter Theorem on Arbitrary Real Planes -/

section PlanarSzemerediTrotter

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Szemerédi–Trotter planar incidence theorem**: on any `2`-dimensional real vector space `V`,
every finite point set `P` and finite set `L` of affine lines in `V` satisfy
`incidences P L ≤ 4 * |P| ^ (2/3) * |L| ^ (2/3) + 4 * |P| + |L|`. -/
theorem incidences_le_szemerediTrotter (hdim : Module.finrank ℝ V = 2) (P : Finset V)
    {L : Finset (AffineSubspace ℝ V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤
      4 * (P.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
        4 * (P.card : ℝ) + (L.card : ℝ) := by
  classical
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let eL : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofFinrankEq V (EuclideanSpace ℝ (Fin 2)) (hdim.trans hE2.symm)
  let e : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := eL.toAffineEquiv
  let P' : Finset (EuclideanSpace ℝ (Fin 2)) := P.map e.toEquiv.toEmbedding
  let fL : AffineSubspace ℝ V ↪ AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun ℓ ↦ ℓ.map e.toAffineMap, AffineSubspace.map_injective e.injective⟩
  let L' := L.map fL
  have hinc : incidences P L = pointLineIncidences P' L' := by
    rw [← incidences_map_affineEquiv e P L, incidences_eq_card_filter_product,
      pointLineIncidences_def]
  have hL' : ∀ ℓ' ∈ L', Module.finrank ℝ ℓ'.direction = 1 := by
    intro ℓ' hℓ'
    rcases Finset.mem_map.mp hℓ' with ⟨ℓ, hℓ, rfl⟩
    exact ((isLine_map_affineEquiv e ℓ).mpr (hL ℓ hℓ)).finrank_direction
  have hPcard : P'.card = P.card := Finset.card_map _
  have hLcard : L'.card = L.card := Finset.card_map _
  simpa only [hinc, hPcard, hLcard] using pointLineIncidences_le_szemerediTrotter P' L' hL'

/-- Symmetrized **Szemerédi–Trotter planar incidence bound**:
`incidences P L ≤ 4 * (|P| ^ (2/3) * |L| ^ (2/3) + |P| + |L|)`. -/
theorem incidences_le_four_mul_szemerediTrotter (hdim : Module.finrank ℝ V = 2) (P : Finset V)
    {L : Finset (AffineSubspace ℝ V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤
      4 * ((P.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
        (P.card : ℝ) + (L.card : ℝ)) := by
  have h := incidences_le_szemerediTrotter hdim P hL
  linarith [show (0 : ℝ) ≤ (L.card : ℝ) from Nat.cast_nonneg _]

end PlanarSzemerediTrotter

/-! ### 2. Rich-Line Bounds, $k = 1$ Obstruction, and $L^2$ Moment Truncation -/

section RichLinesAndMoments

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For every integer `k ≥ 2`, a finite point set `P` in a `2`-dimensional real vector space has
at most `4096 * (|P| ^ 2 * k ^ (-3) + |P| * k⁻¹)` `k`-rich affine lines. -/
theorem card_richLinesFinset_le_szemerediTrotter (hdim : Module.finrank ℝ V = 2) (P : Finset V)
    {k : ℕ} (hk : 2 ≤ k) :
    ((richLinesFinset ℝ P k).card : ℝ) ≤
      4096 * ((P.card : ℝ) ^ 2 * (k : ℝ) ^ (-3 : ℝ) + (P.card : ℝ) * (k : ℝ)⁻¹) := by
  let L := richLinesFinset ℝ P k
  have hL : ∀ ℓ ∈ L, ℓ.IsLine := fun ℓ hℓ ↦ ((mem_richLinesFinset_iff ℝ P k ℓ).mp hℓ).1
  have hrich : ∀ ℓ ∈ L, k ≤ ℓ.pointCount P :=
    fun ℓ hℓ ↦ ((mem_richLinesFinset_iff ℝ P k ℓ).mp hℓ).2.2
  have hinc_ge : (k : ℝ) * (L.card : ℝ) ≤ (incidences P L : ℝ) := by
    have hnat : k * L.card ≤ incidences P L := by
      calc k * L.card = ∑ _ℓ ∈ L, k := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ incidences P L := by rw [incidences_def]; exact Finset.sum_le_sum hrich
    exact_mod_cast hnat
  have hst := incidences_le_szemerediTrotter hdim P hL
  set n : ℝ := (P.card : ℝ)
  set m : ℝ := (L.card : ℝ)
  set kr : ℝ := (k : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hkr2 : (2 : ℝ) ≤ kr := by
    change (2 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  have hkpos : 0 < kr := by linarith
  have hkm : kr * m ≤ 4 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) + 4 * n + m :=
    hinc_ge.trans hst
  have hhalf : (kr / 2) * m ≤ 4 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) + 4 * n := by
    have hk_half : kr / 2 ≤ kr - 1 := by linarith
    calc (kr / 2) * m
        ≤ (kr - 1) * m := mul_le_mul_of_nonneg_right hk_half hm
      _ = kr * m - m := by ring
      _ ≤ 4 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) + 4 * n := by linarith
  have hterm1 : 0 ≤ n ^ 2 * kr ^ (-3 : ℝ) := by positivity
  have hterm2 : 0 ≤ n * kr⁻¹ := by positivity
  by_cases hdom : 4 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) ≤ 4 * n
  · have hm_le : m ≤ 16 * n * kr⁻¹ := by
      have h1 : kr * m ≤ 16 * n := by linarith
      calc m = (kr * m) * kr⁻¹ := by field_simp [hkpos.ne']
        _ ≤ (16 * n) * kr⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hkpos.le)
        _ = 16 * n * kr⁻¹ := by ring
    nlinarith
  · push Not at hdom
    rcases eq_or_lt_of_le hm with hm0 | hmpos
    · rw [← hm0]
      positivity
    · have hkm_le : kr * m ≤ 16 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) := by linarith
      have hcube : (kr * m) ^ 3 ≤ (16 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hkm_le 3
      have hP3 : (n ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = n ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
        norm_num
      have hM3 : (m ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = m ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
        norm_num
      have hrhs3 :
          (16 * n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)) ^ 3 = 4096 * n ^ 2 * m ^ 2 := by
        rw [mul_pow, mul_pow, hP3, hM3]
        norm_num
      rw [hrhs3] at hcube
      have hm_cubed : kr ^ 3 * m * m ^ 2 ≤ (4096 * n ^ 2) * m ^ 2 := by
        nlinarith [show (kr * m) ^ 3 = kr ^ 3 * m * m ^ 2 by ring]
      have hkm_bound : kr ^ 3 * m ≤ 4096 * n ^ 2 :=
        le_of_mul_le_mul_right hm_cubed (pow_pos hmpos 2)
      have hm_le : m ≤ 4096 * (n ^ 2 * kr ^ (-3 : ℝ)) := by
        have hkpow : kr ^ (-3 : ℝ) = (kr ^ 3)⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hkpos.le,
            Real.rpow_natCast]
        rw [hkpow]
        calc m = (kr ^ 3 * m) * (kr ^ 3)⁻¹ := by field_simp [(pow_pos hkpos 3).ne']
          _ ≤ (4096 * n ^ 2) * (kr ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_right hkm_bound (inv_nonneg.mpr (pow_nonneg hkpos.le 3))
          _ = 4096 * (n ^ 2 * (kr ^ 3)⁻¹) := by ring
      linarith

/-- Set-cardinality form of the Szemerédi–Trotter `k`-rich line bound (`k ≥ 2`). -/
theorem ncard_richLines_le_szemerediTrotter (hdim : Module.finrank ℝ V = 2) (P : Finset V)
    {k : ℕ} (hk : 2 ≤ k) :
    ((richLines ℝ P k).ncard : ℝ) ≤
      4096 * ((P.card : ℝ) ^ 2 * (k : ℝ) ^ (-3 : ℝ) + (P.card : ℝ) * (k : ℝ)⁻¹) := by
  rw [ncard_richLines_eq_card_richLinesFinset ℝ P hk]
  exact card_richLinesFinset_le_szemerediTrotter hdim P hk

/-- Hypothesis-sharpness counterexample for `k ≥ 2`: at `k = 1` and `P = {0} ⊂ ℝ^2`, the set
`richLines ℝ P 1` of affine lines meeting `{0}` is infinite. -/
theorem infinite_richLines_singleton_zero_one :
    (richLines ℝ ({0} : Finset (EuclideanSpace ℝ (Fin 2))) 1).Infinite := by
  let f : ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![1, m]]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m₁ m₂ heq
    have hv1 : WithLp.toLp 2 ![1, m₁] ∈ f m₂ := by
      rw [← heq]
      exact right_mem_affineSpan_pair ℝ _ _
    have hdir : WithLp.toLp 2 ![1, m₁] ∈ (f m₂).direction := by
      have := AffineSubspace.vsub_mem_direction hv1 (left_mem_affineSpan_pair ℝ _ _)
      simpa [f] using this
    rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht
    have ht1 : t = -1 := by linarith [show -t = 1 by simpa using h0]
    have hm_eq : -(t * m₂) = m₁ := by simpa using h1
    rw [ht1] at hm_eq
    linarith
  · intro m
    rw [mem_richLines_iff]
    refine ⟨isLine_affineSpan_pair ?_, ?_⟩
    · intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
      simp at this
    · classical
      rw [pointCount_def, Finset.one_le_card]
      exact ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_singleton_self _, left_mem_affineSpan_pair ℝ _ _⟩⟩

private theorem sum_inv_mul_pred_eq {A : ℕ} (hA : 1 ≤ A) :
    ∀ B : ℕ, A ≤ B →
      ∑ k ∈ Finset.Icc (A + 1) B, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ = (A : ℝ)⁻¹ - (B : ℝ)⁻¹ := by
  refine Nat.le_induction ?_ ?_
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A), Finset.sum_empty, sub_self]
  · intro b hab ih
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hab), ih]
    have hb0 : (b : ℝ) ≠ 0 := by
      have : 1 ≤ b := hA.trans hab
      exact_mod_cast (by omega : b ≠ 0)
    have hb1 : (b : ℝ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero b)
    have hsub : ((b : ℝ) + 1 - 1) = (b : ℝ) := by ring
    rw [Nat.cast_succ, hsub]
    field_simp [hb0, hb1]
    ring

/-- **Szemerédi–Trotter $L^2$ rich-line moment truncation**: for every `ε > 0`, there exist
constants `c₁ ≥ 2` and `0 < c₂ < 1` (depending only on `ε`) such that for every nonempty finite
point set `E` in any `2`-dimensional real vector space,
`∑ k ∈ Icc c₁ ⌊c₂ * |E|⌋₊, k ^ 2 * |exactRichLinesFinset ℝ E k| < ε * |E| ^ 2`. -/
theorem sum_sq_card_exactRichLinesFinset_lt_szemerediTrotter (hdim : Module.finrank ℝ V = 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₁ : ℕ) (c₂ : ℝ), 2 ≤ c₁ ∧ 0 < c₂ ∧ c₂ < 1 ∧
      ∀ E : Finset V, E.Nonempty →
        ∑ k ∈ Finset.Icc c₁ ⌊c₂ * (E.card : ℝ)⌋₊,
            (k : ℝ) ^ 2 * ((exactRichLinesFinset ℝ E k).card : ℝ) <
          ε * (E.card : ℝ) ^ 2 := by
  let c₁ : ℕ := Nat.ceil (25000 / ε) + 2
  let c₂ : ℝ := min (1 / 2 : ℝ) (ε / 25000)
  have hc₁ : 2 ≤ c₁ := by omega
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂_lt : c₂ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨c₁, c₂, hc₁, hc₂_pos, hc₂_lt, ?_⟩
  intro E hE
  set N : ℝ := (E.card : ℝ)
  set B : ℕ := ⌊c₂ * N⌋₊
  have hN1 : 1 ≤ N := by
    change (1 : ℝ) ≤ (E.card : ℝ)
    exact_mod_cast hE.card_pos
  have hNpos : 0 < N := by linarith
  by_cases hAB : c₁ ≤ B
  · have hAbel := sum_sq_card_exactRichLinesFinset_le ℝ E hAB
    have hA_term :
        (c₁ : ℝ) ^ 2 * ((richLinesFinset ℝ E c₁).card : ℝ) ≤
          4096 * N ^ 2 * (c₁ : ℝ)⁻¹ + 4096 * (c₁ : ℝ) * N := by
      have hA := card_richLinesFinset_le_szemerediTrotter hdim E hc₁
      have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
      have hc₁_rpow : (c₁ : ℝ) ^ 2 * (c₁ : ℝ) ^ (-3 : ℝ) = (c₁ : ℝ)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc₁_pos.le,
          Real.rpow_natCast]
        field_simp [hc₁_pos.ne']
      calc (c₁ : ℝ) ^ 2 * ((richLinesFinset ℝ E c₁).card : ℝ)
          ≤ (c₁ : ℝ) ^ 2 *
              (4096 * (N ^ 2 * (c₁ : ℝ) ^ (-3 : ℝ) + N * (c₁ : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hA (sq_nonneg _)
        _ = 4096 * N ^ 2 * ((c₁ : ℝ) ^ 2 * (c₁ : ℝ) ^ (-3 : ℝ)) +
              4096 * N * ((c₁ : ℝ) ^ 2 * (c₁ : ℝ)⁻¹) := by ring
        _ = 4096 * N ^ 2 * (c₁ : ℝ)⁻¹ + 4096 * (c₁ : ℝ) * N := by
            rw [hc₁_rpow]
            field_simp [hc₁_pos.ne']
    have hsum_term :
        ∑ k ∈ Finset.Icc (c₁ + 1) B, 2 * (k : ℝ) * ((richLinesFinset ℝ E k).card : ℝ) ≤
          8192 * N ^ 2 * (c₁ : ℝ)⁻¹ + 8192 * (B : ℝ) * N := by
      have hpoint : ∀ k ∈ Finset.Icc (c₁ + 1) B,
          2 * (k : ℝ) * ((richLinesFinset ℝ E k).card : ℝ) ≤
            8192 * N ^ 2 * ((k : ℝ) * ((k : ℝ) - 1))⁻¹ + 8192 * N := by
        intro k hkmem
        have hk_ge : c₁ + 1 ≤ k := (Finset.mem_Icc.mp hkmem).1
        have hk2 : 2 ≤ k := by omega
        have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
        have hk_bound := card_richLinesFinset_le_szemerediTrotter hdim E hk2
        have hk_rpow : (k : ℝ) * (k : ℝ) ^ (-3 : ℝ) ≤ ((k : ℝ) * ((k : ℝ) - 1))⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hkpos.le,
            Real.rpow_natCast]
          have heq : (k : ℝ) * ((k : ℝ) ^ 3)⁻¹ = ((k : ℝ) * (k : ℝ))⁻¹ := by
            field_simp [hkpos.ne']
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          rw [heq]
          exact inv_anti₀ (mul_pos hkpos hk1) (mul_le_mul_of_nonneg_left (by linarith) hkpos.le)
        calc 2 * (k : ℝ) * ((richLinesFinset ℝ E k).card : ℝ)
            ≤ 2 * (k : ℝ) *
                (4096 * (N ^ 2 * (k : ℝ) ^ (-3 : ℝ) + N * (k : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hk_bound (by positivity)
          _ = 8192 * N ^ 2 * ((k : ℝ) * (k : ℝ) ^ (-3 : ℝ)) +
                8192 * N * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
          _ ≤ 8192 * N ^ 2 * ((k : ℝ) * ((k : ℝ) - 1))⁻¹ + 8192 * N * 1 := by
              rw [mul_inv_cancel₀ hkpos.ne']
              exact add_le_add (mul_le_mul_of_nonneg_left hk_rpow (by positivity)) le_rfl
          _ = 8192 * N ^ 2 * ((k : ℝ) * ((k : ℝ) - 1))⁻¹ + 8192 * N := by ring
      have htel :
          ∑ k ∈ Finset.Icc (c₁ + 1) B, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ ≤ (c₁ : ℝ)⁻¹ := by
        rw [sum_inv_mul_pred_eq (by omega : 1 ≤ c₁) B hAB]
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hconst : ∑ _k ∈ Finset.Icc (c₁ + 1) B, 8192 * N ≤ 8192 * (B : ℝ) * N := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hsub : ((B + 1 - (c₁ + 1) : ℕ) : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast (show B + 1 - (c₁ + 1) ≤ B by omega)
        calc ((B + 1 - (c₁ + 1) : ℕ) : ℝ) * (8192 * N)
            ≤ (B : ℝ) * (8192 * N) := mul_le_mul_of_nonneg_right hsub (by positivity)
          _ = 8192 * (B : ℝ) * N := by ring
      calc ∑ k ∈ Finset.Icc (c₁ + 1) B, 2 * (k : ℝ) * ((richLinesFinset ℝ E k).card : ℝ)
          ≤ ∑ k ∈ Finset.Icc (c₁ + 1) B,
              (8192 * N ^ 2 * ((k : ℝ) * ((k : ℝ) - 1))⁻¹ + 8192 * N) :=
            Finset.sum_le_sum hpoint
        _ = 8192 * N ^ 2 * ∑ k ∈ Finset.Icc (c₁ + 1) B, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ +
              ∑ _k ∈ Finset.Icc (c₁ + 1) B, 8192 * N := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 8192 * N ^ 2 * (c₁ : ℝ)⁻¹ + 8192 * (B : ℝ) * N :=
            add_le_add (mul_le_mul_of_nonneg_left htel (by positivity)) hconst
    have hB_le : (B : ℝ) ≤ c₂ * N := Nat.floor_le (by positivity)
    have hc₁_le_B : (c₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
    have hc₁_inv : (c₁ : ℝ)⁻¹ ≤ ε / 25000 := by
      have hceil : 25000 / ε ≤ (c₁ : ℝ) := by
        have h1 : 25000 / ε ≤ (Nat.ceil (25000 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (25000 / ε) : ℝ) ≤ (c₁ : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (25000 / ε) ≤ c₁)
        exact h1.trans h2
      have hinv := inv_anti₀ (by positivity : 0 < 25000 / ε) hceil
      rwa [inv_div] at hinv
    have hc₂_le : c₂ ≤ ε / 25000 := min_le_right _ _
    have hAB_N : (c₁ : ℝ) * N ≤ c₂ * N ^ 2 := by
      nlinarith [hc₁_le_B.trans hB_le]
    have hBN : (B : ℝ) * N ≤ c₂ * N ^ 2 := by nlinarith [hB_le]
    have htotal :
        ∑ k ∈ Finset.Icc c₁ B, (k : ℝ) ^ 2 * ((exactRichLinesFinset ℝ E k).card : ℝ) ≤
          (12288 * (c₁ : ℝ)⁻¹ + 12288 * c₂) * N ^ 2 := by
      calc ∑ k ∈ Finset.Icc c₁ B, (k : ℝ) ^ 2 * ((exactRichLinesFinset ℝ E k).card : ℝ)
          ≤ (c₁ : ℝ) ^ 2 * ((richLinesFinset ℝ E c₁).card : ℝ) +
              ∑ k ∈ Finset.Icc (c₁ + 1) B, 2 * (k : ℝ) * ((richLinesFinset ℝ E k).card : ℝ) :=
            hAbel
        _ ≤ (4096 * N ^ 2 * (c₁ : ℝ)⁻¹ + 4096 * (c₁ : ℝ) * N) +
              (8192 * N ^ 2 * (c₁ : ℝ)⁻¹ + 8192 * (B : ℝ) * N) :=
            add_le_add hA_term hsum_term
        _ ≤ (4096 * N ^ 2 * (c₁ : ℝ)⁻¹ + 4096 * (c₂ * N ^ 2)) +
              (8192 * N ^ 2 * (c₁ : ℝ)⁻¹ + 8192 * (c₂ * N ^ 2)) := by
            linarith
        _ = (12288 * (c₁ : ℝ)⁻¹ + 12288 * c₂) * N ^ 2 := by ring
    have hcoeff : 12288 * (c₁ : ℝ)⁻¹ + 12288 * c₂ < ε := by linarith
    exact htotal.trans_lt (mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hNpos))
  · push Not at hAB
    rw [Finset.Icc_eq_empty_of_lt hAB, Finset.sum_empty]
    positivity

end RichLinesAndMoments

/-! ### 3. Square-Grid Witness Configuration in $\mathbb{R}^2$ -/

section GridWitness

/-- Integer lattice point `(i, j)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPt (i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), (j : ℝ)]

/-- Horizontal grid line `y = j` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def horizGridLine (j : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, gridPt 0 j, gridPt 1 j]

/-- Vertical grid line `x = i` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vertGridLine (i : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, gridPt i 0, gridPt i 1]

private lemma gridPt_ne_horiz (j : ℕ) : gridPt 0 j ≠ gridPt 1 j := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp [gridPt] at this

private lemma gridPt_ne_vert (i : ℕ) : gridPt i 0 ≠ gridPt i 1 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  simp [gridPt] at this

/-- Unfolding lemma for `AffineSubspace.gridPt`. -/
theorem gridPt_def (i j : ℕ) : gridPt i j = WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] := by rfl

/-- Unfolding lemma for `AffineSubspace.horizGridLine`. -/
theorem horizGridLine_def (j : ℕ) : horizGridLine j = line[ℝ, gridPt 0 j, gridPt 1 j] := by rfl

/-- Unfolding lemma for `AffineSubspace.vertGridLine`. -/
theorem vertGridLine_def (i : ℕ) : vertGridLine i = line[ℝ, gridPt i 0, gridPt i 1] := by rfl

/-- Every horizontal grid line `horizGridLine j` is an affine line. -/
theorem isLine_horizGridLine (j : ℕ) : (horizGridLine j).IsLine :=
  isLine_affineSpan_pair (gridPt_ne_horiz j)

/-- Every vertical grid line `vertGridLine i` is an affine line. -/
theorem isLine_vertGridLine (i : ℕ) : (vertGridLine i).IsLine :=
  isLine_affineSpan_pair (gridPt_ne_vert i)

/-- Membership characterization for `AffineSubspace.horizGridLine`. -/
@[simp, grind =]
theorem mem_horizGridLine_iff (j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ horizGridLine j ↔ p 1 = (j : ℝ) := by
  constructor
  · intro hp
    have hdir := AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair ℝ (gridPt 0 j) _)
    rw [horizGridLine, direction_affineSpan, vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht
    simp [gridPt] at h1
    linarith
  · intro hp1
    have hsub : p -ᵥ gridPt 0 j = (-p 0) • (gridPt 0 j -ᵥ gridPt 1 j) := by
      ext k
      fin_cases k <;> simp [gridPt, hp1]
    rw [horizGridLine, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ (gridPt 0 j) _) p,
      direction_affineSpan, vectorSpan_pair, hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Membership characterization for `AffineSubspace.vertGridLine`. -/
@[simp, grind =]
theorem mem_vertGridLine_iff (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ vertGridLine i ↔ p 0 = (i : ℝ) := by
  constructor
  · intro hp
    have hdir := AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair ℝ (gridPt i 0) _)
    rw [vertGridLine, direction_affineSpan, vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ht
    simp [gridPt] at h0
    linarith
  · intro hp0
    have hsub : p -ᵥ gridPt i 0 = (-p 1) • (gridPt i 0 -ᵥ gridPt i 1) := by
      ext k
      fin_cases k <;> simp [gridPt, hp0]
    rw [vertGridLine, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ (gridPt i 0) _) p,
      direction_affineSpan, vectorSpan_pair, hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma horizGridLine_injective : Function.Injective horizGridLine := by
  intro j₁ j₂ h
  have hmem : gridPt 0 j₁ ∈ horizGridLine j₂ := by
    rw [← h]
    exact left_mem_affineSpan_pair ℝ _ _
  have hmem' : (j₁ : ℝ) = (j₂ : ℝ) := by
    simpa [gridPt] using (mem_horizGridLine_iff j₂ (gridPt 0 j₁)).mp hmem
  exact Nat.cast_injective hmem'

private lemma vertGridLine_injective : Function.Injective vertGridLine := by
  intro i₁ i₂ h
  have hmem : gridPt i₁ 0 ∈ vertGridLine i₂ := by
    rw [← h]
    exact left_mem_affineSpan_pair ℝ _ _
  have hmem' : (i₁ : ℝ) = (i₂ : ℝ) := by
    simpa [gridPt] using (mem_vertGridLine_iff i₂ (gridPt i₁ 0)).mp hmem
  exact Nat.cast_injective hmem'

private lemma horizGridLine_ne_vertGridLine (j i : ℕ) : horizGridLine j ≠ vertGridLine i := by
  intro h
  have h0 : gridPt 0 j ∈ vertGridLine i := h ▸ (mem_horizGridLine_iff j (gridPt 0 j)).mpr (by
    simp [gridPt])
  have h1 : gridPt 1 j ∈ vertGridLine i := h ▸ (mem_horizGridLine_iff j (gridPt 1 j)).mpr (by
    simp [gridPt])
  rw [mem_vertGridLine_iff] at h0 h1
  simp [gridPt] at h0 h1
  linarith

/-- Standard `m × m` integer grid `{0, ..., m - 1}^2` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoints (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Ico 0 m ×ˢ Finset.Ico 0 m).image fun ij ↦ gridPt ij.1 ij.2

/-- The family of `2 * m` horizontal and vertical grid lines supporting `gridPoints m`. -/
noncomputable def gridLines (m : ℕ) : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (Finset.Ico 0 m).image horizGridLine ∪ (Finset.Ico 0 m).image vertGridLine

/-- Unfolding lemma for `AffineSubspace.gridPoints`. -/
theorem gridPoints_def (m : ℕ) [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    gridPoints m =
      (Finset.Ico 0 m ×ˢ Finset.Ico 0 m).image fun ij ↦ gridPt ij.1 ij.2 := by
  ext x; classical simp [gridPoints]

/-- Unfolding lemma for `AffineSubspace.gridLines`. -/
theorem gridLines_def (m : ℕ) [DecidableEq (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))] :
    gridLines m =
      (Finset.Ico 0 m).image horizGridLine ∪ (Finset.Ico 0 m).image vertGridLine := by
  ext ℓ; classical simp [gridLines]

/-- Membership characterization for `AffineSubspace.gridPoints`. -/
@[simp, grind =]
theorem mem_gridPoints_iff (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ gridPoints m ↔ ∃ i < m, ∃ j < m, p = gridPt i j := by
  classical
  simp only [gridPoints, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Nat.zero_le,
    true_and, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ ↦ ⟨i, hi, j, hj, h.symm⟩,
    fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, j, ⟨hi, hj⟩, h.symm⟩⟩

/-- Membership characterization for `AffineSubspace.gridLines`. -/
@[simp, grind =]
theorem mem_gridLines_iff (m : ℕ) (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    ℓ ∈ gridLines m ↔ (∃ j < m, ℓ = horizGridLine j) ∨ (∃ i < m, ℓ = vertGridLine i) := by
  classical
  simp only [gridLines, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Nat.zero_le,
    true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- Cardinality of the `m × m` square grid: `(gridPoints m).card = m ^ 2`. -/
@[simp, grind =]
theorem card_gridPoints (m : ℕ) : (gridPoints m).card = m ^ 2 := by
  classical
  rw [gridPoints, Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 : (a₁ : ℝ) = (a₂ : ℝ) := by
      simpa [gridPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    have h1 : (b₁ : ℝ) = (b₂ : ℝ) := by
      simpa [gridPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)

/-- Cardinality of the horizontal and vertical grid line family: `(gridLines m).card = 2 * m`. -/
@[simp, grind =]
theorem card_gridLines (m : ℕ) : (gridLines m).card = 2 * m := by
  classical
  have hdisj :
      Disjoint ((Finset.Ico 0 m).image horizGridLine) ((Finset.Ico 0 m).image vertGridLine) := by
    rw [Finset.disjoint_left]
    intro ℓ hℓ1 hℓ2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hℓ2
    exact horizGridLine_ne_vertGridLine j i hi.symm
  rw [gridLines, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ horizGridLine_injective,
    Finset.card_image_of_injective _ vertGridLine_injective, Nat.card_Ico, Nat.sub_zero]
  ring

/-- Every member of `gridLines m` is an affine line over `ℝ`. -/
theorem isLine_mem_gridLines {m : ℕ} {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ ∈ gridLines m) : ℓ.IsLine := by
  classical
  rw [gridLines, Finset.mem_union] at hℓ
  rcases hℓ with h | h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact isLine_affineSpan_pair (gridPt_ne_horiz j)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact isLine_affineSpan_pair (gridPt_ne_vert i)

/-- Every grid line in `gridLines m` contains `m` points of `gridPoints m`. -/
theorem pointCount_gridPoints_mem_gridLines {m : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ gridLines m) :
    ℓ.pointCount (gridPoints m) = m := by
  classical
  rw [gridLines, Finset.mem_union] at hℓ
  rcases hℓ with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    rw [pointCount_def]
    trans (Finset.Ico 0 m).card
    · refine Finset.card_bij (fun (p : EuclideanSpace ℝ (Fin 2)) _ ↦ ⌊p 0⌋₊) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, gridPoints, Finset.mem_image, Finset.mem_product,
          Finset.mem_Ico] at hp
        rcases hp with ⟨⟨⟨a, b⟩, ⟨⟨_, ha⟩, ⟨_, _⟩⟩, rfl⟩, _⟩
        simp [gridPt, ha]
      · intro p₁ hp₁ p₂ hp₂ hfl
        simp only [Finset.mem_filter, gridPoints, Finset.mem_image, Finset.mem_product,
          mem_horizGridLine_iff] at hp₁ hp₂
        rcases hp₁ with ⟨⟨⟨a₁, b₁⟩, _, rfl⟩, hb₁⟩
        rcases hp₂ with ⟨⟨⟨a₂, b₂⟩, _, rfl⟩, hb₂⟩
        have ha : a₁ = a₂ := by simpa [gridPt] using hfl
        have hb : b₁ = b₂ := by simpa [gridPt] using hb₁.trans hb₂.symm
        rw [ha, hb]
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨gridPt i j, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr hi, hj⟩,
            rfl⟩
        · rw [mem_horizGridLine_iff]
          simp [gridPt]
        · simp [gridPt]
    · simp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [pointCount_def]
    trans (Finset.Ico 0 m).card
    · refine Finset.card_bij (fun (p : EuclideanSpace ℝ (Fin 2)) _ ↦ ⌊p 1⌋₊) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, gridPoints, Finset.mem_image, Finset.mem_product,
          Finset.mem_Ico] at hp
        rcases hp with ⟨⟨⟨a, b⟩, ⟨⟨_, _⟩, ⟨_, hb⟩⟩, rfl⟩, _⟩
        simp [gridPt, hb]
      · intro p₁ hp₁ p₂ hp₂ hfl
        simp only [Finset.mem_filter, gridPoints, Finset.mem_image, Finset.mem_product,
          mem_vertGridLine_iff] at hp₁ hp₂
        rcases hp₁ with ⟨⟨⟨a₁, b₁⟩, _, rfl⟩, ha₁⟩
        rcases hp₂ with ⟨⟨⟨a₂, b₂⟩, _, rfl⟩, ha₂⟩
        have ha : a₁ = a₂ := by simpa [gridPt] using ha₁.trans ha₂.symm
        have hb : b₁ = b₂ := by simpa [gridPt] using hfl
        rw [ha, hb]
      · intro j hj
        rw [Finset.mem_Ico] at hj
        refine ⟨gridPt i j, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_Ico.mpr hj⟩,
            rfl⟩
        · rw [mem_vertGridLine_iff]
          simp [gridPt]
        · simp [gridPt]
    · simp

/-- Total incidence count of the `m × m` grid:
`incidences (gridPoints m) (gridLines m) = 2 * m ^ 2`. -/
@[simp, grind =]
theorem incidences_gridPoints_gridLines (m : ℕ) :
    incidences (gridPoints m) (gridLines m) = 2 * m ^ 2 := by
  rw [incidences_def]
  trans ∑ _ℓ ∈ gridLines m, m
  · exact Finset.sum_congr rfl fun ℓ hℓ ↦ pointCount_gridPoints_mem_gridLines hℓ
  · rw [Finset.sum_const, smul_eq_mul, card_gridLines]
    ring

/-- First coordinate of `AffineSubspace.gridPt i j`. -/
@[simp, grind =]
theorem gridPt_apply_zero (i j : ℕ) : gridPt i j 0 = (i : ℝ) := by
  simp [gridPt]

/-- Second coordinate of `AffineSubspace.gridPt i j`. -/
@[simp, grind =]
theorem gridPt_apply_one (i j : ℕ) : gridPt i j 1 = (j : ℝ) := by
  simp [gridPt]

/-- The `0 × 0` grid point set is empty. -/
@[simp, grind =]
theorem gridPoints_zero : gridPoints 0 = ∅ := by
  classical
  simp [gridPoints]

/-- The `0 × 0` grid line family is empty. -/
@[simp, grind =]
theorem gridLines_zero : gridLines 0 = ∅ := by
  classical
  simp [gridLines]

end GridWitness

end AffineSubspace
