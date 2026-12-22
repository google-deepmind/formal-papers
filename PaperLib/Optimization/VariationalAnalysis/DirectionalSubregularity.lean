/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalProximalNormal
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralVariational
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Directional Metric Subregularity, FOSCMS, and Polyhedral Directional Normals

Directional metric subregularity constraint qualification (`HasDirMSCQWith`, `HasDirMSCQ`),
the directional subregularity modulus (`dirSubregModulus`), the first-order sufficient condition for
metric subregularity (`HasDirFOSCMS`, `HasFOSCMS`), polyhedral directional normal equalities,
closed-cone global metric subregularity, and an Ekeland variational proof of Gfrerer's
directional FOSCMS-to-MSCQ theorem under standard Lean axioms:

1. **Polyhedral directional normal equalities**: for a polyhedral set `D` and `z ∈ D`,
   `dirLimitingNormalCone D z w ⊆ innerLimitingNormalCone D z ∩ {yStar | ⟪yStar, w⟫_ℝ = 0}`,
   and in finite dimension,
   `innerLimitingNormalCone (posTangentConeAt D z) w =`
   `innerLimitingNormalCone (secondOrderTangentSet D z w) 0`.
2. **Directional metric subregularity and FOSCMS**: `HasDirMSCQWith`, `HasDirMSCQ`,
   `dirSubregModulus`, `HasMSCQ`, `HasDirFOSCMS`, and `HasFOSCMS`, together with monotonicity,
   positive directional scaling, open-neighborhood persistence around `u`, and derivative rewriting.
3. **Closed-cone global subregularity**: if `C` is nonempty and `{(x, y) | g x - y ∈ C}` is a
   closed cone, then `0 ∈ g ⁻¹' C` and local metric subregularity at `0` propagates globally with
   the same constant `κ` (and with `dirSubregModulus g C 0 0`).
4. **Gfrerer FOSCMS-to-MSCQ theorem under standard Lean axioms**: in finite dimension, if `g` is
   `C¹` at `xBar`, `C` is closed, `xBar ∈ g ⁻¹' C`, and `HasDirFOSCMS g C xBar u`, then
   `HasDirMSCQ g C xBar u`; likewise `HasFOSCMS g C xBar` implies `HasMSCQ g C xBar`.
5. **`[Nontrivial]` witnesses**: positive nonlinear `HasDirFOSCMS` / `HasDirMSCQ` witness into
   `coordAxesSet` on `EuclideanSpace ℝ (Fin 2)`, directional-vs-ordinary separation via
   `x ↦ x ^ 3` into `Set.Iic 0`, and negative witness via `x ↦ x ^ 2` into `Set.Iic 0`.

## Main declarations

All declarations below are in `namespace VariationalAnalysis`:

- `dirLimitingNormalCone_subset_innerLimitingNormalCone_inter_orthogonal_of_isPolyhedralSet`,
  `dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet`,
  `innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet`.
- `HasDirMSCQWith`, `HasDirMSCQ`, `dirSubregModulus`, `HasMSCQ`, `HasDirFOSCMS`, `HasFOSCMS`.
- `mem_preimage_zero_of_isClosed_cone_constraint`,
  `global_infDist_le_of_hasDirMSCQWith_of_cone_constraint`,
  `global_infDist_le_dirSubregModulus_of_cone_constraint`,
  `global_infDist_le_of_hasMSCQ_of_isClosed_cone_constraint`.
- `HasDirFOSCMS.hasDirMSCQ`, `HasFOSCMS.hasMSCQ`.
- `hasDirFOSCMS_coordAxesSet_quad_witness`, `hasDirMSCQ_cube_neg_one_witness`,
  `not_hasDirMSCQ_sq_zero_witness`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma infDist_pos_of_notMem {E : Type*} [PseudoMetricSpace E] {C : Set E}
    (hC : IsClosed C) (hne : C.Nonempty) {y : E} (hy : y ∉ C) : 0 < Metric.infDist y C := by
  refine lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ hy ?_
  have hlt : ∀ k : ℕ, ∃ c ∈ C, dist y c < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦
    (Metric.infDist_lt_iff hne).mp (by rw [← h0]; positivity)
  choose c hcC hcdist using hlt
  have hlim : Tendsto c atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]; exact (hcdist k).le
  exact hC.mem_of_tendsto hlim (Eventually.of_forall hcC)

/-! ### Part 1: Polyhedral Directional Normal Equalities -/

section PolyhedralDirectionalNormals

/-- Polyhedral directional limiting normal orthogonality: for a polyhedral set `D` and `z ∈ D`,
every directional limiting normal vector in `dirLimitingNormalCone D z w` lies in
`innerLimitingNormalCone D z` and is orthogonal to `w`. -/
theorem dirLimitingNormalCone_subset_innerLimitingNormalCone_inter_orthogonal_of_isPolyhedralSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Set H}
    (hD : IsPolyhedralSet D) {z w : H} (hz : z ∈ D) :
    dirLimitingNormalCone D z w ⊆
      innerLimitingNormalCone D z ∩ {yStar | ⟪yStar, w⟫_ℝ = 0} := by
  intro yStar hyStar
  refine ⟨dirLimitingNormalCone_subset_innerLimitingNormalCone D z w hyStar, ?_⟩
  rcases hyStar with ⟨_, t, wSeq, yStarSeq, ht_pos, ht0, hw_tend, hy_tend, hmem⟩
  have hcurve : Tendsto (fun k ↦ z + t k • wSeq k) atTop (𝓝[D] z) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using tendsto_const_nhds.add (ht0.smul hw_tend),
        Eventually.of_forall fun k ↦ (hmem k).1⟩
  have hev := hcurve.eventually (eventually_innerFrechetNormalCone_eq_of_isPolyhedralSet hD hz)
  have horth : ∀ᶠ k in atTop, ⟪yStarSeq k, wSeq k⟫_ℝ = 0 := by
    filter_upwards [hev] with k hk
    have hfr : yStarSeq k ∈ innerFrechetNormalCone (posTangentConeAt D z) (t k • wSeq k) := by
      have hk' := hmem k
      rw [hk, add_sub_cancel_left] at hk'
      exact hk'
    have h0 := inner_eq_zero_of_mem_innerFrechetNormalCone_cone
      (fun _ hc _ hv ↦ smul_mem_posTangentConeAt hv hc.le) hfr.1 hfr
    rw [real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left (ht_pos k).ne'
  have hlim : Tendsto (fun k ↦ ⟪yStarSeq k, wSeq k⟫_ℝ) atTop (𝓝 ⟪yStar, w⟫_ℝ) :=
    ((continuous_fst.inner continuous_snd).tendsto (yStar, w)).comp (hy_tend.prodMk_nhds hw_tend)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (horth.mono fun _ h ↦ h.symm))

/-- Polyhedral directional limiting normal exactness (tangent cone): in finite dimension, for a
polyhedral set `D` and `z ∈ D`, `dirLimitingNormalCone D z w = innerLimitingNormalCone
(posTangentConeAt D z) w`. -/
theorem dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsPolyhedralSet D) {z : H} (hz : z ∈ D) (w : H) :
    dirLimitingNormalCone D z w = innerLimitingNormalCone (posTangentConeAt D z) w := by
  refine Subset.antisymm ?_
    (innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hD.isClosed z w)
  rintro yStar ⟨_, t, wSeq, yStarSeq, ht_pos, ht0, hw_tend, hy_tend, hmem⟩
  have hcurve : Tendsto (fun k ↦ z + t k • wSeq k) atTop (𝓝[D] z) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using tendsto_const_nhds.add (ht0.smul hw_tend),
        Eventually.of_forall fun k ↦ (hmem k).1⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hcurve.eventually (eventually_innerFrechetNormalCone_eq_of_isPolyhedralSet hD hz))
  refine mem_innerLimitingNormalCone_iff_exists_seq.mpr
    ⟨fun k ↦ wSeq (k + N), fun k ↦ yStarSeq (k + N), fun k ↦ ?_,
      hw_tend.comp (tendsto_add_atTop_nat N), hy_tend.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
  · have hk := hmem (k + N)
    rw [hN (k + N) (Nat.le_add_left N k), add_sub_cancel_left] at hk
    have hsm : innerFrechetNormalCone (posTangentConeAt D z) (t (k + N) • wSeq (k + N)) =
        innerFrechetNormalCone (posTangentConeAt D z) (wSeq (k + N)) :=
      innerFrechetNormalCone_cone_smul (fun _ hc _ hv ↦ smul_mem_posTangentConeAt hv hc.le)
        (ht_pos (k + N)) (wSeq (k + N))
    rw [hsm] at hk
    exact hk.1
  · have hk := hmem (k + N)
    rw [hN (k + N) (Nat.le_add_left N k), add_sub_cancel_left] at hk
    rwa [innerFrechetNormalCone_cone_smul (fun _ hc _ hv ↦ smul_mem_posTangentConeAt hv hc.le)
      (ht_pos (k + N)) (wSeq (k + N))] at hk

/-- Polyhedral directional limiting normal exactness (second-order tangent cone): in finite
dimension, for a polyhedral set `D` and `z ∈ D`, `innerLimitingNormalCone (posTangentConeAt D z)
w` equals `innerLimitingNormalCone (secondOrderTangentSet D z w) 0`. -/
theorem innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsPolyhedralSet D) {z : H} (hz : z ∈ D) (w : H) :
    innerLimitingNormalCone (posTangentConeAt D z) w =
      innerLimitingNormalCone (secondOrderTangentSet D z w) 0 := by
  rw [secondOrderTangentSet_of_isPolyhedralSet hD hz w]
  by_cases hw : w ∈ posTangentConeAt D z
  · rw [← dirLimitingNormalCone_zero_eq_innerLimitingNormalCone (isClosed_posTangentConeAt D z) w]
    exact dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet
      (isPolyhedralSet_posTangentConeAt hD z) hw 0
  · have hleft : innerLimitingNormalCone (posTangentConeAt D z) w = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv ↦ hw
        (mem_of_isClosed_of_nonempty_limitingNormalCone (isClosed_posTangentConeAt D z)
          ⟨innerSL ℝ v, hv⟩)
    have htan : posTangentConeAt (posTangentConeAt D z) w = ∅ :=
      posTangentConeAt_of_notMem_closure (by rwa [(isClosed_posTangentConeAt D z).closure_eq])
    have hright : innerLimitingNormalCone (posTangentConeAt (posTangentConeAt D z) w) 0 = ∅ := by
      rw [htan]
      exact Set.eq_empty_of_forall_notMem fun v ⟨u, _, hmem, _, _⟩ ↦ (hmem 0).1
    rw [hleft, hright]

end PolyhedralDirectionalNormals

/-! ### Part 2: Directional Metric Subregularity, `dirSubregModulus`, and FOSCMS -/

section DirSubregDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [PseudoMetricSpace H₂]

/-- Directional metric subregularity of `g ⁻¹' C` at `xBar` in direction `u` with constant `κ > 0`:
`xBar ∈ g ⁻¹' C` and there exist `δ, ρ > 0` such that
`Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C` whenever `x - xBar ∈ dirNhd δ ρ u`. -/
def HasDirMSCQWith (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) (κ : ℝ) : Prop :=
  0 < κ ∧ xBar ∈ g ⁻¹' C ∧ ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ),
    ∀ x, x - xBar ∈ dirNhd δ ρ u → Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C

/-- Definitional unfolding of `VariationalAnalysis.HasDirMSCQWith`. -/
theorem hasDirMSCQWith_def (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) (κ : ℝ) :
    HasDirMSCQWith g C xBar u κ = (0 < κ ∧ xBar ∈ g ⁻¹' C ∧ ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ x, x - xBar ∈ dirNhd δ ρ u →
        Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C) := rfl

/-- Logical characterization of `VariationalAnalysis.HasDirMSCQWith`. -/
@[simp, grind =]
theorem hasDirMSCQWith_iff {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {κ : ℝ} :
    HasDirMSCQWith g C xBar u κ ↔ 0 < κ ∧ xBar ∈ g ⁻¹' C ∧ ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ x, x - xBar ∈ dirNhd δ ρ u →
        Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C := Iff.rfl

/-- Positivity of the subregularity constant in `HasDirMSCQWith`. -/
theorem HasDirMSCQWith.pos {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {κ : ℝ}
    (h : HasDirMSCQWith g C xBar u κ) : 0 < κ := h.1

/-- Feasibility `xBar ∈ g ⁻¹' C` extracted from `HasDirMSCQWith`. -/
theorem HasDirMSCQWith.mem_preimage {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {κ : ℝ}
    (h : HasDirMSCQWith g C xBar u κ) : xBar ∈ g ⁻¹' C := h.2.1

/-- Monotonicity of `HasDirMSCQWith` with respect to increasing the constant `κ`. -/
theorem HasDirMSCQWith.mono {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {κ₁ κ₂ : ℝ}
    (h : HasDirMSCQWith g C xBar u κ₁) (hκ : κ₁ ≤ κ₂) : HasDirMSCQWith g C xBar u κ₂ := by
  rcases h with ⟨hκ₁, hx, δ, hδ, ρ, hρ, hbound⟩
  refine ⟨hκ₁.trans_le hκ, hx, δ, hδ, ρ, hρ, fun x hxdir ↦ ?_⟩
  exact (hbound x hxdir).trans (mul_le_mul_of_nonneg_right hκ Metric.infDist_nonneg)

/-- Nondirectional metric subregularity (`u = 0`) implies directional metric subregularity in any
direction `u` with the same constant `κ`. -/
theorem HasDirMSCQWith.of_zero {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} {κ : ℝ}
    (h : HasDirMSCQWith g C xBar 0 κ) (u : H₁) : HasDirMSCQWith g C xBar u κ := by
  rcases h with ⟨hκ, hx, δ, hδ, ρ, hρ, hbound⟩
  refine ⟨hκ, hx, δ, hδ, ρ, hρ, fun x hxdir ↦ hbound x ?_⟩
  rw [dirNhd_zero]
  exact dirNhd_subset_ball δ ρ u hxdir

/-- Positive directional scaling invariance of `HasDirMSCQWith`. -/
theorem hasDirMSCQWith_smul_of_pos {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {c κ : ℝ}
    (hc : 0 < c) : HasDirMSCQWith g C xBar (c • u) κ ↔ HasDirMSCQWith g C xBar u κ := by
  simp only [hasDirMSCQWith_iff, dirNhd_smul_of_pos _ _ hc]

private lemma dirNhd_half_subset_of_ball {ρ : ℝ} (hρ : 0 < ρ) {uBar u : H₁}
    (hu0 : uBar ≠ 0) (hu : ‖u - uBar‖ < (min (ρ / 2) (1 / 2) / 4) * ‖uBar‖) (δ : ℝ) :
    dirNhd δ (ρ / 2) u ⊆ dirNhd δ ρ uBar := by
  have huBar_pos : 0 < ‖uBar‖ := norm_pos_iff.mpr hu0
  have hmin_le : min (ρ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hmin_le_rho : min (ρ / 2) (1 / 2) ≤ ρ / 2 := min_le_left _ _
  have hu_lo : (1 / 2 : ℝ) * ‖uBar‖ ≤ ‖u‖ := by
    have h1 : ‖uBar‖ - ‖u‖ ≤ ‖u - uBar‖ := by simpa [norm_sub_rev] using norm_sub_norm_le uBar u
    nlinarith [norm_nonneg uBar]
  have hu_pos : 0 < ‖u‖ := by linarith
  have hu_diff : ‖‖uBar‖ • u - ‖u‖ • uBar‖ ≤ 2 * ‖uBar‖ * ‖u - uBar‖ := by
    have heq : ‖uBar‖ • u - ‖u‖ • uBar = ‖uBar‖ • (u - uBar) + (‖uBar‖ - ‖u‖) • uBar := by
      rw [smul_sub, sub_smul]; abel
    rw [heq]
    calc ‖‖uBar‖ • (u - uBar) + (‖uBar‖ - ‖u‖) • uBar‖
        ≤ ‖‖uBar‖ • (u - uBar)‖ + ‖(‖uBar‖ - ‖u‖) • uBar‖ := norm_add_le _ _
      _ = ‖uBar‖ * ‖u - uBar‖ + |‖uBar‖ - ‖u‖| * ‖uBar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg uBar), Real.norm_eq_abs]
      _ ≤ ‖uBar‖ * ‖u - uBar‖ + ‖uBar - u‖ * ‖uBar‖ := by
          gcongr; exact abs_norm_sub_norm_le uBar u
      _ = 2 * ‖uBar‖ * ‖u - uBar‖ := by rw [norm_sub_rev]; ring
  intro w' ⟨hw'_norm, hw'_cone⟩
  refine ⟨hw'_norm, ?_⟩
  have hid : ‖u‖ • (‖uBar‖ • w' - ‖w'‖ • uBar) =
      ‖uBar‖ • (‖u‖ • w' - ‖w'‖ • u) + ‖w'‖ • (‖uBar‖ • u - ‖u‖ • uBar) := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul, mul_comm ‖u‖ ‖uBar‖, mul_comm ‖w'‖ ‖uBar‖, mul_comm ‖u‖ ‖w'‖]
    abel_nf
  have hnorm_id : ‖u‖ * ‖‖uBar‖ • w' - ‖w'‖ • uBar‖ ≤
      ‖uBar‖ * ‖‖u‖ • w' - ‖w'‖ • u‖ + ‖w'‖ * ‖‖uBar‖ • u - ‖u‖ • uBar‖ := by
    calc ‖u‖ * ‖‖uBar‖ • w' - ‖w'‖ • uBar‖
        = ‖‖u‖ • (‖uBar‖ • w' - ‖w'‖ • uBar)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u)]
      _ = ‖‖uBar‖ • (‖u‖ • w' - ‖w'‖ • u) + ‖w'‖ • (‖uBar‖ • u - ‖u‖ • uBar)‖ := by rw [hid]
      _ ≤ ‖‖uBar‖ • (‖u‖ • w' - ‖w'‖ • u)‖ + ‖‖w'‖ • (‖uBar‖ • u - ‖u‖ • uBar)‖ :=
          norm_add_le _ _
      _ = ‖uBar‖ * ‖‖u‖ • w' - ‖w'‖ • u‖ + ‖w'‖ * ‖‖uBar‖ • u - ‖u‖ • uBar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg uBar),
            Real.norm_of_nonneg (norm_nonneg w')]
  have h1 : ‖uBar‖ * ‖‖u‖ • w' - ‖w'‖ • u‖ ≤ (ρ / 2) * ‖u‖ * ‖w'‖ * ‖uBar‖ := by
    have hmul := mul_le_mul_of_nonneg_left hw'_cone (norm_nonneg uBar)
    linarith
  have h2 : ‖w'‖ * ‖‖uBar‖ • u - ‖u‖ • uBar‖ ≤ (ρ / 2) * ‖u‖ * ‖w'‖ * ‖uBar‖ := by
    have h2u : 2 * ‖u - uBar‖ ≤ (ρ / 2) * ‖u‖ := by
      have h_le : 2 * ‖u - uBar‖ ≤ (ρ / 4) * ‖uBar‖ := by
        calc 2 * ‖u - uBar‖ ≤ 2 * ((min (ρ / 2) (1 / 2) / 4) * ‖uBar‖) := by linarith
          _ ≤ 2 * (((ρ / 2) / 4) * ‖uBar‖) := by gcongr
          _ = (ρ / 4) * ‖uBar‖ := by ring
      nlinarith [hρ.le, hu_lo]
    calc ‖w'‖ * ‖‖uBar‖ • u - ‖u‖ • uBar‖
        ≤ ‖w'‖ * (2 * ‖uBar‖ * ‖u - uBar‖) := mul_le_mul_of_nonneg_left hu_diff (norm_nonneg w')
      _ = ‖w'‖ * (‖uBar‖ * (2 * ‖u - uBar‖)) := by ring
      _ ≤ ‖w'‖ * (‖uBar‖ * ((ρ / 2) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2u (norm_nonneg uBar))
            (norm_nonneg w')
      _ = (ρ / 2) * ‖u‖ * ‖w'‖ * ‖uBar‖ := by ring
  have htot : ‖u‖ * ‖‖uBar‖ • w' - ‖w'‖ • uBar‖ ≤ ‖u‖ * (ρ * ‖w'‖ * ‖uBar‖) := by linarith
  exact (mul_le_mul_iff_right₀ hu_pos).mp htot

/-- **Directional neighborhood openness of MSCQ**: if `HasDirMSCQWith g C xBar uBar κ`, then
there exists an open neighborhood `U` of `uBar` on which `HasDirMSCQWith g C xBar u κ` holds
uniformly with the same constant `κ` (and a common radial parameter `δ > 0`). -/
theorem HasDirMSCQWith.exists_isOpen_nhds {g : H₁ → H₂} {C : Set H₂} {xBar uBar : H₁} {κ : ℝ}
    (h : HasDirMSCQWith g C xBar uBar κ) :
    ∃ U : Set H₁, IsOpen U ∧ uBar ∈ U ∧ ∃ δ > (0 : ℝ), ∃ ρ' > (0 : ℝ),
      ∀ u ∈ U, dirNhd δ ρ' u ⊆
        {w' | Metric.infDist (xBar + w') (g ⁻¹' C) ≤ κ * Metric.infDist (g (xBar + w')) C} ∧
        HasDirMSCQWith g C xBar u κ := by
  rcases h with ⟨hκ, hx, δ, hδ, ρ, hρ, hbound⟩
  by_cases hu0 : uBar = 0
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ uBar, δ, hδ, ρ, hρ, fun u _ ↦ ⟨fun w' hw' ↦ ?_,
      ⟨hκ, hx, δ, hδ, ρ, hρ, fun x hxdir ↦ ?_⟩⟩⟩
    · have hball : w' ∈ dirNhd δ ρ uBar := by
        rw [hu0, dirNhd_zero]; exact dirNhd_subset_ball δ ρ u hw'
      simpa [add_sub_cancel_left] using
        hbound (xBar + w') (by simpa [add_sub_cancel_left] using hball)
    · have hball : x - xBar ∈ dirNhd δ ρ uBar := by
        rw [hu0, dirNhd_zero]; exact dirNhd_subset_ball δ ρ u hxdir
      exact hbound x hball
  · have huBar_pos : 0 < ‖uBar‖ := norm_pos_iff.mpr hu0
    let r : ℝ := (min (ρ / 2) (1 / 2) / 4) * ‖uBar‖
    have hr : 0 < r := by positivity
    refine ⟨Metric.ball uBar r, Metric.isOpen_ball, Metric.mem_ball_self hr, δ, hδ, ρ / 2,
      half_pos hρ, fun u hu ↦ ?_⟩
    have hu_norm : ‖u - uBar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hsub : dirNhd δ (ρ / 2) u ⊆ dirNhd δ ρ uBar :=
      dirNhd_half_subset_of_ball hρ hu0 hu_norm δ
    refine ⟨fun w' hw' ↦ ?_, ⟨hκ, hx, δ, hδ, ρ / 2, half_pos hρ, fun x hxdir ↦
      hbound x (hsub hxdir)⟩⟩
    simpa [add_sub_cancel_left] using
      hbound (xBar + w') (by simpa [add_sub_cancel_left] using hsub hw')

/-- Directional metric subregularity constraint qualification (`HasDirMSCQ`): `HasDirMSCQWith` holds
for some `κ > 0`. -/
def HasDirMSCQ (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) : Prop :=
  ∃ κ, HasDirMSCQWith g C xBar u κ

/-- Definitional unfolding of `VariationalAnalysis.HasDirMSCQ`. -/
theorem hasDirMSCQ_def (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    HasDirMSCQ g C xBar u = ∃ κ, HasDirMSCQWith g C xBar u κ := rfl

/-- Logical characterization of `VariationalAnalysis.HasDirMSCQ`. -/
@[simp, grind =]
theorem hasDirMSCQ_iff {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} :
    HasDirMSCQ g C xBar u ↔ ∃ κ, HasDirMSCQWith g C xBar u κ := Iff.rfl

/-- Feasibility `xBar ∈ g ⁻¹' C` extracted from `HasDirMSCQ`. -/
theorem HasDirMSCQ.mem_preimage {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁}
    (h : HasDirMSCQ g C xBar u) : xBar ∈ g ⁻¹' C :=
  let ⟨_, hκ⟩ := h; hκ.mem_preimage

/-- Positive directional scaling invariance of `HasDirMSCQ`. -/
theorem hasDirMSCQ_smul_of_pos {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {c : ℝ} (hc : 0 < c) :
    HasDirMSCQ g C xBar (c • u) ↔ HasDirMSCQ g C xBar u :=
  exists_congr fun _ ↦ hasDirMSCQWith_smul_of_pos hc

/-- The directional subregularity modulus `sInf {κ | HasDirMSCQWith g C xBar u κ}` (returns `0`
when `¬ HasDirMSCQ g C xBar u`). -/
noncomputable def dirSubregModulus (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) : ℝ :=
  sInf {κ | HasDirMSCQWith g C xBar u κ}

/-- Definitional unfolding of `VariationalAnalysis.dirSubregModulus`. -/
theorem dirSubregModulus_def (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    dirSubregModulus g C xBar u = sInf {κ | HasDirMSCQWith g C xBar u κ} := rfl

/-- Nonnegativity of `dirSubregModulus`. -/
theorem dirSubregModulus_nonneg (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    0 ≤ dirSubregModulus g C xBar u := by
  by_cases hne : {κ | HasDirMSCQWith g C xBar u κ}.Nonempty
  · exact le_csInf hne fun _ h ↦ h.pos.le
  · rw [dirSubregModulus_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any valid subregularity constant `κ` bounds `dirSubregModulus` from above. -/
theorem dirSubregModulus_le {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {κ : ℝ}
    (h : HasDirMSCQWith g C xBar u κ) : dirSubregModulus g C xBar u ≤ κ :=
  csInf_le ⟨0, fun _ hκ ↦ hκ.pos.le⟩ h

/-- Under `HasDirMSCQ g C xBar u`, every `κ > dirSubregModulus g C xBar u` witnesses
`HasDirMSCQWith g C xBar u κ`. -/
theorem hasDirMSCQWith_of_dirSubregModulus_lt {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁}
    (h : HasDirMSCQ g C xBar u) {κ : ℝ} (hκ : dirSubregModulus g C xBar u < κ) :
    HasDirMSCQWith g C xBar u κ := by
  rcases h with ⟨κ₀, hκ₀⟩
  obtain ⟨κ₁, hκ₁_mem, hκ₁_lt⟩ := exists_lt_of_csInf_lt ⟨κ₀, hκ₀⟩ hκ
  exact hκ₁_mem.mono hκ₁_lt.le

/-- Classical (nondirectional) metric subregularity constraint qualification (`HasMSCQ`) at `xBar`,
defined as `HasDirMSCQ g C xBar 0`. -/
def HasMSCQ (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Prop :=
  HasDirMSCQ g C xBar 0

/-- Definitional unfolding of `VariationalAnalysis.HasMSCQ`. -/
theorem hasMSCQ_def (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    HasMSCQ g C xBar = HasDirMSCQ g C xBar 0 := rfl

/-- Logical characterization of `VariationalAnalysis.HasMSCQ`. -/
@[simp, grind =]
theorem hasMSCQ_iff {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} :
    HasMSCQ g C xBar ↔ HasDirMSCQ g C xBar 0 := Iff.rfl

/-- Ball-neighborhood characterization of `VariationalAnalysis.HasMSCQ`. -/
theorem hasMSCQ_iff_exists {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} :
    HasMSCQ g C xBar ↔ xBar ∈ g ⁻¹' C ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ,
        Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C := by
  rw [hasMSCQ_iff, hasDirMSCQ_iff]
  constructor
  · rintro ⟨κ, hκ, hx, δ, hδ, _, _, hbound⟩
    refine ⟨hx, κ, hκ, δ, hδ, fun x hxball ↦ hbound x ?_⟩
    rw [dirNhd_zero, Metric.mem_ball, dist_zero_right]
    simpa [Metric.mem_ball, dist_eq_norm] using hxball
  · rintro ⟨hx, κ, hκ, δ, hδ, hbound⟩
    refine ⟨κ, hκ, hx, δ, hδ, 1, zero_lt_one, fun x hxdir ↦ hbound x ?_⟩
    rw [dirNhd_zero, Metric.mem_ball, dist_zero_right] at hxdir
    simpa [Metric.mem_ball, dist_eq_norm] using hxdir

/-- Nondirectional `HasMSCQ g C xBar` implies directional `HasDirMSCQ g C xBar u` for all `u`. -/
theorem HasMSCQ.hasDirMSCQ {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} (h : HasMSCQ g C xBar) (u : H₁) :
    HasDirMSCQ g C xBar u :=
  let ⟨κ, hκ⟩ := h; ⟨κ, hκ.of_zero u⟩

end DirSubregDefs

section FOSCMSDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Directional first-order sufficient condition for metric subregularity (`HasDirFOSCMS`): with
`Dg := fderiv ℝ g xBar`, `Dg.adjoint yStar = 0` and `yStar ∈ dirLimitingNormalCone C (g xBar) (Dg
u)` imply `yStar = 0`. -/
def HasDirFOSCMS (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) : Prop :=
  let Dg := fderiv ℝ g xBar
  ∀ yStar ∈ dirLimitingNormalCone C (g xBar) (Dg u), Dg.adjoint yStar = 0 → yStar = 0

/-- Definitional unfolding of `VariationalAnalysis.HasDirFOSCMS`. -/
theorem hasDirFOSCMS_def (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    HasDirFOSCMS g C xBar u =
      (∀ yStar ∈ dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u),
        (fderiv ℝ g xBar).adjoint yStar = 0 → yStar = 0) := rfl

/-- Logical characterization of `VariationalAnalysis.HasDirFOSCMS`. -/
@[simp, grind =]
theorem hasDirFOSCMS_iff {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} :
    HasDirFOSCMS g C xBar u ↔
      ∀ yStar ∈ dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u),
        (fderiv ℝ g xBar).adjoint yStar = 0 → yStar = 0 := Iff.rfl

/-- Characterization of `HasDirFOSCMS` given an explicit Fréchet derivative `HasFDerivAt`. -/
theorem HasDirFOSCMS.iff_of_hasFDerivAt {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂}
    {xBar u : H₁} (hg : HasFDerivAt g Dg xBar) :
    HasDirFOSCMS g C xBar u ↔
      ∀ yStar ∈ dirLimitingNormalCone C (g xBar) (Dg u), Dg.adjoint yStar = 0 → yStar = 0 := by
  rw [hasDirFOSCMS_iff, hg.fderiv]

/-- Positive directional scaling invariance of `HasDirFOSCMS`. -/
theorem hasDirFOSCMS_smul_of_pos {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {c : ℝ}
    (hc : 0 < c) : HasDirFOSCMS g C xBar (c • u) ↔ HasDirFOSCMS g C xBar u := by
  simp only [hasDirFOSCMS_iff, ContinuousLinearMap.map_smul,
    dirLimitingNormalCone_smul_of_pos _ _ _ hc]

/-- Nondirectional first-order sufficient condition for metric subregularity (`HasFOSCMS`):
`HasDirFOSCMS g C xBar u` holds for every nonzero direction `u ≠ 0`. -/
def HasFOSCMS (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Prop :=
  ∀ u ≠ 0, HasDirFOSCMS g C xBar u

/-- Definitional unfolding of `VariationalAnalysis.HasFOSCMS`. -/
theorem hasFOSCMS_def (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    HasFOSCMS g C xBar = (∀ u ≠ 0, HasDirFOSCMS g C xBar u) := rfl

/-- Logical characterization of `VariationalAnalysis.HasFOSCMS`. -/
@[simp, grind =]
theorem hasFOSCMS_iff {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} :
    HasFOSCMS g C xBar ↔ ∀ u ≠ 0, HasDirFOSCMS g C xBar u := Iff.rfl

/-- Extracts `HasDirFOSCMS` at any nonzero direction `u ≠ 0` from `HasFOSCMS`. -/
theorem HasFOSCMS.hasDirFOSCMS {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} (h : HasFOSCMS g C xBar)
    (hu : u ≠ 0) : HasDirFOSCMS g C xBar u := h u hu

/-- Characterization of `HasFOSCMS` given an explicit Fréchet derivative `HasFDerivAt g Dg xBar`. -/
theorem HasFOSCMS.iff_of_hasFDerivAt {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar : H₁}
    (hg : HasFDerivAt g Dg xBar) :
    HasFOSCMS g C xBar ↔
      ∀ u ≠ 0, ∀ yStar ∈ dirLimitingNormalCone C (g xBar) (Dg u),
        Dg.adjoint yStar = 0 → yStar = 0 := by
  simp only [hasFOSCMS_iff, HasDirFOSCMS.iff_of_hasFDerivAt hg]

end FOSCMSDefs

/-! ### Part 3: Closed-Cone Global Subregularity (`[Gfr19, Lemma 3]`) -/

section ClosedConeSubreg

/-- Zero-feasibility of closed-cone constraint graphs: if `C` is nonempty and
`{(x, y) | g x - y ∈ C}` is a closed cone (`IsClosed` and closed under positive scaling), then
`0 ∈ g ⁻¹' C`. -/
theorem mem_preimage_zero_of_isClosed_cone_constraint {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [ContinuousSMul ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] [ContinuousSMul ℝ E₂]
    {g : E₁ → E₂} {C : Set E₂} (hne : C.Nonempty)
    (hclosed : IsClosed {(x, y) : E₁ × E₂ | g x - y ∈ C})
    (hcone : ∀ c : ℝ, 0 < c → ∀ p ∈ {(x, y) : E₁ × E₂ | g x - y ∈ C},
      c • p ∈ {(x, y) : E₁ × E₂ | g x - y ∈ C}) :
    (0 : E₁) ∈ g ⁻¹' C := by
  obtain ⟨c, hc⟩ := hne
  have hmem0 : ((0 : E₁), g 0 - c) ∈ {(x, y) : E₁ × E₂ | g x - y ∈ C} := by simpa using hc
  have hseq : ∀ n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1)) • ((0 : E₁), g 0 - c) ∈
      {(x, y) : E₁ × E₂ | g x - y ∈ C} := fun n ↦ hcone _ (by positivity) _ hmem0
  have hlim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • ((0 : E₁), g 0 - c))
      atTop (𝓝 ((0 : E₁), (0 : E₂))) := by
    rw [← Prod.zero_eq_mk]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ((0 : E₁), g 0 - c)
  have h00 := hclosed.mem_of_tendsto hlim (Eventually.of_forall hseq)
  simpa using h00

/-- Global metric subregularity for positive-cone constraint graphs: if `{(x, y) | g x - y ∈ C}`
is a positive cone and `HasDirMSCQWith g C 0 0 κ`, then `Metric.infDist x (g ⁻¹' C) ≤ κ *
Metric.infDist (g x) C` holds globally for all `x : H₁`. -/
theorem global_infDist_le_of_hasDirMSCQWith_of_cone_constraint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂}
    (hcone : ∀ c : ℝ, 0 < c → ∀ p ∈ {(x, y) : H₁ × H₂ | g x - y ∈ C},
      c • p ∈ {(x, y) : H₁ × H₂ | g x - y ∈ C})
    {κ : ℝ} (hsub : HasDirMSCQWith g C 0 0 κ) (x : H₁) :
    Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C := by
  rcases hsub with ⟨hκ, h0, δ, hδ, _, _, hbound⟩
  let t : ℝ := min 1 (δ / (2 * (‖x‖ + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have htx_dir : t • x - 0 ∈ dirNhd δ 1 (0 : H₁) := by
    rw [sub_zero, dirNhd_zero, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ / (2 * (‖x‖ + 1)) := min_le_right _ _
    calc t * ‖x‖ ≤ (δ / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
          mul_le_mul ht_le (by linarith) (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have htx_bound : Metric.infDist (t • x) (g ⁻¹' C) ≤ κ * Metric.infDist (g (t • x)) C := by
    have hball : t • x - 0 ∈ dirNhd δ 1 (0 : H₁) := htx_dir
    rw [dirNhd_zero] at hball
    exact hbound (t • x) (by simpa [dirNhd_zero] using hball)
  have hpre_scale : t * Metric.infDist x (g ⁻¹' C) ≤ Metric.infDist (t • x) (g ⁻¹' C) := by
    refine (Metric.le_infDist ⟨0, h0⟩).mpr fun z hz ↦ ?_
    have hz_mem : t⁻¹ • z ∈ g ⁻¹' C := by
      have hp : (t⁻¹ • z, (0 : H₂)) ∈ {(x', y') : H₁ × H₂ | g x' - y' ∈ C} := by
        simpa [Prod.smul_mk, smul_zero] using
          hcone t⁻¹ (inv_pos.mpr ht_pos) (z, (0 : H₂)) (by simpa using hz)
      simpa using hp
    calc t * Metric.infDist x (g ⁻¹' C) ≤ t * dist x (t⁻¹ • z) :=
          mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hz_mem) ht_pos.le
      _ = dist (t • x) z := by
          rw [dist_eq_norm, dist_eq_norm, show t • x - z = t • (x - t⁻¹ • z) by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul],
            norm_smul, Real.norm_of_nonneg ht_pos.le]
  have him_scale : Metric.infDist (g (t • x)) C ≤ t * Metric.infDist (g x) C := by
    have hCne : C.Nonempty := ⟨g 0, h0⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyC, hydist⟩ := (Metric.infDist_lt_iff hCne).mp
      (lt_add_of_pos_right _ (div_pos hε ht_pos))
    have hp : (t • x, t • (g x - y)) ∈ {(x', y') : H₁ × H₂ | g x' - y' ∈ C} :=
      hcone t ht_pos (x, g x - y) (by simpa using hyC)
    have hwC : g (t • x) - t • (g x - y) ∈ C := hp
    have hdist_eq : dist (g (t • x)) (g (t • x) - t • (g x - y)) = t * dist (g x) y := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc Metric.infDist (g (t • x)) C
        ≤ dist (g (t • x)) (g (t • x) - t • (g x - y)) := Metric.infDist_le_dist_of_mem hwC
      _ = t * dist (g x) y := hdist_eq
      _ ≤ t * (Metric.infDist (g x) C + ε / t) := mul_le_mul_of_nonneg_left hydist.le ht_pos.le
      _ = t * Metric.infDist (g x) C + ε := by field_simp [ht_pos.ne']
  have hmul : t * Metric.infDist x (g ⁻¹' C) ≤ t * (κ * Metric.infDist (g x) C) := by
    calc t * Metric.infDist x (g ⁻¹' C) ≤ Metric.infDist (t • x) (g ⁻¹' C) := hpre_scale
      _ ≤ κ * Metric.infDist (g (t • x)) C := htx_bound
      _ ≤ κ * (t * Metric.infDist (g x) C) := mul_le_mul_of_nonneg_left him_scale hκ.le
      _ = t * (κ * Metric.infDist (g x) C) := by ring
  exact (mul_le_mul_iff_right₀ ht_pos).mp hmul

/-- Global metric subregularity with exact modulus for closed-cone constraint graphs: under the
closed/cone constraint hypothesis and `HasMSCQ g C 0`, the global subregularity bound holds with
the exact modulus `dirSubregModulus g C 0 0`. -/
theorem global_infDist_le_dirSubregModulus_of_cone_constraint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂}
    (hcone : ∀ c : ℝ, 0 < c → ∀ p ∈ {(x, y) : H₁ × H₂ | g x - y ∈ C},
      c • p ∈ {(x, y) : H₁ × H₂ | g x - y ∈ C})
    (hsub : HasMSCQ g C 0) (x : H₁) :
    Metric.infDist x (g ⁻¹' C) ≤ dirSubregModulus g C 0 0 * Metric.infDist (g x) C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d : ℝ := Metric.infDist (g x) C
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  let κ : ℝ := dirSubregModulus g C 0 0 + ε / (d + 1)
  have hκ_gt : dirSubregModulus g C 0 0 < κ := lt_add_of_pos_right _ (by positivity)
  have hbound := global_infDist_le_of_hasDirMSCQWith_of_cone_constraint hcone
    (hasDirMSCQWith_of_dirSubregModulus_lt hsub hκ_gt) x
  have hε_le : (ε / (d + 1)) * d ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc Metric.infDist x (g ⁻¹' C) ≤ κ * d := hbound
    _ = dirSubregModulus g C 0 0 * d + (ε / (d + 1)) * d := by dsimp [κ]; ring
    _ ≤ dirSubregModulus g C 0 0 * d + ε := by linarith

/-- Global metric subregularity and zero-feasibility for closed-cone constraint graphs: if `C` is
nonempty, `{(x, y) | g x - y ∈ C}` is a closed cone, and local metric subregularity holds on a
ball around `0` with constant `κ > 0`, then `0 ∈ g ⁻¹' C` and the bound holds globally for all `x
: H₁`. -/
theorem global_infDist_le_of_hasMSCQ_of_isClosed_cone_constraint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} (hne : C.Nonempty)
    (hclosed : IsClosed {(x, y) : H₁ × H₂ | g x - y ∈ C})
    (hcone : ∀ c : ℝ, 0 < c → ∀ p ∈ {(x, y) : H₁ × H₂ | g x - y ∈ C},
      c • p ∈ {(x, y) : H₁ × H₂ | g x - y ∈ C})
    {κ : ℝ} (hκ : 0 < κ)
    (hloc : ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball (0 : H₁) δ,
      Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C) :
    (0 : H₁) ∈ g ⁻¹' C ∧ ∀ x : H₁, Metric.infDist x (g ⁻¹' C) ≤ κ * Metric.infDist (g x) C := by
  have h0 : (0 : H₁) ∈ g ⁻¹' C := mem_preimage_zero_of_isClosed_cone_constraint hne hclosed hcone
  obtain ⟨δ, hδ, hball⟩ := hloc
  have hsub : HasDirMSCQWith g C 0 0 κ := by
    refine ⟨hκ, h0, δ, hδ, 1, zero_lt_one, fun x hxdir ↦ hball x ?_⟩
    rwa [sub_zero, dirNhd_zero] at hxdir
  exact ⟨h0, global_infDist_le_of_hasDirMSCQWith_of_cone_constraint hcone hsub⟩

end ClosedConeSubreg

/-! ### Part 4: Gfrerer FOSCMS-to-MSCQ Theorem (`[Gfr14a, Thm. 2.6]`) -/

private lemma hasFDerivAt_norm_sub_of_ne' {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] {z p : H₂} (hne : z ≠ p) :
    HasFDerivAt (fun y : H₂ ↦ ‖y - p‖) (innerSL ℝ (‖z - p‖⁻¹ • (z - p))) z := by
  have hsq : HasFDerivAt (fun y : H₂ ↦ ‖y - p‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - p)) z := by
    have hcomp :=
      ((hasStrictFDerivAt_norm_sq (z - p)).hasFDerivAt).comp z ((hasFDerivAt_id z).sub_const p)
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hsqrt := (Real.hasDerivAt_sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))).comp_hasFDerivAt z hsq
  change HasFDerivAt (fun y : H₂ ↦ Real.sqrt (‖y - p‖ ^ 2)) _ z at hsqrt
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  convert hsqrt using 1
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  have hn : ‖z - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  field_simp

section GfrererFOSCMS

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

private lemma norm_adjoint_le_of_ekeland_infDist {g : H₁ → H₂} {C : Set H₂}
    {xBar z_pt : H₁} {p_pt : H₂}
    {r γ : ℝ} (hz_ball : z_pt ∈ Metric.ball xBar r) (hγ : 0 < γ)
    (hg_diff : HasFDerivAt g (fderiv ℝ g z_pt) z_pt)
    (hp_mem : p_pt ∈ C) (hp_dist : ‖g z_pt - p_pt‖ = Metric.infDist (g z_pt) C)
    (hz_not : g z_pt ∉ C)
    (hmin : ∀ x ∈ Metric.closedBall xBar r, x ≠ z_pt →
      Metric.infDist (g z_pt) C < Metric.infDist (g x) C + γ * dist x z_pt) :
    let yStar := ‖g z_pt - p_pt‖⁻¹ • (g z_pt - p_pt)
    ‖(fderiv ℝ g z_pt).adjoint yStar‖ ≤ γ := by
  intro yStar
  have hzne : g z_pt ≠ p_pt := fun h ↦ hz_not (h ▸ hp_mem)
  have hnorm_fd : HasFDerivAt (fun x ↦ ‖g x - p_pt‖)
      ((innerSL ℝ yStar).comp (fderiv ℝ g z_pt)) z_pt :=
    (hasFDerivAt_norm_sub_of_ne' hzne).comp z_pt hg_diff
  have hadj : (innerSL ℝ yStar).comp (fderiv ℝ g z_pt) =
      innerSL ℝ ((fderiv ℝ g z_pt).adjoint yStar) := by
    ext v
    exact (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ g z_pt) v yStar).symm
  rw [hadj] at hnorm_fd
  have hw_le : ∀ w : H₁, ⟪(fderiv ℝ g z_pt).adjoint yStar, w⟫_ℝ ≤ γ * ‖w‖ := fun w ↦ by
    by_cases hw0 : w = 0
    · simp [hw0]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hopen : Metric.ball xBar r ∈ 𝓝 z_pt := Metric.isOpen_ball.mem_nhds hz_ball
      have hcurve : Tendsto (fun s : ℝ ↦ z_pt + s • (-w)) (𝓝[>] (0 : ℝ)) (𝓝 z_pt) := by
        have hid0 : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.add (hid0.smul_const (-w))
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), z_pt + s • (-w) ∈ Metric.ball xBar r :=
        hcurve.eventually hopen
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          ‖‖g (z_pt + s • (-w)) - p_pt‖ - ‖g z_pt - p_pt‖ -
            ⟪(fderiv ℝ g z_pt).adjoint yStar, s • (-w)⟫_ℝ‖ ≤
            (ε / ‖w‖) * ‖s • (-w)‖ := by
        have hb := hnorm_fd.isLittleO.bound (div_pos hε hw_pos)
        refine (hcurve.eventually hb).mono fun s hs ↦ ?_
        simpa [add_sub_cancel_left] using hs
      obtain ⟨s, hs_pos, hs_ball, hs_err⟩ :=
        ((eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ h ↦ h)).and (h1.and h2)).exists
      have hs0 : 0 < s := hs_pos
      have hne_pt : z_pt + s • (-w) ≠ z_pt := fun heq ↦ by
        have : s • (-w) = 0 := by simpa using sub_eq_zero.mpr heq
        rcases smul_eq_zero.mp this with rfl | hneg
        · exact hs0.ne' rfl
        · exact hw0 (neg_eq_zero.mp hneg)
      have hek := hmin (z_pt + s • (-w)) (Metric.ball_subset_closedBall hs_ball) hne_pt
      have hinf_le : Metric.infDist (g (z_pt + s • (-w))) C ≤ ‖g (z_pt + s • (-w)) - p_pt‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp_mem
      have hdist_eq : dist (z_pt + s • (-w)) z_pt = s * ‖w‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, norm_neg]
      rw [← hp_dist] at hek
      have herr_hi : ‖g (z_pt + s • (-w)) - p_pt‖ - ‖g z_pt - p_pt‖ ≤
          ⟪(fderiv ℝ g z_pt).adjoint yStar, s • (-w)⟫_ℝ + (ε / ‖w‖) * ‖s • (-w)‖ := by
        linarith [(abs_le.mp ((Real.norm_eq_abs _).symm ▸ hs_err)).2]
      have hnorm_sw : ‖s • (-w)‖ = s * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_neg]
      rw [hnorm_sw, real_inner_smul_right, inner_neg_right] at herr_hi
      rw [hdist_eq] at hek
      have hmul : s * ⟪(fderiv ℝ g z_pt).adjoint yStar, w⟫_ℝ ≤ s * (γ * ‖w‖ + ε) := by
        have hdiv : (ε / ‖w‖) * (s * ‖w‖) = s * ε := by field_simp [hw_pos.ne']
        have hgs : γ * (s * ‖w‖) = s * (γ * ‖w‖) := by ring
        rw [hdiv, mul_neg] at herr_hi
        rw [hgs] at hek
        linarith [mul_add s (γ * ‖w‖) ε]
      exact (mul_le_mul_iff_right₀ hs0).mp hmul
  by_cases hadj0 : (fderiv ℝ g z_pt).adjoint yStar = 0
  · rw [hadj0, norm_zero]; exact hγ.le
  · have hpos : 0 < ‖(fderiv ℝ g z_pt).adjoint yStar‖ := norm_pos_iff.mpr hadj0
    have hself := hw_le ((fderiv ℝ g z_pt).adjoint yStar)
    rw [real_inner_self_eq_norm_sq] at hself
    nlinarith [sq_nonneg ‖(fderiv ℝ g z_pt).adjoint yStar‖]

/-- Sufficiency of `HasDirFOSCMS` for directional metric subregularity `HasDirMSCQ`:
in finite dimension, if `C` is closed, `xBar ∈ g ⁻¹' C`, `g` is `C¹` at `xBar`, and
`HasDirFOSCMS g C xBar u`, then `HasDirMSCQ g C xBar u`. -/
theorem HasDirFOSCMS.hasDirMSCQ {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {xBar u : H₁}
    (hx : xBar ∈ g ⁻¹' C) (hg : ContDiffAt ℝ 1 g xBar) (hfos : HasDirFOSCMS g C xBar u) :
    HasDirMSCQ g C xBar u := by
  by_contra hnot
  have hfail : ∀ k : ℕ, ∃ x : H₁, x - xBar ∈ dirNhd (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2)) u ∧
      ((k : ℝ) + 2) * Metric.infDist (g x) C < Metric.infDist x (g ⁻¹' C) := fun k ↦ by
    have hnotk : ¬ HasDirMSCQWith g C xBar u ((k : ℝ) + 2) := fun hk ↦ hnot ⟨_, hk⟩
    rw [hasDirMSCQWith_iff] at hnotk
    push Not at hnotk
    exact hnotk (by positivity) hx _ (by positivity) _ (by positivity)
  choose x hxdir hxlt using hfail
  let ε : ℕ → ℝ := fun k ↦ Metric.infDist (g (x k)) C
  have hCne : C.Nonempty := ⟨g xBar, hx⟩
  have hx_not : ∀ k, x k ∉ g ⁻¹' C := fun k hk ↦ by
    have hinf0 : Metric.infDist (x k) (g ⁻¹' C) = 0 := Metric.infDist_zero_of_mem hk
    have h1 := hxlt k
    rw [hinf0] at h1
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
      (Metric.infDist_nonneg (x := g (x k)) (s := C))]
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ infDist_pos_of_notMem hC hCne (hx_not k)
  have hx_norm : ∀ k, ‖x k - xBar‖ < 1 / ((k : ℝ) + 2) := fun k ↦ (hxdir k).1
  have hx_inf_le : ∀ k, Metric.infDist (x k) (g ⁻¹' C) ≤ ‖x k - xBar‖ := fun k ↦ by
    simpa [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem (x := x k) hx
  have hev_c1 : ∀ᶠ y in 𝓝 xBar, ContDiffAt ℝ 1 g y := hg.eventually (by decide)
  obtain ⟨r, hr, hball_c1⟩ := Metric.mem_nhds_iff.mp hev_c1
  have hball_c1' : ∀ y ∈ Metric.ball xBar r, ContDiffAt ℝ 1 g y := fun y hy ↦ hball_c1 hy
  have hr2 : 0 < r / 2 := half_pos hr
  let X := {y : H₁ // y ∈ Metric.closedBall xBar (r / 2)}
  have : CompleteSpace X :=
    (Metric.isClosed_closedBall : IsClosed (Metric.closedBall xBar (r / 2))).completeSpace_coe
  let φ : X → ℝ := fun y ↦ Metric.infDist (g y.val) C
  have hg_cont : ContinuousOn g (Metric.closedBall xBar (r / 2)) := fun y hy ↦
    (hball_c1' y (Metric.closedBall_subset_ball (half_lt_self hr) hy)).continuousAt
      |>.continuousWithinAt
  have hφ_cont : Continuous φ :=
    (Metric.continuous_infDist_pt C).comp_continuousOn hg_cont |>.domRestrict
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨y, rfl⟩; exact Metric.infDist_nonneg⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos hr2)
  have hx_ball_sub : ∀ k, ‖x (k + N₀) - xBar‖ < r / 4 := fun k ↦ by
    have h1 : (1 : ℝ) / (((k + N₀ : ℕ) : ℝ) + 2) ≤ (1 : ℝ) / ((N₀ : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
    have hN₀' : (1 : ℝ) / ((N₀ : ℝ) + 1) < r / 4 := by
      simpa [one_div] using hN₀.trans_eq (by ring)
    exact (hx_norm (k + N₀)).trans (h1.trans_lt hN₀')
  let x' : ℕ → X := fun k ↦ ⟨x (k + N₀),
    Metric.ball_subset_closedBall (Metric.mem_ball.mpr (by
      rw [dist_eq_norm]; exact (hx_ball_sub k).trans (by linarith)))⟩
  let N : ℕ → ℝ := fun k ↦ ((k + N₀ : ℕ) : ℝ) + 2
  let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (N k)
  have hN_gt1 : ∀ k, 1 < N k := fun k ↦ by dsimp [N]; push_cast; linarith
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by dsimp [γ]; have := hN_gt1 k; positivity
  have hek_step : ∀ k : ℕ, ∃ z : X,
      φ z + γ k * dist z (x' k) ≤ φ (x' k) ∧ ∀ w : X, w ≠ z → φ z < φ w + γ k * dist w z :=
    fun k ↦ hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      hφ_bdd (hγ_pos k) (x' k)
  choose z_sub hz_le hz_min using hek_step
  let z : ℕ → H₁ := fun k ↦ (z_sub k).val
  have hz_dist_x : ∀ k, dist (z k) (x (k + N₀)) ≤ Real.sqrt (N k) * ε (k + N₀) :=
    fun k ↦ by
      have h1 : γ k * dist (z k) (x (k + N₀)) ≤ ε (k + N₀) := by
        have hle : Metric.infDist (g (z k)) C + γ k * dist (z k) (x (k + N₀)) ≤
            Metric.infDist (g (x (k + N₀))) C := hz_le k
        have hnn : 0 ≤ Metric.infDist (g (z k)) C := Metric.infDist_nonneg
        change _ ≤ ε (k + N₀) at hle
        linarith
      have hinv : (γ k)⁻¹ = Real.sqrt (N k) := by dsimp [γ]; simp
      calc dist (z k) (x (k + N₀)) = (γ k)⁻¹ * (γ k * dist (z k) (x (k + N₀))) := by
            field_simp [(hγ_pos k).ne']
        _ ≤ (γ k)⁻¹ * ε (k + N₀) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hγ_pos k).le)
        _ = Real.sqrt (N k) * ε (k + N₀) := by rw [hinv]
  have hsqrt_lt : ∀ k : ℕ, Real.sqrt (N k) < N k := fun k ↦ by
    have hgt1 := hN_gt1 k
    calc Real.sqrt (N k) < Real.sqrt (N k ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = N k := Real.sqrt_sq (by positivity)
  have hNk_lt_s : ∀ k, N k * ε (k + N₀) < ‖x (k + N₀) - xBar‖ := fun k ↦
    (hxlt (k + N₀)).trans_le (hx_inf_le (k + N₀))
  have hz_not_mem : ∀ k, z k ∉ g ⁻¹' C := fun k hk ↦ by
    have hinf_le : Metric.infDist (x (k + N₀)) (g ⁻¹' C) ≤ dist (z k) (x (k + N₀)) := by
      rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hk
    have h1 := mul_lt_mul_of_pos_right (hsqrt_lt k) (hε_pos (k + N₀))
    have h2 : N k * ε (k + N₀) < Metric.infDist (x (k + N₀)) (g ⁻¹' C) := hxlt (k + N₀)
    linarith [hz_dist_x k]
  have hz_lt_x : ∀ k, dist (z k) (x (k + N₀)) < ‖x (k + N₀) - xBar‖ := fun k ↦ by
    have h1 := mul_lt_mul_of_pos_right (hsqrt_lt k) (hε_pos (k + N₀))
    linarith [hz_dist_x k, hNk_lt_s k]
  have hz_ball_r2 : ∀ k, z k ∈ Metric.ball xBar (r / 2) := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z k - xBar‖ ≤ ‖z k - x (k + N₀)‖ + ‖x (k + N₀) - xBar‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z k - x (k + N₀)) (x (k + N₀) - xBar)
      _ < ‖x (k + N₀) - xBar‖ + ‖x (k + N₀) - xBar‖ := by
          rw [← dist_eq_norm]; linarith [hz_lt_x k]
      _ < r / 4 + r / 4 := add_lt_add (hx_ball_sub k) (hx_ball_sub k)
      _ = r / 2 := by ring
  have hz_tend : Tendsto z atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        |>.comp (tendsto_add_atTop_nat (N₀ + 1)))
    calc ‖z k - xBar‖ ≤ ‖z k - x (k + N₀)‖ + ‖x (k + N₀) - xBar‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z k - x (k + N₀)) (x (k + N₀) - xBar)
      _ ≤ 2 * ‖x (k + N₀) - xBar‖ := by rw [← dist_eq_norm]; linarith [hz_lt_x k]
      _ ≤ 2 * (1 / (N k)) := by gcongr; exact (hx_norm (k + N₀)).le
      _ = 2 * ((k + (N₀ + 1) : ℕ) + 1 : ℝ)⁻¹ := by dsimp [N]; push_cast; ring
  choose p hpC hp_dist using fun k : ℕ ↦ hC.exists_infDist_eq_dist hCne (g (z k))
  let yStarSeq : ℕ → H₂ := fun k ↦ ‖g (z k) - p k‖⁻¹ • (g (z k) - p k)
  have hyStar_sphere : ∀ k, yStarSeq k ∈ Metric.sphere (0 : H₂) 1 := fun k ↦ by
    have hne : g (z k) - p k ≠ 0 := sub_ne_zero.mpr fun h ↦
      hz_not_mem k (by change g (z k) ∈ C; rw [h]; exact hpC k)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨yStar, hyStar_sph, φ_sub, hφ_mono, hyStar_lim⟩ :=
    (isCompact_sphere (0 : H₂) 1).tendsto_subseq hyStar_sphere
  have hyStar_ne : yStar ≠ 0 := fun h ↦ by
    have := hyStar_sph; rw [h, Metric.mem_sphere, dist_zero_right, norm_zero] at this
    norm_num at this
  have hyStar_adj : (fderiv ℝ g xBar).adjoint yStar = 0 := by
    have hadj_cont : ContinuousAt (fun x ↦ (fderiv ℝ g x).adjoint) xBar :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.continuousAt.comp
        (hg.continuousAt_fderiv one_ne_zero)
    have hlim_adj : Tendsto (fun k ↦ (fderiv ℝ g (z (φ_sub k))).adjoint (yStarSeq (φ_sub k)))
        atTop (𝓝 ((fderiv ℝ g xBar).adjoint yStar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((hadj_cont.tendsto.comp hz_tend).comp hφ_mono.tendsto_atTop).prodMk_nhds hyStar_lim)
    have hbd : ∀ k, ‖(fderiv ℝ g (z k)).adjoint (yStarSeq k)‖ ≤ γ k := fun k ↦ by
      refine norm_adjoint_le_of_ekeland_infDist (hz_ball_r2 k) (hγ_pos k) ?_ (hpC k)
        (by rw [← dist_eq_norm, hp_dist k]) (hz_not_mem k) fun w hw hne ↦ ?_
      · exact (hball_c1' (z k)
          (Metric.ball_subset_ball (half_lt_self hr).le (hz_ball_r2 k))).differentiableAt
          one_ne_zero |>.hasFDerivAt
      · exact hz_min k ⟨w, hw⟩ (fun heq ↦ hne (congrArg Subtype.val heq))
    have hγ_lim : Tendsto γ atTop (𝓝 0) := by
      have h1 : Tendsto N atTop atTop :=
        tendsto_atTop_mono (fun k ↦ by dsimp [N]; push_cast; linarith) tendsto_natCast_atTop_atTop
      exact (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).congr fun k ↦ by
        simp [γ]
    have hlim_0 : Tendsto (fun k ↦ (fderiv ℝ g (z (φ_sub k))).adjoint (yStarSeq (φ_sub k)))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hbd (φ_sub k))
          (hγ_lim.comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique hlim_adj hlim_0
  have hyStar_fr : ∀ k, yStarSeq k ∈ innerFrechetNormalCone C (p k) := fun k ↦
    smul_mem_innerFrechetNormalCone (inv_nonneg.mpr (norm_nonneg _))
      (sub_mem_innerFrechetNormalCone_of_isMinOn_norm (hpC k) fun y hy ↦ by
        rw [← dist_eq_norm, ← hp_dist k, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy)
  have hyStar_dir : yStar ∈ dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u) := by
    have hgz_le : ∀ k, ‖p k - g (z k)‖ ≤ ε (k + N₀) := fun k ↦ by
      rw [norm_sub_rev, ← dist_eq_norm, ← hp_dist k]
      have hle : Metric.infDist (g (z k)) C + γ k * dist (z k) (x (k + N₀)) ≤
          Metric.infDist (g (x (k + N₀))) C := hz_le k
      have hnn : 0 ≤ dist (z k) (x (k + N₀)) := dist_nonneg
      change _ ≤ ε (k + N₀) at hle
      linarith [mul_nonneg (hγ_pos k).le hnn]
    by_cases hu0 : u = 0
    · rw [hu0, map_zero, dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hC (g xBar)]
      have hp_lim : Tendsto p atTop (𝓝 (g xBar)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hg_lim : Tendsto (fun k ↦ ‖g (z k) - g xBar‖) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp
            (by simpa using (hg.continuousAt.tendsto.comp hz_tend).sub_const (g xBar))
        have hε_lim : Tendsto (fun k ↦ ε (k + N₀)) atTop (𝓝 0) := by
          refine squeeze_zero (fun k ↦ (hε_pos _).le) (fun k ↦ ?_)
            (by simpa [one_div, add_assoc] using
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (N₀ + 1)))
          have h2 : ε (k + N₀) ≤ N k * ε (k + N₀) :=
            le_mul_of_one_le_left (hε_pos _).le (hN_gt1 k).le
          exact ((h2.trans (hNk_lt_s k).le).trans (hx_norm (k + N₀)).le).trans_eq
            (by dsimp only [Function.comp_apply]; congr 1; push_cast; ring)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hε_lim.add hg_lim)
        calc ‖p k - g xBar‖ ≤ ‖p k - g (z k)‖ + ‖g (z k) - g xBar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (p k - g (z k)) (g (z k) - g xBar)
          _ ≤ ε (k + N₀) + ‖g (z k) - g xBar‖ := add_le_add (hgz_le k) le_rfl
      exact mem_innerLimitingNormalCone_iff_exists_seq.mpr
        ⟨fun k ↦ p (φ_sub k), fun k ↦ yStarSeq (φ_sub k), fun k ↦ hpC (φ_sub k),
          hp_lim.comp hφ_mono.tendsto_atTop, hyStar_lim, fun k ↦ hyStar_fr (φ_sub k)⟩
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let s : ℕ → ℝ := fun k ↦ ‖x (k + N₀) - xBar‖
      have hs_pos : ∀ k, 0 < s k := fun k ↦
        (mul_pos (by have := hN_gt1 k; linarith) (hε_pos (k + N₀))).trans (hNk_lt_s k)
      let t : ℕ → ℝ := fun k ↦ s k / ‖u‖
      have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos (hs_pos k) hu_pos
      have ht0 : Tendsto t atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ ?_)
          (by simpa [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (tendsto_add_atTop_nat (N₀ + 1))).div_const ‖u‖)
        dsimp [t, s]
        exact div_le_div_of_nonneg_right ((hx_norm (k + N₀)).le.trans_eq (by push_cast; ring))
          hu_pos.le
      let w_z : ℕ → H₁ := fun k ↦ (t k)⁻¹ • (z k - xBar)
      have hw_z_lim : Tendsto w_z atTop (𝓝 u) := by
        have hw_x_lim : Tendsto (fun k ↦ (t k)⁻¹ • (x (k + N₀) - xBar)) atTop (𝓝 u) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa [one_div] using
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                (tendsto_add_atTop_nat (N₀ + 1))).const_mul ‖u‖)
          have hcone := (hxdir (k + N₀)).2
          have heq : ‖u‖ • (x (k + N₀) - xBar) - s k • u =
              (s k) • ((t k)⁻¹ • (x (k + N₀) - xBar) - u) := by
            dsimp [t]
            rw [smul_sub, smul_sub, smul_smul, inv_div,
              mul_div_cancel₀ _ (hs_pos k).ne', ← smul_sub]
          rw [heq, norm_smul, Real.norm_of_nonneg (hs_pos k).le] at hcone
          have hdiv : ‖(t k)⁻¹ • (x (k + N₀) - xBar) - u‖ ≤ (1 / N k) * ‖u‖ :=
            (mul_le_mul_iff_right₀ (hs_pos k)).mp (by linarith)
          exact hdiv.trans_eq (by dsimp [N]; push_cast; ring)
        have hdiff_lim : Tendsto (fun k ↦ (t k)⁻¹ • (z k - x (k + N₀))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hsqrt_lim : Tendsto (fun k : ℕ ↦ ‖u‖ / Real.sqrt (N k)) atTop (𝓝 0) := by
            have h1 : Tendsto N atTop atTop := tendsto_atTop_mono
              (fun k ↦ by dsimp [N]; push_cast; linarith) tendsto_natCast_atTop_atTop
            simpa [div_eq_mul_inv] using
              (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul ‖u‖
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt_lim
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le), ← dist_eq_norm]
          have h1 := hz_dist_x k
          have h2 : N k * ε (k + N₀) < s k := hNk_lt_s k
          have hN_pos : 0 < N k := by have := hN_gt1 k; linarith
          have h3 : (t k)⁻¹ ≤ ‖u‖ / (N k * ε (k + N₀)) := by
            dsimp [t]; rw [inv_div]
            exact div_le_div_of_nonneg_left hu_pos.le (mul_pos hN_pos (hε_pos (k + N₀))) h2.le
          calc (t k)⁻¹ * dist (z k) (x (k + N₀))
              ≤ (‖u‖ / (N k * ε (k + N₀))) * (Real.sqrt (N k) * ε (k + N₀)) :=
                mul_le_mul h3 h1 dist_nonneg
                  (div_nonneg hu_pos.le (mul_nonneg hN_pos.le (hε_pos _).le))
            _ = ‖u‖ * Real.sqrt (N k) / N k := by field_simp [(hε_pos _).ne', hN_pos.ne']
            _ = ‖u‖ / Real.sqrt (N k) := by
                rw [div_eq_div_iff hN_pos.ne' (Real.sqrt_pos.mpr hN_pos).ne', mul_assoc,
                  Real.mul_self_sqrt hN_pos.le]
        have hsum := hw_x_lim.add hdiff_lim
        rw [add_zero] at hsum
        refine hsum.congr fun k ↦ ?_
        dsimp [w_z]; rw [← smul_add]; congr 1; abel
      let vSeq : ℕ → H₂ := fun k ↦ (t k)⁻¹ • (p k - g xBar)
      have hv_lim : Tendsto vSeq atTop (𝓝 (fderiv ℝ g xBar u)) := by
        have hg_sec : Tendsto (fun k ↦ (t k)⁻¹ • (g (z k) - g xBar)) atTop
            (𝓝 (fderiv ℝ g xBar u)) := by
          have hfd := (hg.differentiableAt one_ne_zero).hasFDerivAt
          have herr_lim : Tendsto (fun k ↦ (t k)⁻¹ • (g (z k) - g xBar -
              fderiv ℝ g xBar (z k - xBar))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
            intro η hη
            have hM : ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ‖w_z k‖ ≤ M :=
              ⟨‖u‖ + 1, by positivity,
                (hw_z_lim.eventually (Metric.ball_mem_nhds u zero_lt_one)).mono fun k hk ↦ by
                  have htri := norm_add_le (w_z k - u) u
                  rw [sub_add_cancel] at htri
                  linarith [show ‖w_z k - u‖ < 1 by
                    simpa [Metric.mem_ball, dist_eq_norm] using hk]⟩
            obtain ⟨M, hM_pos, hM_ev⟩ := hM
            obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
              (hz_tend.eventually (hfd.isLittleO.bound (div_pos (half_pos hη) hM_pos)))
            obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hM_ev
            refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
            have hbound := hK₁ k ((le_max_left _ _).trans hk)
            have hw_bd := hK₂ k ((le_max_right _ _).trans hk)
            have hzw_norm : ‖z k - xBar‖ = t k * ‖w_z k‖ := by
              rw [show z k - xBar = t k • w_z k by
                dsimp [w_z]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul],
                norm_smul, Real.norm_of_nonneg (ht_pos k).le]
            rw [hzw_norm] at hbound
            calc (t k)⁻¹ * ‖g (z k) - g xBar - fderiv ℝ g xBar (z k - xBar)‖
                ≤ (t k)⁻¹ * ((η / 2 / M) * (t k * ‖w_z k‖)) :=
                  mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (ht_pos k).le)
              _ = (η / 2 / M) * ‖w_z k‖ := by field_simp [(ht_pos k).ne']
              _ ≤ (η / 2 / M) * M := mul_le_mul_of_nonneg_left hw_bd (by positivity)
              _ = η / 2 := div_mul_cancel₀ (η / 2) hM_pos.ne'
              _ < η := half_lt_self hη
          have hlin_lim : Tendsto (fun k ↦ fderiv ℝ g xBar (w_z k)) atTop (𝓝 (fderiv ℝ g xBar u)) :=
            ((fderiv ℝ g xBar).continuous.tendsto u).comp hw_z_lim
          have hsum := hlin_lim.add herr_lim
          rw [add_zero] at hsum
          refine hsum.congr fun k ↦ ?_
          rw [show w_z k = (t k)⁻¹ • (z k - xBar) from rfl, map_smul, ← smul_add,
            add_sub_cancel]
        have hp_err : Tendsto (fun k ↦ (t k)⁻¹ • (p k - g (z k))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa [one_div, add_assoc] using
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                (tendsto_add_atTop_nat (N₀ + 1))).const_mul ‖u‖)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
          have h2 : N k * ε (k + N₀) < s k := hNk_lt_s k
          have hN_pos : 0 < N k := by have := hN_gt1 k; linarith
          have h3 : (t k)⁻¹ ≤ ‖u‖ / (N k * ε (k + N₀)) := by
            dsimp [t]; rw [inv_div]
            exact div_le_div_of_nonneg_left hu_pos.le (mul_pos hN_pos (hε_pos (k + N₀))) h2.le
          calc (t k)⁻¹ * ‖p k - g (z k)‖
              ≤ (‖u‖ / (N k * ε (k + N₀))) * ε (k + N₀) :=
                mul_le_mul h3 (hgz_le k) (norm_nonneg _)
                  (div_nonneg hu_pos.le (mul_nonneg hN_pos.le (hε_pos _).le))
            _ = ‖u‖ * (↑k + (↑N₀ + (1 + 1)))⁻¹ := by
                field_simp [(hε_pos _).ne']; dsimp [N]; push_cast; ring_nf
        have hsum := hg_sec.add hp_err
        rw [add_zero] at hsum
        refine hsum.congr fun k ↦ ?_
        dsimp [vSeq]; rw [← smul_add]; congr 1; abel
      refine ⟨hx, fun k ↦ t (φ_sub k), fun k ↦ vSeq (φ_sub k), fun k ↦ yStarSeq (φ_sub k),
        fun k ↦ ht_pos (φ_sub k), ht0.comp hφ_mono.tendsto_atTop,
        hv_lim.comp hφ_mono.tendsto_atTop, hyStar_lim, fun k ↦ ?_⟩
      have heq : g xBar + t (φ_sub k) • vSeq (φ_sub k) = p (φ_sub k) := by
        dsimp [vSeq]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ_sub k)).ne', one_smul,
          add_sub_cancel]
      exact heq ▸ hyStar_fr (φ_sub k)
  exact hyStar_ne (hfos yStar hyStar_dir hyStar_adj)

/-- Nondirectional FOSCMS-to-MSCQ: in finite dimension, if `C` is closed, `xBar ∈ g ⁻¹' C`,
`g` is `C¹` at `xBar`, and `HasFOSCMS g C xBar`, then `HasMSCQ g C xBar`. -/
theorem HasFOSCMS.hasMSCQ {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {xBar : H₁}
    (hx : xBar ∈ g ⁻¹' C) (hg : ContDiffAt ℝ 1 g xBar) (hfos : HasFOSCMS g C xBar) :
    HasMSCQ g C xBar := by
  by_contra hnot
  rw [hasMSCQ_iff_exists] at hnot
  push Not at hnot
  have hfail : ∀ k : ℕ, ∃ x ∈ Metric.ball xBar (1 / ((k : ℝ) + 1)),
      ((k : ℝ) + 1) * Metric.infDist (g x) C < Metric.infDist x (g ⁻¹' C) := fun k ↦ by
    have := hnot hx ((k : ℝ) + 1) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
    exact this
  choose x hxball hxlt using hfail
  have hx_ne : ∀ k, x k ≠ xBar := fun k hk ↦ by
    have h1 := hxlt k
    rw [hk, Metric.infDist_zero_of_mem hx] at h1
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      (Metric.infDist_nonneg (x := g xBar) (s := C))]
  let v : ℕ → H₁ := fun k ↦ ‖x k - xBar‖⁻¹ • (x k - xBar)
  have hv_sph : ∀ k, v k ∈ Metric.sphere (0 : H₁) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx_ne k)))]
  obtain ⟨uBar, huBar_sph, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : H₁) 1).tendsto_subseq hv_sph
  have huBar_ne : uBar ≠ 0 := fun h ↦ by
    have := huBar_sph; rw [h, Metric.mem_sphere, dist_zero_right, norm_zero] at this
    norm_num at this
  obtain ⟨κ, hκ, _, δ, hδ, ρ, hρ, hbound⟩ := (hfos uBar huBar_ne).hasDirMSCQ hC hx hg
  have ht_pos : ∀ k, 0 ≤ ‖x (φ k) - xBar‖ := fun _ ↦ norm_nonneg _
  have ht0 : Tendsto (fun k ↦ ‖x (φ k) - xBar‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp (hxball (φ k))).le
  have hev := eventually_smul_mem_dirNhd hδ hρ ht_pos ht0 hu_lim
  obtain ⟨k, hk_dir, hk_gt⟩ :=
    (hev.and (eventually_atTop.mpr ⟨Nat.ceil κ + 1, fun m hm ↦ hm⟩)).exists
  have hsub : x (φ k) - xBar ∈ dirNhd δ ρ uBar := by
    have heq : ‖x (φ k) - xBar‖ • v (φ k) = x (φ k) - xBar := by
      have hne_k : ‖x (φ k) - xBar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx_ne (φ k)))
      dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hne_k, one_smul]
    exact heq ▸ hk_dir
  have h1 := hbound (x (φ k)) hsub
  have h2 := hxlt (φ k)
  have hk_ge : κ < (φ k : ℝ) + 1 := by
    have hle1 : κ ≤ Nat.ceil κ := Nat.le_ceil κ
    have hle2 : Nat.ceil κ + 1 ≤ φ k := hk_gt.trans (hφ_mono.id_le k)
    have hle3 : (Nat.ceil κ : ℝ) + 1 ≤ (φ k : ℝ) := by exact_mod_cast hle2
    linarith
  have h3 : κ * Metric.infDist (g (x (φ k))) C ≤
      ((φ k : ℝ) + 1) * Metric.infDist (g (x (φ k))) C :=
    mul_le_mul_of_nonneg_right hk_ge.le Metric.infDist_nonneg
  linarith

end GfrererFOSCMS

/-! ### Part 5: `[Nontrivial]` Witnesses -/

section Witnesses

private lemma eucl2_quad_contDiffAt :
    ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 1 + x 0 ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
  have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + x 0 ^ 2) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff).add (hc0.pow 2)
  exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).contDiffAt

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the nonlinear map
`g x = (x₀, x₁ + x₀²)` into `coordAxesSet` at `0` in direction `e₀` satisfies `HasDirFOSCMS` (with
`Dg = id`!) and hence `HasDirMSCQ`. -/
theorem hasDirFOSCMS_coordAxesSet_quad_witness :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      x 0 • EuclideanSpace.single 0 1 + (x 1 + x 0 ^ 2) • EuclideanSpace.single 1 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    HasDirFOSCMS g coordAxesSet 0 e₀ ∧ HasDirMSCQ g coordAxesSet 0 e₀ := by
  intro g e₀
  have hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 0 := p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 0 := p1.hasFDerivAt
    have hp0_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
      simpa [p0] using (hp0.pow 2)
    have hsm0 := hp0.smul_const e₀
    have hsm1 := (hp1.add hp0_sq).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have htot := hsm0.add hsm1
    convert htot using 1
    ext v i
    fin_cases i <;> simp [p0, p1, e₀]
  have hfos : HasDirFOSCMS g coordAxesSet 0 e₀ := by
    rw [HasDirFOSCMS.iff_of_hasFDerivAt hderiv]
    intro yStar _ hadj
    rwa [ContinuousLinearMap.adjoint_id] at hadj
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ g ⁻¹' coordAxesSet := by
    simp [g, mem_coordAxesSet_iff]
  exact ⟨hfos, hfos.hasDirMSCQ isClosed_coordAxesSet h0_mem eucl2_quad_contDiffAt⟩

/-- Directional vs. nondirectional and MSCQ vs. FOSCMS separation witness on `ℝ`: `x ↦ x ^ 3` into
`Set.Iic 0` at `0` satisfies `HasDirMSCQ` in direction `-1`, while failing `HasDirFOSCMS` in
direction `-1`, failing `HasDirMSCQ` in direction `1`, and failing `HasMSCQ`. -/
theorem hasDirMSCQ_cube_neg_one_witness :
    HasDirMSCQ (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 (-1) ∧
      ¬ HasDirFOSCMS (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 (-1) ∧
      ¬ HasDirMSCQ (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 1 ∧
      ¬ HasMSCQ (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 := by
  have hmscq_neg : HasDirMSCQ (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 (-1) := by
    refine ⟨1, zero_lt_one, by simp, 1, zero_lt_one, 1 / 2, by norm_num, fun x hxdir ↦ ?_⟩
    have hx_nonpos : x ≤ 0 := by
      have hcone := hxdir.2
      rw [sub_zero, norm_neg, norm_one, one_smul, Real.norm_eq_abs, smul_eq_mul, mul_neg, mul_one,
        Real.norm_eq_abs] at hcone
      by_contra! hx_pos
      rw [abs_of_pos hx_pos] at hcone
      have h2x : |x - -x| = 2 * x := by
        rw [show x - -x = 2 * x by ring, abs_of_pos (by positivity)]
      rw [h2x] at hcone
      linarith
    have hx_mem : x ∈ (fun t : ℝ ↦ t ^ 3) ⁻¹' Set.Iic 0 := by
      change x ^ 3 ≤ 0
      nlinarith [sq_nonneg x]
    rw [Metric.infDist_zero_of_mem hx_mem]
    exact mul_nonneg zero_le_one Metric.infDist_nonneg
  have hnot_fos : ¬ HasDirFOSCMS (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 (-1) := by
    have hderiv : HasFDerivAt (fun x : ℝ ↦ x ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt
    rw [HasDirFOSCMS.iff_of_hasFDerivAt hderiv]
    intro h
    have h1_mem : (1 : ℝ) ∈ dirLimitingNormalCone (Set.Iic 0) ((0 : ℝ) ^ 3)
        ((0 : ℝ →L[ℝ] ℝ) (-1)) := by
      rw [zero_apply, show (0 : ℝ) ^ 3 = 0 by norm_num,
        dirLimitingNormalCone_zero_eq_innerLimitingNormalCone isClosed_Iic 0,
        mem_innerLimitingNormalCone_Iic_iff]
      exact ⟨le_rfl, zero_le_one, fun hlt ↦ False.elim (lt_irrefl 0 hlt)⟩
    have h10 := h 1 h1_mem (by simp)
    norm_num at h10
  have hnot_pos : ¬ HasDirMSCQ (fun x : ℝ ↦ x ^ 3) (Set.Iic 0) 0 1 := by
    rintro ⟨κ, hκ, _, δ, hδ, ρ, hρ, hbound⟩
    let t : ℝ := min (δ / 2) (1 / Real.sqrt (2 * (κ + 1)))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
    have ht_dir : t - 0 ∈ dirNhd δ ρ (1 : ℝ) := by
      rw [sub_zero, mem_dirNhd_iff, Real.norm_eq_abs, abs_of_pos ht_pos]
      refine ⟨(min_le_left _ _).trans_lt (half_lt_self hδ), ?_⟩
      simp only [norm_one, smul_eq_mul, mul_one, one_mul, sub_self, norm_zero]
      exact mul_nonneg hρ.le ht_pos.le
    have hpre_eq : (fun x : ℝ ↦ x ^ 3) ⁻¹' Set.Iic 0 = Set.Iic 0 := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun hy ↦ by by_contra! hy_pos; linarith [pow_pos hy_pos 3],
        fun hy ↦ by nlinarith [sq_nonneg y]⟩
    have hinf_lhs : Metric.infDist t ((fun x : ℝ ↦ x ^ 3) ⁻¹' Set.Iic 0) = t := by
      rw [hpre_eq]
      refine le_antisymm ?_ (Metric.le_infDist ⟨0, le_rfl⟩ |>.mpr fun y hy ↦ ?_)
      · simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos] using
          Metric.infDist_le_dist_of_mem (x := t) (s := Set.Iic 0) (Set.mem_Iic.mpr le_rfl)
      · rw [Real.dist_eq, abs_of_pos (by linarith [Set.mem_Iic.mp hy])]
        linarith [Set.mem_Iic.mp hy]
    have hinf_rhs : Metric.infDist (t ^ 3) (Set.Iic 0) ≤ t ^ 3 := by
      have hmem := Metric.infDist_le_dist_of_mem (x := t ^ 3) (s := Set.Iic 0)
        (Set.mem_Iic.mpr le_rfl)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos ht_pos 3)] at hmem
    have hb := hbound t ht_dir
    rw [hinf_lhs] at hb
    have h1 : t ≤ κ * t ^ 3 := hb.trans (mul_le_mul_of_nonneg_left hinf_rhs hκ.le)
    have h2 : 1 ≤ κ * t ^ 2 := by nlinarith
    have ht_le : t ^ 2 ≤ 1 / (2 * (κ + 1)) := by
      have h3 : t ≤ 1 / Real.sqrt (2 * (κ + 1)) := min_le_right _ _
      calc t ^ 2 ≤ (1 / Real.sqrt (2 * (κ + 1))) ^ 2 :=
            sq_le_sq' (by linarith) h3
        _ = 1 / (2 * (κ + 1)) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hlt : κ * t ^ 2 < 1 := by
      calc κ * t ^ 2 ≤ κ * (1 / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left ht_le hκ.le
        _ = (1 / 2 : ℝ) * (κ / (κ + 1)) := by field_simp
        _ < (1 / 2 : ℝ) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by norm_num)
        _ < 1 := by norm_num
    linarith
  exact ⟨hmscq_neg, hnot_fos, hnot_pos, fun hmscq ↦ hnot_pos (hmscq.hasDirMSCQ 1)⟩

/-- Negative `[Nontrivial]` witness on `ℝ`: `x ↦ x ^ 2` into `Set.Iic 0` at `0` fails both
`HasDirMSCQ` and `HasDirFOSCMS` in direction `1` (as well as `HasMSCQ`). -/
theorem not_hasDirMSCQ_sq_zero_witness :
    ¬ HasDirMSCQ (fun x : ℝ ↦ x ^ 2) (Set.Iic 0) 0 1 ∧
      ¬ HasDirFOSCMS (fun x : ℝ ↦ x ^ 2) (Set.Iic 0) 0 1 ∧
      ¬ HasMSCQ (fun x : ℝ ↦ x ^ 2) (Set.Iic 0) 0 := by
  have hnot_mscq : ¬ HasDirMSCQ (fun x : ℝ ↦ x ^ 2) (Set.Iic 0) 0 1 := by
    rintro ⟨κ, hκ, _, δ, hδ, ρ, hρ, hbound⟩
    let t : ℝ := min (δ / 2) (1 / (2 * (κ + 1)))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
    have ht_dir : t - 0 ∈ dirNhd δ ρ (1 : ℝ) := by
      rw [sub_zero, mem_dirNhd_iff, Real.norm_eq_abs, abs_of_pos ht_pos]
      refine ⟨(min_le_left _ _).trans_lt (half_lt_self hδ), ?_⟩
      simp only [norm_one, smul_eq_mul, mul_one, one_mul, sub_self, norm_zero]
      exact mul_nonneg hρ.le ht_pos.le
    have hpre_eq : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0 = {0} := by
      ext y; simp [le_antisymm_iff]
    have hinf_lhs : Metric.infDist t ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) = t := by
      rw [hpre_eq, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hinf_rhs : Metric.infDist (t ^ 2) (Set.Iic 0) ≤ t ^ 2 := by
      have hmem := Metric.infDist_le_dist_of_mem (x := t ^ 2) (s := Set.Iic 0)
        (Set.mem_Iic.mpr le_rfl)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (sq_pos_of_pos ht_pos)] at hmem
    have hb := hbound t ht_dir
    rw [hinf_lhs] at hb
    have h1 : t ≤ κ * t ^ 2 := hb.trans (mul_le_mul_of_nonneg_left hinf_rhs hκ.le)
    have h2 : 1 ≤ κ * t := by nlinarith
    have hlt : κ * t < 1 := by
      calc κ * t ≤ κ * (1 / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
        _ = (1 / 2 : ℝ) * (κ / (κ + 1)) := by field_simp
        _ < (1 / 2 : ℝ) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by norm_num)
        _ < 1 := by norm_num
    linarith
  have hnot_fos : ¬ HasDirFOSCMS (fun x : ℝ ↦ x ^ 2) (Set.Iic 0) 0 1 := by
    have hderiv : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
    rw [HasDirFOSCMS.iff_of_hasFDerivAt hderiv]
    intro h
    have h1_mem : (1 : ℝ) ∈ dirLimitingNormalCone (Set.Iic 0) ((0 : ℝ) ^ 2)
        ((0 : ℝ →L[ℝ] ℝ) 1) := by
      rw [zero_apply, show (0 : ℝ) ^ 2 = 0 by norm_num,
        dirLimitingNormalCone_zero_eq_innerLimitingNormalCone isClosed_Iic 0,
        mem_innerLimitingNormalCone_Iic_iff]
      exact ⟨le_rfl, zero_le_one, fun hlt ↦ False.elim (lt_irrefl 0 hlt)⟩
    have h10 := h 1 h1_mem (by simp)
    norm_num at h10
  exact ⟨hnot_mscq, hnot_fos, fun hmscq ↦ hnot_mscq (hmscq.hasDirMSCQ 1)⟩

end Witnesses

end VariationalAnalysis
