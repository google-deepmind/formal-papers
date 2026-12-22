/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalSubregularity
public import PaperLib.Optimization.VariationalAnalysis.HyperboloidMultiplier

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Directional First-Order Constraint Calculus and Nondegeneracy

Directional first-order tangent, directional limiting normal, subspace Fréchet normal, and
directional nondegeneracy calculus for smooth constraint systems `g ⁻¹' C` under directional metric
subregularity (`HasDirMSCQWith`):

1. **First-order directional calculus**: under `HasDirMSCQWith g C xBar uBar κ` and
   `ContDiffAt ℝ 1 g xBar` in finite dimension, on an open neighborhood `U` of `uBar`:
   - `posTangentConeAt (g ⁻¹' C) xBar ∩ U = Dg ⁻¹' (posTangentConeAt C (g xBar)) ∩ U`,
   - `Metric.infDist u (posTangentConeAt (g ⁻¹' C) xBar) ≤`
     `κ * Metric.infDist (Dg u) (posTangentConeAt C (g xBar))`,
   - `posTangentConeAt (posTangentConeAt (g ⁻¹' C) xBar) u =`
     `Dg ⁻¹' (posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u))`,
   - `dirLimitingNormalCone (g ⁻¹' C) xBar u ⊆`
     `Dg.adjoint '' dirLimitingNormalCone C (g xBar) (Dg u)`,
   - `innerLimitingNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u ⊆`
     `Dg.adjoint '' innerLimitingNormalCone (posTangentConeAt C (g xBar)) (Dg u)`.
2. **Subspace Fréchet normal cone and directional nondegeneracy**:
   - under the subspace condition `T_{T_C(g(xBar))}(Dg u) + L ⊆ T_{T_C(g(xBar))}(Dg u)` and
     `Dg(H₁) + L = H₂`, exact Fréchet normal cone equality,
   - under directional nondegeneracy at `uBar`, both `HasDirMSCQ` and the subspace condition with
     `L = Convex.linealitySpace (dirClarkeTangentCone C (g xBar) (Dg uBar))` hold at `uBar`.
3. **`[Nontrivial]` witnesses**: positive `EuclideanSpace ℝ (Fin 2)` witness for directional
   first-order calculus, nondegeneracy, and the subspace condition on `coordAxesSet`, and negative
   witness on `ℝ` showing failure of `posTangentConeAt` preimage equality without `HasDirMSCQ`.

## Main declarations

- `VariationalAnalysis.posTangentConeAt_preimage_subset_fderiv`,
  `VariationalAnalysis.HasDirMSCQ.mem_posTangentConeAt_preimage_iff`,
  `VariationalAnalysis.posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ`,
  `VariationalAnalysis.HasDirMSCQWith.infDist_posTangentConeAt_preimage_le`,
  `VariationalAnalysis.posTangentConeAt_posTangentConeAt_preimage_eq_of_isOpen`,
  `VariationalAnalysis.HasDirMSCQWith.dirLimitingNormalCone_preimage_subset`,
  `VariationalAnalysis.innerLimitingNormalCone_posTangentConeAt_preimage_subset_of_isOpen`.
- `VariationalAnalysis.innerFrechetNormalCone_posTangentConeAt_preimage_eq_of_isOpen`,
  `VariationalAnalysis.hasDirMSCQ_of_directionalNondegeneracy`,
  `VariationalAnalysis.exists_submodule_of_directionalNondegeneracy`,
  `VariationalAnalysis.exists_isOpen_nhds_firstOrder_calculus_of_hasDirMSCQWith`.
- `VariationalAnalysis.dirFirstOrder_calculus_coordAxesSet_witness`,
  `VariationalAnalysis.not_posTangentConeAt_preimage_sq_zero_witness`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma tendsto_inv_smul_fderiv_remainder {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {Dg : E₁ →L[ℝ] E₂} {xBar u : E₁} (hg : HasFDerivAt g Dg xBar)
    {t : ℕ → ℝ} {uSeq : ℕ → E₁} (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hu : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun k ↦ (t k)⁻¹ • (g (xBar + t k • uSeq k) - g xBar - Dg (t k • uSeq k)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ‖u‖ + 1
  have hM_pos : 0 < M := by positivity
  have hcurve : Tendsto (fun k ↦ xBar + t k • uSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht0.smul hu)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hcurve.eventually (hg.isLittleO.bound (div_pos (half_pos hε) hM_pos)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds u zero_lt_one))
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
  have hbound := hK₁ k ((le_max_left _ _).trans hk)
  have hu_ball : ‖uSeq k - u‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hK₂ k ((le_max_right _ _).trans hk)
  have hu_bd : ‖uSeq k‖ ≤ M := by
    have htri := norm_add_le (uSeq k - u) u
    rw [sub_add_cancel] at htri
    linarith
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le] at hbound
  calc (t k)⁻¹ * ‖g (xBar + t k • uSeq k) - g xBar - Dg (t k • uSeq k)‖
      ≤ (t k)⁻¹ * ((ε / 2 / M) * (t k * ‖uSeq k‖)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (ht_pos k).le)
    _ = (ε / 2 / M) * ‖uSeq k‖ := by field_simp [(ht_pos k).ne']
    _ ≤ (ε / 2 / M) * M := mul_le_mul_of_nonneg_left hu_bd (by positivity)
    _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM_pos.ne'
    _ < ε := half_lt_self hε

private lemma tendsto_inv_smul_secant_fderiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {Dg : E₁ →L[ℝ] E₂} {xBar u : E₁} (hg : HasFDerivAt g Dg xBar)
    {t : ℕ → ℝ} {uSeq : ℕ → E₁} (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hu : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun k ↦ (t k)⁻¹ • (g (xBar + t k • uSeq k) - g xBar)) atTop (𝓝 (Dg u)) := by
  have hlin : Tendsto (fun k ↦ Dg (uSeq k)) atTop (𝓝 (Dg u)) :=
    (Dg.continuous.tendsto u).comp hu
  have hsum := hlin.add (tendsto_inv_smul_fderiv_remainder hg ht_pos ht0 hu)
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
  abel

private lemma mem_innerLimitingNormalCone_of_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {y yStar : H}
    {ySeq yStarSeq : ℕ → H} (hy : Tendsto ySeq atTop (𝓝 y))
    (hyStar : Tendsto yStarSeq atTop (𝓝 yStar))
    (hmem : ∀ k, yStarSeq k ∈ innerLimitingNormalCone C (ySeq k)) :
    yStar ∈ innerLimitingNormalCone C y := by
  have hex : ∀ k : ℕ, ∃ c η : H, c ∈ C ∧ dist c (ySeq k) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      dist η (yStarSeq k) < (1 : ℝ) / ((k : ℝ) + 1) ∧ η ∈ innerFrechetNormalCone C c := fun k ↦ by
    obtain ⟨u, w, huC, hu, hw, hfr⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp (hmem k)
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, hnu, hnw⟩ :=
      ((hu.eventually (Metric.ball_mem_nhds (ySeq k) hr)).and
        (hw.eventually (Metric.ball_mem_nhds (yStarSeq k) hr))).exists
    exact ⟨u n, w n, huC n, hnu, hnw, hfr n⟩
  choose c η hcC hcdist hηdist hfr using hex
  have hc_lim : Tendsto c atTop (𝓝 y) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + dist (ySeq k) y) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := tendsto_iff_dist_tendsto_zero.mp hy
      simpa using h1.add h2
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h0
    exact (dist_triangle (c k) (ySeq k) y).trans (add_le_add (hcdist k).le le_rfl)
  have hη_lim : Tendsto η atTop (𝓝 yStar) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + dist (yStarSeq k) yStar)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := tendsto_iff_dist_tendsto_zero.mp hyStar
      simpa using h1.add h2
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h0
    exact (dist_triangle (η k) (yStarSeq k) yStar).trans (add_le_add (hηdist k).le le_rfl)
  exact mem_innerLimitingNormalCone_iff_exists_seq.mpr ⟨c, η, hcC, hc_lim, hη_lim, hfr⟩

private lemma innerLimitingNormalCone_congr_nhds {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S₁ S₂ U : Set H} {u : H}
    (hU : U ∈ 𝓝 u) (hEq : S₁ ∩ U = S₂ ∩ U) :
    innerLimitingNormalCone S₁ u = innerLimitingNormalCone S₂ u := by
  have hfr_eq : ∀ {A B : Set H} {x : H}, A ∩ U = B ∩ U → x ∈ interior U →
      frechetNormalCone A x = frechetNormalCone B x := fun {A B x} hAB hx ↦ by
    have hUx : U ∈ 𝓝 x := Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    have hx_mem : x ∈ A ↔ x ∈ B := by
      simpa [Set.mem_inter_iff, mem_of_mem_nhds hUx] using congrArg (x ∈ ·) hAB
    have hnhds : 𝓝[A] x = 𝓝[B] x := by
      rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hUx), hAB,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hUx)]
    ext ξ
    simp only [mem_frechetNormalCone_iff, hx_mem, hnhds]
  have aux : ∀ {A B : Set H}, A ∩ U = B ∩ U →
      innerLimitingNormalCone A u ⊆ innerLimitingNormalCone B u :=
    fun {A B} hAB v ⟨uSeq, η, hmem, hs, hη⟩ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually (interior_mem_nhds.mpr hU))
      refine ⟨fun n ↦ uSeq (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
        hs.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
      have h_eq := hfr_eq hAB (hN _ (Nat.le_add_left N n))
      have hmem' := hmem (n + N)
      rw [h_eq] at hmem'
      exact hmem'
  exact Subset.antisymm (aux hEq) (aux hEq.symm)

/-! ### Part 1: Directional Calculus under Metric Subregularity (`[GfrYeZh19, Prop. 5]`) -/

section FirstOrderCalculus

/-- Unconditional tangent-cone chain inclusion for preimages: if `HasFDerivAt g Dg xBar`, then
`posTangentConeAt (g ⁻¹' C) xBar ⊆ Dg ⁻¹' (posTangentConeAt C (g xBar))`. -/
theorem posTangentConeAt_preimage_subset_fderiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {Dg : E₁ →L[ℝ] E₂} {C : Set E₂} {xBar : E₁}
    (hg : HasFDerivAt g Dg xBar) :
    posTangentConeAt (g ⁻¹' C) xBar ⊆ Dg ⁻¹' (posTangentConeAt C (g xBar)) := by
  intro u hu
  obtain ⟨t, uSeq, ht_pos, ht0, hu_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu
  have hlim : Tendsto (fun k ↦ (t k)⁻¹ • (g (xBar + t k • uSeq k) - g xBar)) atTop
      (𝓝 (Dg u)) := tendsto_inv_smul_secant_fderiv hg ht_pos ht0 hu_tend
  change Dg u ∈ posTangentConeAt C (g xBar)
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨t, fun k ↦ (t k)⁻¹ • (g (xBar + t k • uSeq k) - g xBar), ht_pos, ht0, hlim, fun k ↦ ?_⟩
  have heq : g xBar + t k • ((t k)⁻¹ • (g (xBar + t k • uSeq k) - g xBar)) =
      g (xBar + t k • uSeq k) := by
    rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
  rw [heq]
  exact hmem k

/-- Under `HasDirMSCQ g C xBar u` and `HasFDerivAt g Dg xBar`,
`u ∈ posTangentConeAt (g ⁻¹' C) xBar ↔ Dg u ∈ posTangentConeAt C (g xBar)`. -/
theorem HasDirMSCQ.mem_posTangentConeAt_preimage_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar u : H₁}
    (hsub : HasDirMSCQ g C xBar u) (hg : HasFDerivAt g Dg xBar) :
    u ∈ posTangentConeAt (g ⁻¹' C) xBar ↔ Dg u ∈ posTangentConeAt C (g xBar) := by
  refine ⟨fun hu ↦ posTangentConeAt_preimage_subset_fderiv hg hu, fun hDg ↦ ?_⟩
  rcases hsub with ⟨κ, hκ, hx, δ, hδ, ρ, hρ, hbound⟩
  obtain ⟨t, vSeq, ht_pos, ht0, hv_tend, hCmem⟩ :=
    mem_posTangentConeAt_iff_exists_seq_pos.mp hDg
  have hdir_ev := eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht0
    (tendsto_const_nhds (x := u))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdir_ev
  let t' : ℕ → ℝ := fun k ↦ t (k + N)
  let v' : ℕ → H₂ := fun k ↦ vSeq (k + N)
  have ht'_pos : ∀ k, 0 < t' k := fun k ↦ ht_pos (k + N)
  have ht'0 : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have hv'_tend : Tendsto v' atTop (𝓝 (Dg u)) := hv_tend.comp (tendsto_add_atTop_nat N)
  have hlim_zero : Tendsto (fun k ↦ κ * ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖)
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ (t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k)
        atTop (𝓝 (Dg u - Dg u)) :=
      (tendsto_inv_smul_secant_fderiv hg ht'_pos ht'0 tendsto_const_nhds).sub hv'_tend
    rw [sub_self] at hdiff
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hdiff).const_mul κ
  have hinf_o : Tendsto (fun k ↦ (t' k)⁻¹ * Metric.infDist (xBar + t' k • u) (g ⁻¹' C))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ mul_nonneg (inv_nonneg.mpr (ht'_pos k).le) Metric.infDist_nonneg)
      (fun k ↦ ?_) hlim_zero
    have hb : Metric.infDist (xBar + t' k • u) (g ⁻¹' C) ≤
        κ * Metric.infDist (g (xBar + t' k • u)) C := by
      simpa [add_sub_cancel_left] using hbound (xBar + t' k • u) (by
        simpa [add_sub_cancel_left] using hN (k + N) (Nat.le_add_left N k))
    have him : Metric.infDist (g (xBar + t' k • u)) C ≤
        ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖ := by
      simpa [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (x := g (xBar + t' k • u)) (hCmem (k + N))
    have hnorm_eq : (t' k)⁻¹ * ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖ =
        ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ := by
      calc (t' k)⁻¹ * ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖
          = ‖(t' k)⁻¹ • (g (xBar + t' k • u) - (g xBar + t' k • v' k))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le)]
        _ = ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ := by
            congr 1; rw [sub_add_eq_sub_sub, smul_sub, smul_sub, smul_smul,
              inv_mul_cancel₀ (ht'_pos k).ne', one_smul]
    calc (t' k)⁻¹ * Metric.infDist (xBar + t' k • u) (g ⁻¹' C)
        ≤ (t' k)⁻¹ * (κ * ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left him hκ.le))
            (inv_nonneg.mpr (ht'_pos k).le)
      _ = κ * ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ := by rw [← hnorm_eq]; ring
  have hex : ∀ k : ℕ, ∃ z ∈ g ⁻¹' C, dist (xBar + t' k • u) z <
      Metric.infDist (xBar + t' k • u) (g ⁻¹' C) + t' k / ((k : ℝ) + 1) := fun k ↦
    (Metric.infDist_lt_iff ⟨xBar, hx⟩).mp
      (lt_add_of_pos_right _ (div_pos (ht'_pos k) (by positivity)))
  choose z hz_mem hz_dist using hex
  refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨t', fun k ↦ (t' k)⁻¹ • (z k - xBar), ht'_pos, ht'0, ?_, fun k ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [one_div] using hinf_o.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have heq : (t' k)⁻¹ • (z k - xBar) - u = (t' k)⁻¹ • (z k - (xBar + t' k • u)) := by
      calc (t' k)⁻¹ • (z k - xBar) - u
          = (t' k)⁻¹ • (z k - xBar) - (t' k)⁻¹ • (t' k • u) := by
            rw [smul_smul, inv_mul_cancel₀ (ht'_pos k).ne', one_smul]
        _ = (t' k)⁻¹ • (z k - (xBar + t' k • u)) := by rw [← smul_sub, sub_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le), norm_sub_rev,
      ← dist_eq_norm]
    calc (t' k)⁻¹ * dist (xBar + t' k • u) (z k)
        ≤ (t' k)⁻¹ * (Metric.infDist (xBar + t' k • u) (g ⁻¹' C) + t' k / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hz_dist k).le (inv_nonneg.mpr (ht'_pos k).le)
      _ = (t' k)⁻¹ * Metric.infDist (xBar + t' k • u) (g ⁻¹' C) + ((k : ℝ) + 1)⁻¹ := by
          field_simp [(ht'_pos k).ne']
  · have heq : xBar + t' k • ((t' k)⁻¹ • (z k - xBar)) = z k := by
      rw [smul_smul, mul_inv_cancel₀ (ht'_pos k).ne', one_smul, add_sub_cancel]
    exact heq ▸ hz_mem k

/-- Local tangent-cone preimage formula: on any set `U` where `∀ u ∈ U, HasDirMSCQ g C xBar u`
(with `HasFDerivAt g Dg xBar`),
`posTangentConeAt (g ⁻¹' C) xBar ∩ U = Dg ⁻¹' posTangentConeAt C (g xBar) ∩ U`. -/
theorem posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar : H₁} {U : Set H₁}
    (hg : HasFDerivAt g Dg xBar) (hU : ∀ u ∈ U, HasDirMSCQ g C xBar u) :
    posTangentConeAt (g ⁻¹' C) xBar ∩ U = Dg ⁻¹' (posTangentConeAt C (g xBar)) ∩ U := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  exact and_congr_left fun huU ↦ (hU u huU).mem_posTangentConeAt_preimage_iff hg

/-- Directional tangent-cone distance estimate: in finite dimension, if `HasDirMSCQWith g C xBar
u κ` and `HasFDerivAt g Dg xBar`, then `Metric.infDist u (posTangentConeAt (g ⁻¹' C) xBar) ≤` `κ
* Metric.infDist (Dg u) (posTangentConeAt C (g xBar))`. -/
theorem HasDirMSCQWith.infDist_posTangentConeAt_preimage_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar u : H₁} {κ : ℝ}
    (hsub : HasDirMSCQWith g C xBar u κ) (hg : HasFDerivAt g Dg xBar) :
    Metric.infDist u (posTangentConeAt (g ⁻¹' C) xBar) ≤
      κ * Metric.infDist (Dg u) (posTangentConeAt C (g xBar)) := by
  rcases hsub with ⟨hκ, hx, δ, hδ, ρ, hρ, hbound⟩
  rw [← div_le_iff₀' hκ]
  refine (Metric.le_infDist (x := Dg u) ⟨0, zero_mem_posTangentConeAt_of_mem hx⟩).mpr fun v hv ↦ ?_
  rw [div_le_iff₀' hκ]
  obtain ⟨t, vSeq, ht_pos, ht0, hv_tend, hCmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hv
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht0 (tendsto_const_nhds (x := u)))
  let t' : ℕ → ℝ := fun k ↦ t (k + N)
  let v' : ℕ → H₂ := fun k ↦ vSeq (k + N)
  have ht'_pos : ∀ k, 0 < t' k := fun k ↦ ht_pos (k + N)
  have ht'0 : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have hv'_tend : Tendsto v' atTop (𝓝 v) := hv_tend.comp (tendsto_add_atTop_nat N)
  have hex : ∀ k : ℕ, ∃ z ∈ g ⁻¹' C, dist (xBar + t' k • u) z <
      Metric.infDist (xBar + t' k • u) (g ⁻¹' C) + t' k / ((k : ℝ) + 1) := fun k ↦
    (Metric.infDist_lt_iff ⟨xBar, hx⟩).mp
      (lt_add_of_pos_right _ (div_pos (ht'_pos k) (by positivity)))
  choose z hz_mem hz_dist using hex
  let pSeq : ℕ → H₁ := fun k ↦ (t' k)⁻¹ • (z k - xBar)
  have hp_bd_seq : ∀ k, ‖pSeq k - u‖ ≤
      κ * ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hb : Metric.infDist (xBar + t' k • u) (g ⁻¹' C) ≤
        κ * Metric.infDist (g (xBar + t' k • u)) C := by
      simpa [add_sub_cancel_left] using hbound (xBar + t' k • u) (by
        simpa [add_sub_cancel_left] using hN (k + N) (Nat.le_add_left N k))
    have him : Metric.infDist (g (xBar + t' k • u)) C ≤
        ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖ := by
      simpa [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (x := g (xBar + t' k • u)) (hCmem (k + N))
    have heq : pSeq k - u = (t' k)⁻¹ • (z k - (xBar + t' k • u)) := by
      dsimp [pSeq]
      calc (t' k)⁻¹ • (z k - xBar) - u
          = (t' k)⁻¹ • (z k - xBar) - (t' k)⁻¹ • (t' k • u) := by
            rw [smul_smul, inv_mul_cancel₀ (ht'_pos k).ne', one_smul]
        _ = (t' k)⁻¹ • (z k - (xBar + t' k • u)) := by rw [← smul_sub, sub_sub]
    have hnorm_eq : (t' k)⁻¹ * ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖ =
        ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ := by
      calc (t' k)⁻¹ * ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖
          = ‖(t' k)⁻¹ • (g (xBar + t' k • u) - (g xBar + t' k • v' k))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le)]
        _ = ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ := by
            congr 1; rw [sub_add_eq_sub_sub, smul_sub, smul_sub, smul_smul,
              inv_mul_cancel₀ (ht'_pos k).ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le), norm_sub_rev,
      ← dist_eq_norm]
    calc (t' k)⁻¹ * dist (xBar + t' k • u) (z k)
        ≤ (t' k)⁻¹ * (Metric.infDist (xBar + t' k • u) (g ⁻¹' C) + t' k / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hz_dist k).le (inv_nonneg.mpr (ht'_pos k).le)
      _ ≤ (t' k)⁻¹ * (κ * ‖g (xBar + t' k • u) - (g xBar + t' k • v' k)‖ +
          t' k / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hb.trans (mul_le_mul_of_nonneg_left him hκ.le)) le_rfl)
            (inv_nonneg.mpr (ht'_pos k).le)
      _ = κ * ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ + 1 / ((k : ℝ) + 1) := by
          rw [mul_add, ← mul_assoc, mul_comm (t' k)⁻¹ κ, mul_assoc, hnorm_eq]
          congr 1; field_simp [(ht'_pos k).ne']
  have hlim_rhs : Tendsto (fun k ↦ κ * ‖(t' k)⁻¹ • (g (xBar + t' k • u) - g xBar) - v' k‖ +
      1 / ((k : ℝ) + 1)) atTop (𝓝 (κ * ‖Dg u - v‖ + 0)) :=
    (((tendsto_inv_smul_secant_fderiv hg ht'_pos ht'0 tendsto_const_nhds).sub
      hv'_tend).norm.const_mul κ).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim_rhs
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim_rhs.eventually (Metric.ball_mem_nhds (κ * ‖Dg u - v‖) zero_lt_one))
  let R₀ : ℝ := κ * ‖Dg u - v‖ + 1
  have hp_ball : ∀ k, pSeq (k + K) ∈ Metric.closedBall u R₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlt := hK (k + K) (Nat.le_add_left K k)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hp_bd_seq (k + K)]
  obtain ⟨pBar, _, φ, hφ_mono, hp_lim⟩ :=
    (isCompact_closedBall u R₀).tendsto_subseq hp_ball
  have hpBar_tan : pBar ∈ posTangentConeAt (g ⁻¹' C) xBar := by
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun k ↦ t' (φ k + K), fun k ↦ pSeq (φ k + K), fun k ↦ ht'_pos _,
        (ht'0.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop, hp_lim, fun k ↦ ?_⟩
    have heq : xBar + t' (φ k + K) • pSeq (φ k + K) = z (φ k + K) := by
      dsimp [pSeq]; rw [smul_smul, mul_inv_cancel₀ (ht'_pos _).ne', one_smul, add_sub_cancel]
    exact heq ▸ hz_mem (φ k + K)
  have hpBar_le : dist u pBar ≤ κ * dist (Dg u) v := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u pBar]
    have hlim_lhs : Tendsto (fun k ↦ ‖pSeq (φ k + K) - u‖) atTop (𝓝 ‖pBar - u‖) :=
      (hp_lim.sub_const u).norm
    exact le_of_tendsto_of_tendsto hlim_lhs
      ((hlim_rhs.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ hp_bd_seq (φ k + K))
  exact (Metric.infDist_le_dist_of_mem hpBar_tan).trans hpBar_le

private lemma hasDirMSCQWith_linear_of_isOpen {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar u : H₁} {κ : ℝ} {U : Set H₁}
    (hU_open : IsOpen U) (huU : u ∈ U) (hU : ∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ)
    (hg : HasFDerivAt g Dg xBar) (hu_tan : u ∈ posTangentConeAt (g ⁻¹' C) xBar) :
    HasDirMSCQWith Dg (posTangentConeAt C (g xBar)) u 0 κ := by
  have hκ := (hU u huU).pos
  have hu_pre : u ∈ Dg ⁻¹' posTangentConeAt C (g xBar) :=
    posTangentConeAt_preimage_subset_fderiv hg hu_tan
  obtain ⟨s, hs_pos, hs_ball⟩ := Metric.isOpen_iff.mp hU_open u huU
  have h_inter : posTangentConeAt (g ⁻¹' C) xBar ∩ U = Dg ⁻¹' posTangentConeAt C (g xBar) ∩ U :=
    posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ hg fun u' hu' ↦ ⟨κ, hU u' hu'⟩
  refine ⟨hκ, hu_pre, s / 2, half_pos hs_pos, 1, zero_lt_one, fun u' hu'dir ↦ ?_⟩
  rw [dirNhd_zero, Metric.mem_ball, dist_zero_right] at hu'dir
  have hu'U : u' ∈ U := hs_ball (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]; exact hu'dir.trans (half_lt_self hs_pos)))
  have hinf_eq : Metric.infDist u' (Dg ⁻¹' posTangentConeAt C (g xBar)) =
      Metric.infDist u' (posTangentConeAt (g ⁻¹' C) xBar) := by
    have h_cl_T : IsClosed (posTangentConeAt (g ⁻¹' C) xBar) := isClosed_posTangentConeAt _ _
    have h_cl_D : IsClosed (Dg ⁻¹' posTangentConeAt C (g xBar)) :=
      (isClosed_posTangentConeAt _ _).preimage Dg.continuous
    refine le_antisymm ?_ ?_
    · obtain ⟨q, hqT, hq_dist⟩ := h_cl_T.exists_infDist_eq_dist ⟨u, hu_tan⟩ u'
      have hq_le : dist u' q ≤ dist u' u := by
        rw [← hq_dist]; exact Metric.infDist_le_dist_of_mem hu_tan
      have hqU : q ∈ U := hs_ball (Metric.mem_ball.mpr (by
        calc dist q u ≤ dist q u' + dist u' u := dist_triangle q u' u
          _ ≤ dist u' u + dist u' u := by rw [dist_comm q u']; exact add_le_add hq_le le_rfl
          _ < s / 2 + s / 2 := add_lt_add (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])
          _ = s := add_halves s))
      have hqD : q ∈ Dg ⁻¹' posTangentConeAt C (g xBar) := by
        have h1 : q ∈ posTangentConeAt (g ⁻¹' C) xBar ∩ U := ⟨hqT, hqU⟩
        rw [h_inter] at h1
        exact h1.1
      rw [hq_dist]
      exact Metric.infDist_le_dist_of_mem hqD
    · obtain ⟨q, hqD, hq_dist⟩ := h_cl_D.exists_infDist_eq_dist ⟨u, hu_pre⟩ u'
      have hq_le : dist u' q ≤ dist u' u := by
        rw [← hq_dist]; exact Metric.infDist_le_dist_of_mem hu_pre
      have hqU : q ∈ U := hs_ball (Metric.mem_ball.mpr (by
        calc dist q u ≤ dist q u' + dist u' u := dist_triangle q u' u
          _ ≤ dist u' u + dist u' u := by rw [dist_comm q u']; exact add_le_add hq_le le_rfl
          _ < s / 2 + s / 2 := add_lt_add (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])
          _ = s := add_halves s))
      have hqT : q ∈ posTangentConeAt (g ⁻¹' C) xBar := by
        have h1 : q ∈ Dg ⁻¹' posTangentConeAt C (g xBar) ∩ U := ⟨hqD, hqU⟩
        rw [← h_inter] at h1
        exact h1.1
      rw [hq_dist]
      exact Metric.infDist_le_dist_of_mem hqT
  rw [hinf_eq]
  exact (hU u' hu'U).infDist_posTangentConeAt_preimage_le hg

/-- Second-order tangent-cone preimage formula: in finite dimension, on any open set `U` where
`∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ` (with `HasFDerivAt g Dg xBar`), for every `u ∈ U`,
`posTangentConeAt (posTangentConeAt (g ⁻¹' C) xBar) u =`
`Dg ⁻¹' (posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u))`. -/
theorem posTangentConeAt_posTangentConeAt_preimage_eq_of_isOpen {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar : H₁} {κ : ℝ} {U : Set H₁}
    (hU_open : IsOpen U) (hU : ∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ)
    (hg : HasFDerivAt g Dg xBar) {u : H₁} (huU : u ∈ U) :
    posTangentConeAt (posTangentConeAt (g ⁻¹' C) xBar) u =
      Dg ⁻¹' (posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u)) := by
  have h_inter := posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ hg fun u' hu' ↦ ⟨κ, hU u' hu'⟩
  by_cases hu_tan : u ∈ posTangentConeAt (g ⁻¹' C) xBar
  · have hcongr : posTangentConeAt (posTangentConeAt (g ⁻¹' C) xBar) u =
        posTangentConeAt (Dg ⁻¹' posTangentConeAt C (g xBar)) u :=
      posTangentConeAt_congr_nhds (hU_open.mem_nhds huU) h_inter
    have hmscq_lin := hasDirMSCQWith_linear_of_isOpen hU_open huU hU hg hu_tan
    rw [hcongr]
    ext w
    exact HasDirMSCQ.mem_posTangentConeAt_preimage_iff ⟨κ, hmscq_lin.of_zero w⟩ Dg.hasFDerivAt
  · have hDg_not : Dg u ∉ posTangentConeAt C (g xBar) := fun h ↦
      hu_tan ((HasDirMSCQ.mem_posTangentConeAt_preimage_iff ⟨κ, hU u huU⟩ hg).mpr h)
    have hL : posTangentConeAt (posTangentConeAt (g ⁻¹' C) xBar) u = ∅ :=
      posTangentConeAt_of_notMem_closure (by rwa [(isClosed_posTangentConeAt _ _).closure_eq])
    have hR : posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u) = ∅ :=
      posTangentConeAt_of_notMem_closure (by rwa [(isClosed_posTangentConeAt _ _).closure_eq])
    rw [hL, hR, Set.preimage_empty]

private lemma dirNhd_ball_inside_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {u : H}
    {t : ℕ → ℝ} {uSeq : ℕ → H} (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hu : Tendsto uSeq atTop (𝓝 u)) :
    ∀ᶠ k in atTop, ∃ r > (0 : ℝ), ∀ x : H, dist x (t k • uSeq k) < r → x ∈ dirNhd δ ρ u := by
  by_cases hu0 : u = 0
  · subst hu0
    have hlim : Tendsto (fun k ↦ t k • uSeq k) atTop (𝓝 (0 : H)) := by
      simpa using ht0.smul hu
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))] with k hk
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    rw [dirNhd_zero, Metric.mem_ball, dist_zero_right]
    have htri := dist_triangle x (t k • uSeq k) 0
    simp only [dist_zero_right] at hk htri
    linarith
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let r₀ : ℝ := (min (ρ / 2) (1 / 2) / 4) * ‖u‖
    have hr₀ : 0 < r₀ := by positivity
    have h_u_ev : ∀ᶠ k in atTop, ‖uSeq k - u‖ < r₀ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hu.eventually (Metric.ball_mem_nhds u (half_pos hr₀))
    have h_t_ev : ∀ᶠ k in atTop, t k * (‖u‖ + r₀) < δ := by
      have hlim : Tendsto (fun k ↦ t k * (‖u‖ + r₀)) atTop (𝓝 0) := by
        simpa using ht0.mul_const (‖u‖ + r₀)
      filter_upwards [hlim.eventually (Iio_mem_nhds hδ)] with k hk
      exact hk
    filter_upwards [h_u_ev, h_t_ev] with k hk_u hk_t
    refine ⟨t k * (r₀ / 2), mul_pos (ht_pos k) (half_pos hr₀), fun x hx ↦ ?_⟩
    let w : H := uSeq k + (t k)⁻¹ • (x - t k • uSeq k)
    have hxw : x = t k • w := by
      dsimp [w]; rw [smul_add, smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
    have hw_u : ‖w - u‖ < r₀ := by
      have hdiff : w - u = (uSeq k - u) + (t k)⁻¹ • (x - t k • uSeq k) := by dsimp [w]; abel
      rw [hdiff]
      have h2 : ‖(t k)⁻¹ • (x - t k • uSeq k)‖ < r₀ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le), ← dist_eq_norm]
        calc (t k)⁻¹ * dist x (t k • uSeq k) < (t k)⁻¹ * (t k * (r₀ / 2)) :=
              mul_lt_mul_of_pos_left hx (inv_pos.mpr (ht_pos k))
          _ = r₀ / 2 := by field_simp [(ht_pos k).ne']
      calc ‖(uSeq k - u) + (t k)⁻¹ • (x - t k • uSeq k)‖
          ≤ ‖uSeq k - u‖ + ‖(t k)⁻¹ • (x - t k • uSeq k)‖ := norm_add_le _ _
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hk_u h2
        _ = r₀ := add_halves r₀
    have hw_norm : ‖w‖ ≤ ‖u‖ + r₀ := by
      have htri := norm_add_le (w - u) u
      rw [sub_add_cancel] at htri
      linarith
    have hx_norm : ‖x‖ < δ := by
      rw [hxw, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
      exact (mul_le_mul_of_nonneg_left hw_norm (ht_pos k).le).trans_lt hk_t
    have hw_cone : ‖‖u‖ • w - ‖w‖ • u‖ ≤ ρ * ‖w‖ * ‖u‖ := by
      have h_le : ‖‖u‖ • w - ‖w‖ • u‖ ≤ 2 * ‖u‖ * ‖w - u‖ := by
        have heq : ‖u‖ • w - ‖w‖ • u = ‖u‖ • (w - u) + (‖u‖ - ‖w‖) • u := by
          rw [smul_sub, sub_smul]; abel
        rw [heq]
        calc ‖‖u‖ • (w - u) + (‖u‖ - ‖w‖) • u‖
            ≤ ‖‖u‖ • (w - u)‖ + ‖(‖u‖ - ‖w‖) • u‖ := norm_add_le _ _
          _ = ‖u‖ * ‖w - u‖ + |‖u‖ - ‖w‖| * ‖u‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg u), Real.norm_eq_abs]
          _ ≤ ‖u‖ * ‖w - u‖ + ‖u - w‖ * ‖u‖ := by gcongr; exact abs_norm_sub_norm_le u w
          _ = 2 * ‖u‖ * ‖w - u‖ := by rw [norm_sub_rev]; ring
      have hw_lo : (1 / 2 : ℝ) * ‖u‖ ≤ ‖w‖ := by
        have h1 : ‖u‖ - ‖w‖ ≤ ‖w - u‖ := by simpa [norm_sub_rev] using norm_sub_norm_le u w
        have h2 : r₀ ≤ (1 / 8 : ℝ) * ‖u‖ := by
          dsimp [r₀]
          have : min (ρ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
          nlinarith [norm_nonneg u]
        linarith
      have hr0_le : r₀ ≤ (ρ / 8) * ‖u‖ := by
        dsimp [r₀]
        have : min (ρ / 2) (1 / 2) ≤ ρ / 2 := min_le_left _ _
        nlinarith [norm_nonneg u]
      calc ‖‖u‖ • w - ‖w‖ • u‖ ≤ 2 * ‖u‖ * ‖w - u‖ := h_le
        _ ≤ 2 * ‖u‖ * r₀ := mul_le_mul_of_nonneg_left hw_u.le (by positivity)
        _ ≤ 2 * ‖u‖ * ((ρ / 8) * ‖u‖) := mul_le_mul_of_nonneg_left hr0_le (by positivity)
        _ = (ρ / 4) * ‖u‖ * ‖u‖ := by ring
        _ ≤ ρ * ((1 / 2 : ℝ) * ‖u‖) * ‖u‖ := by nlinarith [hρ.le, sq_nonneg ‖u‖]
        _ ≤ ρ * ‖w‖ * ‖u‖ := by gcongr
    refine ⟨hx_norm, ?_⟩
    rw [hxw]
    have heq : ‖u‖ • (t k • w) - ‖t k • w‖ • u = t k • (‖u‖ • w - ‖w‖ • u) := by
      rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, smul_sub, smul_smul, smul_smul, smul_smul,
        mul_comm ‖u‖ (t k)]
    rw [heq, norm_smul, Real.norm_of_nonneg (ht_pos k).le, norm_smul,
      Real.norm_of_nonneg (ht_pos k).le,
      show ρ * (t k * ‖w‖) * ‖u‖ = t k * (ρ * ‖w‖ * ‖u‖) by ring]
    exact mul_le_mul_of_nonneg_left hw_cone (ht_pos k).le

/-- Directional limiting normal cone preimage inclusion: in finite dimension, if `C` is
closed, `hg : ContDiffAt ℝ 1 g xBar`, and `HasDirMSCQWith g C xBar u κ`, then
`dirLimitingNormalCone (g ⁻¹' C) xBar u ⊆`
`(fderiv ℝ g xBar).adjoint '' dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u)`. -/
theorem HasDirMSCQWith.dirLimitingNormalCone_preimage_subset {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {xBar u : H₁} {κ : ℝ}
    (hsub : HasDirMSCQWith g C xBar u κ) (hg : ContDiffAt ℝ 1 g xBar) :
    dirLimitingNormalCone (g ⁻¹' C) xBar u ⊆
      (fderiv ℝ g xBar).adjoint '' dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u) := by
  rintro xStar ⟨hx, t, uSeq, xStarSeq, ht_pos, ht0, hu_tend, hxStar_tend, hfr⟩
  rcases hsub with ⟨hκ, _, δ, hδ, ρ, hρ, hbound⟩
  have hp_tend : Tendsto (fun k ↦ xBar + t k • uSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht0.smul hu_tend)
  have hev_c1 : ∀ᶠ k in atTop, ContDiffAt ℝ 1 g (xBar + t k • uSeq k) :=
    hp_tend.eventually (hg.eventually (by decide))
  have hev_ball := dirNhd_ball_inside_of_tendsto hδ hρ ht_pos ht0 hu_tend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_c1.and hev_ball)
  let p : ℕ → H₁ := fun k ↦ xBar + t (k + N) • uSeq (k + N)
  have hmult : ∀ k, ∃ yStar ∈ innerLimitingNormalCone C (g (p k)),
      (fderiv ℝ g (p k)).adjoint yStar = xStarSeq (k + N) ∧ ‖yStar‖ ≤ κ * ‖xStarSeq (k + N)‖ :=
    fun k ↦ by
      obtain ⟨hc1, r_k, hr_k, hr_sub⟩ := hN (k + N) (Nat.le_add_left N k)
      refine exists_mem_limitingNormalCone_of_infDist_preimage_le_of_mem_frechetNormalCone hC
        (hfr (k + N)).1 hc1 hκ hr_k (fun x hxball ↦ hbound x ?_) (hfr (k + N))
      refine hr_sub (x - xBar) ?_
      simpa [Metric.mem_ball, dist_eq_norm, p, sub_sub] using hxball
  choose yStarSeq hyStar_mem hyStar_adj hyStar_norm using hmult
  obtain ⟨M, hM_pos, hM_ev⟩ : ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ‖xStarSeq (k + N)‖ ≤ M := by
    refine ⟨‖xStar‖ + 1, by positivity, ((hxStar_tend.comp (tendsto_add_atTop_nat N)).eventually
      (Metric.ball_mem_nhds xStar zero_lt_one)).mono fun k hk ↦ ?_⟩
    have htri := norm_add_le (xStarSeq (k + N) - xStar) xStar
    rw [sub_add_cancel] at htri
    linarith [show ‖xStarSeq (k + N) - xStar‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hk]
  obtain ⟨K, hK⟩ := eventually_atTop.mp hM_ev
  have hyStar_cpct : ∀ k, yStarSeq (k + K) ∈ Metric.closedBall (0 : H₂) (κ * M) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hyStar_norm (k + K)).trans (mul_le_mul_of_nonneg_left (hK _ (Nat.le_add_left K k)) hκ.le)
  obtain ⟨yStar, _, φ, hφ_mono, hyStar_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (κ * M)).tendsto_subseq hyStar_cpct
  have hadj_eq : (fderiv ℝ g xBar).adjoint yStar = xStar := by
    have hadj_cont : ContinuousAt (fun x ↦ (fderiv ℝ g x).adjoint) xBar :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.continuousAt.comp
        (hg.continuousAt_fderiv one_ne_zero)
    have hp_lim' : Tendsto (fun k ↦ p (φ k + K)) atTop (𝓝 xBar) :=
      ((hp_tend.comp (tendsto_add_atTop_nat N)).comp (tendsto_add_atTop_nat K)).comp
        hφ_mono.tendsto_atTop
    have hlim1 : Tendsto (fun k ↦ (fderiv ℝ g (p (φ k + K))).adjoint (yStarSeq (φ k + K)))
        atTop (𝓝 ((fderiv ℝ g xBar).adjoint yStar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((hadj_cont.tendsto.comp hp_lim').prodMk_nhds hyStar_lim)
    have hlim2 : Tendsto (fun k ↦ xStarSeq (φ k + K + N)) atTop (𝓝 xStar) :=
      ((hxStar_tend.comp (tendsto_add_atTop_nat N)).comp
        ((tendsto_add_atTop_nat K).comp hφ_mono.tendsto_atTop)).congr fun k ↦ by
          dsimp [Function.comp_apply]
    have heq_seq : (fun k ↦ (fderiv ℝ g (p (φ k + K))).adjoint (yStarSeq (φ k + K))) =
        (fun k ↦ xStarSeq (φ k + K + N)) := by
      ext k; simpa [add_assoc] using hyStar_adj (φ k + K)
    rw [heq_seq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hex_fr : ∀ k : ℕ, ∃ c η : H₂, c ∈ C ∧
      dist c (g (p (φ k + K))) < t (φ k + K + N) / ((k : ℝ) + 1) ∧
      dist η (yStarSeq (φ k + K)) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      η ∈ innerFrechetNormalCone C c := fun k ↦ by
    obtain ⟨u_k, w_k, hu_C, hu_l, hw_l, hfr_k⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.mp (hyStar_mem (φ k + K))
    have h1 : (0 : ℝ) < t (φ k + K + N) / ((k : ℝ) + 1) := div_pos (ht_pos _) (by positivity)
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, hm1, hm2⟩ :=
      ((hu_l.eventually (Metric.ball_mem_nhds _ h1)).and
        (hw_l.eventually (Metric.ball_mem_nhds _ h2))).exists
    exact ⟨u_k m, w_k m, hu_C m, hm1, hm2, hfr_k m⟩
  choose c η hcC hcdist hηdist hηfr using hex_fr
  have hη_lim : Tendsto η atTop (𝓝 yStar) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + dist (yStarSeq (φ k + K)) yStar)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := tendsto_iff_dist_tendsto_zero.mp hyStar_lim
      simpa using h1.add h2
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h0
    exact (dist_triangle (η k) (yStarSeq (φ k + K)) yStar).trans
      (add_le_add (hηdist k).le le_rfl)
  let t' : ℕ → ℝ := fun k ↦ t (φ k + K + N)
  have ht'_pos : ∀ k, 0 < t' k := fun k ↦ ht_pos _
  have ht'0 : Tendsto t' atTop (𝓝 0) :=
    (ht0.comp (tendsto_add_atTop_nat (K + N))).comp hφ_mono.tendsto_atTop
      |>.congr fun k ↦ by dsimp [t']; congr 1; ring
  let vSeq : ℕ → H₂ := fun k ↦ (t' k)⁻¹ • (c k - g xBar)
  have hv_lim : Tendsto vSeq atTop (𝓝 (fderiv ℝ g xBar u)) := by
    have hsec : Tendsto (fun k ↦ (t' k)⁻¹ • (g (p (φ k + K)) - g xBar)) atTop
        (𝓝 (fderiv ℝ g xBar u)) := by
      have hu'_lim : Tendsto (fun k ↦ uSeq (φ k + K + N)) atTop (𝓝 u) :=
        (hu_tend.comp (tendsto_add_atTop_nat (K + N))).comp hφ_mono.tendsto_atTop
          |>.congr fun k ↦ by dsimp [Function.comp_apply]; congr 1; ring
      exact (tendsto_inv_smul_secant_fderiv (hg.differentiableAt one_ne_zero).hasFDerivAt
        ht'_pos ht'0 hu'_lim).congr fun k ↦ by simp only [p, t', add_assoc]
    have herr : Tendsto (fun k ↦ (t' k)⁻¹ • (c k - g (p (φ k + K)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le), ← dist_eq_norm]
      calc (t' k)⁻¹ * dist (c k) (g (p (φ k + K)))
          ≤ (t' k)⁻¹ * (t' k / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hcdist k).le (inv_nonneg.mpr (ht'_pos k).le)
        _ = 1 / ((k : ℝ) + 1) := by field_simp [(ht'_pos k).ne']
    have hsum := hsec.add herr
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    dsimp [vSeq]; rw [← smul_add]; congr 1; abel
  have hyStar_dir : yStar ∈ dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u) := by
    refine ⟨hx, t', vSeq, η, ht'_pos, ht'0, hv_lim, hη_lim, fun k ↦ ?_⟩
    have heq : g xBar + t' k • vSeq k = c k := by
      dsimp [vSeq]; rw [smul_smul, mul_inv_cancel₀ (ht'_pos k).ne', one_smul, add_sub_cancel]
    exact heq ▸ hηfr k
  exact ⟨yStar, hyStar_dir, hadj_eq⟩

/-- Limiting normal cone to tangent-cone preimage inclusion: in finite dimension, on any open set
`U` where `∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ` (with `HasFDerivAt g Dg xBar`), for every `u ∈
U`, `innerLimitingNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u ⊆` `Dg.adjoint ''
innerLimitingNormalCone (posTangentConeAt C (g xBar)) (Dg u)`. -/
theorem innerLimitingNormalCone_posTangentConeAt_preimage_subset_of_isOpen {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar : H₁} {κ : ℝ} {U : Set H₁}
    (hU_open : IsOpen U) (hU : ∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ)
    (hg : HasFDerivAt g Dg xBar) {u : H₁} (huU : u ∈ U) :
    innerLimitingNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u ⊆
      Dg.adjoint '' innerLimitingNormalCone (posTangentConeAt C (g xBar)) (Dg u) := by
  intro xStar hxStar
  by_cases hu_tan : u ∈ posTangentConeAt (g ⁻¹' C) xBar
  · have h_inter := posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ hg fun u' hu' ↦ ⟨κ, hU u' hu'⟩
    rw [innerLimitingNormalCone_congr_nhds (hU_open.mem_nhds huU) h_inter] at hxStar
    obtain ⟨uSeq, xStarSeq, huSeq_mem, huSeq_tend, hxStar_tend, hfr⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.mp hxStar
    obtain ⟨N, hN⟩ := eventually_atTop.mp (huSeq_tend.eventually (hU_open.mem_nhds huU))
    have hT_closed : IsClosed (posTangentConeAt C (g xBar)) := isClosed_posTangentConeAt _ _
    have hmult : ∀ k : ℕ, ∃ yStar ∈ innerLimitingNormalCone (posTangentConeAt C (g xBar))
        (Dg (uSeq (k + N))),
        Dg.adjoint yStar = xStarSeq (k + N) ∧ ‖yStar‖ ≤ κ * ‖xStarSeq (k + N)‖ := fun k ↦ by
      have hu_kU : uSeq (k + N) ∈ U := hN (k + N) (Nat.le_add_left N k)
      have hu_k_tan : uSeq (k + N) ∈ posTangentConeAt (g ⁻¹' C) xBar := by
        have h1 : uSeq (k + N) ∈ Dg ⁻¹' posTangentConeAt C (g xBar) ∩ U :=
          ⟨huSeq_mem (k + N), hu_kU⟩
        rw [← h_inter] at h1
        exact h1.1
      have hmscq_k := hasDirMSCQWith_linear_of_isOpen hU_open hu_kU hU hg hu_k_tan
      rcases hmscq_k with ⟨_, hp_k, δ_k, hδ_k, ρ_k, _, hbound_k⟩
      have hfr_k : xStarSeq (k + N) ∈
          innerFrechetNormalCone {q' | Dg q' + 0 ∈ posTangentConeAt C (g xBar)} (uSeq (k + N)) := by
        simpa only [Set.preimage, add_zero] using hfr (k + N)
      have hres := exists_mem_limitingNormalCone_of_infDist_affine_preimage_le Dg 0 hT_closed
        (by simpa using hp_k) (hU u huU).pos hδ_k (fun q hq ↦ ?_) hfr_k
      · simpa only [add_zero] using hres
      · have hqdir : q - uSeq (k + N) ∈ dirNhd δ_k ρ_k 0 := by
          rw [dirNhd_zero, Metric.mem_ball, dist_zero_right]; simpa [dist_eq_norm] using hq
        have hb := hbound_k q hqdir
        have hset : {q' | Dg q' + 0 ∈ posTangentConeAt C (g xBar)} =
            Dg ⁻¹' posTangentConeAt C (g xBar) := by ext q'; simp
        rw [hset, add_zero]
        exact hb
    choose yStarSeq hyStar_mem hyStar_adj hyStar_norm using hmult
    obtain ⟨M, hM_pos, hM_ev⟩ : ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ‖xStarSeq (k + N)‖ ≤ M := by
      refine ⟨‖xStar‖ + 1, by positivity, ((hxStar_tend.comp (tendsto_add_atTop_nat N)).eventually
        (Metric.ball_mem_nhds xStar zero_lt_one)).mono fun k hk ↦ ?_⟩
      have htri := norm_add_le (xStarSeq (k + N) - xStar) xStar
      rw [sub_add_cancel] at htri
      linarith [show ‖xStarSeq (k + N) - xStar‖ < 1 by
        simpa [Metric.mem_ball, dist_eq_norm] using hk]
    obtain ⟨K, hK⟩ := eventually_atTop.mp hM_ev
    have hyStar_cpct : ∀ k, yStarSeq (k + K) ∈ Metric.closedBall (0 : H₂) (κ * M) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hyStar_norm (k + K)).trans
        (mul_le_mul_of_nonneg_left (hK _ (Nat.le_add_left K k)) (hU u huU).pos.le)
    obtain ⟨yStar, _, φ, hφ_mono, hyStar_lim⟩ :=
      (isCompact_closedBall (0 : H₂) (κ * M)).tendsto_subseq hyStar_cpct
    have hDg_lim : Tendsto (fun k ↦ Dg (uSeq (φ k + K + N))) atTop (𝓝 (Dg u)) :=
      (Dg.continuous.tendsto u).comp
        (((huSeq_tend.comp (tendsto_add_atTop_nat N)).comp (tendsto_add_atTop_nat K)).comp
          hφ_mono.tendsto_atTop |>.congr fun k ↦ by dsimp [Function.comp_apply])
    have hyStar_in : yStar ∈ innerLimitingNormalCone (posTangentConeAt C (g xBar)) (Dg u) :=
      mem_innerLimitingNormalCone_of_tendsto hDg_lim hyStar_lim fun k ↦ by
        simpa [add_assoc] using hyStar_mem (φ k + K)
    have hadj_eq : Dg.adjoint yStar = xStar := by
      have hlim1 : Tendsto (fun k ↦ Dg.adjoint (yStarSeq (φ k + K)))
          atTop (𝓝 (Dg.adjoint yStar)) :=
        (Dg.adjoint.continuous.tendsto yStar).comp hyStar_lim
      have hlim2 : Tendsto (fun k ↦ xStarSeq (φ k + K + N)) atTop (𝓝 xStar) :=
        ((hxStar_tend.comp (tendsto_add_atTop_nat N)).comp (tendsto_add_atTop_nat K)).comp
          hφ_mono.tendsto_atTop |>.congr fun k ↦ by dsimp [Function.comp_apply]
      have heq_seq : (fun k ↦ Dg.adjoint (yStarSeq (φ k + K))) =
          (fun k ↦ xStarSeq (φ k + K + N)) := by
        ext k; simpa [add_assoc] using hyStar_adj (φ k + K)
      rw [heq_seq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    exact ⟨yStar, hyStar_in, hadj_eq⟩
  · exfalso
    exact hu_tan (mem_of_isClosed_of_nonempty_limitingNormalCone (isClosed_posTangentConeAt _ _)
      ⟨innerSL ℝ xStar, hxStar⟩)

end FirstOrderCalculus

/-! ### Part 2: Subspace Fréchet Normal Equality & Nondegeneracy (`[GfrOut16a, Thm. 4]`) -/

section SubspaceAndNondegeneracy

/-- Fréchet normal cone to tangent-cone preimage equality: in finite dimension, on any open
set `U` where `∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ`, under the subspace condition
`posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u) + L ⊆ ...` and `Dg(H₁) + L = H₂`,
`innerFrechetNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u =`
`Dg.adjoint '' innerFrechetNormalCone (posTangentConeAt C (g xBar)) (Dg u)`. -/
theorem innerFrechetNormalCone_posTangentConeAt_preimage_eq_of_isOpen {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar : H₁} {κ : ℝ} {U : Set H₁}
    (hU_open : IsOpen U) (hU : ∀ u' ∈ U, HasDirMSCQWith g C xBar u' κ)
    (hg : HasFDerivAt g Dg xBar) {u : H₁} (huU : u ∈ U)
    (hL : ∃ L : Submodule ℝ H₂,
      posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u) + (L : Set H₂) ⊆
        posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u) ∧
      ∀ y : H₂, ∃ (x : H₁) (l : H₂), Dg x + l = y ∧ l ∈ L) :
    innerFrechetNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u =
      Dg.adjoint '' innerFrechetNormalCone (posTangentConeAt C (g xBar)) (Dg u) := by
  by_cases hu_tan : u ∈ posTangentConeAt (g ⁻¹' C) xBar
  · have hDg_tan : Dg u ∈ posTangentConeAt C (g xBar) :=
      posTangentConeAt_preimage_subset_fderiv hg hu_tan
    rw [innerFrechetNormalCone_eq_polarCone_posTangentConeAt hu_tan,
      innerFrechetNormalCone_eq_polarCone_posTangentConeAt hDg_tan,
      posTangentConeAt_posTangentConeAt_preimage_eq_of_isOpen hU_open hU hg huU]
    let K_C : Set H₂ := posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u)
    have h0K : (0 : H₂) ∈ K_C := zero_mem_posTangentConeAt_of_mem hDg_tan
    refine Subset.antisymm ?_ ?_
    · intro xStar hxStar
      rw [Metric.mem_polarCone_iff] at hxStar
      obtain ⟨L, hKL, hsurj⟩ := hL
      have hL_sub : (L : Set H₂) ⊆ K_C := fun l hl ↦ by
        have hmem : (0 : H₂) + l ∈ K_C + (L : Set H₂) := Set.add_mem_add h0K hl
        simpa using hKL hmem
      have hwell : ∀ x₁ x₂ l₁ l₂, l₁ ∈ L → l₂ ∈ L → Dg x₁ + l₁ = Dg x₂ + l₂ →
          ⟪xStar, x₁⟫_ℝ = ⟪xStar, x₂⟫_ℝ := fun x₁ x₂ l₁ l₂ hl₁ hl₂ heq ↦ by
        have h1 : Dg (x₁ - x₂) = l₂ - l₁ := by
          rw [map_sub, sub_eq_iff_eq_add]
          calc Dg x₁ = Dg x₁ + l₁ - l₁ := (add_sub_cancel_right _ _).symm
            _ = Dg x₂ + l₂ - l₁ := by rw [heq]
            _ = l₂ - l₁ + Dg x₂ := by abel
        have h2 : Dg (-(x₁ - x₂)) = l₁ - l₂ := by rw [map_neg, h1, neg_sub]
        have hle1 : ⟪xStar, x₁ - x₂⟫_ℝ ≤ 0 := hxStar (x₁ - x₂) (hL_sub (h1 ▸ L.sub_mem hl₂ hl₁))
        have hle2 : ⟪xStar, -(x₁ - x₂)⟫_ℝ ≤ 0 :=
          hxStar (-(x₁ - x₂)) (hL_sub (h2 ▸ L.sub_mem hl₁ hl₂))
        rw [inner_neg_right, inner_sub_right] at hle2
        rw [inner_sub_right] at hle1
        linarith
      let f_raw : H₂ → ℝ := fun y ↦ ⟪xStar, Classical.choose (hsurj y)⟫_ℝ
      have hf_spec : ∀ y, ∃ l ∈ L, Dg (Classical.choose (hsurj y)) + l = y := fun y ↦ by
        obtain ⟨l, heq, hl⟩ := Classical.choose_spec (hsurj y)
        exact ⟨l, hl, heq⟩
      have hf_eq : ∀ y x l, l ∈ L → Dg x + l = y → f_raw y = ⟪xStar, x⟫_ℝ := fun y x l hl heq ↦ by
        obtain ⟨l₀, hl₀, heq₀⟩ := hf_spec y
        exact hwell _ x l₀ l hl₀ hl (heq₀.trans heq.symm)
      let fLin : H₂ →ₗ[ℝ] ℝ :=
        { toFun := f_raw
          map_add' := fun y₁ y₂ ↦ by
            obtain ⟨l₁, hl₁, heq₁⟩ := hf_spec y₁
            obtain ⟨l₂, hl₂, heq₂⟩ := hf_spec y₂
            have hy12 : Dg (Classical.choose (hsurj y₁) + Classical.choose (hsurj y₂)) +
                (l₁ + l₂) = y₁ + y₂ := by
              rw [map_add]
              calc Dg (Classical.choose (hsurj y₁)) + Dg (Classical.choose (hsurj y₂)) +
                    (l₁ + l₂)
                  = (Dg (Classical.choose (hsurj y₁)) + l₁) +
                      (Dg (Classical.choose (hsurj y₂)) + l₂) := by abel
                _ = y₁ + y₂ := by rw [heq₁, heq₂]
            rw [hf_eq (y₁ + y₂) _ (l₁ + l₂) (L.add_mem hl₁ hl₂) hy12, inner_add_right]
          map_smul' := fun c y ↦ by
            obtain ⟨l, hl, heq⟩ := hf_spec y
            rw [hf_eq (c • y) (c • Classical.choose (hsurj y)) (c • l) (L.smul_mem c hl)
              (by rw [map_smul, ← smul_add, heq]), real_inner_smul_right, RingHom.id_apply]
            rfl }
      let yStar : H₂ := (InnerProductSpace.toDual ℝ H₂).symm fLin.toContinuousLinearMap
      have hyStar_eval : ∀ y, ⟪yStar, y⟫_ℝ = f_raw y := fun y ↦ by
        change ⟪(InnerProductSpace.toDual ℝ H₂).symm fLin.toContinuousLinearMap, y⟫_ℝ = f_raw y
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      refine ⟨yStar, Metric.mem_polarCone_iff.mpr fun y hyK ↦ ?_, ?_⟩
      · obtain ⟨x, l, heq, hl⟩ := hsurj y
        have hDg_mem : Dg x ∈ K_C := by
          have hsub' : Dg x = y + (-l) := by rw [← heq]; abel
          rw [hsub']
          exact hKL (Set.add_mem_add hyK (L.neg_mem hl))
        rw [hyStar_eval, hf_eq y x l hl heq]
        exact hxStar x hDg_mem
      · refine ext_inner_right ℝ fun x ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, hyStar_eval]
        exact hf_eq (Dg x) x 0 L.zero_mem (add_zero _)
    · rintro _ ⟨yStar, hyStar, rfl⟩
      rw [Metric.mem_polarCone_iff] at hyStar ⊢
      intro v hv
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact hyStar (Dg v) hv
  · have hDg_not : Dg u ∉ posTangentConeAt C (g xBar) := fun h ↦
      hu_tan ((HasDirMSCQ.mem_posTangentConeAt_preimage_iff ⟨κ, hU u huU⟩ hg).mpr h)
    have hL_empty : innerFrechetNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ hu_tan h.1
    have hR_empty : innerFrechetNormalCone (posTangentConeAt C (g xBar)) (Dg u) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ hDg_not h.1
    rw [hL_empty, hR_empty, Set.image_empty]

/-- Sufficient condition for directional metric subregularity: directional nondegeneracy implies
`HasDirMSCQ`. -/
theorem hasDirMSCQ_of_directionalNondegeneracy {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} (hC : IsClosed C)
    {xBar uBar : H₁} (hx : xBar ∈ g ⁻¹' C) (hg1 : ContDiffAt ℝ 1 g xBar)
    (hg_fd : HasFDerivAt g Dg xBar)
    (hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone C (g xBar) (Dg uBar)),
      Dg.adjoint yStar = 0 → yStar = 0) :
    HasDirMSCQ g C xBar uBar := by
  have hfos : HasDirFOSCMS g C xBar uBar := by
    rw [HasDirFOSCMS.iff_of_hasFDerivAt hg_fd]
    intro yStar hyStar hadj
    exact hnd yStar (Submodule.subset_span hyStar) hadj
  exact hfos.hasDirMSCQ hC hx hg1

/-- Under directional nondegeneracy, the tangent-cone translation and surjectivity condition
holds at `u = uBar` with `L = Convex.linealitySpace (dirClarkeTangentCone C (g xBar) (Dg uBar))`. -/
theorem exists_submodule_of_directionalNondegeneracy {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} (hC : IsClosed C) {z : H₂} (hz : z ∈ C) (uBar : H₁)
    (hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone C z (Dg uBar)),
      Dg.adjoint yStar = 0 → yStar = 0) :
    let L := Convex.linealitySpace (dirClarkeTangentCone C z (Dg uBar))
    posTangentConeAt (posTangentConeAt C z) (Dg uBar) + (L : Set H₂) ⊆
      posTangentConeAt (posTangentConeAt C z) (Dg uBar) ∧
      ∀ y : H₂, ∃ (x : H₁) (l : H₂), Dg x + l = y ∧ l ∈ L := by
  intro L
  refine ⟨(add_subset_iff_le_linealitySpace _ _).mpr
    (linealitySpace_dirClarkeTangentCone_le_posTangentConeAt hC hz (Dg uBar)), fun y ↦ ?_⟩
  let M : Submodule ℝ H₂ := LinearMap.range Dg.toLinearMap ⊔ L
  have hM_orth : Mᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro yStar hyStar
    rw [Submodule.mem_orthogonal] at hyStar
    have hadj0 : Dg.adjoint yStar = 0 := by
      refine ext_inner_right ℝ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
      exact hyStar (Dg x) (Submodule.mem_sup_left ⟨x, rfl⟩)
    have hy_Lorth : yStar ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      intro l hl
      exact hyStar l (Submodule.mem_sup_right hl)
    have hL_eq : L = (Submodule.span ℝ (dirLimitingNormalCone C z (Dg uBar)))ᗮ := by
      have h1 := polarCone_span_dirLimitingNormalCone_eq_linealitySpace_dirClarkeTangentCone
        hC hz (Dg uBar)
      rw [Metric.polarCone_submodule] at h1
      exact SetLike.coe_injective h1.symm
    have hy_span : yStar ∈ Submodule.span ℝ (dirLimitingNormalCone C z (Dg uBar)) := by
      rw [hL_eq, Submodule.orthogonal_orthogonal] at hy_Lorth
      exact hy_Lorth
    exact hnd yStar hy_span hadj0
  have hM_top : M = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal (K := M), hM_orth, Submodule.bot_orthogonal_eq_top]
  have hyM : y ∈ M := hM_top ▸ Submodule.mem_top
  obtain ⟨_, ⟨x, rfl⟩, l, hl, heq⟩ := Submodule.mem_sup.mp hyM
  exact ⟨x, l, heq, hl⟩

/-- First-order directional calculus on a common open neighborhood: under `HasDirMSCQWith g C
xBar uBar κ` and `ContDiffAt ℝ 1 g xBar` in finite dimension, there exists an open neighborhood
`U` of `uBar` on which the first-order tangent and normal preimage formulas hold simultaneously
for all `u ∈ U`. -/
theorem exists_isOpen_nhds_firstOrder_calculus_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {xBar uBar : H₁} {κ : ℝ}
    (hsub : HasDirMSCQWith g C xBar uBar κ) (hg : ContDiffAt ℝ 1 g xBar) :
    let Dg := fderiv ℝ g xBar
    ∃ U : Set H₁, IsOpen U ∧ uBar ∈ U ∧
      posTangentConeAt (g ⁻¹' C) xBar ∩ U = Dg ⁻¹' (posTangentConeAt C (g xBar)) ∩ U ∧
      ∀ u ∈ U,
        posTangentConeAt (posTangentConeAt (g ⁻¹' C) xBar) u =
          Dg ⁻¹' (posTangentConeAt (posTangentConeAt C (g xBar)) (Dg u)) ∧
        dirLimitingNormalCone (g ⁻¹' C) xBar u ⊆
          Dg.adjoint '' dirLimitingNormalCone C (g xBar) (Dg u) ∧
        innerLimitingNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u ⊆
          Dg.adjoint '' innerLimitingNormalCone (posTangentConeAt C (g xBar)) (Dg u) := by
  intro Dg
  obtain ⟨U, hU_open, huBar, _, _, _, _, hU⟩ := hsub.exists_isOpen_nhds
  have hg_fd : HasFDerivAt g Dg xBar := (hg.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, hU_open, huBar,
    posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ hg_fd fun u hu ↦ ⟨κ, (hU u hu).2⟩,
    fun u hu ↦ ⟨posTangentConeAt_posTangentConeAt_preimage_eq_of_isOpen hU_open
      (fun u' hu' ↦ (hU u' hu').2) hg_fd hu,
      (hU u hu).2.dirLimitingNormalCone_preimage_subset hC hg,
      innerLimitingNormalCone_posTangentConeAt_preimage_subset_of_isOpen hU_open
        (fun u' hu' ↦ (hU u' hu').2) hg_fd hu⟩⟩

end SubspaceAndNondegeneracy

/-! ### Part 3: `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: for the nonlinear map
`g x = (x₀, x₁ + x₀²)` into `coordAxesSet` at `xBar = 0` in direction `e₀`, directional
nondegeneracy holds at `e₀`, yielding `HasDirMSCQ`, the subspace condition with
`L = Convex.linealitySpace (dirClarkeTangentCone coordAxesSet 0 e₀)`, and the exact
first-order tangent and Fréchet normal cone equalities. -/
theorem dirFirstOrder_calculus_coordAxesSet_witness :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      x 0 • EuclideanSpace.single 0 1 + (x 1 + x 0 ^ 2) • EuclideanSpace.single 1 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Dg := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let L := Convex.linealitySpace (dirClarkeTangentCone coordAxesSet (g 0) (Dg e₀))
    HasDirMSCQ g coordAxesSet 0 e₀ ∧
      (posTangentConeAt (posTangentConeAt coordAxesSet (g 0)) (Dg e₀) + (L : Set _) ⊆
        posTangentConeAt (posTangentConeAt coordAxesSet (g 0)) (Dg e₀)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), ∃ x l, Dg x + l = y ∧ l ∈ L) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ e₀ ∈ U ∧
        posTangentConeAt (g ⁻¹' coordAxesSet) 0 ∩ U =
          Dg ⁻¹' (posTangentConeAt coordAxesSet (g 0)) ∩ U := by
  intro g e₀ Dg L
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hg1 : ContDiffAt ℝ 1 g 0 := by
    have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p0.contDiff
    have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + x 0 ^ 2) :=
      p1.contDiff.add (hc0.pow 2)
    exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).contDiffAt
  have hderiv : HasFDerivAt g Dg 0 := by
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 0 := p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 0 := p1.hasFDerivAt
    have hp0_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
      simpa [p0] using (hp0.pow 2)
    have htot := (hp0.smul_const e₀).add ((hp1.add hp0_sq).smul_const (EuclideanSpace.single 1 1))
    convert htot using 1
    ext v i; fin_cases i <;> simp [Dg, p0, p1, e₀]
  have hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone coordAxesSet (g 0) (Dg e₀)),
      Dg.adjoint yStar = 0 → yStar = 0 := by
    intro yStar _ hadj
    simpa [Dg, ContinuousLinearMap.adjoint_id] using hadj
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ g ⁻¹' coordAxesSet := by
    simp [g, mem_coordAxesSet_iff]
  have hmscq := hasDirMSCQ_of_directionalNondegeneracy isClosed_coordAxesSet hx0 hg1 hderiv hnd
  have hsubmod := exists_submodule_of_directionalNondegeneracy isClosed_coordAxesSet hx0 e₀ hnd
  rcases hmscq with ⟨κ, hκ⟩
  obtain ⟨U, hU_open, huBar, _, _, _, _, hU⟩ := hκ.exists_isOpen_nhds
  exact ⟨⟨κ, hκ⟩, hsubmod.1, hsubmod.2, U, hU_open, huBar,
    posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ hderiv fun u hu ↦ ⟨κ, (hU u hu).2⟩⟩

/-- Negative `[Nontrivial]` witness on `ℝ`: without `HasDirMSCQ`, `g x = x ^ 2` into `Set.Iic 0`
at `xBar = 0` satisfies `posTangentConeAt (g ⁻¹' Set.Iic 0) 0 = {0}`, whereas
`(fderiv ℝ g 0) ⁻¹' posTangentConeAt (Set.Iic 0) (g 0) = Set.univ`. -/
theorem not_posTangentConeAt_preimage_sq_zero_witness :
    posTangentConeAt ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) 0 = {0} ∧
      (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0) ⁻¹' posTangentConeAt (Set.Iic 0) ((0 : ℝ) ^ 2) =
        Set.univ := by
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0 = {0} := by
    ext x; simp [le_antisymm_iff]
  have htan : posTangentConeAt ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic 0) 0 = {0} := by
    rw [hpre]
    ext v
    simp only [mem_posTangentConeAt_iff_exists_seq_pos, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, vSeq, ht_pos, _, hv, hmem⟩
      have hv0 : ∀ k, vSeq k = 0 := fun k ↦ by
        have h := hmem k; rw [zero_add, smul_eq_zero] at h
        exact h.resolve_left (ht_pos k).ne'
      exact tendsto_nhds_unique hv (tendsto_const_nhds.congr fun k ↦ (hv0 k).symm)
    · rintro rfl
      exact ⟨fun k ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ 0, fun _ ↦ by positivity,
        by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        tendsto_const_nhds, fun _ ↦ by simp⟩
  have hfd : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_id (0 : ℝ)).pow 2
  have hlin : (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0) ⁻¹' posTangentConeAt (Set.Iic 0) ((0 : ℝ) ^ 2) =
      Set.univ := by
    rw [hfd.fderiv]
    ext x
    simp only [Set.mem_preimage, zero_apply, Set.mem_univ, iff_true]
    exact zero_mem_posTangentConeAt_of_mem (by norm_num)
  exact ⟨htan, hlin⟩

end Witnesses

end VariationalAnalysis
