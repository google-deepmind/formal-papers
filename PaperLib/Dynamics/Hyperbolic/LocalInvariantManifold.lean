module

public import PaperLib.Dynamics.Hyperbolic.ConeField
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Stable and Unstable Invariant Manifolds

This module proves the local Hadamard--Perron invariant manifold theorems at hyperbolic fixed points
of strictly differentiable maps on real Banach spaces via radial cutoff and the global Hadamard
graph transform of `PaperLib.Dynamics.Hyperbolic.ConeField`:

- `Dynamics.radialCutoffBcf`: globally bounded Lipschitz radial cutoff of a locally Lipschitz map
  vanishing at `0`.
- `Dynamics.exists_localUnstableGraph_of_hasSplitHyperbolic`: existence, tangency (`HasFDerivAt`
  equal to `0` at `0`), backward-orbit contraction, and uniqueness of the local unstable graph
  $\Gamma^u(\sigma)$ at $0 \in E_s \times E_u$.
- `Dynamics.exists_localStableGraph_of_hasSplitHyperbolic`: existence, tangency, forward-orbit
  contraction, and uniqueness of the local stable graph $\Gamma^s(\tau)$ at $0 \in E_s \times E_u$
  via the strict inverse function theorem.
- `Dynamics.exists_localUnstableGraph_at`, `Dynamics.exists_localStableGraph_at`: centered and
  splitting-conjugated forms around an arbitrary fixed point $p \in E$.
- `Dynamics.exists_nontrivial_localInvariantGraphs`, `Dynamics.exists_const_orbit_not_tendsto_id`:
  nontrivial hyperbolic realization and non-hyperbolic failure witnesses.

## Main declarations

- `Dynamics.radialCutoffBcf`
- `Dynamics.exists_localUnstableGraph_of_hasSplitHyperbolic`
- `Dynamics.exists_localStableGraph_of_hasSplitHyperbolic`
- `Dynamics.exists_localUnstableGraph_at`
- `Dynamics.exists_localStableGraph_at`
- `Dynamics.exists_nontrivial_localInvariantGraphs`
- `Dynamics.exists_const_orbit_not_tendsto_id`

## References

* Jorge Buescu, Emma D'Aniello, Henrique M. Oliveira, *Huygens Synchronization of Three Aligned
  Clocks*, arXiv:2405.06585 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric
open scoped NNReal BoundedContinuousFunction

section RadialCutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- Bounded continuous global radial cutoff of a map `N : E → F` that vanishes at `0` and is
`η`-Lipschitz on `closedBall 0 r` (`0 ≤ r`). Agrees with `N` on `closedBall 0 r` and is globally
`(2 * η)`-Lipschitz. -/
noncomputable def radialCutoffBcf (N : E → F) (r : ℝ) (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ N (TauCeti.radialRetraction r z))
    (hN.comp_radialRetraction hr).continuous
    ((η : ℝ) * r)
    fun z ↦ by
      have hmem : TauCeti.radialRetraction r z ∈ closedBall (0 : E) r :=
        TauCeti.radialRetraction_mem_closedBall hr z
      have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr
      have hd := hN.dist_le_mul _ hmem _ h0
      rw [hN0, dist_zero_right, dist_zero_right, TauCeti.norm_radialRetraction hr] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) η.coe_nonneg)

/-- Definitional equation for `radialCutoffBcf`. -/
lemma radialCutoffBcf_def (N : E → F) (r : ℝ) (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) :
    radialCutoffBcf N r hr hN0 hN =
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z ↦ N (TauCeti.radialRetraction r z))
        (hN.comp_radialRetraction hr).continuous
        ((η : ℝ) * r)
        (fun z ↦ by
          have hmem : TauCeti.radialRetraction r z ∈ closedBall (0 : E) r :=
            TauCeti.radialRetraction_mem_closedBall hr z
          have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr
          have hd := hN.dist_le_mul _ hmem _ h0
          rw [hN0, dist_zero_right, dist_zero_right, TauCeti.norm_radialRetraction hr] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) η.coe_nonneg)) := rfl

@[simp, grind =]
lemma radialCutoffBcf_apply (N : E → F) (r : ℝ) (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) (z : E) :
    radialCutoffBcf N r hr hN0 hN z = N (TauCeti.radialRetraction r z) := rfl

/-- `radialCutoffBcf` vanishes at `0`. -/
lemma radialCutoffBcf_zero (N : E → F) (r : ℝ) (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) :
    radialCutoffBcf N r hr hN0 hN 0 = 0 := by
  rw [radialCutoffBcf_apply, TauCeti.radialRetraction_of_norm_le (by simpa using hr), hN0]

/-- `radialCutoffBcf` coincides with `N` on `closedBall 0 r`. -/
theorem radialCutoffBcf_eq_self (N : E → F) (r : ℝ) (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) {z : E} (hz : ‖z‖ ≤ r) :
    radialCutoffBcf N r hr hN0 hN z = N z := by
  rw [radialCutoffBcf_apply, TauCeti.radialRetraction_of_norm_le hz]

/-- `radialCutoffBcf` is globally `(2 * η)`-Lipschitz on `E`. -/
theorem lipschitzWith_radialCutoffBcf (N : E → F) (r : ℝ) (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) :
    LipschitzWith (2 * η) ⇑(radialCutoffBcf N r hr hN0 hN) := by
  rw [mul_comm]; exact hN.comp_radialRetraction hr

end RadialCutoff

section LocalUnstable

private lemma approximates_zero_on_closedBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : E → F}
    (hN : HasStrictFDerivAt N (0 : E →L[ℝ] F) 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r > 0, LipschitzOnWith η N (closedBall 0 r) := by
  obtain ⟨s, hs_nhds, hs_app⟩ := hN.approximates_deriv_on_nhds (Or.inr hη)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  refine ⟨r₁ / 2, half_pos hr₁, ?_⟩
  have hsub : closedBall (0 : E) (r₁ / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  simpa using (hs_app.mono_set hsub).lipschitzOnWith

private lemma hasFDerivAt_zero_of_affine_bound {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {σ : Eu → Es} {α β : ℝ} (hσ0 : σ 0 = 0) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hstep : ∀ η' : ℝ, 0 < η' → η' < (β - 1) / 2 → ∃ ρ > 0,
      ∀ (y : Eu), ‖y‖ ≤ ρ → ∃ yseq : ℕ → Eu, yseq 0 = y ∧
        (∀ m, ‖σ (yseq m)‖ ≤ α * ‖σ (yseq (m + 1))‖ + η' * ‖yseq (m + 1)‖) ∧
        (∀ m, (β - η') * ‖yseq (m + 1)‖ ≤ ‖yseq m‖) ∧
        (∀ m, ‖σ (yseq m)‖ ≤ ‖yseq m‖)) :
    HasFDerivAt σ (0 : Eu →L[ℝ] Es) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero, zero_apply, hσ0]
  rw [Metric.tendsto_nhds_nhds]
  intro δ hδ
  let η' : ℝ := min ((β - 1) / 4) (δ * (β - 1) / 4)
  have hη'_pos : 0 < η' := lt_min (by linarith) (by positivity)
  have hη'_lt : η' < (β - 1) / 2 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨ρ, hρ, hy_step⟩ := hstep η' hη'_pos hη'_lt
  refine ⟨ρ, hρ, fun y hy ↦ ?_⟩
  rw [dist_zero_right] at hy ⊢
  obtain ⟨yseq, hy0, hrec, hybwd, hle1⟩ := hy_step y hy.le
  let μ : ℝ := β - η'
  let q : ℝ := α / μ
  let C : ℝ := η' / (μ - α)
  have hμ1 : 1 < μ := by dsimp [μ]; linarith
  have hμ0 : 0 < μ := zero_lt_one.trans hμ1
  have hμα : 0 < μ - α := by linarith
  have hC0 : 0 ≤ C := div_nonneg hη'_pos.le hμα.le
  have hq0 : 0 ≤ q := div_nonneg hα0 hμ0.le
  have hq1 : q < 1 := (div_lt_one hμ0).mpr (by linarith)
  have hbound : ∀ k m : ℕ, ‖σ (yseq m)‖ ≤ (C + q ^ k) * ‖yseq m‖ := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero]
      exact (hle1 m).trans (by nlinarith [norm_nonneg (yseq m)])
    | succ k ih =>
      intro m
      have ihm := ih (m + 1)
      have hnonneg : 0 ≤ C + q ^ (k + 1) := by positivity
      calc ‖σ (yseq m)‖
          ≤ α * ‖σ (yseq (m + 1))‖ + η' * ‖yseq (m + 1)‖ := hrec m
        _ ≤ α * ((C + q ^ k) * ‖yseq (m + 1)‖) + η' * ‖yseq (m + 1)‖ :=
            add_le_add (mul_le_mul_of_nonneg_left ihm hα0) le_rfl
        _ = (C + q ^ (k + 1)) * (μ * ‖yseq (m + 1)‖) := by
            dsimp only [C, q]
            rw [pow_succ']
            field_simp [hμ0.ne', hμα.ne']
            ring
        _ ≤ (C + q ^ (k + 1)) * ‖yseq m‖ := mul_le_mul_of_nonneg_left (hybwd m) hnonneg
  have hlim : Tendsto (fun k : ℕ ↦ (C + q ^ k) * ‖y‖) atTop (𝓝 (C * ‖y‖)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).mul_const ‖y‖)
  have hσy_le : ‖σ y‖ ≤ C * ‖y‖ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k ↦ hy0 ▸ hbound k 0)
  have hC_le : C ≤ δ / 2 := by
    have hhalf_lt : (β - 1) / 2 < μ - α := by dsimp [μ]; linarith
    have hη_le : η' ≤ δ * (β - 1) / 4 := min_le_right _ _
    have hdiv : η' / (μ - α) ≤ η' / ((β - 1) / 2) :=
      div_le_div_of_nonneg_left hη'_pos.le (by linarith) hhalf_lt.le
    exact hdiv.trans <| (div_le_div_of_nonneg_right hη_le (by linarith)).trans_eq (by
      have hβ_ne : β - 1 ≠ 0 := by linarith
      field_simp [hβ_ne]
      norm_num)
  have hnorm_le : ‖y‖⁻¹ * ‖σ y‖ ≤ C := by
    rcases eq_or_ne y 0 with rfl | hy0'
    · simpa [hσ0] using hC0
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0'
      calc ‖y‖⁻¹ * ‖σ y‖
          ≤ ‖y‖⁻¹ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hσy_le (inv_nonneg.mpr hpos.le)
        _ = C := by rw [← mul_assoc, mul_comm ‖y‖⁻¹ C, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg y)) (norm_nonneg (σ y)))]
  exact (hnorm_le.trans hC_le).trans_lt (half_lt_self hδ)

private lemma localUnstableGraph_dist_prod_le {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedAddCommGroup Eu] {γ : ℝ≥0} (hγ1 : (γ : ℝ) ≤ 1) {σ : Eu → Es}
    (hσ_lip : LipschitzWith γ σ) (u y' : Es × Eu) (hy' : y'.1 = σ y'.2) :
    dist u y' ≤ ‖u.2 - y'.2‖ + ‖u.1 - σ u.2‖ := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_le ?_ (le_add_of_nonneg_right (norm_nonneg _))
  calc ‖u.1 - y'.1‖
      = ‖(u.1 - σ u.2) + (σ u.2 - σ y'.2)‖ := by rw [hy']; congr 1; abel
    _ ≤ ‖u.1 - σ u.2‖ + (γ : ℝ) * ‖u.2 - y'.2‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        simpa only [dist_eq_norm] using hσ_lip.dist_le_mul u.2 y'.2
    _ ≤ ‖u.2 - y'.2‖ + ‖u.1 - σ u.2‖ := by
        have := mul_le_mul_of_nonneg_right hγ1 (norm_nonneg (u.2 - y'.2))
        linarith

private lemma localUnstableGraph_unique_orbit
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {F : Es × Eu → Es × Eu} {As : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    {Nb : Es × Eu → Es × Eu} {σ : Eu → Es}
    {α β r μ : ℝ} {ε₀ γ : ℝ≥0}
    (hα0 : 0 ≤ α) (hβ1 : 1 < β) (hμ1 : 1 < μ) (hγ1 : (γ : ℝ) ≤ 1)
    (hAs : ‖As‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹)
    (hNb_lip : LipschitzWith ε₀ Nb) (hσ_lip : LipschitzWith γ σ)
    (hσ_norm_le : ∀ y : Eu, ‖σ y‖ ≤ ‖y‖)
    (hcone : α * (γ : ℝ) + (ε₀ : ℝ) ≤ (γ : ℝ) * (β - (ε₀ : ℝ)))
    (hθ : α + (ε₀ : ℝ) * (1 + (γ : ℝ)) < 1)
    (hF_eq_cut : ∀ z ∈ closedBall (0 : Es × Eu) r, blockPerturbedMap As Au Nb z = F z)
    (hF_back_step : ∀ y : Eu, ‖y‖ ≤ r →
      ∃ y' : Eu, ‖y'‖ ≤ μ⁻¹ * ‖y‖ ∧ F (σ y', y') = (σ y, y))
    {u : ℕ → Es × Eu} (hu_ball : ∀ n, u n ∈ closedBall (0 : Es × Eu) r)
    (hu_step : ∀ n, F (u (n + 1)) = u n) (n : ℕ) :
    u n ∈ unstableLipGraph σ := by
  let ϑ : ℝ := α + (ε₀ : ℝ) * (1 + (γ : ℝ))
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hd_step : ∀ m : ℕ,
      ‖(u m).1 - σ (u m).2‖ ≤ ϑ * ‖(u (m + 1)).1 - σ (u (m + 1)).2‖ := by
    intro m
    have hmem_m : ‖(u m).2‖ ≤ r :=
      (norm_snd_le (u m)).trans (mem_closedBall_zero_iff.mp (hu_ball m))
    obtain ⟨y', hy'_bd, hback_F⟩ := hF_back_step (u m).2 hmem_m
    have hy'_le : ‖y'‖ ≤ r := hy'_bd.trans
      ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hμ1.le) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hmem_m))
    have hy'_ball : ((σ y', y') : Es × Eu) ∈ closedBall 0 r := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_eq_right (hσ_norm_le y')]; exact hy'_le
    have hu_cut : blockPerturbedMap As Au Nb (u (m + 1)) = u m := by
      rw [hF_eq_cut _ (hu_ball (m + 1)), hu_step m]
    have hback_cut : blockPerturbedMap As Au Nb (σ y', y') = (σ (u m).2, (u m).2) := by
      rw [hF_eq_cut _ hy'_ball, hback_F]
    let xdiff : ℝ := ‖(u (m + 1)).1 - σ (u (m + 1)).2‖
    have hprod_dist : dist (u (m + 1)) (σ y', y') ≤ ‖(u (m + 1)).2 - y'‖ + xdiff :=
      localUnstableGraph_dist_prod_le hγ1 hσ_lip (u (m + 1)) (σ y', y') rfl
    have hy_diff : (β - (ε₀ : ℝ)) * ‖(u (m + 1)).2 - y'‖ ≤ (ε₀ : ℝ) * xdiff := by
      have hAu_eq : Au ((u (m + 1)).2 - y') = (Nb (σ y', y')).2 - (Nb (u (m + 1))).2 := by
        have hs₁ := congr_arg Prod.snd hu_cut; have hs₂ := congr_arg Prod.snd hback_cut
        simp only [blockPerturbedMap_apply] at hs₁ hs₂; rw [map_sub]
        exact sub_eq_sub_iff_add_eq_add.mpr (hs₁.trans (hs₂.symm.trans (add_comm _ _)))
      have hN₂ : ‖(Nb (σ y', y')).2 - (Nb (u (m + 1))).2‖ ≤
          (ε₀ : ℝ) * (‖(u (m + 1)).2 - y'‖ + xdiff) :=
        (norm_snd_le _).trans <| (dist_eq_norm (Nb (σ y', y')) _ ▸ hNb_lip.dist_le_mul _ _).trans <|
          mul_le_mul_of_nonneg_left (dist_comm (u (m + 1)) (σ y', y') ▸ hprod_dist) ε₀.coe_nonneg
      linarith [(mul_norm_le_apply_of_norm_symm_le (zero_lt_one.trans hβ1) hAu
        ((u (m + 1)).2 - y')).trans (hAu_eq ▸ hN₂)]
    have hfst_eq : (u m).1 - σ (u m).2 =
        As ((u (m + 1)).1 - σ y') + ((Nb (u (m + 1))).1 - (Nb (σ y', y')).1) := by
      have hf₁ := congr_arg Prod.fst hu_cut; have hf₂ := congr_arg Prod.fst hback_cut
      simp only [blockPerturbedMap_apply] at hf₁ hf₂; rw [map_sub, ← hf₁, ← hf₂]; abel
    have hσ_diff : ‖(u (m + 1)).1 - σ y'‖ ≤ xdiff + (γ : ℝ) * ‖(u (m + 1)).2 - y'‖ := by
      calc ‖(u (m + 1)).1 - σ y'‖
          = ‖((u (m + 1)).1 - σ (u (m + 1)).2) + (σ (u (m + 1)).2 - σ y')‖ := by congr 1; abel
        _ ≤ xdiff + (γ : ℝ) * ‖(u (m + 1)).2 - y'‖ := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            simpa only [dist_eq_norm] using hσ_lip.dist_le_mul (u (m + 1)).2 y'
    have hAs_est : ‖As ((u (m + 1)).1 - σ y')‖ ≤ α * (xdiff + (γ : ℝ) * ‖(u (m + 1)).2 - y'‖) :=
      (As.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hAs (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hσ_diff hα0))
    have hN₁_est : ‖(Nb (u (m + 1))).1 - (Nb (σ y', y')).1‖ ≤
        (ε₀ : ℝ) * (‖(u (m + 1)).2 - y'‖ + xdiff) :=
      (norm_fst_le _).trans <| (dist_eq_norm (Nb (u (m + 1))) _ ▸ hNb_lip.dist_le_mul _ _).trans <|
        mul_le_mul_of_nonneg_left hprod_dist ε₀.coe_nonneg
    have hcone_y : (α * (γ : ℝ) + (ε₀ : ℝ)) * ‖(u (m + 1)).2 - y'‖ ≤
        (γ : ℝ) * ((ε₀ : ℝ) * xdiff) :=
      (mul_le_mul_of_nonneg_right hcone (norm_nonneg _)).trans <|
        (mul_assoc (γ : ℝ) (β - (ε₀ : ℝ)) _).trans_le
          (mul_le_mul_of_nonneg_left hy_diff γ.coe_nonneg)
    rw [hfst_eq]; exact (norm_add_le _ _).trans (by linarith)
  rw [mem_unstableLipGraph_iff]
  have hiter : ∀ k : ℕ, ‖(u n).1 - σ (u n).2‖ ≤ ϑ ^ k * ‖(u (n + k)).1 - σ (u (n + k)).2‖ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(u n).1 - σ (u n).2‖
          ≤ ϑ ^ k * ‖(u (n + k)).1 - σ (u (n + k)).2‖ := ih
        _ ≤ ϑ ^ k * (ϑ * ‖(u (n + k + 1)).1 - σ (u (n + k + 1)).2‖) :=
            mul_le_mul_of_nonneg_left (hd_step (n + k)) (pow_nonneg hϑ0 k)
        _ = ϑ ^ (k + 1) * ‖(u (n + (k + 1))).1 - σ (u (n + (k + 1))).2‖ := by
            rw [pow_succ, mul_assoc, add_assoc]
  have hbd_seq : ∀ m : ℕ, ‖(u m).1 - σ (u m).2‖ ≤ 2 * r := fun m ↦ by
    have hm := mem_closedBall_zero_iff.mp (hu_ball m)
    exact ((norm_sub_le _ _).trans <| add_le_add ((norm_fst_le _).trans hm)
      ((hσ_norm_le _).trans ((norm_snd_le _).trans hm))).trans_eq (two_mul r).symm
  have hlim : Tendsto (fun k : ℕ ↦ ϑ ^ k * (2 * r)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hθ).mul_const (2 * r)
  have hzero : ‖(u n).1 - σ (u n).2‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ (hiter k).trans (mul_le_mul_of_nonneg_left (hbd_seq (n + k))
      (pow_nonneg hϑ0 k)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

private lemma localUnstableGraph_hasFDerivAt_zero
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {F : Es × Eu → Es × Eu} {As : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu} {σ : Eu → Es}
    {β r μ : ℝ} (hF0 : F 0 = 0) (hσ0 : σ 0 = 0) (hAs : ‖As‖ < 1) (hβ1 : 1 < β)
    (hr : 0 < r) (hμ1 : 1 < μ) (hAu_le : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹)
    (hND : HasStrictFDerivAt (fun z ↦ ((F z).1 - As z.1, (F z).2 - Au z.2))
      (0 : Es × Eu →L[ℝ] Es × Eu) 0)
    (hσ_norm_le : ∀ y : Eu, ‖σ y‖ ≤ ‖y‖)
    (horbit : ∀ y : Eu, ‖y‖ ≤ r → (σ y, y) ∈ closedBall (0 : Es × Eu) r ∧
      ∃ yseq : ℕ → Eu, yseq 0 = y ∧ (∀ n : ℕ, ‖yseq n‖ ≤ μ⁻¹ ^ n * ‖y‖) ∧
        (∀ n : ℕ, F (σ (yseq (n + 1)), yseq (n + 1)) = (σ (yseq n), yseq n))) :
    HasFDerivAt σ (0 : Eu →L[ℝ] Es) 0 := by
  let N : Es × Eu → Es × Eu := fun z ↦ ((F z).1 - As z.1, (F z).2 - Au z.2)
  have hN0 : N 0 = 0 := by simp [N, hF0]
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ1
  refine hasFDerivAt_zero_of_affine_bound (α := ‖As‖) (β := β) hσ0 (norm_nonneg As) hAs hβ1
    fun η' hη'0 _ ↦ ?_
  let ηnn : ℝ≥0 := ⟨η', hη'0.le⟩
  obtain ⟨ρ₁, hρ₁, hN_ρ⟩ :=
    approximates_zero_on_closedBall (η := ηnn) hND (NNReal.coe_pos.mp hη'0)
  refine ⟨min r ρ₁, lt_min hr hρ₁, fun y hy ↦ ?_⟩
  obtain ⟨_, yseq, hy0, hy_bound, hF_eq⟩ := horbit y (hy.trans (min_le_left _ _))
  have hN_est : ∀ m : ℕ, ‖N (σ (yseq (m + 1)), yseq (m + 1))‖ ≤ η' * ‖yseq (m + 1)‖ := fun m ↦ by
    have hm_le : ‖yseq (m + 1)‖ ≤ min r ρ₁ := (hy_bound (m + 1)).trans <|
      (mul_le_mul_of_nonneg_right (pow_le_one₀ (inv_nonneg.mpr hμ_pos.le)
        (inv_le_one_of_one_le₀ hμ1.le)) (norm_nonneg y)).trans (by simpa only [one_mul] using hy)
    have hgraph : ‖((σ (yseq (m + 1)), yseq (m + 1)) : Es × Eu)‖ = ‖yseq (m + 1)‖ :=
      (Prod.norm_def _).trans (max_eq_right (hσ_norm_le _))
    have hz_mem : (σ (yseq (m + 1)), yseq (m + 1)) ∈ closedBall (0 : Es × Eu) ρ₁ := by
      rw [mem_closedBall_zero_iff, hgraph]; exact hm_le.trans (min_le_right _ _)
    have hd := hN_ρ.dist_le_mul (σ (yseq (m + 1)), yseq (m + 1)) hz_mem 0
      (mem_closedBall_self hρ₁.le)
    change dist (N (σ (yseq (m + 1)), yseq (m + 1))) (N 0) ≤
      η' * dist ((σ (yseq (m + 1)), yseq (m + 1)) : Es × Eu) 0 at hd
    rwa [hN0, dist_zero_right, dist_zero_right, hgraph] at hd
  refine ⟨yseq, hy0, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ hσ_norm_le (yseq m)⟩
  · have hsplit : σ (yseq m) = As (σ (yseq (m + 1))) + (N (σ (yseq (m + 1)), yseq (m + 1))).1 := by
      simpa [N] using (congr_arg Prod.fst (hF_eq m)).symm
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (As.le_opNorm _) ((norm_fst_le _).trans (hN_est m)))
  · have hAu_eq : Au (yseq (m + 1)) = yseq m - (N (σ (yseq (m + 1)), yseq (m + 1))).2 := by
      have h' : yseq m = Au (yseq (m + 1)) + (N (σ (yseq (m + 1)), yseq (m + 1))).2 := by
        simpa [N] using (congr_arg Prod.snd (hF_eq m)).symm
      exact eq_sub_of_add_eq h'.symm
    have hAu_lb := mul_norm_le_apply_of_norm_symm_le (zero_lt_one.trans hβ1) hAu_le (yseq (m + 1))
    have hN2 : ‖(N (σ (yseq (m + 1)), yseq (m + 1))).2‖ ≤ η' * ‖yseq (m + 1)‖ :=
      (norm_snd_le _).trans (hN_est m)
    linarith [hAu_eq ▸ norm_sub_le (yseq m) (N (σ (yseq (m + 1)), yseq (m + 1))).2]

/-- **Local Hadamard--Perron unstable invariant manifold theorem**: if `F : E_s × E_u → E_s × E_u`
fixes `0` and has strict derivative `A_s × A_u` at `0` on real Banach spaces with `‖A_s‖ < 1` and
`‖A_u⁻¹‖ < 1`, then for any slope bound `γ ∈ (0, 1]` there exist `r > 0`, `μ > 1`, and a
`γ`-Lipschitz map `σ : E_u → E_s` with `σ 0 = 0` and `HasFDerivAt σ 0 0` whose graph `Γ^u(σ)` is
locally backward-invariant and exponentially contracting backward under `F`, and characterizes all
backward orbits remaining in `closedBall 0 r`. -/
theorem exists_localUnstableGraph_of_hasSplitHyperbolic
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {F : Es × Eu → Es × Eu} {As : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    (hF0 : F 0 = 0)
    (hFD : HasStrictFDerivAt F (As.prodMap (Au : Eu →L[ℝ] Eu)) 0)
    (hAs : ‖As‖ < 1)
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : (γ : ℝ) ≤ 1) :
    ∃ (σ : Eu → Es) (r : ℝ) (μ : ℝ),
      0 < r ∧ 1 < μ ∧
      σ 0 = 0 ∧
      LipschitzWith γ σ ∧
      HasFDerivAt σ (0 : Eu →L[ℝ] Es) 0 ∧
      (∀ z ∈ unstableLipGraph σ ∩ closedBall (0 : Es × Eu) r, F z ∈ unstableLipGraph σ) ∧
      (∀ y : Eu, ‖y‖ ≤ r → (σ y, y) ∈ closedBall (0 : Es × Eu) r ∧
        ∃ yseq : ℕ → Eu, yseq 0 = y ∧
          (∀ n : ℕ, ‖yseq n‖ ≤ μ⁻¹ ^ n * ‖y‖) ∧
          (∀ n : ℕ, F (σ (yseq (n + 1)), yseq (n + 1)) = (σ (yseq n), yseq n))) ∧
      (∀ u : ℕ → Es × Eu, (∀ n, u n ∈ closedBall (0 : Es × Eu) r) →
        (∀ n, F (u (n + 1)) = u n) → ∀ n, u n ∈ unstableLipGraph σ) := by
  let α : ℝ := ‖As‖
  let β₀ : ℝ := max ‖(Au.symm : Eu →L[ℝ] Eu)‖ (1 / 2)
  let β : ℝ := β₀⁻¹
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ₀_lt : β₀ < 1 := max_lt hAu (by norm_num)
  have hβ1 : 1 < β := one_lt_inv_iff₀.mpr ⟨hβ₀_pos, hβ₀_lt⟩
  have hAu_le : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹ := by
    simpa only [β, inv_inv] using le_max_left ‖(Au.symm : Eu →L[ℝ] Eu)‖ (1 / 2)
  have hα0 : 0 ≤ α := norm_nonneg As
  have hβα : 0 < β - α := by linarith
  let N : Es × Eu → Es × Eu := fun z ↦ ((F z).1 - As z.1, (F z).2 - Au z.2)
  have hN0 : N 0 = 0 := by simp [N, hF0]
  have hND : HasStrictFDerivAt N (0 : Es × Eu →L[ℝ] Es × Eu) 0 := by
    have hD1 : (0 : Es × Eu →L[ℝ] Es) =
        (ContinuousLinearMap.fst ℝ Es Eu).comp (As.prodMap (Au : Eu →L[ℝ] Eu)) -
          As.comp (ContinuousLinearMap.fst ℝ Es Eu) := by ext <;> simp
    have hD2 : (0 : Es × Eu →L[ℝ] Eu) =
        (ContinuousLinearMap.snd ℝ Es Eu).comp (As.prodMap (Au : Eu →L[ℝ] Eu)) -
          (Au : Eu →L[ℝ] Eu).comp (ContinuousLinearMap.snd ℝ Es Eu) := by ext <;> simp
    have h0 : (0 : Es × Eu →L[ℝ] Es × Eu) = (0 : Es × Eu →L[ℝ] Es).prod 0 := by ext <;> simp
    rw [h0, hD1, hD2]
    exact (((ContinuousLinearMap.fst ℝ Es Eu).hasStrictFDerivAt.comp 0 hFD).fun_sub
        (As.comp (ContinuousLinearMap.fst ℝ Es Eu)).hasStrictFDerivAt).prodMk
      (((ContinuousLinearMap.snd ℝ Es Eu).hasStrictFDerivAt.comp 0 hFD).fun_sub
        ((Au : Eu →L[ℝ] Eu).comp (ContinuousLinearMap.snd ℝ Es Eu)).hasStrictFDerivAt)
  let η₀_real : ℝ := min (min ((1 - α) / (4 * (1 + (γ : ℝ)))) ((β - 1) / 4))
    (min (β / 4) ((γ : ℝ) * (β - α) / (2 * (1 + (γ : ℝ)))))
  have hη₀_pos : 0 < η₀_real := by positivity
  let η₀ : ℝ≥0 := ⟨η₀_real, hη₀_pos.le⟩
  let ε₀ : ℝ≥0 := 2 * η₀
  have hε₀_lt_β : (ε₀ : ℝ) < β := by
    have h1 : η₀_real ≤ β / 4 := (min_le_right _ _).trans (min_le_left _ _)
    change 2 * η₀_real < β; linarith
  have hμ1 : 1 < β - (ε₀ : ℝ) := by
    have h1 : η₀_real ≤ (β - 1) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    change 1 < β - 2 * η₀_real; linarith
  have hθ : α + (ε₀ : ℝ) * (1 + (γ : ℝ)) < 1 := by
    have h1 : η₀_real ≤ (1 - α) / (4 * (1 + (γ : ℝ))) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η₀_real * (4 * (1 + (γ : ℝ))) ≤ 1 - α :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    change α + (2 * η₀_real) * (1 + (γ : ℝ)) < 1
    nlinarith [show (0 : ℝ) < η₀_real * (1 + (γ : ℝ)) by positivity]
  have hcone : α * (γ : ℝ) + (ε₀ : ℝ) ≤ (γ : ℝ) * (β - (ε₀ : ℝ)) := by
    have h1 : η₀_real ≤ (γ : ℝ) * (β - α) / (2 * (1 + (γ : ℝ))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : η₀_real * (2 * (1 + (γ : ℝ))) ≤ (γ : ℝ) * (β - α) :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    change α * (γ : ℝ) + 2 * η₀_real ≤ (γ : ℝ) * (β - 2 * η₀_real); linarith
  obtain ⟨r, hr, hN_lip⟩ :=
    approximates_zero_on_closedBall (η := η₀) hND (NNReal.coe_pos.mp hη₀_pos)
  let Nb := radialCutoffBcf N r hr.le hN0 hN_lip
  have hNb_lip : LipschitzWith ε₀ ⇑Nb := lipschitzWith_radialCutoffBcf N r hr.le hN0 hN_lip
  have hNb0 : Nb (0, 0) = (0, 0) := radialCutoffBcf_zero N r hr.le hN0 hN_lip
  let σb := unstableHadamardFixedPt (le_refl α) hAu_le hNb_lip hγ1 hε₀_lt_β hcone hθ
  have hσb_mem : σb ∈ boundedUnstableGraphSet Es Eu γ :=
    unstableHadamardFixedPt_mem (le_refl α) hAu_le hNb_lip hγ1 hε₀_lt_β hcone hθ
  have hσ_lip : LipschitzWith γ ⇑σb := mem_boundedUnstableGraphSet_iff.mp hσb_mem
  have hσ0 : σb 0 = 0 :=
    unstableHadamardFixedPt_zero_of_map_zero (le_refl α) hAu_le hNb_lip hγ1 hε₀_lt_β hcone hθ hNb0
  have hσ_norm_le : ∀ y : Eu, ‖σb y‖ ≤ ‖y‖ := fun y ↦ by
    have hd := hσ_lip.dist_le_mul y 0; rw [hσ0, dist_zero_right, dist_zero_right] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_right hγ1 (norm_nonneg y)).trans_eq (one_mul _))
  have hgraph_norm : ∀ y : Eu, ‖((σb y, y) : Es × Eu)‖ = ‖y‖ := fun y ↦
    (Prod.norm_def _).trans (max_eq_right (hσ_norm_le y))
  have hF_eq_cut : ∀ z ∈ closedBall (0 : Es × Eu) r, blockPerturbedMap As Au (⇑Nb) z = F z := by
    intro z hz; rw [mem_closedBall_zero_iff] at hz
    ext <;> simp [Nb, radialCutoffBcf_eq_self N r hr.le hN0 hN_lip hz, N]
  let g := unstableGraphBaseHomeomorph hAu_le hNb_lip hσ_lip hγ1 hε₀_lt_β
  have hg_symm_zero : g.symm 0 = 0 := by
    have hg0 : g 0 = 0 := by simp [g, unstableGraphBaseMap_apply, hσ0, hNb0]
    exact (congrArg g.symm hg0.symm).trans (g.symm_apply_apply 0)
  let μ : ℝ := β - (ε₀ : ℝ)
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ1
  have hF_back_step : ∀ y : Eu, ‖y‖ ≤ r →
      ‖g.symm y‖ ≤ μ⁻¹ * ‖y‖ ∧ F (σb (g.symm y), g.symm y) = (σb y, y) := fun y hy ↦ by
    have hnorm_symm : ‖g.symm y‖ ≤ μ⁻¹ * ‖y‖ := by
      have hd := (lipschitzWith_unstableGraphBaseHomeomorph_symm hAu_le hNb_lip hσ_lip hγ1
        hε₀_lt_β).dist_le_mul y 0
      rwa [hg_symm_zero, dist_zero_right, dist_zero_right,
        Real.coe_toNNReal _ (inv_nonneg.mpr hμ_pos.le)] at hd
    have hle_r : ‖g.symm y‖ ≤ r := hnorm_symm.trans ((mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ hμ1.le) (norm_nonneg y)).trans (by simpa only [one_mul] using hy))
    have hfix := DFunLike.congr_fun (congrArg Subtype.val
      (unstableHadamardTransform_fixedPt (le_refl α) hAu_le hNb_lip hγ1 hε₀_lt_β hcone hθ)) y
    have hfst : σb y = As (σb (g.symm y)) + (Nb (σb (g.symm y), g.symm y)).1 := by
      change (unstableHadamardTransform (le_refl α) hAu_le hNb_lip hγ1 hε₀_lt_β hcone
        ⟨σb, hσb_mem⟩ : Eu →ᵇ Es) y = σb y at hfix
      rw [unstableHadamardTransform_apply] at hfix; exact hfix.symm
    have hsnd : y = Au (g.symm y) + (Nb (σb (g.symm y), g.symm y)).2 :=
      (unstableGraphBaseHomeomorph_symm_apply_eq hAu_le hNb_lip hσ_lip hγ1 hε₀_lt_β y).symm
    refine ⟨hnorm_symm, ?_⟩
    rw [← hF_eq_cut _ (by rw [mem_closedBall_zero_iff, hgraph_norm]; exact hle_r)]
    exact Prod.ext (by rw [blockPerturbedMap_apply, ← hfst])
      (by rw [blockPerturbedMap_apply, ← hsnd])
  have horbit : ∀ y : Eu, ‖y‖ ≤ r → (σb y, y) ∈ closedBall (0 : Es × Eu) r ∧
      ∃ yseq : ℕ → Eu, yseq 0 = y ∧ (∀ n : ℕ, ‖yseq n‖ ≤ μ⁻¹ ^ n * ‖y‖) ∧
        (∀ n : ℕ, F (σb (yseq (n + 1)), yseq (n + 1)) = (σb (yseq n), yseq n)) := fun y hy ↦ by
    have hbd : ∀ n : ℕ, ‖g.symm^[n] y‖ ≤ μ⁻¹ ^ n * ‖y‖ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hyn_le : ‖g.symm^[n] y‖ ≤ r := ih.trans <| (mul_le_mul_of_nonneg_right
          (pow_le_one₀ (inv_nonneg.mpr hμ_pos.le) (inv_le_one_of_one_le₀ hμ1.le))
          (norm_nonneg y)).trans (by simpa only [one_mul] using hy)
        rw [Function.iterate_succ_apply']
        exact (hF_back_step _ hyn_le).1.trans ((mul_le_mul_of_nonneg_left ih
          (inv_nonneg.mpr hμ_pos.le)).trans_eq (by rw [pow_succ', mul_assoc]))
    refine ⟨by rw [mem_closedBall_zero_iff, hgraph_norm]; exact hy,
      (fun n ↦ g.symm^[n] y), rfl, hbd, fun n ↦ ?_⟩
    have hyn_le : ‖g.symm^[n] y‖ ≤ r := (hbd n).trans ((mul_le_mul_of_nonneg_right (pow_le_one₀
      (inv_nonneg.mpr hμ_pos.le) (inv_le_one_of_one_le₀ hμ1.le)) (norm_nonneg y)).trans
      (by simpa only [one_mul] using hy))
    dsimp only; rw [Function.iterate_succ_apply']; exact (hF_back_step _ hyn_le).2
  have htan : HasFDerivAt (⇑σb) (0 : Eu →L[ℝ] Es) 0 :=
    localUnstableGraph_hasFDerivAt_zero hF0 hσ0 hAs hβ1 hr hμ1 hAu_le hND hσ_norm_le horbit
  have hinv_graph : ∀ z ∈ unstableLipGraph ⇑σb ∩ closedBall (0 : Es × Eu) r,
      F z ∈ unstableLipGraph ⇑σb := by
    rintro z ⟨hz_graph, hz_ball⟩; rw [← hF_eq_cut z hz_ball]
    have himg : blockPerturbedMap As Au (⇑Nb) z ∈
        blockPerturbedMap As Au (⇑Nb) '' unstableLipGraph ⇑σb := ⟨z, hz_graph, rfl⟩
    rwa [image_unstableLipGraph_unstableHadamardFixedPt
      (le_refl α) hAu_le hNb_lip hγ1 hε₀_lt_β hcone hθ] at himg
  refine ⟨⇑σb, r, μ, hr, hμ1, hσ0, hσ_lip, htan, hinv_graph, horbit, fun u hu_ball hu_step n ↦
    localUnstableGraph_unique_orbit hα0 hβ1 hμ1 hγ1 (le_refl α) hAu_le hNb_lip hσ_lip hσ_norm_le
      hcone hθ hF_eq_cut (fun y hy ↦ ⟨g.symm y, hF_back_step y hy⟩) hu_ball hu_step n⟩

end LocalUnstable

section LocalStable

/-- **Local Hadamard--Perron stable invariant manifold theorem**: if `F : E_s × E_u → E_s × E_u`
fixes `0` and has strict derivative `A_s × A_u` at `0` on real Banach spaces with
`A_s : E_s ≃L[ℝ] E_s`, `A_u : E_u ≃L[ℝ] E_u`, `‖A_s‖ < 1`, and `‖A_u⁻¹‖ < 1`, then for any slope
bound `γ ∈ (0, 1]` there exist `r > 0`, `μ > 1`, and a `γ`-Lipschitz map `τ : E_s → E_u` with
`τ 0 = 0` and `HasFDerivAt τ 0 0` whose graph `Γ^s(τ)` is locally forward-invariant and
exponentially contracting forward under `F`, and characterizes all forward orbits remaining in
`closedBall 0 r`. -/
theorem exists_localStableGraph_of_hasSplitHyperbolic
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {F : Es × Eu → Es × Eu} {As : Es ≃L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    (hF0 : F 0 = 0)
    (hFD : HasStrictFDerivAt F ((As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)) 0)
    (hAs : ‖(As : Es →L[ℝ] Es)‖ < 1)
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : (γ : ℝ) ≤ 1) :
    ∃ (τ : Es → Eu) (r : ℝ) (μ : ℝ),
      0 < r ∧ 1 < μ ∧
      τ 0 = 0 ∧
      LipschitzWith γ τ ∧
      HasFDerivAt τ (0 : Es →L[ℝ] Eu) 0 ∧
      (∀ z ∈ stableLipGraph τ ∩ closedBall (0 : Es × Eu) r, F z ∈ stableLipGraph τ) ∧
      (∀ x : Es, ‖x‖ ≤ r → (x, τ x) ∈ closedBall (0 : Es × Eu) r ∧
        ∃ xseq : ℕ → Es, xseq 0 = x ∧
          (∀ n : ℕ, ‖xseq n‖ ≤ μ⁻¹ ^ n * ‖x‖) ∧
          (∀ n : ℕ, F (xseq n, τ (xseq n)) = (xseq (n + 1), τ (xseq (n + 1))))) ∧
      (∀ u : ℕ → Es × Eu, (∀ n, u n ∈ closedBall (0 : Es × Eu) r) →
        (∀ n, F (u n) = u (n + 1)) → ∀ n, u n ∈ stableLipGraph τ) := by
  let D : (Es × Eu) ≃L[ℝ] (Es × Eu) := As.prodCongr Au
  have hFD' : HasStrictFDerivAt F (D : (Es × Eu) →L[ℝ] (Es × Eu)) 0 := hFD
  let G₀ : Es × Eu → Es × Eu := hFD'.localInverse F D 0
  have hG₀_0 : G₀ 0 = 0 := by simpa [hF0] using hFD'.localInverse_apply_image
  have hG₀_D : HasStrictFDerivAt G₀ (D.symm : (Es × Eu) →L[ℝ] (Es × Eu)) 0 := by
    simpa [hF0] using hFD'.to_localInverse
  have hleft : ∀ᶠ z in 𝓝 (0 : Es × Eu), G₀ (F z) = z := hFD'.eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 (0 : Es × Eu), F (G₀ z) = z := by
    simpa [hF0] using hFD'.eventually_right_inverse
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hleft.and hright)
  let S : (Eu × Es) ≃L[ℝ] (Es × Eu) := ContinuousLinearEquiv.prodComm ℝ Eu Es
  let G : Eu × Es → Eu × Es := fun w ↦ S.symm (G₀ (S w))
  have hG0 : G 0 = 0 := by simp [G, hG₀_0]
  have hGD : HasStrictFDerivAt G
      ((Au.symm : Eu →L[ℝ] Eu).prodMap ((As.symm : Es ≃L[ℝ] Es) : Es →L[ℝ] Es)) 0 := by
    have hGS : HasStrictFDerivAt (fun w : Eu × Es ↦ G₀ (S w))
        ((D.symm : (Es × Eu) →L[ℝ] (Es × Eu)).comp (S : (Eu × Es) →L[ℝ] (Es × Eu)))
        (0 : Eu × Es) :=
      (by simpa only [map_zero] using hG₀_D :
        HasStrictFDerivAt G₀ (D.symm : (Es × Eu) →L[ℝ] (Es × Eu)) (S (0 : Eu × Es))).comp
        (0 : Eu × Es) (S : (Eu × Es) →L[ℝ] (Es × Eu)).hasStrictFDerivAt
    have hcomp := ((S.symm : (Es × Eu) →L[ℝ] (Eu × Es)).hasStrictFDerivAt).comp (0 : Eu × Es) hGS
    have hD_eq : ((S.symm : (Es × Eu) →L[ℝ] (Eu × Es)).comp
          ((D.symm : (Es × Eu) →L[ℝ] (Es × Eu)).comp (S : (Eu × Es) →L[ℝ] (Es × Eu)))) =
        (Au.symm : Eu →L[ℝ] Eu).prodMap ((As.symm : Es ≃L[ℝ] Es) : Es →L[ℝ] Es) := by
      ext z <;> simp [S, D]
    rw [← hD_eq]
    exact hcomp
  have hAs_symm : ‖((As.symm).symm : Es →L[ℝ] Es)‖ < 1 := hAs
  obtain ⟨τ, r₁, μ, hr₁, hμ1, hτ0, hτ_lip, htan, _, horbitG, huniqG⟩ :=
    exists_localUnstableGraph_of_hasSplitHyperbolic hG0 hGD hAu hAs_symm hγ0 hγ1
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ1
  let r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hinv_ball : ∀ z ∈ closedBall (0 : Es × Eu) r, G₀ (F z) = z ∧ F (G₀ z) = z := fun z hz ↦
    hr₂_sub <| mem_ball_zero_iff.mpr <| (mem_closedBall_zero_iff.mp hz).trans_lt <|
      (min_le_right r₁ (r₂ / 2)).trans_lt (half_lt_self hr₂)
  have hτ_norm_le : ∀ x : Es, ‖τ x‖ ≤ ‖x‖ := fun x ↦ by
    have hd := hτ_lip.dist_le_mul x 0
    rw [hτ0, dist_zero_right, dist_zero_right] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_right hγ1 (norm_nonneg x)).trans_eq (one_mul _))
  have hgraph_norm : ∀ x : Es, ‖((x, τ x) : Es × Eu)‖ = ‖x‖ := fun x ↦
    (Prod.norm_def _).trans (max_eq_left (hτ_norm_le x))
  have horbit : ∀ x : Es, ‖x‖ ≤ r → (x, τ x) ∈ closedBall (0 : Es × Eu) r ∧
      ∃ xseq : ℕ → Es, xseq 0 = x ∧ (∀ n : ℕ, ‖xseq n‖ ≤ μ⁻¹ ^ n * ‖x‖) ∧
        (∀ n : ℕ, F (xseq n, τ (xseq n)) = (xseq (n + 1), τ (xseq (n + 1)))) := by
    intro x hx
    obtain ⟨_, xseq, hx0, hx_bd, hxG⟩ := horbitG x (hx.trans (min_le_left _ _))
    refine ⟨by rw [mem_closedBall_zero_iff, hgraph_norm]; exact hx, xseq, hx0, hx_bd, fun n ↦ ?_⟩
    have hx_succ_le : ‖xseq (n + 1)‖ ≤ r := (hx_bd (n + 1)).trans <|
      (mul_le_mul_of_nonneg_right (pow_le_one₀ (inv_nonneg.mpr hμ_pos.le)
        (inv_le_one_of_one_le₀ hμ1.le)) (norm_nonneg x)).trans (by simpa only [one_mul] using hx)
    have hmem_succ : (xseq (n + 1), τ (xseq (n + 1))) ∈ closedBall (0 : Es × Eu) r := by
      rw [mem_closedBall_zero_iff, hgraph_norm]; exact hx_succ_le
    have hG₀_eq : G₀ (xseq (n + 1), τ (xseq (n + 1))) = (xseq n, τ (xseq n)) := by
      have hn := congr_arg (fun w : Eu × Es ↦ (w.2, w.1)) (hxG n)
      simpa [G, S] using hn
    have hright_eq := (hinv_ball _ hmem_succ).2
    rwa [hG₀_eq] at hright_eq
  have hinv_graph : ∀ z ∈ stableLipGraph τ ∩ closedBall (0 : Es × Eu) r,
      F z ∈ stableLipGraph τ := by
    rintro z ⟨hz_graph, hz_ball⟩
    have hz1_le : ‖z.1‖ ≤ r := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz_ball)
    obtain ⟨_, xseq, hx0, _, hF_step⟩ := horbit z.1 hz1_le
    have hz_eq : (xseq 0, τ (xseq 0)) = z := by
      rw [hx0]; exact Prod.ext rfl (mem_stableLipGraph_iff.mp hz_graph).symm
    have hF0_eq := hF_step 0
    rw [hz_eq] at hF0_eq
    rw [hF0_eq, mem_stableLipGraph_iff]
  have huniq : ∀ u : ℕ → Es × Eu, (∀ n, u n ∈ closedBall (0 : Es × Eu) r) →
      (∀ n, F (u n) = u (n + 1)) → ∀ n, u n ∈ stableLipGraph τ := by
    intro u hu_ball hu_step
    let v : ℕ → Eu × Es := fun n ↦ Prod.swap (u n)
    have hv_ball : ∀ n : ℕ, v n ∈ closedBall (0 : Eu × Es) r₁ := fun n ↦ by
      rw [mem_closedBall_zero_iff]
      have hswap_norm : ‖Prod.swap (u n)‖ = ‖u n‖ := by simp [Prod.norm_def, max_comm]
      rw [hswap_norm]
      exact (mem_closedBall_zero_iff.mp (hu_ball n)).trans (min_le_left _ _)
    have hv_step : ∀ n : ℕ, G (v (n + 1)) = v n := fun n ↦ by
      have hleft_eq := (hinv_ball _ (hu_ball n)).1
      rw [hu_step n] at hleft_eq
      change S.symm (G₀ (S (Prod.swap (u (n + 1))))) = Prod.swap (u n)
      have hS_eq : S (Prod.swap (u (n + 1))) = u (n + 1) := by ext <;> rfl
      rw [hS_eq, hleft_eq]
      ext <;> rfl
    have hv_graph := huniqG v hv_ball hv_step
    intro n
    exact mem_stableLipGraph_iff.mpr (mem_unstableLipGraph_iff.mp (hv_graph n))
  exact ⟨τ, r, μ, hr, hμ1, hτ0, hτ_lip, htan, hinv_graph, horbit, huniq⟩

end LocalStable

section CenteredSplitManifolds

private lemma hasStrictFDerivAt_conj_zero
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {F : E → E} {p : E} (Φ : (Es × Eu) ≃L[ℝ] E) {A : (Es × Eu) →L[ℝ] (Es × Eu)}
    (hFp : F p = p)
    (hFD : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp (A.comp (Φ.symm : E →L[ℝ] Es × Eu))) p) :
    HasStrictFDerivAt (fun z : Es × Eu ↦ Φ.symm (F (p + Φ z) - p)) A (0 : Es × Eu) := by
  have h1 : HasStrictFDerivAt (fun z : Es × Eu ↦ p + (Φ : (Es × Eu) →L[ℝ] E) z)
      (Φ : (Es × Eu) →L[ℝ] E) (0 : Es × Eu) :=
    (Φ : (Es × Eu) →L[ℝ] E).hasStrictFDerivAt.const_add p
  have hFD' : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp (A.comp (Φ.symm : E →L[ℝ] Es × Eu))) (p + Φ 0) := by
    simpa only [map_zero, add_zero] using hFD
  have h2 : HasStrictFDerivAt (fun w : E ↦ (Φ.symm : E →L[ℝ] Es × Eu) (w - p))
      (Φ.symm : E →L[ℝ] Es × Eu) (F (p + Φ 0)) := by
    have hpt : F (p + Φ 0) = p := by simp [hFp]
    rw [hpt]
    exact (Φ.symm : E →L[ℝ] Es × Eu).hasStrictFDerivAt.comp p ((hasStrictFDerivAt_id p).sub_const p)
  have hcomp := h2.comp (0 : Es × Eu) (hFD'.comp (0 : Es × Eu) h1)
  have hlin : ((Φ.symm : E →L[ℝ] Es × Eu).comp
      (((Φ : (Es × Eu) →L[ℝ] E).comp (A.comp (Φ.symm : E →L[ℝ] Es × Eu))).comp
        (Φ : (Es × Eu) →L[ℝ] E))) = A := by
    ext x <;> simp
  rw [← hlin]
  exact hcomp

/-- Centered/conjugated form of `Dynamics.exists_localUnstableGraph_of_hasSplitHyperbolic` at an
arbitrary hyperbolic fixed point `p ∈ E` with coordinate isomorphism `Φ : (E_s × E_u) ≃L[ℝ] E`.
Provides the local unstable graph map `σ : E_u → E_s`, strict tangency of `y ↦ p + Φ (σ y, y)` to
the unstable image `Φ (E_u)` at `0`, backward-orbit contraction, and uniqueness inside the
`Φ`-ball. -/
theorem exists_localUnstableGraph_at
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {F : E → E} {p : E} (Φ : (Es × Eu) ≃L[ℝ] E) {As : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    (hFp : F p = p)
    (hFD : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp
        ((As.prodMap (Au : Eu →L[ℝ] Eu)).comp (Φ.symm : E →L[ℝ] Es × Eu))) p)
    (hAs : ‖As‖ < 1)
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : (γ : ℝ) ≤ 1) :
    ∃ (σ : Eu → Es) (r : ℝ) (μ : ℝ),
      0 < r ∧ 1 < μ ∧
      σ 0 = 0 ∧
      LipschitzWith γ σ ∧
      HasFDerivAt σ (0 : Eu →L[ℝ] Es) 0 ∧
      HasFDerivAt (fun y ↦ p + Φ (σ y, y))
        ((Φ : (Es × Eu) →L[ℝ] E).comp (ContinuousLinearMap.inr ℝ Es Eu)) 0 ∧
      (∀ z : Es × Eu, z ∈ unstableLipGraph σ ∩ closedBall (0 : Es × Eu) r →
        Φ.symm (F (p + Φ z) - p) ∈ unstableLipGraph σ) ∧
      (∀ y : Eu, ‖y‖ ≤ r → (σ y, y) ∈ closedBall (0 : Es × Eu) r ∧
        ∃ yseq : ℕ → Eu, yseq 0 = y ∧
          (∀ n : ℕ, ‖yseq n‖ ≤ μ⁻¹ ^ n * ‖y‖) ∧
          (∀ n : ℕ, F (p + Φ (σ (yseq (n + 1)), yseq (n + 1))) =
            p + Φ (σ (yseq n), yseq n))) ∧
      (∀ u : ℕ → E, (∀ n, Φ.symm (u n - p) ∈ closedBall (0 : Es × Eu) r) →
        (∀ n, F (u (n + 1)) = u n) → ∀ n, Φ.symm (u n - p) ∈ unstableLipGraph σ) := by
  let F₀ : Es × Eu → Es × Eu := fun z ↦ Φ.symm (F (p + Φ z) - p)
  have hF₀0 : F₀ 0 = 0 := by simp [F₀, hFp]
  have hF₀D : HasStrictFDerivAt F₀ (As.prodMap (Au : Eu →L[ℝ] Eu)) (0 : Es × Eu) :=
    hasStrictFDerivAt_conj_zero Φ hFp hFD
  obtain ⟨σ, r, μ, hr, hμ1, hσ0, hσ_lip, htan, hinv, horbit, huniq⟩ :=
    exists_localUnstableGraph_of_hasSplitHyperbolic hF₀0 hF₀D hAs hAu hγ0 hγ1
  have hcurve_deriv : HasFDerivAt (fun y ↦ p + Φ (σ y, y))
      ((Φ : (Es × Eu) →L[ℝ] E).comp (ContinuousLinearMap.inr ℝ Es Eu)) 0 := by
    let f : Eu → Es × Eu := fun y ↦ (σ y, y)
    have hpair : HasFDerivAt f (ContinuousLinearMap.inr ℝ Es Eu) 0 := by
      have hinr : (0 : Eu →L[ℝ] Es).prod (ContinuousLinearMap.id ℝ Eu) =
          ContinuousLinearMap.inr ℝ Es Eu := by ext <;> simp
      rw [← hinr]
      exact htan.prodMk (hasFDerivAt_id (0 : Eu))
    have hpost : HasFDerivAt (fun z : Es × Eu ↦ p + (Φ : (Es × Eu) →L[ℝ] E) z)
        (Φ : (Es × Eu) →L[ℝ] E) (f 0) := by
      have h0' : f 0 = 0 := Prod.ext hσ0 rfl
      rw [h0']
      exact ((Φ : (Es × Eu) →L[ℝ] E).hasStrictFDerivAt.const_add p).hasFDerivAt
    exact hpost.comp (0 : Eu) hpair
  refine ⟨σ, r, μ, hr, hμ1, hσ0, hσ_lip, htan, hcurve_deriv, hinv, ?_, ?_⟩
  · intro y hy
    obtain ⟨hmem, yseq, hy0, hbd, hstep⟩ := horbit y hy
    refine ⟨hmem, yseq, hy0, hbd, fun n ↦ ?_⟩
    have hn := congr_arg (fun w : Es × Eu ↦ p + Φ w) (hstep n)
    simpa [F₀] using hn
  · intro u hu_ball hu_step n
    have hv := huniq (fun k ↦ Φ.symm (u k - p)) hu_ball (fun k ↦ by
      have harg : p + Φ (Φ.symm (u (k + 1) - p)) = u (k + 1) := by
        rw [Φ.apply_symm_apply]; abel
      dsimp only [F₀]
      rw [harg, hu_step k]) n
    exact hv

/-- Centered/conjugated form of `Dynamics.exists_localStableGraph_of_hasSplitHyperbolic` at an
arbitrary hyperbolic fixed point `p ∈ E` with coordinate isomorphism `Φ : (E_s × E_u) ≃L[ℝ] E`.
Provides the local stable graph map `τ : E_s → E_u`, strict tangency of `x ↦ p + Φ (x, τ x)` to
the stable image `Φ (E_s)` at `0`, forward-orbit contraction, and uniqueness inside the
`Φ`-ball. -/
theorem exists_localStableGraph_at
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {F : E → E} {p : E} (Φ : (Es × Eu) ≃L[ℝ] E) {As : Es ≃L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    (hFp : F p = p)
    (hFD : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp
        (((As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)).comp (Φ.symm : E →L[ℝ] Es × Eu))) p)
    (hAs : ‖(As : Es →L[ℝ] Es)‖ < 1)
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : (γ : ℝ) ≤ 1) :
    ∃ (τ : Es → Eu) (r : ℝ) (μ : ℝ),
      0 < r ∧ 1 < μ ∧
      τ 0 = 0 ∧
      LipschitzWith γ τ ∧
      HasFDerivAt τ (0 : Es →L[ℝ] Eu) 0 ∧
      HasFDerivAt (fun x ↦ p + Φ (x, τ x))
        ((Φ : (Es × Eu) →L[ℝ] E).comp (ContinuousLinearMap.inl ℝ Es Eu)) 0 ∧
      (∀ z : Es × Eu, z ∈ stableLipGraph τ ∩ closedBall (0 : Es × Eu) r →
        Φ.symm (F (p + Φ z) - p) ∈ stableLipGraph τ) ∧
      (∀ x : Es, ‖x‖ ≤ r → (x, τ x) ∈ closedBall (0 : Es × Eu) r ∧
        ∃ xseq : ℕ → Es, xseq 0 = x ∧
          (∀ n : ℕ, ‖xseq n‖ ≤ μ⁻¹ ^ n * ‖x‖) ∧
          (∀ n : ℕ, F (p + Φ (xseq n, τ (xseq n))) =
            p + Φ (xseq (n + 1), τ (xseq (n + 1))))) ∧
      (∀ u : ℕ → E, (∀ n, Φ.symm (u n - p) ∈ closedBall (0 : Es × Eu) r) →
        (∀ n, F (u n) = u (n + 1)) → ∀ n, Φ.symm (u n - p) ∈ stableLipGraph τ) := by
  let F₀ : Es × Eu → Es × Eu := fun z ↦ Φ.symm (F (p + Φ z) - p)
  have hF₀0 : F₀ 0 = 0 := by simp [F₀, hFp]
  have hF₀D : HasStrictFDerivAt F₀ ((As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)) (0 : Es × Eu) :=
    hasStrictFDerivAt_conj_zero Φ hFp hFD
  obtain ⟨τ, r, μ, hr, hμ1, hτ0, hτ_lip, htan, hinv, horbit, huniq⟩ :=
    exists_localStableGraph_of_hasSplitHyperbolic hF₀0 hF₀D hAs hAu hγ0 hγ1
  have hcurve_deriv : HasFDerivAt (fun x ↦ p + Φ (x, τ x))
      ((Φ : (Es × Eu) →L[ℝ] E).comp (ContinuousLinearMap.inl ℝ Es Eu)) 0 := by
    have hpair : HasFDerivAt (fun x : Es ↦ (x, τ x)) (ContinuousLinearMap.inl ℝ Es Eu) 0 := by
      have hinl : (ContinuousLinearMap.id ℝ Es).prod (0 : Es →L[ℝ] Eu) =
          ContinuousLinearMap.inl ℝ Es Eu := by ext <;> simp
      rw [← hinl]
      exact (hasFDerivAt_id (0 : Es)).prodMk htan
    have hpost : HasFDerivAt (fun z : Es × Eu ↦ p + (Φ : (Es × Eu) →L[ℝ] E) z)
        (Φ : (Es × Eu) →L[ℝ] E) ((0 : Es), τ (0 : Es)) := by
      have h0' : ((0 : Es), τ (0 : Es)) = 0 := Prod.ext rfl hτ0
      rw [h0']
      exact ((Φ : (Es × Eu) →L[ℝ] E).hasStrictFDerivAt.const_add p).hasFDerivAt
    exact hpost.comp (0 : Es) hpair
  refine ⟨τ, r, μ, hr, hμ1, hτ0, hτ_lip, htan, hcurve_deriv, hinv, ?_, ?_⟩
  · intro x hx
    obtain ⟨hmem, xseq, hx0, hbd, hstep⟩ := horbit x hx
    refine ⟨hmem, xseq, hx0, hbd, fun n ↦ ?_⟩
    have hn := congr_arg (fun w : Es × Eu ↦ p + Φ w) (hstep n)
    simpa [F₀] using hn
  · intro u hu_ball hu_step n
    have hv := huniq (fun k ↦ Φ.symm (u k - p)) hu_ball (fun k ↦ by
      have harg : p + Φ (Φ.symm (u k - p)) = u k := by
        rw [Φ.apply_symm_apply]; abel
      dsimp only [F₀]
      rw [harg, hu_step k]) n
    exact hv

end CenteredSplitManifolds

section NontrivialWitnesses

private lemma exists_nonzero_norm_eq_half {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {r : ℝ} (hr : 0 < r) :
    ∃ v : V, v ≠ 0 ∧ ‖v‖ = r / 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let v : V := (r / (2 * ‖v₀‖)) • v₀
  have hnorm : ‖v‖ = r / 2 := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_div_mul_one_div,
      mul_assoc, one_div, inv_mul_cancel₀ hv_pos.ne', mul_one]
  refine ⟨v, norm_pos_iff.mp (by linarith), hnorm⟩

/-- Positive nontrivial witness for `Dynamics.exists_localUnstableGraph_of_hasSplitHyperbolic` and
`Dynamics.exists_localStableGraph_of_hasSplitHyperbolic`: on any nontrivial real Banach spaces
$E_s, E_u$, the linear hyperbolic scaling $(x, y) \mapsto (\frac{1}{2}x, 2y)$ satisfies all
hypotheses and yields nontrivial invariant local stable and unstable graphs containing nonzero
points inside positive-radius balls. -/
theorem exists_nontrivial_localInvariantGraphs {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] [CompleteSpace Es] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    [CompleteSpace Eu] [Nontrivial Es] [Nontrivial Eu] :
    ∃ (F : Es × Eu → Es × Eu) (As : Es ≃L[ℝ] Es) (Au : Eu ≃L[ℝ] Eu),
      F 0 = 0 ∧
      HasStrictFDerivAt F ((As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)) 0 ∧
      ‖(As : Es →L[ℝ] Es)‖ < 1 ∧
      ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1 ∧
      (∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) ≤ 1 →
        (∃ (σ : Eu → Es) (r μ : ℝ), 0 < r ∧ 1 < μ ∧ σ 0 = 0 ∧
          (∀ y : Eu, ‖y‖ ≤ r → (σ y, y) ∈ unstableLipGraph σ) ∧
          (∃ y : Eu, y ≠ 0 ∧ ‖y‖ ≤ r ∧ (σ y, y) ∈ unstableLipGraph σ)) ∧
        (∃ (τ : Es → Eu) (r μ : ℝ), 0 < r ∧ 1 < μ ∧ τ 0 = 0 ∧
          (∀ x : Es, ‖x‖ ≤ r → (x, τ x) ∈ stableLipGraph τ) ∧
          (∃ x : Es, x ≠ 0 ∧ ‖x‖ ≤ r ∧ (x, τ x) ∈ stableLipGraph τ))) := by
  let As : Es ≃L[ℝ] Es :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ Es (1 / 2 : ℝ) (by norm_num)
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let Au : Eu ≃L[ℝ] Eu :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ Eu (2 : ℝ) (by norm_num)
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let D : (Es × Eu) →L[ℝ] (Es × Eu) := (As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)
  have hAs : ‖(As : Es →L[ℝ] Es)‖ < 1 := by
    have hbd : ‖(As : Es →L[ℝ] Es)‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
        change ‖(1 / 2 : ℝ) • x‖ ≤ (1 / 2 : ℝ) * ‖x‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact hbd.trans_lt (by norm_num)
  have hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1 := by
    have hbd : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ by
        change ‖(2 : ℝ)⁻¹ • y‖ ≤ (1 / 2 : ℝ) * ‖y‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), one_div]
    exact hbd.trans_lt (by norm_num)
  refine ⟨⇑D, As, Au, map_zero D, D.hasStrictFDerivAt, hAs, hAu, fun γ hγ0 hγ1 ↦ ?_⟩
  obtain ⟨σ, ru, μu, hru, hμu, hσ0, _, _, _, _, _⟩ :=
    exists_localUnstableGraph_of_hasSplitHyperbolic (map_zero D) D.hasStrictFDerivAt hAs hAu hγ0 hγ1
  obtain ⟨τ, rs, μs, hrs, hμs, hτ0, _, _, _, _, _⟩ :=
    exists_localStableGraph_of_hasSplitHyperbolic (map_zero D) D.hasStrictFDerivAt hAs hAu hγ0 hγ1
  obtain ⟨yu, hyu_ne, hyu_norm⟩ := exists_nonzero_norm_eq_half (V := Eu) hru
  obtain ⟨xs, hxs_ne, hxs_norm⟩ := exists_nonzero_norm_eq_half (V := Es) hrs
  exact ⟨⟨σ, ru, μu, hru, hμu, hσ0, fun _ _ ↦ rfl, yu, hyu_ne, by linarith, rfl⟩,
    ⟨τ, rs, μs, hrs, hμs, hτ0, fun _ _ ↦ rfl, xs, hxs_ne, by linarith, rfl⟩⟩

/-- Non-hyperbolic failure witness: on any nontrivial real normed space $E_u$, the identity map on
$E_s \times E_u$ admits nonzero constant backward orbits inside any closed ball `closedBall 0 r`
(`r > 0`) whose orbits do not contract to `0`. -/
theorem exists_const_orbit_not_tendsto_id {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [Nontrivial Eu] {r : ℝ} (hr : 0 < r) :
    ∃ u : ℕ → Es × Eu, (∀ n, u n ∈ closedBall (0 : Es × Eu) r) ∧
      (∀ n, id (u (n + 1)) = u n) ∧ ¬ Filter.Tendsto u Filter.atTop (𝓝 0) := by
  obtain ⟨y, hy_ne, hnorm⟩ := exists_nonzero_norm_eq_half (V := Eu) hr
  have hy_prod_ne : (0 : Es × Eu) ≠ (0, y) := fun h ↦ hy_ne (congr_arg Prod.snd h).symm
  refine ⟨fun _ ↦ (0, y), fun _ ↦ ?_, fun _ ↦ rfl, fun ht ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y)]
    linarith
  · exact hy_prod_ne (tendsto_nhds_unique tendsto_const_nhds ht).symm

end NontrivialWitnesses

end Dynamics
