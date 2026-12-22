/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Normal-Cone Calculus under Metric Subregularity and Polyhedral Error Bounds

First-order Fréchet and Mordukhovich limiting normal-cone preimage chain rules under metric
subregularity (Ioffe–Outrata calculus), sequential graph closure of limiting normal cones, norm-map
limiting subdifferential chain rules, Hoffman polyhedral metric subregularity for affine
non-positive orthant systems, and non-vacuity and $C^1$-sharpness witnesses:

1. **Fréchet normal-cone preimage chain rule**: pullback of Fréchet normals along Fréchet
   differentiable mappings in normed spaces (`comp_fderiv_mem_frechetNormalCone_preimage`) and
   inner-product adjoint form (`adjoint_mem_innerFrechetNormalCone_preimage`).
2. **Sequential graph closure and norm-composition chain rule**: sequential graph closure of
   `limitingNormalCone` and `innerLimitingNormalCone` (`mem_limitingNormalCone_of_tendsto`,
   `mem_innerLimitingNormalCone_of_tendsto`), and the subdifferential chain rule for `‖H ·‖`
   (`innerLimitingSubdiff_norm_comp_subset`) via range orthogonal projections and compactness.
3. **Ioffe–Outrata limiting normal-cone chain rule under metric subregularity**:
   `innerLimitingNormalCone_preimage_subset_of_isMetricallySubregularAt` and its dual form
   `limitingNormalCone_preimage_subset_of_isMetricallySubregularAt` for $C^1$ maps with closed
   codomain targets under metric subregularity of `x ↦ (F x - ·) '' D` at `(xBar, 0)`, together
   with normal regularity and exact equality when `D` is convex
   (`innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt`,
   `innerFrechetNormalCone_preimage_eq_of_convex_isMetricallySubregularAt`,
   `isNormallyRegularAt_preimage_of_convex_isMetricallySubregularAt`).
4. **Hoffman polyhedral metric subregularity and non-positive orthant normal cones**: explicit
   characterization of `innerLimitingNormalCone` on the non-positive orthant
   (`mem_innerLimitingNormalCone_nonposOrthant_iff`), global Hoffman metric subregularity for
   affine orthant constraints (`isMetricallySubregularAt_affine_sub_nonposOrthant`), and exact
   adjoint normal-cone representation (`mem_innerLimitingNormalCone_affine_nonposOrthant_iff`).
5. **Non-vacuity and $C^1$-regularity sharpness witnesses**: a nonlinear non-surjective
   metrically subregular witness on `EuclideanSpace ℝ (Fin 2)`
   (`exists_nontrivial_subregularity_normalCone_chain`) and a differentiable but non-$C^1$
   oscillating counterexample on `EuclideanSpace ℝ (Fin 1)`
   (`not_innerLimitingNormalCone_preimage_subset_of_not_contDiffAt`).

## Main declarations

- `VariationalAnalysis.comp_fderiv_mem_frechetNormalCone_preimage`,
  `VariationalAnalysis.adjoint_mem_innerFrechetNormalCone_preimage`,
  `VariationalAnalysis.adjoint_fderiv_mem_innerFrechetNormalCone_preimage`.
- `VariationalAnalysis.mem_limitingNormalCone_of_tendsto`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_of_tendsto`,
  `VariationalAnalysis.mem_of_isClosed_of_mem_innerLimitingNormalCone`,
  `VariationalAnalysis.innerLimitingSubdiff_norm_comp_subset`.
- `VariationalAnalysis.innerLimitingNormalCone_preimage_subset_of_isMetricallySubregularAt`,
  `VariationalAnalysis.limitingNormalCone_preimage_subset_of_isMetricallySubregularAt`,
  `VariationalAnalysis.innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt`,
  `VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_convex_isMetricallySubregularAt`,
  `VariationalAnalysis.isNormallyRegularAt_preimage_of_convex_isMetricallySubregularAt`.
- `VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff`,
  `VariationalAnalysis.isMetricallySubregularAt_affine_sub_nonposOrthant`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_affine_nonposOrthant_iff`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_affine_nonposOrthant_iff'`.
- `VariationalAnalysis.exists_nontrivial_subregularity_normalCone_chain`,
  `VariationalAnalysis.not_innerLimitingNormalCone_preimage_subset_of_not_contDiffAt`.

## References

* Rongrong Lin, Yingjia Yao, Yulan Liu, *Kernel Support Vector Machine Classifiers with the
  $\ell_0$-Norm Hinge Loss*, arXiv:2306.13991 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ :=
  ContinuousLinearMap.ext fun v ↦
    DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H).apply_symm_apply ξ) v

private lemma tendsto_adjoint_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {A : ℕ → H₁ →L[ℝ] H₂} {A₀ : H₁ →L[ℝ] H₂} {w : ℕ → H₂} {w₀ : H₂}
    (hA : Tendsto A atTop (𝓝 A₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ (A k).adjoint (w k)) atTop (𝓝 (A₀.adjoint w₀)) := by
  have hadj : Tendsto (fun k ↦ (A k).adjoint) atTop (𝓝 A₀.adjoint) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.tendsto A₀).comp hA
  have heval : Continuous (fun p : (H₂ →L[ℝ] H₁) × H₂ ↦ p.1 p.2) :=
    (ContinuousLinearMap.isBoundedBilinearMap
      (ContinuousLinearMap.id ℝ (H₂ →L[ℝ] H₁))).continuous
  exact (heval.tendsto (A₀.adjoint, w₀)).comp (hadj.prodMk_nhds hw)

private lemma norm_le_of_mem_innerLimitingSubdiff_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x g : H} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y z, |f y - f z| ≤ L * ‖y - z‖)
    (hg : g ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal)) x) :
    ‖g‖ ≤ L := by
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hg
  rcases hg with ⟨_, _, u, η, hmem, _, _, hη⟩
  have hη_le : ∀ n, ‖η n‖ ≤ L := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound (η n) hL fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hdir : ∀ w : H, (η n) w ≤ L * ‖w‖ := fun w ↦ by
      refine le_of_forall_pos_le_add fun ε hδ ↦ ?_
      by_cases hw : w = 0
      · simp [hw, hδ.le]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
          (mem_frechetSubdiff_coe_iff.1 (hmem n) (ε / ‖w‖) (div_pos hδ hw_pos))
        let t : ℝ := r / (2 * ‖w‖)
        have ht_pos : 0 < t := div_pos hr (by positivity)
        have hlt : ‖(u n + t • w) - u n‖ < r := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
          calc t * ‖w‖ = r / 2 := by dsimp [t]; field_simp [hw_pos.ne']
            _ < r := half_lt_self hr
        have h1 : f (u n) + (η n) ((u n + t • w) - u n) - (ε / ‖w‖) * ‖(u n + t • w) - u n‖ ≤
            f (u n + t • w) := hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
        have h2 : f (u n + t • w) - f (u n) ≤ L * (t * ‖w‖) := by
          have hab := (abs_le.1 (hf (u n + t • w) (u n))).2
          rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hab
        rw [add_sub_cancel_left, (η n).map_smul, smul_eq_mul, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at h1
        have hdiv : (ε / ‖w‖) * (t * ‖w‖) = t * ε := by field_simp [hw_pos.ne']
        have hmul : t * (η n) w ≤ t * (L * ‖w‖ + ε) := by linarith
        exact (mul_le_mul_iff_right₀ ht_pos).1 hmul
    refine ⟨?_, hdir v⟩
    have hneg := hdir (-v)
    rw [(η n).map_neg, norm_neg] at hneg
    linarith
  have hnorm_lim : Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 ‖innerSL ℝ g‖) := hη.norm
  rw [innerSL_apply_norm] at hnorm_lim
  exact le_of_tendsto hnorm_lim (Eventually.of_forall hη_le)

private lemma norm_fst_le_prodLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : WithLp 2 (H₁ × H₂)) :
    ‖p.fst‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖p.snd‖]

private lemma norm_snd_le_prodLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : WithLp 2 (H₁ × H₂)) :
    ‖p.snd‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖p.fst‖]

private lemma isClosed_nonposOrthant (ι : Type*) :
    IsClosed {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0} := by
  rw [show {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0} =
      ⋂ i : ι, {w : EuclideanSpace ℝ ι | w i ≤ 0} by ext w; simp]
  exact isClosed_iInter fun i ↦
    isClosed_le (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i) continuous_const

private lemma convex_nonposOrthant (ι : Type*) :
    Convex ℝ {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0} := fun w₁ hw₁ w₂ hw₂ a b ha hb _ i ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hw₁ i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hw₂ i))

/-! ### Part 1: Fréchet Normal-Cone Preimage Chain Rule -/

section FrechetChainRule

/-- **Fréchet normal-cone preimage chain rule** in real normed spaces: if `HasFDerivAt F DF xBar`,
`F xBar ∈ D`, and `ξ ∈ frechetNormalCone D (F xBar)`, then
`ξ.comp DF ∈ frechetNormalCone (F ⁻¹' D) xBar`. -/
theorem comp_fderiv_mem_frechetNormalCone_preimage
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂} {DF : E₁ →L[ℝ] E₂} {xBar : E₁} {D : Set E₂} {ξ : E₂ →L[ℝ] ℝ}
    (hF : HasFDerivAt F DF xBar) (hxBar : F xBar ∈ D)
    (hξ : ξ ∈ frechetNormalCone D (F xBar)) :
    ξ.comp DF ∈ frechetNormalCone (F ⁻¹' D) xBar := by
  rw [mem_frechetNormalCone_iff_exists_pos]
  refine ⟨hxBar, fun ε hε ↦ ?_⟩
  let M : ℝ := ‖DF‖ + 1
  let N : ℝ := ‖ξ‖ + 1
  have hM : 0 < M := by positivity
  have hN : 0 < N := by positivity
  obtain ⟨δ₁, hδ₁, hF_err⟩ := Metric.mem_nhds_iff.1 (hF.isLittleO.bound (div_pos (half_pos hε) hN))
  obtain ⟨δ₂, hδ₂, hF_lip⟩ := Metric.mem_nhds_iff.1 (hF.isLittleO.bound zero_lt_one)
  obtain ⟨δ₃, hδ₃, hξ_ball⟩ :=
    (mem_frechetNormalCone_iff_exists_pos.1 hξ).2 _ (div_pos (half_pos hε) hM)
  refine ⟨min δ₁ (min δ₂ (δ₃ / M)), lt_min hδ₁ (lt_min hδ₂ (div_pos hδ₃ hM)), fun y hy hnorm ↦ ?_⟩
  have hy₁ : y ∈ Metric.ball xBar δ₁ :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_left _ _))
  have hy₂ : y ∈ Metric.ball xBar δ₂ :=
    Metric.mem_ball.2 (by
      rw [dist_eq_norm]; exact hnorm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hy₃ : ‖y - xBar‖ < δ₃ / M :=
    hnorm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hF_diff : ‖F y - F xBar‖ ≤ M * ‖y - xBar‖ := by
    have hrem : ‖F y - F xBar - DF (y - xBar)‖ ≤ 1 * ‖y - xBar‖ := hF_lip hy₂
    have htri : ‖F y - F xBar‖ ≤ ‖F y - F xBar - DF (y - xBar)‖ + ‖DF (y - xBar)‖ := by
      simpa [sub_add_cancel] using norm_add_le (F y - F xBar - DF (y - xBar)) (DF (y - xBar))
    have hlin : ‖DF (y - xBar)‖ ≤ ‖DF‖ * ‖y - xBar‖ := DF.le_opNorm (y - xBar)
    dsimp [M]; linarith
  have hF_lt : ‖F y - F xBar‖ < δ₃ :=
    hF_diff.trans_lt (by rwa [lt_div_iff₀ hM, mul_comm] at hy₃)
  have hterm1 : ξ (F y - F xBar) ≤ (ε / 2) * ‖y - xBar‖ := by
    have h1 := hξ_ball (F y) hy hF_lt
    have h2 : (ε / 2 / M) * ‖F y - F xBar‖ ≤ (ε / 2 / M) * (M * ‖y - xBar‖) :=
      mul_le_mul_of_nonneg_left hF_diff (div_pos (half_pos hε) hM).le
    have h3 : (ε / 2 / M) * (M * ‖y - xBar‖) = (ε / 2) * ‖y - xBar‖ := by
      field_simp [hM.ne']
    linarith
  have hterm2 : -ξ (F y - F xBar - DF (y - xBar)) ≤ (ε / 2) * ‖y - xBar‖ := by
    have h1 : -ξ (F y - F xBar - DF (y - xBar)) ≤ ‖ξ (F y - F xBar - DF (y - xBar))‖ :=
      (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
    have h2 : ‖ξ (F y - F xBar - DF (y - xBar))‖ ≤ ‖ξ‖ * ‖F y - F xBar - DF (y - xBar)‖ :=
      ξ.le_opNorm _
    have h3 : ‖F y - F xBar - DF (y - xBar)‖ ≤ (ε / 2 / N) * ‖y - xBar‖ := hF_err hy₁
    have h4 : ‖ξ‖ * ‖F y - F xBar - DF (y - xBar)‖ ≤ N * ((ε / 2 / N) * ‖y - xBar‖) :=
      mul_le_mul (by dsimp [N]; linarith) h3 (norm_nonneg _) hN.le
    have h5 : N * ((ε / 2 / N) * ‖y - xBar‖) = (ε / 2) * ‖y - xBar‖ := by
      field_simp [hN.ne']
    linarith
  have hsplit : (ξ.comp DF) (y - xBar) = ξ (F y - F xBar) - ξ (F y - F xBar - DF (y - xBar)) := by
    rw [ContinuousLinearMap.comp_apply, ← ξ.map_sub]
    congr 1; abel
  linarith

/-- **Primal Fréchet normal-cone preimage chain rule** in real Hilbert spaces: if
`HasFDerivAt F DF xBar`, `F xBar ∈ D`, and `η ∈ innerFrechetNormalCone D (F xBar)`, then
`DF.adjoint η ∈ innerFrechetNormalCone (F ⁻¹' D) xBar`. -/
theorem adjoint_mem_innerFrechetNormalCone_preimage
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {F : H₁ → H₂} {DF : H₁ →L[ℝ] H₂} {xBar : H₁} {D : Set H₂} {η : H₂}
    (hF : HasFDerivAt F DF xBar) (hxBar : F xBar ∈ D)
    (hη : η ∈ innerFrechetNormalCone D (F xBar)) :
    DF.adjoint η ∈ innerFrechetNormalCone (F ⁻¹' D) xBar := by
  rw [mem_innerFrechetNormalCone_iff] at hη ⊢
  have hadj : innerSL ℝ (DF.adjoint η) = (innerSL ℝ η).comp DF := by
    ext u
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_left DF u η
  rw [hadj]
  exact comp_fderiv_mem_frechetNormalCone_preimage hF hxBar hη

/-- **Primal Fréchet normal-cone preimage chain rule** expressed in terms of `fderiv ℝ F xBar`. -/
theorem adjoint_fderiv_mem_innerFrechetNormalCone_preimage
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂} {η : H₂}
    (hF : DifferentiableAt ℝ F xBar) (hxBar : F xBar ∈ D)
    (hη : η ∈ innerFrechetNormalCone D (F xBar)) :
    (fderiv ℝ F xBar).adjoint η ∈ innerFrechetNormalCone (F ⁻¹' D) xBar :=
  adjoint_mem_innerFrechetNormalCone_preimage hF.hasFDerivAt hxBar hη

end FrechetChainRule

/-! ### Part 2: Sequential Graph Closure and Norm-Composition Chain Rule -/

section GraphClosureAndNormChain

/-- **Sequential graph closure** of `limitingNormalCone` in real normed spaces: if
`η n ∈ limitingNormalCone S (u n)`, `u n → x`, and `η n → ξ`, then
`ξ ∈ limitingNormalCone S x`. -/
theorem mem_limitingNormalCone_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ} {u : ℕ → E} {η : ℕ → E →L[ℝ] ℝ}
    (hmem : ∀ n, η n ∈ limitingNormalCone S (u n))
    (hu : Tendsto u atTop (𝓝 x)) (hη : Tendsto η atTop (𝓝 ξ)) :
    ξ ∈ limitingNormalCone S x := by
  have hex (k : ℕ) : ∃ y ζ, ζ ∈ frechetNormalCone S y ∧
      dist y (u k) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      dist ζ (η k) < (1 : ℝ) / ((k : ℝ) + 1) := by
    rcases mem_limitingNormalCone_iff.1 (hmem k) with ⟨v, ζ, hvζ, hv, hζ⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hv _ (inv_nat_pos k)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hζ _ (inv_nat_pos k)
    exact ⟨v (max N₁ N₂), ζ (max N₁ N₂), hvζ _, hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
  choose v ζ hmem' hv hζ using hex
  exact mem_limitingNormalCone_iff.2 ⟨v, ζ, hmem',
    tendsto_of_dist_lt_one_div hv hu, tendsto_of_dist_lt_one_div hζ hη⟩

/-- **Sequential graph closure** of `innerLimitingNormalCone` in real inner product spaces: if
`w n ∈ innerLimitingNormalCone D (y n)`, `y n → yBar`, and `w n → wBar`, then
`wBar ∈ innerLimitingNormalCone D yBar`. -/
theorem mem_innerLimitingNormalCone_of_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {yBar wBar : H} {y w : ℕ → H}
    (hw : ∀ n, w n ∈ innerLimitingNormalCone D (y n))
    (hy_lim : Tendsto y atTop (𝓝 yBar)) (hw_lim : Tendsto w atTop (𝓝 wBar)) :
    wBar ∈ innerLimitingNormalCone D yBar := by
  rw [mem_innerLimitingNormalCone_iff]
  exact mem_limitingNormalCone_of_tendsto (fun n ↦ mem_innerLimitingNormalCone_iff.1 (hw n))
    hy_lim (((innerSL ℝ).continuous.tendsto wBar).comp hw_lim)

/-- When `D : Set H` is closed, any basepoint admitting an element of `innerLimitingNormalCone D y`
belongs to `D`. -/
theorem mem_of_isClosed_of_mem_innerLimitingNormalCone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : IsClosed D) {y w : H} (hw : w ∈ innerLimitingNormalCone D y) :
    y ∈ D :=
  mem_of_isClosed_of_nonempty_limitingNormalCone hD
    ⟨innerSL ℝ w, mem_innerLimitingNormalCone_iff.1 hw⟩

private lemma exists_norm_le_one_adjoint_eq_of_mem_innerFrechetSubdiff_norm_comp
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {p d : H₁}
    (hH : HasFDerivAt H L p)
    (hd : d ∈ innerFrechetSubdiff (fun z ↦ (‖H z‖ : EReal)) p) :
    ∃ μ : H₂, ‖μ‖ ≤ 1 ∧ L.adjoint μ = d := by
  classical
  have hlin : ∀ v : H₁, ⟪d, v⟫_ℝ ≤ ‖L v‖ := fun v ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hd).2.2
      (ε / (2 * (‖v‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨δ₂, hδ₂, herr⟩ := Metric.mem_nhds_iff.1
      (hH.isLittleO.bound (div_pos (half_pos hε) (by positivity : (0 : ℝ) < ‖v‖ + 1)))
    let t : ℝ := min δ₁ δ₂ / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
    have hnorm_lt : ‖(p + t • v) - p‖ < min δ₁ δ₂ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ = min δ₁ δ₂ * (‖v‖ / (2 * (‖v‖ + 1))) := by dsimp [t]; ring
        _ < min δ₁ δ₂ * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).2 (by linarith [norm_nonneg v])) (lt_min hδ₁ hδ₂)
        _ = min δ₁ δ₂ := mul_one _
    have hfre := hball (p + t • v) (hnorm_lt.trans_le (min_le_left _ _))
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hfre
    have hrem : ‖H (p + t • v) - H p - L ((p + t • v) - p)‖ ≤
        (ε / 2 / (‖v‖ + 1)) * ‖(p + t • v) - p‖ :=
      herr (Metric.mem_ball.2 (by
        rw [dist_eq_norm]; exact hnorm_lt.trans_le (min_le_right _ _)))
    have htri : ‖H (p + t • v)‖ ≤ ‖H p‖ + ‖L (t • v)‖ + ‖H (p + t • v) - H p - L (t • v)‖ := by
      have h1 := norm_add_le (H p + L (t • v)) (H (p + t • v) - H p - L (t • v))
      have h2 := norm_add_le (H p) (L (t • v))
      rw [show H p + L (t • v) + (H (p + t • v) - H p - L (t • v)) = H (p + t • v) by abel] at h1
      linarith
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hfre
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, map_smul] at hrem
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
    have hle_div : ‖v‖ / (‖v‖ + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [norm_nonneg v])
    have hε1 : (ε / (2 * (‖v‖ + 1))) * (t * ‖v‖) ≤ (ε / 2) * t := by
      have hmul := mul_le_mul_of_nonneg_left hle_div (mul_nonneg (half_pos hε).le ht_pos.le)
      have heq : (ε / (2 * (‖v‖ + 1))) * (t * ‖v‖) =
          (ε / 2 * t) * (‖v‖ / (‖v‖ + 1)) := by
        dsimp [t]; field_simp
      linarith
    have hε2 : (ε / 2 / (‖v‖ + 1)) * (t * ‖v‖) ≤ (ε / 2) * t := by
      have hmul := mul_le_mul_of_nonneg_left hle_div (mul_nonneg (half_pos hε).le ht_pos.le)
      have heq : (ε / 2 / (‖v‖ + 1)) * (t * ‖v‖) =
          (ε / 2 * t) * (‖v‖ / (‖v‖ + 1)) := by
        dsimp [t]; field_simp
      linarith
    have hprod : t * ⟪d, v⟫_ℝ ≤ t * (‖L v‖ + ε) := by linarith
    exact (mul_le_mul_iff_right₀ ht_pos).1 hprod
  have hker : ∀ v₁ v₂ : H₁, L v₁ = L v₂ → ⟪d, v₁⟫_ℝ = ⟪d, v₂⟫_ℝ := fun v₁ v₂ hv ↦ by
    have h1 : ⟪d, v₁ - v₂⟫_ℝ ≤ ‖L (v₁ - v₂)‖ := hlin (v₁ - v₂)
    have h2 : ⟪d, v₂ - v₁⟫_ℝ ≤ ‖L (v₂ - v₁)‖ := hlin (v₂ - v₁)
    rw [map_sub, hv, sub_self, norm_zero, inner_sub_right] at h1 h2
    linarith
  let W : Submodule ℝ H₂ := LinearMap.range L.toLinearMap
  have hmem_range : ∀ y : W, ∃ v : H₁, L v = y := fun y ↦ y.property
  let φ₀ : W →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ⟪d, Classical.choose (hmem_range y)⟫_ℝ
      map_add' := fun y₁ y₂ ↦ by
        have h1 : L (Classical.choose (hmem_range (y₁ + y₂))) = (y₁ : H₂) + (y₂ : H₂) :=
          Classical.choose_spec (hmem_range (y₁ + y₂))
        have h2 : L (Classical.choose (hmem_range y₁) + Classical.choose (hmem_range y₂)) =
            (y₁ : H₂) + (y₂ : H₂) := by
          rw [map_add, Classical.choose_spec (hmem_range y₁),
            Classical.choose_spec (hmem_range y₂)]
        rw [hker _ _ (h1.trans h2.symm), inner_add_right]
      map_smul' := fun c y ↦ by
        have h1 : L (Classical.choose (hmem_range (c • y))) = c • (y : H₂) :=
          Classical.choose_spec (hmem_range (c • y))
        have h2 : L (c • Classical.choose (hmem_range y)) = c • (y : H₂) := by
          rw [map_smul, Classical.choose_spec (hmem_range y)]
        rw [hker _ _ (h1.trans h2.symm), real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hφ₀_bd : ∀ y : W, ‖φ₀ y‖ ≤ ‖y‖ := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := hlin (-Classical.choose (hmem_range y))
      rw [map_neg, Classical.choose_spec (hmem_range y), norm_neg, inner_neg_right] at h1
      change -⟪d, Classical.choose (hmem_range y)⟫_ℝ ≤ ‖(y : H₂)‖ at h1
      exact neg_le.1 h1
    · have h1 := hlin (Classical.choose (hmem_range y))
      rw [Classical.choose_spec (hmem_range y)] at h1
      exact h1
  let φLin : H₂ →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ φ₀ ⟨W.starProjection w, Submodule.starProjection_apply_mem W w⟩
      map_add' := fun w₁ w₂ ↦ by
        have h1 : (⟨W.starProjection (w₁ + w₂), Submodule.starProjection_apply_mem W _⟩ : W) =
            ⟨W.starProjection w₁, Submodule.starProjection_apply_mem W w₁⟩ +
              ⟨W.starProjection w₂, Submodule.starProjection_apply_mem W w₂⟩ :=
          Subtype.ext (map_add W.starProjection w₁ w₂)
        rw [h1, map_add]
      map_smul' := fun c w ↦ by
        have h1 : (⟨W.starProjection (c • w), Submodule.starProjection_apply_mem W _⟩ : W) =
            c • ⟨W.starProjection w, Submodule.starProjection_apply_mem W w⟩ :=
          Subtype.ext (map_smul W.starProjection c w)
        rw [h1, map_smul, RingHom.id_apply] }
  let φ : H₂ →L[ℝ] ℝ := φLin.mkContinuous 1 fun w ↦ by
    rw [one_mul]
    exact (hφ₀_bd ⟨W.starProjection w, Submodule.starProjection_apply_mem W w⟩).trans
      (Submodule.norm_starProjection_apply_le W w)
  have hφ_norm : ‖φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le φLin zero_le_one _
  let μ : H₂ := (InnerProductSpace.toDual ℝ H₂).symm φ
  refine ⟨μ, ?_, ?_⟩
  · have hμ_norm : ‖μ‖ = ‖φ‖ := (InnerProductSpace.toDual ℝ H₂).symm.norm_map φ
    rwa [hμ_norm]
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hμ_apply : ⟪μ, L v⟫_ℝ = φ (L v) :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H₂).apply_symm_apply φ) (L v)
    have hvW : L v ∈ W := ⟨v, rfl⟩
    have hproj : W.starProjection (L v) = L v := Submodule.starProjection_eq_self_iff.2 hvW
    have hsub_eq : (⟨W.starProjection (L v), Submodule.starProjection_apply_mem W (L v)⟩ : W) =
        ⟨L v, hvW⟩ := Subtype.ext hproj
    rw [hμ_apply]
    change φLin (L v) = ⟪d, v⟫_ℝ
    dsimp [φLin]
    rw [hsub_eq]
    change ⟪d, Classical.choose (hmem_range ⟨L v, hvW⟩)⟫_ℝ = ⟪d, v⟫_ℝ
    exact hker _ _ (Classical.choose_spec (hmem_range ⟨L v, hvW⟩))

/-- **Limiting subdifferential chain rule for norm composition**: if `H : H₁ → H₂` is $C^1$ at
`q` (`ContDiffAt ℝ 1 H q`), then every `g ∈ innerLimitingSubdiff (fun p ↦ (‖H p‖ : EReal)) q`
has the form `(fderiv ℝ H q).adjoint μ` for some `μ : H₂` with `‖μ‖ ≤ 1`. -/
theorem innerLimitingSubdiff_norm_comp_subset
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} {q g : H₁} (hH : ContDiffAt ℝ 1 H q)
    (hg : g ∈ innerLimitingSubdiff (fun p ↦ (‖H p‖ : EReal)) q) :
    ∃ μ : H₂, ‖μ‖ ≤ 1 ∧ (fderiv ℝ H q).adjoint μ = g := by
  rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hg with ⟨_, _, p, d, hd_mem, hp, _, hd⟩
  have hev_diff : ∀ᶠ n in atTop, DifferentiableAt ℝ H (p n) :=
    (hp.eventually (hH.eventually (by decide))).mono fun _ hx ↦ hx.differentiableAt one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_diff
  choose μ hμ_norm hμ_eq using fun k : ℕ ↦
    exists_norm_le_one_adjoint_eq_of_mem_innerFrechetSubdiff_norm_comp
      (hN (k + N) (Nat.le_add_left N k)).hasFDerivAt (hd_mem (k + N))
  obtain ⟨μBar, hμBar_mem, φ, hφ, hμBar_lim⟩ :=
    (isCompact_closedBall (0 : H₂) 1).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hμ_norm k)
  have hfderiv_lim : Tendsto (fun k ↦ fderiv ℝ H (p (φ k + N))) atTop (𝓝 (fderiv ℝ H q)) :=
    (hH.continuousAt_fderiv one_ne_zero).tendsto.comp
      ((hp.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)
  have hadj_lim := tendsto_adjoint_apply hfderiv_lim hμBar_lim
  have hadj_lim' : Tendsto (fun k ↦ d (φ k + N)) atTop (𝓝 ((fderiv ℝ H q).adjoint μBar)) := by
    simpa only [Function.comp_apply, hμ_eq] using hadj_lim
  have hd_sub : Tendsto (fun k ↦ d (φ k + N)) atTop (𝓝 g) :=
    (hd.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  refine ⟨μBar, by simpa [Metric.mem_closedBall, dist_zero_right] using hμBar_mem,
    tendsto_nhds_unique hadj_lim' hd_sub⟩

end GraphClosureAndNormChain

/-! ### Part 3: Ioffe–Outrata Limiting Normal-Cone Chain Rule under Metric Subregularity -/

section IoffeOutrataChainRule

private lemma infDist_sub_image_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₂] (F : H₁ → H₂) {D : Set H₂} (hD_ne : D.Nonempty) (x : H₁) :
    Metric.infDist (0 : H₂) ((fun d ↦ F x - d) '' D) = Metric.infDist (F x) D := by
  have himg_ne : ((fun d ↦ F x - d) '' D).Nonempty := hD_ne.image _
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hD_ne]
    intro d hd
    have h1 := Metric.infDist_le_dist_of_mem (x := (0 : H₂))
      (Set.mem_image_of_mem (fun d ↦ F x - d) hd)
    simpa [dist_zero_left, dist_eq_norm, norm_sub_rev] using h1
  · rw [Metric.le_infDist himg_ne]
    rintro _ ⟨d, hd, rfl⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := F x) hd
    rw [dist_comm] at h1
    simpa [dist_zero_left, dist_eq_norm] using h1

private lemma preimage_sub_image_zero {H₁ H₂ : Type*} [AddCommGroup H₂]
    (F : H₁ → H₂) (D : Set H₂) :
    SetValuedMap.inv (fun x ↦ (fun d ↦ F x - d) '' D) 0 = F ⁻¹' D := by
  ext x
  simp only [SetValuedMap.mem_inv_iff, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨d, hd, h0⟩ ↦ by rwa [sub_eq_zero.1 h0], fun hx ↦ ⟨F x, hx, sub_self (F x)⟩⟩

private lemma exists_norm_le_adjoint_eq_of_mem_innerFrechetNormalCone_preimage
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂}
    (hF : ContDiffAt ℝ 1 F xBar) (hD : IsClosed D) (hxBar : F xBar ∈ D)
    {κ δ₀ : ℝ} (hκ : 0 < κ) (hδ₀ : 0 < δ₀)
    (hreg : ∀ z ∈ Metric.closedBall xBar δ₀,
      Metric.infDist z (F ⁻¹' D) ≤ κ * Metric.infDist (F z) D) :
    ∃ r₀ > 0, ∀ x ∈ Metric.ball xBar r₀, ∀ u ∈ innerFrechetNormalCone (F ⁻¹' D) x,
      ∃ w ∈ innerLimitingNormalCone D (F x),
        ‖w‖ ≤ κ * ‖u‖ + 3 ∧ (fderiv ℝ F x).adjoint w = u := by
  obtain ⟨δ₁, hδ₁, hF_ball⟩ := Metric.mem_nhds_iff.1 (hF.eventually (by decide))
  let R : ℝ := min δ₀ (δ₁ / 2)
  have hR : 0 < R := lt_min hδ₀ (half_pos hδ₁)
  have hR_δ₀ : R ≤ δ₀ := min_le_left _ _
  have hR_δ₁ : R < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  let K : Set H₁ := (F ⁻¹' D) ∩ Metric.closedBall xBar R
  have hF_contOn : ContinuousOn F (Metric.closedBall xBar R) := fun z hz ↦ by
    have hFz : ContDiffAt ℝ 1 F z :=
      hF_ball (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt hR_δ₁))
    exact hFz.continuousAt.continuousWithinAt
  have hK_cl : IsClosed K := by
    dsimp [K]
    rw [Set.inter_comm]
    exact hF_contOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hD
  have hxBar_K : xBar ∈ K := ⟨hxBar, Metric.mem_closedBall_self hR.le⟩
  refine ⟨R / 4, by positivity, fun x hx u hu ↦ ?_⟩
  have hx_pre : x ∈ F ⁻¹' D := hu.1
  have hx_norm : ‖x - xBar‖ < R / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx
  have hx_c1 : ContDiffAt ℝ 1 F x := hF_ball (Metric.mem_ball.2 (by
    rw [dist_eq_norm]; linarith))
  have hstep : ∀ k : ℕ, ∃ w : H₂, w ∈ innerLimitingNormalCone D (F x) ∧
      ‖w‖ ≤ κ * ‖u‖ + 3 ∧
      ‖(fderiv ℝ F x).adjoint w - u‖ ≤
        (‖fderiv ℝ F x‖ + 1) * (2 * ((1 : ℝ) / ((k : ℝ) + 1))) :=
    fun k ↦ by
      let ε : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
      have hε : 0 < ε := inv_nat_pos k
      have hε_le : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      obtain ⟨r, hr, hfre⟩ := (mem_innerFrechetNormalCone_iff_exists_pos.1 hu).2 ε hε
      let ρ : ℝ := min (R / 4) (r / 2)
      have hρ : 0 < ρ := lt_min (by positivity) (half_pos hr)
      have hpen : ∀ z ∈ Metric.ball x ρ, ∀ y ∈ D,
          ⟪u, z - x⟫_ℝ - 2 * ε * ‖z - x‖ ≤ (κ * ‖u‖ + 1) * ‖F z - y‖ := fun z hz y hy ↦ by
        have hzx : ‖z - x‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
        have hz_xBar : ‖z - xBar‖ < R / 2 := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub z x xBar
          have h2 : ρ ≤ R / 4 := min_le_left _ _
          linarith
        have hz_δ₀ : z ∈ Metric.closedBall xBar δ₀ :=
          Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)
        obtain ⟨z', hz'K, hz'_dist⟩ := hK_cl.exists_infDist_eq_dist ⟨xBar, hxBar_K⟩ z
        have hzz'_norm : ‖z - z'‖ = Metric.infDist z K := by rw [← dist_eq_norm, hz'_dist]
        have hxK : x ∈ K := ⟨hx_pre, Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)⟩
        have hzz'_le_zx : ‖z - z'‖ ≤ ‖z - x‖ := by
          rw [hzz'_norm, ← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem hxK
        have hzz'_inf : ‖z - z'‖ = Metric.infDist z (F ⁻¹' D) := by
          refine le_antisymm ?_ ?_
          · rw [Metric.le_infDist ⟨xBar, hxBar⟩]
            intro w hw
            by_cases hwR : w ∈ Metric.closedBall xBar R
            · rw [hzz'_norm]
              exact Metric.infDist_le_dist_of_mem ⟨hw, hwR⟩
            · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hwR
              have hzw : R / 2 < ‖z - w‖ := by
                have h1 := norm_sub_le_norm_sub_add_norm_sub w z xBar
                rw [norm_sub_rev w z] at h1
                linarith
              rw [dist_eq_norm]
              linarith [show ρ ≤ R / 4 from min_le_left _ _]
          · rw [hzz'_norm]
            exact (Metric.le_infDist ⟨xBar, hxBar_K⟩).2 fun w hw ↦
              Metric.infDist_le_dist_of_mem hw.1
        have hzz'_sub : ‖z - z'‖ ≤ κ * Metric.infDist (F z) D := by
          rw [hzz'_inf]
          exact hreg z hz_δ₀
        have hz'x_lt : ‖z' - x‖ < r := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub z' z x
          rw [norm_sub_rev z' z] at h1
          have h2 : ρ ≤ r / 2 := min_le_right _ _
          linarith
        have hfre_z' : ⟪u, z' - x⟫_ℝ ≤ ε * ‖z' - x‖ := hfre z' hz'K.1 hz'x_lt
        have hfre_z'' : ⟪u, z' - x⟫_ℝ ≤ 2 * ε * ‖z - x‖ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub z' z x
          rw [norm_sub_rev z' z] at h1
          nlinarith
        have hsplit : ⟪u, z - x⟫_ℝ = ⟪u, z' - x⟫_ℝ + ⟪u, z - z'⟫_ℝ := by
          rw [← inner_add_right]
          congr 1; abel
        have hcs : ⟪u, z - z'⟫_ℝ ≤ ‖u‖ * ‖z - z'‖ := real_inner_le_norm u (z - z')
        have hdist_y : Metric.infDist (F z) D ≤ ‖F z - y‖ := by
          rw [← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem hy
        have hmain : ⟪u, z - x⟫_ℝ ≤ 2 * ε * ‖z - x‖ + κ * ‖u‖ * ‖F z - y‖ := by
          have hmul1 : ‖u‖ * ‖z - z'‖ ≤ ‖u‖ * (κ * Metric.infDist (F z) D) :=
            mul_le_mul_of_nonneg_left hzz'_sub (norm_nonneg u)
          have hmul2 : κ * ‖u‖ * Metric.infDist (F z) D ≤ κ * ‖u‖ * ‖F z - y‖ :=
            mul_le_mul_of_nonneg_left hdist_y (mul_nonneg hκ.le (norm_nonneg u))
          linarith
        have hone : κ * ‖u‖ * ‖F z - y‖ ≤ (κ * ‖u‖ + 1) * ‖F z - y‖ := by
          nlinarith [norm_nonneg (F z - y)]
        linarith
      let E := WithLp 2 (H₁ × H₂)
      let q : E := WithLp.toLp 2 (x, F x)
      let c : ℝ := κ * ‖u‖ + 1
      have hc_pos : 0 < c := by positivity
      let S : Set E := WithLp.ofLp ⁻¹' (Set.univ ×ˢ D)
      let e : E ≃L[ℝ] (H₁ × H₂) := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
      let π₁ : E →L[ℝ] H₁ := (ContinuousLinearMap.fst ℝ H₁ H₂).comp (e : E →L[ℝ] H₁ × H₂)
      let π₂ : E →L[ℝ] H₂ := (ContinuousLinearMap.snd ℝ H₁ H₂).comp (e : E →L[ℝ] H₁ × H₂)
      let H_map : E → H₂ := fun p ↦ F (π₁ p) - π₂ p
      let ψ₁ : E → ℝ := fun p ↦ c * ‖H_map p‖
      let ψ₂ : E → ℝ := fun p ↦ 2 * ε * ‖p.fst - x‖
      let ψ₃ : E → ℝ := fun p ↦ -⟪u, p.fst - x⟫_ℝ
      have hqS : q ∈ S := ⟨trivial, hx_pre⟩
      have hS_cl : IsClosed S := (isClosed_univ.prod hD).preimage e.continuous
      have hS_lsc : IsLocallyLowerSemicontinuousAt (charIndicator S) q :=
        isLocallyLowerSemicontinuousAt_charIndicator hqS
          ⟨1, zero_lt_one, hS_cl.inter Metric.isClosed_closedBall⟩
      have hH_c1 : ContDiffAt ℝ 1 H_map q :=
        (hx_c1.comp q π₁.contDiff.contDiffAt).sub π₂.contDiff.contDiffAt
      have hH_fderiv : HasFDerivAt H_map ((fderiv ℝ F x).comp π₁ - π₂) q :=
        ((hx_c1.differentiableAt one_ne_zero).hasFDerivAt.comp q π₁.hasFDerivAt).sub
          π₂.hasFDerivAt
      have hψ₁_lip : IsLocallyLipschitzAt ψ₁ q := by
        obtain ⟨K₀, U₀, hU₀, hlip₀⟩ :=
          (hH_c1.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
        refine ⟨c * K₀, mul_nonneg hc_pos.le K₀.coe_nonneg, U₀, hU₀, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
        change |c * ‖H_map p₁‖ - c * ‖H_map p₂‖| ≤ c * (K₀ : ℝ) * ‖p₁ - p₂‖
        rw [← mul_sub, abs_mul, abs_of_pos hc_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans
          (by simpa [dist_eq_norm] using hlip₀.dist_le_mul p₁ hp₁ p₂ hp₂)) hc_pos.le
      have hψ₂_bd : ∀ p₁ p₂ : E, |ψ₂ p₁ - ψ₂ p₂| ≤ (2 * ε) * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
        have hsub : (p₁.fst - x) - (p₂.fst - x) = (p₁ - p₂).fst := by
          change (p₁.fst - x) - (p₂.fst - x) = p₁.fst - p₂.fst; abel
        rw [show 2 * ε * ‖p₁.fst - x‖ - 2 * ε * ‖p₂.fst - x‖ =
          2 * ε * (‖p₁.fst - x‖ - ‖p₂.fst - x‖) by ring, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le _ _).trans (hsub ▸ norm_fst_le_prodLp (p₁ - p₂))) (by positivity)
      have hψ₂_lip : IsLocallyLipschitzAt ψ₂ q :=
        ⟨2 * ε, by positivity, Set.univ, univ_mem, fun p₁ _ p₂ _ ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using hψ₂_bd p₁ p₂⟩
      have hψ₃_lip : IsLocallyLipschitzAt ψ₃ q :=
        ⟨‖u‖, norm_nonneg u, Set.univ, univ_mem, fun p₁ _ p₂ _ ↦ by
          change |ψ₃ p₁ - ψ₃ p₂| ≤ ‖u‖ * ‖p₁ - p₂‖
          have hsub : ψ₃ p₁ - ψ₃ p₂ = ⟪u, (p₂ - p₁).fst⟫_ℝ := by
            change -⟪u, p₁.fst - x⟫_ℝ - -⟪u, p₂.fst - x⟫_ℝ = ⟪u, p₂.fst - p₁.fst⟫_ℝ
            rw [neg_sub_neg, ← inner_sub_right, sub_sub_sub_cancel_right]
          rw [hsub]
          exact (abs_real_inner_le_norm u (p₂ - p₁).fst).trans
            (mul_le_mul_of_nonneg_left
              ((norm_fst_le_prodLp (p₂ - p₁)).trans_eq (norm_sub_rev p₂ p₁)) (norm_nonneg u))⟩
      have hloc_min :
          IsLocalMin (fun p : E ↦ charIndicator S p + ((ψ₁ p + ψ₂ p + ψ₃ p : ℝ) : EReal)) q := by
        rw [IsLocalMin, IsMinFilter]
        refine Filter.mem_of_superset (Metric.ball_mem_nhds q hρ) fun p hp ↦ ?_
        have hH_q : H_map q = 0 := sub_self (F x)
        have hq0 : ψ₁ q + ψ₂ q + ψ₃ q = 0 := by
          dsimp [ψ₁, ψ₂, ψ₃]
          rw [hH_q]
          simp [q]
        change charIndicator S q + ((ψ₁ q + ψ₂ q + ψ₃ q : ℝ) : EReal) ≤
          charIndicator S p + ((ψ₁ p + ψ₂ p + ψ₃ p : ℝ) : EReal)
        rw [charIndicator_of_mem hqS, hq0, EReal.coe_zero, zero_add]
        by_cases hpS : p ∈ S
        · rw [charIndicator_of_mem hpS, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          have hp_fst : p.fst ∈ Metric.ball x ρ := Metric.mem_ball.2 <| by
            rw [dist_eq_norm]
            exact (norm_fst_le_prodLp (p - q)).trans_lt
              (by simpa [dist_eq_norm, q] using Metric.mem_ball.1 hp)
          have hp_snd : p.snd ∈ D := hpS.2
          have h1 := hpen p.fst hp_fst p.snd hp_snd
          have hH_p : H_map p = F p.fst - p.snd := rfl
          dsimp [ψ₁, ψ₂, ψ₃, c]
          rw [hH_p]
          linarith
        · rw [charIndicator_of_notMem hpS, EReal.top_add_coe]
          exact le_top
      have h0_mem : (0 : E) ∈ innerLimitingSubdiff
          (fun p : E ↦ charIndicator S p + ((ψ₁ p + ψ₂ p + ψ₃ p : ℝ) : EReal)) q := by
        rw [mem_innerLimitingSubdiff_iff, map_zero]
        exact zero_mem_limitingSubdiff_of_isLocalMin
          (by rw [charIndicator_of_mem hqS]; simp) (by rw [charIndicator_of_mem hqS]; simp) hloc_min
      obtain ⟨ξ₁, hξ₁, ξ_phi, hξ_phi, hsum0⟩ :=
        innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hS_lsc
          ((hψ₁_lip.add hψ₂_lip).add hψ₃_lip) h0_mem
      have hξ₁_norm : ξ₁ ∈ innerLimitingNormalCone S q := by
        rwa [mem_innerLimitingNormalCone_iff,
          ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hqS]
      have hξ₁_prod := mem_innerLimitingNormalCone_prodLp_iff.1 hξ₁_norm
      have hξ₁_fst : ξ₁.fst = 0 := by
        have h1 := hξ₁_prod.1
        rw [innerLimitingNormalCone_univ, mem_singleton_iff] at h1
        exact h1
      have hξ₁_snd : ξ₁.snd ∈ innerLimitingNormalCone D (F x) := hξ₁_prod.2
      obtain ⟨ζ₁₂, hζ₁₂, ζ₃, hζ₃, hξ_phi_eq⟩ :=
        innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt (hψ₁_lip.add hψ₂_lip) hψ₃_lip hξ_phi
      obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hζ₁₂_eq⟩ :=
        innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt hψ₁_lip hψ₂_lip hζ₁₂
      have hζ₃_eq : ζ₃ = WithLp.toLp 2 (-u, (0 : H₂)) := by
        let ℓ : E →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (-u, (0 : H₂)))
        have hψ₃_eq : ψ₃ = fun p ↦ ℓ p - ℓ q := funext fun p ↦ by
          change -⟪u, p.fst - x⟫_ℝ =
            ⟪WithLp.toLp 2 (-u, (0 : H₂)), p⟫_ℝ - ⟪WithLp.toLp 2 (-u, (0 : H₂)), q⟫_ℝ
          rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
            WithLp.ofLp_toLp, inner_zero_left, inner_zero_left, add_zero, add_zero,
            inner_sub_right, inner_neg_left, inner_neg_left, neg_sub, sub_neg_eq_add, add_comm]
          rfl
        have hψ₃_c1 : ContDiffAt ℝ 1 ψ₃ q :=
          hψ₃_eq ▸ (ℓ.contDiff.sub contDiff_const).contDiffAt
        have hψ₃_fd : HasFDerivAt ψ₃ ℓ q := hψ₃_eq ▸ ℓ.hasFDerivAt.sub_const (ℓ q)
        rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_coe_eq_singleton_of_contDiffAt hψ₃_c1,
          mem_singleton_iff, hψ₃_fd.fderiv] at hζ₃
        exact ext_inner_right ℝ fun h ↦ DFunLike.congr_fun hζ₃ h
      have hζ₂_norm : ‖ζ₂‖ ≤ 2 * ε :=
        norm_le_of_mem_innerLimitingSubdiff_lipschitz (by positivity) hψ₂_bd hζ₂
      have hζ₁_scaled : ζ₁ ∈ c • innerLimitingSubdiff (fun p ↦ (‖H_map p‖ : EReal)) q := by
        have hsm := innerLimitingSubdiff_smul_of_pos hc_pos (f := fun p ↦ (‖H_map p‖ : EReal))
          (xBar := q)
        exact hsm ▸ (by simpa [ψ₁] using hζ₁)
      obtain ⟨ζ₁₀, hζ₁₀, rfl⟩ := Set.mem_smul_set.1 hζ₁_scaled
      obtain ⟨μ, hμ_norm, hμ_eq⟩ := innerLimitingSubdiff_norm_comp_subset hH_c1 hζ₁₀
      have hadj_H : (fderiv ℝ H_map q).adjoint μ =
          WithLp.toLp 2 ((fderiv ℝ F x).adjoint μ, -μ) := by
        rw [hH_fderiv.fderiv]
        refine ext_inner_right ℝ fun h ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, sub_apply, ContinuousLinearMap.comp_apply,
          inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply,
          WithLp.ofLp_toLp, inner_neg_left]
        rfl
      have hζ₁_eq : c • ζ₁₀ = WithLp.toLp 2 ((fderiv ℝ F x).adjoint (c • μ), -(c • μ)) := by
        rw [← hμ_eq, hadj_H]
        exact (WithLp.ofLp_injective (p := 2)) (by
          rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.smul_mk, map_smul,
            smul_neg])
      have htot : ξ₁ + (c • ζ₁₀ + ζ₂ + ζ₃) = 0 := by
        change c • ζ₁₀ + ζ₂ = ζ₁₂ at hζ₁₂_eq
        change ζ₁₂ + ζ₃ = ξ_phi at hξ_phi_eq
        change ξ₁ + ξ_phi = 0 at hsum0
        rw [hζ₁₂_eq, hξ_phi_eq, hsum0]
      have htot_of : (ξ₁ + (c • ζ₁₀ + ζ₂ + ζ₃)).ofLp = 0 := congrArg WithLp.ofLp htot
      rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_add, hζ₁_eq, hζ₃_eq,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp] at htot_of
      have hfst0 : ξ₁.fst + ((fderiv ℝ F x).adjoint (c • μ) + ζ₂.fst + -u) = 0 :=
        congrArg Prod.fst htot_of
      have hsnd0 : ξ₁.snd + (-(c • μ) + ζ₂.snd + 0) = 0 := congrArg Prod.snd htot_of
      rw [hξ₁_fst, zero_add] at hfst0
      rw [add_zero] at hsnd0
      have hμ_w : c • μ = ξ₁.snd + ζ₂.snd := by
        rw [← sub_eq_zero,
          show c • μ - (ξ₁.snd + ζ₂.snd) = -(ξ₁.snd + (-(c • μ) + ζ₂.snd)) by abel,
          hsnd0, neg_zero]
      have hcm_norm : ‖c • μ‖ ≤ c := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        exact mul_le_of_le_one_right hc_pos.le hμ_norm
      refine ⟨ξ₁.snd, hξ₁_snd, ?_, ?_⟩
      · calc ‖ξ₁.snd‖ = ‖c • μ - ζ₂.snd‖ := by rw [hμ_w, add_sub_cancel_right]
          _ ≤ ‖c • μ‖ + ‖ζ₂.snd‖ := norm_sub_le _ _
          _ ≤ c + 2 * ε := add_le_add hcm_norm ((norm_snd_le_prodLp ζ₂).trans hζ₂_norm)
          _ ≤ κ * ‖u‖ + 3 := by dsimp [c]; linarith
      · have hu_eq : u = (fderiv ℝ F x).adjoint (c • μ) + ζ₂.fst := by
          rw [← sub_eq_zero,
            show u - ((fderiv ℝ F x).adjoint (c • μ) + ζ₂.fst) =
              -((fderiv ℝ F x).adjoint (c • μ) + ζ₂.fst + -u) by abel,
            hfst0, neg_zero]
        rw [hu_eq, hμ_w, map_add,
          show (fderiv ℝ F x).adjoint ξ₁.snd -
            ((fderiv ℝ F x).adjoint ξ₁.snd + (fderiv ℝ F x).adjoint ζ₂.snd + ζ₂.fst) =
            -((fderiv ℝ F x).adjoint ζ₂.snd + ζ₂.fst) by abel, norm_neg]
        calc ‖(fderiv ℝ F x).adjoint ζ₂.snd + ζ₂.fst‖
            ≤ ‖(fderiv ℝ F x).adjoint ζ₂.snd‖ + ‖ζ₂.fst‖ := norm_add_le _ _
          _ ≤ ‖(fderiv ℝ F x).adjoint‖ * ‖ζ₂.snd‖ + ‖ζ₂.fst‖ :=
              add_le_add ((fderiv ℝ F x).adjoint.le_opNorm ζ₂.snd) le_rfl
          _ ≤ ‖fderiv ℝ F x‖ * (2 * ε) + 2 * ε := by
              rw [LinearIsometryEquiv.norm_map]
              exact add_le_add (mul_le_mul_of_nonneg_left ((norm_snd_le_prodLp ζ₂).trans hζ₂_norm)
                (norm_nonneg _)) ((norm_fst_le_prodLp ζ₂).trans hζ₂_norm)
          _ = (‖fderiv ℝ F x‖ + 1) * (2 * ε) := by ring
  choose wn hwn_mem hwn_bd hwn_err using hstep
  obtain ⟨w, hw_mem, φ, hφ, hw_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (κ * ‖u‖ + 3)).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hwn_bd k)
  have hadj_lim : Tendsto (fun j ↦ (fderiv ℝ F x).adjoint (wn (φ j))) atTop
      (𝓝 ((fderiv ℝ F x).adjoint w)) :=
    ((fderiv ℝ F x).adjoint.continuous.tendsto w).comp hw_lim
  have herr_lim : Tendsto (fun j ↦ (fderiv ℝ F x).adjoint (wn (φ j))) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hwn_err (φ j)) ?_
    have h1 : Tendsto (fun k : ℕ ↦ (‖fderiv ℝ F x‖ + 1) * (2 * ((1 : ℝ) / ((k : ℝ) + 1))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_inv_nat.const_mul 2).const_mul (‖fderiv ℝ F x‖ + 1)
    exact h1.comp hφ.tendsto_atTop
  refine ⟨w, (isClosed_innerLimitingNormalCone D (F x)).mem_of_tendsto hw_lim
      (Eventually.of_forall fun j ↦ hwn_mem (φ j)),
    by simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem,
    tendsto_nhds_unique hadj_lim herr_lim⟩

/-- **Ioffe–Outrata limiting normal-cone chain rule under metric subregularity**: on
finite-dimensional real inner product spaces `H₁`, `H₂`, if `F : H₁ → H₂` satisfies
`ContDiffAt ℝ 1 F xBar`, `D : Set H₂` is closed, `F xBar ∈ D`, and `x ↦ (fun d ↦ F x - d) '' D`
is metrically subregular at `xBar` for `0`, then `innerLimitingNormalCone (F ⁻¹' D) xBar` is
contained in `(fderiv ℝ F xBar).adjoint '' innerLimitingNormalCone D (F xBar)`. -/
theorem innerLimitingNormalCone_preimage_subset_of_isMetricallySubregularAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂}
    (hF : ContDiffAt ℝ 1 F xBar) (hD : IsClosed D) (hxBar : F xBar ∈ D)
    (hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) xBar 0) :
    innerLimitingNormalCone (F ⁻¹' D) xBar ⊆
      (fderiv ℝ F xBar).adjoint '' innerLimitingNormalCone D (F xBar) := by
  obtain ⟨_, κ, hκ, δ₀, hδ₀, hreg⟩ := isMetricallySubregularAt_iff_exists_pos_closedBall.1 hsub
  have hreg' : ∀ z ∈ Metric.closedBall xBar δ₀,
      Metric.infDist z (F ⁻¹' D) ≤ κ * Metric.infDist (F z) D := fun z hz ↦ by
    have hne : ((fun d ↦ F z - d) '' D).Nonempty := ⟨F z - F xBar, F xBar, hxBar, rfl⟩
    have h1 := hreg z hz hne
    rwa [preimage_sub_image_zero, infDist_sub_image_eq F ⟨F xBar, hxBar⟩] at h1
  obtain ⟨r₀, hr₀, hlocal⟩ :=
    exists_norm_le_adjoint_eq_of_mem_innerFrechetNormalCone_preimage hF hD hxBar hκ hδ₀ hreg'
  intro v hv
  rcases mem_innerLimitingNormalCone_iff_exists_seq.1 hv with ⟨x, u, _, hx_lim, hu_lim, hu_fre⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_lim.eventually (Metric.ball_mem_nhds xBar hr₀))
  choose w hw_mem hw_bd hw_eq using fun k : ℕ ↦
    hlocal (x (k + N)) (hN (k + N) (Nat.le_add_left N k)) (u (k + N)) (hu_fre (k + N))
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto u hu_lim).exists_norm_le
  have hw_unif : ∀ k : ℕ, ‖w k‖ ≤ κ * M + 3 := fun k ↦
    (hw_bd k).trans (by nlinarith [hM (u (k + N)) (Set.mem_range_self _)])
  obtain ⟨wBar, _, φ, hφ, hwBar_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (κ * M + 3)).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hw_unif k)
  have hFx_lim : Tendsto (fun j ↦ F (x (φ j + N))) atTop (𝓝 (F xBar)) :=
    hF.continuousAt.tendsto.comp ((hx_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)
  have hwBar_mem : wBar ∈ innerLimitingNormalCone D (F xBar) :=
    mem_innerLimitingNormalCone_of_tendsto (fun j ↦ hw_mem (φ j)) hFx_lim hwBar_lim
  have hfderiv_lim : Tendsto (fun j ↦ fderiv ℝ F (x (φ j + N))) atTop (𝓝 (fderiv ℝ F xBar)) :=
    (hF.continuousAt_fderiv one_ne_zero).tendsto.comp
      ((hx_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)
  have hadj_lim := tendsto_adjoint_apply hfderiv_lim hwBar_lim
  have hadj_lim' :
      Tendsto (fun j ↦ u (φ j + N)) atTop (𝓝 ((fderiv ℝ F xBar).adjoint wBar)) := by
    simpa only [Function.comp_apply, hw_eq] using hadj_lim
  have hu_sub : Tendsto (fun j ↦ u (φ j + N)) atTop (𝓝 v) :=
    (hu_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  exact ⟨wBar, hwBar_mem, tendsto_nhds_unique hadj_lim' hu_sub⟩

/-- **Dual Ioffe–Outrata limiting normal-cone chain rule under metric subregularity**: on
finite-dimensional real inner product spaces `H₁`, `H₂`, if `F : H₁ → H₂` satisfies
`ContDiffAt ℝ 1 F xBar`, `D : Set H₂` is closed, `F xBar ∈ D`, and `x ↦ (fun d ↦ F x - d) '' D`
is metrically subregular at `xBar` for `0`, then `limitingNormalCone (F ⁻¹' D) xBar` is
contained in `ContinuousLinearMap.precomp ℝ (fderiv ℝ F xBar) '' limitingNormalCone D (F xBar)`.
-/
theorem limitingNormalCone_preimage_subset_of_isMetricallySubregularAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂}
    (hF : ContDiffAt ℝ 1 F xBar) (hD : IsClosed D) (hxBar : F xBar ∈ D)
    (hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) xBar 0) :
    limitingNormalCone (F ⁻¹' D) xBar ⊆
      ContinuousLinearMap.precomp ℝ (fderiv ℝ F xBar) '' limitingNormalCone D (F xBar) := by
  intro ξ hξ
  let v : H₁ := (InnerProductSpace.toDual ℝ H₁).symm ξ
  have hv_mem : v ∈ innerLimitingNormalCone (F ⁻¹' D) xBar := by
    rw [mem_innerLimitingNormalCone_iff, innerSL_toDual_symm]
    exact hξ
  obtain ⟨w, hw, hw_eq⟩ :=
    innerLimitingNormalCone_preimage_subset_of_isMetricallySubregularAt hF hD hxBar hsub hv_mem
  refine ⟨innerSL ℝ w, mem_innerLimitingNormalCone_iff.1 hw, ContinuousLinearMap.ext fun u ↦ ?_⟩
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_left, hw_eq, ← innerSL_apply_apply, innerSL_toDual_symm]

/-- **Exact limiting normal-cone preimage chain rule for convex targets under metric
subregularity**: when `D : Set H₂` is additionally convex, `innerLimitingNormalCone (F ⁻¹' D) xBar`
equals `(fderiv ℝ F xBar).adjoint '' innerLimitingNormalCone D (F xBar)`. -/
theorem innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂}
    (hF : ContDiffAt ℝ 1 F xBar) (hD : IsClosed D) (hD_conv : Convex ℝ D) (hxBar : F xBar ∈ D)
    (hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) xBar 0) :
    innerLimitingNormalCone (F ⁻¹' D) xBar =
      (fderiv ℝ F xBar).adjoint '' innerLimitingNormalCone D (F xBar) := by
  refine Subset.antisymm
    (innerLimitingNormalCone_preimage_subset_of_isMetricallySubregularAt hF hD hxBar hsub) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hD_conv hxBar,
    ← mem_innerFrechetNormalCone_iff] at hw
  exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
    (adjoint_fderiv_mem_innerFrechetNormalCone_preimage
      (hF.differentiableAt one_ne_zero) hxBar hw)

/-- **Exact Fréchet normal-cone preimage chain rule for convex targets under metric
subregularity**: when `D : Set H₂` is closed and convex, `innerFrechetNormalCone (F ⁻¹' D) xBar`
equals `(fderiv ℝ F xBar).adjoint '' innerFrechetNormalCone D (F xBar)`. -/
theorem innerFrechetNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂}
    (hF : ContDiffAt ℝ 1 F xBar) (hD : IsClosed D) (hD_conv : Convex ℝ D) (hxBar : F xBar ∈ D)
    (hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) xBar 0) :
    innerFrechetNormalCone (F ⁻¹' D) xBar =
      (fderiv ℝ F xBar).adjoint '' innerFrechetNormalCone D (F xBar) := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    have hv_lim := innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hv
    rw [innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
      hF hD hD_conv hxBar hsub] at hv_lim
    rcases hv_lim with ⟨w, hw, rfl⟩
    rw [mem_innerLimitingNormalCone_iff,
      limitingNormalCone_eq_frechetNormalCone_of_convex hD_conv hxBar,
      ← mem_innerFrechetNormalCone_iff] at hw
    exact ⟨w, hw, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact adjoint_fderiv_mem_innerFrechetNormalCone_preimage (hF.differentiableAt one_ne_zero)
      hxBar hw

/-- **Normal regularity of preimages of closed convex sets under metric subregularity**: if `F` is
$C^1$ at `xBar`, `D` is closed and convex with `F xBar ∈ D`, and `x ↦ (fun d ↦ F x - d) '' D` is
metrically subregular at `xBar` for `0`, then `F ⁻¹' D` is normally regular at `xBar`. -/
theorem isNormallyRegularAt_preimage_of_convex_isMetricallySubregularAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {D : Set H₂}
    (hF : ContDiffAt ℝ 1 F xBar) (hD : IsClosed D) (hD_conv : Convex ℝ D) (hxBar : F xBar ∈ D)
    (hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) xBar 0) :
    IsNormallyRegularAt (F ⁻¹' D) xBar := by
  refine ⟨hxBar, Subset.antisymm ?_ (frechetNormalCone_subset_limitingNormalCone _ _)⟩
  intro ξ hξ
  let v : H₁ := (InnerProductSpace.toDual ℝ H₁).symm ξ
  have hv_lim : v ∈ innerLimitingNormalCone (F ⁻¹' D) xBar := by
    rw [mem_innerLimitingNormalCone_iff, innerSL_toDual_symm]
    exact hξ
  rw [innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
    hF hD hD_conv hxBar hsub] at hv_lim
  rcases hv_lim with ⟨w, hw, hw_eq⟩
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hD_conv hxBar,
    ← mem_innerFrechetNormalCone_iff] at hw
  have hv_fre := adjoint_fderiv_mem_innerFrechetNormalCone_preimage
    (hF.differentiableAt one_ne_zero) hxBar hw
  rw [hw_eq, mem_innerFrechetNormalCone_iff, innerSL_toDual_symm] at hv_fre
  exact hv_fre

end IoffeOutrataChainRule

/-! ### Part 4: Hoffman Polyhedral Metric Subregularity and Non-Positive Orthant Normal Cones -/

section HoffmanPolyhedralSubregularity

/-- **Limiting normal cone of the non-positive orthant** in `EuclideanSpace ℝ ι`: at any
`w` with `∀ i, w i ≤ 0`, `μ ∈ innerLimitingNormalCone {z : EuclideanSpace ℝ ι | ∀ i, z i ≤ 0} w`
if and only if `∀ i, 0 ≤ μ i ∧ (w i < 0 → μ i = 0)`. -/
theorem mem_innerLimitingNormalCone_nonposOrthant_iff {ι : Type*} [Fintype ι]
    {w μ : EuclideanSpace ℝ ι} (hw : ∀ i, w i ≤ 0) :
    μ ∈ innerLimitingNormalCone {z : EuclideanSpace ℝ ι | ∀ i, z i ≤ 0} w ↔
      ∀ i, 0 ≤ μ i ∧ (w i < 0 → μ i = 0) := by
  have hset : {z : EuclideanSpace ℝ ι | ∀ i, z i ≤ 0} =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : ι ↦ Set.Iic (0 : ℝ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  rw [hset, mem_innerLimitingNormalCone_piLp_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mem_innerLimitingNormalCone_Iic_iff]
  exact and_iff_right (hw i)

/-- **Hoffman polyhedral metric subregularity for affine orthant constraints**: for any continuous
affine map `F : H₁ →ᴬ[ℝ] EuclideanSpace ℝ ι` (`[Fintype ι]`) and any `xBar : H₁` with
`∀ i, F xBar i ≤ 0`, the set-valued map
`x ↦ (fun d ↦ F x - d) '' {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0}` is metrically subregular at
`xBar` for `0`. -/
theorem isMetricallySubregularAt_affine_sub_nonposOrthant
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    {ι : Type*} [Fintype ι] (F : H₁ →ᴬ[ℝ] EuclideanSpace ℝ ι) {xBar : H₁}
    (hxBar : ∀ i, F xBar i ≤ 0) :
    IsMetricallySubregularAt
      (fun x ↦ (fun d ↦ F x - d) '' {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0}) xBar 0 := by
  classical
  let e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let a : ι → H₁ := fun i ↦ F.contLinear.adjoint (e i)
  let b : ι → ℝ := fun i ↦ -(F 0 i)
  have hinner_eq : ∀ (x : H₁) (i : ι), ⟪a i, x⟫_ℝ - b i = F x i := fun x i ↦ by
    have hdecomp : F x = F.contLinear x + F 0 := congrFun F.decomp x
    have he_inner : ∀ y : EuclideanSpace ℝ ι, ⟪e i, y⟫_ℝ = y i := fun y ↦ by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [ContinuousLinearMap.adjoint_inner_left, he_inner, hdecomp, PiLp.add_apply]
    dsimp [b]
    ring
  have hne : ({x : H₁ | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}).Nonempty :=
    ⟨xBar, fun i ↦ sub_nonpos.1 ((hinner_eq xBar i).symm ▸ hxBar i)⟩
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound a b hne
  let D : Set (EuclideanSpace ℝ ι) := {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0}
  let Φ : H₁ → Set (EuclideanSpace ℝ ι) := fun x ↦ (fun d ↦ F x - d) '' D
  refine ⟨c, ⟨F xBar, hxBar, sub_self (F xBar)⟩, hc_pos.le, Set.univ, univ_mem, fun x _ _ ↦ ?_⟩
  change Metric.infDist x (SetValuedMap.inv Φ 0) ≤ c * Metric.infDist 0 (Φ x)
  let p := GameTheory.hilbertProjection {z : H₁ | ∀ i, ⟪a i, z⟫_ℝ ≤ b i} hne
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex x
  have hp_inv : p ∈ SetValuedMap.inv Φ 0 := ⟨F p, fun i ↦ by
    rw [← hinner_eq p i]
    exact sub_nonpos.2 (GameTheory.hilbertProjection_mem _ hne _ _ x i), sub_self (F p)⟩
  have hinf_rhs : Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫_ℝ - b i)) ^ 2) ≤ Metric.infDist 0 (Φ x) := by
    have hΦ_ne : (Φ x).Nonempty := ⟨F x - 0, ⟨0, fun _ ↦ le_rfl, rfl⟩⟩
    rw [Metric.le_infDist hΦ_ne]
    rintro _ ⟨d, hd, rfl⟩
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hinner_eq x i, PiLp.sub_apply, Real.norm_eq_abs]
    have hi_le : max 0 (F x i) ≤ |F x i - d i| := by
      rcases le_total (F x i) 0 with hle | hge
      · rw [max_eq_left hle]; exact abs_nonneg _
      · rw [max_eq_right hge]
        exact (by linarith [hd i] : F x i ≤ F x i - d i).trans (le_abs_self _)
    exact pow_le_pow_left₀ (le_max_left 0 _) hi_le 2
  calc Metric.infDist x (SetValuedMap.inv Φ 0)
      ≤ ‖x - p‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp_inv
    _ ≤ c * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫_ℝ - b i)) ^ 2) := hc x
    _ ≤ c * Metric.infDist 0 (Φ x) := mul_le_mul_of_nonneg_left hinf_rhs hc_pos.le

/-- **Adjoint normal-cone characterization for affine non-positive orthant systems**: if
`F : H₁ →ᴬ[ℝ] EuclideanSpace ℝ ι` (`[Fintype ι]`) and `∀ i, F xBar i ≤ 0`, then
`v ∈ innerLimitingNormalCone {x : H₁ | ∀ i, F x i ≤ 0} xBar` if and only if there exists
`μ : EuclideanSpace ℝ ι` with `∀ i, 0 ≤ μ i ∧ (F xBar i < 0 → μ i = 0)` and
`F.contLinear.adjoint μ = v`. -/
theorem mem_innerLimitingNormalCone_affine_nonposOrthant_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    {ι : Type*} [Fintype ι] (F : H₁ →ᴬ[ℝ] EuclideanSpace ℝ ι) {xBar v : H₁}
    (hxBar : ∀ i, F xBar i ≤ 0) :
    v ∈ innerLimitingNormalCone {x : H₁ | ∀ i, F x i ≤ 0} xBar ↔
      ∃ μ : EuclideanSpace ℝ ι,
        (∀ i, 0 ≤ μ i ∧ (F xBar i < 0 → μ i = 0)) ∧ F.contLinear.adjoint μ = v := by
  let D : Set (EuclideanSpace ℝ ι) := {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0}
  have hpre : {x : H₁ | ∀ i, F x i ≤ 0} = F ⁻¹' D := rfl
  have hdecomp : (fun x : H₁ ↦ F.contLinear x + F 0) = F :=
    funext fun x ↦ (congrFun F.decomp x).symm
  have hF_c1 : ContDiffAt ℝ 1 F xBar :=
    hdecomp ▸ (F.contLinear.contDiff.contDiffAt.add contDiffAt_const)
  have hsub := isMetricallySubregularAt_affine_sub_nonposOrthant F hxBar
  rw [hpre, innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt hF_c1
    (isClosed_nonposOrthant ι) (convex_nonposOrthant ι) hxBar hsub, F.hasFDerivAt.fderiv]
  simp only [Set.mem_image]
  exact exists_congr fun μ ↦ and_congr_left' (mem_innerLimitingNormalCone_nonposOrthant_iff hxBar)

/-- Unguarded equivalence for `innerLimitingNormalCone {x : H₁ | ∀ i, F x i ≤ 0} xBar`,
including feasibility `∀ i, F xBar i ≤ 0` in the right-hand side. -/
theorem mem_innerLimitingNormalCone_affine_nonposOrthant_iff'
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    {ι : Type*} [Fintype ι] (F : H₁ →ᴬ[ℝ] EuclideanSpace ℝ ι) {xBar v : H₁} :
    v ∈ innerLimitingNormalCone {x : H₁ | ∀ i, F x i ≤ 0} xBar ↔
      (∀ i, F xBar i ≤ 0) ∧ ∃ μ : EuclideanSpace ℝ ι,
        (∀ i, 0 ≤ μ i ∧ (F xBar i < 0 → μ i = 0)) ∧ F.contLinear.adjoint μ = v := by
  have hP_cl : IsClosed {x : H₁ | ∀ i, F x i ≤ 0} := by
    rw [show {x : H₁ | ∀ i, F x i ≤ 0} = ⋂ i : ι, {x : H₁ | F x i ≤ 0} by ext x; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp F.continuous) continuous_const
  constructor
  · intro hv
    have hxBar : ∀ i, F xBar i ≤ 0 := mem_of_isClosed_of_mem_innerLimitingNormalCone hP_cl hv
    exact ⟨hxBar, (mem_innerLimitingNormalCone_affine_nonposOrthant_iff F hxBar).1 hv⟩
  · rintro ⟨hxBar, hμ⟩
    exact (mem_innerLimitingNormalCone_affine_nonposOrthant_iff F hxBar).2 hμ

end HoffmanPolyhedralSubregularity

/-! ### Part 5: Non-Vacuity and $C^1$-Regularity Sharpness Witnesses -/

section SubregularityWitnesses

private noncomputable def oscFun (z : ℝ) : ℝ :=
  if z = 0 then 0 else z ^ 2 * Real.sin (1 / z)

private lemma oscFun_zero : oscFun 0 = 0 := by
  dsimp [oscFun]; split_ifs with h; exacts [rfl, absurd rfl h]

private lemma oscFun_of_ne {z : ℝ} (hz : z ≠ 0) : oscFun z = z ^ 2 * Real.sin (1 / z) := by
  dsimp [oscFun]; split_ifs with h; exacts [absurd h hz, rfl]

private lemma abs_oscFun_le (z : ℝ) : |oscFun z| ≤ z ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp [oscFun_zero]
  · rw [oscFun_of_ne hz, abs_mul, abs_sq]
    exact mul_le_of_le_one_right (sq_nonneg z) (Real.abs_sin_le_one _)

private lemma hasDerivAt_oscFun_zero : HasDerivAt oscFun 0 0 := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with z hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  rw [oscFun_zero, sub_zero, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |oscFun z| ≤ z ^ 2 := abs_oscFun_le z
    _ = |z| ^ 2 := (sq_abs z).symm
    _ = |z| * |z| := sq |z|
    _ ≤ c * |z| := mul_le_mul_of_nonneg_right hz.le (abs_nonneg z)

private lemma differentiable_oscFun : Differentiable ℝ oscFun := fun z ↦ by
  by_cases hz : z = 0
  · subst hz; exact hasDerivAt_oscFun_zero.differentiableAt
  · have hd : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2 * Real.sin (1 / t)) z :=
      (differentiableAt_id.pow 2).mul
        ((differentiableAt_const (1 : ℝ)).div differentiableAt_id hz).sin
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hz) fun t ht ↦ oscFun_of_ne ht)

private lemma infDist_oscFun_nonpos_le (z : ℝ) (hz : |z| ≤ 1 / Real.pi) :
    Metric.infDist z {t : ℝ | oscFun t ≤ 0} ≤ Real.pi * max 0 (oscFun z) := by
  let S : Set ℝ := {t : ℝ | oscFun t ≤ 0}
  by_cases hle : oscFun z ≤ 0
  · rw [Metric.infDist_zero_of_mem hle, max_eq_left hle, mul_zero]
  · push Not at hle
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0, oscFun_zero] at hle
    have hsin_pos : 0 < Real.sin (1 / z) := by
      have h1 : 0 < z ^ 2 * Real.sin (1 / z) := by rwa [← oscFun_of_ne hz_ne]
      exact (mul_pos_iff_of_pos_left (sq_pos_iff.2 hz_ne)).1 h1
    let u : ℝ := 1 / z
    have hu_ne : u ≠ 0 := one_div_ne_zero hz_ne
    have hu_ge : Real.pi ≤ |u| := by
      dsimp [u]
      rw [one_div, abs_inv]
      exact (le_inv_comm₀ Real.pi_pos (abs_pos.2 hz_ne)).2 (by simpa [one_div] using hz)
    let k : ℤ := round (u / Real.pi)
    have ht_bd : |u - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (abs_sub_round (u / Real.pi)) Real.pi_pos.le
      nth_rw 1 [← abs_of_pos Real.pi_pos] at h1
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ Real.pi_ne_zero, mul_comm Real.pi (k : ℝ)] at h1
      linarith
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      rw [hk0, Int.cast_zero, zero_mul, sub_zero] at ht_bd
      linarith [Real.pi_pos]
    have hk_ge : |u| / 2 ≤ |(k : ℝ) * Real.pi| := by
      have htri := abs_sub_abs_le_abs_sub u (u - (k : ℝ) * Real.pi)
      simp only [sub_sub_cancel] at htri
      linarith
    let zk : ℝ := 1 / ((k : ℝ) * Real.pi)
    have hzk_ne : zk ≠ 0 := one_div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hk_ne) Real.pi_ne_zero)
    have hzk_mem : zk ∈ S := by
      change oscFun zk ≤ 0
      rw [oscFun_of_ne hzk_ne, one_div_one_div, Real.sin_int_mul_pi, mul_zero]
    have hjordan : |u - (k : ℝ) * Real.pi| ≤ (Real.pi / 2) * |Real.sin u| := by
      have h1 := Real.mul_abs_le_abs_sin ht_bd
      rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      have heq : (Real.pi / 2) * (2 / Real.pi * |u - (k : ℝ) * Real.pi|) =
          |u - (k : ℝ) * Real.pi| := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hdiff_le : |z - zk| ≤ Real.pi * oscFun z := by
      have hden_pos : 0 < |u| * (|u| / 2) := mul_pos (abs_pos.2 hu_ne) (by positivity)
      have h1 : z - zk = ((k : ℝ) * Real.pi - u) / (u * ((k : ℝ) * Real.pi)) := by
        dsimp [u, zk]; field_simp [hz_ne, Int.cast_ne_zero.2 hk_ne, Real.pi_ne_zero]
      rw [h1, abs_div, abs_mul, abs_sub_comm]
      calc |u - (k : ℝ) * Real.pi| / (|u| * |(k : ℝ) * Real.pi|)
          ≤ |u - (k : ℝ) * Real.pi| / (|u| * (|u| / 2)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hden_pos
              (mul_le_mul_of_nonneg_left hk_ge (abs_nonneg u))
        _ ≤ ((Real.pi / 2) * |Real.sin u|) / (|u| * (|u| / 2)) :=
            div_le_div_of_nonneg_right hjordan hden_pos.le
        _ = Real.pi * oscFun z := by
            rw [oscFun_of_ne hz_ne, abs_of_pos hsin_pos]
            dsimp [u]
            rw [abs_div, abs_one, ← sq_abs z]
            field_simp [abs_ne_zero.2 hz_ne]
    rw [max_eq_right hle.le]
    exact (Metric.infDist_le_dist_of_mem hzk_mem).trans (by rwa [Real.dist_eq])

private lemma one_mem_innerLimitingNormalCone_oscFun_nonpos :
    (1 : ℝ) ∈ innerLimitingNormalCone {t : ℝ | oscFun t ≤ 0} 0 := by
  let S : Set ℝ := {t : ℝ | oscFun t ≤ 0}
  rw [mem_innerLimitingNormalCone_iff_exists_seq]
  let b : ℕ → ℝ := fun n ↦ 1 / ((2 * ((n : ℝ) + 1) + 1) * Real.pi)
  have hb_lim : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_atTop_add_const_right atTop 1 (Filter.Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).atTop_mul_const Real.pi_pos)
  have hb_mem : ∀ n, b n ∈ S := fun n ↦ by
    have hbn_ne : b n ≠ 0 := by positivity
    change oscFun (b n) ≤ 0
    rw [oscFun_of_ne hbn_ne, one_div_one_div, add_mul,
      show 2 * ((n : ℝ) + 1) * Real.pi + 1 * Real.pi =
        Real.pi + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi, mul_zero]
  refine ⟨b, fun _ ↦ (1 : ℝ), hb_mem, hb_lim, tendsto_const_nhds, fun n ↦ ?_⟩
  · let a : ℝ := 1 / ((2 * ((n : ℝ) + 1) + 2) * Real.pi)
    let c : ℝ := 1 / ((2 * ((n : ℝ) + 1)) * Real.pi)
    have ha_pos : 0 < a := by positivity
    have hab : a < b n := one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos)
    have hbc : b n < c := one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos)
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hb_mem n, fun ε hε ↦ ⟨min (b n - a) (c - b n), lt_min (sub_pos.2 hab) (sub_pos.2 hbc),
        fun y hy hy_norm ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, abs_lt] at hy_norm
    have hy_gt_a : a < y := by linarith [min_le_left (b n - a) (c - b n)]
    have hy_lt_c : y < c := by linarith [min_le_right (b n - a) (c - b n)]
    have hy_le_b : y ≤ b n := by
      by_contra hgt
      push Not at hgt
      have hy_pos : 0 < y := ha_pos.trans (hab.trans hgt)
      have h1 : (2 * ((n : ℝ) + 1)) * Real.pi < 1 / y := by
        have hlt := one_div_lt_one_div_of_lt hy_pos hy_lt_c
        rwa [one_div_one_div] at hlt
      have h2 : 1 / y < (2 * ((n : ℝ) + 1) + 1) * Real.pi := by
        have hlt := one_div_lt_one_div_of_lt (by positivity : 0 < b n) hgt
        dsimp [b] at hlt
        rwa [one_div_one_div] at hlt
      let θ : ℝ := 1 / y - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
      have hθ_pos : 0 < θ := by dsimp [θ]; push_cast; linarith
      have hθ_lt : θ < Real.pi := by dsimp [θ]; push_cast; linarith
      have hsin_pos : 0 < Real.sin (1 / y) := by
        rw [show 1 / y = θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [θ]; ring,
          Real.sin_add_nat_mul_two_pi]
        exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hosc_pos : 0 < oscFun y := by
        rw [oscFun_of_ne hy_pos.ne']
        exact mul_pos (sq_pos_of_pos hy_pos) hsin_pos
      exact hosc_pos.not_ge hy
    have h1 : y - b n ≤ 0 := sub_nonpos.2 hy_le_b
    have h2 : ⟪(1 : ℝ), y - b n⟫_ℝ ≤ 0 := by simpa using h1
    exact h2.trans (mul_nonneg hε.le (norm_nonneg _))

/-- **Positive witness for the Ioffe–Outrata normal-cone chain rule** on
`EuclideanSpace ℝ (Fin 2)`: for the nonlinear, non-surjective $C^1$ mapping
`F(x₀, x₁) = (x₀ + x₁², 0)` and the non-positive orthant `D = (-∞, 0]²`, `x ↦ (F x - ·) '' D` is
metrically subregular at `(0, 0)`, exact limiting normal-cone equality holds, and
`e₀ ∈ innerLimitingNormalCone (F ⁻¹' D) 0` while `e₁ ∉ innerLimitingNormalCone (F ⁻¹' D) 0`. -/
theorem exists_nontrivial_subregularity_normalCone_chain :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (D : Set (EuclideanSpace ℝ (Fin 2))),
      ContDiffAt ℝ 1 F 0 ∧ IsClosed D ∧ Convex ℝ D ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ F ⁻¹' D ∧
      IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) 0 0 ∧
      innerLimitingNormalCone (F ⁻¹' D) 0 =
        (fderiv ℝ F 0).adjoint '' innerLimitingNormalCone D (F 0) ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ innerLimitingNormalCone (F ⁻¹' D) 0 ∧
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉ innerLimitingNormalCone (F ⁻¹' D) 0 := by
  let emb : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm :
      (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ emb fun i : Fin 2 ↦ if i = 0 then x 0 + (x 1) ^ 2 else 0
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {w | ∀ i, w i ≤ 0}
  have hF_c1 : ContDiffAt ℝ 1 F 0 := by
    have hcoord : ContDiff ℝ 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          fun i : Fin 2 ↦ if i = 0 then x 0 + (x 1) ^ 2 else 0) :=
      contDiff_pi.2 fun i ↦ by
        fin_cases i
        · simpa [p₀, p₁] using p₀.contDiff.add (p₁.contDiff.pow 2)
        · exact contDiff_const
    exact (emb.contDiff.comp hcoord).contDiffAt
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ F ⁻¹' D := fun i ↦ by
    fin_cases i <;> simp [F, emb]
  have hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) 0 0 := by
    refine ⟨1, ⟨F 0, h0_mem, sub_self (F 0)⟩, zero_le_one, Set.univ, univ_mem, fun x _ _ ↦ ?_⟩
    rw [one_mul, preimage_sub_image_zero, infDist_sub_image_eq F ⟨F 0, h0_mem⟩]
    by_cases hx : x ∈ F ⁻¹' D
    · rw [Metric.infDist_zero_of_mem hx]
      exact Metric.infDist_nonneg
    · have hx0 : 0 < x 0 + (x 1) ^ 2 := by
        by_contra hle
        push Not at hle
        refine hx fun i ↦ ?_
        fin_cases i
        · simpa [F, emb] using hle
        · simp [F, emb]
      let x' : EuclideanSpace ℝ (Fin 2) := emb fun i : Fin 2 ↦ if i = 0 then -((x 1) ^ 2) else x 1
      have hx' : x' ∈ F ⁻¹' D := fun i ↦ by
        fin_cases i <;> simp [F, emb, x']
      have hdist_x' : dist x x' ≤ x 0 + (x 1) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : ‖(x - x') 0‖ = x 0 + (x 1) ^ 2 := by
          simp only [PiLp.sub_apply, x', emb, ContinuousLinearEquiv.coe_coe,
            PiLp.continuousLinearEquiv_symm_apply, Fin.isValue, ↓reduceIte, sub_neg_eq_add,
            Real.norm_eq_abs]
          exact abs_of_pos hx0
        have h1 : ‖(x - x') 1‖ = 0 := by simp [x', emb]
        rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx0.le]
      have hinf_D : x 0 + (x 1) ^ 2 ≤ Metric.infDist (F x) D := by
        rw [Metric.le_infDist ⟨F 0, h0_mem⟩]
        intro d hd
        rw [dist_eq_norm]
        have hd0 : d 0 ≤ 0 := hd 0
        have h1 : x 0 + (x 1) ^ 2 ≤ ‖(F x - d) 0‖ := by
          simp only [PiLp.sub_apply, F, emb, ContinuousLinearEquiv.coe_coe,
            PiLp.continuousLinearEquiv_symm_apply, Fin.isValue, ↓reduceIte, Real.norm_eq_abs]
          exact (by linarith : x 0 + (x 1) ^ 2 ≤ x 0 + (x 1) ^ 2 - d 0).trans (le_abs_self _)
        exact h1.trans (PiLp.norm_apply_le (F x - d) 0)
      exact (Metric.infDist_le_dist_of_mem hx').trans (hdist_x'.trans hinf_D)
  have heq := innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
    hF_c1 (isClosed_nonposOrthant (Fin 2)) (convex_nonposOrthant (Fin 2)) h0_mem hsub
  let DF₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then p₀ else 0
  let DF : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := emb.comp DF₀
  have hDF : HasFDerivAt F DF 0 := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + (x 1) ^ 2) p₀ 0 := by
      rw [hasFDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hdiff : (x 0 + (x 1) ^ 2) - ((0 : EuclideanSpace ℝ (Fin 2)) 0 +
          ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) - p₀ (x - 0) = (x 1) ^ 2 := by
        simp [p₀]
      rw [hdiff, Real.norm_eq_abs, abs_sq, sub_zero]
      have hsq_eq : ((x 1 : ℝ) ^ 2) = |x 1| * |x 1| := by rw [← sq_abs (x 1), sq]
      rw [hsq_eq]
      exact (mul_le_mul (PiLp.norm_apply_le x 1) (PiLp.norm_apply_le x 1)
        (abs_nonneg _) (norm_nonneg x)).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg x))
    have hpi : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦ if i = 0 then x 0 + (x 1) ^ 2 else 0)
        DF₀ 0 := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact h1
      · exact hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    exact emb.hasFDerivAt.comp 0 hpi
  have hadj_apply : ∀ w : EuclideanSpace ℝ (Fin 2),
      (fderiv ℝ F 0).adjoint w = EuclideanSpace.single (0 : Fin 2) (w 0) := fun w ↦ by
    rw [hDF.fderiv]
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [DF, DF₀, emb, p₀]
  have he0_D : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ innerLimitingNormalCone D (F 0) := by
    rw [mem_innerLimitingNormalCone_nonposOrthant_iff (fun i ↦ by fin_cases i <;> simp [F, emb])]
    intro i
    fin_cases i
    · exact ⟨zero_le_one, fun h ↦ by simp [F, emb] at h⟩
    · simp
  refine ⟨F, D, hF_c1, isClosed_nonposOrthant (Fin 2), convex_nonposOrthant (Fin 2),
      h0_mem, hsub, heq, ?_, ?_⟩
  · rw [heq]
    refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), he0_D, ?_⟩
    rw [hadj_apply]; simp
  · rw [heq]
    rintro ⟨w, _, hw_eq⟩
    rw [hadj_apply] at hw_eq
    have h1 : (EuclideanSpace.single (0 : Fin 2) (w 0)) 1 =
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 := congrArg (fun z ↦ z 1) hw_eq
    simp at h1

/-- **$C^1$-regularity sharpness counterexample for the Ioffe–Outrata chain rule**: on
`EuclideanSpace ℝ (Fin 1)`, the differentiable map induced by
`f z = if z = 0 then 0 else z ^ 2 * Real.sin (1 / z)` fails `ContDiffAt ℝ 1 F 0` and satisfies
metric subregularity of `x ↦ (F x - ·) '' D` at `(0, 0)` for the non-positive orthant
`D = {w | ∀ i, w i ≤ 0}`, yet
`innerLimitingNormalCone (F ⁻¹' D) 0 ⊈ (fderiv ℝ F 0).adjoint '' innerLimitingNormalCone D (F 0)`.
-/
theorem not_innerLimitingNormalCone_preimage_subset_of_not_contDiffAt :
    ∃ F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      Differentiable ℝ F ∧
      ¬ ContDiffAt ℝ 1 F 0 ∧
      IsMetricallySubregularAt
        (fun x ↦ (fun d ↦ F x - d) '' {w : EuclideanSpace ℝ (Fin 1) | ∀ i, w i ≤ 0}) 0 0 ∧
      ¬ (innerLimitingNormalCone (F ⁻¹' {w : EuclideanSpace ℝ (Fin 1) | ∀ i, w i ≤ 0}) 0 ⊆
          (fderiv ℝ F 0).adjoint ''
            innerLimitingNormalCone {w : EuclideanSpace ℝ (Fin 1) | ∀ i, w i ≤ 0} (F 0)) := by
  let emb : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm :
      (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ emb fun _ : Fin 1 ↦ oscFun (x 0)
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {w | ∀ i, w i ≤ 0}
  have hF_diff : Differentiable ℝ F :=
    emb.differentiable.comp (differentiable_pi.2 fun _ ↦
      differentiable_oscFun.comp p₀.differentiable)
  have hF_fderiv : fderiv ℝ F 0 = 0 := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ oscFun (x 0))
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
      rw [hasFDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) hc] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      simp only [PiLp.zero_apply, oscFun_zero, sub_zero, zero_apply, Real.norm_eq_abs]
      have hsq_eq : ((x 0 : ℝ) ^ 2) = |x 0| * |x 0| := by rw [← sq_abs (x 0), sq]
      refine (abs_oscFun_le (x 0)).trans (hsq_eq ▸ ?_)
      exact (mul_le_mul (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 0)
        (abs_nonneg _) (norm_nonneg x)).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg x))
    exact (emb.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1)) (hasFDerivAt_pi.2 fun _ ↦ h0)).fderiv
  have hsub : IsMetricallySubregularAt (fun x ↦ (fun d ↦ F x - d) '' D) 0 0 := by
    rw [isMetricallySubregularAt_iff_exists_pos_closedBall]
    have h0D : (0 : EuclideanSpace ℝ (Fin 1)) ∈ F ⁻¹' D := fun _ ↦ by
      simp [F, emb, oscFun_zero]
    refine ⟨⟨F 0, h0D, sub_self (F 0)⟩, Real.pi, Real.pi_pos, 1 / Real.pi,
      one_div_pos.2 Real.pi_pos, fun x hx _ ↦ ?_⟩
    rw [preimage_sub_image_zero, infDist_sub_image_eq F ⟨F 0, h0D⟩]
    have hx_abs : |x 0| ≤ 1 / Real.pi :=
      (PiLp.norm_apply_le x 0).trans (by simpa [dist_zero_right] using Metric.mem_closedBall.1 hx)
    have hinf_le : Metric.infDist x (F ⁻¹' D) ≤ Metric.infDist (x 0) {t : ℝ | oscFun t ≤ 0} := by
      rw [Metric.le_infDist ⟨0, by simp [oscFun_zero]⟩]
      intro t ht
      have hdist_eq : dist x (emb fun _ ↦ t) = |x 0 - t| := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [emb, Real.sqrt_sq_eq_abs]
      exact (Metric.infDist_le_dist_of_mem (fun _ ↦ by simpa [F, emb] using ht)).trans_eq
        hdist_eq
    have hmax_le : max 0 (oscFun (x 0)) ≤ Metric.infDist (F x) D := by
      rw [Metric.le_infDist ⟨F 0, h0D⟩]
      intro d hd
      rw [dist_eq_norm]
      have h1 : max 0 (oscFun (x 0)) ≤ ‖(F x - d) 0‖ := by
        simp only [PiLp.sub_apply, F, emb, ContinuousLinearEquiv.coe_coe,
          PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs]
        rcases le_total (oscFun (x 0)) 0 with hle | hge
        · rw [max_eq_left hle]; exact abs_nonneg _
        · rw [max_eq_right hge]
          exact (by linarith [hd 0] : oscFun (x 0) ≤ oscFun (x 0) - d 0).trans (le_abs_self _)
      exact h1.trans (PiLp.norm_apply_le (F x - d) 0)
    calc Metric.infDist x (F ⁻¹' D)
        ≤ Metric.infDist (x 0) {t : ℝ | oscFun t ≤ 0} := hinf_le
      _ ≤ Real.pi * max 0 (oscFun (x 0)) := infDist_oscFun_nonpos_le (x 0) hx_abs
      _ ≤ Real.pi * Metric.infDist (F x) D := mul_le_mul_of_nonneg_left hmax_le Real.pi_pos.le
  have hnot_sub : ¬ (innerLimitingNormalCone (F ⁻¹' D) 0 ⊆
      (fderiv ℝ F 0).adjoint '' innerLimitingNormalCone D (F 0)) := by
    intro hinc
    let e₁ : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    have he₁_pre : F ⁻¹' D = e₁ ⁻¹' {t : ℝ | oscFun t ≤ 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, D, emb, e₁]
      constructor
      · intro h; simpa using h 0
      · intro h _; simpa using h
    have he0_mem :
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ innerLimitingNormalCone (F ⁻¹' D) 0 := by
      rw [he₁_pre, mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_preimage_iff e₁]
      have hcomp : (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp
          (e₁.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) = innerSL ℝ (1 : ℝ) :=
        ContinuousLinearMap.ext fun t ↦ by simp [e₁, PiLp.inner_apply]
      rw [hcomp, show e₁ (0 : EuclideanSpace ℝ (Fin 1)) = 0 by simp [e₁]]
      exact one_mem_innerLimitingNormalCone_oscFun_nonpos
    obtain ⟨w, _, hw_eq⟩ := hinc he0_mem
    rw [hF_fderiv, map_zero, zero_apply] at hw_eq
    have h1 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 :=
      congrArg (fun z ↦ z 0) hw_eq
    simp at h1
  have hnot_c1 : ¬ ContDiffAt ℝ 1 F 0 := fun hc1 ↦
    hnot_sub (innerLimitingNormalCone_preimage_subset_of_isMetricallySubregularAt
      hc1 (isClosed_nonposOrthant (Fin 1)) (fun _ ↦ by simp [F, emb, oscFun_zero]) hsub)
  exact ⟨F, hF_diff, hnot_c1, hsub, hnot_sub⟩

end SubregularityWitnesses

end VariationalAnalysis
