module

public import PaperLib.Dynamics.CenterManifoldReduction.LyapunovPerron
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Two-Scale `C¹` Regularity and Global Invariance PDE for Center Manifolds

Two-scale `C¹` Fréchet regularity of the Lyapunov--Perron fixed-point trajectory family
`ξ ↦ z_ξ^*` into `ExpWeightedMap η' (Ec × Eh)` via the Neumann series `(1 - L_ξ)⁻¹`, scale
consistency across `η < η'`, global `C¹` regularity of the center manifold graph map
`h : Ec → Eh`, and exact satisfaction of the global invariance PDE
`invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0`.

## Main declarations

* `Dynamics.castLE_centerManifoldTrajectory`: scale consistency of the fixed-point trajectory
  family under the weight inclusion `ExpWeightedMap.castLE` for `γ < η < η' < α`.
* `Dynamics.contDiff_centerManifoldTrajectory`: two-scale `C¹` Fréchet regularity of `ξ ↦ z_ξ^*`
  into `ExpWeightedMap η' (Ec × Eh)`.
* `Dynamics.contDiff_centerManifoldGraph`: global `C¹` regularity of the center manifold graph
  map `h : Ec → Eh`.
* `Dynamics.invarianceDefect_centerManifoldGraph_eq_zero`: exact global invariance PDE
  `invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0` for all `x : Ec`.

## References

* Christoffer R. Heckman, Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
  fluctuation approach*, arXiv:1307.7581 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace Dynamics

open Filter Set Topology
open scoped NNReal

section BaseOperators

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

private theorem exists_uniform_fderiv_bound_on_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} (hg : Continuous g) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y : E, ‖y - x‖ ≤ ρ → ‖g y - g x‖ ≤ ε := by
  have hcov : ∀ x : E, ∃ r : ℝ, 0 < r ∧ ∀ y : E, ‖y - x‖ < r → ‖g y - g x‖ < ε / 2 := by
    intro x
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := x)) (ε / 2)
      (half_pos hε)
    exact ⟨r, hr, fun y hy ↦ by simpa [dist_eq_norm] using hball (by simpa [dist_eq_norm] using hy)⟩
  choose r hr_pos hr_bound using hcov
  obtain ⟨s, -, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (half_pos (hr_pos x))))
  classical
  set sf := hs_fin.toFinset
  by_cases hs_empty : sf.Nonempty
  · set ρ := sf.inf' hs_empty fun x ↦ r x / 4
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hs_empty).2 fun x _ ↦ by linarith [hr_pos x]
    refine ⟨ρ, hρ_pos, fun x hx y hy ↦ ?_⟩
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.1 (hs_cov hx)
    have hcsf : c ∈ sf := hs_fin.mem_toFinset.2 hcs
    have hρ_le : ρ ≤ r c / 4 := Finset.inf'_le (f := fun x ↦ r x / 4) hcsf
    rw [Metric.mem_ball, dist_eq_norm] at hxc
    have hyc_lt : ‖y - c‖ < r c := by
      have htr := norm_add_le (y - x) (x - c)
      rw [sub_add_sub_cancel] at htr
      linarith [hr_pos c]
    have hxc_lt : ‖x - c‖ < r c := by linarith [hr_pos c]
    have hsub := norm_sub_le (g y - g c) (g x - g c)
    rw [sub_sub_sub_cancel_right] at hsub
    linarith [(hr_bound c y hyc_lt).le, (hr_bound c x hxc_lt).le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
    exact ⟨1, one_pos, fun x hx _ _ ↦ False.elim (by
      obtain ⟨c, hcs, _⟩ := mem_iUnion₂.1 (hs_cov hx)
      have hcsf : c ∈ sf := hs_fin.mem_toFinset.2 hcs
      simp [hs_empty] at hcsf)⟩

private theorem exp_neg_mul_norm_fderiv_apply_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : ℝ} {f : E → F} {L : ℝ} (hL : 0 ≤ L) (hDf : ∀ w : E, ‖fderiv ℝ f w‖ ≤ L)
    (z W : ExpWeightedMap η E) (t : ℝ) :
    Real.exp (-η * |t|) * ‖fderiv ℝ f (z t) (W t)‖ ≤ L * ‖W‖ :=
  calc Real.exp (-η * |t|) * ‖fderiv ℝ f (z t) (W t)‖
      ≤ Real.exp (-η * |t|) * (L * ‖W t‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDf (z t)) (norm_nonneg _))) (Real.exp_nonneg _)
    _ = L * (Real.exp (-η * |t|) * ‖W t‖) := by ring
    _ ≤ L * ‖W‖ := mul_le_mul_of_nonneg_left (W.exp_neg_mul_norm_apply_le t) hL

private noncomputable def multFDerivCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ}
    {f : E → F} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hDf : ∀ w : E, ‖fderiv ℝ f w‖ ≤ L) (z : ExpWeightedMap η E) :
    ExpWeightedMap η E →L[ℝ] ExpWeightedMap η F :=
  let Fmap : ExpWeightedMap η E →ₗ[ℝ] ExpWeightedMap η F :=
    { toFun := fun W ↦ ExpWeightedMap.mkOfBound (fun t ↦ fderiv ℝ f (z t) (W t))
        (((hf.continuous_fderiv one_ne_zero).comp (map_continuous z)).clm_apply (map_continuous W))
        (L * ‖W‖) (exp_neg_mul_norm_fderiv_apply_le hL hDf z W)
      map_add' := fun _ _ ↦ by ext t; simp
      map_smul' := fun _ _ ↦ by ext t; simp }
  LinearMap.mkContinuous Fmap L fun W ↦
    ExpWeightedMap.norm_mkOfBound_le _ _ _ (exp_neg_mul_norm_fderiv_apply_le hL hDf z W)

private theorem multFDerivCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ}
    {f : E → F} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hDf : ∀ w : E, ‖fderiv ℝ f w‖ ≤ L) (z W : ExpWeightedMap η E) (t : ℝ) :
    multFDerivCLM hf hL hDf z W t = fderiv ℝ f (z t) (W t) := rfl

private theorem norm_multFDerivCLM_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ}
    {f : E → F} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hDf : ∀ w : E, ‖fderiv ℝ f w‖ ≤ L) (z : ExpWeightedMap η E) :
    ‖multFDerivCLM hf hL hDf z‖ ≤ L := by
  dsimp only [multFDerivCLM]
  exact LinearMap.mkContinuous_norm_le _ hL _

private noncomputable def prodSymmCLM (ν : ℝ) :
    (ExpWeightedMap ν Ec × ExpWeightedMap ν Eh) →L[ℝ] ExpWeightedMap ν (Ec × Eh) :=
  ((ExpWeightedMap.prodLinearIsometryEquiv ν Ec Eh).symm.toContinuousLinearEquiv :
    (ExpWeightedMap ν Ec × ExpWeightedMap ν Eh) →L[ℝ] ExpWeightedMap ν (Ec × Eh))

private theorem prodSymmCLM_apply (ν : ℝ) (p : ExpWeightedMap ν Ec × ExpWeightedMap ν Eh)
    (t : ℝ) : prodSymmCLM (Ec := Ec) (Eh := Eh) ν p t = (p.1 t, p.2 t) := rfl

private theorem norm_prodSymmCLM (ν : ℝ) (p : ExpWeightedMap ν Ec × ExpWeightedMap ν Eh) :
    ‖prodSymmCLM (Ec := Ec) (Eh := Eh) ν p‖ = ‖p‖ :=
  (ExpWeightedMap.prodLinearIsometryEquiv ν Ec Eh).symm.norm_map p

private theorem norm_oneSub_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (hlt : ‖L‖ < 1) {θ : ℝ} (hL : ‖L‖ ≤ θ) (hθ : θ < 1) :
    ‖((Units.oneSub L hlt)⁻¹ : (E →L[ℝ] E)ˣ).val‖ ≤ (1 - θ)⁻¹ := by
  set u : E →L[ℝ] E := ((Units.oneSub L hlt)⁻¹ : (E →L[ℝ] E)ˣ).val
  have hu : (1 - L) * u = 1 := (Units.oneSub L hlt).val_inv
  have hu_eq : u = 1 + L * u := eq_add_of_sub_eq (by simpa [sub_mul] using hu)
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm : ‖u‖ ≤ 1 + θ * ‖u‖ := by
    calc ‖u‖ = ‖1 + L * u‖ := congrArg norm hu_eq
      _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖L * u‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ * ‖u‖ := add_le_add h1 (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + θ * ‖u‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hmul : (1 - θ) * ‖u‖ ≤ 1 := by linarith
  exact (le_inv_mul_iff₀ (sub_pos.2 hθ)).2 (by linarith) |>.trans_eq (mul_one _)

end BaseOperators

section HomogeneousEmbed

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

private noncomputable def homogeneousEmbedCLM (Ac : Ec →L[ℝ] Ec) {Kc γ ν : ℝ}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hγν : γ ≤ ν) : Ec →L[ℝ] ExpWeightedMap ν (Ec × Eh) :=
  (prodSymmCLM ν).comp
    ((centerHomogeneousCLM Ac hKc hc hγν).prod (0 : Ec →L[ℝ] ExpWeightedMap ν Eh))

private theorem norm_homogeneousEmbedCLM_le (Ac : Ec →L[ℝ] Ec) {Kc γ ν : ℝ}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hγν : γ ≤ ν) :
    ‖(homogeneousEmbedCLM (Eh := Eh) Ac hKc hc hγν : Ec →L[ℝ] ExpWeightedMap ν (Ec × Eh))‖ ≤ Kc :=
  ContinuousLinearMap.opNorm_le_bound _ hKc fun ξ ↦ by
    dsimp only [homogeneousEmbedCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [norm_prodSymmCLM, Prod.norm_def, zero_apply, norm_zero, max_eq_left (norm_nonneg _)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_centerHomogeneousCLM_le Ac hKc hc hγν) (norm_nonneg _))

private theorem homogeneousEmbedCLM_apply (Ac : Ec →L[ℝ] Ec) {Kc γ ν : ℝ}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hγν : γ ≤ ν) (ζ : Ec) (t : ℝ) :
    homogeneousEmbedCLM (Eh := Eh) Ac hKc hc hγν ζ t = (NormedSpace.exp (t • Ac) ζ, 0) := by
  simp [homogeneousEmbedCLM, prodSymmCLM_apply]

end HomogeneousEmbed

section TwoScaleOperators

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

private noncomputable def variationalOp (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ ν α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγν : γ < ν) (hνα : ν < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (z : ExpWeightedMap ν (Ec × Eh)) :
    ExpWeightedMap ν (Ec × Eh) →L[ℝ] ExpWeightedMap ν (Ec × Eh) :=
  (prodSymmCLM ν).comp
    (((centerDuhamelCLM Ac hKc hc hγν).comp
        (multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc z)).prod
      ((hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγν.le) hνα).comp
        (multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh z)))

private theorem variationalOp_apply (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ ν α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγν : γ < ν) (hνα : ν < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (z W : ExpWeightedMap ν (Ec × Eh)) (t : ℝ) :
    variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z W t =
      (centerDuhamelIntegral Ac (fun s ↦ fderiv ℝ fc (z s) (W s)) t,
       hyperbolicGreenIntegral Ah Ps (fun s ↦ fderiv ℝ fh (z s) (W s)) t) := rfl

private theorem norm_variationalOp_le (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ ν α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγν : γ < ν) (hνα : ν < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (z : ExpWeightedMap ν (Ec × Eh)) :
    ‖variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z‖ ≤
      max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) := by
  have hθ_nonneg : 0 ≤ max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) :=
    le_max_of_le_left (div_nonneg (mul_nonneg hKc Lc.coe_nonneg) (sub_pos.2 hγν).le)
  refine ContinuousLinearMap.opNorm_le_bound _ hθ_nonneg fun W ↦ ?_
  dsimp only [variationalOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  rw [norm_prodSymmCLM, Prod.norm_def]
  have h1 : ‖centerDuhamelCLM Ac hKc hc hγν (multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc z W)‖ ≤
      Kc * (Lc : ℝ) / (ν - γ) * ‖W‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_centerDuhamelCLM_le Ac hKc hc hγν)
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_multFDerivCLM_le hfc_c1 Lc.coe_nonneg hDfc z) (norm_nonneg _)))
      (norm_nonneg _) (div_nonneg hKc (sub_pos.2 hγν).le))).trans_eq (by ring)
  have h2 : ‖hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγν.le) hνα
      (multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh z W)‖ ≤
      2 * Kh * (Lh : ℝ) / (α - ν) * ‖W‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu (hγ.trans hγν.le) hνα)
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_multFDerivCLM_le hfh_c1 Lh.coe_nonneg hDfh z) (norm_nonneg _)))
      (norm_nonneg _) (div_nonneg (by linarith) (sub_pos.2 hνα).le))).trans_eq (by ring)
  exact max_le
    (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- **Scale consistency of fixed-point trajectories**: for `γ < η < η' < α` with both contraction
constants `< 1`, the weight inclusion `castLE` maps the `C_η` fixed point `z_ξ^*` to the `C_{η'}`
fixed point. -/
theorem castLE_centerManifoldTrajectory (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
    (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh)
    (hθη : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
    (hθη' : max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η')) < 1)
    (ξ : Ec) :
    ExpWeightedMap.castLE hηη'.le
        (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α) hfc hfh
          hθη ξ) =
      centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α hfc hfh
        hθη' ξ := by
  refine eq_centerManifoldTrajectory_of_isFixedPt
    Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α hfc hfh hθη' ?_
  have hfix := lyapunovPerronOp_centerManifoldTrajectory
    Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α) hfc hfh hθη ξ
  ext t
  · simpa only [lyapunovPerronOp_apply, ExpWeightedMap.castLE_apply] using
      congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w t).1) hfix
  · simpa only [lyapunovPerronOp_apply, ExpWeightedMap.castLE_apply] using
      congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w t).2) hfix

private theorem variationalOp_castLE (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (z W : ExpWeightedMap η (Ec × Eh)) :
    ExpWeightedMap.castLE hηη'.le
        (variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α)
          hfc_c1 hfh_c1 hDfc hDfh z W) =
      variationalOp Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        hfc_c1 hfh_c1 hDfc hDfh (ExpWeightedMap.castLE hηη'.le z)
        (ExpWeightedMap.castLE hηη'.le W) := by
  ext t <;> simp only [ExpWeightedMap.castLE_apply, variationalOp_apply]

end TwoScaleOperators

section VariationalDerivative

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]
  (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
  {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
  {Kc Kh γ ν α : ℝ} {Lc Lh : ℝ≥0}
  (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
  (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hγ : 0 ≤ γ) (hγν : γ < ν) (hνα : ν < α)
  (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
  (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
  (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
  (hθν : max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) < 1)

private noncomputable def varInvAt (z : ExpWeightedMap ν (Ec × Eh)) :
    ExpWeightedMap ν (Ec × Eh) →L[ℝ] ExpWeightedMap ν (Ec × Eh) :=
  ↑(Units.oneSub
    (variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z)
    ((norm_variationalOp_le Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh
      z).trans_lt hθν))⁻¹

private noncomputable def varDerivAt (z : ExpWeightedMap ν (Ec × Eh)) :
    Ec →L[ℝ] ExpWeightedMap ν (Ec × Eh) :=
  (varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh hθν z).comp
    (homogeneousEmbedCLM Ac hKc hc hγν.le)

private theorem norm_varInvAt_le (z : ExpWeightedMap ν (Ec × Eh)) :
    ‖varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh hθν z‖ ≤
      (1 - max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)))⁻¹ := by
  set L := variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z
  have hL := norm_variationalOp_le Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z
  exact norm_oneSub_inv_le L (hL.trans_lt hθν) hL hθν

private theorem norm_varDerivAt_le (z : ExpWeightedMap ν (Ec × Eh)) :
    ‖varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh hθν z‖ ≤
      Kc / (1 - max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν))) :=
  ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_varInvAt_le Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1
        hDfc hDfh hθν z)
      (norm_homogeneousEmbedCLM_le Ac hKc hc hγν.le) (norm_nonneg _)
      (inv_nonneg.2 (sub_pos.2 hθν).le))).trans_eq (by ring)

private theorem varDerivAt_sub_eq (z : ExpWeightedMap ν (Ec × Eh)) (ζ : Ec) :
    varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh hθν z ζ -
      variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z
        (varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh hθν z ζ) =
      homogeneousEmbedCLM Ac hKc hc hγν.le ζ := by
  simpa [varDerivAt, varInvAt, mul_apply_eq_comp, sub_apply] using
    DFunLike.congr_fun (Units.oneSub _ ((norm_variationalOp_le Ac Ah Ps hKc hc hKh hs hu hγ hγν
      hνα hfc_c1 hfh_c1 hDfc hDfh z).trans_lt hθν)).val_inv
      (homogeneousEmbedCLM Ac hKc hc hγν.le ζ)

private theorem varInvAt_left_apply (z W : ExpWeightedMap ν (Ec × Eh)) :
    varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh hθν z
      (W - variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc_c1 hfh_c1 hDfc hDfh z W) =
      W := by
  simpa [varInvAt, mul_apply_eq_comp, sub_apply] using
    DFunLike.congr_fun (Units.oneSub _ ((norm_variationalOp_le Ac Ah Ps hKc hc hKh hs hu hγ hγν
      hνα hfc_c1 hfh_c1 hDfc hDfh z).trans_lt hθν)).inv_val W

end VariationalDerivative

section TwoScaleRegularityHelpers

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]
  (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
  {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
  {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
  (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
  (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
  (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
  (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
  (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
  (hθη : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
  (hθη' : max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η')) < 1)

private theorem varDerivAt_castLE (z : ExpWeightedMap η (Ec × Eh)) (ζ : Ec) :
    ExpWeightedMap.castLE hηη'.le
        (varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α)
          hfc_c1 hfh_c1 hDfc hDfh hθη z ζ) =
      varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        hfc_c1 hfh_c1 hDfc hDfh hθη' (ExpWeightedMap.castLE hηη'.le z) ζ := by
  have hleft := varDerivAt_sub_eq Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α)
    hfc_c1 hfh_c1 hDfc hDfh hθη z ζ
  have hcast_left :
      ExpWeightedMap.castLE hηη'.le
          (varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α)
            hfc_c1 hfh_c1 hDfc hDfh hθη z ζ) -
        variationalOp Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
          hfc_c1 hfh_c1 hDfc hDfh (ExpWeightedMap.castLE hηη'.le z)
          (ExpWeightedMap.castLE hηη'.le
            (varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη (hηη'.trans hη'α)
              hfc_c1 hfh_c1 hDfc hDfh hθη z ζ)) =
        homogeneousEmbedCLM Ac hKc hc (hγη.trans hηη').le ζ := by
    rw [← variationalOp_castLE Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
      hfc_c1 hfh_c1 hDfc hDfh, ← map_sub, hleft]
    ext t <;> simp [homogeneousEmbedCLM_apply]
  have h1 := congrArg
    (varInvAt Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      hfc_c1 hfh_c1 hDfc hDfh hθη' (ExpWeightedMap.castLE hηη'.le z)) hcast_left
  rwa [varInvAt_left_apply] at h1

private theorem traj_sub_varDeriv_eq (ξ₀ ζ : Ec) :
    let hfc := lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc
    let hfh := lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh
    let hγη' := hγη.trans hηη'
    let hη'_nonneg := hγ.trans hγη'.le
    let zη' := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc hfh hθη'
    let Δη' := varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
      (zη' ξ₀)
    let Rc : ExpWeightedMap η' Ec :=
      ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' (ξ₀ + ζ)) -
        ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' ξ₀) -
        multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)
    let Rh : ExpWeightedMap η' Eh :=
      ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' (ξ₀ + ζ)) -
        ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' ξ₀) -
        multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)
    let Rpair : ExpWeightedMap η' (Ec × Eh) :=
      (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh).symm
        (centerDuhamelCLM Ac hKc hc hγη' Rc,
         hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α Rh)
    zη' (ξ₀ + ζ) - zη' ξ₀ - Δη' ζ =
      varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
        (zη' ξ₀) Rpair := by
  dsimp only
  set hfc := lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc
  set hfh := lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh
  set hγη' := hγη.trans hηη'
  set hη'_nonneg := hγ.trans hγη'.le
  set zη' := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc hfh hθη'
  set Δη' := varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
    (zη' ξ₀)
  set Lη' := variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh (zη' ξ₀)
  set Rc : ExpWeightedMap η' Ec :=
    ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' (ξ₀ + ζ)) -
      ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' ξ₀) -
      multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)
  set Rh : ExpWeightedMap η' Eh :=
    ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' (ξ₀ + ζ)) -
      ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' ξ₀) -
      multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)
  set Rpair : ExpWeightedMap η' (Ec × Eh) :=
    (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh).symm
      (centerDuhamelCLM Ac hKc hc hγη' Rc,
       hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α Rh)
  have hident : (zη' (ξ₀ + ζ) - zη' ξ₀ - Δη' ζ) -
      Lη' (zη' (ξ₀ + ζ) - zη' ξ₀ - Δη' ζ) = Rpair := by
    have hfix1 := lyapunovPerronOp_centerManifoldTrajectory
      Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc hfh hθη' (ξ₀ + ζ)
    have hfix0 := lyapunovPerronOp_centerManifoldTrajectory
      Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc hfh hθη' ξ₀
    have hlin : (zη' (ξ₀ + ζ) - zη' ξ₀ - Δη' ζ) -
        Lη' (zη' (ξ₀ + ζ) - zη' ξ₀ - Δη' ζ) =
        (zη' (ξ₀ + ζ) - zη' ξ₀) - Lη' (zη' (ξ₀ + ζ) - zη' ξ₀) -
          (Δη' ζ - Lη' (Δη' ζ)) := by rw [map_sub]; abel
    rw [hlin, varDerivAt_sub_eq Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1
      hDfc hDfh hθη' (zη' ξ₀) ζ]
    apply (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh).injective
    ext t
    · have h1 := congrArg (fun w : ExpWeightedMap η' (Ec × Eh) ↦ (w t).1) hfix1
      have h0 := congrArg (fun w : ExpWeightedMap η' (Ec × Eh) ↦ (w t).1) hfix0
      have hRc_t := congrArg (fun w : ExpWeightedMap η' Ec ↦ w t)
        (show centerDuhamelCLM Ac hKc hc hγη' Rc =
          centerDuhamelCLM Ac hKc hc hγη'
            (ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' (ξ₀ + ζ))) -
          centerDuhamelCLM Ac hKc hc hγη'
            (ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' ξ₀)) -
          centerDuhamelCLM Ac hKc hc hγη'
            (multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)) by
          simp only [Rc, map_sub])
      simp only [ExpWeightedMap.prodLinearIsometryEquiv_apply_fst, ExpWeightedMap.sub_apply,
        Prod.fst_sub, Rpair, LinearIsometryEquiv.apply_symm_apply, centerDuhamelCLM_apply]
      simp only [ExpWeightedMap.sub_apply, centerDuhamelCLM_apply] at hRc_t
      rw [hRc_t, ← h1, ← h0]
      simp only [lyapunovPerronOp_apply, map_add, Lη', variationalOp_apply]
      have hEm : (homogeneousEmbedCLM (Eh := Eh) Ac hKc hc hγη'.le ζ t).1 =
          NormedSpace.exp (t • Ac) ζ := by
        rw [homogeneousEmbedCLM_apply]
      rw [hEm]
      abel
    · have h1 := congrArg (fun w : ExpWeightedMap η' (Ec × Eh) ↦ (w t).2) hfix1
      have h0 := congrArg (fun w : ExpWeightedMap η' (Ec × Eh) ↦ (w t).2) hfix0
      have hRh_t := congrArg (fun w : ExpWeightedMap η' Eh ↦ w t)
        (show hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α Rh =
          hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α
            (ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' (ξ₀ + ζ))) -
          hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α
            (ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' ξ₀)) -
          hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α
            (multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)) by
          simp only [Rh, map_sub])
      simp only [ExpWeightedMap.prodLinearIsometryEquiv_apply_snd, ExpWeightedMap.sub_apply,
        Prod.snd_sub, Rpair, LinearIsometryEquiv.apply_symm_apply, hyperbolicGreenCLM_apply]
      simp only [ExpWeightedMap.sub_apply, hyperbolicGreenCLM_apply] at hRh_t
      rw [hRh_t, ← h1, ← h0]
      simp only [lyapunovPerronOp_apply, Lη', variationalOp_apply]
      have hEm : (homogeneousEmbedCLM (Eh := Eh) Ac hKc hc hγη'.le ζ t).2 = 0 := by
        rw [homogeneousEmbedCLM_apply]
      rw [hEm]
      abel
  have h1 := congrArg
    (varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη' (zη' ξ₀))
    hident
  rwa [varInvAt_left_apply] at h1

end TwoScaleRegularityHelpers

section RemainderAndCompactRadius

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

private theorem exists_compact_fderiv_radius
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} {η η' : ℝ} {Lc Lh : ℝ≥0}
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh) (hηη' : η < η')
    {Cstar εtilde : ℝ} (hCstar_pos : 0 < Cstar) (hεtilde : 0 < εtilde)
    (z₀ : ExpWeightedMap η (Ec × Eh)) :
    ∃ T ρ : ℝ, 0 < T ∧ 0 < ρ ∧
      2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T) < εtilde ∧
      (∀ x ∈ z₀ '' Icc (-T) T, ∀ y, ‖y - x‖ ≤ ρ →
        ‖fderiv ℝ fc y - fderiv ℝ fc x‖ ≤ εtilde / Cstar) ∧
      (∀ x ∈ z₀ '' Icc (-T) T, ∀ y, ‖y - x‖ ≤ ρ →
        ‖fderiv ℝ fh y - fderiv ℝ fh x‖ ≤ εtilde / Cstar) := by
  have htail_lim : Tendsto
      (fun T : ℝ ↦ 2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun T : ℝ ↦
        (2 * max (Lc : ℝ) (Lh : ℝ) * Cstar) * Real.exp (-((η' - η) * T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (sub_pos.2 hηη'))).const_mul
          (2 * max (Lc : ℝ) (Lh : ℝ) * Cstar)
    exact hcomp.congr fun T ↦ by rw [neg_mul]
  obtain ⟨T, hT_pos, hT_bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_lim.eventually (Iio_mem_nhds hεtilde))).exists
  have hKT : IsCompact (z₀ '' Icc (-T) T) := isCompact_Icc.image (map_continuous z₀)
  obtain ⟨ρc, hρc_pos, hρc_bound⟩ := exists_uniform_fderiv_bound_on_compact
    (hfc_c1.continuous_fderiv one_ne_zero) hKT (div_pos hεtilde hCstar_pos)
  obtain ⟨ρh, hρh_pos, hρh_bound⟩ := exists_uniform_fderiv_bound_on_compact
    (hfh_c1.continuous_fderiv one_ne_zero) hKT (div_pos hεtilde hCstar_pos)
  exact ⟨T, min ρc ρh, hT_pos, lt_min hρc_pos hρh_pos, hT_bound,
    fun x hx y hy ↦ hρc_bound x hx y (hy.trans (min_le_left _ _)),
    fun x hx y hy ↦ hρh_bound x hx y (hy.trans (min_le_right _ _))⟩

private theorem exp_neg_mul_norm_fderiv_remainder_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Ec × Eh → F} {Lf : ℝ≥0} {Lc Lh : ℝ≥0} (hf_c1 : ContDiff ℝ 1 f)
    (hDf : ∀ w, ‖fderiv ℝ f w‖ ≤ (Lf : ℝ)) (hLf_le : (Lf : ℝ) ≤ max (Lc : ℝ) (Lh : ℝ))
    {η η' : ℝ} (hη : 0 ≤ η) (hηη' : η < η')
    (zη : Ec → ExpWeightedMap η (Ec × Eh)) (zη' : Ec → ExpWeightedMap η' (Ec × Eh))
    (hz_cast : ∀ ξ, ExpWeightedMap.castLE hηη'.le (zη ξ) = zη' ξ)
    {Cstar T ρ εtilde : ℝ} (hCstar_pos : 0 < Cstar) (hρ_pos : 0 < ρ) (hεtilde : 0 < εtilde)
    (hT_bound : 2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T) < εtilde)
    {ξ₀ ζ : Ec} (hζ : ‖ζ‖ < ρ / (Cstar * Real.exp (η * T)))
    (hδ_norm : ‖zη (ξ₀ + ζ) - zη ξ₀‖ ≤ Cstar * ‖ζ‖)
    (hρf : ∀ x ∈ zη ξ₀ '' Icc (-T) T,
      ∀ y, ‖y - x‖ ≤ ρ → ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ εtilde / Cstar) (t : ℝ) :
    Real.exp (-η' * |t|) *
      ‖f (zη' (ξ₀ + ζ) t) - f (zη' ξ₀ t) -
        fderiv ℝ f (zη' ξ₀ t) ((zη' (ξ₀ + ζ) - zη' ξ₀) t)‖ ≤ εtilde * ‖ζ‖ := by
  set δζ : ExpWeightedMap η (Ec × Eh) := zη (ξ₀ + ζ) - zη ξ₀
  have hδζ_cast : ExpWeightedMap.castLE hηη'.le δζ = zη' (ξ₀ + ζ) - zη' ξ₀ := by
    rw [map_sub, hz_cast, hz_cast]
  have hz_eq1 : zη' (ξ₀ + ζ) t = zη (ξ₀ + ζ) t := by rw [← hz_cast (ξ₀ + ζ)]; rfl
  have hz_eq0 : zη' ξ₀ t = zη ξ₀ t := by rw [← hz_cast ξ₀]; rfl
  have hδt : (zη' (ξ₀ + ζ) - zη' ξ₀) t = δζ t := by rw [← hδζ_cast]; rfl
  rw [hz_eq1, hz_eq0, hδt]
  have hδt_bound : ‖δζ t‖ ≤ Cstar * Real.exp (η * |t|) * ‖ζ‖ :=
    ((δζ.norm_apply_le_exp_mul_norm t).trans
      (mul_le_mul_of_nonneg_left hδ_norm (Real.exp_nonneg _))).trans_eq (by ring)
  have hexp_mul : Real.exp (-η' * |t|) * Real.exp (η * |t|) = Real.exp (-(η' - η) * |t|) := by
    rw [← Real.exp_add]; ring_nf
  by_cases ht : |t| ≤ T
  · have hmem : zη ξ₀ t ∈ zη ξ₀ '' Icc (-T) T := ⟨t, abs_le.1 ht, rfl⟩
    have hball : ‖zη (ξ₀ + ζ) t - zη ξ₀ t‖ ≤ ρ := by
      have hexp_le : Real.exp (η * |t|) ≤ Real.exp (η * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hη)
      change ‖δζ t‖ ≤ ρ
      calc ‖δζ t‖ ≤ Cstar * Real.exp (η * |t|) * ‖ζ‖ := hδt_bound
        _ ≤ Cstar * Real.exp (η * T) * (ρ / (Cstar * Real.exp (η * T))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hCstar_pos.le) hζ.le (norm_nonneg _)
              (by positivity)
        _ = ρ := by field_simp [hCstar_pos.ne', (Real.exp_pos (η * T)).ne']
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (s := Metric.closedBall (zη ξ₀ t) ρ)
      (fun w _ ↦ hf_c1.differentiable one_ne_zero w)
      (fun w hw ↦ hρf (zη ξ₀ t) hmem w
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
      (convex_closedBall _ _) (Metric.mem_closedBall_self hρ_pos.le)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
    have hcancel : Real.exp (-η' * |t|) * (εtilde / Cstar * (Cstar * Real.exp (η * |t|) * ‖ζ‖)) =
        Real.exp (-(η' - η) * |t|) * (εtilde * ‖ζ‖) := by
      have hC : εtilde / Cstar * (Cstar * Real.exp (η * |t|) * ‖ζ‖) =
          Real.exp (η * |t|) * (εtilde * ‖ζ‖) := by field_simp [hCstar_pos.ne']
      rw [hC]; linear_combination (εtilde * ‖ζ‖) * hexp_mul
    calc Real.exp (-η' * |t|) *
          ‖f (zη (ξ₀ + ζ) t) - f (zη ξ₀ t) - fderiv ℝ f (zη ξ₀ t) (δζ t)‖
        ≤ Real.exp (-η' * |t|) * (εtilde / Cstar * (Cstar * Real.exp (η * |t|) * ‖ζ‖)) := by
          gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hδt_bound (by positivity))
      _ = Real.exp (-(η' - η) * |t|) * (εtilde * ‖ζ‖) := hcancel
      _ ≤ 1 * (εtilde * ‖ζ‖) := by
          gcongr; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t, hηη'])
      _ = εtilde * ‖ζ‖ := one_mul _
  · push Not at ht
    have hlip_f := lipschitzWith_of_contDiff_one_norm_fderiv_le hf_c1 hDf
    have hrem : ‖f (zη (ξ₀ + ζ) t) - f (zη ξ₀ t) - fderiv ℝ f (zη ξ₀ t) (δζ t)‖ ≤
        2 * (Lf : ℝ) * ‖δζ t‖ := by
      have h1 : ‖f (zη (ξ₀ + ζ) t) - f (zη ξ₀ t)‖ ≤ (Lf : ℝ) * ‖δζ t‖ := by
        simpa [dist_eq_norm, δζ] using hlip_f.dist_le_mul (zη (ξ₀ + ζ) t) (zη ξ₀ t)
      have h2 : ‖fderiv ℝ f (zη ξ₀ t) (δζ t)‖ ≤ (Lf : ℝ) * ‖δζ t‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDf _) (norm_nonneg _))
      linarith [norm_sub_le (f (zη (ξ₀ + ζ) t) - f (zη ξ₀ t)) (fderiv ℝ f (zη ξ₀ t) (δζ t))]
    have hexp_le : Real.exp (-(η' - η) * |t|) ≤ Real.exp (-(η' - η) * T) :=
      Real.exp_le_exp.2 (by nlinarith [ht.le, hηη'])
    have hL_le : 2 * (Lf : ℝ) * Cstar * Real.exp (-(η' - η) * |t|) ≤
        2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLf_le (by norm_num))
        hCstar_pos.le) hexp_le (Real.exp_nonneg _) (by positivity)
    calc Real.exp (-η' * |t|) *
          ‖f (zη (ξ₀ + ζ) t) - f (zη ξ₀ t) - fderiv ℝ f (zη ξ₀ t) (δζ t)‖
        ≤ Real.exp (-η' * |t|) * (2 * (Lf : ℝ) * (Cstar * Real.exp (η * |t|) * ‖ζ‖)) := by
          gcongr; exact hrem.trans (mul_le_mul_of_nonneg_left hδt_bound (by positivity))
      _ = (2 * (Lf : ℝ) * Cstar * Real.exp (-(η' - η) * |t|)) * ‖ζ‖ := by
          linear_combination (2 * (Lf : ℝ) * Cstar * ‖ζ‖) * hexp_mul
      _ ≤ (2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T)) * ‖ζ‖ :=
          mul_le_mul_of_nonneg_right hL_le (norm_nonneg ζ)
      _ ≤ εtilde * ‖ζ‖ := mul_le_mul_of_nonneg_right hT_bound.le (norm_nonneg _)

private theorem exp_neg_mul_norm_fderiv_diff_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Ec × Eh → F} {Lf Lc Lh : ℝ≥0}
    (hDf : ∀ w, ‖fderiv ℝ f w‖ ≤ (Lf : ℝ)) (hLf_le : (Lf : ℝ) ≤ max (Lc : ℝ) (Lh : ℝ))
    {η η' : ℝ} (hη : 0 ≤ η) (hηη' : η < η')
    (zη : Ec → ExpWeightedMap η (Ec × Eh)) (zη' : Ec → ExpWeightedMap η' (Ec × Eh))
    (Δη : Ec → Ec →L[ℝ] ExpWeightedMap η (Ec × Eh))
    (Δη' : Ec → Ec →L[ℝ] ExpWeightedMap η' (Ec × Eh))
    (hz_cast : ∀ ξ₁, ExpWeightedMap.castLE hηη'.le (zη ξ₁) = zη' ξ₁)
    (hΔ_cast : ∀ ξ₁ ζ₁, ExpWeightedMap.castLE hηη'.le (Δη ξ₁ ζ₁) = Δη' ξ₁ ζ₁)
    {Cstar T ρ εtilde : ℝ} (hCstar_pos : 0 < Cstar) (hεtilde : 0 < εtilde)
    (hT_bound : 2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T) < εtilde)
    {ξ ξ₀ : Ec} (hξ : ‖ξ - ξ₀‖ < ρ / (Cstar * Real.exp (η * T)))
    (hΔη_norm : ‖Δη ξ₀‖ ≤ Cstar) (hzz_norm : ‖zη ξ - zη ξ₀‖ ≤ Cstar * ‖ξ - ξ₀‖)
    (hρf : ∀ x ∈ zη ξ₀ '' Icc (-T) T,
      ∀ y, ‖y - x‖ ≤ ρ → ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ εtilde / Cstar)
    (ζ : Ec) (t : ℝ) :
    Real.exp (-η' * |t|) *
      ‖(fderiv ℝ f (zη' ξ t) - fderiv ℝ f (zη' ξ₀ t)) (Δη' ξ₀ ζ t)‖ ≤ εtilde * ‖ζ‖ := by
  have hWt : Δη' ξ₀ ζ t = Δη ξ₀ ζ t := by rw [← hΔ_cast ξ₀ ζ]; rfl
  have hz_eq1 : zη' ξ t = zη ξ t := by rw [← hz_cast ξ]; rfl
  have hz_eq0 : zη' ξ₀ t = zη ξ₀ t := by rw [← hz_cast ξ₀]; rfl
  rw [hWt, hz_eq1, hz_eq0]
  have hW_bound : ‖Δη ξ₀ ζ t‖ ≤ Cstar * Real.exp (η * |t|) * ‖ζ‖ :=
    (((Δη ξ₀ ζ).norm_apply_le_exp_mul_norm t).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hΔη_norm (norm_nonneg _)))
      (Real.exp_nonneg _))).trans_eq (by ring)
  have hexp_mul : Real.exp (-η' * |t|) * Real.exp (η * |t|) = Real.exp (-(η' - η) * |t|) := by
    rw [← Real.exp_add]; ring_nf
  by_cases ht : |t| ≤ T
  · have hmem : zη ξ₀ t ∈ zη ξ₀ '' Icc (-T) T := ⟨t, abs_le.1 ht, rfl⟩
    have hball : ‖zη ξ t - zη ξ₀ t‖ ≤ ρ := by
      have hexp_le : Real.exp (η * |t|) ≤ Real.exp (η * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hη)
      calc ‖(zη ξ - zη ξ₀) t‖ ≤ Real.exp (η * |t|) * ‖zη ξ - zη ξ₀‖ :=
            (zη ξ - zη ξ₀).norm_apply_le_exp_mul_norm t
        _ ≤ Real.exp (η * T) * (Cstar * (ρ / (Cstar * Real.exp (η * T)))) :=
            mul_le_mul hexp_le (hzz_norm.trans (mul_le_mul_of_nonneg_left hξ.le hCstar_pos.le))
              (norm_nonneg _) (by positivity)
        _ = ρ := by field_simp [hCstar_pos.ne', (Real.exp_pos (η * T)).ne']
    have hcancel : Real.exp (-η' * |t|) * (εtilde / Cstar * (Cstar * Real.exp (η * |t|) * ‖ζ‖)) =
        Real.exp (-(η' - η) * |t|) * (εtilde * ‖ζ‖) := by
      have hC : εtilde / Cstar * (Cstar * Real.exp (η * |t|) * ‖ζ‖) =
          Real.exp (η * |t|) * (εtilde * ‖ζ‖) := by field_simp [hCstar_pos.ne']
      rw [hC]; linear_combination (εtilde * ‖ζ‖) * hexp_mul
    calc Real.exp (-η' * |t|) *
          ‖(fderiv ℝ f (zη ξ t) - fderiv ℝ f (zη ξ₀ t)) (Δη ξ₀ ζ t)‖
        ≤ Real.exp (-η' * |t|) * (εtilde / Cstar * (Cstar * Real.exp (η * |t|) * ‖ζ‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hρf (zη ξ₀ t) hmem (zη ξ t) hball)
              hW_bound (norm_nonneg _) (by positivity))
      _ = Real.exp (-(η' - η) * |t|) * (εtilde * ‖ζ‖) := hcancel
      _ ≤ 1 * (εtilde * ‖ζ‖) := by
          gcongr; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t, hηη'])
      _ = εtilde * ‖ζ‖ := one_mul _
  · push Not at ht
    have hDf_le : ‖fderiv ℝ f (zη ξ t) - fderiv ℝ f (zη ξ₀ t)‖ ≤ 2 * (Lf : ℝ) :=
      (norm_sub_le _ _).trans (by linarith [hDf (zη ξ t), hDf (zη ξ₀ t)])
    have hexp_le : Real.exp (-(η' - η) * |t|) ≤ Real.exp (-(η' - η) * T) :=
      Real.exp_le_exp.2 (by nlinarith [ht.le, hηη'])
    have hL_le : 2 * (Lf : ℝ) * Cstar * Real.exp (-(η' - η) * |t|) ≤
        2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLf_le (by norm_num))
        hCstar_pos.le) hexp_le (Real.exp_nonneg _) (by positivity)
    calc Real.exp (-η' * |t|) *
          ‖(fderiv ℝ f (zη ξ t) - fderiv ℝ f (zη ξ₀ t)) (Δη ξ₀ ζ t)‖
        ≤ Real.exp (-η' * |t|) * (2 * (Lf : ℝ) * (Cstar * Real.exp (η * |t|) * ‖ζ‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hDf_le hW_bound (norm_nonneg _) (by positivity))
      _ = (2 * (Lf : ℝ) * Cstar * Real.exp (-(η' - η) * |t|)) * ‖ζ‖ := by
          linear_combination (2 * (Lf : ℝ) * Cstar * ‖ζ‖) * hexp_mul
      _ ≤ (2 * max (Lc : ℝ) (Lh : ℝ) * Cstar * Real.exp (-(η' - η) * T)) * ‖ζ‖ :=
          mul_le_mul_of_nonneg_right hL_le (norm_nonneg ζ)
      _ ≤ εtilde * ‖ζ‖ := mul_le_mul_of_nonneg_right hT_bound.le (norm_nonneg _)

end RemainderAndCompactRadius

section TwoScaleRegularityMain

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]
  (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
  {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
  {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
  (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
  (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
  (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
  (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
  (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
  (hθη : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
  (hθη' : max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η')) < 1)

include hθη in
private theorem hasFDerivAt_centerManifoldTrajectory_step (ξ₀ : Ec) :
    HasFDerivAt
      (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη')
      (varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        hfc_c1 hfh_c1 hDfc hDfh hθη'
        (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
          (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
          (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη' ξ₀)) ξ₀ := by
  set hfc := lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc
  set hfh := lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh
  set hηα : η < α := hηη'.trans hη'α
  set hγη' : γ < η' := hγη.trans hηη'
  set hη'_nonneg : 0 ≤ η' := hγ.trans hγη'.le
  set zη := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθη
  set zη' := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc hfh hθη'
  set Δη := fun ξ ↦ varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc_c1 hfh_c1 hDfc hDfh hθη
    (zη ξ)
  set Δη' := fun ξ ↦ varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
    (zη' ξ)
  set θη := max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))
  set θη' := max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η'))
  set Mη' : ℝ := max (Kc / (η' - γ)) (2 * Kh / (α - η'))
  set Cstar : ℝ := Kc / (1 - θη)
  have hMη'_nonneg : 0 ≤ Mη' := le_max_of_le_left (div_nonneg hKc (sub_pos.2 hγη').le)
  have hCstar_nonneg : 0 ≤ Cstar := div_nonneg hKc (sub_pos.2 hθη).le
  have hz_cast (ξ : Ec) : ExpWeightedMap.castLE hηη'.le (zη ξ) = zη' ξ :=
    castLE_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
      hfc hfh hθη hθη' ξ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  by_cases hzero : Mη' = 0 ∨ Cstar = 0
  · refine Filter.Eventually.of_forall fun ζ ↦ ?_
    have hKc0 : Kc = 0 := by
      rcases hzero with hM0 | hC0
      · exact (div_eq_zero_iff.1 (le_antisymm (hM0 ▸ le_max_left _ _)
          (div_nonneg hKc (sub_pos.2 hγη').le))).resolve_right (sub_pos.2 hγη').ne'
      · exact (div_eq_zero_iff.1 hC0).resolve_right (sub_pos.2 hθη).ne'
    have hδ0 : zη (ξ₀ + ζ) - zη ξ₀ = 0 := norm_le_zero_iff.1 <| by
      have hle := norm_centerManifoldTrajectory_sub_le Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα
        hfc hfh hθη (ξ₀ + ζ) ξ₀
      change ‖zη (ξ₀ + ζ) - zη ξ₀‖ ≤ Kc / (1 - θη) * ‖ξ₀ + ζ - ξ₀‖ at hle
      simpa [hKc0] using hle
    have hΔ0 : Δη ξ₀ ζ = 0 := norm_le_zero_iff.1 <| by
      have hb := (ContinuousLinearMap.le_opNorm (Δη ξ₀) ζ).trans (mul_le_mul_of_nonneg_right
        (norm_varDerivAt_le Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc_c1 hfh_c1
          hDfc hDfh hθη (zη ξ₀)) (norm_nonneg ζ))
      simpa [hKc0] using hb
    have hcast_sub : zη' (ξ₀ + ζ) - zη' ξ₀ = 0 := by
      have hc1 := hz_cast (ξ₀ + ζ)
      have hc0 := hz_cast ξ₀
      rw [← hc1, ← hc0, ← map_sub, hδ0, map_zero]
    have hΔ_cast : ExpWeightedMap.castLE hηη'.le (Δη ξ₀ ζ) = Δη' ξ₀ ζ := by
      have hz0 := hz_cast ξ₀
      dsimp only [Δη, Δη']
      rw [← hz0]
      exact varDerivAt_castLE Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
        hfc_c1 hfh_c1 hDfc hDfh hθη hθη' (zη ξ₀) ζ
    rw [hcast_sub, ← hΔ_cast, hΔ0, map_zero, sub_self, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg ζ)
  push Not at hzero
  have hMη'_pos : 0 < Mη' := lt_of_le_of_ne hMη'_nonneg (Ne.symm hzero.1)
  have hCstar_pos : 0 < Cstar := lt_of_le_of_ne hCstar_nonneg (Ne.symm hzero.2)
  set εtilde : ℝ := (1 - θη') / Mη' * ε
  have hεtilde_pos : 0 < εtilde := by have := sub_pos.2 hθη'; positivity
  obtain ⟨T, ρ, hT_pos, hρ_pos, hT_bound, hρc_bound, hρh_bound⟩ :=
    exists_compact_fderiv_radius (Lc := Lc) (Lh := Lh) hfc_c1 hfh_c1 hηη'
      hCstar_pos hεtilde_pos (zη ξ₀)
  refine Metric.eventually_nhds_iff.2 ⟨ρ / (Cstar * Real.exp (η * T)), by positivity, fun ζ hζ ↦ ?_⟩
  rw [dist_zero_right] at hζ
  have hδ_norm : ‖zη (ξ₀ + ζ) - zη ξ₀‖ ≤ Cstar * ‖ζ‖ := by
    have hle := norm_centerManifoldTrajectory_sub_le Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα
      hfc hfh hθη (ξ₀ + ζ) ξ₀
    simpa only [add_sub_cancel_left] using hle
  set Rc : ExpWeightedMap η' Ec :=
    ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' (ξ₀ + ζ)) -
      ExpWeightedMap.compLipschitz hη'_nonneg hfc (zη' ξ₀) -
      multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)
  set Rh : ExpWeightedMap η' Eh :=
    ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' (ξ₀ + ζ)) -
      ExpWeightedMap.compLipschitz hη'_nonneg hfh (zη' ξ₀) -
      multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (zη' (ξ₀ + ζ) - zη' ξ₀)
  set Rpair : ExpWeightedMap η' (Ec × Eh) :=
    (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh).symm
      (centerDuhamelCLM Ac hKc hc hγη' Rc,
       hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α Rh)
  have hRc_norm : ‖Rc‖ ≤ εtilde * ‖ζ‖ := ExpWeightedMap.norm_le.2 fun t ↦ by
    have h := exp_neg_mul_norm_fderiv_remainder_le (Lc := Lc) (Lh := Lh)
      hfc_c1 hDfc (le_max_left _ _) (hγ.trans hγη.le) hηη' zη zη' hz_cast
      hCstar_pos hρ_pos hεtilde_pos hT_bound hζ hδ_norm hρc_bound t
    have hRct : Rc t = fc (zη' (ξ₀ + ζ) t) - fc (zη' ξ₀ t) -
        fderiv ℝ fc (zη' ξ₀ t) ((zη' (ξ₀ + ζ) - zη' ξ₀) t) := rfl
    rwa [hRct]
  have hRh_norm : ‖Rh‖ ≤ εtilde * ‖ζ‖ := ExpWeightedMap.norm_le.2 fun t ↦ by
    have h := exp_neg_mul_norm_fderiv_remainder_le (Lc := Lc) (Lh := Lh)
      hfh_c1 hDfh (le_max_right _ _) (hγ.trans hγη.le) hηη' zη zη' hz_cast
      hCstar_pos hρ_pos hεtilde_pos hT_bound hζ hδ_norm hρh_bound t
    have hRht : Rh t = fh (zη' (ξ₀ + ζ) t) - fh (zη' ξ₀ t) -
        fderiv ℝ fh (zη' ξ₀ t) ((zη' (ξ₀ + ζ) - zη' ξ₀) t) := rfl
    rwa [hRht]
  have hRpair_norm : ‖Rpair‖ ≤ Mη' * (εtilde * ‖ζ‖) := by
    dsimp only [Rpair]
    rw [(ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh).symm.norm_map, Prod.norm_def]
    exact max_le
      (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (norm_centerDuhamelCLM_le Ac hKc hc hγη') hRc_norm (norm_nonneg _)
        (div_nonneg hKc (sub_pos.2 hγη').le))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hεtilde_pos.le (norm_nonneg _))))
      (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu hη'_nonneg hη'α) hRh_norm (norm_nonneg _)
        (div_nonneg (by linarith) (sub_pos.2 hη'α).le))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hεtilde_pos.le (norm_nonneg _))))
  rw [traj_sub_varDeriv_eq Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α hfc_c1 hfh_c1
    hDfc hDfh hθη' ξ₀ ζ]
  calc ‖varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
          (zη' ξ₀) Rpair‖
      ≤ (1 - θη')⁻¹ * (Mη' * (εtilde * ‖ζ‖)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (norm_varInvAt_le Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1
            hDfc hDfh hθη' (zη' ξ₀)) hRpair_norm (norm_nonneg _) (inv_nonneg.2 (sub_pos.2 hθη').le))
    _ = ε * ‖ζ‖ := by
        dsimp only [εtilde]; field_simp [(sub_pos.2 hθη').ne', hMη'_pos.ne']

include hθη in
private theorem continuous_varDerivAt :
    Continuous (fun ξ ↦ varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      hfc_c1 hfh_c1 hDfc hDfh hθη'
      (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη' ξ)) := by
  set hfc := lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc
  set hfh := lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh
  set hηα : η < α := hηη'.trans hη'α
  set hγη' : γ < η' := hγη.trans hηη'
  set hη'_nonneg : 0 ≤ η' := hγ.trans hγη'.le
  set zη := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθη
  set zη' := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc hfh hθη'
  set Δη := fun ξ ↦ varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc_c1 hfh_c1 hDfc hDfh hθη
    (zη ξ)
  set Δη' := fun ξ ↦ varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
    (zη' ξ)
  set Lη' := fun ξ ↦ variationalOp Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α
    hfc_c1 hfh_c1 hDfc hDfh (zη' ξ)
  set θη := max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))
  set θη' := max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η'))
  set Mη' : ℝ := max (Kc / (η' - γ)) (2 * Kh / (α - η'))
  set Cstar : ℝ := Kc / (1 - θη)
  have hMη'_nonneg : 0 ≤ Mη' := le_max_of_le_left (div_nonneg hKc (sub_pos.2 hγη').le)
  have hCstar_nonneg : 0 ≤ Cstar := div_nonneg hKc (sub_pos.2 hθη).le
  have hz_cast (ξ₁ : Ec) : ExpWeightedMap.castLE hηη'.le (zη ξ₁) = zη' ξ₁ :=
    castLE_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
      hfc hfh hθη hθη' ξ₁
  have hΔ_cast (ξ₁ ζ₁ : Ec) : ExpWeightedMap.castLE hηη'.le (Δη ξ₁ ζ₁) = Δη' ξ₁ ζ₁ := by
    have hz := hz_cast ξ₁
    dsimp only [Δη, Δη']
    rw [← hz]
    exact varDerivAt_castLE Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
      hfc_c1 hfh_c1 hDfc hDfh hθη hθη' (zη ξ₁) ζ₁
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hzero : Mη' = 0 ∨ Cstar = 0
  · refine ⟨1, one_pos, fun ξ _ ↦ ?_⟩
    have hKc0 : Kc = 0 := by
      rcases hzero with hM0 | hC0
      · exact (div_eq_zero_iff.1 (le_antisymm (hM0 ▸ le_max_left _ _)
          (div_nonneg hKc (sub_pos.2 hγη').le))).resolve_right (sub_pos.2 hγη').ne'
      · exact (div_eq_zero_iff.1 hC0).resolve_right (sub_pos.2 hθη).ne'
    have hΔ0 (ξ₁ : Ec) : Δη' ξ₁ = 0 := by
      apply ContinuousLinearMap.ext
      intro ζ
      have hcast := hΔ_cast ξ₁ ζ
      have hb : ‖Δη ξ₁ ζ‖ ≤ 0 := by
        have hle := (ContinuousLinearMap.le_opNorm (Δη ξ₁) ζ).trans (mul_le_mul_of_nonneg_right
          (norm_varDerivAt_le Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc_c1 hfh_c1
            hDfc hDfh hθη (zη ξ₁)) (norm_nonneg ζ))
        simpa [hKc0] using hle
      have hΔζ0 : Δη ξ₁ ζ = 0 := norm_le_zero_iff.1 hb
      rw [← hcast, hΔζ0, map_zero]; rfl
    rw [hΔ0 ξ, hΔ0 ξ₀, dist_self]; exact hε
  push Not at hzero
  have hMη'_pos : 0 < Mη' := lt_of_le_of_ne hMη'_nonneg (Ne.symm hzero.1)
  have hCstar_pos : 0 < Cstar := lt_of_le_of_ne hCstar_nonneg (Ne.symm hzero.2)
  set εtilde : ℝ := (1 - θη') / (2 * Mη') * ε
  have hεtilde_pos : 0 < εtilde := by have := sub_pos.2 hθη'; positivity
  obtain ⟨T, ρ, hT_pos, hρ_pos, hT_bound, hρc_bound, hρh_bound⟩ :=
    exists_compact_fderiv_radius (Lc := Lc) (Lh := Lh) hfc_c1 hfh_c1 hηη'
      hCstar_pos hεtilde_pos (zη ξ₀)
  refine ⟨ρ / (Cstar * Real.exp (η * T)), by positivity, fun ξ hξ ↦ ?_⟩
  rw [dist_eq_norm] at hξ ⊢
  have hΔη_norm : ‖Δη ξ₀‖ ≤ Cstar :=
    norm_varDerivAt_le Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc_c1 hfh_c1 hDfc hDfh hθη (zη ξ₀)
  have hzz_norm : ‖zη ξ - zη ξ₀‖ ≤ Cstar * ‖ξ - ξ₀‖ :=
    norm_centerManifoldTrajectory_sub_le Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθη ξ ξ₀
  have hres_le : ‖Δη' ξ - Δη' ξ₀‖ ≤ (1 - θη')⁻¹ * (Mη' * εtilde) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := sub_pos.2 hθη'; positivity)
      fun ζ ↦ ?_
    have hres_id :
        Δη' ξ ζ - Δη' ξ₀ ζ =
          varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη' (zη' ξ)
            ((Lη' ξ - Lη' ξ₀) (Δη' ξ₀ ζ)) := by
      have hsub : (Δη' ξ ζ - Δη' ξ₀ ζ) - Lη' ξ (Δη' ξ ζ - Δη' ξ₀ ζ) =
          (Lη' ξ - Lη' ξ₀) (Δη' ξ₀ ζ) := by
        have h1 := varDerivAt_sub_eq Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α
          hfc_c1 hfh_c1 hDfc hDfh hθη' (zη' ξ) ζ
        have h0 := varDerivAt_sub_eq Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α
          hfc_c1 hfh_c1 hDfc hDfh hθη' (zη' ξ₀) ζ
        change (Δη' ξ ζ - Lη' ξ (Δη' ξ ζ)) = _ at h1
        change (Δη' ξ₀ ζ - Lη' ξ₀ (Δη' ξ₀ ζ)) = _ at h0
        rw [sub_apply, map_sub]
        have heq_rhs : Lη' ξ (Δη' ξ₀ ζ) - Lη' ξ₀ (Δη' ξ₀ ζ) =
            (Δη' ξ₀ ζ - Lη' ξ₀ (Δη' ξ₀ ζ)) - (Δη' ξ₀ ζ - Lη' ξ (Δη' ξ₀ ζ)) := by abel
        rw [heq_rhs, h0, ← h1]; abel
      have h1 := congrArg
        (varInvAt Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη' (zη' ξ))
        hsub
      rwa [varInvAt_left_apply] at h1
    have hLdiff_norm : ‖(Lη' ξ - Lη' ξ₀) (Δη' ξ₀ ζ)‖ ≤ Mη' * (εtilde * ‖ζ‖) := by
      rw [sub_apply, ← (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh).norm_map, Prod.norm_def]
      refine max_le ?_ ?_
      · have heq : (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh
            (Lη' ξ (Δη' ξ₀ ζ) - Lη' ξ₀ (Δη' ξ₀ ζ))).1 =
            centerDuhamelCLM Ac hKc hc hγη'
              (multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ) (Δη' ξ₀ ζ) -
                multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (Δη' ξ₀ ζ)) := by
          ext t
          simp only [ExpWeightedMap.prodLinearIsometryEquiv_apply_fst, ExpWeightedMap.sub_apply,
            Prod.fst_sub, map_sub, Lη', variationalOp_apply, centerDuhamelCLM_apply]
          have hf₁ : ⇑(multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ) (Δη' ξ₀ ζ)) =
              fun s ↦ fderiv ℝ fc (zη' ξ s) (Δη' ξ₀ ζ s) :=
            funext fun s ↦ multFDerivCLM_apply hfc_c1 Lc.coe_nonneg hDfc (zη' ξ) (Δη' ξ₀ ζ) s
          have hf₀ : ⇑(multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (Δη' ξ₀ ζ)) =
              fun s ↦ fderiv ℝ fc (zη' ξ₀ s) (Δη' ξ₀ ζ s) :=
            funext fun s ↦ multFDerivCLM_apply hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (Δη' ξ₀ ζ) s
          rw [hf₁, hf₀]
        rw [heq]
        have hmc : ‖multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ) (Δη' ξ₀ ζ) -
            multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (Δη' ξ₀ ζ)‖ ≤ εtilde * ‖ζ‖ :=
          ExpWeightedMap.norm_le.2 fun t ↦ by
            have h := exp_neg_mul_norm_fderiv_diff_le (Lc := Lc) (Lh := Lh)
              hDfc (le_max_left _ _) (hγ.trans hγη.le) hηη' zη zη' Δη Δη' hz_cast hΔ_cast
              hCstar_pos hεtilde_pos hT_bound hξ hΔη_norm hzz_norm hρc_bound ζ t
            have hmt : (multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ) (Δη' ξ₀ ζ) -
                multFDerivCLM hfc_c1 Lc.coe_nonneg hDfc (zη' ξ₀) (Δη' ξ₀ ζ)) t =
                (fderiv ℝ fc (zη' ξ t) - fderiv ℝ fc (zη' ξ₀ t)) (Δη' ξ₀ ζ t) := by
              simp [multFDerivCLM_apply]
            rwa [hmt]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (norm_centerDuhamelCLM_le Ac hKc hc hγη') hmc (norm_nonneg _)
          (div_nonneg hKc (sub_pos.2 hγη').le))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg hεtilde_pos.le (norm_nonneg _)))
      · have heq : (ExpWeightedMap.prodLinearIsometryEquiv η' Ec Eh
            (Lη' ξ (Δη' ξ₀ ζ) - Lη' ξ₀ (Δη' ξ₀ ζ))).2 =
            hyperbolicGreenCLM Ah Ps hKh hs hu hη'_nonneg hη'α
              (multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ) (Δη' ξ₀ ζ) -
                multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (Δη' ξ₀ ζ)) := by
          ext t
          simp only [ExpWeightedMap.prodLinearIsometryEquiv_apply_snd, ExpWeightedMap.sub_apply,
            Prod.snd_sub, map_sub, Lη', variationalOp_apply, hyperbolicGreenCLM_apply]
          have hf₁ : ⇑(multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ) (Δη' ξ₀ ζ)) =
              fun s ↦ fderiv ℝ fh (zη' ξ s) (Δη' ξ₀ ζ s) :=
            funext fun s ↦ multFDerivCLM_apply hfh_c1 Lh.coe_nonneg hDfh (zη' ξ) (Δη' ξ₀ ζ) s
          have hf₀ : ⇑(multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (Δη' ξ₀ ζ)) =
              fun s ↦ fderiv ℝ fh (zη' ξ₀ s) (Δη' ξ₀ ζ s) :=
            funext fun s ↦ multFDerivCLM_apply hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (Δη' ξ₀ ζ) s
          rw [hf₁, hf₀]
        rw [heq]
        have hmh : ‖multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ) (Δη' ξ₀ ζ) -
            multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (Δη' ξ₀ ζ)‖ ≤ εtilde * ‖ζ‖ :=
          ExpWeightedMap.norm_le.2 fun t ↦ by
            have h := exp_neg_mul_norm_fderiv_diff_le (Lc := Lc) (Lh := Lh)
              hDfh (le_max_right _ _) (hγ.trans hγη.le) hηη' zη zη' Δη Δη' hz_cast hΔ_cast
              hCstar_pos hεtilde_pos hT_bound hξ hΔη_norm hzz_norm hρh_bound ζ t
            have hmt : (multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ) (Δη' ξ₀ ζ) -
                multFDerivCLM hfh_c1 Lh.coe_nonneg hDfh (zη' ξ₀) (Δη' ξ₀ ζ)) t =
                (fderiv ℝ fh (zη' ξ t) - fderiv ℝ fh (zη' ξ₀ t)) (Δη' ξ₀ ζ t) := by
              simp [multFDerivCLM_apply]
            rwa [hmt]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu hη'_nonneg hη'α) hmh (norm_nonneg _)
          (div_nonneg (by linarith) (sub_pos.2 hη'α).le))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg hεtilde_pos.le (norm_nonneg _)))
    rw [sub_apply, hres_id]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_varInvAt_le Ac Ah Ps hKc hc hKh hs hu hγ hγη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη'
        (zη' ξ))
      hLdiff_norm (norm_nonneg _) (inv_nonneg.2 (sub_pos.2 hθη').le))).trans_eq (by ring)
  have heq_half : (1 - θη')⁻¹ * (Mη' * εtilde) = ε / 2 := by
    dsimp only [εtilde]; field_simp [(sub_pos.2 hθη').ne', hMη'_pos.ne']
  linarith [hres_le, heq_half, half_lt_self hε]

end TwoScaleRegularityMain

section TwoScaleC1Main

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

/-- **Two-scale Banach-space `C¹` regularity of the fixed-point trajectory family**:
under `0 ≤ γ < η < η' < α` with both contraction constants `< 1` and globally `C¹`
nonlinearities with uniformly bounded derivatives, `ξ ↦ z_ξ^*` is `ContDiff ℝ 1` into
`ExpWeightedMap η' (Ec × Eh)`. -/
theorem contDiff_centerManifoldTrajectory (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (hθη : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
    (hθη' : max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η')) < 1) :
    ContDiff ℝ 1 (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
      (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη') := by
  have hhasFDeriv := hasFDerivAt_centerManifoldTrajectory_step Ac Ah Ps hKc hc hKh hs hu hγ hγη
    hηη' hη'α hfc_c1 hfh_c1 hDfc hDfh hθη hθη'
  have hcont := continuous_varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α hfc_c1 hfh_c1
    hDfc hDfh hθη hθη'
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun ξ ↦ (hhasFDeriv ξ).differentiableAt, ?_⟩
  rwa [show fderiv ℝ _ = fun ξ ↦ varDerivAt Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
    hfc_c1 hfh_c1 hDfc hDfh hθη'
    (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
      (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη' ξ) from
    funext fun ξ ↦ (hhasFDeriv ξ).fderiv]

/-- **Global `C¹` regularity of the center manifold graph map** `h : Ec → Eh`. -/
theorem contDiff_centerManifoldGraph (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (hθη : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
    (hθη' : max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η')) < 1) :
    ContDiff ℝ 1 (centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
      (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη') :=
  (((ContinuousLinearMap.snd ℝ Ec Eh).contDiff.comp
    (ExpWeightedMap.evalZeroCLM η' (Ec × Eh)).contDiff).comp
    (contDiff_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
      hfc_c1 hfh_c1 hDfc hDfh hθη hθη'))

/-- **Global invariance PDE** for the `C¹` center manifold graph map `h`:
`invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0` for every `x : Ec`. -/
theorem invarianceDefect_centerManifoldGraph_eq_zero (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
    (hAhPs : Commute Ah Ps)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ η η' α : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγη : γ < η) (hηη' : η < η') (hη'α : η' < α)
    (hfc_c1 : ContDiff ℝ 1 fc) (hfh_c1 : ContDiff ℝ 1 fh)
    (hDfc : ∀ w : Ec × Eh, ‖fderiv ℝ fc w‖ ≤ (Lc : ℝ))
    (hDfh : ∀ w : Ec × Eh, ‖fderiv ℝ fh w‖ ≤ (Lh : ℝ))
    (hθη : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
    (hθη' : max (Kc * (Lc : ℝ) / (η' - γ)) (2 * Kh * (Lh : ℝ) / (α - η')) < 1)
    (x : Ec) :
    invarianceDefect Ac Ah fc fh
      (centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη')
      (fderiv ℝ (centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc)
        (lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh) hθη') x) x = 0 := by
  have hfc := lipschitzWith_of_contDiff_one_norm_fderiv_le hfc_c1 hDfc
  have hfh := lipschitzWith_of_contDiff_one_norm_fderiv_le hfh_c1 hDfh
  have hh_c1 := contDiff_centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηη' hη'α
    hfc_c1 hfh_c1 hDfc hDfh hθη hθη'
  set z := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α hfc hfh
    hθη' x
  have hz0 : (z 0).1 = x := congrArg Prod.fst
    (centerManifoldTrajectory_apply_zero Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      hfc hfh hθη' x)
  rw [← hz0]
  exact invarianceDefect_eq_zero_of_hasDerivAt_mem_centerGraph
    (hasDerivAt_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
      hfc hfh hθη' x 0)
    (Filter.Eventually.of_forall
      (centerManifoldTrajectory_mem_centerGraph Ac Ah Ps hKc hc hKh hs hu hγ (hγη.trans hηη') hη'α
        hfc hfh hθη' hAhPs x))
    (hh_c1.differentiable one_ne_zero (z 0).1).hasFDerivAt

end TwoScaleC1Main

end Dynamics
