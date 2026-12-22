module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Smooth Bounded Domains as Lipschitz Domains, Subcritical Sobolev Embedding, and Approximation

This module bridges `TauCeti.PDE.IsSmoothBoundedDomain` on `EuclideanSpace ℝ (Fin N)` (`N ≥ 1`) to
Tau Ceti's Lipschitz-domain Sobolev machinery on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))`:

1. Coordinate splitting (`splitFirstCoordEquiv`): linear isometry equivalence identifying
   `EuclideanSpace ℝ (Fin N)` with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))` for `1 ≤ N`.
2. Lipschitz regularity (`isLipschitzDomainWith_image_of_isSmoothBoundedDomain`): every smooth
   bounded domain maps onto a Lipschitz domain of constant `1` via Householder alignment and the
   `C¹` inverse function theorem.
3. Global `W^{1,2}` extension and subcritical Sobolev embedding
   (`exists_extensionL_of_isSmoothBoundedDomain`, `exists_subcritical_sobolev_eLpNorm_le`):
   bounded linear `W^{1,2}(Ω) → W^{1,2}(ℝ^N)` extension and `W^{1,2}(Ω) ↪ L^s(Ω)` inequality for
   all finite `s` with `1/2 - 1/s < 1/N`.
4. Uniform-bound-preserving `C¹` approximation (`exists_seq_contDiff_bounded_tendsto_W1p`):
   clamped cutoff mollification approximating any `v ∈ W^{1,2}(Ω) ∩ L^∞(Ω)` in `W^{1,2}(Ω)` while
   preserving the uniform bound `|ψ j x| ≤ M`.

## Main declarations

* `TauCeti.PDE.splitFirstCoordEquiv`: linear isometry equivalence splitting off the first
  coordinate of `EuclideanSpace ℝ (Fin N)` (`1 ≤ N`).
* `TauCeti.PDE.isLipschitzDomainWith_image_of_isSmoothBoundedDomain`: every smooth bounded domain
  maps under `splitFirstCoordEquiv` to a Lipschitz domain with constant `1`.
* `TauCeti.PDE.exists_extensionL_of_isSmoothBoundedDomain`: bounded linear extension operator
  `W^{1,2}(Ω) → W^{1,2}(ℝ^N)` on any smooth bounded domain (`1 ≤ N`).
* `TauCeti.PDE.exists_subcritical_sobolev_eLpNorm_le`: subcritical Sobolev embedding
  `W^{1,2}(Ω) ↪ L^s(Ω)` on any smooth bounded domain (`1 ≤ N`) for finite `s` with
  `1/2 - 1/s < 1/N`.
* `TauCeti.PDE.exists_seq_contDiff_bounded_tendsto_W1p`: uniform-bound-preserving `C¹`
  approximation of bounded `W^{1,2}(Ω)` functions with a.e. value convergence and `L²` gradient
  convergence.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Real

namespace TauCeti.PDE

/-! ### Coordinate splitting and Householder reflection -/

/-- Linear isometry equivalence splitting off the first coordinate of `EuclideanSpace ℝ (Fin N)`
for `1 ≤ N`. Factors through `euclidSplitEquivOfOneLe`. -/
@[expose]
def splitFirstCoordEquiv {N : ℕ} (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
  euclidSplitEquivOfOneLe hN

/-- Applying `splitFirstCoordEquiv` splits off the `0`-th coordinate from the remaining
`N - 1` coordinates. -/
@[simp]
theorem splitFirstCoordEquiv_apply {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    splitFirstCoordEquiv hN x =
      WithLp.toLp 2 (x ⟨0, hN⟩, WithLp.toLp 2 fun i : Fin (N - 1) ↦ x ⟨i.val + 1, by omega⟩) :=
  euclidSplitEquivOfOneLe_apply hN x

/-- Coordinate evaluation of `(splitFirstCoordEquiv hN).symm`. -/
@[simp]
theorem splitFirstCoordEquiv_symm_apply {N : ℕ} (hN : 1 ≤ N)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) (j : Fin N) :
    (splitFirstCoordEquiv hN).symm p j =
      if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by omega⟩ :=
  euclidSplitEquivOfOneLe_symm_apply hN p j

/-- Householder reflection in a real inner product space sending one unit vector `u` to a distinct
unit vector `v`. -/
private def householderReflect {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : F} (huv : u ≠ v) : F ≃ₗᵢ[ℝ] F :=
  let w : F := u - v
  have hw : w ≠ 0 := sub_ne_zero.mpr huv
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let f : F → F := fun x ↦ x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp only [f]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm x w]
      field_simp [hw2]
      ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    dsimp only [f]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hc : 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) := by
      field_simp [hw2]
      ring
    rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toFun := f
    map_add' := fun x y ↦ by
      dsimp only [f]
      rw [inner_add_right, mul_add, add_div, add_smul]
      abel
    map_smul' := fun c x ↦ by
      simp only [f, RingHom.id_apply, real_inner_smul_right]
      have hsc : (2 * (c * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2) • w = c • ((2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w) := by
        rw [smul_smul]
        congr 1
        ring
      rw [hsc, ← smul_sub]
    invFun := f
    left_inv := hinv
    right_inv := hinv
    norm_map' := hnorm }

private lemma exists_linearIsometryEquiv_map {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : F ≃ₗᵢ[ℝ] F, R u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ F, by simp [huv]⟩
  · refine ⟨householderReflect huv, ?_⟩
    have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hw2 : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hinner : 2 * ⟪u - v, u⟫_ℝ = ‖u - v‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, hu, hv, real_inner_comm v u]
      ring
    change u - (2 * ⟪u - v, u⟫_ℝ / ‖u - v‖ ^ 2) • (u - v) = v
    rw [hinner, div_self hw2, one_smul, sub_sub_cancel]

/-! ### Smooth bounded domains are Lipschitz domains -/

private lemma isLipschitzDomainWith_of_smooth_chart {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ_open : IsOpen Ω)
    (hchart : ∀ y₀ ∈ frontier Ω,
      ∃ (V : Set (WithLp 2 (ℝ × E))) (φ : WithLp 2 (ℝ × E) → ℝ),
        IsOpen V ∧ y₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ y₀ = 0 ∧
          gradient φ y₀ ≠ 0 ∧ V ∩ Ω = V ∩ {y | φ y < 0}) :
    Ω.IsLipschitzDomainWith 1 := by
  let M := WithLp 2 (ℝ × E)
  refine TauCeti.isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero hΩ_open zero_lt_one ?_
  intro y₀ hy₀
  obtain ⟨V, φ, hV_open, hy₀V, hφ_cd, hφ0, hgrad_ne, hVΩ⟩ := hchart y₀ hy₀
  let g : M := gradient φ y₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hgrad_ne
  let ν : M := -(‖g‖⁻¹ • g)
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hg_pos.ne'
  let e₀ : M := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  obtain ⟨R, hRν⟩ := exists_linearIsometryEquiv_map hν_norm he₀_norm
  have hRg : R g = -(‖g‖ • e₀) := by
    have hg_eq : g = -(‖g‖ • ν) := by
      simp only [ν, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
    nth_rw 1 [hg_eq]
    rw [map_neg, map_smul, hRν]
  -- Rigid coordinate map `e y = R (y - y₀)` centred at `y₀`.
  let e : M ≃ᵃⁱ[ℝ] M := (AffineIsometryEquiv.vaddConst ℝ (-y₀)).trans R.toAffineIsometryEquiv
  have he_y₀ : e y₀ = 0 := by
    simp [e, vadd_eq_add]
  have he_symm_apply : ∀ z : M, e.symm z = R.symm z + y₀ := fun z ↦
    e.symm_apply_eq.mpr (by
      rw [show e (R.symm z + y₀) = R ((-y₀) + (R.symm z + y₀)) by simp [e, vadd_eq_add],
        add_left_comm, neg_add_cancel, add_zero, R.apply_symm_apply])
  have he_symm_zero : e.symm 0 = y₀ := by
    rw [he_symm_apply, map_zero, zero_add]
  -- Pull back `-φ` to the rigid coordinates.
  let F : M → ℝ := fun z ↦ -φ (e.symm z)
  have hF_cd : ContDiff ℝ ∞ F := by
    have he_cd : ContDiff ℝ ∞ (fun z : M ↦ R.symm z + y₀) :=
      R.symm.toContinuousLinearEquiv.contDiff.add contDiff_const
    have hFeq : F = fun z : M ↦ -φ (R.symm z + y₀) := funext fun z ↦ by simp [F, he_symm_apply]
    rw [hFeq]
    exact (hφ_cd.comp he_cd).neg
  have hF0 : F 0 = 0 := by simp [F, he_symm_zero, hφ0]
  have hF_fd0 : HasFDerivAt F (‖g‖ • WithLp.fstL 2 ℝ ℝ E) 0 := by
    have hφ_fd : HasFDerivAt φ (innerSL ℝ g) (e.symm 0) := by
      rw [he_symm_zero]
      have hdiff : DifferentiableAt ℝ φ y₀ := (hφ_cd.differentiable (by simp)) y₀
      have hfg : fderiv ℝ φ y₀ = innerSL ℝ g := by
        ext v
        simp [g, inner_gradient_left]
      rw [← hfg]
      exact hdiff.hasFDerivAt
    have hes_fd : HasFDerivAt (fun z : M ↦ e.symm z) (R.symm : M →L[ℝ] M) 0 := by
      have h := (R.symm : M →L[ℝ] M).hasFDerivAt (x := (0 : M)).add_const y₀
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ he_symm_apply z)
    have hcomp := (hφ_fd.comp (0 : M) hes_fd).neg
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    change -⟪g, R.symm v⟫_ℝ = ‖g‖ * v.fst
    have h1 : ⟪g, R.symm v⟫_ℝ = ⟪R g, v⟫_ℝ := by
      simpa using (R.inner_map_map g (R.symm v)).symm
    rw [h1, hRg, inner_neg_left, neg_neg, real_inner_smul_left]
    have he₀_inner : ⟪e₀, v⟫_ℝ = v.fst := by
      rw [WithLp.prod_inner_apply]
      simp [e₀]
    rw [he₀_inner]
  -- Apply the `C¹` inverse function theorem to `G(z) = (F(z), z.snd)`.
  let toM : (ℝ × E) ≃L[ℝ] M := (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv
  let G : M → M := fun z ↦ toM (F z, WithLp.sndL 2 ℝ ℝ E z)
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hG_cd : ContDiffAt ℝ 1 G 0 :=
    (toM.contDiff.of_le h1le).comp_contDiffAt 0
      ((hF_cd.of_le h1le).contDiffAt.prodMk
        ((WithLp.sndL 2 ℝ ℝ E).contDiff.of_le h1le).contDiffAt)
  let L : M ≃L[ℝ] M :=
    { toFun := fun v ↦ WithLp.toLp 2 (‖g‖ * v.fst, v.snd)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change ‖g‖ * (u.ofLp.1 + v.ofLp.1) = ‖g‖ * u.ofLp.1 + ‖g‖ * v.ofLp.1
          ring
        · rfl
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change ‖g‖ * (c * v.ofLp.1) = c * (‖g‖ * v.ofLp.1)
          ring
        · rfl
      invFun := fun w ↦ WithLp.toLp 2 (‖g‖⁻¹ * w.fst, w.snd)
      left_inv := fun v ↦ by
        apply WithLp.ofLp_injective 2; ext
        · simp [inv_mul_cancel_left₀ hg_pos.ne']
        · rfl
      right_inv := fun w ↦ by
        apply WithLp.ofLp_injective 2; ext
        · simp [mul_inv_cancel_left₀ hg_pos.ne']
        · rfl
      continuous_toFun := toM.continuous.comp
        ((continuous_const.mul (WithLp.fstL 2 ℝ ℝ E).continuous).prodMk
          (WithLp.sndL 2 ℝ ℝ E).continuous)
      continuous_invFun := toM.continuous.comp
        ((continuous_const.mul (WithLp.fstL 2 ℝ ℝ E).continuous).prodMk
          (WithLp.sndL 2 ℝ ℝ E).continuous) }
  have hG_fd : HasFDerivAt G (L : M →L[ℝ] M) 0 := by
    have hprod := hF_fd0.prodMk ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt (x := (0 : M)))
    have hcomp := (toM.hasFDerivAt (x := (F 0, WithLp.sndL 2 ℝ ℝ E 0))).comp (0 : M) hprod
    refine hcomp.congr_fderiv ?_
    ext v; rfl
  let hG_str : HasStrictFDerivAt G (L : M →L[ℝ] M) 0 := hG_cd.hasStrictFDerivAt hG_fd one_ne_zero
  let P : OpenPartialHomeomorph M M := hG_cd.toOpenPartialHomeomorph G hG_fd one_ne_zero
  have hG0 : G 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [G, toM, hF0]
  have hP0_tgt : (0 : M) ∈ P.target := by
    simpa [P, hG0] using hG_cd.image_mem_toOpenPartialHomeomorph_target hG_fd one_ne_zero
  have hPsymm_eq_inv : (P.symm : M → M) = hG_cd.localInverse hG_fd one_ne_zero := rfl
  have hPsymm0 : P.symm 0 = 0 := by
    rw [hPsymm_eq_inv]
    simpa [hG0] using hG_cd.localInverse_apply_image hG_fd one_ne_zero
  have hPsymm_cd : ContDiffAt ℝ 1 P.symm 0 := by
    rw [hPsymm_eq_inv]
    simpa [hG0] using hG_cd.to_localInverse hG_fd one_ne_zero
  have hPsymm_fd : HasFDerivAt P.symm (L.symm : M →L[ℝ] M) 0 := by
    rw [hPsymm_eq_inv]
    have h := hG_str.to_localInverse.hasFDerivAt
    simpa [ContDiffAt.localInverse, hG_str, hG0] using h
  -- Define the local boundary graph `ψ(y) = (P.symm (0, y)).fst`.
  let ι : E →L[ℝ] M := toM.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let ψ : E → ℝ := fun y ↦ WithLp.fstL 2 ℝ ℝ E (P.symm (ι y))
  have hψ0 : ψ 0 = 0 := by simp [ψ, map_zero, hPsymm0]
  have hψ_cd : ContDiffAt ℝ 1 ψ 0 :=
    ((WithLp.fstL 2 ℝ ℝ E).contDiff.of_le h1le).contDiffAt.comp 0
      ((by simpa [map_zero] using hPsymm_cd : ContDiffAt ℝ 1 P.symm (ι 0)).comp 0
        (ι.contDiff.of_le h1le).contDiffAt)
  have hψ_fderiv : fderiv ℝ ψ 0 = 0 := by
    have h1 : HasFDerivAt (fun z : M ↦ WithLp.fstL 2 ℝ ℝ E (P.symm z))
        ((WithLp.fstL 2 ℝ ℝ E).comp (L.symm : M →L[ℝ] M)) (ι 0) := by
      rw [map_zero]
      exact (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp (0 : M) hPsymm_fd
    have hfd : HasFDerivAt ψ
        (((WithLp.fstL 2 ℝ ℝ E).comp (L.symm : M →L[ℝ] M)).comp ι) 0 :=
      h1.comp (0 : E) ι.hasFDerivAt
    rw [hfd.fderiv]
    ext y
    change ‖g‖⁻¹ * 0 = 0
    ring
  -- Choose a small cylinder on which `e.symm z ∈ V` and `∂_t F > 0`.
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by simp)
  have hdF_cont : Continuous (fun z : M ↦ fderiv ℝ F z e₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous).comp
      ((hF_cd.of_le h1le).continuous_fderiv one_ne_zero)
  have hdF0 : 0 < fderiv ℝ F 0 e₀ := by
    rw [hF_fd0.fderiv]
    change 0 < ‖g‖ * 1
    linarith
  have hU_open : IsOpen ({z : M | 0 < fderiv ℝ F z e₀} ∩ (e.symm ⁻¹' V)) :=
    (isOpen_lt continuous_const hdF_cont).inter (hV_open.preimage e.symm.continuous)
  have h0U : (0 : M) ∈ {z : M | 0 < fderiv ℝ F z e₀} ∩ (e.symm ⁻¹' V) :=
    ⟨hdF0, by simpa [he_symm_zero] using hy₀V⟩
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let a : ℝ := r / 2
  have ha_pos : 0 < a := by positivity
  -- Shrink tangential radius `b` so `(0, y) ∈ P.target` and `|ψ y| < a` for `‖y‖ < b`.
  have hW_open : IsOpen (ι ⁻¹' P.target) := P.open_target.preimage ι.continuous
  have h0W : (0 : E) ∈ ι ⁻¹' P.target := by simpa [map_zero] using hP0_tgt
  obtain ⟨b₁, hb₁_pos, hb₁W⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  have hψ_cont0 : ContinuousAt ψ 0 := hψ_cd.continuousAt
  have hψ_ev : ∀ᶠ y in 𝓝 (0 : E), |ψ y| < a := by
    have hlt : ∀ᶠ t in 𝓝 (ψ 0), |t| < a := by
      rw [hψ0]
      exact (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using ha_pos)
    exact hψ_cont0.eventually hlt
  obtain ⟨b₂, hb₂_pos, hb₂_lt⟩ := Metric.eventually_nhds_iff_ball.mp hψ_ev
  let b : ℝ := min a (min b₁ b₂)
  have hb_pos : 0 < b := lt_min ha_pos (lt_min hb₁_pos hb₂_pos)
  refine ⟨e, ψ, a, b, he_y₀, ha_pos, hb_pos, hψ0, hψ_cd, hψ_fderiv, ?_⟩
  intro z hz
  rw [TauCeti.mem_normalCylinder] at hz
  have hcyl_U : ∀ s ∈ Ioo (-a) a,
      WithLp.toLp 2 (s, z.snd) ∈ {w : M | 0 < fderiv ℝ F w e₀} ∩ (e.symm ⁻¹' V) := by
    intro s hs
    apply hrU
    rw [mem_ball_zero_iff]
    have hnorm_sq : ‖WithLp.toLp 2 (s, z.snd)‖ ^ 2 = s ^ 2 + ‖z.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hs_abs : |s| < a := abs_lt.mpr hs
    have hy_lt : ‖z.snd‖ < a := hz.2.2.trans_le (min_le_left _ _)
    have hlt_sq : ‖WithLp.toLp 2 (s, z.snd)‖ ^ 2 < r ^ 2 := by
      rw [hnorm_sq]
      have h1 : s ^ 2 < a ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg s]) hs_abs
      have h2 : ‖z.snd‖ ^ 2 < a ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z.snd]) hy_lt
      nlinarith [show a = r / 2 from rfl, hr_pos]
    nlinarith [norm_nonneg (WithLp.toLp 2 (s, z.snd)), hr_pos]
  -- Membership of `z` in `e.symm ⁻¹' V`.
  have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := by
    apply WithLp.ofLp_injective 2; rfl
  have hzV : e.symm z ∈ V := by
    rw [hz_eq]
    exact (hcyl_U z.fst ⟨hz.1, hz.2.1⟩).2
  have hmem_iff : e.symm z ∈ Ω ↔ 0 < F z := by
    have h1 : e.symm z ∈ V ∩ Ω ↔ e.symm z ∈ V ∩ {y | φ y < 0} := by rw [hVΩ]
    simp only [mem_inter_iff, hzV, true_and] at h1
    change e.symm z ∈ Ω ↔ φ (e.symm z) < 0 at h1
    simp only [F, neg_pos, h1]
  -- `P.symm (0, z.snd) = (ψ z.snd, z.snd)` and `F (ψ z.snd, z.snd) = 0`.
  have hy_tgt : ι z.snd ∈ P.target :=
    hb₁W (mem_ball_zero_iff.mpr (hz.2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hG_inv : G (P.symm (ι z.snd)) = ι z.snd := P.right_inv hy_tgt
  have hPsymm_eq : P.symm (ι z.snd) = WithLp.toLp 2 (ψ z.snd, z.snd) := by
    apply WithLp.ofLp_injective 2
    ext
    · rfl
    · have hsnd := congrArg (WithLp.sndL 2 ℝ ℝ E) hG_inv
      simpa [G, toM, ι] using hsnd
  have hF_zero_at_ψ : F (WithLp.toLp 2 (ψ z.snd, z.snd)) = 0 := by
    have hfst := congrArg (WithLp.fstL 2 ℝ ℝ E) hG_inv
    rw [hPsymm_eq] at hfst
    exact hfst
  have hψ_mem : ψ z.snd ∈ Ioo (-a) a :=
    abs_lt.mp (hb₂_lt z.snd (mem_ball_zero_iff.mpr
      (hz.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))
  -- `s ↦ F (s, z.snd)` is strictly increasing on `(-a, a)`.
  let line : ℝ → M := fun s ↦ WithLp.toLp 2 (s, z.snd)
  have hline_deriv : ∀ s : ℝ, HasDerivAt line e₀ s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t, z.snd)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z.snd)
    exact (toM.hasFDerivAt (x := (s, z.snd))).comp_hasDerivAt s h1
  have hf_strict : StrictMonoOn (fun s ↦ F (line s)) (Ioo (-a) a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-a) a) ?_ ?_
    · exact ((hF_cd.continuous).comp (toM.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn
    · intro s hs
      rw [interior_Ioo] at hs
      have hd : HasDerivAt (fun t ↦ F (line t)) (fderiv ℝ F (line s) e₀) s :=
        (hF_diff (line s)).hasFDerivAt.comp_hasDerivAt s (hline_deriv s)
      rw [hd.deriv]
      exact (hcyl_U s hs).1
  rw [hmem_iff, hz_eq, ← hF_zero_at_ψ]
  exact ⟨fun hlt ↦ (hf_strict.lt_iff_lt hψ_mem ⟨hz.1, hz.2.1⟩).mp hlt,
    fun hlt ↦ hf_strict hψ_mem ⟨hz.1, hz.2.1⟩ hlt⟩

/-- The image of a smooth bounded domain in `EuclideanSpace ℝ (Fin N)` (`N ≥ 1`) under
`splitFirstCoordEquiv` is a Lipschitz domain with constant `1`. -/
theorem isLipschitzDomainWith_image_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothBoundedDomain Ω) :
    (splitFirstCoordEquiv hN '' Ω).IsLipschitzDomainWith 1 := by
  obtain ⟨hΩ_open, -, hΩ_bdry⟩ := isSmoothBoundedDomain_iff.mp hΩ
  let eN := splitFirstCoordEquiv hN
  have hopen : IsOpen (eN '' Ω) := eN.toHomeomorph.isOpenMap Ω hΩ_open
  refine isLipschitzDomainWith_of_smooth_chart hopen ?_
  intro y₀ hy₀
  have hx₀ : eN.symm y₀ ∈ frontier Ω := by
    have hfr : frontier (eN '' Ω) = eN '' frontier Ω := eN.toHomeomorph.image_frontier Ω ▸ rfl
    rw [hfr] at hy₀
    rcases hy₀ with ⟨x, hx, rfl⟩
    simpa using hx
  obtain ⟨V, φ, hV_open, hx₀V, hφ_cd, hφ0, hgrad_ne, hVΩ⟩ := hΩ_bdry (eN.symm y₀) hx₀
  refine ⟨eN '' V, fun y ↦ φ (eN.symm y), eN.toHomeomorph.isOpenMap V hV_open,
    ⟨eN.symm y₀, hx₀V, eN.apply_symm_apply y₀⟩,
    hφ_cd.comp eN.symm.toContinuousLinearEquiv.contDiff, by simpa using hφ0, ?_, ?_⟩
  · -- Nonvanishing gradient after linear isometry transport.
    intro hzero
    have hdiff_φ : DifferentiableAt ℝ φ (eN.symm y₀) := (hφ_cd.differentiable (by simp)) _
    have hfd_comp : HasFDerivAt (fun y ↦ φ (eN.symm y))
        ((fderiv ℝ φ (eN.symm y₀)).comp (eN.symm : _ →L[ℝ] _)) y₀ :=
      hdiff_φ.hasFDerivAt.comp y₀ eN.symm.toContinuousLinearMap.hasFDerivAt
    have hfg : fderiv ℝ (fun y ↦ φ (eN.symm y)) y₀ = 0 := by
      ext v
      rw [← inner_gradient_left, hzero, inner_zero_left, zero_apply]
    rw [hfd_comp.fderiv] at hfg
    apply hgrad_ne
    have hinner0 : ⟪gradient φ (eN.symm y₀), gradient φ (eN.symm y₀)⟫_ℝ = 0 := by
      have h1 := congrArg (fun L ↦ L (eN (gradient φ (eN.symm y₀)))) hfg
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1
      change fderiv ℝ φ (eN.symm y₀) (eN.symm (eN (gradient φ (eN.symm y₀)))) = 0 at h1
      rw [eN.symm_apply_apply, ← inner_gradient_left] at h1
      exact h1
    exact inner_self_eq_zero.mp hinner0
  · ext y
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hxV, rfl⟩, ⟨x', hx'Ω, hx'eq⟩⟩
      have hxx' : x' = x := eN.injective hx'eq
      rw [hxx'] at hx'Ω
      have hx_in : x ∈ V ∩ {z | φ z < 0} := hVΩ ▸ ⟨hxV, hx'Ω⟩
      exact ⟨⟨x, hxV, rfl⟩, by simpa using hx_in.2⟩
    · rintro ⟨⟨x, hxV, rfl⟩, hφx⟩
      have hx_in : x ∈ V ∩ Ω := hVΩ.symm ▸ ⟨hxV, by simpa using hφx⟩
      exact ⟨⟨x, hxV, rfl⟩, ⟨x, hx_in.2, rfl⟩⟩

/-! ### Subcritical Sobolev embedding and global extension on smooth bounded domains -/

/-- Bounded linear extension `W^{1,2}(Ω) → W^{1,2}(ℝ^N)` on any smooth bounded domain (`N ≥ 1`). -/
theorem exists_extensionL_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ T : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2,
      (TauCeti.W1p.restrictL le_top).comp T =
        ContinuousLinearMap.id ℝ (TauCeti.W1p volume Ω 2) := by
  let eN := splitFirstCoordEquiv hN
  let M := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))
  let Ω' : Opens M := ⟨eN '' (Ω : Set _), eN.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'_lip : (Ω' : Set M).IsLipschitzDomainWith 1 :=
    isLipschitzDomainWith_image_of_isSmoothBoundedDomain hN hΩ
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set M) :=
    eN.lipschitzWith.isBounded_image (isSmoothBoundedDomain_iff.mp hΩ).2.1
  obtain ⟨T', hT'⟩ :=
    TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith (p := 2) hΩ'_lip hΩ'_bdd
  have hpre1 : (Ω' : Set M) = eN.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set _) := by
    ext y
    simp only [Ω', mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨eN.symm y, hy, eN.apply_symm_apply y⟩⟩
  have hpre2 : ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) =
      eN.toAffineIsometryEquiv ⁻¹' ((⊤ : Opens M) : Set M) := by simp
  let C1 := TauCeti.W1p.compAffineIsometryEquivL (p := 2) eN.symm.toAffineIsometryEquiv hpre1
  let C2 := TauCeti.W1p.compAffineIsometryEquivL (p := 2) eN.toAffineIsometryEquiv hpre2
  refine ⟨C2.comp (T'.comp C1), ?_⟩
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have hresT' : TauCeti.W1p.restrictL le_top (T' (C1 u)) = C1 u := by
    simpa using congrArg (· (C1 u)) hT'.1
  have hmp : MeasurePreserving eN (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set M)) := by
    have hpre_Ω : (Ω : Set _) = eN ⁻¹' (Ω' : Set M) := by
      ext x
      change x ∈ (Ω : Set _) ↔ eN x ∈ eN '' (Ω : Set _)
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hx'eq⟩ ↦ eN.injective hx'eq ▸ hx'⟩
    rw [hpre_Ω]
    exact eN.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hmono : ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ae (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)) :=
    ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) le_rfl)
  filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (C2 (T' (C1 u))),
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae eN.toAffineIsometryEquiv hpre2
      (T' (C1 u))).filter_mono hmono,
    hmp.quasiMeasurePreserving.ae
      (TauCeti.W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (T' (C1 u))),
    hmp.quasiMeasurePreserving.ae
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae eN.symm.toAffineIsometryEquiv hpre1 u)]
    with x h1 h2 h3 h4
  rw [h1, h2]
  change TauCeti.W1p.value (T' (C1 u)) (eN x) = TauCeti.W1p.value u x
  rw [← h3, hresT', h4]
  simp

/-- Subcritical Sobolev inequality `‖u‖_{L^s(Ω)} ≤ C ‖u‖_{W^{1,2}(Ω)}` on any smooth bounded
domain `Ω ⊂ ℝ^N` (`N ≥ 1`) for every finite `s` with `1/2 - 1/s < 1/N`. -/
theorem exists_subcritical_sobolev_eLpNorm_le {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {s : ℝ≥0∞} (hs : s ≠ (∞ : ℝ≥0∞)) (hgap : (2 : ℝ≥0∞)⁻¹ < s⁻¹ + (N : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : TauCeti.W1p volume Ω 2,
      eLpNorm (TauCeti.W1p.value u) s (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
        C * ‖u‖ₑ := by
  let eN := splitFirstCoordEquiv hN
  let M := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))
  let Ω' : Opens M := ⟨eN '' (Ω : Set _), eN.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'_lip : (Ω' : Set M).IsLipschitzDomainWith 1 :=
    isLipschitzDomainWith_image_of_isSmoothBoundedDomain hN hΩ
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set M) :=
    eN.lipschitzWith.isBounded_image (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hdim : Module.finrank ℝ M = N := by
    rw [← eN.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hgap' : (2 : ℝ≥0∞)⁻¹ < s⁻¹ + (Module.finrank ℝ M : ℝ≥0∞)⁻¹ := by
    rwa [hdim]
  obtain ⟨C, hC⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
    (Ω := Ω') (p := 2) hs hgap' hΩ'_lip hΩ'_bdd
  have hpre1 : (Ω' : Set M) = eN.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set _) := by
    ext y
    simp only [Ω', mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨eN.symm y, hy, eN.apply_symm_apply y⟩⟩
  let C1 := TauCeti.W1p.compAffineIsometryEquivL (p := 2) eN.symm.toAffineIsometryEquiv hpre1
  have hmp :
      MeasurePreserving eN.symm (volume.restrict (Ω' : Set M)) (volume.restrict (Ω : Set _)) :=
    hpre1 ▸ eN.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  refine ⟨C, fun u ↦ ?_⟩
  have heq_lp : eLpNorm (TauCeti.W1p.value u) s (volume.restrict (Ω : Set _)) =
      eLpNorm (TauCeti.W1p.value (C1 u)) s (volume.restrict (Ω' : Set M)) := by
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (TauCeti.W1p.value u)) hmp]
    exact eLpNorm_congr_ae (TauCeti.W1p.value_compAffineIsometryEquivL_ae
      eN.symm.toAffineIsometryEquiv hpre1 u).symm
  rw [heq_lp]
  refine (hC (C1 u)).trans ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ u)

/-! ### Uniformly bounded smooth approximation in `W^{1,2}(Ω)` -/

private lemma two_ne_top_ennreal : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top

/-- Pointwise clamping identity `r - (r - M)⁺ + (-r - M)⁺ = max (-M) (min M r)` for `M ≥ 0`. -/
private lemma clamp_eq_sub_posPart_add {r M : ℝ} (hM : 0 ≤ M) :
    r - max (r - M) 0 + max (-r - M) 0 = max (-M) (min M r) := by
  rcases le_total r M with hrM | hMr
  · rcases le_total (-M) r with hMr' | hrM'
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right hrM,
        max_eq_right hMr']; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right hrM,
        max_eq_left hrM']; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left hMr,
      max_eq_right (by linarith)]; ring

/-- Clamping a whole-space extension of a bounded `W^{1,2}(Ω)` function preserves its restriction
to `Ω` and keeps `|w| ≤ M` a.e. on `ℝ^N`. -/
private lemma exists_clamped_extension {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p volume Ω 2) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value v x| ≤ M) :
    ∃ w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2,
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) w = v ∧
      (∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
        |TauCeti.W1p.value w x| ≤ M) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨T, hT⟩ := exists_extensionL_of_isSmoothBoundedDomain hN hΩ
  have hTv_res : TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (T v) = v := by
    simpa using congrArg (· v) hT
  let u := T v
  let p₁ := TauCeti.W1p.posPartAbove two_ne_top_ennreal hM u
  let p₂ := TauCeti.W1p.posPartAbove two_ne_top_ennreal hM (-u)
  let w : TauCeti.W1p volume (⊤ : Opens E) 2 := u - p₁ + p₂
  have hneg_ae : (TauCeti.W1p.value (-u) : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ -(TauCeti.W1p.value u x) := by
    rw [map_neg]
    exact Lp.coeFn_neg (TauCeti.W1p.value u)
  have hp₂_ae : (TauCeti.W1p.value p₂ : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ max (-TauCeti.W1p.value u x - M) 0 := by
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae two_ne_top_ennreal hM (-u),
      hneg_ae] with x h1 h2
    rw [h1, h2]
  have hw_val : (TauCeti.W1p.value w : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ max (-M) (min M (TauCeti.W1p.value u x)) := by
    have hval_eq : TauCeti.W1p.value w =
        TauCeti.W1p.value u - TauCeti.W1p.value p₁ + TauCeti.W1p.value p₂ := by
      simp only [w, map_add, map_sub]
    rw [hval_eq]
    filter_upwards [
      Lp.coeFn_add (TauCeti.W1p.value u - TauCeti.W1p.value p₁) (TauCeti.W1p.value p₂),
      Lp.coeFn_sub (TauCeti.W1p.value u) (TauCeti.W1p.value p₁),
      TauCeti.W1p.value_posPartAbove_ae two_ne_top_ennreal hM u, hp₂_ae] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4]
    exact clamp_eq_sub_posPart_add hM
  refine ⟨w, ?_, ?_⟩
  · apply TauCeti.W1p.ext_value
    apply Lp.ext
    have hmono : ae (volume.restrict (Ω : Set E)) ≤ ae (volume.restrict ((⊤ : Opens E) : Set E)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) le_rfl)
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w,
      hw_val.filter_mono hmono,
      TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u, hv] with x h1 h2 h3 h4
    rw [h1, h2, ← h3, hTv_res]
    have habs := abs_le.mp (show |TauCeti.W1p.value v x| ≤ M from h4)
    rw [min_eq_right habs.2, max_eq_right habs.1]
  · filter_upwards [hw_val] with x hx
    rw [hx, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Clamping and compactly cutting off a whole-space extension of a bounded `W^{1,2}(Ω)`
function preserves its restriction to `Ω`, keeps `|w'| ≤ M` a.e., and makes its jet vanish outside
a compact ball `K`. -/
private lemma exists_clamped_cutoff_extension {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p volume Ω 2) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value v x| ≤ M) :
    ∃ (w' : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2)
      (K : Set (EuclideanSpace ℝ (Fin N))),
      IsCompact K ∧
      TauCeti.W1p.restrictL le_top w' = v ∧
      (∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
        |TauCeti.W1p.value w' x| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
        x ∉ K → (w' : TauCeti.Sobolev1JetLp volume (⊤ : Opens _) 2) x = 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨w, hw_res, hw_bdd⟩ := exists_clamped_extension hN hΩ v hM hv
  -- Multiply by a smooth bump `χ` equal to `1` on `Ω` and supported in `closedBall 0 (R₀ + 1)`.
  obtain ⟨R, hRΩ⟩ := (isSmoothBoundedDomain_iff.mp hΩ).2.1.subset_ball (0 : E)
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := by positivity
  let χ : ContDiffBump (0 : E) :=
    { rIn := R₀
      rOut := R₀ + 1
      rIn_pos := hR₀_pos
      rIn_lt_rOut := by linarith }
  have hχ_cd : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  obtain ⟨B, hB0, hBval, hBgrad⟩ :=
    (hχ_cd.of_le h1le).exists_abs_le_and_norm_gradient_le χ.hasCompactSupport
  let w' : TauCeti.W1p volume (⊤ : Opens E) 2 :=
    TauCeti.W1p.contDiffSMul (χ : E → ℝ) hχ_cd hB0 (fun x _ ↦ hBval x) (fun x _ ↦ hBgrad x) w
  refine ⟨w', closedBall 0 (R₀ + 1), isCompact_closedBall 0 (R₀ + 1), ?_, ?_, ?_⟩
  · rw [← hw_res]
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    have hmono : ae (volume.restrict (Ω : Set E)) ≤ ae (volume.restrict ((⊤ : Opens E) : Set E)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w',
      TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w,
      (TauCeti.W1p.value_contDiffSMul_ae hχ_cd hB0 (fun x _ ↦ hBval x)
        (fun x _ ↦ hBgrad x) w).filter_mono hmono,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hxΩ
    rw [h1, h3, h2]
    have hx_ball : x ∈ closedBall (0 : E) χ.rIn :=
      Metric.ball_subset_closedBall ((ball_subset_ball (le_max_left R 1)) (hRΩ hxΩ))
    rw [χ.one_of_mem_closedBall hx_ball, one_smul]
  · filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hχ_cd hB0 (fun x _ ↦ hBval x)
      (fun x _ ↦ hBgrad x) w, hw_bdd] with x h1 h2
    rw [h1, smul_eq_mul, abs_mul, abs_of_nonneg χ.nonneg]
    calc χ x * |TauCeti.W1p.value w x| ≤ 1 * M :=
          mul_le_mul χ.le_one h2 (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  · filter_upwards [TauCeti.W1p.value_apply_ae w', TauCeti.W1p.gradient_apply_ae w',
      TauCeti.W1p.value_contDiffSMul_ae hχ_cd hB0 (fun x _ ↦ hBval x) (fun x _ ↦ hBgrad x) w,
      TauCeti.W1p.gradient_contDiffSMul_ae hχ_cd hB0 (fun x _ ↦ hBval x) (fun x _ ↦ hBgrad x) w]
      with x hv' hg' hvs hgs hxK
    have hnotmem : x ∉ tsupport (χ : E → ℝ) := by
      rwa [χ.tsupport_eq]
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnotmem
    have hgrad0 : ∇ (χ : E → ℝ) x = 0 :=
      ((hasGradientAt_const (𝕜 := ℝ) (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hnotmem)).gradient
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ((w' : TauCeti.Sobolev1JetLp volume (⊤ : Opens E) 2) x).fst = 0
      rw [← hv', hvs, hχ0, zero_smul]
    · change ((w' : TauCeti.Sobolev1JetLp volume (⊤ : Opens E) 2) x).snd = 0
      rw [← hg', hgs, hχ0, hgrad0, zero_smul, smul_zero, add_zero]

/-- If a test function `Φ` represents the mollification of a `W^{1,2}(ℝ^N)` function bounded a.e.
by `M ≥ 0`, then `|Φ x| ≤ M` holds everywhere on `ℝ^N`. -/
private lemma testFunction_abs_le_of_normedBumpL {N : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)))
    {w' : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2}
    {Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)}
    (hΦ : TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2 Φ =
      TauCeti.W1p.normedBumpL two_ne_top_ennreal φ w')
    {M : ℝ} (hM : 0 ≤ M)
    (hw'_bdd : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
      |TauCeti.W1p.value w' x| ≤ M) :
    ∀ x, |(Φ : EuclideanSpace ℝ (Fin N) → ℝ) x| ≤ M := by
  let E := EuclideanSpace ℝ (Fin N)
  let f : E → ℝ := fun x ↦ max (-M) (min M (TauCeti.W1p.value w' x))
  have hf_ae : (TauCeti.W1p.value w' : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] f := by
    filter_upwards [hw'_bdd] with x hx
    have habs := abs_le.mp (show |TauCeti.W1p.value w' x| ≤ M from hx)
    simp [f, min_eq_right habs.2, max_eq_right habs.1]
  have hf_mem : MemLp f 2 (volume.restrict ((⊤ : Opens E) : Set E)) :=
    (Lp.memLp (TauCeti.W1p.value w')).ae_eq hf_ae
  have hf_mem_vol : MemLp f 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf_mem
  have hf_toLp : hf_mem.toLp f = TauCeti.W1p.value w' := by
    apply Lp.ext
    exact hf_mem.coeFn_toLp.trans hf_ae.symm
  have hΦ_conv : (Φ : E → ℝ) =ᵐ[volume]
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    have hΦ_eq : TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 Φ) =
        TauCeti.normedBumpLp two_ne_top_ennreal φ
          (volume.restrict ((⊤ : Opens E) : Set E)) (hf_mem.toLp f) := by
      rw [hΦ, TauCeti.W1p.value_normedBumpL, hf_toLp]
    have h1 := TauCeti.normedBumpLp_ae_eq_convolution two_ne_top_ennreal φ hf_mem
    rw [← hΦ_eq] at h1
    have h1_vol : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 Φ) :
        E → ℝ) =ᵐ[volume] φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1
    have h2 : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 Φ) :
        E → ℝ) =ᵐ[volume] (Φ : E → ℝ) :=
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) Φ
    exact h2.symm.trans h1_vol
  have hΦ_ae_le : ∀ᵐ x ∂volume, |(Φ : E → ℝ) x| ≤ M := by
    filter_upwards [hΦ_conv] with x hx
    rw [hx]
    change |∫ t, φ.normed volume t * f (x - t)| ≤ M
    have hf_pt : ∀ y, |f y| ≤ M := fun y ↦ abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hint_dom : Integrable (fun t ↦ φ.normed volume t * M) volume :=
      φ.integrable_normed.mul_const M
    have hint_fg : Integrable (fun t ↦ φ.normed volume t * f (x - t)) volume := by
      refine hint_dom.mono'
        (φ.continuous_normed.aestronglyMeasurable.mul
          (hf_mem_vol.aestronglyMeasurable.comp_measurePreserving
            (Measure.measurePreserving_sub_left volume x))) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hf_pt (x - t)) (φ.nonneg_normed t)
    calc |∫ t, φ.normed volume t * f (x - t)|
        ≤ ∫ t, |φ.normed volume t * f (x - t)| := abs_integral_le_integral_abs
      _ ≤ ∫ t, φ.normed volume t * M := by
          refine integral_mono hint_fg.abs hint_dom fun t ↦ ?_
          rw [abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hf_pt (x - t)) (φ.nonneg_normed t)
      _ = (∫ t, φ.normed volume t) * M := integral_mul_const M _
      _ = M := by rw [φ.integral_normed, one_mul]
  intro x
  by_contra hlt
  push Not at hlt
  have hopen_bad : IsOpen {y : E | M < |(Φ : E → ℝ) y|} :=
    isOpen_lt continuous_const Φ.contDiff.continuous.abs
  have hpos_bad : 0 < volume {y : E | M < |(Φ : E → ℝ) y|} :=
    hopen_bad.measure_pos volume ⟨x, hlt⟩
  have hzero_bad : volume {y : E | M < |(Φ : E → ℝ) y|} = 0 := by
    have hcompl : {y : E | M < |(Φ : E → ℝ) y|} = {y : E | |(Φ : E → ℝ) y| ≤ M}ᶜ := by
      ext y; simp [not_le]
    rw [hcompl]
    exact ae_iff.mp hΦ_ae_le
  exact hpos_bad.ne' hzero_bad

private lemma value_restrictL_ofTestFunction_ae {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2}
    {Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)}
    (hΦ : TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens _) 2 Φ = w) :
    (TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) w) : _ → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] (Φ : _ → ℝ) := by
  subst hΦ
  have hmono : ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ ae volume :=
    ae_mono (Measure.restrict_le_self (s := (Ω : Set (EuclideanSpace ℝ (Fin N)))))
  filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens _) 2 Φ),
    (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) Φ).filter_mono hmono]
    with x h1 h2
  exact h1.trans h2

private lemma gradient_restrictL_ofTestFunction_ae {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2}
    {Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)}
    (hΦ : TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens _) 2 Φ = w) :
    (TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) w) : _ → _)
      =ᵐ[volume.restrict (Ω : Set _)] ∇ (Φ : _ → ℝ) := by
  subst hΦ
  have hmono : ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ ae volume :=
    ae_mono (Measure.restrict_le_self (s := (Ω : Set (EuclideanSpace ℝ (Fin N)))))
  filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens _) 2 Φ),
    (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) Φ).filter_mono hmono]
    with x h1 h2
  exact h1.trans h2

/-- Every `v ∈ W^{1,2}(Ω)` with `|v| ≤ M` (`M ≥ 0`) a.e. on a smooth bounded domain `Ω ⊂ ℝ^N`
(`N ≥ 1`) is approximated by a sequence of `C¹` functions `ψ j : ℝ^N → ℝ` satisfying `|ψ j x| ≤ M`
everywhere on `ℝ^N`, `ψ j → v` a.e. on `Ω`, and `∇(ψ j) → ∇v` in `L²(Ω)`. -/
theorem exists_seq_contDiff_bounded_tendsto_W1p {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p volume Ω 2) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value v x| ≤ M) :
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, ContDiff ℝ 1 (ψ j)) ∧
      (∀ j x, |ψ j x| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        Tendsto (fun j ↦ ψ j x) atTop (𝓝 (TauCeti.W1p.value v x))) ∧
      Tendsto (fun j ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ ^ 2) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨w', K, hK, hw'_res, hw'_bdd, hw'_supp⟩ :=
    exists_clamped_cutoff_extension hN hΩ v hM hv
  let φ : ℕ → ContDiffBump (0 : E) := fun n ↦
    { rIn := 1 / (2 * (n + 1 : ℝ))
      rOut := 1 / (n + 1 : ℝ)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < n + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]
        linarith }
  have hφ_rOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let u_top : ℕ → TauCeti.W1p volume (⊤ : Opens E) 2 :=
    fun n ↦ TauCeti.W1p.normedBumpL two_ne_top_ennreal (φ n) w'
  let u_Ω : ℕ → TauCeti.W1p volume Ω 2 :=
    fun n ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (u_top n)
  have hconv_Ω : Tendsto u_Ω atTop (𝓝 v) := by
    rw [← hw'_res]
    exact (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto w' |>.comp
      (TauCeti.W1p.tendsto_normedBumpL two_ne_top_ennreal hφ_rOut w')
  choose Φ hΦ using fun n ↦
    TauCeti.W1p.normedBumpL_mem_range_of_ae_eq_zero two_ne_top_ennreal (φ n) hK hw'_supp
  have hval_conv : Tendsto (fun n ↦ TauCeti.W1p.value (u_Ω n)) atTop (𝓝 (TauCeti.W1p.value v)) :=
    (TauCeti.W1p.value.continuous.tendsto v).comp hconv_Ω
  obtain ⟨ns, hns, hae_val⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hval_conv).exists_seq_tendsto_ae
  have hgrad_conv :
      Tendsto (fun j ↦ TauCeti.W1p.gradient (u_Ω (ns j))) atTop (𝓝 (TauCeti.W1p.gradient v)) :=
    ((TauCeti.W1p.gradient.continuous.tendsto v).comp hconv_Ω).comp hns.tendsto_atTop
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  refine ⟨fun j ↦ (Φ (ns j) : E → ℝ),
    fun j ↦ (Φ (ns j)).contDiff.of_le h1le,
    fun j x ↦ testFunction_abs_le_of_normedBumpL (φ (ns j)) (hΦ (ns j)) hM hw'_bdd x, ?_, ?_⟩
  · have hall : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ j,
        TauCeti.W1p.value (u_Ω (ns j)) x = (Φ (ns j) : E → ℝ) x :=
      ae_all_iff.mpr fun j ↦ value_restrictL_ofTestFunction_ae (hΦ (ns j))
    filter_upwards [hae_val, hall] with x hlim heq
    exact hlim.congr fun j ↦ heq j
  · have hnorm_sq : Tendsto (fun j ↦ ‖TauCeti.W1p.gradient (u_Ω (ns j)) -
        TauCeti.W1p.gradient v‖ ^ 2) atTop (𝓝 0) := by
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hgrad_conv
      simpa [Function.comp_def] using (continuous_pow 2).continuousAt.tendsto.comp h0
    refine hnorm_sq.congr fun j ↦ ?_
    set g_j := TauCeti.W1p.gradient (u_Ω (ns j))
    have hL2 : ‖g_j - TauCeti.W1p.gradient v‖ ^ 2 =
        ∫ x in (Ω : Set E), ‖(g_j - TauCeti.W1p.gradient v) x‖ ^ 2 := by
      have h1 := L2.inner_def (𝕜 := ℝ) (g_j - TauCeti.W1p.gradient v) (g_j - TauCeti.W1p.gradient v)
      simpa only [real_inner_self_eq_norm_sq] using h1
    rw [hL2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g_j (TauCeti.W1p.gradient v),
      gradient_restrictL_ofTestFunction_ae (Ω := Ω) (hΦ (ns j))] with x h1 h2
    rw [h1, Pi.sub_apply, h2]

end TauCeti.PDE
