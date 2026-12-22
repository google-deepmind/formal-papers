module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiLimit

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Distributional Change-of-Variables IBP and Base-Case Stoilow Factorization

This module establishes the Wirtinger CLM composition/cofactor algebra, the distributional `∂̄`
change-of-variables integration-by-parts identity for smooth and uniformly approximated Beltrami
homeomorphisms, and base-case Stoilow factorization:

- `Complex.wirtingerCLM`, `Complex.wirtingerBarCLM`, `Complex.wirtingerCLM_comp`,
  `Complex.wirtingerBarCLM_comp`, `Complex.complexJacobian_mul_wirtingerBarCLM_comp_symm`.
- `Complex.integral_conjWirtinger_comp_symm_of_contDiff`: exact distributional `∂̄` pairing of
  `G ∘ g⁻¹` for a `C¹` orientation-preserving diffeomorphism `g` and `G` with weak derivative `DG`.
- `Complex.integral_conjWirtinger_comp_symm_of_approx`: limit IBP identity for uniform
  approximations `gs n → g` (`(gs n).symm → g.symm`) with `L^p` (`p ≥ 2`) derivative convergence
  and `G ∈ C(U) ∩ W^{1,2}_loc(U)`.
- `Complex.stoilow_base_case`: Weyl's lemma deduction that `G ∘ g⁻¹` is holomorphic on `g '' U`
  when `G` and `g` share the same Beltrami coefficient `ν` a.e. on `U`.
-/

public section

noncomputable section

namespace Complex

open MeasureTheory Metric Set Filter TopologicalSpace Bornology
open scoped ComplexConjugate Topology ENNReal NNReal Real ContDiff Distributions

/-! ### Section 3: Wirtinger CLM algebra and distributional change-of-variables IBP -/

section FundamentalIBP

/-- Complex Wirtinger `∂` component of an `ℝ`-linear map `L : ℂ →L[ℝ] ℂ`. -/
@[expose] def wirtingerCLM (L : ℂ →L[ℝ] ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (L 1 - I * L I)

/-- Complex Wirtinger `∂̄` component of an `ℝ`-linear map `L : ℂ →L[ℝ] ℂ`. -/
@[expose] def wirtingerBarCLM (L : ℂ →L[ℝ] ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (L 1 + I * L I)

lemma wirtingerCLM_apply (L : ℂ →L[ℝ] ℂ) :
    wirtingerCLM L = (2 : ℂ)⁻¹ * (L 1 - I * L I) := rfl

lemma wirtingerBarCLM_apply (L : ℂ →L[ℝ] ℂ) :
    wirtingerBarCLM L = (2 : ℂ)⁻¹ * (L 1 + I * L I) := rfl

lemma wirtingerCLM_fderiv (f : ℂ → ℂ) (z : ℂ) :
    wirtingerCLM (fderiv ℝ f z) = planarWirtingerDeriv f z :=
  (planarWirtingerDeriv_eq_fderiv f z).symm

lemma wirtingerBarCLM_fderiv (f : ℂ → ℂ) (z : ℂ) :
    wirtingerBarCLM (fderiv ℝ f z) = planarWirtingerDerivBar f z :=
  (planarWirtingerDerivBar_eq_fderiv f z).symm

lemma norm_wirtingerCLM_le (L : ℂ →L[ℝ] ℂ) : ‖wirtingerCLM L‖ ≤ ‖L‖ := by
  rw [wirtingerCLM_apply, norm_mul, norm_inv]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have h1 : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm (1 : ℂ)
  have hI : ‖I * L I‖ ≤ ‖L‖ := by rw [norm_mul, Complex.norm_I, one_mul]; simpa using L.le_opNorm I
  have hsub : ‖L 1 - I * L I‖ ≤ 2 * ‖L‖ := (norm_sub_le _ _).trans (by linarith)
  linarith

lemma norm_wirtingerBarCLM_le (L : ℂ →L[ℝ] ℂ) : ‖wirtingerBarCLM L‖ ≤ ‖L‖ := by
  rw [wirtingerBarCLM_apply, norm_mul, norm_inv]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have h1 : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm (1 : ℂ)
  have hI : ‖I * L I‖ ≤ ‖L‖ := by rw [norm_mul, Complex.norm_I, one_mul]; simpa using L.le_opNorm I
  have hadd : ‖L 1 + I * L I‖ ≤ 2 * ‖L‖ := (norm_add_le _ _).trans (by linarith)
  linarith

/-- Every `ℝ`-linear map `L : ℂ →L[ℝ] ℂ` decomposes into `wirtingerCLM L` and
`wirtingerBarCLM L`. -/
lemma clm_eq_wirtingerFDeriv (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = wirtingerCLM L * v + wirtingerBarCLM L * conj v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  dsimp only [wirtingerCLM, wirtingerBarCLM]
  have hv2 : v = (v.re : ℂ) + (v.im : ℂ) * I := by apply Complex.ext <;> simp
  have hvc : conj v = (v.re : ℂ) - (v.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have halg : (v.re : ℂ) * L 1 + (v.im : ℂ) * L I =
      (2 : ℂ)⁻¹ * (L 1 - I * L I) * ((v.re : ℂ) + (v.im : ℂ) * I) +
        (2 : ℂ)⁻¹ * (L 1 + I * L I) * ((v.re : ℂ) - (v.im : ℂ) * I) := by
    ring_nf
    simp [Complex.I_sq]
  rw [← hv2, ← hvc] at halg
  exact halg

/-- Algebraic chain rule for `wirtingerCLM` under composition of `ℝ`-linear maps on `ℂ`. -/
theorem wirtingerCLM_comp (M L : ℂ →L[ℝ] ℂ) :
    wirtingerCLM (M.comp L) =
      wirtingerCLM M * wirtingerCLM L + wirtingerBarCLM M * conj (wirtingerBarCLM L) := by
  rw [wirtingerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    clm_eq_wirtingerFDeriv M (L 1), clm_eq_wirtingerFDeriv M (L I),
    clm_eq_wirtingerFDeriv L 1, clm_eq_wirtingerFDeriv L I]
  simp only [map_one, map_neg, Complex.conj_I, map_add, map_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Algebraic chain rule for `wirtingerBarCLM` under composition of `ℝ`-linear maps on `ℂ`. -/
theorem wirtingerBarCLM_comp (M L : ℂ →L[ℝ] ℂ) :
    wirtingerBarCLM (M.comp L) =
      wirtingerCLM M * wirtingerBarCLM L + wirtingerBarCLM M * conj (wirtingerCLM L) := by
  rw [wirtingerBarCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    clm_eq_wirtingerFDeriv M (L 1), clm_eq_wirtingerFDeriv M (L I),
    clm_eq_wirtingerFDeriv L 1, clm_eq_wirtingerFDeriv L I]
  simp only [map_one, map_neg, Complex.conj_I, map_add, map_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact cofactor identity relating `J_g(z) * wirtingerBarCLM (D ∘ D(g⁻¹)(g z))` to the
Wirtinger derivatives of `g` at `z`. -/
theorem complexJacobian_mul_wirtingerBarCLM_comp_symm {g : ℂ ≃ₜ ℂ}
    (hg_cd : ContDiff ℝ 1 (g : ℂ → ℂ)) (hgs_cd : ContDiff ℝ 1 (g.symm : ℂ → ℂ))
    (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    (complexJacobian g z : ℂ) * wirtingerBarCLM (D.comp (fderiv ℝ (g.symm : ℂ → ℂ) (g z))) =
      wirtingerBarCLM D * planarWirtingerDeriv g z -
        wirtingerCLM D * planarWirtingerDerivBar g z := by
  have hcomp_id : (fderiv ℝ (g : ℂ → ℂ) z).comp (fderiv ℝ (g.symm : ℂ → ℂ) (g z)) =
      ContinuousLinearMap.id ℝ ℂ := by
    have h1 := HasFDerivAt.comp (g z)
      (by simpa [g.symm_apply_apply] using (hg_cd.differentiable one_ne_zero z).hasFDerivAt)
      (hgs_cd.differentiable one_ne_zero (g z)).hasFDerivAt
    have hid : (g : ℂ → ℂ) ∘ (g.symm : ℂ → ℂ) = id := funext g.apply_symm_apply
    rw [hid] at h1
    exact h1.unique (hasFDerivAt_id (g z))
  set a : ℂ := planarWirtingerDeriv g z
  set b : ℂ := planarWirtingerDerivBar g z
  set a' : ℂ := planarWirtingerDeriv g.symm (g z)
  set b' : ℂ := planarWirtingerDerivBar g.symm (g z)
  have h1 : a * a' + b * conj b' = 1 := by
    have h := congrArg wirtingerCLM hcomp_id
    rw [wirtingerCLM_comp, wirtingerCLM_fderiv, wirtingerBarCLM_fderiv,
      wirtingerCLM_fderiv, wirtingerBarCLM_fderiv] at h
    simp only [wirtingerCLM_apply, ContinuousLinearMap.id_apply, Complex.I_mul_I,
      sub_neg_eq_add] at h
    exact h.trans (by norm_num)
  have h2 : a * b' + b * conj a' = 0 := by
    have h := congrArg wirtingerBarCLM hcomp_id
    rw [wirtingerBarCLM_comp, wirtingerCLM_fderiv, wirtingerBarCLM_fderiv,
      wirtingerCLM_fderiv, wirtingerBarCLM_fderiv] at h
    simpa [wirtingerBarCLM_apply] using h
  have hJ : (complexJacobian g z : ℂ) = a * conj a - b * conj b := by
    rw [complexJacobian_apply]
    push_cast
    rw [Complex.mul_conj', Complex.mul_conj']
  have ha' : (complexJacobian g z : ℂ) * a' = conj a := by
    have h2c : conj a * conj b' + conj b * a' = 0 := by
      simpa [map_add, map_mul] using congrArg conj h2
    rw [hJ]
    linear_combination conj a * h1 - b * h2c
  have hb' : (complexJacobian g z : ℂ) * b' = -b := by
    have h1c : conj a * conj a' + conj b * b' = 1 := by
      simpa [map_add, map_mul] using congrArg conj h1
    rw [hJ]
    linear_combination conj a * h2 - b * h1c
  have hca' : (complexJacobian g z : ℂ) * conj a' = a := by
    have := congrArg conj ha'
    simpa [map_mul, Complex.conj_ofReal] using this
  rw [wirtingerBarCLM_comp, wirtingerCLM_fderiv, wirtingerBarCLM_fderiv]
  change (complexJacobian g z : ℂ) * (wirtingerCLM D * b' + wirtingerBarCLM D * conj a') =
    wirtingerBarCLM D * a - wirtingerCLM D * b
  linear_combination wirtingerCLM D * hb' + wirtingerBarCLM D * hca'

/-- Fundamental distributional `∂̄` change-of-variables integration-by-parts identity for a `C¹`
orientation-preserving diffeomorphism `g : ℂ ≃ₜ ℂ` and `G` with weak derivative `DG` on `U`. -/
theorem integral_conjWirtinger_comp_symm_of_contDiff {g : ℂ ≃ₜ ℂ}
    (hg_cd : ContDiff ℝ 1 (g : ℂ → ℂ)) (hgs_cd : ContDiff ℝ 1 (g.symm : ℂ → ℂ))
    (hg_jac : ∀ z : ℂ, 0 < complexJacobian g z)
    {U : Opens ℂ} {G : ℂ → ℂ} {DG : ℂ → ℂ →L[ℝ] ℂ}
    (hG : TauCeti.HasWeakFDerivOn volume U G DG)
    (φ : 𝓓(⟨g '' (U : Set ℂ), g.isOpenMap U U.isOpen⟩, ℝ)) :
    (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • G (g.symm w)) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • G (g.symm w)) =
      -(2 : ℂ) • ∫ z in (U : Set ℂ),
        (φ : ℂ → ℝ) (g z) •
          (wirtingerBarCLM (DG z) * planarWirtingerDeriv g z -
            wirtingerCLM (DG z) * planarWirtingerDerivBar g z) := by
  let V : Opens ℂ := ⟨g '' (U : Set ℂ), g.isOpenMap U U.isOpen⟩
  have hdet_symm : ∀ w ∈ (V : Set ℂ), (fderiv ℝ (g.symm : ℂ → ℂ) w).det ≠ 0 := fun w _ ↦ by
    have hcomp : (fderiv ℝ (g : ℂ → ℂ) (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w) =
        ContinuousLinearMap.id ℝ ℂ := by
      have h1 := HasFDerivAt.comp w
        (hg_cd.differentiable one_ne_zero (g.symm w)).hasFDerivAt
        (hgs_cd.differentiable one_ne_zero w).hasFDerivAt
      have hid : (g : ℂ → ℂ) ∘ (g.symm : ℂ → ℂ) = id := funext g.apply_symm_apply
      rw [hid] at h1
      exact h1.unique (hasFDerivAt_id w)
    have hdet := congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hcomp)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
      LinearMap.det_id] at hdet
    exact right_ne_zero_of_mul_eq_one hdet
  have hmaps : MapsTo (g.symm : ℂ → ℂ) (V : Set ℂ) (U : Set ℂ) := by
    rintro w ⟨z, hz, rfl⟩
    simpa [g.symm_apply_apply] using hz
  have hcomp : TauCeti.HasWeakFDerivOn volume V (fun w ↦ G (g.symm w))
      (fun w ↦ (DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) :=
    hG.comp_contDiffOn_diffeo hgs_cd.contDiffOn hdet_symm hmaps
  have hibp := hcomp.hasWeakConjWirtingerDerivOn
    |>.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ
  rw [hibp]
  congr 1
  have hset : (∫ w, (φ : ℂ → ℝ) w •
        ((2 : ℂ)⁻¹ • (((DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) 1 +
          I • ((DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) I))) =
      ∫ w in g '' (U : Set ℂ), (φ : ℂ → ℝ) w •
        wirtingerBarCLM ((DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) := by
    have heq : (fun w ↦ (φ : ℂ → ℝ) w •
        ((2 : ℂ)⁻¹ • (((DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) 1 +
          I • ((DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) I))) =
        fun w ↦ (φ : ℂ → ℝ) w •
          wirtingerBarCLM ((DG (g.symm w)).comp (fderiv ℝ (g.symm : ℂ → ℂ) w)) := by
      ext w; simp [wirtingerBarCLM]
    rw [heq]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hw (φ.tsupport_subset h'), zero_smul]
  rw [hset, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    U.isOpen.measurableSet
    (fun z _ ↦ (hg_cd.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    g.injective.injOn]
  refine setIntegral_congr_fun U.isOpen.measurableSet fun z _ ↦ ?_
  rw [det_fderiv_eq_complexJacobian_sb, abs_of_pos (hg_jac z), g.symm_apply_apply]
  have halg := complexJacobian_mul_wirtingerBarCLM_comp_symm hg_cd hgs_cd (DG z) z
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
  linear_combination ((φ : ℂ → ℝ) (g z) : ℂ) * halg

/-- Passage to the limit in the distributional `∂̄` change-of-variables IBP identity under uniform
convergence `gs n → g`, `(gs n).symm → g.symm` and `L^p` (`2 ≤ p < ∞`) convergence of `∂ (gs n)`
and `∂̄ (gs n)`, for any `G ∈ C(U) ∩ W^{1,2}_loc(U)`. -/
theorem integral_conjWirtinger_comp_symm_of_approx {g : ℂ ≃ₜ ℂ} {gs : ℕ → (ℂ ≃ₜ ℂ)}
    (hgs_cd : ∀ n, ContDiff ℝ 1 (gs n : ℂ → ℂ))
    (hgs_symm_cd : ∀ n, ContDiff ℝ 1 ((gs n).symm : ℂ → ℂ))
    (hgs_jac : ∀ n (z : ℂ), 0 < complexJacobian (gs n) z)
    (hgs_unif : TendstoUniformly (fun n ↦ (gs n : ℂ → ℂ)) (g : ℂ → ℂ) atTop)
    (hgs_symm_unif : TendstoUniformly (fun n ↦ ((gs n).symm : ℂ → ℂ)) (g.symm : ℂ → ℂ) atTop)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤)
    {a b : ℂ → ℂ} (ha_meas : AEStronglyMeasurable a volume)
    (hb_meas : AEStronglyMeasurable b volume)
    (hlim_a : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDeriv (gs n) z - a z) p volume)
      atTop (𝓝 0))
    (hlim_b : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDerivBar (gs n) z - b z) p volume)
      atTop (𝓝 0))
    {U : Opens ℂ} {G : ℂ → ℂ} {DG : ℂ → ℂ →L[ℝ] ℂ}
    (hG_cont : ContinuousOn G (U : Set ℂ))
    (hG_weak : TauCeti.HasWeakFDerivOn volume U G DG)
    (hDG_l2 : TauCeti.MemLpLoc 2 (U : Set ℂ) DG)
    (φ : 𝓓(⟨g '' (U : Set ℂ), g.isOpenMap U U.isOpen⟩, ℝ)) :
    (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • G (g.symm w)) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • G (g.symm w)) =
      -(2 : ℂ) • ∫ z in (U : Set ℂ),
        (φ : ℂ → ℝ) (g z) •
          (wirtingerBarCLM (DG z) * a z - wirtingerCLM (DG z) * b z) := by
  -- Step 1: Compact thickening `K_U ⊆ U` capturing `(gs n).symm '' tsupport φ` eventually.
  set K : Set ℂ := tsupport (φ : ℂ → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport
  have hK_img_cpt : IsCompact (g.symm '' K) := hK_cpt.image g.symm.continuous
  have hK_img_sub : g.symm '' K ⊆ (U : Set ℂ) := by
    rintro z ⟨w, hw, rfl⟩
    rcases φ.tsupport_subset hw with ⟨z', hz', hgz'⟩
    rwa [← hgz', g.symm_apply_apply]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_img_cpt.exists_cthickening_subset_open U.isOpen hK_img_sub
  set K_U : Set ℂ := cthickening δ (g.symm '' K)
  have hKU_cpt : IsCompact K_U :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hK_img_cpt.isBounded.cthickening
  have hKU_sub : K_U ⊆ (U : Set ℂ) := hδ_sub
  have hgK_sub : g.symm '' K ⊆ K_U := self_subset_cthickening (g.symm '' K)
  have hev_close : ∀ᶠ n in atTop, ∀ w : ℂ, dist ((gs n).symm w) (g.symm w) < δ := by
    filter_upwards [(Metric.tendstoUniformly_iff.1 hgs_symm_unif) δ hδ_pos] with n hn w
    rw [dist_comm]; exact hn w
  have hev_img : ∀ᶠ n in atTop, (gs n).symm '' K ⊆ K_U := by
    filter_upwards [hev_close] with n hn
    rintro z ⟨w, hw, rfl⟩
    exact thickening_subset_cthickening δ (g.symm '' K)
      (mem_thickening_iff.2 ⟨g.symm w, ⟨w, hw, rfl⟩, hn w⟩)
  have hev_supp : ∀ᶠ n in atTop, K ⊆ gs n '' (U : Set ℂ) := by
    filter_upwards [hev_img] with n hn w hw
    exact ⟨(gs n).symm w, hKU_sub (hn ⟨w, hw, rfl⟩), (gs n).apply_symm_apply w⟩
  -- Step 2: Convergence of the LHS integrals by dominated convergence on compact `K`.
  obtain ⟨M_G, hM_G⟩ := hKU_cpt.exists_bound_of_continuousOn (hG_cont.mono hKU_sub)
  have hLHS_dir : ∀ v : ℂ,
      Tendsto (fun n ↦ ∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • G ((gs n).symm w)) atTop
        (𝓝 (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • G (g.symm w))) := fun v ↦ by
    have hld_cont : Continuous (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v) :=
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun w ↦
        (φ.contDiff.differentiable (by simp) w).hasFDerivAt.hasLineDerivAt v |>.lineDeriv.symm
    obtain ⟨M_φ, hM_φ⟩ := hK_cpt.exists_bound_of_continuousOn hld_cont.continuousOn
    let bound : ℂ → ℝ := K.indicator (fun _ ↦ max M_φ 0 * max M_G 0)
    have hbound_int : Integrable bound volume :=
      (integrable_indicator_iff hK_cpt.measurableSet).2
        (integrableOn_const hK_cpt.measure_lt_top.ne)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [hev_img] with n hn
      have hmeas_G : AEStronglyMeasurable
          (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v • G ((gs n).symm w)) volume := by
        refine Continuous.aestronglyMeasurable ?_
        rw [continuous_iff_continuousAt]
        intro w
        by_cases hw : w ∈ K
        · have hmem : (gs n).symm w ∈ (U : Set ℂ) := hKU_sub (hn ⟨w, hw, rfl⟩)
          exact (hld_cont.continuousAt).smul
            ((hG_cont.continuousAt (U.isOpen.mem_nhds hmem)).comp
              (gs n).symm.continuous.continuousAt)
        · have h0 : (fun x ↦ lineDeriv ℝ (φ : ℂ → ℝ) x v • G ((gs n).symm x)) =ᶠ[𝓝 w]
              fun _ ↦ (0 : ℂ) := by
            filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hw] with x hx
            simp [TauCeti.lineDeriv_of_notMem_tsupport hx v]
          exact (continuousAt_congr h0).2 continuousAt_const
      exact hmeas_G
    · filter_upwards [hev_img] with n hn
      refine ae_of_all _ fun w ↦ ?_
      dsimp only [bound]
      by_cases hw : w ∈ K
      · rw [indicator_of_mem hw, norm_smul]
        have h1 : ‖lineDeriv ℝ (φ : ℂ → ℝ) w v‖ ≤ max M_φ 0 :=
          (hM_φ w hw).trans (le_max_left _ _)
        have h2 : ‖G ((gs n).symm w)‖ ≤ max M_G 0 :=
          (hM_G _ (hn ⟨w, hw, rfl⟩)).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      · rw [TauCeti.lineDeriv_of_notMem_tsupport hw v, zero_smul, norm_zero,
          indicator_of_notMem hw]
    · refine ae_of_all _ fun w ↦ ?_
      by_cases hw : w ∈ K
      · have hmem : g.symm w ∈ (U : Set ℂ) := hK_img_sub ⟨w, hw, rfl⟩
        exact tendsto_const_nhds.smul
          ((hG_cont.continuousAt (U.isOpen.mem_nhds hmem)).tendsto.comp
            (hgs_symm_unif.tendsto_at w))
      · simp [TauCeti.lineDeriv_of_notMem_tsupport hw v]
  have hLHS : Tendsto (fun n ↦
      (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • G ((gs n).symm w)) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • G ((gs n).symm w))) atTop
      (𝓝 ((∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • G (g.symm w)) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • G (g.symm w)))) :=
    (hLHS_dir 1).add ((hLHS_dir I).const_smul I)
  -- Step 3: Convergence of the RHS integrals on the fixed compact set `K_U ⊆ U`.
  have hDG_KU : MemLp DG 2 (volume.restrict K_U) :=
    TauCeti.memLpLoc_iff.1 hDG_l2 K_U hKU_sub hKU_cpt
  let _ : IsFiniteMeasure (volume.restrict K_U) := ⟨by simpa using hKU_cpt.measure_lt_top⟩
  let _ : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), inv_one]⟩
  have hp_gt0 : (0 : ℝ≥0∞) < 2 := by norm_num
  have hterm_tend : ∀ (d : ℕ → ℂ → ℂ) (c : ℂ → ℂ) (Dcomp : ℂ → ℂ),
      (∀ n, Continuous (d n)) →
      AEStronglyMeasurable c volume →
      Tendsto (fun n ↦ eLpNorm (fun z ↦ d n z - c z) p volume) atTop (𝓝 0) →
      MemLp Dcomp 2 (volume.restrict K_U) →
      Tendsto (fun n ↦ ∫ z in K_U, (φ : ℂ → ℝ) (gs n z) • (Dcomp z * d n z)) atTop
        (𝓝 (∫ z in K_U, (φ : ℂ → ℝ) (g z) • (Dcomp z * c z))) := by
    intro d c Dcomp hd_cont hc_meas hlim_c hD_l2
    -- First show `c ∈ L²(K_U)` using a single `n₀` with `eLpNorm (d n₀ - c) p < 1`.
    obtain ⟨n₀, hn₀⟩ := (hlim_c.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
    have hdiff0_p : MemLp (fun z ↦ d n₀ z - c z) p (volume.restrict K_U) := by
      rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
        (hn₀.trans ENNReal.one_lt_top)
    have hc_l2 : MemLp c 2 (volume.restrict K_U) := by
      have hd0_l2 : MemLp (d n₀) 2 (volume.restrict K_U) :=
        ((hd_cont n₀).continuousOn.memLp_restrict_of_subset_isCompact hKU_cpt hKU_cpt.measurableSet
          subset_rfl 2)
      have heq : c = fun z ↦ d n₀ z - (d n₀ z - c z) := funext fun z ↦ by ring
      rw [heq]
      exact hd0_l2.sub (hdiff0_p.mono_exponent hp2)
    -- Bound `‖φ‖` uniformly by `M_φ ≥ 0`.
    obtain ⟨M_φ0, hM_φ0⟩ := hK_cpt.exists_bound_of_continuousOn φ.continuous.continuousOn
    set M_φ : ℝ := max M_φ0 0
    have hφ_le : ∀ w : ℂ, ‖(φ : ℂ → ℝ) w‖ ≤ M_φ := fun w ↦ by
      by_cases hw : w ∈ K
      · exact (hM_φ0 w hw).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact le_max_right _ _
    -- Integrability of `Dcomp * c` on `K_U` by Cauchy–Schwarz (`L² * L² → L¹`).
    have hDc_int : IntegrableOn (fun z ↦ Dcomp z * c z) K_U volume := by
      have hmem1 : MemLp (fun z ↦ Dcomp z * c z) 1 (volume.restrict K_U) := by
        rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
        refine (eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
          (· * ·) 1 continuous_mul hD_l2.aestronglyMeasurable hc_l2.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by simp [nnNorm_mul])).trans_lt ?_
        simp only [ENNReal.coe_one, one_mul]
        exact ENNReal.mul_lt_top hD_l2.eLpNorm_lt_top hc_l2.eLpNorm_lt_top
      exact memLp_one_iff_integrable.1 hmem1
    -- Piece 2: `∫_{K_U} (φ (gs n z) - φ (g z)) • (Dcomp z * c z) → 0` by dominated convergence.
    have hpiece2 : Tendsto (fun n ↦
        ∫ z in K_U, ((φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)) • (Dcomp z * c z)) atTop (𝓝 0) := by
      rw [← integral_zero (G := ℂ) (μ := volume.restrict K_U)]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun z ↦ (2 * M_φ) * ‖Dcomp z * c z‖) (fun n ↦ ?_) (hDc_int.norm.const_mul (2 * M_φ))
        (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
      · exact ((φ.continuous.comp (gs n).continuous).sub
          (φ.continuous.comp g.continuous)).aestronglyMeasurable.restrict.smul
          hDc_int.aestronglyMeasurable
      · rw [norm_smul]
        gcongr
        calc ‖(φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)‖
            ≤ ‖(φ : ℂ → ℝ) (gs n z)‖ + ‖(φ : ℂ → ℝ) (g z)‖ := norm_sub_le _ _
          _ ≤ M_φ + M_φ := add_le_add (hφ_le _) (hφ_le _)
          _ = 2 * M_φ := by ring
      · have hdiff0 : Tendsto (fun n ↦ (φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)) atTop (𝓝 0) := by
          simpa [sub_self] using
            ((φ.continuous.tendsto (g z)).comp (hgs_unif.tendsto_at z)).sub
              (tendsto_const_nhds (x := (φ : ℂ → ℝ) (g z)))
        simpa using hdiff0.smul_const (Dcomp z * c z)
    -- Piece 1: `∫_{K_U} φ (gs n z) • (Dcomp z * (d n z - c z)) → 0` via Cauchy–Schwarz + `L^p`.
    have hpiece1 : Tendsto (fun n ↦
        ∫ z in K_U, (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z))) atTop (𝓝 0) := by
      have hC_meas : (volume.restrict K_U) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by
          have hp_ge2 : (2 : ℝ) ≤ p.toReal := by
            simpa using ENNReal.toReal_mono hp_top hp2
          have : 1 / p.toReal ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
          simpa using sub_nonneg.2 this) (by simpa using hKU_cpt.measure_lt_top.ne)
      set C_KU : ℝ := M_φ * (eLpNorm Dcomp 2 (volume.restrict K_U)).toReal *
        ((volume.restrict K_U) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
      have hbound : ∀ᶠ n in atTop,
          ‖∫ z in K_U, (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z))‖ ≤
            C_KU * (eLpNorm (fun z ↦ d n z - c z) p volume).toReal := by
        filter_upwards [hlim_c.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
        have hdiff_ne_top : eLpNorm (fun z ↦ d n z - c z) p volume ≠ ⊤ :=
          (hn.trans ENNReal.one_lt_top).ne
        have hprod_eLp : eLpNorm (fun z ↦ Dcomp z * (d n z - c z)) 1 (volume.restrict K_U) ≤
            eLpNorm Dcomp 2 (volume.restrict K_U) *
              eLpNorm (fun z ↦ d n z - c z) 2 (volume.restrict K_U) := by
          have h := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
            (· * ·) 1 continuous_mul hD_l2.aestronglyMeasurable
            (((hd_cont n).aestronglyMeasurable.sub hc_meas).restrict)
            (ae_of_all _ fun _ ↦ by simp [nnNorm_mul])
          simpa only [ENNReal.coe_one, one_mul, Pi.sub_def] using h
        have h2p : eLpNorm (fun z ↦ d n z - c z) 2 (volume.restrict K_U) ≤
            eLpNorm (fun z ↦ d n z - c z) p volume *
              (volume.restrict K_U) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) := by
          refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp2 hp_gt0).trans ?_
          gcongr
          exact Measure.restrict_le_self
        have htot_eLp : ‖∫ z in K_U, (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z))‖ₑ ≤
            ENNReal.ofReal M_φ * (eLpNorm Dcomp 2 (volume.restrict K_U) *
              (eLpNorm (fun z ↦ d n z - c z) p volume *
                (volume.restrict K_U) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal))) := by
          calc ‖∫ z in K_U, (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z))‖ₑ
              ≤ ∫⁻ z in K_U, ‖(φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z))‖ₑ :=
                eNorm_integral_le_lintegral_eNorm _
            _ ≤ ∫⁻ z in K_U, ENNReal.ofReal M_φ * ‖Dcomp z * (d n z - c z)‖ₑ := by
                refine lintegral_mono fun z ↦ ?_
                rw [eNorm_smul, ← ofReal_norm]
                gcongr
                exact hφ_le _
            _ = ENNReal.ofReal M_φ * ∫⁻ z in K_U, ‖Dcomp z * (d n z - c z)‖ₑ :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal M_φ *
                  eLpNorm (fun z ↦ Dcomp z * (d n z - c z)) 1 (volume.restrict K_U) := by
                rw [eLpNorm_one_eq_lintegral_eNorm]
                exact hD_l2.aestronglyMeasurable.mul
                  ((hd_cont n).aestronglyMeasurable.restrict.sub hc_meas.restrict)
            _ ≤ _ := by gcongr; exact hprod_eLp.trans (by gcongr)
        have hfin_rhs : ENNReal.ofReal M_φ * (eLpNorm Dcomp 2 (volume.restrict K_U) *
            (eLpNorm (fun z ↦ d n z - c z) p volume *
              (volume.restrict K_U) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal))) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top hD_l2.eLpNorm_ne_top
              (ENNReal.mul_ne_top hdiff_ne_top hC_meas))
        rw [← toReal_eNorm]
        refine (ENNReal.toReal_mono hfin_rhs htot_eLp).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
          ENNReal.toReal_mul, ENNReal.toReal_mul]
        dsimp [C_KU]
        ring
      have hlim_toReal : Tendsto (fun n ↦
          C_KU * (eLpNorm (fun z ↦ d n z - c z) p volume).toReal) atTop (𝓝 0) := by
        have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_c
        simpa [Function.comp_def] using ht.const_mul C_KU
      exact squeeze_zero_norm' hbound hlim_toReal
    -- Combine Pieces 1 and 2.
    have hcomb : Tendsto (fun n ↦
        (∫ z in K_U, (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z))) +
          (∫ z in K_U, ((φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)) • (Dcomp z * c z)) +
          (∫ z in K_U, (φ : ℂ → ℝ) (g z) • (Dcomp z * c z))) atTop
        (𝓝 (∫ z in K_U, (φ : ℂ → ℝ) (g z) • (Dcomp z * c z))) := by
      simpa using (hpiece1.add hpiece2).add tendsto_const_nhds
    refine hcomb.congr' ?_
    filter_upwards [hlim_c.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
    have hdiff_l2 : MemLp (fun z ↦ d n z - c z) 2 (volume.restrict K_U) := by
      have hp_m : MemLp (fun z ↦ d n z - c z) p (volume.restrict K_U) := by
        rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
          (hn.trans ENNReal.one_lt_top)
      exact hp_m.mono_exponent hp2
    have h1_int : IntegrableOn (fun z ↦ (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z)))
        K_U volume := by
      have hprod_int : IntegrableOn (fun z ↦ Dcomp z * (d n z - c z)) K_U volume := by
        have hmem1 : MemLp (fun z ↦ Dcomp z * (d n z - c z)) 1 (volume.restrict K_U) := by
          rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
          refine (eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
            (· * ·) 1 continuous_mul hD_l2.aestronglyMeasurable hdiff_l2.aestronglyMeasurable
            (ae_of_all _ fun _ ↦ by simp [nnNorm_mul])).trans_lt ?_
          simp only [ENNReal.coe_one, one_mul]
          exact ENNReal.mul_lt_top hD_l2.eLpNorm_lt_top hdiff_l2.eLpNorm_lt_top
        exact memLp_one_iff_integrable.1 hmem1
      exact (hprod_int.norm.const_mul M_φ).mono'
        ((φ.continuous.comp (gs n).continuous).aestronglyMeasurable.restrict.smul
          hprod_int.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by rw [norm_smul]; gcongr; exact hφ_le _)
    have h2_int : IntegrableOn
        (fun z ↦ ((φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)) • (Dcomp z * c z)) K_U volume :=
      (hDc_int.norm.const_mul (2 * M_φ)).mono'
        (((φ.continuous.comp (gs n).continuous).sub
          (φ.continuous.comp g.continuous)).aestronglyMeasurable.restrict.smul
          hDc_int.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [norm_smul]
          gcongr
          calc ‖(φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)‖
              ≤ ‖(φ : ℂ → ℝ) (gs n z)‖ + ‖(φ : ℂ → ℝ) (g z)‖ := norm_sub_le _ _
            _ ≤ M_φ + M_φ := add_le_add (hφ_le _) (hφ_le _)
            _ = 2 * M_φ := by ring)
    have h3_int : IntegrableOn (fun z ↦ (φ : ℂ → ℝ) (g z) • (Dcomp z * c z)) K_U volume :=
      (hDc_int.norm.const_mul M_φ).mono'
        ((φ.continuous.comp g.continuous).aestronglyMeasurable.restrict.smul
          hDc_int.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by rw [norm_smul]; gcongr; exact hφ_le _)
    have h12_int : IntegrableOn (fun z ↦
        (φ : ℂ → ℝ) (gs n z) • (Dcomp z * (d n z - c z)) +
          ((φ : ℂ → ℝ) (gs n z) - (φ : ℂ → ℝ) (g z)) • (Dcomp z * c z)) K_U volume :=
      h1_int.add h2_int
    rw [← integral_add h1_int h2_int, ← integral_add h12_int h3_int]
    refine setIntegral_congr_fun hKU_cpt.measurableSet fun z _ ↦ ?_
    simp only [Complex.real_smul, Complex.ofReal_sub]
    ring
  -- Apply `hterm_tend` to `wirtingerBarCLM (DG z) * ∂ (gs n) z` and `wirtingerCLM (DG z) * ∂̄`.
  have hDbar_l2 : MemLp (fun z ↦ wirtingerBarCLM (DG z)) 2 (volume.restrict K_U) := by
    have hmeas : AEStronglyMeasurable (fun z ↦ wirtingerBarCLM (DG z)) (volume.restrict K_U) := by
      have heq : (fun z ↦ wirtingerBarCLM (DG z)) =
          fun z ↦ (2 : ℂ)⁻¹ * (DG z 1 + I * DG z I) := rfl
      rw [heq]
      exact aestronglyMeasurable_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable
            hDG_KU.aestronglyMeasurable).add
          (aestronglyMeasurable_const.mul
            ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_aestronglyMeasurable
              hDG_KU.aestronglyMeasurable)))
    exact hDG_KU.norm.mono' hmeas (ae_of_all _ fun z ↦ norm_wirtingerBarCLM_le (DG z))
  have hDpart_l2 : MemLp (fun z ↦ wirtingerCLM (DG z)) 2 (volume.restrict K_U) := by
    have hmeas : AEStronglyMeasurable (fun z ↦ wirtingerCLM (DG z)) (volume.restrict K_U) := by
      have heq : (fun z ↦ wirtingerCLM (DG z)) =
          fun z ↦ (2 : ℂ)⁻¹ * (DG z 1 - I * DG z I) := rfl
      rw [heq]
      exact aestronglyMeasurable_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable
            hDG_KU.aestronglyMeasurable).sub
          (aestronglyMeasurable_const.mul
            ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_aestronglyMeasurable
              hDG_KU.aestronglyMeasurable)))
    exact hDG_KU.norm.mono' hmeas (ae_of_all _ fun z ↦ norm_wirtingerCLM_le (DG z))
  have hd_part_cont : ∀ n, Continuous (planarWirtingerDeriv (gs n)) := fun n ↦ by
    have heq : planarWirtingerDeriv (gs n) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (gs n : ℂ → ℂ) z 1 - I * fderiv ℝ (gs n : ℂ → ℂ) z I) :=
      funext (planarWirtingerDeriv_eq_fderiv _)
    rw [heq]
    have hfd := (hgs_cd n).continuous_fderiv one_ne_zero
    exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have hd_bar_cont : ∀ n, Continuous (planarWirtingerDerivBar (gs n)) := fun n ↦ by
    have heq : planarWirtingerDerivBar (gs n) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (gs n : ℂ → ℂ) z 1 + I * fderiv ℝ (gs n : ℂ → ℂ) z I) :=
      funext (planarWirtingerDerivBar_eq_fderiv _)
    rw [heq]
    have hfd := (hgs_cd n).continuous_fderiv one_ne_zero
    exact continuous_const.mul ((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have ht1 := hterm_tend (fun n ↦ planarWirtingerDeriv (gs n)) a
    (fun z ↦ wirtingerBarCLM (DG z)) hd_part_cont ha_meas hlim_a hDbar_l2
  have ht2 := hterm_tend (fun n ↦ planarWirtingerDerivBar (gs n)) b
    (fun z ↦ wirtingerCLM (DG z)) hd_bar_cont hb_meas hlim_b hDpart_l2
  have hRHS_KU : Tendsto (fun n ↦
      -(2 : ℂ) • ((∫ z in K_U, (φ : ℂ → ℝ) (gs n z) •
          (wirtingerBarCLM (DG z) * planarWirtingerDeriv (gs n) z)) -
        (∫ z in K_U, (φ : ℂ → ℝ) (gs n z) •
          (wirtingerCLM (DG z) * planarWirtingerDerivBar (gs n) z)))) atTop
      (𝓝 (-(2 : ℂ) • ((∫ z in K_U, (φ : ℂ → ℝ) (g z) • (wirtingerBarCLM (DG z) * a z)) -
        (∫ z in K_U, (φ : ℂ → ℝ) (g z) • (wirtingerCLM (DG z) * b z))))) :=
    (ht1.sub ht2).const_smul (-(2 : ℂ))
  -- Identify the `K_U` integrals with the `U` integrals for eventually all `n` and for the limit.
  have ha_l2 : MemLp a 2 (volume.restrict K_U) := by
    obtain ⟨n₀, hn₀⟩ := (hlim_a.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
    have hdiff0_p : MemLp (fun z ↦ planarWirtingerDeriv (gs n₀) z - a z) p
        (volume.restrict K_U) := by
      rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
        (hn₀.trans ENNReal.one_lt_top)
    have hd0_l2 : MemLp (planarWirtingerDeriv (gs n₀)) 2 (volume.restrict K_U) :=
      (hd_part_cont n₀).continuousOn.memLp_restrict_of_subset_isCompact hKU_cpt
        hKU_cpt.measurableSet subset_rfl 2
    have heq : a = fun z ↦ planarWirtingerDeriv (gs n₀) z -
        (planarWirtingerDeriv (gs n₀) z - a z) := funext fun z ↦ by ring
    rw [heq]
    exact hd0_l2.sub (hdiff0_p.mono_exponent hp2)
  have hb_l2 : MemLp b 2 (volume.restrict K_U) := by
    obtain ⟨n₀, hn₀⟩ := (hlim_b.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
    have hdiff0_p : MemLp (fun z ↦ planarWirtingerDerivBar (gs n₀) z - b z) p
        (volume.restrict K_U) := by
      rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
        (hn₀.trans ENNReal.one_lt_top)
    have hd0_l2 : MemLp (planarWirtingerDerivBar (gs n₀)) 2 (volume.restrict K_U) :=
      (hd_bar_cont n₀).continuousOn.memLp_restrict_of_subset_isCompact hKU_cpt
        hKU_cpt.measurableSet subset_rfl 2
    have heq : b = fun z ↦ planarWirtingerDerivBar (gs n₀) z -
        (planarWirtingerDerivBar (gs n₀) z - b z) := funext fun z ↦ by ring
    rw [heq]
    exact hd0_l2.sub (hdiff0_p.mono_exponent hp2)
  have hint_prod : ∀ {f₁ f₂ : ℂ → ℂ} {hmap : ℂ → ℂ},
      Continuous hmap → MemLp f₁ 2 (volume.restrict K_U) → MemLp f₂ 2 (volume.restrict K_U) →
      IntegrableOn (fun z ↦ (φ : ℂ → ℝ) (hmap z) • (f₁ z * f₂ z)) K_U volume := by
    intro f₁ f₂ hmap hhmap hf₁ hf₂
    have hprod_int : IntegrableOn (fun z ↦ f₁ z * f₂ z) K_U volume := by
      have hmem1 : MemLp (fun z ↦ f₁ z * f₂ z) 1 (volume.restrict K_U) := by
        rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
        refine (eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
          (· * ·) 1 continuous_mul hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by simp [nnNorm_mul])).trans_lt ?_
        simp only [ENNReal.coe_one, one_mul]
        exact ENNReal.mul_lt_top hf₁.eLpNorm_lt_top hf₂.eLpNorm_lt_top
      exact memLp_one_iff_integrable.1 hmem1
    obtain ⟨M_φ0, hM_φ0⟩ := hK_cpt.exists_bound_of_continuousOn φ.continuous.continuousOn
    refine (hprod_int.norm.const_mul (max M_φ0 0)).mono'
      ((φ.continuous.comp hhmap).aestronglyMeasurable.restrict.smul hprod_int.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul]
    gcongr
    by_cases hw : hmap z ∈ K
    · exact (hM_φ0 _ hw).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact le_max_right _ _
  have hlim_eq :
      (∫ z in K_U, (φ : ℂ → ℝ) (g z) • (wirtingerBarCLM (DG z) * a z)) -
        (∫ z in K_U, (φ : ℂ → ℝ) (g z) • (wirtingerCLM (DG z) * b z)) =
      ∫ z in (U : Set ℂ), (φ : ℂ → ℝ) (g z) •
        (wirtingerBarCLM (DG z) * a z - wirtingerCLM (DG z) * b z) := by
    rw [← integral_sub (hint_prod g.continuous hDbar_l2 ha_l2)
      (hint_prod g.continuous hDpart_l2 hb_l2)]
    have hfun : (fun z ↦ (φ : ℂ → ℝ) (g z) • (wirtingerBarCLM (DG z) * a z) -
        (φ : ℂ → ℝ) (g z) • (wirtingerCLM (DG z) * b z)) =
        fun z ↦ (φ : ℂ → ℝ) (g z) •
          (wirtingerBarCLM (DG z) * a z - wirtingerCLM (DG z) * b z) := by
      ext z; rw [smul_sub]
    rw [hfun]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero U.isOpen.measurableSet.nullMeasurableSet
      hKU_sub (ae_of_all _ fun z hz ↦ ?_)
    have hnotK : g z ∉ K := fun hmem ↦ hz.2 (hgK_sub ⟨g z, hmem, g.symm_apply_apply z⟩)
    rw [image_eq_zero_of_notMem_tsupport hnotK, zero_smul]
  have hev_eq : (fun n ↦
      (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • G ((gs n).symm w)) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • G ((gs n).symm w))) =ᶠ[atTop]
      fun n ↦ -(2 : ℂ) • ((∫ z in K_U, (φ : ℂ → ℝ) (gs n z) •
          (wirtingerBarCLM (DG z) * planarWirtingerDeriv (gs n) z)) -
        (∫ z in K_U, (φ : ℂ → ℝ) (gs n z) •
          (wirtingerCLM (DG z) * planarWirtingerDerivBar (gs n) z))) := by
    filter_upwards [hev_img, hev_supp] with n hn_img hn_supp
    let φn : 𝓓(⟨gs n '' (U : Set ℂ), (gs n).isOpenMap U U.isOpen⟩, ℝ) :=
      ⟨(φ : ℂ → ℝ), φ.contDiff, φ.hasCompactSupport, hn_supp⟩
    have hibp := integral_conjWirtinger_comp_symm_of_contDiff
      (hgs_cd n) (hgs_symm_cd n) (hgs_jac n) hG_weak φn
    change (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • G ((gs n).symm w)) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • G ((gs n).symm w)) =
      -(2 : ℂ) • ∫ z in (U : Set ℂ), (φ : ℂ → ℝ) (gs n z) •
        (wirtingerBarCLM (DG z) * planarWirtingerDeriv (gs n) z -
          wirtingerCLM (DG z) * planarWirtingerDerivBar (gs n) z) at hibp
    rw [hibp]
    congr 1
    have hpart_n_l2 : MemLp (planarWirtingerDeriv (gs n)) 2 (volume.restrict K_U) :=
      (hd_part_cont n).continuousOn.memLp_restrict_of_subset_isCompact hKU_cpt
        hKU_cpt.measurableSet subset_rfl 2
    have hbar_n_l2 : MemLp (planarWirtingerDerivBar (gs n)) 2 (volume.restrict K_U) :=
      (hd_bar_cont n).continuousOn.memLp_restrict_of_subset_isCompact hKU_cpt
        hKU_cpt.measurableSet subset_rfl 2
    rw [← integral_sub (hint_prod (gs n).continuous hDbar_l2 hpart_n_l2)
      (hint_prod (gs n).continuous hDpart_l2 hbar_n_l2)]
    have hfun : (fun z ↦ (φ : ℂ → ℝ) (gs n z) •
          (wirtingerBarCLM (DG z) * planarWirtingerDeriv (gs n) z) -
        (φ : ℂ → ℝ) (gs n z) •
          (wirtingerCLM (DG z) * planarWirtingerDerivBar (gs n) z)) =
        fun z ↦ (φ : ℂ → ℝ) (gs n z) •
          (wirtingerBarCLM (DG z) * planarWirtingerDeriv (gs n) z -
            wirtingerCLM (DG z) * planarWirtingerDerivBar (gs n) z) := by
      ext z; rw [smul_sub]
    rw [hfun]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero U.isOpen.measurableSet.nullMeasurableSet
      hKU_sub (ae_of_all _ fun z hz ↦ ?_)
    have hnotK : gs n z ∉ K := fun hmem ↦ hz.2 (hn_img ⟨gs n z, hmem, (gs n).symm_apply_apply z⟩)
    rw [image_eq_zero_of_notMem_tsupport hnotK, zero_smul]
  rw [← hlim_eq]
  exact tendsto_nhds_unique hLHS (hRHS_KU.congr' hev_eq.symm)

/-- **Stoilow base-case factorization**: if `G ∈ C(U) ∩ W^{1,2}_loc(U)` and a Beltrami homeomorphism
`g : ℂ ≃ₜ ℂ` (approximated uniformly with `L^p` derivatives `p ≥ 2` by smooth diffeomorphisms)
share the same Beltrami coefficient `ν` a.e. on `U`, then `G ∘ g⁻¹` is holomorphic on `g '' U`. -/
theorem stoilow_base_case {g : ℂ ≃ₜ ℂ} {gs : ℕ → (ℂ ≃ₜ ℂ)}
    (hgs_cd : ∀ n, ContDiff ℝ 1 (gs n : ℂ → ℂ))
    (hgs_symm_cd : ∀ n, ContDiff ℝ 1 ((gs n).symm : ℂ → ℂ))
    (hgs_jac : ∀ n (z : ℂ), 0 < complexJacobian (gs n) z)
    (hgs_unif : TendstoUniformly (fun n ↦ (gs n : ℂ → ℂ)) (g : ℂ → ℂ) atTop)
    (hgs_symm_unif : TendstoUniformly (fun n ↦ ((gs n).symm : ℂ → ℂ)) (g.symm : ℂ → ℂ) atTop)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤)
    {a b ν : ℂ → ℂ} (ha_meas : AEStronglyMeasurable a volume)
    (hb_meas : AEStronglyMeasurable b volume)
    (hlim_a : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDeriv (gs n) z - a z) p volume)
      atTop (𝓝 0))
    (hlim_b : Tendsto (fun n ↦ eLpNorm (fun z ↦ planarWirtingerDerivBar (gs n) z - b z) p volume)
      atTop (𝓝 0))
    {U : Opens ℂ} {G : ℂ → ℂ} {DG : ℂ → ℂ →L[ℝ] ℂ}
    (hG_cont : ContinuousOn G (U : Set ℂ))
    (hG_weak : TauCeti.HasWeakFDerivOn volume U G DG)
    (hDG_l2 : TauCeti.MemLpLoc 2 (U : Set ℂ) DG)
    (hG_belt : ∀ᵐ z : ℂ ∂volume.restrict (U : Set ℂ),
      wirtingerBarCLM (DG z) = ν z * wirtingerCLM (DG z))
    (hg_belt : ∀ᵐ z : ℂ ∂volume.restrict (U : Set ℂ), b z = ν z * a z) :
    DifferentiableOn ℂ (fun w : ℂ ↦ G (g.symm w)) (g '' (U : Set ℂ)) := by
  let V : Opens ℂ := ⟨g '' (U : Set ℂ), g.isOpenMap U U.isOpen⟩
  have hcomp_cont : ContinuousOn (fun w : ℂ ↦ G (g.symm w)) (V : Set ℂ) :=
    hG_cont.comp g.symm.continuous.continuousOn (by
      rintro w ⟨z, hz, rfl⟩; simpa [g.symm_apply_apply] using hz)
  have hweak0 : TauCeti.HasWeakConjWirtingerDerivOn volume V (fun w ↦ G (g.symm w)) 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2
      ⟨inferInstance, hcomp_cont.locallyIntegrableOn V.isOpen.measurableSet,
        locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    rw [integral_conjWirtinger_comp_symm_of_approx hgs_cd hgs_symm_cd hgs_jac hgs_unif
      hgs_symm_unif hp2 hp_top ha_meas hb_meas hlim_a hlim_b hG_cont hG_weak hDG_l2 φ]
    have hzero_int : (∫ z in (U : Set ℂ), (φ : ℂ → ℝ) (g z) •
        (wirtingerBarCLM (DG z) * a z - wirtingerCLM (DG z) * b z)) = 0 := by
      have hae : (fun z ↦ (φ : ℂ → ℝ) (g z) •
          (wirtingerBarCLM (DG z) * a z - wirtingerCLM (DG z) * b z)) =ᵐ[volume.restrict U]
          fun _ ↦ (0 : ℂ) := by
        filter_upwards [hG_belt, hg_belt] with z h1 h2
        rw [h1, h2]
        have : ν z * wirtingerCLM (DG z) * a z - wirtingerCLM (DG z) * (ν z * a z) = 0 := by ring
        rw [this, smul_zero]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero_int, smul_zero]
    simp
  exact hweak0.differentiableOn hcomp_cont

end FundamentalIBP

end Complex
