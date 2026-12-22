/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.FiniteRankEnergy

import PaperLib.Analysis.Variational.SpinProductIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Spatial-Infinity Padding of Smooth Orthonormal Spin-Orbitals

This module provides Step 4 of Lieb's variational principle
(`PaperLib.LiebThirring.exists_padded_smooth_orthonormal_hartreeFockEnergy`): any family of
$k \le Z$ smooth, compactly supported, orthonormal spin-orbitals in
$L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$ (with $q \ge 1$) can be extended to $Z$
such orbitals with arbitrarily small increase in neutral atomic Hartree–Fock energy, by adding
$Z - k$ dilated and widely separated $L^2$-normalized real bump orbitals at spatial infinity.

## Main declarations

* `PaperLib.LiebThirring.exists_padded_smooth_orthonormal_hartreeFockEnergy`

## References

* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  457–459.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate
open LiebThirring

namespace PaperLib.LiebThirring

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev W12 := TauCeti.W12Complex (volume : Measure R3) ⊤

private lemma ae_of_restrict_top {P : R3 → Prop}
    (h : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens R3) : Set R3)), P x) :
    ∀ᵐ x ∂(volume : Measure R3), P x := by
  simpa [Measure.restrict_univ] using h

private lemma ae_restrict_top_of {P : R3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R3), P x) :
    ∀ᵐ x ∂(volume.restrict ((⊤ : Opens R3) : Set R3)), P x := by
  simpa [Measure.restrict_univ] using h

private lemma ae_spinMeasure_iff {q : ℕ} {P : SpinSpace R3 q → Prop} :
    (∀ᵐ x ∂spinMeasure R3 q, P x) ↔ ∀ σ : Fin q, ∀ᵐ r ∂(volume : Measure R3), P (r, σ) := by
  constructor
  · intro h σ
    rw [spinMeasure_def] at h
    have hae := Measure.ae_ae_of_ae_prod (μ := (volume : Measure R3)) (ν := Measure.count) h
    exact hae.mono fun r hr ↦ (Measure.ae_count_iff.mp hr) σ
  · intro h
    rw [ae_iff]
    let N : Fin q → Set R3 := fun σ ↦ toMeasurable volume {r : R3 | ¬ P (r, σ)}
    have hN (σ : Fin q) : volume (N σ) = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp (h σ)
    have hsub : {x : SpinSpace R3 q | ¬ P x} ⊆ ⋃ σ : Fin q, N σ ×ˢ ({σ} : Set (Fin q)) := by
      rintro ⟨r, σ⟩ hx; exact mem_iUnion.mpr ⟨σ, subset_toMeasurable volume _ hx, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun σ ↦ ?_)
    rw [spinMeasure_def, Measure.prod_prod, hN, zero_mul]

private def w12TupleToSpin {q : ℕ} (w : Fin q → W12) : Lp ℂ 2 (spinMeasure R3 q) :=
  ∑ σ : Fin q, spinEmbedCLM σ (w12ToL2 (w σ))

private lemma spinSliceCLM_w12TupleToSpin {q : ℕ} (w : Fin q → W12) (σ : Fin q) :
    spinSliceCLM σ (w12TupleToSpin w) = w12ToL2 (w σ) := by
  dsimp only [w12TupleToSpin]
  rw [map_sum, Finset.sum_eq_single σ]
  · exact spinSliceCLM_spinEmbedCLM_self σ _
  · intro τ _ hτσ; exact spinSliceCLM_spinEmbedCLM_of_ne hτσ.symm _
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma w12TupleToSpin_ae_of_slices {q : ℕ} {w : Fin q → W12} {u : SpinSpace R3 q → ℂ}
    (h : ∀ σ, (w12ToL2 (w σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u (x, σ)) :
    (w12TupleToSpin w : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u := by
  change ∀ᵐ z ∂spinMeasure R3 q, w12TupleToSpin w z = u z
  rw [ae_spinMeasure_iff]
  intro σ
  filter_upwards [coeFn_spinSliceCLM σ (w12TupleToSpin w),
    spinSliceCLM_w12TupleToSpin w σ ▸ h σ] with x h1 h2
  rw [← h1, h2]

private lemma dirichletEnergy_of_real_smooth_compact {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f) :
    let g : R3 → ℂ := fun x ↦ (f x : ℂ)
    let hg_cd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf_cd
    let hg_cpt : HasCompactSupport g := hf_cpt.comp_left Complex.ofReal_zero
    let w := TauCeti.W12Complex.ofSmoothCompactSupport (mu := (volume : Measure R3)) (Omega := ⊤)
      hg_cd hg_cpt
    (w12ToL2 w : R3 → ℂ) =ᵐ[volume] g ∧
      dirichletEnergy w = ∫ x : R3, ‖gradient f x‖ ^ 2 := by
  intro g hg_cd hg_cpt w
  have hw_ae : (w12ToL2 w : R3 → ℂ) =ᵐ[volume] g :=
    (w12ToL2_apply_ae w).trans (ae_of_restrict_top
      (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) hg_cd hg_cpt))
  have hre_ae : (TauCeti.W1p.value w.re : R3 → ℝ) =ᵐ[volume] f := by
    filter_upwards [ae_of_restrict_top (TauCeti.W12Complex.re_value_apply_ae w),
      ae_of_restrict_top (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) hg_cd hg_cpt)] with x h1 h2
    rw [← h1, h2]; simp [g]
  have him_ae : (TauCeti.W1p.value w.im : R3 → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [ae_of_restrict_top (TauCeti.W12Complex.im_value_apply_ae w),
      ae_of_restrict_top (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) hg_cd hg_cpt)] with x h1 h2
    rw [← h1, h2]; simp [g]
  have hgradRe : (TauCeti.W12Complex.gradRe w : R3 → R3) =ᵐ[volume] gradient f := by
    obtain ⟨u, hu_val, hu_grad, -, -⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
        (mu := (volume : Measure R3)) (p := 2) (hf_cd.of_le (by simp)) hf_cpt
    rw [TauCeti.W12Complex.gradRe_def,
      TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of (hre_ae.trans hu_val.symm)))]
    exact hu_grad
  have hgradIm : (TauCeti.W12Complex.gradIm w : R3 → R3) =ᵐ[volume] 0 := by
    have him0 : w.im = 0 := by
      refine TauCeti.W1p.ext_value ?_
      rw [map_zero]
      exact Lp.ext (Filter.EventuallyEq.trans (ae_restrict_top_of him_ae)
        (Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens R3) : Set R3))).symm)
    rw [TauCeti.W12Complex.gradIm_def, him0, map_zero]
    exact ae_of_restrict_top (Lp.coeFn_zero R3 2 _)
  refine ⟨hw_ae, ?_⟩
  rw [dirichletEnergy_eq_integral w]
  refine integral_congr_ae ?_
  filter_upwards [hgradRe, hgradIm] with x h1 h2
  rw [h1, h2]; simp

private lemma lp_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := congrArg Complex.re (L2.inner_def f f)
  have hlhs : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  have h1 : (∫ x, ⟪f x, f x⟫_ℂ ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
    rw [RCLike.inner_apply', Complex.conj_mul']; norm_cast
  rw [hlhs, h1, Complex.ofReal_re] at h
  exact h.symm

private lemma exists_unit_real_bump :
    ∃ (g : R3 → ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x : R3, 2 ≤ ‖x‖ → g x = 0) ∧
      ∫ x : R3, (g x) ^ 2 = 1 := by
  let b : ContDiffBump (0 : R3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_cd : ContDiff ℝ ∞ (b : R3 → ℝ) := b.contDiff
  have hb_cpt : HasCompactSupport (b : R3 → ℝ) := b.hasCompactSupport
  have hb_int : Integrable (fun x : R3 ↦ (b x) ^ 2) volume :=
    ((continuous_pow 2).comp hb_cd.continuous).integrable_of_hasCompactSupport
      (hb_cpt.comp_left (by simp))
  have hb_pos : 0 < ∫ x : R3, (b x) ^ 2 := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hae : (fun x : R3 ↦ (b x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hb_int).mp h0
    have h0' : (b 0) ^ 2 = 0 :=
      congrFun ((((continuous_pow 2).comp hb_cd.continuous).ae_eq_iff_eq volume
        continuous_const).mp hae) 0
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [h1] at h0'; norm_num at h0'
  let s : ℝ := Real.sqrt (∫ x : R3, (b x) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hb_pos
  refine ⟨fun x ↦ s⁻¹ * b x, contDiff_const.mul hb_cd, hb_cpt.mul_left, ?_, ?_⟩
  · intro x hx
    have hb0 : b x = 0 := b.zero_of_le_dist (by simpa [b, dist_eq_norm] using hx)
    simp [hb0]
  · simp_rw [mul_pow, integral_const_mul]
    rw [inv_pow, Real.sq_sqrt hb_pos.le, inv_mul_cancel₀ hb_pos.ne']

private lemma padding_energy_combine {TZ TK NZ NK JZ KZ JK KK d1 d2 ε : ℝ}
    (h1 : TZ - TK ≤ d1) (h2 : NK ≤ NZ) (h3 : (JZ - KZ) - (JK - KK) ≤ d2)
    (hd1 : d1 ≤ ε / 2) (hd2 : d2 ≤ ε / 2) :
    TZ - NZ + JZ - KZ ≤ (TK - NK + JK - KK) + ε := by
  linarith

private lemma exists_common_support_radius {k q : ℕ} (hq : 1 ≤ q)
    {u : Fin k → SpinSpace R3 q → ℂ}
    (hu_cpt : ∀ i σ, HasCompactSupport (fun x : R3 ↦ u i (x, σ))) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (i : Fin k) (σ : Fin q) (x : R3), R₀ ≤ ‖x‖ → u i (x, σ) = 0 := by
  by_cases hk0 : k = 0
  · refine ⟨1, le_rfl, fun i ↦ Fin.elim0 (hk0 ▸ i)⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hball (p : Fin k × Fin q) : ∃ R : ℝ, 1 ≤ R ∧
        tsupport (fun x : R3 ↦ u p.1 (x, p.2)) ⊆ closedBall (0 : R3) R := by
      obtain ⟨R, hR⟩ := (hu_cpt p.1 p.2).isCompact.isBounded.subset_closedBall (0 : R3)
      exact ⟨max R 1, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    choose Rf hRf1 hRf_sub using hball
    let Rmax : ℝ := Finset.univ.sup' ⟨(⟨0, hk_pos⟩, ⟨0, hq⟩), Finset.mem_univ _⟩ Rf
    refine ⟨Rmax + 1, by
      have h1 := hRf1 (⟨0, hk_pos⟩, ⟨0, hq⟩)
      have h2 : Rf (⟨0, hk_pos⟩, ⟨0, hq⟩) ≤ Rmax :=
        Finset.le_sup' Rf (Finset.mem_univ (⟨0, hk_pos⟩, ⟨0, hq⟩))
      linarith, fun i σ x hx ↦ ?_⟩
    by_contra hne
    have hxb := hRf_sub (i, σ) (subset_tsupport _ hne)
    have hle : ‖x‖ ≤ Rf (i, σ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxb
    have hle2 : Rf (i, σ) ≤ Rmax := Finset.le_sup' Rf (Finset.mem_univ (i, σ))
    linarith

private def scaledBump (g : R3 → ℝ) (L : ℝ) (c : R3) (x : R3) : ℝ :=
  (Real.sqrt (L ^ 3))⁻¹ * g (L⁻¹ • (x - c))

private lemma scaledBump_props {g : R3 → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : ∀ x : R3, 2 ≤ ‖x‖ → g x = 0) (hg_l2 : ∫ x : R3, (g x) ^ 2 = 1)
    {L : ℝ} (hL_pos : 0 < L) (c : R3) :
    ContDiff ℝ ∞ (scaledBump g L c) ∧
    (∀ x : R3, 2 * L ≤ ‖x - c‖ → scaledBump g L c x = 0) ∧
    HasCompactSupport (scaledBump g L c) ∧
    (∫ x : R3, (scaledBump g L c x) ^ 2 = 1) ∧
    (∫ x : R3, ‖gradient (scaledBump g L c) x‖ ^ 2 =
      (L ^ 2)⁻¹ * ∫ x : R3, ‖gradient g x‖ ^ 2) := by
  have hcd : ContDiff ℝ ∞ (scaledBump g L c) :=
    contDiff_const.mul (hg_cd.comp ((contDiff_id.sub contDiff_const).const_smul L⁻¹))
  have hsupp (x : R3) (hx : 2 * L ≤ ‖x - c‖) : scaledBump g L c x = 0 := by
    have hle : 2 ≤ ‖L⁻¹ • (x - c)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
        ← mul_le_mul_iff_right₀ hL_pos]
      calc L * 2 = 2 * L := mul_comm _ _
        _ ≤ ‖x - c‖ := hx
        _ = L * (L⁻¹ * ‖x - c‖) := by field_simp [hL_pos.ne']
    simp [scaledBump, hg_supp _ hle]
  have hcpt : HasCompactSupport (scaledBump g L c) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (2 * L)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt; push Not at hgt
    exact hx (hsupp x hgt.le)
  have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  have hl2 : ∫ x : R3, (scaledBump g L c x) ^ 2 = 1 := by
    have hstep1 : (∫ x : R3, (scaledBump g L c x) ^ 2) =
        (L ^ 3)⁻¹ * ∫ x : R3, (g (L⁻¹ • (x - c))) ^ 2 := by
      simp_rw [scaledBump, mul_pow, inv_pow, Real.sq_sqrt hL3_pos.le, integral_const_mul]
    rw [hstep1, integral_sub_right_eq_self (fun y : R3 ↦ (g (L⁻¹ • y)) ^ 2) c,
      Measure.integral_comp_smul volume (fun y : R3 ↦ (g y) ^ 2) L⁻¹, finrank_euclideanSpace_fin]
    have habs : |(L⁻¹ ^ 3)|⁻¹ = L ^ 3 := by
      rw [abs_of_pos (pow_pos (inv_pos.mpr hL_pos) 3), inv_pow, inv_inv]
    rw [abs_inv, habs, smul_eq_mul, hg_l2, mul_one]
    exact inv_mul_cancel₀ hL3_pos.ne'
  have hgrad : ∫ x : R3, ‖gradient (scaledBump g L c) x‖ ^ 2 =
      (L ^ 2)⁻¹ * ∫ x : R3, ‖gradient g x‖ ^ 2 := by
    have hgrad_pt (x : R3) :
        ‖gradient (scaledBump g L c) x‖ ^ 2 =
          (L ^ 5)⁻¹ * ‖gradient g (L⁻¹ • (x - c))‖ ^ 2 := by
      have hfd : fderiv ℝ (scaledBump g L c) x =
          ((Real.sqrt (L ^ 3))⁻¹ * L⁻¹) • fderiv ℝ g (L⁻¹ • (x - c)) := by
        have h1 : HasFDerivAt (fun y : R3 ↦ L⁻¹ • (y - c))
            (L⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
          ((hasFDerivAt_id x).sub_const c).const_smul L⁻¹
        have h2 : HasFDerivAt g (fderiv ℝ g (L⁻¹ • (x - c))) (L⁻¹ • (x - c)) :=
          (hg_cd.differentiable (by simp) _).hasFDerivAt
        have h3 : HasFDerivAt (scaledBump g L c)
            ((Real.sqrt (L ^ 3))⁻¹ •
              (fderiv ℝ g (L⁻¹ • (x - c))).comp (L⁻¹ • ContinuousLinearMap.id ℝ R3)) x :=
          (h2.comp x h1).const_mul (Real.sqrt (L ^ 3))⁻¹
        rw [h3.fderiv]; ext y
        simp [mul_smul]
      have hgn : ‖gradient (scaledBump g L c) x‖ = ‖fderiv ℝ (scaledBump g L c) x‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      have hgn2 : ‖gradient g (L⁻¹ • (x - c))‖ = ‖fderiv ℝ g (L⁻¹ • (x - c))‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      rw [hgn, hgn2, hfd, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
        inv_pow, Real.sq_sqrt hL3_pos.le]
      ring
    simp_rw [hgrad_pt, integral_const_mul]
    rw [integral_sub_right_eq_self (fun y : R3 ↦ ‖gradient g (L⁻¹ • y)‖ ^ 2) c,
      Measure.integral_comp_smul volume (fun y : R3 ↦ ‖gradient g y‖ ^ 2) L⁻¹,
      finrank_euclideanSpace_fin]
    have habs : |(L⁻¹ ^ 3)|⁻¹ = L ^ 3 := by
      rw [abs_of_pos (pow_pos (inv_pos.mpr hL_pos) 3), inv_pow, inv_inv]
    rw [abs_inv, habs, smul_eq_mul]
    field_simp [hL_pos.ne']
  exact ⟨hcd, hsupp, hcpt, hl2, hgrad⟩

private lemma sep_of_disjoint_balls {k q Z : ℕ} {R₀ L : ℝ} (hL : 0 < L)
    {center : ℕ → R3}
    (hcenter_norm : ∀ m : ℕ, ‖center m‖ = R₀ + 6 * L * ((m : ℝ) + 1))
    (hcenter_diff : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → 6 * L ≤ ‖center m₁ - center m₂‖)
    {v : Fin Z → SpinSpace R3 q → ℂ}
    (hball_old : ∀ (i : Fin Z), i.val < k → ∀ z, v i z ≠ 0 → ‖z.1‖ < R₀)
    (hball_new : ∀ (i : Fin Z), ¬ i.val < k → ∀ z, v i z ≠ 0 → ‖z.1 - center (i.val - k)‖ < 2 * L) :
    (∀ (i j : Fin Z), i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ (z₁ z₂ : SpinSpace R3 q), v i z₁ ≠ 0 → v j z₂ ≠ 0 → 2 * L ≤ ‖z₁.1 - z₂.1‖) ∧
    (∀ (i j : Fin Z), i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ z : SpinSpace R3 q, starRingEnd ℂ (v i z) * v j z = 0) := by
  have hsep_old_new (i j : Fin Z) (hi : i.val < k) (hj : ¬ j.val < k)
      (z₁ z₂ : SpinSpace R3 q) (h1 : v i z₁ ≠ 0) (h2 : v j z₂ ≠ 0) :
      2 * L ≤ ‖z₁.1 - z₂.1‖ := by
    have hx1 := hball_old i hi z₁ h1
    have hx2 := hball_new j hj z₂ h2
    have hcn := hcenter_norm (j.val - k)
    have htri : ‖center (j.val - k)‖ ≤ ‖z₂.1‖ + ‖z₂.1 - center (j.val - k)‖ := by
      simpa using norm_sub_le z₂.1 (z₂.1 - center (j.val - k))
    have hz2 : R₀ + 4 * L ≤ ‖z₂.1‖ := by
      have hge1 : (1 : ℝ) ≤ ((j.val - k : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (j.val - k)]
      nlinarith
    have htri2 : ‖z₂.1‖ ≤ ‖z₁.1‖ + ‖z₁.1 - z₂.1‖ := by
      calc ‖z₂.1‖ = ‖z₁.1 + (z₂.1 - z₁.1)‖ := by abel_nf
        _ ≤ ‖z₁.1‖ + ‖z₂.1 - z₁.1‖ := norm_add_le _ _
        _ = ‖z₁.1‖ + ‖z₁.1 - z₂.1‖ := by rw [norm_sub_rev]
    linarith
  have hsep : ∀ (i j : Fin Z), i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ (z₁ z₂ : SpinSpace R3 q), v i z₁ ≠ 0 → v j z₂ ≠ 0 → 2 * L ≤ ‖z₁.1 - z₂.1‖ := by
    intro i j hij hbig z₁ z₂ h1 h2
    by_cases hi : i.val < k
    · exact hsep_old_new i j hi (not_lt.mpr (hbig.resolve_left (not_le.mpr hi))) z₁ z₂ h1 h2
    · by_cases hj : j.val < k
      · rw [norm_sub_rev]; exact hsep_old_new j i hj hi z₂ z₁ h2 h1
      · have hx1 := hball_new i hi z₁ h1
        have hx2 := hball_new j hj z₂ h2
        have hcdiff := hcenter_diff (i.val - k) (j.val - k) (fun heq ↦ hij (Fin.ext (by omega)))
        have htri : ‖center (i.val - k) - center (j.val - k)‖ ≤
            ‖z₁.1 - center (i.val - k)‖ + ‖z₁.1 - z₂.1‖ + ‖z₂.1 - center (j.val - k)‖ := by
          have heq : center (i.val - k) - center (j.val - k) =
              -(z₁.1 - center (i.val - k)) + (z₁.1 - z₂.1) + (z₂.1 - center (j.val - k)) := by abel
          rw [heq]
          calc ‖-(z₁.1 - center (i.val - k)) + (z₁.1 - z₂.1) + (z₂.1 - center (j.val - k))‖
              ≤ ‖-(z₁.1 - center (i.val - k)) + (z₁.1 - z₂.1)‖ + ‖z₂.1 - center (j.val - k)‖ :=
                norm_add_le _ _
            _ ≤ (‖-(z₁.1 - center (i.val - k))‖ + ‖z₁.1 - z₂.1‖) + ‖z₂.1 - center (j.val - k)‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = _ := by rw [norm_neg]
        linarith
  refine ⟨hsep, fun i j hij hbig z ↦ ?_⟩
  by_cases h1 : v i z = 0
  · simp [h1]
  · by_cases h2 : v j z = 0
    · simp [h2]
    · exfalso
      have h := hsep i j hij hbig z z h1 h2
      simp only [sub_self, norm_zero] at h
      linarith

private lemma fin_sum_split {k Z : ℕ} (hkZ : k ≤ Z) (f : Fin Z → ℝ) :
    (∑ i : Fin Z, f i) = (∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩) +
      ∑ i : Fin Z, if i.val < k then 0 else f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin Z ↦ i.val < k)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hkZ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]

private lemma padding_two_body_diff_le {k q Z : ℕ} (hkZ : k ≤ Z) {L : ℝ} (hL_pos : 0 < L)
    {v : Fin Z → SpinSpace R3 q → ℂ}
    {φ : Fin k → Lp ℂ 2 (spinMeasure R3 q)}
    {ψ : Fin Z → Lp ℂ 2 (spinMeasure R3 q)}
    (hψ_ae : ∀ i, (ψ i : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] v i)
    (hψ_orth : Orthonormal ℂ ψ)
    (hψ_lt : ∀ (i : Fin Z) (hi : i.val < k), ψ i = φ ⟨i.val, hi⟩)
    (hJ_int : ∀ i j : Fin Z,
      Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖)
        ((spinMeasure R3 q).prod (spinMeasure R3 q)))
    (hsep : ∀ (i j : Fin Z), i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ (z₁ z₂ : SpinSpace R3 q), v i z₁ ≠ 0 → v j z₂ ≠ 0 → 2 * L ≤ ‖z₁.1 - z₂.1‖)
    (hdisj : ∀ (i j : Fin Z), i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ z : SpinSpace R3 q, starRingEnd ℂ (v i z) * v j z = 0) :
    let μq := spinMeasure R3 q
    ((1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z,
        ∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)) -
      (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z,
        (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (ψ i p.1) * ψ j p.1 * starRingEnd ℂ (ψ j p.2) * ψ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re)) -
    ((1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k,
        ∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)) -
      (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k,
        (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re)) ≤
    (1 / 2 : ℝ) * ((Z : ℝ) ^ 2 * (2 * L)⁻¹) := by
  intro μq
  let J (i j : Fin Z) : ℝ :=
    ∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)
  let K (i j : Fin Z) : ℝ :=
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (ψ i p.1) * ψ j p.1 * starRingEnd ℂ (ψ j p.2) * ψ i p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re
  have hJK_diag (i : Fin Z) : J i i - K i i = 0 := by
    have hKii : K i i = J i i := by
      dsimp only [K, J]
      have hre : (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (ψ i p.1) * ψ i p.1 * starRingEnd ℂ (ψ i p.2) * ψ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)) =
          ((∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (‖ψ i p.1‖ ^ 2 * ‖ψ i p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq) : ℝ) : ℂ) := by
        refine (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
        rw [Complex.conj_mul', mul_assoc, Complex.conj_mul']; push_cast; rfl
      rw [hre, Complex.ofReal_re]
    rw [hKii, sub_self]
  have hJK_new (i j : Fin Z) (hbig : k ≤ i.val ∨ k ≤ j.val) : J i j - K i j ≤ (2 * L)⁻¹ := by
    by_cases hij : i = j
    · subst hij; rw [hJK_diag]; positivity
    · have hK0 : K i j = 0 := by
        dsimp only [K]
        have hae : (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
            (starRingEnd ℂ (ψ i p.1) * ψ j p.1 * starRingEnd ℂ (ψ j p.2) * ψ i p.2) /
              (‖p.1.1 - p.2.1‖ : ℂ)) =ᵐ[μq.prod μq] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp
              (hψ_ae i),
            (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp (hψ_ae j)]
            with p h1 h2
          dsimp only [Function.comp_apply] at h1 h2
          rw [h1, h2, hdisj i j hij hbig p.1]; simp
        rw [integral_congr_ae hae, integral_zero]; simp
      have hJ_le : J i j ≤ (2 * L)⁻¹ := by
        dsimp only [J]
        have hdom_int : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
            (2 * L)⁻¹ * (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2)) (μq.prod μq) :=
          ((Lp.memLp (ψ i)).norm.integrable_sq.mul_prod
            (Lp.memLp (ψ j)).norm.integrable_sq).const_mul _
        have hpt : ∀ᵐ p ∂(μq.prod μq),
            (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ≤
              (2 * L)⁻¹ * (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2) := by
          filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp
              (hψ_ae i),
            (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq)).ae_eq_comp (hψ_ae j)]
            with p h1 h2
          dsimp only [Function.comp_apply] at h1 h2
          by_cases hv1 : v i p.1 = 0
          · rw [h1, hv1]; simp
          · by_cases hv2 : v j p.2 = 0
            · rw [h2, hv2]; simp
            · have hdist := hsep i j hij hbig p.1 p.2 hv1 hv2
              rw [div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) hdist) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hle := integral_mono_ae (hJ_int i j) hdom_int hpt
        rw [integral_const_mul,
          integral_prod_mul (fun z : SpinSpace R3 q ↦ ‖ψ i z‖ ^ 2)
            (fun z : SpinSpace R3 q ↦ ‖ψ j z‖ ^ 2)] at hle
        have hnorm_sq (a : Fin Z) : ∫ z : SpinSpace R3 q, ‖ψ a z‖ ^ 2 ∂spinMeasure R3 q = 1 := by
          rw [lp_integral_norm_sq (ψ a), hψ_orth.1 a, one_pow]
        simpa [hnorm_sq] using hle
      rw [hK0, sub_zero]; exact hJ_le
  let F (i j : Fin Z) : ℝ := J i j - K i j
  have hZ_comb : (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z, J i j) -
      (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z, K i j) =
      (1 / 2 : ℝ) * ∑ i : Fin Z, ∑ j : Fin Z, F i j := by
    simp_rw [F, Finset.sum_sub_distrib, mul_sub]
  have hK_comb : (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k,
        ∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)) -
      (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k,
        (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re) =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
        F ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ ⟨j.val, lt_of_lt_of_le j.isLt hkZ⟩ := by
    have hJk (i j : Fin k) :
        J ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ ⟨j.val, lt_of_lt_of_le j.isLt hkZ⟩ =
          ∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq) := by
      dsimp only [J]
      rw [hψ_lt ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ i.isLt, hψ_lt ⟨j.val, lt_of_lt_of_le j.isLt
          hkZ⟩ j.isLt]
    have hKk (i j : Fin k) :
        K ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ ⟨j.val, lt_of_lt_of_le j.isLt hkZ⟩ =
          (∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
              (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re := by
      dsimp only [K]
      rw [hψ_lt ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ i.isLt, hψ_lt ⟨j.val, lt_of_lt_of_le j.isLt
          hkZ⟩ j.isLt]
    simp_rw [F, hJk, hKk, Finset.sum_sub_distrib, mul_sub]
  rw [show ((1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z, J i j) -
      (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z, K i j)) =
      (1 / 2 : ℝ) * ∑ i : Fin Z, ∑ j : Fin Z, F i j from hZ_comb, hK_comb, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsum_split : (∑ i : Fin Z, ∑ j : Fin Z, F i j) -
      (∑ i : Fin k, ∑ j : Fin k,
        F ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ ⟨j.val, lt_of_lt_of_le j.isLt hkZ⟩) =
      ∑ p : Fin Z × Fin Z, if p.1.val < k ∧ p.2.val < k then 0 else F p.1 p.2 := by
    rw [← Fintype.sum_prod_type' F,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin Z × Fin Z ↦ p.1.val < k ∧ p.2.val < k)]
    have hsmall : (∑ p ∈ Finset.univ.filter (fun p : Fin Z × Fin Z ↦ p.1.val < k ∧ p.2.val < k),
        F p.1 p.2) =
        ∑ i : Fin k, ∑ j : Fin k,
          F ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ ⟨j.val, lt_of_lt_of_le j.isLt hkZ⟩ := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij
        (fun p hp ↦ (⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩,
          ⟨p.2.val, (Finset.mem_filter.mp hp).2.2⟩))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Prod.ext (Fin.ext (congrArg (fun r : Fin k × Fin k ↦ r.1.val) h))
          (Fin.ext (congrArg (fun r : Fin k × Fin k ↦ r.2.val) h)))
        (fun r _ ↦ ⟨(⟨r.1.val, lt_of_lt_of_le r.1.isLt hkZ⟩, ⟨r.2.val, lt_of_lt_of_le r.2.isLt
            hkZ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.1.isLt, r.2.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsmall, add_sub_cancel_left, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  rw [hsum_split]
  calc (∑ p : Fin Z × Fin Z, if p.1.val < k ∧ p.2.val < k then 0 else F p.1 p.2)
      ≤ ∑ _p : Fin Z × Fin Z, (2 * L)⁻¹ := Finset.sum_le_sum fun p _ ↦ by
        split_ifs with hp
        · positivity
        · exact hJK_new p.1 p.2 (by omega)
    _ = (Z : ℝ) ^ 2 * (2 * L)⁻¹ := by simp [sq]

private def nucL2 (f : Lp ℂ 2 (volume : Measure R3)) : ℝ :=
  ∫ x : R3, ‖f x‖ ^ 2 / ‖x‖

private lemma nucL2_nonneg (f : Lp ℂ 2 (volume : Measure R3)) : 0 ≤ nucL2 f :=
  integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)

private lemma padding_hartreeFockEnergy_le {k q Z : ℕ} (hkZ : k ≤ Z)
    {φ : Fin k → Lp ℂ 2 (spinMeasure R3 q)} (hφ_orth : Orthonormal ℂ φ)
    {v : Fin Z → SpinSpace R3 q → ℂ} {ψ : Fin Z → Lp ℂ 2 (spinMeasure R3 q)}
    (hψ_ae : ∀ i, (ψ i : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] v i)
    (hψ_orth : Orthonormal ℂ ψ)
    (hψ_lt : ∀ i : Fin Z, (hi : i.val < k) → ψ i = φ ⟨i.val, hi⟩)
    {wV : Fin Z → Fin q → W12}
    (hψ_slice : ∀ i σ, w12ToL2 (wV i σ) = spinSliceCLM σ (ψ i))
    {L K_g ε : ℝ} (hL_pos : 0 < L) (hKg_nn : 0 ≤ K_g)
    (hkin_bump : ∀ i : Fin Z, ¬ i.val < k →
      (∑ σ : Fin q, dirichletEnergy (wV i σ)) = (L ^ 2)⁻¹ * K_g)
    (hsep : ∀ i j : Fin Z, i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ z₁ z₂ : SpinSpace R3 q, v i z₁ ≠ 0 → v j z₂ ≠ 0 → 2 * L ≤ ‖z₁.1 - z₂.1‖)
    (hdisj : ∀ i j : Fin Z, i ≠ j → (k ≤ i.val ∨ k ≤ j.val) →
      ∀ z : SpinSpace R3 q, starRingEnd ℂ (v i z) * v j z = 0)
    (hL_kin : (1 / 2 : ℝ) * ((Z : ℝ) * ((L ^ 2)⁻¹ * K_g)) ≤ ε / 2)
    (hL_coul : (1 / 2 : ℝ) * ((Z : ℝ) ^ 2 * (2 * L)⁻¹) ≤ ε / 2) :
    hartreeFockEnergy (Z : ℝ) (∑ i : Fin Z, rankOne ℂ (ψ i) (ψ i)) ≤
      hartreeFockEnergy (Z : ℝ) (∑ i : Fin k, rankOne ℂ (φ i) (φ i)) + ε := by
  let wΦ : Fin k → Fin q → W12 := fun i σ ↦ wV ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ σ
  have hwΦ (i : Fin k) (σ : Fin q) : w12ToL2 (wΦ i σ) = spinSliceCLM σ (φ i) := by
    rw [← hψ_lt ⟨i.val, lt_of_lt_of_le i.isLt hkZ⟩ i.isLt]; exact hψ_slice _ σ
  have hhfZ : hartreeFockEnergy (Z : ℝ) (∑ i : Fin Z, rankOne ℂ (ψ i) (ψ i)) =
      (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ σ : Fin q, dirichletEnergy (wV i σ)) -
        (Z : ℝ) * (∑ i : Fin Z, ∑ σ : Fin q, nucL2 (w12ToL2 (wV i σ))) +
        (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z,
          ∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (‖ψ i p.1‖ ^ 2 * ‖ψ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
            ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) -
        (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ j : Fin Z,
          (∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (starRingEnd ℂ (ψ i p.1) * ψ j p.1 * starRingEnd ℂ (ψ j p.2) * ψ i p.2) /
              (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re) := by
    have h := hartreeFockEnergy_sum_rankOne (M := Z) (Z : ℝ) hψ_orth hψ_slice
      (lam := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    simp only [Complex.ofReal_one, one_smul, one_mul] at h
    exact h
  have hhfK : hartreeFockEnergy (Z : ℝ) (∑ i : Fin k, rankOne ℂ (φ i) (φ i)) =
      (1 / 2 : ℝ) * (∑ i : Fin k, ∑ σ : Fin q, dirichletEnergy (wΦ i σ)) -
        (Z : ℝ) * (∑ i : Fin k, ∑ σ : Fin q, nucL2 (w12ToL2 (wΦ i σ))) +
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k,
          ∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
            ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) -
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k,
          (∫ p : SpinSpace R3 q × SpinSpace R3 q,
            (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
              (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re) := by
    have h := hartreeFockEnergy_sum_rankOne (M := k) (Z : ℝ) hφ_orth hwΦ
      (lam := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    simp only [Complex.ofReal_one, one_smul, one_mul] at h
    exact h
  have hkin_diff :
      (1 / 2 : ℝ) * (∑ i : Fin Z, ∑ σ : Fin q, dirichletEnergy (wV i σ)) -
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ σ : Fin q, dirichletEnergy (wΦ i σ)) ≤
      (1 / 2 : ℝ) * ((Z : ℝ) * ((L ^ 2)⁻¹ * K_g)) := by
    rw [fin_sum_split hkZ (fun i ↦ ∑ σ : Fin q, dirichletEnergy (wV i σ)),
      mul_add, add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc (∑ i : Fin Z, if i.val < k then 0 else ∑ σ : Fin q, dirichletEnergy (wV i σ))
        ≤ ∑ _i : Fin Z, (L ^ 2)⁻¹ * K_g := Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hi
          · positivity
          · rw [hkin_bump i hi]
      _ = (Z : ℝ) * ((L ^ 2)⁻¹ * K_g) := by simp
  have hnuc_mul :
      (Z : ℝ) * (∑ i : Fin k, ∑ σ : Fin q, nucL2 (w12ToL2 (wΦ i σ))) ≤
      (Z : ℝ) * (∑ i : Fin Z, ∑ σ : Fin q, nucL2 (w12ToL2 (wV i σ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Z)
    rw [fin_sum_split hkZ (fun i ↦ ∑ σ : Fin q, nucL2 (w12ToL2 (wV i σ)))]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun σ _ ↦ nucL2_nonneg _)
  have htwo_diff := padding_two_body_diff_le hkZ hL_pos hψ_ae hψ_orth hψ_lt
    (fun i j ↦ integrable_coulomb_pair_w12 (hψ_slice i) (φ₂ := ψ j)) hsep hdisj
  have hmain := padding_energy_combine hkin_diff hnuc_mul htwo_diff hL_kin hL_coul
  exact hhfZ.trans_le (hmain.trans_eq (congrArg (· + ε) hhfK.symm))

/-- **Spatial-infinity bump padding**: given `q ≥ 1`, `k ≤ Z`, smooth compactly supported
orthonormal spin-orbitals `u : Fin k → SpinSpace ℝ³ q → ℂ` representing `φ`, and `ε > 0`, there
exist `Z` smooth, compactly supported, orthonormal spin-orbitals `v : Fin Z → SpinSpace ℝ³ q → ℂ`
representing `ψ` such that
$$\mathcal{E}_Z^{\mathrm{HF}}\Bigl(\sum_{i=0}^{Z-1} |\psi_i\rangle\langle\psi_i|\Bigr) \le
  \mathcal{E}_Z^{\mathrm{HF}}\Bigl(\sum_{i=0}^{k-1} |\varphi_i\rangle\langle\varphi_i|\Bigr) +
  \varepsilon.$$ -/
theorem exists_padded_smooth_orthonormal_hartreeFockEnergy {k q Z : ℕ} (hq : 1 ≤ q) (hkZ : k ≤ Z)
    {u : Fin k → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hu_cd : ∀ i σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ u i (x, σ)))
    (hu_cpt : ∀ i σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ u i (x, σ)))
    {φ : Fin k → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hφ_ae : ∀ i, (φ i : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[
      spinMeasure (EuclideanSpace ℝ (Fin 3)) q] u i)
    (hφ_orth : Orthonormal ℂ φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : Fin Z → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ)
      (ψ : Fin Z → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)),
      (∀ i σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ v i (x, σ))) ∧
      (∀ i σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ v i (x, σ))) ∧
      (∀ i, (ψ i : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[
        spinMeasure (EuclideanSpace ℝ (Fin 3)) q] v i) ∧
      Orthonormal ℂ ψ ∧
      hartreeFockEnergy (Z : ℝ) (∑ i : Fin Z, rankOne ℂ (ψ i) (ψ i)) ≤
        hartreeFockEnergy (Z : ℝ) (∑ i : Fin k, rankOne ℂ (φ i) (φ i)) + ε := by
  have hbump := exists_unit_real_bump
  let g := hbump.choose
  have hg_cd := hbump.choose_spec.1
  have hg_supp := hbump.choose_spec.2.2.1
  have hg_l2 := hbump.choose_spec.2.2.2
  have hrad := exists_common_support_radius hq hu_cpt
  let R₀ := hrad.choose
  have hR₀_ge1 := hrad.choose_spec.1
  have hR₀_zero := hrad.choose_spec.2
  let K_g : ℝ := ∫ x : R3, ‖gradient g x‖ ^ 2
  have hKg_nn : 0 ≤ K_g := integral_nonneg fun _ ↦ sq_nonneg _
  let L : ℝ := max 1 (max (Real.sqrt ((Z : ℝ) * K_g / ε) + 1) ((Z : ℝ) ^ 2 / ε + 1))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let e0 : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let σ₀ : Fin q := ⟨0, hq⟩
  let center (m : ℕ) : R3 := (R₀ + 6 * L * ((m : ℝ) + 1)) • e0
  let bumpOrb (m : ℕ) (z : SpinSpace R3 q) : ℂ :=
    if z.2 = σ₀ then (scaledBump g L (center m) z.1 : ℂ) else 0
  let v : Fin Z → SpinSpace R3 q → ℂ := fun i z ↦
    if h : i.val < k then u ⟨i.val, h⟩ z else bumpOrb (i.val - k) z
  have hbp (m : ℕ) := scaledBump_props hg_cd hg_supp hg_l2 hL_pos (center m)
  have hv_cd (i : Fin Z) (σ : Fin q) : ContDiff ℝ ∞ (fun x : R3 ↦ v i (x, σ)) := by
    dsimp only [v]
    split_ifs with h
    · exact hu_cd ⟨i.val, h⟩ σ
    · dsimp only [bumpOrb]; split_ifs
      · exact Complex.ofRealCLM.contDiff.comp (hbp _).1
      · exact contDiff_const
  have hv_cpt (i : Fin Z) (σ : Fin q) : HasCompactSupport (fun x : R3 ↦ v i (x, σ)) := by
    dsimp only [v]
    split_ifs with h
    · exact hu_cpt ⟨i.val, h⟩ σ
    · dsimp only [bumpOrb]; split_ifs
      · exact (hbp _).2.2.1.comp_left Complex.ofReal_zero
      · exact HasCompactSupport.zero
  let wV : Fin Z → Fin q → W12 := fun i σ ↦
    TauCeti.W12Complex.ofSmoothCompactSupport (mu := (volume : Measure R3)) (Omega := ⊤)
      (hv_cd i σ) (hv_cpt i σ)
  have hwV_ae (i : Fin Z) (σ : Fin q) :
      (w12ToL2 (wV i σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ v i (x, σ) :=
    (w12ToL2_apply_ae (wV i σ)).trans (ae_of_restrict_top
      (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) (hv_cd i σ) (hv_cpt i σ)))
  let ψ : Fin Z → Lp ℂ 2 (spinMeasure R3 q) := fun i ↦ w12TupleToSpin (wV i)
  have hψ_ae (i : Fin Z) : (ψ i : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] v i :=
    w12TupleToSpin_ae_of_slices (hwV_ae i)
  have hψ_slice (i : Fin Z) (σ : Fin q) : w12ToL2 (wV i σ) = spinSliceCLM σ (ψ i) :=
    (spinSliceCLM_w12TupleToSpin (wV i) σ).symm
  have hψ_lt (i : Fin Z) (hi : i.val < k) : ψ i = φ ⟨i.val, hi⟩ := by
    apply Lp.ext
    filter_upwards [hψ_ae i, hφ_ae ⟨i.val, hi⟩] with z h1 h2
    rw [h1, h2]; simp [v, hi]
  have hcenter_norm (m : ℕ) : ‖center m‖ = R₀ + 6 * L * ((m : ℝ) + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
  have hcenter_diff (m₁ m₂ : ℕ) (hne : m₁ ≠ m₂) : 6 * L ≤ ‖center m₁ - center m₂‖ := by
    dsimp only [center]
    rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      show (R₀ + 6 * L * ((m₁ : ℝ) + 1)) - (R₀ + 6 * L * ((m₂ : ℝ) + 1)) =
        6 * L * ((m₁ : ℝ) - (m₂ : ℝ)) by ring,
      abs_mul, abs_of_pos (by positivity)]
    have habs1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
        have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
        have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
        linarith
    nlinarith
  have hsd := sep_of_disjoint_balls (k := k) (q := q) (Z := Z)
    hL_pos hcenter_norm hcenter_diff (v := v)
    (fun i hi z hz ↦ by
      by_contra hge; push Not at hge
      exact hz (by simp [v, hi, hR₀_zero ⟨i.val, hi⟩ z.2 z.1 hge]))
    (fun i hi z hz ↦ by
      by_contra hge; push Not at hge
      have : bumpOrb (i.val - k) z = 0 := by
        dsimp only [bumpOrb]; split_ifs
        · simp only [Complex.ofReal_eq_zero]; exact (hbp _).2.1 _ hge
        · rfl
      exact hz (by simp [v, hi, this]))
  have hsep := hsd.1
  have hdisj := hsd.2
  have hψ_orth : Orthonormal ℂ ψ := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · by_cases hi : i.val < k
      · rw [hψ_lt i hi]; exact hφ_orth.1 ⟨i.val, hi⟩
      · have hsq : ‖ψ i‖ ^ 2 = 1 := by
          rw [← lp_integral_norm_sq (ψ i)]
          have hae : (fun z : SpinSpace R3 q ↦ ‖ψ i z‖ ^ 2) =ᵐ[spinMeasure R3 q]
              fun z ↦ if z.2 = σ₀ then (scaledBump g L (center (i.val - k)) z.1) ^ 2 else 0 := by
            filter_upwards [hψ_ae i] with z hz
            rw [hz]; simp only [v, hi, ↓reduceDIte, bumpOrb]
            split_ifs
            · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
            · simp
          rw [integral_congr_ae hae,
            integral_spinMeasure _ (integrable_spinMeasure_of_forall fun σ ↦ by
              dsimp only
              split_ifs
              · exact ((continuous_pow 2).comp
                  (hbp _).1.continuous).integrable_of_hasCompactSupport
                  ((hbp _).2.2.1.comp_left (by simp))
              · exact integrable_zero _ _ _)]
          rw [Finset.sum_eq_single σ₀]
          · simpa only [↓reduceIte] using (hbp _).2.2.2.1
          · intro σ _ hσ; simp [hσ]
          · intro h; exact absurd (Finset.mem_univ σ₀) h
        nlinarith [norm_nonneg (ψ i)]
    · dsimp only
      by_cases hi : i.val < k
      · by_cases hj : j.val < k
        · rw [hψ_lt i hi, hψ_lt j hj]
          exact hφ_orth.2 (fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)))
        · rw [L2.inner_def]
          refine (integral_congr_ae (g := fun _ : SpinSpace R3 q ↦ (0 : ℂ)) ?_).trans
            (integral_zero (SpinSpace R3 q) ℂ)
          filter_upwards [hψ_ae i, hψ_ae j] with z h1 h2
          rw [h1, h2, RCLike.inner_apply', hdisj i j hij (Or.inr (not_lt.mp hj)) z]
      · rw [L2.inner_def]
        refine (integral_congr_ae (g := fun _ : SpinSpace R3 q ↦ (0 : ℂ)) ?_).trans
          (integral_zero (SpinSpace R3 q) ℂ)
        filter_upwards [hψ_ae i, hψ_ae j] with z h1 h2
        rw [h1, h2, RCLike.inner_apply', hdisj i j hij (Or.inl (not_lt.mp hi)) z]
  have hkin_bump (i : Fin Z) (hi : ¬ i.val < k) :
      (∑ σ : Fin q, dirichletEnergy (wV i σ)) = (L ^ 2)⁻¹ * K_g := by
    rw [Finset.sum_eq_single σ₀]
    · have h := dirichletEnergy_of_real_smooth_compact (hbp (i.val - k)).1 (hbp (i.val - k)).2.2.1
      have hg_cd : ContDiff ℝ ∞ (fun x ↦ (scaledBump g L (center (i.val - k)) x : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hbp (i.val - k)).1
      have hg_cpt : HasCompactSupport (fun x ↦ (scaledBump g L (center (i.val - k)) x : ℂ)) :=
        (hbp (i.val - k)).2.2.1.comp_left Complex.ofReal_zero
      have hw_eq : wV i σ₀ = TauCeti.W12Complex.ofSmoothCompactSupport
          (mu := (volume : Measure R3)) (Omega := ⊤) hg_cd hg_cpt := by
        apply w12ToL2_injective; apply Lp.ext
        filter_upwards [hwV_ae i σ₀, h.1] with x h1 h2
        rw [h1, h2]; simp [v, hi, bumpOrb]; rfl
      rw [hw_eq, h.2, (hbp (i.val - k)).2.2.2.2]
    · intro σ _ hσ
      have h0 := dirichletEnergy_of_real_smooth_compact (f := fun _ : R3 ↦ (0 : ℝ))
        contDiff_const HasCompactSupport.zero
      have hz_cd : ContDiff ℝ ∞ (fun _ : R3 ↦ ((0 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_const
      have hz_cpt : HasCompactSupport (fun _ : R3 ↦ ((0 : ℝ) : ℂ)) :=
        HasCompactSupport.zero.comp_left Complex.ofReal_zero
      have hw0 : wV i σ = TauCeti.W12Complex.ofSmoothCompactSupport
          (mu := (volume : Measure R3)) (Omega := ⊤) hz_cd hz_cpt := by
        apply w12ToL2_injective; apply Lp.ext
        filter_upwards [hwV_ae i σ, h0.1] with x h1 h2
        rw [h1, h2]; simp [v, hi, bumpOrb, hσ]
      rw [hw0, h0.2]; simp [gradient]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hL_kin : (1 / 2 : ℝ) * ((Z : ℝ) * ((L ^ 2)⁻¹ * K_g)) ≤ ε / 2 := by
    have hL1 : Real.sqrt ((Z : ℝ) * K_g / ε) + 1 ≤ L :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hsq : (Z : ℝ) * K_g / ε ≤ L ^ 2 := by
      have h1 := (sq_le_sq₀ (Real.sqrt_nonneg _) hL_pos.le).mpr (by linarith)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : (Z : ℝ) * K_g ≤ ε * L ^ 2 := by
      have h1 := (div_le_iff₀ hε).mp hsq; linarith
    have hdiv : (Z : ℝ) * ((L ^ 2)⁻¹ * K_g) ≤ ε := by
      rw [show (Z : ℝ) * ((L ^ 2)⁻¹ * K_g) = ((Z : ℝ) * K_g) / L ^ 2 by ring,
        div_le_iff₀ (pow_pos hL_pos 2)]
      exact hmul
    linarith
  have hL_coul : (1 / 2 : ℝ) * ((Z : ℝ) ^ 2 * (2 * L)⁻¹) ≤ ε / 2 := by
    have hL2 : (Z : ℝ) ^ 2 / ε + 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have hmul : (Z : ℝ) ^ 2 ≤ ε * L := by
      have h1 := (div_le_iff₀ hε).mp (by linarith : (Z : ℝ) ^ 2 / ε ≤ L); linarith
    have hdiv : (Z : ℝ) ^ 2 * (2 * L)⁻¹ ≤ ε := by
      rw [show (Z : ℝ) ^ 2 * (2 * L)⁻¹ = (Z : ℝ) ^ 2 / (2 * L) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨v, ψ, hv_cd, hv_cpt, hψ_ae, hψ_orth,
    padding_hartreeFockEnergy_le hkZ hφ_orth hψ_ae hψ_orth hψ_lt hψ_slice hL_pos hKg_nn
      hkin_bump hsep hdisj hL_kin hL_coul⟩

end PaperLib.LiebThirring

end
