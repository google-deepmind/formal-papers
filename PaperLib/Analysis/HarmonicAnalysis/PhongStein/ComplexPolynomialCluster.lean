/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexCutoff
public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.PolynomialCluster
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexWirtingerBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Two-Dimensional Complex Polynomial Cluster Oscillatory Integral Bounds

Establishes a two-dimensional complex analogue of the Phong--Stein polynomial cluster bound for
compactly supported $C^2$ amplitudes on $\mathbb{C} \simeq \mathbb{R}^2$. Given a holomorphic
polynomial $\Phi \in \mathbb{C}[X]$ with $\deg(\Phi') = k \ge 1$ and root enumeration
$z : \mathrm{Fin}\,k \to \mathbb{C}$ of $\Phi'$, and a $C_c^2(\mathbb{C}; \mathbb{C})$
amplitude $\varphi$, the oscillatory integrals with real-part phase $\mathrm{Re}\,\Phi(w)$ and
summed phase $\mathrm{Re}\,\Phi(w) + \mathrm{Im}\,\Phi(w)$ satisfy
\[
  \left\| \int_{\mathbb{C}} e^{i \theta(w)} \varphi(w)\,\mathrm{d}w \right\|
  \le C_k^{\mathbb{C}} \, R(\Phi'_{\mathrm{lead}}, z)^2 \, \|\varphi\|_{\mathrm{Sob}},
\]
where $\|\varphi\|_{\mathrm{Sob}}$ is the scale-invariant $2$-dimensional bump norm
`MeasureTheory.complexBumpNorm`, $R(\Phi'_{\mathrm{lead}}, z)$ is the root-cluster radius from
`MeasureTheory.phongSteinClusterRadius`, and $C_k^{\mathbb{C}}$ is an explicit degree-dependent
constant (`MeasureTheory.phongSteinComplexClusterConst`).

The proof decomposes $\varphi$ via `MeasureTheory.complexClusterCutoff` centered at the critical
points of $\Phi$ at scale $M$ (estimating the inner disk region of area $O(k M^2)$ directly) and
integrates by parts twice on the complement using the Wirtinger derivative $\partial_z$ and
pointwise cluster estimates from
`PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexWirtingerBounds`. All results are proved
under standard Lean axioms.

## References

* Reuben Wheeler, *Root structures of polynomials with sparse exponents*, arXiv:2204.05046
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set Filter
open scoped ContDiff Real Topology

namespace MeasureTheory

/-! ### Complex cluster constant -/

section ClusterConstant

/-- Explicit degree-dependent constant $C_k^{\mathbb{C}}$ in the two-dimensional Phong--Stein
complex polynomial cluster bound. -/
def phongSteinComplexClusterConst (k : ℕ) : ℝ :=
  16 * (k : ℝ) +
    (48 * (k : ℝ) ^ 3 +
      64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432 +
        ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2))) * (2 : ℝ) ^ (2 * k)

/-- Unfolding formula for `phongSteinComplexClusterConst`. -/
theorem phongSteinComplexClusterConst_def (k : ℕ) :
    phongSteinComplexClusterConst k =
      16 * (k : ℝ) +
        (48 * (k : ℝ) ^ 3 +
          64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432 +
            ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2))) * (2 : ℝ) ^ (2 * k) := by
  dsimp only [phongSteinComplexClusterConst]

/-- Nonnegativity of `phongSteinComplexClusterConst k`. -/
theorem phongSteinComplexClusterConst_nonneg (k : ℕ) :
    0 ≤ phongSteinComplexClusterConst k := by
  rw [phongSteinComplexClusterConst_def]
  positivity

/-- Positivity of `phongSteinComplexClusterConst k` for $k \ge 1$. -/
theorem phongSteinComplexClusterConst_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < phongSteinComplexClusterConst k := by
  rw [phongSteinComplexClusterConst_def]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

end ClusterConstant

/-! ### Inner and outer cutoff oscillatory integral bounds -/

section CutoffBounds

private lemma bddAbove_norm_of_hasCompactSupport {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) : BddAbove (Set.range fun u : ℂ ↦ ‖φ u‖) := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | _
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu : u ∉ Function.support φ := fun hmem ↦ by
      have := subset_tsupport φ hmem; rw [hemp] at this; exact Set.notMem_empty u this
    dsimp only
    rw [Function.notMem_support.mp hu, norm_zero]
  · obtain ⟨B, hB⟩ := hsupp.isCompact.bddAbove_image hφ.norm.continuousOn
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ tsupport φ
    · exact le_max_of_le_left (hB ⟨u, hu, rfl⟩)
    · have h0 : φ u = 0 := Function.notMem_support.mp fun hm ↦ hu (subset_tsupport φ hm)
      dsimp only; rw [h0, norm_zero]; exact le_max_right B 0

private lemma poly_eq_C_mul_prod_X_sub_C {P : ℂ[X]} {k : ℕ} (hdeg : P.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration P z) :
    P = C P.leadingCoeff * ∏ l : Fin k, (X - C (z l)) := by
  have h := hz.eq_C_mul_prod_X_sub_C (by
    change (P.map (RingHom.id ℂ)).natDegree ≤ Fintype.card (Fin k)
    rw [Polynomial.map_id, hdeg, Fintype.card_fin])
  change P.map (RingHom.id ℂ) =
    C (P.map (RingHom.id ℂ)).leadingCoeff * ∏ l : Fin k, (X - C (z l)) at h
  rwa [Polynomial.map_id] at h

private lemma inner_cutoff_integral_le {Φ : ℂ[X]} {k : ℕ} (z : Fin k → ℂ) {M : ℝ} (hM : 0 < M)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    let E : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * ((Φ.eval w).re : ℂ))
    let χ : ℂ → ℂ := complexClusterCutoff z M
    ‖∫ w : ℂ, E w * ((1 - χ w) * φ w)‖ ≤ 16 * (k : ℝ) * M ^ 2 * ⨆ w : ℂ, ‖φ w‖ := by
  intro E χ
  set A₀ : ℝ := ⨆ w : ℂ, ‖φ w‖
  have hA₀_nn : 0 ≤ A₀ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hφ_le_A₀ : ∀ w : ℂ, ‖φ w‖ ≤ A₀ :=
    fun w ↦ le_ciSup (bddAbove_norm_of_hasCompactSupport hφ.continuous hsupp) w
  have hE_norm : ∀ w : ℂ, ‖E w‖ = 1 := fun w ↦ by
    dsimp only [E]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hE_cont : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp Φ.continuous)))
  have hχ_cont : Continuous χ := (complexClusterCutoff_contDiff z M).continuous
  let K : Set ℂ := ⋃ l : Fin k, Metric.closedBall (z l) (2 * M)
  have hK_comp : IsCompact K := isCompact_iUnion fun l ↦ isCompact_closedBall (z l) (2 * M)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_vol : volume.real K ≤ 16 * (k : ℝ) * M ^ 2 := by
    have h1 := volume_real_iUnion_complexClosedBall_le z (r := 2 * M) (by positivity)
    linarith
  have hvan : ∀ w ∉ K, E w * ((1 - χ w) * φ w) = 0 := fun w hw ↦ by
    have hall : ∀ l : Fin k, 2 * M ≤ ‖w - z l‖ := fun l ↦ by
      by_contra hlt; push Not at hlt
      refine hw (Set.mem_iUnion.mpr ⟨l, Metric.mem_closedBall.mpr ?_⟩)
      simpa [dist_eq_norm] using hlt.le
    simp [χ, complexClusterCutoff_eq_one_of_forall_norm_ge z hM hall]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
  have hint : IntegrableOn (fun w ↦ E w * ((1 - χ w) * φ w)) K volume :=
    (hE_cont.mul ((continuous_const.sub hχ_cont).mul
      hφ.continuous)).continuousOn.integrableOn_compact hK_comp
  have hpt : ∀ w ∈ K, ‖E w * ((1 - χ w) * φ w)‖ ≤ A₀ := fun w _ ↦ by
    rw [norm_mul, hE_norm w, one_mul, norm_mul]
    exact (mul_le_mul (norm_one_sub_complexClusterCutoff_le_one z M w) (hφ_le_A₀ w)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ‖∫ w in K, E w * ((1 - χ w) * φ w)‖
      ≤ ∫ w in K, ‖E w * ((1 - χ w) * φ w)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w in K, A₀ := setIntegral_mono_on hint.norm
        (integrableOn_const hK_comp.measure_lt_top.ne) hK_meas hpt
    _ = volume.real K * A₀ := by simp [smul_eq_mul]
    _ ≤ (16 * (k : ℝ) * M ^ 2) * A₀ := mul_le_mul_of_nonneg_right hK_vol hA₀_nn

private lemma outer_cutoff_integral_le
    {Φ : ℂ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (‖Φ.derivative.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    let E : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * ((Φ.eval w).re : ℂ))
    let χ : ℂ → ℂ := complexClusterCutoff z M
    let A₀ : ℝ := ⨆ w : ℂ, ‖φ w‖
    let A₁ : ℝ := Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2)
    let A₂ : ℝ := ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖
    ‖∫ w : ℂ, E w * (χ w * φ w)‖ ≤
      (64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432 +
          ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2)) * (2 : ℝ) ^ (2 * k) +
        48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k)) * M ^ 2 * A₀ +
      (64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432) * (2 : ℝ) ^ (2 * k) +
        48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k)) * M ^ 2 * A₁ +
      4 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₂ := by
  intro E χ A₀ A₁ A₂
  let P : ℂ[X] := Φ.derivative
  have hE_norm : ∀ w : ℂ, ‖E w‖ = 1 := fun w ↦ by
    dsimp only [E]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hE_cont : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp Φ.continuous)))
  have hχ_cd : ContDiff ℝ 2 χ := (complexClusterCutoff_contDiff z M).of_le (by simp)
  let g : ℂ → ℂ := fun w ↦ χ w * φ w
  let U : Set ℂ := ⋃ l : Fin k, Metric.ball (z l) M
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hg_cd : ContDiff ℝ 2 g := hχ_cd.mul hφ
  have hg_supp : HasCompactSupport g := hsupp.mul_left
  have hg_zero : ∀ w ∈ U, g w = 0 := fun w hw ↦ by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hw
    have hle : ‖w - z l‖ ≤ M := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hl).le
    simp [g, χ, complexClusterCutoff_eq_zero_of_exists_norm_le z hM ⟨l, hle⟩]
  have hP_roots : ∀ w : ℂ, P.eval w = 0 → w ∈ U := fun w hPw ↦ by
    have hPne : P ≠ 0 := fun h0 ↦ by
      change P.natDegree = k at hdeg; rw [h0, natDegree_zero] at hdeg; omega
    have hfac : P = C P.leadingCoeff * ∏ l : Fin k, (X - C (z l)) :=
      poly_eq_C_mul_prod_X_sub_C hdeg hz
    rw [hfac, eval_mul, eval_C, eval_prod] at hPw
    rcases mul_eq_zero.mp hPw with hlc0 | hprod0
    · exact absurd hlc0 (leadingCoeff_ne_zero.mpr hPne)
    · obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp hprod0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hl
      exact Set.mem_iUnion.mpr ⟨l, Metric.mem_ball.mpr (by simp [hl, hM])⟩
  have hibp1 := integral_exp_I_re_mul_eq_wirtinger (F := Φ) hU_open (hg_cd.of_le (by norm_num))
    hg_supp hg_zero hP_roots
  let H₁ : ℂ → ℂ := fun u ↦ g u / P.eval u
  have hH₁_cd : ContDiff ℝ 2 H₁ :=
    contDiff_div_poly_of_vanish_on_open hU_open hg_cd hg_zero hP_roots
  have hH₁_supp : HasCompactSupport H₁ := hasCompactSupport_div_poly hg_supp P
  let h₁ : ℂ → ℂ := fun w ↦ 2 * Complex.I * wirtingerDz H₁ w
  have hh₁_cd : ContDiff ℝ 1 h₁ := contDiff_const.mul (contDiff_wirtingerDz hH₁_cd)
  have hh₁_supp : HasCompactSupport h₁ := (hasCompactSupport_wirtingerDz hH₁_supp).mul_left
  have hh₁_zero : ∀ w ∈ U, h₁ w = 0 := fun w hw ↦ by
    have hev : H₁ =ᶠ[𝓝 w] 0 := by
      filter_upwards [hU_open.mem_nhds hw] with u hu; simp [H₁, hg_zero u hu]
    simp [h₁, wirtingerDz_apply, hev.fderiv_eq]
  have hibp2 := integral_exp_I_re_mul_eq_wirtinger (F := Φ) hU_open hh₁_cd hh₁_supp hh₁_zero
    hP_roots
  let H₂ : ℂ → ℂ := fun u ↦ wirtingerDz H₁ u / P.eval u
  let F₂ : ℂ → ℂ := fun w ↦ 2 * Complex.I * wirtingerDz (fun u ↦ h₁ u / P.eval u) w
  have hH₂_cd : ContDiff ℝ 1 H₂ := by
    refine contDiff_div_poly_of_vanish_on_open hU_open (contDiff_wirtingerDz hH₁_cd) ?_ hP_roots
    intro w hw
    have hev : H₁ =ᶠ[𝓝 w] 0 := by
      filter_upwards [hU_open.mem_nhds hw] with u hu; simp [H₁, hg_zero u hu]
    simp [wirtingerDz_apply, hev.fderiv_eq]
  have hF₂_eq : ∀ w : ℂ, F₂ w = -4 * wirtingerDz H₂ w := fun w ↦ by
    have heq : (fun u ↦ h₁ u / P.eval u) = fun u ↦ (2 * Complex.I) * H₂ u := by
      ext u; dsimp only [h₁, H₂]; ring
    dsimp only [F₂]
    rw [heq, wirtingerDz_const_mul (hH₂_cd.differentiable one_ne_zero w)]
    calc 2 * Complex.I * (2 * Complex.I * wirtingerDz H₂ w)
        = (4 * Complex.I ^ 2) * wirtingerDz H₂ w := by ring
      _ = -4 * wirtingerDz H₂ w := by rw [Complex.I_sq]; ring
  let S_out : Set ℂ := tsupport φ \ U
  have hS_out_comp : IsCompact S_out := hsupp.isCompact.diff hU_open
  have hS_out_meas : MeasurableSet S_out := hS_out_comp.isClosed.measurableSet
  have hF₂_van : ∀ w ∉ S_out, E w * F₂ w = 0 := fun w hw ↦ by
    have hdiv_zero : ∀ u, (u ∈ U ∨ u ∉ tsupport φ) → h₁ u / P.eval u = 0 := fun u hu ↦ by
      rcases hu with huU | huT
      · simp [hh₁_zero u huU]
      · have hev_g : g =ᶠ[𝓝 u] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds huT] with v hv
          have hv0 : φ v = 0 := Function.notMem_support.mp fun hm ↦ hv (subset_tsupport φ hm)
          simp [g, hv0]
        have hev_H₁ : H₁ =ᶠ[𝓝 u] 0 := hev_g.mono fun v hv ↦ by simp [H₁, hv]
        simp [h₁, wirtingerDz_apply, hev_H₁.fderiv_eq]
    have hw_or : w ∈ U ∨ w ∉ tsupport φ := by
      simp only [S_out, Set.mem_sdiff, not_and, not_not] at hw; tauto
    have hev_out : (fun u ↦ h₁ u / P.eval u) =ᶠ[𝓝 w] 0 := by
      rcases hw_or with hwU | hwT
      · filter_upwards [hU_open.mem_nhds hwU] with u hu; exact hdiv_zero u (Or.inl hu)
      · filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hwT] with u hu
        exact hdiv_zero u (Or.inr hu)
    simp [F₂, wirtingerDz_apply, hev_out.fderiv_eq]
  have hEF₂_int : IntegrableOn (fun w ↦ E w * F₂ w) S_out volume := by
    have hdiv_cd : ContDiff ℝ 1 (fun u ↦ h₁ u / P.eval u) :=
      contDiff_div_poly_of_vanish_on_open hU_open hh₁_cd hh₁_zero hP_roots
    have hcont : Continuous (fun w ↦ E w * F₂ w) :=
      hE_cont.mul (continuous_const.mul (continuous_wirtingerDz hdiv_cd))
    exact hcont.continuousOn.integrableOn_compact hS_out_comp
  have hA₀_nn : 0 ≤ A₀ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hφ_le_A₀ : ∀ w : ℂ, ‖φ w‖ ≤ A₀ :=
    fun w ↦ le_ciSup (bddAbove_norm_of_hasCompactSupport hφ.continuous hsupp) w
  let K : Set ℂ := ⋃ l : Fin k, Metric.closedBall (z l) (2 * M)
  have hK_comp : IsCompact K := isCompact_iUnion fun l ↦ isCompact_closedBall (z l) (2 * M)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_vol : volume.real K ≤ 16 * (k : ℝ) * M ^ 2 := by
    have h1 := volume_real_iUnion_complexClosedBall_le z (r := 2 * M) (by positivity)
    linarith
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let Zmax : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l : Fin k ↦ ‖z l‖
  let R : ℝ := max (2 * M) (R₀ + Zmax)
  have hMR : M ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hR_bound : ∀ w ∈ S_out, ∀ l : Fin k, ‖w - z l‖ ≤ R := fun w hw l ↦ by
    have hwR : ‖w‖ ≤ R₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR₀ hw.1)
    have hzZ : ‖z l‖ ≤ Zmax := Finset.le_sup' (fun j : Fin k ↦ ‖z j‖) (Finset.mem_univ l)
    calc ‖w - z l‖ ≤ ‖w‖ + ‖z l‖ := norm_sub_le _ _
      _ ≤ R₀ + Zmax := add_le_add hwR hzZ
      _ ≤ R := le_max_right _ _
  let rmin : ℂ → ℝ := fun w ↦
    Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l : Fin k ↦ ‖w - z l‖
  have hrmin_cont : Continuous rmin :=
    Continuous.finset_inf'_apply ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l _ ↦
      continuous_norm.comp (continuous_id.sub continuous_const)
  have hS_rmin_ge : ∀ w ∈ S_out, M ≤ rmin w := fun w hw ↦
    Finset.le_inf' _ _ fun l _ ↦ by
      by_contra hlt; push Not at hlt
      exact hw.2 (Set.mem_iUnion.mpr ⟨l, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)⟩)
  let c₁₂ : ℝ := 4 * (3 * (k : ℝ) ^ 2 * 432 +
    ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2)) * (2 : ℝ) ^ (2 * k)
  let c₃ : ℝ := 8 * (k : ℝ) * 432 * (2 : ℝ) ^ (2 * k) * M
  let c₄ : ℝ := 4 * (2 : ℝ) ^ (2 * k) * M ^ 2
  let c₅ : ℝ := 12 * (k : ℝ) * (2 : ℝ) ^ (2 * k) * M ^ 4
  let c₆ : ℝ := 12 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k) * M ^ 4
  let b₁₂ : ℂ → ℝ := fun w ↦ K.indicator (fun _ ↦ c₁₂) w * ‖φ w‖
  let b₃ : ℂ → ℝ := fun w ↦ c₃ * (K.indicator (fun _ ↦ (1 : ℝ)) w * ‖fderiv ℝ φ w‖)
  let b₄ : ℂ → ℝ := fun w ↦ c₄ * ‖iteratedFDeriv ℝ 2 φ w‖
  let b₅ : ℂ → ℝ := fun w ↦ c₅ * (‖fderiv ℝ φ w‖ * S_out.indicator (fun u ↦ rmin u ^ (-3 : ℝ)) w)
  let b₆ : ℂ → ℝ := fun w ↦ c₆ * (‖φ w‖ * S_out.indicator (fun u ↦ rmin u ^ (-4 : ℝ)) w)
  obtain ⟨hb₁₂_int_raw, hb_int12_raw⟩ := integral_indicator_const_mul_norm_le hK_comp hφ.continuous
    (by positivity : 0 ≤ c₁₂) hφ_le_A₀
  have hb₁₂_int : Integrable b₁₂ volume := hb₁₂_int_raw
  have hb_int12 : ∫ w : ℂ, b₁₂ w ≤
      64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432 +
        ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2)) * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₀ := by
    calc ∫ w : ℂ, b₁₂ w ≤ volume.real K * (c₁₂ * A₀) := hb_int12_raw
      _ ≤ (16 * (k : ℝ) * M ^ 2) * (c₁₂ * A₀) := mul_le_mul_of_nonneg_right hK_vol (by positivity)
      _ = _ := by dsimp only [c₁₂]; ring
  have hDφ_norm_int : Integrable (fun w ↦ ‖fderiv ℝ φ w‖) volume :=
    (hφ.continuous_fderiv two_ne_zero).norm.integrable_of_hasCompactSupport (hsupp.fderiv ℝ).norm
  have hDφ_sq_int : Integrable (fun w ↦ ‖fderiv ℝ φ w‖ ^ 2) volume := by
    have hcont : Continuous (fun w ↦ ‖fderiv ℝ φ w‖ ^ 2) :=
      (hφ.continuous_fderiv two_ne_zero).norm.pow 2
    have hsupp2 : HasCompactSupport (fun w ↦ ‖fderiv ℝ φ w‖ ^ 2) :=
      (hsupp.fderiv ℝ).norm.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num)
    exact hcont.integrable_of_hasCompactSupport hsupp2
  have hb₃_int : Integrable b₃ volume := by
    have heq : b₃ = fun w ↦ c₃ * K.indicator (fun u ↦ ‖fderiv ℝ φ u‖) w := by
      ext w; by_cases hwK : w ∈ K <;> simp [b₃, hwK]
    rw [heq]; exact (hDφ_norm_int.indicator hK_meas).const_mul c₃
  have hb₄_int : Integrable b₄ volume :=
    ((hφ.continuous_iteratedFDeriv (m := 2) le_rfl).norm.integrable_of_hasCompactSupport
      (hsupp.iteratedFDeriv 2).norm).const_mul c₄
  have hb₅_int : Integrable b₅ volume := by
    have hcont : ContinuousOn (fun u ↦ ‖fderiv ℝ φ u‖ * rmin u ^ (-3 : ℝ)) S_out :=
      (hφ.continuous_fderiv two_ne_zero).norm.continuousOn.mul
        (hrmin_cont.continuousOn.rpow_const fun u hu ↦ Or.inl (hM.trans_le (hS_rmin_ge u hu)).ne')
    have heq : b₅ = fun w ↦
        c₅ * S_out.indicator (fun u ↦ ‖fderiv ℝ φ u‖ * rmin u ^ (-3 : ℝ)) w := by
      ext w; by_cases hwS : w ∈ S_out <;> simp [b₅, hwS]
    rw [heq]
    exact ((hcont.integrableOn_compact hS_out_comp).integrable_indicator hS_out_meas).const_mul c₅
  have hb₆_int : Integrable b₆ volume := by
    have hcont : ContinuousOn (fun u ↦ ‖φ u‖ * rmin u ^ (-4 : ℝ)) S_out :=
      hφ.continuous.norm.continuousOn.mul
        (hrmin_cont.continuousOn.rpow_const fun u hu ↦ Or.inl (hM.trans_le (hS_rmin_ge u hu)).ne')
    have heq : b₆ = fun w ↦ c₆ * S_out.indicator (fun u ↦ ‖φ u‖ * rmin u ^ (-4 : ℝ)) w := by
      ext w; by_cases hwS : w ∈ S_out <;> simp [b₆, hwS]
    rw [heq]
    exact ((hcont.integrableOn_compact hS_out_comp).integrable_indicator hS_out_meas).const_mul c₆
  have hb_int3 : ∫ w : ℂ, b₃ w ≤
      64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432) * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by
    have hK_sq : (fun w ↦ K.indicator (fun _ ↦ (1 : ℝ)) w ^ 2) =
        K.indicator (fun _ ↦ (1 : ℝ)) := by
      ext w; by_cases hwK : w ∈ K <;> simp [hwK]
    have hK_int : Integrable (K.indicator fun _ ↦ (1 : ℝ)) volume :=
      (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_meas
    have hmul_int :
        Integrable (fun w ↦ K.indicator (fun _ ↦ (1 : ℝ)) w * ‖fderiv ℝ φ w‖) volume := by
      have heq : (fun w ↦ K.indicator (fun _ ↦ (1 : ℝ)) w * ‖fderiv ℝ φ w‖) =
          K.indicator (fun w ↦ ‖fderiv ℝ φ w‖) := by
        ext w; by_cases hwK : w ∈ K <;> simp [hwK]
      rw [heq]; exact hDφ_norm_int.indicator hK_meas
    have hcs := integral_mul_le_sqrt_mul_sqrt_of_integrable hmul_int
      (by rw [hK_sq]; exact hK_int) hDφ_sq_int
    have hsqrtK : Real.sqrt (∫ w : ℂ, K.indicator (fun _ ↦ (1 : ℝ)) w ^ 2) ≤
        4 * Real.sqrt k * M := by
      rw [hK_sq, integral_indicator hK_meas]
      simp only [setIntegral_const, smul_eq_mul, mul_one]
      calc Real.sqrt (volume.real K)
          ≤ Real.sqrt (16 * (k : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hK_vol
        _ = Real.sqrt (4 ^ 2 * (k : ℝ) * M ^ 2) := by norm_num
        _ = 4 * Real.sqrt k * M := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num), Real.sqrt_sq hM.le]
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk_le : Real.sqrt k ≤ (k : ℝ) ^ 2 := by
      have hsq : Real.sqrt k ≤ k := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hk1]⟩
      nlinarith only [hk1, hsq]
    have hpow_nn : 0 ≤ (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by positivity
    calc ∫ w : ℂ, b₃ w
        = c₃ * ∫ w : ℂ, K.indicator (fun _ ↦ (1 : ℝ)) w * ‖fderiv ℝ φ w‖ := by
          simp only [b₃, integral_const_mul]
      _ ≤ c₃ * (Real.sqrt (∫ w : ℂ, K.indicator (fun _ ↦ (1 : ℝ)) w ^ 2) * A₁) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ c₃ * ((4 * Real.sqrt k * M) * A₁) := by gcongr
      _ = 32 * (k : ℝ) * Real.sqrt k * 432 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by
          dsimp only [c₃]; ring
      _ ≤ 64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432) * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by
          have : 32 * (k : ℝ) * Real.sqrt k * 432 ≤ 64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432) := by
            nlinarith only [hk_le, hk1]
          gcongr
  have hb_int4 : ∫ w : ℂ, b₄ w = 4 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₂ := by
    simp only [b₄, integral_const_mul, c₄, A₂]
  have hM2 : M ^ 4 * M ^ (-2 : ℝ) = M ^ 2 := by
    rw [← Real.rpow_natCast M 4, ← Real.rpow_add hM]
    norm_num [Real.rpow_natCast]
  obtain ⟨hS6_int, htail6_raw⟩ := integral_rmin_indicator_rpow_neg_le hk z hS_out_comp hM hMR
    (p := 6) (by norm_num) hS_rmin_ge hR_bound
  have hb_int5 : ∫ w : ℂ, b₅ w ≤ 48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by
    have hv_sq : (fun w ↦ (S_out.indicator (fun u ↦ rmin u ^ (-3 : ℝ)) w) ^ 2) =
        S_out.indicator (fun u ↦ rmin u ^ (-6 : ℝ)) := by
      ext w
      by_cases hwS : w ∈ S_out
      · simp only [hwS, Set.indicator_of_mem]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hM.trans_le (hS_rmin_ge w hwS)).le]
        norm_num
      · simp [hwS]
    have hv_int : Integrable (fun w ↦ ‖fderiv ℝ φ w‖ *
        S_out.indicator (fun u ↦ rmin u ^ (-3 : ℝ)) w) volume := by
      have hc5 : c₅ ≠ 0 := by positivity
      simpa [b₅, ← mul_assoc, inv_mul_cancel₀ hc5] using hb₅_int.const_mul c₅⁻¹
    have hcs := integral_mul_le_sqrt_mul_sqrt_of_integrable hv_int hDφ_sq_int
      (by rw [hv_sq]; exact hS6_int)
    have htail6 : ∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-6 : ℝ)) w ≤
        (k : ℝ) * (2 * M ^ (-4 : ℝ)) := by
      have hpi : 2 * Real.pi / ((6 : ℝ) - 2) ≤ 2 := by linarith [Real.pi_le_four]
      calc ∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-6 : ℝ)) w
          ≤ (k : ℝ) * ((2 * Real.pi / ((6 : ℝ) - 2)) * M ^ (2 - (6 : ℝ))) := htail6_raw
        _ ≤ (k : ℝ) * (2 * M ^ (-4 : ℝ)) := by
            rw [show (2 - (6 : ℝ)) = -4 by norm_num]; gcongr
    have hsqrt6 : Real.sqrt (∫ w : ℂ, (S_out.indicator (fun u ↦ rmin u ^ (-3 : ℝ)) w) ^ 2) ≤
        Real.sqrt (2 * (k : ℝ)) * M ^ (-2 : ℝ) := by
      rw [hv_sq]
      calc Real.sqrt (∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-6 : ℝ)) w)
          ≤ Real.sqrt ((k : ℝ) * (2 * M ^ (-4 : ℝ))) := Real.sqrt_le_sqrt htail6
        _ = Real.sqrt ((2 * (k : ℝ)) * (M ^ (-2 : ℝ)) ^ 2) := by
            congr 1; rw [← Real.rpow_natCast (M ^ (-2 : ℝ)) 2, ← Real.rpow_mul hM.le]; ring_nf
        _ = Real.sqrt (2 * (k : ℝ)) * M ^ (-2 : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hM.le _)]
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk_le : Real.sqrt (2 * (k : ℝ)) ≤ 2 * (k : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hk1]⟩
    have hk2_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk1]
    calc ∫ w : ℂ, b₅ w
        = c₅ * ∫ w : ℂ, ‖fderiv ℝ φ w‖ * S_out.indicator (fun u ↦ rmin u ^ (-3 : ℝ)) w := by
          simp only [b₅, integral_const_mul]
      _ ≤ c₅ * (A₁ * Real.sqrt (∫ w : ℂ, (S_out.indicator (fun u ↦ rmin u ^ (-3 : ℝ)) w) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ c₅ * (A₁ * (Real.sqrt (2 * (k : ℝ)) * M ^ (-2 : ℝ))) := by gcongr
      _ = 12 * (k : ℝ) * Real.sqrt (2 * (k : ℝ)) * (2 : ℝ) ^ (2 * k) *
            (M ^ 4 * M ^ (-2 : ℝ)) * A₁ := by dsimp only [c₅]; ring
      _ = 12 * (k : ℝ) * Real.sqrt (2 * (k : ℝ)) * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by
          rw [hM2]
      _ ≤ 12 * (k : ℝ) * (2 * (k : ℝ)) * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by gcongr
      _ = 24 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by ring
      _ ≤ 48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₁ := by
          have : 24 * (k : ℝ) ^ 2 ≤ 48 * (k : ℝ) ^ 3 := by
            nlinarith only [hk2_le, show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity]
          gcongr
  obtain ⟨hS4_int, htail4_raw⟩ := integral_rmin_indicator_rpow_neg_le hk z hS_out_comp hM hMR
    (p := 4) (by norm_num) hS_rmin_ge hR_bound
  have hb_int6 : ∫ w : ℂ, b₆ w ≤ 48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₀ := by
    have htail4 : ∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-4 : ℝ)) w ≤
        (k : ℝ) * (4 * M ^ (-2 : ℝ)) := by
      have hpi : 2 * Real.pi / ((4 : ℝ) - 2) ≤ 4 := by linarith [Real.pi_le_four]
      calc ∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-4 : ℝ)) w
          ≤ (k : ℝ) * ((2 * Real.pi / ((4 : ℝ) - 2)) * M ^ (2 - (4 : ℝ))) := htail4_raw
        _ ≤ (k : ℝ) * (4 * M ^ (-2 : ℝ)) := by
            rw [show (2 - (4 : ℝ)) = -2 by norm_num]; gcongr
    calc ∫ w : ℂ, b₆ w
        ≤ ∫ w : ℂ, (c₆ * A₀) * S_out.indicator (fun u ↦ rmin u ^ (-4 : ℝ)) w :=
          integral_mono hb₆_int (hS4_int.const_mul (c₆ * A₀)) fun w ↦ by
            by_cases hwS : w ∈ S_out
            · simp only [b₆, hwS, Set.indicator_of_mem]
              have hrnn : 0 ≤ rmin w ^ (-4 : ℝ) :=
                Real.rpow_nonneg (hM.trans_le (hS_rmin_ge w hwS)).le _
              calc c₆ * (‖φ w‖ * rmin w ^ (-4 : ℝ))
                  ≤ c₆ * (A₀ * rmin w ^ (-4 : ℝ)) := by gcongr; exact hφ_le_A₀ w
                _ = c₆ * A₀ * rmin w ^ (-4 : ℝ) := by ring
            · simp [b₆, hwS]
      _ = (c₆ * A₀) * ∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-4 : ℝ)) w :=
          integral_const_mul _ _
      _ ≤ (c₆ * A₀) * ((k : ℝ) * (4 * M ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left htail4 (by positivity)
      _ = 48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k) * (M ^ 4 * M ^ (-2 : ℝ)) * A₀ := by
          dsimp only [c₆]; ring
      _ = 48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₀ := by rw [hM2]
  have hb_sum_int : Integrable (fun w ↦ b₁₂ w + b₃ w + b₄ w + b₅ w + b₆ w) volume :=
    (((hb₁₂_int.add hb₃_int).add hb₄_int).add hb₅_int).add hb₆_int
  have h_outer_bound : ‖∫ w : ℂ, E w * g w‖ ≤
      ∫ w : ℂ, (b₁₂ w + b₃ w + b₄ w + b₅ w + b₆ w) := by
    rw [hibp1, hibp2, ← setIntegral_eq_integral_of_forall_compl_eq_zero hF₂_van]
    have hpt : ∀ w ∈ S_out, ‖E w * F₂ w‖ ≤ b₁₂ w + b₃ w + b₄ w + b₅ w + b₆ w := fun w hw ↦ by
      have hw_out : ∀ l : Fin k, M ≤ ‖w - z l‖ := fun l ↦ by
        by_contra hlt; push Not at hlt
        exact hw.2 (Set.mem_iUnion.mpr ⟨l, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)⟩)
      rw [norm_mul, hE_norm w, one_mul, hF₂_eq w, norm_mul, show ‖(-4 : ℂ)‖ = 4 by norm_num]
      simpa only [b₁₂, b₃, b₄, b₅, b₆, Set.indicator_of_mem hw] using
        complexCluster_outer_integrand_le hk hdeg hz hM hclust hφ hw_out
    have hnn : ∀ w : ℂ, 0 ≤ b₁₂ w + b₃ w + b₄ w + b₅ w + b₆ w := fun w ↦ by
      have h1 : 0 ≤ b₁₂ w := mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) w)
        (norm_nonneg _)
      have h2 : 0 ≤ b₃ w := mul_nonneg (by positivity)
        (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) (norm_nonneg _))
      have h3 : 0 ≤ b₄ w := mul_nonneg (by positivity) (norm_nonneg _)
      have h4 : 0 ≤ b₅ w := mul_nonneg (by positivity)
        (mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun u hu ↦
          Real.rpow_nonneg (hM.trans_le (hS_rmin_ge u hu)).le _) w))
      have h5 : 0 ≤ b₆ w := mul_nonneg (by positivity)
        (mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun u hu ↦
          Real.rpow_nonneg (hM.trans_le (hS_rmin_ge u hu)).le _) w))
      linarith only [h1, h2, h3, h4, h5]
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hEF₂_int.norm hb_sum_int.integrableOn hS_out_meas hpt).trans
        (setIntegral_le_integral hb_sum_int (.of_forall hnn)))
  have hsum_eq : ∫ w : ℂ, (b₁₂ w + b₃ w + b₄ w + b₅ w + b₆ w) =
      (∫ w : ℂ, b₁₂ w) + (∫ w : ℂ, b₃ w) + (∫ w : ℂ, b₄ w) +
      (∫ w : ℂ, b₅ w) + (∫ w : ℂ, b₆ w) := by
    have h123 : Integrable (fun w ↦ b₁₂ w + b₃ w) volume := hb₁₂_int.add hb₃_int
    have h1234 : Integrable (fun w ↦ b₁₂ w + b₃ w + b₄ w) volume := h123.add hb₄_int
    have h12345 : Integrable (fun w ↦ b₁₂ w + b₃ w + b₄ w + b₅ w) volume := h1234.add hb₅_int
    rw [integral_add h12345 hb₆_int, integral_add h1234 hb₅_int,
      integral_add h123 hb₄_int, integral_add hb₁₂_int hb₃_int]
  linarith only [h_outer_bound, hsum_eq, hb_int12, hb_int3, hb_int4, hb_int5, hb_int6]

end CutoffBounds

/-! ### Two-dimensional Phong--Stein complex polynomial cluster bounds -/

section ComplexPolynomialCluster

/-- **2D Phong--Stein complex polynomial cluster bound** (given a positive cluster witness $M$):
for any complex polynomial $\Phi \in \mathbb{C}[X]$ with $\deg(\Phi') = k \ge 1$ and root
enumeration $z : \mathrm{Fin}\,k \to \mathbb{C}$ of $\Phi'$, if every root $j$ admits a cluster
$C \ni j$ satisfying $M^{|C|+1} \|\Phi'_{\mathrm{lead}}\| \prod_{l \notin C} \|z_j - z_l\| \ge 1$,
then for every compactly supported $C^2$ amplitude $\varphi : \mathbb{C} \to \mathbb{C}$,
$\left\|\int_{\mathbb{C}} e^{i\,\mathrm{Re}\,\Phi(w)} \varphi(w)\,\mathrm{d}w\right\|
\le C_k^{\mathbb{C}} M^2 \|\varphi\|_{\mathrm{Sob}}$. -/
theorem norm_integral_exp_I_re_complex_polynomial_le_cluster_of_bound
    {Φ : ℂ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (‖Φ.derivative.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ‖∫ w : ℂ, Complex.exp (Complex.I * ((Φ.eval w).re : ℂ)) * φ w‖ ≤
      phongSteinComplexClusterConst k * M ^ 2 * complexBumpNorm φ := by
  let E : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * ((Φ.eval w).re : ℂ))
  let χ : ℂ → ℂ := complexClusterCutoff z M
  have hE_cont : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp Φ.continuous)))
  have hχ_cont : Continuous χ := (complexClusterCutoff_contDiff z M).continuous
  have hsplit : ∫ w : ℂ, E w * φ w =
      (∫ w : ℂ, E w * ((1 - χ w) * φ w)) + ∫ w : ℂ, E w * (χ w * φ w) := by
    have hpt : (fun w ↦ E w * φ w) = fun w ↦ E w * ((1 - χ w) * φ w) + E w * (χ w * φ w) := by
      ext w; ring
    have hin : Integrable (fun w ↦ E w * ((1 - χ w) * φ w)) volume :=
      (hE_cont.mul ((continuous_const.sub hχ_cont).mul
        hφ.continuous)).integrable_of_hasCompactSupport hsupp.mul_left.mul_left
    have hout : Integrable (fun w ↦ E w * (χ w * φ w)) volume :=
      (hE_cont.mul (hχ_cont.mul hφ.continuous)).integrable_of_hasCompactSupport
        hsupp.mul_left.mul_left
    rw [hpt, integral_add hin hout]
  set A₀ : ℝ := ⨆ w : ℂ, ‖φ w‖
  set A₁ : ℝ := Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2)
  set A₂ : ℝ := ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖
  have hA₁_nn : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hA₂_nn : 0 ≤ A₂ := integral_nonneg fun _ ↦ norm_nonneg _
  have hin := inner_cutoff_integral_le (Φ := Φ) z hM hφ hsupp
  have hout := outer_cutoff_integral_le hk hdeg hz hM hclust hφ hsupp
  have hk_1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h_coeff0 :
      16 * (k : ℝ) * M ^ 2 * A₀ +
        (64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432 +
            ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2)) * (2 : ℝ) ^ (2 * k) +
          48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k)) * M ^ 2 * A₀ =
      phongSteinComplexClusterConst k * M ^ 2 * A₀ := by
    rw [phongSteinComplexClusterConst_def]; ring
  have h_coeff1 :
      (64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432) * (2 : ℝ) ^ (2 * k) +
        48 * (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k)) * M ^ 2 * A₁ ≤
      phongSteinComplexClusterConst k * M ^ 2 * A₁ := by
    rw [phongSteinComplexClusterConst_def]
    have hnn : 0 ≤ (16 * (k : ℝ) +
        64 * (k : ℝ) * ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2) * (2 : ℝ) ^ (2 * k)) *
        M ^ 2 * A₁ := by positivity
    linarith only [hnn]
  have h_coeff2 :
      4 * (2 : ℝ) ^ (2 * k) * M ^ 2 * A₂ ≤ phongSteinComplexClusterConst k * M ^ 2 * A₂ := by
    rw [phongSteinComplexClusterConst_def]
    have h4 : (4 : ℝ) ≤ 48 * (k : ℝ) ^ 3 := by
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_1
      linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (2 * k) * M ^ 2 * A₂ := by positivity
    have hnn : 0 ≤ (16 * (k : ℝ) +
        64 * (k : ℝ) * (3 * (k : ℝ) ^ 2 * 432 +
          ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2)) * (2 : ℝ) ^ (2 * k)) * M ^ 2 * A₂ := by
      positivity
    nlinarith only [h4, hpos, hnn]
  calc ‖∫ w : ℂ, E w * φ w‖
      ≤ ‖∫ w : ℂ, E w * ((1 - χ w) * φ w)‖ + ‖∫ w : ℂ, E w * (χ w * φ w)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ phongSteinComplexClusterConst k * M ^ 2 * A₀ +
          phongSteinComplexClusterConst k * M ^ 2 * A₁ +
          phongSteinComplexClusterConst k * M ^ 2 * A₂ := by
        linarith only [hin, hout, h_coeff0, h_coeff1, h_coeff2]
    _ = phongSteinComplexClusterConst k * M ^ 2 * complexBumpNorm φ := by
        rw [complexBumpNorm_def]; ring

/-- **2D Phong--Stein complex polynomial cluster bound** (in terms of `phongSteinClusterRadius`):
for any complex polynomial $\Phi \in \mathbb{C}[X]$ with $\deg(\Phi') = k \ge 1$ and root
enumeration $z : \mathrm{Fin}\,k \to \mathbb{C}$ of $\Phi'$, and any compactly supported $C^2$
amplitude $\varphi : \mathbb{C} \to \mathbb{C}$,
$\left\|\int_{\mathbb{C}} e^{i\,\mathrm{Re}\,\Phi(w)} \varphi(w)\,\mathrm{d}w\right\|
\le C_k^{\mathbb{C}} R(\Phi'_{\mathrm{lead}}, z)^2 \|\varphi\|_{\mathrm{Sob}}$. -/
theorem norm_integral_exp_I_re_complex_polynomial_le_cluster
    {Φ : ℂ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ‖∫ w : ℂ, Complex.exp (Complex.I * ((Φ.eval w).re : ℂ)) * φ w‖ ≤
      phongSteinComplexClusterConst k *
        phongSteinClusterRadius Φ.derivative.leadingCoeff z ^ 2 * complexBumpNorm φ := by
  have hyL : Φ.derivative.leadingCoeff ≠ 0 := fun h0 ↦ by
    rw [leadingCoeff_eq_zero.mp h0, natDegree_zero] at hdeg; omega
  exact norm_integral_exp_I_re_complex_polynomial_le_cluster_of_bound hk hdeg hz
    (phongSteinClusterRadius_pos hk hyL z)
    (phongSteinClusterRadius_spec hk hyL z) hφ hsupp

/-- **2D Phong--Stein complex polynomial cluster bound for `complexOscPhase`** (given a positive
cluster witness $M$): for $\theta_\Phi(w) = \mathrm{Re}\,\Phi(w) + \mathrm{Im}\,\Phi(w)$,
$\left\|\int_{\mathbb{C}} e^{i\,\theta_\Phi(w)} \varphi(w)\,\mathrm{d}w\right\|
\le C_k^{\mathbb{C}} M^2 \|\varphi\|_{\mathrm{Sob}}$. -/
theorem norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster_of_bound
    {Φ : ℂ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (‖Φ.derivative.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase Φ w : ℂ)) * φ w‖ ≤
      phongSteinComplexClusterConst k * M ^ 2 * complexBumpNorm φ := by
  let c : ℂ := 1 - Complex.I
  have hc : c ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [c] at hre
  have hc_norm : 1 ≤ ‖c‖ := by
    have hsq : 1 ≤ ‖c‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [c]
    nlinarith only [hsq, norm_nonneg c]
  let Ψ : ℂ[X] := C c * Φ
  have hΨ_deriv : Ψ.derivative = C c * Φ.derivative := by simp [Ψ, derivative_mul]
  have hΨ_deg : Ψ.derivative.natDegree = k := by rw [hΨ_deriv, natDegree_C_mul hc, hdeg]
  have hΨ_roots : Polynomial.IsRootEnumeration Ψ.derivative z := by
    rw [Polynomial.isRootEnumeration_iff, hΨ_deriv]
    simpa [Polynomial.roots_C_mul _ hc] using Polynomial.isRootEnumeration_iff.mp hz
  have hΨ_lc : ‖Φ.derivative.leadingCoeff‖ ≤ ‖Ψ.derivative.leadingCoeff‖ := by
    rw [hΨ_deriv, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc_norm
  have hΨ_clust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (‖Ψ.derivative.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖) := fun j ↦ by
    obtain ⟨S, hjS, hS⟩ := hclust j
    exact ⟨S, hjS, hS.trans (by gcongr)⟩
  have heq : (fun w : ℂ ↦ Complex.exp (Complex.I * (complexOscPhase Φ w : ℂ)) * φ w) =
      fun w : ℂ ↦ Complex.exp (Complex.I * ((Ψ.eval w).re : ℂ)) * φ w := by
    ext w; rw [complexOscPhase_eq_re]
  rw [heq]
  exact norm_integral_exp_I_re_complex_polynomial_le_cluster_of_bound hk hΨ_deg hΨ_roots hM
    hΨ_clust hφ hsupp

/-- **2D Phong--Stein complex polynomial cluster bound for `complexOscPhase`** (in terms of
`phongSteinClusterRadius`):
$\left\|\int_{\mathbb{C}} e^{i\,\theta_\Phi(w)} \varphi(w)\,\mathrm{d}w\right\|
\le C_k^{\mathbb{C}} R(\Phi'_{\mathrm{lead}}, z)^2 \|\varphi\|_{\mathrm{Sob}}$. -/
theorem norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster
    {Φ : ℂ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase Φ w : ℂ)) * φ w‖ ≤
      phongSteinComplexClusterConst k *
        phongSteinClusterRadius Φ.derivative.leadingCoeff z ^ 2 * complexBumpNorm φ := by
  have hyL : Φ.derivative.leadingCoeff ≠ 0 := fun h0 ↦ by
    rw [leadingCoeff_eq_zero.mp h0, natDegree_zero] at hdeg; omega
  exact norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster_of_bound hk hdeg hz
    (phongSteinClusterRadius_pos hk hyL z)
    (phongSteinClusterRadius_spec hk hyL z) hφ hsupp

end ComplexPolynomialCluster

/-! ### Intended-domain and scaling witnesses -/

section Witnesses

/-- **Cubic complex-polynomial cluster witness**: for $\Phi(w) = w^3 - 3w$, $\Phi'(w) = 3(w-1)(w+1)$
has root enumeration $z = (1, -1)$, positive cluster radius bounded above by $6^{-1/2}$, and
satisfies the two-dimensional Phong--Stein cluster bounds for both $\mathrm{Re}\,\Phi$ and
$\mathrm{Re}\,\Phi + \mathrm{Im}\,\Phi$ against every $C_c^2(\mathbb{C}; \mathbb{C})$ amplitude. -/
theorem norm_integral_exp_I_complex_sq_cluster_le :
    let Φ : ℂ[X] := X ^ 3 - C 3 * X
    let z : Fin 2 → ℂ := ![1, -1]
    Polynomial.IsRootEnumeration Φ.derivative z ∧
    0 < phongSteinClusterRadius Φ.derivative.leadingCoeff z ∧
    phongSteinClusterRadius Φ.derivative.leadingCoeff z ≤ (6 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    ∀ {φ : ℂ → ℂ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ‖∫ w : ℂ, Complex.exp (Complex.I * ((Φ.eval w).re : ℂ)) * φ w‖ ≤
        phongSteinComplexClusterConst 2 *
          phongSteinClusterRadius Φ.derivative.leadingCoeff z ^ 2 * complexBumpNorm φ ∧
      ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase Φ w : ℂ)) * φ w‖ ≤
        phongSteinComplexClusterConst 2 *
          phongSteinClusterRadius Φ.derivative.leadingCoeff z ^ 2 * complexBumpNorm φ := by
  intro Φ z
  have hd_eq : Φ.derivative = C 3 * X ^ 2 - C 3 := by
    simp [Φ, derivative_sub, derivative_pow, derivative_mul, derivative_X, derivative_C]
  have hdeg : Φ.derivative.natDegree = 2 := by rw [hd_eq]; compute_degree!
  have hlead : Φ.derivative.leadingCoeff = 3 := by rw [leadingCoeff, hdeg, hd_eq]; simp
  have hz : Polynomial.IsRootEnumeration Φ.derivative z := by
    rw [Polynomial.isRootEnumeration_iff]
    have hfac : Φ.derivative.map (algebraMap ℂ ℂ) = C 3 * ((X - C 1) * (X - C (-1))) := by
      change Φ.derivative.map (RingHom.id ℂ) = _
      rw [Polynomial.map_id, hd_eq, map_neg, map_one]
      ring
    rw [hfac, Polynomial.roots_C_mul _ (by norm_num),
      Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [z, Fin.univ_succ]
  have hyL : Φ.derivative.leadingCoeff ≠ 0 := by rw [hlead]; norm_num
  have hpos := phongSteinClusterRadius_pos (by norm_num : 0 < 2) hyL z
  have hle : phongSteinClusterRadius Φ.derivative.leadingCoeff z ≤ (6 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine phongSteinClusterRadius_le_of_bound (by norm_num) _ z
      (Real.rpow_pos_of_pos (by norm_num) _) fun j ↦ ⟨{j}, Finset.mem_singleton_self j, ?_⟩
    rw [Finset.card_singleton, hlead]
    have hprod : ∏ l ∈ Finset.univ \ {j}, ‖z j - z l‖ = 2 := by
      rw [show Finset.univ \ ({j} : Finset (Fin 2)) = {1 - j} from by fin_cases j <;> decide,
        Finset.prod_singleton]
      fin_cases j <;> simp only [z, Fin.isValue] <;> norm_num
    rw [hprod, show ‖(3 : ℂ)‖ = 3 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  refine ⟨hz, hpos, hle, fun hφ hsupp ↦ ?_⟩
  exact ⟨norm_integral_exp_I_re_complex_polynomial_le_cluster (by norm_num) hdeg hz hφ hsupp,
    norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster (by norm_num) hdeg hz hφ
      hsupp⟩

/-- **Bump-norm scaling witness**: the explicit smooth bump $\varphi(w) = 1 - \chi_{\{0\}, 1}(w)$
satisfies $\varphi \in C_c^2(\mathbb{C}; \mathbb{C})$, $1 \le \|\varphi\|_{\mathrm{Sob}}$, and
exact dilation invariance $\|\varphi(\sigma^{-1}\cdot)\|_{\mathrm{Sob}} =
\|\varphi\|_{\mathrm{Sob}}$
for every $\sigma > 0$. -/
theorem complexBumpNorm_smul_scaling_witness :
    let φ : ℂ → ℂ := fun w ↦ 1 - complexClusterCutoff (![0]) 1 w
    ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ 0 < complexBumpNorm φ ∧
    ∀ {σ : ℝ}, 0 < σ → complexBumpNorm (fun w ↦ φ (σ⁻¹ • w)) = complexBumpNorm φ := by
  intro φ
  have hcd : ContDiff ℝ 2 φ :=
    contDiff_const.sub ((complexClusterCutoff_contDiff (![0]) 1).of_le (by simp))
  have hsupp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2) ?_
    intro w hw
    by_contra hnot
    have hge : ∀ l : Fin 1, 2 * (1 : ℝ) ≤ ‖w - (![0] l)‖ := fun l ↦ by
      fin_cases l
      by_contra hlt; push Not at hlt
      exact hnot (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hlt.le))
    have h1 := complexClusterCutoff_eq_one_of_forall_norm_ge (![0]) zero_lt_one hge
    exact hw (by simp [φ, h1])
  have h0 : φ 0 = 1 := by
    have hcut := complexClusterCutoff_eq_zero_of_exists_norm_le (![0]) zero_lt_one (w := 0)
      ⟨0, by simp⟩
    simp [φ, hcut]
  have hpos : 0 < complexBumpNorm φ := by
    have h1 := norm_le_complexBumpNorm hcd.continuous hsupp 0
    rw [h0, norm_one] at h1
    linarith
  exact ⟨hcd, hsupp, hpos, fun hσ ↦ complexBumpNorm_comp_smul_inv φ hσ⟩

end Witnesses

end MeasureTheory
