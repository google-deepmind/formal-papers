module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Boundary-Distance Ball Inclusion and Harmonic Chordal Lower Bounds

This module provides two reusable geometric and analytic tools for planar harmonic mappings
$F = H + \overline{G}$ and continuous open/injective maps on finite-dimensional real normed spaces:

1. **Boundary-distance ball inclusion** (generalizing the Jordan-curve boundary inclusion step via
   connectedness and Brouwer's Invariance of Domain from
   `TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`): if a continuous map on a closed ball in
   a proper real normed space has open image on the open ball and sends the bounding sphere outside
   `Metric.ball (f x) R`, then `Metric.ball (f x) R ⊆ f '' Metric.ball x s`. When the domain is a
   finite-dimensional real normed space (in particular `ℂ`), injectivity on the open ball
   automatically supplies openness of the image and yields an open connected preimage domain
   `Ω = U ∩ f ⁻¹' Metric.ball w₀ R` mapping univalently onto `Metric.ball w₀ R`.
2. **Radial fundamental theorem of calculus and harmonic chordal lower bounds**: for analytic
   functions `H, G : ℂ → ℂ` on an open or closed disc around `0` with second-derivative sum bounded
   by `L` and lower distortion at the origin bounded below by `lam ≤ |‖H'(0)‖ - ‖G'(0)‖|`, the
   harmonic mapping $F = H + \overline{G}$ satisfies the chordal lower bound
   `(lam - L * s) * ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖` on discs of radius `s ≤ R`, with explicit
   univalence and half-stretch corollaries guarded against division by zero.

## Main declarations

* `Complex.ball_subset_image_ball_of_isOpen_image`,
  `Complex.ball_subset_image_ball_of_continuousOn_of_injOn`,
  `Complex.exists_open_connected_preimage_ball_of_continuousOn_of_injOn`: boundary-distance ball
  inclusion and connected univalent preimage of a covered open ball.
* `Complex.abs_norm_sub_norm_mul_le_norm_add_conj_mul`,
  `Complex.deriv_sub_deriv_zero_eq_radial_integral`,
  `Complex.norm_deriv_sub_deriv_zero_le_mul_integral`: pointwise lower distortion bound and radial
  fundamental theorem of calculus for analytic derivatives.
* `Complex.sub_mul_norm_sub_le_norm_add_conj_sub_ball`,
  `Complex.sub_mul_norm_sub_le_norm_add_conj_sub_closedBall`: chordal lower bounds for harmonic
  mappings $F = H + \overline{G}$ on open and closed discs.
* `Complex.injOn_add_conj_ball_of_mul_lt`, `Complex.injOn_add_conj_ball_of_lt_div`,
  `Complex.injOn_add_conj_closedBall_of_mul_lt`, `Complex.injOn_add_conj_closedBall_of_lt_div`,
  `Complex.half_mul_norm_sub_le_norm_add_conj_sub_ball`,
  `Complex.half_mul_norm_sub_le_norm_add_conj_sub_ball_of_le_div`,
  `Complex.half_mul_norm_sub_le_norm_add_conj_sub_closedBall`,
  `Complex.half_mul_norm_sub_le_norm_add_conj_sub_closedBall_of_le_div`: univalence and
  half-stretch corollaries on open and closed discs.

## References

* Vasudevarao Allu, Rohit Kumar, *Landau-Bloch type theorem for elliptic and $K$-quasiregular
  harmonic mappings*, arXiv:2212.09021 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Boundary-distance ball inclusion and connected preimage domains -/

section BoundaryBall

/-- **Boundary-distance ball inclusion (open-image form):** let `E` be a proper normed additive
commutative group and `F` be a real normed space, let `s > 0`, and let `f : E → F` be continuous
on `Metric.closedBall x s` with open image `f '' Metric.ball x s`. If `R ≤ ‖f z - f x‖` for every
`z ∈ Metric.sphere x s`, then `Metric.ball (f x) R ⊆ f '' Metric.ball x s`. -/
theorem ball_subset_image_ball_of_isOpen_image {E F : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {s R : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn f (Metric.closedBall x s))
    (hopen : IsOpen (f '' Metric.ball x s))
    (hsphere : ∀ z ∈ Metric.sphere x s, R ≤ ‖f z - f x‖) :
    Metric.ball (f x) R ⊆ f '' Metric.ball x s := by
  by_cases hR : 0 < R
  swap
  · rw [Metric.ball_eq_empty.mpr (not_lt.mp hR)]
    exact empty_subset _
  let B : Set F := Metric.ball (f x) R
  let V : Set F := f '' Metric.ball x s
  let W : Set F := (f '' Metric.closedBall x s)ᶜ
  have hW_open : IsOpen W :=
    ((isCompact_closedBall x s).image_of_continuousOn hcont).isClosed.isOpen_compl
  have hcover : B ⊆ V ∪ W := by
    intro y hy
    by_cases hcl : y ∈ f '' Metric.closedBall x s
    · left
      obtain ⟨z, hz, rfl⟩ := hcl
      have hz_lt : dist z x < s := lt_of_le_of_ne (mem_closedBall.mp hz) fun heq ↦ by
        have h1 : R ≤ ‖f z - f x‖ := hsphere z (mem_sphere.mpr heq)
        have h2 : ‖f z - f x‖ < R := by simpa [B, mem_ball, dist_eq_norm] using hy
        linarith
      exact ⟨z, mem_ball.mpr hz_lt, rfl⟩
    · exact Or.inr hcl
  have hdisj : Disjoint V W := by
    rw [Set.disjoint_iff]
    rintro y ⟨hyV, hyW⟩
    exact hyW (image_mono Metric.ball_subset_closedBall hyV)
  have hsub : B ⊆ V ∨ B ⊆ W :=
    (isPreconnected_ball (x := f x) (r := R)).subset_or_subset hopen hW_open
      (hdisj.mono_left subset_rfl) hcover
  rcases hsub with hBV | hBW
  · exact hBV
  · exfalso
    have hfxB : f x ∈ B := mem_ball_self hR
    have hfxV : f x ∈ V := ⟨x, mem_ball_self hs, rfl⟩
    exact (Set.disjoint_left.mp hdisj hfxV) (hBW hfxB)

/-- **Boundary-distance ball inclusion (injective form):** in a finite-dimensional real normed space
`E`, if `0 < s`, `f : E → E` is continuous on `Metric.closedBall x s` and injective on
`Metric.ball x s`, and `R ≤ ‖f z - f x‖` for every `z ∈ Metric.sphere x s`, then
`Metric.ball (f x) R ⊆ f '' Metric.ball x s`. -/
theorem ball_subset_image_ball_of_continuousOn_of_injOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x : E} {s R : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn f (Metric.closedBall x s))
    (hinj : Set.InjOn f (Metric.ball x s))
    (hsphere : ∀ z ∈ Metric.sphere x s, R ≤ ‖f z - f x‖) :
    Metric.ball (f x) R ⊆ f '' Metric.ball x s :=
  ball_subset_image_ball_of_isOpen_image hs hcont
    (isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E)
      (hcont.mono Metric.ball_subset_closedBall) hinj rfl)
    hsphere

/-- **Connected univalent preimage of a covered open ball:** in a finite-dimensional real normed
space `E`, if `U` is open, `f : E → E` is continuous and injective on `U`, `0 < R`, and
`Metric.ball w₀ R ⊆ f '' U`, then `Ω := U ∩ f ⁻¹' Metric.ball w₀ R` is an open connected subset of
`U` on which `f` is injective with `f '' Ω = Metric.ball w₀ R`. -/
theorem exists_open_connected_preimage_ball_of_continuousOn_of_injOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {U : Set E} {w₀ : E} {R : ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn f U) (hinj : Set.InjOn f U)
    (hR : 0 < R) (hball : Metric.ball w₀ R ⊆ f '' U) :
    let Ω : Set E := U ∩ f ⁻¹' Metric.ball w₀ R
    Ω ⊆ U ∧ IsOpen Ω ∧ IsConnected Ω ∧ Set.InjOn f Ω ∧ f '' Ω = Metric.ball w₀ R := by
  intro Ω
  have hΩ_sub : Ω ⊆ U := inter_subset_left
  have hΩ_open : IsOpen Ω := hcont.isOpen_inter_preimage hU isOpen_ball
  have hΩ_inj : Set.InjOn f Ω := hinj.mono hΩ_sub
  have hΩ_img : f '' Ω = Metric.ball w₀ R := by
    rw [image_inter_preimage, inter_eq_right.mpr hball]
  have hΩ_conn : IsConnected Ω := by
    have hOE : IsOpenEmbedding (U.domRestrict f) :=
      hU.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := E) (F := E) hcont hinj rfl
    let e : U ≃ₜ range (U.domRestrict f) := hOE.isEmbedding.toHomeomorph
    have hB_sub_range : Metric.ball w₀ R ⊆ range (U.domRestrict f) := by
      rwa [Set.range_domRestrict]
    let B' : Set (range (U.domRestrict f)) :=
      ((↑) : range (U.domRestrict f) → E) ⁻¹' Metric.ball w₀ R
    have hB'_conn : IsConnected B' := by
      have hB'_img : ((↑) : range (U.domRestrict f) → E) '' B' = Metric.ball w₀ R := by
        rw [Subtype.image_preimage_val, inter_eq_right.mpr hB_sub_range]
      exact ((Topology.IsInducing.subtypeVal.isPathConnected_iff (F := B')).mpr
        (hB'_img.symm ▸ isPathConnected_ball hR)).isConnected
    have himg_eq : ((↑) : U → E) '' (e.symm '' B') = Ω := by
      ext z
      constructor
      · rintro ⟨⟨x, hxU⟩, ⟨⟨y, hyR⟩, hyB, hsymm⟩, rfl⟩
        have hfx : f x = y := by
          have h1 := congrArg (fun p : range (U.domRestrict f) ↦ (p : E))
            (e.apply_symm_apply ⟨y, hyR⟩)
          rw [hsymm] at h1
          exact h1
        exact ⟨hxU, by simpa [B', hfx] using hyB⟩
      · rintro ⟨hzU, hzB⟩
        have hfz_mem : f z ∈ range (U.domRestrict f) := ⟨⟨z, hzU⟩, rfl⟩
        refine ⟨⟨z, hzU⟩, ⟨⟨f z, hfz_mem⟩, hzB, ?_⟩, rfl⟩
        exact e.symm_apply_apply ⟨z, hzU⟩
    rw [← himg_eq]
    exact (hB'_conn.image e.symm e.symm.continuous.continuousOn).image
      ((↑) : U → E) continuous_subtypeVal.continuousOn
  exact ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩

end BoundaryBall

/-! ### Radial FTC and chordal lower bounds for planar harmonic mappings -/

section HarmonicChordal

/-- Pointwise lower distortion inequality for linear harmonic differentials:
`|‖a‖ - ‖b‖| * ‖w‖ ≤ ‖a * w + conj (b * w)‖`. -/
theorem abs_norm_sub_norm_mul_le_norm_add_conj_mul (a b w : ℂ) :
    |‖a‖ - ‖b‖| * ‖w‖ ≤ ‖a * w + conj (b * w)‖ := by
  have h1 : |‖a * w‖ - ‖conj (b * w)‖| ≤ ‖a * w + conj (b * w)‖ := by
    simpa [sub_neg_eq_add, norm_neg] using
      abs_norm_sub_norm_le (a * w) (-conj (b * w))
  have h2 : |‖a‖ - ‖b‖| * ‖w‖ = |‖a * w‖ - ‖conj (b * w)‖| := by
    rw [norm_mul, Complex.norm_conj, norm_mul, ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
  exact h2.le.trans h1

private lemma hasDerivAt_ofReal_mul_complex (w : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) * w) w t :=
  (((hasDerivAt_id t).ofReal_comp).mul_const w).congr_deriv (one_mul w)

private lemma ofReal_mul_mem_ball {R : ℝ} {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (u : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
  calc
    u * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg w)
    _ = ‖w‖ := one_mul _
    _ < R := hw

private lemma ofReal_mul_mem_closedBall {R : ℝ} {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) R)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (u : ℂ) * w ∈ Metric.closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
  calc
    u * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg w)
    _ = ‖w‖ := one_mul _
    _ ≤ R := hw

private lemma deriv_sub_deriv_zero_eq_radial_integral_of_analyticOnNhd
    {H : ℂ → ℂ} {S : Set ℂ} {w : ℂ}
    (hH : AnalyticOnNhd ℂ H S)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) * w ∈ S) :
    deriv H w - deriv H 0 = ∫ u in (0 : ℝ)..1, deriv (deriv H) ((u : ℂ) * w) * w := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ deriv H ((t : ℂ) * w))
        (deriv (deriv H) ((u : ℂ) * w) * w) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hHd : AnalyticAt ℂ (deriv H) ((u : ℂ) * w) := (hH ((u : ℂ) * w) (hseg u hu)).deriv
    have hcomp := (hHd.differentiableAt.hasDerivAt).scomp u (hasDerivAt_ofReal_mul_complex w u)
    exact hcomp.congr_deriv (by rw [smul_eq_mul, mul_comm])
  have hcont : ContinuousOn (fun u : ℝ ↦ deriv (deriv H) ((u : ℂ) * w) * w)
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hHdd : ContinuousOn (deriv (deriv H)) S := hH.deriv.deriv.continuousOn
    have hmap : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * w) (Set.Icc (0 : ℝ) 1) := by fun_prop
    exact (hHdd.comp hmap hseg).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using hftc.symm

private lemma norm_deriv_sub_deriv_zero_le_mul_integral_of_analyticOnNhd
    {H : ℂ → ℂ} {S : Set ℂ} {w : ℂ}
    (hH : AnalyticOnNhd ℂ H S)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) * w ∈ S) :
    ‖deriv H w - deriv H 0‖ ≤ ‖w‖ * ∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * w)‖ := by
  rw [deriv_sub_deriv_zero_eq_radial_integral_of_analyticOnNhd hH hseg]
  calc
    ‖∫ u in (0 : ℝ)..1, deriv (deriv H) ((u : ℂ) * w) * w‖
      ≤ ∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * w) * w‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ u in (0 : ℝ)..1, ‖w‖ * ‖deriv (deriv H) ((u : ℂ) * w)‖ := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [norm_mul, mul_comm]
    _ = ‖w‖ * ∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * w)‖ :=
        intervalIntegral.integral_const_mul ‖w‖ _

/-- **Radial fundamental theorem of calculus for `deriv H`:** for `H : ℂ → ℂ` analytic on
`Metric.ball (0 : ℂ) R` and `w ∈ Metric.ball (0 : ℂ) R`,
`deriv H w - deriv H 0 = ∫ u in (0 : ℝ)..1, deriv (deriv H) ((u : ℂ) * w) * w`. -/
theorem deriv_sub_deriv_zero_eq_radial_integral {H : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hw : w ∈ Metric.ball (0 : ℂ) R) :
    deriv H w - deriv H 0 = ∫ u in (0 : ℝ)..1, deriv (deriv H) ((u : ℂ) * w) * w :=
  deriv_sub_deriv_zero_eq_radial_integral_of_analyticOnNhd hH fun _ hu ↦
    ofReal_mul_mem_ball hw hu

/-- **Radial derivative increment bound:** for `H : ℂ → ℂ` analytic on `Metric.ball (0 : ℂ) R` and
`w ∈ Metric.ball (0 : ℂ) R`,
`‖deriv H w - deriv H 0‖ ≤ ‖w‖ * ∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * w)‖`. -/
theorem norm_deriv_sub_deriv_zero_le_mul_integral {H : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hw : w ∈ Metric.ball (0 : ℂ) R) :
    ‖deriv H w - deriv H 0‖ ≤ ‖w‖ * ∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * w)‖ :=
  norm_deriv_sub_deriv_zero_le_mul_integral_of_analyticOnNhd hH fun _ hu ↦
    ofReal_mul_mem_ball hw hu

private lemma hasDerivAt_segment_harmonic {H G : ℂ → ℂ} {S : Set ℂ} {z₁ z₂ : ℂ}
    (hH : AnalyticOnNhd ℂ H S) (hG : AnalyticOnNhd ℂ G S)
    {t : ℝ} (ht : z₂ + (t : ℂ) * (z₁ - z₂) ∈ S) :
    HasDerivAt (fun u : ℝ ↦ H (z₂ + (u : ℂ) * (z₁ - z₂)) + conj (G (z₂ + (u : ℂ) * (z₁ - z₂))))
      (deriv H (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂) +
        conj (deriv G (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂))) t := by
  have hseg : HasDerivAt (fun u : ℝ ↦ z₂ + (u : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
    simpa using (hasDerivAt_ofReal_mul_complex (z₁ - z₂) t).const_add z₂
  have hdH : HasDerivAt (fun u : ℝ ↦ H (z₂ + (u : ℂ) * (z₁ - z₂)))
      (deriv H (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂)) t :=
    (((hH _ ht).differentiableAt.hasDerivAt).scomp t hseg).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hdG : HasDerivAt (fun u : ℝ ↦ G (z₂ + (u : ℂ) * (z₁ - z₂)))
      (deriv G (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂)) t :=
    (((hG _ ht).differentiableAt.hasDerivAt).scomp t hseg).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hdG_conj : HasDerivAt (fun u : ℝ ↦ conj (G (z₂ + (u : ℂ) * (z₁ - z₂))))
      (conj (deriv G (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂))) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdG
  exact hdH.add hdG_conj

private lemma sub_mul_norm_sub_le_norm_add_conj_sub_core
    {H G : ℂ → ℂ} {S : Set ℂ} {lam L s : ℝ} {z₁ z₂ : ℂ}
    (hH : AnalyticOnNhd ℂ H S) (hG : AnalyticOnNhd ℂ G S)
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ S, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 ≤ s)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₂ + (t : ℂ) * (z₁ - z₂) ∈ S)
    (hseg_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ ≤ s)
    (hstar : ∀ w ∈ S, ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) * w ∈ S) :
    (lam - L * s) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ := by
  let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * (z₁ - z₂)
  let δ : ℂ := z₁ - z₂
  let mainTerm : ℂ := deriv H 0 * δ + conj (deriv G 0 * δ)
  let err : ℝ → ℂ := fun t ↦
    (deriv H (γ t) - deriv H 0) * δ + conj ((deriv G (γ t) - deriv G 0) * δ)
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by fun_prop
  have hderiv_F : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ H (γ u) + conj (G (γ u)))
        (deriv H (γ t) * δ + conj (deriv G (γ t) * δ)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_segment_harmonic hH hG (hseg t ht)
  have hcont_dF : ContinuousOn (fun t : ℝ ↦ deriv H (γ t) * δ + conj (deriv G (γ t) * δ))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hcH : ContinuousOn (fun t : ℝ ↦ deriv H (γ t) * δ) (Set.Icc (0 : ℝ) 1) :=
      ((hH.deriv.continuousOn.comp hγ_cont hseg).mul continuousOn_const)
    have hcG : ContinuousOn (fun t : ℝ ↦ conj (deriv G (γ t) * δ)) (Set.Icc (0 : ℝ) 1) :=
      Complex.conjCLE.continuous.comp_continuousOn
        ((hG.deriv.continuousOn.comp hγ_cont hseg).mul continuousOn_const)
    exact hcH.add hcG
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hcont_dF.intervalIntegrable
  have hγ0 : γ 0 = z₂ := by simp [γ]
  have hγ1 : γ 1 = z₁ := by simp [γ]
  have hF_eq : (H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂)) =
      mainTerm + ∫ t in (0 : ℝ)..1, err t := by
    have herr_cont : ContinuousOn err (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcH : ContinuousOn (fun t : ℝ ↦ (deriv H (γ t) - deriv H 0) * δ) (Set.Icc (0 : ℝ) 1) :=
        ((hH.deriv.continuousOn.comp hγ_cont hseg).sub continuousOn_const).mul continuousOn_const
      have hcG : ContinuousOn (fun t : ℝ ↦ conj ((deriv G (γ t) - deriv G 0) * δ))
          (Set.Icc (0 : ℝ) 1) :=
        Complex.conjCLE.continuous.comp_continuousOn
          (((hG.deriv.continuousOn.comp hγ_cont hseg).sub continuousOn_const).mul
            continuousOn_const)
      exact hcH.add hcG
    have hsplit : ∀ t : ℝ, deriv H (γ t) * δ + conj (deriv G (γ t) * δ) = mainTerm + err t := by
      intro t
      dsimp [mainTerm, err]
      rw [sub_mul, sub_mul, map_sub]
      ring
    rw [← hγ1, ← hγ0, ← hftc]
    have hint_eq : (∫ t in (0 : ℝ)..1, deriv H (γ t) * δ + conj (deriv G (γ t) * δ)) =
        ∫ t in (0 : ℝ)..1, (mainTerm + err t) :=
      intervalIntegral.integral_congr fun t _ ↦ hsplit t
    rw [hint_eq,
      intervalIntegral.integral_add intervalIntegrable_const herr_cont.intervalIntegrable]
    simp
  have hmain_lb : lam * ‖δ‖ ≤ ‖mainTerm‖ :=
    (mul_le_mul_of_nonneg_right hlam (norm_nonneg δ)).trans
      (abs_norm_sub_norm_mul_le_norm_add_conj_mul (deriv H 0) (deriv G 0) δ)
  have herr_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖err t‖ ≤ L * s * ‖δ‖ := by
    intro t ht
    have hγt : γ t ∈ S := hseg t ht
    have hH_inc := norm_deriv_sub_deriv_zero_le_mul_integral_of_analyticOnNhd hH
      (fun u hu ↦ hstar (γ t) hγt u hu)
    have hG_inc := norm_deriv_sub_deriv_zero_le_mul_integral_of_analyticOnNhd hG
      (fun u hu ↦ hstar (γ t) hγt u hu)
    have hcont_H2 : ContinuousOn (fun u : ℝ ↦ ‖deriv (deriv H) ((u : ℂ) * γ t)‖)
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuous_norm.comp_continuousOn
        (hH.deriv.deriv.continuousOn.comp (by fun_prop) fun u hu ↦ hstar (γ t) hγt u hu)
    have hcont_G2 : ContinuousOn (fun u : ℝ ↦ ‖deriv (deriv G) ((u : ℂ) * γ t)‖)
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuous_norm.comp_continuousOn
        (hG.deriv.deriv.continuousOn.comp (by fun_prop) fun u hu ↦ hstar (γ t) hγt u hu)
    have hsum_int :
        (∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * γ t)‖) +
          (∫ u in (0 : ℝ)..1, ‖deriv (deriv G) ((u : ℂ) * γ t)‖) ≤ L := by
      have hint_H2 : IntervalIntegrable (fun u : ℝ ↦ ‖deriv (deriv H) ((u : ℂ) * γ t)‖)
          volume 0 1 := hcont_H2.intervalIntegrable
      have hint_G2 : IntervalIntegrable (fun u : ℝ ↦ ‖deriv (deriv G) ((u : ℂ) * γ t)‖)
          volume 0 1 := hcont_G2.intervalIntegrable
      rw [← intervalIntegral.integral_add hint_H2 hint_G2]
      have hle := intervalIntegral.integral_mono_on zero_le_one (hint_H2.add hint_G2)
        intervalIntegrable_const (fun u hu ↦ hL _ (hstar (γ t) hγt u hu))
      simpa using hle
    have hsum_inc : ‖deriv H (γ t) - deriv H 0‖ + ‖deriv G (γ t) - deriv G 0‖ ≤ L * s := by
      have hnonneg_int :
          0 ≤ (∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * γ t)‖) +
            (∫ u in (0 : ℝ)..1, ‖deriv (deriv G) ((u : ℂ) * γ t)‖) := by
        have h1 : 0 ≤ ∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * γ t)‖ :=
          intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ norm_nonneg _
        have h2 : 0 ≤ ∫ u in (0 : ℝ)..1, ‖deriv (deriv G) ((u : ℂ) * γ t)‖ :=
          intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ norm_nonneg _
        linarith
      calc
        ‖deriv H (γ t) - deriv H 0‖ + ‖deriv G (γ t) - deriv G 0‖
          ≤ ‖γ t‖ * (∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * γ t)‖) +
              ‖γ t‖ * (∫ u in (0 : ℝ)..1, ‖deriv (deriv G) ((u : ℂ) * γ t)‖) :=
            add_le_add hH_inc hG_inc
        _ = ‖γ t‖ * ((∫ u in (0 : ℝ)..1, ‖deriv (deriv H) ((u : ℂ) * γ t)‖) +
              (∫ u in (0 : ℝ)..1, ‖deriv (deriv G) ((u : ℂ) * γ t)‖)) := by ring
        _ ≤ s * L := mul_le_mul (hseg_norm t ht) hsum_int hnonneg_int hs
        _ = L * s := mul_comm s L
    calc
      ‖err t‖ ≤ ‖(deriv H (γ t) - deriv H 0) * δ‖ + ‖conj ((deriv G (γ t) - deriv G 0) * δ)‖ :=
        norm_add_le _ _
      _ = (‖deriv H (γ t) - deriv H 0‖ + ‖deriv G (γ t) - deriv G 0‖) * ‖δ‖ := by
        rw [Complex.norm_conj, norm_mul, norm_mul, add_mul]
      _ ≤ L * s * ‖δ‖ := mul_le_mul_of_nonneg_right hsum_inc (norm_nonneg δ)
  have hint_err_ub : ‖∫ t in (0 : ℝ)..1, err t‖ ≤ L * s * ‖δ‖ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := L * s * ‖δ‖) (f := err) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact herr_bound t ⟨ht.1.le, ht.2⟩
    simpa using h1
  have hrev : ‖mainTerm‖ - ‖∫ t in (0 : ℝ)..1, err t‖ ≤
      ‖mainTerm + ∫ t in (0 : ℝ)..1, err t‖ := by
    simpa [sub_neg_eq_add, norm_neg] using
      norm_sub_norm_le mainTerm (-∫ t in (0 : ℝ)..1, err t)
  rw [hF_eq]
  have hcalc : (lam - L * s) * ‖δ‖ = lam * ‖δ‖ - L * s * ‖δ‖ := by ring
  linarith

private lemma segment_norm_le_of_mem_closedBall {s : ℝ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ ≤ s := by
  have hconv := convex_closedBall (0 : ℂ) s hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [mem_closedBall_zero_iff] at hconv
  have heq : (1 - t) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rwa [heq] at hconv

private lemma segment_mem_ball_of_mem_ball {s : ℝ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    z₂ + (t : ℂ) * (z₁ - z₂) ∈ Metric.ball (0 : ℂ) s := by
  have hconv := convex_ball (0 : ℂ) s hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have heq : (1 - t) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rwa [heq] at hconv

/-- **Harmonic chordal lower bound (open-ball form):** if `H, G : ℂ → ℂ` are analytic on
`Metric.ball (0 : ℂ) R` with `lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|` and
`‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L` for all `z ∈ Metric.ball 0 R`, then for every
`0 < s ≤ R` and `z₁, z₂ ∈ Metric.ball 0 s`,
`(lam - L * s) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖`. -/
theorem sub_mul_norm_sub_le_norm_add_conj_sub_ball {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hG : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 < s) (hsR : s ≤ R) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) s) :
    (lam - L * s) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ :=
  sub_mul_norm_sub_le_norm_add_conj_sub_core hH hG hlam hL hs.le
    (fun _ ht ↦ Metric.ball_subset_ball hsR (segment_mem_ball_of_mem_ball hz₁ hz₂ ht))
    (fun _ ht ↦ segment_norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hz₁)
      (Metric.ball_subset_closedBall hz₂) ht)
    (fun _ hw _ hu ↦ ofReal_mul_mem_ball hw hu)

/-- **Harmonic chordal lower bound (closed-ball form):** if `H, G : ℂ → ℂ` are analytic on
`Metric.closedBall (0 : ℂ) R` with `lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|` and
`‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L` for all `z ∈ Metric.closedBall 0 R`, then for every
`0 < s ≤ R` and `z₁, z₂ ∈ Metric.closedBall 0 s`,
`(lam - L * s) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖`. -/
theorem sub_mul_norm_sub_le_norm_add_conj_sub_closedBall {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 R))
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 < s) (hsR : s ≤ R) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) s) :
    (lam - L * s) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ :=
  sub_mul_norm_sub_le_norm_add_conj_sub_core hH hG hlam hL hs.le
    (fun _ ht ↦ Metric.closedBall_subset_closedBall hsR
      (mem_closedBall_zero_iff.mpr (segment_norm_le_of_mem_closedBall hz₁ hz₂ ht)))
    (fun _ ht ↦ segment_norm_le_of_mem_closedBall hz₁ hz₂ ht)
    (fun _ hw _ hu ↦ ofReal_mul_mem_closedBall hw hu)

/-- **Univalence on an open disc from the chordal lower bound (`L * s < lam`):** under the
hypotheses of `sub_mul_norm_sub_le_norm_add_conj_sub_ball`, if `L * s < lam`, then
`z ↦ H z + conj (G z)` is injective on `Metric.ball 0 s`. -/
theorem injOn_add_conj_ball_of_mul_lt {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hG : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 < s) (hsR : s ≤ R) (hLs : L * s < lam) :
    Set.InjOn (fun z ↦ H z + conj (G z)) (Metric.ball 0 s) := by
  intro z₁ hz₁ z₂ hz₂ heq
  dsimp only at heq
  have hlb := sub_mul_norm_sub_le_norm_add_conj_sub_ball hH hG hlam hL hs hsR hz₁ hz₂
  rw [heq, sub_self, norm_zero] at hlb
  have hpos : 0 < lam - L * s := sub_pos.mpr hLs
  have hnorm0 : ‖z₁ - z₂‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Univalence on an open disc (`s < lam / L` with `0 < L`):** guarded division form of
`injOn_add_conj_ball_of_mul_lt`. -/
theorem injOn_add_conj_ball_of_lt_div {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hG : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hLpos : 0 < L) (hs : 0 < s) (hsR : s ≤ R) (hs_lt : s < lam / L) :
    Set.InjOn (fun z ↦ H z + conj (G z)) (Metric.ball 0 s) :=
  injOn_add_conj_ball_of_mul_lt hH hG hlam hL hs hsR
    (by rw [mul_comm]; exact (lt_div_iff₀ hLpos).mp hs_lt)

/-- **Univalence on a closed disc from the chordal lower bound (`L * s < lam`):** under the
hypotheses of `sub_mul_norm_sub_le_norm_add_conj_sub_closedBall`, if `L * s < lam`, then
`z ↦ H z + conj (G z)` is injective on `Metric.closedBall 0 s`. -/
theorem injOn_add_conj_closedBall_of_mul_lt {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 R))
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 < s) (hsR : s ≤ R) (hLs : L * s < lam) :
    Set.InjOn (fun z ↦ H z + conj (G z)) (Metric.closedBall 0 s) := by
  intro z₁ hz₁ z₂ hz₂ heq
  dsimp only at heq
  have hlb := sub_mul_norm_sub_le_norm_add_conj_sub_closedBall hH hG hlam hL hs hsR hz₁ hz₂
  rw [heq, sub_self, norm_zero] at hlb
  have hpos : 0 < lam - L * s := sub_pos.mpr hLs
  have hnorm0 : ‖z₁ - z₂‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Univalence on a closed disc (`s < lam / L` with `0 < L`):** guarded division form of
`injOn_add_conj_closedBall_of_mul_lt`. -/
theorem injOn_add_conj_closedBall_of_lt_div {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 R))
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hLpos : 0 < L) (hs : 0 < s) (hsR : s ≤ R) (hs_lt : s < lam / L) :
    Set.InjOn (fun z ↦ H z + conj (G z)) (Metric.closedBall 0 s) :=
  injOn_add_conj_closedBall_of_mul_lt hH hG hlam hL hs hsR
    (by rw [mul_comm]; exact (lt_div_iff₀ hLpos).mp hs_lt)

/-- **Half-stretch chordal lower bound on an open disc (`2 * L * s ≤ lam`):** under the hypotheses
of `sub_mul_norm_sub_le_norm_add_conj_sub_ball`, if `2 * L * s ≤ lam`, then
`(lam / 2) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖` for all
`z₁, z₂ ∈ Metric.ball 0 s`. -/
theorem half_mul_norm_sub_le_norm_add_conj_sub_ball {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hG : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 < s) (hsR : s ≤ R) (h2Ls : 2 * L * s ≤ lam) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) s) :
    (lam / 2) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ :=
  (mul_le_mul_of_nonneg_right (by linarith : lam / 2 ≤ lam - L * s) (norm_nonneg _)).trans
    (sub_mul_norm_sub_le_norm_add_conj_sub_ball hH hG hlam hL hs hsR hz₁ hz₂)

/-- **Half-stretch chordal lower bound on an open disc (`s ≤ lam / (2 * L)` with `0 < L`):**
guarded division form of `half_mul_norm_sub_le_norm_add_conj_sub_ball`. -/
theorem half_mul_norm_sub_le_norm_add_conj_sub_ball_of_le_div {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hG : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hLpos : 0 < L) (hs : 0 < s) (hsR : s ≤ R) (hs_le : s ≤ lam / (2 * L)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) s) :
    (lam / 2) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ :=
  half_mul_norm_sub_le_norm_add_conj_sub_ball hH hG hlam hL hs hsR
    (by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hs_le
      linarith)
    hz₁ hz₂

/-- **Half-stretch chordal lower bound on a closed disc (`2 * L * s ≤ lam`):** under the hypotheses
of `sub_mul_norm_sub_le_norm_add_conj_sub_closedBall`, if `2 * L * s ≤ lam`, then
`(lam / 2) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖` for all
`z₁, z₂ ∈ Metric.closedBall 0 s`. -/
theorem half_mul_norm_sub_le_norm_add_conj_sub_closedBall {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 R))
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hs : 0 < s) (hsR : s ≤ R) (h2Ls : 2 * L * s ≤ lam) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) s) :
    (lam / 2) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ :=
  (mul_le_mul_of_nonneg_right (by linarith : lam / 2 ≤ lam - L * s) (norm_nonneg _)).trans
    (sub_mul_norm_sub_le_norm_add_conj_sub_closedBall hH hG hlam hL hs hsR hz₁ hz₂)

/-- **Half-stretch chordal lower bound on a closed disc (`s ≤ lam / (2 * L)` with `0 < L`):**
guarded division form of `half_mul_norm_sub_le_norm_add_conj_sub_closedBall`. -/
theorem half_mul_norm_sub_le_norm_add_conj_sub_closedBall_of_le_div {H G : ℂ → ℂ} {R lam L s : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 R))
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 R))
    (hlam : lam ≤ |‖deriv H 0‖ - ‖deriv G 0‖|)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (deriv H) z‖ + ‖deriv (deriv G) z‖ ≤ L)
    (hLpos : 0 < L) (hs : 0 < s) (hsR : s ≤ R) (hs_le : s ≤ lam / (2 * L)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) s) (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) s) :
    (lam / 2) * ‖z₁ - z₂‖ ≤ ‖(H z₁ + conj (G z₁)) - (H z₂ + conj (G z₂))‖ :=
  half_mul_norm_sub_le_norm_add_conj_sub_closedBall hH hG hlam hL hs hsR
    (by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hs_le
      linarith)
    hz₁ hz₂

end HarmonicChordal

end Complex
