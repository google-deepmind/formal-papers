/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Dynamics.Complex.HalfPlaneIteration.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Nontangential Limits at Infinity and Boundary Multipliers on `ℍ`

Nontangential boundary theory at `∞` for holomorphic self-maps of
`ℍ = UpperHalfPlane.upperHalfPlaneSet`, the boundary multiplier at `∞`, and parabolicity:

1. **Stolz cones at `∞` and parabolicity**: `uhpInfCone δ`, `HasUHPInfNontangentialLimit`,
   `HasUHPInfNontangentialEscape`, `IsParabolicAtInf`, `IsParabolicDiscAt`, and the Cayley filter
   correspondence (`tendsto_uhpToDisc_stolzRegion`, `tendsto_cayleyToUHP_uhpInfCone`,
   `hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff`, `isParabolicAtInf_iff_isParabolicDiscAt`).
2. **Boundary multiplier at `∞`**: any `IsNonEllipticUHP f` with `uhpDenjoyWolffPt f = ∞` escapes
   nontangentially (`tendsto_infty_nontangential`), admits a unique multiplier
   `uhpInfMultiplier f ≥ 1` with `f z / z → λ`, `deriv f z → λ`, `λ * z.im ≤ (f z).im` on `ℍ`,
   and Cayley angular derivative `λ⁻¹` at every `τ ∈ ∂𝔻`.

## Main declarations

- `Complex.uhpInfCone`, `Complex.HasUHPInfNontangentialLimit`,
  `Complex.HasUHPInfNontangentialEscape`, `Complex.IsParabolicAtInf`, `Complex.IsParabolicDiscAt`
- `Complex.tendsto_uhpToDisc_stolzRegion`, `Complex.tendsto_cayleyToUHP_uhpInfCone`,
  `Complex.hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff`,
  `Complex.isParabolicAtInf_iff_isParabolicDiscAt`
- `Complex.uhpInfMultiplier`, `Complex.IsNonEllipticUHP.uhpInfMultiplier_spec`,
  `Complex.IsNonEllipticUHP.one_le_uhpInfMultiplier`,
  `Complex.IsNonEllipticUHP.tendsto_infty_nontangential`,
  `Complex.IsNonEllipticUHP.tendsto_div_id_uhpInfMultiplier`,
  `Complex.IsNonEllipticUHP.tendsto_deriv_uhpInfMultiplier`,
  `Complex.IsNonEllipticUHP.im_mul_uhpInfMultiplier_le_im`,
  `Complex.IsNonEllipticUHP.hasAngularDerivAt_uhpToDiscConj`
- `Complex.IsParabolicAtInf.uhpInfMultiplier_eq_one`, `Complex.IsParabolicAtInf.im_le_im`,
  `Complex.IsParabolicAtInf.im_iterate_monotone`

## References

* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate OnePoint

namespace Complex

/-! ### Section 1: Stolz Cones at Infinity and Nontangential Limits -/

section UHPInfStolz

/-- The upper half-plane **Stolz cone at infinity** of aperture `δ`:
`{z ∈ ℍ | |z.re| < δ * z.im}`. -/
@[expose] def uhpInfCone (δ : ℝ) : Set ℂ :=
  {z ∈ upperHalfPlaneSet | |z.re| < δ * z.im}

/-- Definitional formula for `Complex.uhpInfCone`. -/
theorem uhpInfCone_def (δ : ℝ) :
    uhpInfCone δ = {z ∈ upperHalfPlaneSet | |z.re| < δ * z.im} := rfl

/-- Membership characterization for `Complex.uhpInfCone`. -/
@[simp, grind =]
theorem mem_uhpInfCone_iff {δ : ℝ} {z : ℂ} :
    z ∈ uhpInfCone δ ↔ z ∈ upperHalfPlaneSet ∧ |z.re| < δ * z.im := Iff.rfl

/-- Every Stolz cone at `∞` is a subset of `upperHalfPlaneSet`. -/
theorem uhpInfCone_subset_uhp (δ : ℝ) : uhpInfCone δ ⊆ upperHalfPlaneSet :=
  fun _ hz ↦ (mem_uhpInfCone_iff.mp hz).1

/-- Monotonicity of `Complex.uhpInfCone` in the aperture `δ`. -/
theorem uhpInfCone_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) : uhpInfCone δ₁ ⊆ uhpInfCone δ₂ :=
  fun _ hz ↦ by
    obtain ⟨hz1, hz2⟩ := mem_uhpInfCone_iff.mp hz
    exact ⟨hz1, hz2.trans_le (mul_le_mul_of_nonneg_right hδ hz1.le)⟩

/-- Any pure imaginary point `y * I` (`0 < y`) lies in every Stolz cone `uhpInfCone δ`
(`δ > 0`). -/
theorem mul_I_mem_uhpInfCone {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    (y : ℂ) * I ∈ uhpInfCone δ := by
  refine mem_uhpInfCone_iff.mpr ⟨?_, ?_⟩
  · change 0 < ((y : ℂ) * I).im
    simpa using hy
  · simp [mul_pos hδ hy]

/-- Norm comparison inside a Stolz cone at infinity: `z.im ≤ ‖z‖ < √(1 + δ^2) * z.im`. -/
theorem norm_lt_of_mem_uhpInfCone {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ uhpInfCone δ) :
    z.im ≤ ‖z‖ ∧ ‖z‖ < Real.sqrt (1 + δ ^ 2) * z.im := by
  obtain ⟨hz_uhp, hz_re⟩ := mem_uhpInfCone_iff.mp hz
  have hy : 0 < z.im := hz_uhp
  have h1 : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  refine ⟨h1, ?_⟩
  have hsq_re : z.re ^ 2 < (δ * z.im) ^ 2 := by
    rw [← sq_abs z.re]
    exact pow_lt_pow_left₀ hz_re (abs_nonneg _) two_ne_zero
  have hsq_z : ‖z‖ ^ 2 < (1 + δ ^ 2) * z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [hsq_re]
  have hsqrt : ‖z‖ < Real.sqrt ((1 + δ ^ 2) * z.im ^ 2) :=
    (Real.lt_sqrt (norm_nonneg z)).mpr hsq_z
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le] at hsqrt

/-- The nontangential approach filter at infinity inside `uhpInfCone δ` is nontrivial whenever
`0 < δ`. -/
theorem neBot_comap_im_inf_uhpInfCone {δ : ℝ} (hδ : 0 < δ) :
    (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)).NeBot := by
  refine Filter.inf_principal_neBot_iff.mpr fun s hs ↦ ?_
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (eventually_comap.mp hs)
  set y : ℝ := max Y 1
  exact ⟨(y : ℂ) * I, hY y (le_max_left _ _) ((y : ℂ) * I) (by simp),
    mul_I_mem_uhpInfCone hδ (by positivity)⟩

/-- Along the nontangential filter `comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)`, `‖z‖ → +∞`. -/
theorem tendsto_norm_uhpInfCone (δ : ℝ) :
    Tendsto norm (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  refine eventually_inf_principal.mpr (Filter.eventually_comap.mpr ?_)
  filter_upwards [eventually_ge_atTop M] with y hy z hzim _
  calc M ≤ y := hy
    _ = z.im := hzim.symm
    _ ≤ |z.im| := le_abs_self _
    _ ≤ ‖z‖ := Complex.abs_im_le_norm z

/-- A map `h : ℂ → ℂ` has **nontangential limit** `L` at `∞` if `h z → L` as `z.im → +∞` within
every Stolz cone `uhpInfCone δ` (`δ > 0`). -/
@[expose] def HasUHPInfNontangentialLimit (h : ℂ → ℂ) (L : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto h (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 L)

/-- Definitional formula for `Complex.HasUHPInfNontangentialLimit`. -/
theorem hasUHPInfNontangentialLimit_def (h : ℂ → ℂ) (L : ℂ) :
    HasUHPInfNontangentialLimit h L ↔
      ∀ δ : ℝ, 0 < δ → Tendsto h (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 L) := Iff.rfl

/-- `ε-Y` characterization of `Complex.HasUHPInfNontangentialLimit`. -/
theorem hasUHPInfNontangentialLimit_iff_forall {h : ℂ → ℂ} {L : ℂ} :
    HasUHPInfNontangentialLimit h L ↔
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ,
        ∀ z ∈ uhpInfCone δ, Y < z.im → ‖h z - L‖ < ε := by
  refine forall₂_congr fun δ _ ↦ ?_
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  constructor
  · intro hev
    rw [eventually_inf_principal, Filter.eventually_comap] at hev
    obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
    exact ⟨Y, fun z hz_cone hz_gt ↦ by simpa [Complex.dist_eq] using hY z.im hz_gt.le z rfl hz_cone⟩
  · rintro ⟨Y, hY⟩
    refine eventually_inf_principal.mpr (Filter.eventually_comap.mpr ?_)
    rw [eventually_atTop]
    refine ⟨Y + 1, fun y hy z hzim hz_cone ↦ ?_⟩
    rw [Complex.dist_eq]
    exact hY z hz_cone (by linarith)

/-- `Complex.HasUHPInfNontangentialLimit` implies the vertical limit along `(y : ℂ) * I` as
`y → +∞`. -/
theorem HasUHPInfNontangentialLimit.tendsto_pure_im {h : ℂ → ℂ} {L : ℂ}
    (hh : HasUHPInfNontangentialLimit h L) :
    Tendsto (fun y : ℝ ↦ h ((y : ℂ) * I)) atTop (𝓝 L) := by
  refine (hh 1 zero_lt_one).comp (tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩)
  · rw [tendsto_comap_iff]
    exact tendsto_id.congr fun y ↦ by simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact mul_I_mem_uhpInfCone zero_lt_one hy

/-- Uniqueness of nontangential limits at `∞`. -/
theorem HasUHPInfNontangentialLimit.unique {h : ℂ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasUHPInfNontangentialLimit h L₁) (h₂ : HasUHPInfNontangentialLimit h L₂) :
    L₁ = L₂ :=
  have : (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone 1)).NeBot :=
    neBot_comap_im_inf_uhpInfCone zero_lt_one
  tendsto_nhds_unique (h₁ 1 zero_lt_one) (h₂ 1 zero_lt_one)

/-- A map `h : ℂ → ℂ` **escapes nontangentially to infinity** (`HasUHPInfNontangentialEscape h`,
written `∠lim_{z→∞} |h(z)| = +∞`) if `‖h z‖ → +∞` as `z.im → +∞` within every `uhpInfCone δ`. -/
@[expose] def HasUHPInfNontangentialEscape (h : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun z ↦ ‖h z‖) (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) atTop

/-- Definitional formula for `Complex.HasUHPInfNontangentialEscape`. -/
theorem hasUHPInfNontangentialEscape_def (h : ℂ → ℂ) :
    HasUHPInfNontangentialEscape h ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun z ↦ ‖h z‖) (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) atTop := Iff.rfl

/-- `M-Y` characterization of `Complex.HasUHPInfNontangentialEscape`. -/
theorem hasUHPInfNontangentialEscape_iff_forall {h : ℂ → ℂ} :
    HasUHPInfNontangentialEscape h ↔
      ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ Y : ℝ, ∀ z ∈ uhpInfCone δ, Y < z.im → M < ‖h z‖ := by
  refine forall₂_congr fun δ _ ↦ ?_
  rw [Filter.tendsto_atTop]
  constructor
  · intro hev M
    obtain ⟨Y, hY⟩ := eventually_atTop.mp
      (Filter.eventually_comap.mp (eventually_inf_principal.mp (hev (M + 1))))
    exact ⟨Y, fun z hz_cone hz_gt ↦ by linarith [hY z.im hz_gt.le z rfl hz_cone]⟩
  · rintro hM M
    obtain ⟨Y, hY⟩ := hM M
    refine eventually_inf_principal.mpr (Filter.eventually_comap.mpr ?_)
    rw [eventually_atTop]
    exact ⟨Y + 1, fun y hy z hzim hz_cone ↦ (hY z hz_cone (by linarith)).le⟩

/-- Benchmark witness: `id` escapes nontangentially to `∞`. -/
theorem hasUHPInfNontangentialEscape_id : HasUHPInfNontangentialEscape id :=
  fun δ _ ↦ tendsto_norm_uhpInfCone δ

/-- Negative witness: constant zero does not have nontangential limit `1` at `∞`. -/
theorem not_hasUHPInfNontangentialLimit_zero_one :
    ¬ HasUHPInfNontangentialLimit (fun _ ↦ (0 : ℂ)) 1 := fun h ↦
  zero_ne_one (HasUHPInfNontangentialLimit.unique (fun _ _ ↦ tendsto_const_nhds) h)

/-- A holomorphic self-map `f` of `upperHalfPlaneSet` is **parabolic with Denjoy–Wolff point at
infinity** (`IsParabolicAtInf f`) if `f` is non-elliptic on `upperHalfPlaneSet`, has Denjoy–Wolff
point `∞`, and satisfies `∠lim_{z→∞} f z / z = 1`. -/
@[expose] def IsParabolicAtInf (f : ℂ → ℂ) : Prop :=
  IsNonEllipticUHP f ∧ uhpDenjoyWolffPt f = ∞ ∧ HasUHPInfNontangentialLimit (fun z ↦ f z / z) 1

/-- Definitional formula for `Complex.IsParabolicAtInf`. -/
theorem isParabolicAtInf_def (f : ℂ → ℂ) :
    IsParabolicAtInf f ↔
      IsNonEllipticUHP f ∧ uhpDenjoyWolffPt f = ∞ ∧
        HasUHPInfNontangentialLimit (fun z ↦ f z / z) 1 := Iff.rfl

/-- Characterization of `Complex.IsParabolicAtInf`. -/
@[simp, grind =]
theorem isParabolicAtInf_iff {f : ℂ → ℂ} :
    IsParabolicAtInf f ↔
      IsNonEllipticUHP f ∧ uhpDenjoyWolffPt f = ∞ ∧
        HasUHPInfNontangentialLimit (fun z ↦ f z / z) 1 := Iff.rfl

/-- A holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` is **parabolic at the boundary point
`τ`** (`IsParabolicDiscAt g τ`) if `g` has no fixed points in `ball 0 1` and has angular
derivative `1` at the boundary fixed point `τ ∈ sphere 0 1`. -/
@[expose] def IsParabolicDiscAt (g : ℂ → ℂ) (τ : ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) ∧ HasAngularDerivAt g τ τ 1

/-- Definitional formula for `Complex.IsParabolicDiscAt`. -/
theorem isParabolicDiscAt_def (g : ℂ → ℂ) (τ : ℂ) :
    IsParabolicDiscAt g τ ↔
      DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) ∧ HasAngularDerivAt g τ τ 1 := Iff.rfl

/-- Characterization of `Complex.IsParabolicDiscAt`. -/
@[simp, grind =]
theorem isParabolicDiscAt_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsParabolicDiscAt g τ ↔
      DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) ∧ HasAngularDerivAt g τ τ 1 := Iff.rfl

private lemma norm_ne_zero_of_norm_eq_one_h {τ : ℂ} (hτ : ‖τ‖ = 1) : τ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)

private lemma conj_mul_self_h {τ : ℂ} (hτ : ‖τ‖ = 1) : starRingEnd ℂ τ * τ = 1 := by
  rw [Complex.conj_mul', hτ]; norm_num

private lemma stolzRegion_conj_mul {τ w : ℂ} (hτ : ‖τ‖ = 1) (M : ℝ) :
    w ∈ stolzRegion τ M ↔ starRingEnd ℂ τ * w ∈ stolzRegion 1 M := by
  have hconj := conj_mul_self_h hτ
  have hnorm_w : ‖starRingEnd ℂ τ * w‖ = ‖w‖ := by
    rw [norm_mul, RCLike.norm_conj, hτ, one_mul]
  have hnorm_sub : ‖(1 : ℂ) - starRingEnd ℂ τ * w‖ = ‖τ - w‖ := by
    have hmul : τ * ((1 : ℂ) - starRingEnd ℂ τ * w) = τ - w := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm τ, hconj, one_mul]
    rw [← hmul, norm_mul, hτ, one_mul]
  simp only [mem_stolzRegion_iff, mem_ball_zero_iff, hnorm_w, hnorm_sub]

/-- For `‖τ‖ = 1` and `δ > 0`, `uhpToDisc τ` sends `uhpInfCone δ ∩ {z | 1 ≤ z.im}` into
`stolzRegion τ (δ + 2)`. -/
theorem uhpToDisc_mem_stolzRegion {τ : ℂ} (hτ : ‖τ‖ = 1) {δ : ℝ} (_hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ uhpInfCone δ) (hz1 : 1 ≤ z.im) :
    uhpToDisc τ z ∈ stolzRegion τ (δ + 2) := by
  obtain ⟨hz_uhp, hz_re⟩ := mem_uhpInfCone_iff.mp hz
  have hz_ball : uhpToDisc τ z ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc hτ).mapsTo hz_uhp
  refine mem_stolzRegion_iff.mpr ⟨hz_ball, ?_⟩
  set w : ℂ := uhpToDisc τ z
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have hwt : w ≠ τ := fun h ↦ by
    have := hw_lt.ne; rw [h, hτ] at this; exact this rfl
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  have hτw_ne : τ - w ≠ 0 := sub_ne_zero.mpr hwt.symm
  have hτw_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr hτw_ne
  have him : z.im = (1 - ‖w‖ ^ 2) / ‖τ - w‖ ^ 2 := by
    have hinv := cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz_uhp.le)
    rw [← hinv, im_cayleyToUHP_eq hτ hwt]
  have hzI_ne : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_uhp.le
  have hsub_eq : τ - w = 2 * I * τ / (z + I) := by
    have h1 := uhpToDisc_sub_eq (τ := τ) hzI_ne
    linear_combination -h1
  have hnorm_sub : ‖τ - w‖ = 2 / ‖z + I‖ := by
    rw [hsub_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hτ,
      mul_one]
  have hnorm_zI : ‖z + I‖ < (δ + 2) * z.im := by
    have hsplit : z + I = (z.re : ℂ) + (((z.im + 1 : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have hle : ‖z + I‖ ≤ |z.re| + (z.im + 1) := by
      calc ‖z + I‖ = ‖(z.re : ℂ) + (((z.im + 1 : ℝ) : ℂ) * I)‖ := by rw [hsplit]
        _ ≤ ‖(z.re : ℂ)‖ + ‖((z.im + 1 : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |z.re| + (z.im + 1) := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [hz_re, hz1]
  have hmul_lt : (1 + ‖w‖) * ‖z + I‖ < 2 * ((δ + 2) * z.im) :=
    mul_lt_mul (by linarith) hnorm_zI.le (norm_pos_iff.mpr hzI_ne) (by positivity)
  have hratio_lt : ‖τ - w‖ / (1 - ‖w‖) < δ + 2 := by
    have hq : ‖τ - w‖ / (1 - ‖w‖) = (1 + ‖w‖) * ‖z + I‖ / (2 * z.im) := by
      have hzI_pos : 0 < ‖z + I‖ := norm_pos_iff.mpr hzI_ne
      have heq1 : z.im * ‖τ - w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by
        rw [him, div_mul_cancel₀ _ (pow_ne_zero 2 hτw_pos.ne')]; ring
      have h2 : ‖τ - w‖ * ‖z + I‖ = 2 := by rw [hnorm_sub, div_mul_cancel₀ _ hzI_pos.ne']
      have hy0 : z.im ≠ 0 := hz_uhp.ne'
      field_simp [h1w_pos.ne', hzI_pos.ne', hy0]
      nlinarith [heq1, h2]
    rw [hq, div_lt_iff₀ (by linarith : 0 < 2 * z.im)]
    linarith
  exact (div_lt_iff₀ h1w_pos).mp hratio_lt

/-- Under `uhpToDisc τ` (`‖τ‖ = 1`), the nontangential filter at `∞` inside `uhpInfCone δ` pushes
forward to `𝓝[stolzRegion τ (δ + 2)] τ`. -/
theorem tendsto_uhpToDisc_stolzRegion {τ : ℂ} (hτ : ‖τ‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (uhpToDisc τ) (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ))
      (𝓝[stolzRegion τ (δ + 2)] τ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    refine eventually_inf_principal.mpr (Filter.eventually_comap.mpr ?_)
    rw [eventually_atTop]
    refine ⟨max (2 / ε) 1, fun y hy z hzim hz_cone ↦ ?_⟩
    have hz_uhp : z ∈ upperHalfPlaneSet := (mem_uhpInfCone_iff.mp hz_cone).1
    have hz_im : 0 < z.im := hz_uhp
    have hzI_ne : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_uhp.le
    have hy_ge : max (2 / ε) 1 ≤ z.im := hzim ▸ hy
    have hzI_gt : 2 / ε < ‖z + I‖ := by
      have h1 : z.im + 1 ≤ ‖z + I‖ := by
        calc z.im + 1 = |(z + I).im| := by simp [abs_of_nonneg (by linarith : 0 ≤ z.im + 1)]
          _ ≤ ‖z + I‖ := Complex.abs_im_le_norm (z + I)
      have h2 : 2 / ε ≤ z.im := le_trans (le_max_left _ _) hy_ge
      linarith
    rw [Complex.dist_eq, uhpToDisc_sub_eq hzI_ne, norm_div, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_I, mul_one, hτ, mul_one]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hzI_ne)).mpr
      (by linarith [(div_lt_iff₀ hε).mp hzI_gt])
  · refine eventually_inf_principal.mpr (Filter.eventually_comap.mpr ?_)
    rw [eventually_atTop]
    exact ⟨1, fun y hy z hzim hz_cone ↦ uhpToDisc_mem_stolzRegion hτ hδ hz_cone (hzim ▸ hy)⟩

/-- For `‖τ‖ = 1`, `1 < M`, and `w ∈ stolzRegion τ M`, `cayleyToUHP τ w` lies in
`uhpInfCone (2 * M)` with `(M * ‖τ - w‖)⁻¹ < (cayleyToUHP τ w).im`. -/
theorem cayleyToUHP_mem_uhpInfCone {τ : ℂ} (hτ : ‖τ‖ = 1) {M : ℝ} (hM : 1 < M) {w : ℂ}
    (hw : w ∈ stolzRegion τ M) :
    cayleyToUHP τ w ∈ uhpInfCone (2 * M) ∧ (M * ‖τ - w‖)⁻¹ < (cayleyToUHP τ w).im := by
  obtain ⟨hw_ball, hw_stolz⟩ := mem_stolzRegion_iff.mp hw
  have hz_uhp : cayleyToUHP τ w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw_ball
  set z : ℂ := cayleyToUHP τ w
  have hwt : w ≠ τ := fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne (by rw [h, hτ])
  have hτw_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwt.symm)
  have him_eq : z.im = (1 - ‖w‖ ^ 2) / ‖τ - w‖ ^ 2 := im_cayleyToUHP_eq hτ hwt
  have hM_pos : 0 < M := by linarith
  have hlt1 : ‖τ - w‖ < M * (1 - ‖w‖) * (1 + ‖w‖) := by
    have h1 : 0 < M * (1 - ‖w‖) := by linarith [hw_stolz, hτw_pos]
    nlinarith [hw_stolz, norm_nonneg w]
  have him_gt : (M * ‖τ - w‖)⁻¹ < z.im := by
    rw [inv_lt_iff_one_lt_mul₀ (mul_pos hM_pos hτw_pos), him_eq]
    have hmul_eq : M * ‖τ - w‖ * ((1 - ‖w‖ ^ 2) / ‖τ - w‖ ^ 2) =
        (M * (1 - ‖w‖) * (1 + ‖w‖)) / ‖τ - w‖ := by
      have hfac : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
      rw [hfac]; field_simp [hτw_pos.ne']
    rw [mul_comm _ (M * ‖τ - w‖), hmul_eq, one_lt_div hτw_pos]
    exact hlt1
  have hzI_ne : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_uhp.le
  have hsub_eq : τ - uhpToDisc τ z = 2 * I * τ / (z + I) := by
    have h1 := uhpToDisc_sub_eq (τ := τ) hzI_ne
    linear_combination -h1
  have hinv_w : uhpToDisc τ z = w :=
    uhpToDisc_cayleyToUHP (norm_ne_zero_of_norm_eq_one_h hτ) hwt
  have hnorm_sub : ‖τ - w‖ = 2 / ‖z + I‖ := by
    rw [← hinv_w, hsub_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, hτ, mul_one]
  have hnorm_zI : ‖z + I‖ = 2 / ‖τ - w‖ := by
    have hzI_ne' : ‖z + I‖ ≠ 0 := norm_ne_zero_iff.mpr hzI_ne
    rw [hnorm_sub]; field_simp [hzI_ne']
  have hre_lt : |z.re| < (2 * M) * z.im := by
    have h1 : |z.re| ≤ ‖z + I‖ := by
      calc |z.re| = |(z + I).re| := by simp
        _ ≤ ‖z + I‖ := Complex.abs_re_le_norm (z + I)
    have h2 : ‖z + I‖ < (2 * M) * z.im := by
      rw [hnorm_zI]
      have hdiv := (div_lt_iff₀ (mul_pos hM_pos hτw_pos)).mp (by rw [one_div]; exact him_gt)
      rw [div_lt_iff₀ hτw_pos]
      linarith
    exact h1.trans_lt h2
  exact ⟨mem_uhpInfCone_iff.mpr ⟨hz_uhp, hre_lt⟩, him_gt⟩

/-- Under `cayleyToUHP τ` (`‖τ‖ = 1`), `𝓝[stolzRegion τ M] τ` (`1 < M`) pushes forward to
`comap Complex.im atTop ⊓ 𝓟 (uhpInfCone (2 * M))`. -/
theorem tendsto_cayleyToUHP_uhpInfCone {τ : ℂ} (hτ : ‖τ‖ = 1) {M : ℝ} (hM : 1 < M) :
    Tendsto (cayleyToUHP τ) (𝓝[stolzRegion τ M] τ)
      (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone (2 * M))) := by
  refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
  · rw [tendsto_comap_iff, Filter.tendsto_atTop]
    intro Y
    have hM_pos : 0 < M := by linarith
    set R : ℝ := max Y 1
    have hR_pos : 0 < R := by positivity
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨(M * R)⁻¹, by positivity, fun w hw_dist hw_stolz ↦ ?_⟩
    have hw_ball : w ∈ ball (0 : ℂ) 1 := (mem_stolzRegion_iff.mp hw_stolz).1
    have hwt : w ≠ τ := fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne (by rw [h, hτ])
    have hτw_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwt.symm)
    have hτw_lt : ‖τ - w‖ < (M * R)⁻¹ := by
      simpa [Complex.dist_eq, norm_sub_rev] using hw_dist
    have hinv_gt : R < (M * ‖τ - w‖)⁻¹ := by
      rw [← one_div, lt_div_iff₀ (mul_pos hM_pos hτw_pos)]
      rw [← one_div, lt_div_iff₀ (mul_pos hM_pos hR_pos)] at hτw_lt
      linarith
    have him := (cayleyToUHP_mem_uhpInfCone hτ hM hw_stolz).2
    have hYR : Y ≤ R := le_max_left Y 1
    exact hYR.trans (hinv_gt.trans him).le
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (cayleyToUHP_mem_uhpInfCone hτ hM hw).1

/-- Correspondence between nontangential limits at `∞` on `ℍ` and nontangential limits at `τ ∈ ∂𝔻`
on `𝔻` via `cayleyToUHP τ`. -/
theorem hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff {τ : ℂ} (hτ : ‖τ‖ = 1)
    (h : ℂ → ℂ) (L : ℂ) :
    HasUHPInfNontangentialLimit h L ↔ HasNontangentialLimit (fun w ↦ h (cayleyToUHP τ w)) τ L := by
  constructor
  · intro hh
    rw [hasNontangentialLimit_iff]
    intro M hM
    exact (hh (2 * M) (by positivity)).comp (tendsto_cayleyToUHP_uhpInfCone hτ hM)
  · intro hg δ hδ
    have hg' := hasNontangentialLimit_iff.mp hg
    have hlim := (hg' (δ + 2) (by linarith)).comp (tendsto_uhpToDisc_stolzRegion hτ hδ)
    refine hlim.congr' ?_
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦
      cayleyToUHP_uhpToDisc hτ
        (TauCeti.add_I_ne_zero_of_im_nonneg (mem_uhpInfCone_iff.mp hz).1.le))] with z heq
    exact congrArg h heq

end UHPInfStolz

/-! ### Section 2: Boundary Multiplier at Infinity -/

section BoundaryMultiplier

private lemma uhpToDiscConj_eq_conj_mul {τ : ℂ} (hτ : ‖τ‖ = 1) (f : ℂ → ℂ) (w : ℂ) :
    uhpToDiscConj τ f w = τ * uhpToDiscConj 1 f (starRingEnd ℂ τ * w) := by
  rw [uhpToDiscConj_def, uhpToDiscConj_def, cayleyToUHP_eq_one_conj_mul hτ,
    uhpToDisc_def, uhpToDisc_one]

private lemma hasAngularDerivAt_uhpToDiscConj_of_one {τ : ℂ} (hτ : ‖τ‖ = 1) {f : ℂ → ℂ} {c : ℂ}
    (h1 : HasAngularDerivAt (uhpToDiscConj 1 f) 1 1 c) :
    HasAngularDerivAt (uhpToDiscConj τ f) τ τ c := by
  refine hasAngularDerivAt_iff.mpr ⟨hτ, hτ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  have hconj := conj_mul_self_h hτ
  have hconj_ne : starRingEnd ℂ τ ≠ 0 := by
    intro h
    have h1' := congrArg (· * τ) h
    simp [hconj] at h1'
  have hmaps : Tendsto (fun w : ℂ ↦ starRingEnd ℂ τ * w) (𝓝[stolzRegion τ M] τ)
      (𝓝[stolzRegion 1 M] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦
      (stolzRegion_conj_mul hτ M).mp hw⟩
    have hlim : Tendsto (fun w : ℂ ↦ starRingEnd ℂ τ * w) (𝓝 τ) (𝓝 (starRingEnd ℂ τ * τ)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [hconj] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have h1' := hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp h1).2.2 M hM
  refine (h1'.comp hmaps).congr fun w ↦ ?_
  dsimp only [Function.comp_apply]
  rw [uhpToDiscConj_eq_conj_mul hτ]
  have h1t : (1 : ℂ) - uhpToDiscConj 1 f (starRingEnd ℂ τ * w) =
      starRingEnd ℂ τ * (τ - τ * uhpToDiscConj 1 f (starRingEnd ℂ τ * w)) := by
    rw [mul_sub, ← mul_assoc, hconj, one_mul]
  have h2t : (1 : ℂ) - starRingEnd ℂ τ * w = starRingEnd ℂ τ * (τ - w) := by
    rw [mul_sub, hconj]
  rw [h1t, h2t, mul_div_mul_left _ _ hconj_ne]

private lemma uhpToDiscConj_not_isEllipticAut_one {f : ℂ → ℂ} (hf : IsNonEllipticUHP f) :
    ¬ IsEllipticAut (uhpToDiscConj 1 f) := by
  intro h
  obtain ⟨_, _, w, hw, hfw⟩ := isEllipticAut_iff.mp h
  have hz : cayleyToUHP 1 w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP norm_one).mapsTo hw
  have hc := congrArg (cayleyToUHP 1) hfw
  rw [uhpToDiscConj_def, cayleyToUHP_uhpToDisc norm_one
    (TauCeti.add_I_ne_zero_of_im_nonneg (hf.2.1 hz).le)] at hc
  exact hf.2.2 _ hz hc

private lemma exists_boundaryMultiplier_data {f : ℂ → ℂ}
    (hf : IsNonEllipticUHP f) (hinf : uhpDenjoyWolffPt f = ∞) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt (uhpToDiscConj 1 f) 1 1 (δ : ℂ) := by
  let g₁ := uhpToDiscConj 1 f
  have hgd := differentiableOn_uhpToDiscConj norm_one hf.1 hf.2.1
  have hgm := mapsTo_uhpToDiscConj norm_one hf.2.1
  have hnot := uhpToDiscConj_not_isEllipticAut_one hf
  obtain ⟨w, ⟨_, hw_conv, _, hw_sph⟩, _⟩ := Complex.denjoy_wolff hgd hgm hnot
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdiv := hf.uhpDenjoyWolffPt_spec.2.2.2 hinf {I} (by simp) isCompact_singleton
  have hg1_lim_1 : Tendsto (fun n : ℕ ↦ g₁^[n] 0) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hdiv (2 / ε + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnorm_gt : 2 / ε + 1 < ‖f^[n] I‖ := hN n hn I rfl
    have hfn_uhp : f^[n] I ∈ upperHalfPlaneSet := hf.2.1.iterate n (by simp)
    have hfnI_ne : f^[n] I + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hfn_uhp.le
    have hnorm_add : 2 / ε < ‖f^[n] I + I‖ := by
      have htri : ‖f^[n] I‖ ≤ ‖f^[n] I + I‖ + ‖I‖ := by
        simpa using norm_sub_le (f^[n] I + I) I
      rw [Complex.norm_I] at htri
      linarith
    have hit := iterate_uhpToDiscConj norm_one hf.2.1 n 0 h0_ball
    rw [cayleyToUHP_zero one_ne_zero] at hit
    rw [Complex.dist_eq, hit, uhpToDisc_sub_eq hfnI_ne, norm_div, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_I, mul_one, norm_one, mul_one]
    have hpos_den : 0 < ‖f^[n] I + I‖ := norm_pos_iff.mpr hfnI_ne
    rw [div_lt_iff₀ hpos_den]
    linarith [(div_lt_iff₀ hε).mp hnorm_add]
  have hw_eq : w = 1 := tendsto_nhds_unique (hw_conv.tendsto_at h0_ball) hg1_lim_1
  subst hw_eq
  exact (hw_sph (mem_sphere_zero_iff_norm.mpr norm_one)).2

/-- The **boundary multiplier at infinity** `uhpInfMultiplier f ∈ [1, +∞)` of a non-elliptic
holomorphic self-map `f` with Denjoy–Wolff point `∞` (equal to `∠lim_{z→∞} f z / z`; defaults to
`0` outside that class). -/
noncomputable def uhpInfMultiplier (f : ℂ → ℂ) : ℝ :=
  @dite ℝ (IsNonEllipticUHP f ∧ uhpDenjoyWolffPt f = ∞) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose (exists_boundaryMultiplier_data h.1 h.2))⁻¹) (fun _ ↦ 0)

private lemma uhpInfMultiplier_pos_and_ang {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) :
    1 ≤ uhpInfMultiplier f ∧
      HasAngularDerivAt (uhpToDiscConj 1 f) 1 1 (((uhpInfMultiplier f)⁻¹ : ℝ) : ℂ) := by
  classical
  set h : IsNonEllipticUHP f ∧ uhpDenjoyWolffPt f = ∞ := ⟨hf, hinf⟩
  set δ : ℝ := Classical.choose (exists_boundaryMultiplier_data h.1 h.2)
  have hspec := Classical.choose_spec (exists_boundaryMultiplier_data h.1 h.2)
  have heq : uhpInfMultiplier f = δ⁻¹ := by
    rw [uhpInfMultiplier]
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [heq, inv_inv]
  exact ⟨(one_le_inv₀ hspec.1).mpr hspec.2.1, hspec.2.2⟩

/-- **Boundary Multiplier Theorem**: for any
non-elliptic holomorphic self-map `f` of `upperHalfPlaneSet` with Denjoy–Wolff point `∞`, let
`lam = uhpInfMultiplier f`. Then `1 ≤ lam`, `∠lim_{z→∞} |f z| = +∞`, `∠lim_{z→∞} f z / z = lam`,
`∠lim_{z→∞} deriv f z = lam`, `lam * z.im ≤ (f z).im` on `ℍ`, and for every `τ ∈ ∂𝔻`,
`uhpToDiscConj τ f` has angular derivative `lam⁻¹` at `τ`. -/
theorem IsNonEllipticUHP.uhpInfMultiplier_spec {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) :
    1 ≤ uhpInfMultiplier f ∧
      HasUHPInfNontangentialEscape f ∧
      HasUHPInfNontangentialLimit (fun z ↦ f z / z) (uhpInfMultiplier f : ℂ) ∧
      HasUHPInfNontangentialLimit (deriv f) (uhpInfMultiplier f : ℂ) ∧
      (∀ z ∈ upperHalfPlaneSet, uhpInfMultiplier f * z.im ≤ (f z).im) ∧
      (∀ τ : ℂ, ‖τ‖ = 1 →
        HasAngularDerivAt (uhpToDiscConj τ f) τ τ (((uhpInfMultiplier f)⁻¹ : ℝ) : ℂ)) := by
  obtain ⟨hlam_ge, hang₁⟩ := uhpInfMultiplier_pos_and_ang hf hinf
  set lam : ℝ := uhpInfMultiplier f
  set δ : ℝ := lam⁻¹
  have hlam_pos : 0 < lam := by linarith
  have hδ_pos : 0 < δ := inv_pos.mpr hlam_pos
  let g₁ := uhpToDiscConj 1 f
  have hgd := differentiableOn_uhpToDiscConj norm_one hf.1 hf.2.1
  have hgm := mapsTo_uhpToDiscConj norm_one hf.2.1
  have him : ∀ z ∈ upperHalfPlaneSet, lam * z.im ≤ (f z).im := fun z hz ↦ by
    set w : ℂ := uhpToDisc 1 z
    have hw_ball : w ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc norm_one).mapsTo hz
    have hgw_ball : g₁ w ∈ ball (0 : ℂ) 1 := hgm hw_ball
    have hwt : w ≠ 1 := fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne (by rw [h, norm_one])
    have hgwt : g₁ w ≠ 1 := fun h ↦ (mem_ball_zero_iff.mp hgw_ball).ne (by rw [h, norm_one])
    have hjulia := julia_lemma_of_hasAngularDerivAt hgd hgm hang₁ w hw_ball
    rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at hjulia
    have hcz : cayleyToUHP 1 w = z :=
      cayleyToUHP_uhpToDisc norm_one (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)
    have hcfz : cayleyToUHP 1 (g₁ w) = f z := by
      rw [show g₁ w = uhpToDisc 1 (f z) by dsimp only [g₁]; rw [uhpToDiscConj_def, hcz]]
      exact cayleyToUHP_uhpToDisc norm_one (TauCeti.add_I_ne_zero_of_im_nonneg (hf.2.1 hz).le)
    have hzim_eq : z.im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
      rw [← hcz, im_cayleyToUHP_eq norm_one hwt]
    have hfim_eq : (f z).im = (1 - ‖g₁ w‖ ^ 2) / ‖1 - g₁ w‖ ^ 2 := by
      rw [← hcfz, im_cayleyToUHP_eq norm_one hgwt]
    have hzim_pos : 0 < z.im := hz
    have hfim_pos : 0 < (f z).im := hf.2.1 hz
    have hj_inv : (f z).im⁻¹ ≤ δ * z.im⁻¹ := by
      rw [hfim_eq, hzim_eq, inv_div, inv_div]; exact hjulia
    have hj1 : (f z).im⁻¹ * z.im ≤ δ := by
      calc (f z).im⁻¹ * z.im ≤ (δ * z.im⁻¹) * z.im := mul_le_mul_of_nonneg_right hj_inv hzim_pos.le
        _ = δ := inv_mul_cancel_right₀ hzim_pos.ne' δ
    have hmul : z.im ≤ (f z).im * δ := by
      have h1 := mul_le_mul_of_nonneg_left hj1 hfim_pos.le
      rwa [mul_inv_cancel_left₀ hfim_pos.ne'] at h1
    have hlam_mul := mul_le_mul_of_nonneg_right hmul hlam_pos.le
    calc lam * z.im = z.im * lam := mul_comm _ _
      _ ≤ ((f z).im * δ) * lam := hlam_mul
      _ = (f z).im := by rw [mul_assoc, show δ * lam = 1 from inv_mul_cancel₀ hlam_pos.ne', mul_one]
  have hesc : HasUHPInfNontangentialEscape f := by
    rw [hasUHPInfNontangentialEscape_iff_forall]
    intro δ₀ _ M
    refine ⟨max M 0, fun z hz_cone hz_gt ↦ ?_⟩
    have hz_uhp : z ∈ upperHalfPlaneSet := (mem_uhpInfCone_iff.mp hz_cone).1
    have hle1 : z.im ≤ (f z).im :=
      calc z.im = 1 * z.im := (one_mul _).symm
        _ ≤ lam * z.im := mul_le_mul_of_nonneg_right hlam_ge hz_uhp.le
        _ ≤ (f z).im := him z hz_uhp
    have hle2 : (f z).im ≤ ‖f z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm (f z))
    linarith [le_max_left M 0]
  have hquot : HasUHPInfNontangentialLimit (fun z ↦ f z / z) (lam : ℂ) := by
    rw [hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff norm_one, hasNontangentialLimit_iff]
    intro M hM
    have hg_lim : Tendsto g₁ (𝓝[stolzRegion 1 M] 1) (𝓝 1) :=
      hasNontangentialLimit_iff.mp hang₁.hasNontangentialLimit M hM
    have hd_lim : Tendsto (fun w : ℂ ↦ (1 - g₁ w) / (1 - w)) (𝓝[stolzRegion 1 M] 1) (𝓝 (δ : ℂ)) :=
      hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp hang₁).2.2 M hM
    have hδc_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hinv_lim : Tendsto (fun w : ℂ ↦ (1 - w) / (1 - g₁ w))
        (𝓝[stolzRegion 1 M] 1) (𝓝 (lam : ℂ)) := by
      have h1 := hd_lim.inv₀ hδc_ne
      rw [← Complex.ofReal_inv, show δ⁻¹ = lam from inv_inv lam] at h1
      exact h1.congr fun w ↦ inv_div (1 - g₁ w) (1 - w)
    have hw_lim : Tendsto (fun w : ℂ ↦ w) (𝓝[stolzRegion 1 M] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hfrac1 : Tendsto (fun w : ℂ ↦ (1 + g₁ w) / (1 + w)) (𝓝[stolzRegion 1 M] 1) (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).add hg_lim).div
        ((tendsto_const_nhds (x := (1 : ℂ))).add hw_lim) (by norm_num)
      rwa [show ((1 : ℂ) + 1) / ((1 : ℂ) + 1) = 1 by norm_num] at h1
    have hprod := hfrac1.mul hinv_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := (mem_stolzRegion_iff.mp hw).1
    have hgw_ball : g₁ w ∈ ball (0 : ℂ) 1 := hgm hw_ball
    have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne
      (by rw [← h, norm_one]))
    have hgw1 : 1 - g₁ w ≠ 0 := sub_ne_zero.mpr (fun h ↦ (mem_ball_zero_iff.mp hgw_ball).ne
      (by rw [← h, norm_one]))
    have hw_add1 : 1 + w ≠ 0 := fun h ↦ by
      have hn := mem_ball_zero_iff.mp hw_ball
      have hwneg : w = -1 := eq_neg_of_add_eq_zero_right h
      rw [hwneg, norm_neg, norm_one] at hn
      exact lt_irrefl 1 hn
    have hcz : cayleyToUHP 1 w = I * (1 + w) / (1 - w) := cayleyToUHP_one w
    have hfz : f (cayleyToUHP 1 w) = I * (1 + g₁ w) / (1 - g₁ w) := by
      have hcw : f (cayleyToUHP 1 w) = cayleyToUHP 1 (g₁ w) := by
        dsimp only [g₁]
        rw [uhpToDiscConj_def]
        exact (cayleyToUHP_uhpToDisc norm_one (TauCeti.add_I_ne_zero_of_im_nonneg
          (hf.2.1 ((bijOn_cayleyToUHP norm_one).mapsTo hw_ball)).le)).symm
      rw [hcw, cayleyToUHP_one]
    rw [hfz, hcz]
    field_simp [hw1, hgw1, hw_add1, Complex.I_ne_zero]
  have hderiv : HasUHPInfNontangentialLimit (deriv f) (lam : ℂ) := by
    rw [hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff norm_one, hasNontangentialLimit_iff]
    intro M hM
    have hd_ang : Tendsto (deriv g₁) (𝓝[stolzRegion 1 M] 1) (𝓝 (δ : ℂ)) :=
      hasNontangentialLimit_iff.mp (hang₁.eq_mul_lowerDilationLim hgd hgm).2.2.2 M hM
    have hd_lim : Tendsto (fun w : ℂ ↦ (1 - w) / (1 - g₁ w))
        (𝓝[stolzRegion 1 M] 1) (𝓝 (lam : ℂ)) := by
      have h1 := (hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp hang₁).2.2 M hM).inv₀
        (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
      rw [← Complex.ofReal_inv, show δ⁻¹ = lam from inv_inv lam] at h1
      exact h1.congr fun w ↦ inv_div (1 - uhpToDiscConj 1 f w) (1 - w)
    have hprod := (hd_lim.pow 2).mul hd_ang
    rw [show (lam : ℂ) ^ 2 * (δ : ℂ) = (lam : ℂ) by
      push_cast [δ]; field_simp [hlam_pos.ne']] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := (mem_stolzRegion_iff.mp hw).1
    have hgw_ball : g₁ w ∈ ball (0 : ℂ) 1 := hgm hw_ball
    have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne
      (by rw [← h, norm_one]))
    have hgw1 : 1 - g₁ w ≠ 0 := sub_ne_zero.mpr (fun h ↦ (mem_ball_zero_iff.mp hgw_ball).ne
      (by rw [← h, norm_one]))
    set z : ℂ := cayleyToUHP 1 w
    have hz_uhp : z ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP norm_one).mapsTo hw_ball
    have hzI_ne : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_uhp.le
    have hSinv_d : HasDerivAt (uhpToDisc 1) (2 * I / (z + I) ^ 2) z := by
      have h_eq : uhpToDisc 1 = fun u : ℂ ↦ (u - I) / (u + I) := funext uhpToDisc_one
      rw [h_eq]
      refine (((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I)
        hzI_ne).congr_deriv ?_
      dsimp only [id_eq]; ring
    have hg_d : HasDerivAt g₁ (deriv g₁ w) w :=
      (hgd.differentiableAt (isOpen_ball.mem_nhds hw_ball)).hasDerivAt
    have hS_d : HasDerivAt (cayleyToUHP 1) (2 * I / (1 - g₁ w) ^ 2) (g₁ w) := by
      have h_eq : cayleyToUHP 1 = fun u : ℂ ↦ I * (1 + u) / (1 - u) := funext cayleyToUHP_one
      rw [h_eq]
      exact TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
        (fun h ↦ (mem_ball_zero_iff.mp hgw_ball).ne (by rw [h, norm_one]))
    have hcomp_d : HasDerivAt (fun u ↦ cayleyToUHP 1 (g₁ (uhpToDisc 1 u)))
        ((2 * I / (1 - g₁ w) ^ 2) * (deriv g₁ w * (2 * I / (z + I) ^ 2))) z := by
      have hw_eq : uhpToDisc 1 z = w :=
        uhpToDisc_cayleyToUHP one_ne_zero (fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne
          (by rw [h, norm_one]))
      have hg_d' : HasDerivAt g₁ (deriv g₁ (uhpToDisc 1 z)) (uhpToDisc 1 z) := hw_eq.symm ▸ hg_d
      have hS_d' : HasDerivAt (cayleyToUHP 1) (2 * I / (1 - g₁ (uhpToDisc 1 z)) ^ 2)
          (g₁ (uhpToDisc 1 z)) := hw_eq.symm ▸ hS_d
      have hcomp := hS_d'.comp z (hg_d'.comp z hSinv_d)
      rwa [hw_eq] at hcomp
    have hev_f : (fun u ↦ cayleyToUHP 1 (g₁ (uhpToDisc 1 u))) =ᶠ[𝓝 z] f := by
      refine Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz_uhp) fun u hu ↦ ?_
      dsimp only [g₁]
      rw [uhpToDiscConj_def, cayleyToUHP_uhpToDisc norm_one
        (TauCeti.add_I_ne_zero_of_im_nonneg hu.le), cayleyToUHP_uhpToDisc norm_one
        (TauCeti.add_I_ne_zero_of_im_nonneg (hf.2.1 hu).le)]
    have hf_d : deriv f z = (2 * I / (1 - g₁ w) ^ 2) * (deriv g₁ w * (2 * I / (z + I) ^ 2)) :=
      (hcomp_d.congr_of_eventuallyEq hev_f.symm).deriv
    have hzI_eq : z + I = 2 * I / (1 - w) := by
      rw [show z = cayleyToUHP 1 w from rfl, cayleyToUHP_one]; field_simp [hw1]; ring
    rw [hf_d, hzI_eq]
    field_simp [hw1, hgw1, Complex.I_ne_zero]
  refine ⟨hlam_ge, hesc, hquot, hderiv, him,
    fun τ hτ ↦ hasAngularDerivAt_uhpToDiscConj_of_one hτ hang₁⟩

/-- Uniqueness of the boundary multiplier at infinity from
`HasUHPInfNontangentialLimit (fun z ↦ f z / z) L`. -/
theorem IsNonEllipticUHP.uhpInfMultiplier_eq_of_tendsto_div {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) {L : ℂ}
    (hL : HasUHPInfNontangentialLimit (fun z ↦ f z / z) L) :
    (uhpInfMultiplier f : ℂ) = L :=
  (hf.uhpInfMultiplier_spec hinf).2.2.1.unique hL

/-- `uhpInfMultiplier f ≥ 1` for non-elliptic `f` with Denjoy–Wolff point `∞`. -/
theorem IsNonEllipticUHP.one_le_uhpInfMultiplier {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) : 1 ≤ uhpInfMultiplier f :=
  (hf.uhpInfMultiplier_spec hinf).1

/-- Nontangential escape `∠lim_{z→∞} |f z| = +∞` for non-elliptic `f` with Denjoy–Wolff point
`∞`. -/
theorem IsNonEllipticUHP.tendsto_infty_nontangential {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) : HasUHPInfNontangentialEscape f :=
  (hf.uhpInfMultiplier_spec hinf).2.1

/-- `∠lim_{z→∞} f z / z = uhpInfMultiplier f`. -/
theorem IsNonEllipticUHP.tendsto_div_id_uhpInfMultiplier {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) :
    HasUHPInfNontangentialLimit (fun z ↦ f z / z) (uhpInfMultiplier f : ℂ) :=
  (hf.uhpInfMultiplier_spec hinf).2.2.1

/-- `∠lim_{z→∞} deriv f z = uhpInfMultiplier f`. -/
theorem IsNonEllipticUHP.tendsto_deriv_uhpInfMultiplier {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) :
    HasUHPInfNontangentialLimit (deriv f) (uhpInfMultiplier f : ℂ) :=
  (hf.uhpInfMultiplier_spec hinf).2.2.2.1

/-- Julia horocycle inequality at `∞`: `uhpInfMultiplier f * z.im ≤ (f z).im` on `ℍ`. -/
theorem IsNonEllipticUHP.im_mul_uhpInfMultiplier_le_im {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    uhpInfMultiplier f * z.im ≤ (f z).im :=
  (hf.uhpInfMultiplier_spec hinf).2.2.2.2.1 z hz

/-- Under any Cayley conjugation `τ ∈ ∂𝔻`, `uhpToDiscConj τ f` has angular derivative
`(uhpInfMultiplier f)⁻¹` at `τ`. -/
theorem IsNonEllipticUHP.hasAngularDerivAt_uhpToDiscConj {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    HasAngularDerivAt (uhpToDiscConj τ f) τ τ (((uhpInfMultiplier f)⁻¹ : ℝ) : ℂ) :=
  (hf.uhpInfMultiplier_spec hinf).2.2.2.2.2 τ hτ

/-- For any parabolic map `f` at `∞`, `uhpInfMultiplier f = 1`. -/
theorem IsParabolicAtInf.uhpInfMultiplier_eq_one {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    uhpInfMultiplier f = 1 :=
  Complex.ofReal_injective (hf.1.uhpInfMultiplier_eq_of_tendsto_div hf.2.1 hf.2.2)

/-- For any parabolic map `f` at `∞`, `z.im ≤ (f z).im` on `upperHalfPlaneSet`. -/
theorem IsParabolicAtInf.im_le_im {f : ℂ → ℂ} (hf : IsParabolicAtInf f) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : z.im ≤ (f z).im := by
  have h := hf.1.im_mul_uhpInfMultiplier_le_im hf.2.1 hz
  rwa [hf.uhpInfMultiplier_eq_one, one_mul] at h

/-- For any parabolic map `f` at `∞`, `n ↦ (f^[n] z).im` is monotone nondecreasing on `ℍ`. -/
theorem IsParabolicAtInf.im_iterate_monotone {f : ℂ → ℂ} (hf : IsParabolicAtInf f) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : Monotone (fun n : ℕ ↦ (f^[n] z).im) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hf.im_le_im (hf.1.2.1.iterate n hz)

/-- For any parabolic map `f` at `∞` and `z ∈ ℍ`, `z.im ≤ (f^[n] z).im`. -/
theorem IsParabolicAtInf.im_le_im_iterate {f : ℂ → ℂ} (hf : IsParabolicAtInf f) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (n : ℕ) : z.im ≤ (f^[n] z).im :=
  hf.im_iterate_monotone hz (Nat.zero_le n)

/-- **Cayley parabolicity equivalence**: for
`‖τ‖ = 1` and a map `f` holomorphic on `ℍ` into `ℍ`, `IsParabolicAtInf f` iff
`IsParabolicDiscAt (uhpToDiscConj τ f) τ`. -/
theorem isParabolicAtInf_iff_isParabolicDiscAt {f : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    IsParabolicAtInf f ↔ IsParabolicDiscAt (uhpToDiscConj τ f) τ := by
  constructor
  · intro hf
    refine ⟨differentiableOn_uhpToDiscConj hτ hd hm, mapsTo_uhpToDiscConj hτ hm,
      fun w hw hfix ↦ ?_, ?_⟩
    · have hz : cayleyToUHP τ w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw
      have hcf := congrArg (cayleyToUHP τ) hfix
      rw [uhpToDiscConj_def, cayleyToUHP_uhpToDisc hτ
        (TauCeti.add_I_ne_zero_of_im_nonneg (hm hz).le)] at hcf
      exact hf.1.2.2 _ hz hcf
    · have h := hf.1.hasAngularDerivAt_uhpToDiscConj hf.2.1 hτ
      rwa [hf.uhpInfMultiplier_eq_one, inv_one, Complex.ofReal_one] at h
  · rintro ⟨hg_d, hg_m, hg_nofix, hang⟩
    have hf_ne : IsNonEllipticUHP f := ⟨hd, hm, fun z hz hfix ↦ by
      have hw : uhpToDisc τ z ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc hτ).mapsTo hz
      apply hg_nofix _ hw
      rw [uhpToDiscConj_def, cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz.le),
        hfix]⟩
    let g := uhpToDiscConj τ f
    have hnot : ¬ IsEllipticAut g := fun h ↦ by
      obtain ⟨_, _, w, hw, hfw⟩ := isEllipticAut_iff.mp h
      exact hg_nofix w hw hfw
    obtain ⟨w, ⟨hw_cl, hw_conv, _, _⟩, _⟩ := Complex.denjoy_wolff hg_d hg_m hnot
    have hw_eq : w = τ :=
      eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt hg_d hg_m hw_cl hw_conv
        le_rfl (by simpa using hang)
    rw [hw_eq] at hw_conv
    have hinf : uhpDenjoyWolffPt f = ∞ := by
      rcases hf_ne.uhpDenjoyWolffPt_spec.1 with hinf | ⟨t, ht⟩
      · exact hinf
      · exfalso
        have hlim_t := (hf_ne.uhpDenjoyWolffPt_spec.2.2.1 t ht).tendsto_at
          (show I ∈ upperHalfPlaneSet by simp)
        have hit_u := iterate_uhpToDiscConj hτ hm
        have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have ht_ne : uhpToDisc τ (t : ℂ) ≠ τ := by
          rw [← sub_ne_zero, uhpToDisc_sub_eq (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))]
          exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
            (norm_ne_zero_of_norm_eq_one_h hτ)) (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))
        have hcont_disc : ContinuousAt (uhpToDisc τ) (t : ℂ) := by
          rw [show uhpToDisc τ = fun z ↦ τ * ((z - I) / (z + I)) from
            funext (fun z ↦ uhpToDisc_def τ z)]
          exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
            (continuousAt_id.add continuousAt_const)
            (TauCeti.add_I_ne_zero_of_im_nonneg (by simp)))
        have hgn_t : Tendsto (fun n : ℕ ↦ g^[n] (uhpToDisc τ I)) atTop
            (𝓝 (uhpToDisc τ (t : ℂ))) := by
          have hcomp := hcont_disc.tendsto.comp hlim_t
          refine hcomp.congr fun n ↦ ?_
          have hit := hit_u n (uhpToDisc τ I) (by simp [h0_ball])
          rw [cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))] at hit
          exact hit.symm
        exact ht_ne (tendsto_nhds_unique hgn_t (hw_conv.tendsto_at (by simp [h0_ball])))
    have hquot : HasUHPInfNontangentialLimit (fun z ↦ f z / z) 1 := by
      rw [hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff hτ, hasNontangentialLimit_iff]
      intro M hM
      have hg_lim : Tendsto g (𝓝[stolzRegion τ M] τ) (𝓝 τ) :=
        hasNontangentialLimit_iff.mp hang.hasNontangentialLimit M hM
      have hderiv_lim : Tendsto (fun w : ℂ ↦ (τ - g w) / (τ - w)) (𝓝[stolzRegion τ M] τ) (𝓝 1) :=
        hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp hang).2.2 M hM
      have hτ_ne : τ ≠ 0 := norm_ne_zero_of_norm_eq_one_h hτ
      have hw_lim : Tendsto (fun w : ℂ ↦ w) (𝓝[stolzRegion τ M] τ) (𝓝 τ) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hfrac1 : Tendsto (fun w : ℂ ↦ (τ + g w) / (τ + w)) (𝓝[stolzRegion τ M] τ) (𝓝 1) := by
        have h1 := ((tendsto_const_nhds (x := τ)).add hg_lim).div
          ((tendsto_const_nhds (x := τ)).add hw_lim)
          (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hτ_ne)
        have h2τ : (τ + τ) / (τ + τ) = 1 :=
          div_self (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hτ_ne)
        rwa [h2τ] at h1
      have hinv := hderiv_lim.inv₀ one_ne_zero
      rw [inv_one] at hinv
      have hprod := hfrac1.mul (hinv.congr fun w ↦ by rw [inv_div])
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw_ball : w ∈ ball (0 : ℂ) 1 := (mem_stolzRegion_iff.mp hw).1
      have hgw_ball : g w ∈ ball (0 : ℂ) 1 := hg_m hw_ball
      have hτw : τ - w ≠ 0 := sub_ne_zero.mpr (fun h ↦ (mem_ball_zero_iff.mp hw_ball).ne
        (by rw [← h, hτ]))
      have hτgw : τ - g w ≠ 0 := sub_ne_zero.mpr (fun h ↦ (mem_ball_zero_iff.mp hgw_ball).ne
        (by rw [← h, hτ]))
      have hτ_add : τ + w ≠ 0 := fun h ↦ by
        have hn := mem_ball_zero_iff.mp hw_ball
        have heq : w = -τ := eq_neg_of_add_eq_zero_right h
        rw [heq, norm_neg, hτ] at hn
        exact lt_irrefl 1 hn
      have hfz : f (cayleyToUHP τ w) = I * (τ + g w) / (τ - g w) := by
        have hcw : f (cayleyToUHP τ w) = cayleyToUHP τ (g w) := by
          dsimp [g]; rw [uhpToDiscConj_def]
          exact (cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg
            (hm ((bijOn_cayleyToUHP hτ).mapsTo hw_ball)).le)).symm
        rw [hcw, cayleyToUHP_def]
      rw [hfz, cayleyToUHP_def]
      field_simp [hτw, hτgw, hτ_add, Complex.I_ne_zero]
    exact ⟨hf_ne, hinf, hquot⟩

end BoundaryMultiplier

end Complex
