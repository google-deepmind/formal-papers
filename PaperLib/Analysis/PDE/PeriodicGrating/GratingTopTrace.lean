module

public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicGratingBVP
public import PaperLib.Analysis.PDE.PeriodicGrating.RayleighExteriorGreen

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Grating Strip Domains and Top-Trace Integration by Parts

This module introduces the upper periodic grating strip `PeriodicGrating.gratingUpperStrip` and
slab domains `PeriodicGrating.gratingSlab`, establishes their path connectedness, and proves the
first-order Green integration-by-parts identity on the truncated grating cell `Ω_h` against smooth
`α`-quasi-periodic core test functions vanishing near `{y = f(x)}`.

1. **Grating strip and slab domains** (`PeriodicGrating.gratingUpperStrip`,
   `PeriodicGrating.gratingUpperStripOpens`, `PeriodicGrating.isOpen_gratingUpperStrip`,
   `PeriodicGrating.isPreconnected_gratingUpperStrip`, `PeriodicGrating.gratingSlab`,
   `PeriodicGrating.gratingSlabOpens`, `PeriodicGrating.isOpen_gratingSlab`,
   `PeriodicGrating.isPreconnected_gratingSlab`).
2. **Top-trace Green identity** (`PeriodicGrating.topTraceIBP_of_contDiffQuasiPeriodicCell`,
   `PeriodicGrating.topTraceIBP_of_quasiPeriodicGratingH1`): integration by parts on `Ω_h`
   pairing `w` and `∇w` with `Δψ` and `∇ψ` for smooth quasi-periodic core functions
   `ψ ∈ IsGratingSmoothCore f Λ α` in terms of the `y = h` Fourier trace coefficients.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Upper Strip and Slab Domains -/

/-- Open upper grating domain `Ω_f = {(x, y) ∈ ℝ² : f(x) < y}` above the profile `f`. -/
def gratingUpperStrip (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | f (p 0) < p 1}

/-- Unapplied definitional equality for `gratingUpperStrip`. -/
theorem gratingUpperStrip_def (f : ℝ → ℝ) :
    gratingUpperStrip f = {p | f (p 0) < p 1} := by rfl

@[simp, grind =]
theorem mem_gratingUpperStrip_iff {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingUpperStrip f ↔ f (p 0) < p 1 := by rfl

private lemma continuous_coord_tti (j : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

/-- The upper grating domain `gratingUpperStrip f` is open whenever `f` is continuous. -/
theorem isOpen_gratingUpperStrip {f : ℝ → ℝ} (hf : Continuous f) :
    IsOpen (gratingUpperStrip f) :=
  isOpen_lt (hf.comp (continuous_coord_tti 0)) (continuous_coord_tti 1)

/-- Bundled `Opens` carrier for `gratingUpperStrip f`. -/
def gratingUpperStripOpens {f : ℝ → ℝ} (hf : Continuous f) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingUpperStrip f, isOpen_gratingUpperStrip hf⟩

@[simp, grind =]
theorem coe_gratingUpperStripOpens {f : ℝ → ℝ} (hf : Continuous f) :
    (gratingUpperStripOpens hf : Set (EuclideanSpace ℝ (Fin 2))) = gratingUpperStrip f := by rfl

/-- Open slab domain `{(x, y) ∈ ℝ² : f(x) < y < H}` bounded below by `f` and above by `H`. -/
def gratingSlab (f : ℝ → ℝ) (H : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | f (p 0) < p 1 ∧ p 1 < H}

/-- Unapplied definitional equality for `gratingSlab`. -/
theorem gratingSlab_def (f : ℝ → ℝ) (H : ℝ) :
    gratingSlab f H = {p | f (p 0) < p 1 ∧ p 1 < H} := by rfl

@[simp, grind =]
theorem mem_gratingSlab_iff {f : ℝ → ℝ} {H : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingSlab f H ↔ f (p 0) < p 1 ∧ p 1 < H := by rfl

/-- The slab `gratingSlab f H` is open whenever `f` is continuous. -/
theorem isOpen_gratingSlab {f : ℝ → ℝ} (hf : Continuous f) (H : ℝ) :
    IsOpen (gratingSlab f H) :=
  (isOpen_gratingUpperStrip hf).inter (isOpen_lt (continuous_coord_tti 1) continuous_const)

/-- Bundled `Opens` carrier for `gratingSlab f H`. -/
def gratingSlabOpens {f : ℝ → ℝ} (hf : Continuous f) (H : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingSlab f H, isOpen_gratingSlab hf H⟩

@[simp, grind =]
theorem coe_gratingSlabOpens {f : ℝ → ℝ} (hf : Continuous f) (H : ℝ) :
    (gratingSlabOpens hf H : Set (EuclideanSpace ℝ (Fin 2))) = gratingSlab f H := by rfl

private lemma joinedIn_vertical_segment {S : Set (EuclideanSpace ℝ (Fin 2))}
    (x y₁ y₂ : ℝ) (hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      Elasticity.planarRealVecMk x ((1 - t) * y₁ + t * y₂) ∈ S) :
    JoinedIn S (Elasticity.planarRealVecMk x y₁) (Elasticity.planarRealVecMk x y₂) := by
  refine ⟨⟨⟨fun t ↦ Elasticity.planarRealVecMk x ((1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂), ?_⟩,
    by simp, by simp⟩, fun t ↦ hmem t t.property⟩
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma joinedIn_horizontal_segment {S : Set (EuclideanSpace ℝ (Fin 2))}
    (x₁ x₂ y : ℝ) (hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      Elasticity.planarRealVecMk ((1 - t) * x₁ + t * x₂) y ∈ S) :
    JoinedIn S (Elasticity.planarRealVecMk x₁ y) (Elasticity.planarRealVecMk x₂ y) := by
  refine ⟨⟨⟨fun t ↦ Elasticity.planarRealVecMk ((1 - (t : ℝ)) * x₁ + (t : ℝ) * x₂) y, ?_⟩,
    by simp, by simp⟩, fun t ↦ hmem t t.property⟩
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma convex_gt_of_gt {a x y t : ℝ} (ht : t ∈ Icc 0 1) (hax : a < x) (hay : a < y) :
    a < (1 - t) * x + t * y := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hax
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    linarith [mul_le_mul_of_nonneg_left hax.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left hay ht_pos]

private lemma convex_lt_of_lt {b x y t : ℝ} (ht : t ∈ Icc 0 1) (hxb : x < b) (hyb : y < b) :
    (1 - t) * x + t * y < b := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hxb
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    linarith [mul_le_mul_of_nonneg_left hxb.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left hyb ht_pos]

/-- The upper grating domain `gratingUpperStrip f` is preconnected when `f` is continuous. -/
theorem isPreconnected_gratingUpperStrip {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected (gratingUpperStrip f) := by
  refine IsPathConnected.isConnected ?_ |>.isPreconnected
  refine ⟨Elasticity.planarRealVecMk 0 (f 0 + 1), by simp, fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := p 0)).exists_bound_of_continuousOn
    hf.continuousOn
  let yR : ℝ := max (max (f 0 + 1) (p 1)) (M + 1)
  have hM_le : ∀ x ∈ uIcc (0 : ℝ) (p 0), f x < yR := fun x hx ↦ by
    have hbx : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    have hfx_le : f x ≤ M := (le_abs_self _).trans hbx
    dsimp only [yR]
    linarith [le_max_right (max (f 0 + 1) (p 1)) (M + 1)]
  have hj1 : JoinedIn (gratingUpperStrip f) (Elasticity.planarRealVecMk 0 (f 0 + 1))
      (Elasticity.planarRealVecMk 0 yR) := by
    refine joinedIn_vertical_segment 0 (f 0 + 1) yR fun t ht ↦ ?_
    simp only [mem_gratingUpperStrip_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    exact convex_gt_of_gt ht (by linarith) (hM_le 0 left_mem_uIcc)
  have hj2 : JoinedIn (gratingUpperStrip f) (Elasticity.planarRealVecMk 0 yR)
      (Elasticity.planarRealVecMk (p 0) yR) := by
    refine joinedIn_horizontal_segment 0 (p 0) yR fun t ht ↦ ?_
    simp only [mem_gratingUpperStrip_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    refine hM_le _ ?_
    simp only [mul_zero, zero_add]
    by_cases h0 : (0 : ℝ) ≤ p 0
    · rw [uIcc_of_le h0]; exact ⟨mul_nonneg ht.1 h0, mul_le_of_le_one_left h0 ht.2⟩
    · have hp0 : p 0 ≤ 0 := le_of_not_ge h0
      rw [uIcc_of_ge hp0]; exact ⟨by nlinarith [ht.1, ht.2, hp0], by nlinarith [ht.1, ht.2, hp0]⟩
  have hj3 : JoinedIn (gratingUpperStrip f) (Elasticity.planarRealVecMk (p 0) yR) p := by
    rw [← Elasticity.planarRealVecMk_eta p]
    refine joinedIn_vertical_segment (p 0) yR (p 1) fun t ht ↦ ?_
    simp only [mem_gratingUpperStrip_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    exact convex_gt_of_gt ht (hM_le (p 0) right_mem_uIcc) hp
  exact (hj1.trans hj2).trans (by simpa [Elasticity.planarRealVecMk_eta] using hj3)

/-- The slab `gratingSlab f H` is preconnected whenever `f` is continuous and `∀ x, f x < H`. -/
theorem isPreconnected_gratingSlab {f : ℝ → ℝ} (hf : Continuous f) {H : ℝ} (hH : ∀ x, f x < H) :
    IsPreconnected (gratingSlab f H) := by
  refine IsPathConnected.isConnected ?_ |>.isPreconnected
  refine ⟨Elasticity.planarRealVecMk 0 ((f 0 + H) / 2), by simp; constructor <;> linarith [hH 0],
    fun p hp ↦ ?_⟩
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_uIcc.exists_isMaxOn
    (⟨0, left_mem_uIcc⟩ : (uIcc (0 : ℝ) (p 0)).Nonempty) hf.continuousOn
  let yM : ℝ := (f x₀ + H) / 2
  have hf_lt_yM : ∀ x ∈ uIcc (0 : ℝ) (p 0), f x < yM := fun x hx ↦ by
    have hmax : f x ≤ f x₀ := hx₀_max hx
    dsimp only [yM]; linarith [hH x₀]
  have hyM_lt_H : yM < H := by dsimp only [yM]; linarith [hH x₀]
  let y₀ : ℝ := (f 0 + H) / 2
  have hj1 : JoinedIn (gratingSlab f H) (Elasticity.planarRealVecMk 0 y₀)
      (Elasticity.planarRealVecMk 0 yM) := by
    refine joinedIn_vertical_segment 0 y₀ yM fun t ht ↦ ?_
    simp only [mem_gratingSlab_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    have hf0 : f 0 < y₀ := by dsimp only [y₀]; linarith [hH 0]
    have hy₀H : y₀ < H := by dsimp only [y₀]; linarith [hH 0]
    exact ⟨convex_gt_of_gt ht hf0 (hf_lt_yM 0 left_mem_uIcc), convex_lt_of_lt ht hy₀H hyM_lt_H⟩
  have hj2 : JoinedIn (gratingSlab f H) (Elasticity.planarRealVecMk 0 yM)
      (Elasticity.planarRealVecMk (p 0) yM) := by
    refine joinedIn_horizontal_segment 0 (p 0) yM fun t ht ↦ ?_
    simp only [mem_gratingSlab_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    refine ⟨hf_lt_yM _ ?_, hyM_lt_H⟩
    simp only [mul_zero, zero_add]
    by_cases h0 : (0 : ℝ) ≤ p 0
    · rw [uIcc_of_le h0]; exact ⟨mul_nonneg ht.1 h0, mul_le_of_le_one_left h0 ht.2⟩
    · have hp0 : p 0 ≤ 0 := le_of_not_ge h0
      rw [uIcc_of_ge hp0]; exact ⟨by nlinarith [ht.1, ht.2, hp0], by nlinarith [ht.1, ht.2, hp0]⟩
  have hj3 : JoinedIn (gratingSlab f H) (Elasticity.planarRealVecMk (p 0) yM) p := by
    rw [← Elasticity.planarRealVecMk_eta p]
    refine joinedIn_vertical_segment (p 0) yM (p 1) fun t ht ↦ ?_
    simp only [mem_gratingSlab_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    exact ⟨convex_gt_of_gt ht (hf_lt_yM (p 0) right_mem_uIcc) hp.1,
      convex_lt_of_lt ht hyM_lt_H hp.2⟩
  exact (hj1.trans hj2).trans (by simpa [Elasticity.planarRealVecMk_eta] using hj3)

/-! ### 2. Top-Trace Integration by Parts on `gratingCell` -/

private lemma planarRealVecMk_eq_linComb_tti (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma continuous_planarSlice_horiz_tti (y : ℝ) :
    Continuous (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) := by
  have heq : (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) =
      fun x : ℝ ↦ Elasticity.planarRealVecMk 0 y + x • Elasticity.planarBasis 0 := by
    ext x i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [heq]; fun_prop

private lemma continuous_planarSlice_vert_tti (x : ℝ) :
    Continuous (fun y : ℝ ↦ Elasticity.planarRealVecMk x y) := by
  simp_rw [planarRealVecMk_eq_linComb_tti]; fun_prop

private lemma continuous_planarRealVecMk_prod_tti :
    Continuous (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) := by
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma hasDerivAt_horiz_slice_tti {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {x y : ℝ} (hxU : Elasticity.planarRealVecMk x y ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    HasDerivAt (fun s : ℝ ↦ φ (Elasticity.planarRealVecMk s y))
      (Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk x y)) x := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk s y)
      (Elasticity.planarBasis 0) x := by
    simp_rw [planarRealVecMk_eq_linComb_tti]
    simpa using ((hasDerivAt_id x).smul_const (Elasticity.planarBasis 0)).add_const
      (y • Elasticity.planarBasis 1)
  have hd := (hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  exact hd.hasFDerivAt.comp_hasDerivAt x hcurve

private lemma hasDerivAt_vert_slice_tti {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {x y : ℝ} (hyU : Elasticity.planarRealVecMk x y ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    HasDerivAt (fun s : ℝ ↦ φ (Elasticity.planarRealVecMk x s))
      (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y)) y := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk x s)
      (Elasticity.planarBasis 1) y := by
    simp_rw [planarRealVecMk_eq_linComb_tti]
    simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
      (x • Elasticity.planarBasis 0)
  have hd := (hφ.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero
  exact hd.hasFDerivAt.comp_hasDerivAt y hcurve

private lemma contDiffOn_planarPartial_tti {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {k : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ (k + 1 : ℕ) φ U)
    (j : Fin 2) :
    ContDiffOn ℝ (k : ℕ) (Elasticity.planarPartial j φ) U := by
  intro p hp
  have hfd := (hφ.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := (k : ℕ∞ω)) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.contDiffAt.comp p
    hfd).contDiffWithinAt

private lemma contDiff_planarPartial_tti {k : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ (k + 1 : ℕ) φ) (j : Fin 2) :
    ContDiff ℝ (k : ℕ) (Elasticity.planarPartial j φ) :=
  contDiffOn_univ.mp (contDiffOn_planarPartial_tti isOpen_univ hφ.contDiffOn j)

private lemma sliceFourierCoeff_eq_smoothTopCoeff_tti (Λ α y : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    sliceFourierCoeff Λ α y φ n = smoothTopCoeff Λ α y φ n := by
  rw [sliceFourierCoeff_apply, smoothTopCoeff_apply]

private lemma smoothTopCoeff_eq_fourierCoeffOn_tti {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    smoothTopCoeff Λ α y φ n =
      AddCircle.fourierCoeffOn hΛ
        (fun x ↦ φ (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) n := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, one_div, smoothTopCoeff_apply]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, AddCircle.fourier_coe_apply]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (x : ℂ) / (Λ : ℂ)) *
      (φ (Elasticity.planarRealVecMk x y) * Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) =
      φ (Elasticity.planarRealVecMk x y) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (x : ℂ) / (Λ : ℂ)) *
          Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) := by ring
  rw [hexp, ← Complex.exp_add]
  congr 2
  rw [quasiFreq_apply]; push_cast
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  field_simp [hΛc]; ring

private lemma norm_exp_neg_I_real_mul_tti (a x : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (a : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

private lemma tsum_smoothTopCoeff_mul_star_tti {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : Continuous (fun x : ℝ ↦ φ (Elasticity.planarRealVecMk x y)))
    (hψ : Continuous (fun x : ℝ ↦ ψ (Elasticity.planarRealVecMk x y))) :
    (Λ : ℂ) * (∑' n : ℤ, smoothTopCoeff Λ α y φ n * star (smoothTopCoeff Λ α y ψ n)) =
      ∫ x in (0 : ℝ)..Λ,
        φ (Elasticity.planarRealVecMk x y) * star (ψ (Elasticity.planarRealVecMk x y)) := by
  have hsum_sq : ∀ {η : EuclideanSpace ℝ (Fin 2) → ℂ},
      Continuous (fun x : ℝ ↦ η (Elasticity.planarRealVecMk x y)) →
      HasSum (fun n : ℤ ↦ ‖smoothTopCoeff Λ α y η n‖ ^ 2)
        (Λ⁻¹ * ∫ x in (0 : ℝ)..Λ, ‖η (Elasticity.planarRealVecMk x y)‖ ^ 2) := by
    intro η hη
    have hmem : MemLp (fun x ↦ η (Elasticity.planarRealVecMk x y) *
        Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) 2 (volume.restrict (Ioc 0 Λ)) := by
      have hc : Continuous (fun x ↦ η (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) := hη.mul (by fun_prop)
      exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
        ((hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have h := AddCircle.hasSum_sq_fourierCoeffOn hΛ hmem
    simp_rw [← smoothTopCoeff_eq_fourierCoeffOn_tti hΛ α y η, sub_zero, smul_eq_mul] at h
    simpa only [norm_mul, norm_exp_neg_I_real_mul_tti, mul_one] using h
  have hlin (a b : ℂ) (n : ℤ) :
      smoothTopCoeff Λ α y (fun p ↦ a * φ p + b * ψ p) n =
        a * smoothTopCoeff Λ α y φ n + b * smoothTopCoeff Λ α y ψ n := by
    let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))
    have hE : Continuous E := by fun_prop
    have hi1 : IntervalIntegrable (fun x ↦ a * (φ (Elasticity.planarRealVecMk x y) * E x))
        volume 0 Λ := ((hφ.mul hE).const_mul a).intervalIntegrable 0 Λ
    have hi2 : IntervalIntegrable (fun x ↦ b * (ψ (Elasticity.planarRealVecMk x y) * E x))
        volume 0 Λ := ((hψ.mul hE).const_mul b).intervalIntegrable 0 Λ
    simp only [smoothTopCoeff_apply]
    have hc : (fun x ↦ (a * φ (Elasticity.planarRealVecMk x y) +
        b * ψ (Elasticity.planarRealVecMk x y)) * E x) =
        fun x ↦ a * (φ (Elasticity.planarRealVecMk x y) * E x) +
          b * (ψ (Elasticity.planarRealVecMk x y) * E x) := by ext x; ring
    rw [hc, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]; ring
  let φs : ℝ → ℂ := fun x ↦ φ (Elasticity.planarRealVecMk x y)
  let ψs : ℝ → ℂ := fun x ↦ ψ (Elasticity.planarRealVecMk x y)
  let pol : ℂ → ℂ → ℂ := fun z w ↦
    (((‖(1 : ℂ) * z + (1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ) -
      ((‖(1 : ℂ) * z + (-1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ)) +
      Complex.I * (((‖(1 : ℂ) * z + Complex.I * w‖ ^ 2 : ℝ) : ℂ) -
        ((‖(1 : ℂ) * z + (-Complex.I) * w‖ ^ 2 : ℝ) : ℂ))
  have hpol (z w : ℂ) : pol z w = 4 * (z * star w) := by
    have hns : ∀ q : ℂ, ((‖q‖ ^ 2 : ℝ) : ℂ) = q * star q := fun q ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    dsimp only [pol]; simp only [hns]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hs (a b : ℂ) : HasSum
      (fun n : ℤ ↦ ((‖a * smoothTopCoeff Λ α y φ n + b * smoothTopCoeff Λ α y ψ n‖ ^ 2 : ℝ) : ℂ))
      ((Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ, ((‖a * φs x + b * ψs x‖ ^ 2 : ℝ) : ℂ)) := by
    have h0 := Complex.ofRealCLM.hasSum (hsum_sq
      (η := fun p ↦ a * φ p + b * ψ p) ((continuous_const.mul hφ).add (continuous_const.mul hψ)))
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      ← intervalIntegral.integral_ofReal, hlin a b] using h0
  have hint (a b : ℂ) : IntervalIntegrable
      (fun x ↦ ((‖a * φs x + b * ψs x‖ ^ 2 : ℝ) : ℂ)) volume 0 Λ :=
    (Complex.continuous_ofReal.comp
      (((continuous_const.mul hφ).add
        (continuous_const.mul hψ)).norm.pow 2)).intervalIntegrable 0 Λ
  have hcomb : HasSum (fun n : ℤ ↦ pol (smoothTopCoeff Λ α y φ n) (smoothTopCoeff Λ α y ψ n))
      ((Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ, pol (φs x) (ψs x)) := by
    have h0 := ((hs 1 1).sub (hs 1 (-1))).add (((hs 1 Complex.I).sub (hs 1 (-Complex.I))).mul_left
      Complex.I)
    rw [← mul_sub, ← mul_sub, mul_left_comm Complex.I (Λ : ℂ)⁻¹, ← intervalIntegral.integral_sub
      (hint 1 1) (hint 1 (-1)), ← intervalIntegral.integral_sub (hint 1 Complex.I)
      (hint 1 (-Complex.I)), ← intervalIntegral.integral_const_mul Complex.I, ← mul_add,
      ← intervalIntegral.integral_add ((hint 1 1).sub (hint 1 (-1)))
        (((hint 1 Complex.I).sub (hint 1 (-Complex.I))).const_mul Complex.I)] at h0
    exact h0
  simp_rw [hpol, intervalIntegral.integral_const_mul] at hcomb
  have hdiv := hcomb.mul_left (4 : ℂ)⁻¹
  simp only [inv_mul_cancel_left₀ (by norm_num : (4 : ℂ) ≠ 0)] at hdiv
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  rw [hdiv.tsum_eq]; dsimp only [φs, ψs]; field_simp [hΛc]

private lemma exists_sliceFourierCoeff_partial_one_sob {f : ℝ → ℝ} {Λ α h : ℝ} (hΛ : 0 < Λ)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hψ : IsGratingSmoothCore f Λ α ψ) :
    ∃ ρ : TauCeti.CircleSobolev (-1 / 2) ℂ,
      ∀ n : ℤ, ρ.coeff n = sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n := by
  obtain ⟨hψ_sm, -, -, -⟩ := isGratingSmoothCore_iff.mp hψ
  have hψ1 : ContDiff ℝ 1 ψ := hψ_sm.of_le (by simp)
  have hψy_cont :
      Continuous (fun x : ℝ ↦ Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x h)) :=
    ((contDiffOn_planarPartial_tti isOpen_univ (k := 0) hψ1.contDiffOn 1).continuousOn
      ).comp_continuous (continuous_planarSlice_horiz_tti h) (fun _ ↦ mem_univ _)
  have hsum : HasSum (fun n : ℤ ↦ ‖sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n‖ ^ 2)
      (Λ⁻¹ * ∫ x in (0 : ℝ)..Λ,
        ‖Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x h)‖ ^ 2) := by
    have hmem : MemLp (fun x ↦ Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x h) *
        Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) 2 (volume.restrict (Ioc 0 Λ)) := by
      have hc := hψy_cont.mul (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ)))
      exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
        ((hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hs := AddCircle.hasSum_sq_fourierCoeffOn hΛ hmem
    have hcoeff : ∀ n : ℤ,
        sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n =
          AddCircle.fourierCoeffOn hΛ (fun x ↦ Elasticity.planarPartial 1 ψ
              (Elasticity.planarRealVecMk x h) *
            Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) n := by
      intro n; rw [sliceFourierCoeff_eq_smoothTopCoeff_tti]
      exact smoothTopCoeff_eq_fourierCoeffOn_tti hΛ α h (Elasticity.planarPartial 1 ψ) n
    simp_rw [← hcoeff, sub_zero, smul_eq_mul] at hs
    simpa only [norm_mul, norm_exp_neg_I_real_mul_tti, mul_one] using hs
  refine ⟨⟨fun n ↦ sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n, ?_⟩, fun _ ↦ rfl⟩
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum.summable
  have hw : TauCeti.CircleSobolev.weight (-1 / 2) n ≤ 1 := by
    simpa [TauCeti.CircleSobolev.weight_zero_left] using
      TauCeti.CircleSobolev.weight_le_weight (by norm_num : (-1 / 2 : ℝ) ≤ 0) n
  calc (TauCeti.CircleSobolev.weight (-1 / 2) n *
        ‖sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n‖) ^ 2
      ≤ (1 * ‖sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n‖) ^ 2 := by
        gcongr; exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)
    _ = ‖sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n‖ ^ 2 := by ring

private lemma inner_planarVecMk_re_im_tti (vr vi ur ui : EuclideanSpace ℝ (Fin 2)) :
    (⟪Elasticity.planarVecMk ((vr 0 : ℂ) + Complex.I * (vi 0 : ℂ))
        ((vr 1 : ℂ) + Complex.I * (vi 1 : ℂ)),
      Elasticity.planarVecMk ((ur 0 : ℂ) + Complex.I * (ui 0 : ℂ))
        ((ur 1 : ℂ) + Complex.I * (ui 1 : ℂ))⟫_ℂ).re = ⟪vr, ur⟫_ℝ + ⟪vi, ui⟫_ℝ ∧
    (⟪Elasticity.planarVecMk ((vr 0 : ℂ) + Complex.I * (vi 0 : ℂ))
        ((vr 1 : ℂ) + Complex.I * (vi 1 : ℂ)),
      Elasticity.planarVecMk ((ur 0 : ℂ) + Complex.I * (ui 0 : ℂ))
        ((ur 1 : ℂ) + Complex.I * (ui 1 : ℂ))⟫_ℂ).im = ⟪vr, ui⟫_ℝ - ⟪vi, ur⟫_ℝ := by
  have hir (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [Elasticity.inner_planarVecMk, hir, hir, hir, hir]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma integrable_inner_weakPlanarGrad_tti {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (v u : MagneticSchrodinger.ComplexW12 volume Ω) :
    Integrable (fun p ↦ ⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ) (volume.restrict Ω) := by
  have hre_im (p : EuclideanSpace ℝ (Fin 2)) :
      (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ).re =
        ⟪MagneticSchrodinger.ComplexW12.reGrad v p,
          MagneticSchrodinger.ComplexW12.reGrad u p⟫_ℝ +
        ⟪MagneticSchrodinger.ComplexW12.imGrad v p,
          MagneticSchrodinger.ComplexW12.imGrad u p⟫_ℝ ∧
      (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ).im =
        ⟪MagneticSchrodinger.ComplexW12.reGrad v p,
          MagneticSchrodinger.ComplexW12.imGrad u p⟫_ℝ -
        ⟪MagneticSchrodinger.ComplexW12.imGrad v p,
          MagneticSchrodinger.ComplexW12.reGrad u p⟫_ℝ := by
    rw [weakPlanarGrad_def, weakPlanarGrad_def]
    exact inner_planarVecMk_re_im_tti _ _ _ _
  have h1 := (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.reGrad v)
    (MagneticSchrodinger.ComplexW12.reGrad u)).add
    (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.imGrad v)
      (MagneticSchrodinger.ComplexW12.imGrad u))
  have h2 := (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.reGrad v)
    (MagneticSchrodinger.ComplexW12.imGrad u)).sub
    (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.imGrad v)
      (MagneticSchrodinger.ComplexW12.reGrad u))
  refine ((Complex.ofRealCLM.integrable_comp h1).add
    ((Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I)).congr
    (Eventually.of_forall fun p ↦ ?_)
  exact Complex.ext
    (by simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, (hre_im p).1]; ring)
    (by simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, (hre_im p).2]; ring)

/-- **First-order Green identity for `C¹` `α`-quasi-periodic fields on `Ω_h`** tested against a
smooth quasi-periodic core function `ψ ∈ IsGratingSmoothCore f Λ α`. -/
theorem topTraceIBP_of_contDiffQuasiPeriodicCell {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hΛ : 0 < Λ) {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 1 u U)
    (hu_qp : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h →
      u (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u p)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hψ : IsGratingSmoothCore f Λ α ψ) :
    ∫ p in gratingCell f Λ h,
      (MagneticSchrodinger.ComplexW12.toLp
          (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hu) p *
          star (Elasticity.planarScalarLaplacian ψ p) +
        ⟪Elasticity.planarGrad ψ p,
          weakPlanarGrad (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hu) p⟫_ℂ) =
      (Λ : ℂ) * ∑' n : ℤ,
        (smoothTopTrace hΛ α h hU (fun x ↦ hhU _ (by simp)) hu
          (by intro x; simpa using hu_qp (Elasticity.planarRealVecMk x h) (by simp))).coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n) := by
  obtain ⟨hψ_sm, hψ_qp, δ, hδ, hψ_zero⟩ := isGratingSmoothCore_iff.mp hψ
  have hψ2 : ContDiff ℝ 2 ψ := hψ_sm.of_le (by simp)
  have hst_c1 (j : Fin 2) : ContDiff ℝ 1 (fun p ↦ star (Elasticity.planarPartial j ψ p)) :=
    Complex.conjCLE.contDiff.comp (contDiff_planarPartial_tti (k := 1) hψ2 j)
  let F₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ u p * star (Elasticity.planarPartial 0 ψ p)
  let F₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ u p * star (Elasticity.planarPartial 1 ψ p)
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ U := hu.mul (hst_c1 0).contDiffOn
  have hF₁_c1 : ContDiffOn ℝ 1 F₁ U := hu.mul (hst_c1 1).contDiffOn
  have hdiv_cont (j : Fin 2) {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiffOn ℝ 1 F U) :
      ContinuousOn (Elasticity.planarPartial j F) U :=
    (contDiffOn_planarPartial_tti hU (k := 0) hF j).continuousOn
  have hint_cell (j : Fin 2) {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiffOn ℝ 1 F U) :
      IntegrableOn (Elasticity.planarPartial j F) (gratingCell f Λ h) volume :=
    ((hdiv_cont j hF).mono (closure_gratingCell_subset Λ h hhU)).integrableOn_compact
      (isBounded_gratingCell hf Λ h).isCompact_closure |>.mono_set subset_closure
  have hint0 := hint_cell 0 hF₀_c1
  have hint1 := hint_cell 1 hF₁_c1
  have hlhs_eq :
      ∫ p in gratingCell f Λ h,
        (MagneticSchrodinger.ComplexW12.toLp
            (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hu) p *
            star (Elasticity.planarScalarLaplacian ψ p) +
          ⟪Elasticity.planarGrad ψ p,
            weakPlanarGrad (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hu) p⟫_ℂ) =
      ∫ p in gratingCell f Λ h,
        (Elasticity.planarPartial 0 F₀ p + Elasticity.planarPartial 1 F₁ p) := by
    rw [← coe_gratingCellOpens hf Λ h]
    refine integral_congr_ae ?_
    filter_upwards [toLp_ofContDiffQuasiPeriodicCell_ae hf Λ h α hU hhU hu,
      weakPlanarGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h α hU hhU hu,
      ae_restrict_mem (gratingCellOpens hf Λ h).isOpen.measurableSet] with p hu_v hu_g hp
    rw [hu_v, hu_g]
    have hp_cell : p ∈ gratingCell f Λ h := (mem_gratingCellOpens_iff hf Λ h).mp hp
    have hpU : p ∈ U := hhU p (mem_gratingCell_iff.mp hp_cell).2.2.2.le
    have hu_d : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero
    have h0 := Elasticity.planarPartial_mul 0 hu_d ((hst_c1 0).differentiable one_ne_zero p)
    have h1 := Elasticity.planarPartial_mul 1 hu_d ((hst_c1 1).differentiable one_ne_zero p)
    dsimp only [F₀, F₁]
    rw [h0, h1, Elasticity.planarPartial_star, Elasticity.planarPartial_star,
      Elasticity.planarScalarLaplacian_def, Elasticity.planarGrad_def, Elasticity.planarGrad_def,
      Elasticity.inner_planarVecMk]
    simp only [star_add]; ring
  have hW_open : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 1 < f (q 0) + δ} :=
    isOpen_lt (continuous_coord_tti 1) ((hf.comp (continuous_coord_tti 0)).add continuous_const)
  have hψ_bot_partial (j : Fin 2) : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 < f (p 0) + δ →
      Elasticity.planarPartial j ψ p = 0 := fun p hp ↦ by
    have hev : ψ =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hW_open.mem_nhds hp) fun r hr ↦
      hψ_zero r (le_of_lt hr)
    rw [Elasticity.planarPartial_congr_nhds j hev, Elasticity.planarPartial_zero]
  have hint1_eq : ∫ p in gratingCell f Λ h, Elasticity.planarPartial 1 F₁ p =
      ∫ x in (0 : ℝ)..Λ, u (Elasticity.planarRealVecMk x h) *
        star (Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x h)) := by
    rw [setIntegral_gratingCell_eq_iterated hf Λ h hint1, intervalIntegral.integral_of_le hΛ.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hfh x).le]
    have hsub_x : MapsTo (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) (Icc (f x) h) U :=
      fun s hs ↦ hhU _ hs.2
    have hderiv : ∀ y ∈ uIcc (f x) h, HasDerivAt (fun s ↦ F₁ (Elasticity.planarRealVecMk x s))
        (Elasticity.planarPartial 1 F₁ (Elasticity.planarRealVecMk x y)) y := fun y hy ↦ by
      rw [uIcc_of_le (hfh x).le] at hy
      exact hasDerivAt_vert_slice_tti hU (hsub_x hy) hF₁_c1
    have hint_y : IntervalIntegrable
        (fun y ↦ Elasticity.planarPartial 1 F₁ (Elasticity.planarRealVecMk x y)) volume (f x) h :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hfh x).le).mpr
        (((hdiv_cont 1 hF₁_c1).comp (continuous_planarSlice_vert_tti x).continuousOn
          hsub_x).integrableOn_Icc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_y]
    have hbot : Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x (f x)) = 0 :=
      hψ_bot_partial 1 _ (by simp [hδ])
    simp [F₁, hbot]
  have hint0_zero : ∫ p in gratingCell f Λ h, Elasticity.planarPartial 0 F₀ p = 0 := by
    obtain ⟨Mf, hMf⟩ :=
      (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn hf.continuousOn
    set M_bot : ℝ := -(max Mf 0 + 1)
    have hM_lt : ∀ x ∈ Ioo 0 Λ, M_bot < f x := fun x hx ↦ by
      have hb : |f x| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf x ⟨hx.1.le, hx.2.le⟩
      dsimp [M_bot]; linarith [neg_le_of_abs_le hb, le_max_left Mf 0]
    have hF₀_zero_W : ∀ q : EuclideanSpace ℝ (Fin 2), q 1 < f (q 0) + δ →
        Elasticity.planarPartial 0 F₀ q = 0 := fun q hq ↦ by
      have hev : F₀ =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem (hW_open.mem_nhds hq) fun r hr ↦ by
        simp [F₀, hψ_bot_partial 0 r hr]
      rw [Elasticity.planarPartial_congr_nhds 0 hev, Elasticity.planarPartial_zero]
    rw [setIntegral_gratingCell_eq_iterated hf Λ h hint0]
    have hext : ∀ x ∈ Ioo 0 Λ,
        (∫ y in Ioo (f x) h, Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) =
          ∫ y in Ioo M_bot h, Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) :=
      fun x hx ↦ by
        have hind : ∫ y in Ioo M_bot h, Elasticity.planarPartial 0 F₀
              (Elasticity.planarRealVecMk x y) = ∫ y in Ioo M_bot h, (Ioo (f x) h).indicator
              (fun t ↦ Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x t)) y :=
          setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
            by_cases hmem : y ∈ Ioo (f x) h
            · rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hmem,
                hF₀_zero_W _ (by have := le_of_not_gt fun g ↦ hmem ⟨g, hy.2⟩; simp; linarith)]
        rw [hind, setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right (Ioo_subset_Ioo_left (hM_lt x hx).le)]
    rw [setIntegral_congr_fun measurableSet_Ioo hext]
    have hrect_cont : ContinuousOn
        (fun z : ℝ × ℝ ↦ Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk z.1 z.2))
        (Icc 0 Λ ×ˢ Icc M_bot h) :=
      (hdiv_cont 0 hF₀_c1).comp continuous_planarRealVecMk_prod_tti.continuousOn
        (fun z hz ↦ hhU _ hz.2.2)
    have hswap : (∫ x in Ioo 0 Λ, ∫ y in Ioo M_bot h,
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) =
        ∫ y in Ioo M_bot h, ∫ x in Ioo 0 Λ,
          Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) := by
      refine integral_integral_swap ?_; rw [Measure.prod_restrict]
      exact (hrect_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [hswap]; refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le]
    have hyU' : ∀ s : ℝ, Elasticity.planarRealVecMk s y ∈ U := fun s ↦ hhU _ hy.2.le
    have hderiv : ∀ x ∈ uIcc 0 Λ, HasDerivAt (fun s ↦ F₀ (Elasticity.planarRealVecMk s y))
        (Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) x :=
      fun x _ ↦ hasDerivAt_horiz_slice_tti hU (hyU' x) hF₀_c1
    have hcont_x : Continuous (fun s ↦
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk s y)) :=
      (hdiv_cont 0 hF₀_c1).comp_continuous (continuous_planarSlice_horiz_tti y) hyU'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_x.intervalIntegrable 0 Λ)]
    have hψ_x0 : Elasticity.planarPartial 0 ψ (Elasticity.planarRealVecMk Λ y) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
          Elasticity.planarPartial 0 ψ (Elasticity.planarRealVecMk 0 y) := by
      let a : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk Λ 0
      have hshift : (fun q : EuclideanSpace ℝ (Fin 2) ↦ ψ (q + a)) =
          fun q ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * ψ q := by
        ext q
        have hqa : q + a = Elasticity.planarRealVecMk (q 0 + Λ) (q 1) := by
          ext i; fin_cases i <;> simp [a]
        rw [hqa, hψ_qp q]
      have h1 : fderiv ℝ (fun q ↦ ψ (q + a)) (Elasticity.planarRealVecMk 0 y) =
          fderiv ℝ ψ (Elasticity.planarRealVecMk 0 y + a) := fderiv_comp_add_right a
      have h2 : Elasticity.planarPartial 0 (fun q ↦ ψ (q + a)) (Elasticity.planarRealVecMk 0 y) =
          Elasticity.planarPartial 0 ψ (Elasticity.planarRealVecMk 0 y + a) := by
        rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, h1]
      have hpa : Elasticity.planarRealVecMk 0 y + a = Elasticity.planarRealVecMk Λ y := by
        ext i; fin_cases i <;> simp [a]
      rw [← hpa, ← h2, hshift, Elasticity.planarPartial_const_mul]
    have hu_qp0 : u (Elasticity.planarRealVecMk Λ y) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u (Elasticity.planarRealVecMk 0 y) := by
      simpa using hu_qp (Elasticity.planarRealVecMk 0 y) hy.2.le
    have hunit : Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]
    dsimp only [F₀]; rw [hu_qp0, hψ_x0, star_mul']
    linear_combination (u (Elasticity.planarRealVecMk 0 y) *
      star (Elasticity.planarPartial 0 ψ (Elasticity.planarRealVecMk 0 y))) * hunit
  rw [hlhs_eq, integral_add hint0 hint1, hint0_zero, zero_add, hint1_eq]
  have hu_cont_h : Continuous (fun x : ℝ ↦ u (Elasticity.planarRealVecMk x h)) :=
    hu.continuousOn.comp_continuous (continuous_planarSlice_horiz_tti h) (fun x ↦ hhU _ (by simp))
  have hψy_cont_h :
      Continuous (fun x : ℝ ↦ Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x h)) :=
    ((contDiffOn_planarPartial_tti isOpen_univ (k := 0)
      (hψ_sm.of_le (by simp)).contDiffOn 1).continuousOn).comp_continuous
      (continuous_planarSlice_horiz_tti h) (fun _ ↦ mem_univ _)
  rw [← tsum_smoothTopCoeff_mul_star_tti hΛ α h hu_cont_h hψy_cont_h]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [coeff_smoothTopTrace, sliceFourierCoeff_eq_smoothTopCoeff_tti]

private lemma topTraceIBP_of_smoothCore {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ) {η ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hη : IsGratingSmoothCore f Λ α η) (hψ : IsGratingSmoothCore f Λ α ψ) :
    ∫ p in gratingCell f Λ h,
      (MagneticSchrodinger.ComplexW12.toLp (ofSmoothCoreGrating hf Λ h α hη).val p *
          star (Elasticity.planarScalarLaplacian ψ p) +
        ⟪Elasticity.planarGrad ψ p,
          weakPlanarGrad (ofSmoothCoreGrating hf Λ h α hη).val p⟫_ℂ) =
      (Λ : ℂ) * ∑' n : ℤ,
        (gratingTopTrace hf hΛ h α (ofSmoothCoreGrating hf Λ h α hη)).coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n) := by
  obtain ⟨hη_sm, hη_qp, -, -⟩ := isGratingSmoothCore_iff.mp hη
  have hη1 : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
  have hcell : (ofSmoothCoreGrating hf Λ h α hη).val =
      ofContDiffQuasiPeriodicCell hf Λ h α isOpen_univ (fun _ _ ↦ mem_univ _) hη1.contDiffOn := by
    rw [coe_ofSmoothCoreGrating]
    apply MagneticSchrodinger.ComplexW12.toLp_injective; apply Lp.ext
    filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h hη1,
      toLp_ofContDiffQuasiPeriodicCell_ae hf Λ h α isOpen_univ (fun _ _ ↦ mem_univ _)
        hη1.contDiffOn] with p h1 h2
    rw [h1, h2]
  have htr : gratingTopTrace hf hΛ h α (ofSmoothCoreGrating hf Λ h α hη) =
      smoothTopTrace hΛ α h isOpen_univ (fun _ ↦ mem_univ _) hη1.contDiffOn
        (by intro x; simpa using hη_qp (Elasticity.planarRealVecMk x h)) :=
    gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hη
  rw [hcell, htr]
  exact topTraceIBP_of_contDiffQuasiPeriodicCell hf hΛ hfh α isOpen_univ (fun _ _ ↦ mem_univ _)
    hη1.contDiffOn (fun p _ ↦ hη_qp p) hψ

/-- **First-order Green identity for `QuasiPeriodicGratingH1` on `Ω_h`** tested against a
smooth quasi-periodic core function `ψ ∈ IsGratingSmoothCore f Λ α`. -/
theorem topTraceIBP_of_quasiPeriodicGratingH1 {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hΛ : 0 < Λ) {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hψ : IsGratingSmoothCore f Λ α ψ) :
    ∫ p in gratingCell f Λ h,
      (MagneticSchrodinger.ComplexW12.toLp u.val p *
          star (Elasticity.planarScalarLaplacian ψ p) +
        ⟪Elasticity.planarGrad ψ p, weakPlanarGrad u.val p⟫_ℂ) =
      (Λ : ℂ) * ∑' n : ℤ,
        (gratingTopTrace hf hΛ h α u).coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n) := by
  obtain ⟨hψ_sm, -, -, -⟩ := isGratingSmoothCore_iff.mp hψ
  have hψ1 : ContDiff ℝ 1 ψ := hψ_sm.of_le (by simp)
  have hψ3 : ContDiff ℝ 3 ψ := hψ_sm.of_le (by simp)
  have hΔ_c1 : ContDiff ℝ 1 (Elasticity.planarScalarLaplacian ψ) := by
    have h0 := contDiff_planarPartial_tti (k := 1) (contDiff_planarPartial_tti (k := 2) hψ3 0) 0
    have h1 := contDiff_planarPartial_tti (k := 1) (contDiff_planarPartial_tti (k := 2) hψ3 1) 1
    have hΔ_eq : Elasticity.planarScalarLaplacian ψ =
        fun x ↦ Elasticity.planarPartial 0 (Elasticity.planarPartial 0 ψ) x +
          Elasticity.planarPartial 1 (Elasticity.planarPartial 1 ψ) x :=
      funext fun x ↦ Elasticity.planarScalarLaplacian_def ψ x
    rw [hΔ_eq]; exact h0.add h1
  let w_Δ := ofContDiffGratingCell hf Λ h hΔ_c1
  let w_ψ := ofContDiffGratingCell hf Λ h hψ1
  obtain ⟨ρ_ψ, hρ_ψ⟩ := exists_sliceFourierCoeff_partial_one_sob (h := h) hΛ hψ
  let L_lhs : QuasiPeriodicGratingH1 hf Λ h α → ℂ := fun v ↦
    ⟪MagneticSchrodinger.ComplexW12.toLp w_Δ, gratingValL hf Λ h α v⟫_ℂ +
      star (gratingCellHelmholtzForm hf Λ h 0 w_ψ v.val)
  let L_rhs : QuasiPeriodicGratingH1 hf Λ h α → ℂ := fun v ↦
    star (gratingBoundaryRhs hf hΛ h α ρ_ψ v)
  have hL_lhs_eq : ∀ v : QuasiPeriodicGratingH1 hf Λ h α,
      L_lhs v = ∫ p in gratingCell f Λ h,
        (MagneticSchrodinger.ComplexW12.toLp v.val p *
            star (Elasticity.planarScalarLaplacian ψ p) +
          ⟪Elasticity.planarGrad ψ p, weakPlanarGrad v.val p⟫_ℂ) := by
    intro v
    have h_lap : ⟪MagneticSchrodinger.ComplexW12.toLp w_Δ, gratingValL hf Λ h α v⟫_ℂ =
        ∫ p in gratingCell f Λ h, MagneticSchrodinger.ComplexW12.toLp v.val p *
          star (Elasticity.planarScalarLaplacian ψ p) := by
      rw [L2.inner_def, ← coe_gratingCellOpens hf Λ h, gratingValL_apply]
      refine integral_congr_ae ?_
      filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h hΔ_c1] with p hp
      rw [hp, RCLike.inner_apply, Complex.star_def, mul_comm]
    have h_grad : star (gratingCellHelmholtzForm hf Λ h 0 w_ψ v.val) =
        ∫ p in gratingCell f Λ h, ⟪Elasticity.planarGrad ψ p, weakPlanarGrad v.val p⟫_ℂ := by
      rw [gratingCellHelmholtzForm_apply, show ((0 : ℝ) : ℂ) ^ 2 = 0 by norm_num]
      simp only [zero_mul, sub_zero]
      rw [Complex.star_def, ← integral_conj, ← coe_gratingCellOpens hf Λ h]
      refine integral_congr_ae ?_
      filter_upwards [weakPlanarGrad_ofContDiffGratingCell_ae hf Λ h hψ1] with p hp
      rw [inner_conj_symm, hp]
    have hi1 : Integrable (fun p ↦ MagneticSchrodinger.ComplexW12.toLp v.val p *
        star (Elasticity.planarScalarLaplacian ψ p))
        (volume.restrict (gratingCellOpens hf Λ h)) := by
      have hi := L2.integrable_inner (𝕜 := ℂ) (MagneticSchrodinger.ComplexW12.toLp w_Δ)
        (gratingValL hf Λ h α v)
      refine hi.congr ?_
      filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h hΔ_c1] with p hp
      rw [gratingValL_apply, RCLike.inner_apply, Complex.star_def, hp, mul_comm]
    have hi2 : Integrable (fun p ↦ ⟪Elasticity.planarGrad ψ p, weakPlanarGrad v.val p⟫_ℂ)
        (volume.restrict (gratingCellOpens hf Λ h)) := by
      have hi := Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_inner_weakPlanarGrad_tti v.val w_ψ)
      refine hi.congr ?_
      filter_upwards [weakPlanarGrad_ofContDiffGratingCell_ae hf Λ h hψ1] with p hp
      dsimp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [Complex.conjCLE_apply, inner_conj_symm, hp]
    dsimp only [L_lhs]
    rw [h_lap, h_grad, ← coe_gratingCellOpens hf Λ h, ← integral_add hi1 hi2]
  have hL_rhs_eq : ∀ v : QuasiPeriodicGratingH1 hf Λ h α,
      L_rhs v = (Λ : ℂ) * ∑' n : ℤ,
        (gratingTopTrace hf hΛ h α v).coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n) := by
    intro v
    dsimp only [L_rhs]
    simp only [gratingBoundaryRhs_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine congrArg ((Λ : ℂ) * ·) ?_
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [map_mul, starRingEnd_self_apply, mul_comm, hρ_ψ n]
  rw [← hL_lhs_eq u, ← hL_rhs_eq u]
  have hcont_lhs : Continuous L_lhs :=
    (continuous_inner.comp (continuous_const.prodMk (gratingValL hf Λ h α).continuous)).add
      (continuous_star.comp ((gratingCellHelmholtzForm hf Λ h 0 w_ψ).continuous.comp
        continuous_subtypeVal))
  have hcont_rhs : Continuous L_rhs :=
    continuous_star.comp (gratingBoundaryRhs hf hΛ h α ρ_ψ).continuous
  exact QuasiPeriodicGratingH1.forall_of_smoothCore hf Λ h α
    (isClosed_eq hcont_lhs hcont_rhs) (fun η hη ↦ by
      rw [hL_lhs_eq, hL_rhs_eq]; exact topTraceIBP_of_smoothCore hf hΛ hfh α hη hψ) u

end PeriodicGrating

end
