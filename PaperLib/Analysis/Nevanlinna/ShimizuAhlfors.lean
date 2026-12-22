module

public import PaperLib.Analysis.PDE.Green.FluxDivergence
public import PaperLib.Analysis.Nevanlinna.ProjectiveCurve
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Shimizu–Ahlfors Characteristic, Fubini–Study Area Form, and Green–Jensen Representation

This module develops the geometric Shimizu–Ahlfors spherical area and characteristic functions for
entire holomorphic curves $f : \mathbb{C} \to \mathbb{CP}^n$ on
`TauCeti.ComplexProjectiveSpace n`, proves the potential Laplacian identity relating the pullback
Fubini–Study area form to $\Delta \log \|g\|^2$, and deduces Green's radial derivative identity
and the circle-average representation via `PaperLib.Green.green_ac_flux_global`.

## Main declarations

- `ValueDistribution.fubiniStudyPullbackForm`, `ValueDistribution.fubiniStudyPullbackForm_def`,
  `ValueDistribution.pullbackAreaDensity`, `ValueDistribution.pullbackAreaDensity_def`:
  pullback of the Fubini–Study area form (`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`)
  and its pullback density on $\mathbb{C}$.
- `ValueDistribution.pullbackAreaDensity_affineChart_eq`,
  `ValueDistribution.pullbackAreaDensity_nonneg`,
  `ValueDistribution.pullbackAreaDensity_le_of_deriv_le`,
  `ValueDistribution.continuous_pullbackAreaDensity`: pointwise affine-chart formula,
  nonnegativity, derivative bound, and continuity.
- `ValueDistribution.shimizuAhlforsArea`, `ValueDistribution.shimizuAhlforsArea_def`,
  `ValueDistribution.shimizuAhlforsChar`, `ValueDistribution.shimizuAhlforsChar_def`,
  `ValueDistribution.shimizuAhlforsArea_nonneg`, `ValueDistribution.shimizuAhlforsArea_mono`,
  `ValueDistribution.shimizuAhlforsArea_le_of_norm_deriv_le`,
  `ValueDistribution.shimizuAhlforsChar_nonneg`, `ValueDistribution.shimizuAhlforsChar_monoOn`,
  `ValueDistribution.shimizuAhlforsChar_le_of_norm_deriv_le`: spherical area $A(t, f)$,
  Shimizu–Ahlfors characteristic $T(r, f)$, monotonicity, and growth estimates.
- `ValueDistribution.pullbackAreaDensity_eq_planarDiv`,
  `ValueDistribution.shimizuAhlforsArea_eq_mul_deriv_circleAverage`,
  `ValueDistribution.shimizuAhlforsChar_eq_circleAverage_sub`: potential Laplacian identity,
  Green's radial derivative formula, and circle-average representation.
- `ValueDistribution.shimizuAhlforsArea_const`, `ValueDistribution.shimizuAhlforsChar_const`:
  constant-curve vanishing benchmarks.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Zhangchi Chen, Dinh Tuan Huynh, Song-Yan Xie, *Universal Entire Curves in Projective Spaces
  with Slow Growth*, arXiv:2304.04929 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Interval TauCeti.ComplexManifold

namespace ValueDistribution

/-! ### 1. Pullback Fubini–Study Area Form and Density -/

section AreaForm

/-- Pullback of the Fubini–Study area two-form along an entire curve `f : ℂ → ℂℙⁿ`. -/
def fubiniStudyPullbackForm {n : ℕ} (f : EntireCurve n) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, ℂ) ℂ :=
  TauCeti.SmoothForm.mpullback f f.contMDiff_real
    (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n)

/-- Unfolding identity for `fubiniStudyPullbackForm`. -/
theorem fubiniStudyPullbackForm_def {n : ℕ} (f : EntireCurve n) :
    fubiniStudyPullbackForm f =
      TauCeti.SmoothForm.mpullback f f.contMDiff_real
        (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n) := by
  rfl

/-- Pointwise pullback area density `(f^* ω_FS)_z(1, i)` on `ℂ` for an entire curve `f`. -/
def pullbackAreaDensity {n : ℕ} (f : EntireCurve n) (z : ℂ) : ℝ :=
  (fubiniStudyPullbackForm f).eval₂ z ((NormedSpace.fromTangentSpace z).symm 1)
    ((NormedSpace.fromTangentSpace z).symm Complex.I)

/-- Unfolding identity for `pullbackAreaDensity`. -/
theorem pullbackAreaDensity_def {n : ℕ} (f : EntireCurve n) (z : ℂ) :
    pullbackAreaDensity f z =
      (fubiniStudyPullbackForm f).eval₂ z ((NormedSpace.fromTangentSpace z).symm 1)
        ((NormedSpace.fromTangentSpace z).symm Complex.I) := by
  rfl

end AreaForm

/-! ### 2. Pointwise Affine Chart Formula, Nonnegativity, and Derivative Bound -/

section PointwiseDensity

private def fsR2 {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  1 + ∑ j : Fin d, ‖z j‖ ^ 2

private lemma fsR2_def {d : ℕ} (z : Fin d → ℂ) :
    fsR2 z = 1 + ∑ j : Fin d, ‖z j‖ ^ 2 := rfl

private lemma one_le_fsR2 {d : ℕ} (z : Fin d → ℂ) : 1 ≤ fsR2 z := by
  rw [fsR2_def]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖z j‖]

private lemma fsR2_pos {d : ℕ} (z : Fin d → ℂ) : 0 < fsR2 z :=
  lt_of_lt_of_le zero_lt_one (one_le_fsR2 z)

private lemma fsR2_ne_zero {d : ℕ} (z : Fin d → ℂ) : fsR2 z ≠ 0 := (fsR2_pos z).ne'

private def fsHinner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ j : Fin d, u j * conj (v j)

private lemma fsHinner_def {d : ℕ} (u v : Fin d → ℂ) :
    fsHinner u v = ∑ j : Fin d, u j * conj (v j) := rfl

private lemma differentiableAt_affineChart_comp {n : ℕ} (f : EntireCurve n)
    (k : Fin (n + 1)) {z : ℂ} (hz : f z ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) :
    DifferentiableAt ℂ (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w)) z := by
  have hf_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) f z := f.mdifferentiable z
  have hc_mdiff :
      MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace.affineChart k) (f z) :=
    ((TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ∞).mdifferentiableOn
      (by simp) (f z) hz).mdifferentiableAt
      ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hz)
  exact mdifferentiableAt_iff_differentiableAt.mp (hc_mdiff.comp z hf_mdiff)

/-- Pointwise Fubini–Study pullback density formula in the `k`-th standard affine chart. -/
theorem pullbackAreaDensity_affineChart_eq {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    {z : ℂ} (hz : f z ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) :
    pullbackAreaDensity f z =
      Real.pi⁻¹ *
        ((∑ j : Fin n,
          ‖deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z‖ ^ 2) /
            (1 + ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.affineChart k (f z) j‖ ^ 2) -
          ‖∑ j : Fin n,
            deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z *
              conj (TauCeti.ComplexProjectiveSpace.affineChart k (f z) j)‖ ^ 2 /
            (1 + ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.affineChart k (f z) j‖ ^ 2) ^ 2) := by
  let h : ℂ → Fin n → ℂ := fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w)
  let w₀ : Fin n → ℂ := h z
  let u : Fin n → ℂ := fun j ↦ deriv (fun w ↦ h w j) z
  have hh_diff : DifferentiableAt ℂ h z := differentiableAt_affineChart_comp f k hz
  have hh_deriv : HasDerivAt h u z :=
    hasDerivAt_pi.mpr fun j ↦ (differentiableAt_pi.mp hh_diff j).hasDerivAt
  have hh_fderiv :
      fderiv ℝ h z = ((ContinuousLinearMap.toSpanSingleton ℂ u).restrictScalars ℝ) :=
    (hh_deriv.hasFDerivAt.restrictScalars ℝ).fderiv
  have hh_real : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ h z := by
    have hh_c : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ h z := by
      have hf_c : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ f z := f.contMDiff z
      have hc_c :
          ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
            (TauCeti.ComplexProjectiveSpace.affineChart k) (f z) :=
        (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ∞).contMDiffAt
          ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hz)
      exact hc_c.comp z hf_c
    rw [contMDiffAt_iff] at hh_c ⊢
    exact ⟨hh_c.1, hh_c.2.restrict_scalars ℝ⟩
  have hU_nhds :
      f ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen k ∈ 𝓝 z :=
    ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).preimage f.continuous).mem_nhds hz
  have heq_chart : ∀ {p : TauCeti.ComplexProjectiveSpace n},
      p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k →
        p = TauCeti.ComplexProjectiveSpace.affineParam k
          (TauCeti.ComplexProjectiveSpace.affineChart k p) := fun {p} hp ↦ by
    rw [← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply]
    exact ((TauCeti.ComplexProjectiveSpace.affineChart k).left_inv
      (by simpa [TauCeti.ComplexProjectiveSpace.affineChart_source] using hp)).symm
  have hev : f =ᶠ[𝓝 z] (TauCeti.ComplexProjectiveSpace.affineParam k ∘ h) := by
    filter_upwards [hU_nhds] with w hw
    exact heq_chart hw
  have hmd_eq :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f z =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace.affineParam k ∘ h) z :=
    hev.mfderiv_eq
  have hmd_comp :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace.affineParam k ∘ h) z =
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace.affineParam k) w₀).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z) :=
    mfderiv_comp z
      ((TauCeti.ComplexProjectiveSpace.contMDiff_affineParam_real k ∞).mdifferentiable
        (by simp) w₀)
      (hh_real.mdifferentiableAt (by simp))
  have hbase : f z = TauCeti.ComplexProjectiveSpace.affineParam k w₀ := heq_chart hz
  have he₁ :
      NormedSpace.fromTangentSpace w₀
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z ((NormedSpace.fromTangentSpace z).symm 1)) =
        u := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ h z ((NormedSpace.fromTangentSpace z).symm 1) = u
    rw [NormedSpace.fromTangentSpace_symm_apply, hh_fderiv]
    simp
  have he₂ :
      NormedSpace.fromTangentSpace w₀
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z
            ((NormedSpace.fromTangentSpace z).symm Complex.I)) =
        Complex.I • u := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ h z ((NormedSpace.fromTangentSpace z).symm Complex.I) = Complex.I • u
    rw [NormedSpace.fromTangentSpace_symm_apply, hh_fderiv]
    simp
  have hpull :
      pullbackAreaDensity f z =
        (TauCeti.SmoothForm.mpullback (TauCeti.ComplexProjectiveSpace.affineParam k)
          (TauCeti.ComplexProjectiveSpace.contMDiff_affineParam_real k ∞)
          (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n)).eval₂ w₀
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z ((NormedSpace.fromTangentSpace z).symm 1))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z
              ((NormedSpace.fromTangentSpace z).symm Complex.I)) := by
    rw [pullbackAreaDensity_def, fubiniStudyPullbackForm_def,
      TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothForm.eval₂_mpullback]
    have hpt :
        ∀ {p q : TauCeti.ComplexProjectiveSpace n} (_hp : p = q)
          (L₁ : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p)
          (L₂ : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) q),
          (∀ v, (L₁ v : Fin n → ℂ) = (L₂ v : Fin n → ℂ)) →
          (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n).eval₂ p
              (L₁ ((NormedSpace.fromTangentSpace z).symm 1))
              (L₁ ((NormedSpace.fromTangentSpace z).symm Complex.I)) =
            (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n).eval₂ q
              (L₂ ((NormedSpace.fromTangentSpace z).symm 1))
              (L₂ ((NormedSpace.fromTangentSpace z).symm Complex.I)) := by
      rintro p _ rfl L₁ L₂ hL
      obtain rfl : L₁ = L₂ := ContinuousLinearMap.ext hL
      rfl
    refine hpt hbase
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f z)
      ((mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace.affineParam k) w₀).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z))
      (fun v ↦ DFunLike.congr_fun (hmd_eq.trans hmd_comp) v)
  rw [hpull, TauCeti.ComplexProjectiveSpace.eval₂_mpullback_affineParam_fubiniStudyForm]
  change (TauCeti.fubiniStudyHermitian ℂ
    (TauCeti.ComplexProjectiveSpace.affineVector k w₀)
    (TauCeti.ComplexProjectiveSpace.insertZeroL k
      (NormedSpace.fromTangentSpace w₀
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z ((NormedSpace.fromTangentSpace z).symm 1))))
    (TauCeti.ComplexProjectiveSpace.insertZeroL k
      (NormedSpace.fromTangentSpace w₀
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) h z
          ((NormedSpace.fromTangentSpace z).symm Complex.I))))).im = _
  rw [he₁, he₂, TauCeti.ComplexProjectiveSpace.fubiniStudyHermitian_affineVector_insertZeroL]
  have hsum1 : ∑ l : Fin n, conj (u l) * (Complex.I • u) l =
      Complex.I * ((∑ l : Fin n, ‖u l‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    ring
  have hsum2 : (∑ l : Fin n, conj (u l) * w₀ l) * ∑ l : Fin n, conj (w₀ l) * (Complex.I • u) l =
      Complex.I * ((‖fsHinner u w₀‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : ∑ l : Fin n, conj (u l) * w₀ l = conj (fsHinner u w₀) := by
      simp [fsHinner_def, map_sum, map_mul]
    have hlin : ∑ l : Fin n, conj (w₀ l) * (Complex.I • u) l =
        Complex.I * fsHinner u w₀ := by
      simp only [Pi.smul_apply, smul_eq_mul, fsHinner_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hconj, hlin, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    ring
  rw [hsum1, hsum2]
  have hr2 : 1 + ∑ l : Fin n, ‖w₀ l‖ ^ 2 = fsR2 w₀ := (fsR2_def w₀).symm
  rw [hr2]
  have hdiv :
      (((fsR2 w₀ : ℝ) : ℂ) * (Complex.I * ((∑ l : Fin n, ‖u l‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * ((‖fsHinner u w₀‖ ^ 2 : ℝ) : ℂ)) /
        ((Real.pi * (fsR2 w₀) ^ 2 : ℝ) : ℂ) =
      Complex.I *
        ((((fsR2 w₀ * ∑ l : Fin n, ‖u l‖ ^ 2 - ‖fsHinner u w₀‖ ^ 2) /
          (Real.pi * (fsR2 w₀) ^ 2) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hdiv, Complex.I_mul_im, Complex.ofReal_re]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr2_ne : fsR2 w₀ ≠ 0 := fsR2_ne_zero w₀
  change (fsR2 w₀ * ∑ l : Fin n, ‖u l‖ ^ 2 - ‖fsHinner u w₀‖ ^ 2) /
      (Real.pi * (fsR2 w₀) ^ 2) =
    Real.pi⁻¹ * ((∑ j : Fin n, ‖u j‖ ^ 2) / fsR2 w₀ -
      ‖fsHinner u w₀‖ ^ 2 / (fsR2 w₀) ^ 2)
  field_simp [hpi, hr2_ne]

/-- The pullback Fubini–Study area density is nonnegative everywhere on `ℂ`. -/
theorem pullbackAreaDensity_nonneg {n : ℕ} (f : EntireCurve n) (z : ℂ) :
    0 ≤ pullbackAreaDensity f z := by
  obtain ⟨k, hk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (f z)
  rw [pullbackAreaDensity_affineChart_eq f k hk]
  set w₀ : Fin n → ℂ := fun j ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f z) j
  set u : Fin n → ℂ :=
    fun j ↦ deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z
  have hr_pos : 0 < fsR2 w₀ := fsR2_pos w₀
  have hcs :
      ‖fsHinner u w₀‖ ^ 2 ≤ (∑ j : Fin n, ‖u j‖ ^ 2) * (∑ j : Fin n, ‖w₀ j‖ ^ 2) := by
    calc
      ‖fsHinner u w₀‖ ^ 2
          = ‖∑ j : Fin n, u j * conj (w₀ j)‖ ^ 2 := by rw [fsHinner_def]
      _ ≤ (∑ j : Fin n, ‖u j * conj (w₀ j)‖) ^ 2 := by
            have hnn : 0 ≤ ∑ j : Fin n, ‖u j * conj (w₀ j)‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            exact sq_le_sq' (by linarith [norm_nonneg (∑ j : Fin n, u j * conj (w₀ j))])
              (norm_sum_le _ _)
      _ = (∑ j : Fin n, ‖u j‖ * ‖w₀ j‖) ^ 2 := by simp
      _ ≤ (∑ j : Fin n, ‖u j‖ ^ 2) * (∑ j : Fin n, ‖w₀ j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖w₀ j‖)
  have hnum :
      ‖fsHinner u w₀‖ ^ 2 ≤ (∑ j : Fin n, ‖u j‖ ^ 2) * fsR2 w₀ := by
    have hsum_nn : 0 ≤ ∑ j : Fin n, ‖u j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [fsR2_def]
    nlinarith
  have hdiff :
      0 ≤ (∑ j : Fin n, ‖u j‖ ^ 2) / fsR2 w₀ -
        ‖fsHinner u w₀‖ ^ 2 / (fsR2 w₀) ^ 2 := by
    have hrew :
        (∑ j : Fin n, ‖u j‖ ^ 2) / fsR2 w₀ -
            ‖fsHinner u w₀‖ ^ 2 / (fsR2 w₀) ^ 2 =
          ((∑ j : Fin n, ‖u j‖ ^ 2) * fsR2 w₀ - ‖fsHinner u w₀‖ ^ 2) /
            (fsR2 w₀) ^ 2 := by
      field_simp [hr_pos.ne']
    rw [hrew]
    exact div_nonneg (sub_nonneg.mpr hnum) (sq_nonneg _)
  exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hdiff

/-- Pointwise derivative upper bound for the Fubini–Study pullback density in an affine chart. -/
theorem pullbackAreaDensity_le_of_deriv_le {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    {z : ℂ} (hz : f z ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ j : Fin n,
      ‖deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z‖ ≤ M) :
    pullbackAreaDensity f z ≤ Real.pi⁻¹ * (n : ℝ) * M ^ 2 := by
  rw [pullbackAreaDensity_affineChart_eq f k hz]
  set w₀ : Fin n → ℂ := TauCeti.ComplexProjectiveSpace.affineChart k (f z)
  set u : Fin n → ℂ :=
    fun j ↦ deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z
  have hr1 : 1 ≤ fsR2 w₀ := one_le_fsR2 w₀
  have hsum_u : ∑ j : Fin n, ‖u j‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    calc
      ∑ j : Fin n, ‖u j‖ ^ 2 ≤ ∑ _j : Fin n, M ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ sq_le_sq' (by linarith [norm_nonneg (u j), hM]) (hderiv j)
      _ = (n : ℝ) * M ^ 2 := by simp
  have hdiv :
      (∑ j : Fin n, ‖u j‖ ^ 2) / fsR2 w₀ ≤ (n : ℝ) * M ^ 2 :=
    (div_le_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hr1).trans hsum_u
  have hsub :
      (∑ j : Fin n, ‖u j‖ ^ 2) / fsR2 w₀ -
          ‖fsHinner u w₀‖ ^ 2 / (fsR2 w₀) ^ 2 ≤
        (n : ℝ) * M ^ 2 :=
    (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans hdiv
  calc
    Real.pi⁻¹ *
        ((∑ j : Fin n, ‖u j‖ ^ 2) / fsR2 w₀ -
          ‖fsHinner u w₀‖ ^ 2 / (fsR2 w₀) ^ 2)
        ≤ Real.pi⁻¹ * ((n : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * (n : ℝ) * M ^ 2 := by ring

/-- Continuity of the pullback Fubini–Study area density on `ℂ`. -/
theorem continuous_pullbackAreaDensity {n : ℕ} (f : EntireCurve n) :
    Continuous (pullbackAreaDensity f) := by
  let φ : ℂ → (ℂ [⋀^Fin 2]→L[ℝ] ℝ) := (fubiniStudyPullbackForm f).val
  have hsm : ContDiff ℝ ∞ φ :=
    TauCeti.isSmoothForm_modelSpace_iff.mp (fubiniStudyPullbackForm f).isSmoothForm
  have hcont : Continuous fun z : ℂ ↦ φ z ![(1 : ℂ), Complex.I] :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![(1 : ℂ), Complex.I]).continuous.comp hsm.continuous
  refine hcont.congr fun z ↦ ?_
  rw [pullbackAreaDensity_def, TauCeti.SmoothBundleForm.eval₂_apply]
  congr 1

end PointwiseDensity

/-! ### 3. Shimizu–Ahlfors Area and Characteristic -/

section AreaAndChar

/-- Shimizu–Ahlfors spherical area `A(t, f) = ∫_{B(0, t)} f^*((2π)⁻¹ ω_FS)`. -/
def shimizuAhlforsArea {n : ℕ} (f : EntireCurve n) (t : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) t, pullbackAreaDensity f z

/-- Unfolding identity for `shimizuAhlforsArea`. -/
theorem shimizuAhlforsArea_def {n : ℕ} (f : EntireCurve n) (t : ℝ) :
    shimizuAhlforsArea f t = ∫ z in Metric.ball (0 : ℂ) t, pullbackAreaDensity f z := by
  rfl

/-- Shimizu–Ahlfors characteristic `T(r, f) = ∫₁ʳ A(t, f) / t dt`. -/
def shimizuAhlforsChar {n : ℕ} (f : EntireCurve n) (r : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..r, shimizuAhlforsArea f t / t

/-- Unfolding identity for `shimizuAhlforsChar`. -/
theorem shimizuAhlforsChar_def {n : ℕ} (f : EntireCurve n) (r : ℝ) :
    shimizuAhlforsChar f r = ∫ t in (1 : ℝ)..r, shimizuAhlforsArea f t / t := by
  rfl

private lemma integrableOn_pullbackAreaDensity {n : ℕ} (f : EntireCurve n) (t : ℝ) :
    MeasureTheory.IntegrableOn (pullbackAreaDensity f) (Metric.ball (0 : ℂ) t) :=
  ((continuous_pullbackAreaDensity f).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) t)).mono_set Metric.ball_subset_closedBall

/-- Nonnegativity of `shimizuAhlforsArea f t` for all `t : ℝ`. -/
theorem shimizuAhlforsArea_nonneg {n : ℕ} (f : EntireCurve n) (t : ℝ) :
    0 ≤ shimizuAhlforsArea f t :=
  MeasureTheory.setIntegral_nonneg measurableSet_ball fun z _ ↦ pullbackAreaDensity_nonneg f z

/-- Monotonicity of `shimizuAhlforsArea f` in the radius `t`. -/
theorem shimizuAhlforsArea_mono {n : ℕ} (f : EntireCurve n) :
    Monotone (shimizuAhlforsArea f) := by
  intro t₁ t₂ ht
  exact MeasureTheory.setIntegral_mono_set (integrableOn_pullbackAreaDensity f t₂)
    (Filter.Eventually.of_forall fun z ↦ pullbackAreaDensity_nonneg f z)
    (Filter.Eventually.of_forall fun z hz ↦ Metric.ball_subset_ball ht hz)

/-- Quadratic spherical area bound from a uniform affine-chart derivative bound on `ball 0 t`. -/
theorem shimizuAhlforsArea_le_of_norm_deriv_le {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hopen : ∀ z ∈ Metric.ball (0 : ℂ) t, f z ∈ TauCeti.ComplexProjectiveSpace.affineOpen k)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) t, ∀ j : Fin n,
      ‖deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z‖ ≤ M) :
    shimizuAhlforsArea f t ≤ (n : ℝ) * M ^ 2 * t ^ 2 := by
  have hint_const :
      MeasureTheory.IntegrableOn (fun _ : ℂ ↦ Real.pi⁻¹ * (n : ℝ) * M ^ 2)
        (Metric.ball (0 : ℂ) t) :=
    MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)
  have hmono :
      shimizuAhlforsArea f t ≤
        ∫ _z in Metric.ball (0 : ℂ) t, Real.pi⁻¹ * (n : ℝ) * M ^ 2 :=
    MeasureTheory.setIntegral_mono_on (integrableOn_pullbackAreaDensity f t) hint_const
      measurableSet_ball fun z hz ↦
        pullbackAreaDensity_le_of_deriv_le f k (hopen z hz) hM (hderiv z hz)
  refine hmono.trans_eq ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
    Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht,
    ENNReal.coe_toReal]
  simp only [show (NNReal.pi : ℝ) = Real.pi by rfl]
  field_simp [Real.pi_ne_zero]

private lemma intervalIntegrable_shimizuAhlforsArea_div {n : ℕ} (f : EntireCurve n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ shimizuAhlforsArea f t / t) MeasureTheory.volume a b := by
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc a b) := fun x hx ↦
    (continuousAt_inv₀ (by rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne')
      ).continuousWithinAt
  simpa [div_eq_mul_inv] using
    ((shimizuAhlforsArea_mono f).monotoneOn (uIcc a b)).intervalIntegrable.mul_continuousOn hinv

/-- Nonnegativity of `shimizuAhlforsChar f r` for `1 ≤ r`. -/
theorem shimizuAhlforsChar_nonneg {n : ℕ} (f : EntireCurve n) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ shimizuAhlforsChar f r :=
  intervalIntegral.integral_nonneg hr fun t ht ↦
    div_nonneg (shimizuAhlforsArea_nonneg f t) (by linarith [ht.1])

/-- Monotonicity of `shimizuAhlforsChar f` on `[1, ∞)`. -/
theorem shimizuAhlforsChar_monoOn {n : ℕ} (f : EntireCurve n) :
    MonotoneOn (shimizuAhlforsChar f) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ h12
  rw [shimizuAhlforsChar_def, shimizuAhlforsChar_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shimizuAhlforsArea_div f zero_lt_one hr₁)
      (intervalIntegrable_shimizuAhlforsArea_div f (zero_lt_one.trans_le hr₁) h12)]
  have htail : 0 ≤ ∫ t in r₁..r₂, shimizuAhlforsArea f t / t :=
    intervalIntegral.integral_nonneg h12 fun t ht ↦
      div_nonneg (shimizuAhlforsArea_nonneg f t) (by linarith [mem_Ici.mp hr₁, ht.1])
  linarith

/-- Logarithmic growth bound for `shimizuAhlforsChar f r` from a uniform affine-chart derivative
bound on `ball 0 r₀`. -/
theorem shimizuAhlforsChar_le_of_norm_deriv_le {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    {r r₀ M : ℝ} (hr : 1 ≤ r) (hrr₀ : r ≤ r₀) (hM : 0 ≤ M)
    (hopen : ∀ z ∈ Metric.ball (0 : ℂ) r₀, f z ∈ TauCeti.ComplexProjectiveSpace.affineOpen k)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ∀ j : Fin n,
      ‖deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z‖ ≤ M) :
    shimizuAhlforsChar f r ≤ (n : ℝ) * M ^ 2 * r₀ ^ 2 * Real.log r := by
  have hr₀_nn : 0 ≤ r₀ := by linarith
  have hA_r₀ : shimizuAhlforsArea f r₀ ≤ (n : ℝ) * M ^ 2 * r₀ ^ 2 :=
    shimizuAhlforsArea_le_of_norm_deriv_le f k hr₀_nn hM hopen hderiv
  let C : ℝ := (n : ℝ) * M ^ 2 * r₀ ^ 2
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc 1 r) := fun x hx ↦
    (continuousAt_inv₀ (by rw [uIcc_of_le hr] at hx; linarith [hx.1])).continuousWithinAt
  have hC_int : IntervalIntegrable (fun t : ℝ ↦ C / t) MeasureTheory.volume 1 r := by
    simpa [div_eq_mul_inv] using hinv.intervalIntegrable.const_mul C
  have hmono :
      ∫ t in (1 : ℝ)..r, shimizuAhlforsArea f t / t ≤ ∫ t in (1 : ℝ)..r, C / t := by
    refine intervalIntegral.integral_mono_on hr
      (intervalIntegrable_shimizuAhlforsArea_div f zero_lt_one hr) hC_int fun t ht ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have ht_le : t ≤ r₀ := ht.2.trans hrr₀
    exact div_le_div_of_nonneg_right
      ((shimizuAhlforsArea_mono f ht_le).trans hA_r₀) ht_pos.le
  refine hmono.trans_eq ?_
  rw [show (fun t : ℝ ↦ C / t) = fun t : ℝ ↦ C * t⁻¹ from funext fun t ↦ div_eq_mul_inv C t,
    intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hr),
    div_one]

end AreaAndChar

/-! ### 4. Potential Laplacian Identity, Green's Formula, and Constant Curves -/

section PotentialAndGreen

private lemma sum_norm_sq_pos {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w : ℂ) : 0 < ∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2 := by
  obtain ⟨j, hj⟩ := rep.coprime w
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖rep.coords i w‖) (Finset.mem_univ j))

private lemma contDiff_differentiable_complex {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    ContDiff ℝ ∞ g :=
  ((hg.differentiableOn.analyticOnNhd isOpen_univ).contDiff).restrict_scalars ℝ

private lemma contDiff_potential {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f) :
    ContDiff ℝ ∞ (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)) := by
  have hS : ContDiff ℝ ∞ (fun w : ℂ ↦ ∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2) := by
    refine ContDiff.sum fun j _ ↦ ?_
    have hgj := contDiff_differentiable_complex (rep.differentiable j)
    have hre := Complex.reCLM.contDiff.comp hgj
    have him := Complex.imCLM.contDiff.comp hgj
    have heq :
        (fun w : ℂ ↦ ‖rep.coords j w‖ ^ 2) =
          fun w ↦ (rep.coords j w).re * (rep.coords j w).re +
            (rep.coords j w).im * (rep.coords j w).im := by
      funext w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  exact contDiff_const.mul (hS.log fun w ↦ (sum_norm_sq_pos rep w).ne')

private def potentialGradComplex {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w : ℂ) : ℂ :=
  ∑ j : Fin (n + 1), deriv (rep.coords j) w * conj (rep.coords j w)

private def potentialGradVec {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w : ℂ) : ℂ :=
  ((∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)⁻¹ : ℝ) • conj (potentialGradComplex rep w)

private lemma contDiff_potentialGradVec {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) :
    ContDiff ℝ ∞ (potentialGradVec rep) := by
  have hS : ContDiff ℝ ∞ (fun w : ℂ ↦ ∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2) := by
    refine ContDiff.sum fun j _ ↦ ?_
    have hgj := contDiff_differentiable_complex (rep.differentiable j)
    have hre := Complex.reCLM.contDiff.comp hgj
    have him := Complex.imCLM.contDiff.comp hgj
    have heq :
        (fun w : ℂ ↦ ‖rep.coords j w‖ ^ 2) =
          fun w ↦ (rep.coords j w).re * (rep.coords j w).re +
            (rep.coords j w).im * (rep.coords j w).im := by
      funext w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  have hG : ContDiff ℝ ∞ (fun w ↦ conj (potentialGradComplex rep w)) := by
    refine Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ ↦ ?_)
    have hg := contDiff_differentiable_complex (rep.differentiable j)
    have hg' := contDiff_differentiable_complex (rep.differentiable j).deriv
    exact hg'.mul (Complex.conjCLE.contDiff.comp hg)
  exact (hS.inv fun w ↦ (sum_norm_sq_pos rep w).ne').smul hG

private lemma hasFDerivAt_sum_norm_sq {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w : ℂ) :
    HasFDerivAt (fun u : ℂ ↦ ∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)
      (2 • ∑ j : Fin (n + 1),
        ((innerSL ℝ (rep.coords j w)).comp
          (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (rep.coords j) w)).restrictScalars
            ℝ)))) w := by
  rw [Finset.smul_sum]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hnorm : HasFDerivAt (fun x : ℂ ↦ ‖x‖ ^ 2) (2 • innerSL ℝ (rep.coords j w))
      (rep.coords j w) :=
    (hasStrictFDerivAt_norm_sq (rep.coords j w)).hasFDerivAt
  have hgj :
      HasFDerivAt (rep.coords j)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (rep.coords j) w)).restrictScalars ℝ)
        w :=
    (rep.differentiable j w).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hc := hnorm.comp w hgj
  rw [ContinuousLinearMap.smul_comp] at hc
  convert hc
  rfl

private lemma inner_complex_eq_re_mul_conj (x y : ℂ) :
    inner ℝ x y = (y * conj x).re := by
  rw [Complex.inner]

private lemma fderiv_potential_apply {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w h : ℂ) :
    fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w h =
      (h * potentialGradComplex rep w).re / (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2) := by
  let S : ℂ → ℝ := fun u ↦ ∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2
  have hS_pos : 0 < S w := sum_norm_sq_pos rep w
  have hS_fd := hasFDerivAt_sum_norm_sq rep w
  have hlog :
      HasFDerivAt (fun u ↦ (2 : ℝ)⁻¹ * Real.log (S u))
        ((2 : ℝ)⁻¹ • ((S w)⁻¹ • (2 • ∑ j : Fin (n + 1),
          ((innerSL ℝ (rep.coords j w)).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (rep.coords j) w)).restrictScalars
              ℝ))))) w :=
    (hS_fd.log hS_pos.ne').const_mul (2 : ℝ)⁻¹
  rw [hlog.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul]
  have hsum_re :
      ∑ j : Fin (n + 1),
          inner ℝ (rep.coords j w) (h * deriv (rep.coords j) w) =
        (h * potentialGradComplex rep w).re := by
    simp only [inner_complex_eq_re_mul_conj, potentialGradComplex, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  rw [nsmul_eq_mul, Nat.cast_ofNat, hsum_re]
  ring

private lemma fderiv_potential_one {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w : ℂ) :
    fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w 1 =
      (potentialGradVec rep w).re := by
  rw [fderiv_potential_apply, one_mul, potentialGradVec, Complex.smul_re, smul_eq_mul,
    Complex.conj_re, mul_comm]
  rfl

private lemma fderiv_potential_I {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (w : ℂ) :
    fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w
        Complex.I =
      (potentialGradVec rep w).im := by
  rw [fderiv_potential_apply, potentialGradVec, Complex.smul_im, smul_eq_mul, Complex.conj_im,
    Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma planarDiv_potential_eq {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f)
    (z : ℂ) :
    PaperLib.Green.planarDiv
        (fun w ↦
          fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w 1)
        (fun w ↦
          fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w
            Complex.I)
        z =
      2 *
        ((∑ j : Fin (n + 1), ‖deriv (rep.coords j) z‖ ^ 2) /
            (∑ j : Fin (n + 1), ‖rep.coords j z‖ ^ 2) -
          ‖potentialGradComplex rep z‖ ^ 2 /
            (∑ j : Fin (n + 1), ‖rep.coords j z‖ ^ 2) ^ 2) := by
  have heq₁ :
      (fun w ↦
        fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w 1) =
        fun w ↦ (potentialGradVec rep w).re :=
    funext (fderiv_potential_one rep)
  have heq₂ :
      (fun w ↦
        fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2)) w
          Complex.I) =
        fun w ↦ (potentialGradVec rep w).im :=
    funext (fderiv_potential_I rep)
  rw [heq₁, heq₂]
  have hF_diff : DifferentiableAt ℝ (potentialGradVec rep) z :=
    (contDiff_potentialGradVec rep).differentiable (by simp) z
  rw [PaperLib.Green.planarDiv_re_im_eq_trace hF_diff, LinearMap.trace_complex_apply]
  let S : ℂ → ℝ := fun u ↦ ∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2
  have hS_pos : 0 < S z := sum_norm_sq_pos rep z
  have hS_fd : HasFDerivAt S _ z := hasFDerivAt_sum_norm_sq rep z
  have hS_inv :
      HasFDerivAt (fun u ↦ (S u)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(S z ^ 2)⁻¹)).comp
          (2 • ∑ j : Fin (n + 1),
            ((innerSL ℝ (rep.coords j z)).comp
              ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (rep.coords j) z)).restrictScalars
                ℝ)))) z :=
    (hasFDerivAt_inv hS_pos.ne').comp z hS_fd
  have hconjG :
      HasFDerivAt (fun u ↦ conj (potentialGradComplex rep u))
        (∑ j : Fin (n + 1),
          (((rep.coords j z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
            (Complex.conjCLE.toContinuousLinearMap.comp
              ((ContinuousLinearMap.toSpanSingleton ℂ
                (deriv (deriv (rep.coords j)) z)).restrictScalars ℝ)) +
            ((conj (deriv (rep.coords j) z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars
              ℝ).comp
              ((ContinuousLinearMap.toSpanSingleton ℂ
                (deriv (rep.coords j) z)).restrictScalars ℝ))) z := by
    have hrewrite :
        (fun u ↦ conj (potentialGradComplex rep u)) =
          fun u ↦ ∑ j : Fin (n + 1), conj (deriv (rep.coords j) u) * rep.coords j u := by
      funext u
      simp only [potentialGradComplex, map_sum, map_mul, Complex.conj_conj, mul_comm]
    rw [hrewrite]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hg :
        HasFDerivAt (rep.coords j)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (rep.coords j) z)).restrictScalars ℝ)
          z :=
      (rep.differentiable j z).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hg' :
        HasFDerivAt (fun u ↦ conj (deriv (rep.coords j) u))
          (Complex.conjCLE.toContinuousLinearMap.comp
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (deriv (deriv (rep.coords j)) z)).restrictScalars ℝ)) z :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
        (((rep.differentiable j).deriv z).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    convert hg'.mul hg using 1
    ext h
    simp [ContinuousLinearEquiv.coe_coe, smul_eq_mul]
    ring
  have hF_fd : HasFDerivAt (potentialGradVec rep) _ z :=
    hS_inv.smul hconjG
  have hfderiv_eq := hF_fd.fderiv
  change (fderiv ℝ (potentialGradVec rep) z 1).re +
      (fderiv ℝ (potentialGradVec rep) z Complex.I).im = _
  rw [hfderiv_eq]
  have hinner_1 :
      (∑ j : Fin (n + 1), inner ℝ (rep.coords j z) (deriv (rep.coords j) z)) =
        (potentialGradComplex rep z).re := by
    simp only [inner_complex_eq_re_mul_conj, potentialGradComplex, Complex.re_sum]
  have hinner_I :
      (∑ j : Fin (n + 1),
          inner ℝ (rep.coords j z) (Complex.I * deriv (rep.coords j) z)) =
        -(potentialGradComplex rep z).im := by
    calc
      (∑ j : Fin (n + 1), inner ℝ (rep.coords j z) (Complex.I * deriv (rep.coords j) z))
          = (∑ j : Fin (n + 1),
              Complex.I * (deriv (rep.coords j) z * conj (rep.coords j z))).re := by
            simp [mul_assoc]
      _ = (Complex.I * potentialGradComplex rep z).re := by
            rw [← Finset.mul_sum]; rfl
      _ = -(potentialGradComplex rep z).im := by simp [Complex.mul_re]
  have hre_term :
      (∑ j : Fin (n + 1),
          (rep.coords j z * conj (deriv (deriv (rep.coords j)) z) +
            conj (deriv (rep.coords j) z) * deriv (rep.coords j) z)).re =
        (∑ j : Fin (n + 1), (rep.coords j z * conj (deriv (deriv (rep.coords j)) z)).re) +
          ∑ j : Fin (n + 1), ‖deriv (rep.coords j) z‖ ^ 2 := by
    simp only [Complex.re_sum, Complex.add_re, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, Finset.sum_add_distrib]
  have him_term :
      (∑ j : Fin (n + 1),
          (rep.coords j z * conj (Complex.I * deriv (deriv (rep.coords j)) z) +
            conj (deriv (rep.coords j) z) * (Complex.I * deriv (rep.coords j) z))).im =
        -(∑ j : Fin (n + 1), (rep.coords j z * conj (deriv (deriv (rep.coords j)) z)).re) +
          ∑ j : Fin (n + 1), ‖deriv (rep.coords j) z‖ ^ 2 := by
    simp only [Complex.im_sum, Complex.add_im]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Complex.conj_I,
        show rep.coords j z * (-Complex.I * conj (deriv (deriv (rep.coords j)) z)) =
          -(Complex.I * (rep.coords j z * conj (deriv (deriv (rep.coords j)) z))) by ring,
        Complex.neg_im, Complex.I_mul_im]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show conj (deriv (rep.coords j) z) * (Complex.I * deriv (rep.coords j) z) =
          Complex.I * (conj (deriv (rep.coords j) z) * deriv (rep.coords j) z) by ring,
        Complex.conj_mul', Complex.I_mul_im, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, one_mul,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  rw [hinner_1, hinner_I, hre_term, him_term]
  have hnorm_G :
      ‖potentialGradComplex rep z‖ ^ 2 =
        (potentialGradComplex rep z).re ^ 2 + (potentialGradComplex rep z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm_G]
  simp only [S, Complex.conj_re, Complex.conj_im]
  field_simp [hS_pos.ne']
  ring

/-- Potential Laplacian identity: `(2π)⁻¹ Δ((1/2) log ∑ |g_j|²) = pullbackAreaDensity f`. -/
theorem pullbackAreaDensity_eq_planarDiv {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (z : ℂ) :
    (2 * Real.pi)⁻¹ *
        PaperLib.Green.planarDiv
          (fun w ↦
            fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2))
              w 1)
          (fun w ↦
            fderiv ℝ (fun u ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j u‖ ^ 2))
              w Complex.I)
          z =
      pullbackAreaDensity f z := by
  rw [planarDiv_potential_eq rep z]
  obtain ⟨k, hk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (f z)
  have hgk_ne : rep.coords k z ≠ 0 := by
    rw [rep.eq_ofHomogeneous z, ofHomogeneous_mem_affineOpen_iff] at hk
    exact hk
  rw [pullbackAreaDensity_affineChart_eq f k hk]
  let g := rep.coords
  let g' := fun j ↦ deriv (rep.coords j) z
  let c : ℂ := g k z
  have hc_ne : c ≠ 0 := hgk_ne
  let α : ℂ := g' k / c
  let w₀ : Fin n → ℂ := TauCeti.ComplexProjectiveSpace.affineChart k (f z)
  let u : Fin n → ℂ :=
    fun j ↦ deriv (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) z
  have hw₀_eq : ∀ j : Fin n, w₀ j = g (k.succAbove j) z / c := fun j ↦ by
    simp only [w₀, rep.eq_ofHomogeneous z, affineChart_ofHomogeneous, g, c]
  have hu_eq : ∀ j : Fin n, g' (k.succAbove j) = c * (u j + α * w₀ j) := fun j ↦ by
    have hopen : IsOpen {w : ℂ | g k w ≠ 0} :=
      isOpen_ne.preimage (rep.differentiable k).continuous
    have hev :
        (fun w ↦ TauCeti.ComplexProjectiveSpace.affineChart k (f w) j) =ᶠ[𝓝 z]
          fun w ↦ g (k.succAbove j) w / g k w := by
      filter_upwards [hopen.mem_nhds hgk_ne] with w _
      rw [rep.eq_ofHomogeneous w, affineChart_ofHomogeneous]
    have hd_ratio :
        HasDerivAt (fun w ↦ g (k.succAbove j) w / g k w)
          ((g' (k.succAbove j) * c - g (k.succAbove j) z * g' k) / c ^ 2) z :=
      ((rep.differentiable (k.succAbove j) z).hasDerivAt).div
        ((rep.differentiable k z).hasDerivAt) hgk_ne
    have hu_val : u j = (g' (k.succAbove j) * c - g (k.succAbove j) z * g' k) / c ^ 2 := by
      simpa only [u] using (hd_ratio.congr_of_eventuallyEq hev).deriv
    rw [hu_val, hw₀_eq j]
    dsimp only [α]
    field_simp [hc_ne]
    ring
  have hg'_k : g' k = c * α := (mul_div_cancel₀ _ hc_ne).symm
  have hS_eq :
      (∑ j : Fin (n + 1), ‖g j z‖ ^ 2) = ‖c‖ ^ 2 * fsR2 w₀ := by
    rw [Fin.sum_univ_succAbove _ k, fsR2_def, mul_add, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw₀_eq j, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc_ne))]
  have hG_eq :
      potentialGradComplex rep z =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (α * (fsR2 w₀ : ℂ) + fsHinner u w₀) := by
    rw [potentialGradComplex, Fin.sum_univ_succAbove _ k]
    have hk_term : g' k * conj (g k z) = ((‖c‖ ^ 2 : ℝ) : ℂ) * α := by
      rw [hg'_k]
      have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        c * α * conj c = (c * conj c) * α := by ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * α := by rw [hcc]
    have hsucc_sum :
        ∑ j : Fin n, g' (k.succAbove j) * conj (g (k.succAbove j) z) =
          ((‖c‖ ^ 2 : ℝ) : ℂ) *
            (α * ((∑ j : Fin n, ‖w₀ j‖ ^ 2 : ℝ) : ℂ) + fsHinner u w₀) := by
      rw [fsHinner_def, Complex.ofReal_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hgj : g (k.succAbove j) z = c * w₀ j := by
        rw [hw₀_eq j]
        exact (mul_div_cancel₀ _ hc_ne).symm
      rw [hu_eq j, hgj, map_mul]
      have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hww : w₀ j * conj (w₀ j) = ((‖w₀ j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        c * (u j + α * w₀ j) * (conj c * conj (w₀ j))
            = (c * conj c) * (α * (w₀ j * conj (w₀ j)) + u j * conj (w₀ j)) := by ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (α * ((‖w₀ j‖ ^ 2 : ℝ) : ℂ)) +
              ((‖c‖ ^ 2 : ℝ) : ℂ) * (u j * conj (w₀ j)) := by rw [hcc, hww]; ring
    rw [hk_term, hsucc_sum, fsR2_def, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hG_norm_sq :
      ‖potentialGradComplex rep z‖ ^ 2 =
        ‖c‖ ^ 4 *
          (‖α‖ ^ 2 * (fsR2 w₀) ^ 2 +
            2 * fsR2 w₀ * (α * conj (fsHinner u w₀)).re +
            ‖fsHinner u w₀‖ ^ 2) := by
    rw [hG_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow,
      show (‖c‖ ^ 2) ^ 2 = ‖c‖ ^ 4 by ring]
    congr 1
    have hre_cross :
        (α * (fsR2 w₀ : ℂ) * conj (fsHinner u w₀)).re =
          fsR2 w₀ * (α * conj (fsHinner u w₀)).re := by
      rw [show α * (fsR2 w₀ : ℂ) * conj (fsHinner u w₀) =
        (fsR2 w₀ : ℂ) * (α * conj (fsHinner u w₀)) by ring,
        Complex.re_ofReal_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (fsR2_pos w₀).le, mul_pow, hre_cross]
    ring
  have hg'_norm_sq :
      (∑ j : Fin (n + 1), ‖g' j‖ ^ 2) =
        ‖c‖ ^ 2 *
          (‖α‖ ^ 2 * fsR2 w₀ + (∑ j : Fin n, ‖u j‖ ^ 2) +
            2 * (α * conj (fsHinner u w₀)).re) := by
    rw [Fin.sum_univ_succAbove _ k]
    have hsucc :
        (∑ j : Fin n, ‖g' (k.succAbove j)‖ ^ 2) =
          ‖c‖ ^ 2 *
            ((∑ j : Fin n, ‖u j‖ ^ 2) + ‖α‖ ^ 2 * (∑ j : Fin n, ‖w₀ j‖ ^ 2) +
              2 * (α * conj (fsHinner u w₀)).re) := by
      have hterm :
          ∀ j : Fin n,
            ‖g' (k.succAbove j)‖ ^ 2 =
              ‖c‖ ^ 2 *
                (‖u j‖ ^ 2 + ‖α‖ ^ 2 * ‖w₀ j‖ ^ 2 +
                  2 * (α * conj (u j * conj (w₀ j))).re) := fun j ↦ by
        rw [hu_eq j, norm_mul, mul_pow]
        congr 1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
        have hcross :
            (u j * conj (α * w₀ j)).re = (α * conj (u j * conj (w₀ j))).re := by
          rw [← Complex.conj_re (u j * conj (α * w₀ j))]
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          congr 1
          ring
        rw [hcross]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_add_distrib, fsHinner_def, map_sum, Finset.mul_sum,
        Complex.re_sum]
    rw [hg'_k, norm_mul, mul_pow, hsucc, fsR2_def]
    ring
  change (2 * Real.pi)⁻¹ * (2 * ((∑ j, ‖g' j‖ ^ 2) / (∑ j, ‖g j z‖ ^ 2) -
    ‖potentialGradComplex rep z‖ ^ 2 / (∑ j, ‖g j z‖ ^ 2) ^ 2)) = _
  rw [hg'_norm_sq, hS_eq, hG_norm_sq]
  have hc_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hgk_ne
  have hr2_ne : fsR2 w₀ ≠ 0 := (fsR2_pos w₀).ne'
  simp only [← fsR2_def, ← fsHinner_def]
  dsimp only [w₀, u] at hr2_ne ⊢
  field_simp [hc_ne, hr2_ne, Real.pi_ne_zero]
  ring

private lemma hasDerivAt_circleAverage_potential {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (t : ℝ) :
    HasDerivAt
      (fun r ↦ Real.circleAverage
        (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)) 0 r)
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          fderiv ℝ (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2))
            (circleMap 0 t θ) (circleMap 0 1 θ))
      t := by
  let u : ℂ → ℝ := fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)
  let F : ℝ → ℝ → ℝ := fun r θ ↦ u (circleMap 0 r θ)
  have hu_sm : ContDiff ℝ ∞ u := contDiff_potential rep
  have hcm : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      (Complex.contDiff_exp (𝕜 := ℝ)).comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    simpa [circleMap] using h1.mul h2
  have hF_sm : ContDiff ℝ 1 (Function.uncurry F) := (hu_sm.comp hcm).of_le (by simp)
  have hFD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (a := 0) (b := 2 * Real.pi) (x₀ := t) Filter.univ_mem hF_sm.contDiffOn
  have hchain : ∀ θ : ℝ,
      fderiv ℝ (fun r ↦ F r θ) t =
        (fderiv ℝ u (circleMap 0 t θ)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (circleMap 0 1 θ)) := fun θ ↦ by
    have hcm_r : HasFDerivAt (fun r : ℝ ↦ circleMap 0 r θ)
        (ContinuousLinearMap.toSpanSingleton ℝ (circleMap 0 1 θ)) t := by
      have hhas : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (circleMap 0 1 θ)
      have heq : (fun r : ℝ ↦ circleMap 0 r θ) = fun r : ℝ ↦ (r : ℂ) * circleMap 0 1 θ := by
        funext r
        simp [circleMap]
      rw [heq]
      exact hhas.hasFDerivAt
    exact (((hu_sm.differentiable (by simp) (circleMap 0 t θ)).hasFDerivAt).comp t hcm_r).fderiv
  have hint :
      IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ (fun r ↦ F r θ) t) MeasureTheory.volume 0
        (2 * Real.pi) := by
    simp_rw [hchain]
    have hcont_fderiv : Continuous (fun θ : ℝ ↦ fderiv ℝ u (circleMap 0 t θ)) :=
      (hu_sm.continuous_fderiv (by simp)).comp (continuous_circleMap 0 t)
    have hcont_dir :
        Continuous (fun θ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (circleMap 0 1 θ)) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.comp
        (continuous_circleMap 0 1)
    have hcont : Continuous fun θ : ℝ ↦
        (fderiv ℝ u (circleMap 0 t θ)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (circleMap 0 1 θ)) :=
      (ContinuousLinearMap.compL ℝ ℝ ℂ ℝ).continuous₂.comp₂ hcont_fderiv hcont_dir
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hderiv :
      HasDerivAt (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ u (circleMap 0 t θ) (circleMap 0 1 θ)) t := by
    have h1 := hFD.hasDerivAt
    have happ := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hint
    simp only [ContinuousLinearMap.apply_apply] at happ
    rw [← happ] at h1
    refine h1.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    rw [hchain θ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul]
  have hscaled := hderiv.const_mul (2 * Real.pi)⁻¹
  simpa only [Real.circleAverage_def, smul_eq_mul] using hscaled

/-- Green's formula relating the Shimizu–Ahlfors area `A(t, f)` to the radial derivative of the
circle average of `(1/2) log ∑ |g_j|²` for any reduced representation `g` of `f`. -/
theorem shimizuAhlforsArea_eq_mul_deriv_circleAverage {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun r ↦ Real.circleAverage
        (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)) 0 r)
      (shimizuAhlforsArea f t / t) t := by
  let u : ℂ → ℝ := fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)
  let X : ℂ → ℝ := fun w ↦ fderiv ℝ u w 1
  let Y : ℂ → ℝ := fun w ↦ fderiv ℝ u w Complex.I
  have hX : ContDiff ℝ 1 X := by
    have hX_eq : X = fun w ↦ (potentialGradVec rep w).re := funext (fderiv_potential_one rep)
    rw [hX_eq]
    exact (Complex.reCLM.contDiff.comp (contDiff_potentialGradVec rep)).of_le (by simp)
  have hY : ContDiff ℝ 1 Y := by
    have hY_eq : Y = fun w ↦ (potentialGradVec rep w).im := funext (fderiv_potential_I rep)
    rw [hY_eq]
    exact (Complex.imCLM.contDiff.comp (contDiff_potentialGradVec rep)).of_le (by simp)
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 t 0 (2 * Real.pi)
  have hclosed : circleMap 0 t 0 = circleMap 0 t (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 t) 0).symm
  have hgreen := (PaperLib.Green.green_ac_flux_global Real.two_pi_pos hac hclosed hX hY).2.2
  have harea_eq_flux :
      shimizuAhlforsArea f t =
        (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.fluxFun X Y (circleMap 0 t) θ := by
    rw [hgreen]
    simp_rw [TauCeti.Green.Examples.windingWeight_circleMap ht]
    rw [← MeasureTheory.integral_const_mul, shimizuAhlforsArea_def,
      ← MeasureTheory.integral_indicator measurableSet_ball]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Metric.ball (0 : ℂ) t
    · simp only [hz, Set.indicator_of_mem, Pi.one_apply, one_mul]
      exact (pullbackAreaDensity_eq_planarDiv rep z).symm
    · simp [hz]
  have hflux_eq : ∀ θ : ℝ,
      PaperLib.Green.fluxFun X Y (circleMap 0 t) θ =
        t * fderiv ℝ u (circleMap 0 t θ) (circleMap 0 1 θ) := fun θ ↦ by
    rw [PaperLib.Green.fluxFun_apply, deriv_circleMap]
    have hcm_eq : circleMap 0 t θ = (t : ℂ) * circleMap 0 1 θ := by
      simp [circleMap]
    have him : (circleMap 0 t θ * Complex.I).im = t * (circleMap 0 1 θ).re := by
      rw [hcm_eq, Complex.mul_I_im, Complex.re_ofReal_mul]
    have hre : (circleMap 0 t θ * Complex.I).re = -(t * (circleMap 0 1 θ).im) := by
      rw [hcm_eq, Complex.mul_I_re, Complex.im_ofReal_mul]
    have hdir :
        fderiv ℝ u (circleMap 0 t θ) (circleMap 0 1 θ) =
          (circleMap 0 1 θ).re * X (circleMap 0 t θ) +
            (circleMap 0 1 θ).im * Y (circleMap 0 t θ) := by
      have hvec :
          circleMap 0 1 θ =
            (circleMap 0 1 θ).re • (1 : ℂ) + (circleMap 0 1 θ).im • Complex.I := by
        simp [Complex.real_smul]
      conv_lhs => rw [hvec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [him, hre, hdir]
    ring
  have harea_eq :
      shimizuAhlforsArea f t / t =
        (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ u (circleMap 0 t θ) (circleMap 0 1 θ) := by
    rw [harea_eq_flux]
    simp_rw [hflux_eq]
    rw [intervalIntegral.integral_const_mul]
    field_simp [ht.ne']
  rw [harea_eq]
  exact hasDerivAt_circleAverage_potential rep t

/-- Green–Jensen circle-average representation of the Shimizu–Ahlfors characteristic:
`T(r, f) = M(r, (1/2) log ∑ |g_j|²) - M(1, (1/2) log ∑ |g_j|²)` for `1 ≤ r`. -/
theorem shimizuAhlforsChar_eq_circleAverage_sub {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) {r : ℝ} (hr : 1 ≤ r) :
    shimizuAhlforsChar f r =
      Real.circleAverage
        (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)) 0 r -
      Real.circleAverage
        (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ j : Fin (n + 1), ‖rep.coords j w‖ ^ 2)) 0 1 := by
  rw [shimizuAhlforsChar_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ by
      rw [Set.uIcc_of_le hr] at ht
      exact shimizuAhlforsArea_eq_mul_deriv_circleAverage rep (zero_lt_one.trans_le ht.1))
    (intervalIntegrable_shimizuAhlforsArea_div f zero_lt_one hr)

private lemma pullbackAreaDensity_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) (z : ℂ) :
    pullbackAreaDensity (EntireCurve.const p) z = 0 := by
  obtain ⟨k, hk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
  have hz : EntireCurve.const p z ∈ TauCeti.ComplexProjectiveSpace.affineOpen k := by
    simpa [EntireCurve.const_apply] using hk
  rw [pullbackAreaDensity_affineChart_eq (EntireCurve.const p) k hz]
  simp [EntireCurve.const_apply]

/-- Base benchmark: every constant curve `EntireCurve.const p` has zero spherical area
`A(t, p) = 0`. -/
theorem shimizuAhlforsArea_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) (t : ℝ) :
    shimizuAhlforsArea (EntireCurve.const p) t = 0 := by
  rw [shimizuAhlforsArea_def]
  simp [pullbackAreaDensity_const]

/-- Base benchmark: every constant curve `EntireCurve.const p` has zero characteristic
`T(r, p) = 0`. -/
theorem shimizuAhlforsChar_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) (r : ℝ) :
    shimizuAhlforsChar (EntireCurve.const p) r = 0 := by
  rw [shimizuAhlforsChar_def]
  simp [shimizuAhlforsArea_const]

end PotentialAndGreen

end ValueDistribution
