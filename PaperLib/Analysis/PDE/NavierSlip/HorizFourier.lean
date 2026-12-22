module

public import PaperLib.Analysis.PDE.NavierSlip.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Horizontal Fourier Analysis on Periodic Channel Slabs

Horizontal Fourier coefficients, horizontal frequencies, regularity and vertical differentiation of
mode profiles, integration-by-parts identities for horizontal derivatives and difference quotients,
one-dimensional and periodic-cell Parseval identities (including polarized inner-product forms),
and the Fourier-analytic horizontal difference-quotient pairing bound on horizontally
$2\pi L$-periodic channel slabs (standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.horizFreq`, `PaperLib.NavierSlip.horizFourierCoeff`,
  `PaperLib.NavierSlip.intervalIntegrable_horizSlice_of_continuousOn`,
  `PaperLib.NavierSlip.horizFourierCoeff_add`,
  `PaperLib.NavierSlip.horizFourierCoeff_add_of_continuousOn`,
  `PaperLib.NavierSlip.horizFourierCoeff_sub`,
  `PaperLib.NavierSlip.horizFourierCoeff_sub_of_continuousOn`,
  `PaperLib.NavierSlip.horizFourierCoeff_smul`, `PaperLib.NavierSlip.horizFourierCoeff_neg_index`
* `PaperLib.NavierSlip.continuousOn_horizFourierCoeff`,
  `PaperLib.NavierSlip.horizFourierCoeff_horizDeriv`,
  `PaperLib.NavierSlip.hasDerivAt_horizFourierCoeff`
* `PaperLib.NavierSlip.horizDiffQuot`, `PaperLib.NavierSlip.continuousOn_horizDiffQuot`,
  `PaperLib.NavierSlip.isHorizPeriodic_horizDiffQuot`,
  `PaperLib.NavierSlip.exists_contDiffOn_horizDiffQuot`,
  `PaperLib.NavierSlip.horizFourierCoeff_horizDiffQuot`,
  `PaperLib.NavierSlip.norm_fourier_sub_one_div_le`
* `PaperLib.NavierSlip.parseval_horiz_slice`, `PaperLib.NavierSlip.parseval_horiz_slice_inner`,
  `PaperLib.NavierSlip.parseval_periodicCell`, `PaperLib.NavierSlip.parseval_periodicCell_inner`
* `PaperLib.NavierSlip.abs_integral_horizDiffQuot_inner_le`

## References

* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open NavierSlip

namespace PaperLib.NavierSlip

open Filter MeasureTheory Set
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff ENNReal Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Horizontal frequencies and horizontal Fourier coefficients -/

/-- Horizontal Fourier wave-number $k_n = n / L$ associated with horizontal period $2\pi L$ and
mode index $n \in \mathbb{Z}$. -/
def horizFreq (L : ℝ) (n : ℤ) : ℝ := (n : ℝ) / L

theorem horizFreq_def : horizFreq = fun (L : ℝ) (n : ℤ) ↦ (n : ℝ) / L := by
  unfold horizFreq; rfl

@[simp, grind =]
theorem horizFreq_apply (L : ℝ) (n : ℤ) : horizFreq L n = (n : ℝ) / L := by
  unfold horizFreq; rfl

/-- The $n$-th horizontal Fourier coefficient of $f : \mathbb{R}^2 \to \mathbb{R}$ at height
$y \in \mathbb{R}$ on the period $[0, 2\pi L]$, defined as `0` when $L \le 0$. -/
def horizFourierCoeff (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  if hL : 0 < L then
    AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi * L)
      (fun x₁ ↦ (f (pt2 x₁ y) : ℂ)) n
  else 0

theorem horizFourierCoeff_def :
    horizFourierCoeff = fun (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℤ) (y : ℝ) ↦
      if hL : 0 < L then
        AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi * L)
          (fun x₁ ↦ (f (pt2 x₁ y) : ℂ)) n
      else 0 := by
  unfold horizFourierCoeff; rfl

@[simp]
theorem horizFourierCoeff_apply_pos {L : ℝ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℤ) (y : ℝ) :
    horizFourierCoeff L f n y =
      AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi * L)
        (fun x₁ ↦ (f (pt2 x₁ y) : ℂ)) n := by
  unfold horizFourierCoeff
  exact dite_eq_left hL

@[simp]
theorem horizFourierCoeff_apply_nonpos {L : ℝ} (hL : L ≤ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℤ) (y : ℝ) :
    horizFourierCoeff L f n y = 0 := by
  unfold horizFourierCoeff
  exact dite_eq_right (not_lt.2 hL)

private theorem continuous_horizSlice_of_continuousOn {f : E2 → ℝ}
    (hf : ContinuousOn f closedChannelStrip) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Continuous (fun x₁ : ℝ ↦ f (pt2 x₁ y)) :=
  hf.comp_continuous (contDiff_pt2_uncurry.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ ↦ mem_closedChannelStrip_iff.2 (by simpa using hy)

/-- Any scalar function continuous on `closedChannelStrip` is horizontally interval-integrable
over `[0, 2πL]` at every height `y ∈ [-1, 1]`. -/
theorem intervalIntegrable_horizSlice_of_continuousOn (L : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f closedChannelStrip)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun x₁ ↦ f (pt2 x₁ y)) volume 0 (2 * Real.pi * L) :=
  (continuous_horizSlice_of_continuousOn hf hy).intervalIntegrable _ _

/-- Linearity of `horizFourierCoeff` under addition of horizontally integrable slices. -/
theorem horizFourierCoeff_add {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℤ} {y : ℝ}
    (hf : IntervalIntegrable (fun x₁ ↦ f (pt2 x₁ y)) volume 0 (2 * Real.pi * L))
    (hg : IntervalIntegrable (fun x₁ ↦ g (pt2 x₁ y)) volume 0 (2 * Real.pi * L)) :
    horizFourierCoeff L (f + g) n y =
      horizFourierCoeff L f n y + horizFourierCoeff L g n y := by
  by_cases hL : 0 < L
  · simp only [horizFourierCoeff_apply_pos hL, Pi.add_apply, Complex.ofReal_add]
    exact TauCeti.fourierCoeffOn_add (by positivity)
      ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩
      ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩ n
  · have hL' : L ≤ 0 := not_lt.1 hL
    simp only [horizFourierCoeff_apply_nonpos hL', add_zero]

/-- Linearity of `horizFourierCoeff` under addition on `closedChannelStrip`. -/
theorem horizFourierCoeff_add_of_continuousOn {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip)
    (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    horizFourierCoeff L (f + g) n y =
      horizFourierCoeff L f n y + horizFourierCoeff L g n y :=
  horizFourierCoeff_add
    (intervalIntegrable_horizSlice_of_continuousOn L hf hy)
    (intervalIntegrable_horizSlice_of_continuousOn L hg hy)

/-- Linearity of `horizFourierCoeff` under subtraction of horizontally integrable slices. -/
theorem horizFourierCoeff_sub {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℤ} {y : ℝ}
    (hf : IntervalIntegrable (fun x₁ ↦ f (pt2 x₁ y)) volume 0 (2 * Real.pi * L))
    (hg : IntervalIntegrable (fun x₁ ↦ g (pt2 x₁ y)) volume 0 (2 * Real.pi * L)) :
    horizFourierCoeff L (f - g) n y =
      horizFourierCoeff L f n y - horizFourierCoeff L g n y := by
  by_cases hL : 0 < L
  · simp only [horizFourierCoeff_apply_pos hL, Pi.sub_apply, Complex.ofReal_sub]
    exact TauCeti.fourierCoeffOn_sub (by positivity)
      ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩
      ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩ n
  · have hL' : L ≤ 0 := not_lt.1 hL
    simp only [horizFourierCoeff_apply_nonpos hL', sub_zero]

/-- Linearity of `horizFourierCoeff` under subtraction on `closedChannelStrip`. -/
theorem horizFourierCoeff_sub_of_continuousOn {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip)
    (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    horizFourierCoeff L (f - g) n y =
      horizFourierCoeff L f n y - horizFourierCoeff L g n y :=
  horizFourierCoeff_sub
    (intervalIntegrable_horizSlice_of_continuousOn L hf hy)
    (intervalIntegrable_horizSlice_of_continuousOn L hg hy)

/-- Homogeneity of `horizFourierCoeff` under real scalar multiplication. -/
theorem horizFourierCoeff_smul (L c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℤ) (y : ℝ) :
    horizFourierCoeff L (c • f) n y = (c : ℂ) * horizFourierCoeff L f n y := by
  by_cases hL : 0 < L
  · simp only [horizFourierCoeff_apply_pos hL, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    exact AddCircle.fourierCoeffOn_const_mul (fun x₁ ↦ (f (pt2 x₁ y) : ℂ)) (c : ℂ) n
      (by positivity : (0 : ℝ) < 2 * Real.pi * L)
  · have hL' : L ≤ 0 := not_lt.1 hL
    simp only [horizFourierCoeff_apply_nonpos hL', mul_zero]

/-- Hermitian conjugation symmetry `horizFourierCoeff L f (-n) y = star (horizFourierCoeff L f n y)`
for real-valued functions. -/
theorem horizFourierCoeff_neg_index (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℤ) (y : ℝ) :
    horizFourierCoeff L f (-n) y = star (horizFourierCoeff L f n y) := by
  by_cases hL : 0 < L
  · simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
      neg_neg,
      Complex.real_smul, smul_eq_mul]
    rw [← starRingEnd_apply, map_mul, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
    congr 1
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, AddCircle.fourier_neg, Complex.conj_conj]
  · have hL' : L ≤ 0 := not_lt.1 hL
    simp only [horizFourierCoeff_apply_nonpos hL', star_zero]

/-! ### Vertical continuity, horizontal integration by parts, and vertical differentiation -/

private theorem continuousOn_horiz_int {P : ℝ} (hP : 0 ≤ P) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E2 → E}
    (hF : ContinuousOn F.uncurry (Set.Icc (0 : ℝ) P ×ˢ closedChannelStrip)) :
    ContinuousOn (fun y : ℝ ↦ ∫ x₁ in (0 : ℝ)..P, F x₁ (pt2 x₁ y)) (Set.Icc (-1 : ℝ) 1) := by
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  let pX := Set.projIcc (0 : ℝ) P hP
  let pY := Set.projIcc (-1 : ℝ) 1 hI
  have hpX : Continuous (fun p : ℝ × ℝ ↦ (pX p.2).val) :=
    continuous_subtypeVal.comp ((continuous_projIcc (h := hP)).comp continuous_snd)
  have hpY : Continuous (fun p : ℝ × ℝ ↦ (pY p.1).val) :=
    continuous_subtypeVal.comp ((continuous_projIcc (h := hI)).comp continuous_fst)
  have hG : Continuous (fun y x₁ ↦ F (pX x₁).val (pt2 (pX x₁).val (pY y).val)).uncurry :=
    hF.comp_continuous (hpX.prodMk (contDiff_pt2_uncurry.continuous.comp (hpX.prodMk hpY)))
      fun p ↦ ⟨(pX p.2).property, mem_closedChannelStrip_iff.2 (by
        simpa only [Function.comp_apply, pt2_apply_one] using Set.mem_Icc.1 (pY p.1).property)⟩
  refine (continuous_parametric_integral_of_continuous (μ := volume) (s := Set.Icc (0 : ℝ) P)
    hG isCompact_Icc).continuousOn.congr fun y hy ↦ ?_
  rw [intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun x₁ hx₁ ↦ by
    dsimp [pX, pY]
    rw [Set.projIcc_of_mem hP hx₁, Set.projIcc_of_mem hI hy]

/-- Continuity of the $n$-th horizontal Fourier mode $y \mapsto \hat{f}_n(y)$ on $[-1, 1]$
when $f$ is continuous on `closedChannelStrip`. -/
theorem continuousOn_horizFourierCoeff {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f closedChannelStrip) (n : ℤ) :
    ContinuousOn (horizFourierCoeff L f n) (Set.Icc (-1 : ℝ) 1) := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  have hcont : ContinuousOn (fun y : ℝ ↦ ((1 / (2 * Real.pi * L) : ℝ) : ℂ) *
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        AddCircle.fourier (-n) (x₁ : AddCircle (2 * Real.pi * L)) * (f (pt2 x₁ y) : ℂ))
      (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_horiz_int hP.le
      (F := fun (x₁ : ℝ) (z : E2) ↦
        AddCircle.fourier (-n) (x₁ : AddCircle (2 * Real.pi * L)) * (f z : ℂ))
      (((((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).comp
        continuous_fst).continuousOn).mul ((Complex.continuous_ofReal.comp_continuousOn hf).comp
        continuousOn_snd fun _ hp ↦ hp.2)))
  refine hcont.congr fun y _ ↦ ?_
  simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
    Complex.real_smul, smul_eq_mul]
  congr 2; ext x₁; congr 1; simp only [AddCircle.fourier_coe_apply, sub_zero]

/-- Horizontal derivative identity for Fourier modes of $2\pi L$-periodic $C^1$ functions:
$\widehat{\partial_1 f}_n(y) = i (n / L) \hat{f}_n(y)$. -/
theorem horizFourierCoeff_horizDeriv {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hf_per : IsHorizPeriodic L f) (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    horizFourierCoeff L
        (fun x ↦ fderiv ℝ f x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) n y =
      (Complex.I * horizFreq L n) * horizFourierCoeff L f n y := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  simp only [horizFourierCoeff_apply_pos hL]
  let g : ℝ → ℂ := fun x₁ ↦ (f (pt2 x₁ y) : ℂ)
  let g' : ℝ → ℂ := fun x₁ ↦ (fderiv ℝ f (pt2 x₁ y) e₀ : ℂ)
  have hper : g (2 * Real.pi * L) = g 0 := by
    dsimp [g]
    have h0 := isHorizPeriodic_iff.1 hf_per 0 y
    rw [zero_add] at h0
    rw [h0]
  have hd : ∀ x₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi * L), HasDerivAt g (g' x₁) x₁ := fun x₁ _ ↦ by
    have hxU : pt2 x₁ y ∈ U := hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))
    have hdf := ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₁
      (hdf.comp_hasDerivAt x₁ (hasDerivAt_pt2_left x₁ y))
  have hg' : ContinuousOn g' (Set.Icc (0 : ℝ) (2 * Real.pi * L)) := by
    have hfd_cont : ContinuousOn (fun z : E2 ↦ fderiv ℝ f z e₀) closedChannelStrip :=
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hstrip
    exact Complex.continuous_ofReal.comp_continuousOn
      (hfd_cont.comp_continuous (contDiff_pt2_uncurry.continuous.comp
        (continuous_id.prodMk continuous_const))
        fun _ ↦ mem_closedChannelStrip_iff.2 (by simpa using hy)).continuousOn
  by_cases hn : n = 0
  · subst hn
    simp only [AddCircle.fourierCoeffOn_eq_integral, sub_zero, neg_zero, AddCircle.fourier_zero,
        one_smul,
      horizFreq_apply, Int.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x₁ hx₁ ↦ hd x₁ (by simpa [Set.uIcc_of_le hP.le] using hx₁))
      (hg'.intervalIntegrable_of_Icc hP.le), hper, sub_self, smul_zero]
  · have hf0 := AddCircle.fourierCoeffOn_of_hasDerivAt hP hn
      (by simpa [Set.uIcc_of_le hP.le] using hd) (hg'.intervalIntegrable_of_Icc hP.le)
    simp only [hper, sub_self, mul_zero, zero_sub] at hf0
    change AddCircle.fourierCoeffOn hP g' n = _
    rw [hf0, horizFreq_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 Real.pi_pos.ne', Complex.ofReal_ne_zero.2 hL.ne',
      Int.cast_ne_zero.2 hn, Complex.I_ne_zero]
    ring

/-- Differentiation under the horizontal Fourier integral: for a $C^1$ function $f$ on an open
neighborhood $U \supseteq \overline{\Omega}$, the $n$-th horizontal mode $y \mapsto \hat{f}_n(y)$
is differentiable at every $y \in [-1, 1]$ with derivative $\widehat{\partial_2 f}_n(y)$. -/
theorem hasDerivAt_horizFourierCoeff {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (horizFourierCoeff L f n)
      (horizFourierCoeff L
        (fun x ↦ fderiv ℝ f x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) n y) y := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  let P := 2 * Real.pi * L
  let U' : Set (ℝ × ℝ) := {p | pt2 p.2 p.1 ∈ U}
  have hU' : IsOpen U' := hU.preimage
    (contDiff_pt2_uncurry.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hsub : {y} ×ˢ Set.uIcc (0 : ℝ) P ⊆ U' := by
    rintro ⟨t, x₁⟩ ⟨ht, _⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))
  let f₂ := fun x : E2 ↦ fderiv ℝ f x e₁
  let G : ℝ × ℝ → ℂ := fun p ↦
    AddCircle.fourier (-n) (p.2 : AddCircle P) * Complex.ofRealCLM (f (pt2 p.2 p.1))
  have hfour_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ AddCircle.fourier (-n) (p.2 : AddCircle P)) :=
    (show (fun p : ℝ × ℝ ↦ AddCircle.fourier (-n) (p.2 : AddCircle P)) = fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * Complex.ofRealCLM p.2 / (P : ℂ)) from
      funext fun p ↦ by rw [AddCircle.fourier_coe_apply]; push_cast; rfl) ▸
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (((contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).div_const _).of_le le_top))
  have hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Complex.ofRealCLM (f (pt2 p.2 p.1))) U' :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.comp ((contDiff_pt2_uncurry.comp
      (contDiff_snd.prodMk contDiff_fst)).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn fun _ hp ↦ hp)
  have hfderiv_eq : ∀ x₁ ∈ Set.uIcc (0 : ℝ) P,
      fderiv ℝ G (y, x₁) (1, 0) =
        AddCircle.fourier (-n) (x₁ : AddCircle P) * (f₂ (pt2 x₁ y) : ℂ) := fun x₁ hx₁ ↦ by
    have hmem : (y, x₁) ∈ U' := hsub ⟨Set.mem_singleton y, hx₁⟩
    have hpair : HasDerivAt (fun t : ℝ ↦ (t, x₁)) (1, 0) y := by
      simpa using ((hasDerivAt_id' y).hasFDerivAt.prodMk
        (hasDerivAt_const y x₁).hasFDerivAt).hasDerivAt
    have hdf : HasDerivAt (fun t ↦ f (pt2 x₁ t)) (f₂ (pt2 x₁ y)) y :=
      ((hf.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pt2_right x₁ y)
    exact ((((hfour_cd.contDiffOn.mul hf_cd).differentiableOn one_ne_zero).differentiableAt
      (hU'.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt y hpair).unique (by
      simpa only [Function.comp_def, G, Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hdf).const_mul
          (AddCircle.fourier (-n) (x₁ : AddCircle P))))
  have hhd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU'
    (hfour_cd.contDiffOn.mul hf_cd) hsub).2.const_mul ((1 / P : ℝ) : ℂ)
  rw [intervalIntegral.integral_congr hfderiv_eq] at hhd
  refine (hhd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp [P, G]
    rw [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral]
    simp [sub_zero, Complex.real_smul, smul_eq_mul]
  · dsimp [P, f₂]
    rw [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral]
    simp [sub_zero, Complex.real_smul, smul_eq_mul]

/-! ### Horizontal difference quotients and Fourier multiplier bounds -/

/-- Horizontal finite difference quotient $(f(x_1 + h, x_2) - f(x_1, x_2)) / h$ of step $h$. -/
def horizDiffQuot (h : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (f (pt2 (x 0 + h) (x 1)) - f x) / h

theorem horizDiffQuot_def :
    horizDiffQuot = fun (h : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) ↦ (f (pt2 (x 0 + h) (x 1)) - f x) / h := by
  unfold horizDiffQuot; rfl

@[simp, grind =]
theorem horizDiffQuot_apply (h : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    horizDiffQuot h f x = (f (pt2 (x 0 + h) (x 1)) - f x) / h := by
  unfold horizDiffQuot; rfl

/-- Continuity of `horizDiffQuot h f` on `closedChannelStrip`. -/
theorem continuousOn_horizDiffQuot (h : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f closedChannelStrip) :
    ContinuousOn (horizDiffQuot h f) closedChannelStrip := by
  have hshift : Continuous (fun x : E2 ↦ pt2 (x 0 + h) (x 1)) :=
    contDiff_pt2_uncurry.continuous.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add continuous_const).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hcomp : ContinuousOn (fun x : E2 ↦ f (pt2 (x 0 + h) (x 1))) closedChannelStrip :=
    hf.comp hshift.continuousOn fun x hx ↦ mem_closedChannelStrip_iff.2 (by
      simpa using mem_closedChannelStrip_iff.1 hx)
  exact ((hcomp.sub hf).div_const h).congr fun x _ ↦ horizDiffQuot_apply h f x

/-- Horizontal $2\pi L$-periodicity is preserved by `horizDiffQuot h`. -/
theorem isHorizPeriodic_horizDiffQuot {L : ℝ} (h : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsHorizPeriodic L f) : IsHorizPeriodic L (horizDiffQuot h f) := by
  rw [isHorizPeriodic_iff]
  intro x₁ x₂
  simp only [horizDiffQuot_apply, pt2_apply_zero, pt2_apply_one]
  rw [add_right_comm x₁ (2 * Real.pi * L) h, isHorizPeriodic_iff.1 hf (x₁ + h) x₂,
    isHorizPeriodic_iff.1 hf x₁ x₂]

/-- If $w$ is $C^1$ on an open neighborhood $U \supseteq \overline{\Omega}$, then
`horizDiffQuot h w` is $C^1$ on an open neighborhood $V \supseteq \overline{\Omega}$. -/
theorem exists_contDiffOn_horizDiffQuot {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiffOn ℝ 1 w U) (h : ℝ) :
    ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ closedChannelStrip ⊆ V ∧ ContDiffOn ℝ 1 (horizDiffQuot h w) V := by
  let shift : E2 → E2 := fun x ↦ pt2 (x 0 + h) (x 1)
  have hshift_cd : ContDiff ℝ 1 shift :=
    (contDiff_pt2_uncurry.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add contDiff_const).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  refine ⟨U ∩ shift ⁻¹' U, hU.inter (hU.preimage hshift_cd.continuous), fun x hx ↦ ⟨hstrip hx,
    hstrip (mem_closedChannelStrip_iff.2 (by
      simpa [shift] using mem_closedChannelStrip_iff.1 hx))⟩, ?_⟩
  have hw1 : ContDiffOn ℝ 1 (fun x ↦ w (shift x)) (U ∩ shift ⁻¹' U) :=
    hw.comp hshift_cd.contDiffOn fun _ hx ↦ hx.2
  have hw0 : ContDiffOn ℝ 1 w (U ∩ shift ⁻¹' U) := hw.mono Set.inter_subset_left
  exact ((hw1.sub hw0).div_const h).congr fun x _ ↦ horizDiffQuot_apply h w x

/-- Horizontal Fourier multiplier formula for horizontal difference quotients of periodic
continuous functions:
$\widehat{D_1^h f}_n(y) = \frac{e^{2\pi i n h / (2\pi L)} - 1}{h}\,\hat{f}_n(y)$. -/
theorem horizFourierCoeff_horizDiffQuot {L h : ℝ} (hL : 0 < L) (hh : h ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_per : IsHorizPeriodic L f)
    (hf : ContinuousOn f closedChannelStrip) (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    horizFourierCoeff L (horizDiffQuot h f) n y =
      ((AddCircle.fourier n (h : AddCircle (2 * Real.pi * L)) - 1) / (h : ℂ)) *
        horizFourierCoeff L f n y := by
  let P := 2 * Real.pi * L
  let fshift : E2 → ℝ := fun x ↦ f (pt2 (x 0 + h) (x 1))
  have hfshift_cont : ContinuousOn fshift closedChannelStrip :=
    hf.comp (contDiff_pt2_uncurry.continuous.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
        continuous_const).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).continuousOn
      fun x hx ↦ mem_closedChannelStrip_iff.2 (by
        simpa [fshift] using mem_closedChannelStrip_iff.1 hx)
  have hdiff_eq : horizDiffQuot h f = (1 / h) • (fshift - f) := by
    ext x; simp [horizDiffQuot_apply, fshift, div_eq_inv_mul]
  rw [hdiff_eq, horizFourierCoeff_smul, horizFourierCoeff_sub_of_continuousOn hfshift_cont hf n hy]
  have hshift_coeff : horizFourierCoeff L fshift n y =
      AddCircle.fourier n (h : AddCircle P) * horizFourierCoeff L f n y := by
    simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral,
      Complex.real_smul, smul_eq_mul]
    simp_rw [AddCircle.fourier_coe_apply, sub_zero]
    let φ : ℝ → ℂ := fun u ↦
      Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * ((u - h : ℝ) : ℂ) / (P : ℂ)) *
        (f (pt2 u y) : ℂ)
    have hφ_per : Function.Periodic φ P := fun u ↦ by
      change Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) *
          ((u + P - h : ℝ) : ℂ) / (P : ℂ)) * (f (pt2 (u + P) y) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * ((u - h : ℝ) : ℂ) / (P : ℂ)) *
          (f (pt2 u y) : ℂ)
      rw [← AddCircle.fourier_coe_apply, ← AddCircle.fourier_coe_apply,
        show u + P - h = (u - h) + P by ring, AddCircle.coe_add_period P (u - h),
        isHorizPeriodic_iff.1 hf_per u y]
    have hint_eq : ∫ x₁ in (0 : ℝ)..P,
        Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x₁ : ℂ) / (P : ℂ)) *
          (fshift (pt2 x₁ y) : ℂ) =
        ∫ u in (0 : ℝ)..P, φ u := by
      have hsub : (fun x₁ : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x₁ : ℂ) / (P : ℂ)) *
            (fshift (pt2 x₁ y) : ℂ)) =
          fun x₁ : ℝ ↦ φ (x₁ + h) := funext fun x₁ ↦ by
        simp [φ, fshift]
      rw [hsub, intervalIntegral.integral_comp_add_right, zero_add, add_comm P h]
      exact hφ_per.intervalIntegral_add_eq h 0 |>.trans (by rw [zero_add])
    have hφ_split : (fun u : ℝ ↦ φ u) = fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (P : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ) / (P : ℂ)) *
            (f (pt2 u y) : ℂ)) := funext fun u ↦ by
      dsimp only [φ]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    change ((1 / P : ℝ) : ℂ) * ∫ x₁ in (0 : ℝ)..P,
        Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x₁ : ℂ) / (P : ℂ)) *
          (fshift (pt2 x₁ y) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (P : ℂ)) *
        (((1 / P : ℝ) : ℂ) * ∫ x₁ in (0 : ℝ)..P,
          Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x₁ : ℂ) / (P : ℂ)) *
            (f (pt2 x₁ y) : ℂ))
    rw [hint_eq, hφ_split, intervalIntegral.integral_const_mul]
    ring
  rw [hshift_coeff]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  push_cast
  field_simp [hhC]
  ring

/-- Uniform bound on the horizontal difference-quotient Fourier multiplier:
$\|(e^{2\pi i n h / (2\pi L)} - 1) / h\| \le |n / L|$. -/
theorem norm_fourier_sub_one_div_le {L h : ℝ} (hL : 0 < L) (hh : h ≠ 0) (n : ℤ) :
    ‖(AddCircle.fourier n (h : AddCircle (2 * Real.pi * L)) - 1 : ℂ) / (h : ℂ)‖ ≤
      |horizFreq L n| := by
  let k : ℝ := horizFreq L n
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ)))
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hγh : γ h = AddCircle.fourier n (h : AddCircle (2 * Real.pi * L)) := by
    change Complex.exp (Complex.I * ((horizFreq L n : ℂ) * (h : ℂ))) =
      AddCircle.fourier n (h : AddCircle (2 * Real.pi * L))
    rw [AddCircle.fourier_coe_apply, horizFreq_apply]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 Real.pi_pos.ne', Complex.ofReal_ne_zero.2 hL.ne']
  have hderiv : ∀ t : ℝ, HasDerivAt γ (Complex.I * (k : ℂ) * γ t) t := fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k : ℂ) * (s : ℂ)))
        (Complex.I * (k : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (k : ℂ)).const_mul
        Complex.I
    simpa [γ, mul_comm] using harg.cexp
  have hcont : Continuous (fun t : ℝ ↦ Complex.I * (k : ℂ) * γ t) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
  have hftc : AddCircle.fourier n (h : AddCircle (2 * Real.pi * L)) - 1 =
      ∫ t in (0 : ℝ)..h, Complex.I * (k : ℂ) * γ t := by
    rw [← hγh, ← hγ0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 h)).symm
  have hbound : ‖AddCircle.fourier n (h : AddCircle (2 * Real.pi * L)) - 1‖ ≤ |k| * |h| := by
    rw [hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (f := fun t : ℝ ↦ Complex.I * (k : ℂ) * γ t) (C := |k|) fun t _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hγ_norm : ‖γ t‖ = 1 := by
          change ‖Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ)))‖ = 1
          rw [show Complex.I * ((k : ℂ) * (t : ℂ)) = ((k * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I (k * t)
        rw [hγ_norm, mul_one]
    simpa only [sub_zero] using hnorm
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact (div_le_iff₀ (abs_pos.2 hh)).2 hbound

/-! ### Parseval identities on horizontal slices and on the period cell -/

/-- One-dimensional Parseval identity along a horizontal slice $x_2 = y \in [-1, 1]$:
$\int_0^{2\pi L} f(x_1, y)^2\,dx_1 = 2\pi L \sum_{n \in \mathbb{Z}} |\hat{f}_n(y)|^2$. -/
theorem parseval_horiz_slice {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f closedChannelStrip) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℤ ↦ ‖horizFourierCoeff L f n y‖ ^ 2) ∧
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (f (pt2 x₁ y)) ^ 2 =
      (2 * Real.pi * L) * ∑' n : ℤ, ‖horizFourierCoeff L f n y‖ ^ 2 := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  let P := 2 * Real.pi * L
  let fy : ℝ → ℂ := fun x₁ ↦ (f (pt2 x₁ y) : ℂ)
  have hfy_cont : ContinuousOn fy (Set.Icc 0 P) :=
    (Complex.continuous_ofReal.comp (continuous_horizSlice_of_continuousOn hf hy)).continuousOn
  have hfy_L2 : MemLp fy 2 (volume.restrict (Set.Ioc 0 P)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hfy_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((hfy_cont.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  simp only [horizFourierCoeff_apply_pos hL]
  refine ⟨(AddCircle.hasSum_sq_fourierCoeffOn hP hfy_L2).summable, ?_⟩
  have h := congrArg (P * ·) (AddCircle.tsum_sq_fourierCoeffOn hP hfy_L2).symm
  simp only [P, fy, sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rwa [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul] at h

private theorem re_mul_star_eq_sq_sub_sq (a b : ℂ) :
    (a * star b).re = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Polarized one-dimensional Parseval identity along a horizontal slice $x_2 = y \in [-1, 1]$:
$\int_0^{2\pi L} f(x_1, y) g(x_1, y)\,dx_1 =
2\pi L \sum_{n \in \mathbb{Z}} \mathrm{Re}(\hat{f}_n(y)\overline{\hat{g}_n(y)})$. -/
theorem parseval_horiz_slice_inner {L : ℝ} (hL : 0 < L)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f closedChannelStrip)
    (hg : ContinuousOn g closedChannelStrip) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℤ ↦ (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re) ∧
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), f (pt2 x₁ y) * g (pt2 x₁ y) =
      (2 * Real.pi * L) *
        ∑' n : ℤ, (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re := by
  have hp := parseval_horiz_slice hL (hf.add hg) hy
  have hm := parseval_horiz_slice hL (hf.sub hg) hy
  have hterm : (fun n : ℤ ↦ (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re) =
      fun n : ℤ ↦
        (‖horizFourierCoeff L (f + g) n y‖ ^ 2 - ‖horizFourierCoeff L (f - g) n y‖ ^ 2) / 4 := by
    ext n
    rw [horizFourierCoeff_add_of_continuousOn hf hg n hy,
      horizFourierCoeff_sub_of_continuousOn hf hg n hy, re_mul_star_eq_sq_sub_sq]
  refine ⟨?_, ?_⟩
  · rw [hterm]
    exact (hp.1.sub hm.1).div_const 4
  · have hip : IntervalIntegrable (fun x₁ ↦ ((f + g) (pt2 x₁ y)) ^ 2)
        volume 0 (2 * Real.pi * L) :=
      (continuous_horizSlice_of_continuousOn (hf.add hg) hy).pow 2 |>.intervalIntegrable _ _
    have him : IntervalIntegrable (fun x₁ ↦ ((f - g) (pt2 x₁ y)) ^ 2)
        volume 0 (2 * Real.pi * L) :=
      (continuous_horizSlice_of_continuousOn (hf.sub hg) hy).pow 2 |>.intervalIntegrable _ _
    have hid : (fun x₁ : ℝ ↦ f (pt2 x₁ y) * g (pt2 x₁ y)) =
        fun x₁ : ℝ ↦ (((f + g) (pt2 x₁ y)) ^ 2 - ((f - g) (pt2 x₁ y)) ^ 2) / 4 := by
      ext x₁; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hid, intervalIntegral.integral_div, intervalIntegral.integral_sub hip him, hp.2, hm.2,
      hterm, tsum_div_const, Summable.tsum_sub hp.1 hm.1]
    ring

/-- Period-cell Parseval identity on $(0, 2\pi L) \times (-1, 1)$:
$\int_0^{2\pi L}\int_{-1}^1 f(x_1, y)^2\,dy\,dx_1 =
2\pi L \sum_{n \in \mathbb{Z}} \int_{-1}^1 |\hat{f}_n(y)|^2\,dy$. -/
theorem parseval_periodicCell {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f closedChannelStrip) :
    Summable (fun n : ℤ ↦ ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L f n y‖ ^ 2) ∧
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1, (f (pt2 x₁ y)) ^ 2 =
      (2 * Real.pi * L) * ∑' n : ℤ, ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L f n y‖ ^ 2 := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  let P := 2 * Real.pi * L
  let μY : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let hHat : ℤ → ℝ → ℝ := fun n y ↦ ‖horizFourierCoeff L f n y‖ ^ 2
  have hHat_nn : ∀ n y, 0 ≤ hHat n y := fun _ _ ↦ sq_nonneg _
  have hHat_int (n : ℤ) : Integrable (hHat n) μY :=
    (((continuousOn_horizFourierCoeff hL hf n).norm.pow 2).integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  let rhs : ℝ → ℝ := fun y ↦ P⁻¹ * ∫ x₁ in (0 : ℝ)..P, (f (pt2 x₁ y)) ^ 2
  have hf2 : ContinuousOn (fun z ↦ (f z) ^ 2) closedChannelStrip := hf.pow 2
  have hrhs_int : Integrable rhs μY := ((continuous_const.continuousOn.mul
    (continuousOn_horiz_int hP.le (F := fun _ z ↦ (f z) ^ 2)
      (hf2.comp continuousOn_snd fun _ hp ↦ hp.2))).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self
  have hae_rhs : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∑' n : ℤ, hHat n y = rhs y := fun y hy ↦ by
    have h := congrArg (P⁻¹ * ·) (parseval_horiz_slice hL hf hy).2.symm
    rwa [← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul] at h
  have htsum_ne_top : (∑' n : ℤ, ∫⁻ y, ‖hHat n y‖ₑ ∂μY) ≠ (⊤ : ℝ≥0∞) := by
    simp_rw [Real.eNorm_of_nonneg (hHat_nn _ _)]
    rw [← MeasureTheory.lintegral_tsum (f := fun n y ↦ ENNReal.ofReal (hHat n y)) fun n ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (hHat_int n).aestronglyMeasurable.aemeasurable,
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (hHat_nn · y)
          (parseval_horiz_slice hL hf (Set.Ioo_subset_Icc_self hy)).1,
          hae_rhs y (Set.Ioo_subset_Icc_self hy)]),
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (inv_nonneg.2 hP.le) (intervalIntegral.integral_nonneg hP.le fun _ _ ↦
          sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · have h_enn : ∀ n : ℤ, ∫⁻ y, ‖hHat n y‖ₑ ∂μY =
        ((Real.toNNReal (∫ y in (-1 : ℝ)..1, hHat n y) : NNReal) : ℝ≥0∞) := fun n ↦ by
      simp_rw [Real.eNorm_of_nonneg (hHat_nn _ _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hHat_int n)
          (Filter.Eventually.of_forall (hHat_nn n)),
        intervalIntegral.integral_of_le hI, integral_Ioc_eq_integral_Ioo, ENNReal.ofReal]
    simp_rw [h_enn] at htsum_ne_top
    exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 htsum_ne_top)).congr
      fun n ↦ Real.coe_toNNReal _ (intervalIntegral.integral_nonneg hI fun y _ ↦ hHat_nn n y)
  · have hfub := setIntegral_channelSlice_eq_iterated (c := 0) (d := P) hP.le
      (g := fun z : E2 ↦ (f z) ^ 2) (integrableOn_periodicCell_of_continuousOn L hf2)
    have h_int := (MeasureTheory.integral_tsum (fun n ↦ (hHat_int n).aestronglyMeasurable)
      htsum_ne_top).trans (tsum_congr fun n ↦ ((intervalIntegral.integral_of_le hI).trans
      integral_Ioc_eq_integral_Ioo).symm)
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
        hae_rhs y (Set.Ioo_subset_Icc_self hy)), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hI, intervalIntegral.integral_const_mul, ← hfub.2,
      hfub.1] at h_int
    have hmul := congrArg (P * ·) h_int.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul, eq_comm] at hmul

/-- Polarized period-cell Parseval identity on $(0, 2\pi L) \times (-1, 1)$:
$\int_0^{2\pi L}\int_{-1}^1 f(x_1, y)g(x_1, y)\,dy\,dx_1 =
2\pi L \sum_{n \in \mathbb{Z}} \int_{-1}^1 \mathrm{Re}(\hat{f}_n(y)\overline{\hat{g}_n(y)})\,dy$. -/
theorem parseval_periodicCell_inner {L : ℝ} (hL : 0 < L)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f closedChannelStrip)
    (hg : ContinuousOn g closedChannelStrip) :
    Summable (fun n : ℤ ↦
      ∫ y in (-1 : ℝ)..1, (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re) ∧
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1, f (pt2 x₁ y) * g (pt2 x₁ y) =
      (2 * Real.pi * L) * ∑' n : ℤ,
        ∫ y in (-1 : ℝ)..1,
          (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re := by
  have hp := parseval_periodicCell hL (hf.add hg)
  have hm := parseval_periodicCell hL (hf.sub hg)
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  have hterm : (fun n : ℤ ↦
      ∫ y in (-1 : ℝ)..1, (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re) =
      fun n : ℤ ↦
        ((∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (f + g) n y‖ ^ 2) -
          (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (f - g) n y‖ ^ 2)) / 4 := by
    ext n
    have hip : IntervalIntegrable (fun y ↦ ‖horizFourierCoeff L (f + g) n y‖ ^ 2)
        volume (-1) 1 :=
      ((continuousOn_horizFourierCoeff hL (hf.add hg) n).norm.pow 2).intervalIntegrable_of_Icc hI
    have him : IntervalIntegrable (fun y ↦ ‖horizFourierCoeff L (f - g) n y‖ ^ 2)
        volume (-1) 1 :=
      ((continuousOn_horizFourierCoeff hL (hf.sub hg) n).norm.pow 2).intervalIntegrable_of_Icc hI
    have hcongr : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        (horizFourierCoeff L f n y * star (horizFourierCoeff L g n y)).re =
          (‖horizFourierCoeff L (f + g) n y‖ ^ 2 -
            ‖horizFourierCoeff L (f - g) n y‖ ^ 2) / 4 := fun y hy ↦ by
      have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := by rwa [Set.uIcc_of_le hI] at hy
      rw [horizFourierCoeff_add_of_continuousOn hf hg n hy',
        horizFourierCoeff_sub_of_continuousOn hf hg n hy', re_mul_star_eq_sq_sub_sq]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hip him]
  refine ⟨?_, ?_⟩
  · rw [hterm]
    exact (hp.1.sub hm.1).div_const 4
  · have hip := intervalIntegrable_iterated_of_continuousOn hL.le
      (show ContinuousOn (fun z ↦ (f + g) z ^ 2) closedChannelStrip from (hf.add hg).pow 2)
    have him := intervalIntegrable_iterated_of_continuousOn hL.le
      (show ContinuousOn (fun z ↦ (f - g) z ^ 2) closedChannelStrip from (hf.sub hg).pow 2)
    have hslice : ∀ x₁ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi * L),
        ∫ y in (-1 : ℝ)..1, f (pt2 x₁ y) * g (pt2 x₁ y) =
          ((∫ y in (-1 : ℝ)..1, (f + g) (pt2 x₁ y) ^ 2) -
            (∫ y in (-1 : ℝ)..1, (f - g) (pt2 x₁ y) ^ 2)) / 4 := fun x₁ hx₁ ↦ by
      have hid : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, f (pt2 x₁ y) * g (pt2 x₁ y) =
          ((f + g) (pt2 x₁ y) ^ 2 - (f - g) (pt2 x₁ y) ^ 2) / 4 := fun y _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [intervalIntegral.integral_congr hid, intervalIntegral.integral_div,
        intervalIntegral.integral_sub (hip.1 x₁ hx₁) (him.1 x₁ hx₁)]
    rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hip.2 him.2, hp.2, hm.2, hterm, tsum_div_const,
      Summable.tsum_sub hp.1 hm.1]
    ring

/-! ### Difference-quotient $L^2$ pairing estimate via horizontal Fourier modes -/

private theorem intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (-1 : ℝ) 1)) (hb : ContinuousOn b (Set.Icc (-1 : ℝ) 1)) :
    ∫ y in (-1 : ℝ)..1, a y * b y ≤
      Real.sqrt (∫ y in (-1 : ℝ)..1, a y ^ 2) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, b y ^ 2) := by
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  have ha2 : IntervalIntegrable (fun y ↦ a y ^ 2) volume (-1) 1 :=
    (ha.pow 2).intervalIntegrable_of_Icc hI
  have hb2 : IntervalIntegrable (fun y ↦ b y ^ 2) volume (-1) 1 :=
    (hb.pow 2).intervalIntegrable_of_Icc hI
  have hab : IntervalIntegrable (fun y ↦ a y * b y) volume (-1) 1 :=
    (ha.mul hb).intervalIntegrable_of_Icc hI
  set A := ∫ y in (-1 : ℝ)..1, a y ^ 2
  set B := ∫ y in (-1 : ℝ)..1, b y ^ 2
  set C := ∫ y in (-1 : ℝ)..1, a y * b y
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hI fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hI fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1, (t * a y - b y) ^ 2 :=
      intervalIntegral.integral_nonneg hI fun _ _ ↦ sq_nonneg _
    have hexp : (fun y : ℝ ↦ (t * a y - b y) ^ 2) =
        fun y : ℝ ↦ t ^ 2 * a y ^ 2 - 2 * t * (a y * b y) + b y ^ 2 := funext fun y ↦ by ring
    rw [hexp, intervalIntegral.integral_add ((ha2.const_mul (t ^ 2)).sub (hab.const_mul (2 * t)))
        hb2, intervalIntegral.integral_sub (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have hq := hquad ((B + 1) / (2 * C))
        rw [hA, mul_zero, zero_sub] at hq
        have heq : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
        linarith
      rw [hA, hC0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
      have hq := hquad (C / A)
      have hmul := mul_nonneg hA_pos.le hq
      have hid : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA]; ring
      linarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B

private theorem tsum_mul_le_sqrt_mul_sqrt {a b : ℤ → ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (ha2 : Summable (fun n ↦ a n ^ 2)) (hb2 : Summable (fun n ↦ b n ^ 2)) :
    Summable (fun n ↦ a n * b n) ∧
    ∑' n, a n * b n ≤ Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2) := by
  have hab : Summable (fun n ↦ a n * b n) := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (ha0 n) (hb0 n))
    (fun n ↦ by nlinarith [sq_nonneg (a n - b n)])
    ((ha2.add hb2).div_const 2)
  refine ⟨hab, Real.tsum_le_of_sum_le (fun n ↦ mul_nonneg (ha0 n) (hb0 n)) fun s ↦ ?_⟩
  have hfin : (∑ n ∈ s, a n * b n) ^ 2 ≤ (∑ n ∈ s, a n ^ 2) * ∑ n ∈ s, b n ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsum_nn : 0 ≤ ∑ n ∈ s, a n * b n := Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha0 n) (hb0 n)
  have ha_le : ∑ n ∈ s, a n ^ 2 ≤ ∑' n, a n ^ 2 := ha2.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  have hb_le : ∑ n ∈ s, b n ^ 2 ≤ ∑' n, b n ^ 2 := hb2.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  have ha_tsum_nn : 0 ≤ ∑' n, a n ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  calc ∑ n ∈ s, a n * b n
      = Real.sqrt ((∑ n ∈ s, a n * b n) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((∑ n ∈ s, a n ^ 2) * ∑ n ∈ s, b n ^ 2) := Real.sqrt_le_sqrt hfin
    _ ≤ Real.sqrt ((∑' n, a n ^ 2) * ∑' n, b n ^ 2) := Real.sqrt_le_sqrt
        (mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ha_tsum_nn)
    _ = Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2) := Real.sqrt_mul ha_tsum_nn _

/-- Fourier-analytic Cauchy–Schwarz bound for the horizontal difference-quotient $L^2$ pairing:
$\bigl|\int_0^{2\pi L}\int_{-1}^1 D_1^h f\,D_1^h w\,dy\,dx_1\bigr| \le
\|f\|_{L^2(\Omega_L)}\,\|\partial_1 D_1^h w\|_{L^2(\Omega_L)}$. -/
theorem abs_integral_horizDiffQuot_inner_le {L h : ℝ} (hL : 0 < L) (hh : h ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {f w : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f closedChannelStrip)
    (hf_per : IsHorizPeriodic L f) (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) :
    |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1,
        horizDiffQuot h f (pt2 x₁ y) * horizDiffQuot h w (pt2 x₁ y)| ≤
      Real.sqrt (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1,
        (f (pt2 x₁ y)) ^ 2) *
      Real.sqrt (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1,
        (fderiv ℝ (horizDiffQuot h w) (pt2 x₁ y)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) ^ 2) := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨V, hV, hstripV, hDw_cd⟩ := exists_contDiffOn_horizDiffQuot hU hstrip hw h
  have hDf_cont : ContinuousOn (horizDiffQuot h f) closedChannelStrip :=
    continuousOn_horizDiffQuot h hf
  have hDw_cont : ContinuousOn (horizDiffQuot h w) closedChannelStrip :=
    hDw_cd.continuousOn.mono hstripV
  have hDw_per : IsHorizPeriodic L (horizDiffQuot h w) := isHorizPeriodic_horizDiffQuot h hw_per
  let dDw : E2 → ℝ := fun x ↦ fderiv ℝ (horizDiffQuot h w) x e₀
  have hdDw_cont : ContinuousOn dDw closedChannelStrip :=
    ((hDw_cd.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const).mono hstripV
  have hpars := parseval_periodicCell_inner hL hDf_cont hDw_cont
  have hpf := parseval_periodicCell hL hf
  have hpd := parseval_periodicCell hL hdDw_cont
  let c : ℤ → ℝ := fun n ↦
    ∫ y in (-1 : ℝ)..1, (horizFourierCoeff L (horizDiffQuot h f) n y *
      star (horizFourierCoeff L (horizDiffQuot h w) n y)).re
  let a : ℤ → ℝ := fun n ↦ Real.sqrt (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L f n y‖ ^ 2)
  let b : ℤ → ℝ := fun n ↦ Real.sqrt (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L dDw n y‖ ^ 2)
  have ha0 : ∀ n, 0 ≤ a n := fun _ ↦ Real.sqrt_nonneg _
  have hb0 : ∀ n, 0 ≤ b n := fun _ ↦ Real.sqrt_nonneg _
  have ha_sq : ∀ n, a n ^ 2 = ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L f n y‖ ^ 2 := fun n ↦
    Real.sq_sqrt (intervalIntegral.integral_nonneg hI fun _ _ ↦ sq_nonneg _)
  have hb_sq : ∀ n, b n ^ 2 = ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L dDw n y‖ ^ 2 := fun n ↦
    Real.sq_sqrt (intervalIntegral.integral_nonneg hI fun _ _ ↦ sq_nonneg _)
  have hpt : ∀ n : ℤ, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |(horizFourierCoeff L (horizDiffQuot h f) n y *
        star (horizFourierCoeff L (horizDiffQuot h w) n y)).re| ≤
      ‖horizFourierCoeff L f n y‖ * ‖horizFourierCoeff L dDw n y‖ := fun n y hy ↦ by
    by_cases hn : n = 0
    · subst hn
      rw [horizFourierCoeff_horizDiffQuot hL hh hf_per hf 0 hy]
      simp only [AddCircle.fourier_zero, sub_self, zero_div, zero_mul, Complex.zero_re, abs_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hmul := norm_fourier_sub_one_div_le hL hh n
      have hd_eq := horizFourierCoeff_horizDeriv hL hV hstripV hDw_cd hDw_per n hy
      have hdn : ‖horizFourierCoeff L dDw n y‖ =
          |horizFreq L n| * ‖horizFourierCoeff L (horizDiffQuot h w) n y‖ := by
        change ‖horizFourierCoeff L (fun x ↦ fderiv ℝ (horizDiffQuot h w) x e₀) n y‖ = _
        rw [hd_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |(horizFourierCoeff L (horizDiffQuot h f) n y *
            star (horizFourierCoeff L (horizDiffQuot h w) n y)).re|
          ≤ ‖horizFourierCoeff L (horizDiffQuot h f) n y *
              star (horizFourierCoeff L (horizDiffQuot h w) n y)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖(AddCircle.fourier n (h : AddCircle (2 * Real.pi * L)) - 1 : ℂ) / (h : ℂ)‖ *
              ‖horizFourierCoeff L f n y‖ * ‖horizFourierCoeff L (horizDiffQuot h w) n y‖ := by
            rw [norm_mul, norm_star, horizFourierCoeff_horizDiffQuot hL hh hf_per hf n hy, norm_mul]
        _ ≤ |horizFreq L n| * ‖horizFourierCoeff L f n y‖ *
              ‖horizFourierCoeff L (horizDiffQuot h w) n y‖ := by gcongr
        _ = ‖horizFourierCoeff L f n y‖ *
              (|horizFreq L n| * ‖horizFourierCoeff L (horizDiffQuot h w) n y‖) := by ring
        _ = ‖horizFourierCoeff L f n y‖ * ‖horizFourierCoeff L dDw n y‖ := by rw [hdn]
  have hc_le : ∀ n : ℤ, |c n| ≤ a n * b n := fun n ↦ by
    have hca : ContinuousOn (fun y ↦ ‖horizFourierCoeff L f n y‖) (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_horizFourierCoeff hL hf n).norm
    have hcb : ContinuousOn (fun y ↦ ‖horizFourierCoeff L dDw n y‖) (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_horizFourierCoeff hL hdDw_cont n).norm
    have hcc : IntervalIntegrable (fun y ↦ (horizFourierCoeff L (horizDiffQuot h f) n y *
        star (horizFourierCoeff L (horizDiffQuot h w) n y)).re) volume (-1) 1 :=
      Complex.continuous_re.comp_continuousOn
        ((continuousOn_horizFourierCoeff hL hDf_cont n).mul
          (continuous_star.comp_continuousOn
            (continuousOn_horizFourierCoeff hL hDw_cont n))) |>.intervalIntegrable_of_Icc hI
    calc |c n|
        ≤ ∫ y in (-1 : ℝ)..1, |(horizFourierCoeff L (horizDiffQuot h f) n y *
            star (horizFourierCoeff L (horizDiffQuot h w) n y)).re| :=
          intervalIntegral.abs_integral_le_integral_abs hI
      _ ≤ ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L f n y‖ * ‖horizFourierCoeff L dDw n y‖ :=
          intervalIntegral.integral_mono_on hI hcc.abs ((hca.mul hcb).intervalIntegrable_of_Icc hI)
            (hpt n)
      _ ≤ a n * b n := intervalIntegral_mul_le_sqrt_mul_sqrt hca hcb
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha0 hb0
    (hpf.1.congr fun n ↦ (ha_sq n).symm) (hpd.1.congr fun n ↦ (hb_sq n).symm)
  have hsum_abs : Summable (fun n ↦ |c n|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hc_le hcs.1
  have habs_tsum : |∑' n : ℤ, c n| ≤ ∑' n : ℤ, a n * b n := by
    calc |∑' n : ℤ, c n|
        = ‖∑' n : ℤ, c n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℤ, ‖c n‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
      _ = ∑' n : ℤ, |c n| := tsum_congr fun _ ↦ Real.norm_eq_abs _
      _ ≤ ∑' n : ℤ, a n * b n := hsum_abs.tsum_le_tsum hc_le hcs.1
  rw [hpars.2, abs_mul, abs_of_pos hP]
  calc (2 * Real.pi * L) * |∑' n : ℤ, c n|
      ≤ (2 * Real.pi * L) * ∑' n : ℤ, a n * b n := mul_le_mul_of_nonneg_left habs_tsum hP.le
    _ ≤ (2 * Real.pi * L) * (Real.sqrt (∑' n : ℤ, a n ^ 2) * Real.sqrt (∑' n : ℤ, b n ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs.2 hP.le
    _ = (Real.sqrt (2 * Real.pi * L) * Real.sqrt (∑' n : ℤ, a n ^ 2)) *
          (Real.sqrt (2 * Real.pi * L) * Real.sqrt (∑' n : ℤ, b n ^ 2)) := by
        have hsq : Real.sqrt (2 * Real.pi * L) * Real.sqrt (2 * Real.pi * L) = 2 * Real.pi * L :=
          Real.mul_self_sqrt hP.le
        calc (2 * Real.pi * L) * (Real.sqrt (∑' n : ℤ, a n ^ 2) * Real.sqrt (∑' n : ℤ, b n ^ 2))
            = (Real.sqrt (2 * Real.pi * L) * Real.sqrt (2 * Real.pi * L)) *
                (Real.sqrt (∑' n : ℤ, a n ^ 2) * Real.sqrt (∑' n : ℤ, b n ^ 2)) := by rw [hsq]
          _ = (Real.sqrt (2 * Real.pi * L) * Real.sqrt (∑' n : ℤ, a n ^ 2)) *
                (Real.sqrt (2 * Real.pi * L) * Real.sqrt (∑' n : ℤ, b n ^ 2)) := by ring
    _ = Real.sqrt ((2 * Real.pi * L) * ∑' n : ℤ, a n ^ 2) *
          Real.sqrt ((2 * Real.pi * L) * ∑' n : ℤ, b n ^ 2) := by
        rw [← Real.sqrt_mul hP.le, ← Real.sqrt_mul hP.le]
    _ = Real.sqrt (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1, (f (pt2 x₁ y)) ^ 2) *
          Real.sqrt (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1,
            (dDw (pt2 x₁ y)) ^ 2) := by
        simp_rw [ha_sq, hb_sq, ← hpf.2, ← hpd.2]

end PaperLib.NavierSlip
