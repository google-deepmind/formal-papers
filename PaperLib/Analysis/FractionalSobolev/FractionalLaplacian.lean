module

public import PaperLib.Analysis.FractionalSobolev.PoissonKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise and Distributional Fractional Laplacian on `L_s(E)`

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional order `0 < s < 1`, this module develops the pointwise fractional Laplacian on Schwartz
and smooth compactly supported test functions, the distributional pairing on the weighted tail
space `L_s(E)`, the nonsingular exterior kernel characterization on open sets where `g = 0` a.e.,
and compatibility with `PaperLib.RealFracSobolev.fracDirichletForm`:

1. **Pointwise fractional Laplacian (`fracLaplacianPointwise`, `fracLaplacianPointwiseC`)**:
   for `φ : E → ℝ` (or `E → ℂ`), the symmetric second-difference formula
   `(-Δ)^s φ(x) = -(c_{n, 2s} / 2) ∫ (φ(x + h) + φ(x - h) - 2 φ(x)) / ‖h‖^{n + 2s} dh`
   converges absolutely for every Schwartz (and in particular smooth compactly supported) function
   and obeys the tail estimate `|(-Δ)^s φ(x)| ≤ C / (1 + ‖x‖^{n + 2s})`. Off `tsupport φ`, it
   collapses to the exterior kernel integral `-c_{n, 2s} ∫ φ(y) / ‖x - y‖^{n + 2s} dy`.
2. **Distributional pairing on `L_s(E)` (`fracLaplacianPairing`, `IsFracLaplacianZeroOn`)**:
   `⟨(-Δ)^s g, φ⟩ := ∫ g(x) (-Δ)^s φ(x) dx` is absolutely integrable for every `g ∈ L_s(E)` and
   every smooth compactly supported test function `φ`, and agrees with `u.fracDirichletForm` when
   `u ∈ RealFracSobolev E s` (`fracLaplacianPairing_eq_fracDirichletForm`).
3. **Exterior kernel representation (`isFracLaplacianZeroOn_iff_exterior_eq_zero`)**:
   if `g ∈ L_s(E)` vanishes a.e. on an open set `V`, then `IsFracLaplacianZeroOn s g V` holds if
   and only if the continuous exterior integral `x ↦ ∫_{Vᶜ} g(z) / ‖x - z‖^{n + 2s} dz` vanishes
   identically on `V`.

## Main declarations

* `TauCeti.RealFracSobolev.fracLaplacianPointwise`,
  `TauCeti.RealFracSobolev.fracLaplacianPointwiseC`,
  `TauCeti.RealFracSobolev.integrable_second_diff_div_rpow_schwartz`,
  `TauCeti.RealFracSobolev.exists_bound_fracLaplacianPointwise_schwartz`,
  `TauCeti.RealFracSobolev.fracLaplacianPointwise_eq_of_notMem_tsupport`:
  pointwise fractional Laplacian, Schwartz tail decay, and exterior kernel formula.
* `TauCeti.RealFracSobolev.fracLaplacianPairing`,
  `TauCeti.RealFracSobolev.integrable_mul_fracLaplacianPointwise`,
  `TauCeti.RealFracSobolev.IsFracLaplacianZeroOn`,
  `TauCeti.RealFracSobolev.isFracLaplacianZeroOn_iff`,
  `TauCeti.RealFracSobolev.isFracLaplacianZeroOn_const`,
  `TauCeti.RealFracSobolev.exists_not_isFracLaplacianZeroOn_univ`:
  distributional fractional Laplacian pairing, local vanishing predicate, and nontrivial witnesses.
* `TauCeti.RealFracSobolev.integrableOn_exterior_fracKernel`,
  `TauCeti.RealFracSobolev.continuousOn_exterior_fracIntegral`,
  `TauCeti.RealFracSobolev.fracLaplacianPairing_eq_exterior`,
  `TauCeti.RealFracSobolev.isFracLaplacianZeroOn_iff_exterior_eq_zero`,
  `TauCeti.RealFracSobolev.fracLaplacianPairing_eq_fracDirichletForm`:
  exterior kernel representation and compatibility with `RealFracSobolev.fracDirichletForm`.

## References

* Gunther Uhlmann, Philipp Zimmermann, *Fractional Calderón problem with
  $L^{\infty}$-conductivities*, arXiv:2610.17524 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real SchwartzMap Topology

section PointwiseFracLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise fractional Laplacian `(-Δ)^s φ` of a real-valued function `φ : E → ℝ`, defined by
the symmetric second-difference integral
`-(c_{n, 2s} / 2) * ∫ h, (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ (n + 2s)`. -/
def fracLaplacianPointwise (s : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
    ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

/-- Definitional formula for `fracLaplacianPointwise`. -/
theorem fracLaplacianPointwise_def (s : ℝ) (φ : E → ℝ) (x : E) :
    fracLaplacianPointwise s φ x =
      -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
        ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by rfl

@[simp]
theorem fracLaplacianPointwise_zero (s : ℝ) (x : E) :
    fracLaplacianPointwise s (0 : E → ℝ) x = 0 := by
  simp [fracLaplacianPointwise]

/-- Pointwise fractional Laplacian `(-Δ)^s φ` of a complex-valued function `φ : E → ℂ`, defined by
the symmetric second-difference integral. -/
def fracLaplacianPointwiseC (s : ℝ) (φ : E → ℂ) (x : E) : ℂ :=
  -(((MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2 : ℝ) : ℂ)) *
    ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
      ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)

/-- Definitional formula for `fracLaplacianPointwiseC`. -/
theorem fracLaplacianPointwiseC_def (s : ℝ) (φ : E → ℂ) (x : E) :
    fracLaplacianPointwiseC s φ x =
      -(((MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2 : ℝ) : ℂ)) *
        ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
          ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ) := by rfl

@[simp]
theorem fracLaplacianPointwiseC_zero (s : ℝ) (x : E) :
    fracLaplacianPointwiseC s (0 : E → ℂ) x = 0 := by
  simp [fracLaplacianPointwiseC]

/-- On real-valued functions embedded in `ℂ`, `fracLaplacianPointwiseC` agrees with
`fracLaplacianPointwise`. -/
theorem fracLaplacianPointwiseC_ofReal (s : ℝ) (φ : E → ℝ) (x : E) :
    fracLaplacianPointwiseC s (fun y ↦ (φ y : ℂ)) x = (fracLaplacianPointwise s φ x : ℂ) := by
  rw [fracLaplacianPointwiseC_def, fracLaplacianPointwise_def, Complex.ofReal_mul,
    Complex.ofReal_neg]
  congr 1
  have heq : (fun h : E ↦
      ((φ (x + h) : ℂ) + (φ (x - h) : ℂ) - 2 * (φ x : ℂ)) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) =
      fun h : E ↦ Complex.ofRealCLM ((φ (x + h) + φ (x - h) - 2 * φ x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    ext h; simp [Complex.ofRealCLM_apply]
  rw [heq]
  by_cases hint : Integrable (fun h : E ↦ (φ (x + h) + φ (x - h) - 2 * φ x) /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume
  · exact Complex.ofRealCLM.integral_comp_comm hint
  · have hnot : ¬ Integrable (fun h : E ↦ Complex.ofRealCLM
        ((φ (x + h) + φ (x - h) - 2 * φ x) /
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume := fun hc ↦
      hint (by simpa [Function.comp_def] using Complex.reCLM.integrable_comp hc)
    rw [integral_undef hint, integral_undef hnot, Complex.ofReal_zero]

/-- Real part of `fracLaplacianPointwiseC` equals `fracLaplacianPointwise` of the real part. -/
theorem re_fracLaplacianPointwiseC (s : ℝ) (φ : E → ℂ) (x : E)
    (hint : Integrable (fun h : E ↦ (φ (x + h) + φ (x - h) - 2 * φ x) /
      ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) volume) :
    (fracLaplacianPointwiseC s φ x).re = fracLaplacianPointwise s (fun y ↦ (φ y).re) x := by
  rw [fracLaplacianPointwiseC_def, fracLaplacianPointwise_def, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]
  congr 1
  change Complex.reCLM (∫ h : E, _) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (.of_forall fun h ↦ by simp [Complex.reCLM_apply, Complex.div_ofReal_re])

/-- Imaginary part of `fracLaplacianPointwiseC` equals `fracLaplacianPointwise` of the imaginary
part. -/
theorem im_fracLaplacianPointwiseC (s : ℝ) (φ : E → ℂ) (x : E)
    (hint : Integrable (fun h : E ↦ (φ (x + h) + φ (x - h) - 2 * φ x) /
      ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) volume) :
    (fracLaplacianPointwiseC s φ x).im = fracLaplacianPointwise s (fun y ↦ (φ y).im) x := by
  rw [fracLaplacianPointwiseC_def, fracLaplacianPointwise_def, ← Complex.ofReal_neg,
    Complex.im_ofReal_mul]
  congr 1
  change Complex.imCLM (∫ h : E, _) = _
  rw [← Complex.imCLM.integral_comp_comm hint]
  exact integral_congr_ae (.of_forall fun h ↦ by simp [Complex.imCLM_apply, Complex.div_ofReal_im])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Second-difference estimate on a convex neighborhood: if `‖D²φ‖ ≤ M` on `closedBall x ‖h‖`,
then `‖φ (x + h) + φ (x - h) - 2 • φ x‖ ≤ 2 * M * ‖h‖ ^ 2`. -/
private theorem norm_second_diff_le_of_fderiv_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {x h : E} {M : ℝ}
    (hbdd : ∀ y ∈ closedBall x ‖h‖, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M) :
    ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ ≤ 2 * M * ‖h‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ φ (x + t • h) + φ (x - t • h) - (2 : ℝ) • φ x
  let g' : ℝ → F := fun t ↦ (fderiv ℝ φ (x + t • h) - fderiv ℝ φ (x - t • h)) h
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hfd_diff : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
  have hdiff : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun u : ℝ ↦ x - u • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hf1 : HasDerivAt (fun u : ℝ ↦ φ (x + u • h)) (fderiv ℝ φ (x + t • h) h) t :=
      hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
    have hf2 : HasDerivAt (fun u : ℝ ↦ φ (x - u • h)) (-(fderiv ℝ φ (x - t • h) h)) t := by
      simpa [Function.comp_def] using hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t h2
    convert (hf1.add hf2).sub_const ((2 : ℝ) • φ x) using 1
    simp [g', sub_eq_add_neg]
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hseg : ∀ y ∈ closedBall x ‖h‖, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M := fun y hy ↦ by
      have hn : ‖iteratedFDeriv ℝ 1 (fderiv ℝ φ) y‖ = ‖iteratedFDeriv ℝ 2 φ y‖ :=
        norm_iteratedFDeriv_fderiv
      rw [norm_iteratedFDeriv_one] at hn
      exact hn ▸ hbdd y hy
    have hmem1 : x + t • h ∈ closedBall x ‖h‖ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hmem2 : x - t • h ∈ closedBall x ‖h‖ := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hfd_diff.differentiableAt) hseg hmem2 hmem1
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbdd x (mem_closedBall_self (norm_nonneg h)))
    calc ‖g' t‖ ≤ ‖fderiv ℝ φ (x + t • h) - fderiv ℝ φ (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hdiff t).hasDerivWithinAt) (fun t ht ↦ hbd t ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, two_smul]
  have hg1 : g 1 = φ (x + h) + φ (x - h) - (2 : ℝ) • φ x := by simp [g]
  rw [hg1, hg0, sub_zero] at hmvt
  simpa using hmvt

/-- For any Schwartz function `φ : 𝓢(E, F)` (`F` a real normed space) and `0 < s < 1`, the
absolute second-difference kernel integral converges at every `x` and decays like
`O((1 + ‖x‖ ^ (n + 2s))⁻¹)`. -/
private theorem exists_bound_lintegral_second_diff_schwartz [Nontrivial E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (φ : 𝓢(E, F)) :
    (∀ x : E, Integrable (fun h : E ↦
      ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ≤
          C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set n : ℕ := Module.finrank ℝ E
  set N : ℝ := (n : ℝ)
  set α : ℝ := N + 2 * s
  have hα_pos : 0 < α := by positivity
  have hball_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (2 - α)) (ball (0 : E) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow hd (C := 1) (α := α - 2)
      (by dsimp only [α]; linarith) (.of_forall fun h ↦ ?_)
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), one_mul]
    exact le_of_eq (by congr 1; ring)
  have hcompl_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (ball (0 : E) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun h : E ↦ 2 ^ α * (1 + ‖h‖) ^ (-α)) (ball (0 : E) 1)ᶜ volume :=
      ((integrable_one_add_norm (μ := (volume : Measure E)) (r := α)
        (by dsimp only [α, N]; linarith)).const_mul _).integrableOn
    refine hdom.mono' (measurable_norm.pow_const _).aestronglyMeasurable.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun h hh ↦ ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    have hge1 : 1 ≤ ‖h‖ := by simpa [mem_ball, dist_zero_right] using hh
    have h1 : (2 * ‖h‖) ^ (-α) ≤ (1 + ‖h‖) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hα_pos.le)
    rw [Real.mul_rpow zero_le_two (by linarith : 0 ≤ ‖h‖), Real.rpow_neg zero_le_two] at h1
    calc ‖h‖ ^ (-α) = 2 ^ α * ((2 ^ α)⁻¹ * ‖h‖ ^ (-α)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ 2 ^ α * (1 + ‖h‖) ^ (-α) := mul_le_mul_of_nonneg_left h1 (by positivity)
  set I₁ : ℝ := ∫ h in ball (0 : E) 1, ‖h‖ ^ (2 - α)
  set I₂ : ℝ := ∫ h in (ball (0 : E) 1)ᶜ, ‖h‖ ^ (-α)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by positivity
  set S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  set S₂ : ℝ := SchwartzMap.seminorm ℝ 0 2 φ
  have hS₀_nn : 0 ≤ S₀ := apply_nonneg _ _
  have hS₂_nn : 0 ≤ S₂ := apply_nonneg _ _
  have hmeas : ∀ x : E, AEStronglyMeasurable (fun h : E ↦
      ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) volume := fun x ↦ by
    have hm1 : Continuous (fun h : E ↦ ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖) := by fun_prop
    exact (hm1.aestronglyMeasurable.mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable).congr
      (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  have hpt_ball : ∀ x h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
      2 * S₂ * ‖h‖ ^ (2 - α) := fun x h ↦ by
    have hsec := norm_second_diff_le_of_fderiv_bound (φ.smooth ⊤) (x := x) (h := h)
      (fun y _ ↦ SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 2 y)
    by_cases h0 : h = 0
    · subst h0; simp only [norm_zero, Real.zero_rpow hα_pos.ne', div_zero]; positivity
    · calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
          ≤ (2 * S₂ * ‖h‖ ^ 2) / ‖h‖ ^ α := by gcongr
        _ = 2 * S₂ * ‖h‖ ^ (2 - α) := by
            rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub (norm_pos_iff.mpr h0)]
  have hpt_compl : ∀ x h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
      4 * S₀ * ‖h‖ ^ (-α) := fun x h ↦ by
    have htri : ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ ≤ 4 * S₀ := by
      have h1 := φ.norm_le_seminorm ℝ (x + h)
      have h2 := φ.norm_le_seminorm ℝ (x - h)
      have h3 := φ.norm_le_seminorm ℝ x
      calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖
          ≤ ‖φ (x + h) + φ (x - h)‖ + ‖(2 : ℝ) • φ x‖ := norm_sub_le _ _
        _ ≤ ‖φ (x + h)‖ + ‖φ (x - h)‖ + 2 * ‖φ x‖ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two]
            linarith [norm_add_le (φ (x + h)) (φ (x - h))]
        _ ≤ 4 * S₀ := by linarith
    calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
        ≤ (4 * S₀) / ‖h‖ ^ α := by gcongr
      _ = 4 * S₀ * ‖h‖ ^ (-α) := by rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg h)]
  have hint : ∀ x : E, Integrable (fun h : E ↦
      ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) volume := fun x ↦ by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
    exact IntegrableOn.union
      ((hball_int.const_mul (2 * S₂)).mono' (hmeas x).restrict
        (.of_forall fun h ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_ball x h))
      ((hcompl_int.const_mul (4 * S₀)).mono' (hmeas x).restrict
        (.of_forall fun h ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_compl x h))
  refine ⟨hint, ?_⟩
  set k : ℕ := n + 2
  have hk_ge : α ≤ (k : ℝ) := by dsimp only [α, N, k]; push_cast; linarith
  set Sk₀ : ℝ := SchwartzMap.seminorm ℝ k 0 φ
  set Sk₂ : ℝ := SchwartzMap.seminorm ℝ k 2 φ
  have hSk₀_nn : 0 ≤ Sk₀ := apply_nonneg _ _
  have hSk₂_nn : 0 ≤ Sk₂ := apply_nonneg _ _
  have hφ_int : Integrable (fun y : E ↦ ‖φ y‖) volume := (φ.integrable (μ := volume)).norm
  set L₁ : ℝ := ∫ y : E, ‖φ y‖
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
  set Cnear : ℝ := (2 * S₂ * I₁ + 4 * S₀ * I₂) * (1 + (2 : ℝ) ^ α)
  set Cfar : ℝ := 2 * (2 * 2 ^ k * Sk₂ * I₁ + 4 * 2 ^ k * Sk₀ * I₂ +
    2 ^ α * (2 * L₁) + 2 * Sk₀ * I₂)
  refine ⟨max Cnear Cfar, le_trans (by positivity : (0 : ℝ) ≤ Cnear) (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have htot : ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
        2 * S₂ * I₁ + 4 * S₀ * I₂ := by
      rw [← integral_add_compl (s := ball (0 : E) 1) isOpen_ball.measurableSet (hint x)]
      refine add_le_add ?_ ?_
      · rw [← integral_const_mul]
        exact setIntegral_mono_on (hint x).integrableOn (hball_int.const_mul (2 * S₂))
          isOpen_ball.measurableSet fun h _ ↦ hpt_ball x h
      · rw [← integral_const_mul]
        exact setIntegral_mono_on (hint x).integrableOn (hcompl_int.const_mul (4 * S₀))
          isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ hpt_compl x h
    have hden_pos : 0 < 1 + ‖x‖ ^ α := by positivity
    rw [le_div_iff₀ hden_pos]
    calc (∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) * (1 + ‖x‖ ^ α)
        ≤ (2 * S₂ * I₁ + 4 * S₀ * I₂) * (1 + (2 : ℝ) ^ α) :=
          mul_le_mul htot (by gcongr) hden_pos.le (by positivity)
      _ ≤ max Cnear Cfar := le_max_left _ _
  · replace hx : 2 < ‖x‖ := lt_of_not_ge hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ge1 : 1 ≤ ‖x‖ := by linarith
    have hx_pow : ‖x‖ ^ α ≤ ‖x‖ ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 hk_ge
    have hdecay_ball : ∀ y : E, ‖x‖ / 2 ≤ ‖y‖ →
        ‖φ y‖ ≤ 2 ^ k * Sk₀ / ‖x‖ ^ α := fun y hy ↦ by
      have h1 : ‖y‖ ^ k * ‖φ y‖ ≤ Sk₀ := by
        simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ k 0 φ y
      have h2 : (‖x‖ / 2) ^ k ≤ ‖y‖ ^ k := pow_le_pow_left₀ (by linarith) hy k
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hx_pos α)]
      have h4 : (‖x‖ / 2) ^ k * ‖φ y‖ ≤ Sk₀ :=
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)] at h4
      calc ‖φ y‖ * ‖x‖ ^ α ≤ ‖φ y‖ * ‖x‖ ^ k := mul_le_mul_of_nonneg_left hx_pow (norm_nonneg _)
        _ ≤ 2 ^ k * Sk₀ := by linarith
    have hdecay_d2 : ∀ y : E, ‖x‖ / 2 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ 2 φ y‖ ≤ 2 ^ k * Sk₂ / ‖x‖ ^ α := fun y hy ↦ by
      have h1 : ‖y‖ ^ k * ‖iteratedFDeriv ℝ 2 φ y‖ ≤ Sk₂ := SchwartzMap.le_seminorm ℝ k 2 φ y
      have h2 : (‖x‖ / 2) ^ k ≤ ‖y‖ ^ k := pow_le_pow_left₀ (by linarith) hy k
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hx_pos α)]
      have h4 : (‖x‖ / 2) ^ k * ‖iteratedFDeriv ℝ 2 φ y‖ ≤ Sk₂ :=
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)] at h4
      calc ‖iteratedFDeriv ℝ 2 φ y‖ * ‖x‖ ^ α
          ≤ ‖iteratedFDeriv ℝ 2 φ y‖ * ‖x‖ ^ k := mul_le_mul_of_nonneg_left hx_pow (norm_nonneg _)
        _ ≤ 2 ^ k * Sk₂ := by linarith
    have hφx : ‖φ x‖ ≤ Sk₀ / ‖x‖ ^ α := by
      have h1 : ‖x‖ ^ k * ‖φ x‖ ≤ Sk₀ := by
        simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ k 0 φ x
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hx_pos α)]
      calc ‖φ x‖ * ‖x‖ ^ α ≤ ‖φ x‖ * ‖x‖ ^ k := mul_le_mul_of_nonneg_left hx_pow (norm_nonneg _)
        _ ≤ Sk₀ := by linarith
    have hsub : ball (0 : E) 1 ⊆ ball (0 : E) (‖x‖ / 2) := ball_subset_ball (by linarith)
    have hsplit1 : ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α =
        (∫ h in ball (0 : E) (‖x‖ / 2), ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) +
        (∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) :=
      (integral_add_compl isOpen_ball.measurableSet (hint x)).symm
    have hsplit2 :
        ∫ h in ball (0 : E) (‖x‖ / 2), ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α =
        (∫ h in ball (0 : E) 1, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) +
        (∫ h in ball (0 : E) (‖x‖ / 2) \ ball (0 : E) 1,
          ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α) := by
      have hunion : ball (0 : E) 1 ∪ (ball (0 : E) (‖x‖ / 2) \ ball (0 : E) 1) =
          ball (0 : E) (‖x‖ / 2) := union_sdiff_cancel hsub
      conv_lhs => rw [← hunion]
      exact setIntegral_union disjoint_sdiff_self_right
        (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        (hint x).integrableOn (hint x).integrableOn
    have hp1 : ∫ h in ball (0 : E) 1, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
        (2 * 2 ^ k * Sk₂ / ‖x‖ ^ α) * I₁ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint x).integrableOn (hball_int.const_mul _)
        isOpen_ball.measurableSet fun h hh ↦ ?_
      have hh1 : ‖h‖ < 1 := by simpa [mem_ball, dist_zero_right] using hh
      have hsec := norm_second_diff_le_of_fderiv_bound (φ.smooth ⊤)
        (M := 2 ^ k * Sk₂ / ‖x‖ ^ α) (x := x) (h := h) fun y hy ↦ by
        refine hdecay_d2 y ?_
        have hdy : ‖y - x‖ ≤ ‖h‖ := by simpa [mem_closedBall, dist_eq_norm] using hy
        have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
          calc ‖x‖ = ‖y - (y - x)‖ := by abel_nf
            _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
        linarith
      by_cases h0 : h = 0
      · subst h0; simp only [norm_zero, Real.zero_rpow hα_pos.ne', div_zero]; positivity
      · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
        calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
            ≤ (2 * (2 ^ k * Sk₂ / ‖x‖ ^ α) * ‖h‖ ^ 2) / ‖h‖ ^ α := by gcongr
          _ = (2 * 2 ^ k * Sk₂ / ‖x‖ ^ α) * (‖h‖ ^ (2 : ℝ) / ‖h‖ ^ α) := by
              rw [Real.rpow_two]; ring
          _ = (2 * 2 ^ k * Sk₂ / ‖x‖ ^ α) * ‖h‖ ^ (2 - α) := by rw [← Real.rpow_sub hnp]
    have hp2 : ∫ h in ball (0 : E) (‖x‖ / 2) \ ball (0 : E) 1,
        ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
        (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) * I₂ := by
      calc ∫ h in ball (0 : E) (‖x‖ / 2) \ ball (0 : E) 1,
            ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
          ≤ ∫ h in ball (0 : E) (‖x‖ / 2) \ ball (0 : E) 1,
              (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) * ‖h‖ ^ (-α) := by
            refine setIntegral_mono_on (hint x).integrableOn
              ((hcompl_int.mono_set (sdiff_subset_compl _ _)).const_mul _)
              (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun h hh ↦ ?_
            have hh_lt : ‖h‖ < ‖x‖ / 2 := by simpa [mem_ball, dist_zero_right] using hh.1
            have h1 : ‖x‖ / 2 ≤ ‖x + h‖ := by
              have := norm_sub_le (x + h) h
              rw [add_sub_cancel_right] at this; linarith
            have h2 : ‖x‖ / 2 ≤ ‖x - h‖ := by
              have := norm_add_le (x - h) h
              rw [sub_add_cancel] at this; linarith
            have h3 : ‖x‖ / 2 ≤ ‖x‖ := by linarith
            have htri : ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ ≤ 4 * 2 ^ k * Sk₀ / ‖x‖ ^ α := by
              calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖
                  ≤ ‖φ (x + h) + φ (x - h)‖ + ‖(2 : ℝ) • φ x‖ := norm_sub_le _ _
                _ ≤ ‖φ (x + h)‖ + ‖φ (x - h)‖ + 2 * ‖φ x‖ := by
                    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
                    linarith [norm_add_le (φ (x + h)) (φ (x - h))]
                _ ≤ 2 ^ k * Sk₀ / ‖x‖ ^ α + 2 ^ k * Sk₀ / ‖x‖ ^ α +
                    2 * (2 ^ k * Sk₀ / ‖x‖ ^ α) := by
                    gcongr
                    · exact hdecay_ball _ h1
                    · exact hdecay_ball _ h2
                    · exact hdecay_ball _ h3
                _ = 4 * 2 ^ k * Sk₀ / ‖x‖ ^ α := by ring
            calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
                ≤ (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) / ‖h‖ ^ α := by gcongr
              _ = (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) * ‖h‖ ^ (-α) := by
                  rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg h)]
        _ ≤ ∫ h in (ball (0 : E) 1)ᶜ, (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) * ‖h‖ ^ (-α) :=
            setIntegral_mono_set (hcompl_int.const_mul _) (.of_forall fun _ ↦ by positivity)
              (.of_forall fun _ hh ↦ hh.2)
        _ = (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) * I₂ := integral_const_mul _ _
    have hp3 : ∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ,
        ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
        (2 ^ α * (2 * L₁) + 2 * Sk₀ * I₂) / ‖x‖ ^ α := by
      have h1 : Integrable (fun h : E ↦ ‖φ (x + h)‖) volume := by
        simpa [add_comm] using hφ_int.comp_add_right x
      have h2 : Integrable (fun h : E ↦ ‖φ (x - h)‖) volume := hφ_int.comp_sub_left x
      have h12 : Integrable (fun h : E ↦ ‖φ (x + h)‖ + ‖φ (x - h)‖) volume := h1.add h2
      have h3 : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (ball (0 : E) (‖x‖ / 2))ᶜ volume :=
        hcompl_int.mono_set (compl_subset_compl.mpr hsub)
      have hdom_int : IntegrableOn (fun h : E ↦
          (2 ^ α / ‖x‖ ^ α) * (‖φ (x + h)‖ + ‖φ (x - h)‖) + (2 * ‖φ x‖) * ‖h‖ ^ (-α))
          (ball (0 : E) (‖x‖ / 2))ᶜ volume :=
        ((h12.const_mul _).integrableOn).add (h3.const_mul _)
      have hstep1 : ∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ,
          ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
          ∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ,
            ((2 ^ α / ‖x‖ ^ α) * (‖φ (x + h)‖ + ‖φ (x - h)‖) + (2 * ‖φ x‖) * ‖h‖ ^ (-α)) := by
        refine setIntegral_mono_on (hint x).integrableOn hdom_int
          isOpen_ball.isClosed_compl.measurableSet fun h hh ↦ ?_
        have hge : ‖x‖ / 2 ≤ ‖h‖ := by simpa [mem_ball, dist_zero_right] using hh
        have htri : ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ ≤
            ‖φ (x + h)‖ + ‖φ (x - h)‖ + 2 * ‖φ x‖ := by
          calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖
              ≤ ‖φ (x + h) + φ (x - h)‖ + ‖(2 : ℝ) • φ x‖ := norm_sub_le _ _
            _ ≤ ‖φ (x + h)‖ + ‖φ (x - h)‖ + 2 * ‖φ x‖ := by
                rw [norm_smul, Real.norm_of_nonneg zero_le_two]
                linarith [norm_add_le (φ (x + h)) (φ (x - h))]
        have hinv : (‖h‖ ^ α)⁻¹ ≤ 2 ^ α / ‖x‖ ^ α := by
          have hpow : (‖x‖ / 2) ^ α ≤ ‖h‖ ^ α := Real.rpow_le_rpow (by linarith) hge hα_pos.le
          rw [Real.div_rpow hx_pos.le zero_le_two] at hpow
          have := inv_anti₀ (by positivity) hpow
          rwa [inv_div] at this
        calc ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
            ≤ (‖φ (x + h)‖ + ‖φ (x - h)‖ + 2 * ‖φ x‖) / ‖h‖ ^ α := by gcongr
          _ = (‖φ (x + h)‖ + ‖φ (x - h)‖) * (‖h‖ ^ α)⁻¹ + (2 * ‖φ x‖) * ‖h‖ ^ (-α) := by
              rw [add_div, div_eq_mul_inv, div_eq_mul_inv, Real.rpow_neg (norm_nonneg h)]
          _ ≤ (‖φ (x + h)‖ + ‖φ (x - h)‖) * (2 ^ α / ‖x‖ ^ α) + (2 * ‖φ x‖) * ‖h‖ ^ (-α) := by
              gcongr
          _ = (2 ^ α / ‖x‖ ^ α) * (‖φ (x + h)‖ + ‖φ (x - h)‖) + (2 * ‖φ x‖) * ‖h‖ ^ (-α) := by
              ring
      have hstep2 :
          ∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ,
            ((2 ^ α / ‖x‖ ^ α) * (‖φ (x + h)‖ + ‖φ (x - h)‖) + (2 * ‖φ x‖) * ‖h‖ ^ (-α)) ≤
          (2 ^ α / ‖x‖ ^ α) * (2 * L₁) + (2 * ‖φ x‖) * I₂ := by
        rw [integral_add ((h12.const_mul _).integrableOn) (h3.const_mul _),
          integral_const_mul, integral_const_mul]
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ, (‖φ (x + h)‖ + ‖φ (x - h)‖)
              ≤ ∫ h : E, (‖φ (x + h)‖ + ‖φ (x - h)‖) :=
                setIntegral_le_integral h12 (.of_forall fun _ ↦ by positivity)
            _ = (∫ h : E, ‖φ (x + h)‖) + (∫ h : E, ‖φ (x - h)‖) := integral_add h1 h2
            _ = 2 * L₁ := by
                have ha : ∫ h : E, ‖φ (x + h)‖ = L₁ := by
                  simpa [add_comm] using integral_add_right_eq_self (fun y : E ↦ ‖φ y‖) x
                have hb : ∫ h : E, ‖φ (x - h)‖ = L₁ :=
                  integral_sub_left_eq_self (fun y : E ↦ ‖φ y‖) volume x
                linarith
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hcompl_int (.of_forall fun _ ↦ by positivity)
            (.of_forall fun _ hh ↦ compl_subset_compl.mpr hsub hh)
      calc ∫ h in (ball (0 : E) (‖x‖ / 2))ᶜ,
            ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
          ≤ (2 ^ α / ‖x‖ ^ α) * (2 * L₁) + (2 * ‖φ x‖) * I₂ := hstep1.trans hstep2
        _ ≤ (2 ^ α / ‖x‖ ^ α) * (2 * L₁) + (2 * (Sk₀ / ‖x‖ ^ α)) * I₂ := by gcongr
        _ = (2 ^ α * (2 * L₁) + 2 * Sk₀ * I₂) / ‖x‖ ^ α := by ring
    have hden_le : 1 + ‖x‖ ^ α ≤ 2 * ‖x‖ ^ α := by
      have h1 : (1 : ℝ) ≤ ‖x‖ ^ α := Real.one_le_rpow hx_ge1 hα_pos.le
      linarith
    have htot : ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α ≤
        (Cfar / 2) / ‖x‖ ^ α := by
      rw [hsplit1, hsplit2]
      calc _ ≤ (2 * 2 ^ k * Sk₂ / ‖x‖ ^ α) * I₁ + (4 * 2 ^ k * Sk₀ / ‖x‖ ^ α) * I₂ +
              (2 ^ α * (2 * L₁) + 2 * Sk₀ * I₂) / ‖x‖ ^ α := by linarith
        _ = (Cfar / 2) / ‖x‖ ^ α := by dsimp only [Cfar]; ring
    have hCfar_nn : 0 ≤ Cfar := by positivity
    calc ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ / ‖h‖ ^ α
        ≤ (Cfar / 2) / ‖x‖ ^ α := htot
      _ = Cfar / (2 * ‖x‖ ^ α) := by ring
      _ ≤ Cfar / (1 + ‖x‖ ^ α) := by gcongr
      _ ≤ max Cnear Cfar / (1 + ‖x‖ ^ α) := by gcongr; exact le_max_right _ _

/-- For every Schwartz function `φ : 𝓢(E, ℝ)` and `0 < s < 1`, the second-difference integrand
defining `fracLaplacianPointwise s φ x` is integrable at every `x`. -/
theorem integrable_second_diff_div_rpow_schwartz [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (φ : 𝓢(E, ℝ)) (x : E) :
    Integrable (fun h : E ↦
      (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  have hint := (exists_bound_lintegral_second_diff_schwartz hs₀ hs₁ φ).1 x
  refine hint.mono' ?_ (.of_forall fun h ↦ ?_)
  · have hm1 : Continuous (fun h : E ↦ φ (x + h) + φ (x - h) - 2 * φ x) := by fun_prop
    have hm2 : Measurable (fun h : E ↦ (‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹) :=
      (measurable_norm.pow_const _).inv
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  · rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), smul_eq_mul]

/-- For every complex Schwartz function `φ : 𝓢(E, ℂ)` and `0 < s < 1`, the second-difference
integrand defining `fracLaplacianPointwiseC s φ x` is integrable at every `x`. -/
theorem integrable_second_diff_div_rpow_schwartzC [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (φ : 𝓢(E, ℂ)) (x : E) :
    Integrable (fun h : E ↦
      (φ (x + h) + φ (x - h) - 2 * φ x) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) volume := by
  have hint := (exists_bound_lintegral_second_diff_schwartz hs₀ hs₁ φ).1 x
  refine hint.mono' ?_ (.of_forall fun h ↦ ?_)
  · have hm1 : Continuous (fun h : E ↦ φ (x + h) + φ (x - h) - 2 * φ x) := by fun_prop
    have hm2 : Measurable
        (fun h : E ↦ (((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ))⁻¹) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const _)).inv
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    have h2 : (2 : ℂ) * φ x = (2 : ℝ) • φ x := by simp [Complex.real_smul]
    rw [h2]

/-- Tail decay bound for `fracLaplacianPointwise` on real Schwartz functions:
`|(-Δ)^s φ(x)| ≤ C / (1 + ‖x‖ ^ (n + 2s))`. -/
theorem exists_bound_fracLaplacianPointwise_schwartz [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (φ : 𝓢(E, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      |fracLaplacianPointwise s φ x| ≤ C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  obtain ⟨_, C, hC, hbd⟩ := exists_bound_lintegral_second_diff_schwartz hs₀ hs₁ φ
  set c : ℝ := |MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2|
  refine ⟨c * C, mul_nonneg (abs_nonneg _) hC, fun x ↦ ?_⟩
  rw [fracLaplacianPointwise_def, abs_mul, abs_neg]
  calc c * |∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)|
      ≤ c * ∫ h : E, |(φ (x + h) + φ (x - h) - 2 * φ x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
    _ = c * ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
        congr 1
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        dsimp only
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), Real.norm_eq_abs,
          smul_eq_mul]
    _ ≤ c * (C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) :=
        mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
    _ = c * C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by ring

/-- Tail decay bound for `fracLaplacianPointwiseC` on complex Schwartz functions:
`‖(-Δ)^s φ(x)‖ ≤ C / (1 + ‖x‖ ^ (n + 2s))`. -/
theorem exists_bound_fracLaplacianPointwiseC_schwartz [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (φ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      ‖fracLaplacianPointwiseC s φ x‖ ≤ C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  obtain ⟨_, C, hC, hbd⟩ := exists_bound_lintegral_second_diff_schwartz hs₀ hs₁ φ
  set c : ℝ := |MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2|
  refine ⟨c * C, mul_nonneg (abs_nonneg _) hC, fun x ↦ ?_⟩
  rw [fracLaplacianPointwiseC_def, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc c * ‖∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)‖
      ≤ c * ∫ h : E, ‖(φ (x + h) + φ (x - h) - 2 * φ x) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)
    _ = c * ∫ h : E, ‖φ (x + h) + φ (x - h) - (2 : ℝ) • φ x‖ /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
        congr 1
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        dsimp only
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
        have h2 : (2 : ℂ) * φ x = (2 : ℝ) • φ x := by simp [Complex.real_smul]
        rw [h2]
    _ ≤ c * (C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) :=
        mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
    _ = c * C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by ring

/-- For smooth compactly supported `φ : E → ℝ` and `0 < s < 1`, the second-difference integrand
is integrable at every `x`. -/
theorem integrable_second_diff_div_rpow [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (x : E) :
    Integrable (fun h : E ↦
      (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  simpa [HasCompactSupport.toSchwartzMap_toFun] using
    integrable_second_diff_div_rpow_schwartz hs₀ hs₁ (hc.toSchwartzMap hφ) x

/-- Tail decay bound for `fracLaplacianPointwise` on smooth compactly supported `φ : E → ℝ`. -/
theorem exists_bound_fracLaplacianPointwise [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      |fracLaplacianPointwise s φ x| ≤ C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  simpa [fracLaplacianPointwise_def, HasCompactSupport.toSchwartzMap_toFun] using
    exists_bound_fracLaplacianPointwise_schwartz hs₀ hs₁ (hc.toSchwartzMap hφ)

/-- Outside `tsupport φ`, the pointwise fractional Laplacian `fracLaplacianPointwise s φ x` equals
the nonsingular exterior kernel integral `-c_{n, 2s} * ∫ y, φ y / ‖x - y‖ ^ (n + 2s)`. -/
theorem fracLaplacianPointwise_eq_of_notMem_tsupport {s : ℝ} (hs₀ : 0 < s)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    {x : E} (hx : x ∉ tsupport φ) :
    fracLaplacianPointwise s φ x =
      -MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        ∫ y : E, φ y / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport φ).isOpen_compl x hx
  have hint_y : Integrable (fun y : E ↦ φ y / ‖x - y‖ ^ α) volume := by
    have hφ_int : Integrable (fun y : E ↦ ‖φ y‖) volume :=
      (hφ.continuous.integrable_of_hasCompactSupport hc).norm
    have hm2 : Measurable (fun y : E ↦ (‖x - y‖ ^ α)⁻¹) :=
      ((continuous_const.sub continuous_id).measurable.norm.pow_const α).inv
    have hm : AEStronglyMeasurable (fun y : E ↦ φ y / ‖x - y‖ ^ α) volume :=
      (hφ.continuous.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
        (.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
    refine (hφ_int.const_mul (δ ^ (-α))).mono' hm (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · have hge : δ ≤ ‖x - y‖ := by
        by_contra hlt
        replace hlt : ‖x - y‖ < δ := lt_of_not_ge hlt
        have : y ∈ ball x δ := by rwa [mem_ball, dist_comm, dist_eq_norm]
        exact hball this hy
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.rpow_neg (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos hδ_pos hge (neg_nonpos.mpr hα_pos.le)
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [h0, zero_div, norm_zero]; positivity
  have hint_pos : Integrable (fun h : E ↦ φ (x + h) / ‖h‖ ^ α) volume := by
    refine (hint_y.comp_add_left x).congr (.of_forall fun h ↦ ?_)
    simp [sub_add_cancel_left, norm_neg]
  have hint_neg : Integrable (fun h : E ↦ φ (x - h) / ‖h‖ ^ α) volume := by
    refine (hint_y.comp_sub_left x).congr (.of_forall fun h ↦ ?_)
    simp [sub_sub_cancel]
  have heq_pos : ∫ h : E, φ (x + h) / ‖h‖ ^ α = ∫ y : E, φ y / ‖x - y‖ ^ α := by
    have h := integral_add_left_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ φ y / ‖x - y‖ ^ α) x
    rw [← h]
    exact integral_congr_ae (.of_forall fun h ↦ by simp [sub_add_cancel_left, norm_neg])
  have heq_neg : ∫ h : E, φ (x - h) / ‖h‖ ^ α = ∫ y : E, φ y / ‖x - y‖ ^ α := by
    have h := integral_sub_left_eq_self (fun y : E ↦ φ y / ‖x - y‖ ^ α) volume x
    rw [← h]
    exact integral_congr_ae (.of_forall fun h ↦ by simp [sub_sub_cancel])
  rw [fracLaplacianPointwise_def]
  have hsplit : ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α =
      2 * ∫ y : E, φ y / ‖x - y‖ ^ α := by
    simp_rw [hφx, mul_zero, sub_zero, add_div]
    rw [integral_add hint_pos hint_neg, heq_pos, heq_neg, two_mul]
  rw [hsplit]; ring

/-- Distributional pairing `⟨(-Δ)^s g, φ⟩ := ∫ x, g x * (-Δ)^s φ x` of a function `g : E → ℝ`
with a test function `φ : E → ℝ`. -/
def fracLaplacianPairing (s : ℝ) (g φ : E → ℝ) : ℝ :=
  ∫ x : E, g x * fracLaplacianPointwise s φ x

/-- Definitional formula for `fracLaplacianPairing`. -/
theorem fracLaplacianPairing_def (s : ℝ) (g φ : E → ℝ) :
    fracLaplacianPairing s g φ = ∫ x : E, g x * fracLaplacianPointwise s φ x := by rfl

/-- Measurability of `fracLaplacianPointwise s φ` for continuous `φ : E → ℝ`. -/
private theorem aestronglyMeasurable_fracLaplacianPointwise (s : ℝ) {φ : E → ℝ}
    (hφ : Continuous φ) :
    AEStronglyMeasurable (fracLaplacianPointwise s φ) volume := by
  have hm1 : Continuous
      (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
  have hm2 : Measurable
      (fun p : E × E ↦ (‖p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹) :=
    ((measurable_norm.comp measurable_snd).pow_const _).inv
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun x h : E ↦
      (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      ((volume : Measure E).prod volume) :=
    (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  exact (hmeas_prod.integral_prod_right').const_mul _

/-- Measurability of `fracLaplacianPointwiseC s φ` for continuous `φ : E → ℂ`. -/
private theorem aestronglyMeasurable_fracLaplacianPointwiseC (s : ℝ) {φ : E → ℂ}
    (hφ : Continuous φ) :
    AEStronglyMeasurable (fracLaplacianPointwiseC s φ) volume := by
  have hm1 : Continuous
      (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
  have hm2 : Measurable
      (fun p : E × E ↦ (((‖p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_norm.comp measurable_snd).pow_const _)).inv
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun x h : E ↦
      (φ (x + h) + φ (x - h) - 2 * φ x) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ))
      ((volume : Measure E).prod volume) :=
    (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  exact (hmeas_prod.integral_prod_right').const_mul _

/-- Absolute integrability of `x ↦ g x * (-Δ)^s φ x` for `g ∈ L_s(E)` and smooth compactly
supported `φ : E → ℝ`. -/
theorem integrable_mul_fracLaplacianPointwise [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {g : E → ℝ} (hg : MemWeightedLs s g) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x : E ↦ g x * fracLaplacianPointwise s φ x) volume := by
  obtain ⟨C, _, hbd⟩ := exists_bound_fracLaplacianPointwise hs₀ hs₁ hφ hc
  refine ((hg.integrable_weighted.norm).const_mul C).mono'
    (hg.aestronglyMeasurable.mul (aestronglyMeasurable_fracLaplacianPointwise s hφ.continuous))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_div,
    abs_of_pos (lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) _)))]
  calc |g x| * |fracLaplacianPointwise s φ x|
      ≤ |g x| * (C / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) :=
        mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
    _ = C * (|g x| / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) := by ring

/-- Distributional vanishing `(-Δ)^s g = 0` in `𝒟'(V)`: the pairing `fracLaplacianPairing s g φ`
vanishes for every smooth compactly supported test function `φ` with `tsupport φ ⊆ V`. -/
def IsFracLaplacianZeroOn (s : ℝ) (g : E → ℝ) (V : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
    fracLaplacianPairing s g φ = 0

/-- Definitional expansion of `IsFracLaplacianZeroOn`. -/
theorem isFracLaplacianZeroOn_def (s : ℝ) (g : E → ℝ) (V : Set E) :
    IsFracLaplacianZeroOn s g V =
      (∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
        fracLaplacianPairing s g φ = 0) := by rfl

/-- Characterization of `IsFracLaplacianZeroOn`. -/
@[simp, grind =]
theorem isFracLaplacianZeroOn_iff (s : ℝ) (g : E → ℝ) (V : Set E) :
    IsFracLaplacianZeroOn s g V ↔
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
        fracLaplacianPairing s g φ = 0 :=
  Iff.rfl

/-- Positive witness: the zero function satisfies `IsFracLaplacianZeroOn s 0 V` on every set `V`. -/
theorem isFracLaplacianZeroOn_zero (s : ℝ) (V : Set E) :
    IsFracLaplacianZeroOn s (0 : E → ℝ) V := by
  intro φ _ _ _
  simp [fracLaplacianPairing]

/-- Constant functions have vanishing distributional fractional Laplacian on `E` (`0 < s < 1`). -/
theorem isFracLaplacianZeroOn_const [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (c : ℝ) (V : Set E) :
    IsFracLaplacianZeroOn s (fun _ : E ↦ c) V := by
  intro φ hφ hc _
  rw [fracLaplacianPairing_def]
  simp_rw [fracLaplacianPointwise_def, ← mul_assoc]
  rw [integral_const_mul]
  suffices ∫ x : E, ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = 0 by
    rw [this, mul_zero]
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set ψ : 𝓢(E, ℝ) := hc.toSchwartzMap hφ
  obtain ⟨hint_ψ, Cψ, hCψ_nn, hbd_ψ⟩ := exists_bound_lintegral_second_diff_schwartz hs₀ hs₁ ψ
  have hprod_int : Integrable (Function.uncurry fun x h : E ↦
      (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α) ((volume : Measure E).prod volume) := by
    have hm1 : Continuous (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
    have hm2 : Measurable (fun p : E × E ↦ (‖p.2‖ ^ α)⁻¹) :=
      ((measurable_norm.comp measurable_snd).pow_const α).inv
    have hm : AEStronglyMeasurable (Function.uncurry fun x h : E ↦
        (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α) ((volume : Measure E).prod volume) :=
      (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
        (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    have hw_int : Integrable (fun x : E ↦ Cψ / (1 + ‖x‖ ^ α)) volume := by
      simpa [div_eq_mul_inv, mul_comm Cψ] using
        (memWeightedLs_const (E := E) hs₀ Cψ).integrable_weighted
    have hle : ∀ x : E,
        (∫⁻ h : E, ‖(φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α‖ₑ) ≤
          ENNReal.ofReal (Cψ / (1 + ‖x‖ ^ α)) := fun x ↦ by
      have heq : ∀ h : E, ‖(φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α‖ₑ =
          ENNReal.ofReal (‖ψ (x + h) + ψ (x - h) - (2 : ℝ) • ψ x‖ / ‖h‖ ^ α) := fun h ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
        simp [ψ, HasCompactSupport.toSchwartzMap_toFun, Real.norm_eq_abs, smul_eq_mul]
      rw [lintegral_congr heq, ← ofReal_integral_eq_lintegral_ofReal (hint_ψ x)
        (.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hbd_ψ x)
    calc (∫⁻ x : E, ∫⁻ h : E, ‖(φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α‖ₑ)
        ≤ ∫⁻ x : E, ENNReal.ofReal (Cψ / (1 + ‖x‖ ^ α)) := lintegral_mono hle
      _ = ENNReal.ofReal (∫ x : E, Cψ / (1 + ‖x‖ ^ α)) :=
          (ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall fun x ↦ div_nonneg hCψ_nn
            (lt_of_lt_of_le zero_lt_one
              (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) α))).le)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  rw [integral_integral_swap hprod_int]
  refine integral_eq_zero_of_ae (.of_forall fun h ↦ ?_)
  change (∫ x : E, (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α) = 0
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have h1 : Integrable (fun x : E ↦ φ (x + h)) volume := hφ_int.comp_add_right h
  have h2 : Integrable (fun x : E ↦ φ (x - h)) volume := hφ_int.comp_sub_right h
  have h12 : Integrable (fun x : E ↦ φ (x + h) + φ (x - h)) volume := h1.add h2
  have h3 : Integrable (fun x : E ↦ 2 * φ x) volume := hφ_int.const_mul 2
  have hint_zero : (∫ x : E, (φ (x + h) + φ (x - h) - 2 * φ x)) = 0 := by
    rw [integral_sub h12 h3, integral_add h1 h2, integral_add_right_eq_self φ h,
      integral_sub_right_eq_self φ h, integral_const_mul, two_mul, sub_self]
  rw [hint_zero, zero_mul]

end PointwiseFracLaplacian

section ExteriorAndDirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform tail-weight comparison: if `‖x‖ ≤ R` and `δ ≤ ‖x - z‖` (`R ≥ 0, δ > 0, α > 0`), then
`(‖x - z‖ ^ α)⁻¹ ≤ (δ ^ (-α) + (1 + R / δ) ^ α) / (1 + ‖z‖ ^ α)`. -/
private theorem inv_norm_sub_rpow_le_tail {x z : E} {R δ α : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hα : 0 < α) (hxR : ‖x‖ ≤ R) (hdz : δ ≤ ‖x - z‖) :
    (‖x - z‖ ^ α)⁻¹ ≤ (δ ^ (-α) + (1 + R / δ) ^ α) / (1 + ‖z‖ ^ α) := by
  have hxz_pos : 0 < ‖x - z‖ := lt_of_lt_of_le hδ hdz
  have h1 : (1 : ℝ) ≤ δ ^ (-α) * ‖x - z‖ ^ α := by
    rw [Real.rpow_neg hδ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hδ α)]
    exact Real.rpow_le_rpow hδ.le hdz hα.le
  have h2 : ‖z‖ ≤ (1 + R / δ) * ‖x - z‖ := by
    have hzn : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - z‖ + ‖x‖ := by rw [norm_sub_rev]
    have h3 : R ≤ (R / δ) * ‖x - z‖ := by
      calc R = (R / δ) * δ := by field_simp
        _ ≤ (R / δ) * ‖x - z‖ := by gcongr
    linarith
  have h2p : ‖z‖ ^ α ≤ (1 + R / δ) ^ α * ‖x - z‖ ^ α := by
    rw [← Real.mul_rpow (by positivity) hxz_pos.le]
    exact Real.rpow_le_rpow (norm_nonneg z) h2 hα.le
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ α),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hxz_pos α)]
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform exterior distance and tail-weight comparison on a well-inside ball:
if `closedBall x₀ (2 * r) ⊆ V`, then every `x ∈ ball x₀ r` and `z ∈ Vᶜ` satisfy `r ≤ ‖x - z‖`
and `(‖x - z‖ ^ α)⁻¹ ≤ C / (1 + ‖z‖ ^ α)`. -/
private theorem exists_exterior_kernel_bound {V : Set E} {x₀ : E} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hball : closedBall x₀ (2 * r) ⊆ V) :
    (∀ x ∈ ball x₀ r, ∀ z ∈ Vᶜ, r ≤ ‖x - z‖) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball x₀ r, ∀ z ∈ Vᶜ,
      (‖x - z‖ ^ α)⁻¹ ≤ C / (1 + ‖z‖ ^ α) := by
  have hdist : ∀ x ∈ ball x₀ r, ∀ z ∈ Vᶜ, r ≤ ‖x - z‖ := fun x hx z hz ↦ by
    by_contra hlt
    have hx' : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
    have hzx₀ : ‖z - x₀‖ ≤ 2 * r := by
      calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
        _ ≤ 2 * r := by linarith [lt_of_not_ge hlt]
    exact hz (hball (by simpa [mem_closedBall, dist_eq_norm] using hzx₀))
  refine ⟨hdist, r ^ (-α) + (1 + (‖x₀‖ + r) / r) ^ α, by positivity, fun x hx z hz ↦ ?_⟩
  have hx' : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
  exact inv_norm_sub_rpow_le_tail (by positivity) hr hα
    (by linarith [norm_sub_norm_le x x₀]) (hdist x hx z hz)

/-- Exterior kernel integrability: if `g ∈ L_s(E)` (`s > 0`), `V` is open, and `x ∈ V`, then
`z ↦ g z / ‖x - z‖ ^ (n + 2s)` is integrable on `Vᶜ`. -/
theorem integrableOn_exterior_fracKernel {s : ℝ} (hs : 0 < s) {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : MemWeightedLs s g) {x : E} (hx : x ∈ V) :
    IntegrableOn (fun z : E ↦ g z / ‖x - z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) Vᶜ volume := by
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV x hx
  set r : ℝ := r₂ / 3
  have hr : 0 < r := by positivity
  have hcb : closedBall x (2 * r) ⊆ V :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball₂
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  obtain ⟨_, C, _, hbd⟩ := exists_exterior_kernel_bound hr (by positivity : 0 < α) hcb
  have hm2 : Measurable (fun z : E ↦ (‖x - z‖ ^ α)⁻¹) :=
    ((continuous_const.sub continuous_id).measurable.norm.pow_const α).inv
  have hm : AEStronglyMeasurable (fun z : E ↦ g z / ‖x - z‖ ^ α) (volume.restrict Vᶜ) :=
    ((hg.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)).restrict
  refine ((hg.integrable_weighted.norm.const_mul C).integrableOn).mono' hm
    ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ ?_))
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ α), div_eq_mul_inv]
  calc |g z| * (‖x - z‖ ^ α)⁻¹
      ≤ |g z| * (C / (1 + ‖z‖ ^ α)) :=
        mul_le_mul_of_nonneg_left (hbd x (mem_ball_self hr) z hz) (abs_nonneg _)
    _ = C * (|g z| / (1 + ‖z‖ ^ α)) := by ring

/-- Continuity of the exterior kernel integral `x ↦ ∫ z in Vᶜ, g z / ‖x - z‖ ^ (n + 2s)` on an
open set `V` for every `g ∈ L_s(E)` (`s > 0`). -/
theorem continuousOn_exterior_fracIntegral {s : ℝ} (hs : 0 < s) {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : MemWeightedLs s g) :
    ContinuousOn (fun x : E ↦
      ∫ z in Vᶜ, g z / ‖x - z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) V := by
  intro x₀ hx₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  set r : ℝ := r₂ / 3
  have hr : 0 < r := by positivity
  have hcb : closedBall x₀ (2 * r) ⊆ V :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball₂
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  obtain ⟨hdist, C, _, hbd⟩ := exists_exterior_kernel_bound hr hα hcb
  refine ContinuousAt.continuousWithinAt ?_
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun z : E ↦ C * (|g z| / (1 + ‖z‖ ^ α))) ?_ ?_
    (((hg.abs.integrable_weighted).const_mul C).integrableOn) ?_
  · refine .of_forall fun x ↦ ?_
    have hm2 : Measurable (fun z : E ↦ (‖x - z‖ ^ α)⁻¹) :=
      ((continuous_const.sub continuous_id).measurable.norm.pow_const α).inv
    exact ((hg.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)).restrict
  · filter_upwards [ball_mem_nhds x₀ hr] with x hx
    exact (ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        div_eq_mul_inv]
      calc |g z| * (‖x - z‖ ^ α)⁻¹
          ≤ |g z| * (C / (1 + ‖z‖ ^ α)) :=
            mul_le_mul_of_nonneg_left (hbd x hx z hz) (abs_nonneg _)
        _ = C * (|g z| / (1 + ‖z‖ ^ α)) := by ring)
  · exact (ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ by
      have hne : ‖x₀ - z‖ ≠ 0 := (lt_of_lt_of_le hr (hdist x₀ (mem_ball_self hr) z hz)).ne'
      exact continuousAt_const.div
        (((continuous_id.sub continuous_const).norm.continuousAt).rpow_const (Or.inl hne))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hr (hdist x₀ (mem_ball_self hr) z hz)) α).ne')

/-- Exterior pairing representation: if `g ∈ L_s(E)` vanishes a.e. on an open set `V`, then for
every smooth compactly supported `φ` with `tsupport φ ⊆ V`,
`fracLaplacianPairing s g φ = -c_{n, 2s} * ∫ x in V, φ x * ∫ z in Vᶜ, g z / ‖x - z‖ ^ (n + 2s)`. -/
theorem fracLaplacianPairing_eq_exterior [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV : IsOpen V) {g : E → ℝ} (hg : MemWeightedLs s g)
    (hg_V : ∀ᵐ x ∂volume, x ∈ V → g x = 0) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ V) :
    fracLaplacianPairing s g φ =
      -MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        ∫ x in V, φ x * ∫ z in Vᶜ, g z / ‖x - z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set c : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  have hstep1 : fracLaplacianPairing s g φ = ∫ z in Vᶜ, g z * fracLaplacianPointwise s φ z := by
    rw [fracLaplacianPairing_def, ← integral_add_compl hV.measurableSet
      (integrable_mul_fracLaplacianPointwise hs₀ hs₁ hg hφ hc)]
    have hV0 : ∫ x in V, g x * fracLaplacianPointwise s φ x = 0 :=
      integral_eq_zero_of_ae ((ae_restrict_iff' hV.measurableSet).mpr
        (hg_V.mono fun x hx hxV ↦ by dsimp only [Pi.zero_apply]; rw [hx hxV, zero_mul]))
    rw [hV0, zero_add]
  by_cases hVc : Vᶜ.Nonempty; swap
  · rw [not_nonempty_iff_eq_empty] at hVc
    simp [hstep1, hVc]
  have hstep2 : ∫ z in Vᶜ, g z * fracLaplacianPointwise s φ z =
      -c * ∫ z in Vᶜ, ∫ x in V, g z * (φ x / ‖x - z‖ ^ α) := by
    rw [← integral_const_mul (-c)]
    refine setIntegral_congr_ae hV.isClosed_compl.measurableSet (.of_forall fun z hz ↦ ?_)
    have hz_not : z ∉ tsupport φ := fun hmem ↦ hz (hsupp hmem)
    change g z * fracLaplacianPointwise s φ z = -c * ∫ x in V, g z * (φ x / ‖x - z‖ ^ α)
    rw [fracLaplacianPointwise_eq_of_notMem_tsupport hs₀ hφ hc hz_not]
    have hVeq : ∫ y : E, φ y / ‖z - y‖ ^ α = ∫ x in V, φ x / ‖x - z‖ ^ α := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_]
      · exact setIntegral_congr_ae hV.measurableSet (.of_forall fun x _ ↦ by rw [norm_sub_rev])
      · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hsupp hmem)]
    change g z * (-c * ∫ y : E, φ y / ‖z - y‖ ^ α) =
      -c * ∫ x in V, g z * (φ x / ‖x - z‖ ^ α)
    rw [hVeq, mul_left_comm (g z), ← integral_const_mul (g z)]
  set K : Set E := tsupport φ
  obtain ⟨R, hR_pos, hKR⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ closedBall (0 : E) R := by
    obtain ⟨R, hKR⟩ := hc.isBounded.subset_closedBall (0 : E)
    exact ⟨max R 1, by positivity, hKR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩
  obtain ⟨δ, hδ_pos, hK_dist⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ z ∈ Vᶜ, δ ≤ ‖x - z‖ := by
    by_cases hK_ne : K.Nonempty
    · obtain ⟨x₁, hx₁K, hx₁_min⟩ :=
        hc.exists_isMinOn hK_ne (Metric.continuous_infDist_pt (s := Vᶜ)).continuousOn
      refine ⟨Metric.infDist x₁ Vᶜ,
        (hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp (fun h ↦ h (hsupp hx₁K)),
        fun x hx z hz ↦ (hx₁_min hx).trans
          (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz)⟩
    · exact ⟨1, zero_lt_one, fun x hx _ _ ↦ (hK_ne ⟨x, hx⟩).elim⟩
  set C₀ : ℝ := δ ^ (-α) + (1 + R / δ) ^ α
  have hprod_int : Integrable (Function.uncurry fun z x : E ↦ g z * (φ x / ‖x - z‖ ^ α))
      ((volume.restrict Vᶜ).prod (volume.restrict V)) := by
    have hm_φ : Continuous (fun p : E × E ↦ φ p.2) := hφ.continuous.comp continuous_snd
    have hm_d : Measurable (fun p : E × E ↦ (‖p.2 - p.1‖ ^ α)⁻¹) :=
      (((continuous_snd.sub continuous_fst).measurable.norm).pow_const α).inv
    have hm : AEStronglyMeasurable (Function.uncurry fun z x : E ↦ g z * (φ x / ‖x - z‖ ^ α))
        ((volume.restrict Vᶜ).prod (volume.restrict V)) :=
      (hg.aestronglyMeasurable.restrict.comp_fst).mul
        ((hm_φ.aestronglyMeasurable.mul hm_d.aestronglyMeasurable).congr
          (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm))
    have hdom : Integrable
        (Function.uncurry fun z x : E ↦ (C₀ * (|g z| / (1 + ‖z‖ ^ α))) * |φ x|)
        ((volume.restrict Vᶜ).prod (volume.restrict V)) :=
      (((hg.abs.integrable_weighted).const_mul C₀).integrableOn).mul_prod
        ((hφ.continuous.integrable_of_hasCompactSupport hc).norm.integrableOn)
    refine hdom.mono' hm ?_
    rw [Measure.prod_restrict, ae_restrict_iff'
      (hV.isClosed_compl.measurableSet.prod hV.measurableSet)]
    refine .of_forall fun p hp ↦ ?_
    change ‖g p.1 * (φ p.2 / ‖p.2 - p.1‖ ^ α)‖ ≤ (C₀ * (|g p.1| / (1 + ‖p.1‖ ^ α))) * |φ p.2|
    by_cases hxK : p.2 ∈ K
    · have hkb : (‖p.2 - p.1‖ ^ α)⁻¹ ≤ C₀ / (1 + ‖p.1‖ ^ α) :=
        inv_norm_sub_rpow_le_tail hR_pos.le hδ_pos hα
          (by simpa [mem_closedBall, dist_zero_right] using hKR hxK) (hK_dist p.2 hxK p.1 hp.1)
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv]
      calc |g p.1| * (|φ p.2| * (‖p.2 - p.1‖ ^ α)⁻¹)
          = |φ p.2| * (|g p.1| * (‖p.2 - p.1‖ ^ α)⁻¹) := by ring
        _ ≤ |φ p.2| * (|g p.1| * (C₀ / (1 + ‖p.1‖ ^ α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkb (abs_nonneg _)) (abs_nonneg _)
        _ = (C₀ * (|g p.1| / (1 + ‖p.1‖ ^ α))) * |φ p.2| := by ring
    · simp only [image_eq_zero_of_notMem_tsupport hxK, zero_div, mul_zero, norm_zero]; positivity
  rw [hstep1, hstep2, integral_integral_swap hprod_int]
  congr 1
  refine setIntegral_congr_ae hV.measurableSet (.of_forall fun x _ ↦ ?_)
  simp_rw [show ∀ z : E, g z * (φ x / ‖x - z‖ ^ α) = φ x * (g z / ‖x - z‖ ^ α) from
    fun _ ↦ by ring]
  exact integral_const_mul (φ x) _

/-- **Exterior characterization of `IsFracLaplacianZeroOn`**: if `0 < s < 1`, `g ∈ L_s(E)`, `V`
is open, and `g = 0` a.e. on `V`, then `IsFracLaplacianZeroOn s g V` holds if and only if the
exterior kernel integral `∫ z in Vᶜ, g z / ‖x - z‖ ^ (n + 2s)` vanishes at every `x ∈ V`. -/
theorem isFracLaplacianZeroOn_iff_exterior_eq_zero [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {V : Set E} (hV : IsOpen V) {g : E → ℝ} (hg : MemWeightedLs s g)
    (hg_V : ∀ᵐ x ∂volume, x ∈ V → g x = 0) :
    IsFracLaplacianZeroOn s g V ↔
      ∀ x ∈ V, ∫ z in Vᶜ, g z / ‖x - z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = 0 := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set F : E → ℝ := fun x ↦ ∫ z in Vᶜ, g z / ‖x - z‖ ^ α
  have hF_cont : ContinuousOn F V := continuousOn_exterior_fracIntegral hs₀ hV hg
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  constructor
  · intro hzero x hxV
    have hae : ∀ᵐ y ∂volume, y ∈ V → F y = 0 := by
      refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hF_cont.locallyIntegrableOn hV.measurableSet) fun φ hφ hc hsupp ↦ ?_
      have hpair := hzero φ hφ hc hsupp
      rw [fracLaplacianPairing_eq_exterior hs₀ hs₁ hV hg hg_V hφ hc hsupp] at hpair
      have hint_V : ∫ y in V, φ y * F y = 0 :=
        (mul_eq_zero.mp hpair).resolve_left (neg_ne_zero.mpr hc_pos.ne')
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hsupp hmem)]]
      simpa only [smul_eq_mul] using hint_V
    by_contra hne
    have hpos : 0 < |F x| := abs_pos.mpr hne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousOn_iff.mp hF_cont x hxV (|F x| / 2) (by linarith)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hV x hxV
    set r : ℝ := min δ r₀
    have hr_pos : 0 < r := lt_min hδ_pos hr₀_pos
    have hvol_pos : (0 : ℝ≥0∞) < volume (ball x r) := measure_ball_pos volume x hr_pos
    have hexists : (ball x r ∩ {y : E | y ∈ V → F y = 0}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hsub : ball x r ⊆ {y : E | ¬ (y ∈ V → F y = 0)} := fun y hy h ↦
        Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, h⟩
      exact hvol_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
    obtain ⟨y, hy_ball, hy_zero⟩ := hexists
    have hyV : y ∈ V := hr₀_sub (ball_subset_ball (min_le_right _ _) hy_ball)
    have hdist_F : |F y - F x| < |F x| / 2 := by
      simpa [Real.dist_eq] using hball y hyV (ball_subset_ball (min_le_left _ _) hy_ball)
    rw [hy_zero hyV, zero_sub, abs_neg] at hdist_F
    linarith
  · intro hF φ hφ hc hsupp
    rw [fracLaplacianPairing_eq_exterior hs₀ hs₁ hV hg hg_V hφ hc hsupp,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hF x hx, mul_zero],
      mul_zero]

/-- **Compatibility of `fracLaplacianPairing` and `RealFracSobolev.fracDirichletForm`**:
for `[Nontrivial E]`, `0 < s < 1`, `u : RealFracSobolev E s`, and smooth compactly supported
`φ : E → ℝ`, `fracLaplacianPairing s u.toLp φ = u.fracDirichletForm (ofCompactSupport hφ hc)`. -/
theorem fracLaplacianPairing_eq_fracDirichletForm [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (u : RealFracSobolev E s) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    fracLaplacianPairing s u.toLp φ = u.fracDirichletForm (ofCompactSupport hφ hc) := by
  set v : RealFracSobolev E s := ofCompactSupport hφ hc
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set c : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  have hc_pos : 0 < c :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  have hgag_real : ∀ w : RealFracSobolev E s,
      Integrable (fun h : E ↦ ‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2) volume ∧
      ∫ h : E, ‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2 =
        (2 / c) * w.fracSeminormSq := fun w ↦ by
    have hgag := gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ w
    rw [gagliardoConst_eq_two_div_fractionalKernelConst hs₀ hs₁,
      ← ENNReal.ofReal_mul (by positivity)] at hgag
    have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
    have hinner_int : ∀ h : E, Integrable (fun x : E ↦ (w.toLp (x + h) - w.toLp x) ^ 2) volume :=
      fun h ↦ (((Lp.memLp w.toLp).comp_measurePreserving
        (measurePreserving_add_right volume h)).sub (Lp.memLp w.toLp)).integrable_sq
    have hpt : ∀ᵐ h : E ∂volume,
        ‖h‖ₑ ^ (-α) * (∫⁻ x : E, ‖w.toLp (x + h) - w.toLp x‖ₑ ^ 2) =
          ENNReal.ofReal (‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2) :=
      hzero_ae.mono fun h hh ↦ by
        have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
        rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnp,
          ofReal_integral_eq_lintegral_ofReal (hinner_int h) (.of_forall fun _ ↦ sq_nonneg _)]
        congr 1; refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have hlin : (∫⁻ h : E, ENNReal.ofReal
        (‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2)) =
          ENNReal.ofReal ((2 / c) * w.fracSeminormSq) := by
      rw [← lintegral_congr_ae hpt, ← gagliardoLIntegral_def]; exact hgag
    have hm_prod : AEStronglyMeasurable
        (Function.uncurry fun h x : E ↦ (w.toLp (x + h) - w.toLp x) ^ 2)
        ((volume : Measure E).prod volume) :=
      ((((Lp.aestronglyMeasurable w.toLp).comp_fst).comp_measurePreserving
        (measurePreserving_add_prod volume volume)).prod_swap.sub
        (Lp.aestronglyMeasurable w.toLp).comp_snd).pow 2
    have hint_h : Integrable
        (fun h : E ↦ ‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2) volume := by
      refine ⟨(measurable_norm.pow_const (-α)).aestronglyMeasurable.mul
        hm_prod.integral_prod_right', ?_⟩
      rw [HasFiniteIntegral]
      have heq_en : ∀ h : E, ‖‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2‖ₑ =
          ENNReal.ofReal (‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2) := fun h ↦
        Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
          (integral_nonneg fun _ ↦ sq_nonneg _))
      have hlin' : (∫⁻ h : E, ‖‖h‖ ^ (-α) * ∫ x : E, (w.toLp (x + h) - w.toLp x) ^ 2‖ₑ) =
          ENNReal.ofReal ((2 / c) * w.fracSeminormSq) :=
        (lintegral_congr heq_en).trans hlin
      rw [hlin']
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_h, (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
        (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) w.fracSeminormSq_nonneg)).mp
      ((ofReal_integral_eq_lintegral_ofReal hint_h
        (.of_forall fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
          (integral_nonneg fun _ ↦ sq_nonneg _))).trans hlin)⟩
  have hpol_int :
      ∫ h : E, ‖h‖ ^ (-α) * ∫ x : E, (u.toLp (x + h) - u.toLp x) * (φ (x + h) - φ x) =
        (2 / c) * u.fracDirichletForm v := by
    have hpol_rhs : ((2 / c) * (u + v).fracSeminormSq - (2 / c) * (u - v).fracSeminormSq) / 4 =
        (2 / c) * u.fracDirichletForm v := by
      simp only [fracSeminormSq_def, fracDirichletForm_add_left, fracDirichletForm_add_right,
        fracDirichletForm_sub_left, fracDirichletForm_sub_right, fracDirichletForm_symm v u]
      ring
    rw [← hpol_rhs, ← (hgag_real (u + v)).2, ← (hgag_real (u - v)).2,
      ← integral_sub (hgag_real (u + v)).1 (hgag_real (u - v)).1, ← integral_div]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    have hip_x : Integrable (fun x : E ↦ ((u + v).toLp (x + h) - (u + v).toLp x) ^ 2) volume :=
      (((Lp.memLp (u + v).toLp).comp_measurePreserving
        (measurePreserving_add_right volume h)).sub (Lp.memLp (u + v).toLp)).integrable_sq
    have him_x : Integrable (fun x : E ↦ ((u - v).toLp (x + h) - (u - v).toLp x) ^ 2) volume :=
      (((Lp.memLp (u - v).toLp).comp_measurePreserving
        (measurePreserving_add_right volume h)).sub (Lp.memLp (u - v).toLp)).integrable_sq
    have hv_ae : v.toLp =ᵐ[volume] φ := ofCompactSupport_toLp_ae hφ hc
    have hpt_x : (fun x : E ↦ (u.toLp (x + h) - u.toLp x) * (φ (x + h) - φ x)) =ᵐ[volume]
        fun x : E ↦
          (((u + v).toLp (x + h) - (u + v).toLp x) ^ 2 -
            ((u - v).toLp (x + h) - (u - v).toLp x) ^ 2) / 4 := by
      filter_upwards [Lp.coeFn_add u.toLp v.toLp,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add u.toLp v.toLp),
        Lp.coeFn_sub u.toLp v.toLp,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_sub u.toLp v.toLp),
        hv_ae, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hv_ae]
        with x h1 h2 h3 h4 h5 h6
      simp only [Function.comp_apply] at h2 h4 h6
      rw [RealFracSobolev.toLp_add, RealFracSobolev.toLp_sub, h1, h2, h3, h4,
        Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, h5, h6]
      ring
    calc ‖h‖ ^ (-α) * ∫ x : E, (u.toLp (x + h) - u.toLp x) * (φ (x + h) - φ x)
        = ‖h‖ ^ (-α) * ∫ x : E,
            (((u + v).toLp (x + h) - (u + v).toLp x) ^ 2 -
              ((u - v).toLp (x + h) - (u - v).toLp x) ^ 2) / 4 :=
          congrArg (‖h‖ ^ (-α) * ·) (integral_congr_ae hpt_x)
      _ = ‖h‖ ^ (-α) * (((∫ x : E, ((u + v).toLp (x + h) - (u + v).toLp x) ^ 2) -
            ∫ x : E, ((u - v).toLp (x + h) - (u - v).toLp x) ^ 2) / 4) := by
          rw [integral_div, integral_sub hip_x him_x]
      _ = ((‖h‖ ^ (-α) * ∫ x : E, ((u + v).toLp (x + h) - (u + v).toLp x) ^ 2) -
            ‖h‖ ^ (-α) * ∫ x : E, ((u - v).toLp (x + h) - (u - v).toLp x) ^ 2) / 4 := by ring
  have hinner_shift : ∀ h : E,
      ∫ x : E, (u.toLp (x + h) - u.toLp x) * (φ (x + h) - φ x) =
        -∫ x : E, u.toLp x * (φ (x + h) + φ (x - h) - 2 * φ x) := fun h ↦ by
    have hu_lp : MemLp u.toLp 2 volume := Lp.memLp u.toLp
    have hφ_lp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
    have hφ_diff_lp : MemLp (fun x : E ↦ φ (x + h) - φ x) 2 volume :=
      (hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).sub hφ_lp
    have hint1 : Integrable (fun x : E ↦ u.toLp (x + h) * (φ (x + h) - φ x)) volume :=
      (hu_lp.comp_measurePreserving
        (measurePreserving_add_right volume h)).integrable_mul hφ_diff_lp
    have hint2 : Integrable (fun x : E ↦ u.toLp x * (φ (x + h) - φ x)) volume :=
      hu_lp.integrable_mul hφ_diff_lp
    have hint1_shift : Integrable (fun x : E ↦ u.toLp x * (φ x - φ (x - h))) volume :=
      (hint1.comp_sub_right h).congr (.of_forall fun x ↦ by simp [sub_add_cancel])
    have hshift : ∫ x : E, u.toLp (x + h) * (φ (x + h) - φ x) =
        ∫ x : E, u.toLp x * (φ x - φ (x - h)) := by
      rw [← integral_sub_right_eq_self (μ := (volume : Measure E))
        (fun x : E ↦ u.toLp (x + h) * (φ (x + h) - φ x)) h]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [sub_add_cancel])
    calc ∫ x : E, (u.toLp (x + h) - u.toLp x) * (φ (x + h) - φ x)
        = (∫ x : E, u.toLp (x + h) * (φ (x + h) - φ x)) -
            ∫ x : E, u.toLp x * (φ (x + h) - φ x) := by
            simp_rw [sub_mul]; exact integral_sub hint1 hint2
      _ = (∫ x : E, u.toLp x * (φ x - φ (x - h))) -
            ∫ x : E, u.toLp x * (φ (x + h) - φ x) := by rw [hshift]
      _ = -∫ x : E, u.toLp x * (φ (x + h) + φ (x - h) - 2 * φ x) := by
            rw [← integral_sub hint1_shift hint2, ← integral_neg]
            exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hu_Ls : MemWeightedLs s u.toLp :=
    memWeightedLs_of_memLp hs₀ one_le_two (Lp.memLp u.toLp)
  set ψ : 𝓢(E, ℝ) := hc.toSchwartzMap hφ
  obtain ⟨hint_ψ, Cψ, hCψ_nn, hbd_ψ⟩ := exists_bound_lintegral_second_diff_schwartz hs₀ hs₁ ψ
  have hprod_int : Integrable (Function.uncurry fun x h : E ↦
      u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α))
      ((volume : Measure E).prod volume) := by
    have hm1 : Continuous
        (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
    have hm2 : Measurable (fun p : E × E ↦ (‖p.2‖ ^ α)⁻¹) :=
      ((measurable_norm.comp measurable_snd).pow_const α).inv
    have hm : AEStronglyMeasurable (Function.uncurry fun x h : E ↦
        u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α))
        ((volume : Measure E).prod volume) :=
      (Lp.aestronglyMeasurable u.toLp).comp_fst.mul
        ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
          (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm))
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    have hinner_le : ∀ x : E,
        (∫⁻ h : E, ‖Function.uncurry (fun x h : E ↦
          u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α)) (x, h)‖ₑ) ≤
          ENNReal.ofReal (Cψ * (|u.toLp x| / (1 + ‖x‖ ^ α))) := fun x ↦ by
      have hpull : ∀ h : E,
          ‖Function.uncurry (fun x h : E ↦
            u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α)) (x, h)‖ₑ =
            ENNReal.ofReal |u.toLp x| *
              ENNReal.ofReal (‖ψ (x + h) + ψ (x - h) - (2 : ℝ) • ψ x‖ / ‖h‖ ^ α) := fun h ↦ by
        change ‖u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α)‖ₑ = _
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α),
          abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
        have heq_ψ : |φ (x + h) + φ (x - h) - 2 * φ x| =
            ‖ψ (x + h) + ψ (x - h) - (2 : ℝ) • ψ x‖ := by
          simp [ψ, HasCompactSupport.toSchwartzMap_toFun, Real.norm_eq_abs, smul_eq_mul]
        rw [heq_ψ]
      rw [lintegral_congr hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hint_ψ x) (.of_forall fun _ ↦ by positivity),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        calc |u.toLp x| * ∫ h : E, ‖ψ (x + h) + ψ (x - h) - (2 : ℝ) • ψ x‖ / ‖h‖ ^ α
            ≤ |u.toLp x| * (Cψ / (1 + ‖x‖ ^ α)) :=
              mul_le_mul_of_nonneg_left (hbd_ψ x) (abs_nonneg _)
          _ = Cψ * (|u.toLp x| / (1 + ‖x‖ ^ α)) := by ring)
    calc (∫⁻ x : E, ∫⁻ h : E,
          ‖Function.uncurry (fun x h : E ↦
            u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α)) (x, h)‖ₑ)
        ≤ ∫⁻ x : E, ENNReal.ofReal (Cψ * (|u.toLp x| / (1 + ‖x‖ ^ α))) := lintegral_mono hinner_le
      _ = ENNReal.ofReal (∫ x : E, Cψ * (|u.toLp x| / (1 + ‖x‖ ^ α))) :=
          (ofReal_integral_eq_lintegral_ofReal (hu_Ls.abs.integrable_weighted.const_mul Cψ)
            (.of_forall fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap hprod_int
  have hlhs_eq : fracLaplacianPairing s u.toLp φ =
      -(c / 2) * ∫ x : E, ∫ h : E,
        u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α) := by
    rw [fracLaplacianPairing_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [fracLaplacianPointwise_def]
    change u.toLp x * (-(c / 2) *
      ∫ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α) = _
    rw [mul_left_comm (u.toLp x), ← integral_const_mul (u.toLp x)]
  have hrhs_eq : ∫ h : E, ∫ x : E,
      u.toLp x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α) =
      -(2 / c) * u.fracDirichletForm v := by
    rw [neg_mul, ← hpol_int, ← integral_neg]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    rw [hinner_shift h, mul_neg, neg_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_neg (norm_nonneg h), div_eq_mul_inv]; ring
  rw [hlhs_eq, hswap, hrhs_eq]
  have hne : c ≠ 0 := hc_pos.ne'
  field_simp [hne]

/-- Negative non-vacuity witness: on any nontrivial finite-dimensional space `E` and `0 < s < 1`,
there exists a smooth compactly supported function `g ∈ L_s(E)` whose distributional fractional
Laplacian does not vanish on `univ`. -/
theorem exists_not_isFracLaplacianZeroOn_univ [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ g : E → ℝ, MemWeightedLs s g ∧ ¬ IsFracLaplacianZeroOn s g univ := by
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set φ : E → ℝ := (b : E → ℝ)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := b.contDiff
  have hc : HasCompactSupport φ := b.hasCompactSupport
  set u : RealFracSobolev E s := ofCompactSupport hφ hc
  have hu_ae : u.toLp =ᵐ[volume] φ := ofCompactSupport_toLp_ae hφ hc
  have hg_Ls : MemWeightedLs s φ :=
    (memWeightedLs_of_memLp hs₀ one_le_two (Lp.memLp u.toLp)).congr_ae hu_ae
  refine ⟨φ, hg_Ls, fun hzero ↦ ?_⟩
  have hpair0 : fracLaplacianPairing s φ φ = 0 := hzero φ hφ hc (subset_univ _)
  have hpair_eq : fracLaplacianPairing s u.toLp φ = fracLaplacianPairing s φ φ :=
    integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← hpair_eq, fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u hφ hc,
    ← fracSeminormSq_def] at hpair0
  have hgag0 := gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u
  rw [hpair0, ENNReal.ofReal_zero, mul_zero] at hgag0
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e : E := ‖v₀‖⁻¹ • v₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set h₀ : E := (2 : ℝ) • e
  have hh₀_norm : ‖h₀‖ = 2 := by rw [norm_smul, Real.norm_of_nonneg zero_le_two, he, mul_one]
  have hshift_ball : ∀ h ∈ ball h₀ (1 / 4), ∀ x ∈ ball (0 : E) (1 / 4),
      1 ≤ |φ (x + h) - φ x| := fun h hh x hx ↦ by
    have hx_in : x ∈ closedBall (0 : E) (1 / 2) :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
    have hφx : φ x = 1 := b.one_of_mem_closedBall hx_in
    have hx_out : x + h ∉ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]; push Not
      have h1 : ‖x‖ < 1 / 4 := mem_ball_zero_iff.mp hx
      have h2 : ‖h - h₀‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hh
      have h3 : ‖h₀‖ - ‖h - h₀‖ - ‖x‖ ≤ ‖x + h‖ := by
        have ha : ‖h₀‖ ≤ ‖h‖ + ‖h - h₀‖ := by
          calc ‖h₀‖ = ‖h - (h - h₀)‖ := by abel_nf
            _ ≤ ‖h‖ + ‖h - h₀‖ := norm_sub_le _ _
        have hb : ‖h‖ - ‖x‖ ≤ ‖x + h‖ := by
          have := norm_sub_norm_le h (-x)
          rwa [norm_neg, sub_neg_eq_add, add_comm] at this
        linarith
      linarith
    have hφxh : φ (x + h) = 0 := b.zero_of_le_dist (by simpa [dist_zero_right] using hx_out)
    rw [hφxh, hφx, zero_sub, abs_neg, abs_one]
  have hpos_gag : (0 : ℝ≥0∞) < gagliardoLIntegral s u.toLp := by
    rw [gagliardoLIntegral_def]
    set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
    have hα_pos : 0 < α := by positivity
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal ((3 : ℝ) ^ (-α)) * volume (ball (0 : E) (1 / 4)) *
            volume (ball h₀ (1 / 4)) := by
          refine ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (measure_ball_pos volume (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)).ne').ne'
            (measure_ball_pos volume h₀ (by norm_num : (0 : ℝ) < 1 / 4)).ne'
      _ = ∫⁻ h in ball h₀ (1 / 4),
            ENNReal.ofReal ((3 : ℝ) ^ (-α)) * volume (ball (0 : E) (1 / 4)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ h in ball h₀ (1 / 4),
            ‖h‖ₑ ^ (-α) * ∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2 := by
          refine setLIntegral_mono' isOpen_ball.measurableSet fun h hh ↦ ?_
          have hh_le3 : ‖h‖ ≤ 3 := by
            have hd : ‖h - h₀‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hh
            have ht : ‖h‖ ≤ ‖h - h₀‖ + ‖h₀‖ := norm_le_norm_sub_add h h₀
            linarith
          have hh_pos : 0 < ‖h‖ := by
            have hd : ‖h - h₀‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hh
            have ht : ‖h₀‖ ≤ ‖h‖ + ‖h - h₀‖ := by
              calc ‖h₀‖ = ‖h - (h - h₀)‖ := by abel_nf
                _ ≤ ‖h‖ + ‖h - h₀‖ := norm_sub_le _ _
            linarith
          have hk_ge : ENNReal.ofReal ((3 : ℝ) ^ (-α)) ≤ ‖h‖ₑ ^ (-α) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh_pos]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hh_pos hh_le3 (neg_nonpos.mpr hα_pos.le))
          have hinner_ge : volume (ball (0 : E) (1 / 4)) ≤
              ∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2 := by
            calc volume (ball (0 : E) (1 / 4))
                = ∫⁻ _ in ball (0 : E) (1 / 4), (1 : ℝ≥0∞) := by simp
              _ ≤ ∫⁻ x in ball (0 : E) (1 / 4), ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2 := by
                  refine lintegral_mono_ae ((ae_restrict_iff' isOpen_ball.measurableSet).mpr ?_)
                  filter_upwards [hu_ae,
                    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hu_ae]
                    with x hx1 hx2 hx_ball
                  simp only [Function.comp_apply] at hx2
                  rw [hx1, hx2, Real.eNorm_eq_ofReal_abs]
                  have hge1 := hshift_ball h hh x hx_ball
                  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal |φ (x + h) - φ x| :=
                        ENNReal.one_le_ofReal.mpr hge1
                    _ ≤ ENNReal.ofReal |φ (x + h) - φ x| ^ 2 :=
                        le_self_pow₀ (ENNReal.one_le_ofReal.mpr hge1) two_ne_zero
              _ ≤ ∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
          exact mul_le_mul' hk_ge hinner_ge
      _ ≤ ∫⁻ h : E, ‖h‖ₑ ^ (-α) * ∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2 :=
          setLIntegral_le_lintegral _ _
  exact hpos_gag.ne' hgag0

end ExteriorAndDirichlet

end TauCeti.RealFracSobolev
