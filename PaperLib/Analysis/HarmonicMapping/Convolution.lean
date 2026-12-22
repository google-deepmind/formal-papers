module

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.Prestarlike.Basic

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Canonical Parts, Harmonic Univalent Classes, Convolution, and Elliptic Domains

Canonical choice-free analytic and co-analytic parts of planar harmonic mappings on
`Metric.ball (0 : ℂ) 1`, the second complex dilatation, the Clunie--Sheil-Small normalized classes
($\mathcal{S}_H$, $\mathcal{S}_H^0$, $\mathcal{K}_H$, $\mathcal{K}_H^0$), harmonic convolution via
Hadamard products, and Euclidean-isometry-invariant open elliptic domains in `ℂ`.

## Main declarations

* `Complex.harmonicAnalyticPart`, `Complex.harmonicCoanalyticPart`: radial Wirtinger integrals
  recovering the unique analytic and co-analytic components `(h, g)` (`g 0 = 0`) of `f = h + conj g`
  on `Metric.ball (0 : ℂ) 1`.
* `Complex.secondComplexDilatation`: `ω_f(z) = conj (∂_{\bar z} f(z)) / ∂_z f(z)` (`= g'(z) / h'(z)`
  on decomposed maps), satisfying `‖ω_f(z)‖ < 1` for sense-preserving maps.
* `Complex.IsHarmonicSchlicht`, `Complex.IsHarmonicSchlichtZero`, `Complex.IsConvexHarmonic`,
  `Complex.IsConvexHarmonicZero`: normalized univalent and convex harmonic mapping classes on
  `Metric.ball (0 : ℂ) 1`, with hierarchy, decomposed characterizations, open/connected image
  theorems, congruence, and benchmark witnesses.
* `Complex.harmonicConv`: harmonic convolution `(h * H) + conj (g * G)` built from
  `Complex.hadamardProd`, preserving harmonicity on `Metric.ball (0 : ℂ) 1`, commuting and
  associating on the unit disc, squaring Taylor coefficients under self-convolution, and preserving
  origin normalization (`(f \widetilde{*} F)(0) = 0`, `J_{f \widetilde{*} F}(0) = 1`) on
  `IsHarmonicSchlichtZero`.
* `Complex.openAxisEllipseAt`, `Complex.IsOpenEllipse`: centered axis-aligned open ellipses and
  Euclidean-invariant open elliptic domains in `ℂ`, with translated-disc linear image identities,
  openness, nonemptiness, boundedness, strict convexity, convexity, and benchmark witnesses.

## References

* Zhi-Gang Wang, Deguang Zhong, *A counterexample to an open problem of Dorff*, arXiv:2609.11556
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Canonical choice-free analytic and co-analytic parts on the unit disc -/

section CanonicalParts

/-- The canonical choice-free analytic part
$h(z) = f(0) + \int_0^1 z\,\partial_z f(t z)\,dt$ of `f : ℂ → ℂ` on the unit disc. -/
noncomputable def harmonicAnalyticPart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f 0 + ∫ t in (0 : ℝ)..1, z * planarWirtingerDeriv f ((t : ℂ) * z)

lemma harmonicAnalyticPart_def (f : ℂ → ℂ) :
    harmonicAnalyticPart f =
      fun z ↦ f 0 + ∫ t in (0 : ℝ)..1, z * planarWirtingerDeriv f ((t : ℂ) * z) := rfl

@[grind =] lemma harmonicAnalyticPart_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicAnalyticPart f z =
      f 0 + ∫ t in (0 : ℝ)..1, z * planarWirtingerDeriv f ((t : ℂ) * z) := rfl

/-- At the origin, `harmonicAnalyticPart f 0 = f 0`. -/
@[simp] theorem harmonicAnalyticPart_zero (f : ℂ → ℂ) : harmonicAnalyticPart f 0 = f 0 := by
  simp [harmonicAnalyticPart_apply]

/-- The canonical choice-free co-analytic part
$g(z) = \int_0^1 z\,\overline{\partial_{\bar z} f(t z)}\,dt$ of `f : ℂ → ℂ` on the unit disc,
normalized by `g 0 = 0`. -/
noncomputable def harmonicCoanalyticPart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * conj (planarWirtingerDerivBar f ((t : ℂ) * z))

lemma harmonicCoanalyticPart_def (f : ℂ → ℂ) :
    harmonicCoanalyticPart f =
      fun z ↦ ∫ t in (0 : ℝ)..1, z * conj (planarWirtingerDerivBar f ((t : ℂ) * z)) := rfl

@[grind =] lemma harmonicCoanalyticPart_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicCoanalyticPart f z =
      ∫ t in (0 : ℝ)..1, z * conj (planarWirtingerDerivBar f ((t : ℂ) * z)) := rfl

/-- At the origin, `harmonicCoanalyticPart f 0 = 0`. -/
@[simp] theorem harmonicCoanalyticPart_zero (f : ℂ → ℂ) : harmonicCoanalyticPart f 0 = 0 := by
  simp [harmonicCoanalyticPart_apply]

private lemma ofReal_mul_mem_unitBall {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

private lemma radial_integral_mul_deriv {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ t in (0 : ℝ)..1, z * deriv p ((t : ℂ) * z)) = p z - p 0 := by
  have hp_an : AnalyticOnNhd ℂ p (ball 0 1) := hp.analyticOnNhd isOpen_ball
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 :=
    fun _ ht ↦ ofReal_mul_mem_unitBall hz ht
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ p ((u : ℂ) * z)) (z * deriv p ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t :=
      (((hasDerivAt_id t).ofReal_comp).mul_const z).congr_deriv (one_mul z)
    exact (((hp_an _ (hseg t ht)).differentiableAt.hasDerivAt).scomp t hlin).congr_deriv
      (smul_eq_mul _ _)
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv p ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hp_an.deriv.continuousOn.comp (by fun_prop) hseg)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Decomposed recovery of `harmonicAnalyticPart`: if `f = h + conj g` on `Metric.ball (0 : ℂ) 1`
with `h, g` complex-differentiable on `Metric.ball 0 1` and `g 0 = 0`, then
`harmonicAnalyticPart f z = h z` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAnalyticPart_eq_of_add_conj {f h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (hfg : ∀ w ∈ ball (0 : ℂ) 1, f w = h w + conj (g w))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : harmonicAnalyticPart f z = h z := by
  rw [harmonicAnalyticPart_apply]
  have hf0 : f 0 = h 0 := by rw [hfg 0 (mem_ball_self one_pos), hg0, map_zero, add_zero]
  have hint : (∫ t in (0 : ℝ)..1, z * planarWirtingerDeriv f ((t : ℂ) * z)) =
      ∫ t in (0 : ℝ)..1, z * deriv h ((t : ℂ) * z) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hmem := ofReal_mul_mem_unitBall hz ht
    have hev : f =ᶠ[𝓝 ((t : ℂ) * z)] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) hfg
    rw [hev.planarWirtingerDeriv,
      planarWirtingerDeriv_add_conj (hh.differentiableAt (isOpen_ball.mem_nhds hmem))
        (hg.differentiableAt (isOpen_ball.mem_nhds hmem))]
  rw [hf0, hint, radial_integral_mul_deriv hh hz, add_sub_cancel]

/-- Decomposed recovery of `harmonicCoanalyticPart`: if `f = h + conj g` on `Metric.ball (0 : ℂ) 1`
with `h, g` complex-differentiable on `Metric.ball 0 1` and `g 0 = 0`, then
`harmonicCoanalyticPart f z = g z` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicCoanalyticPart_eq_of_add_conj {f h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (hfg : ∀ w ∈ ball (0 : ℂ) 1, f w = h w + conj (g w))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : harmonicCoanalyticPart f z = g z := by
  rw [harmonicCoanalyticPart_apply]
  have hint : (∫ t in (0 : ℝ)..1, z * conj (planarWirtingerDerivBar f ((t : ℂ) * z))) =
      ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hmem := ofReal_mul_mem_unitBall hz ht
    have hev : f =ᶠ[𝓝 ((t : ℂ) * z)] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) hfg
    rw [hev.planarWirtingerDerivBar,
      planarWirtingerDerivBar_add_conj (hh.differentiableAt (isOpen_ball.mem_nhds hmem))
        (hg.differentiableAt (isOpen_ball.mem_nhds hmem)), conj_conj]
  rw [hint, radial_integral_mul_deriv hg hz, hg0, sub_zero]

/-- Congruence of `harmonicAnalyticPart` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAnalyticPart_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : EqOn f₁ f₂ (ball 0 1)) :
    EqOn (harmonicAnalyticPart f₁) (harmonicAnalyticPart f₂) (ball 0 1) := fun z hz ↦ by
  rw [harmonicAnalyticPart_apply, harmonicAnalyticPart_apply, heq (mem_ball_self one_pos)]
  congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [(heq.eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (ofReal_mul_mem_unitBall hz ht))).planarWirtingerDeriv]

/-- Congruence of `harmonicCoanalyticPart` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicCoanalyticPart_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : EqOn f₁ f₂ (ball 0 1)) :
    EqOn (harmonicCoanalyticPart f₁) (harmonicCoanalyticPart f₂) (ball 0 1) := fun z hz ↦ by
  rw [harmonicCoanalyticPart_apply, harmonicCoanalyticPart_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [(heq.eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (ofReal_mul_mem_unitBall hz ht))).planarWirtingerDerivBar]

/-- If `f` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1`, then `harmonicAnalyticPart f`
is complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_harmonicAnalyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (harmonicAnalyticPart f) (ball 0 1) := by
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have heq : EqOn h (harmonicAnalyticPart f) (ball 0 1) := fun _ hw ↦
    (harmonicAnalyticPart_eq_of_add_conj hh.differentiableOn hg.differentiableOn hg0 hfg hw).symm
  exact fun z hz ↦ (hh z hz).congr (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

/-- If `f` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1`, then `harmonicCoanalyticPart f`
is complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_harmonicCoanalyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (harmonicCoanalyticPart f) (ball 0 1) := by
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have heq : EqOn g (harmonicCoanalyticPart f) (ball 0 1) := fun _ hw ↦
    (harmonicCoanalyticPart_eq_of_add_conj hh.differentiableOn hg.differentiableOn hg0 hfg hw).symm
  exact fun z hz ↦ (hg z hz).congr (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

/-- If `f` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1`, then `harmonicAnalyticPart f`
is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_harmonicAnalyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (harmonicAnalyticPart f) (ball 0 1) :=
  (analyticOnNhd_harmonicAnalyticPart hf).differentiableOn

/-- If `f` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1`, then `harmonicCoanalyticPart f`
is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_harmonicCoanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (harmonicCoanalyticPart f) (ball 0 1) :=
  (analyticOnNhd_harmonicCoanalyticPart hf).differentiableOn

/-- Canonical decomposition identity on `Metric.ball (0 : ℂ) 1`:
`harmonicAnalyticPart f z + conj (harmonicCoanalyticPart f z) = f z`. -/
theorem harmonicAnalyticPart_add_conj_harmonicCoanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicAnalyticPart f z + conj (harmonicCoanalyticPart f z) = f z := by
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  rw [harmonicAnalyticPart_eq_of_add_conj hh.differentiableOn hg.differentiableOn hg0 hfg hz,
    harmonicCoanalyticPart_eq_of_add_conj hh.differentiableOn hg.differentiableOn hg0 hfg hz,
    ← hfg z hz]

/-- On `Metric.ball (0 : ℂ) 1`, `deriv (harmonicAnalyticPart f) z = planarWirtingerDeriv f z`. -/
theorem deriv_harmonicAnalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (harmonicAnalyticPart f) z = planarWirtingerDeriv f z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      (harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hf hw).symm
  rw [hev.planarWirtingerDeriv,
    planarWirtingerDeriv_add_conj ((analyticOnNhd_harmonicAnalyticPart hf z hz).differentiableAt)
      ((analyticOnNhd_harmonicCoanalyticPart hf z hz).differentiableAt)]

/-- On `Metric.ball (0 : ℂ) 1`,
`deriv (harmonicCoanalyticPart f) z = conj (planarWirtingerDerivBar f z)`. -/
theorem deriv_harmonicCoanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (harmonicCoanalyticPart f) z = conj (planarWirtingerDerivBar f z) := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      (harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hf hw).symm
  rw [hev.planarWirtingerDerivBar,
    planarWirtingerDerivBar_add_conj
      ((analyticOnNhd_harmonicAnalyticPart hf z hz).differentiableAt)
      ((analyticOnNhd_harmonicCoanalyticPart hf z hz).differentiableAt), conj_conj]

/-- Complex Jacobian in terms of the canonical analytic and co-analytic parts on
`Metric.ball (0 : ℂ) 1`. -/
theorem complexJacobian_eq_norm_deriv_harmonicParts {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    complexJacobian f z =
      ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 - ‖deriv (harmonicCoanalyticPart f) z‖ ^ 2 := by
  rw [complexJacobian_apply, deriv_harmonicAnalyticPart hf hz,
    deriv_harmonicCoanalyticPart hf hz, norm_conj]

end CanonicalParts

/-! ### Second complex dilatation -/

section SecondComplexDilatation

/-- The second complex dilatation
$\omega_f(z) = \overline{\partial_{\bar z} f(z)} / \partial_z f(z)$ of `f : ℂ → ℂ` at `z`,
evaluating to `0` when `∂_z f(z) = 0`. -/
noncomputable def secondComplexDilatation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z

lemma secondComplexDilatation_def (f : ℂ → ℂ) :
    secondComplexDilatation f =
      fun z ↦ conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z := rfl

@[simp, grind =] lemma secondComplexDilatation_apply (f : ℂ → ℂ) (z : ℂ) :
    secondComplexDilatation f z =
      conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z := rfl

/-- The second complex dilatation and the Beltrami coefficient have identical modulus everywhere. -/
theorem norm_secondComplexDilatation_eq_norm_beltramiCoeff (f : ℂ → ℂ) (z : ℂ) :
    ‖secondComplexDilatation f z‖ = ‖beltramiCoeff f z‖ := by
  rw [secondComplexDilatation_apply, beltramiCoeff_apply, norm_div, norm_div, norm_conj]

/-- Exact algebraic relation between `secondComplexDilatation` and `conj (beltramiCoeff f z)`. -/
theorem secondComplexDilatation_eq_conj_beltramiCoeff_mul (f : ℂ → ℂ) (z : ℂ) :
    secondComplexDilatation f z =
      conj (beltramiCoeff f z) * (conj (planarWirtingerDeriv f z) / planarWirtingerDeriv f z) := by
  rw [secondComplexDilatation_apply, beltramiCoeff_apply, map_div₀]
  by_cases ha : planarWirtingerDeriv f z = 0
  · simp [ha]
  · have hca : conj (planarWirtingerDeriv f z) ≠ 0 := star_ne_zero.mpr ha
    field_simp [ha, hca]

/-- When `planarWirtingerDeriv f z` has zero imaginary part,
`secondComplexDilatation f z = conj (beltramiCoeff f z)`. -/
theorem secondComplexDilatation_eq_conj_beltramiCoeff {f : ℂ → ℂ} {z : ℂ}
    (him : (planarWirtingerDeriv f z).im = 0) :
    secondComplexDilatation f z = conj (beltramiCoeff f z) := by
  rw [secondComplexDilatation_apply, beltramiCoeff_apply, map_div₀, conj_eq_iff_im.mpr him]

/-- Second complex dilatation of `h + conj g`: `deriv g z / deriv h z`. -/
theorem secondComplexDilatation_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    secondComplexDilatation (fun w ↦ h w + conj (g w)) z = deriv g z / deriv h z := by
  rw [secondComplexDilatation_apply, planarWirtingerDeriv_add_conj hh hg,
    planarWirtingerDerivBar_add_conj hh hg, conj_conj]

/-- If `f` is sense-preserving on `U`, then `‖secondComplexDilatation f z‖ < 1` for every `z ∈ U`.
-/
theorem norm_secondComplexDilatation_lt_one {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsSensePreservingOn f U) {z : ℂ} (hz : z ∈ U) : ‖secondComplexDilatation f z‖ < 1 := by
  have hlt := isSensePreservingOn_iff.mp hf z hz
  rw [secondComplexDilatation_apply, norm_div, norm_conj]
  exact (div_lt_one ((norm_nonneg _).trans_lt hlt)).mpr hlt

end SecondComplexDilatation

/-! ### Clunie--Sheil-Small normalized harmonic univalent classes -/

section HarmonicClasses

/-- The Clunie--Sheil-Small class $\mathcal{S}_H$ of sense-preserving univalent harmonic mappings
`f` on `Metric.ball (0 : ℂ) 1` normalized by `f 0 = 0` and `planarWirtingerDeriv f 0 = 1`. -/
def IsHarmonicSchlicht (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ InjOn f (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1

theorem isHarmonicSchlicht_def {f : ℂ → ℂ} :
    IsHarmonicSchlicht f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ InjOn f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := Iff.rfl

@[simp, grind =] theorem isHarmonicSchlicht_iff {f : ℂ → ℂ} :
    IsHarmonicSchlicht f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ InjOn f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := Iff.rfl

/-- The subclass $\mathcal{S}_H^0 \subset \mathcal{S}_H$ with `planarWirtingerDerivBar f 0 = 0`. -/
def IsHarmonicSchlichtZero (f : ℂ → ℂ) : Prop :=
  IsHarmonicSchlicht f ∧ planarWirtingerDerivBar f 0 = 0

theorem isHarmonicSchlichtZero_def {f : ℂ → ℂ} :
    IsHarmonicSchlichtZero f ↔ IsHarmonicSchlicht f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

@[simp, grind =] theorem isHarmonicSchlichtZero_iff {f : ℂ → ℂ} :
    IsHarmonicSchlichtZero f ↔ IsHarmonicSchlicht f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

/-- The class $\mathcal{K}_H \subset \mathcal{S}_H$ of normalized convex harmonic mappings on
`Metric.ball (0 : ℂ) 1` whose image `f '' Metric.ball (0 : ℂ) 1` is convex over `ℝ`. -/
def IsConvexHarmonic (f : ℂ → ℂ) : Prop :=
  IsHarmonicSchlicht f ∧ Convex ℝ (f '' ball (0 : ℂ) 1)

theorem isConvexHarmonic_def {f : ℂ → ℂ} :
    IsConvexHarmonic f ↔ IsHarmonicSchlicht f ∧ Convex ℝ (f '' ball (0 : ℂ) 1) := Iff.rfl

@[simp, grind =] theorem isConvexHarmonic_iff {f : ℂ → ℂ} :
    IsConvexHarmonic f ↔ IsHarmonicSchlicht f ∧ Convex ℝ (f '' ball (0 : ℂ) 1) := Iff.rfl

/-- The subclass $\mathcal{K}_H^0 \subset \mathcal{K}_H$ with `planarWirtingerDerivBar f 0 = 0`. -/
def IsConvexHarmonicZero (f : ℂ → ℂ) : Prop :=
  IsConvexHarmonic f ∧ planarWirtingerDerivBar f 0 = 0

theorem isConvexHarmonicZero_def {f : ℂ → ℂ} :
    IsConvexHarmonicZero f ↔ IsConvexHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

@[simp, grind =] theorem isConvexHarmonicZero_iff {f : ℂ → ℂ} :
    IsConvexHarmonicZero f ↔ IsConvexHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

/-- Harmonicity of `f ∈ IsHarmonicSchlicht` on neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicSchlicht.harmonicOnNhd {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    HarmonicOnNhd f (ball (0 : ℂ) 1) := hf.1

/-- Univalence of `f ∈ IsHarmonicSchlicht` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicSchlicht.injOn {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    InjOn f (ball (0 : ℂ) 1) := hf.2.1

/-- Sense-preservation of `f ∈ IsHarmonicSchlicht` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicSchlicht.isSensePreservingOn {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    IsSensePreservingOn f (ball (0 : ℂ) 1) := hf.2.2.1

/-- Origin vanishing `f 0 = 0` for `f ∈ IsHarmonicSchlicht`. -/
theorem IsHarmonicSchlicht.map_zero {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) : f 0 = 0 := hf.2.2.2.1

/-- Holomorphic Wirtinger normalization `∂_z f(0) = 1` for `f ∈ IsHarmonicSchlicht`. -/
theorem IsHarmonicSchlicht.planarWirtingerDeriv_zero {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    planarWirtingerDeriv f 0 = 1 := hf.2.2.2.2

/-- Inclusion $\mathcal{S}_H^0 \subset \mathcal{S}_H$. -/
theorem IsHarmonicSchlichtZero.isHarmonicSchlicht {f : ℂ → ℂ} (hf : IsHarmonicSchlichtZero f) :
    IsHarmonicSchlicht f := hf.1

/-- Co-analytic origin normalization `∂_{\bar z} f(0) = 0` for `f ∈ IsHarmonicSchlichtZero`. -/
theorem IsHarmonicSchlichtZero.planarWirtingerDerivBar_zero {f : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) : planarWirtingerDerivBar f 0 = 0 := hf.2

/-- Inclusion $\mathcal{K}_H \subset \mathcal{S}_H$. -/
theorem IsConvexHarmonic.isHarmonicSchlicht {f : ℂ → ℂ} (hf : IsConvexHarmonic f) :
    IsHarmonicSchlicht f := hf.1

/-- Convexity of the unit-disc image for `f ∈ IsConvexHarmonic`. -/
theorem IsConvexHarmonic.convex_image {f : ℂ → ℂ} (hf : IsConvexHarmonic f) :
    Convex ℝ (f '' ball (0 : ℂ) 1) := hf.2

/-- Inclusion $\mathcal{K}_H^0 \subset \mathcal{K}_H$. -/
theorem IsConvexHarmonicZero.isConvexHarmonic {f : ℂ → ℂ} (hf : IsConvexHarmonicZero f) :
    IsConvexHarmonic f := hf.1

/-- Inclusion $\mathcal{K}_H^0 \subset \mathcal{S}_H^0$. -/
theorem IsConvexHarmonicZero.isHarmonicSchlichtZero {f : ℂ → ℂ} (hf : IsConvexHarmonicZero f) :
    IsHarmonicSchlichtZero f := ⟨hf.1.1, hf.2⟩

/-- Co-analytic origin normalization `∂_{\bar z} f(0) = 0` for `f ∈ IsConvexHarmonicZero`. -/
theorem IsConvexHarmonicZero.planarWirtingerDerivBar_zero {f : ℂ → ℂ}
    (hf : IsConvexHarmonicZero f) : planarWirtingerDerivBar f 0 = 0 := hf.2

/-- Equivalence $\mathcal{K}_H^0 = \mathcal{S}_H^0 \cap \{f : f(\mathbb{D})\text{ convex}\}$. -/
theorem isConvexHarmonicZero_iff_isHarmonicSchlichtZero_and_convex {f : ℂ → ℂ} :
    IsConvexHarmonicZero f ↔ IsHarmonicSchlichtZero f ∧ Convex ℝ (f '' ball (0 : ℂ) 1) := by
  rw [isConvexHarmonicZero_iff, isConvexHarmonic_iff, isHarmonicSchlichtZero_iff]; tauto

/-- Decomposed characterization of `IsHarmonicSchlicht` for `h + conj g` with `h, g` holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem isHarmonicSchlicht_add_conj_iff {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) :
    IsHarmonicSchlicht (fun z ↦ h z + conj (g z)) ↔
      InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
        h 0 + conj (g 0) = 0 ∧ deriv h 0 = 1 := by
  have hh_an := hh.analyticOnNhd isOpen_ball; have hg_an := hg.analyticOnNhd isOpen_ball
  have hharm := harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [isHarmonicSchlicht_iff,
    isSensePreservingOn_add_conj_iff (fun z hz ↦ (hh_an z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt),
    planarWirtingerDeriv_add_conj (hh_an 0 h0).differentiableAt (hg_an 0 h0).differentiableAt]
  exact ⟨fun ⟨_, hinj, hs, hz, hd⟩ ↦ ⟨hinj, hs, hz, hd⟩,
    fun ⟨hinj, hs, hz, hd⟩ ↦ ⟨hharm, hinj, hs, hz, hd⟩⟩

/-- Decomposed characterization of `IsHarmonicSchlichtZero` for `h + conj g` with `h, g` holomorphic
on `Metric.ball (0 : ℂ) 1`. -/
theorem isHarmonicSchlichtZero_add_conj_iff {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) :
    IsHarmonicSchlichtZero (fun z ↦ h z + conj (g z)) ↔
      InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
        h 0 + conj (g 0) = 0 ∧ deriv h 0 = 1 ∧ deriv g 0 = 0 := by
  have hh_an := hh.analyticOnNhd isOpen_ball; have hg_an := hg.analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [isHarmonicSchlichtZero_iff, isHarmonicSchlicht_add_conj_iff hh hg,
    planarWirtingerDerivBar_add_conj (hh_an 0 h0).differentiableAt (hg_an 0 h0).differentiableAt,
    map_eq_zero]; tauto

/-- Decomposed characterization of `IsConvexHarmonic` for `h + conj g` with `h, g` holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem isConvexHarmonic_add_conj_iff {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) :
    IsConvexHarmonic (fun z ↦ h z + conj (g z)) ↔
      InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
        h 0 + conj (g 0) = 0 ∧ deriv h 0 = 1 ∧
        Convex ℝ ((fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) := by
  rw [isConvexHarmonic_iff, isHarmonicSchlicht_add_conj_iff hh hg]; tauto

/-- Decomposed characterization of `IsConvexHarmonicZero` for `h + conj g` with `h, g` holomorphic
on `Metric.ball (0 : ℂ) 1`. -/
theorem isConvexHarmonicZero_add_conj_iff {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) :
    IsConvexHarmonicZero (fun z ↦ h z + conj (g z)) ↔
      InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
        h 0 + conj (g 0) = 0 ∧ deriv h 0 = 1 ∧ deriv g 0 = 0 ∧
        Convex ℝ ((fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) := by
  rw [isConvexHarmonicZero_iff_isHarmonicSchlichtZero_and_convex,
    isHarmonicSchlichtZero_add_conj_iff hh hg]; tauto

/-- For `f ∈ IsHarmonicSchlicht`, `harmonicAnalyticPart f` belongs to
`IsNormalizedHolomorphicOn (Metric.ball 0 1)`. -/
theorem IsHarmonicSchlicht.isNormalizedHolomorphicOn_harmonicAnalyticPart {f : ℂ → ℂ}
    (hf : IsHarmonicSchlicht f) :
    IsNormalizedHolomorphicOn (ball 0 1) (harmonicAnalyticPart f) := by
  rw [isNormalizedHolomorphicOn_iff]
  refine ⟨differentiableOn_harmonicAnalyticPart hf.harmonicOnNhd, ?_, ?_⟩
  · rw [harmonicAnalyticPart_zero, hf.map_zero]
  · rw [deriv_harmonicAnalyticPart hf.harmonicOnNhd (mem_ball_self one_pos),
      hf.planarWirtingerDeriv_zero]

/-- For `f ∈ IsHarmonicSchlichtZero`, `deriv (harmonicCoanalyticPart f) 0 = 0`. -/
theorem IsHarmonicSchlichtZero.deriv_harmonicCoanalyticPart_zero {f : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) : deriv (harmonicCoanalyticPart f) 0 = 0 := by
  rw [deriv_harmonicCoanalyticPart hf.isHarmonicSchlicht.harmonicOnNhd (mem_ball_self one_pos),
    hf.planarWirtingerDerivBar_zero, map_zero]

/-- Every `f ∈ IsHarmonicSchlicht` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicSchlicht.continuousOn {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    ContinuousOn f (ball (0 : ℂ) 1) := hf.harmonicOnNhd.continuousOn

/-- For every `f ∈ IsHarmonicSchlicht`, the image `f '' Metric.ball (0 : ℂ) 1` is open in `ℂ`. -/
theorem IsHarmonicSchlicht.isOpen_image {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    IsOpen (f '' ball (0 : ℂ) 1) :=
  isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hf.continuousOn hf.injOn rfl

/-- For every `f ∈ IsHarmonicSchlicht`, the image `f '' Metric.ball (0 : ℂ) 1` is connected. -/
theorem IsHarmonicSchlicht.isConnected_image {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    IsConnected (f '' ball (0 : ℂ) 1) := (isConnected_ball one_pos).image f hf.continuousOn

/-- `IsHarmonicSchlicht` depends only on the restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicSchlicht.congr_ball {f₁ f₂ : ℂ → ℂ}
    (hf : IsHarmonicSchlicht f₁) (heq : EqOn f₁ f₂ (ball 0 1)) : IsHarmonicSchlicht f₂ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev0 : f₁ =ᶠ[𝓝 0] f₂ := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  refine ⟨fun z hz ↦ (harmonicAt_congr_nhds
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))).mp (hf.harmonicOnNhd z hz),
    hf.injOn.congr heq, ?_, (heq h0).symm.trans hf.map_zero,
    hev0.planarWirtingerDeriv.symm.trans hf.planarWirtingerDeriv_zero⟩
  rw [isSensePreservingOn_iff]; intro z hz
  have hevz : f₁ =ᶠ[𝓝 z] f₂ := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [← hevz.planarWirtingerDerivBar, ← hevz.planarWirtingerDeriv]
  exact isSensePreservingOn_iff.mp hf.isSensePreservingOn z hz

/-- `IsHarmonicSchlichtZero` depends only on the restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicSchlichtZero.congr_ball {f₁ f₂ : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f₁) (heq : EqOn f₁ f₂ (ball 0 1)) : IsHarmonicSchlichtZero f₂ :=
  ⟨hf.isHarmonicSchlicht.congr_ball heq,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).planarWirtingerDerivBar
      ▸ hf.planarWirtingerDerivBar_zero⟩

/-- `IsConvexHarmonic` depends only on the restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem IsConvexHarmonic.congr_ball {f₁ f₂ : ℂ → ℂ}
    (hf : IsConvexHarmonic f₁) (heq : EqOn f₁ f₂ (ball 0 1)) : IsConvexHarmonic f₂ :=
  ⟨hf.isHarmonicSchlicht.congr_ball heq, image_congr heq.symm ▸ hf.convex_image⟩

/-- `IsConvexHarmonicZero` depends only on the restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem IsConvexHarmonicZero.congr_ball {f₁ f₂ : ℂ → ℂ}
    (hf : IsConvexHarmonicZero f₁) (heq : EqOn f₁ f₂ (ball 0 1)) : IsConvexHarmonicZero f₂ :=
  ⟨hf.isConvexHarmonic.congr_ball heq,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).planarWirtingerDerivBar
      ▸ hf.planarWirtingerDerivBar_zero⟩

/-- Positive benchmark: the identity map on `ℂ` belongs to `IsConvexHarmonicZero`. -/
theorem isConvexHarmonicZero_id : IsConvexHarmonicZero id := by
  have hid_an : AnalyticOnNhd ℂ id (ball (0 : ℂ) 1) := fun _ _ ↦ analyticAt_id
  have hharm := harmonicOnNhd_add_conj_of_analyticOnNhd hid_an (analyticOnNhd_const (v := (0 : ℂ)))
  have hfn : (fun z : ℂ ↦ id z + conj (0 : ℂ)) = id := by ext; simp
  rw [hfn] at hharm
  refine ⟨⟨⟨hharm, Function.injective_id.injOn, isSensePreservingOn_id _, rfl,
      planarWirtingerDeriv_id' 0⟩, ?_⟩, planarWirtingerDerivBar_id' 0⟩
  simpa only [image_id] using convex_ball (0 : ℂ) 1

/-- Positive benchmark: the identity map belongs to `IsConvexHarmonic`. -/
theorem isConvexHarmonic_id : IsConvexHarmonic id := isConvexHarmonicZero_id.isConvexHarmonic

/-- Positive benchmark: the identity map belongs to `IsHarmonicSchlichtZero`. -/
theorem isHarmonicSchlichtZero_id : IsHarmonicSchlichtZero id :=
  isConvexHarmonicZero_id.isHarmonicSchlichtZero

/-- Positive benchmark: the identity map belongs to `IsHarmonicSchlicht`. -/
theorem isHarmonicSchlicht_id : IsHarmonicSchlicht id := isConvexHarmonic_id.isHarmonicSchlicht

/-- Negative benchmark: complex conjugation does not belong to `IsHarmonicSchlicht`. -/
theorem not_isHarmonicSchlicht_conj : ¬ IsHarmonicSchlicht conj := fun hf ↦
  not_isSensePreservingOn_conj ⟨0, mem_ball_self one_pos⟩ hf.isSensePreservingOn

/-- Negative benchmark: no constant map belongs to `IsHarmonicSchlicht`. -/
theorem not_isHarmonicSchlicht_const (c : ℂ) : ¬ IsHarmonicSchlicht (fun _ : ℂ ↦ c) := by
  intro hf; have h1 := hf.planarWirtingerDeriv_zero; rw [planarWirtingerDeriv_const] at h1
  exact zero_ne_one h1

end HarmonicClasses

/-! ### Harmonic convolution on the unit disc -/

section HarmonicConvolution

/-- At `0`, the Hadamard product evaluates to the product of values at `0`. -/
theorem hadamardProd_zero (g₁ g₂ : ℂ → ℂ) : hadamardProd g₁ g₂ 0 = g₁ 0 * g₂ 0 := by
  rw [hadamardProd_apply, tsum_eq_single 0]; · simp
  intro n hn; simp [zero_pow hn]

/-- Power series expansion of `deriv p` on `Metric.ball (0 : ℂ) 1` in terms of
`taylorCoeffZero p (n + 1)`. -/
theorem hasSum_deriv_taylorCoeffZero {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero p (n + 1) * z ^ n) (deriv p z) := by
  refine (hasSum_taylorCoeffZero_mul_pow (hp.deriv isOpen_ball) hz).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

/-- The harmonic convolution $(f \mathbin{\widetilde{*}} F)(z) = (h * H)(z) + \overline{(g * G)(z)}$
of `f, F : ℂ → ℂ`, defined via the Hadamard products of their canonical analytic and co-analytic
parts. -/
noncomputable def harmonicConv (f F : ℂ → ℂ) (z : ℂ) : ℂ :=
  hadamardProd (harmonicAnalyticPart f) (harmonicAnalyticPart F) z +
    conj (hadamardProd (harmonicCoanalyticPart f) (harmonicCoanalyticPart F) z)

lemma harmonicConv_def (f F : ℂ → ℂ) :
    harmonicConv f F = fun z ↦
      hadamardProd (harmonicAnalyticPart f) (harmonicAnalyticPart F) z +
        conj (hadamardProd (harmonicCoanalyticPart f) (harmonicCoanalyticPart F) z) := rfl

@[simp, grind =] lemma harmonicConv_apply (f F : ℂ → ℂ) (z : ℂ) :
    harmonicConv f F z =
      hadamardProd (harmonicAnalyticPart f) (harmonicAnalyticPart F) z +
        conj (hadamardProd (harmonicCoanalyticPart f) (harmonicCoanalyticPart F) z) := rfl

/-- At `0`, `harmonicConv f F 0 = f 0 * F 0`. -/
theorem harmonicConv_zero (f F : ℂ → ℂ) : harmonicConv f F 0 = f 0 * F 0 := by
  rw [harmonicConv_apply, hadamardProd_zero, hadamardProd_zero]; simp

/-- Commutativity of `Complex.harmonicConv`. -/
theorem harmonicConv_comm (f F : ℂ → ℂ) : harmonicConv f F = harmonicConv F f := by
  ext z; simp only [harmonicConv_apply,
    hadamardProd_comm (harmonicAnalyticPart f) (harmonicAnalyticPart F),
    hadamardProd_comm (harmonicCoanalyticPart f) (harmonicCoanalyticPart F)]

private lemma hadamardProd_congr_nhds_zero {p₁ p₂ q₁ q₂ : ℂ → ℂ}
    (hp : p₁ =ᶠ[𝓝 (0 : ℂ)] p₂) (hq : q₁ =ᶠ[𝓝 (0 : ℂ)] q₂) :
    hadamardProd p₁ q₁ = hadamardProd p₂ q₂ := by
  ext z; simp only [hadamardProd_apply]; congr 1 with n
  rw [taylorCoeffZero_def p₁, taylorCoeffZero_def p₂, hp.iteratedDeriv_eq,
    taylorCoeffZero_def q₁, taylorCoeffZero_def q₂, hq.iteratedDeriv_eq]

/-- Congruence of `harmonicConv` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicConv_congr_ball {f₁ f₂ F₁ F₂ : ℂ → ℂ}
    (hf : EqOn f₁ f₂ (ball 0 1)) (hF : EqOn F₁ F₂ (ball 0 1)) :
    harmonicConv f₁ F₁ = harmonicConv f₂ F₂ := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  ext z; simp only [harmonicConv_apply,
    hadamardProd_congr_nhds_zero ((harmonicAnalyticPart_congr_ball hf).eventuallyEq_of_mem h0)
      ((harmonicAnalyticPart_congr_ball hF).eventuallyEq_of_mem h0),
    hadamardProd_congr_nhds_zero ((harmonicCoanalyticPart_congr_ball hf).eventuallyEq_of_mem h0)
      ((harmonicCoanalyticPart_congr_ball hF).eventuallyEq_of_mem h0)]

/-- Decomposed Hadamard formula for `harmonicConv`: if `f = h + conj g` and `F = H + conj G` on
`Metric.ball (0 : ℂ) 1` with `h, g, H, G` holomorphic and `g 0 = G 0 = 0`, then
`harmonicConv f F z = hadamardProd h H z + conj (hadamardProd g G z)`. -/
theorem harmonicConv_eq_hadamardProd_add_conj {f F h g H G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (hfg : ∀ w ∈ ball (0 : ℂ) 1, f w = h w + conj (g w))
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hG0 : G 0 = 0) (hFG : ∀ w ∈ ball (0 : ℂ) 1, F w = H w + conj (G w)) (z : ℂ) :
    harmonicConv f F z = hadamardProd h H z + conj (hadamardProd g G z) := by
  have hnb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  rw [harmonicConv_apply,
    hadamardProd_congr_nhds_zero
      (Filter.eventually_of_mem hnb fun _ hw ↦ harmonicAnalyticPart_eq_of_add_conj hh hg hg0 hfg hw)
      (Filter.eventually_of_mem hnb fun _ hw ↦
        harmonicAnalyticPart_eq_of_add_conj hH hG hG0 hFG hw),
    hadamardProd_congr_nhds_zero
      (Filter.eventually_of_mem hnb fun _ hw ↦
        harmonicCoanalyticPart_eq_of_add_conj hh hg hg0 hfg hw)
      (Filter.eventually_of_mem hnb fun _ hw ↦
        harmonicCoanalyticPart_eq_of_add_conj hH hG hG0 hFG hw)]

/-- Harmonic convolution preserves harmonicity on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_harmonicConv {f F : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hF : HarmonicOnNhd F (ball (0 : ℂ) 1)) :
    HarmonicOnNhd (harmonicConv f F) (ball (0 : ℂ) 1) :=
  harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_hadamardProd (differentiableOn_harmonicAnalyticPart hf)
      (differentiableOn_harmonicAnalyticPart hF))
    (analyticOnNhd_hadamardProd (differentiableOn_harmonicCoanalyticPart hf)
      (differentiableOn_harmonicCoanalyticPart hF))

/-- Canonical analytic part of `harmonicConv f F` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAnalyticPart_harmonicConv {f F : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hF : HarmonicOnNhd F (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicAnalyticPart (harmonicConv f F) z =
      hadamardProd (harmonicAnalyticPart f) (harmonicAnalyticPart F) z :=
  harmonicAnalyticPart_eq_of_add_conj
    (differentiableOn_hadamardProd (differentiableOn_harmonicAnalyticPart hf)
      (differentiableOn_harmonicAnalyticPart hF))
    (differentiableOn_hadamardProd (differentiableOn_harmonicCoanalyticPart hf)
      (differentiableOn_harmonicCoanalyticPart hF))
    (by rw [hadamardProd_zero, harmonicCoanalyticPart_zero, zero_mul]) (fun _ _ ↦ rfl) hz

/-- Canonical co-analytic part of `harmonicConv f F` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicCoanalyticPart_harmonicConv {f F : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hF : HarmonicOnNhd F (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicCoanalyticPart (harmonicConv f F) z =
      hadamardProd (harmonicCoanalyticPart f) (harmonicCoanalyticPart F) z :=
  harmonicCoanalyticPart_eq_of_add_conj
    (differentiableOn_hadamardProd (differentiableOn_harmonicAnalyticPart hf)
      (differentiableOn_harmonicAnalyticPart hF))
    (differentiableOn_hadamardProd (differentiableOn_harmonicCoanalyticPart hf)
      (differentiableOn_harmonicCoanalyticPart hF))
    (by rw [hadamardProd_zero, harmonicCoanalyticPart_zero, zero_mul]) (fun _ _ ↦ rfl) hz

/-- Associativity of `harmonicConv` on `Metric.ball (0 : ℂ) 1` for harmonic mappings. -/
theorem harmonicConv_assoc_on_ball {f₁ f₂ f₃ : ℂ → ℂ}
    (hf₁ : HarmonicOnNhd f₁ (ball (0 : ℂ) 1)) (hf₂ : HarmonicOnNhd f₂ (ball (0 : ℂ) 1))
    (hf₃ : HarmonicOnNhd f₃ (ball (0 : ℂ) 1)) :
    EqOn (harmonicConv (harmonicConv f₁ f₂) f₃)
      (harmonicConv f₁ (harmonicConv f₂ f₃)) (ball (0 : ℂ) 1) := fun z _ ↦ by
  have hnb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  rw [harmonicConv_apply, harmonicConv_apply,
    hadamardProd_congr_nhds_zero
      (Filter.eventually_of_mem hnb fun _ hw ↦ harmonicAnalyticPart_harmonicConv hf₁ hf₂ hw)
      Filter.EventuallyEq.rfl,
    hadamardProd_congr_nhds_zero Filter.EventuallyEq.rfl
      (Filter.eventually_of_mem hnb fun _ hw ↦ harmonicAnalyticPart_harmonicConv hf₂ hf₃ hw),
    hadamardProd_congr_nhds_zero
      (Filter.eventually_of_mem hnb fun _ hw ↦ harmonicCoanalyticPart_harmonicConv hf₁ hf₂ hw)
      Filter.EventuallyEq.rfl,
    hadamardProd_congr_nhds_zero Filter.EventuallyEq.rfl
      (Filter.eventually_of_mem hnb fun _ hw ↦ harmonicCoanalyticPart_harmonicConv hf₂ hf₃ hw),
    hadamardProd_assoc (differentiableOn_harmonicAnalyticPart hf₁)
      (differentiableOn_harmonicAnalyticPart hf₂) (differentiableOn_harmonicAnalyticPart hf₃),
    hadamardProd_assoc (differentiableOn_harmonicCoanalyticPart hf₁)
      (differentiableOn_harmonicCoanalyticPart hf₂) (differentiableOn_harmonicCoanalyticPart hf₃)]

/-- Multiplicativity of analytic-part Taylor coefficients under `harmonicConv`. -/
theorem taylorCoeffZero_harmonicAnalyticPart_harmonicConv {f F : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hF : HarmonicOnNhd F (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (harmonicAnalyticPart (harmonicConv f F)) n =
      taylorCoeffZero (harmonicAnalyticPart f) n *
        taylorCoeffZero (harmonicAnalyticPart F) n := by
  have hnb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hev : harmonicAnalyticPart (harmonicConv f F) =ᶠ[𝓝 (0 : ℂ)]
      hadamardProd (harmonicAnalyticPart f) (harmonicAnalyticPart F) :=
    Filter.eventually_of_mem hnb fun _ hw ↦ harmonicAnalyticPart_harmonicConv hf hF hw
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq, ← taylorCoeffZero_def,
    taylorCoeffZero_hadamardProd (differentiableOn_harmonicAnalyticPart hf)
      (differentiableOn_harmonicAnalyticPart hF) n]

/-- Multiplicativity of co-analytic-part Taylor coefficients under `harmonicConv`. -/
theorem taylorCoeffZero_harmonicCoanalyticPart_harmonicConv {f F : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hF : HarmonicOnNhd F (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (harmonicCoanalyticPart (harmonicConv f F)) n =
      taylorCoeffZero (harmonicCoanalyticPart f) n *
        taylorCoeffZero (harmonicCoanalyticPart F) n := by
  have hnb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hev : harmonicCoanalyticPart (harmonicConv f F) =ᶠ[𝓝 (0 : ℂ)]
      hadamardProd (harmonicCoanalyticPart f) (harmonicCoanalyticPart F) :=
    Filter.eventually_of_mem hnb fun _ hw ↦ harmonicCoanalyticPart_harmonicConv hf hF hw
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq, ← taylorCoeffZero_def,
    taylorCoeffZero_hadamardProd (differentiableOn_harmonicCoanalyticPart hf)
      (differentiableOn_harmonicCoanalyticPart hF) n]

/-- Self-convolution squares the Taylor coefficients of `harmonicAnalyticPart f`. -/
theorem taylorCoeffZero_harmonicAnalyticPart_harmonicConv_self {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (harmonicAnalyticPart (harmonicConv f f)) n =
      taylorCoeffZero (harmonicAnalyticPart f) n ^ 2 := by
  rw [taylorCoeffZero_harmonicAnalyticPart_harmonicConv hf hf n, sq]

/-- Self-convolution squares the Taylor coefficients of `harmonicCoanalyticPart f`. -/
theorem taylorCoeffZero_harmonicCoanalyticPart_harmonicConv_self {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (harmonicCoanalyticPart (harmonicConv f f)) n =
      taylorCoeffZero (harmonicCoanalyticPart f) n ^ 2 := by
  rw [taylorCoeffZero_harmonicCoanalyticPart_harmonicConv hf hf n, sq]

/-- If `f ∈ IsHarmonicSchlicht`, then `harmonicConv f F 0 = 0`. -/
theorem IsHarmonicSchlicht.harmonicConv_zero_left {f : ℂ → ℂ}
    (hf : IsHarmonicSchlicht f) (F : ℂ → ℂ) : harmonicConv f F 0 = 0 := by
  rw [harmonicConv_zero, hf.map_zero, zero_mul]

/-- If `f ∈ IsHarmonicSchlichtZero`, then `harmonicConv f F 0 = 0`. -/
theorem IsHarmonicSchlichtZero.harmonicConv_zero_left {f : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) (F : ℂ → ℂ) : harmonicConv f F 0 = 0 :=
  hf.isHarmonicSchlicht.harmonicConv_zero_left F

/-- If `f, F ∈ IsHarmonicSchlicht`, then `deriv (harmonicAnalyticPart (harmonicConv f F)) 0 = 1`. -/
theorem IsHarmonicSchlicht.deriv_harmonicAnalyticPart_harmonicConv_zero {f F : ℂ → ℂ}
    (hf : IsHarmonicSchlicht f) (hF : IsHarmonicSchlicht F) :
    deriv (harmonicAnalyticPart (harmonicConv f F)) 0 = 1 := by
  have h1 := taylorCoeffZero_harmonicAnalyticPart_harmonicConv hf.harmonicOnNhd hF.harmonicOnNhd 1
  rw [taylorCoeffZero_one, taylorCoeffZero_one, taylorCoeffZero_one,
    deriv_harmonicAnalyticPart hf.harmonicOnNhd (mem_ball_self one_pos),
    deriv_harmonicAnalyticPart hF.harmonicOnNhd (mem_ball_self one_pos),
    hf.planarWirtingerDeriv_zero, hF.planarWirtingerDeriv_zero, mul_one] at h1
  exact h1

/-- If `f, F ∈ IsHarmonicSchlichtZero`, then
`deriv (harmonicAnalyticPart (harmonicConv f F)) 0 = 1`. -/
theorem IsHarmonicSchlichtZero.deriv_harmonicAnalyticPart_harmonicConv_zero {f F : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) (hF : IsHarmonicSchlichtZero F) :
    deriv (harmonicAnalyticPart (harmonicConv f F)) 0 = 1 :=
  hf.isHarmonicSchlicht.deriv_harmonicAnalyticPart_harmonicConv_zero hF.isHarmonicSchlicht

/-- If `f, F ∈ IsHarmonicSchlichtZero`, then
`deriv (harmonicCoanalyticPart (harmonicConv f F)) 0 = 0`. -/
theorem IsHarmonicSchlichtZero.deriv_harmonicCoanalyticPart_harmonicConv_zero {f F : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) (hF : IsHarmonicSchlichtZero F) :
    deriv (harmonicCoanalyticPart (harmonicConv f F)) 0 = 0 := by
  have h1 := taylorCoeffZero_harmonicCoanalyticPart_harmonicConv
    hf.isHarmonicSchlicht.harmonicOnNhd hF.isHarmonicSchlicht.harmonicOnNhd 1
  rw [taylorCoeffZero_one, taylorCoeffZero_one, taylorCoeffZero_one,
    hf.deriv_harmonicCoanalyticPart_zero, zero_mul] at h1
  exact h1

/-- If `f, F ∈ IsHarmonicSchlichtZero`, then `complexJacobian (harmonicConv f F) 0 = 1`. -/
theorem IsHarmonicSchlichtZero.complexJacobian_harmonicConv_zero {f F : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) (hF : IsHarmonicSchlichtZero F) :
    complexJacobian (harmonicConv f F) 0 = 1 := by
  rw [complexJacobian_eq_norm_deriv_harmonicParts
      (harmonicOnNhd_harmonicConv hf.isHarmonicSchlicht.harmonicOnNhd
        hF.isHarmonicSchlicht.harmonicOnNhd) (mem_ball_self one_pos),
    hf.deriv_harmonicAnalyticPart_harmonicConv_zero hF,
    hf.deriv_harmonicCoanalyticPart_harmonicConv_zero hF]; norm_num

/-- For `f ∈ IsHarmonicSchlichtZero`, the self-convolution satisfies
`complexJacobian (harmonicConv f f) 0 = 1`. -/
theorem IsHarmonicSchlichtZero.complexJacobian_harmonicConv_self_zero {f : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) : complexJacobian (harmonicConv f f) 0 = 1 :=
  hf.complexJacobian_harmonicConv_zero hf

end HarmonicConvolution

/-! ### Open elliptic domains in `ℂ` -/

section OpenEllipses

/-- The open axis-aligned ellipse centered at `c : ℂ` with semiaxes `a, b : ℝ`:
$\{z \in \mathbb{C} : (\mathrm{Re}(z - c) / a)^2 + (\mathrm{Im}(z - c) / b)^2 < 1\}$. -/
def openAxisEllipseAt (c : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | ((z - c).re / a) ^ 2 + ((z - c).im / b) ^ 2 < 1}

theorem openAxisEllipseAt_def (c : ℂ) (a b : ℝ) :
    openAxisEllipseAt c a b = {z : ℂ | ((z - c).re / a) ^ 2 + ((z - c).im / b) ^ 2 < 1} := rfl

@[simp, grind =] theorem mem_openAxisEllipseAt_iff {c : ℂ} {a b : ℝ} {z : ℂ} :
    z ∈ openAxisEllipseAt c a b ↔ ((z - c).re / a) ^ 2 + ((z - c).im / b) ^ 2 < 1 := Iff.rfl

private noncomputable def axisScaleCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun w := ((a * w.re : ℝ) : ℂ) + I * ((b * w.im : ℝ) : ℂ)
  map_add' x y := by simp only [add_re, add_im, ofReal_add, mul_add]; ring
  map_smul' r x := by
    simp only [Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero, RingHom.id_apply, ofReal_mul]; ring
  invFun z := ((z.re / a : ℝ) : ℂ) + I * ((z.im / b : ℝ) : ℂ)
  left_inv w := by
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, zero_mul,
      one_mul, sub_zero, add_zero, zero_add, mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb]
    rw [mul_comm I, re_add_im]
  right_inv z := by
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, zero_mul,
      one_mul, sub_zero, add_zero, zero_add, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]
    rw [mul_comm I, re_add_im]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma axisScaleCLE_symm_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (axisScaleCLE a b ha hb).symm z = ((z.re / a : ℝ) : ℂ) + I * ((z.im / b : ℝ) : ℂ) := rfl

/-- When `0 < r`, the equal-semiaxis ellipse `openAxisEllipseAt c r r` coincides with
`Metric.ball c r`. -/
theorem openAxisEllipseAt_self_eq_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    openAxisEllipseAt c r r = ball c r := by
  ext z; rw [mem_openAxisEllipseAt_iff, mem_ball, dist_eq_norm]
  have hns : ((z - c).re / r) ^ 2 + ((z - c).im / r) ^ 2 = ‖z - c‖ ^ 2 / r ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [hns, div_lt_one (sq_pos_of_pos hr), sq_lt_sq₀ (norm_nonneg _) hr.le]

/-- Image of a translated unit disc `Metric.ball w₀ 1` under the principal-axis scaling map
`w ↦ a * w.re + I * (b * w.im)` (`0 < a`, `0 < b`). -/
theorem image_ball_eq_openAxisEllipseAt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w₀ : ℂ) :
    (fun w : ℂ ↦ ((a * w.re : ℝ) : ℂ) + I * ((b * w.im : ℝ) : ℂ)) '' ball w₀ 1 =
      openAxisEllipseAt (((a * w₀.re : ℝ) : ℂ) + I * ((b * w₀.im : ℝ) : ℂ)) a b := by
  let L := axisScaleCLE a b ha.ne' hb.ne'
  change (L : ℂ → ℂ) '' ball w₀ 1 = openAxisEllipseAt (L w₀) a b
  have hnorm (u : ℂ) : ‖L.symm u‖ ^ 2 = (u.re / a) ^ 2 + (u.im / b) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, axisScaleCLE_symm_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, zero_mul,
      one_mul, sub_zero, add_zero, zero_add]; ring
  ext z; rw [mem_openAxisEllipseAt_iff, ← hnorm (z - L w₀)]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball, dist_eq_norm] at hw; rw [← map_sub, L.symm_apply_apply]
    nlinarith [norm_nonneg (w - w₀)]
  · intro hz
    refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
    rw [mem_ball, dist_eq_norm, ← L.symm_apply_apply w₀, ← map_sub]
    have h1 : ‖L.symm (z - L w₀)‖ ^ 2 < 1 ^ 2 := by simpa using hz
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp h1

/-- Representation of `openAxisEllipseAt c a b` (`0 < a`, `0 < b`) as the affine image of the open
unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem openAxisEllipseAt_eq_image_ball (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    openAxisEllipseAt c a b =
      (fun w : ℂ ↦ c + (((a * w.re : ℝ) : ℂ) + I * ((b * w.im : ℝ) : ℂ))) '' ball (0 : ℂ) 1 := by
  have h0 : openAxisEllipseAt 0 a b =
      (fun w : ℂ ↦ ((a * w.re : ℝ) : ℂ) + I * ((b * w.im : ℝ) : ℂ)) '' ball (0 : ℂ) 1 := by
    simpa using (image_ball_eq_openAxisEllipseAt ha hb 0).symm
  have htr : (fun z : ℂ ↦ c + z) '' openAxisEllipseAt 0 a b = openAxisEllipseAt c a b := by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [mem_openAxisEllipseAt_iff] using hw,
      fun hz ↦ ⟨z - c, by simpa [mem_openAxisEllipseAt_iff] using hz, add_sub_cancel c z⟩⟩
  rw [← htr, h0, image_image]

/-- Euclidean-isometry-invariant predicate characterizing open elliptic domains in `ℂ`: images of
`openAxisEllipseAt 0 a b` (`0 < a`, `0 < b`) under rigid motions `z ↦ c + u * z` (`u : Circle`). -/
def IsOpenEllipse (E : Set ℂ) : Prop :=
  ∃ (c : ℂ) (u : Circle) (a b : ℝ),
    0 < a ∧ 0 < b ∧ E = (fun z : ℂ ↦ c + (u : ℂ) * z) '' openAxisEllipseAt 0 a b

theorem isOpenEllipse_def {E : Set ℂ} :
    IsOpenEllipse E ↔
      ∃ (c : ℂ) (u : Circle) (a b : ℝ),
        0 < a ∧ 0 < b ∧ E = (fun z : ℂ ↦ c + (u : ℂ) * z) '' openAxisEllipseAt 0 a b := Iff.rfl

@[simp, grind =] theorem isOpenEllipse_iff {E : Set ℂ} :
    IsOpenEllipse E ↔
      ∃ (c : ℂ) (u : Circle) (a b : ℝ),
        0 < a ∧ 0 < b ∧ E = (fun z : ℂ ↦ c + (u : ℂ) * z) '' openAxisEllipseAt 0 a b := Iff.rfl

/-- Every axis-aligned open ellipse `openAxisEllipseAt c a b` with `0 < a` and `0 < b` satisfies
`IsOpenEllipse`. -/
theorem isOpenEllipse_openAxisEllipseAt (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpenEllipse (openAxisEllipseAt c a b) := by
  refine ⟨c, 1, a, b, ha, hb, ?_⟩; ext z
  simp only [Circle.coe_one, one_mul, mem_openAxisEllipseAt_iff, sub_zero, mem_image]
  exact ⟨fun hz ↦ ⟨z - c, hz, add_sub_cancel c z⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩

private noncomputable def mulCircleCLE (u : Circle) : ℂ ≃L[ℝ] ℂ where
  toFun z := (u : ℂ) * z
  map_add' _ _ := mul_add (u : ℂ) _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  invFun z := (u : ℂ)⁻¹ * z
  left_inv z := inv_mul_cancel_left₀ u.coe_ne_zero z
  right_inv z := mul_inv_cancel_left₀ u.coe_ne_zero z
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma exists_cle_image_ball_of_isOpenEllipse {E : Set ℂ} (hE : IsOpenEllipse E) :
    ∃ (c : ℂ) (e : ℂ ≃L[ℝ] ℂ), E = (fun z : ℂ ↦ c + z) '' (e '' ball (0 : ℂ) 1) := by
  obtain ⟨c, u, a, b, ha, hb, rfl⟩ := hE
  let e : ℂ ≃L[ℝ] ℂ := (axisScaleCLE a b ha.ne' hb.ne').trans (mulCircleCLE u)
  refine ⟨c, e, ?_⟩
  have h0 := (image_ball_eq_openAxisEllipseAt ha hb 0).symm
  simp only [zero_re, zero_im, mul_zero, ofReal_zero, add_zero] at h0
  rw [h0, image_image, image_image]; rfl

/-- Every open ellipse `E` is an open subset of `ℂ`. -/
theorem IsOpenEllipse.isOpen {E : Set ℂ} (hE : IsOpenEllipse E) : IsOpen E := by
  obtain ⟨c, e, rfl⟩ := exists_cle_image_ball_of_isOpenEllipse hE
  exact isOpenMap_add_left c _ (e.toHomeomorph.isOpenMap _ isOpen_ball)

/-- Every open ellipse `E` is nonempty. -/
theorem IsOpenEllipse.nonempty {E : Set ℂ} (hE : IsOpenEllipse E) : E.Nonempty := by
  obtain ⟨c, e, rfl⟩ := exists_cle_image_ball_of_isOpenEllipse hE
  exact ((nonempty_ball.mpr one_pos).image e).image _

/-- Every open ellipse `E` is bounded in `ℂ`. -/
theorem IsOpenEllipse.isBounded {E : Set ℂ} (hE : IsOpenEllipse E) : Bornology.IsBounded E := by
  obtain ⟨c, e, rfl⟩ := exists_cle_image_ball_of_isOpenEllipse hE
  have h1 : Bornology.IsBounded (e '' ball (0 : ℂ) 1) :=
    e.toContinuousLinearMap.lipschitzWith.isBounded_image isBounded_ball
  simpa only [← vadd_eq_add, ← image_vadd] using h1.vadd c

/-- Every open ellipse `E` is strictly convex over `ℝ`. -/
theorem IsOpenEllipse.strictConvex {E : Set ℂ} (hE : IsOpenEllipse E) : StrictConvex ℝ E := by
  obtain ⟨c, e, rfl⟩ := exists_cle_image_ball_of_isOpenEllipse hE
  have hball : StrictConvex ℝ (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).strictConvex_of_isOpen isOpen_ball
  exact (hball.linear_image e.toLinearMap e.toHomeomorph.isOpenMap).add_left c

/-- Every open ellipse `E` is convex over `ℝ`. -/
theorem IsOpenEllipse.convex {E : Set ℂ} (hE : IsOpenEllipse E) : Convex ℝ E :=
  hE.strictConvex.convex

/-- Positive benchmark: every open disc `Metric.ball c r` with `0 < r` is an open ellipse. -/
theorem isOpenEllipse_ball (c : ℂ) {r : ℝ} (hr : 0 < r) : IsOpenEllipse (ball c r) := by
  rw [← openAxisEllipseAt_self_eq_ball c hr]
  exact isOpenEllipse_openAxisEllipseAt c hr hr

/-- Positive benchmark: the unit disc `Metric.ball (0 : ℂ) 1` is an open ellipse. -/
theorem isOpenEllipse_unitBall : IsOpenEllipse (ball (0 : ℂ) 1) :=
  isOpenEllipse_ball 0 one_pos

/-- Negative benchmark: `Set.univ : Set ℂ` is not an open ellipse. -/
theorem not_isOpenEllipse_univ : ¬ IsOpenEllipse (univ : Set ℂ) := by
  intro h
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall (0 : ℂ)
  have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := hR (mem_univ _)
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hmem
  linarith [le_max_left R 0]

end OpenEllipses

end Complex
