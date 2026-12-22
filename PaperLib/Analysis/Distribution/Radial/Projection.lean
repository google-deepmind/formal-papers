module

public import PaperLib.Analysis.Distribution.Radial.TestFunction

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Distributional Radial Projection and Characterization of Radial Distributions

This module defines the distributional radial component projection `Distribution.radialPartCLM`
(`T ↦ T̃` via precomposition with `TestFunction.radializeCLM`), proves its radiality and dilation
commutation, characterizes radial distributions via `Distribution.IsRadial T ↔ radialPartCLM T = T`
using smooth radial mollification, establishes radiality of locally integrable radial functions,
and provides concrete non-vacuity and sharpness witnesses for radial test functions and
distributions.

## Main declarations

* `Distribution.radialPartCLM`, `Distribution.radialPartCLM_def`,
  `Distribution.radialPartCLM_apply`, `Distribution.isRadial_radialPartCLM`,
  `Distribution.isRadial_radialPartCLM`, `Distribution.radialPartCLM_dilateCLM`: radial projection
  on distributions, its radiality, and its commutation with nonzero dilations.
* `Distribution.IsRadial.apply_eq_apply_radializeCLM`, `Distribution.IsRadial.radialPartCLM_eq`,
  `Distribution.isRadial_iff_radialPartCLM_eq`: characterization of radial distributions via pairing
  with radialized test functions and fixed points of `radialPartCLM`.
* `Distribution.isRadial_ofFun_comp_norm`: every locally integrable radial function `x ↦ g ‖x‖`
  induces a radial distribution.
* `TestFunction.exists_isRadial_ne_zero`, `TestFunction.exists_not_isRadial`,
  `Distribution.isRadial_delta_zero`, `Distribution.not_isRadial_lineDerivOp_delta_zero`,
  `Distribution.exists_not_isRadial`: concrete positive and negative radiality witnesses for test
  functions and distributions.

## References

* Ricardo Estrada, Kevin Kellinsky-Gonzalez, *Distributional point values and delta sequences*,
  arXiv:2102.13641 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Interval LineDeriv Matrix Topology

/-! ### Private radial bump and mollification helpers -/

private lemma exists_unit_vector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  refine ⟨‖w‖⁻¹ • w, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

private lemma toSphere_real_univ_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    0 < (volume : Measure E).toSphere.real univ := by
  rw [Measure.toSphere_real_apply_univ]
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)

/-! ### Radial component of distributions and characterization of radial distributions -/

namespace Distribution

section RadialPart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

section TopologicalVectorSpace

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Radial projection `T ↦ T̃` on distributions `𝓓'((⊤ : Opens E), F)`, defined by precomposition
with `TestFunction.radializeCLM`: `(radialPartCLM T) φ = T (radializeCLM φ)`. -/
def radialPartCLM : 𝓓'((⊤ : Opens E), F) →L[ℝ] 𝓓'((⊤ : Opens E), F) :=
  TestFunction.radializeCLM.precompCompactConvergenceCLM F

/-- Definitional unfolding of `Distribution.radialPartCLM`. -/
theorem radialPartCLM_def :
    (radialPartCLM : 𝓓'((⊤ : Opens E), F) →L[ℝ] 𝓓'((⊤ : Opens E), F)) =
      TestFunction.radializeCLM.precompCompactConvergenceCLM F := by
  unfold radialPartCLM; rfl

/-- Evaluation of `Distribution.radialPartCLM T` on a test function `φ`. -/
@[simp, grind =]
theorem radialPartCLM_apply (T : 𝓓'((⊤ : Opens E), F)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    radialPartCLM T φ = T (TestFunction.radializeCLM φ) := by
  unfold radialPartCLM; rfl

/-- The radial component `radialPartCLM T` of any distribution `T` is radial. -/
theorem isRadial_radialPartCLM (T : 𝓓'((⊤ : Opens E), F)) :
    IsRadial (radialPartCLM T) := by
  rw [isRadial_iff_apply]
  intro U φ
  rw [radialPartCLM_apply, radialPartCLM_apply,
    TestFunction.radializeCLM_transport_linearIsometryEquiv]

/-- Radial projection commutes with distributional dilation for every nonzero scalar `r`. -/
theorem radialPartCLM_dilateCLM {r : ℝ} (hr : r ≠ 0) (T : 𝓓'((⊤ : Opens E), F)) :
    radialPartCLM (dilateCLM hr (mapsTo_univ _ _) T) =
      dilateCLM hr (mapsTo_univ _ _) (radialPartCLM T) := by
  ext φ
  rw [radialPartCLM_apply, dilateCLM_apply, dilateCLM_apply, radialPartCLM_apply,
    TestFunction.dilateCLM_radializeCLM]

end TopologicalVectorSpace

section Characterization

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private noncomputable def radialBumpRaw {r : ℝ} (hr : 0 < r) :
    𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun x : E ↦ Real.smoothTransition (2 - 2 * r⁻¹ ^ 2 * ‖x‖ ^ 2),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (contDiff_norm_sq ℝ))),
    HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx ↦ by
      have hgt : r < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)
      have hge1 : 1 ≤ r⁻¹ * ‖x‖ := by rw [← div_eq_inv_mul]; exact (one_le_div hr).mpr hgt.le
      have hsq : 1 ≤ r⁻¹ ^ 2 * ‖x‖ ^ 2 := by
        simpa [mul_pow] using (one_le_sq_iff₀ (by positivity)).mpr hge1
      exact Real.smoothTransition.zero_of_nonpos (by nlinarith),
    fun _ _ ↦ trivial⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma radialBumpRaw_nonneg {r : ℝ} (hr : 0 < r) (x : E) :
    0 ≤ radialBumpRaw (E := E) hr x :=
  Real.smoothTransition.nonneg _

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma radialBumpRaw_eq_one_of_norm_le_half {r : ℝ} (hr : 0 < r) {x : E}
    (hx : ‖x‖ ≤ r / 2) : radialBumpRaw (E := E) hr x = 1 := by
  have hle_half : r⁻¹ * ‖x‖ ≤ 1 / 2 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by linarith)
  have hnonneg : 0 ≤ r⁻¹ * ‖x‖ := mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg x)
  have hsq' : r⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ 1 / 4 := by
    calc r⁻¹ ^ 2 * ‖x‖ ^ 2 = (r⁻¹ * ‖x‖) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (1 / 2) ^ 2 := by nlinarith
      _ = 1 / 4 := by norm_num
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma radialBumpRaw_tsupport_subset {r : ℝ} (hr : 0 < r) :
    tsupport (radialBumpRaw (E := E) hr : E → ℝ) ⊆ closedBall 0 r := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnx
  refine hx ?_
  have hgt : r < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hnx)
  have hge1 : 1 ≤ r⁻¹ * ‖x‖ := by rw [← div_eq_inv_mul]; exact (one_le_div hr).mpr hgt.le
  have hsq : 1 ≤ r⁻¹ ^ 2 * ‖x‖ ^ 2 := by
    simpa [mul_pow] using (one_le_sq_iff₀ (by positivity)).mpr hge1
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

private noncomputable def radialBumpKernel (n : ℕ) : 𝓓((⊤ : Opens E), ℝ) :=
  let b := radialBumpRaw (E := E) (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  (∫ x : E, b x ∂volume)⁻¹ • b

omit [Nontrivial E] in
private lemma radialBumpKernel_tsupport_subset (n : ℕ) :
    tsupport (radialBumpKernel (E := E) n : E → ℝ) ⊆ closedBall 0 (((n : ℝ) + 1)⁻¹) := by
  have h1 := tsupport_smul_subset_right
    (fun _ : E ↦ (∫ x : E,
      radialBumpRaw (E := E) (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) x ∂volume)⁻¹)
    (radialBumpRaw (E := E) (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) : E → ℝ)
  exact h1.trans (radialBumpRaw_tsupport_subset _)

omit [Nontrivial E] in
private lemma radialBumpKernel_nonneg (n : ℕ) (x : E) :
    0 ≤ radialBumpKernel (E := E) n x := by
  have hr : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hint_nn : 0 ≤ ∫ y : E, radialBumpRaw (E := E) hr y ∂volume :=
    integral_nonneg (radialBumpRaw_nonneg hr)
  exact mul_nonneg (inv_nonneg.mpr hint_nn) (radialBumpRaw_nonneg hr x)

omit [Nontrivial E] in
private lemma radialBumpKernel_integral (n : ℕ) :
    ∫ x : E, radialBumpKernel (E := E) n x ∂volume = 1 := by
  have hr : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  let b := radialBumpRaw (E := E) hr
  have hb_int : Integrable (b : E → ℝ) volume :=
    b.contDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb_pos : 0 < ∫ x : E, b x ∂volume := by
    refine (integral_pos_iff_support_of_nonneg (radialBumpRaw_nonneg hr) hb_int).mpr ?_
    refine lt_of_lt_of_le (measure_ball_pos volume (0 : E) (half_pos hr)) (measure_mono ?_)
    intro x hx
    have hxlt : ‖x‖ < ((n : ℝ) + 1)⁻¹ / 2 := by simpa [mem_ball_zero_iff] using hx
    have h1 : b x = 1 := radialBumpRaw_eq_one_of_norm_le_half hr hxlt.le
    change b x ≠ 0
    simp [h1]
  change ∫ x : E, (∫ y : E, b y ∂volume)⁻¹ * b x ∂volume = 1
  rw [integral_const_mul, inv_mul_cancel₀ hb_pos.ne']

omit [Nontrivial E] in
private lemma radialBumpKernel_comp_linearIsometryEquiv (n : ℕ) (U : E ≃ₗᵢ[ℝ] E) (x : E) :
    radialBumpKernel (E := E) n (U x) = radialBumpKernel (E := E) n x := by
  simp [radialBumpKernel, radialBumpRaw, U.norm_map]

private def explicitMollify (χ ρ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨convolution (ρ : E → ℝ) (χ : E → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) volume,
    χ.hasCompactSupport.contDiff_convolution_right _
      ρ.contDiff.continuous.locallyIntegrable χ.contDiff,
    ρ.hasCompactSupport.convolution _ χ.hasCompactSupport,
    fun _ _ ↦ trivial⟩

omit [Nontrivial E] in
private lemma explicitMollify_apply_eq_swap (χ ρ : 𝓓((⊤ : Opens E), ℝ)) :
    (explicitMollify χ ρ : E → ℝ) =
      convolution (χ : E → ℝ) (ρ : E → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  ext x
  refine (convolution_lsmul_swap (f := (ρ : E → ℝ)) (g := (χ : E → ℝ))).trans ?_
  exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)

omit [Nontrivial E] in
private lemma tendsto_explicitMollify (χ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun n : ℕ ↦ explicitMollify χ (radialBumpKernel (E := E) n)) atTop (𝓝 χ) := by
  let K : Set E := (fun p : E × E ↦ p.1 + p.2) '' (closedBall (0 : E) 1 ×ˢ tsupport (χ : E → ℝ))
  have hK : IsCompact K :=
    ((isCompact_closedBall 0 1).prod χ.hasCompactSupport.isCompact).image (by fun_prop)
  have hsupp : ∀ n : ℕ,
      tsupport (explicitMollify χ (radialBumpKernel (E := E) n) : E → ℝ) ⊆ K := by
    intro n
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    have hsub := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
      (f := (radialBumpKernel (E := E) n : E → ℝ)) (g := (χ : E → ℝ)) (μ := volume) hx
    rw [Set.mem_add] at hsub
    rcases hsub with ⟨y, hy, z, hz, hyz⟩
    refine ⟨(y, z), ⟨?_, subset_tsupport _ hz⟩, hyz⟩
    have hy_ball := radialBumpKernel_tsupport_subset (E := E) n (subset_tsupport _ hy)
    exact closedBall_subset_closedBall
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hy_ball
  refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (subset_univ _) hsupp
    fun k _ ↦ ?_
  have hder : ∀ n : ℕ,
      iteratedFDeriv ℝ k (explicitMollify χ (radialBumpKernel (E := E) n) : E → ℝ) =
        convolution (radialBumpKernel (E := E) n : E → ℝ)
          (iteratedFDeriv ℝ k (χ : E → ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ) volume := fun n ↦ by
    have hL : (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) ℝ ℝ).comp
        (ContinuousLinearMap.lsmul ℝ ℝ) = ContinuousLinearMap.lsmul ℝ ℝ := by
      ext a m; simp
    have hcon := χ.hasCompactSupport.iteratedFDeriv_convolution_right
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      (radialBumpKernel (E := E) n).contDiff.continuous.locallyIntegrable χ.contDiff (n := k)
      (by simp)
    rw [hL] at hcon
    exact hcon
  simp_rw [hder]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc : UniformContinuous (iteratedFDeriv ℝ k (χ : E → ℝ)) :=
    (χ.hasCompactSupport.iteratedFDeriv k).uniformContinuous_of_continuous
      (χ.contDiff.continuous_iteratedFDeriv (by simp))
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  have hrn_lt : ((n : ℝ) + 1)⁻¹ < δ := by
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact lt_of_le_of_lt hle (by simpa [one_div] using hN)
  have hρ_int : Integrable (radialBumpKernel (E := E) n : E → ℝ) volume :=
    (radialBumpKernel (E := E) n).contDiff.continuous.integrable_of_hasCompactSupport
      (radialBumpKernel (E := E) n).hasCompactSupport
  have hconv_ex := (radialBumpKernel (E := E) n).hasCompactSupport.convolutionExists_left
    (g := iteratedFDeriv ℝ k (χ : E → ℝ)) (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (radialBumpKernel (E := E) n).contDiff.continuous
    (χ.contDiff.continuous_iteratedFDeriv (by simp)).locallyIntegrable x
  have hdiff : iteratedFDeriv ℝ k (χ : E → ℝ) x -
      convolution (radialBumpKernel (E := E) n : E → ℝ)
        (iteratedFDeriv ℝ k (χ : E → ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ) volume x =
      ∫ y : E, (radialBumpKernel (E := E) n y) •
        (iteratedFDeriv ℝ k (χ : E → ℝ) x - iteratedFDeriv ℝ k (χ : E → ℝ) (x - y)) ∂volume := by
    have h1 : ∫ y : E, radialBumpKernel (E := E) n y • iteratedFDeriv ℝ k (χ : E → ℝ) x ∂volume =
        iteratedFDeriv ℝ k (χ : E → ℝ) x := by
      rw [integral_smul_const, radialBumpKernel_integral, one_smul]
    conv_lhs => rw [convolution_def, ← h1]
    rw [← integral_sub (hρ_int.smul_const _) hconv_ex.integrable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [smul_sub]
  rw [dist_eq_norm, hdiff]
  have hbound : ‖∫ y : E, (radialBumpKernel (E := E) n y) •
      (iteratedFDeriv ℝ k (χ : E → ℝ) x - iteratedFDeriv ℝ k (χ : E → ℝ) (x - y)) ∂volume‖ ≤
      ∫ y : E, radialBumpKernel (E := E) n y * (ε / 2) ∂volume := by
    refine norm_integral_le_of_norm_le (hρ_int.mul_const _) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (radialBumpKernel_nonneg n y)]
    by_cases hy : radialBumpKernel (E := E) n y = 0
    · simp [hy]
    · have hy_ball : ‖y‖ ≤ ((n : ℝ) + 1)⁻¹ := mem_closedBall_zero_iff.mp
        (radialBumpKernel_tsupport_subset (E := E) n (subset_tsupport _ hy))
      have hdist : dist x (x - y) < δ := by
        simpa [dist_eq_norm, sub_sub_cancel] using lt_of_le_of_lt hy_ball hrn_lt
      have hnorm_le : ‖iteratedFDeriv ℝ k (χ : E → ℝ) x - iteratedFDeriv ℝ k (χ : E → ℝ) (x - y)‖ ≤
          ε / 2 := by
        simpa [dist_eq_norm] using (hδ_uc hdist).le
      exact mul_le_mul_of_nonneg_left hnorm_le (radialBumpKernel_nonneg n y)
  have hint_eps : ∫ y : E, radialBumpKernel (E := E) n y * (ε / 2) ∂volume = ε / 2 := by
    rw [integral_mul_const, radialBumpKernel_integral, one_mul]
  exact lt_of_le_of_lt (hbound.trans_eq hint_eps) (half_lt_self hε)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Characterization of radial distributions via radialization.** If `T : 𝓓'((⊤ : Opens E), F)`
is radial, then `T φ = T (TestFunction.radializeCLM φ)` for every test function `φ`. -/
theorem IsRadial.apply_eq_apply_radializeCLM {T : 𝓓'((⊤ : Opens E), F)} (hT : IsRadial T)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    T φ = T (TestFunction.radializeCLM φ) := by
  have heq : ∀ n : ℕ, T (explicitMollify φ (radialBumpKernel (E := E) n)) =
      T (explicitMollify (TestFunction.radializeCLM φ) (radialBumpKernel (E := E) n)) := by
    intro n
    let ρ := radialBumpKernel (E := E) n
    let g : E → F := T.translatePairing ρ
    have hg_cont : Continuous g := by
      have hcon := T.contDiffOn_translatePairing ρ
      have huniv : {x : E | MapsTo (· + x) (tsupport (ρ : E → ℝ)) (⊤ : Opens E)} = univ := by
        ext x; simp [MapsTo]
      rw [huniv, contDiffOn_univ] at hcon
      exact hcon.continuous
    have hg_inv : ∀ (U : E ≃ₗᵢ[ℝ] E) (x : E), g (U x) = g x := by
      intro U x
      let ψ₁ : 𝓓((⊤ : Opens E), ℝ) :=
        ⟨fun y ↦ ρ (y - x), ρ.contDiff.comp (contDiff_id.sub contDiff_const),
          ρ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x), fun _ _ ↦ trivial⟩
      let ψ₂ : 𝓓((⊤ : Opens E), ℝ) :=
        ⟨fun y ↦ ρ (y - U x), ρ.contDiff.comp (contDiff_id.sub contDiff_const),
          ρ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (U x)), fun _ _ ↦ trivial⟩
      have htr : U.toContinuousLinearEquiv.transportTestFunction ℝ (mapsTo_univ _ _) ψ₁ = ψ₂ := by
        ext y
        rw [ContinuousLinearEquiv.transportTestFunction_apply]
        change ρ (U.symm y - x) = ρ (y - U x)
        have hsub : U.symm y - x = U.symm (y - U x) := by
          rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
        rw [hsub, radialBumpKernel_comp_linearIsometryEquiv]
      change T.translatePairing ρ (U x) = T.translatePairing ρ x
      rw [T.translatePairing_eq (φ := ψ₂) (fun y ↦ by change ρ (y - U x) = ρ (y - U x); rfl),
        ← htr, (isRadial_iff_apply T).mp hT U ψ₁,
        ← T.translatePairing_eq (φ := ψ₁) (fun y ↦ by change ρ (y - x) = ρ (y - x); rfl)]
    have hg_rad : ∀ x y : E, ‖x‖ = ‖y‖ → g x = g y := fun x y hxy ↦
      (Function.isRadial_iff_comp_linearIsometryEquiv g).mpr (fun U ↦ funext (hg_inv U)) hxy
    have hL : T (explicitMollify φ ρ) = ∫ y : E, φ y • g y ∂volume :=
      T.apply_eq_integral_smul_translatePairing ρ
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
        φ.hasCompactSupport (fun _ _ _ _ ↦ trivial)
        (explicitMollify_apply_eq_swap φ ρ)
    have hR : T (explicitMollify (TestFunction.radializeCLM φ) ρ) =
        ∫ y : E, TestFunction.radializeCLM φ y • g y ∂volume :=
      T.apply_eq_integral_smul_translatePairing ρ
        ((TestFunction.radializeCLM φ).contDiff.continuous.integrable_of_hasCompactSupport
          (TestFunction.radializeCLM φ).hasCompactSupport)
        (TestFunction.radializeCLM φ).hasCompactSupport (fun _ _ _ _ ↦ trivial)
        (explicitMollify_apply_eq_swap (TestFunction.radializeCLM φ) ρ)
    rw [hL, hR]
    have hint1 : Integrable (fun y : E ↦ φ y • g y) volume :=
      (φ.contDiff.continuous.smul hg_cont).integrable_of_hasCompactSupport
        φ.hasCompactSupport.smul_right
    have hint2 : Integrable (fun y : E ↦ TestFunction.radializeCLM φ y • g y) volume :=
      ((TestFunction.radializeCLM φ).contDiff.continuous.smul
        hg_cont).integrable_of_hasCompactSupport
        (TestFunction.radializeCLM φ).hasCompactSupport.smul_right
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hint1,
      TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    obtain ⟨e₀, he₀⟩ := exists_unit_vector E
    have hg_const : ∀ u : sphere (0 : E) 1, g (r • (u : E)) = g (r • e₀) := fun u ↦ by
      refine hg_rad _ _ ?_
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere u, he₀]
    have h1 : ∫ u : sphere (0 : E) 1, φ (r • (u : E)) • g (r • (u : E)) ∂volume.toSphere =
        (∫ u : sphere (0 : E) 1, φ (r • (u : E)) ∂volume.toSphere) • g (r • e₀) := by
      simp_rw [hg_const]
      exact integral_smul_const (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) (g (r • e₀))
    have h2 : ∫ u : sphere (0 : E) 1,
          TestFunction.radializeCLM φ (r • (u : E)) • g (r • (u : E)) ∂volume.toSphere =
        (∫ u : sphere (0 : E) 1, TestFunction.radializeCLM φ (r • (u : E)) ∂volume.toSphere) •
          g (r • e₀) := by
      simp_rw [hg_const]
      exact integral_smul_const
        (fun u : sphere (0 : E) 1 ↦ TestFunction.radializeCLM φ (r • (u : E))) (g (r • e₀))
    have hsphere_eq : ∫ u : sphere (0 : E) 1,
        TestFunction.radializeCLM φ (r • (u : E)) ∂volume.toSphere =
        ∫ u : sphere (0 : E) 1, φ (r • (u : E)) ∂volume.toSphere := by
      have hconst : ∀ u : sphere (0 : E) 1,
          TestFunction.radializeCLM φ (r • (u : E)) = TestFunction.radialMeanFun φ r := fun u ↦ by
        rw [TestFunction.radializeCLM_apply, TestFunction.radialMean_apply, norm_smul,
          norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr_pos.le]
      simp_rw [hconst, integral_const, smul_eq_mul, TestFunction.radialMeanFun_def]
      rw [show volume.toSphere.real univ *
          ((volume.toSphere.real univ)⁻¹ *
            ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere) =
          (volume.toSphere.real univ * (volume.toSphere.real univ)⁻¹) *
            ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere by ring,
        mul_inv_cancel₀ toSphere_real_univ_pos.ne', one_mul]
    rw [h1, h2, hsphere_eq]
  have hT1 : Tendsto (fun n : ℕ ↦ T (explicitMollify φ (radialBumpKernel (E := E) n)))
      atTop (𝓝 (T φ)) :=
    (T.continuous.tendsto φ).comp (tendsto_explicitMollify φ)
  have hT2 : Tendsto
      (fun n : ℕ ↦
        T (explicitMollify (TestFunction.radializeCLM φ) (radialBumpKernel (E := E) n)))
      atTop (𝓝 (T (TestFunction.radializeCLM φ))) :=
    (T.continuous.tendsto (TestFunction.radializeCLM φ)).comp
      (tendsto_explicitMollify (TestFunction.radializeCLM φ))
  exact tendsto_nhds_unique hT1 (hT2.congr fun n ↦ (heq n).symm)

/-- A radial distribution equals its own radial component: `T.IsRadial → radialPartCLM T = T`. -/
theorem IsRadial.radialPartCLM_eq {T : 𝓓'((⊤ : Opens E), F)} (hT : IsRadial T) :
    radialPartCLM T = T := by
  ext φ
  rw [radialPartCLM_apply, ← hT.apply_eq_apply_radializeCLM φ]

/-- A distribution is radial if and only if it equals its radial component `radialPartCLM T`. -/
theorem isRadial_iff_radialPartCLM_eq (T : 𝓓'((⊤ : Opens E), F)) :
    IsRadial T ↔ radialPartCLM T = T :=
  ⟨IsRadial.radialPartCLM_eq, fun h ↦ h ▸ isRadial_radialPartCLM T⟩

end Characterization

section Regular

omit [Nontrivial E] in
/-- Every locally integrable radial function `x ↦ g ‖x‖` defines a radial distribution. -/
theorem isRadial_ofFun_comp_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : LocallyIntegrable (fun x : E ↦ g ‖x‖) volume) :
    IsRadial (ofFun (⊤ : Opens E) (fun x ↦ g ‖x‖) volume ⊤) := by
  rw [isRadial_iff]
  intro U
  rw [compCLMOfContinuousLinearEquiv_ofFun U.toContinuousLinearEquiv
    (mapsTo_univ (U.toContinuousLinearEquiv : E → E) ((⊤ : Opens E) : Set E)) volume
    (hg.locallyIntegrableOn (⊤ : Opens E))]
  congr 1
  ext x
  simp [U.norm_map]

end Regular

end RadialPart

end Distribution

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def radialBumpTestFun (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun x : E ↦ Real.smoothTransition (2 - 2 * ‖x‖ ^ 2),
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))),
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx ↦ by
      have hgt : 1 < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)
      have hsq : 1 ≤ ‖x‖ ^ 2 := (one_le_sq_iff₀ (norm_nonneg x)).mpr hgt.le
      exact Real.smoothTransition.zero_of_nonpos (by nlinarith),
    fun _ _ ↦ trivial⟩

private lemma radialBumpTestFun_isRadial (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    TestFunction.IsRadial (radialBumpTestFun E) := by
  rw [TestFunction.isRadial_iff]
  intro U x
  change Real.smoothTransition (2 - 2 * ‖U x‖ ^ 2) = Real.smoothTransition (2 - 2 * ‖x‖ ^ 2)
  rw [U.norm_map]

private lemma radialBumpTestFun_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    radialBumpTestFun E 0 = 1 := by
  change Real.smoothTransition (2 - 2 * ‖(0 : E)‖ ^ 2) = 1
  simp [Real.smoothTransition.one_of_one_le]

private lemma radialBumpTestFun_eq_one_of_norm_le_half (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : E} (hx : ‖x‖ ≤ 1 / 2) :
    radialBumpTestFun E x = 1 := by
  have hnonneg : 0 ≤ ‖x‖ := norm_nonneg x
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

private lemma radialBumpTestFun_eventuallyEq_one (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (radialBumpTestFun E : E → ℝ) =ᶠ[𝓝 (0 : E)] 1 := by
  filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hx' : ‖x‖ < 1 / 2 := by simpa [mem_ball_zero_iff] using hx
  exact radialBumpTestFun_eq_one_of_norm_le_half E hx'.le

namespace TestFunction

/-- Non-vacuity witness: every finite-dimensional inner product space admits a nonzero radial test
function. -/
theorem exists_isRadial_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ φ : 𝓓((⊤ : Opens E), ℝ), IsRadial φ ∧ φ ≠ 0 := by
  refine ⟨radialBumpTestFun E, radialBumpTestFun_isRadial E, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun f : 𝓓((⊤ : Opens E), ℝ) ↦ f 0) h0
  rw [radialBumpTestFun_zero E] at h1
  norm_num at h1

/-- Sharpness witness: every nontrivial finite-dimensional inner product space admits a non-radial
test function. -/
theorem exists_not_isRadial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ φ : 𝓓((⊤ : Opens E), ℝ), ¬ IsRadial φ := by
  obtain ⟨u, hu⟩ := exists_unit_vector E
  let φ : 𝓓((⊤ : Opens E), ℝ) := smulLeftCLM (⊤ : Opens E) ℝ ⊤ (innerSL ℝ u) (radialBumpTestFun E)
  refine ⟨φ, fun hrad ↦ ?_⟩
  have hneg := (isRadial_iff φ).mp hrad (LinearIsometryEquiv.neg ℝ) ((2⁻¹ : ℝ) • u)
  have hnorm1 : ‖(2⁻¹ : ℝ) • u‖ ≤ 1 / 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    norm_num
  have hnorm2 : ‖-((2⁻¹ : ℝ) • u)‖ ≤ 1 / 2 := by
    simpa [norm_neg] using hnorm1
  have hval1 : φ ((2⁻¹ : ℝ) • u) = 2⁻¹ := by
    rw [show φ ((2⁻¹ : ℝ) • u) =
      (innerSL ℝ u ((2⁻¹ : ℝ) • u)) • radialBumpTestFun E ((2⁻¹ : ℝ) • u) from
      congrFun (smulLeftCLM_apply (innerSL ℝ u).contDiff _) _]
    rw [radialBumpTestFun_eq_one_of_norm_le_half E hnorm1, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, smul_eq_mul,
      mul_one]
  have hval2 : φ ((LinearIsometryEquiv.neg ℝ) ((2⁻¹ : ℝ) • u)) = -2⁻¹ := by
    rw [show φ ((LinearIsometryEquiv.neg ℝ) ((2⁻¹ : ℝ) • u)) =
      (innerSL ℝ u (-((2⁻¹ : ℝ) • u))) • radialBumpTestFun E (-((2⁻¹ : ℝ) • u)) from
      congrFun (smulLeftCLM_apply (innerSL ℝ u).contDiff _) _]
    rw [radialBumpTestFun_eq_one_of_norm_le_half E hnorm2, innerSL_apply_apply,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      smul_eq_mul, mul_one]
  rw [hval1, hval2] at hneg
  linarith

end TestFunction

namespace Distribution

/-- The Dirac delta distribution at the origin is radial. -/
theorem isRadial_delta_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsRadial (delta (0 : E) : 𝓓'((⊤ : Opens E), ℝ)) := by
  rw [isRadial_iff_apply]
  intro U φ
  simp [delta_apply]

/-- Directional differentiation breaks radial symmetry of the Dirac delta: for any `u ≠ 0`,
`∂_{u} (delta 0)` is not radial. -/
theorem not_isRadial_lineDerivOp_delta_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : E} (hu : u ≠ 0) :
    ¬ IsRadial (∂_{u} (delta (0 : E) : 𝓓'((⊤ : Opens E), ℝ))) := by
  intro hrad
  rw [isRadial_iff_apply] at hrad
  let φ : 𝓓((⊤ : Opens E), ℝ) :=
    TestFunction.smulLeftCLM (⊤ : Opens E) ℝ ⊤ (innerSL ℝ u) (radialBumpTestFun E)
  have hneg := hrad (LinearIsometryEquiv.neg ℝ) φ
  have htr :
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toContinuousLinearEquiv.transportTestFunction ℝ
        (mapsTo_univ _ _) φ = -φ := by
    ext x
    rw [ContinuousLinearEquiv.transportTestFunction_apply]
    change φ (-x) = -φ x
    rw [show φ (-x) = (innerSL ℝ u (-x)) • radialBumpTestFun E (-x) from
      congrFun (TestFunction.smulLeftCLM_apply (innerSL ℝ u).contDiff _) _]
    rw [show φ x = (innerSL ℝ u x) • radialBumpTestFun E x from
      congrFun (TestFunction.smulLeftCLM_apply (innerSL ℝ u).contDiff _) _]
    have hr := (TestFunction.isRadial_iff _).mp (radialBumpTestFun_isRadial E)
      (LinearIsometryEquiv.neg ℝ) x
    change radialBumpTestFun E (-x) = radialBumpTestFun E x at hr
    rw [hr, map_neg, neg_smul]
  rw [htr, map_neg] at hneg
  have hval : (∂_{u} (delta (0 : E) : 𝓓'((⊤ : Opens E), ℝ))) φ = -(‖u‖ ^ 2) := by
    rw [lineDerivOp_apply_apply, delta_apply]
    change -(fderiv ℝ (φ : E → ℝ) 0 u) = -(‖u‖ ^ 2)
    have hev : (φ : E → ℝ) =ᶠ[𝓝 (0 : E)] fun x ↦ ⟪u, x⟫_ℝ := by
      filter_upwards [radialBumpTestFun_eventuallyEq_one E] with x hx
      rw [show φ x = (innerSL ℝ u x) • radialBumpTestFun E x from
        congrFun (TestFunction.smulLeftCLM_apply (innerSL ℝ u).contDiff _) _]
      simp [hx]
    have hfderiv : fderiv ℝ (φ : E → ℝ) 0 = (innerSL ℝ u : E →L[ℝ] ℝ) := by
      rw [hev.fderiv_eq]
      exact (innerSL ℝ u).fderiv
    rw [hfderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hval, neg_neg] at hneg
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  linarith

/-- Sharpness witness: every nontrivial finite-dimensional inner product space admits a non-radial
distribution. -/
theorem exists_not_isRadial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ T : 𝓓'((⊤ : Opens E), ℝ), ¬ IsRadial T := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact ⟨∂_{u} (delta (0 : E) : 𝓓'((⊤ : Opens E), ℝ)),
    not_isRadial_lineDerivOp_delta_zero hu⟩

end Distribution

end Witnesses

end
