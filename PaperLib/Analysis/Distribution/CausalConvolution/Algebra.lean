module

public import PaperLib.Analysis.Distribution.CausalConvolution.Basic

import PaperLib.Analysis.Convolution.Titchmarsh.Complex
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convolution

/-!
# Commutative `ℂ`-Algebra and Integral Domain Structure of $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$

This module proves that causal convolution endows Laurent Schwartz's space
`Distribution.LeftSupported` ($\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$) with the structure of a
commutative `ℂ`-algebra and an integral domain (`IsDomain`):

1. **Smooth causal mollifier approximation**: normalized smooth test functions `causalMollifier n`
   supported in `[0, 1 / (n + 1)]` satisfy `(T * ofTestFunction (causalMollifier n)) φ → T φ` for
   every `T : LeftSupported` and `φ : 𝓓((⊤ : Opens ℝ), ℝ)`.
2. **Commutative `ℂ`-algebra and shift/Dirac laws**: commutativity, associativity, unitality,
   distributivity, and `ℂ`-bilinearity of causal convolution (`CommRing LeftSupported`,
   `Algebra ℂ LeftSupported`), together with `delta_mul`, `mul_delta`, `delta_mul_delta`,
   `shift_mul`, `mul_shift`, and invertibility of `delta c` (`deltaUnit`, `isUnit_delta`).
3. **Schwartz's Integral Domain Theorem**: combining test-function regularization
   `T * ofTestFunction ρ = ofLocallyIntegrable (T.regularize ρ) ...` with the complex whole-line
   left-supported Titchmarsh theorem yields `eq_zero_or_eq_zero_of_mul_eq_zero`,
   `NoZeroDivisors LeftSupported`, and `IsDomain LeftSupported`.
4. **Sharpness of left-bounded support**: on the whole real line without left-bounded support, the
   constant function `1 : ℝ → ℂ` and `(deriv φ : ℝ → ℂ)` for any nonzero test function `φ` are both
   not almost-everywhere zero yet have identically zero whole-line convolution.

## Main declarations

* `Distribution.LeftSupported.causalMollifier`,
  `Distribution.LeftSupported.tendsto_regularize_apply`: smooth causal approximate identity on
  `LeftSupported`.
* `Distribution.LeftSupported.instCommRing`, `Distribution.LeftSupported.instAlgebra`,
  `Distribution.LeftSupported.algebraMap_apply`: commutative ring and `ℂ`-algebra instances on
  `LeftSupported`.
* `Distribution.LeftSupported.delta_mul`, `Distribution.LeftSupported.mul_delta`,
  `Distribution.LeftSupported.delta_mul_delta`, `Distribution.LeftSupported.shift_mul`,
  `Distribution.LeftSupported.mul_shift`, `Distribution.LeftSupported.deltaUnit`,
  `Distribution.LeftSupported.isUnit_delta`: Dirac convolution, shift equivariance, and units.
* `Distribution.LeftSupported.eq_zero_or_eq_zero_of_mul_eq_zero`,
  `Distribution.LeftSupported.instNoZeroDivisors`, `Distribution.LeftSupported.instIsDomain`:
  Schwartz's integral domain theorem on $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$.
* `Distribution.const_one_convolution_deriv_testFunction_eq_zero`,
  `Distribution.not_ae_eq_zero_deriv_of_ne_zero`,
  `Distribution.exists_wholeLine_convolution_zero_divisors`: sharpness counterexample showing
  failure of the integral-domain property without left-bounded support.

## References

* Ceren Özden, Arran Fernandez, *Unique axiomatisation of fractional integral operators on the
  real line*, arXiv:2608.00021 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactConvergenceCLM ContDiff Convolution Distributions Topology

namespace Distribution.LeftSupported

/-! ### Causal mollifiers and pointwise approximate identity -/

private theorem causal_mollifier_exists (n : ℕ) :
    ∃ ρ : 𝓓((⊤ : Opens ℝ), ℝ),
      (∀ y, 0 ≤ ρ y) ∧ (∫ y, ρ y = 1) ∧ tsupport (ρ : ℝ → ℝ) ⊆ Icc 0 (1 / (n + 1 : ℝ)) := by
  let r : ℝ := 1 / (2 * (n + 1 : ℝ))
  have hr : 0 < r := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f0 : ℝ → ℝ := b.normed volume
  let φ0 : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨f0, b.contDiff_normed, b.hasCompactSupport_normed, subset_univ _⟩
  let ρ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    TauCeti.translateTestFunction (h := r) (mapsTo_univ _ _) φ0
  refine ⟨ρ, fun x ↦ by
      dsimp only [ρ]; rw [TauCeti.translateTestFunction_apply]; exact b.nonneg_normed (x - r),
    ?_, ?_⟩
  · have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) f0 r
    have heq : (ρ : ℝ → ℝ) = fun y ↦ f0 (y - r) := funext fun y ↦
      TauCeti.translateTestFunction_apply _ _ y
    rw [heq, hsub]
    exact b.integral_normed
  · have heq : (ρ : ℝ → ℝ) = fun y ↦ f0 (y - r) := funext fun y ↦
      TauCeti.translateTestFunction_apply _ _ y
    rw [heq, TauCeti.tsupport_comp_sub_right]
    intro y hy
    have hsupp : tsupport f0 ⊆ closedBall (0 : ℝ) r := by
      rw [tsupport, b.support_normed_eq]
      exact closure_ball_subset_closedBall
    have hy' : ‖y - r‖ ≤ r := by simpa [Real.norm_eq_abs, dist_zero_right] using hsupp hy
    have habs := abs_le.mp hy'
    have h2r : r + r = 1 / (n + 1 : ℝ) := by dsimp [r]; field_simp; ring
    exact ⟨by linarith, by linarith⟩

/-- Sequence of smooth nonnegative unit-mass causal mollifiers supported in `[0, 1 / (n + 1)]`. -/
def causalMollifier (n : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  (causal_mollifier_exists n).choose

/-- `causalMollifier n` is pointwise nonnegative on `ℝ`. -/
theorem causalMollifier_nonneg (n : ℕ) (y : ℝ) : 0 ≤ causalMollifier n y :=
  (causal_mollifier_exists n).choose_spec.1 y

/-- `causalMollifier n` has total Lebesgue integral `1`. -/
theorem causalMollifier_integral (n : ℕ) : ∫ y, causalMollifier n y = 1 :=
  (causal_mollifier_exists n).choose_spec.2.1

/-- `causalMollifier n` has topological support contained in `Icc 0 (1 / (n + 1))`. -/
theorem tsupport_causalMollifier_subset (n : ℕ) :
    tsupport (causalMollifier n : ℝ → ℝ) ⊆ Icc 0 (1 / (n + 1 : ℝ)) :=
  (causal_mollifier_exists n).choose_spec.2.2

/-- Pointwise convergence `(T * ofTestFunction (causalMollifier n)) φ → T φ` as `n → ∞`. -/
theorem tendsto_regularize_apply (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun n ↦ (T * ofTestFunction (causalMollifier n)) φ) atTop (𝓝 (T φ)) := by
  have heval : ∀ n, (T * ofTestFunction (causalMollifier n)) φ =
      ∫ y, causalMollifier n y • T.toDistribution.translatePairing φ (-y) := fun n ↦ by
    rw [mul_ofTestFunction_right_apply]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Complex.real_smul, mul_comm])
  simp_rw [heval]
  have hcont_pos : Continuous fun y : ℝ ↦ T.toDistribution.translatePairing φ y := by
    have hc1 : ContDiffOn ℝ ∞ (T.toDistribution.translatePairing φ) univ := by
      simpa using T.toDistribution.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φ
    exact (contDiffOn_univ.mp hc1).continuous
  have h0 : T.toDistribution.translatePairing φ 0 = T φ :=
    T.toDistribution.translatePairing_eq (φ := φ) fun _ ↦ by simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδtp⟩ := Metric.continuousAt_iff.mp (hcont_pos.continuousAt (x := 0))
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsupp_n : support (causalMollifier n : ℝ → ℝ) ⊆ ball 0 δ := fun y hy ↦ by
    have hyIcc := tsupport_causalMollifier_subset n (subset_tsupport _ hy)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hyIcc.1]
    have h1 : (1 / (n + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) := by gcongr
    exact hyIcc.2.trans_lt (h1.trans_lt hN)
  have hconv_dist :
      dist (((causalMollifier n : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume]
          fun y ↦ T.toDistribution.translatePairing φ y) 0) (T φ) ≤ ε / 2 := by
    rw [← h0]
    exact MeasureTheory.dist_convolution_le (μ := (volume : Measure ℝ)) (half_pos hε).le hsupp_n
      (causalMollifier_nonneg n) (causalMollifier_integral n) hcont_pos.aestronglyMeasurable
      fun y hy ↦ (hδtp hy).le
  have h_lhs : (∫ y, causalMollifier n y • T.toDistribution.translatePairing φ (-y)) =
      ((causalMollifier n : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume]
        fun y ↦ T.toDistribution.translatePairing φ y) 0 := by
    rw [convolution_def]
    simp [lsmul_apply]
  rw [h_lhs]
  exact hconv_dist.trans_lt (half_lt_self hε)

/-! ### Commutative ring and `ℂ`-algebra laws -/

private theorem test_conv_testFunction (φ ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ⇑ψ = (φ : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume] (reflectTestFunction ρ : ℝ → ℝ) := by
  let ρ' := reflectTestFunction ρ
  exact ⟨⟨(φ : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume] (ρ' : ℝ → ℝ),
    ρ'.hasCompactSupport.contDiff_convolution_right _ φ.contDiff.continuous.locallyIntegrable
      ρ'.contDiff,
    φ.hasCompactSupport.convolution _ ρ'.hasCompactSupport, subset_univ _⟩, rfl⟩

private theorem mul_ofTestFunction_left_assoc (A B : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (A * ofTestFunction ρ) * B = (A * B) * ofTestFunction ρ := by
  obtain ⟨a, ha⟩ := A.exists_dsupport_subset_Ici
  obtain ⟨c, hc⟩ := ρ.hasCompactSupport.isCompact.bddBelow
  have hρc : tsupport (ρ : ℝ → ℝ) ⊆ Ici c := fun _ hz ↦ mem_Ici.mpr (hc hz)
  have hAρ : dsupport (A * ofTestFunction ρ).toDistribution ⊆ Ici (a + c) :=
    dsupport_mul_subset_Ici ha (dsupport_ofTestFunction_subset_Ici hρc)
  obtain ⟨b, hb⟩ := B.exists_dsupport_subset_Ici
  ext φ
  obtain ⟨ψ, hψ⟩ := test_conv_testFunction φ ρ
  have hmul_eq : ((A * B) * ofTestFunction ρ) φ = (A * B) ψ := by
    rw [mul_ofTestFunction, ofLocallyIntegrable_apply]
    have h1 := Distribution.apply_eq_integral_smul_translatePairing (A * B).toDistribution
      (reflectTestFunction ρ) (φ.contDiff.continuous.integrable_of_hasCompactSupport
        φ.hasCompactSupport) φ.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) hψ
    rw [← toDistribution_apply, h1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [regularize_apply, Complex.real_smul])
  rw [hmul_eq, mul_apply_of_subset hAρ hb φ, mul_apply_of_subset ha hb ψ]
  have htp_eq : ∀ y : ℝ,
      (A * ofTestFunction ρ).toDistribution.translatePairing φ (-y) =
        A.toDistribution.translatePairing ψ (-y) := fun y ↦ by
    let φy : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) φ
    let ψy : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) ψ
    rw [Distribution.translatePairing_eq _ (φ := φy) fun z ↦
      TauCeti.translateTestFunction_apply _ _ z,
      Distribution.translatePairing_eq _ (φ := ψy) fun z ↦
        TauCeti.translateTestFunction_apply _ _ z,
      toDistribution_apply, toDistribution_apply, mul_ofTestFunction, ofLocallyIntegrable_apply]
    have hψy_eq : (ψy : ℝ → ℝ) =
        (φy : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume] (reflectTestFunction ρ : ℝ → ℝ) := by
      ext w
      have hw : ψy w = ψ (w + y) := by
        simp [ψy, TauCeti.translateTestFunction_apply, sub_neg_eq_add]
      rw [hw, hψ]
      simp only [convolution_lsmul, smul_eq_mul]
      have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ ↦ φ t * reflectTestFunction ρ (w + y - t)) (-y)
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hφy_t : φy t = φ (t + y) := by
        simp [φy, TauCeti.translateTestFunction_apply, sub_neg_eq_add]
      dsimp only
      rw [hφy_t]
      simp only [sub_neg_eq_add]
      congr 2
      ring
    have h1 := Distribution.apply_eq_integral_smul_translatePairing A.toDistribution
      (reflectTestFunction ρ) (φy.contDiff.continuous.integrable_of_hasCompactSupport
        φy.hasCompactSupport) φy.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) hψy_eq
    rw [← toDistribution_apply, h1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [regularize_apply, Complex.real_smul])
  have hclm_eq : ∀ L : ℂ →L[ℝ] ℝ,
      convTestPartCLM (A * ofTestFunction ρ).toDistribution hAρ b L φ =
        convTestPartCLM A.toDistribution ha b L ψ := fun L ↦ by
    ext y
    simp only [convTestPartCLM_apply, htp_eq y]
  rw [hclm_eq Complex.reCLM, hclm_eq Complex.imCLM]

private theorem mul_ofTestFunction_right_assoc (A B : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    A * (B * ofTestFunction ρ) = (A * B) * ofTestFunction ρ := by
  obtain ⟨a, ha⟩ := A.exists_dsupport_subset_Ici
  obtain ⟨b, hb⟩ := B.exists_dsupport_subset_Ici
  obtain ⟨c, hc⟩ := ρ.hasCompactSupport.isCompact.bddBelow
  have hρc : tsupport (ρ : ℝ → ℝ) ⊆ Ici c := fun _ hz ↦ mem_Ici.mpr (hc hz)
  have hBρ : dsupport (B * ofTestFunction ρ).toDistribution ⊆ Ici (b + c) :=
    dsupport_mul_subset_Ici hb (dsupport_ofTestFunction_subset_Ici hρc)
  ext φ
  obtain ⟨ψ, hψ⟩ := test_conv_testFunction φ ρ
  have hmul_eq : ((A * B) * ofTestFunction ρ) φ = (A * B) ψ := by
    rw [mul_ofTestFunction, ofLocallyIntegrable_apply]
    have h1 := Distribution.apply_eq_integral_smul_translatePairing (A * B).toDistribution
      (reflectTestFunction ρ) (φ.contDiff.continuous.integrable_of_hasCompactSupport
        φ.hasCompactSupport) φ.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) hψ
    rw [← toDistribution_apply, h1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [regularize_apply, Complex.real_smul])
  rw [hmul_eq]
  let Rρ : ℝ := |c| + 1
  let b' : ℝ := min b (b + c) - Rρ
  have hb' : b' - 1 < b := by
    have : 0 < Rρ := by positivity
    dsimp [b']; linarith [min_le_left b (b + c)]
  have hb'c : b' - 1 < b + c := by
    have : 0 < Rρ := by positivity
    dsimp [b']; linarith [min_le_right b (b + c)]
  rw [mul_apply_of_lt ha hBρ hb'c φ, mul_apply_of_lt ha hb hb' ψ]
  have heval_L : ∀ L : ℂ →L[ℝ] ℝ,
      (B * ofTestFunction ρ).toDistribution (convTestPartCLM A.toDistribution ha b' L φ) =
        B.toDistribution (convTestPartCLM A.toDistribution ha b' L ψ) := fun L ↦ by
    rw [toDistribution_apply, mul_ofTestFunction, ofLocallyIntegrable_apply]
    let η := convTestPartCLM A.toDistribution ha b' L φ
    obtain ⟨ξ, hξ⟩ := test_conv_testFunction η ρ
    have h1 := Distribution.apply_eq_integral_smul_translatePairing B.toDistribution
      (reflectTestFunction ρ) (η.contDiff.continuous.integrable_of_hasCompactSupport
        η.hasCompactSupport) η.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) hξ
    have h2 : ∫ x, (η x : ℂ) * B.regularize ρ x = B.toDistribution ξ := by
      rw [h1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [regularize_apply, Complex.real_smul])
    rw [h2]
    refine map_eq_map_of_eventuallyEq B.toDistribution ?_
    have hU : Ioi (b - 1) ∈ 𝓝ˢ (dsupport B.toDistribution) :=
      IsOpen.mem_nhdsSet isOpen_Ioi |>.2 fun y hy ↦
        mem_Ioi.mpr (by linarith [mem_Ici.mp (hb hy)])
    filter_upwards [hU] with y hy
    have hy' : b - 1 < y := mem_Ioi.mp hy
    rw [hξ]
    simp only [convolution_lsmul, smul_eq_mul, convTestPartCLM_apply]
    have hcut_y : causalCutoffFun b' y = 1 := by
      apply causalCutoffFun_eq_one
      have : 0 < Rρ := by positivity
      dsimp [b']; linarith [min_le_left b (b + c)]
    rw [hcut_y, one_mul]
    have h_inner : ∫ t, η t * reflectTestFunction ρ (y - t) =
        ∫ t, L (A.toDistribution.translatePairing φ (-t)) * reflectTestFunction ρ (y - t) := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      by_cases hrt : reflectTestFunction ρ (y - t) = 0
      · simp [hrt]
      · have hmem : y - t ∈ tsupport (reflectTestFunction ρ : ℝ → ℝ) :=
          subset_tsupport _ hrt
        have hcoe : (reflectTestFunction ρ : ℝ → ℝ) = (ρ : ℝ → ℝ) ∘ Homeomorph.neg ℝ := by
          ext u; simp
        have hmem' : -(y - t) ∈ tsupport (ρ : ℝ → ℝ) := by
          have h0 : y - t ∈ tsupport ((ρ : ℝ → ℝ) ∘ Homeomorph.neg ℝ) := by
            simpa [hcoe] using hmem
          rwa [tsupport_comp_eq_preimage] at h0
        have hlo : c ≤ t - y := by simpa [neg_sub] using hc hmem'
        have hcut_t : causalCutoffFun b' t = 1 := by
          apply causalCutoffFun_eq_one
          have h1 : |c| < Rρ := lt_add_one _
          have h2 : c ≥ -|c| := neg_abs_le c
          dsimp [b']
          linarith [min_le_left b (b + c)]
        simp [η, convTestPartCLM_apply, hcut_t]
    rw [h_inner]
    let σ' : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.translateCLM (-y) (reflectTestFunction ρ)
    have hσ'_apply : ∀ u : ℝ, σ' u = reflectTestFunction ρ (y + u) := fun u ↦ by
      simp [σ', sub_neg_eq_add, add_comm]
    let ψy : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) ψ
    have hψy' : (ψy : ℝ → ℝ) = (σ' : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume] (φ : ℝ → ℝ) := by
      ext w
      dsimp only [ψy]
      rw [TauCeti.translateTestFunction_apply, sub_neg_eq_add, hψ]
      simp only [convolution_lsmul, smul_eq_mul]
      simp_rw [hσ'_apply]
      have heq1 : (fun u : ℝ ↦ reflectTestFunction ρ (y + u) * φ (w - u)) =
          fun u : ℝ ↦ (fun s ↦ φ s * reflectTestFunction ρ (w + y - s)) (w - u) :=
        funext fun u ↦ by simp [mul_comm, add_sub_assoc, add_comm]
      rw [heq1]
      exact (integral_sub_left_eq_self (μ := (volume : Measure ℝ))
        (fun s : ℝ ↦ φ s * reflectTestFunction ρ (w + y - s)) w).symm
    have hAψ' := Distribution.apply_eq_integral_smul_translatePairing A.toDistribution φ
      (σ'.contDiff.continuous.integrable_of_hasCompactSupport σ'.hasCompactSupport)
      σ'.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) hψy'
    have hA_eq' : A.toDistribution.translatePairing ψ (-y) =
        ∫ u, σ' u • A.toDistribution.translatePairing φ u := by
      rw [A.toDistribution.translatePairing_eq (φ := ψy) fun z ↦
        TauCeti.translateTestFunction_apply _ _ z, hAψ']
    rw [hA_eq']
    have hL_comm : L (∫ u, σ' u • A.toDistribution.translatePairing φ u) =
        ∫ u, L (σ' u • A.toDistribution.translatePairing φ u) := by
      have hint_σ : Integrable (fun u ↦ σ' u • A.toDistribution.translatePairing φ u) volume := by
        have hcont_tp : Continuous fun u : ℝ ↦ A.toDistribution.translatePairing φ u := by
          have hc1 : ContDiffOn ℝ ∞ (A.toDistribution.translatePairing φ) univ := by
            simpa using A.toDistribution.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φ
          exact (contDiffOn_univ.mp hc1).continuous
        exact (σ'.contDiff.continuous.smul hcont_tp).integrable_of_hasCompactSupport
          σ'.hasCompactSupport.smul_right
      exact (L.integral_comp_comm hint_σ).symm
    rw [hL_comm, ← integral_neg_eq_self (μ := (volume : Measure ℝ))
      (fun t ↦ L (σ' t • A.toDistribution.translatePairing φ t))]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [hσ'_apply (-t), map_smul, smul_eq_mul, mul_comm, ← sub_eq_add_neg]
  rw [heval_L Complex.reCLM, heval_L Complex.imCLM]

private theorem ofTestFunction_mul_comm (ρ η : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ofTestFunction ρ * ofTestFunction η = ofTestFunction η * ofTestFunction ρ := by
  have hρloc : LocallyIntegrable (fun x : ℝ ↦ (ρ x : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp ρ.contDiff.continuous).locallyIntegrable
  have hηloc : LocallyIntegrable (fun x : ℝ ↦ (η x : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp η.contDiff.continuous).locallyIntegrable
  obtain ⟨a, ha⟩ := ρ.hasCompactSupport.isCompact.bddBelow
  obtain ⟨b, hb⟩ := η.hasCompactSupport.isCompact.bddBelow
  have ha' : (fun x : ℝ ↦ (ρ x : ℂ)) =ᵐ[volume.restrict (Iio a)] 0 :=
    ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hx (ha hm)]
  have hb' : (fun x : ℝ ↦ (η x : ℂ)) =ᵐ[volume.restrict (Iio b)] 0 :=
    ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hx (hb hm)]
  have heqρ : ofTestFunction ρ = ofLocallyIntegrable (fun x ↦ (ρ x : ℂ)) hρloc ⟨a, ha'⟩ :=
    toDistribution_injective ((ofTestFunction_def ρ).trans (ofLocallyIntegrable_def _ _ _).symm)
  have heqη : ofTestFunction η = ofLocallyIntegrable (fun x ↦ (η x : ℂ)) hηloc ⟨b, hb'⟩ :=
    toDistribution_injective ((ofTestFunction_def η).trans (ofLocallyIntegrable_def _ _ _).symm)
  rw [heqρ, heqη, ← ofLocallyIntegrable_convolution hρloc hηloc ha' hb',
    ← ofLocallyIntegrable_convolution hηloc hρloc hb' ha']
  exact ofLocallyIntegrable_congr_ae
    (EventuallyEq.of_eq (MeasureTheory.convolution_mul_complex_comm _ _))

private theorem ofLocallyIntegrable_mul_comm {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
    (hb : ∃ b : ℝ, g =ᵐ[volume.restrict (Iio b)] 0) :
    ofLocallyIntegrable f hf ha * ofLocallyIntegrable g hg hb =
      ofLocallyIntegrable g hg hb * ofLocallyIntegrable f hf ha := by
  obtain ⟨a, ha₀⟩ := ha
  obtain ⟨b, hb₀⟩ := hb
  rw [← ofLocallyIntegrable_convolution hf hg ha₀ hb₀,
    ← ofLocallyIntegrable_convolution hg hf hb₀ ha₀]
  exact ofLocallyIntegrable_congr_ae
    (EventuallyEq.of_eq (MeasureTheory.convolution_mul_complex_comm _ _))

private theorem ofLocallyIntegrable_mul_assoc {f g h : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hh : LocallyIntegrable h volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
    (hb : ∃ b : ℝ, g =ᵐ[volume.restrict (Iio b)] 0)
    (hc : ∃ c : ℝ, h =ᵐ[volume.restrict (Iio c)] 0) :
    (ofLocallyIntegrable f hf ha * ofLocallyIntegrable g hg hb) *
        ofLocallyIntegrable h hh hc =
      ofLocallyIntegrable f hf ha *
        (ofLocallyIntegrable g hg hb * ofLocallyIntegrable h hh hc) := by
  obtain ⟨a, ha₀⟩ := ha
  obtain ⟨b, hb₀⟩ := hb
  obtain ⟨c, hc₀⟩ := hc
  have hfg_loc := locallyIntegrable_convolution_of_ae_eq_zero_Iio hf hg ha₀ hb₀
  have hfg_ae := ae_eq_zero_convolution_of_ae_eq_zero_Iio ha₀ hb₀
  have hgh_loc := locallyIntegrable_convolution_of_ae_eq_zero_Iio hg hh hb₀ hc₀
  have hgh_ae := ae_eq_zero_convolution_of_ae_eq_zero_Iio hb₀ hc₀
  rw [← ofLocallyIntegrable_convolution hf hg ha₀ hb₀,
    ← ofLocallyIntegrable_convolution hfg_loc hh hfg_ae hc₀,
    ← ofLocallyIntegrable_convolution hg hh hb₀ hc₀,
    ← ofLocallyIntegrable_convolution hf hgh_loc ha₀ hgh_ae]
  exact ofLocallyIntegrable_congr_ae
    (MeasureTheory.leftSupported_convolution_mul_complex_assoc_ae hf hg hh ha₀ hb₀ hc₀)

private theorem mul_comm' (T S : LeftSupported) : T * S = S * T := by
  have hstep1 : ∀ n : ℕ, (T * S) * ofTestFunction (causalMollifier n) =
      (S * T) * ofTestFunction (causalMollifier n) := fun n ↦ by
    ext φ
    refine tendsto_nhds_unique
      (tendsto_regularize_apply ((T * S) * ofTestFunction (causalMollifier n)) φ) ?_
    have heq : ∀ m : ℕ,
        (((T * S) * ofTestFunction (causalMollifier n)) * ofTestFunction (causalMollifier m)) φ =
          (((S * T) * ofTestFunction (causalMollifier n)) *
            ofTestFunction (causalMollifier m)) φ :=
      fun m ↦ by
        let Tm := T * ofTestFunction (causalMollifier m)
        let Sn := S * ofTestFunction (causalMollifier n)
        have hL : ((T * S) * ofTestFunction (causalMollifier n)) *
            ofTestFunction (causalMollifier m) = Tm * Sn := by
          rw [← mul_ofTestFunction_right_assoc T S (causalMollifier n),
            ← mul_ofTestFunction_left_assoc T Sn (causalMollifier m)]
        have hR : ((S * T) * ofTestFunction (causalMollifier n)) *
            ofTestFunction (causalMollifier m) = Sn * Tm := by
          calc ((S * T) * ofTestFunction (causalMollifier n)) * ofTestFunction (causalMollifier m)
              = (S * T) *
                  (ofTestFunction (causalMollifier n) * ofTestFunction (causalMollifier m)) :=
                (mul_ofTestFunction_right_assoc (S * T) _ _).symm
            _ = (S * T) *
                  (ofTestFunction (causalMollifier m) * ofTestFunction (causalMollifier n)) := by
                rw [ofTestFunction_mul_comm]
            _ = ((S * T) * ofTestFunction (causalMollifier m)) *
                  ofTestFunction (causalMollifier n) :=
                mul_ofTestFunction_right_assoc (S * T) _ _
            _ = (S * Tm) * ofTestFunction (causalMollifier n) := by
                rw [← mul_ofTestFunction_right_assoc S T (causalMollifier m)]
            _ = Sn * Tm := (mul_ofTestFunction_left_assoc S Tm (causalMollifier n)).symm
        rw [hL, hR]
        have hcomm_reg : Tm * Sn = Sn * Tm := by
          rw [show Tm = T * ofTestFunction (causalMollifier m) from rfl,
            show Sn = S * ofTestFunction (causalMollifier n) from rfl,
            mul_ofTestFunction, mul_ofTestFunction]
          exact ofLocallyIntegrable_mul_comm _ _ _ _
        exact congrArg (fun X : LeftSupported ↦ X φ) hcomm_reg
    simp_rw [heq]
    exact tendsto_regularize_apply ((S * T) * ofTestFunction (causalMollifier n)) φ
  ext φ
  exact tendsto_nhds_unique
    ((tendsto_regularize_apply (T * S) φ).congr fun n ↦ congrArg (fun X : LeftSupported ↦ X φ)
      (hstep1 n))
    (tendsto_regularize_apply (S * T) φ)

private theorem mul_assoc' (T S U : LeftSupported) : (T * S) * U = T * (S * U) := by
  have hstep3 : ∀ n k m : ℕ,
      (((T * S) * U) * ofTestFunction (causalMollifier n)) *
          ofTestFunction (causalMollifier k) * ofTestFunction (causalMollifier m) =
        ((T * (S * U)) * ofTestFunction (causalMollifier n)) *
          ofTestFunction (causalMollifier k) * ofTestFunction (causalMollifier m) :=
    fun n k m ↦ by
      let Tm := T * ofTestFunction (causalMollifier m)
      let Sk := S * ofTestFunction (causalMollifier k)
      let Un := U * ofTestFunction (causalMollifier n)
      have hL :
          (((T * S) * U) * ofTestFunction (causalMollifier n)) *
              ofTestFunction (causalMollifier k) * ofTestFunction (causalMollifier m) =
            (Tm * Sk) * Un := by
        calc (((T * S) * U) * ofTestFunction (causalMollifier n)) *
              ofTestFunction (causalMollifier k) * ofTestFunction (causalMollifier m)
            = ((T * S) * Un) * ofTestFunction (causalMollifier k) *
                ofTestFunction (causalMollifier m) := by
              rw [← mul_ofTestFunction_right_assoc (T * S) U (causalMollifier n)]
          _ = (Un * (T * S)) * ofTestFunction (causalMollifier k) *
                ofTestFunction (causalMollifier m) := by rw [mul_comm' (T * S) Un]
          _ = (Un * ((T * S) * ofTestFunction (causalMollifier k))) *
                ofTestFunction (causalMollifier m) := by
              rw [← mul_ofTestFunction_right_assoc Un (T * S) (causalMollifier k)]
          _ = (Un * (T * Sk)) * ofTestFunction (causalMollifier m) := by
              rw [← mul_ofTestFunction_right_assoc T S (causalMollifier k)]
          _ = Un * ((T * Sk) * ofTestFunction (causalMollifier m)) := by
              rw [← mul_ofTestFunction_right_assoc Un (T * Sk) (causalMollifier m)]
          _ = Un * (Tm * Sk) := by
              rw [← mul_ofTestFunction_left_assoc T Sk (causalMollifier m)]
          _ = (Tm * Sk) * Un := mul_comm' Un (Tm * Sk)
      have hR :
          ((T * (S * U)) * ofTestFunction (causalMollifier n)) *
              ofTestFunction (causalMollifier k) * ofTestFunction (causalMollifier m) =
            Tm * (Sk * Un) := by
        calc ((T * (S * U)) * ofTestFunction (causalMollifier n)) *
              ofTestFunction (causalMollifier k) * ofTestFunction (causalMollifier m)
            = (T * (S * Un)) * ofTestFunction (causalMollifier k) *
                ofTestFunction (causalMollifier m) := by
              rw [← mul_ofTestFunction_right_assoc T (S * U) (causalMollifier n),
                ← mul_ofTestFunction_right_assoc S U (causalMollifier n)]
          _ = (T * (Un * S)) * ofTestFunction (causalMollifier k) *
                ofTestFunction (causalMollifier m) := by rw [mul_comm' S Un]
          _ = (T * ((Un * S) * ofTestFunction (causalMollifier k))) *
                ofTestFunction (causalMollifier m) := by
              rw [← mul_ofTestFunction_right_assoc T (Un * S) (causalMollifier k)]
          _ = (T * (Un * Sk)) * ofTestFunction (causalMollifier m) := by
              rw [← mul_ofTestFunction_right_assoc Un S (causalMollifier k)]
          _ = ((Un * Sk) * T) * ofTestFunction (causalMollifier m) := by
              rw [mul_comm' T (Un * Sk)]
          _ = (Un * Sk) * Tm := by
              rw [← mul_ofTestFunction_right_assoc (Un * Sk) T (causalMollifier m)]
          _ = Tm * (Sk * Un) := by rw [mul_comm' (Un * Sk) Tm, mul_comm' Un Sk]
      rw [hL, hR]
      rw [show Tm = T * ofTestFunction (causalMollifier m) from rfl,
        show Sk = S * ofTestFunction (causalMollifier k) from rfl,
        show Un = U * ofTestFunction (causalMollifier n) from rfl,
        mul_ofTestFunction, mul_ofTestFunction, mul_ofTestFunction]
      exact ofLocallyIntegrable_mul_assoc _ _ _ _ _ _
  have hstep2 : ∀ n k : ℕ,
      ((T * S) * U) * ofTestFunction (causalMollifier n) * ofTestFunction (causalMollifier k) =
        (T * (S * U)) * ofTestFunction (causalMollifier n) * ofTestFunction (causalMollifier k) :=
    fun n k ↦ by
      ext φ
      exact tendsto_nhds_unique
        ((tendsto_regularize_apply (((T * S) * U) * ofTestFunction (causalMollifier n) *
          ofTestFunction (causalMollifier k)) φ).congr fun m ↦
            congrArg (fun X : LeftSupported ↦ X φ) (hstep3 n k m))
        (tendsto_regularize_apply ((T * (S * U)) * ofTestFunction (causalMollifier n) *
          ofTestFunction (causalMollifier k)) φ)
  have hstep1 : ∀ n : ℕ,
      ((T * S) * U) * ofTestFunction (causalMollifier n) =
        (T * (S * U)) * ofTestFunction (causalMollifier n) :=
    fun n ↦ by
      ext φ
      exact tendsto_nhds_unique
        ((tendsto_regularize_apply (((T * S) * U) * ofTestFunction (causalMollifier n)) φ).congr
          fun k ↦ congrArg (fun X : LeftSupported ↦ X φ) (hstep2 n k))
        (tendsto_regularize_apply ((T * (S * U)) * ofTestFunction (causalMollifier n)) φ)
  ext φ
  exact tendsto_nhds_unique
    ((tendsto_regularize_apply ((T * S) * U) φ).congr fun n ↦
      congrArg (fun X : LeftSupported ↦ X φ) (hstep1 n))
    (tendsto_regularize_apply (T * (S * U)) φ)

/-- Left causal convolution with `delta c` acts as the translation operator `shift c`. -/
@[simp, grind =]
theorem delta_mul (c : ℝ) (T : LeftSupported) : delta c * T = shift c T := by
  obtain ⟨b, hb⟩ := T.exists_dsupport_subset_Ici
  have hc : dsupport (delta c).toDistribution ⊆ Ici c := by
    rw [dsupport_delta]
    exact singleton_subset_iff.mpr self_mem_Ici
  ext φ
  rw [mul_apply_of_subset hc hb φ, shift_apply_eq_translateCLM]
  have htp : ∀ y : ℝ,
      (delta c).toDistribution.translatePairing φ (-y) = (φ (y + c) : ℂ) := fun y ↦ by
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) φ
    rw [Distribution.translatePairing_eq _ (φ := ψ) fun z ↦
      TauCeti.translateTestFunction_apply _ _ z, toDistribution_apply, delta_apply]
    simp [ψ, TauCeti.translateTestFunction_apply, sub_neg_eq_add, add_comm]
  have him : convTestPartCLM (delta c).toDistribution hc b Complex.imCLM φ = 0 := by
    ext y
    simp [convTestPartCLM_apply, htp y]
  have hre : T.toDistribution (convTestPartCLM (delta c).toDistribution hc b Complex.reCLM φ) =
      T.toDistribution (TestFunction.translateCLM (-c) φ) := by
    refine map_eq_map_of_eventuallyEq T.toDistribution ?_
    have hU : Ioi (b - 1) ∈ 𝓝ˢ (dsupport T.toDistribution) :=
      IsOpen.mem_nhdsSet isOpen_Ioi |>.2 fun y hy ↦
        mem_Ioi.mpr (by linarith [mem_Ici.mp (hb hy)])
    filter_upwards [hU] with y hy
    have hy1 : b - 1 ≤ y := (mem_Ioi.mp hy).le
    simp [convTestPartCLM_apply, htp y, causalCutoffFun_eq_one hy1, sub_neg_eq_add]
  rw [him, map_zero, mul_zero, add_zero, hre, toDistribution_apply]

private theorem one_mul' (T : LeftSupported) : (1 : LeftSupported) * T = T := by
  rw [one_def, delta_mul, shift_zero]

private theorem zero_mul' (T : LeftSupported) : (0 : LeftSupported) * T = 0 := by
  obtain ⟨b, hb⟩ := T.exists_dsupport_subset_Ici
  have h0 : dsupport (0 : LeftSupported).toDistribution ⊆ Ici 0 := by
    rw [toDistribution_zero, (dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl]
    exact empty_subset _
  ext φ
  rw [mul_apply_of_subset h0 hb φ]
  have hclm : ∀ L : ℂ →L[ℝ] ℝ,
      convTestPartCLM (0 : LeftSupported).toDistribution h0 b L φ = 0 := fun L ↦ by
    ext y
    rw [convTestPartCLM_apply]
    simp [toDistribution_zero]
  rw [hclm Complex.reCLM, hclm Complex.imCLM, map_zero, mul_zero, add_zero, zero_apply]

private theorem add_mul' (T₁ T₂ S : LeftSupported) :
    (T₁ + T₂) * S = T₁ * S + T₂ * S := by
  obtain ⟨a₁, ha₁⟩ := T₁.exists_dsupport_subset_Ici
  obtain ⟨a₂, ha₂⟩ := T₂.exists_dsupport_subset_Ici
  obtain ⟨b, hb⟩ := S.exists_dsupport_subset_Ici
  let a := min a₁ a₂
  have ha₁' : dsupport T₁.toDistribution ⊆ Ici a :=
    ha₁.trans (Ici_subset_Ici.mpr (min_le_left _ _))
  have ha₂' : dsupport T₂.toDistribution ⊆ Ici a :=
    ha₂.trans (Ici_subset_Ici.mpr (min_le_right _ _))
  have ha₁₂ : dsupport (T₁ + T₂).toDistribution ⊆ Ici a :=
    (dsupport_add_subset ⇑T₁.toDistribution ⇑T₂.toDistribution).trans (union_subset ha₁' ha₂')
  ext φ
  rw [add_apply, mul_apply_of_subset ha₁₂ hb φ, mul_apply_of_subset ha₁' hb φ,
    mul_apply_of_subset ha₂' hb φ]
  have hadd : ∀ L : ℂ →L[ℝ] ℝ,
      convTestPartCLM (T₁ + T₂).toDistribution ha₁₂ b L φ =
        convTestPartCLM T₁.toDistribution ha₁' b L φ +
          convTestPartCLM T₂.toDistribution ha₂' b L φ := fun L ↦ by
    ext y
    simp only [convTestPartCLM_apply, FunLike.coe_add, Pi.add_apply]
    have htp : (T₁ + T₂).toDistribution.translatePairing φ (-y) =
        T₁.toDistribution.translatePairing φ (-y) + T₂.toDistribution.translatePairing φ (-y) :=
      congrFun (Distribution.translatePairing_add T₁.toDistribution T₂.toDistribution φ) (-y)
    rw [htp, map_add, mul_add]
  rw [hadd Complex.reCLM, hadd Complex.imCLM, map_add, map_add]
  ring

private theorem smul_mul_ofLocallyIntegrable (c : ℂ) (T : LeftSupported) {g : ℝ → ℂ}
    (hg : LocallyIntegrable g volume) (hb : ∃ b : ℝ, g =ᵐ[volume.restrict (Iio b)] 0) :
    (c • T) * ofLocallyIntegrable g hg hb = c • (T * ofLocallyIntegrable g hg hb) := by
  ext φ
  rw [mul_ofLocallyIntegrable_right_apply, smul_apply, mul_ofLocallyIntegrable_right_apply,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [toDistribution_smul, Distribution.translatePairing_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

private theorem smul_mul_ofTestFunction (c : ℂ) (T : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (c • T) * ofTestFunction ρ = c • (T * ofTestFunction ρ) := by
  ext φ
  rw [mul_ofTestFunction_right_apply, smul_apply, mul_ofTestFunction_right_apply,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [toDistribution_smul, Distribution.translatePairing_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

private theorem smul_mul' (c : ℂ) (T S : LeftSupported) :
    (c • T) * S = c • (T * S) := by
  have hstep : ∀ n : ℕ,
      ((c • T) * S) * ofTestFunction (causalMollifier n) =
        (c • (T * S)) * ofTestFunction (causalMollifier n) := fun n ↦ by
    rw [mul_assoc', smul_mul_ofTestFunction c (T * S), mul_assoc']
    rw [mul_ofTestFunction S (causalMollifier n)]
    exact smul_mul_ofLocallyIntegrable c T _ _
  ext φ
  exact tendsto_nhds_unique
    ((tendsto_regularize_apply ((c • T) * S) φ).congr fun n ↦
      congrArg (fun X : LeftSupported ↦ X φ) (hstep n))
    (tendsto_regularize_apply (c • (T * S)) φ)

/-- Commutative ring structure on `LeftSupported` under causal convolution and `delta 0`. -/
instance instCommRing : CommRing LeftSupported where
  __ := instAddCommGroup
  mul := (· * ·)
  one := 1
  mul_assoc := by exact mul_assoc'
  one_mul := by exact one_mul'
  mul_one T := by rw [mul_comm', one_mul']
  zero_mul := by exact zero_mul'
  mul_zero T := by rw [mul_comm', zero_mul']
  left_distrib T S₁ S₂ := by rw [mul_comm' T, add_mul', mul_comm' S₁, mul_comm' S₂]
  right_distrib := by exact add_mul'
  mul_comm := by exact mul_comm'

/-- `ℂ`-algebra structure on `LeftSupported`, embedding scalars via `c ↦ c • 1 = c • delta 0`. -/
instance instAlgebra : Algebra ℂ LeftSupported :=
  Algebra.ofModule (by exact smul_mul') fun c T S ↦ by rw [mul_comm T, smul_mul', mul_comm]

@[simp, grind =]
theorem algebraMap_apply (c : ℂ) : algebraMap ℂ LeftSupported c = c • 1 := by rfl

/-! ### Dirac convolution, shift equivariance, and units -/

/-- Right causal convolution with `delta c` acts as the translation operator `shift c`. -/
@[simp, grind =]
theorem mul_delta (T : LeftSupported) (c : ℝ) : T * delta c = shift c T := by
  rw [mul_comm, delta_mul]

/-- Causal convolution of two Dirac masses adds their basepoints:
`delta a * delta b = delta (a + b)`. -/
@[grind =]
theorem delta_mul_delta (a b : ℝ) : delta a * delta b = delta (a + b) := by
  rw [delta_mul, shift_delta, add_comm]

/-- Translation commutes with causal convolution in the first factor:
`shift τ (T * S) = shift τ T * S`. -/
theorem shift_mul (τ : ℝ) (T S : LeftSupported) : shift τ (T * S) = shift τ T * S := by
  rw [← delta_mul, ← delta_mul, mul_assoc]

/-- Translation commutes with causal convolution in the second factor:
`shift τ (T * S) = T * shift τ S`. -/
theorem mul_shift (τ : ℝ) (T S : LeftSupported) : shift τ (T * S) = T * shift τ S := by
  rw [← delta_mul, ← delta_mul, mul_left_comm]

/-- Bundled unit `(delta c, delta (-c))` in `LeftSupportedˣ`. -/
def deltaUnit (c : ℝ) : LeftSupportedˣ where
  val := delta c
  inv := delta (-c)
  val_inv := by rw [delta_mul_delta, add_neg_cancel, ← one_def]
  inv_val := by rw [delta_mul_delta, neg_add_cancel, ← one_def]

@[simp, grind =]
theorem val_deltaUnit (c : ℝ) : ((deltaUnit c : LeftSupportedˣ) : LeftSupported) = delta c := by
  rfl

@[simp, grind =]
theorem val_inv_deltaUnit (c : ℝ) :
    (((deltaUnit c)⁻¹ : LeftSupportedˣ) : LeftSupported) = delta (-c) := by rfl

/-- Every Dirac point mass `delta c` is a unit in `LeftSupported` (with inverse `delta (-c)`). -/
@[simp]
theorem isUnit_delta (c : ℝ) : IsUnit (delta c) :=
  ⟨deltaUnit c, val_deltaUnit c⟩

/-- Pairing of `ofLocallyIntegrable f hf ha * T` with `φ` as the Bochner integral
`∫ y, T.toDistribution.translatePairing φ (-y) * f y`. -/
theorem ofLocallyIntegrable_mul_left_apply {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (T : LeftSupported)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (ofLocallyIntegrable f hf ha * T) φ =
      ∫ y, T.toDistribution.translatePairing φ (-y) * f y := by
  rw [mul_comm, mul_ofLocallyIntegrable_right_apply]

/-! ### Schwartz's Integral Domain Theorem -/

/-- **Schwartz's Integral Domain Theorem**: if `T, S : LeftSupported` satisfy `T * S = 0`, then
`T = 0` or `S = 0`. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {T S : LeftSupported} (h : T * S = 0) :
    T = 0 ∨ S = 0 := by
  by_cases hT : T = 0
  · exact Or.inl hT
  right
  have hT_ex : ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ), T φ ≠ 0 := by
    by_contra! hall
    exact hT (ext fun φ ↦ by simpa using hall φ)
  obtain ⟨φ, hTφ⟩ := hT_ex
  let ρ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := reflectTestFunction φ
  have hT_reg_ne : ¬ (T.regularize ρ₁ =ᵐ[volume] 0) := fun hae ↦ by
    have hzero : T.regularize ρ₁ = 0 :=
      ((T.contDiff_regularize ρ₁).continuous.ae_eq_iff_eq volume continuous_zero).mp hae
    have h0 : T.regularize ρ₁ 0 = 0 := congrFun hzero 0
    rw [show ρ₁ = reflectTestFunction φ from rfl, regularize_reflectTestFunction_zero] at h0
    exact hTφ h0
  ext ψ
  rw [zero_apply]
  let ρ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := reflectTestFunction ψ
  have hprod0 : (T * ofTestFunction ρ₁) * (S * ofTestFunction ρ₂) = 0 := by
    calc (T * ofTestFunction ρ₁) * (S * ofTestFunction ρ₂)
        = (T * S) * (ofTestFunction ρ₁ * ofTestFunction ρ₂) := by ring
      _ = 0 * (ofTestFunction ρ₁ * ofTestFunction ρ₂) := by rw [h]
      _ = 0 := zero_mul _
  obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
  obtain ⟨b, hb⟩ := S.exists_dsupport_subset_Ici
  obtain ⟨c₁, hc₁⟩ := ρ₁.hasCompactSupport.isCompact.bddBelow
  obtain ⟨c₂, hc₂⟩ := ρ₂.hasCompactSupport.isCompact.bddBelow
  have hloc₁ : LocallyIntegrable (T.regularize ρ₁) volume :=
    (T.contDiff_regularize ρ₁).continuous.locallyIntegrable
  have hloc₂ : LocallyIntegrable (S.regularize ρ₂) volume :=
    (S.contDiff_regularize ρ₂).continuous.locallyIntegrable
  have ha₁ : T.regularize ρ₁ =ᵐ[volume.restrict (Iio (a + c₁))] 0 :=
    ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦
      T.regularize_eq_zero_of_lt ha (fun _ hz ↦ mem_Ici.mpr (hc₁ hz)) hx
  have hb₂ : S.regularize ρ₂ =ᵐ[volume.restrict (Iio (b + c₂))] 0 :=
    ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦
      S.regularize_eq_zero_of_lt hb (fun _ hz ↦ mem_Ici.mpr (hc₂ hz)) hx
  have heq₁ : T * ofTestFunction ρ₁ =
      ofLocallyIntegrable (T.regularize ρ₁) hloc₁ ⟨a + c₁, ha₁⟩ := by
    rw [mul_ofTestFunction]
  have heq₂ : S * ofTestFunction ρ₂ =
      ofLocallyIntegrable (S.regularize ρ₂) hloc₂ ⟨b + c₂, hb₂⟩ := by
    rw [mul_ofTestFunction]
  rw [heq₁, heq₂, ← ofLocallyIntegrable_convolution hloc₁ hloc₂ ha₁ hb₂,
    ofLocallyIntegrable_eq_zero_iff] at hprod0
  have hor := MeasureTheory.ae_eq_zero_or_ae_eq_zero_of_leftSupported_convolution_complex_ae_eq_zero
    hloc₁ hloc₂ ha₁ hb₂ hprod0
  have hS_ae : S.regularize ρ₂ =ᵐ[volume] 0 := hor.resolve_left hT_reg_ne
  have hS_zero : S.regularize ρ₂ = 0 :=
    ((S.contDiff_regularize ρ₂).continuous.ae_eq_iff_eq volume continuous_zero).mp hS_ae
  have hS0 : S.regularize ρ₂ 0 = 0 := congrFun hS_zero 0
  rwa [show ρ₂ = reflectTestFunction ψ from rfl, regularize_reflectTestFunction_zero] at hS0

/-- `LeftSupported` has no zero divisors under causal convolution. -/
instance instNoZeroDivisors : NoZeroDivisors LeftSupported :=
  ⟨fun h ↦ eq_zero_or_eq_zero_of_mul_eq_zero h⟩

/-- `LeftSupported` ($\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$) is an integral domain under causal
convolution. -/
instance instIsDomain : IsDomain LeftSupported :=
  NoZeroDivisors.to_isDomain LeftSupported

end Distribution.LeftSupported

namespace Distribution

/-! ### Sharpness of left-bounded support for whole-line convolution -/

/-- For every real test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the whole-line convolution of the
constant function `1 : ℝ → ℂ` with `x ↦ (deriv φ x : ℂ)` vanishes identically on `ℝ`. -/
theorem const_one_convolution_deriv_testFunction_eq_zero (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ((fun _ : ℝ ↦ (1 : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun x : ℝ ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) x))) = 0 := by
  ext x
  rw [Pi.zero_apply, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  have hsub := integral_sub_left_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) u)) x
  rw [hsub]
  have hcd : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) :=
    (contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using φ.contDiff) |>.2.2
  have hint_d : Integrable (deriv (φ : ℝ → ℝ)) volume :=
    hcd.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport.deriv
  change ∫ u : ℝ, Complex.ofRealCLM (deriv (φ : ℝ → ℝ) u) = 0
  rw [Complex.ofRealCLM.integral_comp_comm hint_d, Complex.ofRealCLM_apply, Complex.ofReal_eq_zero]
  obtain ⟨a₀, ha₀⟩ := φ.hasCompactSupport.isCompact.bddBelow
  obtain ⟨b₀, hb₀⟩ := φ.hasCompactSupport.isCompact.bddAbove
  let a := a₀ - 1
  let b := max a (b₀ + 1)
  have hab : a ≤ b := le_max_left _ _
  have hcompl : ∀ u ∉ Ioc a b, deriv (φ : ℝ → ℝ) u = 0 := fun u hu ↦ by
    have hu_not : u ∉ tsupport (deriv (φ : ℝ → ℝ)) := fun hm ↦ by
      have hm' := tsupport_deriv_subset hm
      have hub : u ≤ b := (by linarith [hb₀ hm'] : u ≤ b₀ + 1).trans (le_max_right _ _)
      exact hu ⟨by linarith [ha₀ hm'], hub⟩
    exact image_eq_zero_of_notMem_tsupport hu_not
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_deriv_eq_sub
      (fun u _ ↦ φ.contDiff.differentiable (by simp) u)
      (hcd.continuous.intervalIntegrable a b)]
  have hφa : φ a = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [ha₀ hm]
  have hφb : φ b = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [hb₀ hm, le_max_right a (b₀ + 1)]
  simp [hφa, hφb]

/-- If `φ : 𝓓((⊤ : Opens ℝ), ℝ)` is nonzero, then `x ↦ (deriv φ x : ℂ)` does not vanish almost
everywhere with respect to Lebesgue measure. -/
theorem not_ae_eq_zero_deriv_of_ne_zero {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : φ ≠ 0) :
    ¬ ((fun x : ℝ ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) x)) =ᵐ[volume] 0) := by
  intro hae
  have hcd : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) :=
    (contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using φ.contDiff) |>.2.2
  have hcont : Continuous (fun x : ℝ ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) x)) :=
    Complex.continuous_ofReal.comp hcd.continuous
  have hzero : (fun x : ℝ ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) x)) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_zero).mp hae
  have hderiv0 : ∀ t : ℝ, deriv (φ : ℝ → ℝ) t = 0 := fun t ↦
    Complex.ofReal_eq_zero.mp (congrFun hzero t)
  obtain ⟨a₀, ha₀⟩ := φ.hasCompactSupport.isCompact.bddBelow
  let a := a₀ - 1
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [ha₀ hm]
  apply hφ
  ext x
  have hint := intervalIntegral.integral_deriv_eq_sub (f := (φ : ℝ → ℝ)) (a := a) (b := x)
    (fun t _ ↦ φ.contDiff.differentiable (by simp) t)
    (hcd.continuous.intervalIntegrable a x)
  simp [hderiv0, hφa] at hint
  exact hint.symm

/-- Sharpness witness for left-bounded support: there exist locally integrable functions
`f, g : ℝ → ℂ` on `ℝ`, neither almost-everywhere zero, whose whole-line convolution
`f ⋆[mul ℂ ℂ, volume] g` vanishes everywhere on `ℝ`. -/
theorem exists_wholeLine_convolution_zero_divisors :
    ∃ f g : ℝ → ℂ, LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
      ¬ (f =ᵐ[volume] 0) ∧ ¬ (g =ᵐ[volume] 0) ∧
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) = 0 := by
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := LeftSupported.causalMollifier 0
  have hφ : φ ≠ 0 := by
    intro h0
    have hint := LeftSupported.causalMollifier_integral 0
    change ∫ y, φ y = 1 at hint
    rw [h0] at hint
    simp at hint
  let f : ℝ → ℂ := fun _ ↦ 1
  let g : ℝ → ℂ := fun x ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) x)
  have hcd : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) :=
    (contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using φ.contDiff) |>.2.2
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun hae ↦ by
    have hz : f = 0 := (continuous_const.ae_eq_iff_eq volume continuous_zero).mp hae
    exact one_ne_zero (congrFun hz 0)
  exact ⟨f, g, continuous_const.locallyIntegrable,
    (Complex.continuous_ofReal.comp hcd.continuous).locallyIntegrable,
    hf_ne, not_ae_eq_zero_deriv_of_ne_zero hφ,
    const_one_convolution_deriv_testFunction_eq_zero φ⟩

end Distribution

end
