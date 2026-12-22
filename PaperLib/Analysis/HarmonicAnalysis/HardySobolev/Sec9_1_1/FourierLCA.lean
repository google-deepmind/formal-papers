module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Pontryagin.DualEval
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Fourier Analysis, Plancherel Measure, Riemann–Lebesgue, and Inversion on LCA Groups

This file develops the harmonic-analytic bridge between a Hausdorff locally compact abelian group
`G` equipped with a Haar measure `μG` and its Pontryagin dual `PontryaginDual G` equipped with a
Plancherel dual measure `μDual`:

* `MeasureTheory.lcaInvFourierTransform`: the inverse Fourier transform
  `φ ↦ (x ↦ ∫ χ, φ χ * (χ x : ℂ) ∂μDual)` for `φ : PontryaginDual G → ℂ`.
* `MeasureTheory.IsPlancherelMeasure`: predicate asserting that `(μG, μDual)` admits a unitary
  Fourier–Plancherel isomorphism `Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μDual` extending
  `PontryaginDual.l1FourierTransform μG` on compactly supported continuous functions `C_c(G, ℂ)`.
* `MeasureTheory.IsPlancherelMeasure.fourierEquiv`: the unique unitary Plancherel isomorphism
  associated to `IsPlancherelMeasure μG μDual`.
* `MeasureTheory.IsPlancherelMeasure.invFourierC0CLM`: the Riemann–Lebesgue contraction
  `Lp ℂ 1 μDual →L[ℂ] C₀(G, ℂ)` sending `φ ∈ L^1(Ĝ, μDual)` to its inverse Fourier transform
  `x ↦ ∫ χ, φ χ * (χ x : ℂ) ∂μDual`.
* `MeasureTheory.IsPlancherelMeasure.invFourierC0_ae_eq_of_mem_l2`: Fourier inversion for
  `u ∈ L^2(G, μG)` whose Plancherel transform belongs to `L^1(Ĝ, μDual)`.
* `MeasureTheory.IsPlancherelMeasure.existsUnique_c0_rep_of_integrable_fourier`: every
  `u ∈ L^2(G, μG)` with `L^1` Plancherel transform has a unique continuous representative in
  `C₀(G, ℂ)`, given explicitly by the inverse Fourier transform.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace CompactlySupported ZeroAtInfty

namespace MeasureTheory

section InvFourierBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The inverse Fourier transform on `PontryaginDual G` with respect to a dual measure `μDual`:
`lcaInvFourierTransform μDual φ x = ∫ χ, φ χ * (χ x : ℂ) ∂μDual`. -/
@[expose]
def lcaInvFourierTransform [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (φ : PontryaginDual G → ℂ) (x : G) : ℂ :=
  ∫ χ, φ χ * (χ x : ℂ) ∂μDual

theorem lcaInvFourierTransform_def [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (φ : PontryaginDual G → ℂ) (x : G) :
    lcaInvFourierTransform μDual φ x = ∫ χ, φ χ * (χ x : ℂ) ∂μDual :=
  rfl

variable [MeasurableSpace (PontryaginDual G)] [OpensMeasurableSpace (PontryaginDual G)]
  (μDual : Measure (PontryaginDual G))

theorem integrable_mul_char {φ : PontryaginDual G → ℂ} (hφ : Integrable φ μDual) (x : G) :
    Integrable (fun χ : PontryaginDual G ↦ φ χ * (χ x : ℂ)) μDual := by
  refine hφ.norm.mono'
    (hφ.aestronglyMeasurable.mul
      (TauCeti.PontryaginDual.continuous_coe_eval_const x).aestronglyMeasurable)
    (.of_forall fun χ ↦ ?_)
  rw [norm_mul, Circle.norm_coe, mul_one]

omit [OpensMeasurableSpace (PontryaginDual G)] in
theorem norm_lcaInvFourierTransform_le {φ : PontryaginDual G → ℂ} (x : G) :
    ‖lcaInvFourierTransform μDual φ x‖ ≤ ∫ χ, ‖φ χ‖ ∂μDual := by
  calc ‖∫ χ, φ χ * (χ x : ℂ) ∂μDual‖
      ≤ ∫ χ, ‖φ χ * (χ x : ℂ)‖ ∂μDual := norm_integral_le_integral_norm _
    _ = ∫ χ, ‖φ χ‖ ∂μDual := by
        refine integral_congr_ae (.of_forall fun χ ↦ ?_)
        dsimp only
        rw [norm_mul, Circle.norm_coe, mul_one]

omit [OpensMeasurableSpace (PontryaginDual G)] in
theorem lcaInvFourierTransform_congr_ae {φ₁ φ₂ : PontryaginDual G → ℂ}
    (h : φ₁ =ᵐ[μDual] φ₂) (x : G) :
    lcaInvFourierTransform μDual φ₁ x = lcaInvFourierTransform μDual φ₂ x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with χ hχ
  rw [hχ]

theorem lcaInvFourierTransform_add {φ₁ φ₂ : PontryaginDual G → ℂ}
    (h₁ : Integrable φ₁ μDual) (h₂ : Integrable φ₂ μDual) (x : G) :
    lcaInvFourierTransform μDual (fun χ ↦ φ₁ χ + φ₂ χ) x =
      lcaInvFourierTransform μDual φ₁ x + lcaInvFourierTransform μDual φ₂ x := by
  simp only [lcaInvFourierTransform, add_mul]
  exact integral_add (integrable_mul_char μDual h₁ x) (integrable_mul_char μDual h₂ x)

theorem lcaInvFourierTransform_sub {φ₁ φ₂ : PontryaginDual G → ℂ}
    (h₁ : Integrable φ₁ μDual) (h₂ : Integrable φ₂ μDual) (x : G) :
    lcaInvFourierTransform μDual (fun χ ↦ φ₁ χ - φ₂ χ) x =
      lcaInvFourierTransform μDual φ₁ x - lcaInvFourierTransform μDual φ₂ x := by
  simp only [lcaInvFourierTransform, sub_mul]
  exact integral_sub (integrable_mul_char μDual h₁ x) (integrable_mul_char μDual h₂ x)

omit [OpensMeasurableSpace (PontryaginDual G)] in
theorem lcaInvFourierTransform_smul (c : ℂ) (φ : PontryaginDual G → ℂ) (x : G) :
    lcaInvFourierTransform μDual (fun χ ↦ c * φ χ) x = c * lcaInvFourierTransform μDual φ x := by
  simp only [lcaInvFourierTransform, mul_assoc]
  exact integral_const_mul c _

/-- Continuity of the inverse Fourier transform of a compactly supported continuous function
`φ : PontryaginDual G → ℂ`. -/
theorem continuous_lcaInvFourierTransform_of_hasCompactSupport
    [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μDual]
    {φ : PontryaginDual G → ℂ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Continuous (lcaInvFourierTransform μDual φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set K : Set (PontryaginDual G) := tsupport φ
  have hK_comp : IsCompact K := hsupp
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
  set C : ℝ := (max M 0) * μDual.real K + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (max M 0) * μDual.real K := mul_nonneg (le_max_right M 0) measureReal_nonneg
    linarith
  set δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hnear := TauCeti.PontryaginDual.eventually_forall_norm_coe_eval_sub_le x₀ hK_comp hδ_pos
  have hφ_int : Integrable φ μDual := hcont.integrable_of_hasCompactSupport hsupp
  have hdist : ∀ᶠ x in 𝓝 x₀,
      dist (lcaInvFourierTransform μDual φ x) (lcaInvFourierTransform μDual φ x₀) < ε := by
    filter_upwards [hnear] with x hx
    rw [dist_eq_norm, lcaInvFourierTransform, lcaInvFourierTransform,
      ← integral_sub (integrable_mul_char μDual hφ_int x) (integrable_mul_char μDual hφ_int x₀)]
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hset : ∫ χ, (φ χ * (χ x : ℂ) - φ χ * (χ x₀ : ℂ)) ∂μDual =
        ∫ χ in K, (φ χ * (χ x : ℂ) - φ χ * (χ x₀ : ℂ)) ∂μDual := by
      rw [← integral_indicator hK_meas]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      by_cases hχ : χ ∈ K
      · simp [hχ]
      · have h0 : φ χ = 0 := image_eq_zero_of_notMem_tsupport hχ
        simp [hχ, h0]
    rw [hset]
    have hle : ‖∫ χ in K, (φ χ * (χ x : ℂ) - φ χ * (χ x₀ : ℂ)) ∂μDual‖ ≤
        ((max M 0) * δ) * μDual.real K := by
      refine norm_setIntegral_le_of_norm_le_const hK_comp.measure_lt_top fun χ hχ ↦ ?_
      rw [← mul_sub, norm_mul]
      exact mul_le_mul ((hM χ hχ).trans (le_max_left M 0)) (hx χ hχ) (norm_nonneg _)
        (le_max_right M 0)
    have hlt : ((max M 0) * δ) * μDual.real K < ε := by
      calc ((max M 0) * δ) * μDual.real K
          = δ * ((max M 0) * μDual.real K) := by ring
        _ ≤ δ * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hδ_pos.le
        _ = ε / 2 := by dsimp [δ]; field_simp [hC_pos.ne']
        _ < ε := half_lt_self hε
    exact hle.trans_lt hlt
  exact hdist

/-- Continuity of the inverse Fourier transform of any `μDual`-integrable function `φ` when
`μDual` is regular (so `C_c(PontryaginDual G, ℂ)` is dense in `L^1(PontryaginDual G, μDual)`). -/
theorem continuous_lcaInvFourierTransform [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    {φ : PontryaginDual G → ℂ} (hφ : Integrable φ μDual) :
    Continuous (lcaInvFourierTransform μDual φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set u : Lp ℂ 1 μDual := (memLp_one_iff_integrable.mpr hφ).toLp φ
  have hdense : Dense {v : Lp ℂ 1 μDual |
      ∃ g : PontryaginDual G → ℂ, Continuous g ∧ HasCompactSupport g ∧ v =ᵐ[μDual] g} :=
    Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
  obtain ⟨v, hv_dist, g, hg_cont, hg_supp, hvg⟩ :=
    Metric.dense_iff.mp hdense u (ε / 3) (by positivity)
  have hg_int : Integrable g μDual := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hdiff_bound : ∀ x : G,
      ‖lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual g x‖ < ε / 3 := by
    intro x
    rw [← lcaInvFourierTransform_sub μDual hφ hg_int x]
    have hle := norm_lcaInvFourierTransform_le μDual (φ := fun χ ↦ φ χ - g χ) x
    have hnorm_eq : ∫ χ, ‖φ χ - g χ‖ ∂μDual = dist v u := by
      rw [dist_comm, dist_eq_norm, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u - v)),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u - v))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u v, (memLp_one_iff_integrable.mpr hφ).coeFn_toLp, hvg]
        with χ hsub hu hv
      rw [hsub, Pi.sub_apply, hu, hv]
    exact hle.trans_lt (hnorm_eq.trans_lt hv_dist)
  have hg_cont_inv : Continuous (lcaInvFourierTransform μDual g) :=
    continuous_lcaInvFourierTransform_of_hasCompactSupport μDual hg_cont hg_supp
  have hg_near : ∀ᶠ x in 𝓝 x₀,
      dist (lcaInvFourierTransform μDual g x) (lcaInvFourierTransform μDual g x₀) < ε / 3 :=
    (Metric.tendsto_nhds.mp hg_cont_inv.continuousAt) (ε / 3) (by positivity)
  filter_upwards [hg_near] with x hx
  rw [dist_eq_norm] at hx ⊢
  calc ‖lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual φ x₀‖
      = ‖(lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual g x) +
          (lcaInvFourierTransform μDual g x - lcaInvFourierTransform μDual g x₀) +
          (lcaInvFourierTransform μDual g x₀ - lcaInvFourierTransform μDual φ x₀)‖ := by
          congr 1; ring
    _ ≤ ‖lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual g x‖ +
          ‖lcaInvFourierTransform μDual g x - lcaInvFourierTransform μDual g x₀‖ +
          ‖lcaInvFourierTransform μDual g x₀ - lcaInvFourierTransform μDual φ x₀‖ := by
          have h1 := norm_add_le
            ((lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual g x) +
              (lcaInvFourierTransform μDual g x - lcaInvFourierTransform μDual g x₀))
            (lcaInvFourierTransform μDual g x₀ - lcaInvFourierTransform μDual φ x₀)
          have h2 := norm_add_le
            (lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual g x)
            (lcaInvFourierTransform μDual g x - lcaInvFourierTransform μDual g x₀)
          linarith
    _ = ‖lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual g x‖ +
          ‖lcaInvFourierTransform μDual g x - lcaInvFourierTransform μDual g x₀‖ +
          ‖lcaInvFourierTransform μDual φ x₀ - lcaInvFourierTransform μDual g x₀‖ := by
          rw [norm_sub_rev (lcaInvFourierTransform μDual g x₀)]
    _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add (hdiff_bound x) hx) (hdiff_bound x₀)
    _ = ε := by ring

end InvFourierBasic

/-! ### Plancherel measures and the unitary Fourier–Plancherel isomorphism -/

section Plancherel

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace G] [MeasurableSpace (PontryaginDual G)]

/-- A pair `(μG, μDual)` of measures on `G` and `PontryaginDual G` satisfies the **Plancherel
property** if there exists a unitary `ℂ`-linear isometric isomorphism
`ℱ : Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μDual` extending the `L^1` Fourier transform
`PontryaginDual.l1FourierTransform μG` on compactly supported continuous functions `C_c(G, ℂ)`. -/
@[expose]
def IsPlancherelMeasure [BorelSpace G] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (μDual : Measure (PontryaginDual G)) : Prop :=
  ∃ ℱ : Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μDual,
    ∀ f : C_c(G, ℂ),
      (ℱ ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) :
        PontryaginDual G → ℂ) =ᵐ[μDual] PontryaginDual.l1FourierTransform μG f

namespace IsPlancherelMeasure

variable [BorelSpace G] {μG : Measure G} {μDual : Measure (PontryaginDual G)}

/-- The unitary Fourier–Plancherel isomorphism `Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μDual`. -/
def fourierEquiv [IsFiniteMeasureOnCompacts μG]
    (hPl : IsPlancherelMeasure μG μDual) : Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μDual :=
  hPl.choose

theorem fourierEquiv_cc_ae [IsFiniteMeasureOnCompacts μG]
    (hPl : IsPlancherelMeasure μG μDual) (f : C_c(G, ℂ)) :
    (hPl.fourierEquiv
        ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) :
        PontryaginDual G → ℂ) =ᵐ[μDual]
      PontryaginDual.l1FourierTransform μG f :=
  hPl.choose_spec f

/-- For any continuous compactly supported function `f : G → ℂ`, `fourierEquiv` agrees `μDual`-a.e.
with `PontryaginDual.l1FourierTransform μG f`. -/
theorem fourierEquiv_continuous_hasCompactSupport_ae [IsFiniteMeasureOnCompacts μG]
    (hPl : IsPlancherelMeasure μG μDual)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    (hPl.fourierEquiv ((hf_cont.memLp_of_hasCompactSupport hf_supp).toLp f) :
        PontryaginDual G → ℂ) =ᵐ[μDual]
      PontryaginDual.l1FourierTransform μG f :=
  hPl.fourierEquiv_cc_ae ⟨⟨f, hf_cont⟩, hf_supp⟩

/-- Uniqueness of the Plancherel isomorphism: any two continuous linear maps agreeing with
`PontryaginDual.l1FourierTransform μG` on `C_c(G, ℂ)` are equal when `μG` is regular. -/
theorem fourierEquiv_unique [LocallyCompactSpace G] [T2Space G] [μG.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    (ℱ' : Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μDual)
    (hℱ' : ∀ f : C_c(G, ℂ),
      (ℱ' ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) :
        PontryaginDual G → ℂ) =ᵐ[μDual] PontryaginDual.l1FourierTransform μG f) :
    ℱ' = hPl.fourierEquiv := by
  have hdense : Dense {u : Lp ℂ 2 μG |
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[μG] f} :=
    Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
  have hfun : (ℱ' : Lp ℂ 2 μG → Lp ℂ 2 μDual) = hPl.fourierEquiv := by
    refine Continuous.ext_on hdense ℱ'.continuous hPl.fourierEquiv.continuous ?_
    rintro v ⟨f, hf_cont, hf_supp, hvf⟩
    have hv_eq : v = (hf_cont.memLp_of_hasCompactSupport hf_supp).toLp f := by
      apply Lp.ext
      exact hvf.trans (hf_cont.memLp_of_hasCompactSupport hf_supp).coeFn_toLp.symm
    rw [hv_eq]
    apply Lp.ext
    exact (hℱ' ⟨⟨f, hf_cont⟩, hf_supp⟩).trans
      (hPl.fourierEquiv_cc_ae ⟨⟨f, hf_cont⟩, hf_supp⟩).symm
  exact LinearIsometryEquiv.ext fun u ↦ congrFun hfun u

/-- Parseval's identity for compactly supported continuous functions. -/
theorem integral_conj_mul_l1FourierTransform [IsFiniteMeasureOnCompacts μG]
    (hPl : IsPlancherelMeasure μG μDual)
    {f g : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∫ χ, star (PontryaginDual.l1FourierTransform μG f χ) *
        PontryaginDual.l1FourierTransform μG g χ ∂μDual =
      ∫ x, star (f x) * g x ∂μG := by
  let uf : Lp ℂ 2 μG := (hf_cont.memLp_of_hasCompactSupport hf_supp).toLp f
  let ug : Lp ℂ 2 μG := (hg_cont.memLp_of_hasCompactSupport hg_supp).toLp g
  have hinner : ⟪hPl.fourierEquiv uf, hPl.fourierEquiv ug⟫_ℂ = ⟪uf, ug⟫_ℂ :=
    hPl.fourierEquiv.inner_map_map uf ug
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : ∫ χ, ⟪hPl.fourierEquiv uf χ, hPl.fourierEquiv ug χ⟫_ℂ ∂μDual =
      ∫ χ, star (PontryaginDual.l1FourierTransform μG f χ) *
        PontryaginDual.l1FourierTransform μG g χ ∂μDual := by
    refine integral_congr_ae ?_
    filter_upwards [hPl.fourierEquiv_continuous_hasCompactSupport_ae hf_cont hf_supp,
      hPl.fourierEquiv_continuous_hasCompactSupport_ae hg_cont hg_supp] with χ h1 h2
    rw [RCLike.inner_apply, RCLike.star_def, h1, h2, mul_comm]
  have hR : ∫ x, ⟪uf x, ug x⟫_ℂ ∂μG = ∫ x, star (f x) * g x ∂μG := by
    refine integral_congr_ae ?_
    filter_upwards [(hf_cont.memLp_of_hasCompactSupport hf_supp).coeFn_toLp,
      (hg_cont.memLp_of_hasCompactSupport hg_supp).coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, RCLike.star_def, h1, h2, mul_comm]
  rw [← hL, ← hR, hinner]

/-- Convolution formula for two compactly supported continuous functions: the inverse Fourier
transform of `f̂ * ĝ` equals the compactly supported continuous function
`x ↦ ∫ y, g y⁻¹ * f (y * x) ∂μG` (using the Plancherel Parseval identity). -/
theorem lcaInvFourierTransform_mul_l1FourierTransform
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {f g : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (x : G) :
    lcaInvFourierTransform μDual
        (fun χ ↦ PontryaginDual.l1FourierTransform μG f χ *
          PontryaginDual.l1FourierTransform μG g χ) x =
      ∫ y, g y⁻¹ * f (y * x) ∂μG := by
  let h : G → ℂ := fun y ↦ star (g (y⁻¹ * x))
  have hh_cont : Continuous h :=
    continuous_star.comp (hg_cont.comp (continuous_inv.mul continuous_const))
  have hh_supp : HasCompactSupport h := by
    have hcomp : IsCompact ((fun y : G ↦ x * y⁻¹) '' tsupport g) :=
      hg_supp.image (continuous_const.mul continuous_inv)
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun y hy ↦ ?_
    have hne : g (y⁻¹ * x) ≠ 0 := by
      intro h0
      exact hy (by simp [h, h0])
    refine ⟨y⁻¹ * x, subset_tsupport g hne, ?_⟩
    simp [mul_inv_rev]
  have hh_hat : ∀ χ : PontryaginDual G,
      star (PontryaginDual.l1FourierTransform μG h χ) =
        PontryaginDual.l1FourierTransform μG g χ * (χ x : ℂ) := by
    intro χ
    rw [PontryaginDual.l1FourierTransform_def, RCLike.star_def, ← integral_conj]
    have h1 : ∫ y, starRingEnd ℂ (h y * star (χ y : ℂ)) ∂μG =
        ∫ y, g (y⁻¹ * x) * (χ y : ℂ) ∂μG := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [h, map_mul, RCLike.star_def, starRingEnd_self_apply]
    change ∫ y, starRingEnd ℂ (h y * star (χ y : ℂ)) ∂μG = _
    rw [h1]
    have hinv : ∫ y, g (y⁻¹ * x) * (χ y : ℂ) ∂μG =
        ∫ y, g (y * x) * (χ y⁻¹ : ℂ) ∂μG := by
      have _ : μG.IsInvInvariant := inferInstance
      have h := integral_inv_eq_self (μ := μG) fun y ↦ g (y * x) * (χ y⁻¹ : ℂ)
      simpa [inv_inv] using h
    rw [hinv]
    have hshift : ∫ y, g (y * x) * (χ y⁻¹ : ℂ) ∂μG =
        ∫ y, g y * (χ (y * x⁻¹)⁻¹ : ℂ) ∂μG := by
      simpa [mul_assoc] using (integral_mul_right_eq_self (μ := μG)
        (fun y ↦ g y * (χ (y * x⁻¹)⁻¹ : ℂ)) x)
    rw [hshift, PontryaginDual.l1FourierTransform_def, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hchar : (χ (y * x⁻¹)⁻¹ : ℂ) = star (χ y : ℂ) * (χ x : ℂ) := by
      rw [mul_inv_rev, inv_inv, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
        RCLike.star_def, mul_comm]
    rw [hchar, mul_assoc]
  have hparseval := hPl.integral_conj_mul_l1FourierTransform hh_cont hh_supp hf_cont hf_supp
  rw [lcaInvFourierTransform_def]
  have hL : ∫ χ, PontryaginDual.l1FourierTransform μG f χ *
        PontryaginDual.l1FourierTransform μG g χ * (χ x : ℂ) ∂μDual =
      ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) *
        PontryaginDual.l1FourierTransform μG f χ ∂μDual := by
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    rw [hh_hat χ]
    ring
  rw [hL, hparseval]
  have hR : ∫ y, star (h y) * f y ∂μG = ∫ y, g (y⁻¹ * x) * f y ∂μG := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [h]
  rw [hR]
  simpa [mul_inv_rev, mul_assoc, mul_comm] using
    (integral_mul_right_eq_self (μ := μG) (fun y ↦ g (y⁻¹ * x) * f y) x).symm

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace G] in
/-- For `f, g ∈ C_c(G, ℂ)`, the correlation function `x ↦ ∫ y, g y⁻¹ * f (y * x) ∂μG` has
compact support. -/
private theorem hasCompactSupport_corr
    [IsTopologicalGroup G]
    {f g : G → ℂ} (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    HasCompactSupport (fun x : G ↦ ∫ y, g y⁻¹ * f (y * x) ∂μG) := by
  set Kf : Set G := tsupport f
  set Kg : Set G := tsupport g
  have hKf : IsCompact Kf := hf_supp
  have hKg : IsCompact Kg := hg_supp
  have hK_mul : IsCompact ((fun p : G × G ↦ p.1 * p.2) '' (Kg ×ˢ Kf)) :=
    (hKg.prod hKf).image (continuous_fst.mul continuous_snd)
  refine HasCompactSupport.of_support_subset_isCompact hK_mul fun x hx ↦ ?_
  by_contra hx_not
  apply hx
  have hzero : ∀ y : G, g y⁻¹ * f (y * x) = 0 := by
    intro y
    by_cases hgy : y⁻¹ ∈ Kg
    · by_cases hfyx : y * x ∈ Kf
      · exfalso
        apply hx_not
        refine ⟨(y⁻¹, y * x), ⟨hgy, hfyx⟩, ?_⟩
        simp
      · rw [image_eq_zero_of_notMem_tsupport hfyx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hgy, zero_mul]
  simp [hzero]

omit [MeasurableSpace G] [BorelSpace G] in
/-- Cauchy–Schwarz `L^1` bound for the product of two `L^2` functions on `PontryaginDual G`. -/
private theorem integral_norm_mul_le_lp (a b : Lp ℂ 2 μDual) :
    ∫ χ, ‖a χ * b χ‖ ∂μDual ≤ ‖a‖ * ‖b‖ := by
  have hna : MemLp (fun χ ↦ ‖a χ‖) 2 μDual := (Lp.memLp a).norm
  have hnb : MemLp (fun χ ↦ ‖b χ‖) 2 μDual := (Lp.memLp b).norm
  have hcs := real_inner_le_norm (hna.toLp _) (hnb.toLp _)
  have hinner_eq : ⟪hna.toLp _, hnb.toLp _⟫_ℝ = ∫ χ, ‖a χ * b χ‖ ∂μDual := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hna.coeFn_toLp, hnb.coeFn_toLp] with χ ha hb
    rw [ha, hb, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      norm_mul, mul_comm]
  have hna_eq : ‖hna.toLp _‖ = ‖a‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
    exact Lp.aestronglyMeasurable a
  have hnb_eq : ‖hnb.toLp _‖ = ‖b‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
    exact Lp.aestronglyMeasurable b
  rw [hinner_eq, hna_eq, hnb_eq] at hcs
  exact hcs

omit [MeasurableSpace G] [BorelSpace G] in
/-- Factor an `L^1` function `φ : PontryaginDual G → ℂ` as a product `ψ₁ * ψ₂` of two `L^2`
functions. -/
private theorem exists_mul_eq_of_integrable {φ : PontryaginDual G → ℂ} (hφ : Integrable φ μDual) :
    ∃ (ψ₁ ψ₂ : PontryaginDual G → ℂ), MemLp ψ₁ 2 μDual ∧ MemLp ψ₂ 2 μDual ∧
      ∀ χ, ψ₁ χ * ψ₂ χ = φ χ := by
  let ψ₁ : PontryaginDual G → ℂ := fun χ ↦ ((Real.sqrt ‖φ χ‖ : ℝ) : ℂ)
  let ψ₂ : PontryaginDual G → ℂ := fun χ ↦
    if φ χ = 0 then 0 else φ χ / ((Real.sqrt ‖φ χ‖ : ℝ) : ℂ)
  have hψ₁_meas : AEStronglyMeasurable ψ₁ μDual :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      hφ.aestronglyMeasurable.norm
  have hψ₂_meas : AEStronglyMeasurable ψ₂ μDual := by
    have hinv_meas : Measurable (fun z : ℂ ↦ z⁻¹) := measurable_inv
    have hψ₁_inv : AEStronglyMeasurable (fun χ ↦ (ψ₁ χ)⁻¹) μDual :=
      (hinv_meas.comp_aemeasurable hψ₁_meas.aemeasurable).aestronglyMeasurable
    have hmeas0 : AEStronglyMeasurable (fun χ ↦ φ χ * (ψ₁ χ)⁻¹) μDual :=
      hφ.aestronglyMeasurable.mul hψ₁_inv
    refine hmeas0.congr (.of_forall fun χ ↦ ?_)
    by_cases h0 : φ χ = 0
    · simp [ψ₂, h0]
    · simp [ψ₂, ψ₁, h0, div_eq_mul_inv]
  have hψ₁_norm_sq : ∀ χ, ‖ψ₁ χ‖ ^ 2 = ‖φ χ‖ := fun χ ↦ by
    dsimp [ψ₁]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hψ₂_norm_sq : ∀ χ, ‖ψ₂ χ‖ ^ 2 = ‖φ χ‖ := fun χ ↦ by
    dsimp [ψ₂]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < ‖φ χ‖ := norm_pos_iff.mpr h0
      have hsq_pos : 0 < Real.sqrt ‖φ χ‖ := Real.sqrt_pos.mpr hpos
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, div_pow,
        Real.sq_sqrt hpos.le, sq, mul_div_cancel_right₀ _ hpos.ne']
  have hψ₁_mem : MemLp ψ₁ 2 μDual := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hψ₁_meas]
    simp only [ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr ?_
    have hlt := hφ.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    refine (le_of_eq ?_).trans_lt hlt
    refine lintegral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      hψ₁_norm_sq χ]
  have hψ₂_mem : MemLp ψ₂ 2 μDual := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hψ₂_meas]
    simp only [ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr ?_
    have hlt := hφ.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    refine (le_of_eq ?_).trans_lt hlt
    refine lintegral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      hψ₂_norm_sq χ]
  refine ⟨ψ₁, ψ₂, hψ₁_mem, hψ₂_mem, fun χ ↦ ?_⟩
  dsimp [ψ₁, ψ₂]
  split_ifs with h0
  · simp [h0]
  · have hne : ((Real.sqrt ‖φ χ‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr h0)).ne'
    exact mul_div_cancel₀ _ hne

/-- **Riemann–Lebesgue Lemma for the inverse Fourier transform**: for every `φ ∈ L^1(Ĝ, μDual)`,
its inverse Fourier transform `x ↦ ∫ χ, φ χ * (χ x : ℂ) ∂μDual` belongs to `C₀(G, ℂ)` (continuous
and vanishing at infinity). -/
theorem tendsto_lcaInvFourierTransform_cocompact
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    [OpensMeasurableSpace (PontryaginDual G)]
    (hPl : IsPlancherelMeasure μG μDual)
    {φ : PontryaginDual G → ℂ} (hφ : Integrable φ μDual) :
    Tendsto (lcaInvFourierTransform μDual φ) (cocompact G) (𝓝 0) := by
  obtain ⟨ψ₁, ψ₂, hψ₁_mem, hψ₂_mem, hprod_eq⟩ := exists_mul_eq_of_integrable hφ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense : Dense {u : Lp ℂ 2 μG |
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[μG] f} :=
    Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
  let p₁ : Lp ℂ 2 μDual := hψ₁_mem.toLp ψ₁
  let p₂ : Lp ℂ 2 μDual := hψ₂_mem.toLp ψ₂
  let u₁ : Lp ℂ 2 μG := hPl.fourierEquiv.symm p₁
  let u₂ : Lp ℂ 2 μG := hPl.fourierEquiv.symm p₂
  set R : ℝ := max ‖u₁‖ ‖u₂‖ + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max ‖u₁‖ ‖u₂‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  set δ : ℝ := min 1 (ε / (4 * R))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  obtain ⟨v₁, hv₁_dist, g₁, hg₁_cont, hg₁_supp, hv₁g₁⟩ :=
    Metric.dense_iff.mp hdense u₁ δ hδ_pos
  obtain ⟨v₂, hv₂_dist, g₂, hg₂_cont, hg₂_supp, hv₂g₂⟩ :=
    Metric.dense_iff.mp hdense u₂ δ hδ_pos
  have hv₁_eq : v₁ = (hg₁_cont.memLp_of_hasCompactSupport hg₁_supp).toLp g₁ := by
    apply Lp.ext
    exact hv₁g₁.trans (hg₁_cont.memLp_of_hasCompactSupport hg₁_supp).coeFn_toLp.symm
  have hv₂_eq : v₂ = (hg₂_cont.memLp_of_hasCompactSupport hg₂_supp).toLp g₂ := by
    apply Lp.ext
    exact hv₂g₂.trans (hg₂_cont.memLp_of_hasCompactSupport hg₂_supp).coeFn_toLp.symm
  let w₁ : Lp ℂ 2 μDual := hPl.fourierEquiv v₁
  let w₂ : Lp ℂ 2 μDual := hPl.fourierEquiv v₂
  have hw₁_ae : (w₁ : PontryaginDual G → ℂ) =ᵐ[μDual] PontryaginDual.l1FourierTransform μG g₁ := by
    rw [show w₁ = hPl.fourierEquiv v₁ from rfl, hv₁_eq]
    exact hPl.fourierEquiv_continuous_hasCompactSupport_ae hg₁_cont hg₁_supp
  have hw₂_ae : (w₂ : PontryaginDual G → ℂ) =ᵐ[μDual] PontryaginDual.l1FourierTransform μG g₂ := by
    rw [show w₂ = hPl.fourierEquiv v₂ from rfl, hv₂_eq]
    exact hPl.fourierEquiv_continuous_hasCompactSupport_ae hg₂_cont hg₂_supp
  have hdist₁ : ‖p₁ - w₁‖ < δ := by
    have h : ‖p₁ - w₁‖ = dist v₁ u₁ := by
      rw [dist_comm, dist_eq_norm, show u₁ = hPl.fourierEquiv.symm p₁ from rfl,
        show w₁ = hPl.fourierEquiv v₁ from rfl, ← LinearIsometryEquiv.norm_map hPl.fourierEquiv,
        map_sub, LinearIsometryEquiv.apply_symm_apply]
    rwa [h]
  have hdist₂ : ‖p₂ - w₂‖ < δ := by
    have h : ‖p₂ - w₂‖ = dist v₂ u₂ := by
      rw [dist_comm, dist_eq_norm, show u₂ = hPl.fourierEquiv.symm p₂ from rfl,
        show w₂ = hPl.fourierEquiv v₂ from rfl, ← LinearIsometryEquiv.norm_map hPl.fourierEquiv,
        map_sub, LinearIsometryEquiv.apply_symm_apply]
    rwa [h]
  have hint_prod : Integrable (fun χ ↦ PontryaginDual.l1FourierTransform μG g₁ χ *
      PontryaginDual.l1FourierTransform μG g₂ χ) μDual := by
    have hmem : Integrable (fun χ ↦ w₁ χ * w₂ χ) μDual :=
      (Lp.memLp w₁).integrable_mul (Lp.memLp w₂)
    refine hmem.congr ?_
    filter_upwards [hw₁_ae, hw₂_ae] with χ h1 h2
    rw [h1, h2]
  let d₁ : Lp ℂ 2 μDual := p₁ - w₁
  let d₂ : Lp ℂ 2 μDual := p₂ - w₂
  have hint₁ : Integrable (fun χ ↦ d₁ χ * p₂ χ) μDual := (Lp.memLp d₁).integrable_mul (Lp.memLp p₂)
  have hint₂ : Integrable (fun χ ↦ w₁ χ * d₂ χ) μDual := (Lp.memLp w₁).integrable_mul (Lp.memLp d₂)
  have hL1_err : ∫ χ, ‖φ χ - PontryaginDual.l1FourierTransform μG g₁ χ *
      PontryaginDual.l1FourierTransform μG g₂ χ‖ ∂μDual < ε := by
    have hsub_ae : (fun χ ↦ ‖φ χ - PontryaginDual.l1FourierTransform μG g₁ χ *
          PontryaginDual.l1FourierTransform μG g₂ χ‖) =ᵐ[μDual]
        fun χ ↦ ‖d₁ χ * p₂ χ + w₁ χ * d₂ χ‖ := by
      filter_upwards [hψ₁_mem.coeFn_toLp, hψ₂_mem.coeFn_toLp, hw₁_ae, hw₂_ae,
        Lp.coeFn_sub p₁ w₁, Lp.coeFn_sub p₂ w₂] with χ h1 h2 h3 h4 h5 h6
      change ‖φ χ - PontryaginDual.l1FourierTransform μG g₁ χ *
          PontryaginDual.l1FourierTransform μG g₂ χ‖ =
        ‖(p₁ - w₁) χ * p₂ χ + w₁ χ * (p₂ - w₂) χ‖
      rw [← hprod_eq χ, h5, h6, Pi.sub_apply, Pi.sub_apply, h1, h2, h3, h4]
      congr 1
      ring
    rw [integral_congr_ae hsub_ae]
    have htri : ∫ χ, ‖d₁ χ * p₂ χ + w₁ χ * d₂ χ‖ ∂μDual ≤
        ∫ χ, ‖d₁ χ * p₂ χ‖ ∂μDual + ∫ χ, ‖w₁ χ * d₂ χ‖ ∂μDual := by
      rw [← integral_add hint₁.norm hint₂.norm]
      exact integral_mono_ae (hint₁.add hint₂).norm (hint₁.norm.add hint₂.norm)
        (.of_forall fun χ ↦ norm_add_le _ _)
    have hnorm_p₂ : ‖p₂‖ ≤ R := by
      have : ‖p₂‖ = ‖u₂‖ := by
        rw [show u₂ = hPl.fourierEquiv.symm p₂ from rfl, LinearIsometryEquiv.norm_map]
      rw [this]
      exact (le_max_right _ _).trans (by dsimp [R]; linarith)
    have hnorm_w₁ : ‖w₁‖ ≤ R + 1 := by
      have h1 : ‖w₁‖ = ‖v₁‖ := hPl.fourierEquiv.norm_map v₁
      have h2 : ‖v₁‖ ≤ ‖u₁‖ + dist v₁ u₁ := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' v₁ u₁
      have h3 : ‖u₁‖ ≤ R := (le_max_left _ _).trans (by dsimp [R]; linarith)
      have h4 : dist v₁ u₁ ≤ 1 := hv₁_dist.le.trans (min_le_left _ _)
      linarith
    have hδ_le : δ ≤ ε / (4 * R) := min_le_right _ _
    have hR1 : R + 1 ≤ 2 * R := by
      have : 1 ≤ R := by
        have : 0 ≤ max ‖u₁‖ ‖u₂‖ := le_trans (norm_nonneg _) (le_max_left _ _)
        dsimp [R]; linarith
      linarith
    have h1 : ‖d₁‖ * ‖p₂‖ < ε / 4 := by
      calc ‖d₁‖ * ‖p₂‖
          < δ * R := by
            by_cases h0 : ‖p₂‖ = 0
            · rw [h0, mul_zero]; positivity
            · have hpos2 : 0 < ‖p₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
              have ha := mul_lt_mul_of_pos_right hdist₁ hpos2
              have hb := mul_le_mul_of_nonneg_left hnorm_p₂ hδ_pos.le
              linarith
        _ ≤ (ε / (4 * R)) * R := mul_le_mul_of_nonneg_right hδ_le hR_pos.le
        _ = ε / 4 := by field_simp [hR_pos.ne']
    have h2 : ‖w₁‖ * ‖d₂‖ < ε / 2 := by
      calc ‖w₁‖ * ‖d₂‖
          < (2 * R) * δ := by
            have hle1 : ‖w₁‖ ≤ 2 * R := hnorm_w₁.trans hR1
            have hpos2R : 0 < 2 * R := by linarith
            exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left hdist₂ hpos2R)
        _ ≤ (2 * R) * (ε / (4 * R)) := mul_le_mul_of_nonneg_left hδ_le (by linarith)
        _ = ε / 2 := by field_simp [hR_pos.ne']; ring
    have hcs1 := integral_norm_mul_le_lp d₁ p₂
    have hcs2 := integral_norm_mul_le_lp w₁ d₂
    linarith
  -- Outside the compact support of the correlation `x ↦ ∫ y, g₂ y⁻¹ * g₁ (y * x) ∂μG`,
  -- the inverse Fourier transform of `g₁^ * g₂^` vanishes, so `‖lcaInvFourierTransform φ x‖ < ε`.
  let corr : G → ℂ := fun x ↦ ∫ y, g₂ y⁻¹ * g₁ (y * x) ∂μG
  have hcorr_supp : HasCompactSupport corr := hasCompactSupport_corr hg₁_supp hg₂_supp
  have hmem_cocompact : (tsupport corr)ᶜ ∈ cocompact G :=
    mem_cocompact.mpr ⟨tsupport corr, hcorr_supp, Subset.rfl⟩
  filter_upwards [hmem_cocompact] with x hx
  rw [dist_zero_right]
  have hzero : lcaInvFourierTransform μDual
      (fun χ ↦ PontryaginDual.l1FourierTransform μG g₁ χ *
        PontryaginDual.l1FourierTransform μG g₂ χ) x = 0 := by
    rw [hPl.lcaInvFourierTransform_mul_l1FourierTransform hg₁_cont hg₁_supp hg₂_cont hg₂_supp x]
    exact image_eq_zero_of_notMem_tsupport (f := corr) hx
  calc ‖lcaInvFourierTransform μDual φ x‖
      = ‖lcaInvFourierTransform μDual φ x - lcaInvFourierTransform μDual
          (fun χ ↦ PontryaginDual.l1FourierTransform μG g₁ χ *
            PontryaginDual.l1FourierTransform μG g₂ χ) x‖ := by rw [hzero, sub_zero]
    _ = ‖lcaInvFourierTransform μDual
          (fun χ ↦ φ χ - PontryaginDual.l1FourierTransform μG g₁ χ *
            PontryaginDual.l1FourierTransform μG g₂ χ) x‖ := by
        rw [← lcaInvFourierTransform_sub μDual hφ hint_prod x]
    _ ≤ ∫ χ, ‖φ χ - PontryaginDual.l1FourierTransform μG g₁ χ *
          PontryaginDual.l1FourierTransform μG g₂ χ‖ ∂μDual :=
        norm_lcaInvFourierTransform_le μDual x
    _ < ε := hL1_err

/-- For `φ : Lp ℂ 1 μDual`, its inverse Fourier transform as an element of `C₀(G, ℂ)`. -/
@[expose]
def invFourierC0 [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual) (φ : Lp ℂ 1 μDual) : C₀(G, ℂ) where
  toFun := lcaInvFourierTransform μDual φ
  continuous_toFun :=
    continuous_lcaInvFourierTransform μDual (memLp_one_iff_integrable.mp (Lp.memLp φ))
  zero_at_infty' :=
    hPl.tendsto_lcaInvFourierTransform_cocompact (memLp_one_iff_integrable.mp (Lp.memLp φ))

@[simp]
theorem invFourierC0_apply [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual) (φ : Lp ℂ 1 μDual) (x : G) :
    hPl.invFourierC0 φ x = ∫ χ, φ χ * (χ x : ℂ) ∂μDual :=
  rfl

/-- **Riemann–Lebesgue continuous linear map** `Lp ℂ 1 μDual →L[ℂ] C₀(G, ℂ)` of norm `≤ 1`. -/
@[expose]
def invFourierC0CLM [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual) : Lp ℂ 1 μDual →L[ℂ] C₀(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := hPl.invFourierC0
      map_add' := fun φ₁ φ₂ ↦ by
        ext x
        change lcaInvFourierTransform μDual (φ₁ + φ₂ : Lp ℂ 1 μDual) x =
          lcaInvFourierTransform μDual φ₁ x + lcaInvFourierTransform μDual φ₂ x
        rw [lcaInvFourierTransform_congr_ae μDual (Lp.coeFn_add φ₁ φ₂) x]
        exact lcaInvFourierTransform_add μDual (memLp_one_iff_integrable.mp (Lp.memLp φ₁))
          (memLp_one_iff_integrable.mp (Lp.memLp φ₂)) x
      map_smul' := fun c φ ↦ by
        ext x
        change lcaInvFourierTransform μDual (c • φ : Lp ℂ 1 μDual) x =
          c * lcaInvFourierTransform μDual φ x
        rw [lcaInvFourierTransform_congr_ae μDual (Lp.coeFn_smul c φ) x]
        exact lcaInvFourierTransform_smul μDual c φ x }
    1 fun φ ↦ by
      rw [one_mul]
      change ‖(hPl.invFourierC0 φ).toBCF‖ ≤ ‖φ‖
      refine BoundedContinuousFunction.norm_le (norm_nonneg φ) |>.mpr fun x ↦ ?_
      have hle := norm_lcaInvFourierTransform_le μDual (φ := φ) x
      have hnorm : ∫ χ, ‖φ χ‖ ∂μDual = ‖φ‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ),
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ)]
      exact hle.trans_eq hnorm

theorem invFourierC0CLM_apply [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual) (φ : Lp ℂ 1 μDual) (x : G) :
    hPl.invFourierC0CLM φ x = ∫ χ, φ χ * (χ x : ℂ) ∂μDual :=
  rfl

theorem norm_invFourierC0CLM_le [IsTopologicalGroup G] [LocallyCompactSpace G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual) (φ : Lp ℂ 1 μDual) :
    ‖hPl.invFourierC0CLM φ‖ ≤ ‖φ‖ := by
  have h := hPl.invFourierC0CLM.le_opNorm φ
  have hop : ‖hPl.invFourierC0CLM‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right hop (norm_nonneg φ))

/-! ### Fourier inversion for `u ∈ L^2(G, μG)` with `ℱ u ∈ L^1(Ĝ, μDual)` -/

/-- Pairing identity: for any `h ∈ C_c(G, ℂ)` and `φ ∈ L^1(Ĝ, μDual)`,
`∫ x, star (h x) * lcaInvFourierTransform μDual φ x ∂μG = ∫ χ, star (ĥ χ) * φ χ ∂μDual`. -/
theorem integral_conj_mul_lcaInvFourierTransform
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    {h : G → ℂ} (hh_cont : Continuous h) (hh_supp : HasCompactSupport h)
    {φ : PontryaginDual G → ℂ} (hφ : Integrable φ μDual) :
    ∫ x, star (h x) * lcaInvFourierTransform μDual φ x ∂μG =
      ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ χ ∂μDual := by
  -- First prove the identity for compactly supported continuous `g : PontryaginDual G → ℂ`
  -- using `integral_integral_swap_of_hasCompactSupport` (no σ-finiteness needed!).
  have hcc : ∀ g : PontryaginDual G → ℂ, Continuous g → HasCompactSupport g →
      ∫ x, star (h x) * lcaInvFourierTransform μDual g x ∂μG =
        ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * g χ ∂μDual := by
    intro g hg_cont hg_supp
    let F : G → PontryaginDual G → ℂ := fun x χ ↦ star (h x) * (g χ * (χ x : ℂ))
    have heval : Continuous (fun p : G × PontryaginDual G ↦ (p.2 p.1 : ℂ)) :=
      continuous_subtypeVal.comp
        ((continuous_eval (F := G →ₜ* Circle)).comp continuous_swap)
    have hF_cont : Continuous F.uncurry :=
      (continuous_star.comp (hh_cont.comp continuous_fst)).mul
        ((hg_cont.comp continuous_snd).mul heval)
    have hF_supp : HasCompactSupport F.uncurry := by
      refine HasCompactSupport.of_support_subset_isCompact (hh_supp.prod hg_supp) fun p hp ↦ ?_
      refine ⟨?_, ?_⟩
      · by_contra h1
        apply hp
        change star (h p.1) * (g p.2 * (p.2 p.1 : ℂ)) = 0
        rw [image_eq_zero_of_notMem_tsupport h1, star_zero, zero_mul]
      · by_contra h2
        apply hp
        change star (h p.1) * (g p.2 * (p.2 p.1 : ℂ)) = 0
        rw [image_eq_zero_of_notMem_tsupport h2, zero_mul, mul_zero]
    have hswap := integral_integral_swap_of_hasCompactSupport (μ := μG) (ν := μDual) hF_cont hF_supp
    have hL : ∫ x, star (h x) * lcaInvFourierTransform μDual g x ∂μG =
        ∫ x, ∫ χ, F x χ ∂μDual ∂μG := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [lcaInvFourierTransform_def, F, integral_const_mul]
    have hR : ∫ χ, ∫ x, F x χ ∂μG ∂μDual =
        ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * g χ ∂μDual := by
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      dsimp only [F]
      rw [PontryaginDual.l1FourierTransform_def, RCLike.star_def, ← integral_conj,
        ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_mul, starRingEnd_self_apply]
      ring
    rw [hL, hswap, hR]
  -- Now approximate `φ ∈ L^1(μDual)` by `g ∈ C_c(Ĝ, ℂ)` using regularity of `μDual`.
  have hh_int : Integrable h μG := hh_cont.integrable_of_hasCompactSupport hh_supp
  set C : ℝ := ∫ x, ‖h x‖ ∂μG
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  have hhat_bound : ∀ χ, ‖PontryaginDual.l1FourierTransform μG h χ‖ ≤ C := fun χ ↦ by
    calc ‖∫ x, h x * star (χ x : ℂ) ∂μG‖
        ≤ ∫ x, ‖h x * star (χ x : ℂ)‖ ∂μG := norm_integral_le_integral_norm _
      _ = C := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
  -- Show both sides differ by `< ε` for every `ε > 0`.
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  set u : Lp ℂ 1 μDual := (memLp_one_iff_integrable.mpr hφ).toLp φ
  have hdense : Dense {v : Lp ℂ 1 μDual |
      ∃ g : PontryaginDual G → ℂ, Continuous g ∧ HasCompactSupport g ∧ v =ᵐ[μDual] g} :=
    Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
  set δ : ℝ := ε / (2 * (C + 1))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  obtain ⟨v, hv_dist, g, hg_cont, hg_supp, hvg⟩ :=
    Metric.dense_iff.mp hdense u δ hδ_pos
  have hg_int : Integrable g μDual := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hL1_diff : ∫ χ, ‖φ χ - g χ‖ ∂μDual < δ := by
    have hnorm_eq : ∫ χ, ‖φ χ - g χ‖ ∂μDual = dist v u := by
      rw [dist_comm, dist_eq_norm, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u - v)),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u - v))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u v, (memLp_one_iff_integrable.mpr hφ).coeFn_toLp, hvg]
        with χ hsub hu hv
      rw [hsub, Pi.sub_apply, hu, hv]
    exact hnorm_eq.trans_lt hv_dist
  have hh_star_supp : HasCompactSupport (fun x ↦ star (h x)) := hh_supp.comp_left (star_zero ℂ)
  have hL_int : Integrable (fun x ↦ star (h x) * lcaInvFourierTransform μDual φ x) μG := by
    have hcont_inv := continuous_lcaInvFourierTransform μDual hφ
    have hK_supp : HasCompactSupport (fun x ↦ star (h x) * lcaInvFourierTransform μDual φ x) :=
      HasCompactSupport.mul_right hh_star_supp
    exact ((continuous_star.comp hh_cont).mul hcont_inv).integrable_of_hasCompactSupport hK_supp
  have hLg_int : Integrable (fun x ↦ star (h x) * lcaInvFourierTransform μDual g x) μG := by
    have hcont_inv := continuous_lcaInvFourierTransform_of_hasCompactSupport μDual hg_cont hg_supp
    have hK_supp : HasCompactSupport (fun x ↦ star (h x) * lcaInvFourierTransform μDual g x) :=
      HasCompactSupport.mul_right hh_star_supp
    exact ((continuous_star.comp hh_cont).mul hcont_inv).integrable_of_hasCompactSupport hK_supp
  have hhat_cont : Continuous (PontryaginDual.l1FourierTransform μG h) :=
    PontryaginDual.continuous_l1FourierTransform hh_int
  have hR_int :
      Integrable (fun χ ↦ star (PontryaginDual.l1FourierTransform μG h χ) * φ χ) μDual := by
    refine (hφ.norm.const_mul C).mono'
      ((continuous_star.comp hhat_cont).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (.of_forall fun χ ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hhat_bound χ) (norm_nonneg _)
  have hRg_int :
      Integrable (fun χ ↦ star (PontryaginDual.l1FourierTransform μG h χ) * g χ) μDual := by
    refine (hg_int.norm.const_mul C).mono'
      ((continuous_star.comp hhat_cont).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (.of_forall fun χ ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hhat_bound χ) (norm_nonneg _)
  have hL_err : ‖∫ x, star (h x) * lcaInvFourierTransform μDual φ x ∂μG -
      ∫ x, star (h x) * lcaInvFourierTransform μDual g x ∂μG‖ ≤ C * δ := by
    rw [← integral_sub hL_int hLg_int]
    calc ‖∫ x, (star (h x) * lcaInvFourierTransform μDual φ x -
            star (h x) * lcaInvFourierTransform μDual g x) ∂μG‖
        ≤ ∫ x, ‖star (h x) * lcaInvFourierTransform μDual φ x -
            star (h x) * lcaInvFourierTransform μDual g x‖ ∂μG :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖h x‖ * δ ∂μG := by
          refine integral_mono_ae (hL_int.sub hLg_int).norm (hh_int.norm.mul_const δ)
            (.of_forall fun x ↦ ?_)
          dsimp only
          rw [← mul_sub, norm_mul, norm_star, ← lcaInvFourierTransform_sub μDual hφ hg_int x]
          exact mul_le_mul_of_nonneg_left
            ((norm_lcaInvFourierTransform_le μDual x).trans hL1_diff.le) (norm_nonneg _)
      _ = C * δ := integral_mul_const δ _
  have hR_err : ‖∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ χ ∂μDual -
      ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * g χ ∂μDual‖ ≤ C * δ := by
    rw [← integral_sub hR_int hRg_int]
    calc ‖∫ χ, (star (PontryaginDual.l1FourierTransform μG h χ) * φ χ -
            star (PontryaginDual.l1FourierTransform μG h χ) * g χ) ∂μDual‖
        ≤ ∫ χ, ‖star (PontryaginDual.l1FourierTransform μG h χ) * φ χ -
            star (PontryaginDual.l1FourierTransform μG h χ) * g χ‖ ∂μDual :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ χ, C * ‖φ χ - g χ‖ ∂μDual := by
          refine integral_mono_ae (hR_int.sub hRg_int).norm ((hφ.sub hg_int).norm.const_mul C)
            (.of_forall fun χ ↦ ?_)
          dsimp only
          rw [← mul_sub, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (hhat_bound χ) (norm_nonneg _)
      _ = C * ∫ χ, ‖φ χ - g χ‖ ∂μDual := integral_const_mul C _
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hL1_diff.le hC_nonneg
  rw [dist_eq_norm]
  calc ‖∫ x, star (h x) * lcaInvFourierTransform μDual φ x ∂μG -
          ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ χ ∂μDual‖
      = ‖(∫ x, star (h x) * lcaInvFourierTransform μDual φ x ∂μG -
            ∫ x, star (h x) * lcaInvFourierTransform μDual g x ∂μG) -
          (∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ χ ∂μDual -
            ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * g χ ∂μDual)‖ := by
        rw [hcc g hg_cont hg_supp]
        congr 1; ring
    _ ≤ ‖∫ x, star (h x) * lcaInvFourierTransform μDual φ x ∂μG -
            ∫ x, star (h x) * lcaInvFourierTransform μDual g x ∂μG‖ +
          ‖∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ χ ∂μDual -
            ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * g χ ∂μDual‖ :=
        norm_sub_le _ _
    _ ≤ C * δ + C * δ := add_le_add hL_err hR_err
    _ ≤ (C + 1) * δ + (C + 1) * δ := by
        have : C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        linarith
    _ = ε := by dsimp [δ]; field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]; ring

omit [CommGroup G] [MeasurableSpace (PontryaginDual G)] in
/-- If `F : C₀(G, ℂ)` and `u : Lp ℂ 2 μG` satisfy
`∫ x, star (h x) * F x ∂μG = ∫ x, star (h x) * u x ∂μG` for all compactly supported continuous
`h : G → ℂ`, then `F =ᵐ[μG] u`. Works on every locally compact Hausdorff space `G` with regular
measure `μG`, without second-countability or σ-finiteness. -/
private theorem ae_eq_of_integral_cc_eq
    [LocallyCompactSpace G] [T2Space G] [μG.Regular]
    (F : C₀(G, ℂ)) (u : Lp ℂ 2 μG)
    (hpair : ∀ h : G → ℂ, Continuous h → HasCompactSupport h →
      ∫ x, star (h x) * F x ∂μG = ∫ x, star (h x) * u x ∂μG) :
    (F : G → ℂ) =ᵐ[μG] u := by
  -- Step 1: On every compact set `K ⊆ G`, `F = u` a.e. on `K` (using a Urysohn bump `η ∈ C_c(G)`).
  have hcompact_ae : ∀ K : Set G, IsCompact K → ∀ᵐ x ∂μG, x ∈ K → F x = u x := by
    intro K hK
    obtain ⟨η, hη_one, -, hη_supp, hη_icc⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
    let ηF : G → ℂ := fun x ↦ (η x : ℂ) * F x
    have hηF_cont : Continuous ηF :=
      (Complex.continuous_ofReal.comp η.continuous).mul F.continuous
    have hηF_supp : HasCompactSupport ηF :=
      HasCompactSupport.mul_right (hη_supp.comp_left Complex.ofReal_zero)
    have hηF_mem : MemLp ηF 2 μG := hηF_cont.memLp_of_hasCompactSupport hηF_supp
    have hηu_mem : MemLp (fun x ↦ (η x : ℂ) * u x) 2 μG := by
      refine (Lp.memLp u).norm.mono'
        ((Complex.continuous_ofReal.comp η.continuous).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable u))
        (.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_icc x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη_icc x).2
    let w : Lp ℂ 2 μG := hηF_mem.toLp ηF - hηu_mem.toLp (fun x ↦ (η x : ℂ) * u x)
    have hw_ae : (w : G → ℂ) =ᵐ[μG] fun x ↦ (η x : ℂ) * (F x - u x) := by
      filter_upwards [Lp.coeFn_sub (hηF_mem.toLp ηF) (hηu_mem.toLp (fun x ↦ (η x : ℂ) * u x)),
        hηF_mem.coeFn_toLp, hηu_mem.coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      dsimp [ηF]
      ring
    -- Show `w` is orthogonal to every compactly supported continuous `h`, hence `w = 0`.
    have hw_orth : ∀ h : G → ℂ, (hh_cont : Continuous h) → (hh_supp : HasCompactSupport h) →
        ⟪(hh_cont.memLp_of_hasCompactSupport (p := 2) (μ := μG) hh_supp).toLp h, w⟫_ℂ = 0 := by
      intro h hh_cont hh_supp
      have hh_mem : MemLp h 2 μG := hh_cont.memLp_of_hasCompactSupport hh_supp
      rw [L2.inner_def]
      have hinner_eq : (fun x ↦ ⟪(hh_mem.toLp h) x, w x⟫_ℂ) =ᵐ[μG]
          fun x ↦ star ((η x : ℂ) * h x) * F x - star ((η x : ℂ) * h x) * u x := by
        filter_upwards [hh_mem.coeFn_toLp, hw_ae] with x hh hw
        rw [hh, hw, RCLike.inner_apply', star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [integral_congr_ae hinner_eq]
      have hηh_cont : Continuous (fun x ↦ (η x : ℂ) * h x) :=
        (Complex.continuous_ofReal.comp η.continuous).mul hh_cont
      have hηh_supp : HasCompactSupport (fun x ↦ (η x : ℂ) * h x) :=
        HasCompactSupport.mul_left hh_supp
      have hηh_star_supp : HasCompactSupport (fun x ↦ star ((η x : ℂ) * h x)) :=
        hηh_supp.comp_left (star_zero ℂ)
      have hIntF : Integrable (fun x ↦ star ((η x : ℂ) * h x) * F x) μG :=
        ((continuous_star.comp hηh_cont).mul F.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.mul_right hηh_star_supp)
      have hIntu : Integrable (fun x ↦ star ((η x : ℂ) * h x) * u x) μG :=
        ((continuous_star.comp hηh_cont).memLp_of_hasCompactSupport (p := 2)
          hηh_star_supp).integrable_mul (Lp.memLp u)
      rw [integral_sub hIntF hIntu, hpair _ hηh_cont hηh_supp, sub_self]
    have hw_zero : w = 0 := by
      have hdense : Dense {v : Lp ℂ 2 μG |
          ∃ h : G → ℂ, Continuous h ∧ HasCompactSupport h ∧ v =ᵐ[μG] h} :=
        Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
      have hinner_self : ⟪w, w⟫_ℂ = 0 := by
        refine eq_of_forall_dist_le fun ε hε ↦ ?_
        by_cases hw0 : ‖w‖ = 0
        · simp [norm_eq_zero.mp hw0, hε.le]
        · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
          obtain ⟨v, hv_dist, h, hh_cont, hh_supp, hvh⟩ :=
            Metric.dense_iff.mp hdense w (ε / ‖w‖) (div_pos hε hw_pos)
          have hv_eq :
              v = (hh_cont.memLp_of_hasCompactSupport (p := 2) (μ := μG) hh_supp).toLp h := by
            apply Lp.ext
            exact hvh.trans
              (hh_cont.memLp_of_hasCompactSupport (p := 2) (μ := μG) hh_supp).coeFn_toLp.symm
          have hv_orth : ⟪v, w⟫_ℂ = 0 := by
            rw [hv_eq]; exact hw_orth h hh_cont hh_supp
          rw [dist_zero_right]
          have hsub : ⟪w, w⟫_ℂ = ⟪w - v, w⟫_ℂ := by
            calc ⟪w, w⟫_ℂ = ⟪w, w⟫_ℂ - ⟪v, w⟫_ℂ := by rw [hv_orth, sub_zero]
              _ = ⟪w - v, w⟫_ℂ := (inner_sub_left w v w).symm
          rw [hsub]
          calc ‖⟪w - v, w⟫_ℂ‖
              ≤ ‖w - v‖ * ‖w‖ := norm_inner_le_norm (w - v) w
            _ = dist v w * ‖w‖ := by rw [dist_comm, dist_eq_norm]
            _ ≤ (ε / ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right hv_dist.le hw_pos.le
            _ = ε := div_mul_cancel₀ ε hw0
      exact inner_self_eq_zero.mp hinner_self
    filter_upwards [hw_ae, Lp.coeFn_zero ℂ 2 μG] with x hwx hz
    intro hxK
    have h0 : w x = 0 := by rw [hw_zero, hz]; rfl
    rw [h0] at hwx
    have hηx : (η x : ℂ) = 1 := by exact_mod_cast hη_one hxK
    rw [hηx, one_mul] at hwx
    exact sub_eq_zero.mp hwx.symm
  -- Step 2: Upgrade from compact sets to all of `G` via inner regularity of `μG`.
  -- Choose a measurable representative `u₀` of `u`.
  let u₀ : G → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu₀_ae : (u : G → ℂ) =ᵐ[μG] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hcompact_ae₀ : ∀ K : Set G, IsCompact K → ∀ᵐ x ∂μG, x ∈ K → F x = u₀ x := by
    intro K hK
    filter_upwards [hcompact_ae K hK, hu₀_ae] with x h1 h2 hxK
    exact (h1 hxK).trans h2
  -- Show `μG {x | F x ≠ u₀ x} = 0`.
  have hS_meas : MeasurableSet {x : G | F x ≠ u₀ x} :=
    (measurableSet_eq_fun F.continuous.measurable hu₀_meas).compl
  have hK_zero : ∀ K : Set G, IsCompact K → K ⊆ {x : G | F x ≠ u₀ x} → μG K = 0 := by
    intro K hK hKsub
    have hae : ∀ᵐ x ∂μG, x ∉ K := by
      filter_upwards [hcompact_ae₀ K hK] with x hx hxK
      exact hKsub hxK (hx hxK)
    simpa [ae_iff] using hae
  -- Cover `{F ≠ u₀}` by `⋃ n, {‖F x‖ ≥ 1/(n+1)}` (each compact) and `⋃ n, {‖u₀ x‖ ≥ 1/(n+1)}`
  -- (each measurable of finite measure).
  have hFn_zero : ∀ n : ℕ, μG ({x : G | 1 / ((n : ℝ) + 1) ≤ ‖F x‖} ∩ {x : G | F x ≠ u₀ x}) = 0 := by
    intro n
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hmem : {x : G | ‖F x‖ < c} ∈ cocompact G := by
      have hball : Metric.ball (0 : ℂ) c ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hc_pos
      have hpre := F.zero_at_infty' hball
      refine Filter.mem_of_superset hpre fun x hx ↦ ?_
      simpa [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨K₀, hK₀, hK₀sub⟩ := mem_cocompact.mp hmem
    have hKn_comp : IsCompact {x : G | c ≤ ‖F x‖} := by
      refine hK₀.of_isClosed_subset (isClosed_le continuous_const F.continuous.norm) fun x hx ↦ ?_
      by_contra hx0
      have hlt : ‖F x‖ < c := hK₀sub hx0
      have hge : c ≤ ‖F x‖ := hx
      linarith
    have hae : ∀ᵐ x ∂μG, x ∉ ({x : G | c ≤ ‖F x‖} ∩ {x : G | F x ≠ u₀ x}) := by
      filter_upwards [hcompact_ae₀ _ hKn_comp] with x hx hmemx
      exact hmemx.2 (hx hmemx.1)
    have hzero : μG {x : G | x ∈ ({x : G | c ≤ ‖F x‖} ∩ {x : G | F x ≠ u₀ x})} = 0 := by
      simpa only [ae_iff, not_not] using hae
    exact hzero
  have hun_zero : ∀ n : ℕ,
      μG ({x : G | 1 / ((n : ℝ) + 1) ≤ ‖u₀ x‖} ∩ {x : G | F x ≠ u₀ x}) = 0 := by
    intro n
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    set A : Set G := {x : G | c ≤ ‖u₀ x‖} ∩ {x : G | F x ≠ u₀ x}
    have hA_meas : MeasurableSet A :=
      (measurableSet_le measurable_const hu₀_meas.norm).inter hS_meas
    have hu₀_mem : MemLp u₀ 2 μG := (Lp.memLp u).ae_eq hu₀_ae
    have hA_lt : μG A < ∞ := by
      have hsq_int : Integrable (fun x ↦ ‖u₀ x‖ ^ 2) μG := by
        have hmul := hu₀_mem.norm.integrable_mul hu₀_mem.norm
        exact hmul.congr (.of_forall fun x ↦ (sq ‖u₀ x‖).symm)
      have hle := mul_meas_ge_le_lintegral₀ (μ := μG)
        (hu₀_meas.eNorm.pow_const 2).aemeasurable (ENNReal.ofReal (c ^ 2))
      have hsub : A ⊆ {x : G | ENNReal.ofReal (c ^ 2) ≤ ‖u₀ x‖ₑ ^ 2} := by
        intro x hx
        have hx1 : c ≤ ‖u₀ x‖ := hx.1
        have hsq : c ^ 2 ≤ ‖u₀ x‖ ^ 2 := by nlinarith
        change ENNReal.ofReal (c ^ 2) ≤ ‖u₀ x‖ₑ ^ 2
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hsq
      have hlin_lt : ∫⁻ x, ‖u₀ x‖ₑ ^ 2 ∂μG < ∞ := by
        have hlt := hsq_int.hasFiniteIntegral
        rw [HasFiniteIntegral] at hlt
        refine (le_of_eq ?_).trans_lt hlt
        refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _)]
      have hmul_lt : ENNReal.ofReal (c ^ 2) * μG A < ∞ := by
        calc ENNReal.ofReal (c ^ 2) * μG A
            ≤ ENNReal.ofReal (c ^ 2) * μG {x : G | ENNReal.ofReal (c ^ 2) ≤ ‖u₀ x‖ₑ ^ 2} :=
              mul_le_mul_right (measure_mono hsub) _
          _ ≤ ∫⁻ x, ‖u₀ x‖ₑ ^ 2 ∂μG := hle
          _ < ∞ := hlin_lt
      have hc2_ne : ENNReal.ofReal (c ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_pos)).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc2_ne] at hmul_lt
      exact lt_irrefl ∞ hmul_lt
    rw [hA_meas.measure_eq_iSup_isCompact_of_ne_top hA_lt.ne]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKA hK
    exact hK_zero K hK (hKA.trans Set.inter_subset_right)
  have hcover : {x : G | F x ≠ u₀ x} ⊆
      (⋃ n : ℕ, {x : G | 1 / ((n : ℝ) + 1) ≤ ‖F x‖} ∩ {x : G | F x ≠ u₀ x}) ∪
      (⋃ n : ℕ, {x : G | 1 / ((n : ℝ) + 1) ≤ ‖u₀ x‖} ∩ {x : G | F x ≠ u₀ x}) := by
    intro x hx
    by_cases hFx : F x = 0
    · have hu0 : u₀ x ≠ 0 := by intro h0; exact hx (hFx.trans h0.symm)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hu0)
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, hn.le, hx⟩)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hFx)
      exact Or.inl (Set.mem_iUnion.mpr ⟨n, hn.le, hx⟩)
  have hS_zero : μG {x : G | F x ≠ u₀ x} = 0 := by
    refine measure_mono_null hcover ?_
    refine measure_union_null ?_ ?_
    · exact measure_iUnion_null hFn_zero
    · exact measure_iUnion_null hun_zero
  have hF_ae_u₀ : (F : G → ℂ) =ᵐ[μG] u₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hS_zero
  exact hF_ae_u₀.trans hu₀_ae.symm

/-- **Fourier Inversion Theorem** for `u ∈ L^2(G, μG)` whose Plancherel transform belongs to
`L^1(Ĝ, μDual)`: the continuous vanishing-at-infinity inverse Fourier transform
`hPl.invFourierC0 ((memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u))` agrees
almost everywhere with `u`. -/
theorem invFourierC0_ae_eq_of_mem_l2
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    (u : Lp ℂ 2 μG) (hInt : Integrable (hPl.fourierEquiv u) μDual) :
    (hPl.invFourierC0 ((memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u)) :
      G → ℂ) =ᵐ[μG] u := by
  let φ1 : Lp ℂ 1 μDual := (memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u)
  refine ae_eq_of_integral_cc_eq (hPl.invFourierC0 φ1) u fun h hh_cont hh_supp ↦ ?_
  have hL : ∫ x, star (h x) * (hPl.invFourierC0 φ1 x) ∂μG =
      ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ1 χ ∂μDual :=
    integral_conj_mul_lcaInvFourierTransform hh_cont hh_supp
      (memLp_one_iff_integrable.mp (Lp.memLp φ1))
  have hφ1_ae : (φ1 : PontryaginDual G → ℂ) =ᵐ[μDual] hPl.fourierEquiv u :=
    (memLp_one_iff_integrable.mpr hInt).coeFn_toLp
  have hh_mem : MemLp h 2 μG := hh_cont.memLp_of_hasCompactSupport hh_supp
  have hhat_ae : (hPl.fourierEquiv (hh_mem.toLp h) : PontryaginDual G → ℂ) =ᵐ[μDual]
      PontryaginDual.l1FourierTransform μG h :=
    hPl.fourierEquiv_continuous_hasCompactSupport_ae hh_cont hh_supp
  have hR : ∫ χ, star (PontryaginDual.l1FourierTransform μG h χ) * φ1 χ ∂μDual =
      ⟪hPl.fourierEquiv (hh_mem.toLp h), hPl.fourierEquiv u⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hhat_ae, hφ1_ae] with χ h1 h2
    rw [h1, h2, RCLike.inner_apply', RCLike.star_def]
  have hParseval : ⟪hPl.fourierEquiv (hh_mem.toLp h), hPl.fourierEquiv u⟫_ℂ =
      ⟪hh_mem.toLp h, u⟫_ℂ :=
    hPl.fourierEquiv.inner_map_map (hh_mem.toLp h) u
  have hU : ⟪hh_mem.toLp h, u⟫_ℂ = ∫ x, star (h x) * u x ∂μG := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply', RCLike.star_def]
  rw [hL, hR, hParseval, hU]

/-- **Unique continuous vanishing-at-infinity representative**: every `u ∈ L^2(G, μG)` whose
Plancherel transform belongs to `L^1(Ĝ, μDual)` has a unique representative `F ∈ C₀(G, ℂ)` with
`(F : G → ℂ) =ᵐ[μG] u`, given explicitly by `hPl.invFourierC0`. -/
theorem existsUnique_c0_rep_of_integrable_fourier
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    (u : Lp ℂ 2 μG) (hInt : Integrable (hPl.fourierEquiv u) μDual) :
    ∃! F : C₀(G, ℂ), (F : G → ℂ) =ᵐ[μG] u := by
  refine ⟨hPl.invFourierC0 ((memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u)),
    hPl.invFourierC0_ae_eq_of_mem_l2 u hInt, ?_⟩
  intro F hF
  ext x
  have hae : (F : G → ℂ) =ᵐ[μG]
      hPl.invFourierC0 ((memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u)) :=
    hF.trans (hPl.invFourierC0_ae_eq_of_mem_l2 u hInt).symm
  exact congr_fun ((F.continuous.ae_eq_iff_eq μG
    (hPl.invFourierC0 _).continuous).mp hae) x

/-- Injectivity of `invFourierC0CLM` on `L^1(Ĝ, μDual) ∩ L^2(Ĝ, μDual)`. -/
theorem invFourierC0CLM_inj_on_l2
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [μG.IsHaarMeasure] [μG.Regular]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {φ₁ φ₂ : Lp ℂ 2 μDual}
    (h1 : Integrable φ₁ μDual) (h2 : Integrable φ₂ μDual)
    (heq : hPl.invFourierC0CLM ((memLp_one_iff_integrable.mpr h1).toLp φ₁) =
      hPl.invFourierC0CLM ((memLp_one_iff_integrable.mpr h2).toLp φ₂)) :
    φ₁ = φ₂ := by
  let u₁ : Lp ℂ 2 μG := hPl.fourierEquiv.symm φ₁
  let u₂ : Lp ℂ 2 μG := hPl.fourierEquiv.symm φ₂
  have h1' : Integrable (hPl.fourierEquiv u₁) μDual := by
    simpa [u₁] using h1
  have h2' : Integrable (hPl.fourierEquiv u₂) μDual := by
    simpa [u₂] using h2
  have hae1 := hPl.invFourierC0_ae_eq_of_mem_l2 u₁ h1'
  have hae2 := hPl.invFourierC0_ae_eq_of_mem_l2 u₂ h2'
  have hF_eq : hPl.invFourierC0 ((memLp_one_iff_integrable.mpr h1').toLp (hPl.fourierEquiv u₁)) =
      hPl.invFourierC0 ((memLp_one_iff_integrable.mpr h2').toLp (hPl.fourierEquiv u₂)) := by
    have he1 : (memLp_one_iff_integrable.mpr h1').toLp (hPl.fourierEquiv u₁) =
        (memLp_one_iff_integrable.mpr h1).toLp φ₁ := by
      apply Lp.ext
      refine (memLp_one_iff_integrable.mpr h1').coeFn_toLp.trans ?_
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (memLp_one_iff_integrable.mpr h1).coeFn_toLp.symm
    have he2 : (memLp_one_iff_integrable.mpr h2').toLp (hPl.fourierEquiv u₂) =
        (memLp_one_iff_integrable.mpr h2).toLp φ₂ := by
      apply Lp.ext
      refine (memLp_one_iff_integrable.mpr h2').coeFn_toLp.trans ?_
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (memLp_one_iff_integrable.mpr h2).coeFn_toLp.symm
    rw [he1, he2]
    exact heq
  have hu_eq : u₁ = u₂ := by
    apply Lp.ext
    refine hae1.symm.trans ?_
    rw [hF_eq]
    exact hae2
  exact hPl.fourierEquiv.symm.injective hu_eq

end IsPlancherelMeasure

end Plancherel

end MeasureTheory
