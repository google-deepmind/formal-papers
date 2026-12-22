module

public import PaperLib.Analysis.Fourier.NazarovJaming.MeasureProduct
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Isometric Fourier Equivariance, Projected Diameter, and Polar Line-Section Bounds

This module supplies the geometric and analytic preliminaries for Jaming's mean-width directional
slicing proof of the higher-dimensional Nazarov–Jaming uncertainty principle:

* Equivariance of `Lp.fourierTransformₗᵢ` under linear isometry equivalences, Fourier involution
  `𝓕 (𝓕 f) = f ∘ (-·)` on `L²(E; ℂ)`, and the 1D real Nazarov–Jaming inequality.
* Lower semicontinuity and Borel measurability of the projected diameter
  `u ↦ Metric.ediam ((⟪u, ·⟫) '' S)` together with measurable interval enclosure of equal volume.
* 1D radial rearrangement and the polar-coordinate moment bound for line-section lengths
  `t ↦ x + t • u ∈ A` averaged over the uniform probability measure on the unit sphere.

## References

* F. L. Nazarov, *Local estimates for exponential polynomials and their applications to
  inequalities of the uncertainty principle type*, Algebra i Analiz **5** (1993), no. 4, 3–66.
* P. Jaming, *Nazarov's uncertainty principles in higher dimension*, J. Approx. Theory **149**
  (2007), no. 1, 30–41. DOI: `10.1016/j.jat.2007.04.005`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace PaperLib

/-! ### Section 1: Fourier equivariance under linear isometries and 1D real Nazarov–Jaming -/

section IsometricFourier

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma norm_sq_Lp_eq_integral_gen (f : Lp (α := E) ℂ 2 volume) :
    ‖f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

/-- `Lp.fourierTransformₗᵢ` commutes with pullback along a linear isometry equivalence. -/
lemma Lp_fourierTransform_comp_linearIsometry (e : E ≃ₗᵢ[ℝ] F)
    (g : Lp (α := F) ℂ 2 volume) :
    Lp.fourierTransformₗᵢ E ℂ (Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving g) =
      Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving (Lp.fourierTransformₗᵢ F ℂ g) := by
  let p : Lp (α := F) ℂ 2 volume → Prop := fun h ↦
    Lp.fourierTransformₗᵢ E ℂ (Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving h) =
      Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving (Lp.fourierTransformₗᵢ F ℂ h)
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g ?_ fun φ ↦ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ E ℂ).continuous.comp
        (Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving).continuous
    · exact (Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving).continuous.comp
        (Lp.fourierTransformₗᵢ F ℂ).continuous
  · dsimp only [p]
    change Lp.fourierTransformₗᵢ E ℂ
        (Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving (φ.toLp 2 volume)) =
      Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving
        (Lp.fourierTransformₗᵢ F ℂ (φ.toLp 2 volume))
    have hcomp_ae :
        (⇑(Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving (φ.toLp 2 volume)) : E → ℂ) =ᵐ[volume]
          fun x ↦ φ (e x) := by
      have h1 := Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) e.measurePreserving
      have h2 := e.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp (p := 2) two_ne_zero volume)
      exact h1.trans h2
    have hφe_int : Integrable (fun x : E ↦ φ (e x)) volume :=
      e.measurePreserving.integrable_comp_of_integrable φ.integrable
    have hφe_memLp : MemLp (fun x : E ↦ φ (e x)) 2 volume :=
      (φ.memLp 2 two_ne_zero volume).comp_measurePreserving e.measurePreserving
    have hlhs_eq :
        Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving (φ.toLp 2 volume) =
          hφe_memLp.toLp (fun x ↦ φ (e x)) := by
      refine Lp.ext (hcomp_ae.trans hφe_memLp.coeFn_toLp.symm)
    have hlhs_ae :
        (⇑(Lp.fourierTransformₗᵢ E ℂ
          (Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving (φ.toLp 2 volume))) : E → ℂ)
          =ᵐ[volume] 𝓕 (fun x : E ↦ φ (e x)) := by
      rw [hlhs_eq]
      exact hφe_int.coeFn_fourier_toLp hφe_memLp
    have hrhs_ae :
        (⇑(Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving
          (Lp.fourierTransformₗᵢ F ℂ (φ.toLp 2 volume))) : E → ℂ)
          =ᵐ[volume] fun x : E ↦ (𝓕 (φ : F → ℂ)) (e x) := by
      have hsch : Lp.fourierTransformₗᵢ F ℂ (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume :=
        SchwartzMap.toLp_fourier_eq (E := F) (F := ℂ) φ
      rw [hsch]
      have h1 := Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 volume) e.measurePreserving
      have h2 := e.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)
      refine (h1.trans h2).trans (Eventually.of_forall fun x ↦ ?_)
      exact congrFun (SchwartzMap.fourier_coe φ) (e x)
    refine Lp.ext ?_
    filter_upwards [hlhs_ae, hrhs_ae] with x h1 h2
    rw [h1, h2]
    exact Real.fourier_comp_linearIsometry e (φ : F → ℂ) x

/-- Fourier involution on `L²(E; ℂ)`: `𝓕 (𝓕 f) = f ∘ (-·)`. -/
lemma Lp_fourierTransform_fourierTransform (f : Lp (α := E) ℂ 2 volume) :
    Lp.fourierTransformₗᵢ E ℂ (Lp.fourierTransformₗᵢ E ℂ f) =
      Lp.compMeasurePreservingₗᵢ ℂ (- ·)
        (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving f := by
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let p : Lp (α := E) ℂ 2 volume → Prop := fun h ↦
    Lp.fourierTransformₗᵢ E ℂ (Lp.fourierTransformₗᵢ E ℂ h) =
      Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving h
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ E ℂ).continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous
    · exact (Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving).continuous
  · dsimp only [p]
    change Lp.fourierTransformₗᵢ E ℂ (Lp.fourierTransformₗᵢ E ℂ (φ.toLp 2 volume)) =
      Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving (φ.toLp 2 volume)
    have h1 : Lp.fourierTransformₗᵢ E ℂ (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq (E := E) (F := ℂ) φ
    have h2 : Lp.fourierTransformₗᵢ E ℂ ((𝓕 φ).toLp 2 volume) = (𝓕 (𝓕 φ)).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq (E := E) (F := ℂ) (𝓕 φ)
    rw [h1, h2]
    refine Lp.ext ?_
    have hlhs := (𝓕 (𝓕 φ)).coeFn_toLp (p := 2) two_ne_zero volume
    have hrhs :
        (⇑(Lp.compMeasurePreservingₗᵢ ℂ (- ·) negE.measurePreserving (φ.toLp 2 volume)) : E → ℂ)
          =ᵐ[volume] fun x ↦ φ (-x) :=
      (Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) negE.measurePreserving).trans
        (negE.measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp (p := 2) two_ne_zero volume))
    filter_upwards [hlhs, hrhs] with x hx1 hx2
    rw [hx1, hx2]
    have hinv : ((𝓕 (𝓕 φ) : SchwartzMap E ℂ) : E → ℂ) x =
        ((𝓕⁻ (𝓕 φ) : SchwartzMap E ℂ) : E → ℂ) (-x) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
        neg_neg]
    rw [hinv]
    have hpair : 𝓕⁻ (𝓕 φ) = φ := FourierTransform.fourierInv_fourier_eq φ
    rw [hpair]

/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
private def realEquivEuclidean1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' t := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

/-- **One-sided 1D Nazarov–Jaming inequality on `ℝ`**: transferred from
`nazarov_jaming_one_sided_euclidean` (`d = 1`) via `realEquivEuclidean1`. -/
theorem nazarov_jaming_one_sided_real :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set ℝ},
        MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ → volume B ≠ ⊤ →
        ∀ f : Lp (α := ℝ) ℂ 2 volume,
          (∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ = 0) →
          ∫ x : ℝ, ‖f x‖ ^ 2 ≤
            C * Real.exp (C * (volume A * volume B).toReal) *
              ∫ x in Aᶜ, ‖f x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := nazarov_jaming_one_sided_euclidean (d := 1) one_pos
  refine ⟨C, hC, fun {A B} hA_meas hB_meas hA_fin hB_fin f hB_supp ↦ ?_⟩
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := realEquivEuclidean1
  have hmp_symm : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hemb_symm : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  let A1 : Set (EuclideanSpace ℝ (Fin 1)) := e.symm ⁻¹' A
  let B1 : Set (EuclideanSpace ℝ (Fin 1)) := e.symm ⁻¹' B
  have hA1_meas : MeasurableSet A1 := hA_meas.preimage e.symm.continuous.measurable
  have hB1_meas : MeasurableSet B1 := hB_meas.preimage e.symm.continuous.measurable
  have hA1_vol : volume A1 = volume A := hmp_symm.measure_preimage hA_meas.nullMeasurableSet
  have hB1_vol : volume B1 = volume B := hmp_symm.measure_preimage hB_meas.nullMeasurableSet
  let f1 : Lp (α := EuclideanSpace ℝ (Fin 1)) ℂ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp_symm f
  have hB1_supp : ∀ᵐ ξ ∂volume, ξ ∉ B1 → (Lp.fourierTransformₗᵢ _ ℂ f1) ξ = 0 := by
    have hcomm := Lp_fourierTransform_comp_linearIsometry e.symm f
    rw [hcomm]
    have hae1 :
        (⇑(Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp_symm (Lp.fourierTransformₗᵢ ℝ ℂ f)) : _ → ℂ)
          =ᵐ[volume] fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f) (e.symm ξ) :=
      Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ ℝ ℂ f) hmp_symm
    have hae2 := hmp_symm.quasiMeasurePreserving.ae hB_supp
    filter_upwards [hae1, hae2] with ξ hξ1 hξ2 hnot
    rw [hξ1]
    exact hξ2 hnot
  have hineq := hbound hA1_meas hB1_meas (by rwa [hA1_vol]) (by rwa [hB1_vol]) f1 hB1_supp
  rw [hA1_vol, hB1_vol] at hineq
  have hlhs_eq : ∫ x, ‖f1 x‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [← norm_sq_Lp_eq_integral_gen f1, ← norm_sq_Lp_eq_integral_gen f]
    simp [f1]
  have hrhs_eq : ∫ x in A1ᶜ, ‖f1 x‖ ^ 2 = ∫ x in Aᶜ, ‖f x‖ ^ 2 := by
    have hae : (⇑f1 : _ → ℂ) =ᵐ[volume] fun x ↦ f (e.symm x) :=
      Lp.coeFn_compMeasurePreserving f hmp_symm
    have h1 : ∫ x in A1ᶜ, ‖f1 x‖ ^ 2 = ∫ x in A1ᶜ, ‖f (e.symm x)‖ ^ 2 :=
      setIntegral_congr_ae hA1_meas.compl (by filter_upwards [hae] with x hx _; rw [hx])
    rw [h1]
    have hpre : A1ᶜ = e.symm ⁻¹' Aᶜ := rfl
    rw [hpre]
    exact hmp_symm.setIntegral_preimage_emb hemb_symm (fun y : ℝ ↦ ‖f y‖ ^ 2) Aᶜ
  rwa [hlhs_eq, hrhs_eq] at hineq

end IsometricFourier

/-! ### Section 2: Projected `ediam` measurability and interval enclosure -/

section ProjectedDiam

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For any subset `S : Set E`, the projected diameter `u ↦ Metric.ediam ((⟪u, ·⟫) '' S)` is
lower semicontinuous on the unit sphere. -/
private lemma lowerSemicontinuous_ediam_proj (S : Set E) :
    LowerSemicontinuous (fun u : sphere (0 : E) 1 ↦
      Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S)) := by
  have heq : (fun u : sphere (0 : E) 1 ↦ Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S)) =
      fun u ↦ ⨆ x ∈ S, ⨆ y ∈ S, edist ⟪u.val, x⟫_ℝ ⟪u.val, y⟫_ℝ := by
    ext u
    refine le_antisymm ?_ ?_
    · rw [Metric.ediam_le_iff]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
    · refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
      exact Metric.edist_le_ediam_of_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [heq]
  refine lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun _ ↦
    lowerSemicontinuous_iSup fun y ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ edist ⟪u.val, x⟫_ℝ ⟪u.val, y⟫_ℝ) :=
    Continuous.edist ((continuous_subtypeVal).inner continuous_const)
      ((continuous_subtypeVal).inner continuous_const)
  exact hcont.lowerSemicontinuous

/-- For any subset `S : Set E`, the projected diameter `u ↦ Metric.ediam ((⟪u, ·⟫) '' S)` is
Borel measurable on the unit sphere. -/
lemma measurable_ediam_proj (S : Set E) :
    Measurable (fun u : sphere (0 : E) 1 ↦
      Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S)) :=
  (lowerSemicontinuous_ediam_proj S).measurable

/-- Any subset `S : Set ℝ` of finite `ediam` is contained in a measurable set `I` with
`volume I = Metric.ediam S`. -/
lemma exists_measurable_superset_volume_eq_ediam (S : Set ℝ) (hfin : Metric.ediam S ≠ ⊤) :
    ∃ I : Set ℝ, MeasurableSet I ∧ S ⊆ I ∧ volume I = Metric.ediam S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, MeasurableSet.empty, Subset.rfl, by simp⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    have hdist_x₀ : ∀ x ∈ S, |x - x₀| ≤ (Metric.ediam S).toReal := fun x hx ↦ by
      have h1 : edist x x₀ ≤ Metric.ediam S := Metric.edist_le_ediam_of_mem hx hx₀
      have h2 := ENNReal.toReal_mono hfin h1
      rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at h2
    have hbelow : BddBelow S := ⟨x₀ - (Metric.ediam S).toReal, fun x hx ↦ by
      have := (abs_sub_le_iff.mp (hdist_x₀ x hx)).2; linarith⟩
    have habove : BddAbove S := ⟨x₀ + (Metric.ediam S).toReal, fun x hx ↦ by
      have := (abs_sub_le_iff.mp (hdist_x₀ x hx)).1; linarith⟩
    refine ⟨Set.Icc (sInf S) (sSup S), measurableSet_Icc,
      fun x hx ↦ ⟨csInf_le hbelow hx, le_csSup habove hx⟩, ?_⟩
    rw [Real.volume_Icc]
    refine le_antisymm ?_ ?_
    · have hle : sSup S - sInf S ≤ (Metric.ediam S).toReal := by
        have hstep : ∀ b ∈ S, sSup S - (Metric.ediam S).toReal ≤ b := by
          intro b hb
          rw [sub_le_iff_le_add']
          refine csSup_le ⟨x₀, hx₀⟩ fun a ha ↦ ?_
          have hdist : a - b ≤ (Metric.ediam S).toReal := by
            have h1 : edist a b ≤ Metric.ediam S := Metric.edist_le_ediam_of_mem ha hb
            have h2 := ENNReal.toReal_mono hfin h1
            rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at h2
            exact (le_abs_self (a - b)).trans h2
          linarith
        have hinf : sSup S - (Metric.ediam S).toReal ≤ sInf S := le_csInf ⟨x₀, hx₀⟩ hstep
        linarith
      exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal_le)
    · rw [Metric.ediam_le_iff]
      intro a ha b hb
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha1 := csInf_le hbelow ha
      have ha2 := le_csSup habove ha
      have hb1 := csInf_le hbelow hb
      have hb2 := le_csSup habove hb
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end ProjectedDiam

/-! ### Section 3: Radial rearrangement and polar-coordinate line-section moment bound -/

section PolarLineSection

/-- **1D radial rearrangement inequality** in `ℝ≥0∞`: for `1 ≤ d` and any measurable `S ⊆ Ioi 0`,
`volume S ^ d ≤ d * ∫⁻ r in S, ofReal (r ^ (d - 1))`. -/
private lemma volume_pow_le_lintegral_radial {d : ℕ} (hd : 1 ≤ d) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi (0 : ℝ)) :
    volume S ^ d ≤ (d : ℝ≥0∞) * ∫⁻ r in S, ENNReal.ofReal (r ^ (d - 1)) := by
  -- First prove for finite-measure sets
  have hfin_case : ∀ {T : Set ℝ}, MeasurableSet T → T ⊆ Set.Ioi (0 : ℝ) → volume T ≠ ⊤ →
      volume T ^ d ≤ (d : ℝ≥0∞) * ∫⁻ r in T, ENNReal.ofReal (r ^ (d - 1)) := by
    intro T hT_meas hT_pos hT_fin
    let L : ℝ := (volume T).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hIoc_vol : volume (Set.Ioc (0 : ℝ) L) = volume T := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hT_fin]
    have hdiff_eq : volume (Set.Ioc (0 : ℝ) L \ T) = volume (T \ Set.Ioc (0 : ℝ) L) := by
      have hfin_inter : volume (T ∩ Set.Ioc (0 : ℝ) L) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt hT_fin.lt_top).ne
      have h1 : volume (Set.Ioc (0 : ℝ) L \ T) + volume (T ∩ Set.Ioc (0 : ℝ) L) =
          volume (Set.Ioc (0 : ℝ) L) := by
        rw [Set.inter_comm, measure_sdiff_add_inter (Set.Ioc (0 : ℝ) L) hT_meas]
      have h2 : volume (T \ Set.Ioc (0 : ℝ) L) + volume (T ∩ Set.Ioc (0 : ℝ) L) = volume T :=
        measure_sdiff_add_inter T measurableSet_Ioc
      rw [hIoc_vol] at h1
      exact (ENNReal.add_left_inj hfin_inter).mp (h1.trans h2.symm)
    have hdiff_le :
        ∫⁻ r in Set.Ioc (0 : ℝ) L \ T, ENNReal.ofReal (r ^ (d - 1)) ≤
        ∫⁻ r in T \ Set.Ioc (0 : ℝ) L, ENNReal.ofReal (r ^ (d - 1)) := by
      calc
        ∫⁻ r in Set.Ioc (0 : ℝ) L \ T, ENNReal.ofReal (r ^ (d - 1))
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) L \ T, ENNReal.ofReal (L ^ (d - 1)) := by
            refine setLIntegral_mono' (measurableSet_Ioc.diff hT_meas) fun r hr ↦ ?_
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.1.le hr.1.2 _)
        _ = ENNReal.ofReal (L ^ (d - 1)) * volume (Set.Ioc (0 : ℝ) L \ T) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (L ^ (d - 1)) * volume (T \ Set.Ioc (0 : ℝ) L) := by rw [hdiff_eq]
        _ = ∫⁻ _ in T \ Set.Ioc (0 : ℝ) L, ENNReal.ofReal (L ^ (d - 1)) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in T \ Set.Ioc (0 : ℝ) L, ENNReal.ofReal (r ^ (d - 1)) := by
            refine setLIntegral_mono' (hT_meas.diff measurableSet_Ioc) fun r hr ↦ ?_
            have hr_pos : 0 < r := hT_pos hr.1
            have hL_le_r : L ≤ r := by
              by_contra hlt
              push Not at hlt
              exact hr.2 ⟨hr_pos, hlt.le⟩
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hL_nn hL_le_r _)
    have hIoc_le_T :
        ∫⁻ r in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (r ^ (d - 1)) ≤
        ∫⁻ r in T, ENNReal.ofReal (r ^ (d - 1)) := by
      have hsplit1 : Set.Ioc (0 : ℝ) L = (T ∩ Set.Ioc (0 : ℝ) L) ∪ (Set.Ioc (0 : ℝ) L \ T) := by
        ext r; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      have hsplit2 : T = (T ∩ Set.Ioc (0 : ℝ) L) ∪ (T \ Set.Ioc (0 : ℝ) L) := by
        ext r; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      have hd1 : Disjoint (T ∩ Set.Ioc (0 : ℝ) L) (Set.Ioc (0 : ℝ) L \ T) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
      have hd2 : Disjoint (T ∩ Set.Ioc (0 : ℝ) L) (T \ Set.Ioc (0 : ℝ) L) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      conv_lhs => rw [hsplit1]
      conv_rhs => rw [hsplit2]
      rw [lintegral_union (measurableSet_Ioc.diff hT_meas) hd1,
        lintegral_union (hT_meas.diff measurableSet_Ioc) hd2]
      exact add_le_add_right hdiff_le _
    -- Evaluate the integral on Ioc 0 L
    have hIoc_eval :
        (d : ℝ≥0∞) * ∫⁻ r in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (r ^ (d - 1)) = volume T ^ d := by
      have hint : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1)) (Set.Ioc 0 L) volume :=
        (continuous_pow (d - 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ pow_nonneg hr.1.le _)]
      rw [← intervalIntegral.integral_of_le hL_nn, integral_pow]
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
      have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd_eq
      rw [hd_eq, hd_cast, zero_pow (by omega), sub_zero]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd_pos.le,
        mul_div_cancel₀ _ hd_pos.ne', ENNReal.ofReal_pow hL_nn, ENNReal.ofReal_toReal hT_fin]
    rw [← hIoc_eval]
    exact mul_le_mul_right hIoc_le_T _
  -- Extend from finite-measure subsets to general S ⊆ Ioi 0 by monotone exhaustion
  let Sn : ℕ → Set ℝ := fun n ↦ S ∩ Set.Ioc (0 : ℝ) (n : ℝ)
  have hSn_mono : Monotone Sn := fun m n hmn ↦
    Set.inter_subset_inter_right S (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn))
  have hSn_union : (⋃ n : ℕ, Sn n) = S := by
    ext r
    simp only [Sn, mem_iUnion, mem_inter_iff, mem_Ioc]
    constructor
    · rintro ⟨_, hr, _⟩; exact hr
    · intro hr; exact ⟨⌈r⌉₊, hr, hS_pos hr, Nat.le_ceil r⟩
  have hsup : ⨆ n : ℕ, volume (Sn n) ^ d = volume S ^ d := by
    have hcont : Continuous (fun x : ℝ≥0∞ ↦ x ^ (d : ℝ)) := ENNReal.continuous_rpow_const
    have htend : Tendsto (fun n ↦ volume (Sn n)) atTop (𝓝 (volume S)) := by
      rw [← hSn_union]
      exact tendsto_measure_iUnion_atTop hSn_mono
    have htend_pow : Tendsto (fun n ↦ volume (Sn n) ^ d) atTop (𝓝 (volume S ^ d)) := by
      simpa only [Function.comp_def, ENNReal.rpow_natCast] using (hcont.tendsto _).comp htend
    have hmono_pow : Monotone (fun n ↦ volume (Sn n) ^ d) := fun m n hmn ↦
      pow_le_pow_left (measure_mono (hSn_mono hmn)) d
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_pow) htend_pow
  rw [← hsup]
  refine iSup_le fun n ↦ ?_
  have hfin_n : volume (Sn n) ≠ ⊤ := by
    refine ((measure_mono Set.inter_subset_right).trans_lt ?_).ne
    rw [Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  refine (hfin_case (hS_meas.inter measurableSet_Ioc)
    (Set.inter_subset_left.trans hS_pos) hfin_n).trans ?_
  exact mul_le_mul_right (lintegral_mono_set Set.inter_subset_left) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 1D Lebesgue length of the line section `{t : ℝ | x + t • u ∈ A}`. -/
def lineSectionLen (A : Set E) (x : E) (u : sphere (0 : E) 1) : ℝ≥0∞ :=
  volume {t : ℝ | x + t • u.val ∈ A}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `lineSectionLen`. -/
lemma lineSectionLen_def (A : Set E) (x : E) (u : sphere (0 : E) 1) :
    lineSectionLen A x u = volume {t : ℝ | x + t • u.val ∈ A} := by
  rw [lineSectionLen]

/-- 1D Lebesgue length of the half-line section `{r : ℝ | 0 < r ∧ x + r • u ∈ A}`. -/
private def rayLen (A : Set E) (x : E) (u : sphere (0 : E) 1) : ℝ≥0∞ :=
  volume {r : ℝ | 0 < r ∧ x + r • u.val ∈ A}

private lemma lineSectionLen_eq_lintegral {A : Set E} (hA : MeasurableSet A) (x : E)
    (u : sphere (0 : E) 1) :
    lineSectionLen A x u = ∫⁻ t : ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + t • u.val) := by
  unfold lineSectionLen
  have hmeas : MeasurableSet {t : ℝ | x + t • u.val ∈ A} :=
    hA.preimage (measurable_const.add (measurable_id.smul_const u.val))
  have hind : (fun t : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + t • u.val)) =
      {t : ℝ | x + t • u.val ∈ A}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext t; by_cases ht : x + t • u.val ∈ A <;> simp [ht]
  rw [hind, lintegral_indicator hmeas, setLIntegral_const, one_mul]

lemma measurable_lineSectionLen {A : Set E} (hA : MeasurableSet A) :
    Measurable (fun p : E × sphere (0 : E) 1 ↦ lineSectionLen A p.1 p.2) := by
  have heq : (fun p : E × sphere (0 : E) 1 ↦ lineSectionLen A p.1 p.2) =
      fun p ↦ ∫⁻ t : ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + t • p.2.val) := by
    ext ⟨x, u⟩; exact lineSectionLen_eq_lintegral hA x u
  rw [heq]
  have hmap : Measurable (fun q : (E × sphere (0 : E) 1) × ℝ ↦ q.1.1 + q.2 • q.1.2.val) :=
    (measurable_fst.comp measurable_fst).add
      (measurable_snd.smul (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)))
  exact ((measurable_const.indicator hA).comp hmap).lintegral_prod_right'

private lemma rayLen_eq_lintegral {A : Set E} (hA : MeasurableSet A) (x : E)
    (u : sphere (0 : E) 1) :
    rayLen A x u =
      ∫⁻ r in Set.Ioi (0 : ℝ), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r • u.val) := by
  unfold rayLen
  have hmeas : MeasurableSet {r : ℝ | x + r • u.val ∈ A} :=
    hA.preimage (measurable_const.add (measurable_id.smul_const u.val))
  have hset :
      {r : ℝ | 0 < r ∧ x + r • u.val ∈ A} = {r : ℝ | x + r • u.val ∈ A} ∩ Set.Ioi 0 := by
    ext r; simp [and_comm]
  have hind : (fun r : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r • u.val)) =
      {r : ℝ | x + r • u.val ∈ A}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext r; by_cases hr : x + r • u.val ∈ A <;> simp [hr]
  rw [hset, hind, lintegral_indicator hmeas, Measure.restrict_restrict hmeas,
    setLIntegral_const, one_mul]

private lemma measurable_rayLen {A : Set E} (hA : MeasurableSet A) (x : E) :
    Measurable (fun u : sphere (0 : E) 1 ↦ rayLen A x u) := by
  have heq : (fun u : sphere (0 : E) 1 ↦ rayLen A x u) =
      fun u ↦ ∫⁻ r in Set.Ioi (0 : ℝ), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r • u.val) := by
    ext u; exact rayLen_eq_lintegral hA x u
  rw [heq]
  have hmap : Measurable (fun q : sphere (0 : E) 1 × ℝ ↦ x + q.2 • q.1.val) :=
    measurable_const.add (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst))
  exact ((measurable_const.indicator hA).comp hmap).lintegral_prod_right'

private lemma lineSectionLen_eq_rayLen_add_neg {A : Set E} (hA : MeasurableSet A) (x : E)
    (u : sphere (0 : E) 1) :
    lineSectionLen A x u = rayLen A x u + rayLen A x ⟨-u.val, by simp⟩ := by
  unfold lineSectionLen rayLen
  let Spos : Set ℝ := {r : ℝ | 0 < r ∧ x + r • u.val ∈ A}
  let Sneg : Set ℝ := {r : ℝ | r < 0 ∧ x + r • u.val ∈ A}
  let Szero : Set ℝ := {r : ℝ | r = 0 ∧ x + r • u.val ∈ A}
  have hmeas_pre : MeasurableSet {t : ℝ | x + t • u.val ∈ A} :=
    hA.preimage (measurable_const.add (measurable_id.smul_const u.val))
  have hSpos_meas : MeasurableSet Spos := measurableSet_Ioi.inter hmeas_pre
  have hSneg_meas : MeasurableSet Sneg := measurableSet_Iio.inter hmeas_pre
  have hSzero_zero : volume Szero = 0 :=
    measure_mono_null (fun r (hr : r ∈ Szero) ↦ Set.mem_singleton_iff.mpr hr.1)
      (measure_singleton (0 : ℝ))
  have hunion : {t : ℝ | x + t • u.val ∈ A} = Spos ∪ Sneg ∪ Szero := by
    ext t
    simp only [Spos, Sneg, Szero, mem_union, mem_ofPred_eq]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt <;> tauto
  have hdisj1 : Disjoint Spos Sneg := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1 h2.1
  have hdisj2 : Disjoint (Spos ∪ Sneg) Szero := Set.disjoint_left.mpr fun r h1 h2 ↦ by
    rcases h1 with h1 | h1
    · exact h1.1.ne' h2.1
    · exact h1.1.ne h2.1
  have hneg_vol : volume Sneg = volume {r : ℝ | 0 < r ∧ x + r • (-u.val) ∈ A} := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
    have hpre : Neg.neg ⁻¹' {r : ℝ | 0 < r ∧ x + r • (-u.val) ∈ A} = Sneg := by
      ext t
      simp only [Sneg, mem_preimage, mem_ofPred_eq, Left.neg_pos_iff, neg_smul, smul_neg, neg_neg]
    rw [← hpre]
    have hmeas_rhs : MeasurableSet {r : ℝ | 0 < r ∧ x + r • (-u.val) ∈ A} :=
      measurableSet_Ioi.inter
        (hA.preimage (measurable_const.add (measurable_id.smul_const (-u.val))))
    exact hmp.measure_preimage hmeas_rhs.nullMeasurableSet
  rw [hunion, measure_union hdisj2 (measurableSet_singleton 0 |>.inter hmeas_pre),
    hSzero_zero, add_zero, measure_union hdisj1 hSneg_meas, hneg_vol]

/-- Universal polar-coordinate constant depending only on dimension `d ≥ 1`. -/
def polarConst (d : ℕ) : ℝ :=
  2 * ((d : ℝ) / (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2))) ^ (1 / (d : ℝ))

lemma polarConst_pos {d : ℕ} (hd : 0 < d) : 0 < polarConst d := by
  unfold polarConst
  have harea : 0 < 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    have h1 : 0 < (d : ℝ) / 2 := by positivity
    exact div_pos (by positivity) (Real.Gamma_pos_of_pos h1)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  positivity

/-- **Polar-coordinate line-section moment bound**: for any nontrivial finite-dimensional real
inner product space `E` of dimension `d`, measurable `A : Set E`, and `x : E`,
`∫⁻ u, lineSectionLen A x u ∂σ ≤ ofReal (polarConst d) * volume A ^ (1 / d)`. -/
lemma lintegral_lineSectionLen_le [Nontrivial E] {A : Set E} (hA : MeasurableSet A) (x : E) :
    ∫⁻ u : sphere (0 : E) 1, lineSectionLen A x u ∂TauCeti.Probability.uniformSphereMeasure E ≤
      ENNReal.ofReal (polarConst (Module.finrank ℝ E)) *
        volume A ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Nat.succ_le_of_lt Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let area : ℝ := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
  have harea_pos : 0 < area := div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  have htoSphere_univ : (volume : Measure E).toSphere Set.univ = ENNReal.ofReal area :=
    TauCeti.toSphere_volume_apply_univ
  -- Step 1: d-th moment bound for rayLen from polar coordinates + radial rearrangement
  have hmoment :
      ∫⁻ u : sphere (0 : E) 1, (rayLen A x u) ^ d ∂σ ≤
        ENNReal.ofReal ((d : ℝ) / area) * volume A := by
    have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (μ := (volume : Measure E))
      (f := fun y : E ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y))
      ((measurable_const.indicator hA).comp (measurable_const.add measurable_id))
    have hvol_eq : ∫⁻ y : E, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) = volume A := by
      have h1 := lintegral_add_left_eq_self (μ := (volume : Measure E))
        (f := A.indicator (fun _ ↦ (1 : ℝ≥0∞))) x
      rw [h1, lintegral_indicator hA, setLIntegral_const, one_mul]
    rw [hvol_eq] at hpolar
    have hpt : ∀ u : sphere (0 : E) 1,
        (rayLen A x u) ^ d ≤ (d : ℝ≥0∞) *
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r • u.val) := by
      intro u
      let Su : Set ℝ := {r : ℝ | 0 < r ∧ x + r • u.val ∈ A}
      have hSu_meas : MeasurableSet Su :=
        measurableSet_Ioi.inter
          (hA.preimage (measurable_const.add (measurable_id.smul_const u.val)))
      have hrearr := volume_pow_le_lintegral_radial hd hSu_meas (fun _ hr ↦ hr.1)
      refine hrearr.trans_eq ?_
      congr 1
      have hsub : Su ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr.1
      rw [← lintegral_indicator hSu_meas, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr0 : 0 < r
      · by_cases hrA : x + r • u.val ∈ A
        · have hrSu : r ∈ Su := ⟨hr0, hrA⟩
          simp [hrSu, hr0, hrA]
        · have hrSu : r ∉ Su := fun h ↦ hrA h.2
          simp [hrSu, hr0, hrA]
      · have hrSu : r ∉ Su := fun h ↦ hr0 h.1
        simp [hrSu, hr0]
    calc
      ∫⁻ u : sphere (0 : E) 1, (rayLen A x u) ^ d ∂σ
        = ((volume : Measure E).toSphere Set.univ)⁻¹ *
            ∫⁻ u : sphere (0 : E) 1, (rayLen A x u) ^ d ∂(volume : Measure E).toSphere := by
          rw [show σ = ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere
            from TauCeti.Probability.uniformSphereMeasure_def E, lintegral_smul_measure,
            smul_eq_mul]
      _ ≤ ((volume : Measure E).toSphere Set.univ)⁻¹ *
            ∫⁻ u : sphere (0 : E) 1, (d : ℝ≥0∞) *
              (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r • u.val))
              ∂(volume : Measure E).toSphere := by
          gcongr with u
          exact hpt u
      _ = ((volume : Measure E).toSphere Set.univ)⁻¹ * ((d : ℝ≥0∞) * volume A) := by
          rw [lintegral_const_mul, ← hpolar]
          have hmap : Measurable (fun q : sphere (0 : E) 1 × ℝ ↦ x + q.2 • q.1.val) :=
            measurable_const.add (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst))
          exact ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (d - 1))).mul
            ((measurable_const.indicator hA).comp hmap)).lintegral_prod_right'
      _ = ENNReal.ofReal ((d : ℝ) / area) * volume A := by
          rw [htoSphere_univ, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos harea_pos,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_pos.le),
            div_eq_inv_mul]
  -- Step 2: L¹ ≤ L^d on the probability sphere σ
  have hray_le :
      ∫⁻ u : sphere (0 : E) 1, rayLen A x u ∂σ ≤
        ENNReal.ofReal (((d : ℝ) / area) ^ (1 / (d : ℝ))) * volume A ^ (1 / (d : ℝ)) := by
    have hL1_Ld :
        ∫⁻ u : sphere (0 : E) 1, rayLen A x u ∂σ ≤
          (∫⁻ u : sphere (0 : E) 1, (rayLen A x u) ^ d ∂σ) ^ (1 / (d : ℝ)) := by
      by_cases hd1 : d = 1
      · simp [hd1]
      · have hd2 : (1 : ℝ) < (d : ℝ) := by
          have : 2 ≤ d := by omega
          exact_mod_cast (by omega : 1 < d)
        let q : ℝ := (d : ℝ) / ((d : ℝ) - 1)
        have hpq : Real.HolderConjugate (d : ℝ) q := by
          refine Real.holderConjugate_iff.mpr ⟨hd2, ?_⟩
          have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := by linarith
          dsimp only [q]
          field_simp
          ring
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hpq
          (f := fun u ↦ rayLen A x u) (g := fun _ ↦ (1 : ℝ≥0∞))
          (measurable_rayLen hA x).aemeasurable aemeasurable_const
        simp only [Pi.mul_apply, mul_one] at hholder
        have h2 : (∫⁻ _ : sphere (0 : E) 1, (1 : ℝ≥0∞) ^ q ∂σ) ^ (1 / q) = 1 := by
          simp [ENNReal.one_rpow, measure_univ]
        rw [h2, mul_one] at hholder
        refine hholder.trans_eq ?_
        congr 1
        refine lintegral_congr fun u ↦ ?_
        exact ENNReal.rpow_natCast (rayLen A x u) d
    refine hL1_Ld.trans ?_
    calc
      (∫⁻ u : sphere (0 : E) 1, (rayLen A x u) ^ d ∂σ) ^ (1 / (d : ℝ))
        ≤ (ENNReal.ofReal ((d : ℝ) / area) * volume A) ^ (1 / (d : ℝ)) :=
          ENNReal.rpow_le_rpow hmoment (by positivity)
      _ = ENNReal.ofReal ((d : ℝ) / area) ^ (1 / (d : ℝ)) * volume A ^ (1 / (d : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (((d : ℝ) / area) ^ (1 / (d : ℝ))) * volume A ^ (1 / (d : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  -- Step 3: combine rayLen(u) and rayLen(-u) via antipodal invariance of σ
  let negS : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) fun v hv ↦ by simpa using hv
  have hneg_meas : Measurable negS :=
    (LinearIsometryEquiv.neg ℝ (E := E)).continuous.measurable.subtype_map _
  have hneg_map : σ.map negS = σ := (LinearIsometryEquiv.neg ℝ (E := E)).map_uniformSphereMeasure
  have hray_neg :
      ∫⁻ u : sphere (0 : E) 1, rayLen A x (negS u) ∂σ =
        ∫⁻ u : sphere (0 : E) 1, rayLen A x u ∂σ := by
    rw [← lintegral_map (measurable_rayLen hA x) hneg_meas, hneg_map]
  have hsplit :
      ∫⁻ u : sphere (0 : E) 1, lineSectionLen A x u ∂σ =
        2 * ∫⁻ u : sphere (0 : E) 1, rayLen A x u ∂σ := by
    have hpt : (fun u : sphere (0 : E) 1 ↦ lineSectionLen A x u) =
        fun u ↦ rayLen A x u + rayLen A x (negS u) := by
      ext u; exact lineSectionLen_eq_rayLen_add_neg hA x u
    rw [hpt, lintegral_add_left (measurable_rayLen hA x), hray_neg, two_mul]
  rw [hsplit]
  calc
    2 * ∫⁻ u : sphere (0 : E) 1, rayLen A x u ∂σ
      ≤ 2 * (ENNReal.ofReal (((d : ℝ) / area) ^ (1 / (d : ℝ))) * volume A ^ (1 / (d : ℝ))) :=
        mul_le_mul_right hray_le 2
    _ = ENNReal.ofReal (polarConst d) * volume A ^ (1 / (d : ℝ)) := by
        rw [← mul_assoc]
        congr 1
        unfold polarConst
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end PolarLineSection

end PaperLib
