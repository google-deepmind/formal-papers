module

public import PaperLib.Analysis.Gabor.WienerAmalgam
public import PaperLib.Analysis.Gabor.ZibulskiZeeviL2
public import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Gabor Analysis: The Balian–Low Theorem at Critical Sampling

This module establishes the critical-sampling Balian–Low obstruction for Gabor frames and
orthonormal Gabor bases in $L^2(\mathbb{R}, \mathbb{C})$ at lattice density $\alpha\beta = 1$,
in both its Wiener amalgam form and its classical second-moment (Heisenberg) form:

1. **Critical Zak characterization & completeness**: for $\alpha\beta = 1$ ($\beta > 0$),
   `gaborSystemLp g α β` is an $(A, B)$-frame if and only if
   $A \le \|(\mathcal{Z}(D_{1/\beta} g))(u)\|^2 \le B$ almost everywhere on the unit square
   $[0, 1)^2$. In particular, every critical orthonormal Gabor system satisfies
   $\|(\mathcal{Z}(D_\alpha g))(u)\| = 1$ almost everywhere, is a $(1, 1)$-Parseval frame, and
   is complete in $L^2(\mathbb{R}, \mathbb{C})$.
2. **Wiener amalgam Balian–Low theorem**: no Gabor frame window at critical sampling
   $\alpha\beta = 1$ can belong to the continuous Wiener amalgam space $W_0(\mathbb{R}) =
   C(\mathbb{R}) \cap W(L^\infty, \ell^1)$ (nor can its Fourier transform $\mathcal{F}g$ when
   $g \in L^1(\mathbb{R})$).
3. **Second-moment Balian–Low theorem (Battle 1988)**: no window generating an orthonormal
   Gabor system at critical sampling $\alpha\beta = 1$ can simultaneously have finite spatial and
   frequency second moments around any centers $t_0, \xi_0 \in \mathbb{R}$.

## Main declarations

- Critical Zak & completeness (`Gabor`):
  `isHilbertFrame_zakTransformLp_critical_iff`, `isGaborFrame_critical_zak_bounds`,
  `orthonormal_gaborSystemLp_zakTransform_norm_ae_eq_one`,
  `isHilbertFrame_one_one_of_orthonormal_critical`,
  `isGaborFrameLp_of_orthonormal_critical`, `isComplete_orthonormal_gaborSystemLp`.
- Wiener amalgam Balian–Low (`Gabor`):
  `not_memWienerAmalgamCont_of_isGaborFrame`,
  `not_memWienerAmalgamCont_and_fourier_of_isGaborFrame`,
  `not_memWienerAmalgamCont_of_orthonormal_gaborSystemLp`.
- Second-moment Balian–Low (`Gabor`):
  `not_integrable_secondMoment_of_orthonormal_gaborSystemLp`,
  `not_integrable_secondMoment_fun_of_orthonormal_gaborSystemLp`.

## References

* Hai Lin, Jinhong Yuan, *On Delay-Doppler Plane Orthogonal Pulse*, arXiv:2301.06721 (2023)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Convolution ContDiff

namespace Gabor

/-! ### 1. Critical Zak characterization, $L^1$ uniqueness, and completeness -/

private lemma isFiniteMeasure_Ico_one : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_unitSquareMeasure : IsFiniteMeasure unitSquareMeasure := by
  have := isFiniteMeasure_Ico_one; rw [unitSquareMeasure_def]; infer_instance

private lemma neBot_ae_unitSquareMeasure : (ae unitSquareMeasure).NeBot :=
  ae_neBot.mpr fun h0 ↦ zakStripMeasure_univ_ne_zero one_pos
    (le_antisymm ((zakStripMeasure_le_unitSquareMeasure one_pos Set.univ).trans_eq (by simp [h0]))
      bot_le)

private lemma dilateLinearIsometryEquiv_congr {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h : c₁ = c₂) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c₁ hc₁ = Lp.dilateLinearIsometryEquiv ℝ ℂ c₂ hc₂ := by
  subst h; rfl

private lemma exp_two_pi_I_int_mul (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma integral_Ico_exp_two_pi_I_int (k : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
      ∂volume = if k = 0 then 1 else 0 := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      exp_two_pi_I_int_mul k, Complex.exp_zero, sub_self, zero_div]

private lemma ae_eq_zero_Ico_of_forall_integral_exp_eq_zero {u : ℝ → ℂ}
    (hu : Integrable u (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (hcoeff : ∀ n : ℤ,
      ∫ x in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) * u x ∂volume = 0) :
    u =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let ψ : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  have hψ_meas : Measurable ψ :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hψ_emb : MeasurableEmbedding ψ :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ico).comp
      (AddCircle.measurableEquivIco 1 0).measurableEmbedding
  have hmap : Measure.map ψ AddCircle.haarAddCircle = μ₁ := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    simpa only [ψ, hvol, zero_add] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  have hmp : MeasurePreserving ψ AddCircle.haarAddCircle μ₁ := ⟨hψ_meas, hmap⟩
  have hu_circ : Integrable (u ∘ ψ) AddCircle.haarAddCircle :=
    (hmp.integrable_comp_emb hψ_emb).mpr hu
  have hfc : ∀ n : ℤ, AddCircle.fourierCoeff (u ∘ ψ) n = 0 := fun n ↦ by
    rw [AddCircle.fourierCoeff]
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        AddCircle.fourier (-n) θ • (u ∘ ψ) θ =
          (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) * u x)
            (ψ θ) := fun θ ↦ by
      have hθ : ((ψ θ : ℝ) : AddCircle (1 : ℝ)) = θ := AddCircle.coe_equivIco
      conv_lhs => enter [1, 2]; rw [← hθ]
      rw [AddCircle.fourier_coe_apply]
      simp only [Function.comp_apply, smul_eq_mul, Int.cast_neg, Complex.ofReal_one, div_one]
      congr 2; ring
    simp_rw [hpt]
    exact (hmp.integral_comp hψ_emb
      (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) * u x)).trans
      (hcoeff n)
  have hcirc0 : (u ∘ ψ) =ᵐ[AddCircle.haarAddCircle] 0 :=
    hu_circ.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc
  let v : ℝ → ℂ := hu.aestronglyMeasurable.mk u
  have huv : u =ᵐ[μ₁] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv_meas : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv_circ0 : (v ∘ ψ) =ᵐ[AddCircle.haarAddCircle] 0 :=
    ((hmp.quasiMeasurePreserving.ae_eq_comp huv).symm).trans hcirc0
  have hnull : μ₁ {x : ℝ | v x ≠ 0} = 0 := by
    have hset : MeasurableSet {x : ℝ | v x ≠ 0} :=
      (measurableSet_singleton (0 : ℂ)).compl.preimage hv_meas
    rw [← hmap, Measure.map_apply hψ_meas hset]
    simpa [Function.comp_apply] using ae_iff.mp hv_circ0
  have hv0 : v =ᵐ[μ₁] 0 := by
    change ∀ᵐ x ∂μ₁, v x = 0
    rw [ae_iff]; exact hnull
  exact huv.trans hv0

private lemma ae_eq_zero_unitSquare_of_forall_integral_exp_eq_zero {F : ℝ × ℝ → ℂ}
    (hF : Integrable F unitSquareMeasure)
    (hcoeff : ∀ m k : ℤ,
      ∫ p : ℝ × ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) * F p
        ∂unitSquareMeasure = 0) :
    F =ᵐ[unitSquareMeasure] 0 := by
  have := isFiniteMeasure_Ico_one
  have := isFiniteMeasure_unitSquareMeasure
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hF' : Integrable F (μ₁.prod μ₁) := by rwa [← unitSquareMeasure_def]
  have hslice_int : ∀ᵐ t ∂μ₁, Integrable (fun x : ℝ ↦ F (t, x)) μ₁ := hF'.prod_right_ae
  have hinner_coeff : ∀ k : ℤ, ∀ᵐ t ∂μ₁,
      ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * F (t, x) ∂μ₁ =
        0 := by
    intro k
    let g : ℝ → ℂ := fun t ↦
      ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * F (t, x) ∂μ₁
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) * F p) (μ₁.prod μ₁) :=
      hF'.norm.mono'
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))).aestronglyMeasurable.mul
          hF'.aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [norm_mul, show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hg_int : Integrable g μ₁ := hprod_int.integral_prod_left
    have hg_coeff : ∀ m : ℤ,
        ∫ t : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * g t ∂μ₁ =
          0 := fun m ↦ by
      have hc1 : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) := by fun_prop
      have hc2 : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) := by fun_prop
      have hm_int : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) * F p))
          (μ₁.prod μ₁) :=
        hF'.norm.mono'
          (hc1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable.mul hF'.aestronglyMeasurable))
          (.of_forall fun p ↦ by
            rw [norm_mul, norm_mul,
              show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (p.1 : ℂ)) =
                ((-(2 * Real.pi * (m : ℝ) * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul,
              show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ)) =
                ((-(2 * Real.pi * (k : ℝ) * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul])
      have hk := hcoeff m k
      rw [unitSquareMeasure_def] at hk
      have hprod := integral_prod _ hm_int
      simp_rw [integral_const_mul] at hprod
      rw [show (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * g t) =
          fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
            ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * F (t, x) ∂μ₁
          from rfl, ← hprod]
      simpa only [← mul_assoc] using hk
    exact ae_eq_zero_Ico_of_forall_integral_exp_eq_zero hg_int hg_coeff
  have hlint0 : ∫⁻ p : ℝ × ℝ, ‖F p‖ₑ ∂(μ₁.prod μ₁) = 0 := by
    rw [lintegral_prod _ hF'.aestronglyMeasurable.eNorm]
    refine (lintegral_eq_zero_iff' hF'.aestronglyMeasurable.eNorm.lintegral_prod_right').mpr ?_
    filter_upwards [hslice_int, ae_all_iff.mpr hinner_coeff] with t ht_int ht_coeff
    exact (lintegral_congr_ae (g := fun _ ↦ (0 : ℝ≥0∞))
      ((ae_eq_zero_Ico_of_forall_integral_exp_eq_zero ht_int ht_coeff).mono fun x hx ↦ by
        simp [hx])).trans lintegral_zero
  rw [unitSquareMeasure_def]
  exact ((lintegral_eq_zero_iff' hF'.aestronglyMeasurable.eNorm).mp hlint0).mono fun p hp ↦
    eNorm_eq_zero.mp hp

/-- **Critical Zak-transform frame characterization**: for any `g : Lp ℂ 2 (volume : Measure ℝ)`,
`0 < β`, `α * β = 1`, and `A, B : ℝ`, `gaborSystemLp g α β` is an `(A, B)`-Hilbert frame in
`L²(ℝ, ℂ)` if and only if `0 < A ≤ B` and `A ≤ ‖(zakTransformLp (D_{1/β} g)) u‖ ^ 2 ≤ B` for
`unitSquareMeasure`-almost every `u`. -/
theorem isHilbertFrame_zakTransformLp_critical_iff (g : Lp ℂ 2 (volume : Measure ℝ))
    {α β : ℝ} (hβ : 0 < β) (hcrit : α * β = 1) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B ↔
      0 < A ∧ A ≤ B ∧ ∀ᵐ u ∂unitSquareMeasure,
        A ≤ ‖(zakTransformLp
          (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g) :
          ℝ × ℝ → ℂ) u‖ ^ 2 ∧
        ‖(zakTransformLp
          (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g) :
          ℝ × ℝ → ℂ) u‖ ^ 2 ≤ B := by
  have := neBot_ae_unitSquareMeasure
  let g' : Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g
  have hzz := isHilbertFrame_gaborSystemLp_of_mul_eq_rat_iff_ae g hβ one_pos one_pos
    (by simpa using hcrit) A B
  rw [hzz]
  have hae : ∀ᵐ u ∂unitSquareMeasure,
      InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g' 1 1 u.1 u.2) A B ↔
        0 < A ∧ A ≤ B ∧
          A ≤ ‖(zakTransformLp g' : ℝ × ℝ → ℂ) u‖ ^ 2 ∧
          ‖(zakTransformLp g' : ℝ × ℝ → ℂ) u‖ ^ 2 ≤ B := by
    filter_upwards [zakTransformLpFun_ae_eq_zakTransformLp g'] with u hu
    have hz : zibulskiZeeviColsLp g' 1 1 u.1 u.2 =
        fun s : Fin 1 ↦ WithLp.toLp 2 fun r : Fin 1 ↦
          ((((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            zibulskiZeeviMatrixLp g' 1 1 u.1 u.2 s r := by
      ext s r; fin_cases s; fin_cases r; simp
    rw [hz, isHilbertFrame_zibulskiZeeviColsLp_iff_quadForm one_pos
      (zibulskiZeeviMatrixLp g' 1 1 u.1 u.2) A B]
    have hm : zibulskiZeeviMatrixLp g' 1 1 u.1 u.2 0 0 = (zakTransformLp g' : ℝ × ℝ → ℂ) u := by
      rw [zibulskiZeeviMatrixLp_apply]; simpa using hu
    refine and_congr_right fun hA ↦ and_congr_right fun hAB ↦ ?_
    constructor
    · intro hq
      have h1 := hq (fun _ ↦ (1 : ℂ))
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, norm_one, one_pow,
        mul_one, Nat.cast_one, one_mul, hm, norm_star] at h1
      exact h1
    · intro ⟨hlo, hhi⟩ v
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
        one_mul, hm, norm_mul, norm_star, mul_pow]
      exact ⟨by gcongr, by gcongr⟩
  rw [eventually_congr hae]
  constructor
  · intro h
    obtain ⟨u₀, hu₀⟩ := h.exists
    exact ⟨hu₀.1, hu₀.2.1, h.mono fun u hu ↦ hu.2.2⟩
  · rintro ⟨hA, hAB, h⟩
    exact h.mono fun u hu ↦ ⟨hA, hAB, hu⟩

/-- Pointwise Zak-transform frame bounds at critical sampling `α * β = 1` for a Gabor frame
window `g : ℝ → ℂ`. -/
theorem isGaborFrame_critical_zak_bounds {g : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcrit : α * β = 1) (hf : IsGaborFrame g α β) :
    ∃ (hg : MemLp g 2 volume) (A B : ℝ), 0 < A ∧ A ≤ B ∧
      ∀ᵐ u ∂unitSquareMeasure,
        A ≤ ‖(zakTransformLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (hg.toLp g)) :
          ℝ × ℝ → ℂ) u‖ ^ 2 ∧
        ‖(zakTransformLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (hg.toLp g)) :
          ℝ × ℝ → ℂ) u‖ ^ 2 ≤ B := by
  obtain ⟨hg, hframe⟩ := isGaborFrame_iff.mp hf
  obtain ⟨A, B, hframe⟩ := isGaborFrameLp_iff.mp hframe
  have hinv : 1 / β = α := by field_simp [hβ.ne']; linarith
  have hdeq := dilateLinearIsometryEquiv_congr (one_div_ne_zero hβ.ne') hα.ne' hinv
  have hzak := (isHilbertFrame_zakTransformLp_critical_iff (hg.toLp g) hβ hcrit A B).mp hframe
  rw [hdeq] at hzak
  exact ⟨hg, A, B, hzak.1, hzak.2.1, hzak.2.2⟩

/-- **Unimodularity of the Zak transform for critical orthonormal Gabor systems**: if
`gaborSystemLp g 1 1` is orthonormal in `L²(ℝ, ℂ)`, then `‖(zakTransformLp g) u‖ = 1` for
`unitSquareMeasure`-almost every `u`. -/
theorem orthonormal_gaborSystemLp_zakTransform_norm_ae_eq_one
    {g : Lp ℂ 2 (volume : Measure ℝ)} (horth : Orthonormal ℂ (gaborSystemLp g 1 1)) :
    ∀ᵐ u ∂unitSquareMeasure, ‖(zakTransformLp g : ℝ × ℝ → ℂ) u‖ = 1 := by
  have := isFiniteMeasure_unitSquareMeasure
  let F : ℝ × ℝ → ℂ := fun u ↦ ((‖(zakTransformLp g : ℝ × ℝ → ℂ) u‖ ^ 2 : ℝ) : ℂ) - 1
  have hF_int : Integrable F unitSquareMeasure := by
    have h1 : Integrable (fun u : ℝ × ℝ ↦ ((‖(zakTransformLp g : ℝ × ℝ → ℂ) u‖ ^ 2 : ℝ) : ℂ))
        unitSquareMeasure :=
      (((Lp.memLp (zakTransformLp g)).integrable_norm_pow two_ne_zero).norm).mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((Lp.memLp (zakTransformLp g)).integrable_norm_pow two_ne_zero).aestronglyMeasurable)
        (.of_forall fun u ↦ by simp [Real.norm_of_nonneg (sq_nonneg _)])
    exact h1.sub (integrable_const (1 : ℂ))
  have hcoeff : ∀ m k : ℤ,
      ∫ p : ℝ × ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) * F p
        ∂unitSquareMeasure = 0 := by
    intro m k
    have hinner : ⟪g, timeFreqShiftLp (k : ℝ) ((-m : ℤ) : ℝ) g⟫_ℂ =
        if (0 : ℤ) = k ∧ (0 : ℤ) = -m then 1 else 0 := by
      calc ⟪g, timeFreqShiftLp (k : ℝ) ((-m : ℤ) : ℝ) g⟫_ℂ
          = ⟪gaborSystemLp g 1 1 (0, 0), gaborSystemLp g 1 1 (k, -m)⟫_ℂ := by
            simp [gaborSystemLp_apply]
        _ = if (0 : ℤ) = k ∧ (0 : ℤ) = -m then 1 else 0 := by
            rw [orthonormal_iff_ite.mp horth (0, 0) (k, -m)]
            simp [Prod.mk.injEq]
    have hzak_inner : ⟪g, timeFreqShiftLp (k : ℝ) ((-m : ℤ) : ℝ) g⟫_ℂ =
        ∫ p : ℝ × ℝ,
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
            ((‖(zakTransformLp g : ℝ × ℝ → ℂ) p‖ ^ 2 : ℝ) : ℂ)
          ∂unitSquareMeasure := by
      rw [← zakTransformLp.inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_zakTransformLp_timeFreqShiftLp_int k (-m) g] with p hp
      rw [RCLike.inner_apply, hp]
      have hconj : (zakTransformLp g : ℝ × ℝ → ℂ) p *
            (starRingEnd ℂ) ((zakTransformLp g : ℝ × ℝ → ℂ) p) =
          ((‖(zakTransformLp g : ℝ × ℝ → ℂ) p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hexp : Complex.exp (2 * Real.pi * Complex.I *
            (((-m : ℤ) : ℝ) * p.1 - (k : ℝ) * p.2)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (2 * Real.pi * Complex.I * (((-m : ℤ) : ℝ) * p.1 - (k : ℝ) * p.2)) *
            (zakTransformLp g : ℝ × ℝ → ℂ) p *
            (starRingEnd ℂ) ((zakTransformLp g : ℝ × ℝ → ℂ) p)
          = Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
              ((zakTransformLp g : ℝ × ℝ → ℂ) p *
                (starRingEnd ℂ) ((zakTransformLp g : ℝ × ℝ → ℂ) p)) := by
            rw [hexp]; ring
        _ = _ := by rw [hconj]
    have hone_int : ∫ p : ℝ × ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))
        ∂unitSquareMeasure = if (0 : ℤ) = k ∧ (0 : ℤ) = -m then 1 else 0 := by
      rw [unitSquareMeasure_def, integral_prod_mul
        (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))))
        (fun y : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))))]
      have h1 : (∫ x in Set.Ico (0 : ℝ) 1,
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) ∂volume) =
          if -m = 0 then 1 else 0 := by
        simpa [Int.cast_neg, mul_neg, neg_mul] using integral_Ico_exp_two_pi_I_int (-m)
      have h2 : (∫ y in Set.Ico (0 : ℝ) 1,
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) ∂volume) =
          if -k = 0 then 1 else 0 := by
        simpa [Int.cast_neg, mul_neg, neg_mul] using integral_Ico_exp_two_pi_I_int (-k)
      rw [h1, h2]
      by_cases hm0 : m = 0 <;> by_cases hk0 : k = 0 <;> simp [hm0, hk0, eq_comm]
    have hsplit : (fun p : ℝ × ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) * F p) =
        fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
            ((‖(zakTransformLp g : ℝ × ℝ → ℂ) p‖ ^ 2 : ℝ) : ℂ) -
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) := by
      ext p; simp only [F]; ring
    have hintA : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
          ((‖(zakTransformLp g : ℝ × ℝ → ℂ) p‖ ^ 2 : ℝ) : ℂ)) unitSquareMeasure :=
      ((Lp.memLp (zakTransformLp g)).integrable_norm_pow two_ne_zero).mono'
        (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                (p.2 : ℂ)))).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((Lp.memLp (zakTransformLp g)).integrable_norm_pow
              two_ne_zero).aestronglyMeasurable))
        (.of_forall fun p ↦ by
          rw [norm_mul, norm_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (p.1 : ℂ)) =
              ((-(2 * Real.pi * (m : ℝ) * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)])
    have hintB : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))) unitSquareMeasure :=
      Integrable.of_bound ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))).aestronglyMeasurable)
        1 (.of_forall fun p ↦ by
          rw [norm_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (p.1 : ℂ)) =
              ((-(2 * Real.pi * (m : ℝ) * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
    rw [hsplit, integral_sub hintA hintB, ← hzak_inner, hinner, hone_int, sub_self]
  have hF0 := ae_eq_zero_unitSquare_of_forall_integral_exp_eq_zero hF_int hcoeff
  filter_upwards [hF0] with u hu
  have hsq : ‖(zakTransformLp g : ℝ × ℝ → ℂ) u‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hu
    simp only [F, Pi.zero_apply, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith
  have hnonneg : 0 ≤ ‖(zakTransformLp g : ℝ × ℝ → ℂ) u‖ := norm_nonneg _
  nlinarith

private lemma orthonormal_dilate_critical {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : 0 < α) (hcrit : α * β = 1) (horth : Orthonormal ℂ (gaborSystemLp g α β)) :
    Orthonormal ℂ (gaborSystemLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' g) 1 1) := by
  have hmap : gaborSystemLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' g) 1 1 =
      fun km ↦ Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (gaborSystemLp g α β km) := by
    ext ⟨k, m⟩
    simp only [gaborSystemLp_apply, dilateLinearIsometryEquiv_timeFreqShiftLp hα.ne',
      one_mul, mul_div_cancel_left₀ _ hα.ne']
    rw [← mul_assoc, hcrit, one_mul]
  rw [hmap, orthonormal_iff_ite]
  intro i j
  rw [(Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne').inner_map_map, orthonormal_iff_ite.mp horth]

/-- **Parseval frame property of critical orthonormal Gabor systems**: every orthonormal Gabor
system at critical density `α * β = 1` (`0 < α`, `0 < β`) is a `(1, 1)`-Parseval Hilbert frame
in `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_one_one_of_orthonormal_critical {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1)
    (horth : Orthonormal ℂ (gaborSystemLp g α β)) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) 1 1 := by
  refine (isHilbertFrame_zakTransformLp_critical_iff g hβ hcrit 1 1).mpr ⟨one_pos, le_rfl, ?_⟩
  have hinv : 1 / β = α := by field_simp [hβ.ne']; linarith
  rw [dilateLinearIsometryEquiv_congr (one_div_ne_zero hβ.ne') hα.ne' hinv]
  exact (orthonormal_gaborSystemLp_zakTransform_norm_ae_eq_one
    (orthonormal_dilate_critical hα hcrit horth)).mono fun u hu ↦ by simp [hu]

/-- Every orthonormal Gabor system at critical density `α * β = 1` (`0 < α`, `0 < β`) is a
Gabor frame (`IsGaborFrameLp g α β`), following immediately from
`isHilbertFrame_one_one_of_orthonormal_critical`. -/
theorem isGaborFrameLp_of_orthonormal_critical {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1)
    (horth : Orthonormal ℂ (gaborSystemLp g α β)) : IsGaborFrameLp g α β :=
  isGaborFrameLp_iff.mpr ⟨1, 1, isHilbertFrame_one_one_of_orthonormal_critical hα hβ hcrit horth⟩

/-- **Completeness of critical orthonormal Gabor systems**: every orthonormal Gabor system at
critical density `α * β = 1` (`0 < α`, `0 < β`) has dense span in `L²(ℝ, ℂ)`. -/
theorem isComplete_orthonormal_gaborSystemLp {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1)
    (horth : Orthonormal ℂ (gaborSystemLp g α β)) :
    (Submodule.span ℂ (Set.range (gaborSystemLp g α β)))ᗮ = ⊥ := by
  have hframe := isHilbertFrame_one_one_of_orthonormal_critical hα hβ hcrit horth
  rw [Submodule.eq_bot_iff]; intro f hf
  exact hframe.eq_zero_of_forall_inner_eq_zero fun km ↦
    (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨km, rfl⟩)

/-! ### 2. Wiener Amalgam Balian–Low Theorem -/

/-- **Wiener amalgam Balian–Low theorem**: if `g : ℝ → ℂ` generates a Gabor frame at critical
sampling `α * β = 1` (`0 < α`, `0 < β`), then `g ∉ W₀(ℝ) = C(ℝ) ∩ W(L∞, ℓ¹)`. -/
theorem not_memWienerAmalgamCont_of_isGaborFrame {g : ℝ → ℂ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1) (hf : IsGaborFrame g α β) :
    ¬ MemWienerAmalgamCont g := by
  intro hgW
  obtain ⟨hg, A, _, hA, _, hbound⟩ := isGaborFrame_critical_zak_bounds hα hβ hcrit hf
  let c : ℂ := ((α ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  let g_scaled : ℝ → ℂ := fun x ↦ c * g (α * x)
  have hg_alpha : MemWienerAmalgamCont (fun x ↦ g (α * x)) :=
    memWienerAmalgamCont_iff_memWienerShiftSpace.mpr
      ⟨hgW.continuous.comp (continuous_const.mul continuous_id),
        hgW.memWienerShiftSpace.comp_mul_left hα.ne'⟩
  have hg_scaled_W : MemWienerAmalgamCont g_scaled := hg_alpha.const_mul c
  have hg_scaled_cont : Continuous g_scaled := hg_scaled_W.continuous
  have hg_scaled_shift : MemWienerShiftSpace g_scaled := hg_scaled_W.memWienerShiftSpace
  have hD_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (hg.toLp g) =
      hg_scaled_shift.memLp_two.toLp g_scaled := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv α hα.ne' (hg.toLp g),
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hα.ne').ae_eq_comp hg.coeFn_toLp,
      hg_scaled_shift.memLp_two.coeFn_toLp] with x h1 h2 h3
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    simp only [Function.comp_apply, hfin, smul_eq_mul, Complex.real_smul,
      abs_of_pos hα] at h1 h2
    rw [h1, h2, h3]
  have hzak_ae : ∀ᵐ u ∂unitSquareMeasure, A ≤ ‖zakTransform g_scaled u.1 u.2‖ ^ 2 := by
    filter_upwards [hbound,
      (hD_eq ▸ coeFn_zakTransformLp_toLp hg_scaled_shift :
        (⇑(zakTransformLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (hg.toLp g))) :
          ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] fun p ↦ zakTransform g_scaled p.1 p.2)]
      with u hu heq
    rw [← heq]; exact hu.1
  obtain ⟨z₀, hz₀_mem, hz₀_zero⟩ :=
    hg_scaled_shift.exists_zakTransform_eq_zero_mem_Ico hg_scaled_cont
  have hcont_norm : Continuous (fun u : ℝ × ℝ ↦ ‖zakTransform g_scaled u.1 u.2‖ ^ 2) :=
    ((hg_scaled_shift.continuous_zakTransform hg_scaled_cont).norm).pow 2
  have hopen : IsOpen {u : ℝ × ℝ | ‖zakTransform g_scaled u.1 u.2‖ ^ 2 < A} :=
    isOpen_lt hcont_norm continuous_const
  have hz₀_in : z₀ ∈ {u : ℝ × ℝ | ‖zakTransform g_scaled u.1 u.2‖ ^ 2 < A} := by
    rw [Set.mem_ofPred_eq, hz₀_zero, norm_zero, zero_pow two_ne_zero]; exact hA
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀_in
  let ε : ℝ := min r (min (1 - z₀.1) (1 - z₀.2))
  have hε_pos : 0 < ε := lt_min hr_pos (lt_min (sub_pos.mpr hz₀_mem.1.2) (sub_pos.mpr hz₀_mem.2.2))
  let S : Set (ℝ × ℝ) := Set.Ico z₀.1 (z₀.1 + ε) ×ˢ Set.Ico z₀.2 (z₀.2 + ε)
  have hS_sub_sq : S ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    intro u ⟨hu1, hu2⟩
    refine ⟨⟨hz₀_mem.1.1.trans hu1.1, hu1.2.trans_le ?_⟩,
      ⟨hz₀_mem.2.1.trans hu2.1, hu2.2.trans_le ?_⟩⟩
    · linarith [min_le_right r (min (1 - z₀.1) (1 - z₀.2)), min_le_left (1 - z₀.1) (1 - z₀.2)]
    · linarith [min_le_right r (min (1 - z₀.1) (1 - z₀.2)), min_le_right (1 - z₀.1) (1 - z₀.2)]
  have hS_sub_null : S ⊆ {u : ℝ × ℝ | ¬ A ≤ ‖zakTransform g_scaled u.1 u.2‖ ^ 2} := by
    intro u ⟨hu1, hu2⟩
    have hdist : dist u z₀ < r := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu1.1)]
        exact (sub_lt_iff_lt_add'.mpr hu1.2).trans_le (min_le_left _ _)
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu2.1)]
        exact (sub_lt_iff_lt_add'.mpr hu2.2).trans_le (min_le_left _ _)
    exact not_le_of_gt (hr_ball hdist)
  have hmeas_zero : unitSquareMeasure S = 0 :=
    measure_mono_null hS_sub_null (ae_iff.mp hzak_ae)
  have hmeas_pos : unitSquareMeasure S ≠ 0 := by
    have := isFiniteMeasure_Ico_one
    rw [unitSquareMeasure_def, Measure.prod_prod]
    have h1 : (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Ico z₀.1 (z₀.1 + ε)) =
        ENNReal.ofReal ε := by
      rw [Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr (fun x hx ↦
          (@hS_sub_sq (x, z₀.2) ⟨hx, ⟨le_rfl, by linarith⟩⟩).1),
        Real.volume_Ico, add_sub_cancel_left]
    have h2 : (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Ico z₀.2 (z₀.2 + ε)) =
        ENNReal.ofReal ε := by
      rw [Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr (fun x hx ↦
          (@hS_sub_sq (z₀.1, x) ⟨⟨le_rfl, by linarith⟩, hx⟩).2),
        Real.volume_Ico, add_sub_cancel_left]
    rw [h1, h2]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hε_pos).ne' (ENNReal.ofReal_pos.mpr hε_pos).ne'
  exact hmeas_pos hmeas_zero

/-- **Symmetric Wiener amalgam Balian–Low theorem**: if `g ∈ L¹(ℝ, ℂ)` generates a Gabor frame
at critical sampling `α * β = 1` (`0 < α`, `0 < β`), then neither `g` nor its Fourier transform
`𝓕 g` lies in `W₀(ℝ) = C(ℝ) ∩ W(L∞, ℓ¹)`. -/
theorem not_memWienerAmalgamCont_and_fourier_of_isGaborFrame {g : ℝ → ℂ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1)
    (hg₁ : Integrable g volume) (hf : IsGaborFrame g α β) :
    ¬ MemWienerAmalgamCont g ∧ ¬ MemWienerAmalgamCont (𝓕 g) :=
  ⟨not_memWienerAmalgamCont_of_isGaborFrame hα hβ hcrit hf,
    not_memWienerAmalgamCont_of_isGaborFrame hβ hα (mul_comm α β ▸ hcrit)
      ((isGaborFrame_fourier_iff hg₁ hf.memLp_two α β).mp hf)⟩

/-- **Orthonormal Wiener amalgam Balian–Low theorem**: if `g ∈ L²(ℝ, ℂ)` generates an
orthonormal Gabor system at critical sampling `α * β = 1` (`0 < α`, `0 < β`), then
`g ∉ W₀(ℝ)`. -/
theorem not_memWienerAmalgamCont_of_orthonormal_gaborSystemLp {g : ℝ → ℂ}
    (hg : MemLp g 2 volume) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1)
    (horth : Orthonormal ℂ (gaborSystemLp (hg.toLp g) α β)) : ¬ MemWienerAmalgamCont g :=
  not_memWienerAmalgamCont_of_isGaborFrame hα hβ hcrit
    (isGaborFrame_iff.mpr ⟨hg, isGaborFrameLp_of_orthonormal_critical hα hβ hcrit horth⟩)

/-! ### 3. Second-Moment Balian–Low Theorem (Battle's Commutator Proof) -/

private lemma fourierTransform_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) =
        Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 (by norm_num) volume
  have hφ_toLp : φ.toLp 2 volume = hφ2.toLp φ :=
    Lp.ext ((φ.coeFn_toLp (p := 2) (by norm_num) volume).trans hφ2.coeFn_toLp.symm)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  let s : ℝ := |c| ^ ((1 : ℝ) / 2)
  let φd : ℝ → ℂ := fun x ↦ (s : ℂ) * φ (c * x)
  have hφd1 : Integrable φd volume :=
    ((integrable_comp_mul_left_iff _ hc).mpr hφ1).const_mul (s : ℂ)
  have hφd2 : MemLp φd 2 volume := by
    simpa only [φd, s, hfin, smul_eq_mul, Complex.real_smul, mul_one] using hφ2.unitaryDilate hc
  have hD_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (φ.toLp 2 volume) = hφd2.toLp φd := by
    rw [hφ_toLp]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (hφ2.toLp φ),
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae_eq_comp hφ2.coeFn_toLp,
      hφd2.coeFn_toLp] with x h1 h2 h3
    simp only [Function.comp_apply, hfin, smul_eq_mul, Complex.real_smul] at h1 h2
    change (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (hφ2.toLp φ)) : ℝ → ℂ) x =
      ⇑(hφd2.toLp φd) x
    rw [h1, h2, h3]
  have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ (φ.toLp 2 volume) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ)) := by
    rw [hφ_toLp]
    exact Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)
  have hpt : ∀ ξ : ℝ,
      𝓕 φd ξ = ((|c⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * 𝓕 (φ : ℝ → ℂ) (c⁻¹ * ξ) := fun ξ ↦ by
    simp only [Real.fourier_eq, φd, RCLike.inner_apply, conj_trivial]
    have hrew : (fun x : ℝ ↦ 𝐞 (-(ξ * x)) • ((s : ℂ) * φ (c * x))) =
        fun x : ℝ ↦ (s : ℂ) • (fun y : ℝ ↦ 𝐞 (-(c⁻¹ * ξ * y)) • φ y) (c * x) := by
      ext x
      dsimp only
      simp only [Circle.smul_def, smul_eq_mul]
      rw [show ξ * x = c⁻¹ * ξ * (c * x) by field_simp [hc]]
      ring
    rw [hrew, integral_smul, Measure.integral_comp_mul_left
      (fun y : ℝ ↦ 𝐞 (-(c⁻¹ * ξ * y)) • φ y) c, smul_eq_mul]
    simp only [Complex.real_smul]
    rw [← mul_assoc]; congr 1
    rw [← Complex.ofReal_mul]; congr 1
    have hc_abs : 0 < |c| := abs_pos.mpr hc
    dsimp only [s]
    rw [abs_inv, Real.inv_rpow hc_abs.le]
    have hs1 : |c| ^ (1 / 2 : ℝ) * (|c| ^ (1 / 2 : ℝ))⁻¹ * (|c| ^ (1 / 2 : ℝ))⁻¹ =
        (|c| ^ (1 / 2 : ℝ))⁻¹ := by
      rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_abs _).ne', one_mul]
    calc |c| ^ (1 / 2 : ℝ) * |c|⁻¹
        = |c| ^ (1 / 2 : ℝ) * (|c| ^ (1 / 2 : ℝ) * |c| ^ (1 / 2 : ℝ))⁻¹ := by
          congr 2; rw [← Real.rpow_add hc_abs]; norm_num
      _ = |c| ^ (1 / 2 : ℝ) * ((|c| ^ (1 / 2 : ℝ))⁻¹ * (|c| ^ (1 / 2 : ℝ))⁻¹) := by
          rw [mul_inv]
      _ = (|c| ^ (1 / 2 : ℝ))⁻¹ := by rw [← mul_assoc, hs1]
  rw [hD_eq, hF_eq]
  refine Lp.ext ?_
  filter_upwards [hφd1.coeFn_fourier_toLp hφd2,
    Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
      ((hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ))),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)).ae_eq_comp
      (hφ1.memLp_fourier_two hφ2).coeFn_toLp] with ξ h1 h2 h3
  simp only [Function.comp_apply, hfin, smul_eq_mul, Complex.real_smul] at h2 h3
  change ⇑(𝓕 (hφd2.toLp φd) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [h1, h2, h3, hpt]

private lemma gaborSystemLp_timeFreqShiftLp_orthonormal {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (t₀ ξ₀ : ℝ) (horth : Orthonormal ℂ (gaborSystemLp g α β)) :
    Orthonormal ℂ (gaborSystemLp (timeFreqShiftLp (-t₀) (-ξ₀) g) α β) := by
  have hmap : ∀ km : ℤ × ℤ,
      gaborSystemLp (timeFreqShiftLp (-t₀) (-ξ₀) g) α β km =
        Complex.exp (2 * Real.pi * Complex.I * (α * km.1 * ξ₀ - t₀ * (β * km.2))) •
          timeFreqShiftLp (-t₀) (-ξ₀) (gaborSystemLp g α β km) := by
    rintro ⟨k, m⟩
    calc gaborSystemLp (timeFreqShiftLp (-t₀) (-ξ₀) g) α β (k, m)
        = modulateLp (β * m) (translateLp (α * k)
            (modulateLp (-ξ₀) (translateLp (-t₀) g))) := by
          simp only [gaborSystemLp_apply, timeFreqShiftLp_apply]
      _ = modulateLp (β * m) (Complex.exp (-2 * Real.pi * Complex.I * (α * k) * (-ξ₀)) •
            modulateLp (-ξ₀) (translateLp (α * k + -t₀) g)) := by
          rw [translateLp_modulateLp_comm (α * k) (-ξ₀), timeFreqShiftLp_apply, translateLp_add]
          push_cast; rfl
      _ = Complex.exp (-2 * Real.pi * Complex.I * (α * k) * (-ξ₀)) •
            modulateLp (-ξ₀ + β * m) (translateLp (-t₀ + α * k) g) := by
          rw [map_smul, ← modulateLp_add, add_comm (β * (m : ℝ)) (-ξ₀),
            add_comm (α * (k : ℝ)) (-t₀)]
      _ = Complex.exp (2 * Real.pi * Complex.I * (α * k * ξ₀ - t₀ * (β * m))) •
            timeFreqShiftLp (-t₀) (-ξ₀) (gaborSystemLp g α β (k, m)) := by
          symm
          rw [gaborSystemLp_apply, timeFreqShiftLp_apply, timeFreqShiftLp_apply,
            translateLp_modulateLp_comm (-t₀) (β * m), timeFreqShiftLp_apply, map_smul,
            smul_smul, ← Complex.exp_add, ← modulateLp_add, ← translateLp_add]
          congr 2; push_cast; ring
  rw [orthonormal_iff_ite]; intro i j
  rw [hmap i, hmap j, inner_smul_left, inner_smul_right,
    (timeFreqShiftLp (-t₀) (-ξ₀)).inner_map_map, orthonormal_iff_ite.mp horth i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast,
      ← Complex.exp_add]
    rw [show 2 * (Real.pi : ℂ) * -Complex.I *
          ((α : ℂ) * (i.1 : ℂ) * (ξ₀ : ℂ) - (t₀ : ℂ) * ((β : ℂ) * (i.2 : ℂ))) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((α : ℂ) * (i.1 : ℂ) * (ξ₀ : ℂ) - (t₀ : ℂ) * ((β : ℂ) * (i.2 : ℂ))) = 0 by ring,
      Complex.exp_zero]
  · simp [hij]

private lemma integrable_sq_mul_norm_sq_reduce {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1) (t₀ ξ₀ : ℝ)
    (ht : Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖g t‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : ℝ ↦
      (ξ - ξ₀) ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ‖ ^ 2) volume) :
    let g₀ := Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (timeFreqShiftLp (-t₀) (-ξ₀) g)
    Integrable (fun t : ℝ ↦ t ^ 2 * ‖g₀ t‖ ^ 2) volume ∧
      Integrable (fun ξ : ℝ ↦
        ξ ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ‖ ^ 2) volume := by
  let g₁ := timeFreqShiftLp (-t₀) (-ξ₀) g
  have ht₁ : Integrable (fun t : ℝ ↦ t ^ 2 * ‖g₁ t‖ ^ 2) volume := by
    have hshift : Integrable (fun t : ℝ ↦ t ^ 2 * ‖g (t + t₀)‖ ^ 2) volume := by
      simpa only [add_sub_cancel_right] using ht.comp_add_right t₀
    refine hshift.congr ?_
    filter_upwards [coeFn_timeFreqShiftLp (-t₀) (-ξ₀) g] with t ht_eq
    rw [ht_eq, timeFreqShiftFun_apply, sub_neg_eq_add, norm_mul]
    have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-ξ₀ : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-ξ₀ : ℝ) : ℂ) * (t : ℂ) =
          ((2 * Real.pi * (-ξ₀) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hξ₁ : Integrable
      (fun ξ : ℝ ↦ ξ ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g₁ : ℝ → ℂ) ξ‖ ^ 2) volume := by
    have hshift : Integrable
        (fun ξ : ℝ ↦ ξ ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) (ξ + ξ₀)‖ ^ 2) volume := by
      simpa only [add_sub_cancel_right] using hξ.comp_add_right ξ₀
    refine hshift.congr ?_
    have hF1 : Lp.fourierTransformₗᵢ ℝ ℂ g₁ =
        Complex.exp (2 * Real.pi * Complex.I * ((-t₀ : ℝ) : ℂ) * ((-ξ₀ : ℝ) : ℂ)) •
          timeFreqShiftLp (-ξ₀) t₀ (Lp.fourierTransformₗᵢ ℝ ℂ g) := by
      simpa only [g₁, neg_neg] using fourierTransform_timeFreqShiftLp (-t₀) (-ξ₀) g
    filter_upwards [Lp.coeFn_smul
        (Complex.exp (2 * Real.pi * Complex.I * ((-t₀ : ℝ) : ℂ) * ((-ξ₀ : ℝ) : ℂ)))
        (timeFreqShiftLp (-ξ₀) t₀ (Lp.fourierTransformₗᵢ ℝ ℂ g)),
      coeFn_timeFreqShiftLp (-ξ₀) t₀ (Lp.fourierTransformₗᵢ ℝ ℂ g)] with ξ hsmul htfs
    rw [hF1, hsmul, Pi.smul_apply, smul_eq_mul, htfs, timeFreqShiftFun_apply, sub_neg_eq_add,
      norm_mul, norm_mul]
    have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-t₀ : ℝ) : ℂ) *
        ((-ξ₀ : ℝ) : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-t₀ : ℝ) : ℂ) * ((-ξ₀ : ℝ) : ℂ) =
          ((2 * Real.pi * (-t₀) * (-ξ₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t₀ : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (t₀ : ℂ) * (ξ : ℂ) =
          ((2 * Real.pi * t₀ * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [h1, h2, one_mul, one_mul]
  let g₀ := Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' g₁
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have ht₀ : Integrable (fun t : ℝ ↦ t ^ 2 * ‖g₀ t‖ ^ 2) volume := by
    have hcomp : Integrable (fun t : ℝ ↦ (α * t) ^ 2 * ‖g₁ (α * t)‖ ^ 2) volume :=
      (integrable_comp_mul_left_iff (fun t : ℝ ↦ t ^ 2 * ‖g₁ t‖ ^ 2) hα.ne').mpr ht₁
    refine (hcomp.const_mul α⁻¹).congr ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv α hα.ne' g₁] with t ht_eq
    rw [ht_eq, hfin]
    simp only [Complex.real_smul, norm_mul, Complex.norm_real, abs_of_pos hα,
      Real.norm_of_nonneg (Real.rpow_nonneg hα.le _), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hα.le]
    norm_num; field_simp [hα.ne']
  have hinv : α⁻¹ = β := inv_eq_of_mul_eq_one_right hcrit
  have hξ₀ : Integrable
      (fun ξ : ℝ ↦ ξ ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ‖ ^ 2) volume := by
    have hcomp : Integrable
        (fun ξ : ℝ ↦ (β * ξ) ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g₁ : ℝ → ℂ) (β * ξ)‖ ^ 2)
        volume :=
      (integrable_comp_mul_left_iff
        (fun ξ : ℝ ↦ ξ ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g₁ : ℝ → ℂ) ξ‖ ^ 2) hβ.ne').mpr hξ₁
    refine (hcomp.const_mul β⁻¹).congr ?_
    rw [show Lp.fourierTransformₗᵢ ℝ ℂ g₀ =
        Lp.dilateLinearIsometryEquiv ℝ ℂ β hβ.ne' (Lp.fourierTransformₗᵢ ℝ ℂ g₁) from
      (fourierTransform_dilateLinearIsometryEquiv hα.ne' g₁).trans
        (congrFun (congrArg DFunLike.coe
          (dilateLinearIsometryEquiv_congr (inv_ne_zero hα.ne') hβ.ne' hinv)) _)]
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv β hβ.ne'
      (Lp.fourierTransformₗᵢ ℝ ℂ g₁)] with ξ hξ_eq
    rw [hξ_eq, hfin]
    simp only [Complex.real_smul, norm_mul, Complex.norm_real, abs_of_pos hβ,
      Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hβ.le]
    norm_num; field_simp [hβ.ne']
  exact ⟨ht₀, hξ₀⟩

private lemma memLp_mul_id {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Integrable (fun t : ℝ ↦ t ^ 2 * ‖f t‖ ^ 2) volume) :
    MemLp (fun t : ℝ ↦ (t : ℂ) * f t) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))).mpr
    (hf.congr (.of_forall fun t ↦ by
      change t ^ 2 * ‖f t‖ ^ 2 = ‖(t : ℂ) * f t‖ ^ 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]))

private lemma inner_gaborSystem_posOp_eq {f Q : Lp ℂ 2 (volume : Measure ℝ)}
    (horth : Orthonormal ℂ (gaborSystemLp f 1 1))
    (hQ : (⇑Q : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (t : ℂ) * f t) (k m : ℤ) :
    ⟪gaborSystemLp f 1 1 (k, m), Q⟫_ℂ = ⟪Q, gaborSystemLp f 1 1 (-k, -m)⟫_ℂ := by
  have h1 : ⟪gaborSystemLp f 1 1 (k, m), Q⟫_ℂ =
      ∫ t : ℝ, ((t : ℂ) * f t) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
          starRingEnd ℂ (f (t - (k : ℝ)))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hQ, coeFn_timeFreqShiftLp (k : ℝ) (m : ℝ) f] with t htQ htf
    rw [RCLike.inner_apply, htQ, gaborSystemLp_apply, one_mul, one_mul, htf,
      timeFreqShiftFun_apply, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    congr 1; congr 1; congr 1; push_cast; ring
  have h2 : ⟪Q, gaborSystemLp f 1 1 (-k, -m)⟫_ℂ =
      ∫ u : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
          f (u + (k : ℝ))) * ((u : ℂ) * starRingEnd ℂ (f u)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hQ, coeFn_timeFreqShiftLp ((-k : ℤ) : ℝ) ((-m : ℤ) : ℝ) f] with u huQ huf
    rw [RCLike.inner_apply, huQ, gaborSystemLp_apply, one_mul, one_mul, huf,
      timeFreqShiftFun_apply]
    simp only [Int.cast_neg, sub_neg_eq_add, map_mul, Complex.conj_ofReal]
    congr 1; congr 1; congr 1; push_cast; ring
  have h3 : (k : ℂ) * ⟪f, gaborSystemLp f 1 1 (-k, -m)⟫_ℂ = 0 := by
    have hf0 : gaborSystemLp f 1 1 (0, 0) = f := by simp [gaborSystemLp_apply]
    have ho := orthonormal_iff_ite.mp horth (0, 0) (-k, -m)
    rw [hf0] at ho; rw [ho]
    by_cases hkm : (0, 0) = (-k, -m)
    · have hk0 : k = 0 := by have := (Prod.mk.injEq 0 0 (-k) (-m)).mp hkm; omega
      simp [hk0]
    · simp [hkm]
  have h3' : ⟪f, gaborSystemLp f 1 1 (-k, -m)⟫_ℂ =
      ∫ u : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
          f (u + (k : ℝ))) * starRingEnd ℂ (f u) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp ((-k : ℤ) : ℝ) ((-m : ℤ) : ℝ) f] with u huf
    rw [RCLike.inner_apply, gaborSystemLp_apply, one_mul, one_mul, huf, timeFreqShiftFun_apply]
    simp only [Int.cast_neg, sub_neg_eq_add]
    congr 1; congr 1; congr 1; push_cast; ring
  have hintA : Integrable (fun u : ℝ ↦
      (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) * f (u + (k : ℝ))) *
        ((u : ℂ) * starRingEnd ℂ (f u))) volume := by
    have hL := L2.integrable_inner (𝕜 := ℂ) Q (gaborSystemLp f 1 1 (-k, -m))
    refine hL.congr ?_
    filter_upwards [hQ, coeFn_timeFreqShiftLp ((-k : ℤ) : ℝ) ((-m : ℤ) : ℝ) f] with u huQ huf
    rw [RCLike.inner_apply, huQ, gaborSystemLp_apply, one_mul, one_mul, huf,
      timeFreqShiftFun_apply]
    simp only [Int.cast_neg, sub_neg_eq_add, map_mul, Complex.conj_ofReal]
    congr 1; congr 1; congr 1; push_cast; ring
  have hintB : Integrable (fun u : ℝ ↦
      (k : ℂ) * ((Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
        f (u + (k : ℝ))) * starRingEnd ℂ (f u))) volume := by
    have hL := (L2.integrable_inner (𝕜 := ℂ) f (gaborSystemLp f 1 1 (-k, -m))).const_mul (k : ℂ)
    refine hL.congr ?_
    filter_upwards [coeFn_timeFreqShiftLp ((-k : ℤ) : ℝ) ((-m : ℤ) : ℝ) f] with u huf
    rw [RCLike.inner_apply, gaborSystemLp_apply, one_mul, one_mul, huf, timeFreqShiftFun_apply]
    simp only [Int.cast_neg, sub_neg_eq_add]
    congr 1; congr 1; congr 1; congr 1; push_cast; ring
  rw [h1, ← integral_add_right_eq_self _ (k : ℝ)]
  have hrew : (fun u : ℝ ↦ (((u + (k : ℝ) : ℝ) : ℂ) * f (u + (k : ℝ))) *
      (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((u + (k : ℝ) : ℝ) : ℂ))) *
        starRingEnd ℂ (f (u + (k : ℝ) - (k : ℝ))))) =
      fun u : ℝ ↦
        (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) * f (u + (k : ℝ))) *
          ((u : ℂ) * starRingEnd ℂ (f u)) +
        (k : ℂ) * ((Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
          f (u + (k : ℝ))) * starRingEnd ℂ (f u)) := by
    ext u
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((u + (k : ℝ) : ℝ) : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((u + (k : ℝ) : ℝ) : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I * ((-m * k : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, exp_two_pi_I_int_mul (-m * k), mul_one]
    rw [add_sub_cancel_right, hexp]; push_cast; ring
  rw [hrew, integral_add hintA hintB, integral_const_mul, ← h2, ← h3', h3, add_zero]

private lemma commutator_pos_mom_eq_zero_of_orthonormal {f Q P_hat : Lp ℂ 2 (volume : Measure ℝ)}
    (horth : Orthonormal ℂ (gaborSystemLp f 1 1))
    (hQ : (⇑Q : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (t : ℂ) * f t)
    (hP : (⇑P_hat : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (ξ : ℂ) * (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ) :
    let P : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm P_hat
    ⟪Q, P⟫_ℂ - ⟪P, Q⟫_ℂ = 0 := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let P : Lp ℂ 2 (volume : Measure ℝ) := F.symm P_hat
  have hFg_map : ∀ a b : ℤ,
      F (gaborSystemLp f 1 1 (a, b)) = gaborSystemLp (F f) 1 1 (b, -a) := fun a b ↦ by
    simp only [gaborSystemLp_apply, one_mul, Int.cast_neg, F,
      fourierTransform_timeFreqShiftLp (a : ℝ) (b : ℝ) f]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((a * b : ℤ) : ℂ) by push_cast; ring,
      exp_two_pi_I_int_mul (a * b), one_smul]
  have horth_F : Orthonormal ℂ (gaborSystemLp (F f) 1 1) := by
    let σ : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun km ↦ (-km.2, km.1), invFun := fun km ↦ (km.2, -km.1),
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hcomp : gaborSystemLp (F f) 1 1 = fun km ↦ F (gaborSystemLp f 1 1 (σ km)) :=
      funext fun ⟨k, m⟩ ↦ by
        dsimp only [σ]
        simpa only [Equiv.coe_fn_mk, neg_neg] using (hFg_map (-m) k).symm
    rw [hcomp, orthonormal_iff_ite]; intro i j
    rw [F.inner_map_map, orthonormal_iff_ite.mp horth]
    simp only [σ.injective.eq_iff]
  have hQ_symm : ∀ k m : ℤ,
      ⟪gaborSystemLp f 1 1 (k, m), Q⟫_ℂ = ⟪Q, gaborSystemLp f 1 1 (-k, -m)⟫_ℂ :=
    inner_gaborSystem_posOp_eq horth hQ
  have hP_symm : ∀ k m : ℤ,
      ⟪P, gaborSystemLp f 1 1 (k, m)⟫_ℂ = ⟪gaborSystemLp f 1 1 (-k, -m), P⟫_ℂ := fun k m ↦ by
    calc ⟪P, gaborSystemLp f 1 1 (k, m)⟫_ℂ
        = ⟪F P, F (gaborSystemLp f 1 1 (k, m))⟫_ℂ := (F.inner_map_map _ _).symm
      _ = ⟪P_hat, gaborSystemLp (F f) 1 1 (m, -k)⟫_ℂ := by
          simp only [P, LinearIsometryEquiv.apply_symm_apply, hFg_map]
      _ = ⟪gaborSystemLp (F f) 1 1 (-m, k), P_hat⟫_ℂ := by
          simpa using (inner_gaborSystem_posOp_eq horth_F hP (-m) k).symm
      _ = ⟪F (gaborSystemLp f 1 1 (-k, -m)), F P⟫_ℂ := by
          simp only [P, LinearIsometryEquiv.apply_symm_apply, hFg_map, neg_neg]
      _ = ⟪gaborSystemLp f 1 1 (-k, -m), P⟫_ℂ := F.inner_map_map _ _
  let hb : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
    HilbertBasis.mkOfOrthogonalEqBot horth
      (isComplete_orthonormal_gaborSystemLp one_pos one_pos (one_mul 1) horth)
  have hb_eq : ∀ km : ℤ × ℤ, hb km = gaborSystemLp f 1 1 km := fun km ↦ by
    simp [hb, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hsum_PQ := hb.hasSum_inner_mul_inner P Q
  have hsum_QP := hb.hasSum_inner_mul_inner Q P
  have hterm : (fun km : ℤ × ℤ ↦ ⟪P, hb km⟫_ℂ * ⟪hb km, Q⟫_ℂ) =
      fun km : ℤ × ℤ ↦ ⟪Q, hb (-km)⟫_ℂ * ⟪hb (-km), P⟫_ℂ := by
    ext ⟨k, m⟩
    simp only [hb_eq, Prod.neg_mk, hP_symm k m, hQ_symm k m, mul_comm]
  rw [hterm] at hsum_PQ
  have hsum_PQ' := (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr hsum_PQ
  change HasSum (fun km : ℤ × ℤ ↦ ⟪Q, hb (-(-km))⟫_ℂ * ⟪hb (-(-km)), P⟫_ℂ) ⟪P, Q⟫_ℂ at hsum_PQ'
  simp only [neg_neg] at hsum_PQ'
  exact sub_eq_zero.mpr (hsum_QP.unique hsum_PQ')

private lemma memLp_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℝ → ℝ} (hk : Integrable k volume) {g : ℝ → F} (hg : MemLp g 2 volume) :
    MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 2 volume :=
  hk.memLp_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg (by norm_num)

private lemma hasDerivAt_convolution_bump_1d (ρ : ContDiffBump (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ dh : ℝ → ℂ, MemLp dh 2 volume ∧
      ∀ x : ℝ, HasDerivAt
        (fun t : ℝ ↦
          (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℝ → ℂ)) (x + t))
        (dh x) 0 := by
  set k : ℝ → ℝ := ρ.normed volume
  have hk_supp : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hk_cd : ContDiff ℝ ∞ k := ρ.contDiff_normed
  set dk : ℝ → ℝ := fun y ↦ fderiv ℝ k y (1 : ℝ)
  have hdk_int : Integrable dk volume :=
    ((hk_cd.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hk_supp.fderiv ℝ).mono fun y hy hzero ↦
        hy (by simp [show fderiv ℝ k y = 0 by simpa [Function.mem_support] using hzero]))
  refine ⟨dk ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℝ → ℂ),
    memLp_convolution_lsmul hdk_int (Lp.memLp f), fun x ↦ ?_⟩
  have hf_loc := (Lp.memLp f).locallyIntegrable (by norm_num)
  have hfd := hk_supp.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (hk_cd.of_le (by simp)) hf_loc x
  have hc' : HasDerivAt (fun t : ℝ ↦ x + t) (1 : ℝ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add x
  have hfd0 : HasFDerivAt (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℝ → ℂ))
      ((fderiv ℝ k ⋆[ContinuousLinearMap.precompL ℝ (ContinuousLinearMap.lsmul ℝ ℝ), volume]
        (f : ℝ → ℂ)) x) (x + (0 : ℝ)) := by
    simpa only [add_zero] using hfd
  refine (hfd0.comp_hasDerivAt 0 hc').congr_deriv ?_
  have hce : Integrable (fun t : ℝ ↦
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℝ (fderiv ℝ k t) (f (x - t)))) volume :=
    (hk_supp.fderiv ℝ).convolutionExists_left _ (hk_cd.continuous_fderiv (by simp)) hf_loc x
  change (∫ t : ℝ,
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℝ (fderiv ℝ k t) (f (x - t)))) (1 : ℝ) =
    ∫ t : ℝ, dk t • f (x - t)
  rw [ContinuousLinearMap.integral_apply hce (1 : ℝ)]; rfl

private lemma commutator_smooth_1d {h dh : ℝ → ℂ} (hh₂ : MemLp h 2 volume)
    (hdh₂ : MemLp dh 2 volume) (hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ h (x + t)) (dh x) 0)
    (ht : Integrable (fun x : ℝ ↦ x ^ 2 * ‖h x‖ ^ 2) volume) :
    let H : Lp ℂ 2 (volume : Measure ℝ) := hh₂.toLp h
    let Q : Lp ℂ 2 (volume : Measure ℝ) := (memLp_mul_id (ht.congr (hh₂.coeFn_toLp.symm.mono
      fun _ hx ↦ by dsimp only; rw [hx]))).toLp _
    let DH : Lp ℂ 2 (volume : Measure ℝ) := hdh₂.toLp dh
    let P : Lp ℂ 2 (volume : Measure ℝ) := (2 * Real.pi * Complex.I)⁻¹ • DH
    ⟪Q, P⟫_ℂ - ⟪P, Q⟫_ℂ = (Complex.I / (2 * Real.pi)) * (‖H‖ ^ 2 : ℂ) := by
  have hint_h2 := hh₂.integrable_norm_pow two_ne_zero
  have hint_dh2 := hdh₂.integrable_norm_pow two_ne_zero
  have hint_xh2 : Integrable (fun x : ℝ ↦ x * ‖h x‖ ^ 2) volume := by
    refine ((hint_h2.add ht).const_mul (1 : ℝ)).mono'
      (continuous_id.aestronglyMeasurable.mul (hh₂.aestronglyMeasurable.norm.pow 2))
      (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h x‖)]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg ‖h x‖]
  have hint_prod : Integrable (fun x : ℝ ↦ |x| * ‖h x‖ * ‖dh x‖) volume := by
    refine ((ht.add hint_dh2).const_mul (1 / 2 : ℝ)).mono'
      ((continuous_id.abs.aestronglyMeasurable.mul hh₂.aestronglyMeasurable.norm).mul
        hdh₂.aestronglyMeasurable.norm) (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    have habs : (|x| * ‖h x‖) ^ 2 = x ^ 2 * ‖h x‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (|x| * ‖h x‖ - ‖dh x‖)]
  have hre_bound (x : ℝ) : ‖x * (star (h x) * dh x).re‖ ≤ |x| * ‖h x‖ * ‖dh x‖ := by
    rw [Real.norm_eq_abs, abs_mul]
    have hre : |(star (h x) * dh x).re| ≤ ‖h x‖ * ‖dh x‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    exact (mul_le_mul_of_nonneg_left hre (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have hint_ibp : Integrable (fun x : ℝ ↦ x * (star (h x) * dh x).re) volume :=
    hint_prod.mono' (continuous_id.aestronglyMeasurable.mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((continuous_star.comp_aestronglyMeasurable hh₂.aestronglyMeasurable).mul
          hdh₂.aestronglyMeasurable))) (.of_forall hre_bound)
  have h2_int : Integrable (fun x : ℝ ↦ 2 * x * (star (h x) * dh x).re) volume := by
    simpa only [mul_assoc] using hint_ibp.const_mul (2 : ℝ)
  have hderiv_prod : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ s * ‖h s‖ ^ 2)
        (‖h x‖ ^ 2 + 2 * x * (star (h x) * dh x).re) x := fun x ↦ by
    have hderiv_x : HasDerivAt (fun s : ℝ ↦ h s) (dh x) x := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - x) 1 x := (hasDerivAt_id x).sub_const x
      refine (((hderiv x).scomp_of_eq x hlin (by simp)).congr_of_eventuallyEq
        (.of_forall fun s ↦ ?_)).congr_deriv (by simp)
      dsimp only [Function.comp_apply]; congr 1; ring
    have hre : HasDerivAt (fun s : ℝ ↦ (h s).re) (dh x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hderiv_x
    have him : HasDerivAt (fun s : ℝ ↦ (h s).im) (dh x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hderiv_x
    have hnorm_sq : HasDerivAt (fun s : ℝ ↦ ‖h s‖ ^ 2) (2 * (star (h x) * dh x).re) x :=
      (((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq (.of_forall fun s ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl)).congr_deriv (by
          simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)
    exact ((hasDerivAt_id x).mul hnorm_sq).congr_deriv (by simp only [id_eq]; ring)
  have hzero : ∫ x : ℝ, (‖h x‖ ^ 2 + 2 * x * (star (h x) * dh x).re) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv_prod (hint_h2.add h2_int) hint_xh2
  rw [integral_add hint_h2 h2_int,
    show ∫ x : ℝ, 2 * x * (star (h x) * dh x).re = 2 * ∫ x : ℝ, x * (star (h x) * dh x).re by
      simp_rw [mul_assoc (2 : ℝ)]; exact integral_const_mul (2 : ℝ) _] at hzero
  have hibp_re : ∫ x : ℝ, x * (star (h x) * dh x).re = -((1 / 2 : ℝ) * ∫ x : ℝ, ‖h x‖ ^ 2) := by
    linarith
  set H : Lp ℂ 2 (volume : Measure ℝ) := hh₂.toLp h
  set Q : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_mul_id (ht.congr (hh₂.coeFn_toLp.symm.mono fun _ hx ↦ by
      dsimp only; rw [hx]))).toLp _
  set DH : Lp ℂ 2 (volume : Measure ℝ) := hdh₂.toLp dh
  set P : Lp ℂ 2 (volume : Measure ℝ) := (2 * Real.pi * Complex.I)⁻¹ • DH
  have hH_norm : ∫ x : ℝ, ‖h x‖ ^ 2 = ‖H‖ ^ 2 := by
    rw [hh₂.norm_toLp_sq]
  have hW_int : Integrable (fun x : ℝ ↦ (x : ℂ) * (star (h x) * dh x)) volume :=
    hint_prod.mono' (Complex.continuous_ofReal.aestronglyMeasurable.mul
      ((continuous_star.comp_aestronglyMeasurable hh₂.aestronglyMeasurable).mul
        hdh₂.aestronglyMeasurable)) (.of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_star, mul_assoc])
  let W : ℂ := ∫ x : ℝ, (x : ℂ) * (star (h x) * dh x)
  have hW_re : W.re = -((1 / 2 : ℝ) * ‖H‖ ^ 2) := by
    rw [← hH_norm, ← hibp_re]
    change (∫ x : ℝ, (x : ℂ) * (star (h x) * dh x)).re = _
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hW_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hQP_eq : ⟪Q, P⟫_ℂ = (2 * Real.pi * Complex.I)⁻¹ * W := by
    rw [inner_smul_right, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(memLp_mul_id (ht.congr (hh₂.coeFn_toLp.symm.mono fun _ hx ↦ by
      dsimp only; rw [hx]))).coeFn_toLp, hh₂.coeFn_toLp, hdh₂.coeFn_toLp] with x hQ_eq hH_eq hDH_eq
    rw [RCLike.inner_apply, hQ_eq, hH_eq, hDH_eq, map_mul, Complex.conj_ofReal]
    change dh x * ((x : ℂ) * star (h x)) = (x : ℂ) * (star (h x) * dh x)
    ring
  have hcomm_im : ⟪Q, P⟫_ℂ - ⟪P, Q⟫_ℂ = 2 * Complex.I * (⟪Q, P⟫_ℂ).im := by
    rw [← inner_conj_symm P Q]; generalize ⟪Q, P⟫_ℂ = z
    apply Complex.ext <;> simp; ring
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hinv_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      Complex.I * ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) := by
    push_cast; field_simp [hpi, Complex.I_ne_zero]; simp [Complex.I_sq]
  have hQP_im : (⟪Q, P⟫_ℂ).im = ‖H‖ ^ 2 / (4 * Real.pi) := by
    rw [hQP_eq, hinv_eq]
    simp [Complex.mul_im, Complex.mul_re, hW_re]
    ring
  dsimp only
  rw [hcomm_im, hQP_im]
  push_cast; field_simp [Real.pi_ne_zero]; ring

private lemma battle_commutator_contradiction (g₀ : Lp ℂ 2 (volume : Measure ℝ))
    (horth : Orthonormal ℂ (gaborSystemLp g₀ 1 1))
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖g₀ t‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ‖ ^ 2) volume) :
    False := by
  let Q : Lp ℂ 2 (volume : Measure ℝ) := (memLp_mul_id ht).toLp _
  let P_hat : Lp ℂ 2 (volume : Measure ℝ) := (memLp_mul_id hξ).toLp _
  let P : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm P_hat
  have hcomm0 : ⟪Q, P⟫_ℂ - ⟪P, Q⟫_ℂ = 0 :=
    commutator_pos_mom_eq_zero_of_orthonormal horth
      (memLp_mul_id ht).coeFn_toLp (memLp_mul_id hξ).coeFn_toLp
  have hg₀_norm : ‖g₀‖ = 1 := by
    simpa [gaborSystemLp_apply] using horth.1 (0, 0)
  let φ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  let h : ℕ → ℝ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g₀ : ℝ → ℂ)
  have hh_mem : ∀ n : ℕ, MemLp (h n) 2 volume := fun n ↦
    memLp_convolution_lsmul (φ n).integrable_normed (Lp.memLp g₀)
  let H : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hh_mem n).toLp (h n)
  have hr_lim := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) zero_lt_one
  have hH_tend : Tendsto H atTop (𝓝 g₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top hr_lim
      (Lp.memLp g₀)
    have he' : Tendsto (fun n ↦ (eLpNorm (h n - (g₀ : ℝ → ℂ)) 2 volume).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp he
      rw [ENNReal.toReal_zero] at hc
      exact hc
    refine he'.congr fun n ↦ ?_
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (H n) g₀ |>.trans
      ((hh_mem n).coeFn_toLp.sub .rfl))]
  let Qn : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    let k := (φ n).normed volume
    let yk : ℝ → ℝ := fun y ↦ y * k y
    have hyk_int : Integrable yk volume :=
      (continuous_id.mul (φ n).continuous_normed).integrable_of_hasCompactSupport
        ((φ n).hasCompactSupport_normed.mul_left)
    let t1 := memLp_convolution_lsmul hyk_int (Lp.memLp g₀)
    let t2 := memLp_convolution_lsmul (φ n).integrable_normed (Lp.memLp Q)
    t1.toLp _ + t2.toLp _
  have hQn_ae : ∀ n : ℕ, (⇑(Qn n) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (x : ℂ) * H n x := by
    intro n
    set k := (φ n).normed volume
    set yk : ℝ → ℝ := fun y ↦ y * k y
    have hyk_int : Integrable yk volume :=
      (continuous_id.mul (φ n).continuous_normed).integrable_of_hasCompactSupport
        ((φ n).hasCompactSupport_normed.mul_left)
    let t1 := memLp_convolution_lsmul hyk_int (Lp.memLp g₀)
    let t2 := memLp_convolution_lsmul (φ n).integrable_normed (Lp.memLp Q)
    have hpt : ∀ x : ℝ,
        (x : ℂ) * h n x =
          (yk ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g₀ : ℝ → ℂ)) x +
            (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Q : ℝ → ℂ)) x := by
      intro x
      have hg₀_loc := (Lp.memLp g₀).locallyIntegrable (by norm_num)
      have hQ_loc := (Lp.memLp Q).locallyIntegrable (by norm_num)
      have hint1 : Integrable (fun y : ℝ ↦ k y • (g₀ : ℝ → ℂ) (x - y)) volume :=
        (φ n).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          (φ n).continuous_normed hg₀_loc x
      have hint2 : Integrable (fun y : ℝ ↦ yk y • (g₀ : ℝ → ℂ) (x - y)) volume :=
        ((φ n).hasCompactSupport_normed.mul_left).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (continuous_id.mul (φ n).continuous_normed) hg₀_loc x
      have hint3 : Integrable (fun y : ℝ ↦ k y • (Q : ℝ → ℂ) (x - y)) volume :=
        (φ n).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          (φ n).continuous_normed hQ_loc x
      have hkQ_ae : (fun y : ℝ ↦ k y • (Q : ℝ → ℂ) (x - y)) =ᵐ[volume]
          fun y : ℝ ↦ k y • (((x - y : ℝ) : ℂ) * (g₀ : ℝ → ℂ) (x - y)) := by
        filter_upwards [(Measure.measurePreserving_sub_left
            (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
          (memLp_mul_id ht).coeFn_toLp] with y hy
        dsimp only [Function.comp_apply] at hy
        rw [hy]
      have hkQ_eq : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Q : ℝ → ℂ)) x =
          ∫ y : ℝ, k y • (((x - y : ℝ) : ℂ) * (g₀ : ℝ → ℂ) (x - y)) :=
        integral_congr_ae hkQ_ae
      rw [hkQ_eq]
      change (x : ℂ) * ∫ y : ℝ, k y • (g₀ : ℝ → ℂ) (x - y) =
        (∫ y : ℝ, yk y • (g₀ : ℝ → ℂ) (x - y)) +
          ∫ y : ℝ, k y • (((x - y : ℝ) : ℂ) * (g₀ : ℝ → ℂ) (x - y))
      rw [← integral_const_mul, ← integral_add hint2 (hint3.congr hkQ_ae)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [yk, Complex.real_smul]; push_cast; ring
    filter_upwards [Lp.coeFn_add (t1.toLp _) (t2.toLp _), t1.coeFn_toLp, t2.coeFn_toLp,
      (hh_mem n).coeFn_toLp] with x hadd ht1 ht2 hhx
    change (⇑(t1.toLp _ + t2.toLp _) : ℝ → ℂ) x = (x : ℂ) * H n x
    rw [hadd, Pi.add_apply, ht1, ht2, hhx, hpt]
  have hQ_tend : Tendsto Qn atTop (𝓝 Q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub_le : ∀ n : ℕ, ‖Qn n - Q‖ ≤
        (φ n).rOut * ‖g₀‖ +
          (eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Q : ℝ → ℂ) -
            (Q : ℝ → ℂ)) 2 volume).toReal := by
      intro n
      set k := (φ n).normed volume
      set yk : ℝ → ℝ := fun y ↦ y * k y
      have hyk_int : Integrable yk volume :=
        (continuous_id.mul (φ n).continuous_normed).integrable_of_hasCompactSupport
          ((φ n).hasCompactSupport_normed.mul_left)
      let t1 := memLp_convolution_lsmul hyk_int (Lp.memLp g₀)
      let t2 := memLp_convolution_lsmul (φ n).integrable_normed (Lp.memLp Q)
      change ‖t1.toLp _ + t2.toLp _ - Q‖ ≤ _
      rw [show t1.toLp _ + t2.toLp _ - Q = t1.toLp _ + (t2.toLp _ - Q) by abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Lp.norm_toLp]
        have he := eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
          hyk_int.aestronglyMeasurable (Lp.aestronglyMeasurable g₀) (p := 2) (by norm_num)
        have hL : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ ≤ 1 := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
        have hyk_L1 : eLpNorm yk 1 volume ≤ ENNReal.ofReal (φ n).rOut := by
          rw [eLpNorm_one_eq_lintegral_eNorm hyk_int.aestronglyMeasurable]
          have hpt_le : ∀ y : ℝ, ‖yk y‖ₑ ≤ ENNReal.ofReal ((φ n).rOut * k y) := fun y ↦ by
            by_cases hk0 : k y = 0
            · simp [yk, hk0]
            · have hy_ball : y ∈ Metric.ball (0 : ℝ) (φ n).rOut := by
                rw [← (φ n).support_normed_eq (μ := volume)]; exact hk0
              rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy_ball
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed y)]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right hy_ball.le ((φ n).nonneg_normed y))
          calc ∫⁻ y : ℝ, ‖yk y‖ₑ
              ≤ ∫⁻ y : ℝ, ENNReal.ofReal ((φ n).rOut * k y) := lintegral_mono hpt_le
            _ = ENNReal.ofReal (∫ y : ℝ, (φ n).rOut * k y) := by
                rw [ofReal_integral_eq_lintegral_ofReal
                  ((φ n).integrable_normed.const_mul _) (.of_forall fun y ↦
                    mul_nonneg (φ n).rOut_pos.le ((φ n).nonneg_normed y))]
            _ = ENNReal.ofReal (φ n).rOut := by
                rw [integral_const_mul, (φ n).integral_normed, mul_one]
        have hle' : eLpNorm (yk ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g₀ : ℝ → ℂ)) 2 volume ≤
            ENNReal.ofReal (φ n).rOut * eLpNorm (g₀ : ℝ → ℂ) 2 volume := by
          calc _ ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ * eLpNorm yk 1 volume *
                  eLpNorm (g₀ : ℝ → ℂ) 2 volume := he
            _ ≤ 1 * ENNReal.ofReal (φ n).rOut * eLpNorm (g₀ : ℝ → ℂ) 2 volume := by gcongr
            _ = ENNReal.ofReal (φ n).rOut * eLpNorm (g₀ : ℝ → ℂ) 2 volume := by simp
        exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.eLpNorm_ne_top g₀)) hle').trans_eq (by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (φ n).rOut_pos.le, ← Lp.norm_def])
      · refine le_of_eq ?_
        rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (t2.toLp _) Q |>.trans
          (t2.coeFn_toLp.sub .rfl))]
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (φ n).rOut * ‖g₀‖ +
        (eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Q : ℝ → ℂ) -
          (Q : ℝ → ℂ)) 2 volume).toReal) atTop (𝓝 0) := by
      have heQ := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
        hr_lim (Lp.memLp Q)
      have heQ' : Tendsto (fun n : ℕ ↦ (eLpNorm
          ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Q : ℝ → ℂ) -
            (Q : ℝ → ℂ)) 2 volume).toReal) atTop (𝓝 0) := by
        have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heQ
        rw [ENNReal.toReal_zero] at hc
        exact hc
      have h0 : Tendsto (fun n : ℕ ↦ (φ n).rOut * ‖g₀‖) atTop (𝓝 (0 * ‖g₀‖)) :=
        hr_lim.mul_const ‖g₀‖
      rw [zero_mul] at h0
      simpa only [zero_add] using h0.add heQ'
    exact squeeze_zero (fun n ↦ norm_nonneg _) hsub_le hlim_rhs
  let kc : ℕ → ℝ → ℂ := fun n y ↦ (((φ n).normed volume y : ℝ) : ℂ)
  have hkc_supp : ∀ n : ℕ, HasCompactSupport (kc n) := fun n ↦
    (φ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hkc_cd : ∀ n : ℕ, ContDiff ℝ ∞ (kc n) := fun n ↦
    Complex.ofRealCLM.contDiff.comp (φ n).contDiff_normed
  let σ₀ : ℕ → SchwartzMap ℝ ℂ := fun n ↦ (hkc_supp n).toSchwartzMap (hkc_cd n)
  let σ : ℕ → SchwartzMap ℝ ℂ := fun n ↦ 𝓕 (σ₀ n)
  have hσ_norm : ∀ n : ℕ, ∀ ξ : ℝ, ‖σ n ξ‖ ≤ 1 := fun n ξ ↦ by
    change ‖(𝓕 (σ₀ n)) ξ‖ ≤ 1
    rw [SchwartzMap.fourier_coe]
    calc ‖𝓕 (σ₀ n : ℝ → ℂ) ξ‖
        ≤ ∫ y : ℝ, ‖(σ₀ n : ℝ → ℂ) y‖ :=
          VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      _ = ∫ y : ℝ, (φ n).normed volume y := integral_congr_ae (.of_forall fun y ↦ by
            change ‖kc n y‖ = (φ n).normed volume y
            rw [Complex.norm_real, Real.norm_of_nonneg ((φ n).nonneg_normed y)])
      _ = 1 := (φ n).integral_normed (μ := volume)
  have hσ_tend : ∀ ξ : ℝ, Tendsto (fun n : ℕ ↦ σ n ξ) atTop (𝓝 (1 : ℂ)) := fun ξ ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hcont0 : ContinuousAt (fun y : ℝ ↦ ((𝐞 (-(y * ξ)) : Circle) : ℂ) - 1) 0 :=
      (by fun_prop : Continuous fun y : ℝ ↦ ((𝐞 (-(y * ξ)) : Circle) : ℂ) - 1).continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_lim) δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrn : (φ n).rOut < δ := by
      have hdist := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (φ n).rOut_pos.le] at hdist
    have hσ_eq : σ n ξ - 1 =
        ∫ y : ℝ, ((φ n).normed volume y : ℂ) * (((𝐞 (-(y * ξ)) : Circle) : ℂ) - 1) := by
      change (𝓕 (σ₀ n)) ξ - 1 = _
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      have hint_kc : Integrable (fun y : ℝ ↦ ((𝐞 (-(y * ξ)) : Circle) : ℂ) * kc n y) volume :=
        ((σ₀ n).integrable).bdd_smul 1
          (by fun_prop : Continuous fun y : ℝ ↦
            ((𝐞 (-(y * ξ)) : Circle) : ℂ)).aestronglyMeasurable
          (.of_forall fun y ↦ by simp)
      have hint_k : Integrable (fun y : ℝ ↦ ((φ n).normed volume y : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (φ n).integrable_normed
      have h1 : (1 : ℂ) = ∫ y : ℝ, ((φ n).normed volume y : ℂ) := by
        rw [← Complex.ofReal_one, ← (φ n).integral_normed (μ := volume)]
        exact (Complex.ofRealCLM.integral_comp_comm (φ n).integrable_normed).symm
      have hfk : (∫ v : ℝ, 𝐞 (-⟪v, ξ⟫_ℝ) • (σ₀ n : ℝ → ℂ) v) =
          ∫ y : ℝ, ((𝐞 (-(y * ξ)) : Circle) : ℂ) * kc n y := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        dsimp only [σ₀]
        rw [mul_comm ξ y, HasCompactSupport.toSchwartzMap_toFun]
      conv_lhs => rw [hfk, h1, ← integral_sub hint_kc hint_k]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [kc]; ring
    rw [Complex.dist_eq, hσ_eq]
    have hbound_int : Integrable (fun y : ℝ ↦ (ε / 2) * (φ n).normed volume y) volume :=
      (φ n).integrable_normed.const_mul (ε / 2)
    have hle_half : ‖∫ y : ℝ, ((φ n).normed volume y : ℂ) *
        (((𝐞 (-(y * ξ)) : Circle) : ℂ) - 1)‖ ≤ ε / 2 := by
      calc ‖∫ y : ℝ, ((φ n).normed volume y : ℂ) * (((𝐞 (-(y * ξ)) : Circle) : ℂ) - 1)‖
          ≤ ∫ y : ℝ, ‖((φ n).normed volume y : ℂ) *
              (((𝐞 (-(y * ξ)) : Circle) : ℂ) - 1)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, (ε / 2) * (φ n).normed volume y := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hbound_int
              (.of_forall fun y ↦ ?_)
            by_cases hk0 : (φ n).normed volume y = 0
            · simp [hk0]
            · have hy_ball : y ∈ Metric.ball (0 : ℝ) (φ n).rOut := by
                rw [← (φ n).support_normed_eq (μ := volume)]; exact hk0
              have hy_dist : dist y 0 < δ := hy_ball.trans hrn
              have hdiff := hδ hy_dist
              have h0 : ((𝐞 (-(0 * ξ)) : Circle) : ℂ) - 1 = 0 := by simp
              rw [h0, dist_zero_right] at hdiff
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
              exact (mul_le_mul_of_nonneg_left hdiff.le ((φ n).nonneg_normed y)).trans_eq
                (mul_comm _ _)
        _ = ε / 2 := by rw [integral_const_mul, (φ n).integral_normed (μ := volume), mul_one]
    exact lt_of_le_of_lt hle_half (half_lt_self hε)
  have hFH_ae : ∀ n : ℕ, (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (H n)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ σ n ξ * (Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ := fun n ↦ by
    have hT_eq : Lp.fourierMultiplierCLM ℂ ((σ n).toLp ∞ volume) g₀ = H n := by
      refine Lp.ext ?_
      filter_upwards [(σ n).coeFn_fourierMultiplierCLM_toLp g₀, (hh_mem n).coeFn_toLp]
        with x h1 h2
      rw [h1, h2]
      dsimp only [σ]
      rw [FourierTransform.fourierInv_fourier_eq]
      change ∫ y : ℝ, (σ₀ n) (x - y) • (g₀ : ℝ → ℂ) y =
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g₀ : ℝ → ℂ)) x
      rw [convolution_eq_swap]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [σ₀]
      rw [HasCompactSupport.toSchwartzMap_toFun]
      simp [kc, Complex.real_smul]
    rw [← hT_eq]
    have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ (Lp.fourierMultiplierCLM ℂ ((σ n).toLp ∞ volume) g₀) =
        ((σ n).toLp ∞ volume • Lp.fourierTransformₗᵢ ℝ ℂ g₀ : Lp ℂ 2 (volume : Measure ℝ)) :=
      Lp.fourier_fourierMultiplierCLM ((σ n).toLp ∞ volume) g₀
    rw [hF_eq]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((σ n).toLp ∞ volume)
        (Lp.fourierTransformₗᵢ ℝ ℂ g₀),
      (σ n).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  have hdh_all : ∀ n : ℕ, ∃ dh : ℝ → ℂ, MemLp dh 2 volume ∧
      ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ h n (x + t)) (dh x) 0 := fun n ↦
    hasDerivAt_convolution_bump_1d (φ n) g₀
  let DH : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    (hdh_all n).choose_spec.1.toLp (hdh_all n).choose
  let Pn : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    (2 * Real.pi * Complex.I)⁻¹ • DH n
  have hPn_hat : ∀ n : ℕ, (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Pn n)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ σ n ξ * (P_hat : ℝ → ℂ) ξ := fun n ↦ by
    have hpi : (2 * Real.pi * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hderiv_n := coeFn_fourier_toLp_of_hasDerivAt_line (v := (1 : ℝ)) (hh_mem n)
      (hdh_all n).choose_spec.1 fun x ↦ by
        simpa only [smul_eq_mul, mul_one] using (hdh_all n).choose_spec.2 x
    have hF_Pn : Lp.fourierTransformₗᵢ ℝ ℂ (Pn n) =
        (2 * Real.pi * Complex.I)⁻¹ • Lp.fourierTransformₗᵢ ℝ ℂ (DH n) := by
      simp [Pn]
    filter_upwards [Lp.coeFn_smul (2 * Real.pi * Complex.I)⁻¹
        (Lp.fourierTransformₗᵢ ℝ ℂ (DH n)),
      hderiv_n, hFH_ae n, (memLp_mul_id hξ).coeFn_toLp] with ξ hsmul hd hFH hPhat
    rw [hF_Pn, hsmul, Pi.smul_apply, smul_eq_mul]
    change (2 * Real.pi * Complex.I)⁻¹ *
        ⇑(𝓕 ((hdh_all n).choose_spec.1.toLp (hdh_all n).choose) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      σ n ξ * (P_hat : ℝ → ℂ) ξ
    have hFH' : (⇑(𝓕 ((hh_mem n).toLp (h n)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
        σ n ξ * (Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ := hFH
    rw [hd, hFH', hPhat]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    rw [show (2 * Real.pi * Complex.I)⁻¹ *
        (2 * Real.pi * Complex.I * (ξ : ℂ) * (σ n ξ * (Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ)) =
        ((2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I)) *
          (σ n ξ * ((ξ : ℂ) * (Lp.fourierTransformₗᵢ ℝ ℂ g₀ : ℝ → ℂ) ξ)) by ring,
      inv_mul_cancel₀ hpi, one_mul]
  have hP_tend : Tendsto Pn atTop (𝓝 P) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n : ℕ, ‖Pn n - P‖ ^ 2 =
        ∫ ξ : ℝ, ‖σ n ξ - 1‖ ^ 2 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2 := fun n ↦ by
      rw [show ‖Pn n - P‖ = ‖Lp.fourierTransformₗᵢ ℝ ℂ (Pn n - P)‖ from
          ((Lp.fourierTransformₗᵢ ℝ ℂ).norm_map _).symm,
        map_sub, show Lp.fourierTransformₗᵢ ℝ ℂ P = P_hat from
          LinearIsometryEquiv.apply_symm_apply _ P_hat,
        ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.fourierTransformₗᵢ ℝ ℂ (Pn n)) P_hat, hPn_hat n]
        with ξ hsub hPn
      rw [hsub, Pi.sub_apply, hPn, ← sub_one_mul, norm_mul, mul_pow]
    have hsq_tend : Tendsto (fun n : ℕ ↦ ‖Pn n - P‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_eq]
      have hdom : Integrable (fun ξ : ℝ ↦ 4 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2) volume :=
        ((Lp.memLp P_hat).integrable_norm_pow two_ne_zero).const_mul 4
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable
          (fun ξ : ℝ ↦ ‖σ n ξ - 1‖ ^ 2 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2) volume := fun n ↦
        ((((σ n).continuous.sub continuous_const).norm.pow 2).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable P_hat).norm.pow 2)
      have hbound_dom : ∀ n : ℕ, ∀ᵐ ξ : ℝ ∂volume,
          ‖‖σ n ξ - 1‖ ^ 2 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2‖ ≤ 4 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2 :=
        fun n ↦ .of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          have hle2 : ‖σ n ξ - 1‖ ≤ 2 :=
            (norm_sub_le (σ n ξ) 1).trans (by linarith [hσ_norm n ξ, norm_one (α := ℂ)])
          have hsq4 : ‖σ n ξ - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (σ n ξ - 1)]
          exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
      have hpt_lim : ∀ᵐ ξ : ℝ ∂volume,
          Tendsto (fun n : ℕ ↦ ‖σ n ξ - 1‖ ^ 2 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2) atTop (𝓝 0) :=
        .of_forall fun ξ ↦ by
          have hsub : Tendsto (fun n : ℕ ↦ ‖σ n ξ - 1‖ ^ 2) atTop (𝓝 0) := by
            have hc := (((hσ_tend ξ).sub (tendsto_const_nhds (x := (1 : ℂ)))).norm).pow 2
            rwa [sub_self, norm_zero, zero_pow two_ne_zero] at hc
          simpa using hsub.mul_const (‖(P_hat : ℝ → ℂ) ξ‖ ^ 2)
      simpa using tendsto_integral_of_dominated_convergence
        (fun ξ ↦ 4 * ‖(P_hat : ℝ → ℂ) ξ‖ ^ 2) hmeas hdom hbound_dom hpt_lim
    have hsqrt_tend := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt_tend
  have hcomm_n : ∀ n : ℕ, ⟪Qn n, Pn n⟫_ℂ - ⟪Pn n, Qn n⟫_ℂ =
      (Complex.I / (2 * Real.pi)) * (‖H n‖ ^ 2 : ℂ) := fun n ↦ by
    have htn : Integrable (fun x : ℝ ↦ x ^ 2 * ‖h n x‖ ^ 2) volume := by
      have hQn_sq : Integrable (fun x : ℝ ↦ ‖(Qn n : ℝ → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp (Qn n)).integrable_norm_pow two_ne_zero
      refine hQn_sq.congr ?_
      filter_upwards [hQn_ae n, (hh_mem n).coeFn_toLp] with x hqx hHx
      rw [hqx, hHx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hQn_eq : Qn n =
        (memLp_mul_id (htn.congr ((hh_mem n).coeFn_toLp.symm.mono fun _ hx ↦ by
          dsimp only; rw [hx]))).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [hQn_ae n, (hh_mem n).coeFn_toLp,
        (memLp_mul_id (htn.congr ((hh_mem n).coeFn_toLp.symm.mono fun _ hx ↦ by
          dsimp only; rw [hx]))).coeFn_toLp] with x h1 h2 h3
      rw [h1, h3, h2]
    rw [hQn_eq]
    exact commutator_smooth_1d (hh_mem n) (hdh_all n).choose_spec.1 (hdh_all n).choose_spec.2 htn
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ⟪Qn n, Pn n⟫_ℂ - ⟪Pn n, Qn n⟫_ℂ) atTop
      (𝓝 (⟪Q, P⟫_ℂ - ⟪P, Q⟫_ℂ)) :=
    (hQ_tend.inner hP_tend).sub (hP_tend.inner hQ_tend)
  simp_rw [hcomm_n] at hlim_lhs
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (Complex.I / (2 * Real.pi)) * (‖H n‖ ^ 2 : ℂ)) atTop
      (𝓝 ((Complex.I / (2 * Real.pi)) * (‖g₀‖ ^ 2 : ℂ))) := by
    have hnorm_sq : Tendsto (fun n : ℕ ↦ (‖H n‖ ^ 2 : ℂ)) atTop (𝓝 (‖g₀‖ ^ 2 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hH_tend.norm)).pow 2
    exact tendsto_const_nhds.mul hnorm_sq
  have hlim_eq := tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [hcomm0, hg₀_norm, Complex.ofReal_one, one_pow, mul_one] at hlim_eq
  exact div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hlim_eq.symm

/-- **Classical second-moment Balian–Low theorem (`L²` form)**: if `g : Lp ℂ 2 (volume : Measure ℝ)`
generates an orthonormal Gabor system at critical sampling `α * β = 1` (`0 < α`, `0 < β`), then
for any time-frequency centers `t₀, ξ₀ : ℝ`, `g` and its `L²` Fourier transform cannot both have
finite second moment: either `∫ (t - t₀)^2 |g(t)|^2 dt = ∞` or `∫ (ξ - ξ₀)^2 |𝓕 g(ξ)|^2 dξ = ∞`.
-/
theorem not_integrable_secondMoment_of_orthonormal_gaborSystemLp
    (g : Lp ℂ 2 (volume : Measure ℝ)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcrit : α * β = 1)
    (t₀ ξ₀ : ℝ) (horth : Orthonormal ℂ (gaborSystemLp g α β)) :
    ¬ (Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖g t‖ ^ 2) volume ∧
      Integrable (fun ξ : ℝ ↦
        (ξ - ξ₀) ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ‖ ^ 2) volume) := by
  rintro ⟨ht, hξ⟩
  obtain ⟨ht₀, hξ₀⟩ := integrable_sq_mul_norm_sq_reduce hα hβ hcrit t₀ ξ₀ ht hξ
  exact battle_commutator_contradiction _
    (orthonormal_dilate_critical hα hcrit (gaborSystemLp_timeFreqShiftLp_orthonormal t₀ ξ₀ horth))
    ht₀ hξ₀

/-- **Classical second-moment Balian–Low theorem (function-level `L¹ ∩ L²` form)**: if
`g ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` generates an orthonormal Gabor system at critical sampling
`α * β = 1` (`0 < α`, `0 < β`), then for any centers `t₀, ξ₀ : ℝ`, `g` and `𝓕 g` cannot both have
finite second moment. -/
theorem not_integrable_secondMoment_fun_of_orthonormal_gaborSystemLp {g : ℝ → ℂ}
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcrit : α * β = 1) (t₀ ξ₀ : ℝ)
    (horth : Orthonormal ℂ (gaborSystemLp (hg₂.toLp g) α β)) :
    ¬ (Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖g t‖ ^ 2) volume ∧
      Integrable (fun ξ : ℝ ↦ (ξ - ξ₀) ^ 2 * ‖𝓕 g ξ‖ ^ 2) volume) := by
  rintro ⟨ht, hξ⟩
  have ht' : Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖(hg₂.toLp g) t‖ ^ 2) volume :=
    ht.congr (hg₂.coeFn_toLp.symm.mono fun t h ↦ by dsimp only; rw [h])
  have hF : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
    hg₁.coeFn_fourier_toLp hg₂
  have hξ' : Integrable (fun ξ : ℝ ↦
      (ξ - ξ₀) ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hg₂.toLp g) : ℝ → ℂ) ξ‖ ^ 2) volume :=
    hξ.congr (hF.symm.mono fun ξ h ↦ by dsimp only; rw [h])
  exact not_integrable_secondMoment_of_orthonormal_gaborSystemLp (hg₂.toLp g) hα hβ hcrit t₀ ξ₀
    horth ⟨ht', hξ'⟩

end Gabor
