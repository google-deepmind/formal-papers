module

public import PaperLib.Analysis.WaveletMRA.ShiftOrthogonality
public import PaperLib.Analysis.WaveletMRA.ShannonSampling

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Mallat–Meyer Wavelet Construction for Complex Dyadic MRAs

Given a complex dyadic multiresolution analysis (MRA) $(V_k)_{k \in \mathbb{Z}}$ in
$L^2(\mathbb{R}, \mathbb{C})$ with scaling function $\varphi \in V_0$, this module constructs the
detail subspaces $W_k = V_{k+1} \cap V_k^\perp$, proves the orthogonal Hilbert decomposition
$L^2(\mathbb{R}, \mathbb{C}) = \bigoplus_{k \in \mathbb{Z}} W_k$, constructs the canonical
Mallat–Meyer mother wavelet
$$\psi = \sum_{k \in \mathbb{Z}} (-1)^{1 - k}\,\overline{c_{1 - k}}\,\varphi_{1, k} \in W_0$$
from $c_n = \langle \varphi_{1, n}, \varphi \rangle$, proves via $L^2(\mathbb{T}_{2\pi})$ spectral
transfer and the QMF identities of `ShiftOrthogonality` that $\{T_n \psi\}_{n \in \mathbb{Z}}$ is
a Hilbert basis of $W_0$ and $\{\psi_{k, n}\}_{(k, n) \in \mathbb{Z}^2}$ is a Hilbert basis of
$L^2(\mathbb{R}, \mathbb{C})$, and verifies the classical Shannon MRA as a concrete non-vacuity
witness.

## Main declarations

* **Dyadic atoms & Fourier dilation**: `MeasureTheory.dyadicAtomLp`,
  `MeasureTheory.dyadicAtomLp_def`, `MeasureTheory.coeFn_dyadicAtomLp`,
  `MeasureTheory.dyadicAtomLp_zero`, `MeasureTheory.dilate2_dyadicAtomLp`,
  `MeasureTheory.orthonormal_dyadicAtomLp_level`,
  `MeasureTheory.bochnerPlancherelEquiv_dilateLinearIsometryEquiv`,
  `MeasureTheory.bochnerPlancherelEquiv_dyadicAtomLp_one`.
* **Complex dyadic MRA**: `MeasureTheory.IsComplexDyadicMRA`,
  `MeasureTheory.isComplexDyadicMRA_def`,
  `MeasureTheory.IsComplexDyadicMRA.orthonormal_translateLp`,
  `MeasureTheory.IsComplexDyadicMRA.hilbertBasisLevel`,
  `MeasureTheory.IsComplexDyadicMRA.coe_hilbertBasisLevel`.
* **Detail subspaces & orthogonal decomposition**: `MeasureTheory.mraDetailSpace`,
  `MeasureTheory.mraDetailSpace_def`, `MeasureTheory.mem_mraDetailSpace_iff`,
  `MeasureTheory.isClosed_mraDetailSpace`, `MeasureTheory.completeSpace_mraDetailSpace`,
  `MeasureTheory.mraDetailSpace_dilate_iff`, `MeasureTheory.mraDetailSpace_pairwise_orthogonal`,
  `MeasureTheory.orthogonal_iSup_mraDetailSpace_eq_bot`, `MeasureTheory.iSup_mraDetailSpace_dense`,
  `MeasureTheory.mraWaveletHilbertBasisOfDetailBasis`.
* **Mallat–Meyer mother wavelet & completeness theorem**: `MeasureTheory.mraScalingCoeff`,
  `MeasureTheory.mraWaveletCoeff`, `MeasureTheory.mallatMotherWavelet`,
  `MeasureTheory.hasSum_mallatMotherWavelet`, `MeasureTheory.mraLevelOneSymbol`,
  `MeasureTheory.mraLevelOneFilter`, `MeasureTheory.ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one`,
  `MeasureTheory.mraLowPassSymbol`, `MeasureTheory.mraHighPassSymbol`,
  `MeasureTheory.mraLowPassFilter`, `MeasureTheory.mraHighPassFilter`,
  `MeasureTheory.mraLowPassFilter_qmf`, `MeasureTheory.mraHighPassFilter_ae_eq_canonicalHighPass`,
  `MeasureTheory.orthonormal_translateLp_mallatMotherWavelet`,
  `MeasureTheory.translateLp_mallatMotherWavelet_mem_mraDetailSpace`,
  `MeasureTheory.mallatDetailHilbertBasis`, `MeasureTheory.coe_mallatDetailHilbertBasis`,
  `MeasureTheory.mallatWaveletHilbertBasis`, `MeasureTheory.coe_mallatWaveletHilbertBasis`.
* **Concrete non-vacuity witness**: `MeasureTheory.shannonMRA_isComplexDyadicMRA`,
  `MeasureTheory.shannonWaveletHilbertBasis`.

## References

* Vikash K. Sahu, Waseem Z. Lone, Amit K. Verma, *Special-Affine Wavelets: Multi-Resolution
  Analysis and Function Approximation in L^2(R)*, arXiv:2510.09612 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Matrix ComplexConjugate

namespace MeasureTheory

/-! ### Private measure-theoretic, dilation, and spectral helpers -/

section Helpers

private lemma dilate_congr {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h : c₁ = c₂) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c₁ hc₁ = Lp.dilateLinearIsometryEquiv ℝ ℂ c₂ hc₂ := by
  subst h; rfl

private lemma dilate_zpow_mem_iff (S : ℤ → Set (Lp ℂ 2 (volume : Measure ℝ)))
    (hS : ∀ k f, f ∈ S k ↔ Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈ S (k + 1))
    (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ S 0 ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero) f ∈ S k := by
  induction k using Int.induction_on with
  | zero =>
    rw [dilate_congr (zpow_ne_zero 0 two_ne_zero) one_ne_zero (zpow_zero 2),
      Lp.dilateLinearIsometryEquiv_one]; rfl
  | succ n ih =>
    rw [ih, hS (n : ℤ)]
    have htr := Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
      ((2 : ℝ) ^ (n : ℤ)) 2 (zpow_ne_zero (n : ℤ) two_ne_zero) (by norm_num)
    have hpow : (2 : ℝ) ^ (n : ℤ) * 2 = (2 : ℝ) ^ ((n : ℤ) + 1) :=
      (zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0) (n : ℤ)).symm
    have heq := htr.trans (dilate_congr _ (zpow_ne_zero ((n : ℤ) + 1) two_ne_zero) hpow)
    exact Iff.of_eq (congrArg (· ∈ S ((n : ℤ) + 1)) (DFunLike.congr_fun heq f))
  | pred n ih =>
    rw [ih, hS (-(n : ℤ) - 1)]
    have htr := Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
      ((2 : ℝ) ^ (-(n : ℤ) - 1)) 2 (zpow_ne_zero (-(n : ℤ) - 1) two_ne_zero) (by norm_num)
    have hpow : (2 : ℝ) ^ (-(n : ℤ) - 1) * 2 = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_add_cancel]
    have heq := htr.trans (dilate_congr _ (zpow_ne_zero (-(n : ℤ)) two_ne_zero) hpow)
    rw [sub_add_cancel]
    exact (Iff.of_eq (congrArg (· ∈ S (-(n : ℤ))) (DFunLike.congr_fun heq f))).symm

private lemma ae_of_ae_haarAddCircle_two_pi {P : AddCircle (2 * Real.pi) → Prop}
    (h : ∀ᵐ z ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩), P z) :
    ∀ᵐ (ξ : ℝ) ∂(volume : Measure ℝ), P (ξ : AddCircle (2 * Real.pi)) := by
  have hT : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  have hnull : (@AddCircle.haarAddCircle (2 * Real.pi) hT) {z | ¬ P z} = 0 := ae_iff.mp h
  have hvol : ∀ᵐ z ∂(volume : Measure (AddCircle (2 * Real.pi))), P z := by
    rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, hnull, mul_zero]
  have hIoc : ∀ᵐ (ξ : ℝ) ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      P (ξ : AddCircle (2 * Real.pi)) := by
    simpa only [zero_add] using
      (AddCircle.measurePreserving_mk (2 * Real.pi) 0).quasiMeasurePreserving.ae hvol
  rw [ae_iff] at hIoc ⊢
  have hcover : (⋃ m : ℤ, Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) =
      Set.univ := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌈x / (2 * Real.pi)⌉ - 1, ?_, ?_⟩⟩
    · push_cast
      exact (lt_div_iff₀' h2pi).mp (by linarith [Int.ceil_lt_add_one (x / (2 * Real.pi))])
    · push_cast; rw [sub_add_cancel]
      exact (div_le_iff₀' h2pi).mp (Int.le_ceil (x / (2 * Real.pi)))
  rw [show {ξ : ℝ | ¬ P (ξ : AddCircle (2 * Real.pi))} =
      ⋃ m : ℤ, ({ξ : ℝ | ¬ P (ξ : AddCircle (2 * Real.pi))} ∩
        Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) by
    rw [← Set.inter_iUnion, hcover, Set.inter_univ]]
  refine measure_iUnion_null fun m ↦ ?_
  have hper : ∀ ξ : ℝ, ((ξ + 2 * Real.pi * (m : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      (ξ : AddCircle (2 * Real.pi)) := fun ξ ↦ by
    have hp : Function.Periodic (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) (2 * Real.pi) :=
      fun t ↦ AddCircle.coe_add_period (2 * Real.pi) t
    simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using hp.int_mul m ξ
  have hpre : (fun ξ : ℝ ↦ ξ + 2 * Real.pi * (m : ℝ)) ⁻¹'
      ({ξ : ℝ | ¬ P (ξ : AddCircle (2 * Real.pi))} ∩
        Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) =
      {ξ : ℝ | ¬ P (ξ : AddCircle (2 * Real.pi))} ∩ Set.Ioc 0 (2 * Real.pi) := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, hper]
    constructor <;> rintro ⟨hn, h1, h2⟩ <;> exact ⟨hn, by linarith, by linarith⟩
  rw [← measure_preimage_add_right (volume : Measure ℝ) (2 * Real.pi * (m : ℝ)), hpre,
    ← Measure.restrict_apply' measurableSet_Ioc]
  exact hIoc

private lemma tendsto_sum_Icc_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (𝓝 a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦ by
    have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma ae_iff_ae_comp_mul_left {c : ℝ} (hc : c ≠ 0) {P : ℝ → Prop} :
    (∀ᵐ η ∂volume, P η) ↔ ∀ᵐ ξ ∂volume, P (c * ξ) := by
  refine ⟨fun h ↦ by simpa only [smul_eq_mul] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae h, fun h ↦ ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero hc)).ae h] with η hη
  simpa only [smul_eq_mul, mul_inv_cancel_left₀ hc] using hη

private lemma tsum_int_even_odd {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' r : ℤ, f (2 * r)) + ∑' r : ℤ, f (2 * r + 1) := by
  let eE : ℤ ≃ {k : ℤ | k % 2 = 0} :=
    ⟨fun r ↦ ⟨2 * r, by simp [Set.mem_ofPred_eq]⟩, fun k ↦ k.val / 2, fun _ ↦ by dsimp; omega,
      fun ⟨_, hk⟩ ↦ Subtype.ext (by simp only [Set.mem_ofPred_eq] at hk; dsimp; omega)⟩
  let eO : ℤ ≃ {k : ℤ | k % 2 ≠ 0} :=
    ⟨fun r ↦ ⟨2 * r + 1, by simp [Set.mem_ofPred_eq]⟩, fun k ↦ (k.val - 1) / 2,
      fun _ ↦ by dsimp; omega,
      fun ⟨_, hk⟩ ↦ Subtype.ext (by simp only [Set.mem_ofPred_eq] at hk; dsimp; omega)⟩
  have h1 : Summable (fun r : ℤ ↦ f (2 * r)) := hf.comp_injective fun a b hab ↦ by omega
  have h2 : Summable (fun r : ℤ ↦ f (2 * r + 1)) := hf.comp_injective fun a b hab ↦ by omega
  have hEv := (hasSum_subtype_iff_indicator (s := {k : ℤ | k % 2 = 0})).mp
    (eE.hasSum_iff.mp h1.hasSum)
  have hOd := (hasSum_subtype_iff_indicator (s := {k : ℤ | k % 2 ≠ 0})).mp
    (eO.hasSum_iff.mp h2.hasSum)
  refine ((hEv.add hOd).congr_fun fun k ↦ ?_).tsum_eq
  by_cases hk : k % 2 = 0
  · rw [Set.indicator_of_mem hk, Set.indicator_of_notMem (not_not.mpr hk), add_zero]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_mem hk, zero_add]

private lemma ae_spectralPeriodization_two_mul_general
    {φ φ₁ φ₂ : Lp ℂ 2 (volume : Measure ℝ)} {m₁ m₂ : ℝ → ℂ}
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ))
    (hm₁ : Function.Periodic m₁ (2 * Real.pi)) (hm₂ : Function.Periodic m₂ (2 * Real.pi))
    (h1 : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * ξ) = m₁ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ)
    (h2 : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * ξ) = m₂ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ) :
    ∀ᵐ ξ ∂volume, spectralPeriodization φ₁ φ₂ (2 * ξ) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (star (m₁ ξ) * m₂ ξ + star (m₁ (ξ + Real.pi)) * m₂ (ξ + Real.pi)) := by
  have hφ_sp := (orthonormal_translateLp_iff_spectralPeriodizationNormSq φ).mp hφ
  have hφ_pi := (measurePreserving_add_right (volume : Measure ℝ) Real.pi).quasiMeasurePreserving.ae
    hφ_sp
  have hsum_ae := (ae_iff_ae_comp_mul_left two_ne_zero).mp
    (ae_summable_periodizeTwoPi (integrable_star_mul_bochnerPlancherelEquiv φ₁ φ₂))
  have hsh : ∀ {ψ : Lp ℂ 2 (volume : Measure ℝ)} {m : ℝ → ℂ}, Function.Periodic m (2 * Real.pi) →
      (∀ᵐ ξ ∂volume, (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * ξ) =
        m ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ) → ∀ c : ℝ, ∀ᵐ ξ ∂volume, ∀ r : ℤ,
        (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          m (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ)) := by
    intro ψ m hm href c; refine ae_all_iff.mpr fun r ↦ ?_
    filter_upwards [(measurePreserving_add_right (volume : Measure ℝ)
      (c + 2 * Real.pi * (r : ℝ))).quasiMeasurePreserving.ae href] with ξ hξ
    rw [← add_assoc] at hξ
    rwa [show m (ξ + c + 2 * Real.pi * (r : ℝ)) = m (ξ + c) by
      simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm.int_mul r (ξ + c)] at hξ
  filter_upwards [hφ_sp, hφ_pi, hsum_ae, hsh hm₁ h1 0, hsh hm₁ h1 Real.pi, hsh hm₂ h2 0,
      hsh hm₂ h2 Real.pi] with ξ hsp hsp_pi hsum h1e h1o h2e h2o
  rw [spectralPeriodization_apply, tsum_int_even_odd hsum]
  have hbr : ∀ (c : ℝ) (_ : spectralPeriodizationNormSq φ (ξ + c) = (2 * Real.pi)⁻¹),
      (∀ r : ℤ, (Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          m₁ (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ))) →
      (∀ r : ℤ, (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          m₂ (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ))) →
      (∑' r : ℤ,
          star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * (ξ + c + 2 * Real.pi * (r : ℝ)))) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * (ξ + c + 2 * Real.pi * (r : ℝ)))) =
        (star (m₁ (ξ + c)) * m₂ (ξ + c)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    intro c hc hf1 hf2
    have ht : ∀ r : ℤ,
        star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * (ξ + c + 2 * Real.pi * (r : ℝ)))) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          (star (m₁ (ξ + c)) * m₂ (ξ + c)) *
            ((‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ))‖ ^ 2 : ℝ) :
              ℂ) := fun r ↦ by
      rw [hf1 r, hf2 r, star_mul', RCLike.star_def,
        show (starRingEnd ℂ) (m₁ (ξ + c)) * (starRingEnd ℂ) ((Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) *
            (m₂ (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) =
          ((starRingEnd ℂ) (m₁ (ξ + c)) * m₂ (ξ + c)) *
            ((starRingEnd ℂ) ((Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) *
              (Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) by ring, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [ht]; rw [tsum_mul_left, ← Complex.ofReal_tsum, ← spectralPeriodizationNormSq_apply, hc]
  have hev := hbr 0 (by simpa only [add_zero] using hsp) h1e h2e
  have hod := hbr Real.pi hsp_pi h1o h2o
  rw [show (∑' r : ℤ, star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁)
      (2 * ξ + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) *
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * ξ + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) =
      (star (m₁ ξ) * m₂ ξ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by
    simpa only [add_zero] using (tsum_congr fun r ↦ by
      rw [show 2 * ξ + 2 * Real.pi * ((2 * r : ℤ) : ℝ) =
        2 * (ξ + 0 + 2 * Real.pi * (r : ℝ)) by push_cast; ring]).trans hev,
    show (∑' r : ℤ, star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁)
      (2 * ξ + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) *
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * ξ + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) =
      (star (m₁ (ξ + Real.pi)) * m₂ (ξ + Real.pi)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) from
    (tsum_congr fun r ↦ by
      rw [show 2 * ξ + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ) =
        2 * (ξ + Real.pi + 2 * Real.pi * (r : ℝ)) by push_cast; ring]).trans hod]
  ring

end Helpers

/-! ### 1. Dyadic atoms, Fourier dilation law, and complex dyadic MRA predicate -/

section DyadicMRA

/-- The dyadic wavelet/scaling atom `φ_{k, n} = D_{2^k} T_n φ` in `L²(ℝ, ℂ)`, acting almost
everywhere by `x ↦ 2^{k / 2} * φ (2^k * x - n)`. -/
def dyadicAtomLp (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
    (Gabor.translateLp (n : ℝ) φ)

/-- Definitional unfolding of `dyadicAtomLp`. -/
theorem dyadicAtomLp_def (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) :
    dyadicAtomLp φ k n =
      Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
        (Gabor.translateLp (n : ℝ) φ) := by
  rfl

/-- Almost-everywhere evaluation formula for `dyadicAtomLp`:
`dyadicAtomLp φ k n x = 2^{k / 2} * φ (2^k * x - n)` for almost every `x ∈ ℝ`. -/
theorem coeFn_dyadicAtomLp (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) :
    (dyadicAtomLp φ k n : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * φ ((2 : ℝ) ^ k * x - (n : ℝ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zpow_ne_zero k two_ne_zero)
  rw [dyadicAtomLp_def]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
      (Gabor.translateLp (n : ℝ) φ), hq.ae_eq_comp (Gabor.coeFn_translateLp (n : ℝ) φ)] with
      x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, Gabor.translateFun_apply, Module.finrank_self, Nat.cast_one, abs_of_pos h2k_pos,
    Complex.real_smul, smul_eq_mul, ← Real.rpow_intCast (2 : ℝ) k,
    ← Real.rpow_mul two_pos.le, mul_one_div]

/-- At scale `k = 0`, `dyadicAtomLp φ 0 n` reduces to the integer translate `T_n φ`. -/
@[simp, grind =]
theorem dyadicAtomLp_zero (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    dyadicAtomLp φ 0 n = Gabor.translateLp (n : ℝ) φ := by
  rw [dyadicAtomLp_def, dilate_congr (zpow_ne_zero 0 two_ne_zero) one_ne_zero (zpow_zero 2),
    Lp.dilateLinearIsometryEquiv_one]
  rfl

/-- Applying the unitary dyadic dilation `D₂` increments the scale of `dyadicAtomLp` by `1`. -/
@[simp, grind =]
theorem dilate2_dyadicAtomLp (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) (dyadicAtomLp φ k n) =
      dyadicAtomLp φ (k + 1) n := by
  rw [dyadicAtomLp_def, dyadicAtomLp_def]
  have htr := Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
    ((2 : ℝ) ^ k) 2 (zpow_ne_zero k two_ne_zero) (by norm_num)
  exact DFunLike.congr_fun
    (htr.trans (dilate_congr _ (zpow_ne_zero (k + 1) two_ne_zero)
      (zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0) k).symm)) _

/-- If the integer translates `{T_n φ}` are orthonormal, then `{dyadicAtomLp φ k n}` is orthonormal
at every dyadic scale `k : ℤ`. -/
theorem orthonormal_dyadicAtomLp_level {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ)) (k : ℤ) :
    Orthonormal ℂ (fun n : ℤ ↦ dyadicAtomLp φ k n) := by
  rw [orthonormal_iff_ite] at hφ ⊢
  intro m n
  rw [dyadicAtomLp_def, dyadicAtomLp_def, LinearIsometryEquiv.inner_map_map]
  exact hφ m n

/-- **Bochner–Plancherel dilation intertwining**: for every `c ≠ 0` and `f ∈ L²(ℝ, ℂ)`,
`𝓕_B (D_c f) = D_{c⁻¹} (𝓕_B f)`. -/
theorem bochnerPlancherelEquiv_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.bochnerPlancherelEquiv ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (Lp.bochnerPlancherelEquiv ℝ ℂ f) := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  let Di := Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
  refine DenseRange.induction_on (p := fun g ↦
      Lp.bochnerPlancherelEquiv ℝ ℂ (D g) = Di (Lp.bochnerPlancherelEquiv ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((Lp.bochnerPlancherelEquiv ℝ ℂ).continuous.comp D.continuous)
      (Di.continuous.comp (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous)) fun ψ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hψ1 : Integrable (ψ : ℝ → ℂ) volume := ψ.integrable
  have hψ2 : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2 two_ne_zero volume
  let s : ℝ := |c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2)
  let g : ℝ → ℂ := fun x ↦ s • (ψ : ℝ → ℂ) (c • x)
  have hg1 : Integrable g volume := (hψ1.comp_smul hc).smul s
  have hg2 : MemLp g 2 volume := hψ2.unitaryDilate hc
  have hto : ψ.toLp 2 volume = hψ2.toLp (ψ : ℝ → ℂ) :=
    Lp.ext ((ψ.coeFn_toLp (p := 2) two_ne_zero volume).trans hψ2.coeFn_toLp.symm)
  have hD : D (ψ.toLp 2 volume) = hg2.toLp g := Lp.ext <| by
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (ψ.toLp 2 volume),
      hq.ae_eq_comp (ψ.coeFn_toLp (p := 2) two_ne_zero volume), hg2.coeFn_toLp] with x h1 h2 h3
    exact h1.trans ((congrArg (s • ·) h2).trans h3.symm)
  rw [hD, hto]; apply Lp.ext
  have hq' := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  filter_upwards [hg1.coeFn_bochnerPlancherelEquiv_toLp hg2,
    Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
      (Lp.bochnerPlancherelEquiv ℝ ℂ (hψ2.toLp (ψ : ℝ → ℂ))),
    hq'.ae_eq_comp (hψ1.coeFn_bochnerPlancherelEquiv_toLp hψ2)] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3, bochnerFourier_def, bochnerFourier_def]
  simp only [g, s, Module.finrank_self, Nat.cast_one, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hpull : (∫ x : ℝ, Complex.exp (-↑(ξ * x) * Complex.I) *
        ((|c| ^ ((1 : ℝ) / 2) : ℝ) • (ψ : ℝ → ℂ) (c * x))) =
      (|c| ^ ((1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-↑((c⁻¹ * ξ) * (c * x)) * Complex.I) * (ψ : ℝ → ℂ) (c * x) := by
    rw [← integral_smul]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [Complex.real_smul, Complex.real_smul, show (c⁻¹ * ξ) * (c * x) = ξ * x by field_simp [hc]]
    ring
  rw [hpull, Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (-↑((c⁻¹ * ξ) * y) * Complex.I) * (ψ : ℝ → ℂ) y) c,
    smul_smul, smul_smul, smul_smul]
  have hscale : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (|c| ^ ((1 : ℝ) / 2) * |c⁻¹|) =
      |c⁻¹| ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    rw [abs_inv, Real.inv_rpow habs_pos.le,
      show |c| ^ ((1 : ℝ) / 2) * |c|⁻¹ = (|c| ^ ((1 : ℝ) / 2))⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add habs_pos, ← Real.rpow_neg habs_pos.le]
        congr 1; norm_num]
    ring
  rw [mul_assoc, hscale]

/-- Angular-frequency Fourier formula for level-1 dyadic atoms evaluated at `2 * ξ`:
`(𝓕_B (dyadicAtomLp φ 1 k))(2 * ξ) = (√2)⁻¹ * exp (-i k ξ) * (𝓕_B φ)(ξ)` a.e. on `ℝ`. -/
theorem bochnerPlancherelEquiv_dyadicAtomLp_one (φ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp φ 1 k)) (2 * ξ) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(((k : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ := by
  have h1 : dyadicAtomLp φ 1 k =
      Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) (Gabor.translateLp (k : ℝ) φ) := by
    rw [dyadicAtomLp_def, dilate_congr (zpow_ne_zero 1 two_ne_zero) (by norm_num) (zpow_one 2)]
  have hq2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero
  rw [h1, bochnerPlancherelEquiv_dilateLinearIsometryEquiv]
  filter_upwards [hq2.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv (2 : ℝ)⁻¹ (by norm_num)
      (Lp.bochnerPlancherelEquiv ℝ ℂ (Gabor.translateLp (k : ℝ) φ))),
    bochnerPlancherelEquiv_translateLp (k : ℝ) φ] with ξ hξ1 hξ2
  dsimp only [Function.comp_apply] at hξ1; rw [smul_eq_mul] at hξ1
  rw [hξ1, Module.finrank_self, Nat.cast_one, smul_eq_mul, inv_mul_cancel_left₀ two_ne_zero,
    hξ2, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), Real.inv_rpow two_pos.le,
    ← Real.sqrt_eq_rpow, Complex.real_smul, mul_assoc, neg_mul]

/-- A **complex dyadic multiresolution analysis (MRA)** in `L²(ℝ, ℂ)` consists of closed subspaces
`(V k)_{k ∈ ℤ}` that are nested (`V k ≤ V (k + 1)`), dyadically self-similar
(`f ∈ V k ↔ D₂ f ∈ V (k + 1)`), separating (`⋂ k, V k = {0}`), exhaustive
(`closure (⋃ k, V k) = univ`), and equipped with an orthonormal integer-shift Hilbert basis of
`V 0` generated by `φ`. -/
def IsComplexDyadicMRA (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (φ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  (∀ k : ℤ, IsClosed (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) ∧
  (∀ k : ℤ, V k ≤ V (k + 1)) ∧
  (∀ k : ℤ, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
    f ∈ V k ↔ Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈ V (k + 1)) ∧
  ((⋂ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = {0}) ∧
  (closure (⋃ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = Set.univ) ∧
  (∃ b : HilbertBasis ℤ ℂ (V 0),
    ∀ n : ℤ, (b n : Lp ℂ 2 (volume : Measure ℝ)) = Gabor.translateLp (n : ℝ) φ)

/-- Definitional unfolding of `IsComplexDyadicMRA`. -/
theorem isComplexDyadicMRA_def (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsComplexDyadicMRA V φ =
      ((∀ k : ℤ, IsClosed (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) ∧
      (∀ k : ℤ, V k ≤ V (k + 1)) ∧
      (∀ k : ℤ, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        f ∈ V k ↔ Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈ V (k + 1)) ∧
      ((⋂ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = {0}) ∧
      (closure (⋃ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = Set.univ) ∧
      (∃ b : HilbertBasis ℤ ℂ (V 0),
        ∀ n : ℤ, (b n : Lp ℂ 2 (volume : Measure ℝ)) = Gabor.translateLp (n : ℝ) φ)) := by
  rfl

namespace IsComplexDyadicMRA

variable {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}

/-- Each MRA subspace `V k` is closed in `L²(ℝ, ℂ)`. -/
theorem isClosed (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) :
    IsClosed (V k : Set (Lp ℂ 2 (volume : Measure ℝ))) := hMRA.1 k

/-- Each MRA subspace `V k` is a complete Hilbert space. -/
theorem completeSpace (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) : CompleteSpace (V k) :=
  (hMRA.isClosed k).completeSpace_coe

/-- Nesting `V k ≤ V (k + 1)` of an MRA. -/
theorem mono_succ (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) : V k ≤ V (k + 1) := hMRA.2.1 k

/-- Monotonicity `V j ≤ V k` for `j ≤ k` in an MRA. -/
theorem mono (hMRA : IsComplexDyadicMRA V φ) {j k : ℤ} (hjk : j ≤ k) : V j ≤ V k := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hjk; clear hjk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + ((m + 1 : ℕ) : ℤ) = (j + (m : ℤ)) + 1 by push_cast; ring]
    exact ih.trans (hMRA.mono_succ (j + (m : ℤ)))

/-- Single-step dyadic dilation equivalence `f ∈ V k ↔ D₂ f ∈ V (k + 1)`. -/
theorem dilate_iff (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ V k ↔ Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈ V (k + 1) := hMRA.2.2.1 k f

/-- Iterated dyadic dilation equivalence `f ∈ V 0 ↔ D_{2^k} f ∈ V k` for every `k : ℤ`. -/
theorem dilate_zpow_iff (hMRA : IsComplexDyadicMRA V φ) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ V 0 ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero) f ∈ V k :=
  dilate_zpow_mem_iff (fun j ↦ (V j : Set (Lp ℂ 2 (volume : Measure ℝ)))) hMRA.dilate_iff k f

/-- The integer translates of `φ` form an orthonormal system in `L²(ℝ, ℂ)`. -/
theorem orthonormal_translateLp (hMRA : IsComplexDyadicMRA V φ) :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ) := by
  obtain ⟨b, hb⟩ := hMRA.2.2.2.2.2
  rw [orthonormal_iff_ite]; intro m n
  rw [← hb m, ← hb n]; exact orthonormal_iff_ite.mp b.orthonormal m n

/-- Every dyadic atom `dyadicAtomLp φ k n` belongs to `V k`. -/
theorem dyadicAtomLp_mem (hMRA : IsComplexDyadicMRA V φ) (k n : ℤ) :
    dyadicAtomLp φ k n ∈ V k := by
  obtain ⟨b, hb⟩ := hMRA.2.2.2.2.2
  rw [dyadicAtomLp_def, ← hMRA.dilate_zpow_iff k, ← hb n]; exact (b n).property

/-- The scaling function `φ` belongs to `V 1`. -/
theorem mem_V_one (hMRA : IsComplexDyadicMRA V φ) : φ ∈ V 1 :=
  hMRA.mono_succ 0 (by simpa only [dyadicAtomLp_zero, Int.cast_zero, Gabor.translateLp_zero] using
    hMRA.dyadicAtomLp_mem 0 0)

/-- The canonical Hilbert basis of `V k` formed by `n ↦ dyadicAtomLp φ k n`. -/
def hilbertBasisLevel (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) : HilbertBasis ℤ ℂ (V k) := by
  have hcomp : CompleteSpace (V k) := hMRA.completeSpace k
  let v : ℤ → V k := fun n ↦ ⟨dyadicAtomLp φ k n, hMRA.dyadicAtomLp_mem k n⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro m n
    exact orthonormal_iff_ite.mp (orthonormal_dyadicAtomLp_level hMRA.orthonormal_translateLp k) m n
  have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    obtain ⟨b, hb⟩ := hMRA.2.2.2.2.2
    rw [Submodule.eq_bot_iff]; intro f hf
    let Dk := Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
    have hf0_mem : Dk.symm (f : Lp ℂ 2 (volume : Measure ℝ)) ∈ V 0 :=
      (hMRA.dilate_zpow_iff k _).mpr (by
        change Dk (Dk.symm (f : Lp ℂ 2 (volume : Measure ℝ))) ∈ V k
        rw [Dk.apply_symm_apply]; exact f.property)
    let f0 : V 0 := ⟨Dk.symm (f : Lp ℂ 2 (volume : Measure ℝ)), hf0_mem⟩
    have hf0_zero : f0 = 0 := by
      apply b.repr.injective; rw [map_zero]; ext n
      rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
      have horth : ⟪v n, f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ f).mp hf (v n) (Submodule.subset_span ⟨n, rfl⟩)
      change ⟪(b n : Lp ℂ 2 (volume : Measure ℝ)), Dk.symm (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ = 0
      rw [← Dk.inner_map_map, Dk.apply_symm_apply, hb n]; exact horth
    ext1; rw [Submodule.coe_zero]
    exact Dk.symm.injective (by rw [map_zero]; exact congrArg Subtype.val hf0_zero)
  exact HilbertBasis.mkOfOrthogonalEqBot hv hbot

/-- Coercing the `n`-th element of `hMRA.hilbertBasisLevel k` to `L²(ℝ, ℂ)` yields
`dyadicAtomLp φ k n`. -/
@[simp, grind =]
theorem coe_hilbertBasisLevel (hMRA : IsComplexDyadicMRA V φ) (k n : ℤ) :
    (hMRA.hilbertBasisLevel k n : Lp ℂ 2 (volume : Measure ℝ)) = dyadicAtomLp φ k n := by
  have hcomp : CompleteSpace (V k) := hMRA.completeSpace k
  simp only [hilbertBasisLevel, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- `V 0` is invariant under integer translations `Gabor.translateLp (m : ℝ)`. -/
theorem translateLp_mem_zero (hMRA : IsComplexDyadicMRA V φ) (m : ℤ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ V 0) : Gabor.translateLp (m : ℝ) f ∈ V 0 := by
  let b0 := hMRA.hilbertBasisLevel 0
  have hsum : HasSum (fun n : ℤ ↦ b0.repr ⟨f, hf⟩ n • Gabor.translateLp ((m + n : ℤ) : ℝ) φ)
      (Gabor.translateLp (m : ℝ) f) := by
    have h0 := (b0.hasSum_repr ⟨f, hf⟩).map
      ((Gabor.translateLp (m : ℝ)).toLinearMap.comp (V 0).subtype).toAddMonoidHom
      ((Gabor.translateLp (m : ℝ)).continuous.comp continuous_subtypeVal)
    refine h0.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, Submodule.coe_subtype,
      Submodule.coe_smul_of_tower, map_smul,
      show (b0 n : Lp ℂ 2 volume) = dyadicAtomLp φ 0 n from hMRA.coe_hilbertBasisLevel 0 n,
      dyadicAtomLp_zero, ← Gabor.translateLp_add, Int.cast_add]
  exact (hMRA.isClosed 0).mem_of_tendsto hsum (Eventually.of_forall fun s ↦
    Submodule.sum_mem (V 0) fun n _ ↦ Submodule.smul_mem (V 0) _ (by
      simpa only [dyadicAtomLp_zero] using hMRA.dyadicAtomLp_mem 0 (m + n)))

/-- `V 1` is invariant under integer translations `Gabor.translateLp (m : ℝ)`. -/
theorem translateLp_mem_one (hMRA : IsComplexDyadicMRA V φ) (m : ℤ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ V 1) : Gabor.translateLp (m : ℝ) f ∈ V 1 := by
  let D2 := Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num)
  have hcomm : D2 (Gabor.translateLp ((2 * m : ℤ) : ℝ) (D2.symm f)) =
      Gabor.translateLp (m : ℝ) f := by
    have htr : Gabor.translateLp ((2 * m : ℤ) : ℝ) (D2.symm f) =
        Gabor.timeFreqShiftLp ((2 * m : ℤ) : ℝ) 0 (D2.symm f) := by
      rw [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
    rw [htr, Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp (by norm_num),
      D2.apply_symm_apply, mul_zero, Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero,
      show (((2 * m : ℤ) : ℝ) / 2) = (m : ℝ) by push_cast; ring]
  rw [← hcomm, show (1 : ℤ) = 0 + 1 by norm_num, ← hMRA.dilate_iff 0]
  refine hMRA.translateLp_mem_zero (2 * m) ((hMRA.dilate_iff 0 _).mpr ?_)
  change D2 (D2.symm f) ∈ V (0 + 1); rw [D2.apply_symm_apply]; exact hf

end IsComplexDyadicMRA

end DyadicMRA

/-! ### 2. Detail subspaces `W_k = V_{k+1} ⊓ (V_k)ᗮ` and orthogonal decomposition -/

section DetailSpaces

/-- The level-`k` wavelet detail subspace `W_k = V (k + 1) ⊓ (V k)ᗮ` of an MRA `V`. -/
def mraDetailSpace (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) (k : ℤ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  V (k + 1) ⊓ (V k)ᗮ

/-- Definitional unfolding of `mraDetailSpace`. -/
theorem mraDetailSpace_def (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) (k : ℤ) :
    mraDetailSpace V k = V (k + 1) ⊓ (V k)ᗮ := by
  rfl

/-- Membership characterization for `mraDetailSpace V k`. -/
@[simp, grind =]
theorem mem_mraDetailSpace_iff {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {k : ℤ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ mraDetailSpace V k ↔ f ∈ V (k + 1) ∧ f ∈ (V k)ᗮ := by
  rfl

variable {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}

/-- Each detail subspace `mraDetailSpace V k` is closed in `L²(ℝ, ℂ)`. -/
theorem isClosed_mraDetailSpace (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) :
    IsClosed (mraDetailSpace V k : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  (hMRA.isClosed (k + 1)).inter (V k).isClosed_orthogonal

/-- Each detail subspace `mraDetailSpace V k` is a complete Hilbert space. -/
theorem completeSpace_mraDetailSpace (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) :
    CompleteSpace (mraDetailSpace V k) :=
  (isClosed_mraDetailSpace hMRA k).completeSpace_coe

/-- Dyadic dilation maps `mraDetailSpace V k` isometrically onto `mraDetailSpace V (k + 1)`. -/
theorem mraDetailSpace_dilate_iff (hMRA : IsComplexDyadicMRA V φ) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ mraDetailSpace V k ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈ mraDetailSpace V (k + 1) := by
  let D2 := Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num)
  rw [mem_mraDetailSpace_iff, mem_mraDetailSpace_iff]
  refine and_congr (hMRA.dilate_iff (k + 1) f) ?_
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  refine ⟨fun hf g hg ↦ ?_, fun hf g hg ↦ by
    rw [← D2.inner_map_map g f]; exact hf (D2 g) ((hMRA.dilate_iff k g).mp hg)⟩
  have hg0 : D2.symm g ∈ V k := (hMRA.dilate_iff k _).mpr (by
    change D2 (D2.symm g) ∈ V (k + 1); rw [D2.apply_symm_apply]; exact hg)
  change ⟪g, D2 f⟫_ℂ = 0
  rw [← D2.apply_symm_apply g, D2.inner_map_map]
  exact hf (D2.symm g) hg0

/-- Iterated dyadic dilation maps `mraDetailSpace V 0` isometrically onto `mraDetailSpace V k`. -/
theorem mraDetailSpace_dilate_zpow_iff (hMRA : IsComplexDyadicMRA V φ) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ mraDetailSpace V 0 ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero) f ∈
        mraDetailSpace V k :=
  dilate_zpow_mem_iff (fun j ↦ (mraDetailSpace V j : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (mraDetailSpace_dilate_iff hMRA) k f

/-- Detail subspaces at distinct scales `j ≠ k` are mutually orthogonal in `L²(ℝ, ℂ)`. -/
theorem mraDetailSpace_pairwise_orthogonal (hMRA : IsComplexDyadicMRA V φ) {j k : ℤ} (hjk : j ≠ k)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ mraDetailSpace V j)
    (hg : g ∈ mraDetailSpace V k) : ⟪f, g⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (Submodule.mem_orthogonal _ g).mp hg.2 f (hMRA.mono (by omega : j + 1 ≤ k) hf.1)
  · exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ f).mp hf.2 g (hMRA.mono (by omega : k + 1 ≤ j) hg.1))

/-- The orthogonal complement of the algebraic span `⨆ k : ℤ, mraDetailSpace V k` is trivial. -/
theorem orthogonal_iSup_mraDetailSpace_eq_bot (hMRA : IsComplexDyadicMRA V φ) :
    (⨆ k : ℤ, mraDetailSpace V k)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hproj : ∀ k : ℤ, (V k).HasOrthogonalProjection := fun k ↦
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ (V k) (hMRA.completeSpace k)
  let P : ℤ → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := fun k ↦
    @Submodule.starProjection ℂ _ _ _ _ (V k) (hproj k)
  have hstep : ∀ k : ℤ, P (k + 1) f = P k f := fun k ↦ by
    have hk : (V k).HasOrthogonalProjection := hproj k
    have hk1 : (V (k + 1)).HasOrthogonalProjection := hproj (k + 1)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hMRA.mono_succ k (Submodule.starProjection_apply_mem (V k) f)) fun v hv ↦ ?_
    let w : Lp ℂ 2 (volume : Measure ℝ) := v - P k v
    have hw_mem : w ∈ mraDetailSpace V k :=
      ⟨(V (k + 1)).sub_mem hv (hMRA.mono_succ k (Submodule.starProjection_apply_mem (V k) v)),
        Submodule.sub_starProjection_mem_orthogonal v⟩
    have hfw : ⟪f, w⟫_ℂ = 0 := inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ f).mp hf w
      (Submodule.mem_iSup_of_mem k hw_mem))
    have hPfw : ⟪P k f, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ w).mp hw_mem.2 (P k f)
      (Submodule.starProjection_apply_mem (V k) f)
    rw [show v = P k v + w from (add_sub_cancel _ _).symm, inner_add_right,
      Submodule.starProjection_inner_eq_zero f (P k v)
        (Submodule.starProjection_apply_mem (V k) v), inner_sub_left, hfw, hPfw, sub_zero, add_zero]
  have hconst : ∀ k : ℤ, P k f = P 0 f := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
    | pred n ih => have h1 := hstep (-(n : ℤ) - 1); rw [sub_add_cancel] at h1; rw [← h1, ih]
  have hP0_mem : P 0 f ∈ ⋂ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    rw [Set.mem_iInter]; intro k; have hk : (V k).HasOrthogonalProjection := hproj k
    rw [← hconst k]; exact Submodule.starProjection_apply_mem (V k) f
  rw [hMRA.2.2.2.1, Set.mem_singleton_iff] at hP0_mem
  have horth_V : ∀ k : ℤ, ∀ v ∈ V k, ⟪f, v⟫_ℂ = 0 := fun k v hv ↦ by
    have hk : (V k).HasOrthogonalProjection := hproj k
    have h0 := Submodule.starProjection_inner_eq_zero (K := V k) f v hv
    simpa only [show (V k).starProjection f = 0 from (hconst k).trans hP0_mem, sub_zero] using h0
  have hclosed : IsClosed {g : Lp ℂ 2 (volume : Measure ℝ) | ⟪f, g⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hall : (Set.univ : Set (Lp ℂ 2 (volume : Measure ℝ))) ⊆
      {g : Lp ℂ 2 (volume : Measure ℝ) | ⟪f, g⟫_ℂ = 0} := by
    rw [← hMRA.2.2.2.2.1]
    exact hclosed.closure_subset_iff.mpr fun g hg ↦
      let ⟨k, hk⟩ := Set.mem_iUnion.mp hg; horth_V k g hk
  exact inner_self_eq_zero.mp (hall (Set.mem_univ f))

/-- The algebraic sum `⨆ k : ℤ, mraDetailSpace V k` is dense in `L²(ℝ, ℂ)`. -/
theorem iSup_mraDetailSpace_dense (hMRA : IsComplexDyadicMRA V φ) :
    closure (↑(⨆ k : ℤ, mraDetailSpace V k) : Set (Lp ℂ 2 (volume : Measure ℝ))) = Set.univ := by
  have htop : (⨆ k : ℤ, mraDetailSpace V k).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_iSup_mraDetailSpace_eq_bot hMRA,
      Submodule.bot_orthogonal_eq_top]
  rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- **Orthogonal wavelet basis assembly**: if `ψ ∈ L²(ℝ, ℂ)` is any mother wavelet whose integer
translates `{T_n ψ}` form a Hilbert basis of `mraDetailSpace V 0`, then the dyadic system
`{(k, n) ↦ dyadicAtomLp ψ k n}` forms a Hilbert basis of `L²(ℝ, ℂ)`. -/
def mraWaveletHilbertBasisOfDetailBasis (hMRA : IsComplexDyadicMRA V φ)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} (bW : HilbertBasis ℤ ℂ (mraDetailSpace V 0))
    (hbW : ∀ n : ℤ, (bW n : Lp ℂ 2 (volume : Measure ℝ)) = Gabor.translateLp (n : ℝ) ψ) :
    HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  let v : ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun kn ↦ dyadicAtomLp ψ kn.1 kn.2
  have hv_mem : ∀ k n : ℤ, dyadicAtomLp ψ k n ∈ mraDetailSpace V k := fun k n ↦ by
    rw [dyadicAtomLp_def, ← mraDetailSpace_dilate_zpow_iff hMRA k, ← hbW n]; exact (bW n).property
  have hv_orth0 : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) ψ) := by
    rw [orthonormal_iff_ite]; intro m n
    rw [← hbW m, ← hbW n]; exact orthonormal_iff_ite.mp bW.orthonormal m n
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      have h := orthonormal_iff_ite.mp (orthonormal_dyadicAtomLp_level hv_orth0 k₁) n₁ n₂
      by_cases hn : n₁ = n₂
      · subst hn; simpa only [↓reduceIte] using h
      · have hne : (k₁, n₁) ≠ (k₁, n₂) := fun heq ↦ hn (Prod.mk.inj heq).2
        simpa only [hn, hne, ↓reduceIte] using h
    · have hne : (k₁, n₁) ≠ (k₂, n₂) := fun heq ↦ hk (Prod.mk.inj heq).1
      simp only [hne, ↓reduceIte]
      exact mraDetailSpace_pairwise_orthogonal hMRA hk (hv_mem k₁ n₁) (hv_mem k₂ n₂)
  have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have horth_W : ∀ k : ℤ,
        mraDetailSpace V k ≤ (Submodule.span ℂ ({f} : Set _))ᗮ := fun k w hw ↦ by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left]; suffices hwf : ⟪f, w⟫_ℂ = 0 by rw [hwf, mul_zero]
      rw [inner_eq_zero_symm]
      let Dk := Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
      have hw0_mem : Dk.symm w ∈ mraDetailSpace V 0 := (mraDetailSpace_dilate_zpow_iff hMRA k _).mpr
        (by change Dk (Dk.symm w) ∈ mraDetailSpace V k; rw [Dk.apply_symm_apply]; exact hw)
      let w0 : mraDetailSpace V 0 := ⟨Dk.symm w, hw0_mem⟩
      have hsum_w : HasSum (fun n : ℤ ↦ bW.repr w0 n • dyadicAtomLp ψ k n) w := by
        have h1 := (bW.hasSum_repr w0).map
          (Dk.toLinearMap.comp (mraDetailSpace V 0).subtype).toAddMonoidHom
          (Dk.continuous.comp continuous_subtypeVal)
        have hDw0 : (Dk.toLinearMap.comp (mraDetailSpace V 0).subtype).toAddMonoidHom w0 = w :=
          Dk.apply_symm_apply w
        rw [hDw0] at h1
        refine h1.congr_fun fun n ↦ ?_
        simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
          LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, Submodule.coe_subtype,
          Submodule.coe_smul_of_tower, map_smul, hbW n, dyadicAtomLp_def, Dk]
      have hsum_in := hsum_w.map
        (AddMonoidHom.mk' (fun u ↦ ⟪u, f⟫_ℂ) fun u₁ u₂ ↦ inner_add_left u₁ u₂ f)
        (continuous_id.inner continuous_const)
      have hsum_zero : HasSum (fun _ : ℤ ↦ (0 : ℂ)) ⟪w, f⟫_ℂ := hsum_in.congr_fun fun n ↦ by
        have hvf : ⟪dyadicAtomLp ψ k n, f⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ f).mp hf (v (k, n)) (Submodule.subset_span ⟨(k, n), rfl⟩)
        simp only [Function.comp_apply, AddMonoidHom.mk'_apply, inner_smul_left, hvf, mul_zero]
      exact hsum_zero.unique hasSum_zero
    have hf_iSup : f ∈ (⨆ k : ℤ, mraDetailSpace V k)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ u).mp (iSup_le horth_W hu) f (Submodule.subset_span rfl))
    rwa [orthogonal_iSup_mraDetailSpace_eq_bot hMRA] at hf_iSup
  exact HilbertBasis.mkOfOrthogonalEqBot hv_orth hbot

/-- Evaluation of `mraWaveletHilbertBasisOfDetailBasis` at `(k, n) : ℤ × ℤ` is
`dyadicAtomLp ψ k n`. -/
@[simp, grind =]
theorem coe_mraWaveletHilbertBasisOfDetailBasis (hMRA : IsComplexDyadicMRA V φ)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} (bW : HilbertBasis ℤ ℂ (mraDetailSpace V 0))
    (hbW : ∀ n : ℤ, (bW n : Lp ℂ 2 (volume : Measure ℝ)) = Gabor.translateLp (n : ℝ) ψ)
    (k n : ℤ) :
    mraWaveletHilbertBasisOfDetailBasis hMRA bW hbW (k, n) = dyadicAtomLp ψ k n := by
  simp only [mraWaveletHilbertBasisOfDetailBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end DetailSpaces

/-! ### 3. Two-scale refinement, canonical Mallat mother wavelet, and completeness theorem -/

section MallatTheorem

variable {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}

/-- The `n`-th two-scale scaling coefficient `c_n = ⟪dyadicAtomLp φ 1 n, φ⟫_ℂ` of `φ`. -/
def mraScalingCoeff (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) : ℂ :=
  ⟪dyadicAtomLp φ 1 n, φ⟫_ℂ

/-- Definitional unfolding of `mraScalingCoeff`. -/
theorem mraScalingCoeff_def (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    mraScalingCoeff φ n = ⟪dyadicAtomLp φ 1 n, φ⟫_ℂ := by rfl

/-- Evaluation formula for `mraScalingCoeff`. -/
@[simp, grind =]
theorem mraScalingCoeff_apply (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    mraScalingCoeff φ n = ⟪dyadicAtomLp φ 1 n, φ⟫_ℂ := by rfl

/-- The `k`-th canonical Mallat–Meyer wavelet coefficient
`d_k = (-1)^{1 - k} * star (c_{1 - k})` associated with `φ`. -/
def mraWaveletCoeff (φ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) : ℂ :=
  ((-1 : ℂ) ^ (1 - k)) * star (mraScalingCoeff φ (1 - k))

/-- Definitional unfolding of `mraWaveletCoeff`. -/
theorem mraWaveletCoeff_def (φ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    mraWaveletCoeff φ k = ((-1 : ℂ) ^ (1 - k)) * star (mraScalingCoeff φ (1 - k)) := by rfl

/-- Evaluation formula for `mraWaveletCoeff`. -/
@[simp, grind =]
theorem mraWaveletCoeff_apply (φ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    mraWaveletCoeff φ k = ((-1 : ℂ) ^ (1 - k)) * star (mraScalingCoeff φ (1 - k)) := by rfl

private def mraWaveletCoeffLp (hMRA : IsComplexDyadicMRA V φ) : lp (fun _ : ℤ ↦ ℂ) 2 := by
  let b1 := hMRA.hilbertBasisLevel 1
  let c : lp (fun _ : ℤ ↦ ℂ) 2 := b1.repr ⟨φ, hMRA.mem_V_one⟩
  have hc_val : ∀ n : ℤ, c n = mraScalingCoeff φ n := fun n ↦ by
    change (b1.repr ⟨φ, hMRA.mem_V_one⟩) n = _
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner]
    change ⟪(hMRA.hilbertBasisLevel 1 n : Lp ℂ 2 volume), φ⟫_ℂ = _
    rw [hMRA.coe_hilbertBasisLevel 1 n, mraScalingCoeff_apply]
  have hmem : Memℓp (mraWaveletCoeff φ) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hc_sum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.memℓp
    refine ((Equiv.subLeft (1 : ℤ)).summable_iff.mpr hc_sum).congr fun k ↦ ?_
    change ‖c (1 - k)‖ ^ (2 : ℝ≥0∞).toReal = ‖mraWaveletCoeff φ k‖ ^ (2 : ℝ≥0∞).toReal
    rw [hc_val (1 - k), mraWaveletCoeff_apply, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, norm_star]
  exact ⟨mraWaveletCoeff φ, hmem⟩

/-- The **canonical Mallat–Meyer mother wavelet**
`ψ = ∑' k : ℤ, mraWaveletCoeff φ k • dyadicAtomLp φ 1 k` in `V 1 ⊆ L²(ℝ, ℂ)`. -/
def mallatMotherWavelet (hMRA : IsComplexDyadicMRA V φ) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((hMRA.hilbertBasisLevel 1).repr.symm (mraWaveletCoeffLp hMRA) : Lp ℂ 2 (volume : Measure ℝ))

/-- `mallatMotherWavelet hMRA` belongs to `V 1`. -/
theorem mallatMotherWavelet_mem_V_one (hMRA : IsComplexDyadicMRA V φ) :
    mallatMotherWavelet hMRA ∈ V 1 :=
  ((hMRA.hilbertBasisLevel 1).repr.symm (mraWaveletCoeffLp hMRA)).property

/-- The level-1 coordinates of `mallatMotherWavelet hMRA` are `mraWaveletCoeff φ k`. -/
theorem inner_dyadicAtomLp_one_mallatMotherWavelet (hMRA : IsComplexDyadicMRA V φ) (k : ℤ) :
    ⟪dyadicAtomLp φ 1 k, mallatMotherWavelet hMRA⟫_ℂ = mraWaveletCoeff φ k := by
  let b1 := hMRA.hilbertBasisLevel 1
  have h := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k)
    (b1.repr.apply_symm_apply (mraWaveletCoeffLp hMRA))
  rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner] at h
  change ⟪(hMRA.hilbertBasisLevel 1 k : Lp ℂ 2 volume), mallatMotherWavelet hMRA⟫_ℂ =
    mraWaveletCoeff φ k at h
  rwa [hMRA.coe_hilbertBasisLevel 1 k] at h

/-- Unconditional `L²` expansion of `mallatMotherWavelet hMRA` in the level-1 dyadic basis. -/
theorem hasSum_mallatMotherWavelet (hMRA : IsComplexDyadicMRA V φ) :
    HasSum (fun k : ℤ ↦ mraWaveletCoeff φ k • dyadicAtomLp φ 1 k) (mallatMotherWavelet hMRA) := by
  have h := ((hMRA.hilbertBasisLevel 1).hasSum_repr_symm (mraWaveletCoeffLp hMRA)).map
    (V 1).subtype.toAddMonoidHom continuous_subtypeVal
  refine h.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
    Submodule.coe_smul_of_tower, hMRA.coe_hilbertBasisLevel 1 k]
  rfl

/-- `tsum` formula for `mallatMotherWavelet hMRA`. -/
theorem mallatMotherWavelet_eq_tsum (hMRA : IsComplexDyadicMRA V φ) :
    mallatMotherWavelet hMRA = ∑' k : ℤ, mraWaveletCoeff φ k • dyadicAtomLp φ 1 k :=
  (hasSum_mallatMotherWavelet hMRA).tsum_eq.symm

/-- For any `f ∈ V 1`, its `L²(AddCircle (2π))` two-scale symbol
`M_f(z) = (√2)⁻¹ ∑' k : ℤ, ⟪dyadicAtomLp φ 1 k, f⟫_ℂ * e_{-k}(z)`. -/
def mraLevelOneSymbol (hMRA : IsComplexDyadicMRA V φ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ V 1) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩) := by
  have hT : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  let c : lp (fun _ : ℤ ↦ ℂ) 2 := (hMRA.hilbertBasisLevel 1).repr ⟨f, hf⟩
  have hmem : Memℓp (fun m : ℤ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c (-m)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hc_sum := (Equiv.neg ℤ).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.memℓp)
    refine (hc_sum.mul_left (‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal)).congr fun m ↦ ?_
    change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal * ‖c (-m)‖ ^ (2 : ℝ≥0∞).toReal = _
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact (AddCircle.fourierBasis (T := 2 * Real.pi)).repr.symm ⟨_, hmem⟩

/-- The `2π`-periodic lift of `mraLevelOneSymbol hMRA hf` to `ℝ → ℂ`. -/
def mraLevelOneFilter (hMRA : IsComplexDyadicMRA V φ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ V 1) (ξ : ℝ) : ℂ :=
  (mraLevelOneSymbol hMRA hf : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `mraLevelOneFilter`. -/
theorem mraLevelOneFilter_def (hMRA : IsComplexDyadicMRA V φ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ V 1) (ξ : ℝ) :
    mraLevelOneFilter hMRA hf ξ =
      (mraLevelOneSymbol hMRA hf : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi)) := by
  rfl

/-- Evaluation formula for `mraLevelOneFilter`. -/
@[simp, grind =]
theorem mraLevelOneFilter_apply (hMRA : IsComplexDyadicMRA V φ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ V 1) (ξ : ℝ) :
    mraLevelOneFilter hMRA hf ξ =
      (mraLevelOneSymbol hMRA hf : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi)) := by
  rfl

/-- `mraLevelOneFilter hMRA hf` is `2π`-periodic on `ℝ`. -/
theorem mraLevelOneFilter_periodic (hMRA : IsComplexDyadicMRA V φ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ V 1) :
    Function.Periodic (mraLevelOneFilter hMRA hf) (2 * Real.pi) := fun ξ ↦ by
  simp only [mraLevelOneFilter_apply, AddCircle.coe_add_period]

private lemma fourierCoeff_mraLevelOneSymbol (hMRA : IsComplexDyadicMRA V φ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ V 1) (m : ℤ) :
    @AddCircle.fourierCoeff (2 * Real.pi) ⟨by positivity⟩ ℂ _ _ (mraLevelOneSymbol hMRA hf) m =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪dyadicAtomLp φ 1 (-m), f⟫_ℂ := by
  have hT : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  rw [← AddCircle.fourierBasis_repr]
  change ((AddCircle.fourierBasis (T := 2 * Real.pi)).repr (mraLevelOneSymbol hMRA hf)) m = _
  rw [mraLevelOneSymbol]; dsimp only; rw [LinearIsometryEquiv.apply_symm_apply]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((hMRA.hilbertBasisLevel 1).repr ⟨f, hf⟩ (-m)) = _
  rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, hMRA.coe_hilbertBasisLevel]

/-- **Spectral transfer lemma for `V 1`**: every `f ∈ V 1` satisfies
`(𝓕_B f)(2 * ξ) = mraLevelOneFilter hMRA hf ξ * (𝓕_B φ)(ξ)` almost everywhere on `ℝ`. -/
theorem ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one (hMRA : IsComplexDyadicMRA V φ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ V 1) :
    ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ f) (2 * ξ) =
        mraLevelOneFilter hMRA hf ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ := by
  have hT : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  let c : ℤ → ℂ := fun k ↦ ⟪dyadicAtomLp φ 1 k, f⟫_ℂ
  let fN : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k • dyadicAtomLp φ 1 k
  let MN : ℕ → Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) hT) :=
    fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k) • AddCircle.fourierBasis (T := 2 * Real.pi) (-k)
  have hf_hasSum : HasSum (fun k : ℤ ↦ c k • dyadicAtomLp φ 1 k) f := by
    have h := ((hMRA.hilbertBasisLevel 1).hasSum_repr ⟨f, hf⟩).map
      (V 1).subtype.toAddMonoidHom continuous_subtypeVal
    refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
      Submodule.coe_smul_of_tower, HilbertBasis.repr_apply_apply, Submodule.coe_inner,
      hMRA.coe_hilbertBasisLevel, c]
  have hM_hasSum : HasSum (fun k : ℤ ↦
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k) • AddCircle.fourierBasis (T := 2 * Real.pi) (-k))
      (mraLevelOneSymbol hMRA hf) := by
    have h1 := (Equiv.neg ℤ).hasSum_iff.mpr
      ((AddCircle.fourierBasis (T := 2 * Real.pi)).hasSum_repr (mraLevelOneSymbol hMRA hf))
    refine h1.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, AddCircle.fourierBasis_repr,
      fourierCoeff_mraLevelOneSymbol, neg_neg, c]
  have hf_tend : Tendsto (fun N : ℕ ↦ Lp.bochnerPlancherelEquiv ℝ ℂ (fN N)) atTop
      (𝓝 (Lp.bochnerPlancherelEquiv ℝ ℂ f)) :=
    (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous.continuousAt.tendsto.comp
      (tendsto_sum_Icc_of_hasSum hf_hasSum)
  obtain ⟨ns1, hns1_mono, hns1_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hf_tend).exists_seq_tendsto_ae
  obtain ⟨ns2, hns2_mono, hns2_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((tendsto_sum_Icc_of_hasSum hM_hasSum).comp hns1_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := ns1 ∘ ns2
  have hns_f_ae : ∀ᵐ (ξ : ℝ) ∂volume,
      Tendsto (fun j : ℕ ↦ (Lp.bochnerPlancherelEquiv ℝ ℂ (fN (ns j))) (2 * ξ)) atTop
        (𝓝 ((Lp.bochnerPlancherelEquiv ℝ ℂ f) (2 * ξ))) :=
    ((ae_iff_ae_comp_mul_left two_ne_zero).mp hns1_ae).mono fun _ h ↦ h.comp hns2_mono.tendsto_atTop
  have hns_M_ae : ∀ᵐ (ξ : ℝ) ∂volume,
      Tendsto (fun j : ℕ ↦ (MN (ns j) : AddCircle (2 * Real.pi) → ℂ)
          (ξ : AddCircle (2 * Real.pi)))
        atTop (𝓝 (mraLevelOneFilter hMRA hf ξ)) :=
    ae_of_ae_haarAddCircle_two_pi (P := fun z ↦ Tendsto (fun j : ℕ ↦
      (MN (ns j) : AddCircle (2 * Real.pi) → ℂ) z) atTop
      (𝓝 ((mraLevelOneSymbol hMRA hf : AddCircle (2 * Real.pi) → ℂ) z))) hns2_ae
  have hterm_eq : ∀ N : ℕ, ∀ᵐ (ξ : ℝ) ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ (fN N)) (2 * ξ) =
        (MN N : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi)) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ := fun N ↦ by
    have hq2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero
    have hfN_eval : ∀ᵐ (ξ : ℝ) ∂volume,
        (Lp.bochnerPlancherelEquiv ℝ ℂ (fN N)) (2 * ξ) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            c k * (Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp φ 1 k)) (2 * ξ) := by
      rw [show Lp.bochnerPlancherelEquiv ℝ ℂ (fN N) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          c k • Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp φ 1 k) by simp only [fN, map_sum,
            map_smul]]
      have hsm : ∀ᵐ η ∂volume, ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
          (c k • Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp φ 1 k)) η =
            c k * (Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp φ 1 k)) η :=
        (ae_ball_iff (Finset.Icc (-(N : ℤ)) N).countable_toSet).mpr fun k _ ↦
          (Lp.coeFn_smul (c k) _).mono fun _ h ↦ by rw [h, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hq2.ae (Lp.coeFn_fun_finsetSum (Finset.Icc (-(N : ℤ)) N)
        (fun k ↦ c k • Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp φ 1 k))), hq2.ae hsm] with
        ξ h1 h2
      rw [smul_eq_mul] at h1 h2; rw [h1]; exact Finset.sum_congr rfl fun k hk ↦ h2 k hk
    have hMN_eval : ∀ᵐ (ξ : ℝ) ∂volume,
        (MN N : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi)) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k *
              Complex.exp (-(((k : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by
      have hcirc : ∀ᵐ z ∂(@AddCircle.haarAddCircle (2 * Real.pi) hT),
          (MN N : AddCircle (2 * Real.pi) → ℂ) z =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k *
                AddCircle.fourier (T := 2 * Real.pi) (-k) z := by
        have hsm : ∀ᵐ z ∂(@AddCircle.haarAddCircle (2 * Real.pi) hT),
            ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
              (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k) •
                  AddCircle.fourierBasis (T := 2 * Real.pi) (-k)) z =
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k *
                  AddCircle.fourier (T := 2 * Real.pi) (-k) z :=
          (ae_ball_iff (Finset.Icc (-(N : ℤ)) N).countable_toSet).mpr fun k _ ↦ by
            filter_upwards [Lp.coeFn_smul ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k)
              (AddCircle.fourierBasis (T := 2 * Real.pi) (-k)),
              AddCircle.coeFn_fourierLp (T := 2 * Real.pi) 2 (-k)] with z hz1 hz2
            rw [hz1, Pi.smul_apply, smul_eq_mul, AddCircle.coe_fourierBasis, hz2]
        filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Icc (-(N : ℤ)) N)
          (fun k ↦ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c k) •
            AddCircle.fourierBasis (T := 2 * Real.pi) (-k)), hsm] with z hz1 hz2
        rw [hz1]; exact Finset.sum_congr rfl fun k hk ↦ hz2 k hk
      filter_upwards [ae_of_ae_haarAddCircle_two_pi hcirc] with ξ hξ
      rw [hξ]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [AddCircle.fourier_coe_apply]; congr 2
      have h2piC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      push_cast; field_simp [h2piC]
    have hatom_ae := (ae_ball_iff (Finset.Icc (-(N : ℤ)) N).countable_toSet).mpr fun k _ ↦
      bochnerPlancherelEquiv_dyadicAtomLp_one φ k
    filter_upwards [hfN_eval, hMN_eval, hatom_ae] with ξ h1 h2 h3
    rw [h1, h2, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [h3 k hk]; ring
  filter_upwards [hns_f_ae, hns_M_ae, ae_all_iff.mpr fun j : ℕ ↦ hterm_eq (ns j)] with ξ hf_lim
      hM_lim hEq
  exact tendsto_nhds_unique hf_lim (by simp_rw [hEq]; exact hM_lim.mul_const _)

/-- The `L²(AddCircle (2π))` low-pass Fourier symbol `m₀` of `hMRA : IsComplexDyadicMRA V φ`. -/
def mraLowPassSymbol (hMRA : IsComplexDyadicMRA V φ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩) :=
  mraLevelOneSymbol hMRA hMRA.mem_V_one

/-- Definitional unfolding of `mraLowPassSymbol`. -/
theorem mraLowPassSymbol_def (hMRA : IsComplexDyadicMRA V φ) :
    mraLowPassSymbol hMRA = mraLevelOneSymbol hMRA hMRA.mem_V_one := by rfl

/-- The `2π`-periodic low-pass scaling filter `m₀` of `hMRA : IsComplexDyadicMRA V φ`. -/
def mraLowPassFilter (hMRA : IsComplexDyadicMRA V φ) : ℝ → ℂ :=
  mraLevelOneFilter hMRA hMRA.mem_V_one

/-- Definitional unfolding of `mraLowPassFilter`. -/
theorem mraLowPassFilter_def (hMRA : IsComplexDyadicMRA V φ) (ξ : ℝ) :
    mraLowPassFilter hMRA ξ = mraLevelOneFilter hMRA hMRA.mem_V_one ξ := by rfl

/-- `mraLowPassFilter hMRA` is `2π`-periodic. -/
theorem mraLowPassFilter_periodic (hMRA : IsComplexDyadicMRA V φ) :
    Function.Periodic (mraLowPassFilter hMRA) (2 * Real.pi) :=
  mraLevelOneFilter_periodic hMRA hMRA.mem_V_one

/-- Two-scale refinement equation for `φ` with low-pass filter `mraLowPassFilter hMRA`. -/
theorem ae_bochnerPlancherelEquiv_two_mul_scaling (hMRA : IsComplexDyadicMRA V φ) :
    ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (2 * ξ) =
        mraLowPassFilter hMRA ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ :=
  ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one hMRA hMRA.mem_V_one

/-- **QMF identity for the MRA low-pass filter**:
`‖mraLowPassFilter hMRA ξ‖² + ‖mraLowPassFilter hMRA (ξ + π)‖² = 1` almost everywhere on `ℝ`. -/
theorem mraLowPassFilter_qmf (hMRA : IsComplexDyadicMRA V φ) :
    ∀ᵐ ξ ∂volume, ‖mraLowPassFilter hMRA ξ‖ ^ 2 + ‖mraLowPassFilter hMRA (ξ + Real.pi)‖ ^ 2 = 1 :=
  qmf_norm_sq_add_shift_pi hMRA.orthonormal_translateLp (mraLowPassFilter_periodic hMRA)
    (ae_bochnerPlancherelEquiv_two_mul_scaling hMRA)

/-- The `L²(AddCircle (2π))` high-pass Fourier symbol `m₁` of `mallatMotherWavelet hMRA`. -/
def mraHighPassSymbol (hMRA : IsComplexDyadicMRA V φ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩) :=
  mraLevelOneSymbol hMRA (mallatMotherWavelet_mem_V_one hMRA)

/-- Definitional unfolding of `mraHighPassSymbol`. -/
theorem mraHighPassSymbol_def (hMRA : IsComplexDyadicMRA V φ) :
    mraHighPassSymbol hMRA = mraLevelOneSymbol hMRA (mallatMotherWavelet_mem_V_one hMRA) := by rfl

/-- The `2π`-periodic high-pass filter `m₁` associated with `mallatMotherWavelet hMRA`. -/
def mraHighPassFilter (hMRA : IsComplexDyadicMRA V φ) : ℝ → ℂ :=
  mraLevelOneFilter hMRA (mallatMotherWavelet_mem_V_one hMRA)

/-- Definitional unfolding of `mraHighPassFilter`. -/
theorem mraHighPassFilter_def (hMRA : IsComplexDyadicMRA V φ) (ξ : ℝ) :
    mraHighPassFilter hMRA ξ =
      mraLevelOneFilter hMRA (mallatMotherWavelet_mem_V_one hMRA) ξ := by rfl

/-- `mraHighPassFilter hMRA` is `2π`-periodic. -/
theorem mraHighPassFilter_periodic (hMRA : IsComplexDyadicMRA V φ) :
    Function.Periodic (mraHighPassFilter hMRA) (2 * Real.pi) :=
  mraLevelOneFilter_periodic hMRA (mallatMotherWavelet_mem_V_one hMRA)

/-- Two-scale wavelet equation for `mallatMotherWavelet hMRA` with high-pass filter
`mraHighPassFilter hMRA`. -/
theorem ae_bochnerPlancherelEquiv_two_mul_wavelet (hMRA : IsComplexDyadicMRA V φ) :
    ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ (mallatMotherWavelet hMRA)) (2 * ξ) =
        mraHighPassFilter hMRA ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ :=
  ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one hMRA (mallatMotherWavelet_mem_V_one hMRA)

/-- **Canonical QMF relation for the Mallat mother wavelet**: `mraHighPassFilter hMRA` agrees
almost everywhere with `canonicalHighPass (mraLowPassFilter hMRA)`. -/
theorem mraHighPassFilter_ae_eq_canonicalHighPass (hMRA : IsComplexDyadicMRA V φ) :
    ∀ᵐ ξ ∂volume,
      mraHighPassFilter hMRA ξ = canonicalHighPass (mraLowPassFilter hMRA) ξ := by
  have hT : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  let μ := @AddCircle.haarAddCircle (2 * Real.pi) hT
  let M0 : Lp ℂ 2 μ := mraLevelOneSymbol hMRA hMRA.mem_V_one
  let M1 : Lp ℂ 2 μ := mraLevelOneSymbol hMRA (mallatMotherWavelet_mem_V_one hMRA)
  let πc : AddCircle (2 * Real.pi) := (Real.pi : ℝ)
  let hfun : AddCircle (2 * Real.pi) → ℂ := fun z ↦ AddCircle.fourier (-1) z * star (M0 (z + πc))
  have hM0_shift : MemLp (fun z : AddCircle (2 * Real.pi) ↦ star (M0 (z + πc))) 2 μ :=
    ((Lp.memLp M0).comp_measurePreserving (measurePreserving_add_right μ πc)).star
  have hh_mem : MemLp hfun 2 μ :=
    hM0_shift.norm.mono'
      (((AddCircle.fourier (-1)).continuous.aestronglyMeasurable).mul
        hM0_shift.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul])
  have hH_eq_M1 : hh_mem.toLp hfun = M1 := by
    apply (AddCircle.fourierBasis (T := 2 * Real.pi)).repr.injective; ext n
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      AddCircle.fourierCoeff_congr_ae hh_mem.coeFn_toLp]
    have hcoeff_H : AddCircle.fourierCoeff hfun n =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * mraWaveletCoeff φ (-n) := by
      rw [AddCircle.fourierCoeff, ← integral_add_right_eq_self (μ := μ)
        (fun z ↦ AddCircle.fourier (-n) z • hfun z) (-πc)]
      have hrew : (fun z : AddCircle (2 * Real.pi) ↦
            AddCircle.fourier (-n) (z + -πc) • hfun (z + -πc)) =
          fun z ↦ ((-1 : ℂ) ^ (n + 1)) * (AddCircle.fourier (-(n + 1)) z * star (M0 z)) := by
        ext z; simp only [hfun, smul_eq_mul, add_assoc, neg_add_cancel, add_zero]
        have hmul : AddCircle.fourier (-n) (z + -πc) * AddCircle.fourier (-1) (z + -πc) =
            AddCircle.fourier (-(n + 1)) (z + -πc) := by
          rw [← AddCircle.fourier_add, show (-n : ℤ) + (-1 : ℤ) = -(n + 1) by ring]
        have hphase : AddCircle.fourier (-(n + 1)) (-πc) = (-1 : ℂ) ^ (n + 1) := by
          have hcoe : (-πc : AddCircle (2 * Real.pi)) =
              ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by simp [πc]
          rw [hcoe, AddCircle.fourier_coe_apply]
          have h2piC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
            exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (-(n + 1) : ℤ) * ((-Real.pi : ℝ) : ℂ) /
              ((2 * Real.pi : ℝ) : ℂ) = ((n + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by
            push_cast; field_simp [h2piC], Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
        rw [← mul_assoc, hmul,
          show AddCircle.fourier (-(n + 1)) (z + -πc) =
              AddCircle.fourier (-(n + 1)) z * AddCircle.fourier (-(n + 1)) (-πc) by
            rw [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
              ← AddCircle.fourier_apply, ← AddCircle.fourier_apply], hphase]; ring
      rw [hrew, integral_const_mul]
      have hconj_int : ∫ z : AddCircle (2 * Real.pi),
            AddCircle.fourier (-(n + 1)) z * star (M0 z) ∂μ =
          star (AddCircle.fourierCoeff M0 (-(n + 1))) := by
        rw [AddCircle.fourierCoeff, RCLike.star_def, ← integral_conj]
        refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
        rw [smul_eq_mul, map_mul, ← AddCircle.fourier_neg, neg_neg, ← RCLike.star_def]
      rw [hconj_int, fourierCoeff_mraLevelOneSymbol, neg_neg, star_mul',
        show star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from
          Complex.conj_ofReal _, mraWaveletCoeff_apply, mraScalingCoeff_apply,
        show (1 : ℤ) - -n = n + 1 by ring]; ring
    rw [hcoeff_H, fourierCoeff_mraLevelOneSymbol, inner_dyadicAtomLp_one_mallatMotherWavelet]
  have hae_circ : (M1 : AddCircle (2 * Real.pi) → ℂ) =ᵐ[μ] hfun := hH_eq_M1 ▸ hh_mem.coeFn_toLp
  filter_upwards [ae_of_ae_haarAddCircle_two_pi hae_circ] with ξ hξ
  rw [mraHighPassFilter_def, mraLevelOneFilter_apply, canonicalHighPass_apply,
    mraLowPassFilter_def, mraLevelOneFilter_apply]
  change (M1 : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi)) = _
  rw [hξ]
  simp only [hfun, πc, ← QuotientAddGroup.mk_add, AddCircle.fourier_coe_apply]; congr 2
  have h2piC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  push_cast; field_simp [h2piC]

/-- The integer translates of `mallatMotherWavelet hMRA` form an orthonormal system. -/
theorem orthonormal_translateLp_mallatMotherWavelet (hMRA : IsComplexDyadicMRA V φ) :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) (mallatMotherWavelet hMRA)) := by
  rw [qmf_wavelet_orthonormal_iff hMRA.orthonormal_translateLp (mraHighPassFilter_periodic hMRA)
    (ae_bochnerPlancherelEquiv_two_mul_wavelet hMRA)]
  have hpi_shift := (measurePreserving_add_right (volume : Measure ℝ)
    Real.pi).quasiMeasurePreserving.ae (mraHighPassFilter_ae_eq_canonicalHighPass hMRA)
  filter_upwards [mraLowPassFilter_qmf hMRA, mraHighPassFilter_ae_eq_canonicalHighPass hMRA,
    hpi_shift] with ξ hqmf hm1 hm1_pi
  rw [hm1, hm1_pi]
  exact ((qmfPolyphaseMatrix_mul_conjTranspose_eq_one_iff _ _ ξ).mp
    (canonicalHighPass_qmf_unitary (mraLowPassFilter_periodic hMRA) hqmf)).2.1

/-- Every integer translate of `φ` is orthogonal to every integer translate of
`mallatMotherWavelet hMRA`. -/
theorem inner_translateLp_mallatMotherWavelet_eq_zero (hMRA : IsComplexDyadicMRA V φ) (n m : ℤ) :
    ⟪Gabor.translateLp (n : ℝ) φ, Gabor.translateLp (m : ℝ) (mallatMotherWavelet hMRA)⟫_ℂ = 0 := by
  refine ((qmf_cross_orthogonality_iff hMRA.orthonormal_translateLp
    (mraLowPassFilter_periodic hMRA) (mraHighPassFilter_periodic hMRA)
    (ae_bochnerPlancherelEquiv_two_mul_scaling hMRA)
    (ae_bochnerPlancherelEquiv_two_mul_wavelet hMRA)).mpr ?_) n m
  have hpi_shift := (measurePreserving_add_right (volume : Measure ℝ)
    Real.pi).quasiMeasurePreserving.ae (mraHighPassFilter_ae_eq_canonicalHighPass hMRA)
  filter_upwards [mraLowPassFilter_qmf hMRA, mraHighPassFilter_ae_eq_canonicalHighPass hMRA,
    hpi_shift] with ξ hqmf hm1 hm1_pi
  have hconj := congrArg star ((qmfPolyphaseMatrix_mul_conjTranspose_eq_one_iff _ _ ξ).mp
    (canonicalHighPass_qmf_unitary (mraLowPassFilter_periodic hMRA) hqmf)).2.2
  simp only [star_add, star_mul', star_star, star_zero] at hconj
  rw [hm1, hm1_pi]; simpa only [mul_comm] using hconj

/-- Every integer translate of `mallatMotherWavelet hMRA` belongs to `mraDetailSpace V 0`. -/
theorem translateLp_mallatMotherWavelet_mem_mraDetailSpace (hMRA : IsComplexDyadicMRA V φ) (n : ℤ) :
    Gabor.translateLp (n : ℝ) (mallatMotherWavelet hMRA) ∈ mraDetailSpace V 0 := by
  rw [mem_mraDetailSpace_iff]
  refine ⟨hMRA.translateLp_mem_one n (mallatMotherWavelet_mem_V_one hMRA), ?_⟩
  rw [Submodule.mem_orthogonal]; intro u hu
  let ψn := Gabor.translateLp (n : ℝ) (mallatMotherWavelet hMRA)
  have hsum_u : HasSum (fun k : ℤ ↦ (hMRA.hilbertBasisLevel 0).repr ⟨u, hu⟩ k •
      Gabor.translateLp (k : ℝ) φ) u := by
    have h := ((hMRA.hilbertBasisLevel 0).hasSum_repr ⟨u, hu⟩).map
      (V 0).subtype.toAddMonoidHom continuous_subtypeVal
    refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
      Submodule.coe_smul_of_tower, hMRA.coe_hilbertBasisLevel, dyadicAtomLp_zero]
  have hsum_in := hsum_u.map
    (AddMonoidHom.mk' (fun v ↦ ⟪v, ψn⟫_ℂ) fun v₁ v₂ ↦ inner_add_left v₁ v₂ _)
    (continuous_id.inner continuous_const)
  have hsum_zero : HasSum (fun _ : ℤ ↦ (0 : ℂ)) ⟪u, ψn⟫_ℂ := hsum_in.congr_fun fun k ↦ by
    have h0 : ⟪Gabor.translateLp (k : ℝ) φ, ψn⟫_ℂ = 0 :=
      inner_translateLp_mallatMotherWavelet_eq_zero hMRA k n
    simp only [Function.comp_apply, AddMonoidHom.mk'_apply, inner_smul_left, h0, mul_zero]
  exact hsum_zero.unique hasSum_zero

/-- **Mallat–Meyer detail-space Hilbert basis**: the integer translates of
`mallatMotherWavelet hMRA` form a Hilbert basis of `mraDetailSpace V 0`. -/
def mallatDetailHilbertBasis (hMRA : IsComplexDyadicMRA V φ) :
    HilbertBasis ℤ ℂ (mraDetailSpace V 0) := by
  have hcomp : CompleteSpace (mraDetailSpace V 0) := completeSpace_mraDetailSpace hMRA 0
  let ψ := mallatMotherWavelet hMRA
  let v : ℤ → mraDetailSpace V 0 :=
    fun n ↦ ⟨Gabor.translateLp (n : ℝ) ψ, translateLp_mallatMotherWavelet_mem_mraDetailSpace hMRA n⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro m n
    exact orthonormal_iff_ite.mp (orthonormal_translateLp_mallatMotherWavelet hMRA) m n
  have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hfV1 : (f : Lp ℂ 2 (volume : Measure ℝ)) ∈ V 1 := f.property.1
    have hf_orth_φ : ∀ n m : ℤ,
        ⟪Gabor.translateLp (n : ℝ) φ,
          Gabor.translateLp (m : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ = 0 := fun n m ↦ by
      rw [inner_translateLp_translateLp]
      exact (Submodule.mem_orthogonal _ (f : Lp ℂ 2 (volume : Measure ℝ))).mp f.property.2 _
        (by simpa only [dyadicAtomLp_zero] using hMRA.dyadicAtomLp_mem 0 (n - m))
    have hf_orth_ψ : ∀ n m : ℤ,
        ⟪Gabor.translateLp (n : ℝ) ψ,
          Gabor.translateLp (m : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ = 0 := fun n m ↦ by
      rw [inner_translateLp_translateLp]
      exact (Submodule.mem_orthogonal _ f).mp hf (v (n - m)) (Submodule.subset_span ⟨n - m, rfl⟩)
    let m0 := mraLowPassFilter hMRA; let m1 := mraHighPassFilter hMRA
    let mf := mraLevelOneFilter hMRA hfV1
    have hpi_inv_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have heq1 : ∀ᵐ ξ ∂volume,
        star (m0 ξ) * mf ξ + star (m0 (ξ + Real.pi)) * mf (ξ + Real.pi) = 0 :=
      (qmf_cross_orthogonality_iff hMRA.orthonormal_translateLp (mraLowPassFilter_periodic hMRA)
        (mraLevelOneFilter_periodic hMRA hfV1) (ae_bochnerPlancherelEquiv_two_mul_scaling hMRA)
        (ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one hMRA hfV1)).mp hf_orth_φ
    have heq2 : ∀ᵐ ξ ∂volume,
        star (m1 ξ) * mf ξ + star (m1 (ξ + Real.pi)) * mf (ξ + Real.pi) = 0 := by
      have hspec0 : ∀ᵐ ξ ∂volume,
          spectralPeriodization ψ (f : Lp ℂ 2 (volume : Measure ℝ)) (2 * ξ) = 0 :=
        (ae_iff_ae_comp_mul_left two_ne_zero).mp
          ((forall_inner_translateLp_eq_zero_iff ψ (f : Lp ℂ 2 (volume : Measure ℝ))).mp hf_orth_ψ)
      have htwo := ae_spectralPeriodization_two_mul_general hMRA.orthonormal_translateLp
        (mraHighPassFilter_periodic hMRA) (mraLevelOneFilter_periodic hMRA hfV1)
        (ae_bochnerPlancherelEquiv_two_mul_wavelet hMRA)
        (ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one hMRA hfV1)
      filter_upwards [hspec0, htwo] with ξ h1 h2
      rw [h1] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left hpi_inv_ne
    have hpi_shift := (measurePreserving_add_right (volume : Measure ℝ)
      Real.pi).quasiMeasurePreserving.ae (mraHighPassFilter_ae_eq_canonicalHighPass hMRA)
    have hmf_zero : ∀ᵐ ξ ∂volume, mf ξ = 0 := by
      filter_upwards [mraLowPassFilter_qmf hMRA, mraHighPassFilter_ae_eq_canonicalHighPass hMRA,
        hpi_shift, heq1, heq2] with ξ hqmf hm1 hm1_pi h1 h2
      have hstar_exp : ∀ t : ℝ, star (Complex.exp (-(t : ℂ) * Complex.I)) =
          Complex.exp ((t : ℂ) * Complex.I) := fun t ↦ by
        rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
      have h2pi : ξ + Real.pi + Real.pi = ξ + 2 * Real.pi := by ring
      have hm0_per : m0 (ξ + 2 * Real.pi) = m0 ξ := mraLowPassFilter_periodic hMRA ξ
      have hshift_exp : Complex.exp (((ξ + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp ((ξ : ℂ) * Complex.I) := by
        rw [show ((ξ + Real.pi : ℝ) : ℂ) * Complex.I =
            (ξ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      have h2' : m0 (ξ + Real.pi) * mf ξ - m0 ξ * mf (ξ + Real.pi) = 0 := by
        rw [show m1 ξ = canonicalHighPass m0 ξ from hm1,
          show m1 (ξ + Real.pi) = canonicalHighPass m0 (ξ + Real.pi) from hm1_pi] at h2
        simp only [canonicalHighPass_apply, star_mul', star_star, hstar_exp, h2pi, hm0_per,
          hshift_exp] at h2
        exact (mul_eq_zero.mp (show Complex.exp ((ξ : ℂ) * Complex.I) *
          (m0 (ξ + Real.pi) * mf ξ - m0 ξ * mf (ξ + Real.pi)) = 0 by linear_combination h2))
          |>.resolve_left (Complex.exp_ne_zero _)
      have hnorm_sum : m0 ξ * star (m0 ξ) + star (m0 (ξ + Real.pi)) * m0 (ξ + Real.pi) = 1 := by
        rw [RCLike.star_def, RCLike.mul_conj, RCLike.conj_mul]
        dsimp only [m0]
        simpa only [map_add, map_pow, map_one] using congrArg (RCLike.ofReal : ℝ → ℂ) hqmf
      linear_combination -mf ξ * hnorm_sum + m0 ξ * h1 + star (m0 (ξ + Real.pi)) * h2'
    have hfHat_zero :
        (Lp.bochnerPlancherelEquiv ℝ ℂ (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
      refine (ae_iff_ae_comp_mul_left two_ne_zero).mpr ?_
      filter_upwards [ae_bochnerPlancherelEquiv_two_mul_of_mem_V_one hMRA hfV1, hmf_zero] with
        ξ h1 h2
      rw [h1, show mraLevelOneFilter hMRA hfV1 ξ = 0 from h2, zero_mul, Pi.zero_apply]
    ext1; rw [Submodule.coe_zero]
    exact (Lp.bochnerPlancherelEquiv ℝ ℂ).injective
      (Lp.ext (hfHat_zero.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm |>.trans (by
        rw [map_zero])))
  exact HilbertBasis.mkOfOrthogonalEqBot hv hbot

/-- Coercing the `n`-th element of `mallatDetailHilbertBasis hMRA` to `L²(ℝ, ℂ)` yields
`Gabor.translateLp (n : ℝ) (mallatMotherWavelet hMRA)`. -/
@[simp, grind =]
theorem coe_mallatDetailHilbertBasis (hMRA : IsComplexDyadicMRA V φ) (n : ℤ) :
    (mallatDetailHilbertBasis hMRA n : Lp ℂ 2 (volume : Measure ℝ)) =
      Gabor.translateLp (n : ℝ) (mallatMotherWavelet hMRA) := by
  have hcomp : CompleteSpace (mraDetailSpace V 0) := completeSpace_mraDetailSpace hMRA 0
  simp only [mallatDetailHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **Mallat–Meyer Wavelet Construction Theorem**: for any complex dyadic MRA `(V, φ)` in
`L²(ℝ, ℂ)`, the dyadic wavelet system `{(k, n) ↦ dyadicAtomLp (mallatMotherWavelet hMRA) k n}`
forms a Hilbert basis of `L²(ℝ, ℂ)`. -/
def mallatWaveletHilbertBasis (hMRA : IsComplexDyadicMRA V φ) :
    HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  mraWaveletHilbertBasisOfDetailBasis hMRA (mallatDetailHilbertBasis hMRA)
    (coe_mallatDetailHilbertBasis hMRA)

/-- Evaluation of `mallatWaveletHilbertBasis hMRA` at `(k, n) : ℤ × ℤ` is
`dyadicAtomLp (mallatMotherWavelet hMRA) k n`. -/
@[simp, grind =]
theorem coe_mallatWaveletHilbertBasis (hMRA : IsComplexDyadicMRA V φ) (k n : ℤ) :
    mallatWaveletHilbertBasis hMRA (k, n) = dyadicAtomLp (mallatMotherWavelet hMRA) k n :=
  coe_mraWaveletHilbertBasisOfDetailBasis hMRA (mallatDetailHilbertBasis hMRA)
    (coe_mallatDetailHilbertBasis hMRA) k n

end MallatTheorem

/-! ### 4. Concrete non-vacuity witness: the classical Shannon MRA -/

section ShannonWitness

private lemma sincSampleLp_pi_eq_translateLp (n : ℤ) :
    sincSampleLp Real.pi Real.pi_pos n =
      Gabor.translateLp (n : ℝ) (sincSampleLp Real.pi Real.pi_pos 0) := by
  apply Lp.ext
  have hq := (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_sincSampleLp Real.pi_pos n,
    Gabor.coeFn_translateLp (n : ℝ) (sincSampleLp Real.pi Real.pi_pos 0),
    hq.ae_eq_comp (coeFn_sincSampleLp Real.pi_pos 0)] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, Gabor.translateFun_apply, h3, sincSampleFun_apply, sincSampleFun_apply]
  congr 3; push_cast; ring

/-- **Concrete MRA non-vacuity witness (Shannon MRA)**: the band-limited subspaces
`V_k = Lp.bandLimitedSubspace ℝ ℂ (2^k * π)` with scaling function `φ = sincSampleLp π _ 0` form
a complex dyadic MRA in `L²(ℝ, ℂ)`. -/
theorem shannonMRA_isComplexDyadicMRA :
    IsComplexDyadicMRA (fun k : ℤ ↦ Lp.bandLimitedSubspace ℝ ℂ ((2 : ℝ) ^ k * Real.pi))
      (sincSampleLp Real.pi Real.pi_pos 0) := by
  refine ⟨fun k ↦ isClosed_bandLimitedSubspace _, fun k ↦ ?_, fun k f ↦ ?_, ?_, ?_, ?_⟩
  · refine Lp.bandLimitedSubspace_mono (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le)
    rw [zpow_add_one₀ two_ne_zero]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
  · rw [Lp.mem_bandLimitedSubspace, Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff,
      Lp.isBandLimited_iff, bochnerPlancherelEquiv_dilateLinearIsometryEquiv]
    have hinv_ne : (2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
    have hcoeff_ne : (((|(2 : ℝ)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hinv_ne) _).ne'
    have hcoe := Lp.coeFn_dilateLinearIsometryEquiv (2 : ℝ)⁻¹ hinv_ne
      (Lp.bochnerPlancherelEquiv ℝ ℂ f)
    have hiff_norm : ∀ η : ℝ, (2 : ℝ) ^ (k + 1) * Real.pi < ‖η‖ ↔
        (2 : ℝ) ^ k * Real.pi < ‖(2 : ℝ)⁻¹ * η‖ := fun η ↦ by
      rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      constructor <;> intro h <;> linarith
    refine ⟨fun hf ↦ ?_, fun hf ↦ (ae_iff_ae_comp_mul_left hinv_ne).mpr ?_⟩
    · filter_upwards [hcoe, (ae_iff_ae_comp_mul_left hinv_ne).mp hf] with η h1 h2 hlt
      rw [h1, Complex.real_smul, smul_eq_mul, h2 ((hiff_norm η).mp hlt), mul_zero]
    · filter_upwards [hcoe, hf] with η h1 h2 hlt
      have h0 := h2 ((hiff_norm η).mpr hlt)
      rw [h1, Complex.real_smul, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left hcoeff_ne
  · ext f; simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, fun h k ↦ h ▸ (Lp.bandLimitedSubspace ℝ ℂ _).zero_mem⟩
    have hall : ∀ᵐ ξ ∂volume, ∀ k : ℤ,
        (2 : ℝ) ^ k * Real.pi < ‖ξ‖ → (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ = 0 :=
      ae_all_iff.mpr fun k ↦ Lp.isBandLimited_iff.mp (Lp.mem_bandLimitedSubspace.mp (hf k))
    have hne0 : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ)
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)) * Real.pi) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * Real.pi) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const Real.pi
      exact hgeom.congr fun n ↦ by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    have hfHat0 : (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hall, hne0] with ξ hξ hnz
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (norm_pos_iff.mpr hnz))).exists
      exact hξ (-(n : ℤ)) hn
    exact (Lp.bochnerPlancherelEquiv ℝ ℂ).injective
      (Lp.ext (hfHat0.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm |>.trans (by
        rw [map_zero])))
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    let fHat := Lp.bochnerPlancherelEquiv ℝ ℂ f
    let s : ℕ → Set ℝ := fun n ↦ Set.Icc (-((2 : ℝ) ^ n * Real.pi)) ((2 : ℝ) ^ n * Real.pi)
    let gHat : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
      ((Lp.memLp fHat).indicator measurableSet_Icc.nullMeasurableSet).toLp ((s n).indicator fHat)
    let g : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (gHat n)
    have hnorm_sq : ∀ n : ℕ, ‖f - g n‖ ^ 2 = ∫ ξ : ℝ, ‖fHat ξ - (s n).indicator fHat ξ‖ ^ 2 := by
      intro n
      rw [show ‖f - g n‖ = ‖fHat - gHat n‖ by
        rw [← Lp.norm_bochnerPlancherelEquiv (f - g n), map_sub,
          LinearIsometryEquiv.apply_symm_apply],
        show ‖fHat - gHat n‖ ^ 2 = RCLike.re ⟪fHat - gHat n, fHat - gHat n⟫_ℂ from
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fHat (gHat n),
        ((Lp.memLp fHat).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp] with ξ h1 h2
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), h1, Pi.sub_apply, h2]
    have htend_sq : Tendsto (fun n : ℕ ↦ ‖f - g n‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_sq]; rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖fHat ξ‖ ^ 2)
        (fun n ↦ ((Lp.aestronglyMeasurable fHat).sub
          ((Lp.aestronglyMeasurable fHat).indicator measurableSet_Icc)).norm.pow 2)
        (Lp.memLp fHat).norm.integrable_sq (fun n ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hmem : ξ ∈ s n
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem]
      · have hgrow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * Real.pi) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const Real.pi_pos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgrow.eventually (eventually_ge_atTop |ξ|)] with n hn
        have hmem : ξ ∈ s n := abs_le.mp hn
        simp [Set.indicator_of_mem hmem]
    obtain ⟨n, hn⟩ := (htend_sq.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
    refine ⟨g n, Set.mem_iUnion.mpr ⟨(n : ℤ), ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff,
        LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [((Lp.memLp fHat).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp]
        with ξ hξ hlt
      rw [hξ, Set.indicator_of_notMem]; intro hmem
      linarith [show ‖ξ‖ ≤ (2 : ℝ) ^ (n : ℤ) * Real.pi by
        rw [Real.norm_eq_abs, zpow_natCast]; exact abs_le.mpr hmem]
    · rw [dist_eq_norm]; have hsq : ‖f - g n‖ ^ 2 < ε ^ 2 := hn
      nlinarith [norm_nonneg (f - g n), hε]
  · have hsub : ∀ V₀ : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)),
        V₀ = Lp.bandLimitedSubspace ℝ ℂ Real.pi →
        ∃ b : HilbertBasis ℤ ℂ V₀, ∀ n : ℤ,
          (b n : Lp ℂ 2 (volume : Measure ℝ)) =
            Gabor.translateLp (n : ℝ) (sincSampleLp Real.pi Real.pi_pos 0) := by
      rintro _ rfl
      exact ⟨shannonHilbertBasis Real.pi Real.pi_pos, fun n ↦ by
        rw [coe_shannonHilbertBasis, sincSampleLp_pi_eq_translateLp]⟩
    exact hsub _ (by dsimp; rw [zpow_zero, one_mul])

/-- The Shannon–Mallat wavelet Hilbert basis of `L²(ℝ, ℂ)` obtained by applying
`mallatWaveletHilbertBasis` to `shannonMRA_isComplexDyadicMRA`. -/
def shannonWaveletHilbertBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  mallatWaveletHilbertBasis shannonMRA_isComplexDyadicMRA

end ShannonWitness

end MeasureTheory
