module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.StokesOseenExterior.HomogeneousLittlewoodPaley

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Coordinate Slice Lifting and $d$-Dimensional Product Littlewood–Paley

This module lifts the one-dimensional half-line family and homogeneous Littlewood–Paley estimates
from `HomogeneousLittlewoodPaley` to arbitrary coordinates of $\mathbb{R}^d$ via Fubini slicewise
Fourier representation, yielding:

1. Uniform $\ell^2$-valued $L^p(\mathbb{R}^d; F)$ bounds for arbitrary finite families of
   coordinate half-line projections $\{\mathbf{1}_{\xi_k > t_i}\}_{i \in s}$.
2. Forward and reverse $d$-dimensional product Littlewood–Paley square function inequalities
   for the tensor-product homogeneous dyadic partition $\prod_{k=0}^{d-1} \psi_{j_k}(\xi_k)$.
-/

public section

noncomputable section

open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology
open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Module

namespace TauCeti.PDE

/-! ### Coordinate Slice Lifting on $\mathbb{R}^{n+1}$ -/

section SliceLifting

/-- Linear isometry swapping coordinate `0` and coordinate `k` in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def coordSwapEquiv {n : ℕ} (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 k)

@[simp]
lemma coordSwapEquiv_apply {n : ℕ} (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : coordSwapEquiv k x i = x (Equiv.swap 0 k i) := by
  simp [coordSwapEquiv]

@[simp]
lemma coordSwapEquiv_symm {n : ℕ} (k : Fin (n + 1)) :
    (coordSwapEquiv k).symm = coordSwapEquiv k := by
  ext x i
  simp [coordSwapEquiv]

@[simp]
lemma coordSwapEquiv_self {n : ℕ} (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    coordSwapEquiv k (coordSwapEquiv k x) = x := by
  ext i
  simp [coordSwapEquiv]

private lemma measurePreserving_consEquivL_symm (n : ℕ) :
    MeasurePreserving (EuclideanSpace.consEquivL ℝ n).symm volume volume :=
  (EuclideanSpace.measurePreserving_consEquivL n).symm
    (EuclideanSpace.consEquivL ℝ n).toHomeomorph.toMeasurableEquiv

private lemma qmp_coord0 (n : ℕ) :
    QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ξ 0)
      volume volume := by
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ξ 0) =
      Prod.fst ∘ (EuclideanSpace.consEquivL ℝ n).symm := by
    ext ξ; simp [EuclideanSpace.consEquivL_symm_apply]
  rw [hcomp]
  exact Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_consEquivL_symm n).quasiMeasurePreserving

private lemma memLp_liftCoord0 (n : ℕ) (a : Lp ℂ ∞ (volume : Measure ℝ)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ a (ξ 0)) ∞ volume := by
  have hq := qmp_coord0 n
  have haes : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ a (ξ 0)) volume :=
    (Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving hq
  refine memLp_top_of_bound haes (eLpNormEssSup a volume).toReal ?_
  have hne : eLpNormEssSup a volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
    exact Lp.eLpNorm_ne_top a
  filter_upwards [hq.ae (ae_le_eLpNormEssSup (f := a) (μ := volume))] with ξ hξ
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
    ENNReal.ofReal_toReal hne]
  exact hξ

/-- Lift a 1D $L^\infty$ symbol $a$ to coordinate `0` of $\mathbb{R}^{n+1}$. -/
def liftCoord0Lp (n : ℕ) (a : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (memLp_liftCoord0 n a).toLp fun ξ ↦ a (ξ 0)

lemma coeFn_liftCoord0Lp (n : ℕ) (a : Lp ℂ ∞ (volume : Measure ℝ)) :
    (liftCoord0Lp n a : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] fun ξ ↦ a (ξ 0) :=
  (memLp_liftCoord0 n a).coeFn_toLp

private lemma norm_liftCoord0Lp_le (n : ℕ) (a : Lp ℂ ∞ (volume : Measure ℝ)) :
    ‖liftCoord0Lp n a‖ ≤ ‖a‖ := by
  have hq := qmp_coord0 n
  have haes : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ a (ξ 0)) volume :=
    (Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving hq
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_liftCoord0Lp n a),
    eLpNorm_exponent_top haes, eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
  refine ENNReal.toReal_mono
    (by rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]; exact Lp.eLpNorm_ne_top a) ?_
  exact eLpNormEssSup_le_of_ae_eNorm_bound (hq.ae (ae_le_eLpNormEssSup (f := a) (μ := volume)))

private lemma ae_tendsto_zero_subseq_of_tendsto_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ≥0∞} (hm : ∀ n, AEMeasurable (h n) μ)
    (ht : Tendsto (fun n ↦ ∫⁻ x, h n x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ h (ns k) x) atTop (𝓝 0) := by
  have hstep : ∀ (k N : ℕ), ∃ m > N, ∫⁻ x, h m x ∂μ < ((2 : ℝ≥0∞) ^ k)⁻¹ := fun k N ↦ by
    have hpos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      rw [ENNReal.inv_pos]
      exact ENNReal.pow_ne_top (by norm_num)
    obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.1 ht) (((2 : ℝ≥0∞) ^ k)⁻¹ / 2)
      (ENNReal.div_pos hpos.ne' (by norm_num))
    refine ⟨max M (N + 1), by omega, (hM _ (le_max_left _ _)).trans_lt ?_⟩
    exact ENNReal.half_lt_self hpos.ne' (ENNReal.inv_ne_top.2 (by positivity))
  choose next hnext_gt hnext_lt using hstep
  let ns : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
  have hstrict : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (ns k)
  have hlt : ∀ k : ℕ, ∫⁻ x, h (ns k) x ∂μ < ((2 : ℝ≥0∞) ^ k)⁻¹ := fun k ↦ by
    cases k with
    | zero => exact hnext_lt 0 0
    | succ k => exact hnext_lt (k + 1) (ns k)
  have htsum_lt : ∫⁻ x, ∑' k, h (ns k) x ∂μ < (⊤ : ℝ≥0∞) := by
    rw [lintegral_tsum (fun k ↦ hm (ns k))]
    calc ∑' k : ℕ, ∫⁻ x, h (ns k) x ∂μ
        ≤ ∑' k : ℕ, ((2 : ℝ≥0∞) ^ k)⁻¹ := tsum_le_tsum fun k ↦ (hlt k).le
      _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by simp [ENNReal.inv_pow]
      _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
      _ < (⊤ : ℝ≥0∞) := by
          rw [ENNReal.inv_lt_top]
          exact tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))
  refine ⟨ns, hstrict, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ hm (ns k)) htsum_lt.ne] with x hx
  have hsum : Summable (fun k ↦ (h (ns k) x).toReal) := by
    refine ENNReal.summable_toReal ?_
    exact hx.ne
  have hlim : Tendsto (fun k ↦ (h (ns k) x).toReal) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hfin : ∀ k, h (ns k) x ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top hx.ne (le_tsum (fun i ↦ h (ns i) x) k)
  simpa only [ENNReal.ofReal_zero] using
    ((ENNReal.continuous_ofReal.tendsto 0).comp hlim).congr fun k ↦
      ENNReal.ofReal_toReal (hfin k)

private lemma inner_consEquivL {n : ℕ} (t s : ℝ) (x' y' : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.consEquivL ℝ n (t, x'), EuclideanSpace.consEquivL ℝ n (s, y')⟫_ℝ =
      t * s + ⟪x', y'⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_succ, EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ]
  ring

private lemma fourierMultiplierCLM_liftCoord0_schwartz_toLp {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : 𝓢(ℝ, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F)) :
    Lp.fourierMultiplierCLM F (liftCoord0Lp n (σ.toLp ∞ volume)) (φ.toLp 2 volume) =ᵐ[volume]
      fun x ↦ ∫ s : ℝ, 𝓕⁻ σ (x 0 - s) •
        φ (EuclideanSpace.consEquivL ℝ n (s, ((EuclideanSpace.consEquivL ℝ n).symm x).2)) := by
  set e := EuclideanSpace.consEquivL ℝ n
  have hmp : MeasurePreserving e volume volume := EuclideanSpace.measurePreserving_consEquivL n
  have hmp_symm : MeasurePreserving e.symm volume volume := measurePreserving_consEquivL_symm n
  have hσm : Measurable ((𝓕⁻ σ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := (𝓕⁻ σ).continuous.measurable
  have hφn : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖φ x‖ₑ) :=
    φ.continuous.eNorm.measurable
  set G : EuclideanSpace ℝ (Fin (n + 1)) → F := fun x ↦
    ∫ s : ℝ, 𝓕⁻ σ (x 0 - s) • φ (e (s, (e.symm x).2))
  -- Joint integrability on `(ℝ × ℝⁿ) × ℝ` by changing variable `r = x₀ - s`.
  have hjoint_meas : AEStronglyMeasurable
      (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        𝓕⁻ σ (p.1.1 - p.2) • φ (e (p.2, p.1.2)))
      (((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).prod
        (volume : Measure ℝ)) :=
    (((𝓕⁻ σ).continuous.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).smul
      (φ.continuous.comp (e.continuous.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))).aestronglyMeasurable
  have hjoint_int : Integrable
      (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        𝓕⁻ σ (p.1.1 - p.2) • φ (e (p.2, p.1.2)))
      (((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).prod
        (volume : Measure ℝ)) := by
    have hnorm_meas : AEStronglyMeasurable
        (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          ‖𝓕⁻ σ (p.1.1 - p.2)‖ * ‖φ (e (p.2, p.1.2))‖)
        (((volume : Measure ℝ).prod volume).prod volume) :=
      ((((𝓕⁻ σ).continuous.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).norm).mul
        ((φ.continuous.comp (e.continuous.comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).norm)).aestronglyMeasurable
    have hnorm : Integrable (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        ‖𝓕⁻ σ (p.1.1 - p.2)‖ * ‖φ (e (p.2, p.1.2))‖)
        (((volume : Measure ℝ).prod volume).prod volume) := by
      rw [integrable_prod_iff hnorm_meas]
      have h1 : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
          Integrable (fun s : ℝ ↦ ‖𝓕⁻ σ (z.1 - s)‖ * ‖φ (e (s, z.2))‖) volume := by
        filter_upwards with ⟨x0, x'⟩
        have hbd : ∃ M : ℝ, ∀ y, ‖φ y‖ ≤ M := ⟨SchwartzMap.seminorm ℝ 0 0 φ, fun y ↦ by
          simpa using φ.le_seminorm ℝ 0 0 y⟩
        obtain ⟨M, hM⟩ := hbd
        refine ((𝓕⁻ σ).integrable.norm.comp_sub_left x0 |>.mul_const M).mono'
          ((((𝓕⁻ σ).continuous.comp (continuous_const.sub continuous_id)).norm.mul
            ((φ.continuous.comp (e.continuous.comp
              (continuous_id.prodMk continuous_const))).norm)).aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
      refine ⟨h1, ?_⟩
      have hton : ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin n),
          ∫⁻ s : ℝ, ‖𝓕⁻ σ (z.1 - s)‖ₑ * ‖φ (e (s, z.2))‖ₑ ∂volume
            ∂(volume.prod volume) < (⊤ : ℝ≥0∞) := by
        have hm_inner : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
            ‖𝓕⁻ σ (p.1.1 - p.2)‖ₑ * ‖φ (e (p.2, p.1.2))‖ₑ) :=
          ((hσm.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).eNorm).mul
            (hφn.comp (e.continuous.measurable.comp
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
        rw [lintegral_prod _ hm_inner.lintegral_prod_right'.aemeasurable]
        calc ∫⁻ x0 : ℝ, ∫⁻ x' : EuclideanSpace ℝ (Fin n),
              ∫⁻ s : ℝ, ‖𝓕⁻ σ (x0 - s)‖ₑ * ‖φ (e (s, x'))‖ₑ ∂volume ∂volume ∂volume
            = ∫⁻ x' : EuclideanSpace ℝ (Fin n), ∫⁻ s : ℝ,
                (∫⁻ x0 : ℝ, ‖𝓕⁻ σ (x0 - s)‖ₑ ∂volume) * ‖φ (e (s, x'))‖ₑ ∂volume ∂volume := by
              have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
                  ∫⁻ s : ℝ, ‖𝓕⁻ σ (p.1 - s)‖ₑ * ‖φ (e (s, p.2))‖ₑ ∂volume) :=
                hm_inner.lintegral_prod_right'
              rw [lintegral_lintegral_swap hm1.aemeasurable]
              refine lintegral_congr fun x' ↦ ?_
              have hm2 : Measurable (fun p : ℝ × ℝ ↦ ‖𝓕⁻ σ (p.1 - p.2)‖ₑ * ‖φ (e (p.2, x'))‖ₑ) :=
                ((hσm.comp (measurable_fst.sub measurable_snd)).eNorm).mul
                  (hφn.comp (e.continuous.measurable.comp
                    (measurable_snd.prodMk measurable_const)))
              rw [lintegral_lintegral_swap hm2.aemeasurable]
              refine lintegral_congr fun s ↦ ?_
              exact lintegral_mul_const _
                (show Measurable (fun x0 : ℝ ↦ ‖𝓕⁻ σ (x0 - s)‖ₑ) from
                  (hσm.comp (measurable_id.sub measurable_const)).eNorm)
          _ = (∫⁻ r : ℝ, ‖𝓕⁻ σ r‖ₑ ∂volume) *
              ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin n), ‖φ (e z)‖ₑ ∂(volume.prod volume) := by
              have hshift (s : ℝ) : ∫⁻ x0 : ℝ, ‖𝓕⁻ σ (x0 - s)‖ₑ ∂volume =
                  ∫⁻ r : ℝ, ‖𝓕⁻ σ r‖ₑ ∂volume := by
                simpa using lintegral_sub_right_eq_self (fun r : ℝ ↦ ‖𝓕⁻ σ r‖ₑ) s
              simp_rw [hshift]
              have hm3 : ∀ x' : EuclideanSpace ℝ (Fin n),
                  Measurable (fun s : ℝ ↦ ‖φ (e (s, x'))‖ₑ) := fun x' ↦
                hφn.comp (e.continuous.measurable.comp
                  (measurable_id.prodMk measurable_const))
              simp_rw [lintegral_const_mul _ (hm3 _)]
              have hm4 : Measurable (fun x' : EuclideanSpace ℝ (Fin n) ↦
                  ∫⁻ s : ℝ, ‖φ (e (s, x'))‖ₑ ∂volume) :=
                (hφn.comp (e.continuous.measurable.comp
                  (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'
              rw [lintegral_const_mul _ hm4,
                ← lintegral_prod_symm (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖φ (e z)‖ₑ)
                  (hφn.comp e.continuous.measurable).aemeasurable]
          _ < (⊤ : ℝ≥0∞) := by
              refine ENNReal.mul_lt_top (𝓕⁻ σ).integrable.2 ?_
              rw [← Measure.volume_eq_prod, hmp.lintegral_comp hφn]
              exact φ.integrable.2
      have hpos_eq : ∀ z : ℝ × EuclideanSpace ℝ (Fin n),
          ‖∫ s : ℝ, ‖𝓕⁻ σ (z.1 - s)‖ * ‖φ (e (s, z.2))‖‖ₑ =
            ∫⁻ s : ℝ, ‖𝓕⁻ σ (z.1 - s)‖ₑ * ‖φ (e (s, z.2))‖ₑ := fun z ↦ by
        have hintz : Integrable (fun s : ℝ ↦ ‖𝓕⁻ σ (z.1 - s)‖ * ‖φ (e (s, z.2))‖) volume := by
          have hbd : ∃ M : ℝ, ∀ y, ‖φ y‖ ≤ M := ⟨SchwartzMap.seminorm ℝ 0 0 φ, fun y ↦ by
            simpa using φ.le_seminorm ℝ 0 0 y⟩
          obtain ⟨M, hM⟩ := hbd
          refine ((𝓕⁻ σ).integrable.norm.comp_sub_left z.1 |>.mul_const M).mono'
            ((((𝓕⁻ σ).continuous.comp (continuous_const.sub continuous_id)).norm.mul
              ((φ.continuous.comp (e.continuous.comp
                (continuous_id.prodMk continuous_const))).norm)).aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
        rw [Real.eNorm_eq_ofReal
            (integral_nonneg fun s ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ofReal_integral_eq_lintegral_ofReal hintz
          (Eventually.of_forall fun s ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      refine ⟨hnorm_meas.norm.integral_prod_right', ?_⟩
      simpa [HasFiniteIntegral, hpos_eq] using hton
    exact hnorm.mono' hjoint_meas (Eventually.of_forall fun p ↦ by rw [norm_smul])
  have hG_int : Integrable G volume := by
    have hGe : Integrable (G ∘ e) (volume.prod volume) := by
      have hfun : G ∘ e = fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
          ∫ s : ℝ, 𝓕⁻ σ (z.1 - s) • φ (e (s, z.2)) := by
        ext ⟨x0, x'⟩
        simp [G, e]
      rw [hfun]
      exact hjoint_int.integral_prod_left
    exact (hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).1 hGe
  have hG_bdd : ∀ x, ‖G x‖ ≤ (∫ r : ℝ, ‖𝓕⁻ σ r‖) * SchwartzMap.seminorm ℝ 0 0 φ := fun x ↦ by
    calc ‖G x‖ ≤ ∫ s : ℝ, ‖𝓕⁻ σ (x 0 - s) • φ (e (s, (e.symm x).2))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, ‖𝓕⁻ σ (x 0 - s)‖ * SchwartzMap.seminorm ℝ 0 0 φ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((𝓕⁻ σ).integrable.norm.comp_sub_left (x 0)).mul_const _)
            (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (by simpa using φ.le_seminorm ℝ 0 0 _) (norm_nonneg _)
      _ = (∫ r : ℝ, ‖𝓕⁻ σ r‖) * SchwartzMap.seminorm ℝ 0 0 φ := by
          rw [integral_mul_const]
          congr 1
          simpa using integral_sub_left_eq_self (fun r : ℝ ↦ ‖𝓕⁻ σ r‖) volume (x 0)
  have hG_mem2 : MemLp G 2 volume := by
    set M := (∫ r : ℝ, ‖𝓕⁻ σ r‖) * SchwartzMap.seminorm ℝ 0 0 φ
    have hM0 : 0 ≤ M := mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (apply_nonneg _ _)
    refine memLp_two_iff_integrable_sq_norm hG_int.aestronglyMeasurable |>.2 ?_
    refine (hG_int.norm.const_mul M).mono'
      (hG_int.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG_bdd x) (norm_nonneg _)
  -- Compute `𝓕 G ξ = σ (ξ 0) • 𝓕 φ ξ` for every `ξ`.
  have hG_fourier : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 𝓕 G ξ = σ (ξ 0) • 𝓕 φ ξ := fun ξ ↦ by
    set ξ0 : ℝ := ξ 0
    set ξ' : EuclideanSpace ℝ (Fin n) := (e.symm ξ).2
    have hξ_eq : e (ξ0, ξ') = ξ := by
      have : (ξ0, ξ') = e.symm ξ := by
        ext <;> simp [ξ0, ξ', e, EuclideanSpace.consEquivL_symm_apply]
      rw [this, e.apply_symm_apply]
    have hmod_int : Integrable
        (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          𝐞 (-⟪e p.1, ξ⟫_ℝ) • (𝓕⁻ σ (p.1.1 - p.2) • φ (e (p.2, p.1.2))))
        (((volume : Measure ℝ).prod volume).prod volume) :=
      hjoint_int.norm.mono'
        (((Real.continuous_fourierChar.comp (continuous_neg.comp
          ((e.continuous.comp continuous_fst).inner continuous_const))).aestronglyMeasurable).smul
          hjoint_meas)
        (Eventually.of_forall fun p ↦ by simp [Circle.norm_smul])
    let ea : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ≃ᵐ ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) :=
      MeasurableEquiv.prodAssoc
    have hassoc_symm :
        MeasurePreserving ea.symm
          ((volume : Measure ℝ).prod
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume))
          (((volume : Measure ℝ).prod volume).prod volume) :=
      (measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure ℝ)).symm ea
    have hmod_int_swap : Integrable
        (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
          𝐞 (-⟪e (q.1, q.2.1), ξ⟫_ℝ) • (𝓕⁻ σ (q.1 - q.2.2) • φ (e (q.2.2, q.2.1))))
        ((volume : Measure ℝ).prod
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)) :=
      (hassoc_symm.integrable_comp_emb ea.symm.measurableEmbedding).2 hmod_int
    rw [Real.fourier_eq, ← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
    have hpull : ∀ z : ℝ × EuclideanSpace ℝ (Fin n),
        𝐞 (-⟪e z, ξ⟫_ℝ) • G (e z) =
          ∫ s : ℝ, 𝐞 (-⟪e z, ξ⟫_ℝ) • (𝓕⁻ σ (z.1 - s) • φ (e (s, z.2))) := fun z ↦ by
      simp only [G, e, EuclideanSpace.consEquivL_apply_zero,
        ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def]
      exact (integral_smul ((𝐞 (-⟪e z, ξ⟫_ℝ) : Circle) : ℂ) _).symm
    simp_rw [hpull]
    have hprod_eq := integral_prod
      (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        𝐞 (-⟪e p.1, ξ⟫_ℝ) • (𝓕⁻ σ (p.1.1 - p.2) • φ (e (p.2, p.1.2)))) hmod_int
    dsimp only at hprod_eq
    rw [Measure.volume_eq_prod, ← hprod_eq, ← hassoc_symm.integral_comp ea.symm.measurableEmbedding]
    change ∫ q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ),
        𝐞 (-⟪e (q.1, q.2.1), ξ⟫_ℝ) • (𝓕⁻ σ (q.1 - q.2.2) • φ (e (q.2.2, q.2.1)))
          ∂((volume : Measure ℝ).prod (volume.prod volume)) =
      σ (ξ 0) • 𝓕 φ ξ
    rw [integral_prod_symm _ hmod_int_swap]
    have hinner_eq : ∀ (x0 s : ℝ) (x' : EuclideanSpace ℝ (Fin n)),
        𝐞 (-⟪e (x0, x'), ξ⟫_ℝ) • (𝓕⁻ σ (x0 - s) • φ (e (s, x'))) =
          ((𝐞 (-((x0 - s) * ξ0)) • 𝓕⁻ σ (x0 - s)) : ℂ) •
            (𝐞 (-⟪e (s, x'), ξ⟫_ℝ) • φ (e (s, x'))) := fun x0 s x' ↦ by
      rw [← hξ_eq, inner_consEquivL, inner_consEquivL]
      have harg : -((x0 - s) * ξ0) + -(s * ξ0 + ⟪x', ξ'⟫_ℝ) = -(x0 * ξ0 + ⟪x', ξ'⟫_ℝ) := by ring
      rw [← harg, AddChar.map_add_eq_mul, mul_smul,
        smul_comm (𝐞 (-(s * ξ0 + ⟪x', ξ'⟫_ℝ))) (𝓕⁻ σ (x0 - s)), ← smul_assoc]
    have hinner_int : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
        ∫ x0 : ℝ, 𝐞 (-⟪e (x0, q.1), ξ⟫_ℝ) • (𝓕⁻ σ (x0 - q.2) • φ (e (q.2, q.1))) =
          σ ξ0 • (𝐞 (-⟪e (q.2, q.1), ξ⟫_ℝ) • φ (e (q.2, q.1))) := fun ⟨x', s⟩ ↦ by
      simp_rw [hinner_eq]
      rw [integral_smul_const]
      congr 1
      have hshift : ∫ x0 : ℝ, 𝐞 (-((x0 - s) * ξ0)) • 𝓕⁻ σ (x0 - s) =
          ∫ r : ℝ, 𝐞 (-(r * ξ0)) • 𝓕⁻ σ r :=
        integral_sub_right_eq_self (fun r : ℝ ↦ 𝐞 (-(r * ξ0)) • 𝓕⁻ σ r) s
      rw [hshift, ← Real.fourier_real_eq, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
    simp_rw [hinner_int]
    rw [integral_smul]
    congr 1
    have hswap := (Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (ν := (volume : Measure ℝ))).integral_comp
      (g := fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪e z, ξ⟫_ℝ) • φ (e z))
      MeasurableEquiv.prodComm.measurableEmbedding
    dsimp only [Function.comp_def, Prod.swap] at hswap
    rw [hswap, ← Measure.volume_eq_prod,
      hmp.integral_comp (g := fun x ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • φ x) e.toHomeomorph.measurableEmbedding,
      ← Real.fourier_eq]
    rfl
  have hLp_eq : hG_mem2.toLp G =
      Lp.fourierMultiplierCLM F (liftCoord0Lp n (σ.toLp ∞ volume)) (φ.toLp 2 volume) := by
    refine (Lp.fourierTransformₗᵢ _ F).injective ?_
    change 𝓕 (hG_mem2.toLp G) =
      𝓕 (Lp.fourierMultiplierCLM F (liftCoord0Lp n (σ.toLp ∞ volume)) (φ.toLp 2 volume))
    rw [Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [hG_int.coeFn_fourier_toLp hG_mem2,
      Lp.coeFn_lpSMul (r := 2) (liftCoord0Lp n (σ.toLp ∞ volume)) ((𝓕 φ).toLp 2 volume),
      coeFn_liftCoord0Lp n (σ.toLp ∞ volume),
      (qmp_coord0 n).ae_eq_comp (σ.coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume),
      (𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h4
    rw [h1, hG_fourier ξ, h2, Pi.smul_apply', h3, h4, h5]
  rw [← hLp_eq]
  exact hG_mem2.coeFn_toLp

private lemma ae_slice_memLp_two {n : ℕ}
    {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
      MemLp (fun t : ℝ ↦ f (EuclideanSpace.consEquivL ℝ n (t, x'))) 2 volume := by
  have hprod : MemLp (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      f (EuclideanSpace.consEquivL ℝ n (p.2, p.1))) 2 (volume.prod volume) :=
    (Lp.memLp f).comp_measurePreserving
      ((EuclideanSpace.measurePreserving_consEquivL n).comp Measure.measurePreserving_swap)
  exact hprod.ae_memLp_prod_right

private lemma ae_slice_fourierMultiplierCLM_liftCoord0_schwartz {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : 𝓢(ℝ, ℂ)) (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
      ∃ hf' : MemLp (fun t : ℝ ↦ f (EuclideanSpace.consEquivL ℝ n (t, x'))) 2 volume,
        (fun t : ℝ ↦ Lp.fourierMultiplierCLM F (liftCoord0Lp n (σ.toLp ∞ volume)) f
          (EuclideanSpace.consEquivL ℝ n (t, x'))) =ᵐ[volume]
          Lp.fourierMultiplierCLM F (σ.toLp ∞ volume) (hf'.toLp _) := by
  set e := EuclideanSpace.consEquivL ℝ n
  set m := liftCoord0Lp n (σ.toLp ∞ volume)
  have hmp_swap : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ e (p.2, p.1))
      (volume.prod volume) volume :=
    (EuclideanSpace.measurePreserving_consEquivL n).comp Measure.measurePreserving_swap
  -- Approximate `f` by Schwartz functions `u k` in `L²`.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F),
      Tendsto (fun k ↦ (u k).toLp 2 (volume : Measure _)) atTop (𝓝 f) := by
    have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ F 2
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))) :=
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin (n + 1))) (F := F)
        (p := 2) (μ := volume) ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 hmem
    choose u hu using hv
    exact ⟨u, hvf.congr fun k ↦ (hu k).symm⟩
  have hTu : Tendsto (fun k ↦ Lp.fourierMultiplierCLM F m ((u k).toLp 2 volume))
      atTop (𝓝 (Lp.fourierMultiplierCLM F m f)) :=
    ((Lp.fourierMultiplierCLM F m).continuous.tendsto f).comp hu
  set h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x' ↦
    eLpNorm (fun t : ℝ ↦ ((u k).toLp 2 volume : _ → F) (e (t, x')) - f (e (t, x'))) 2 volume ^ 2 +
    eLpNorm (fun t : ℝ ↦ Lp.fourierMultiplierCLM F m ((u k).toLp 2 volume) (e (t, x')) -
      Lp.fourierMultiplierCLM F m f (e (t, x'))) 2 volume ^ 2
  have hmeas_sub (a b : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
      AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        a (e (p.2, p.1)) - b (e (p.2, p.1))) (volume.prod volume) :=
    ((Lp.aestronglyMeasurable a).sub (Lp.aestronglyMeasurable b)).comp_measurePreserving hmp_swap
  have hmeas_h : ∀ k, AEMeasurable (h k) volume := fun k ↦
    ((hmeas_sub _ _).eLpNorm_prod_right.aemeasurable.pow_const 2).add
      ((hmeas_sub _ _).eLpNorm_prod_right.aemeasurable.pow_const 2)
  have haux : ∀ (a b : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))),
      ∫⁻ x', eLpNorm (fun t : ℝ ↦ a (e (t, x')) - b (e (t, x'))) 2 volume ^ 2 =
        eLpNorm (⇑a - ⇑b) 2 volume ^ 2 := fun a b ↦ by
    have hab := hmeas_sub a b
    have h1 := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) hab
    have h2 : eLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        a (e (p.2, p.1)) - b (e (p.2, p.1))) 2 (volume.prod volume) =
        eLpNorm (⇑a - ⇑b) 2 volume :=
      eLpNorm_comp_measurePreserving
        ((Lp.aestronglyMeasurable a).sub (Lp.aestronglyMeasurable b)) hmp_swap
    rw [← h2, h1, ← ENNReal.rpow_two]
    simpa [eNorm_eq_self] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hab.eLpNorm_prod_right).symm
  have hlint_h : ∀ k, ∫⁻ x', h k x' =
      eLpNorm (⇑((u k).toLp 2 (volume : Measure _)) - ⇑f) 2 volume ^ 2 +
      eLpNorm (⇑(Lp.fourierMultiplierCLM F m ((u k).toLp 2 volume)) -
        ⇑(Lp.fourierMultiplierCLM F m f)) 2 volume ^ 2 := fun k ↦ by
    rw [lintegral_add_left' ((hmeas_sub _ _).eLpNorm_prod_right.aemeasurable.pow_const 2),
      haux, haux]
  have htend_lint : Tendsto (fun k ↦ ∫⁻ x', h k x') atTop (𝓝 0) := by
    simp_rw [hlint_h]
    have hpow2 : ∀ (t : ℕ → ℝ≥0∞), Tendsto t atTop (𝓝 0) →
        Tendsto (fun k ↦ t k ^ 2) atTop (𝓝 0) := fun t ht ↦ by
      have hr := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp ht
      simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
      exact hr.congr fun k ↦ by simp [Function.comp_apply]
    simpa only [add_zero] using
      (hpow2 _ ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hu)).add
        (hpow2 _ ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hTu))
  obtain ⟨ns, -, hns⟩ := ae_tendsto_zero_subseq_of_tendsto_lintegral hmeas_h htend_lint
  have hsch_slice : ∀ k : ℕ, ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
      ∃ hu' : MemLp (fun t : ℝ ↦ ((u k).toLp 2 volume : _ → F) (e (t, x'))) 2 volume,
        (fun t : ℝ ↦ Lp.fourierMultiplierCLM F m ((u k).toLp 2 volume) (e (t, x'))) =ᵐ[volume]
          Lp.fourierMultiplierCLM F (σ.toLp ∞ volume) (hu'.toLp _) := fun k ↦ by
    have hconv := hmp_swap.quasiMeasurePreserving.ae_eq_comp
      (fourierMultiplierCLM_liftCoord0_schwartz_toLp σ (u k))
    have htoLp := hmp_swap.quasiMeasurePreserving.ae_eq_comp
      ((u k).coeFn_toLp (p := 2) (by norm_num)
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    filter_upwards [ae_slice_memLp_two ((u k).toLp 2 volume), Measure.ae_ae_of_ae_prod hconv,
      Measure.ae_ae_of_ae_prod htoLp] with x' hu' hx1 hx2
    refine ⟨hu', ?_⟩
    filter_upwards [hx1, σ.coeFn_fourierMultiplierCLM_toLp (hu'.toLp _)] with t ht1 ht2
    rw [ht2]
    simp only [Function.comp_apply] at ht1
    change Lp.fourierMultiplierCLM F (liftCoord0Lp n (σ.toLp ∞ volume))
      ((u k).toLp 2 volume) (e (t, x')) = _
    rw [ht1]
    simp only [e, EuclideanSpace.consEquivL_apply_zero, ContinuousLinearEquiv.symm_apply_apply]
    refine integral_congr_ae ?_
    filter_upwards [hx2, hu'.coeFn_toLp] with s hs1 hs2
    simp only [Function.comp_apply] at hs1
    rw [hs2, hs1]
  filter_upwards [ae_slice_memLp_two f, ae_slice_memLp_two (Lp.fourierMultiplierCLM F m f),
    ae_all_iff.2 hsch_slice, hns] with x' hf' hTf' hsch hxlim
  refine ⟨hf', ?_⟩
  have hsqrt : ∀ (t : ℕ → ℝ≥0∞), Tendsto (fun k ↦ t k ^ 2) atTop (𝓝 0) →
      Tendsto t atTop (𝓝 0) := fun t ht ↦ by
    have hsq := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp ht
    simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hsq
    refine hsq.congr fun k ↦ ?_
    simp only [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hlim1 : Tendsto (fun k ↦ (hsch (ns k)).choose.toLp _) atTop (𝓝 (hf'.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hzero' := hsqrt _ (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxlim
      (fun _ ↦ bot_le) (fun _ ↦ le_self_add))
    refine hzero'.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hsch (ns k)).choose.coeFn_toLp, hf'.coeFn_toLp] with t h2 h3
    rw [Pi.sub_apply, h2, h3]
  have hlim2 : Tendsto (fun k ↦ Lp.fourierMultiplierCLM F (σ.toLp ∞ volume)
      ((hsch (ns k)).choose.toLp _)) atTop (𝓝 (hTf'.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hzero' := hsqrt _ (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxlim
      (fun _ ↦ bot_le) (fun _ ↦ le_add_self))
    refine hzero'.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hsch (ns k)).choose_spec, hTf'.coeFn_toLp] with t h2 h3
    rw [Pi.sub_apply, ← h2, h3]
  have hlim2' : Tendsto (fun k ↦ Lp.fourierMultiplierCLM F (σ.toLp ∞ volume)
      ((hsch (ns k)).choose.toLp _)) atTop
      (𝓝 (Lp.fourierMultiplierCLM F (σ.toLp ∞ volume) (hf'.toLp _))) :=
    ((Lp.fourierMultiplierCLM F (σ.toLp ∞ volume)).continuous.tendsto _).comp hlim1
  rw [← tendsto_nhds_unique hlim2 hlim2']
  exact hTf'.coeFn_toLp.symm

private lemma ae_slice_fourierMultiplierCLM_liftCoord0_of_tendsto {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a : Lp ℂ ∞ (volume : Measure ℝ)) (σ : ℕ → 𝓢(ℝ, ℂ)) {C : ℝ}
    (hC : ∀ k, ‖(σ k).toLp ∞ (volume : Measure ℝ)‖ ≤ C)
    (ha : ∀ᵐ ξ : ℝ, Tendsto (fun k ↦ σ k ξ) atTop (𝓝 (a ξ)))
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
      ∃ hf' : MemLp (fun t : ℝ ↦ f (EuclideanSpace.consEquivL ℝ n (t, x'))) 2 volume,
        (fun t : ℝ ↦ Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f
          (EuclideanSpace.consEquivL ℝ n (t, x'))) =ᵐ[volume]
          Lp.fourierMultiplierCLM F a (hf'.toLp _) := by
  set e := EuclideanSpace.consEquivL ℝ n
  have hmp_swap : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ e (p.2, p.1))
      (volume.prod volume) volume :=
    (EuclideanSpace.measurePreserving_consEquivL n).comp Measure.measurePreserving_swap
  have ha_toLp : ∀ᵐ ξ : ℝ, Tendsto (fun k ↦ ((σ k).toLp ∞ (volume : Measure ℝ) : ℝ → ℂ) ξ)
      atTop (𝓝 (a ξ)) := by
    filter_upwards [ha,
      ae_all_iff.2 fun k ↦ (σ k).coeFn_toLp (p := ∞) ENNReal.top_ne_zero (volume : Measure ℝ)]
      with ξ h1 h2
    simpa only [h2] using h1
  have hlift_tend : Tendsto (fun k ↦
      Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ k).toLp ∞ volume)) f)
      atTop (𝓝 (Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f)) := by
    refine Lp.tendsto_fourierMultiplierCLM_apply (C := C)
      (Eventually.of_forall fun k ↦ (norm_liftCoord0Lp_le n _).trans (hC k)) ?_ f
    filter_upwards [ae_all_iff.2 fun k ↦ coeFn_liftCoord0Lp n ((σ k).toLp ∞ volume),
      coeFn_liftCoord0Lp n a, (qmp_coord0 n).ae ha_toLp] with ξ h1 h2 h3
    simpa only [h1, h2] using h3
  set h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x' ↦
    eLpNorm (fun t : ℝ ↦
      Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ k).toLp ∞ volume)) f (e (t, x')) -
      Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f (e (t, x'))) 2 volume ^ 2
  have hmeas_sub (k : ℕ) : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ k).toLp ∞ volume)) f (e (p.2, p.1)) -
      Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f (e (p.2, p.1))) (volume.prod volume) :=
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).comp_measurePreserving hmp_swap
  have hmeas_h : ∀ k, AEMeasurable (h k) volume := fun k ↦
    (hmeas_sub k).eLpNorm_prod_right.aemeasurable.pow_const 2
  have hlint_h : ∀ k, ∫⁻ x', h k x' =
      eLpNorm (⇑(Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ k).toLp ∞ volume)) f) -
        ⇑(Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f)) 2 volume ^ 2 := fun k ↦ by
    have hab := hmeas_sub k
    have h1 := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) hab
    have h2 : eLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ k).toLp ∞ volume)) f (e (p.2, p.1)) -
        Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f (e (p.2, p.1))) 2 (volume.prod volume) =
        eLpNorm (⇑(Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ k).toLp ∞ volume)) f) -
          ⇑(Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f)) 2 volume :=
      eLpNorm_comp_measurePreserving
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) hmp_swap
    rw [← h2, h1, ← ENNReal.rpow_two]
    simpa [eNorm_eq_self] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hab.eLpNorm_prod_right).symm
  have htend_lint : Tendsto (fun k ↦ ∫⁻ x', h k x') atTop (𝓝 0) := by
    simp_rw [hlint_h]
    have hr := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlift_tend)
    simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
    exact hr.congr fun k ↦ by simp [Function.comp_apply]
  obtain ⟨ns, hns_mono, hns⟩ := ae_tendsto_zero_subseq_of_tendsto_lintegral hmeas_h htend_lint
  filter_upwards [ae_slice_memLp_two f,
    ae_slice_memLp_two (Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f),
    ae_all_iff.2 fun k ↦ ae_slice_fourierMultiplierCLM_liftCoord0_schwartz (σ k) f,
    hns] with x' hf' hTf' hsch hxlim
  refine ⟨hf', ?_⟩
  have hlim_slice : Tendsto (fun k ↦ Lp.fourierMultiplierCLM F ((σ (ns k)).toLp ∞ volume)
      (hf'.toLp _)) atTop (𝓝 (Lp.fourierMultiplierCLM F a (hf'.toLp _))) :=
    (Lp.tendsto_fourierMultiplierCLM_apply (C := C) (Eventually.of_forall hC) ha_toLp
      (hf'.toLp _)).comp hns_mono.tendsto_atTop
  have hlim_T : Tendsto (fun k ↦ Lp.fourierMultiplierCLM F ((σ (ns k)).toLp ∞ volume)
      (hf'.toLp _)) atTop (𝓝 (hTf'.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hzero' : Tendsto (fun k ↦ eLpNorm (fun t : ℝ ↦
        Lp.fourierMultiplierCLM F (liftCoord0Lp n ((σ (ns k)).toLp ∞ volume)) f (e (t, x')) -
        Lp.fourierMultiplierCLM F (liftCoord0Lp n a) f (e (t, x'))) 2 volume) atTop (𝓝 0) := by
      have hsq := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp hxlim
      simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hsq
      refine hsq.congr fun k ↦ ?_
      simp only [Function.comp_apply, h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    refine hzero'.congr fun k ↦ eLpNorm_congr_ae ?_
    have hsame : (hsch (ns k)).choose.toLp _ = hf'.toLp _ :=
      Lp.ext ((hsch (ns k)).choose.coeFn_toLp.trans hf'.coeFn_toLp.symm)
    filter_upwards [hsame ▸ (hsch (ns k)).choose_spec, hTf'.coeFn_toLp] with t h2 h3
    simp only [e] at h2 h3 ⊢
    rw [Pi.sub_apply, ← h2, h3]
  rw [← tendsto_nhds_unique hlim_T hlim_slice]
  exact hTf'.coeFn_toLp.symm

private lemma exists_schwartz_approx_halfLineLp (t : ℝ) :
    ∃ σ : ℕ → 𝓢(ℝ, ℂ), (∀ k, ‖(σ k).toLp ∞ (volume : Measure ℝ)‖ ≤ 1) ∧
      ∀ᵐ ξ : ℝ, Tendsto (fun k ↦ σ k ξ) atTop (𝓝 (halfLineLp t ξ)) := by
  let g : ℕ → ℝ → ℂ := fun k ξ ↦
    ((stdBump1D (((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t)) -
      stdBump1D (((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t)) : ℝ) : ℂ) * halfLineIndicator t ξ
  have hsmooth : ∀ k : ℕ, ContDiff ℝ ∞ (g k) := fun k ↦ by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hlt : t < ξ
    · have hcd : ContDiff ℝ ∞ (fun y : ℝ ↦
          ((stdBump1D (((2 : ℝ) ^ (k : ℤ))⁻¹ • (y - t)) -
            stdBump1D (((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (y - t)) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((stdBump1D.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)).sub
            (stdBump1D.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)))
      refine hcd.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hlt] with y hy
      simp [g, halfLineIndicator_apply, Set.mem_Ioi.1 hy]
    · have hlt' : ξ < t + (2 : ℝ) ^ (-(k : ℤ)) := by
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k : ℤ))]
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt'] with y hy
      rw [Set.mem_Iio] at hy
      by_cases hty : t < y
      · have hdist : ‖y - t‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
          rw [Real.norm_of_nonneg (sub_pos.2 hty).le]
          linarith
        have h1 : ‖((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (y - t)‖ ≤ stdBump1D.rIn := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_pos two_pos _).le),
            inv_mul_le_iff₀ (zpow_pos two_pos _), stdBump1D_rIn]
          simpa using hdist
        have h2 : ‖((2 : ℝ) ^ (k : ℤ))⁻¹ • (y - t)‖ ≤ stdBump1D.rIn := by
          refine le_trans ?_ h1
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_pos two_pos _).le),
            Real.norm_of_nonneg (inv_nonneg.2 (zpow_pos two_pos _).le)]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (zpow_pos two_pos _)
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -(k : ℤ) ≤ (k : ℤ) by omega)))
            (norm_nonneg _)
        have h1' : stdBump1D (((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (y - t)) = 1 :=
          stdBump1D.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1)
        have h2' : stdBump1D (((2 : ℝ) ^ (k : ℤ))⁻¹ • (y - t)) = 1 :=
          stdBump1D.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2)
        simp only [g, h1', h2', sub_self, Complex.ofReal_zero, zero_mul]
      · simp [g, halfLineIndicator_apply, hty]
  have hcomp : ∀ k : ℕ, HasCompactSupport (g k) := fun k ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall t ((2 : ℝ) ^ (k : ℤ) * 2)) fun ξ hξ ↦ ?_
    by_contra hnot
    apply hξ
    rw [mem_closedBall_iff_norm, not_le] at hnot
    have h1 : stdBump1D.rOut ≤ ‖((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_pos two_pos _).le),
        le_inv_mul_iff₀ (zpow_pos two_pos _), stdBump1D_rOut]
      linarith
    have h2 : stdBump1D.rOut ≤ ‖((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t)‖ := by
      refine h1.trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_pos two_pos _).le),
        Real.norm_of_nonneg (inv_nonneg.2 (zpow_pos two_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (zpow_pos two_pos _)
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -(k : ℤ) ≤ (k : ℤ) by omega)))
        (norm_nonneg _)
    have h1' : stdBump1D (((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t)) = 0 :=
      stdBump1D.zero_of_le_dist (by rwa [dist_zero_right])
    have h2' : stdBump1D (((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t)) = 0 :=
      stdBump1D.zero_of_le_dist (by rwa [dist_zero_right])
    simp only [g, h1', h2', sub_self, Complex.ofReal_zero, zero_mul]
  let σ : ℕ → 𝓢(ℝ, ℂ) := fun k ↦ (hcomp k).toSchwartzMap (hsmooth k)
  refine ⟨σ, fun k ↦ ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(σ k).coeFn_toLp (p := ∞) ENNReal.top_ne_zero (volume : Measure ℝ)] with ξ hξ
    rw [hξ, HasCompactSupport.toSchwartzMap_toFun]
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t))
    have h₂ := stdBump1D.le_one (x := ((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t))
    have h₃ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t))
    have h₄ := stdBump1D.le_one (x := ((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t))
    have habs : |stdBump1D (((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t)) -
        stdBump1D (((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t))| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hind : ‖halfLineIndicator t ξ‖ ≤ 1 := by
      rw [halfLineIndicator_apply]; split_ifs <;> simp
    exact (mul_le_mul habs hind (norm_nonneg _) zero_le_one).trans (by norm_num)
  · filter_upwards [coeFn_halfLineLp t, Measure.ae_ne (volume : Measure ℝ) t] with ξ hξ hne
    rw [hξ]
    simp only [σ, HasCompactSupport.toSchwartzMap_toFun, g]
    have hne0 : ξ - t ≠ 0 := sub_ne_zero.2 hne
    have hpos : 0 < ‖ξ - t‖ := norm_pos_iff.2 hne0
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖ξ - t‖
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ‖ξ - t‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ ?_⟩)
    have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hle1 : ‖((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t)‖ ≤ stdBump1D.rIn := by
      rw [stdBump1D_rIn, norm_smul, norm_inv, zpow_natCast, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_one]
      have hN1' : (N₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hk
      linarith
    have hge2 : stdBump1D.rOut ≤ ‖((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t)‖ := by
      rw [stdBump1D_rOut, zpow_neg, inv_inv, zpow_natCast, norm_smul,
        Real.norm_of_nonneg (by positivity), ← div_le_iff₀ hpos]
      have hN2' : (N₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
      linarith
    have h1' : stdBump1D (((2 : ℝ) ^ (k : ℤ))⁻¹ • (ξ - t)) = 1 :=
      stdBump1D.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hle1)
    have h2' : stdBump1D (((2 : ℝ) ^ (-(k : ℤ)))⁻¹ • (ξ - t)) = 0 :=
      stdBump1D.zero_of_le_dist (by rwa [dist_zero_right])
    simp only [h1', h2', sub_zero, Complex.ofReal_one, one_mul]

/-! ### Coordinate Multipliers and $d$-Dimensional Product Littlewood–Paley -/

private lemma memLp_coordHalfLine (d : ℕ) (k : Fin d) (t : ℝ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ halfLineIndicator t (ξ k)) ∞ volume := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ halfLineIndicator t (ξ k)) =
      (Set.Ioi t).indicator (fun _ ↦ (1 : ℂ)) ∘ EuclideanSpace.proj k := by
    ext ξ; simp [halfLineIndicator_apply, Set.indicator_apply]
  refine memLp_top_of_bound (by
    rw [heq]
    exact ((measurable_const.indicator measurableSet_Ioi).comp
      (EuclideanSpace.proj k).continuous.measurable).aestronglyMeasurable) 1
    (Eventually.of_forall fun ξ ↦ by rw [halfLineIndicator_apply]; split_ifs <;> simp)

/-- The half-line indicator $\mathbf{1}_{\{\xi_k > t\}}$ on $\mathbb{R}^d$ as an $L^\infty$
symbol. -/
def coordHalfLineLp (d : ℕ) (k : Fin d) (t : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_coordHalfLine d k t).toLp fun ξ ↦ halfLineIndicator t (ξ k)

lemma coeFn_coordHalfLineLp (d : ℕ) (k : Fin d) (t : ℝ) :
    (coordHalfLineLp d k t : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ halfLineIndicator t (ξ k) :=
  (memLp_coordHalfLine d k t).coeFn_toLp

private lemma memLp_coordHomLP (d : ℕ) (k : Fin d) (j : ℤ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ homLPSymbol1D j (ξ k)) ∞ volume :=
  memLp_top_of_bound
    (((homLPSymbol1D j).continuous.comp (EuclideanSpace.proj k).continuous).aestronglyMeasurable)
    1 (Eventually.of_forall fun ξ ↦ by
      change ‖homLPSymbol1D j (ξ k)‖ ≤ 1
      rw [homLPSymbol1D_apply, Complex.norm_real, Real.norm_eq_abs,
        ContDiffBump.littlewoodPaley_apply]
      have h₁ := stdBump1D.nonneg (x := ((2 : ℝ) ^ j)⁻¹ • ξ k)
      have h₂ := stdBump1D.le_one (x := ((2 : ℝ) ^ j)⁻¹ • ξ k)
      have h₃ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ k)
      have h₄ := stdBump1D.le_one (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ k)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)

/-- The 1D homogeneous Littlewood–Paley cutoff $\psi_j(\xi_k)$ lifted to coordinate $k$ of
$\mathbb{R}^d$ as an $L^\infty$ symbol. -/
def coordHomLPLp (d : ℕ) (k : Fin d) (j : ℤ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_coordHomLP d k j).toLp fun ξ ↦ homLPSymbol1D j (ξ k)

lemma coeFn_coordHomLPLp (d : ℕ) (k : Fin d) (j : ℤ) :
    (coordHomLPLp d k j : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (stdBump1D.littlewoodPaley j (ξ k) : ℂ) :=
  (memLp_coordHomLP d k j).coeFn_toLp.mono fun ξ h ↦ h.trans (homLPSymbol1D_apply j (ξ k))

private lemma memLp_prodHomLP (d : ℕ) (j : Fin d → ℤ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, homLPSymbol1D (j k) (ξ k)) ∞ volume :=
  memLp_top_of_bound
    (Continuous.aestronglyMeasurable (by
      have hc : ∀ k : Fin d, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          homLPSymbol1D (j k) (ξ k)) := fun k ↦
        (homLPSymbol1D (j k)).continuous.comp (EuclideanSpace.proj k).continuous
      fun_prop))
    1 (Eventually.of_forall fun ξ ↦ by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
      rw [homLPSymbol1D_apply, Complex.norm_real, Real.norm_eq_abs,
        ContDiffBump.littlewoodPaley_apply]
      have h₁ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (j k))⁻¹ • ξ k)
      have h₂ := stdBump1D.le_one (x := ((2 : ℝ) ^ (j k))⁻¹ • ξ k)
      have h₃ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (j k - 1))⁻¹ • ξ k)
      have h₄ := stdBump1D.le_one (x := ((2 : ℝ) ^ (j k - 1))⁻¹ • ξ k)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)

/-- The $d$-dimensional product homogeneous Littlewood–Paley symbol
$\prod_{k=0}^{d-1} \psi_{j_k}(\xi_k)$ as an $L^\infty$ symbol on $\mathbb{R}^d$. -/
def prodHomLPLp (d : ℕ) (j : Fin d → ℤ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_prodHomLP d j).toLp fun ξ ↦ ∏ k : Fin d, homLPSymbol1D (j k) (ξ k)

lemma coeFn_prodHomLPLp (d : ℕ) (j : Fin d → ℤ) :
    (prodHomLPLp d j : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∏ k : Fin d, (stdBump1D.littlewoodPaley (j k) (ξ k) : ℂ) :=
  (memLp_prodHomLP d j).coeFn_toLp.mono fun ξ h ↦
    h.trans (Finset.prod_congr rfl fun k _ ↦ homLPSymbol1D_apply (j k) (ξ k))

private lemma coordHalfLineLp_zero_eq_lift {n : ℕ} (t : ℝ) :
    coordHalfLineLp (n + 1) 0 t = liftCoord0Lp n (halfLineLp t) := by
  apply Lp.ext
  filter_upwards [coeFn_coordHalfLineLp (n + 1) 0 t, coeFn_liftCoord0Lp n (halfLineLp t),
    (qmp_coord0 n).ae_eq_comp (coeFn_halfLineLp t)] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3]

private lemma coordHomLPLp_zero_eq_lift {n : ℕ} (j : ℤ) :
    coordHomLPLp (n + 1) 0 j = liftCoord0Lp n ((homLPSymbol1D j).toLp ∞ volume) := by
  apply Lp.ext
  filter_upwards [coeFn_coordHomLPLp (n + 1) 0 j,
    coeFn_liftCoord0Lp n ((homLPSymbol1D j).toLp ∞ volume),
    (qmp_coord0 n).ae_eq_comp ((homLPSymbol1D j).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume)]
    with ξ h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, homLPSymbol1D_apply]

private lemma coordHalfLineLp_eq_swap {n : ℕ} (k : Fin (n + 1)) (t : ℝ) :
    coordHalfLineLp (n + 1) k t =
      Lp.compMeasurePreserving (coordSwapEquiv k) (coordSwapEquiv k).measurePreserving
        (coordHalfLineLp (n + 1) 0 t) := by
  apply Lp.ext
  filter_upwards [coeFn_coordHalfLineLp (n + 1) k t,
    Lp.coeFn_compMeasurePreserving (coordHalfLineLp (n + 1) 0 t)
      (coordSwapEquiv k).measurePreserving,
    (coordSwapEquiv k).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_coordHalfLineLp (n + 1) 0 t)] with ξ h1 h2 h3
  rw [h1, h2, h3]
  simp [Function.comp_apply]

private lemma coordHomLPLp_eq_swap {n : ℕ} (k : Fin (n + 1)) (j : ℤ) :
    coordHomLPLp (n + 1) k j =
      Lp.compMeasurePreserving (coordSwapEquiv k) (coordSwapEquiv k).measurePreserving
        (coordHomLPLp (n + 1) 0 j) := by
  apply Lp.ext
  filter_upwards [coeFn_coordHomLPLp (n + 1) k j,
    Lp.coeFn_compMeasurePreserving (coordHomLPLp (n + 1) 0 j)
      (coordSwapEquiv k).measurePreserving,
    (coordSwapEquiv k).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_coordHomLPLp (n + 1) 0 j)] with ξ h1 h2 h3
  rw [h1, h2, h3]
  simp [Function.comp_apply]

/-- **Vector-valued coordinate half-line projection inequality on $\mathbb{R}^d$**: for every
$d$, coordinate $k \in \mathrm{Fin}\,d$, $1 < p < \infty$, and complex Hilbert space $F$, there is
a constant $C$ independent of the finite set $s$, thresholds $t_i \in \mathbb{R}$, and
$f_i \in L^2(\mathbb{R}^d; F)$ such that
$\|(\sum_{i \in s} \|T_{\mathbf{1}_{\{\xi_k > t_i\}}} f_i\|^2)^{1/2}\|_p \le
C \|(\sum_{i \in s} \|f_i\|^2)^{1/2}\|_p$. -/
theorem exists_eLpNorm_coordHalfLine_family_le (d : ℕ) (k : Fin d)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} (s : Finset ι) (t : ι → ℝ)
      (f : ι → Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM F (coordHalfLineLp d k (t i)) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤
        C * eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ n =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_halfLine_family_le (F := F) hp hp_top
    refine ⟨C, fun {ι} s t f ↦ ?_⟩
    set e := EuclideanSpace.consEquivL ℝ n
    set A := coordSwapEquiv k
    have hmp_swap : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ e (p.2, p.1))
        (volume.prod volume) volume :=
      (EuclideanSpace.measurePreserving_consEquivL n).comp Measure.measurePreserving_swap
    -- First prove for coordinate `0`, then conjugate by `A`.
    let g : ι → Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
      fun i ↦ Lp.compMeasurePreserving A A.measurePreserving (f i)
    have hconj : ∀ i : ι,
        Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) k (t i)) (f i) =
          Lp.compMeasurePreserving A A.measurePreserving
            (Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i)) := fun i ↦ by
      rw [compMeasurePreserving_fourierMultiplierCLM, ← coordHalfLineLp_eq_swap]
      congr 1
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (g i) A.measurePreserving,
        A.measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving (f i) A.measurePreserving)] with x h1 h2
      rw [h1, h2]
      simp [Function.comp_apply, A]
    have hLHS_swap : eLpNorm (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) k (t i)) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume =
        eLpNorm (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume := by
      have hae : (fun x ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) k (t i)) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          =ᵐ[volume] fun x ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i) (A x)‖ₑ ^ 2) ^
              (2⁻¹ : ℝ) := by
        have hcomp := (ae_ball_iff s.countable_toSet).2 fun i _ ↦
          Lp.coeFn_compMeasurePreserving
            (Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i)) A.measurePreserving
        filter_upwards [hcomp] with x hx
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hconj i, hx i hi, Function.comp_apply]
      rw [eLpNorm_congr_ae hae]
      have hm : AEStronglyMeasurable (fun x ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          volume :=
        ((Finset.aemeasurable_fun_sum s fun i _ ↦
          (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
      exact eLpNorm_comp_measurePreserving hm A.measurePreserving
    have hRHS_swap : eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
        eLpNorm (fun x ↦ (∑ i ∈ s, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
      have hae : (fun x ↦ (∑ i ∈ s, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
          fun x ↦ (∑ i ∈ s, ‖f i (A x)‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
        have hcomp := (ae_ball_iff s.countable_toSet).2 fun i _ ↦
          Lp.coeFn_compMeasurePreserving (f i) A.measurePreserving
        filter_upwards [hcomp] with x hx
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hx i hi, Function.comp_apply]
      rw [eLpNorm_congr_ae hae]
      have hm : AEStronglyMeasurable (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
        ((Finset.aemeasurable_fun_sum s fun i _ ↦
          (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
      exact (eLpNorm_comp_measurePreserving hm A.measurePreserving).symm
    rw [hLHS_swap, hRHS_swap]
    -- Apply slicewise representation for each `i ∈ s` and Fubini.
    have hslice_all : ∀ᵐ x' : EuclideanSpace ℝ (Fin n), ∀ i ∈ s,
        ∃ hg' : MemLp (fun r : ℝ ↦ g i (e (r, x'))) 2 volume,
          (fun r : ℝ ↦ Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i)
            (e (r, x'))) =ᵐ[volume] Lp.fourierMultiplierCLM F (halfLineLp (t i)) (hg'.toLp _) := by
      refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
      obtain ⟨σ, hσ_bd, hσ_lim⟩ := exists_schwartz_approx_halfLineLp (t i)
      rw [coordHalfLineLp_zero_eq_lift]
      exact ae_slice_fourierMultiplierCLM_liftCoord0_of_tendsto (halfLineLp (t i)) σ hσ_bd hσ_lim
        (g i)
    have hmeasL : AEStronglyMeasurable (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        volume :=
      ((Finset.aemeasurable_fun_sum s fun i _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
    have hmeasR : AEStronglyMeasurable (fun x ↦ (∑ i ∈ s, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
      ((Finset.aemeasurable_fun_sum s fun i _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
    rw [← eLpNorm_comp_measurePreserving hmeasL hmp_swap,
      ← eLpNorm_comp_measurePreserving hmeasR hmp_swap,
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hmeasL.comp_measurePreserving hmp_swap),
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hmeasR.comp_measurePreserving hmp_swap)]
    have hle_ae : (fun x' : EuclideanSpace ℝ (Fin n) ↦ eLpNorm (fun r : ℝ ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i)
            (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) ≤ᵐ[volume]
        fun x' : EuclideanSpace ℝ (Fin n) ↦ (C : ℝ≥0∞) * eLpNorm (fun r : ℝ ↦
          (∑ i ∈ s, ‖g i (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
      filter_upwards [hslice_all] with x' hx'
      classical
      let fslice : ι → Lp F 2 (volume : Measure ℝ) := fun i ↦
        if hi : i ∈ s then (hx' i hi).choose.toLp _ else 0
      have h1 : (fun r : ℝ ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i)
              (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
          fun r : ℝ ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM F (halfLineLp (t i)) (fslice i) r‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
        have hall := (ae_ball_iff s.countable_toSet).2 fun i hi ↦ (hx' i hi).choose_spec
        filter_upwards [hall] with r hr
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [fslice, hi, ↓reduceDIte]
        rw [hr i hi]
      have h2 : (fun r : ℝ ↦ (∑ i ∈ s, ‖g i (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
          fun r : ℝ ↦ (∑ i ∈ s, ‖fslice i r‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
        have hall := (ae_ball_iff s.countable_toSet).2 fun i hi ↦ (hx' i hi).choose.coeFn_toLp
        filter_upwards [hall] with r hr
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [fslice, hi, ↓reduceDIte]
        rw [hr i hi]
      rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]
      exact hC s t fslice
    calc eLpNorm (fun x' ↦ eLpNorm (fun r ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM F (coordHalfLineLp (n + 1) 0 (t i)) (g i)
              (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) p volume
        ≤ eLpNorm (fun x' ↦ (C : ℝ≥0∞) * eLpNorm (fun r ↦
            (∑ i ∈ s, ‖g i (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) p volume :=
          eLpNorm_mono_eNorm_ae (hmeasL.comp_measurePreserving hmp_swap).eLpNorm_prod_right
            (hle_ae.mono fun x' hx' ↦ by simpa [eNorm_eq_self] using hx')
      _ = C * eLpNorm (fun x' ↦ eLpNorm (fun r ↦
            (∑ i ∈ s, ‖g i (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) p volume :=
          eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)

/-- Single coordinate half-line projection $L^p$ bound on $\mathbb{R}^d$. -/
theorem exists_eLpNorm_coordHalfLine_le (d : ℕ) (k : Fin d)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (t : ℝ) (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (Lp.fourierMultiplierCLM F (coordHalfLineLp d k t) f) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_coordHalfLine_family_le (F := F) d k hp hp_top
  refine ⟨C, fun t f ↦ ?_⟩
  have h := hC ({()} : Finset Unit) (fun _ ↦ t) (fun _ ↦ f)
  have hsq : ∀ (a : ℝ≥0∞), (a ^ 2) ^ (2⁻¹ : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [Finset.sum_singleton, hsq, eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)] using h

private lemma exists_eLpNorm_coordHomLP_both (d : ℕ) (k : Fin d)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C₁ C₂ : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp d k j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C₁ * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ C₂ * eLpNorm (fun x ↦ (∑' j : ℤ,
        ‖Lp.fourierMultiplierCLM F (coordHomLPLp d k j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ n =>
    obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_homLP1D_le (F := F) hp hp_top
    obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_le_homLP1D (F := F) hp hp_top
    refine ⟨C₁, C₂, fun f ↦ ?_⟩
    set e := EuclideanSpace.consEquivL ℝ n
    set A := coordSwapEquiv k
    have hmp_swap : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ e (p.2, p.1))
        (volume.prod volume) volume :=
      (EuclideanSpace.measurePreserving_consEquivL n).comp Measure.measurePreserving_swap
    set g : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Lp.compMeasurePreserving A A.measurePreserving f
    have hconj : ∀ j : ℤ,
        Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) k j) f =
          Lp.compMeasurePreserving A A.measurePreserving
            (Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g) := fun j ↦ by
      rw [compMeasurePreserving_fourierMultiplierCLM, ← coordHomLPLp_eq_swap]
      congr 1
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving g A.measurePreserving,
        A.measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f A.measurePreserving)] with x h1 h2
      rw [h1, h2]; simp [Function.comp_apply, A]
    have hmeasS : AEStronglyMeasurable (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
      ((AEMeasurable.tsum fun j ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
    have hS_swap : eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) k j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
        eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume := by
      have hae : (fun x ↦ (∑' j : ℤ,
            ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) k j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
          fun x ↦ (∑' j : ℤ,
            ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (A x)‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
        filter_upwards [ae_all_iff.2 fun j : ℤ ↦ Lp.coeFn_compMeasurePreserving
            (Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g) A.measurePreserving] with x hx
        congr 1
        refine tsum_congr fun j ↦ ?_
        rw [hconj j, hx j, Function.comp_apply]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_comp_measurePreserving hmeasS A.measurePreserving
    have hf_swap : eLpNorm f p volume = eLpNorm g p volume := by
      rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f A.measurePreserving)]
      exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) A.measurePreserving).symm
    have hslice_all : ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
        ∃ hg' : MemLp (fun r : ℝ ↦ g (e (r, x'))) 2 volume, ∀ j : ℤ,
          (fun r : ℝ ↦ Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x')))
            =ᵐ[volume] Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume)
              (hg'.toLp _) := by
      have hall : ∀ᵐ x' : EuclideanSpace ℝ (Fin n), ∀ j : ℤ,
          ∃ hg' : MemLp (fun r : ℝ ↦ g (e (r, x'))) 2 volume,
            (fun r : ℝ ↦ Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x')))
              =ᵐ[volume] Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume)
                (hg'.toLp _) := by
        refine ae_all_iff.2 fun j : ℤ ↦ ?_
        rw [coordHomLPLp_zero_eq_lift]
        exact ae_slice_fourierMultiplierCLM_liftCoord0_schwartz (homLPSymbol1D j) g
      filter_upwards [ae_slice_memLp_two g, hall] with x' hg' hx'
      refine ⟨hg', fun j ↦ ?_⟩
      have hsame : (hx' j).choose.toLp _ = hg'.toLp _ :=
        Lp.ext ((hx' j).choose.coeFn_toLp.trans hg'.coeFn_toLp.symm)
      simpa only [hsame] using (hx' j).choose_spec
    have hS_iter : eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) k j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
        eLpNorm (fun x' ↦ eLpNorm (fun r ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume) p volume := by
      rw [hS_swap, ← eLpNorm_comp_measurePreserving hmeasS hmp_swap,
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hmeasS.comp_measurePreserving hmp_swap)]
      rfl
    have hf_iter : eLpNorm f p volume =
        eLpNorm (fun x' ↦ eLpNorm (fun r ↦ g (e (r, x'))) p volume) p volume := by
      rw [hf_swap, ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp_swap,
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
          ((Lp.aestronglyMeasurable g).comp_measurePreserving hmp_swap)]
      rfl
    have hboth_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin n),
        eLpNorm (fun r ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume ≤ (C₁ : ℝ≥0∞) * eLpNorm (fun r ↦ g (e (r, x'))) p volume ∧
        eLpNorm (fun r ↦ g (e (r, x'))) p volume ≤ (C₂ : ℝ≥0∞) * eLpNorm (fun r ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume := by
      filter_upwards [hslice_all] with x' ⟨hg', hxj⟩
      have h1 : (fun r : ℝ ↦ (∑' j : ℤ,
            ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          =ᵐ[volume] fun r : ℝ ↦ (∑' j : ℤ,
            ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) (hg'.toLp _) r‖ₑ ^ 2) ^
              (2⁻¹ : ℝ) := by
        filter_upwards [ae_all_iff.2 hxj] with r hr
        congr 1
        refine tsum_congr fun j ↦ ?_
        rw [hr j]
      rw [eLpNorm_congr_ae h1, ← eLpNorm_congr_ae hg'.coeFn_toLp]
      exact ⟨hC₁ (hg'.toLp _), hC₂ (hg'.toLp _)⟩
    rw [hS_iter, hf_iter]
    refine ⟨?_, ?_⟩
    · refine (eLpNorm_mono_eNorm_ae
        (g := fun x' ↦ (C₁ : ℝ≥0∞) * eLpNorm (fun r ↦ g (e (r, x'))) p volume)
        (hmeasS.comp_measurePreserving hmp_swap).eLpNorm_prod_right
        (hboth_ae.mono fun x' hx' ↦ by simpa [eNorm_eq_self] using hx'.1)).trans ?_
      rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]
    · refine (eLpNorm_mono_eNorm_ae
        (g := fun x' ↦ (C₂ : ℝ≥0∞) * eLpNorm (fun r ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F (coordHomLPLp (n + 1) 0 j) g (e (r, x'))‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume)
        ((Lp.aestronglyMeasurable g).comp_measurePreserving hmp_swap).eLpNorm_prod_right
        (hboth_ae.mono fun x' hx' ↦ by simpa [eNorm_eq_self] using hx'.2)).trans ?_
      rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]

private lemma memLp_partialProdHomLP (d m : ℕ) (hm : m ≤ d) (j : Fin m → ℤ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin m, homLPSymbol1D (j i) (ξ (Fin.castLE hm i))) ∞ volume :=
  memLp_top_of_bound
    (Continuous.aestronglyMeasurable (by
      have hc : ∀ i : Fin m, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          homLPSymbol1D (j i) (ξ (Fin.castLE hm i))) := fun i ↦
        (homLPSymbol1D (j i)).continuous.comp
          (EuclideanSpace.proj (Fin.castLE hm i)).continuous
      fun_prop))
    1 (Eventually.of_forall fun ξ ↦ by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      rw [homLPSymbol1D_apply, Complex.norm_real, Real.norm_eq_abs,
        ContDiffBump.littlewoodPaley_apply]
      have h₁ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (j i))⁻¹ • ξ (Fin.castLE hm i))
      have h₂ := stdBump1D.le_one (x := ((2 : ℝ) ^ (j i))⁻¹ • ξ (Fin.castLE hm i))
      have h₃ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (j i - 1))⁻¹ • ξ (Fin.castLE hm i))
      have h₄ := stdBump1D.le_one (x := ((2 : ℝ) ^ (j i - 1))⁻¹ • ξ (Fin.castLE hm i))
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)

private def partialProdHomLPLp (d m : ℕ) (hm : m ≤ d) (j : Fin m → ℤ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_partialProdHomLP d m hm j).toLp
    fun ξ ↦ ∏ i : Fin m, homLPSymbol1D (j i) (ξ (Fin.castLE hm i))

private lemma coeFn_partialProdHomLPLp (d m : ℕ) (hm : m ≤ d) (j : Fin m → ℤ) :
    (partialProdHomLPLp d m hm j : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∏ i : Fin m, homLPSymbol1D (j i) (ξ (Fin.castLE hm i)) :=
  (memLp_partialProdHomLP d m hm j).coeFn_toLp

private lemma partialProdHomLPLp_succ (d m : ℕ) (hm : m + 1 ≤ d) (j : Fin m → ℤ) (r : ℤ) :
    (coordHomLPLp d ⟨m, hm⟩ r • partialProdHomLPLp d m (Nat.le_of_succ_le hm) j :
      Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      partialProdHomLPLp d (m + 1) hm (Fin.snoc j r) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (coordHomLPLp d ⟨m, hm⟩ r)
      (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j),
    coeFn_coordHomLPLp d ⟨m, hm⟩ r,
    coeFn_partialProdHomLPLp d m (Nat.le_of_succ_le hm) j,
    coeFn_partialProdHomLPLp d (m + 1) hm (Fin.snoc j r)] with ξ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4, Fin.prod_univ_castSucc, mul_comm, smul_eq_mul]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castLE_castSucc, homLPSymbol1D_apply]
  rfl

private lemma partialProdHomLPLp_self (d : ℕ) (j : Fin d → ℤ) :
    partialProdHomLPLp d d le_rfl j = prodHomLPLp d j := by
  apply Lp.ext
  filter_upwards [coeFn_partialProdHomLPLp d d le_rfl j, coeFn_prodHomLPLp d j] with ξ h1 h2
  rw [h1, h2]
  simp [homLPSymbol1D_apply]

private def boxFinset (m N : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) N

private lemma boxFinset_mono (m : ℕ) : Monotone (boxFinset m) := fun a b hab f hf ↦ by
  simp only [boxFinset, Fintype.mem_piFinset, Finset.mem_Icc] at hf ⊢
  intro i
  have := hf i
  omega

private lemma exists_subset_boxFinset (m : ℕ) (s : Finset (Fin m → ℤ)) :
    ∃ N : ℕ, s ⊆ boxFinset m N := by
  refine ⟨s.sup (fun j ↦ Finset.univ.sup fun i : Fin m ↦ (j i).natAbs), fun j hj ↦ ?_⟩
  rw [boxFinset, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : (j i).natAbs ≤ Finset.univ.sup (fun i' : Fin m ↦ (j i').natAbs) :=
    Finset.le_sup (f := fun i' : Fin m ↦ (j i').natAbs) (Finset.mem_univ i)
  have h2 : Finset.univ.sup (fun i' : Fin m ↦ (j i').natAbs) ≤
      s.sup (fun j' ↦ Finset.univ.sup fun i' : Fin m ↦ (j' i').natAbs) :=
    Finset.le_sup (f := fun j' ↦ Finset.univ.sup fun i' : Fin m ↦ (j' i').natAbs) hj
  omega

private def snocEquiv (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun j' := (Fin.init j', j' (Fin.last m))
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp [Fin.init]
  right_inv j' := by
    ext i
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.init]

private lemma partialProdHomLP_zero_eq (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' j : Fin 0 → ℤ,
      ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d 0 (Nat.zero_le d) j) f x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ) = ‖f x‖ₑ := by
  have hT1 : ∀ j : Fin 0 → ℤ,
      Lp.fourierMultiplierCLM F (partialProdHomLPLp d 0 (Nat.zero_le d) j) f = f := fun j ↦ by
    have hae : (partialProdHomLPLp d 0 (Nat.zero_le d) j :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
      filter_upwards [coeFn_partialProdHomLPLp d 0 (Nat.zero_le d) j] with ξ h1
      simpa using h1
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hae]; simp
  simp_rw [hT1]
  rw [tsum_fintype, Fintype.sum_unique, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma coeFn_sum_singleCompLpL {E F ι : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [DecidableEq ι]
    (s : Finset ι) (u : ι → Lp F 2 μ) :
    (fun x ↦ ‖(∑ i ∈ s,
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ F) 2 i).compLpL 2 μ (u i)) x‖ₑ) =ᵐ[μ]
      fun x ↦ (∑ i ∈ s, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  filter_upwards [Lp.coeFn_fun_finsetSum s fun i ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ F) 2 i).compLpL 2 μ (u i),
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ F) 2 i).coeFn_compLpL (u i)] with x h1 h2
  rw [h1]
  have hsum : ∑ i ∈ s,
      ((lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ F) 2 i).compLpL 2 μ (u i)) x =
      ∑ i ∈ s, lp.single 2 i (u i x) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [h2 i hi, lp.singleContinuousLinearMap_apply]
  rw [hsum, lp.enorm_sum_single]

private lemma exists_eLpNorm_partialProdHomLP_both (d m : ℕ) (hm : m ≤ d)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C₁ C₂ : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (fun x ↦ (∑' j : Fin m → ℤ,
          ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m hm j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C₁ * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ C₂ * eLpNorm (fun x ↦ (∑' j : Fin m → ℤ,
        ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m hm j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume := by
  induction m with
  | zero =>
    refine ⟨1, 1, fun f ↦ ?_⟩
    simp_rw [partialProdHomLP_zero_eq, eLpNorm_eNorm _ (Lp.aestronglyMeasurable _),
      ENNReal.coe_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨Cm₁, Cm₂, hCm⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨C₁, C₂, hC⟩ := exists_eLpNorm_coordHomLP_both (F := lp (fun _ : Fin m → ℤ ↦ F) 2)
      d ⟨m, hm⟩ hp hp_top
    refine ⟨C₁ * Cm₁, Cm₂ * C₂, fun f ↦ ?_⟩
    let gBox : ℕ → Lp (lp (fun _ : Fin m → ℤ ↦ F) 2) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun N ↦
      ∑ j ∈ boxFinset m N,
        (lp.singleContinuousLinearMap ℂ (fun _ : Fin m → ℤ ↦ F) 2 j).compLpL 2 volume
          (Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f)
    have hTgBox : ∀ (N : ℕ) (r : ℤ),
        Lp.fourierMultiplierCLM (lp (fun _ : Fin m → ℤ ↦ F) 2) (coordHomLPLp d ⟨m, hm⟩ r)
          (gBox N) =
        ∑ j ∈ boxFinset m N,
          (lp.singleContinuousLinearMap ℂ (fun _ : Fin m → ℤ ↦ F) 2 j).compLpL 2 volume
            (Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm (Fin.snoc j r)) f) :=
      fun N r ↦ by
        simp only [gBox, map_sum, ← compLpL_kyedMultiplierCLM_fn,
          Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, partialProdHomLPLp_succ]
    have hbox_g : ∀ N : ℕ, (fun x ↦ ‖gBox N x‖ₑ) =ᵐ[volume] fun x ↦
        (∑ j ∈ boxFinset m N,
          ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f x‖ₑ ^
            2) ^ (2⁻¹ : ℝ) := fun N ↦
      coeFn_sum_singleCompLpL (boxFinset m N) _
    have hbox_Tg : ∀ N : ℕ, (fun x ↦ (∑' r : ℤ,
          ‖Lp.fourierMultiplierCLM (lp (fun _ : Fin m → ℤ ↦ F) 2)
            (coordHomLPLp d ⟨m, hm⟩ r) (gBox N) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
        fun x ↦ (∑' r : ℤ, ∑ j ∈ boxFinset m N,
          ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm (Fin.snoc j r)) f x‖ₑ ^
            2) ^ (2⁻¹ : ℝ) := fun N ↦ by
      have hall := ae_all_iff.2 fun r : ℤ ↦
        coeFn_sum_singleCompLpL (boxFinset m N) fun j ↦
          Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm (Fin.snoc j r)) f
      filter_upwards [hall] with x hx
      congr 1
      refine tsum_congr fun r ↦ ?_
      rw [hTgBox N r, hx r, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have htsum_box : ∀ (a : (Fin m → ℤ) → ℝ≥0∞),
        (∑' j : Fin m → ℤ, a j) = ⨆ N : ℕ, ∑ j ∈ boxFinset m N, a j := fun a ↦ by
      rw [tsum_eq_iSup_sum]
      refine le_antisymm (iSup_le fun s ↦ ?_)
        (iSup_le fun N ↦ le_iSup (fun s : Finset (Fin m → ℤ) ↦ ∑ j ∈ s, a j) (boxFinset m N))
      obtain ⟨N, hN⟩ := exists_subset_boxFinset m s
      exact (Finset.sum_le_sum_of_subset hN).trans
        (le_iSup (fun n : ℕ ↦ ∑ j ∈ boxFinset m n, a j) N)
    let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N x ↦
      (∑' r : ℤ, ∑ j ∈ boxFinset m N,
        ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm (Fin.snoc j r)) f x‖ₑ ^
          2) ^ (2⁻¹ : ℝ)
    let H : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N x ↦
      (∑ j ∈ boxFinset m N,
        ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f x‖ₑ ^
          2) ^ (2⁻¹ : ℝ)
    have hmeasG : ∀ N, AEMeasurable (G N) volume := fun N ↦
      (AEMeasurable.tsum fun r ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    have hmeasH : ∀ N, AEMeasurable (H N) volume := fun N ↦
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    refine ⟨?_, ?_⟩
    · have hmonoG : ∀ x, Monotone fun N ↦ G N x := fun x a b hab ↦
        ENNReal.rpow_le_rpow (tsum_le_tsum fun r ↦
          Finset.sum_le_sum_of_subset (boxFinset_mono m hab)) (by norm_num)
      have hsupG : ∀ x, (∑' j' : Fin (m + 1) → ℤ,
            ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm j') f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
          ⨆ N, G N x := fun x ↦ by
        rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]
        congr 1
        rw [← (snocEquiv m).tsum_eq, tsum_prod', tsum_comm]
        simp_rw [snocEquiv, Equiv.coe_fn_mk, htsum_box]
        simp_rw [← lintegral_count]
        exact lintegral_iSup
          (f := fun N r ↦ ∑ j ∈ boxFinset m N,
            ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm (Fin.snoc j r)) f x‖ₑ ^ 2)
          (fun _ ↦ measurable_of_countable _)
          (fun a b hab r ↦ Finset.sum_le_sum_of_subset (boxFinset_mono m hab))
      simp_rw [hsupG]
      rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeasG (.of_forall hmonoG)]
      refine iSup_le fun N ↦ ?_
      calc eLpNorm (G N) p volume
          = eLpNorm (fun x ↦ (∑' r : ℤ,
              ‖Lp.fourierMultiplierCLM (lp (fun _ : Fin m → ℤ ↦ F) 2)
                (coordHomLPLp d ⟨m, hm⟩ r) (gBox N) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
            eLpNorm_congr_ae (hbox_Tg N).symm
        _ ≤ C₁ * eLpNorm (gBox N) p volume := (hC (gBox N)).1
        _ = C₁ * eLpNorm (H N) p volume := by
            rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (gBox N)), eLpNorm_congr_ae (hbox_g N)]
        _ ≤ C₁ * eLpNorm (fun x ↦ (∑' j : Fin m → ℤ,
              ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f x‖ₑ ^
                2) ^ (2⁻¹ : ℝ)) p volume := by
            gcongr
            refine eLpNorm_mono_eNorm (hmeasH N).aestronglyMeasurable fun x ↦ ?_
            simpa [eNorm_eq_self] using ENNReal.rpow_le_rpow (sum_le_tsum _) (by norm_num)
        _ ≤ C₁ * (Cm₁ * eLpNorm f p volume) := by gcongr; exact (hCm f).1
        _ = ↑(C₁ * Cm₁) * eLpNorm f p volume := by push_cast; ring
    · have hmonoH : ∀ x, Monotone fun N ↦ H N x := fun x a b hab ↦
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (boxFinset_mono m hab)) (by norm_num)
      have hsupH : ∀ x, (∑' j : Fin m → ℤ,
            ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f x‖ₑ ^
              2) ^ (2⁻¹ : ℝ) = ⨆ N, H N x := fun x ↦ by
        rw [← ENNReal.iSup_rpow_of_pos (by norm_num), htsum_box]
      have hstep : eLpNorm (fun x ↦ (∑' j : Fin m → ℤ,
            ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f x‖ₑ ^
              2) ^ (2⁻¹ : ℝ)) p volume ≤
          C₂ * eLpNorm (fun x ↦ (∑' j' : Fin (m + 1) → ℤ,
            ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm j') f x‖ₑ ^ 2) ^
              (2⁻¹ : ℝ)) p volume := by
        simp_rw [hsupH]
        rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeasH (.of_forall hmonoH)]
        refine iSup_le fun N ↦ ?_
        calc eLpNorm (H N) p volume
            = eLpNorm (gBox N) p volume := by
              rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (gBox N)), eLpNorm_congr_ae (hbox_g N)]
          _ ≤ C₂ * eLpNorm (fun x ↦ (∑' r : ℤ,
                ‖Lp.fourierMultiplierCLM (lp (fun _ : Fin m → ℤ ↦ F) 2)
                  (coordHomLPLp d ⟨m, hm⟩ r) (gBox N) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
              (hC (gBox N)).2
          _ = C₂ * eLpNorm (G N) p volume := by rw [eLpNorm_congr_ae (hbox_Tg N)]
          _ ≤ C₂ * eLpNorm (fun x ↦ (∑' j' : Fin (m + 1) → ℤ,
                ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm j') f x‖ₑ ^ 2) ^
                  (2⁻¹ : ℝ)) p volume := by
              gcongr
              refine eLpNorm_mono_eNorm (hmeasG N).aestronglyMeasurable fun x ↦ ?_
              simp only [eNorm_eq_self]
              refine ENNReal.rpow_le_rpow ?_ (by norm_num)
              rw [← (snocEquiv m).tsum_eq, tsum_prod', tsum_comm]
              exact tsum_le_tsum fun r ↦ sum_le_tsum _
      calc eLpNorm f p volume
          ≤ Cm₂ * eLpNorm (fun x ↦ (∑' j : Fin m → ℤ,
              ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d m (Nat.le_of_succ_le hm) j) f x‖ₑ ^
                2) ^ (2⁻¹ : ℝ)) p volume := (hCm f).2
        _ ≤ Cm₂ * (C₂ * eLpNorm (fun x ↦ (∑' j' : Fin (m + 1) → ℤ,
              ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm j') f x‖ₑ ^ 2) ^
                (2⁻¹ : ℝ)) p volume) := by gcongr
        _ = ↑(Cm₂ * C₂) * eLpNorm (fun x ↦ (∑' j' : Fin (m + 1) → ℤ,
              ‖Lp.fourierMultiplierCLM F (partialProdHomLPLp d (m + 1) hm j') f x‖ₑ ^ 2) ^
                (2⁻¹ : ℝ)) p volume := by push_cast; ring

/-- **Forward $d$-dimensional product Littlewood–Paley inequality**: for every $d$,
$1 < p < \infty$, and complex Hilbert space $F$,
$\|(\sum_{\mathbf{j} \in \mathbb{Z}^d} \|\Delta_{\mathbf{j}} f\|^2)^{1/2}\|_p \le C \|f\|_p$. -/
theorem exists_eLpNorm_prodHomLP_le (d : ℕ)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (fun x ↦ (∑' j : Fin d → ℤ,
          ‖Lp.fourierMultiplierCLM F (prodHomLPLp d j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C₁, _, hC⟩ := exists_eLpNorm_partialProdHomLP_both (F := F) d d le_rfl hp hp_top
  refine ⟨C₁, fun f ↦ ?_⟩
  simpa only [partialProdHomLPLp_self] using (hC f).1

/-- **Reverse $d$-dimensional product Littlewood–Paley inequality**: for every $d$,
$1 < p < \infty$, and complex Hilbert space $F$,
$\|f\|_p \le C \|(\sum_{\mathbf{j} \in \mathbb{Z}^d} \|\Delta_{\mathbf{j}} f\|^2)^{1/2}\|_p$. -/
theorem exists_eLpNorm_le_prodHomLP (d : ℕ)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm f p volume ≤ C * eLpNorm (fun x ↦ (∑' j : Fin d → ℤ,
        ‖Lp.fourierMultiplierCLM F (prodHomLPLp d j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨_, C₂, hC⟩ := exists_eLpNorm_partialProdHomLP_both (F := F) d d le_rfl hp hp_top
  refine ⟨C₂, fun f ↦ ?_⟩
  simpa only [partialProdHomLPLp_self] using (hC f).2

end SliceLifting

end TauCeti.PDE
