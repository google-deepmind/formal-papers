module

public import PaperLib.Analysis.Sobolev.BesselKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodized Bessel Potential Kernels and Periodic Bessel–Sobolev Embeddings

Multidimensional theory of periodized Bessel potential kernels, inhomogeneous periodic Bessel
potential operators `J^s_per`, Young contractions, supercritical `L^∞` embeddings, and periodic
Bessel–Sobolev embeddings on `UnitAddTorus (Fin n) = (ℝ / ℤ)^n` with Haar probability `volume`.

## References

* Alexei A. Belyaev, Andrei A. Shkalikov, *Multipliers in the scale of periodic Bessel potential
  spaces with smoothness indices of different signs*, arXiv:2212.05681 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace UnitAddTorus

open Filter MeasureTheory Set Topology
open TauCeti (besselKernel heatKernel rieszPotential)
open TauCeti.UnitAddTorus (smoothFunctions mFourierSmooth)
open scoped Convolution ENNReal FourierTransform NNReal Real

/-! ### Euclidean frequency squared norm -/

section FrequencyNorm

/-- The Euclidean squared frequency norm `∑ i, (k i : ℝ) ^ 2` of an integer frequency vector
`k : Fin n → ℤ` (distinct from the Pi sup-norm squared `‖k‖ ^ 2`). -/
def besselFreqSq {n : ℕ} (k : Fin n → ℤ) : ℝ := ∑ i : Fin n, (k i : ℝ) ^ 2

/-- Definitional formula for `UnitAddTorus.besselFreqSq`. -/
theorem besselFreqSq_def {n : ℕ} (k : Fin n → ℤ) :
    besselFreqSq k = ∑ i : Fin n, (k i : ℝ) ^ 2 := by rfl

/-- Negating a frequency vector preserves its Euclidean squared norm. -/
@[simp, grind =]
theorem besselFreqSq_neg {n : ℕ} (k : Fin n → ℤ) : besselFreqSq (-k) = besselFreqSq k := by
  simp [besselFreqSq_def]

/-- The Euclidean squared frequency norm is nonnegative. -/
theorem besselFreqSq_nonneg {n : ℕ} (k : Fin n → ℤ) : 0 ≤ besselFreqSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The zero frequency has Euclidean squared norm `0`. -/
@[simp]
theorem besselFreqSq_zero (n : ℕ) : besselFreqSq (0 : Fin n → ℤ) = 0 := by simp [besselFreqSq_def]

/-- `besselFreqSq k` equals the squared `L²` norm of `k` in `EuclideanSpace ℝ (Fin n)`. -/
theorem besselFreqSq_eq_norm_sq {n : ℕ} (k : Fin n → ℤ) :
    besselFreqSq k =
      ‖(WithLp.toLp 2 fun i : Fin n ↦ (k i : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [besselFreqSq_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma besselFreqSq_le_mul_norm_sq {n : ℕ} (k : Fin n → ℤ) :
    besselFreqSq k ≤ (n : ℝ) * ‖k‖ ^ 2 := by
  rw [besselFreqSq_def]
  calc ∑ i : Fin n, (k i : ℝ) ^ 2 ≤ ∑ _i : Fin n, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have h : |(k i : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (n : ℝ) * ‖k‖ ^ 2 := by simp

end FrequencyNorm

/-! ### Euclidean Bessel kernel estimates -/

section EuclideanBesselEstimates

private lemma besselIntegrand_eq {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {u : ℝ} (hu : 0 < u) :
    u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x =
      π ^ ((n : ℝ) / 2) * u ^ ((α - n) / 2 - 1) * Real.exp (-u - π ^ 2 * ‖x‖ ^ 2 / u) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show 4 * π * (u / (2 * π) ^ 2) = u / π by field_simp; norm_num,
    show -‖x‖ ^ 2 / (4 * (u / (2 * π) ^ 2)) = -(π ^ 2 * ‖x‖ ^ 2 / u) by field_simp; ring,
    Real.div_rpow hu.le Real.pi_pos.le, neg_div, Real.rpow_neg hu.le, Real.rpow_neg Real.pi_pos.le,
    div_inv_eq_mul]
  have hu_mul : u ^ (α / 2 - 1) * (u ^ ((n : ℝ) / 2))⁻¹ = u ^ ((α - n) / 2 - 1) := by
    rw [← Real.rpow_neg hu.le, ← Real.rpow_add hu]; congr 1; ring
  calc u ^ (α / 2 - 1) * Real.exp (-u) *
        ((u ^ ((n : ℝ) / 2))⁻¹ * π ^ ((n : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / u)))
      = π ^ ((n : ℝ) / 2) * (u ^ (α / 2 - 1) * (u ^ ((n : ℝ) / 2))⁻¹) *
          (Real.exp (-u) * Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / u))) := by ring
    _ = _ := by rw [hu_mul, ← Real.exp_add]; congr 2

private lemma measurable_besselIntegrand_euc (n : ℕ) (α : ℝ) :
    Measurable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x) := by
  rw [show (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1 ^ (α / 2 - 1) * Real.exp (-p.1) *
        ((4 * π * (p.1 / (2 * π) ^ 2)) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 / (2 * π) ^ 2)))) from by
      ext ⟨u, x⟩; simp [TauCeti.heatKernel_apply]]
  fun_prop

private lemma measurable_besselKernel_euc (n : ℕ) (α : ℝ) :
    Measurable (besselKernel α : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [show (besselKernel α : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ (Real.Gamma (α / 2))⁻¹ *
      ∫ u in Ioi (0 : ℝ), Function.uncurry (fun (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
        u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x) (u, x) from
      funext fun x ↦ TauCeti.besselKernel_def α x]
  exact measurable_const.mul
    (measurable_besselIntegrand_euc n α).stronglyMeasurable.integral_prod_left.measurable

private lemma besselKernel_exp_majorant (n : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) volume ∧ 0 < ∫ u in Ioi (0 : ℝ), g u ∧
      ∀ x : EuclideanSpace ℝ (Fin n), r ≤ ‖x‖ → ∀ u ∈ Ioi (0 : ℝ),
        u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x ≤
          π ^ ((n : ℝ) / 2) * Real.exp (-‖x‖) * g u := by
  set c : ℝ := π ^ 2 * r ^ 2 / 2; have hc : 0 < c := by positivity
  set A : ℝ := ((n + 1).factorial : ℝ) / c ^ (n + 1); have hA : 0 < A := by positivity
  set g1 : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun _ ↦ A
  set g2 : ℝ → ℝ := fun u ↦ u ^ (α / 2 - 1) * Real.exp (-(u / 2))
  have hg1 : IntegrableOn g1 (Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))).integrableOn
  have hg2 : IntegrableOn g2 (Ioi 0) volume := by
    have hγi := (Real.GammaIntegral_convergent (half_pos hα)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
    have hind := ((integrable_indicator_iff measurableSet_Ioi).2 hγi).comp_mul_left'
      (R := (1 / 2 : ℝ)) (by norm_num)
    have hcomp : IntegrableOn (fun u : ℝ ↦ ((1 / 2 : ℝ) * u) ^ (α / 2 - 1) *
        Real.exp (-((1 / 2 : ℝ) * u))) (Ioi 0) volume := by
      refine (integrable_indicator_iff measurableSet_Ioi).1 (hind.congr (.of_forall fun u ↦ ?_))
      dsimp only
      by_cases hu : 0 < u
      · rw [indicator_of_mem (mem_Ioi.2 hu), indicator_of_mem (mem_Ioi.2 (by positivity))]
      · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu), indicator_of_notMem
          (show (1 / 2 : ℝ) * u ∉ Ioi (0 : ℝ) from by
            simp only [mem_Ioi, not_lt] at hu ⊢; linarith)]
    refine IntegrableOn.congr_fun (Integrable.const_mul hcomp ((2 : ℝ) ^ (α / 2 - 1)))
      (fun u hu ↦ ?_) measurableSet_Ioi
    have hu' : 0 < u := hu; dsimp only [g2]
    rw [Real.mul_rpow (by norm_num) hu'.le, ← mul_assoc, ← mul_assoc,
      ← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.one_rpow, one_mul]; congr 2; ring
  have hg_pos : 0 < ∫ u in Ioi (0 : ℝ), (g1 u + g2 u) := by
    have h1 : ∫ u in Ioi (0 : ℝ), g1 u = A := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have h2 : 0 ≤ ∫ u in Ioi (0 : ℝ), g2 u := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
      have hu' : 0 < u := hu; dsimp only [g2]; positivity
    rw [integral_add hg1 hg2, h1]; linarith
  refine ⟨fun u ↦ g1 u + g2 u, hg1.add hg2, hg_pos, fun x hx u hu ↦ ?_⟩
  have hu' : 0 < u := hu
  rw [besselIntegrand_eq α x hu']
  have hexp_split : -u - π ^ 2 * ‖x‖ ^ 2 / u ≤ -‖x‖ - u / 2 - c / u := by
    have hamgm : π * ‖x‖ ≤ u / 2 + π ^ 2 * ‖x‖ ^ 2 / (2 * u) := by
      have : 0 ≤ (u - π * ‖x‖) ^ 2 / (2 * u) := by positivity
      have : u / 2 + π ^ 2 * ‖x‖ ^ 2 / (2 * u) - π * ‖x‖ = (u - π * ‖x‖) ^ 2 / (2 * u) := by
        field_simp; ring
      linarith
    have hhalf : c / u ≤ π ^ 2 * ‖x‖ ^ 2 / (2 * u) := by
      have hnum : π ^ 2 * r ^ 2 ≤ π ^ 2 * ‖x‖ ^ 2 := by gcongr
      simpa [c, div_div, mul_comm (2 : ℝ) u] using
        div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * u)
    have hpi : ‖x‖ ≤ π * ‖x‖ := le_mul_of_one_le_left (norm_nonneg x) (by linarith [Real.two_le_pi])
    have : u + π ^ 2 * ‖x‖ ^ 2 / u =
        u / 2 + (u / 2 + π ^ 2 * ‖x‖ ^ 2 / (2 * u)) + π ^ 2 * ‖x‖ ^ 2 / (2 * u) := by ring
    linarith
  have hgu : u ^ ((α - n) / 2 - 1) * Real.exp (-(u / 2)) * Real.exp (-(c / u)) ≤ g1 u + g2 u := by
    by_cases hu1 : u ≤ 1
    · have hexp_inv : Real.exp (-(c / u)) ≤ A * u ^ (n + 1) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        refine le_trans ?_ (Real.pow_div_factorial_le_exp (c / u) (by positivity) (n + 1))
        simp only [A, div_pow]; field_simp; exact le_rfl
      have hpow_le : u ^ ((α - n) / 2 - 1) * u ^ (n + 1) ≤ 1 := by
        rw [← Real.rpow_natCast u (n + 1), ← Real.rpow_add hu']
        exact Real.rpow_le_one hu'.le hu1 (by push_cast; linarith)
      have hleA : u ^ ((α - n) / 2 - 1) * Real.exp (-(u / 2)) * Real.exp (-(c / u)) ≤ A := calc
        _ ≤ u ^ ((α - n) / 2 - 1) * 1 * (A * u ^ (n + 1)) := by
            gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
        _ = A * (u ^ ((α - n) / 2 - 1) * u ^ (n + 1)) := by ring
        _ ≤ A * 1 := by gcongr
        _ = A := mul_one A
      simpa [g1, indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu', hu1⟩)] using
        le_add_of_le_of_nonneg hleA (by dsimp only [g2]; positivity)
    · push Not at hu1
      have hpow : u ^ ((α - n) / 2 - 1) ≤ u ^ (α / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hexp1 : Real.exp (-(c / u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ ↦ hA.le) u) <| by
        dsimp only [g2]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hexp1
          (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
  calc π ^ ((n : ℝ) / 2) * u ^ ((α - n) / 2 - 1) * Real.exp (-u - π ^ 2 * ‖x‖ ^ 2 / u)
      ≤ π ^ ((n : ℝ) / 2) * u ^ ((α - n) / 2 - 1) * Real.exp (-‖x‖ - u / 2 - c / u) := by gcongr
    _ = π ^ ((n : ℝ) / 2) * Real.exp (-‖x‖) *
          (u ^ ((α - n) / 2 - 1) * Real.exp (-(u / 2)) * Real.exp (-(c / u))) := by
        rw [show -‖x‖ - u / 2 - c / u = -‖x‖ + (-(u / 2) + -(c / u)) by ring,
          Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

private lemma integrableOn_besselIntegrand {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x)
      (Ioi 0) volume := by
  obtain ⟨g, hg_int, _, hdom⟩ := besselKernel_exp_majorant n hα (norm_pos_iff.mpr hx)
  refine (hg_int.const_mul (π ^ ((n : ℝ) / 2) * Real.exp (-‖x‖))).mono'
    ((measurable_besselIntegrand_euc n α).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have hK := (TauCeti.heatKernel_pos (E := EuclideanSpace ℝ (Fin n))
    (t := u / (2 * π) ^ 2) (by positivity) x).le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu'.le _)
    (Real.exp_pos _).le) hK)]
  exact hdom x le_rfl u hu

/-- **Far-field exponential decay of the Euclidean Bessel kernel.** For `α > 0` and any `n : ℕ`,
there exists `C > 0` such that `TauCeti.besselKernel α x ≤ C * Real.exp (-‖x‖)` whenever
`1 / 2 ≤ ‖x‖`. -/
theorem exists_besselKernel_le_exp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖x‖ →
      besselKernel α x ≤ C * Real.exp (-‖x‖) := by
  have hγ : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  obtain ⟨g, hg_int, hg_pos, hdom⟩ := besselKernel_exp_majorant n hα (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨(Real.Gamma (α / 2))⁻¹ * π ^ ((n : ℝ) / 2) * ∫ u in Ioi (0 : ℝ), g u,
    by positivity, fun x hx ↦ ?_⟩
  rw [TauCeti.besselKernel_def]
  calc (Real.Gamma (α / 2))⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x
      ≤ (Real.Gamma (α / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), π ^ ((n : ℝ) / 2) * Real.exp (-‖x‖) * g u :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (integrableOn_besselIntegrand hα (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)))
          (hg_int.const_mul _) measurableSet_Ioi (hdom x hx)) (inv_nonneg.mpr hγ.le)
    _ = _ := by rw [integral_const_mul]; ring

private lemma integral_rpow_exp_neg_div_Ioi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-s - 1) * Real.exp (-a / u)) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), u ^ (-s - 1) * Real.exp (-a / u) = a ^ (-s) * Real.Gamma s := by
  have hγ := (Real.GammaIntegral_convergent hs).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have himg : (fun v : ℝ ↦ a / v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ div_pos ha hv,
      fun hu ↦ ⟨a / u, div_pos ha hu, div_div_cancel₀ ha.ne'⟩⟩
  have hinj : InjOn (fun v : ℝ ↦ a / v) (Ioi (0 : ℝ)) := fun v₁ hv₁ v₂ hv₂ h ↦ by
    have h' := congrArg (fun t ↦ t * v₁ * v₂ / a) h
    dsimp only at h'; field_simp [ha.ne', (ne_of_gt hv₁), (ne_of_gt hv₂)] at h'; linarith
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ a / v) (-(a / v ^ 2)) (Ioi 0) v := fun v hv ↦
    ((((hasDerivAt_inv (ne_of_gt hv)).const_mul a).hasDerivWithinAt).congr_deriv (by ring)).congr
      (fun _ _ ↦ by rw [div_eq_mul_inv]) (by rw [div_eq_mul_inv])
  have hEq : EqOn (fun v : ℝ ↦ |-(a / v ^ 2)| • ((a / v) ^ (-s - 1) * Real.exp (-a / (a / v))))
      (fun v : ℝ ↦ a ^ (-s) * (v ^ (s - 1) * Real.exp (-v))) (Ioi 0) := fun v hv ↦ by
    have hv' : 0 < v := hv; dsimp only
    rw [abs_neg, abs_of_pos (div_pos ha (sq_pos_of_pos hv')), smul_eq_mul,
      Real.div_rpow ha.le hv'.le, neg_div, div_div_cancel₀ ha.ne']
    have ha1 : a * a ^ (-s - 1) = a ^ (-s) := by
      calc a * a ^ (-s - 1) = a ^ (1 : ℝ) * a ^ (-s - 1) := by rw [Real.rpow_one]
        _ = a ^ (1 + (-s - 1)) := (Real.rpow_add ha 1 _).symm
        _ = a ^ (-s) := by congr 1; ring
    have hv1 : (v ^ 2 * v ^ (-s - 1))⁻¹ = v ^ (s - 1) := by
      rw [← Real.rpow_two v, ← Real.rpow_add hv', ← Real.rpow_neg hv'.le]; congr 1; ring
    calc a / v ^ 2 * (a ^ (-s - 1) / v ^ (-s - 1) * Real.exp (-v))
        = (a * a ^ (-s - 1)) * (v ^ 2 * v ^ (-s - 1))⁻¹ * Real.exp (-v) := by ring
      _ = _ := by rw [ha1, hv1, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun u : ℝ ↦ u ^ (-s - 1) * Real.exp (-a / u))).2
      (IntegrableOn.congr_fun (Integrable.const_mul hγ (a ^ (-s)))
        (fun v hv ↦ (hEq hv).symm) measurableSet_Ioi)
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul, Real.Gamma_eq_integral hs]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- **Near-origin Riesz domination of the Euclidean Bessel kernel.** For `0 < α < n`,
`TauCeti.besselKernel α x ≤ C * ‖x‖ ^ (α - n)` for all nonzero `x : EuclideanSpace ℝ (Fin n)`. -/
theorem exists_besselKernel_le_riesz {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → besselKernel α x ≤ C * ‖x‖ ^ (α - n) := by
  have hγ : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have hs : 0 < ((n : ℝ) - α) / 2 := by linarith
  have hγ2 : 0 < Real.Gamma (((n : ℝ) - α) / 2) := Real.Gamma_pos_of_pos hs
  refine ⟨(Real.Gamma (α / 2))⁻¹ * π ^ (α - (n : ℝ) / 2) * Real.Gamma (((n : ℝ) - α) / 2),
    by positivity, fun x hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨hint_rhs, hval_rhs⟩ :=
    integral_rpow_exp_neg_div_Ioi hs (by positivity : 0 < π ^ 2 * ‖x‖ ^ 2)
  rw [TauCeti.besselKernel_def]
  calc (Real.Gamma (α / 2))⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x
      ≤ (Real.Gamma (α / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), π ^ ((n : ℝ) / 2) *
          (u ^ (-(((n : ℝ) - α) / 2) - 1) * Real.exp (-(π ^ 2 * ‖x‖ ^ 2) / u)) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_besselIntegrand hα hx)
          (hint_rhs.const_mul _) measurableSet_Ioi fun u hu ↦ by
            have hu' : 0 < u := hu
            rw [besselIntegrand_eq α x hu', show -(((n : ℝ) - α) / 2) - 1 = (α - n) / 2 - 1 by ring,
              mul_assoc]; gcongr; rw [neg_div]; linarith) (inv_nonneg.mpr hγ.le)
    _ = (Real.Gamma (α / 2))⁻¹ * π ^ ((n : ℝ) / 2) *
          ((π ^ 2 * ‖x‖ ^ 2) ^ (-(((n : ℝ) - α) / 2)) * Real.Gamma (((n : ℝ) - α) / 2)) := by
        rw [integral_const_mul, hval_rhs, mul_assoc]
    _ = _ := by
        rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast π 2,
          ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul hxn.le,
          show (2 : ℕ) * -(((n : ℝ) - α) / 2) = α - n by push_cast; ring]
        have hπ : π ^ ((n : ℝ) / 2) * π ^ (α - n) = π ^ (α - (n : ℝ) / 2) := by
          rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
        rw [← hπ]; ring

private lemma besselKernel_le_of_le {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    besselKernel α x ≤
      (Real.Gamma (β / 2) / Real.Gamma (α / 2)) * besselKernel β x + π ^ ((n : ℝ) / 2) := by
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  have hγα : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have hγβ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ)
  have hint_β := integrableOn_besselIntegrand hβ hx
  have hint_γ : IntegrableOn (fun u : ℝ ↦
      π ^ ((n : ℝ) / 2) * (u ^ (α / 2 - 1) * Real.exp (-u))) (Ioi 0) volume :=
    ((Real.GammaIntegral_convergent (half_pos hα)).congr_fun (fun _ _ ↦ mul_comm _ _)
      measurableSet_Ioi).const_mul (π ^ ((n : ℝ) / 2))
  have hdom : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x ≤
        u ^ (β / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x +
          π ^ ((n : ℝ) / 2) * (u ^ (α / 2 - 1) * Real.exp (-u)) := fun u hu ↦ by
    have hu' : 0 < u := hu
    have hK := (TauCeti.heatKernel_pos (E := EuclideanSpace ℝ (Fin n))
      (t := u / (2 * π) ^ 2) (by positivity) x).le
    by_cases hu1 : u ≤ 1
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hu' hu1 (by linarith)) (Real.exp_pos _).le) hK)
        (by positivity)
    · push Not at hu1
      refine le_add_of_nonneg_of_le
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu'.le _) (Real.exp_pos _).le) hK) ?_
      rw [besselIntegrand_eq α x hu', mul_assoc]
      have hpow : u ^ ((α - n) / 2 - 1) ≤ u ^ (α / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hexp : Real.exp (-u - π ^ 2 * ‖x‖ ^ 2 / u) ≤ Real.exp (-u) := by
        have hnn : 0 ≤ π ^ 2 * ‖x‖ ^ 2 / u := by positivity
        exact Real.exp_le_exp.mpr (by linarith)
      gcongr
  have hγ_eq : ∫ u in Ioi (0 : ℝ), u ^ (α / 2 - 1) * Real.exp (-u) = Real.Gamma (α / 2) := by
    rw [Real.Gamma_eq_integral (half_pos hα)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [TauCeti.besselKernel_def α, TauCeti.besselKernel_def β]
  calc (Real.Gamma (α / 2))⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (α / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x
      ≤ (Real.Gamma (α / 2))⁻¹ * ∫ u in Ioi (0 : ℝ),
          (u ^ (β / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x +
            π ^ ((n : ℝ) / 2) * (u ^ (α / 2 - 1) * Real.exp (-u))) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_besselIntegrand hα hx)
          (Integrable.add hint_β hint_γ) measurableSet_Ioi hdom) (inv_nonneg.mpr hγα.le)
    _ = _ := by
        rw [integral_add hint_β hint_γ, integral_const_mul, hγ_eq]
        field_simp [hγα.ne', hγβ.ne']

end EuclideanBesselEstimates

/-! ### Periodized Bessel kernel on the unit torus -/

section PeriodicBesselKernel

private lemma norm_sub_le_norm_toLp_add {n : ℕ} (x : Fin n → ℝ) (ℓ : Fin n → ℤ) :
    ‖ℓ‖ - ‖x‖ ≤ ‖(WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ)) : EuclideanSpace ℝ (Fin n))‖ := by
  have hcast : ‖(fun i : Fin n ↦ (ℓ i : ℝ))‖ = ‖ℓ‖ := by
    simp [Pi.norm_def, show ∀ i : Fin n, ‖(ℓ i : ℝ)‖₊ = ‖ℓ i‖₊ from
      fun i ↦ NNReal.eq (Int.norm_cast_real _)]
  have htri := norm_sub_norm_le (fun i : Fin n ↦ (ℓ i : ℝ)) (-x)
  rw [sub_neg_eq_add, norm_neg, add_comm, hcast] at htri
  exact htri.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 _) i)

private lemma summable_exp_neg_pi_norm (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun ℓ : Fin n → ℤ ↦ Real.exp (-c * ‖ℓ‖) := by
  refine Summable.of_norm_bounded_eventually
    ((TauCeti.summable_pi_int_norm_rpow (d := Fin n) (-((n + 1 : ℕ) : ℝ)) (by simp)).mul_left
      (((n + 1).factorial : ℝ) / c ^ (n + 1))) ?_
  filter_upwards [(Set.finite_singleton (0 : Fin n → ℤ)).compl_mem_cofinite] with ℓ hℓ
  have hpos : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg,
    Real.rpow_neg hpos.le, Real.rpow_natCast, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (c * ‖ℓ‖) (by positivity) (n + 1))
  rw [mul_pow, mul_inv, inv_div, inv_inv]; field_simp; exact le_rfl

private lemma summable_besselKernel_add_int {n : ℕ} {α : ℝ} (hα : 0 < α) (x : Fin n → ℝ) :
    Summable fun ℓ : Fin n → ℤ ↦ besselKernel α (WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ))) := by
  obtain ⟨C, hC, hexp⟩ := exists_besselKernel_le_exp n hα
  refine Summable.of_norm_bounded_eventually
    ((summable_exp_neg_pi_norm n zero_lt_one).mul_left (C * Real.exp ‖x‖)) ?_
  filter_upwards [((isCompact_closedBall (0 : Fin n → ℤ) (‖x‖ + 1)).finite_of_discrete
    ).compl_mem_cofinite] with ℓ hℓ
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hℓ
  have hnorm := norm_sub_le_norm_toLp_add x ℓ
  rw [Real.norm_of_nonneg (TauCeti.besselKernel_nonneg hα _)]
  calc besselKernel α (WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ)))
      ≤ C * Real.exp (-‖(WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ)) : EuclideanSpace ℝ (Fin n))‖) :=
        hexp _ (by linarith)
    _ ≤ C * Real.exp (-(‖ℓ‖ - ‖x‖)) := by gcongr
    _ = C * Real.exp ‖x‖ * Real.exp (-1 * ‖ℓ‖) := by
        rw [show -(‖ℓ‖ - ‖x‖) = ‖x‖ + (-1 * ‖ℓ‖) by ring, Real.exp_add, mul_assoc]

/-- The **periodized Bessel potential kernel** `G_α^per` of order `α > 0` on `UnitAddTorus (Fin n)`,
defined by summing the `ℤ^n`-translates of the Euclidean Bessel kernel `TauCeti.besselKernel α`. -/
def periodicBesselKernel (n : ℕ) (α : ℝ) (z : UnitAddTorus (Fin n)) : ℝ :=
  ∑' ℓ : Fin n → ℤ,
    besselKernel α (WithLp.toLp 2 fun i : Fin n ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) + ℓ i)

/-- Definitional formula for `UnitAddTorus.periodicBesselKernel`. -/
theorem periodicBesselKernel_def (n : ℕ) (α : ℝ) (z : UnitAddTorus (Fin n)) :
    periodicBesselKernel n α z = ∑' ℓ : Fin n → ℤ, besselKernel α
      (WithLp.toLp 2 fun i : Fin n ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) + ℓ i) := by rfl

/-- Lift of `periodicBesselKernel` to `Fin n → ℝ`: the sum of all integer translates of
`TauCeti.besselKernel α`. -/
theorem periodicBesselKernel_coe (n : ℕ) (α : ℝ) (x : Fin n → ℝ) :
    periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle)) =
      ∑' ℓ : Fin n → ℤ, besselKernel α (WithLp.toLp 2 fun i ↦ x i + (ℓ i : ℝ)) := by
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1
    (funext fun i ↦ AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (x i : UnitAddCircle)))
  have hr := eq_sub_of_add_eq hm.symm
  rw [periodicBesselKernel_def, ← (Equiv.subRight m).tsum_eq
    fun ℓ ↦ besselKernel α (WithLp.toLp 2 fun i ↦ x i + (ℓ i : ℝ))]
  refine tsum_congr fun ℓ ↦ congrArg (besselKernel α) (WithLp.ofLp_injective 2 ?_)
  funext i; have hri := congrFun hr i; simp only [Pi.sub_apply] at hri
  simp only [Equiv.subRight_apply, Pi.sub_apply, Int.cast_sub, hri]; ring

/-- The periodized Bessel kernel is even. -/
@[simp, grind =]
theorem periodicBesselKernel_neg (n : ℕ) (α : ℝ) (z : UnitAddTorus (Fin n)) :
    periodicBesselKernel n α (-z) = periodicBesselKernel n α z := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [show -(fun i : Fin n ↦ (x i : UnitAddCircle)) = fun i ↦ ((-x i : ℝ) : UnitAddCircle) by
      ext i; simp,
    periodicBesselKernel_coe, periodicBesselKernel_coe, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  rw [show (WithLp.toLp 2 fun i : Fin n ↦ -x i + ((Equiv.neg (Fin n → ℤ) ℓ) i : ℝ)) =
      -(WithLp.toLp 2 fun i : Fin n ↦ x i + (ℓ i : ℝ) : EuclideanSpace ℝ (Fin n)) by
      apply WithLp.ofLp_injective 2; funext i; simp [Pi.neg_apply, add_comm],
    TauCeti.besselKernel_neg]

/-- For `α > 0`, the periodized Bessel kernel is pointwise nonnegative. -/
theorem periodicBesselKernel_nonneg (n : ℕ) {α : ℝ} (hα : 0 < α) (z : UnitAddTorus (Fin n)) :
    0 ≤ periodicBesselKernel n α z := by
  rw [periodicBesselKernel_def]; exact tsum_nonneg fun _ ↦ TauCeti.besselKernel_nonneg hα _

private lemma measurable_periodicBesselKernel (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Measurable (periodicBesselKernel n α) := by
  let S (N : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N
  have hS_cof : Tendsto S atTop atTop := tendsto_atTop_atTop.2 fun t ↦
    ⟨t.sup fun ℓ : Fin n → ℤ ↦ Finset.univ.sup fun i : Fin n ↦ (ℓ i).natAbs, fun N hN ℓ hℓ ↦ by
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hi : (ℓ i).natAbs ≤ N := ((Finset.le_sup (f := fun i : Fin n ↦ (ℓ i).natAbs)
        (Finset.mem_univ i)).trans (Finset.le_sup (f := fun ℓ : Fin n → ℤ ↦
          Finset.univ.sup fun i : Fin n ↦ (ℓ i).natAbs) hℓ)).trans hN
      exact abs_le.1 (by rw [← Int.natCast_natAbs]; exact_mod_cast hi)⟩
  have hrep : Measurable fun z : UnitAddTorus (Fin n) ↦
      fun i : Fin n ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) :=
    Measurable.of_eval fun i ↦ measurable_subtypeVal.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))
  refine measurable_of_tendsto_metrizable (f := fun N z ↦ ∑ ℓ ∈ S N, besselKernel α
      (WithLp.toLp 2 fun i : Fin n ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) + (ℓ i : ℝ)))
    (fun N ↦ Finset.measurable_sum (S N) fun ℓ _ ↦ (measurable_besselKernel_euc n α).comp
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i ↦ Measurable.add_const ((measurable_pi_apply i).comp hrep) _)))
    (tendsto_pi_nhds.2 fun z ↦ by
      rw [periodicBesselKernel_def]; exact (summable_besselKernel_add_int hα _).hasSum.comp hS_cof)

private def unitCube (n : ℕ) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

private lemma measurableSet_unitCube (n : ℕ) (a : Fin n → ℝ) : MeasurableSet (unitCube n a) :=
  MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc

private lemma volume_unitCube (n : ℕ) (a : Fin n → ℝ) : volume (unitCube n a) = 1 := by
  rw [show unitCube n a = Set.univ.pi fun i ↦ Ioc (a i) (a i + 1) by ext x; simp [unitCube],
    MeasureTheory.volume_pi_pi]; simp [Real.volume_Ioc]

private lemma pairwise_disjoint_unitCube_shift (n : ℕ) (a : Fin n → ℝ) :
    Pairwise (Function.onFun Disjoint fun ℓ : Fin n → ℤ ↦
      MeasurableEquiv.addRight (fun i : Fin n ↦ (ℓ i : ℝ)) '' unitCube n a) := by
  intro ℓ₁ ℓ₂ hne; rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h1 := hx₁ i; have h2 := hx₂ i; simp only [mem_Ioc] at h1 h2
  have hEq_i : x₂ i + (ℓ₂ i : ℝ) = x₁ i + (ℓ₁ i : ℝ) := congrFun hEq i
  have hdiff : |(ℓ₁ i - ℓ₂ i : ℝ)| < 1 :=
    abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h1le : (1 : ℝ) ≤ |(ℓ₁ i - ℓ₂ i : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  linarith

private lemma iUnion_unitCube_shift (n : ℕ) (a : Fin n → ℝ) :
    ⋃ ℓ : Fin n → ℤ,
      MeasurableEquiv.addRight (fun i : Fin n ↦ (ℓ i : ℝ)) '' unitCube n a = univ := by
  ext y; simp only [mem_iUnion, mem_image, mem_univ, iff_true, MeasurableEquiv.coe_addRight]
  refine ⟨fun i ↦ ⌈y i - a i⌉ - 1, fun i ↦ y i - ((⌈y i - a i⌉ - 1 : ℤ) : ℝ), fun i ↦ ?_,
    by ext i; simp⟩
  simp only [mem_Ioc, Int.cast_sub, Int.cast_one]
  exact ⟨by linarith [Int.ceil_lt_add_one (y i - a i)], by linarith [Int.le_ceil (y i - a i)]⟩

private lemma lintegral_unitAddTorus_eq {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) (a : Fin n → ℝ) :
    ∫⁻ z, f z = ∫⁻ x in unitCube n a, f (fun i ↦ (x i : UnitAddCircle)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact UnitAddTorus.lintegral_preimage f a

private lemma integral_unitAddTorus_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin n) → E) (a : Fin n → ℝ) :
    ∫ z, f z = ∫ x in unitCube n a, f (fun i ↦ (x i : UnitAddCircle)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact UnitAddTorus.integral_preimage f a

private lemma lintegral_tsum_unitCube {n : ℕ} (a : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    ∫⁻ x in unitCube n a, ∑' ℓ : Fin n → ℤ, g (x + fun i ↦ (ℓ i : ℝ)) = ∫⁻ y, g y := by
  let sh (ℓ : Fin n → ℤ) := MeasurableEquiv.addRight (fun i : Fin n ↦ (ℓ i : ℝ))
  have hmp (ℓ : Fin n → ℤ) : MeasurePreserving (sh ℓ) volume volume :=
    measurePreserving_add_right volume _
  have hmeas (ℓ : Fin n → ℤ) : AEMeasurable (fun x : Fin n → ℝ ↦ g (x + fun i ↦ (ℓ i : ℝ)))
      (volume.restrict (unitCube n a)) :=
    (hg.comp_quasiMeasurePreserving (hmp ℓ).quasiMeasurePreserving).restrict
  rw [MeasureTheory.lintegral_tsum hmeas]
  simp_rw [show ∀ ℓ : Fin n → ℤ, ∫⁻ x in unitCube n a, g (x + fun i ↦ (ℓ i : ℝ)) =
      ∫⁻ y in sh ℓ '' unitCube n a, g y from fun ℓ ↦ by
    rw [← (hmp ℓ).setLIntegral_comp_preimage_emb (sh ℓ).measurableEmbedding g,
      preimage_image_eq _ (sh ℓ).injective]; rfl]
  rw [← lintegral_iUnion (fun ℓ ↦ (sh ℓ).measurableEmbedding.measurableSet_image.2
      (measurableSet_unitCube n a)) (pairwise_disjoint_unitCube_shift n a),
    iUnion_unitCube_shift n a, setLIntegral_univ]

private lemma integral_tsum_unitCube {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin n → ℝ) {g : (Fin n → ℝ) → F} (hg : Integrable g volume) :
    ∫ x in unitCube n a, ∑' ℓ : Fin n → ℤ, g (x + fun i ↦ (ℓ i : ℝ)) = ∫ y, g y := by
  let sh (ℓ : Fin n → ℤ) := MeasurableEquiv.addRight (fun i : Fin n ↦ (ℓ i : ℝ))
  have hmp (ℓ : Fin n → ℤ) : MeasurePreserving (sh ℓ) volume volume :=
    measurePreserving_add_right volume _
  have hint (ℓ : Fin n → ℤ) :
      IntegrableOn (fun x : Fin n → ℝ ↦ g (x + fun i ↦ (ℓ i : ℝ))) (unitCube n a) volume := by
    have h1 := hg.integrableOn (s := sh ℓ '' unitCube n a)
    rwa [← (hmp ℓ).integrableOn_comp_preimage (sh ℓ).measurableEmbedding,
      preimage_image_eq _ (sh ℓ).injective] at h1
  have hnorm_sum :
      Summable fun ℓ : Fin n → ℤ ↦ ∫ x in unitCube n a, ‖g (x + fun i ↦ (ℓ i : ℝ))‖ := by
    have hlt : ∑' ℓ : Fin n → ℤ,
        ENNReal.ofReal (∫ x in unitCube n a, ‖g (x + fun i ↦ (ℓ i : ℝ))‖) < ⊤ := by
      simp_rw [ofReal_integral_eq_lintegral_ofReal (hint _).norm (.of_forall fun _ ↦ norm_nonneg _),
        ofReal_norm]
      rw [← MeasureTheory.lintegral_tsum fun ℓ ↦ (hint ℓ).aestronglyMeasurable.eNorm,
        lintegral_tsum_unitCube a hg.aestronglyMeasurable.eNorm]
      exact hg.2
    exact (ENNReal.summable_toReal hlt.ne).congr fun ℓ ↦ ENNReal.toReal_ofReal
      (setIntegral_nonneg (measurableSet_unitCube n a) fun _ _ ↦ norm_nonneg _)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm_sum]
  simp_rw [show ∀ ℓ : Fin n → ℤ, ∫ x in unitCube n a, g (x + fun i ↦ (ℓ i : ℝ)) =
      ∫ y in sh ℓ '' unitCube n a, g y from fun ℓ ↦ by
    rw [← (hmp ℓ).setIntegral_preimage_emb (sh ℓ).measurableEmbedding g,
      preimage_image_eq _ (sh ℓ).injective]; rfl]
  rw [← MeasureTheory.integral_iUnion (fun ℓ ↦ (sh ℓ).measurableEmbedding.measurableSet_image.2
      (measurableSet_unitCube n a)) (pairwise_disjoint_unitCube_shift n a)
      (by rw [iUnion_unitCube_shift]; exact hg.integrableOn),
    iUnion_unitCube_shift n a, setIntegral_univ]

private lemma integrable_besselKernel_toLp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Fin n → ℝ ↦ besselKernel α (WithLp.toLp 2 y)) volume :=
  ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).2
    (TauCeti.integrable_besselKernel (E := EuclideanSpace ℝ (Fin n)) hα)

/-- For `α > 0`, the periodized Bessel kernel is integrable on `UnitAddTorus (Fin n)`. -/
theorem integrable_periodicBesselKernel (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (periodicBesselKernel n α) volume := by
  refine ⟨(measurable_periodicBesselKernel n hα).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_unitAddTorus_eq _ (0 : Fin n → ℝ)]
  simp_rw [show ∀ x : Fin n → ℝ, ‖periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle))‖ₑ =
      ∑' ℓ : Fin n → ℤ, ‖besselKernel α (WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ)))‖ₑ from fun x ↦ by
    rw [periodicBesselKernel_coe,
      Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ TauCeti.besselKernel_nonneg hα _)]
    change ENNReal.ofReal (∑' ℓ : Fin n → ℤ,
      besselKernel α (WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ)))) = _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ TauCeti.besselKernel_nonneg hα _)
      (summable_besselKernel_add_int hα x)]
    exact tsum_congr fun _ ↦ (Real.eNorm_eq_ofReal (TauCeti.besselKernel_nonneg hα _)).symm]
  have hcomp_int := integrable_besselKernel_toLp n hα
  rw [lintegral_tsum_unitCube (0 : Fin n → ℝ) hcomp_int.aestronglyMeasurable.eNorm]
  exact hcomp_int.2

/-- For `α > 0`, the periodized Bessel kernel has unit integral on `UnitAddTorus (Fin n)`. -/
@[simp]
theorem integral_periodicBesselKernel (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ z : UnitAddTorus (Fin n), periodicBesselKernel n α z = 1 := by
  rw [integral_unitAddTorus_eq _ (0 : Fin n → ℝ)]
  simp_rw [show ∀ x : Fin n → ℝ, periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle)) =
      ∑' ℓ : Fin n → ℤ, besselKernel α (WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ))) from
    periodicBesselKernel_coe n α]
  rw [integral_tsum_unitCube (0 : Fin n → ℝ) (integrable_besselKernel_toLp n hα),
    (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding (besselKernel α),
    TauCeti.integral_besselKernel hα]

/-- Exact Fourier coefficients of the periodized Bessel kernel: for `α > 0` and every
`k : Fin n → ℤ`, the `k`-th Fourier coefficient of `periodicBesselKernel n α` equals
`(1 + besselFreqSq k) ^ (-α / 2)`. -/
theorem mFourierCoeff_periodicBesselKernel (n : ℕ) {α : ℝ} (hα : 0 < α) (k : Fin n → ℤ) :
    mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (periodicBesselKernel n α z : ℂ)) k =
      (((1 + besselFreqSq k) ^ (-α / 2) : ℝ) : ℂ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    integral_unitAddTorus_eq _ (0 : Fin n → ℝ)]
  simp_rw [show ∀ x : Fin n → ℝ, mFourier (-k) (fun i ↦ (x i : UnitAddCircle)) •
      (periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle)) : ℂ) = ∑' ℓ : Fin n → ℤ,
      mFourier (-k) (fun i ↦ ((x + fun j ↦ (ℓ j : ℝ)) i : UnitAddCircle)) •
        (besselKernel α (WithLp.toLp 2 (x + fun j ↦ (ℓ j : ℝ))) : ℂ) from fun x ↦ by
    rw [periodicBesselKernel_coe, Complex.ofReal_tsum]
    have hsumC : Summable fun ℓ : Fin n → ℤ ↦
        (besselKernel α (WithLp.toLp 2 (x + fun j ↦ (ℓ j : ℝ))) : ℂ) :=
      Complex.summable_ofReal.2 (summable_besselKernel_add_int hα x)
    change mFourier (-k) (fun i ↦ (x i : UnitAddCircle)) • ∑' ℓ : Fin n → ℤ,
      (besselKernel α (WithLp.toLp 2 (x + fun j ↦ (ℓ j : ℝ))) : ℂ) = _
    rw [← hsumC.tsum_const_smul]
    exact tsum_congr fun ℓ ↦ by
      rw [show (fun i : Fin n ↦ ((x + fun j ↦ (ℓ j : ℝ)) i : UnitAddCircle)) =
        fun i : Fin n ↦ (x i : UnitAddCircle) by ext i; simp]]
  have hg_int : Integrable (fun y : Fin n → ℝ ↦ mFourier (-k) (fun i ↦ (y i : UnitAddCircle)) •
      (besselKernel α (WithLp.toLp 2 y) : ℂ)) volume :=
    ((integrable_besselKernel_toLp n hα).ofReal).bdd_smul 1
      ((TauCeti.UnitAddTorus.contDiff_mFourier_coe (-k)).continuous.aestronglyMeasurable)
      (.of_forall fun y ↦ (norm_mFourier_apply (-k) _).le)
  rw [integral_tsum_unitCube (0 : Fin n → ℝ) hg_int]
  set ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ (k i : ℝ)
  simp_rw [show ∀ y : Fin n → ℝ, mFourier (-k) (fun i ↦ (y i : UnitAddCircle)) •
      (besselKernel α (WithLp.toLp 2 y) : ℂ) = Real.fourierChar (-(inner ℝ (WithLp.toLp 2 y) ξ : ℝ))
        • (besselKernel α (WithLp.toLp 2 y) : ℂ) from fun y ↦ by
    congr 1; rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Real.fourierChar_apply]; congr 1
    rw [show inner ℝ (WithLp.toLp 2 y) ξ = ∑ i : Fin n, (k i : ℝ) * y i by
      simp [ξ, PiLp.inner_apply, mul_comm]]
    push_cast
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [(PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun v : EuclideanSpace ℝ (Fin n) ↦
        Real.fourierChar (-(inner ℝ v ξ : ℝ)) • (besselKernel α v : ℂ)),
    ← Real.fourier_eq, TauCeti.fourier_besselKernel hα ξ, ← besselFreqSq_eq_norm_sq k]

private lemma tail_besselKernel_le {n : ℕ} {α C_exp : ℝ} (hα : 0 < α) (hC : 0 < C_exp)
    (hexp : ∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖v‖ →
      besselKernel α v ≤ C_exp * Real.exp (-‖v‖))
    (S : Finset (Fin n → ℤ)) (x : Fin n → ℝ)
    (hS : ∀ ℓ ∉ S, 2 * ‖x‖ ≤ ‖ℓ‖ ∧ (1 : ℝ) ≤ ‖ℓ‖) :
    ∑' ℓ : {ℓ : Fin n → ℤ // ℓ ∉ S},
        besselKernel α (WithLp.toLp 2 (x + fun i ↦ ((ℓ : Fin n → ℤ) i : ℝ))) ≤
      C_exp * ∑' ℓ : Fin n → ℤ, Real.exp (-(1 / 2 : ℝ) * ‖ℓ‖) := by
  have hsum := summable_besselKernel_add_int hα x
  have hsum_rhs := (summable_exp_neg_pi_norm n (by norm_num : (0 : ℝ) < 1 / 2)).mul_left C_exp
  have hsub : Summable fun ℓ : {ℓ : Fin n → ℤ // ℓ ∉ S} ↦
      C_exp * Real.exp (-(1 / 2 : ℝ) * ‖(ℓ : Fin n → ℤ)‖) := hsum_rhs.subtype _
  refine ((hsum.subtype _).tsum_le_tsum (fun ⟨ℓ, hℓ⟩ ↦ ?_) hsub).trans
    ((Summable.tsum_subtype_le _ ({ℓ : Fin n → ℤ | ℓ ∉ S} : Set (Fin n → ℤ))
      (fun _ ↦ by positivity) hsum_rhs).trans_eq tsum_mul_left)
  obtain ⟨h1, h2⟩ := hS ℓ hℓ
  have hnorm := norm_sub_le_norm_toLp_add x ℓ
  dsimp only [Function.comp_apply]
  exact (hexp _ (by linarith)).trans (by gcongr; linarith)

/-- **Supercritical `L^{p'}` integrability of the periodized Bessel kernel.** For `1 < p < ∞`,
conjugate exponent `p'`, and `α > n / p`, we have `periodicBesselKernel n α ∈ L^{p'}(𝕋^n)`. -/
theorem memLp_periodicBesselKernel_of_gt (n : ℕ) {α : ℝ} {p p' : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (hα : (n : ℝ) / p.toReal < α)
    (hpq : p.HolderConjugate p') :
    MemLp (periodicBesselKernel n α) p' volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hα_pos : 0 < α := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg n) hp_pos.le) hα
  have hinv_add : p⁻¹ + p'⁻¹ = 1 := by simpa using hpq.inv_add_inv_eq_one
  have hp'_0 : p' ≠ 0 := by rintro rfl; exact ENNReal.one_ne_top (by simpa using hinv_add.symm)
  have hp'_top : p' ≠ ∞ := by
    rintro rfl; rw [ENNReal.inv_top, add_zero] at hinv_add
    exact (ENNReal.inv_lt_one.2 hp).ne hinv_add
  have hp'_r : 1 < p'.toReal := by
    have hp'_inv_lt : p'⁻¹ < 1 := by
      by_contra h; push Not at h
      have hlt : 1 < p⁻¹ + p'⁻¹ := calc (1 : ℝ≥0∞)
          < 1 + p⁻¹ := ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.2 hp_top).ne'
        _ ≤ p'⁻¹ + p⁻¹ := by gcongr
        _ = p⁻¹ + p'⁻¹ := add_comm _ _
      exact hlt.ne' hinv_add
    simpa using ENNReal.toReal_strict_mono hp'_top (ENNReal.inv_lt_one.1 hp'_inv_lt)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : periodicBesselKernel 0 α = fun _ ↦ (1 : ℝ) := by
      funext z; have h := integral_periodicBesselKernel 0 hα_pos
      rw [show periodicBesselKernel 0 α = fun _ ↦ periodicBesselKernel 0 α z from
        funext fun w ↦ congrArg _ (Subsingleton.elim w z), integral_const, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_smul] at h; exact h
    rw [hconst]; exact memLp_const (1 : ℝ)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hnp_lt : (n : ℝ) / p.toReal < n := by
    rw [div_lt_iff₀ hp_pos]; nlinarith [(Nat.cast_pos (α := ℝ)).2 hn]
  set β : ℝ := min α (((n : ℝ) / p.toReal + n) / 2)
  have hβ_gt : (n : ℝ) / p.toReal < β := lt_min hα (by linarith)
  have hβ_lt : β < n := (min_le_right _ _).trans_lt (by linarith)
  have hβ_pos : 0 < β := lt_trans (div_pos (Nat.cast_pos.2 hn) hp_pos) hβ_gt
  obtain ⟨C₀, hC₀, hriesz⟩ := exists_besselKernel_le_riesz hβ_pos hβ_lt
  obtain ⟨C_exp, hC_exp, hexp⟩ := exists_besselKernel_le_exp n hα_pos
  set C₁ : ℝ := Real.Gamma (β / 2) / Real.Gamma (α / 2) * C₀
  have hC₁ : 0 < C₁ := mul_pos (div_pos (Real.Gamma_pos_of_pos (half_pos hβ_pos))
    (Real.Gamma_pos_of_pos (half_pos hα_pos))) hC₀
  set C₂ : ℝ := π ^ ((n : ℝ) / 2) + C_exp * ∑' ℓ : Fin n → ℤ, Real.exp (-(1 / 2 : ℝ) * ‖ℓ‖)
  have hC₂ : 0 ≤ C₂ := add_nonneg (by positivity)
    (mul_nonneg hC_exp.le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
  set a : Fin n → ℝ := fun _ ↦ -(1 / 2 : ℝ)
  have hpt : ∀ x ∈ unitCube n a, x ≠ 0 → periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle)) ≤
      C₁ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (β - n) + C₂ := fun x hx hx0 ↦ by
    have hsum := summable_besselKernel_add_int hα_pos x
    rw [periodicBesselKernel_coe]
    change ∑' ℓ : Fin n → ℤ, besselKernel α (WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ))) ≤ _
    rw [← hsum.sum_add_tsum_subtype_compl ({0} : Finset (Fin n → ℤ)), Finset.sum_singleton]
    have hx_euc : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
      fun h ↦ hx0 (by simpa using congrArg WithLp.ofLp h)
    have hzero : besselKernel α (WithLp.toLp 2 (x + fun i ↦ ((0 : Fin n → ℤ) i : ℝ))) ≤
        C₁ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (β - n) + π ^ ((n : ℝ) / 2) := by
      rw [show x + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : ℝ)) = x by ext i; simp]
      refine (besselKernel_le_of_le hβ_pos (min_le_left _ _) hx_euc).trans ?_
      have : 0 ≤ Real.Gamma (β / 2) / Real.Gamma (α / 2) :=
        div_nonneg (Real.Gamma_pos_of_pos (half_pos hβ_pos)).le
          (Real.Gamma_pos_of_pos (half_pos hα_pos)).le
      nlinarith [hriesz _ hx_euc]
    have hx_norm : ‖x‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
      have hi := hx i; simp only [mem_Ioc, a] at hi
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have htail := tail_besselKernel_le hα_pos hC_exp hexp ({0} : Finset (Fin n → ℤ)) x fun ℓ hℓ ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.notMem_singleton.1 hℓ)
      have hℓ1 : (1 : ℝ) ≤ ‖ℓ‖ :=
        (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(ℓ i : ℝ)|).trans
          (by simpa [Int.norm_eq_abs] using norm_le_pi_norm ℓ i)
      exact ⟨by linarith, hℓ1⟩
    linarith
  rw [memLp_iff_eLpNorm_of_ne_zero hp'_0]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'_0 hp'_top
      (measurable_periodicBesselKernel n hα_pos).aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [lintegral_unitAddTorus_eq _ a]
  have hexp_gt : -(n : ℝ) < (β - n) * p'.toReal := by
    have hconj : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
      have := congrArg ENNReal.toReal hinv_add
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans hp).ne')
          (ENNReal.inv_ne_top.2 hp'_0), ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_one] at this
    have hp'_pos : 0 < p'.toReal := zero_lt_one.trans hp'_r
    have hmul := mul_lt_mul_of_pos_right
      (by have : (n : ℝ) / p.toReal = n * p.toReal⁻¹ := div_eq_mul_inv _ _; nlinarith :
        (n : ℝ) - β < n * p'.toReal⁻¹) hp'_pos
    rw [mul_assoc, inv_mul_cancel₀ hp'_pos.ne', mul_one] at hmul; linarith
  have hcomp_int : IntegrableOn
      (fun x : Fin n → ℝ ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ ((β - n) * p'.toReal))
      (unitCube n a) volume := by
    have hcube_sub : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' unitCube n a ⊆
        Metric.ball 0 (Real.sqrt n + 1) := by
      rintro v ⟨x, hx, rfl⟩; rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ n := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hi := hx i; simp only [mem_Ioc, a] at hi
              rw [Real.norm_eq_abs, sq_abs]; nlinarith [hi.1, hi.2]
          _ = n := by simp
      linarith [Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ▸
        Real.sqrt_le_sqrt hsq]
    have h1 := (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n))
      (mu := volume) (R := Real.sqrt n + 1)
      (by simpa [finrank_euclideanSpace_fin] using hexp_gt)).mono_set hcube_sub
    rwa [← (PiLp.volume_preserving_toLp (Fin n)).integrableOn_comp_preimage
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding,
      preimage_image_eq _ (WithLp.toLp_injective 2)] at h1
  set M : ℝ := (2 : ℝ) ^ p'.toReal
  have hdom_int : IntegrableOn (fun x : Fin n → ℝ ↦ M * (C₁ ^ p'.toReal *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ ((β - n) * p'.toReal) + C₂ ^ p'.toReal))
      (unitCube n a) volume :=
    ((hcomp_int.const_mul (C₁ ^ p'.toReal)).add
      (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))).const_mul M
  have hfin : ∫⁻ x in unitCube n a,
      ‖periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle))‖ₑ ^ p'.toReal < ⊤ := by
    refine (lintegral_mono_ae (g := fun x ↦ ENNReal.ofReal (M * (C₁ ^ p'.toReal *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ ((β - n) * p'.toReal) + C₂ ^ p'.toReal)))
      ?_).trans_lt ?_
    · filter_upwards [ae_restrict_mem (measurableSet_unitCube n a),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Fin n → ℝ)))] with x hx hx0
      have hnn := periodicBesselKernel_nonneg n hα_pos (fun i ↦ (x i : UnitAddCircle))
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set u : ℝ := C₁ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (β - n)
      have hu_nn : 0 ≤ u := by positivity
      calc (periodicBesselKernel n α (fun i ↦ (x i : UnitAddCircle))) ^ p'.toReal
          ≤ (u + C₂) ^ p'.toReal := Real.rpow_le_rpow hnn (hpt x hx hx0) (by positivity)
        _ ≤ (2 * max u C₂) ^ p'.toReal := Real.rpow_le_rpow (by positivity)
              (by linarith [le_max_left u C₂, le_max_right u C₂]) (by positivity)
        _ = M * (max u C₂) ^ p'.toReal := Real.mul_rpow (by norm_num) (le_max_of_le_left hu_nn)
        _ ≤ M * (u ^ p'.toReal + C₂ ^ p'.toReal) := by
              gcongr; rcases le_total u C₂ with h | h
              · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
              · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
        _ = _ := by
              simp only [u, Real.mul_rpow hC₁.le (Real.rpow_nonneg (norm_nonneg _) _),
                ← Real.rpow_mul (norm_nonneg _)]
    · rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_lt_top
  exact hfin.ne

end PeriodicBesselKernel

/-! ### Inhomogeneous periodic Bessel potential operator on smooth torus functions -/

section BesselPotentialSmooth

private lemma norm_besselSymbol_le (n : ℕ) (s : ℝ) (k : Fin n → ℤ) :
    ‖(((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ)‖ ≤
      ((1 + (n : ℝ)) * (1 + ‖k‖) ^ 2) ^ (Nat.ceil (max (s / 2) 0)) := by
  have h1 : (1 : ℝ) ≤ 1 + besselFreqSq k := le_add_of_nonneg_right (besselFreqSq_nonneg k)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 + besselFreqSq k) ^ (s / 2)
      ≤ (1 + besselFreqSq k) ^ ((Nat.ceil (max (s / 2) 0) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 ((le_max_left _ _).trans (Nat.le_ceil _))
    _ = (1 + besselFreqSq k) ^ (Nat.ceil (max (s / 2) 0)) := Real.rpow_natCast _ _
    _ ≤ _ := by
        gcongr; nlinarith [besselFreqSq_le_mul_norm_sq k, norm_nonneg k, Nat.cast_nonneg (α := ℝ) n]

private lemma besselSymbol_mul_mFourierCoeff_bounded (n : ℕ) (s : ℝ)
    (f : smoothFunctions (Fin n)) (m : ℕ) :
    ∃ C : ℝ, ∀ k : Fin n → ℤ, ‖k‖ ^ m * ‖(((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k‖ ≤ C := by
  set M : ℕ := Nat.ceil (max (s / 2) 0)
  obtain ⟨B, hB⟩ := TauCeti.UnitAddTorus.exists_derivBound f.property (m + 2 * M)
  refine ⟨(1 + (n : ℝ)) ^ M * (2 ^ (m + 2 * M + 1) * B), fun k ↦ ?_⟩
  have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 f.property).of_le
      (WithTop.coe_le_coe.2 le_top)) hB k
  have hsym := norm_besselSymbol_le n s k; rw [mul_pow, ← pow_mul] at hsym
  calc ‖k‖ ^ m * ‖(((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
          mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k‖
      = ‖k‖ ^ m * ‖(((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ)‖ *
          ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k‖ := by rw [norm_mul, mul_assoc]
    _ ≤ (1 + ‖k‖) ^ m * ((1 + (n : ℝ)) ^ M * (1 + ‖k‖) ^ (2 * M)) *
          ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k‖ := by
        gcongr; exact le_add_of_nonneg_left zero_le_one
    _ = (1 + (n : ℝ)) ^ M *
          ((1 + ‖k‖) ^ (m + 2 * M) * ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k‖) := by
        rw [pow_add]; ring
    _ ≤ _ := by gcongr

private lemma summable_norm_besselSymbol_mul_mFourierCoeff (n : ℕ) (s : ℝ)
    (f : smoothFunctions (Fin n)) :
    Summable fun k : Fin n → ℤ ↦ ‖(((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k‖ := by
  set M : ℕ := Nat.ceil (max (s / 2) 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow f.property
      (R := 1) zero_le_one (2 * M)).mul_left ((1 + (n : ℝ)) ^ M))
  have hsym := norm_besselSymbol_le n s k; rw [mul_pow, ← pow_mul] at hsym; rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hsym (norm_nonneg _)).trans_eq (by ring)

private lemma summable_besselPotential_term (n : ℕ) (s : ℝ)
    (f : smoothFunctions (Fin n)) (z : UnitAddTorus (Fin n)) :
    Summable fun k : Fin n → ℤ ↦ (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k * mFourier k z :=
  Summable.of_norm <| by
    simpa [norm_mul, norm_mFourier_apply] using summable_norm_besselSymbol_mul_mFourierCoeff n s f

/-- The **inhomogeneous periodic Bessel potential operator** `J^s_per` of order `s ∈ ℝ` on smooth
functions on `UnitAddTorus (Fin n)`, multiplying the `k`-th Fourier coefficient by
`(1 + besselFreqSq k) ^ (s / 2)`. -/
def besselPotentialSmooth (n : ℕ) (s : ℝ) :
    smoothFunctions (Fin n) →ₗ[ℂ] smoothFunctions (Fin n) where
  toFun f :=
    ⟨fun z ↦ ∑' k : Fin n → ℤ, (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k * mFourier k z,
      by simpa only [smul_eq_mul] using
          TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded
            (besselSymbol_mul_mFourierCoeff_bounded n s f)⟩
  map_add' f g := by
    apply Subtype.ext; funext z; simp only [Submodule.coe_add, Pi.add_apply]
    have hcoeff := mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions f.property)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions g.property)
    rw [show (fun k : Fin n → ℤ ↦ (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
          mFourierCoeff ((f : UnitAddTorus (Fin n) → ℂ) + (g : UnitAddTorus (Fin n) → ℂ)) k *
          mFourier k z) = fun k ↦ (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
            mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k * mFourier k z +
          (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
            mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) k * mFourier k z from
      funext fun k ↦ by rw [hcoeff k]; ring]
    exact (summable_besselPotential_term n s f z).tsum_add (summable_besselPotential_term n s g z)
  map_smul' c f := by
    apply Subtype.ext; funext z
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mFourierCoeff_smul]
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

/-- Pointwise Fourier series formula for `UnitAddTorus.besselPotentialSmooth`. -/
theorem besselPotentialSmooth_apply (n : ℕ) (s : ℝ) (f : smoothFunctions (Fin n))
    (z : UnitAddTorus (Fin n)) :
    (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) z =
      ∑' k : Fin n → ℤ, (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k * mFourier k z := by rfl

/-- Applying `besselPotentialSmooth n s` multiplies the `k`-th Fourier coefficient by
`(1 + besselFreqSq k) ^ (s / 2)`. -/
@[simp]
theorem mFourierCoeff_besselPotentialSmooth (n : ℕ) (s : ℝ) (f : smoothFunctions (Fin n))
    (k : Fin n → ℤ) :
    mFourierCoeff (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) k =
      (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k := by
  rw [show (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) = fun z ↦ ∑' m : Fin n → ℤ,
      ((((1 + besselFreqSq m) ^ (s / 2) : ℝ) : ℂ) *
        mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m) • mFourier m z from
    funext fun z ↦ by simpa [smul_eq_mul] using besselPotentialSmooth_apply n s f z]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
    (summable_norm_besselSymbol_mul_mFourierCoeff n s f) k

private lemma smooth_eq_of_mFourierCoeff_eq {n : ℕ} {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ smoothFunctions (Fin n)) (hg : g ∈ smoothFunctions (Fin n))
    (h : ∀ k, mFourierCoeff f k = mFourierCoeff g k) : f = g :=
  ((TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hf).tsum_eq.symm.trans
    (tsum_congr fun k ↦ by rw [h k])).trans
    (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hg).tsum_eq

/-- The order-zero periodic Bessel potential operator is the identity. -/
@[simp]
theorem besselPotentialSmooth_zero (n : ℕ) : besselPotentialSmooth n 0 = LinearMap.id := by
  ext f : 1; apply Subtype.ext
  exact smooth_eq_of_mFourierCoeff_eq (besselPotentialSmooth n 0 f).property f.property
    fun k ↦ by simp

/-- Group property `J^s_per ∘ J^t_per = J^{s+t}_per` of the periodic Bessel potential operators. -/
@[simp]
theorem besselPotentialSmooth_comp (n : ℕ) (s t : ℝ) :
    besselPotentialSmooth n s ∘ₗ besselPotentialSmooth n t = besselPotentialSmooth n (s + t) := by
  ext f : 1; apply Subtype.ext
  refine smooth_eq_of_mFourierCoeff_eq
    (besselPotentialSmooth n s (besselPotentialSmooth n t f)).property
    (besselPotentialSmooth n (s + t) f).property fun k ↦ ?_
  simp only [LinearMap.comp_apply, mFourierCoeff_besselPotentialSmooth, ← mul_assoc,
    ← Complex.ofReal_mul]
  rw [← Real.rpow_add (by linarith [besselFreqSq_nonneg k]),
    show s / 2 + t / 2 = (s + t) / 2 by ring]

/-- Applied form of the group property `J^s_per (J^t_per f) = J^{s+t}_per f`. -/
@[simp]
theorem besselPotentialSmooth_apply_besselPotentialSmooth (n : ℕ) (s t : ℝ)
    (f : smoothFunctions (Fin n)) :
    besselPotentialSmooth n s (besselPotentialSmooth n t f) = besselPotentialSmooth n (s + t) f :=
  LinearMap.congr_fun (besselPotentialSmooth_comp n s t) f

/-- Action of `besselPotentialSmooth n s` on a Fourier monomial `mFourierSmooth k`. -/
@[simp]
theorem besselPotentialSmooth_mFourierSmooth (n : ℕ) (s : ℝ) (k : Fin n → ℤ) :
    besselPotentialSmooth n s (mFourierSmooth k) =
      (((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) • mFourierSmooth k := by
  classical
  apply Subtype.ext
  refine smooth_eq_of_mFourierCoeff_eq (besselPotentialSmooth n s _).property
    ((((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) • mFourierSmooth k).property fun m ↦ ?_
  simp only [mFourierCoeff_besselPotentialSmooth, TauCeti.UnitAddTorus.coe_mFourierSmooth,
    SetLike.val_smul, mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, smul_eq_mul]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [Pi.single_eq_of_ne hmk]

/-- **Convolution representation of negative-order periodic Bessel potentials.** For `α > 0` and
every smooth `f` on `UnitAddTorus (Fin n)`, `(J^{-α}_per f)(z) = ∫ G_α^per(z - y) f(y) dy`. -/
theorem besselPotentialSmooth_neg_eq_conv {n : ℕ} {α : ℝ} (hα : 0 < α)
    (f : smoothFunctions (Fin n)) (z : UnitAddTorus (Fin n)) :
    (besselPotentialSmooth n (-α) f : UnitAddTorus (Fin n) → ℂ) z =
      ∫ y : UnitAddTorus (Fin n),
        (periodicBesselKernel n α (z - y) : ℂ) * (f : UnitAddTorus (Fin n) → ℂ) y := by
  let ff : UnitAddTorus (Fin n) → ℂ := f
  have hK_int : Integrable (fun y : UnitAddTorus (Fin n) ↦
      (periodicBesselKernel n α (z - y) : ℂ)) volume :=
    (Measure.measurePreserving_sub_left volume z).integrable_comp_of_integrable
      (integrable_periodicBesselKernel n hα).ofReal
  have hterm_int (k : Fin n → ℤ) : Integrable (fun y ↦ (periodicBesselKernel n α (z - y) : ℂ) *
      (mFourierCoeff ff k * mFourier k y)) volume :=
    (hK_int.bdd_mul (continuous_const.mul (mFourier k).continuous).aestronglyMeasurable
      (c := ‖mFourierCoeff ff k‖) (.of_forall fun y ↦ by
        simp only [Pi.mul_apply, norm_mul, norm_mFourier_apply, mul_one, le_rfl])).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  have hnorm_eq (k : Fin n → ℤ) : ∫ y, ‖(periodicBesselKernel n α (z - y) : ℂ) *
      (mFourierCoeff ff k * mFourier k y)‖ = ‖mFourierCoeff ff k‖ := by
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (periodicBesselKernel_nonneg n hα _),
      norm_mFourier_apply, mul_one, mul_comm (periodicBesselKernel n α _), integral_const_mul,
      integral_sub_left_eq_self (periodicBesselKernel n α) volume z,
      integral_periodicBesselKernel n hα, mul_one]
  have hsum_f (y : UnitAddTorus (Fin n)) : ff y = ∑' k, mFourierCoeff ff k * mFourier k y := by
    simpa [smul_eq_mul] using
      ((TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier f.property).map
      (Pi.evalAddMonoidHom (fun _ ↦ ℂ) y) (continuous_apply y)).tsum_eq.symm
  have hterm_val (k : Fin n → ℤ) : ∫ y, (periodicBesselKernel n α (z - y) : ℂ) *
      (mFourierCoeff ff k * mFourier k y) =
      (((1 + besselFreqSq k) ^ (-α / 2) : ℝ) : ℂ) * mFourierCoeff ff k * mFourier k z := by
    rw [← integral_sub_left_eq_self _ volume z]
    simp_rw [sub_sub_cancel, mFourier_apply_sub,
      show ∀ w, (periodicBesselKernel n α w : ℂ) *
          (mFourierCoeff ff k * (mFourier k z * mFourier (-k) w)) =
        (mFourier (-k) w • (periodicBesselKernel n α w : ℂ)) * (mFourierCoeff ff k * mFourier k z)
        from fun w ↦ by rw [smul_eq_mul]; ring,
      integral_mul_const, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      mFourierCoeff_periodicBesselKernel n hα k, mul_assoc]
  rw [besselPotentialSmooth_apply]
  calc ∑' k, (((1 + besselFreqSq k) ^ (-α / 2) : ℝ) : ℂ) * mFourierCoeff ff k * mFourier k z
      = ∑' k, ∫ y, (periodicBesselKernel n α (z - y) : ℂ) * (mFourierCoeff ff k * mFourier k y) :=
        tsum_congr fun k ↦ (hterm_val k).symm
    _ = ∫ y, ∑' k, (periodicBesselKernel n α (z - y) : ℂ) * (mFourierCoeff ff k * mFourier k y) :=
        MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int
          (by simpa only [hnorm_eq, pow_zero, mul_one] using
            TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow f.property le_rfl 0)
    _ = _ := integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [tsum_mul_left, ← hsum_f y])

/-- **Young contraction for periodic Bessel potentials.** For `1 ≤ p ≤ ∞` and `t ≤ s`,
`‖J^t_per f‖_{L^p(𝕋^n)} ≤ ‖J^s_per f‖_{L^p(𝕋^n)}` for every smooth `f`. -/
theorem eLpNorm_besselPotentialSmooth_le_of_le {n : ℕ} {s t : ℝ} (hts : t ≤ s)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : smoothFunctions (Fin n)) :
    eLpNorm (besselPotentialSmooth n t f : UnitAddTorus (Fin n) → ℂ) p volume ≤
      eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume := by
  rcases hts.eq_or_lt with rfl | hlt
  · exact le_rfl
  set α : ℝ := s - t; have hα : 0 < α := sub_pos.2 hlt
  set g := besselPotentialSmooth n s f
  rw [show besselPotentialSmooth n t f = besselPotentialSmooth n (-α) g by
    rw [besselPotentialSmooth_apply_besselPotentialSmooth]; congr 1; dsimp only [α]; ring_nf]
  let K : UnitAddTorus (Fin n) → ℂ := fun z ↦ (periodicBesselKernel n α z : ℂ)
  have hconv : (besselPotentialSmooth n (-α) g : UnitAddTorus (Fin n) → ℂ) =
      K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g : UnitAddTorus (Fin n) → ℂ) := by
    funext z; rw [besselPotentialSmooth_neg_eq_conv hα g z, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply', K]
    rw [← integral_sub_left_eq_self _ volume z]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
  have hK_meas : AEStronglyMeasurable K volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_periodicBesselKernel n hα).aestronglyMeasurable
  have hK_norm : eLpNorm K 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_meas]
    simp_rw [show ∀ z, ‖K z‖ₑ = ENNReal.ofReal (periodicBesselKernel n α z) from fun z ↦ by
      rw [show ‖K z‖ₑ = ‖periodicBesselKernel n α z‖ₑ from Complex.ofRealLI.eNorm_map _]
      exact Real.eNorm_eq_ofReal (periodicBesselKernel_nonneg n hα z)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_periodicBesselKernel n hα)
        (.of_forall (periodicBesselKernel_nonneg n hα)),
      integral_periodicBesselKernel n hα, ENNReal.ofReal_one]
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  rw [hconv]
  calc eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g : UnitAddTorus (Fin n) → ℂ)) p volume
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm K 1 volume *
          eLpNorm (g : UnitAddTorus (Fin n) → ℂ) p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ) hK_meas
          (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions g.property).aestronglyMeasurable
            hp
    _ ≤ 1 * 1 * eLpNorm (g : UnitAddTorus (Fin n) → ℂ) p volume := by rw [hK_norm]; gcongr
    _ = _ := by rw [one_mul, one_mul]

end BesselPotentialSmooth

/-! ### Supercritical `L^∞` and multidimensional periodic Bessel–Sobolev embeddings -/

section PeriodicSobolevEmbedding

/-- **Pointwise supercritical Sobolev bound (extended-norm form).** For `1 < p < ∞` and
`s > n / p`, there exists `C : ℝ≥0` such that `‖f z‖ₑ ≤ C * ‖J^s_per f‖_{L^p(𝕋^n)}` for every
smooth `f` and every `z : UnitAddTorus (Fin n)`. -/
theorem exists_enorm_le_besselPotentialSmooth (n : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {s : ℝ} (hs : (n : ℝ) / p.toReal < s) :
    ∃ C : ℝ≥0, ∀ (f : smoothFunctions (Fin n)) (z : UnitAddTorus (Fin n)),
      ‖(f : UnitAddTorus (Fin n) → ℂ) z‖ₑ ≤
        C * eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg n) hp_pos.le) hs
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : p.HolderConjugate p' := ENNReal.HolderConjugate.inv_one_sub_inv' hp.le
  have hK := memLp_periodicBesselKernel_of_gt n hp hp_top hs hpq
  refine ⟨(eLpNorm (periodicBesselKernel n s) p' volume).toNNReal, fun f z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK.eLpNorm_lt_top.ne]
  set g := besselPotentialSmooth n s f; let gf : UnitAddTorus (Fin n) → ℂ := g
  have hfg : f = besselPotentialSmooth n (-s) g := by
    rw [besselPotentialSmooth_apply_besselPotentialSmooth, neg_add_cancel,
      besselPotentialSmooth_zero, LinearMap.id_apply]
  have hKz_meas : AEStronglyMeasurable (fun y ↦ periodicBesselKernel n s (z - y)) volume :=
    ((measurable_periodicBesselKernel n hs_pos).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable gf volume :=
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions g.property).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun y ↦ ‖periodicBesselKernel n s (z - y)‖ₑ * ‖gf y‖ₑ) volume :=
    (hKz_meas.eNorm.mul hg_meas.eNorm).aestronglyMeasurable
  have : ENNReal.HolderTriple p' p 1 := hpq.symm
  calc ‖(f : UnitAddTorus (Fin n) → ℂ) z‖ₑ
      = ‖∫ y, (periodicBesselKernel n s (z - y) : ℂ) * gf y‖ₑ := by
        rw [hfg, besselPotentialSmooth_neg_eq_conv hs_pos g z]
    _ ≤ ∫⁻ y, ‖periodicBesselKernel n s (z - y)‖ₑ * ‖gf y‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ by
          rw [eNorm_mul, show ‖(periodicBesselKernel n s (z - y) : ℂ)‖ₑ =
            ‖periodicBesselKernel n s (z - y)‖ₑ from Complex.ofRealLI.eNorm_map _])
    _ = eLpNorm (fun y ↦ ‖periodicBesselKernel n s (z - y)‖ₑ * ‖gf y‖ₑ) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hm]; simp
    _ ≤ 1 * eLpNorm (fun y ↦ periodicBesselKernel n s (z - y)) p' volume * eLpNorm gf p volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ₑ * ‖b‖ₑ) 1
          (fun ha hb ↦ (ha.eNorm.mul hb.eNorm).aestronglyMeasurable) hKz_meas hg_meas
          (.of_forall fun _ ↦ by simp)
    _ = _ := by
        rw [one_mul, show (fun y ↦ periodicBesselKernel n s (z - y)) =
            periodicBesselKernel n s ∘ fun y ↦ z - y from rfl,
          eLpNorm_comp_measurePreserving
            (measurable_periodicBesselKernel n hs_pos).aestronglyMeasurable
            (Measure.measurePreserving_sub_left volume z)]

/-- **Pointwise supercritical Sobolev bound (real-norm form).** For `1 < p < ∞` and `s > n / p`,
there exists `C : ℝ≥0` such that `‖f z‖ ≤ C * (‖J^s_per f‖_{L^p(𝕋^n)}).toReal` for every smooth
`f` and every `z : UnitAddTorus (Fin n)`. -/
theorem exists_norm_le_besselPotentialSmooth (n : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {s : ℝ} (hs : (n : ℝ) / p.toReal < s) :
    ∃ C : ℝ≥0, ∀ (f : smoothFunctions (Fin n)) (z : UnitAddTorus (Fin n)),
      ‖(f : UnitAddTorus (Fin n) → ℂ) z‖ ≤
        C * (eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume).toReal := by
  obtain ⟨C, hC⟩ := exists_enorm_le_besselPotentialSmooth n hp hp_top hs
  refine ⟨C, fun f z ↦ ?_⟩
  have hg_lt : eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume < ⊤ :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (besselPotentialSmooth n s f).property).memLp_of_hasCompactSupport
      (.of_compactSpace _)).eLpNorm_lt_top
  simpa [ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg_lt.ne) (hC f z)

/-- **Supercritical `L^∞` periodic Bessel–Sobolev embedding.** For `1 < p < ∞` and `s > n / p`,
there exists `C : ℝ≥0` such that `‖f‖_{L^∞(𝕋^n)} ≤ C * ‖J^s_per f‖_{L^p(𝕋^n)}` for every
smooth `f`. -/
theorem exists_eLpNorm_top_le_besselPotentialSmooth (n : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {s : ℝ} (hs : (n : ℝ) / p.toReal < s) :
    ∃ C : ℝ≥0, ∀ f : smoothFunctions (Fin n), eLpNorm (f : UnitAddTorus (Fin n) → ℂ) ∞ volume ≤
      C * eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume := by
  obtain ⟨C, hC⟩ := exists_enorm_le_besselPotentialSmooth n hp hp_top hs
  refine ⟨C, fun f ↦ ?_⟩
  rw [eLpNorm_exponent_top
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions f.property).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall (hC f))

private lemma eLpNorm_unitAddTorus_eq {n : ℕ} {E : Type*} [TopologicalSpace E] [ENormedAddMonoid E]
    (u : UnitAddTorus (Fin n) → E) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (a : Fin n → ℝ)
    (hu : AEStronglyMeasurable u volume)
    (hu_lift : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ u (fun i ↦ (x i : UnitAddCircle)))
      (volume.restrict (unitCube n a))) :
    eLpNorm u q volume = eLpNorm (fun x : Fin n → ℝ ↦ u (fun i ↦ (x i : UnitAddCircle))) q
      (volume.restrict (unitCube n a)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hu_lift, lintegral_unitAddTorus_eq _ a]

private lemma mp_toLp_unitCube (n : ℕ) (a : Fin n → ℝ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (volume.restrict (unitCube n a))
      (volume.restrict ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        unitCube n a)) := by
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' unitCube n a)
  rwa [preimage_image_eq _ (WithLp.toLp_injective 2)] at hmp

private lemma continuous_lift_torus {n : ℕ} (g : smoothFunctions (Fin n)) :
    Continuous fun y : Fin n → ℝ ↦
      (g : UnitAddTorus (Fin n) → ℂ) (fun i ↦ (y i : UnitAddCircle)) :=
  (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions g.property).comp
    (continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i))

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Multidimensional periodic Bessel–Sobolev embedding.** For any dimension `n : ℕ`, finite
exponents `1 < p, q < ∞`, and orders `s, t : ℝ` satisfying either `p ≤ q` with
`s - n / p ≥ t - n / q` or `q ≤ p` with `t ≤ s`, there exists `C : ℝ≥0` such that
`‖J^t_per f‖_{L^q(𝕋^n)} ≤ C * ‖J^s_per f‖_{L^p(𝕋^n)}` for every smooth `f`. -/
theorem exists_eLpNorm_besselPotentialSmooth_le_of_embedding (n : ℕ) {p q : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (h : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ (q ≤ p ∧ t ≤ s)) :
    ∃ C : ℝ≥0, ∀ f : smoothFunctions (Fin n),
      eLpNorm (besselPotentialSmooth n t f : UnitAddTorus (Fin n) → ℂ) q volume ≤
        C * eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume := by
  rcases h with ⟨hpq, hst⟩ | ⟨hqp, hts⟩
  swap
  · exact ⟨1, fun f ↦ by
      rw [ENNReal.coe_one, one_mul]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hqp).trans
        (eLpNorm_besselPotentialSmooth_le_of_le hts hp.le f)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun f ↦ ?_⟩; rw [ENNReal.coe_one, one_mul]
    have hid (r : ℝ) : besselPotentialSmooth 0 r = LinearMap.id := by
      ext u : 1; apply Subtype.ext
      refine smooth_eq_of_mFourierCoeff_eq (besselPotentialSmooth 0 r u).property u.property
        fun k ↦ by simp [besselFreqSq_def]
    have hconst : (f : UnitAddTorus (Fin 0) → ℂ) = fun _ ↦ (f : UnitAddTorus (Fin 0) → ℂ) 0 :=
      funext fun z ↦ congrArg (f : UnitAddTorus (Fin 0) → ℂ) (Subsingleton.elim z 0)
    rw [hid t, hid s]; simp only [LinearMap.id_apply]
    rw [hconst, eLpNorm_const _ (zero_lt_one.trans hq).ne' (NeZero.ne volume),
      eLpNorm_const _ (zero_lt_one.trans hp).ne' (NeZero.ne volume)]; simp
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · exact ⟨1, fun f ↦ by
      rw [ENNReal.coe_one, one_mul]
      exact eLpNorm_besselPotentialSmooth_le_of_le (by linarith) hp.le f⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq_r : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq
  have hpq_r : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set α : ℝ := (n : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)
  have hα_pos : 0 < α := mul_pos hn_pos (sub_pos.2 (inv_strictAnti₀ (by linarith) hpq_r))
  have hα_lt : α < n := by
    nlinarith [inv_lt_one_of_one_lt₀ hp_r, inv_pos.2 (show 0 < q.toReal by linarith)]
  have hts_α : t + α ≤ s := by
    have : α = (n : ℝ) / p.toReal - (n : ℝ) / q.toReal := by simp only [α, div_eq_mul_inv]; ring
    linarith
  obtain ⟨C_R, hC_R, hriesz⟩ := exists_besselKernel_le_riesz hα_pos hα_lt
  obtain ⟨C_exp, hC_exp, hexp⟩ := exists_besselKernel_le_exp n hα_pos
  set p₀ : ℝ≥0 := p.toNNReal; set q₀ : ℝ≥0 := q.toNNReal
  have hp₀_eq : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hq₀_eq : (q₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
  have h_scal : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - α / Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; change q.toReal⁻¹ = p.toReal⁻¹ - α / n
    dsimp only [α]; field_simp [hn_pos.ne']; ring
  obtain ⟨C_HLS, hHLS⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) volume hα_pos
    (by exact_mod_cast (hp₀_eq.symm ▸ hp) : 1 < p₀) h_scal
  set S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-1 : ℤ) 1
  set C_far : ℝ := C_exp * ∑' ℓ : Fin n → ℤ, Real.exp (-(1 / 2 : ℝ) * ‖ℓ‖)
  set C : ℝ≥0 := (S.card : ℝ≥0) * Real.toNNReal C_R * C_HLS + Real.toNNReal C_far
  refine ⟨C, fun f ↦ ?_⟩
  set g := besselPotentialSmooth n (t + α) f; let gf : UnitAddTorus (Fin n) → ℂ := g
  have hg_le : eLpNorm gf p volume ≤
      eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume :=
    eLpNorm_besselPotentialSmooth_le_of_le hts_α hp.le f
  rw [show besselPotentialSmooth n t f = besselPotentialSmooth n (-α) g by
    rw [besselPotentialSmooth_apply_besselPotentialSmooth]; congr 1; ring_nf]
  set a : Fin n → ℝ := fun _ ↦ -(1 / 2 : ℝ); set Q : Set (Fin n → ℝ) := unitCube n a
  set Q_E : Set (EuclideanSpace ℝ (Fin n)) := (WithLp.toLp 2) '' Q
  have hQ_E : MeasurableSet Q_E := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    |>.measurableSet_image.2 (measurableSet_unitCube n a)
  have hmp_Q := mp_toLp_unitCube n a
  have hQ_ne : volume.restrict Q ≠ 0 := fun h ↦ by
    have := congrArg (· univ) h; simp [Q, volume_unitCube] at this
  let toT (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i ↦ (x i : UnitAddCircle)
  let sh (x : Fin n → ℝ) (ℓ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (x + fun i ↦ (ℓ i : ℝ))
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let CR := ENNReal.ofReal C_R; let Cf := ENNReal.ofReal C_far
  set G_Q : EuclideanSpace ℝ (Fin n) → ℂ := Q_E.indicator fun v ↦ gf (toT v.ofLp)
  have hcont_E : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ gf (toT v.ofLp) :=
    (continuous_lift_torus g).comp (PiLp.continuous_ofLp 2 _)
  have hG_Q_norm : eLpNorm G_Q p volume = eLpNorm gf p volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ_E.nullMeasurableSet,
      ← eLpNorm_comp_measurePreserving hcont_E.aestronglyMeasurable hmp_Q,
      eLpNorm_unitAddTorus_eq gf hp0 hp_top a
        (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions g.property).aestronglyMeasurable
        (continuous_lift_torus g).aestronglyMeasurable]; rfl
  have hpt : ∀ x ∈ Q, ‖(besselPotentialSmooth n (-α) g : UnitAddTorus (Fin n) → ℂ) (toT x)‖ₑ ≤
      (∑ ℓ ∈ S, CR * rieszPotential volume α G_Q (sh x ℓ)) + Cf * eLpNorm gf p volume := by
    intro x hx
    rw [besselPotentialSmooth_neg_eq_conv hα_pos g]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hrew : ∫⁻ y, ‖(periodicBesselKernel n α (toT x - y) : ℂ) * gf y‖ₑ =
        ∫⁻ y in Q, ENNReal.ofReal (periodicBesselKernel n α (toT (x - y))) * ‖gf (toT y)‖ₑ := by
      rw [lintegral_unitAddTorus_eq _ a]
      refine setLIntegral_congr_fun (measurableSet_unitCube n a) fun y _ ↦ ?_
      rw [eNorm_mul, show ‖(periodicBesselKernel n α _ : ℂ)‖ₑ =
            ‖periodicBesselKernel n α _‖ₑ from Complex.ofRealLI.eNorm_map _,
        show toT x - toT y = toT (x - y) by ext i; simp [toT],
        Real.eNorm_eq_ofReal (periodicBesselKernel_nonneg n hα_pos _)]
    rw [hrew]
    have hker : ∀ y ∈ Q, ENNReal.ofReal (periodicBesselKernel n α (toT (x - y))) ≤
        (∑ ℓ ∈ S, CR * ‖sh x ℓ - WithLp.toLp 2 y‖ₑ ^ (α - d)) + Cf := fun y hy ↦ by
      have hsum := summable_besselKernel_add_int hα_pos (x - y)
      rw [periodicBesselKernel_coe]
      change ENNReal.ofReal (∑' ℓ : Fin n → ℤ, besselKernel α (sh (x - y) ℓ)) ≤ _
      rw [← hsum.sum_add_tsum_subtype_compl S,
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ TauCeti.besselKernel_nonneg hα_pos _)
          (tsum_nonneg fun _ ↦ TauCeti.besselKernel_nonneg hα_pos _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ TauCeti.besselKernel_nonneg hα_pos _]
      refine add_le_add (Finset.sum_le_sum fun ℓ _ ↦ ?_) (ENNReal.ofReal_le_ofReal ?_)
      · set v := sh (x - y) ℓ
        rw [show sh x ℓ - WithLp.toLp 2 y = v by
            apply WithLp.ofLp_injective 2; funext i; simp [v, sh]; ring,
          show (d : ℝ) = n from by simp [d]]
        rcases eq_or_ne v 0 with hv0 | hv0
        · rw [hv0, eNorm_zero, ENNReal.zero_rpow_of_neg (by linarith),
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_R).ne']; exact le_top
        · calc ENNReal.ofReal (besselKernel α v)
              ≤ ENNReal.ofReal (C_R * ‖v‖ ^ (α - n)) := ENNReal.ofReal_le_ofReal (hriesz v hv0)
            _ = CR * ‖v‖ₑ ^ (α - n) := by
                rw [ENNReal.ofReal_mul hC_R.le, ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hv0),
                  ofReal_norm]
      · have hxy : ‖x - y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
          have hxi := hx i; have hyi := hy i; simp only [mem_Ioc, a] at hxi hyi
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
        exact tail_besselKernel_le hα_pos hC_exp hexp S (x - y) fun ℓ hℓ ↦ by
          simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hℓ
          obtain ⟨i, hi⟩ := hℓ
          have hge2 : (2 : ℤ) ≤ |ℓ i| := by
            rcases (by omega : ℓ i ≤ -2 ∨ 2 ≤ ℓ i) with h1 | h1
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_nonneg (by omega)]; omega
          have hℓ2 : (2 : ℝ) ≤ ‖ℓ‖ := (by exact_mod_cast hge2 : (2 : ℝ) ≤ |(ℓ i : ℝ)|).trans
            (by simpa [Int.norm_eq_abs] using norm_le_pi_norm ℓ i)
          exact ⟨by linarith, by linarith⟩
    have hriesz_term (ℓ : Fin n → ℤ) : ∫⁻ y in Q, CR * ‖sh x ℓ - WithLp.toLp 2 y‖ₑ ^ (α - d) *
        ‖gf (toT y)‖ₑ = CR * rieszPotential volume α G_Q (sh x ℓ) := by
      simp_rw [mul_assoc]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        TauCeti.rieszPotential_def]; congr 1
      have hind (v : EuclideanSpace ℝ (Fin n)) : Q_E.indicator (fun v ↦ ‖sh x ℓ - v‖ₑ ^ (α - d) *
          ‖gf (toT v.ofLp)‖ₑ) v = ‖sh x ℓ - v‖ₑ ^ (α - d) * ‖G_Q v‖ₑ := by
        by_cases hv : v ∈ Q_E <;> simp [G_Q, hv]
      rw [← lintegral_congr hind, lintegral_indicator hQ_E,
        ← hmp_Q.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    have hfar_term : ∫⁻ y in Q, Cf * ‖gf (toT y)‖ₑ ≤ Cf * eLpNorm gf p volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
      rw [show ∫⁻ y in Q, ‖gf (toT y)‖ₑ = ∫⁻ z, ‖gf z‖ₑ from
        (lintegral_unitAddTorus_eq (fun z ↦ ‖gf z‖ₑ) a).symm,
        ← eLpNorm_one_eq_lintegral_eNorm
          (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions g.property).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le hp.le
    have hm_far : Measurable fun y : Fin n → ℝ ↦ Cf * ‖gf (toT y)‖ₑ :=
      measurable_const.mul (continuous_lift_torus g).measurable.eNorm
    have hm_term (ℓ : Fin n → ℤ) : Measurable fun y : Fin n → ℝ ↦
        CR * ‖sh x ℓ - WithLp.toLp 2 y‖ₑ ^ (α - d) * ‖gf (toT y)‖ₑ :=
      (measurable_const.mul (((measurable_const.sub
        (PiLp.continuous_toLp 2 _).measurable).eNorm).pow_const _)).mul
        (continuous_lift_torus g).measurable.eNorm
    calc ∫⁻ y in Q, ENNReal.ofReal (periodicBesselKernel n α (toT (x - y))) * ‖gf (toT y)‖ₑ
        ≤ ∫⁻ y in Q, ((∑ ℓ ∈ S, CR * ‖sh x ℓ - WithLp.toLp 2 y‖ₑ ^ (α - d)) + Cf) * ‖gf (toT y)‖ₑ :=
          lintegral_mono_ae ((ae_restrict_mem (measurableSet_unitCube n a)).mono fun y hy ↦ by
            gcongr; exact hker y hy)
      _ = (∑ ℓ ∈ S, ∫⁻ y in Q, CR * ‖sh x ℓ - WithLp.toLp 2 y‖ₑ ^ (α - d) * ‖gf (toT y)‖ₑ) +
          ∫⁻ y in Q, Cf * ‖gf (toT y)‖ₑ := by
          simp_rw [add_mul, Finset.sum_mul]
          rw [lintegral_add_right _ hm_far, lintegral_finset_sum_meas S fun ℓ _ ↦ hm_term ℓ]
      _ ≤ _ := add_le_add (le_of_eq (Finset.sum_congr rfl fun ℓ _ ↦ hriesz_term ℓ)) hfar_term
  have hterm_Lq (ℓ : Fin n → ℤ) : eLpNorm (fun x ↦ CR * rieszPotential volume α G_Q (sh x ℓ)) q
      (volume.restrict Q) ≤ (Real.toNNReal C_R : ℝ≥0∞) * C_HLS * eLpNorm gf p volume := by
    have hR_meas : AEStronglyMeasurable (rieszPotential volume α G_Q) volume :=
      (TauCeti.aemeasurable_rieszPotential
        ((hcont_E.measurable.indicator hQ_E).eNorm.aemeasurable)).aestronglyMeasurable
    have htr_meas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin n) ↦
        rieszPotential volume α G_Q (v + WithLp.toLp 2 fun i ↦ (ℓ i : ℝ))) (volume.restrict Q_E) :=
      (hR_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume _).quasiMeasurePreserving).restrict
    calc eLpNorm (fun x ↦ CR * rieszPotential volume α G_Q (sh x ℓ)) q (volume.restrict Q)
        = CR * eLpNorm (fun x ↦ rieszPotential volume α G_Q
            (WithLp.toLp 2 x + WithLp.toLp 2 fun i ↦ (ℓ i : ℝ))) q (volume.restrict Q) := by
          rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hq)]; rfl
      _ = CR * eLpNorm (fun v : EuclideanSpace ℝ (Fin n) ↦ rieszPotential volume α G_Q
            (v + WithLp.toLp 2 fun i ↦ (ℓ i : ℝ))) q (volume.restrict Q_E) :=
          congrArg (CR * ·) (eLpNorm_comp_measurePreserving htr_meas hmp_Q)
      _ ≤ CR * eLpNorm (fun v : EuclideanSpace ℝ (Fin n) ↦ rieszPotential volume α G_Q
            (v + WithLp.toLp 2 fun i ↦ (ℓ i : ℝ))) q volume := by
          gcongr; exact Measure.restrict_le_self
      _ = CR * eLpNorm (rieszPotential volume α G_Q) q volume := congrArg (CR * ·)
            (eLpNorm_comp_measurePreserving hR_meas (measurePreserving_add_right volume _))
      _ ≤ CR * (C_HLS * eLpNorm G_Q p volume) := by
          gcongr; simpa only [hp₀_eq, hq₀_eq] using hHLS G_Q
      _ = _ := by rw [hG_Q_norm, mul_assoc]; rfl
  let u := besselPotentialSmooth n (-α) g
  have hlift_meas : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ (u : UnitAddTorus (Fin n) → ℂ)
      (toT x)) (volume.restrict Q) := (continuous_lift_torus u).aestronglyMeasurable
  calc eLpNorm (u : UnitAddTorus (Fin n) → ℂ) q volume
      = eLpNorm (fun x ↦ (u : UnitAddTorus (Fin n) → ℂ) (toT x)) q (volume.restrict Q) :=
        eLpNorm_unitAddTorus_eq _ hq0 hq_top a
          (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions u.property).aestronglyMeasurable
          hlift_meas
    _ ≤ eLpNorm (fun x ↦ (∑ ℓ ∈ S, CR * rieszPotential volume α G_Q (sh x ℓ)) +
          Cf * eLpNorm gf p volume) q (volume.restrict Q) :=
        eLpNorm_mono_eNorm_ae hlift_meas ((ae_restrict_mem (measurableSet_unitCube n a)).mono
          fun x hx ↦ by simpa only [eNorm_eq_self] using hpt x hx)
    _ ≤ eLpNorm (∑ ℓ ∈ S, fun x ↦ CR * rieszPotential volume α G_Q (sh x ℓ)) q (volume.restrict Q) +
        eLpNorm (fun _ : Fin n → ℝ ↦ Cf * eLpNorm gf p volume) q (volume.restrict Q) := by
        rw [show (fun x ↦ (∑ ℓ ∈ S, CR * rieszPotential volume α G_Q (sh x ℓ)) +
            Cf * eLpNorm gf p volume) = (∑ ℓ ∈ S, fun x ↦ CR * rieszPotential volume α G_Q (sh x ℓ))
            + fun _ : Fin n → ℝ ↦ Cf * eLpNorm gf p volume from by
          funext x; simp [Pi.add_apply, Finset.sum_apply]]
        exact eLpNorm_add_le hq.le
    _ ≤ (∑ ℓ ∈ S, eLpNorm (fun x ↦ CR * rieszPotential volume α G_Q (sh x ℓ)) q (volume.restrict Q))
        + Cf * eLpNorm gf p volume := by
        refine add_le_add (eLpNorm_sum_le hq.le) ?_
        rw [eLpNorm_const _ hq0 hQ_ne, Measure.restrict_apply_univ, volume_unitCube,
          ENNReal.one_rpow, mul_one, eNorm_eq_self]
    _ ≤ (∑ _ℓ ∈ S, (Real.toNNReal C_R : ℝ≥0∞) * C_HLS * eLpNorm gf p volume) +
        (Real.toNNReal C_far : ℝ≥0∞) * eLpNorm gf p volume :=
        add_le_add (Finset.sum_le_sum fun ℓ _ ↦ hterm_Lq ℓ) le_rfl
    _ = C * eLpNorm gf p volume := by
        simp only [C, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_add, ENNReal.coe_mul,
          ENNReal.coe_natCast, add_mul, mul_assoc]
    _ ≤ C * eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)

end PeriodicSobolevEmbedding

/-! ### Concrete non-vacuity witnesses -/

section NonVacuity

/-- Exact `L^p` norm of `J^s_per` applied to any Fourier monomial `mFourierSmooth k`:
`‖J^s_per (mFourierSmooth k)‖_{L^p(𝕋^n)} = (1 + besselFreqSq k) ^ (s / 2)` for every `p ≠ 0`. -/
theorem eLpNorm_besselPotentialSmooth_mFourierSmooth (n : ℕ) (s : ℝ) (k : Fin n → ℤ)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (besselPotentialSmooth n s (mFourierSmooth k) : UnitAddTorus (Fin n) → ℂ) p volume =
      ENNReal.ofReal ((1 + besselFreqSq k) ^ (s / 2)) := by
  rw [besselPotentialSmooth_mFourierSmooth]
  have h1 : 0 < 1 + besselFreqSq k := by linarith [besselFreqSq_nonneg k]
  have hm1 : eLpNorm (mFourier k : UnitAddTorus (Fin n) → ℂ) p volume = 1 := by
    rw [eLpNorm_congr_eNorm_ae (mFourier k).continuous.aestronglyMeasurable
        (aestronglyMeasurable_const (b := (1 : ℂ))) (.of_forall fun z ↦ by
          rw [← ofReal_norm, norm_mFourier_apply, ENNReal.ofReal_one, eNorm_one]),
      eLpNorm_const (1 : ℂ) hp (NeZero.ne volume), measure_univ, ENNReal.one_rpow, mul_one,
      eNorm_one]
  rw [SetLike.val_smul, TauCeti.UnitAddTorus.coe_mFourierSmooth, eLpNorm_const_smul, hm1, mul_one,
    show ‖(((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ)‖ₑ = ‖(1 + besselFreqSq k) ^ (s / 2)‖ₑ from
      Complex.ofRealLI.eNorm_map _,
    Real.eNorm_eq_ofReal (by positivity)]

/-- Concrete one-dimensional witness: `J^s_per` scales the `k`-th Fourier monomial on
`UnitAddTorus (Fin 1)` by the exact eigenvalue `(1 + k²) ^ (s / 2)`. -/
theorem besselPotentialSmooth_one_mFourierSmooth (s : ℝ) (k : ℤ) :
    besselPotentialSmooth 1 s (mFourierSmooth (fun _ : Fin 1 ↦ k)) =
      (((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) : ℂ) • mFourierSmooth (fun _ : Fin 1 ↦ k) := by
  simp [besselFreqSq_def]

/-- Non-vacuity witness: on `UnitAddTorus (Fin 1)`, `J^s_per` applied to any Fourier mode has
strictly positive `L^p` norm for every `p ≠ 0`. -/
theorem eLpNorm_besselPotentialSmooth_one_mFourierSmooth_pos (s : ℝ) (k : ℤ)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < eLpNorm (besselPotentialSmooth 1 s (mFourierSmooth (fun _ : Fin 1 ↦ k)) :
        UnitAddTorus (Fin 1) → ℂ) p volume := by
  rw [eLpNorm_besselPotentialSmooth_mFourierSmooth 1 s (fun _ : Fin 1 ↦ k) hp]
  exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
    (by linarith [besselFreqSq_nonneg (fun _ : Fin 1 ↦ k)]) _)

end NonVacuity

end UnitAddTorus
