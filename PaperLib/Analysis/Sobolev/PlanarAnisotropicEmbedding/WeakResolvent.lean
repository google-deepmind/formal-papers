module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.GeneralizedLizorkin
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.LpEmbedding

import PaperLib.Analysis.StokesOseenExterior.BinaryDerivCalculus
import PaperLib.Analysis.StokesOseenExterior.LizorkinMultiplier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Nonlinearity Integrability and Weak Resolvent Representation for KP-II

Weak nonlinearity integrability, cross-exponent multiplier consistency, and weak resolvent
representation for stationary planar KP-II solutions on `E₂ := EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `PlanarKP.integrable_nl_mul`, `PlanarKP.integrable_nl_mul_val`,
  `PlanarKP.continuous_integral_nl_mul_val`
* `PlanarKP.kpResolventLowPart`, `PlanarKP.kpResolventHighPart`,
  `PlanarKP.memLp_kpResolventLowPart`, `PlanarKP.memLp_kpResolventHighPart_six_fifths`,
  `PlanarKP.memLp_kpResolventHighPart_div`
* `FourierMultiplier.realEuclideanLpMultiplierCLM_ae_eq_of_memLp`
* `PlanarKP.val_ae_eq_kpEmbedSym0_add_of_weak`

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
namespace PlanarKP
open Filter FourierMultiplier FourierTransform MeasureTheory Metric Set TauCeti.PlanarKPEnergy
  Topology
open TauCeti (PlanarKPEnergy)
open scoped ComplexInnerProductSpace ContDiff Convolution ENNReal InnerProductSpace Laplacian
  LineDeriv NNReal Real SchwartzMap
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local instance instFactOneLeOfRealSixFifths : Fact (1 ≤ ENNReal.ofReal (6 / 5 : ℝ)) :=
  ⟨by norm_num⟩

local instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

local instance instFactOneLeOfRealSix : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

private lemma memLp_two_of_memLp_ofReal (f : Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂)) :
    MemLp (f : E₂ → ℝ) 2 volume := by simpa using Lp.memLp f

private def castLpRealTwoFun (f : Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂)) :
    Lp ℝ 2 (volume : Measure E₂) :=
  (memLp_two_of_memLp_ofReal f).toLp f

private lemma castLpRealTwoFun_add (f g : Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂)) :
    castLpRealTwoFun (f + g) = castLpRealTwoFun f + castLpRealTwoFun g := Lp.ext <| by
  filter_upwards [(memLp_two_of_memLp_ofReal (f + g)).coeFn_toLp,
    (memLp_two_of_memLp_ofReal f).coeFn_toLp, (memLp_two_of_memLp_ofReal g).coeFn_toLp,
    Lp.coeFn_add f g, Lp.coeFn_add (castLpRealTwoFun f) (castLpRealTwoFun g)] with z h1 h2 h3 ha hb
  dsimp only [castLpRealTwoFun] at hb ⊢; simp only [Pi.add_apply] at ha hb ⊢
  rw [h1, ha, hb, h2, h3]

private lemma castLpRealTwoFun_smul (c : ℝ) (f : Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂)) :
    castLpRealTwoFun (c • f) = c • castLpRealTwoFun f := Lp.ext <| by
  filter_upwards [(memLp_two_of_memLp_ofReal (c • f)).coeFn_toLp,
    (memLp_two_of_memLp_ofReal f).coeFn_toLp, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (castLpRealTwoFun f)] with z h1 h2 ha hb
  dsimp only [castLpRealTwoFun] at hb ⊢; simp only [Pi.smul_apply, smul_eq_mul] at ha hb ⊢
  rw [h1, ha, hb, h2]

private lemma norm_castLpRealTwoFun (f : Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂)) :
    ‖castLpRealTwoFun f‖ ≤ 1 * ‖f‖ := by
  have he : eLpNorm (castLpRealTwoFun f : E₂ → ℝ) 2 volume =
      eLpNorm (f : E₂ → ℝ) (ENNReal.ofReal 2) volume :=
    (eLpNorm_congr_ae (memLp_two_of_memLp_ofReal f).coeFn_toLp).trans
      (by congr 1; exact (ENNReal.ofReal_ofNat (n := 2)).symm)
  rw [one_mul, Lp.norm_def, Lp.norm_def, he]

private def castLpRealTwo :
    Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂) →L[ℝ] Lp ℝ 2 (volume : Measure E₂) :=
  LinearMap.mkContinuous
    { toFun := castLpRealTwoFun
      map_add' := castLpRealTwoFun_add
      map_smul' := castLpRealTwoFun_smul } 1 norm_castLpRealTwoFun

private lemma coeFn_castLpRealTwo (f : Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂)) :
    (castLpRealTwo f : E₂ → ℝ) =ᵐ[volume] f :=
  (memLp_two_of_memLp_ofReal f).coeFn_toLp
section NonlinearityAndConsistency

private lemma holderTriple_div_sub_one {r : ℝ} (hr : 2 < r) :
    ENNReal.HolderTriple (ENNReal.ofReal (r / (r - 1))) (ENNReal.ofReal r) 1 := ⟨by
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have hsum : (r / (r - 1))⁻¹ + r⁻¹ = 1 := by
    rw [inv_div]; field_simp [hr_pos.ne']; ring
  rw [← ENNReal.ofReal_inv_of_pos (div_pos hr_pos hr1_pos),
    ← ENNReal.ofReal_inv_of_pos hr_pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one, hsum, ENNReal.ofReal_one]⟩

private lemma memLp_abs_rpow_sub_one {r : ℝ} (hr2 : 2 < r) (hr6 : r < 6) (u : PlanarKPEnergy) :
    MemLp (fun z : E₂ ↦ |u.val z| ^ (r - 1)) (ENNReal.ofReal (r / (r - 1))) volume := by
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have hexp : 0 < r / (r - 1) := div_pos hr_pos hr1_pos
  have hu := memLp_val_of_two_le_le_six hr2.le hr6.le u
  have hmeas : AEStronglyMeasurable (fun z : E₂ ↦ |u.val z| ^ (r - 1)) volume :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hr1_pos.le)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u.val)
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hexp)
    ENNReal.ofReal_ne_top hmeas).2 ?_
  rw [ENNReal.toReal_ofReal hexp.le]
  have heq : (fun z : E₂ ↦ ‖|u.val z| ^ (r - 1)‖ₑ ^ (r / (r - 1))) =
      fun z : E₂ ↦ ‖u.val z‖ₑ ^ r := funext fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr1_pos.le,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hr1_pos.ne', ← Real.eNorm_eq_ofReal_abs]
  rw [heq]
  simpa [ENNReal.toReal_ofReal hr_pos.le] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hr_pos)
      ENNReal.ofReal_ne_top hu.eLpNorm_lt_top

/-- General $L^1$ integrability of `f (u.val z) * w z` against any `w ∈ L^q ∩ L^p` under
subcritical growth bounds $2 < q \le p < 6$. -/
lemma integrable_nl_mul (u : PlanarKPEnergy) {w : E₂ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hwq : MemLp w (ENNReal.ofReal q) volume) (hwp : MemLp w (ENNReal.ofReal p) volume) :
    Integrable (fun z : E₂ ↦ f (u.val z) * w z) volume := by
  have hmeas_fw : AEStronglyMeasurable (fun z : E₂ ↦ f (u.val z) * w z) volume :=
    (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.val)).mul hwq.aestronglyMeasurable
  have hint_r : ∀ {r : ℝ}, 2 < r → r < 6 → MemLp w (ENNReal.ofReal r) volume →
      Integrable (fun z : E₂ ↦ |u.val z| ^ (r - 1) * |w z|) volume := fun {r} hr2 hr6 hwr ↦ by
    have : ENNReal.HolderTriple (ENNReal.ofReal (r / (r - 1))) (ENNReal.ofReal r) 1 :=
      holderTriple_div_sub_one hr2
    exact memLp_one_iff_integrable.1
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (memLp_abs_rpow_sub_one hr2 hr6 u) hwr.abs)
  refine (((hint_r hq (hqp.trans_lt hp) hwq).add (hint_r (hq.trans_le hqp) hp hwp)).const_mul
    C_f).mono' hmeas_fw (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  calc |f (u.val z)| * |w z|
      ≤ C_f * (|u.val z| ^ (q - 1) + |u.val z| ^ (p - 1)) * |w z| :=
        mul_le_mul_of_nonneg_right (hfb (u.val z)) (abs_nonneg _)
    _ = C_f * (|u.val z| ^ (q - 1) * |w z| + |u.val z| ^ (p - 1) * |w z|) := by ring

/-- For any `u v : PlanarKPEnergy` and subcritical continuous nonlinearity `f` ($2 < q \le p < 6$),
`z ↦ f (u.val z) * v.val z` lies in $L^1(\mathbb{R}^2)$. -/
theorem integrable_nl_mul_val (u v : PlanarKPEnergy) {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    Integrable (fun z : E₂ ↦ f (u.val z) * v.val z) volume :=
  integrable_nl_mul u hf hq hqp hp hfb
    (memLp_val_of_two_le_le_six hq.le (hqp.trans_lt hp).le v)
    (memLp_val_of_two_le_le_six (hq.trans_le hqp).le hp.le v)

/-- Continuity of the nonlinear functional `v ↦ ∫ z, f (u.val z) * v.val z` on
`PlanarKPEnergy` under subcritical growth bounds $2 < q \le p < 6$. -/
theorem continuous_integral_nl_mul_val (u : PlanarKPEnergy) {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    Continuous (fun v : PlanarKPEnergy ↦ ∫ z : E₂, f (u.val z) * v.val z) := by
  let L : PlanarKPEnergy →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ z : E₂, f (u.val z) * v.val z
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun z : E₂ ↦ f (u.val z) * (v₁ + v₂).val z) =ᵐ[volume]
            fun z : E₂ ↦ f (u.val z) * v₁.val z + f (u.val z) * v₂.val z :=
          (Lp.coeFn_add v₁.val v₂.val).mono fun z hz ↦ by
            dsimp only; rw [val_add, hz, Pi.add_apply]; ring
        rw [integral_congr_ae hae, integral_add (integrable_nl_mul_val u v₁ hf hq hqp hp hfb)
          (integrable_nl_mul_val u v₂ hf hq hqp hp hfb)]
      map_smul' := fun c v ↦ by
        have hae : (fun z : E₂ ↦ f (u.val z) * (c • v).val z) =ᵐ[volume]
            fun z : E₂ ↦ c * (f (u.val z) * v.val z) :=
          (Lp.coeFn_smul c v.val).mono fun z hz ↦ by
            dsimp only; rw [val_smul, hz, Pi.smul_apply, smul_eq_mul]; ring
        rw [RingHom.id_apply, integral_congr_ae hae, integral_const_mul, smul_eq_mul] }
  have hr_bd : ∀ {r : ℝ}, 2 < r → r < 6 → ∃ Cr ≥ 0, ∀ v : PlanarKPEnergy,
      Integrable (fun z : E₂ ↦ |u.val z| ^ (r - 1) * |v.val z|) volume ∧
        ∫ z : E₂, |u.val z| ^ (r - 1) * |v.val z| ≤ Cr * ‖v‖ := by
    intro r hr2 hr6
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
    have : Fact (1 ≤ ENNReal.ofReal (r / (r - 1))) :=
      ⟨ENNReal.one_le_ofReal.2 (by rw [le_div_iff₀ (by linarith)]; linarith)⟩
    have : ENNReal.HolderConjugate (ENNReal.ofReal (r / (r - 1))) (ENNReal.ofReal r) :=
      holderTriple_div_sub_one hr2
    have hmem_u := memLp_abs_rpow_sub_one hr2 hr6 u
    let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure E₂)
      (ENNReal.ofReal (r / (r - 1))) (ENNReal.ofReal r)
    obtain ⟨Cr0, hCr0, hCr_bd⟩ := exists_norm_toLpCLM_le r hr2.le hr6.le
    refine ⟨‖P‖ * ‖hmem_u.toLp _‖ * Cr0, by positivity, fun v ↦ ?_⟩
    have hmem_v := memLp_val_of_two_le_le_six hr2.le hr6.le v
    refine ⟨memLp_one_iff_integrable.1
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hmem_u hmem_v.abs), ?_⟩
    have hP_eq : ∫ z : E₂, |u.val z| ^ (r - 1) * |v.val z| =
        P (hmem_u.toLp _) (hmem_v.abs.toLp _) := by
      rw [ContinuousLinearMap.lpPairing_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [hmem_u.coeFn_toLp, hmem_v.abs.coeFn_toLp] with z h1 h2; simp [h1, h2]
    have hnorm_abs : ‖hmem_v.abs.toLp _‖ ≤ Cr0 * ‖v‖ := by
      have hnorm_eq : ‖hmem_v.abs.toLp (fun z ↦ |v.val z|)‖ = ‖toLpCLM r hr2.le hr6.le v‖ := by
        simp only [Lp.norm_def, toLpCLM_apply]; congr 1
        exact (eLpNorm_congr_ae hmem_v.abs.coeFn_toLp).trans
          ((eLpNorm_congr_norm_ae hmem_v.abs.aestronglyMeasurable hmem_v.aestronglyMeasurable
            (.of_forall fun _ ↦ by simp)).trans (eLpNorm_congr_ae hmem_v.coeFn_toLp.symm))
      exact hnorm_eq ▸ hCr_bd v
    rw [hP_eq]
    calc P (hmem_u.toLp _) (hmem_v.abs.toLp _) ≤ ‖P (hmem_u.toLp _) (hmem_v.abs.toLp _)‖ :=
          le_abs_self _
      _ ≤ ‖P (hmem_u.toLp _)‖ * ‖hmem_v.abs.toLp _‖ := (P _).le_opNorm _
      _ ≤ (‖P‖ * ‖hmem_u.toLp _‖) * (Cr0 * ‖v‖) :=
          mul_le_mul (P.le_opNorm _) hnorm_abs (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨Aq, _, hAq⟩ := hr_bd hq (hqp.trans_lt hp)
  obtain ⟨Ap, _, hAp⟩ := hr_bd (hq.trans_le hqp) hp
  refine (L.mkContinuous (C_f * (Aq + Ap)) fun v ↦ ?_).continuous
  obtain ⟨hiq, hq1⟩ := hAq v; obtain ⟨hip, hp1⟩ := hAp v
  have hmono : ∫ z : E₂, |f (u.val z) * v.val z| ≤
      ∫ z : E₂, C_f * (|u.val z| ^ (q - 1) * |v.val z| + |u.val z| ^ (p - 1) * |v.val z|) := by
    refine integral_mono ((integrable_nl_mul_val u v hf hq hqp hp hfb).norm)
      ((hiq.add hip).const_mul C_f) fun z ↦ ?_
    rw [abs_mul]
    calc _ ≤ C_f * (|u.val z| ^ (q - 1) + |u.val z| ^ (p - 1)) * |v.val z| :=
          mul_le_mul_of_nonneg_right (hfb (u.val z)) (abs_nonneg _)
      _ = _ := by ring
  calc ‖L v‖ = |∫ z : E₂, f (u.val z) * v.val z| := Real.norm_eq_abs _
    _ ≤ ∫ z : E₂, |f (u.val z) * v.val z| := abs_integral_le_integral_abs
    _ ≤ C_f * ((∫ z : E₂, |u.val z| ^ (q - 1) * |v.val z|) +
          ∫ z : E₂, |u.val z| ^ (p - 1) * |v.val z|) := by
        simpa [integral_const_mul, integral_add hiq hip] using hmono
    _ ≤ C_f * (Aq * ‖v‖ + Ap * ‖v‖) := by gcongr
    _ = C_f * (Aq + Ap) * ‖v‖ := by ring

/-- Low-amplitude $L^2$ part of the right-hand side $g(z) = (1 + \lambda) u(z) + f(u(z))$,
cutting $f(u)$ to $\{z \mid |u(z)| \le 1\}$. -/
def kpResolventLowPart (lambda_ : ℝ) (f : ℝ → ℝ) (u : PlanarKPEnergy) (z : E₂) : ℝ :=
  (1 + lambda_) * u.val z + ({w : E₂ | |u.val w| ≤ 1}).indicator (fun w ↦ f (u.val w)) z

/-- Definitional unfolding of `kpResolventLowPart`. -/
lemma kpResolventLowPart_def (lambda_ : ℝ) (f : ℝ → ℝ) (u : PlanarKPEnergy) (z : E₂) :
    kpResolventLowPart lambda_ f u z =
      (1 + lambda_) * u.val z +
        ({w : E₂ | |u.val w| ≤ 1}).indicator (fun w ↦ f (u.val w)) z := by rfl

/-- High-amplitude $L^{6/5} \cap L^{6/(p-1)}$ part of $g(z) = (1 + \lambda) u(z) + f(u(z))$,
cutting $f(u)$ to $\{z \mid |u(z)| > 1\}$. -/
def kpResolventHighPart (f : ℝ → ℝ) (u : PlanarKPEnergy) (z : E₂) : ℝ :=
  ({w : E₂ | |u.val w| ≤ 1}ᶜ).indicator (fun w ↦ f (u.val w)) z

/-- Definitional unfolding of `kpResolventHighPart`. -/
lemma kpResolventHighPart_def (f : ℝ → ℝ) (u : PlanarKPEnergy) (z : E₂) :
    kpResolventHighPart f u z =
      ({w : E₂ | |u.val w| ≤ 1}ᶜ).indicator (fun w ↦ f (u.val w)) z := by rfl

/-- Exact decomposition `kpResolventLowPart + kpResolventHighPart`
equals `(1 + lambda_) * u.val + f ∘ u.val`. -/
lemma kpResolventLowPart_add_highPart (lambda_ : ℝ) (f : ℝ → ℝ) (u : PlanarKPEnergy) (z : E₂) :
    kpResolventLowPart lambda_ f u z + kpResolventHighPart f u z =
      (1 + lambda_) * u.val z + f (u.val z) := by
  by_cases hz : |u.val z| ≤ 1 <;> simp [kpResolventLowPart_def, kpResolventHighPart_def, hz]

private lemma measurableSet_abs_val_le_one (u : PlanarKPEnergy) :
    MeasurableSet {w : E₂ | |u.val w| ≤ 1} :=
  measurableSet_le (Lp.stronglyMeasurable u.val).measurable.norm measurable_const

lemma memLp_kpResolventLowPart_of_memLp (lambda_ : ℝ) (u : PlanarKPEnergy) {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f r : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hur : MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal r) volume) :
    MemLp (kpResolventLowPart lambda_ f u) (ENNReal.ofReal r) volume := by
  have hmem_ind : MemLp (({w : E₂ | |u.val w| ≤ 1}).indicator (fun w ↦ f (u.val w)))
      (ENNReal.ofReal r) volume := by
    refine (hur.abs.const_mul (2 * C_f)).mono
      ((hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.val)).indicator
        (measurableSet_abs_val_le_one u)) (.of_forall fun z ↦ ?_)
    by_cases hz : |u.val z| ≤ 1
    · rw [indicator_of_mem hz, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * C_f), Pi.abs_apply, abs_abs]
      have hq_le : |u.val z| ^ (q - 1) ≤ |u.val z| := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hz zero_le_one (by linarith)
      have hp_le : |u.val z| ^ (p - 1) ≤ |u.val z| := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hz zero_le_one (by linarith)
      calc _ ≤ C_f * (|u.val z| ^ (q - 1) + |u.val z| ^ (p - 1)) := hfb _
        _ ≤ C_f * (|u.val z| + |u.val z|) := by gcongr
        _ = 2 * C_f * |u.val z| := by ring
    · rw [indicator_of_notMem hz, norm_zero]; positivity
  exact ((hur.const_mul (1 + lambda_)).add hmem_ind).ae_eq
    (.of_forall fun z ↦ by simp [kpResolventLowPart_def])

/-- The low-amplitude part `kpResolventLowPart` lies in $L^2(\mathbb{R}^2)$. -/
theorem memLp_kpResolventLowPart (lambda_ : ℝ) (u : PlanarKPEnergy) {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    MemLp (kpResolventLowPart lambda_ f u) (ENNReal.ofReal 2) volume :=
  memLp_kpResolventLowPart_of_memLp lambda_ u hf hq hqp hC hfb (by simpa using Lp.memLp u.val)

lemma memLp_kpResolventHighPart_of_le (u : PlanarKPEnergy) {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f r s : ℝ} (hqp : q ≤ p) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hr : 0 < r) (hs : 0 < s) (hrs : (p - 1) * r ≤ s)
    (hus : MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal s) volume) :
    MemLp (kpResolventHighPart f u) (ENNReal.ofReal r) volume := by
  have hmeas : AEStronglyMeasurable (kpResolventHighPart f u) volume :=
    (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.val)).indicator
      (measurableSet_abs_val_le_one u).compl
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hr)
    ENNReal.ofReal_ne_top hmeas).2 ?_
  rw [ENNReal.toReal_ofReal hr.le]
  have hint_s : Integrable (fun z : E₂ ↦ (2 * C_f) ^ r * ‖u.val z‖ ^ s) volume :=
    (show Integrable (fun z : E₂ ↦ ‖u.val z‖ ^ s) volume by
      simpa [ENNReal.toReal_ofReal hs.le] using (integrable_norm_rpow_iff
        (Lp.aestronglyMeasurable u.val) (ENNReal.ofReal_ne_zero_iff.2 hs)
        ENNReal.ofReal_ne_top).mpr hus).const_mul ((2 * C_f) ^ r)
  have hbound : ∫⁻ z : E₂, ‖kpResolventHighPart f u z‖ₑ ^ r ≤
      ∫⁻ z : E₂, ENNReal.ofReal ((2 * C_f) ^ r * ‖u.val z‖ ^ s) := by
    refine lintegral_mono fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
    refine ENNReal.ofReal_le_ofReal ?_; rw [kpResolventHighPart_def]
    by_cases hz : z ∈ {w : E₂ | |u.val w| ≤ 1}ᶜ
    · have hgt : 1 ≤ |u.val z| := le_of_not_ge hz; rw [indicator_of_mem hz]
      have hq_le : |u.val z| ^ (q - 1) ≤ |u.val z| ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_le hgt (by linarith)
      have hpt : |f (u.val z)| ≤ 2 * C_f * |u.val z| ^ (p - 1) := by
        calc _ ≤ C_f * (|u.val z| ^ (q - 1) + |u.val z| ^ (p - 1)) := hfb _
          _ ≤ C_f * (|u.val z| ^ (p - 1) + |u.val z| ^ (p - 1)) := by gcongr
          _ = 2 * C_f * |u.val z| ^ (p - 1) := by ring
      calc _ ≤ (2 * C_f * |u.val z| ^ (p - 1)) ^ r := Real.rpow_le_rpow (abs_nonneg _) hpt hr.le
        _ = (2 * C_f) ^ r * |u.val z| ^ ((p - 1) * r) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _)]
        _ ≤ (2 * C_f) ^ r * ‖u.val z‖ ^ s := by
            gcongr; simpa [Real.norm_eq_abs] using Real.rpow_le_rpow_of_exponent_le hgt hrs
    · rw [indicator_of_notMem hz, abs_zero, Real.zero_rpow hr.ne']; positivity
  exact hbound.trans_lt (by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top)

/-- The high-amplitude part `kpResolventHighPart` lies in $L^{6/5}(\mathbb{R}^2)$. -/
theorem memLp_kpResolventHighPart_six_fifths (u : PlanarKPEnergy) {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    MemLp (kpResolventHighPart f u) (ENNReal.ofReal (6 / 5)) volume :=
  memLp_kpResolventHighPart_of_le u hf hqp hC hfb (by norm_num) (by norm_num) (by linarith)
    (memLp_val_of_two_le_le_six (by norm_num) le_rfl u)

/-- The high-amplitude part `kpResolventHighPart` lies in $L^{6/(p-1)}(\mathbb{R}^2)$. -/
theorem memLp_kpResolventHighPart_div (u : PlanarKPEnergy) {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    MemLp (kpResolventHighPart f u) (ENNReal.ofReal (6 / (p - 1))) volume :=
  memLp_kpResolventHighPart_of_le u hf hqp hC hfb (div_pos (by norm_num) (by linarith))
    (by norm_num) (by rw [mul_div_cancel₀ _ (by linarith)])
    (memLp_val_of_two_le_le_six (by norm_num) le_rfl u)

private lemma exists_seq_schwartz_tendsto_two_lp {r₁ r₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r₁)] [Fact (1 ≤ ENNReal.ofReal r₂)]
    {h : E₂ → ℂ} (h₁ : MemLp h (ENNReal.ofReal r₁) volume)
    (h₂ : MemLp h (ENNReal.ofReal r₂) volume) :
    ∃ ψ : ℕ → 𝓢(E₂, ℂ),
      Tendsto (fun n ↦ (ψ n).toLp (ENNReal.ofReal r₁) volume) atTop (𝓝 (h₁.toLp h)) ∧
      Tendsto (fun n ↦ (ψ n).toLp (ENNReal.ofReal r₂) volume) atTop (𝓝 (h₂.toLp h)) := by
  let hk : ℕ → E₂ → ℂ := fun k ↦ (ball (0 : E₂) (k : ℝ)).indicator h
  have hk_meas (k : ℕ) : AEStronglyMeasurable (hk k) volume :=
    h₁.aestronglyMeasurable.indicator measurableSet_ball
  have hk_bd (k : ℕ) : ∀ᵐ z : E₂, ‖hk k z - h z‖ₑ ≤ (1 : ℝ≥0) * ‖h z‖ₑ := .of_forall fun z ↦ by
    rw [ENNReal.coe_one, one_mul]; by_cases hz : z ∈ ball (0 : E₂) (k : ℝ) <;> simp [hk, hz]
  have hk_lim : ∀ᵐ z : E₂, Tendsto (fun k : ℕ ↦ hk k z) atTop (𝓝 (h z)) := .of_forall fun z ↦ by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ‖z‖
    exact eventually_atTop.2 ⟨K, fun k hk_ge ↦
      (indicator_of_mem (mem_ball_zero_iff.2 (hK.trans_le (by exact_mod_cast hk_ge))) h).symm⟩
  have hk_mem (r : ℝ) (hr : MemLp h (ENNReal.ofReal r) volume) (k : ℕ) :
      MemLp (hk k) (ENNReal.ofReal r) volume := hr.mono (hk_meas k) (.of_forall fun z ↦ by
    by_cases hz : z ∈ ball (0 : E₂) (k : ℝ) <;> simp [hk, hz])
  have hlim₁ := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) ENNReal.ofReal_ne_top
    (Eventually.of_forall hk_meas) h₁ (Eventually.of_forall hk_bd) hk_lim
  have hlim₂ := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) ENNReal.ofReal_ne_top
    (Eventually.of_forall hk_meas) h₂ (Eventually.of_forall hk_bd) hk_lim
  let ρ : ℕ → ContDiffBump (0 : E₂) := fun j ↦ ContDiffBump.shrinking one_pos j
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E₂)) one_pos
  have happrox : ∀ n : ℕ, ∃ ψ : 𝓢(E₂, ℂ),
      eLpNorm ((ψ : E₂ → ℂ) - h) (ENNReal.ofReal r₁) volume < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ∧
      eLpNorm ((ψ : E₂ → ℂ) - h) (ENNReal.ofReal r₂) volume < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
    intro n; set δ : ℝ := (n + 1 : ℝ)⁻¹ / 2
    have hδ : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨K₁, hK₁⟩ := (hlim₁.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    obtain ⟨K₂, hK₂⟩ := (hlim₂.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    let k := max K₁ K₂
    obtain ⟨J₁, hJ₁⟩ := ((TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume)
      (p := ENNReal.ofReal r₁) ENNReal.ofReal_ne_top hρ (hk_mem r₁ h₁ k)).eventually
      (gt_mem_nhds hδ)).exists_forall_of_atTop
    obtain ⟨J₂, hJ₂⟩ := ((TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume)
      (p := ENNReal.ofReal r₂) ENNReal.ofReal_ne_top hρ (hk_mem r₂ h₂ k)).eventually
      (gt_mem_nhds hδ)).exists_forall_of_atTop
    let j := max J₁ J₂
    let φ : E₂ → ℂ := (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hk k
    have hk_cs : HasCompactSupport (hk k) := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E₂) k) fun _ hz ↦ ball_subset_closedBall
        (Set.support_indicator_subset hz)
    have hφ_cd : ContDiff ℝ ∞ φ := (ρ j).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_infty.2 fun m ↦ (ρ j).contDiff_normed (n := m))
      ((hk_mem r₁ h₁ k).locallyIntegrable (Fact.out : 1 ≤ ENNReal.ofReal r₁))
    have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E₂) (ρ j).rOut).add hk_cs.isCompact)
      (subset_tsupport φ |>.trans (ρ j).tsupport_normed_convolution_subset)
    let ψ : 𝓢(E₂, ℂ) := hφ_cs.toSchwartzMap hφ_cd
    have hψ_coe : (ψ : E₂ → ℂ) = φ := funext (hφ_cs.toSchwartzMap_toFun hφ_cd)
    have htri (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr : MemLp h (ENNReal.ofReal r) volume) :
        eLpNorm ((ψ : E₂ → ℂ) - h) (ENNReal.ofReal r) volume ≤
          eLpNorm (φ - hk k) (ENNReal.ofReal r) volume +
            eLpNorm (hk k - h) (ENNReal.ofReal r) volume := by
      rw [hψ_coe, show φ - h = (φ - hk k) + (hk k - h) by ext z; simp]
      exact eLpNorm_add_le Fact.out
    refine ⟨ψ, (htri r₁ h₁).trans_lt ?_, (htri r₂ h₂).trans_lt ?_⟩
    · exact (ENNReal.add_lt_add (hJ₁ j (le_max_left _ _)) (hK₁ k (le_max_left _ _))).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
    · exact (ENNReal.add_lt_add (hJ₂ j (le_max_right _ _)) (hK₂ k (le_max_right _ _))).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
  choose ψ hψ using happrox
  have htend_lp : ∀ (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr : MemLp h (ENNReal.ofReal r) volume),
      (∀ n : ℕ, eLpNorm ((ψ n : E₂ → ℂ) - h) (ENNReal.ofReal r) volume <
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) →
      Tendsto (fun n ↦ (ψ n).toLp (ENNReal.ofReal r) volume) atTop (𝓝 (hr.toLp h)) := by
    intro r _ hr hbd
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hlim_zero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_zero
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hsub : eLpNorm (⇑((ψ n).toLp (ENNReal.ofReal r) volume) - ⇑(hr.toLp h))
        (ENNReal.ofReal r) volume = eLpNorm ((ψ n : E₂ → ℂ) - h) (ENNReal.ofReal r) volume :=
      eLpNorm_congr_ae <| by
        filter_upwards [(ψ n).coeFn_toLp (p := ENNReal.ofReal r) (zero_lt_one.trans_le Fact.out).ne'
            volume, hr.coeFn_toLp] with z h1 h2
        dsimp only [Pi.sub_apply]
        rw [h1, h2]
    exact hsub.trans_le (hbd n).le
  exact ⟨ψ, htend_lp r₁ h₁ (fun n ↦ (hψ n).1), htend_lp r₂ h₂ (fun n ↦ (hψ n).2)⟩

private lemma euclideanLpMultiplierCLM_ae_eq_of_memLp {r₁ s₁ C₁ r₂ s₂ C₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r₁)] [Fact (1 ≤ ENNReal.ofReal s₁)]
    [Fact (1 ≤ ENNReal.ofReal r₂)] [Fact (1 ≤ ENNReal.ofReal s₂)]
    {m : E₂ → ℂ} (hm₁ : TauCeti.PDE.IsEuclideanLpMultiplier 2 r₁ s₁ C₁ m)
    (hm₂ : TauCeti.PDE.IsEuclideanLpMultiplier 2 r₂ s₂ C₂ m)
    {h : E₂ → ℂ} (h₁ : MemLp h (ENNReal.ofReal r₁) volume)
    (h₂ : MemLp h (ENNReal.ofReal r₂) volume) :
    (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₁ (h₁.toLp h) : E₂ → ℂ) =ᵐ[volume]
      (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂ (h₂.toLp h) : E₂ → ℂ) := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_seq_schwartz_tendsto_two_lp h₁ h₂
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp (((PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM
      hm₁).continuous.tendsto _).comp hψ₁)).congr_left fun n ↦
        PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp hm₁ (ψ n))
    ((tendstoInMeasure_of_tendsto_Lp (((PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM
      hm₂).continuous.tendsto _).comp hψ₂)).congr_left fun n ↦
        PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp hm₂ (ψ n))

end NonlinearityAndConsistency
end PlanarKP
namespace FourierMultiplier
open MeasureTheory
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
/-- Cross-exponent a.e. consistency for `realEuclideanLpMultiplierCLM` on Hermitian symbols. -/
lemma realEuclideanLpMultiplierCLM_ae_eq_of_memLp {r₁ s₁ C₁ r₂ s₂ C₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r₁)] [Fact (1 ≤ ENNReal.ofReal s₁)]
    [Fact (1 ≤ ENNReal.ofReal r₂)] [Fact (1 ≤ ENNReal.ofReal s₂)]
    {m : E₂ → ℂ} (hm_sym : ∀ ξ, m (-ξ) = star (m ξ))
    (hm₁ : TauCeti.PDE.IsEuclideanLpMultiplier 2 r₁ s₁ C₁ m)
    (hm₂ : TauCeti.PDE.IsEuclideanLpMultiplier 2 r₂ s₂ C₂ m)
    {h : E₂ → ℝ} (h₁ : MemLp h (ENNReal.ofReal r₁) volume)
    (h₂ : MemLp h (ENNReal.ofReal r₂) volume) :
    (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₁ (h₁.toLp h) : E₂ → ℝ) =ᵐ[volume]
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (h₂.toLp h) : E₂ → ℝ) := by
  let hC : E₂ → ℂ := fun z ↦ (h z : ℂ)
  have hC₁ : MemLp hC (ENNReal.ofReal r₁) volume := Complex.ofRealCLM.comp_memLp' h₁
  have hC₂ : MemLp hC (ENNReal.ofReal r₂) volume := Complex.ofRealCLM.comp_memLp' h₂
  have hcast (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr : MemLp h (ENNReal.ofReal r) volume)
      (hCr : MemLp hC (ENNReal.ofReal r) volume) :
      Complex.ofRealCLM.compLpL (ENNReal.ofReal r) volume (hr.toLp h) = hCr.toLp hC := Lp.ext <| by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (hr.toLp h),
      hr.coeFn_toLp, hCr.coeFn_toLp] with z h1 h2 h3; rw [h1, h2, h3]; rfl
  have hAE := PlanarKP.euclideanLpMultiplierCLM_ae_eq_of_memLp hm₁ hm₂ hC₁ hC₂
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₁ (h₁.toLp h)),
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (h₂.toLp h)), hAE]
      with z hz₁ hz₂ hzC
  apply Complex.ofReal_injective
  have hL : ((PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₁ (h₁.toLp h) z : ℝ) : ℂ) =
      (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₁ (hC₁.toLp hC) : E₂ → ℂ) z := by
    rw [← Complex.ofRealCLM_apply, ← hz₁,
      PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM hm₁ hm_sym,
      hcast r₁ h₁ hC₁]
  have hR : ((PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (h₂.toLp h) z : ℝ) : ℂ) =
      (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂ (hC₂.toLp hC) : E₂ → ℂ) z := by
    rw [← Complex.ofRealCLM_apply, ← hz₂,
      PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM hm₂ hm_sym,
      hcast r₂ h₂ hC₂]
  rw [hL, hzC, hR]
end FourierMultiplier
namespace PlanarKP
open Filter FourierMultiplier FourierTransform MeasureTheory Metric Set TauCeti.PlanarKPEnergy
  Topology
open TauCeti (PlanarKPEnergy)
open scoped ComplexInnerProductSpace ContDiff Convolution ENNReal InnerProductSpace Laplacian
  LineDeriv NNReal Real SchwartzMap
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local instance instFactOneLeOfRealSixFifths2 : Fact (1 ≤ ENNReal.ofReal (6 / 5 : ℝ)) :=
  ⟨by norm_num⟩

local instance instFactOneLeOfRealTwo2 : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

local instance instFactOneLeOfRealSix2 : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

section WeakResolventRepresentation

open PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding

private lemma volume_coord_zero_eq_zero : (volume : Measure E₂) {ξ : E₂ | ξ 0 = 0} = 0 :=
  Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap) fun htop ↦ by
      have : e₀ ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap :=
        htop ▸ Submodule.mem_top
      simp at this

private lemma kpEmbedSym0_memLp_top :
    MemLp anisotropicEmbedSym0 ∞ (volume : Measure E₂) :=
  memLp_top_of_bound measurable_anisotropicEmbedSym0.aestronglyMeasurable 1
    (.of_forall norm_anisotropicEmbedSym0_le)

private def kpCutBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def kpHalfBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def kpChi (ε t : ℝ) : ℝ := 1 - kpCutBump (ε⁻¹ * t)

private lemma kpChi_nonneg (ε t : ℝ) : 0 ≤ kpChi ε t := sub_nonneg.2 kpCutBump.le_one

private lemma kpChi_le_one (ε t : ℝ) : kpChi ε t ≤ 1 := sub_le_self 1 kpCutBump.nonneg

private lemma kpChi_zero_of_abs_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : |t| ≤ ε) :
    kpChi ε t = 0 := by
  have hmem : ε⁻¹ * t ∈ closedBall (0 : ℝ) kpCutBump.rIn := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hε)]
    exact (mul_le_mul_of_nonneg_left ht (inv_pos.2 hε).le).trans_eq (inv_mul_cancel₀ hε.ne')
  rw [kpChi, kpCutBump.one_of_mem_closedBall hmem, sub_self]

private lemma kpChi_one_of_le_abs {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 2 * ε ≤ |t|) :
    kpChi ε t = 1 := by
  have hnot : ε⁻¹ * t ∉ Function.support (kpCutBump : ℝ → ℝ) := by
    rw [kpCutBump.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.2 hε), not_lt]
    calc (2 : ℝ) = ε⁻¹ * (2 * ε) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * |t| := by gcongr
  rw [kpChi, Function.notMem_support.1 hnot, sub_zero]

private lemma exists_kpChi_deriv_bound :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ t : ℝ, |t * deriv (kpChi ε) t| ≤ C₁ := by
  have hcd : ContDiff ℝ ∞ (kpCutBump : ℝ → ℝ) := kpCutBump.contDiff
  have hd_cs : HasCompactSupport (deriv (kpCutBump : ℝ → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 2) fun _ hs ↦
      (tsupport_deriv_subset.trans (by rw [kpCutBump.tsupport_eq]; rfl)) (subset_tsupport _ hs)
  obtain ⟨s₀, hs₀⟩ := (hcd.continuous_deriv (by simp)).abs.exists_forall_ge_of_hasCompactSupport
    hd_cs.abs
  set M₁ : ℝ := |deriv (kpCutBump : ℝ → ℝ) s₀|
  refine ⟨max 1 (2 * M₁), le_max_left _ _, fun {ε} hε t ↦ ?_⟩
  have hderiv : deriv (kpChi ε) t = -ε⁻¹ * deriv (kpCutBump : ℝ → ℝ) (ε⁻¹ * t) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ ε⁻¹ * x) ε⁻¹ t := by
      simpa using (hasDerivAt_id t).const_mul ε⁻¹
    have hd := (((hcd.differentiable (by simp) (ε⁻¹ * t)).hasDerivAt.comp t hlin).const_sub
      1).deriv
    dsimp only [Function.comp_def] at hd
    rw [show (fun x ↦ 1 - kpCutBump (ε⁻¹ * x)) = kpChi ε from rfl] at hd
    rw [hd]; ring
  rw [hderiv]
  by_cases ht : |t| ≤ 2 * ε
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hε)]
    calc |t| * (ε⁻¹ * |deriv (kpCutBump : ℝ → ℝ) (ε⁻¹ * t)|)
        ≤ (2 * ε) * (ε⁻¹ * M₁) := by gcongr; exact hs₀ (ε⁻¹ * t)
      _ = 2 * M₁ := by field_simp [hε.ne']
      _ ≤ max 1 (2 * M₁) := le_max_right _ _
  · push Not at ht
    have hnot : ε⁻¹ * t ∉ tsupport (kpCutBump : ℝ → ℝ) := by
      rw [kpCutBump.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 hε)]
      change ¬ε⁻¹ * |t| ≤ 2
      rw [not_le]; calc (2 : ℝ) = ε⁻¹ * (2 * ε) := by field_simp [hε.ne']
        _ < ε⁻¹ * |t| := by gcongr
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h), mul_zero,
      mul_zero, abs_zero]
    positivity

private lemma hasDerivAt_shift_coord_loc (j : Fin 2) {f : E₂ → ℂ} {ξ : E₂}
    (hf : DifferentiableAt ℝ f ξ) :
    HasDerivAt (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1))
      (TauCeti.PDE.cPartialDeriv j f ξ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add ξ
  simpa only [Function.comp_def, TauCeti.PDE.cPartialDeriv_def] using
    (by simpa [zero_smul, add_zero] using hf.hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f ξ) (ξ + (0 : ℝ) • EuclideanSpace.single j 1)).comp_hasDerivAt 0
      hline

private lemma satisfiesLizorkinSymbolBound_kpChi_mul {β B C₁ ε : ℝ} (hC₁ : 1 ≤ C₁)
    {m : E₂ → ℂ} (hm : TauCeti.PDE.SatisfiesLizorkinSymbolBound 2 β B m)
    (hm_inf : ContDiffOn ℝ ∞ m (TauCeti.PDE.nonZeroCoordSet 2))
    (hderiv_bd : ∀ t : ℝ, |t * deriv (kpChi ε) t| ≤ C₁) :
    TauCeti.PDE.SatisfiesLizorkinSymbolBound 2 β (4 * C₁ * B)
      (fun ξ : E₂ ↦ (kpChi ε (ξ 0) : ℂ) * m ξ) := by
  obtain ⟨hβ0, hβ1, hB, hint, hm_cd, hbd⟩ := TauCeti.PDE.satisfiesLizorkinSymbolBound_iff.1 hm
  have hU := TauCeti.PDE.isOpen_nonZeroCoordSet 2
  let c : E₂ → ℂ := fun ξ ↦ (kpChi ε (ξ 0) : ℂ)
  have hc_cd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (kpCutBump.contDiff.comp (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)))
  have hc_bd : ∀ ξ : E₂, ‖c ξ‖ ≤ 1 := fun ξ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (kpChi_nonneg ε (ξ 0))]; exact kpChi_le_one ε (ξ 0)
  have hc0 : ∀ ξ ∈ TauCeti.PDE.nonZeroCoordSet 2,
      TauCeti.PDE.cPartialDeriv 0 c ξ = ((deriv (kpChi ε) (ξ 0) : ℝ) : ℂ) := fun ξ _ ↦ by
    have hcd1 : ContDiff ℝ 1 (kpChi ε) := contDiff_const.sub
      ((kpCutBump.contDiff (n := 1)).comp (contDiff_const.mul contDiff_id))
    have hlin : HasDerivAt (fun t : ℝ ↦ ξ 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (ξ 0)
    have hd : HasDerivAt (fun t : ℝ ↦ kpChi ε (ξ 0 + t)) (deriv (kpChi ε) (ξ 0)) 0 := by
      simpa only [Function.comp_def, mul_one] using
        (hcd1.differentiable one_ne_zero (ξ 0)).hasDerivAt.comp_of_eq (0 : ℝ) hlin
          (add_zero (ξ 0)).symm
    have hdC : HasDerivAt (fun t : ℝ ↦ c (ξ + t • e₀))
        ((deriv (kpChi ε) (ξ 0) : ℝ) : ℂ) 0 := by
      simpa [c, EuclideanSpace.single] using hd.ofReal_comp
    exact (hdC.unique (hasDerivAt_shift_coord_loc 0 (hc_cd.differentiable (by simp) ξ))).symm
  have hc1 : ∀ ξ ∈ TauCeti.PDE.nonZeroCoordSet 2,
      TauCeti.PDE.cPartialDeriv 1 c ξ = 0 := fun ξ _ ↦ by
    have hdC : HasDerivAt (fun t : ℝ ↦ c (ξ + t • e₁)) 0 0 := by
      rw [show (fun t : ℝ ↦ c (ξ + t • e₁)) = fun _ ↦ c ξ from
        funext fun t ↦ by simp [c, EuclideanSpace.single]]
      exact hasDerivAt_const 0 (c ξ)
    exact (hdC.unique (hasDerivAt_shift_coord_loc 1 (hc_cd.differentiable (by simp) ξ))).symm
  have hc_bin : ∀ T : Finset (Fin 2), ∀ ξ ∈ TauCeti.PDE.nonZeroCoordSet 2,
      (∏ k ∈ T, |ξ k|) * ‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx T) c ξ‖ ≤
        C₁ := fun T ξ hξ ↦ by
    have h0eq : EqOn (TauCeti.PDE.complexMultiIndexPartialDeriv
        (TauCeti.PDE.binIdx (∅ : Finset (Fin 2))) c) c (TauCeti.PDE.nonZeroCoordSet 2) :=
      fun _ _ ↦ by simp [TauCeti.PDE.binIdx_empty]
    have h1eq : EqOn (TauCeti.PDE.complexMultiIndexPartialDeriv
        (TauCeti.PDE.binIdx ({1} : Finset (Fin 2))) c) (fun _ ↦ 0)
        (TauCeti.PDE.nonZeroCoordSet 2) := fun y hy ↦ by
      rw [show ({1} : Finset (Fin 2)) = insert 1 ∅ from rfl,
        TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_insert hU (Finset.notMem_empty 1)
          hc_cd.contDiffOn hy,
        TauCeti.PDE.cPartialDeriv_def,
        (Filter.eventuallyEq_iff_exists_mem.2 ⟨_, hU.mem_nhds hy, h0eq⟩).fderiv_eq,
        ← TauCeti.PDE.cPartialDeriv_def, hc1 y hy]
    by_cases h0m : (0 : Fin 2) ∈ T <;> by_cases h1m : (1 : Fin 2) ∈ T
    · have hT : T = {0, 1} := by ext i; fin_cases i <;> simp [h0m, h1m]
      rw [hT, Finset.prod_pair (by decide), show ({0, 1} : Finset (Fin 2)) = insert 0 {1} from rfl,
        TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_insert hU (by decide) hc_cd.contDiffOn hξ,
        TauCeti.PDE.cPartialDeriv_def,
        (Filter.eventuallyEq_iff_exists_mem.2 ⟨_, hU.mem_nhds hξ, h1eq⟩).fderiv_eq]
      simp only [Fin.isValue, fderiv_fun_const, zero_apply, norm_zero, mul_zero]
      positivity
    · have hT : T = {0} := by ext i; fin_cases i <;> simp [h0m, h1m]
      rw [hT, Finset.prod_singleton, show ({0} : Finset (Fin 2)) = insert 0 ∅ from rfl,
        TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_insert hU (Finset.notMem_empty 0)
          hc_cd.contDiffOn hξ,
        TauCeti.PDE.cPartialDeriv_def,
        (Filter.eventuallyEq_iff_exists_mem.2 ⟨_, hU.mem_nhds hξ, h0eq⟩).fderiv_eq,
        ← TauCeti.PDE.cPartialDeriv_def, hc0 ξ hξ, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
      exact hderiv_bd (ξ 0)
    · have hT : T = {1} := by ext i; fin_cases i <;> simp [h0m, h1m]
      rw [hT, Finset.prod_singleton, h1eq hξ, norm_zero, mul_zero]; positivity
    · have hT : T = ∅ := by ext i; fin_cases i <;> simp [h0m, h1m]
      rw [hT, Finset.prod_empty, one_mul, h0eq hξ]; exact (hc_bd ξ).trans hC₁
  refine TauCeti.PDE.satisfiesLizorkinSymbolBound_iff.2 ⟨hβ0, hβ1, by positivity,
    fun φ ↦ ((hint φ).bdd_mul hc_cd.continuous.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by change ‖c ξ‖ ≤ 1; exact hc_bd ξ)).congr
      (.of_forall fun ξ ↦ by simp [c, mul_assoc]),
    (hc_cd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).mul hm_cd, fun α hα ξ hξ ↦ ?_⟩
  rw [TauCeti.PDE.eq_binIdx_of_isBinaryMultiIndex hα]
  set S := Finset.univ.filter fun i : Fin 2 ↦ α i = 1
  have hsplit (A : Finset (Fin 2)) :
      (∏ j : Fin 2, |ξ j| ^ (β + (TauCeti.PDE.binIdx A j : ℝ))) =
        (∏ j : Fin 2, |ξ j| ^ β) * ∏ j ∈ A, |ξ j| := by
    rw [show (∏ j : Fin 2, |ξ j| ^ (β + (TauCeti.PDE.binIdx A j : ℝ))) =
        (∏ j : Fin 2, |ξ j| ^ β) * ∏ j : Fin 2, |ξ j| ^ (TauCeti.PDE.binIdx A j : ℝ) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦
        Real.rpow_add (abs_pos.2 (TauCeti.PDE.mem_nonZeroCoordSet.1 hξ j)) _ _]
    congr 1; rw [← Finset.prod_subset (Finset.subset_univ A)]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [TauCeti.PDE.binIdx_apply, hj]
    · intro j _ hj; simp [TauCeti.PDE.binIdx_apply, hj]
  have hm_eq : (fun y : E₂ ↦ (kpChi ε (y 0) : ℂ) * m y) = (fun y ↦ c y * m y) := rfl
  rw [hm_eq, hsplit S, TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_mul hU S
    hc_cd.contDiffOn hm_inf hξ]
  have hterm : ∀ T ∈ S.powerset, (∏ j : Fin 2, |ξ j| ^ β) * (∏ j ∈ S, |ξ j|) *
      (‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx T) c ξ‖ *
        ‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx (S \ T)) m ξ‖) ≤
      C₁ * B := fun T hT ↦ by
    have hST : (∏ j ∈ S, |ξ j|) = (∏ j ∈ T, |ξ j|) * ∏ j ∈ S \ T, |ξ j| := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hT)]
    have hm_bd := hbd (TauCeti.PDE.binIdx (S \ T))
      (TauCeti.PDE.isBinaryMultiIndex_iff.2 fun j ↦ by
        simp [TauCeti.PDE.binIdx_apply]; split_ifs <;> norm_num) ξ hξ
    rw [hsplit (S \ T)] at hm_bd
    calc _ = ((∏ j ∈ T, |ξ j|) *
              ‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx T) c ξ‖) *
            ((∏ j : Fin 2, |ξ j| ^ β) * (∏ j ∈ S \ T, |ξ j|) *
              ‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx (S \ T)) m ξ‖) := by
          rw [hST]; ring
      _ ≤ C₁ * B := mul_le_mul (hc_bin T ξ hξ) hm_bd (by positivity) (by positivity)
  calc _ ≤ ∑ T ∈ S.powerset, (∏ j : Fin 2, |ξ j| ^ β) * (∏ j ∈ S, |ξ j|) *
          (‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx T) c ξ‖ *
            ‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx (S \ T)) m ξ‖) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)) (by positivity)
    _ ≤ ∑ _T ∈ S.powerset, (C₁ * B) := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ S.card * (C₁ * B) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 4 * C₁ * B := by
        calc _ ≤ 4 * (C₁ * B) := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num)
              (by simpa using Finset.card_le_univ S)).trans (by norm_num)) (by positivity)
          _ = 4 * C₁ * B := by ring

private lemma iteratedDeriv_inv_eqOn (c : ℝ) (hc : 0 < c) (n : ℕ) :
    EqOn (iteratedDeriv n (fun y : ℝ ↦ y⁻¹))
      (fun y : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (y⁻¹) ^ (n + 1)) {y : ℝ | c < y} := by
  have hU : IsOpen {y : ℝ | c < y} := isOpen_lt' c
  induction n with
  | zero => intro y _; simp
  | succ n ih =>
    intro y hy; rw [iteratedDeriv_succ, (ih.deriv hU hy)]
    have hpow : HasDerivAt (fun x : ℝ ↦ (x⁻¹) ^ (n + 1))
        ((n + 1 : ℕ) * (y⁻¹) ^ n * (-(y⁻¹) ^ 2)) y := by
      refine ((hasDerivAt_inv (hc.trans hy).ne').pow (n + 1)).congr_deriv ?_; simp [sq]
    rw [(hpow.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))).deriv,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private lemma hasTemperateGrowth_kpInvDenom {ε : ℝ} (hε : 0 < ε) :
    (fun ξ : E₂ ↦ (kpChi ε (ξ 0) : ℂ) /
      (((2 * Real.pi * ξ 0) ^ 2 + (2 * Real.pi * ξ 0) ^ 4 + (2 * Real.pi * ξ 1) ^ 2 +
        kpHalfBump (ε⁻¹ * ξ 0) : ℝ) : ℂ)).HasTemperateGrowth := by
  let P : E₂ → ℝ := fun ξ ↦ (2 * Real.pi * ξ 0) ^ 2 + (2 * Real.pi * ξ 0) ^ 4 +
    (2 * Real.pi * ξ 1) ^ 2 + kpHalfBump (ε⁻¹ * ξ 0)
  have hP_tg : P.HasTemperateGrowth := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasTemperateGrowth
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasTemperateGrowth
    exact ((((Function.HasTemperateGrowth.const _).mul hp0).pow 2 |>.add
      (((Function.HasTemperateGrowth.const _).mul hp0).pow 4)).add
      (((Function.HasTemperateGrowth.const _).mul hp1).pow 2)).add
      ((kpHalfBump.hasCompactSupport.hasTemperateGrowth kpHalfBump.contDiff).comp
        ((ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasTemperateGrowth))
  set c : ℝ := min 1 ((Real.pi * ε) ^ 2); have hc : 0 < c := lt_min one_pos (by positivity)
  have hP_ge : ∀ ξ : E₂, c ≤ P ξ := fun ξ ↦ by
    by_cases hle : |ξ 0| ≤ ε / 2
    · have hmem : ε⁻¹ * ξ 0 ∈ closedBall (0 : ℝ) kpHalfBump.rIn := by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hε)]
        exact (mul_le_mul_of_nonneg_left hle (inv_pos.2 hε).le).trans_eq
          (by change ε⁻¹ * (ε / 2) = 1 / 2; field_simp [hε.ne'])
      refine (min_le_left _ _).trans ?_; dsimp only [P]
      rw [kpHalfBump.one_of_mem_closedBall hmem]
      linarith [sq_nonneg (2 * Real.pi * ξ 0), pow_nonneg (sq_nonneg (2 * Real.pi * ξ 0)) 2,
        sq_nonneg (2 * Real.pi * ξ 1)]
    · push Not at hle
      have h2 : (Real.pi * ε) ^ 2 ≤ (2 * Real.pi * ξ 0) ^ 2 := by
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        have ha : Real.pi * ε ≤ 2 * Real.pi * |ξ 0| := by nlinarith
        calc (Real.pi * ε) ^ 2 ≤ (2 * Real.pi * |ξ 0|) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
          _ = (2 * Real.pi * ξ 0) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
      refine (min_le_right _ _).trans ?_; dsimp only [P]
      linarith [pow_nonneg (sq_nonneg (2 * Real.pi * ξ 0)) 2,
        sq_nonneg (2 * Real.pi * ξ 1), kpHalfBump.nonneg (x := ε⁻¹ * ξ 0)]
  have hPinv_tg : (fun ξ : E₂ ↦ (P ξ)⁻¹).HasTemperateGrowth := by
    let t : Set ℝ := {y : ℝ | c / 2 < y}
    have ht : Set.range P ⊆ t := by rintro _ ⟨ξ, rfl⟩; exact (half_lt_self hc).trans_le (hP_ge ξ)
    have ht' : UniqueDiffOn ℝ t := (isOpen_lt' (c / 2)).uniqueDiffOn
    refine hP_tg.comp' ht ht' (contDiffOn_fun_id.inv fun y hy ↦ (lt_trans (half_pos hc) hy).ne')
      fun N ↦ ⟨0, ∑ n ∈ Finset.range (N + 1), (n.factorial : ℝ) * (2 / c) ^ (n + 1),
        Finset.sum_nonneg fun _ _ ↦ by positivity, fun n hn y hy ↦ ?_⟩
    have hy0 : c / 2 < y := hy
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv ht' ((contDiffAt_inv (𝕜 := ℝ)
        (lt_trans (half_pos hc) hy0).ne').of_le le_rfl) hy,
      iteratedDeriv_inv_eqOn (c / 2) (half_pos hc) n hy, pow_zero, mul_one,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_of_pos (inv_pos.2 (lt_trans (half_pos hc) hy0))]
    have hinv_le : y⁻¹ ≤ 2 / c := by
      rw [inv_eq_one_div, div_le_div_iff₀ (lt_trans (half_pos hc) hy0) hc]; linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (inv_nonneg.2 (lt_trans (half_pos hc) hy0).le) hinv_le _) (Nat.cast_nonneg _)).trans
      (Finset.single_le_sum (fun (k : ℕ) _ ↦ show 0 ≤ (k.factorial : ℝ) * (2 / c) ^ (k + 1) by
        positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
  have hchi_tg : (fun ξ : E₂ ↦ kpChi ε (ξ 0)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub
      ((kpCutBump.hasCompactSupport.hasTemperateGrowth kpCutBump.contDiff).comp
        ((ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasTemperateGrowth))
  have heq : (fun ξ : E₂ ↦ (kpChi ε (ξ 0) : ℂ) / (((2 * Real.pi * ξ 0) ^ 2 +
      (2 * Real.pi * ξ 0) ^ 4 + (2 * Real.pi * ξ 1) ^ 2 + kpHalfBump (ε⁻¹ * ξ 0) : ℝ) : ℂ)) =
      Complex.ofReal ∘ ((fun ξ : E₂ ↦ kpChi ε (ξ 0)) * fun ξ : E₂ ↦ (P ξ)⁻¹) :=
    funext fun ξ ↦ by simp [P, div_eq_mul_inv]
  rw [heq]; exact Complex.hasTemperateGrowth_ofReal.comp (hchi_tg.mul hPinv_tg)

private lemma weak_kp_complex_schwartz {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hweak : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lambda_ * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, f (u.val z) * v.val z = 0)
    (ψ : 𝓢(E₂, ℂ)) :
    ∫ z : E₂, (u.val z : ℂ) * (-Δ ψ z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} ψ))) z) =
      ∫ z : E₂, (((1 + lambda_) * u.val z + f (u.val z) : ℝ) : ℂ) *
        (-∂_{e₀} (∂_{e₀} ψ) z) := by
  have hweak' : ∀ g : 𝓢(E₂, ℝ),
      ⟪u.dx, (ofSchwartz g).dx⟫_ℝ + ⟪u.antiderivDy, (ofSchwartz g).antiderivDy⟫_ℝ +
        ∫ z, (-lambda_) * u.val z * (ofSchwartz g).val z =
        ∫ z, f (u.val z) * (ofSchwartz g).val z := fun g ↦ by
    have h0 := hweak (ofSchwartz g)
    have hin : ⟪u.val, (ofSchwartz g).val⟫_ℝ = ∫ z, u.val z * (ofSchwartz g).val z := by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun z ↦ by simp [mul_comm])
    have hmul : ∫ z, (-lambda_) * u.val z * (ofSchwartz g).val z =
        -lambda_ * ∫ z, u.val z * (ofSchwartz g).val z := by simp_rw [mul_assoc, integral_const_mul]
    rw [hin] at h0; rw [hmul]; linarith
  have hreal : ∀ φ : 𝓢(E₂, ℝ),
      ∫ z : E₂, u.val z * (-Δ φ z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z) =
        ∫ z : E₂, ((1 + lambda_) * u.val z + f (u.val z)) * (-∂_{e₀} (∂_{e₀} φ) z) := fun φ ↦ by
    have hW : Integrable (fun z ↦ (-lambda_) * u.val z * ∂_{e₀} (∂_{e₀} φ) z) volume :=
      (((Lp.memLp u.val).integrable_mul ((∂_{e₀} (∂_{e₀} φ)).memLp 2 (by simp) volume)).const_mul
        (-lambda_)).congr (.of_forall fun z ↦ by simp only [Pi.mul_apply]; ring)
    have hH : Integrable (fun z ↦ f (u.val z) * ∂_{e₀} (∂_{e₀} φ) z) volume :=
      integrable_nl_mul u hf hq hqp hp hfb
        ((∂_{e₀} (∂_{e₀} φ)).memLp (ENNReal.ofReal q) (ENNReal.ofReal_ne_zero_iff.2 (by linarith)))
        ((∂_{e₀} (∂_{e₀} φ)).memLp (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.2 (by linarith)))
    rw [integral_sub_laplacian_add_fourth_deriv_of_weak_schwartz hweak' φ hW hH]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
  let A : 𝓢(E₂, ℂ) := -Δ ψ + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} ψ)))
  let B : 𝓢(E₂, ℂ) := -∂_{e₀} (∂_{e₀} ψ)
  have hAB_proj (L : ℂ →L[ℝ] ℝ) :
      (∀ z : E₂, -Δ (ψ.postcompCLM L) z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} (ψ.postcompCLM L)))) z =
        L (A z)) ∧ (∀ z : E₂, -∂_{e₀} (∂_{e₀} (ψ.postcompCLM L)) z = L (B z)) := by
    have h1 : (-Δ (ψ.postcompCLM L) +
        ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} (ψ.postcompCLM L))))) = A.postcompCLM L := by
      ext w; simp [A, SchwartzMap.lineDerivOp_postcompCLM, SchwartzMap.laplacian_postcompCLM]
    have h2 : (-∂_{e₀} (∂_{e₀} (ψ.postcompCLM L))) = B.postcompCLM L := by
      ext w; simp [B, SchwartzMap.lineDerivOp_postcompCLM]
    exact ⟨fun z ↦ by
        simpa [SchwartzMap.postcompCLM_apply] using congrFun (congrArg DFunLike.coe h1) z,
      fun z ↦ by
        simpa [SchwartzMap.postcompCLM_apply] using congrFun (congrArg DFunLike.coe h2) z⟩
  have hre := hreal (ψ.postcompCLM Complex.reCLM)
  have him := hreal (ψ.postcompCLM Complex.imCLM)
  simp_rw [(hAB_proj Complex.reCLM).1, (hAB_proj Complex.reCLM).2, Complex.reCLM_apply] at hre
  simp_rw [(hAB_proj Complex.imCLM).1, (hAB_proj Complex.imCLM).2, Complex.imCLM_apply] at him
  have hint_uA : Integrable (fun z : E₂ ↦ (u.val z : ℂ) * A z) volume :=
    ((Complex.ofRealCLM.comp_memLp' (Lp.memLp u.val)).integrable_mul (A.memLp 2 (by simp))).congr
      (.of_forall fun _ ↦ rfl)
  have : ENNReal.HolderTriple (ENNReal.ofReal (6 / 5)) (ENNReal.ofReal 6) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num⟩
  have hg₂ : MemLp (kpResolventLowPart lambda_ f u) 2 volume := by
    simpa using memLp_kpResolventLowPart lambda_ u hf hq hqp hC hfb
  have hint_gB : Integrable (fun z : E₂ ↦
      (((1 + lambda_) * u.val z + f (u.val z) : ℝ) : ℂ) * B z) volume :=
    (((Complex.ofRealCLM.comp_memLp' hg₂).integrable_mul (B.memLp 2 (by simp))).add
      (memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
        (Complex.ofRealCLM.comp_memLp' (memLp_kpResolventHighPart_six_fifths u hf hqp hp hC hfb))
        (B.memLp (ENNReal.ofReal 6) (by positivity))))).congr (.of_forall fun z ↦ by
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.mul_apply',
        Pi.add_apply, Pi.mul_apply]
      rw [← add_mul, ← Complex.ofReal_add, kpResolventLowPart_add_highPart])
  have hsplit : ∀ {F : E₂ → ℂ}, Integrable F volume →
      ∫ z : E₂, F z = ((∫ z : E₂, (F z).re : ℝ) : ℂ) + Complex.I * (∫ z : E₂, (F z).im : ℝ) := by
    intro F hF
    have hr := Complex.reCLM.integral_comp_comm hF
    have hi := Complex.imCLM.integral_comp_comm hF
    refine (Complex.re_add_im (∫ z, F z)).symm.trans ?_
    change ((Complex.reCLM (∫ z, F z) : ℝ) : ℂ) +
        ((Complex.imCLM (∫ z, F z) : ℝ) : ℂ) * Complex.I = _
    rw [← hr, ← hi]; simp [mul_comm]
  change ∫ z : E₂, (u.val z : ℂ) * A z =
    ∫ z : E₂, (((1 + lambda_) * u.val z + f (u.val z) : ℝ) : ℂ) * B z
  rw [hsplit hint_uA, hsplit hint_gB]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero]
  rw [hre, him]

private def kpCutEps (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma kpCutEps_pos (n : ℕ) : 0 < kpCutEps n := by dsimp [kpCutEps]; positivity

private def kpCutM (n : ℕ) (ξ : E₂) : ℂ :=
  (kpChi (kpCutEps n) (ξ 0) : ℂ) /
    (((2 * Real.pi * ξ 0) ^ 2 + (2 * Real.pi * ξ 0) ^ 4 + (2 * Real.pi * ξ 1) ^ 2 +
      kpHalfBump ((kpCutEps n)⁻¹ * ξ 0) : ℝ) : ℂ)

private lemma hasTemperateGrowth_kpCutM (n : ℕ) : (kpCutM n).HasTemperateGrowth :=
  hasTemperateGrowth_kpInvDenom (kpCutEps_pos n)

private def kpCutPsi (ρ : 𝓢(E₂, ℂ)) (n : ℕ) : 𝓢(E₂, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (kpCutM n) ρ

private def kpCutA (ρ : 𝓢(E₂, ℂ)) (n : ℕ) : 𝓢(E₂, ℂ) :=
  -Δ (kpCutPsi ρ n) + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} (kpCutPsi ρ n))))

private def kpCutB (ρ : 𝓢(E₂, ℂ)) (n : ℕ) : 𝓢(E₂, ℂ) := -∂_{e₀} (∂_{e₀} (kpCutPsi ρ n))

private def kpEmbedSym0Lp : Lp ℂ ∞ (volume : Measure E₂) :=
  kpEmbedSym0_memLp_top.toLp anisotropicEmbedSym0

private lemma star_kpEmbedSym0Lp : star kpEmbedSym0Lp = kpEmbedSym0Lp := Lp.ext <| by
  filter_upwards [Lp.coeFn_star kpEmbedSym0Lp, kpEmbedSym0_memLp_top.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.star_apply]
  change star ((kpEmbedSym0_memLp_top.toLp anisotropicEmbedSym0 : E₂ → ℂ) ξ) =
    (kpEmbedSym0_memLp_top.toLp anisotropicEmbedSym0 : E₂ → ℂ) ξ
  have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
  rw [h2, hSym0_eq, Complex.star_def, Complex.conj_ofReal]

private lemma kpCut_B_tendsto (ρ : 𝓢(E₂, ℂ)) {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (hderiv_bd : ∀ {ε : ℝ}, 0 < ε → ∀ t : ℝ, |t * deriv (kpChi ε) t| ≤ C₁)
    {C₂₆ C₂₁₂ : ℝ}
    (hm₂₆ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 6 C₂₆ anisotropicEmbedSym0)
    (hm₂₁₂ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 12 C₂₁₂ anisotropicEmbedSym0) :
    let T₂ρ : Lp ℂ 2 volume := Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume)
    let T₆ρ : Lp ℂ (ENNReal.ofReal 6) volume :=
      PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆ (ρ.toLp (ENNReal.ofReal 2) volume)
    Tendsto (fun n ↦ (kpCutA ρ n).toLp 2 volume) atTop (𝓝 (ρ.toLp 2 volume)) ∧
    Tendsto (fun n ↦ (kpCutB ρ n).toLp 2 volume) atTop (𝓝 T₂ρ) ∧
    Tendsto (fun n ↦ (kpCutB ρ n).toLp (ENNReal.ofReal 6) volume) atTop (𝓝 T₆ρ) ∧
    (T₆ρ : E₂ → ℂ) =ᵐ[volume] T₂ρ := by
  intro T₂ρ T₆ρ
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 12) := ⟨by norm_num⟩
  have hFψ (n : ℕ) (ξ : E₂) : 𝓕 (kpCutPsi ρ n) ξ = kpCutM n ξ * 𝓕 ρ ξ := by
    rw [kpCutPsi, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourier_coe]
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (kpCutM n) (𝓕 ρ)) : 𝓢(E₂, ℂ)) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kpCutM n)]; rfl
  have hhb_zero (n : ℕ) {ξ : E₂} (h0 : kpCutEps n < |ξ 0|) :
      kpHalfBump ((kpCutEps n)⁻¹ * ξ 0) = 0 :=
    Function.notMem_support.1 (by
      rw [kpHalfBump.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 (kpCutEps_pos n)), not_lt]
      change 1 ≤ (kpCutEps n)⁻¹ * |ξ 0|
      exact (le_inv_mul_iff₀ (kpCutEps_pos n)).2 (by linarith))
  have hFA (n : ℕ) (ξ : E₂) :
      𝓕 (kpCutA ρ n) ξ = (kpChi (kpCutEps n) (ξ 0) : ℂ) * 𝓕 ρ ξ := by
    have hi0 : ⟪ξ, e₀⟫_ℝ = ξ 0 := by simp [PiLp.inner_apply]
    have hnorm_sq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [kpCutA, FourierTransform.fourier_add, FourierTransform.fourier_neg, add_apply, neg_apply,
      SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply,
      SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, hi0, hnorm_sq, hFψ n ξ]
    simp only [Complex.real_smul]; dsimp only [kpCutM]
    by_cases h0 : |ξ 0| ≤ kpCutEps n
    · rw [kpChi_zero_of_abs_le (kpCutEps_pos n) h0]; simp
    · push Not at h0
      have hPpos : 0 < (2 * Real.pi * ξ 0) ^ 2 + (2 * Real.pi * ξ 0) ^ 4 +
          (2 * Real.pi * ξ 1) ^ 2 := by
        have hξ0 : ξ 0 ≠ 0 := fun h ↦ by simp [h] at h0; linarith [kpCutEps_pos n]
        have : 0 < (2 * Real.pi * ξ 0) ^ 2 := sq_pos_of_ne_zero (by positivity)
        linarith [pow_nonneg (sq_nonneg (2 * Real.pi * ξ 0)) 2, sq_nonneg (2 * Real.pi * ξ 1)]
      rw [hhb_zero n h0, add_zero]
      set D : ℂ := (((2 * Real.pi * ξ 0) ^ 2 + (2 * Real.pi * ξ 0) ^ 4 +
        (2 * Real.pi * ξ 1) ^ 2 : ℝ) : ℂ)
      have hD : D ≠ 0 := Complex.ofReal_ne_zero.2 hPpos.ne'
      calc _ = ((kpChi (kpCutEps n) (ξ 0) : ℂ) * 𝓕 ρ ξ) * (D * D⁻¹) := by
            simp only [D, div_eq_mul_inv]; push_cast; ring
        _ = (kpChi (kpCutEps n) (ξ 0) : ℂ) * 𝓕 ρ ξ := by rw [mul_inv_cancel₀ hD, mul_one]
  have hFB (n : ℕ) (ξ : E₂) :
      𝓕 (kpCutB ρ n) ξ =
        (kpChi (kpCutEps n) (ξ 0) : ℂ) * anisotropicEmbedSym0 ξ * 𝓕 ρ ξ := by
    have hD_eq : anisotropicDenom ξ = 1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
    have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
    have hi0 : ⟪ξ, e₀⟫_ℝ = ξ 0 := by simp [PiLp.inner_apply]
    rw [kpCutB, FourierTransform.fourier_neg, neg_apply,
      SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, hi0, hFψ n ξ, hSym0_eq]
    simp only [Complex.real_smul]; dsimp only [kpCutM]
    by_cases h0 : |ξ 0| ≤ kpCutEps n
    · rw [kpChi_zero_of_abs_le (kpCutEps_pos n) h0]; simp
    · push Not at h0
      have hξ0 : ξ 0 ≠ 0 := fun h ↦ by simp [h] at h0; linarith [kpCutEps_pos n]
      have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
      have hPoly : (2 * Real.pi * ξ 0) ^ 2 + (2 * Real.pi * ξ 0) ^ 4 + (2 * Real.pi * ξ 1) ^ 2 =
          (2 * Real.pi * ξ 0) ^ 2 * anisotropicDenom ξ := by
        rw [hD_eq]; field_simp [hξ0]
      rw [hhb_zero n h0, add_zero, hPoly]; push_cast
      have hDne : (anisotropicDenom ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDpos.ne'
      have hξ0c : (ξ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ0
      have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [hDne, hξ0c, h2pi]
  have h0nz : ∀ᵐ ξ : E₂, ξ 0 ≠ 0 := ae_iff.2 (by simpa using volume_coord_zero_eq_zero)
  have hchi_tend : ∀ᵐ ξ : E₂, Tendsto (fun n ↦ (kpChi (kpCutEps n) (ξ 0) : ℂ)) atTop (𝓝 1) := by
    filter_upwards [h0nz] with ξ hξ0
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < |ξ 0| / 2 from
      half_pos (abs_pos.2 hξ0))
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ by
      have hle : 2 * kpCutEps n ≤ |ξ 0| := by
        have h1 : kpCutEps n ≤ 1 / ((N : ℝ) + 1) := by
          rw [kpCutEps]
          simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
            (by exact_mod_cast Nat.add_le_add_right hn 1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1)
        linarith
      change (1 : ℂ) = (kpChi (kpCutEps n) (ξ 0) : ℂ)
      rw [kpChi_one_of_le_abs (kpCutEps_pos n) hle, Complex.ofReal_one]⟩)
  have hchi_sub_le (n : ℕ) (ξ : E₂) : ‖(kpChi (kpCutEps n) (ξ 0) : ℂ) - 1‖ₑ ≤ 2 := by
    have h1 : ‖(kpChi (kpCutEps n) (ξ 0) : ℂ)‖ₑ ≤ 1 := by
      rw [← eNorm_norm ((kpChi (kpCutEps n) (ξ 0) : ℂ)), Complex.norm_real,
        Real.norm_of_nonneg (kpChi_nonneg _ _), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (kpChi_nonneg _ _)]
      exact ENNReal.ofReal_le_one.2 (kpChi_le_one _ _)
    calc ‖(kpChi (kpCutEps n) (ξ 0) : ℂ) - 1‖ₑ ≤
          ‖(kpChi (kpCutEps n) (ξ 0) : ℂ)‖ₑ + ‖(1 : ℂ)‖ₑ := eNorm_sub_le
      _ ≤ 1 + 1 := add_le_add h1 (by simp)
      _ = 2 := one_add_one_eq_two
  have hA_tend : Tendsto (fun n ↦ (kpCutA ρ n).toLp 2 volume) atTop (𝓝 (ρ.toLp 2 volume)) := by
    have hFA_tend : Tendsto (fun n ↦ 𝓕 ((kpCutA ρ n).toLp 2 volume))
        atTop (𝓝 (𝓕 (ρ.toLp 2 volume))) := by
      simp_rw [SchwartzMap.toLp_fourier_eq]; rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _) ((𝓕 ρ).memLp 2 (by simp))
        (C := 2) (Eventually.of_forall fun n ↦ ?_) ?_
      · filter_upwards [(𝓕 (kpCutA ρ n)).coeFn_toLp (p := 2) (by simp),
          (𝓕 ρ).coeFn_toLp (p := 2) (by simp)] with ξ h1 h2
        rw [h1, h2, hFA n ξ, ← sub_one_mul, eNorm_mul, ENNReal.coe_ofNat]
        exact mul_le_mul_of_nonneg_right (hchi_sub_le n ξ) zero_le
      · filter_upwards [hchi_tend, (𝓕 ρ).coeFn_toLp (p := 2) (by simp),
          ae_all_iff.2 fun n ↦ (𝓕 (kpCutA ρ n)).coeFn_toLp (p := 2) (by simp) volume]
          with ξ hξ hρ hn
        simp_rw [hn, hρ, hFA]; simpa using hξ.mul_const (𝓕 ρ ξ)
    simpa only [Function.comp_def, FourierTransform.fourierInv_fourier_eq] using
      (continuous_fourierInv.tendsto _).comp hFA_tend
  have hB_tend2 : Tendsto (fun n ↦ (kpCutB ρ n).toLp 2 volume) atTop (𝓝 T₂ρ) := by
    have hFB_tend : Tendsto (fun n ↦ 𝓕 ((kpCutB ρ n).toLp 2 volume)) atTop (𝓝 (𝓕 T₂ρ)) := by
      change Tendsto (fun n ↦ 𝓕 ((kpCutB ρ n).toLp 2 volume)) atTop
        (𝓝 (𝓕 (Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume))))
      simp_rw [SchwartzMap.toLp_fourier_eq, Lp.fourier_fourierMultiplierCLM]
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _) ((𝓕 ρ).memLp 2 (by simp))
        (C := 2) (Eventually.of_forall fun n ↦ ?_) ?_
      · filter_upwards [(𝓕 (kpCutB ρ n)).coeFn_toLp (p := 2) (by simp),
          Lp.coeFn_lpSMul (r := 2) kpEmbedSym0Lp (𝓕 (ρ.toLp 2 volume)),
          kpEmbedSym0_memLp_top.coeFn_toLp, (𝓕 ρ).coeFn_toLp (p := 2) (by simp)] with ξ h1 h2 hm0 h3
        rw [h1, h2, Pi.smul_apply', smul_eq_mul, SchwartzMap.toLp_fourier_eq, h3,
          hFB n ξ, kpEmbedSym0Lp, hm0,
          show (kpChi (kpCutEps n) (ξ 0) : ℂ) * anisotropicEmbedSym0 ξ * 𝓕 ρ ξ -
            anisotropicEmbedSym0 ξ * 𝓕 ρ ξ =
            ((kpChi (kpCutEps n) (ξ 0) : ℂ) - 1) * anisotropicEmbedSym0 ξ * 𝓕 ρ ξ by ring,
          eNorm_mul, eNorm_mul, ENNReal.coe_ofNat]
        have hm_le : ‖anisotropicEmbedSym0 ξ‖ₑ ≤ 1 := by
          rw [← eNorm_norm (anisotropicEmbedSym0 ξ), Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (norm_nonneg _)]
          exact ENNReal.ofReal_le_one.2 (norm_anisotropicEmbedSym0_le ξ)
        calc _ ≤ 2 * 1 * ‖𝓕 ρ ξ‖ₑ :=
              mul_le_mul_of_nonneg_right (mul_le_mul' (hchi_sub_le n ξ) hm_le) zero_le
          _ = 2 * ‖𝓕 ρ ξ‖ₑ := by rw [mul_one]
      · filter_upwards [hchi_tend, Lp.coeFn_lpSMul (r := 2) kpEmbedSym0Lp (𝓕 (ρ.toLp 2 volume)),
          kpEmbedSym0_memLp_top.coeFn_toLp, (𝓕 ρ).coeFn_toLp (p := 2) (by simp),
          ae_all_iff.2 fun n ↦ (𝓕 (kpCutB ρ n)).coeFn_toLp (p := 2) (by simp) volume]
          with ξ hξ h2 hm0 h3 hn
        rw [h2, Pi.smul_apply', smul_eq_mul, SchwartzMap.toLp_fourier_eq, h3, kpEmbedSym0Lp, hm0]
        simp_rw [hn, hFB, mul_assoc]; simpa using hξ.mul_const (anisotropicEmbedSym0 ξ * 𝓕 ρ ξ)
    simpa only [Function.comp_def, FourierTransform.fourierInv_fourier_eq] using
      (continuous_fourierInv.tendsto _).comp hFB_tend
  have hρ2 : MemLp (ρ : E₂ → ℂ) (ENNReal.ofReal 2) volume :=
    ρ.memLp (ENNReal.ofReal 2) (by positivity) volume
  have hρ_eq : hρ2.toLp (ρ : E₂ → ℂ) = ρ.toLp (ENNReal.ofReal 2) volume :=
    (ρ.toLp_of_ne_zero (p := ENNReal.ofReal 2) (by positivity)).symm
  have hT₆_eq_T₂ : (T₆ρ : E₂ → ℂ) =ᵐ[volume] T₂ρ := by
    obtain ⟨C₂₂, -, hm₂₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have h6_2 := euclideanLpMultiplierCLM_ae_eq_of_memLp hm₂₆ hm₂₂ hρ2 hρ2
    have hf_ae : (ρ.toLp (ENNReal.ofReal 2) volume : E₂ → ℂ) =ᵐ[volume] ρ.toLp 2 volume := by
      filter_upwards [ρ.coeFn_toLp (p := ENNReal.ofReal 2) (by positivity),
        ρ.coeFn_toLp (p := 2) (by simp)] with z h1 h2; rw [h1, h2]
    have h2_eq := PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM_eq_fourierMultiplierCLM hm₂₂
      kpEmbedSym0Lp kpEmbedSym0_memLp_top.coeFn_toLp (ρ.toLp (ENNReal.ofReal 2) volume)
      (ρ.toLp 2 volume) hf_ae
    rw [hρ_eq] at h6_2; exact h6_2.trans h2_eq
  have hT₆_eq_T₁₂ : (T₆ρ : E₂ → ℂ) =ᵐ[volume]
      PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₁₂
        (ρ.toLp (ENNReal.ofReal 2) volume) := by
    simpa only [hρ_eq] using euclideanLpMultiplierCLM_ae_eq_of_memLp hm₂₆ hm₂₁₂ hρ2 hρ2
  obtain ⟨C₁₂_base, _, hC₁₂_base⟩ := TauCeti.PDE.lizorkin_fourier_multiplier_proved (d := 2)
    (by norm_num) (q := 2) (s := 12) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 - 1 / 12 : ℝ) = 5 / 12 by norm_num] at hC₁₂_base
  have hsym_512 := satisfiesLizorkinSymbolBound_kpEmbedSym0_of_mem_Icc (by norm_num)
    (by norm_num : (5 / 12 : ℝ) ≤ 2 / 3)
  let T₁₂ρ :=
    PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₁₂ (ρ.toLp (ENNReal.ofReal 2) volume)
  set M₁₂ : ℝ := C₁₂_base * (4 * C₁ * 144) * ‖ρ.toLp (ENNReal.ofReal 2) volume‖ + ‖T₁₂ρ‖
  have hB_tend6 : Tendsto (fun n ↦ (kpCutB ρ n).toLp (ENNReal.ofReal 6) volume) atTop (𝓝 T₆ρ) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hbd12 (n : ℕ) : eLpNorm ((kpCutB ρ n : E₂ → ℂ) - (T₆ρ : E₂ → ℂ)) 12 volume ≤
        ENNReal.ofReal M₁₂ := by
      have hm12 := hC₁₂_base (4 * C₁ * 144) _
        (satisfiesLizorkinSymbolBound_kpChi_mul hC₁ hsym_512 contDiffOn_anisotropicEmbedSym0
          (hderiv_bd (kpCutEps_pos n)))
      have hB_op : (kpCutB ρ n : E₂ → ℂ) = TauCeti.PDE.euclideanFourierMultiplierOp
          (fun ξ : E₂ ↦ (kpChi (kpCutEps n) (ξ 0) : ℂ) * anisotropicEmbedSym0 ξ) ρ := by
        ext x; rw [TauCeti.PDE.euclideanFourierMultiplierOp_apply]
        have heq_f : (fun ξ : E₂ ↦
            (kpChi (kpCutEps n) (ξ 0) : ℂ) * anisotropicEmbedSym0 ξ * 𝓕 ρ ξ) =
            ((𝓕 (kpCutB ρ n) : 𝓢(E₂, ℂ)) : E₂ → ℂ) := funext fun ξ ↦ (hFB n ξ).symm
        rw [heq_f, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
      have hB12 : eLpNorm (kpCutB ρ n : E₂ → ℂ) 12 volume ≤
          ENNReal.ofReal (C₁₂_base * (4 * C₁ * 144) * ‖ρ.toLp (ENNReal.ofReal 2) volume‖) := by
        rw [← ENNReal.ofReal_ofNat (n := 12), hB_op,
          ← eLpNorm_congr_ae (PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp hm12 ρ),
          ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal (((PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM
          hm12).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (PaperLib.Analysis.Fourier.norm_euclideanLpMultiplierCLM_le hm12) (norm_nonneg _)))
      have hT12 : eLpNorm (T₆ρ : E₂ → ℂ) 12 volume ≤ ENNReal.ofReal ‖T₁₂ρ‖ := by
        rw [eLpNorm_congr_ae hT₆_eq_T₁₂, ← ENNReal.ofReal_ofNat (n := 12)]
        change eLpNorm (T₁₂ρ : E₂ → ℂ) (ENNReal.ofReal 12) volume ≤ ENNReal.ofReal ‖T₁₂ρ‖
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top T₁₂ρ), ← Lp.norm_def]
      refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 12)).trans
        ((add_le_add hB12 hT12).trans ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (norm_nonneg _)) (norm_nonneg _)]
    have h2_zero : Tendsto (fun n ↦ eLpNorm ((kpCutB ρ n : E₂ → ℂ) - (T₆ρ : E₂ → ℂ)) 2 volume)
        atTop (𝓝 0) := by
      refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hB_tend2).congr fun n ↦
        eLpNorm_congr_ae ?_
      filter_upwards [(kpCutB ρ n).coeFn_toLp (p := 2) (by simp), hT₆_eq_T₂] with z hb ht
      dsimp only [Pi.sub_apply]; rw [hb, ht]
    have hinv_eq : (ENNReal.ofReal 6)⁻¹ =
        ENNReal.ofReal (1 - 4 / 5) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (4 / 5) * (12 : ℝ≥0∞)⁻¹ := by
      rw [show (1 - 4 / 5 : ℝ) = 1 / 5 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat (n := 2)).symm,
        show (12 : ℝ≥0∞) = ENNReal.ofReal 12 from (ENNReal.ofReal_ofNat (n := 12)).symm,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hlim_prod : Tendsto (fun n ↦ eLpNorm ((kpCutB ρ n : E₂ → ℂ) - (T₆ρ : E₂ → ℂ)) 2 volume ^
        (1 - 4 / 5 : ℝ) * (ENNReal.ofReal M₁₂) ^ (4 / 5 : ℝ)) atTop (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 - 4 / 5)] using
        ENNReal.Tendsto.mul_const (h2_zero.ennrpow_const (1 - 4 / 5 : ℝ))
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_prod
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hsub_e : eLpNorm (⇑((kpCutB ρ n).toLp (ENNReal.ofReal 6) volume) - ⇑T₆ρ)
        (ENNReal.ofReal 6) volume =
        eLpNorm ((kpCutB ρ n : E₂ → ℂ) - (T₆ρ : E₂ → ℂ)) (ENNReal.ofReal 6) volume :=
      eLpNorm_congr_ae <| by
        filter_upwards [(kpCutB ρ n).coeFn_toLp (p := ENNReal.ofReal 6) (by positivity)] with z hb
        dsimp only [Pi.sub_apply]; rw [hb]
    rw [hsub_e]
    exact (MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨by norm_num, by norm_num⟩
      hinv_eq).trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hbd12 n) (by norm_num))
        zero_le)
  exact ⟨hA_tend, hB_tend2, hB_tend6, hT₆_eq_T₂⟩

private lemma inner_ofReal_lp_eq (w : Lp ℝ 2 (volume : Measure E₂)) (ρ : 𝓢(E₂, ℂ)) :
    ⟪Complex.ofRealCLM.compLpL 2 volume w, ρ.toLp 2 volume⟫_ℂ = ∫ z : E₂, ρ z * (w z : ℂ) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM w,
    ρ.coeFn_toLp (p := 2) (by simp)] with z h1 h2; rw [RCLike.inner_apply, h1, h2]; simp [mul_comm]

private lemma tendsto_integral_kpLow_mul_B (ρ : 𝓢(E₂, ℂ)) {C₂ : ℝ}
    (hm₂ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 2 C₂ anisotropicEmbedSym0)
    {g₂ : E₂ → ℝ} (hg₂ : MemLp g₂ (ENNReal.ofReal 2) volume)
    (hB_tend2 : Tendsto (fun n ↦ (kpCutB ρ n).toLp 2 volume) atTop
      (𝓝 (Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume)))) :
    let t₂ : Lp ℝ 2 volume := castLpRealTwo
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂))
    Tendsto (fun n ↦ ∫ z : E₂, (g₂ z : ℂ) * kpCutB ρ n z) atTop
      (𝓝 (∫ z : E₂, ρ z * (t₂ z : ℂ))) := by
  intro t₂
  let G₂ : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume (castLpRealTwo (hg₂.toLp g₂))
  have hid (n : ℕ) : ∫ z : E₂, (g₂ z : ℂ) * kpCutB ρ n z =
      ⟪G₂, (kpCutB ρ n).toLp 2 volume⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
        (castLpRealTwo (hg₂.toLp g₂)), coeFn_castLpRealTwo (hg₂.toLp g₂),
      hg₂.coeFn_toLp, (kpCutB ρ n).coeFn_toLp (p := 2) (by simp) volume] with z h1 hcast h2 h3
    have h1' : (G₂ : E₂ → ℂ) z = (g₂ z : ℂ) := by
      change (Complex.ofRealCLM.compLpL 2 volume (castLpRealTwo (hg₂.toLp g₂)) : E₂ → ℂ) z = _
      rw [h1, Complex.ofRealCLM_apply, hcast, h2]
    rw [RCLike.inner_apply, h1', h3]; simp [mul_comm]
  have hG₂_T₂ : ⟪G₂, Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume)⟫_ℂ =
      ∫ z : E₂, ρ z * (t₂ z : ℂ) := by
    have hadj : ⟪G₂, Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume)⟫_ℂ =
        ⟪Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp G₂, ρ.toLp 2 volume⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, Lp.adjoint_fourierMultiplierCLM,
        star_kpEmbedSym0Lp]
    have hT₂G₂ : Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp G₂ =
        Complex.ofRealCLM.compLpL 2 volume t₂ := by
      have hC2 := PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM hm₂
        anisotropicEmbedSym0_neg (hg₂.toLp g₂)
      have hg₂C : MemLp (Complex.ofRealCLM ∘ g₂) (ENNReal.ofReal 2) volume :=
        Complex.ofRealCLM.comp_memLp' hg₂
      have hcast_lp : Complex.ofRealCLM.compLpL (ENNReal.ofReal 2) volume (hg₂.toLp g₂) =
          hg₂C.toLp (Complex.ofRealCLM ∘ g₂) := Lp.ext <| by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (hg₂.toLp g₂),
          hg₂.coeFn_toLp, hg₂C.coeFn_toLp] with z h1 h2 h3
        rw [h1, Complex.ofRealCLM_apply, h2, h3]; rfl
      have hm₂_2 :=
        PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM_eq_fourierMultiplierCLM hm₂ kpEmbedSym0Lp
          kpEmbedSym0_memLp_top.coeFn_toLp (hg₂C.toLp (Complex.ofRealCLM ∘ g₂)) G₂ (by
            filter_upwards [hg₂C.coeFn_toLp,
              ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (castLpRealTwo (hg₂.toLp g₂)),
              coeFn_castLpRealTwo (hg₂.toLp g₂), hg₂.coeFn_toLp] with z h1 h2 hcast h3
            rw [h1, h2, Complex.ofRealCLM_apply, hcast, h3]; rfl)
      refine Lp.ext ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM t₂,
        coeFn_castLpRealTwo
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂)),
        ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂)), hm₂_2]
        with z h1 hcast h2 h3
      have hsub : (Complex.ofRealCLM.compLpL 2 volume t₂ : E₂ → ℂ) z =
          (Complex.ofRealCLM.compLpL (ENNReal.ofReal 2) volume
            (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂)) :
            E₂ → ℂ) z := by
        rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]; congr 1
      rw [hsub, hC2, hcast_lp]; exact h3.symm
    rw [hadj, hT₂G₂, inner_ofReal_lp_eq]
  simp_rw [hid, ← hG₂_T₂]
  exact (Continuous.inner continuous_const continuous_id).tendsto _ |>.comp hB_tend2

private lemma kpHigh_schwartz_pairing_eq (ρ : 𝓢(E₂, ℂ)) {C₂₂ C₂₆ C₆₅ : ℝ}
    (hm₂₂ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 2 C₂₂ anisotropicEmbedSym0)
    (hm₂₆ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 6 C₂₆ anisotropicEmbedSym0)
    (hm₆₅ : TauCeti.PDE.IsEuclideanLpMultiplier 2 (6 / 5) 2 C₆₅ anisotropicEmbedSym0)
    (hT₆_eq_T₂ : (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆
        (ρ.toLp (ENNReal.ofReal 2) volume) : E₂ → ℂ) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume))
    (φ : 𝓢(E₂, ℝ)) :
    ∫ z : E₂, (φ z : ℂ) * (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆
        (ρ.toLp (ENNReal.ofReal 2) volume) : E₂ → ℂ) z =
      ∫ z : E₂, ρ z * (castLpRealTwo (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅
        (φ.toLp (ENNReal.ofReal (6 / 5)) volume)) z : ℂ) := by
  let T₂ρ : Lp ℂ 2 volume := Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume)
  let Hk : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume (φ.toLp 2 volume)
  have hT6_int : ∫ z : E₂, (φ z : ℂ) * (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆
      (ρ.toLp (ENNReal.ofReal 2) volume) : E₂ → ℂ) z = ⟪Hk, T₂ρ⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (φ.toLp 2 volume),
      φ.coeFn_toLp (p := 2) (by simp) volume, hT₆_eq_T₂] with z h1 h2 h3
    dsimp only [Hk, T₂ρ]; rw [h3, RCLike.inner_apply, h1, Complex.ofRealCLM_apply, h2]
    simp [mul_comm]
  have hadj : ⟪Hk, T₂ρ⟫_ℂ = ⟪Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp Hk, ρ.toLp 2 volume⟫_ℂ := by
    rw [show T₂ρ = Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume) from rfl,
      ← ContinuousLinearMap.adjoint_inner_left, Lp.adjoint_fourierMultiplierCLM, star_kpEmbedSym0Lp]
  have hcons := realEuclideanLpMultiplierCLM_ae_eq_of_memLp
    anisotropicEmbedSym0_neg hm₆₅ hm₂₂
    (φ.memLp (ENNReal.ofReal (6 / 5)) (by positivity) volume)
    (φ.memLp (ENNReal.ofReal 2) (by positivity) volume)
  have hC2 := PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM hm₂₂
    anisotropicEmbedSym0_neg (φ.toLp (ENNReal.ofReal 2) volume)
  have hm22_2 := PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM_eq_fourierMultiplierCLM
    hm₂₂ kpEmbedSym0Lp kpEmbedSym0_memLp_top.coeFn_toLp
    (Complex.ofRealCLM.compLpL (ENNReal.ofReal 2) volume (φ.toLp (ENNReal.ofReal 2) volume)) Hk
    (by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
          (φ.toLp (ENNReal.ofReal 2) volume),
        φ.coeFn_toLp (p := ENNReal.ofReal 2) (by positivity) volume,
        ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (φ.toLp 2 volume),
        φ.coeFn_toLp (p := 2) (by simp) volume] with z ha hb hc hd
      dsimp only [Hk]; rw [ha, Complex.ofRealCLM_apply, hb, hc, Complex.ofRealCLM_apply, hd])
  rw [← φ.toLp_of_ne_zero (p := ENNReal.ofReal (6 / 5)) (by positivity),
    ← φ.toLp_of_ne_zero (p := ENNReal.ofReal 2) (by positivity)] at hcons
  rw [hT6_int, hadj, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hm22_2, ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂
        (φ.toLp (ENNReal.ofReal 2) volume)),
    hcons, coeFn_castLpRealTwo (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅
      (φ.toLp (ENNReal.ofReal (6 / 5)) volume)), ρ.coeFn_toLp (p := 2) (by simp) volume]
    with z hz1 hz2 hz3 hcast hz4
  have hL : (Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp Hk : E₂ → ℂ) z =
      ((PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅
        (φ.toLp (ENNReal.ofReal (6 / 5)) volume) z : ℝ) : ℂ) := by
    rw [← hz1, ← hC2, hz2, Complex.ofRealCLM_apply, hz3]
  rw [RCLike.inner_apply, hL, ← hcast, hz4, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

private lemma tendsto_integral_kpHigh_mul_B (ρ : 𝓢(E₂, ℂ)) {C₂₆ C₆₅ : ℝ}
    (hm₂₆ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 6 C₂₆ anisotropicEmbedSym0)
    (hm₆₅ : TauCeti.PDE.IsEuclideanLpMultiplier 2 (6 / 5) 2 C₆₅ anisotropicEmbedSym0)
    {g_high : E₂ → ℝ} (hg_high : MemLp g_high (ENNReal.ofReal (6 / 5)) volume)
    (hB_tend6 : Tendsto (fun n ↦ (kpCutB ρ n).toLp (ENNReal.ofReal 6) volume) atTop
      (𝓝 (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆
        (ρ.toLp (ENNReal.ofReal 2) volume))))
    (hT₆_eq_T₂ : (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆
        (ρ.toLp (ENNReal.ofReal 2) volume) : E₂ → ℂ) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ kpEmbedSym0Lp (ρ.toLp 2 volume)) :
    let t₆₅ : Lp ℝ 2 volume := castLpRealTwo
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅ (hg_high.toLp g_high))
    Tendsto (fun n ↦ ∫ z : E₂, (g_high z : ℂ) * kpCutB ρ n z) atTop
      (𝓝 (∫ z : E₂, ρ z * (t₆₅ z : ℂ))) := by
  intro t₆₅
  have : ENNReal.HolderConjugate (ENNReal.ofReal (6 / 5)) (ENNReal.ofReal 6) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num⟩
  let T₆ρ : Lp ℂ (ENNReal.ofReal 6) volume :=
    PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₆ (ρ.toLp (ENNReal.ofReal 2) volume)
  let Gh_lp : Lp ℂ (ENNReal.ofReal (6 / 5)) volume :=
    Complex.ofRealCLM.compLpL (ENNReal.ofReal (6 / 5)) volume (hg_high.toLp g_high)
  let L := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume : Measure E₂)
    (ENNReal.ofReal (6 / 5)) (ENNReal.ofReal 6)
  let P := L Gh_lp
  have hid (n : ℕ) : ∫ z : E₂, (g_high z : ℂ) * kpCutB ρ n z =
      P ((kpCutB ρ n).toLp (ENNReal.ofReal 6) volume) := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (hg_high.toLp g_high),
      hg_high.coeFn_toLp,
      (kpCutB ρ n).coeFn_toLp (p := ENNReal.ofReal 6) (by positivity) volume] with z h1 h2 h3
    change _ = ((Gh_lp : E₂ → ℂ) z) * ((kpCutB ρ n).toLp (ENNReal.ofReal 6) volume : E₂ → ℂ) z
    rw [h1, Complex.ofRealCLM_apply, h2, h3]
  have hP_lim : P T₆ρ = ∫ z : E₂, ρ z * (t₆₅ z : ℂ) := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := E₂) (F := ℝ) (μ := volume)
      (p := ENNReal.ofReal (6 / 5)) ENNReal.ofReal_ne_top
    choose hk hk_dist using fun k : ℕ ↦
      Metric.denseRange_iff.mp hdense (hg_high.toLp g_high) (1 / ((k : ℝ) + 1)) (by positivity)
    have hk_tend : Tendsto (fun k ↦ (hk k).toLp (ENNReal.ofReal (6 / 5)) volume) atTop
        (𝓝 (hg_high.toLp g_high)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk_ge ↦ ?_⟩; rw [dist_comm, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ)]
      exact (hk_dist k).trans_le ((one_div_le_one_div (by positivity) (by positivity)).2
        (by exact_mod_cast Nat.add_le_add_right hk_ge 1) |>.trans hN.le)
    have hLHS_k : Tendsto (fun k : ℕ ↦ ∫ z : E₂, (hk k z : ℂ) * (T₆ρ : E₂ → ℂ) z) atTop
        (𝓝 (P T₆ρ)) := by
      have hG_tend :=
        ((Complex.ofRealCLM.compLpL (ENNReal.ofReal (6 / 5)) volume).continuous.tendsto _).comp
          hk_tend
      have hc := ((L.flip T₆ρ).continuous.tendsto Gh_lp).comp hG_tend
      refine hc.congr fun k ↦ ?_
      change L (Complex.ofRealCLM.compLpL (ENNReal.ofReal (6 / 5)) volume
        ((hk k).toLp (ENNReal.ofReal (6 / 5)) volume)) T₆ρ = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
          ((hk k).toLp (ENNReal.ofReal (6 / 5)) volume),
        (hk k).coeFn_toLp (p := ENNReal.ofReal (6 / 5)) (by positivity) volume] with z h1 h2
      rw [ContinuousLinearMap.mul_apply', h1, Complex.ofRealCLM_apply, h2]
    have hRHS_k : Tendsto (fun k ↦ ∫ z : E₂, ρ z *
        (castLpRealTwo (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅
          ((hk k).toLp (ENNReal.ofReal (6 / 5)) volume)) z : ℂ)) atTop
        (𝓝 (∫ z : E₂, ρ z * (t₆₅ z : ℂ))) := by
      have h1 := ((PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM
        hm₆₅).continuous.tendsto _).comp hk_tend
      have h2 := (castLpRealTwo.continuous.tendsto _).comp h1
      have hFk_tend := ((Complex.ofRealCLM.compLpL 2 volume).continuous.tendsto _).comp h2
      have hinner : Tendsto (fun k ↦ ⟪Complex.ofRealCLM.compLpL 2 volume
            (castLpRealTwo (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅
              ((hk k).toLp (ENNReal.ofReal (6 / 5)) volume))), ρ.toLp 2 volume⟫_ℂ) atTop
          (𝓝 ⟪Complex.ofRealCLM.compLpL 2 volume t₆₅, ρ.toLp 2 volume⟫_ℂ) :=
        ((Continuous.inner continuous_id continuous_const).tendsto _).comp hFk_tend
      rw [inner_ofReal_lp_eq t₆₅ ρ] at hinner
      exact hinner.congr' (Eventually.of_forall fun k ↦ inner_ofReal_lp_eq _ ρ)
    obtain ⟨C₂₂, -, hm₂₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 2)
      (by norm_num) (by norm_num) (by norm_num)
    exact tendsto_nhds_unique hLHS_k (hRHS_k.congr' (Eventually.of_forall fun k ↦
      (kpHigh_schwartz_pairing_eq ρ hm₂₂ hm₂₆ hm₆₅ hT₆_eq_T₂ (hk k)).symm))
  simp_rw [hid, ← hP_lim]; exact (P.continuous.tendsto T₆ρ).comp hB_tend6

/-- **Weak KP-II resolvent representation**: every weak solution `u : PlanarKPEnergy` satisfies
$u = T_{m_0}^{(2 \to 2)}(g_2) + T_{m_0}^{(6/5 \to 2)}(g_{\mathrm{high}})$ almost everywhere,
where $g_2 = \mathrm{kpResolventLowPart}\,\lambda\,f\,u$ and
$g_{\mathrm{high}} = \mathrm{kpResolventHighPart}\,f\,u$. -/
theorem val_ae_eq_kpEmbedSym0_add_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hweak : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lambda_ * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, f (u.val z) * v.val z = 0)
    {C₂ C₆₅ : ℝ} (hm₂ : TauCeti.PDE.IsEuclideanLpMultiplier 2 2 2 C₂ anisotropicEmbedSym0)
    (hm₆₅ : TauCeti.PDE.IsEuclideanLpMultiplier 2 (6 / 5) 2 C₆₅ anisotropicEmbedSym0) :
    let g₂ := kpResolventLowPart lambda_ f u
    let g_high := kpResolventHighPart f u
    have hg₂ : MemLp g₂ (ENNReal.ofReal 2) volume :=
      memLp_kpResolventLowPart lambda_ u hf hq hqp hC hfb
    have hg_high : MemLp g_high (ENNReal.ofReal (6 / 5)) volume :=
      memLp_kpResolventHighPart_six_fifths u hf hqp hp hC hfb
    (u.val : E₂ → ℝ) =ᵐ[volume] fun z ↦
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂) z : ℝ) +
        (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅
          (hg_high.toLp g_high) z : ℝ) := by
  intro g₂ g_high hg₂ hg_high
  have : ENNReal.HolderConjugate (ENNReal.ofReal (6 / 5)) (ENNReal.ofReal 6) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num⟩
  obtain ⟨C₁, hC₁, hderiv_bd⟩ := exists_kpChi_deriv_bound
  obtain ⟨C₂₆, -, hm₂₆⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 6)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂₁₂, -, hm₂₁₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 12)
    (by norm_num) (by norm_num) (by norm_num)
  let U : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume u.val
  let t₂ : Lp ℝ 2 volume := castLpRealTwo
    (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂))
  let t₆₅ : Lp ℝ 2 volume := castLpRealTwo
    (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅ (hg_high.toLp g_high))
  let target : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume (t₂ + t₆₅)
  have hU_eq : U = target := by
    refine Lp.ext (MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq U
      ((Lp.memLp target).locallyIntegrable (by norm_num)) fun ρ ↦ ?_)
    rw [Lp.toTemperedDistribution_apply]
    obtain ⟨hA_tend, hB_tend2, hB_tend6, hT₆_eq_T₂⟩ :=
      kpCut_B_tendsto ρ hC₁ hderiv_bd hm₂₆ hm₂₁₂
    have hLHS_tend : Tendsto (fun n ↦ ∫ z : E₂, (u.val z : ℂ) * kpCutA ρ n z) atTop
        (𝓝 (∫ z : E₂, ρ z • U z)) := by
      have hid (n : ℕ) : ∫ z : E₂, (u.val z : ℂ) * kpCutA ρ n z =
          ⟪U, (kpCutA ρ n).toLp 2 volume⟫_ℂ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM u.val,
          (kpCutA ρ n).coeFn_toLp (p := 2) (by simp) volume] with z h1 h2
        dsimp only [U]; rw [RCLike.inner_apply, h1, Complex.ofRealCLM_apply, h2]; simp [mul_comm]
      simp_rw [hid]
      have hU_in : ⟪U, ρ.toLp 2 volume⟫_ℂ = ∫ z : E₂, ρ z • (U : E₂ → ℂ) z := by
        rw [inner_ofReal_lp_eq u.val ρ]; refine integral_congr_ae ?_
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM u.val] with z hz
        rw [hz, Complex.ofRealCLM_apply, smul_eq_mul]
      rw [← hU_in]
      exact (Continuous.inner continuous_const continuous_id).tendsto _ |>.comp hA_tend
    have hRHS_g2 := tendsto_integral_kpLow_mul_B ρ hm₂ hg₂ hB_tend2
    have hRHS_gh := tendsto_integral_kpHigh_mul_B ρ hm₂₆ hm₆₅ hg_high hB_tend6 hT₆_eq_T₂
    have heq_n (n : ℕ) : ∫ z : E₂, (u.val z : ℂ) * kpCutA ρ n z =
        ∫ z : E₂, (g₂ z : ℂ) * kpCutB ρ n z + (g_high z : ℂ) * kpCutB ρ n z := by
      change ∫ z : E₂, (u.val z : ℂ) *
          (-Δ (kpCutPsi ρ n) z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} (kpCutPsi ρ n)))) z) = _
      rw [weak_kp_complex_schwartz hf hq hqp hp hC hfb hweak (kpCutPsi ρ n)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      change _ = (g₂ z : ℂ) * (-∂_{e₀} (∂_{e₀} (kpCutPsi ρ n)) z) +
        (g_high z : ℂ) * (-∂_{e₀} (∂_{e₀} (kpCutPsi ρ n)) z)
      dsimp only [g₂, g_high]
      rw [← add_mul, ← Complex.ofReal_add, kpResolventLowPart_add_highPart]
    have hρt2 : Integrable (fun z : E₂ ↦ ρ z * (t₂ z : ℂ)) volume :=
      (ρ.memLp 2 (by simp) volume).integrable_mul (Complex.ofRealCLM.comp_memLp' (Lp.memLp t₂))
    have hρt65 : Integrable (fun z : E₂ ↦ ρ z * (t₆₅ z : ℂ)) volume :=
      (ρ.memLp 2 (by simp) volume).integrable_mul (Complex.ofRealCLM.comp_memLp' (Lp.memLp t₆₅))
    have hRHS_sum : Tendsto (fun n ↦
          ∫ z : E₂, (g₂ z : ℂ) * kpCutB ρ n z + (g_high z : ℂ) * kpCutB ρ n z) atTop
        (𝓝 (∫ z : E₂, ρ z * (t₂ z : ℂ) + ρ z * (t₆₅ z : ℂ))) := by
      have hg₂' : MemLp g₂ 2 volume := by simpa using hg₂
      have hg2_int (n : ℕ) : Integrable (fun z : E₂ ↦ (g₂ z : ℂ) * kpCutB ρ n z) volume :=
        (Complex.ofRealCLM.comp_memLp' hg₂').integrable_mul
          ((kpCutB ρ n).memLp 2 (by simp) volume)
      have hgh_int (n : ℕ) : Integrable (fun z : E₂ ↦ (g_high z : ℂ) * kpCutB ρ n z) volume :=
        memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
          (Complex.ofRealCLM.comp_memLp' hg_high)
          ((kpCutB ρ n).memLp (ENNReal.ofReal 6) (by positivity) volume))
      have hadd := hRHS_g2.add hRHS_gh
      change Tendsto (fun n ↦ (∫ z : E₂, (g₂ z : ℂ) * kpCutB ρ n z) +
          ∫ z : E₂, (g_high z : ℂ) * kpCutB ρ n z) atTop
        (𝓝 ((∫ z : E₂, ρ z * (t₂ z : ℂ)) + ∫ z : E₂, ρ z * (t₆₅ z : ℂ))) at hadd
      simp_rw [← integral_add (hg2_int _) (hgh_int _), ← integral_add hρt2 hρt65] at hadd
      exact hadd
    have hLHS_lim := tendsto_nhds_unique (hLHS_tend.congr fun n ↦ heq_n n) hRHS_sum
    have h_target_int : ∫ z : E₂, ρ z • (target : E₂ → ℂ) z =
        ∫ z : E₂, ρ z * (t₂ z : ℂ) + ρ z * (t₆₅ z : ℂ) := integral_congr_ae <| by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (t₂ + t₆₅),
        Lp.coeFn_add t₂ t₆₅] with z h1 h2
      change ρ z • (Complex.ofRealCLM.compLpL 2 volume (t₂ + t₆₅) : E₂ → ℂ) z = _
      rw [h1, Complex.ofRealCLM_apply, h2, Pi.add_apply, Complex.ofReal_add, smul_eq_mul, mul_add]
    exact hLHS_lim.trans h_target_int.symm
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM u.val,
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (t₂ + t₆₅), Lp.coeFn_add t₂ t₆₅,
    coeFn_castLpRealTwo (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂ (hg₂.toLp g₂)),
    coeFn_castLpRealTwo
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₆₅ (hg_high.toLp g_high))]
    with z h1 h2 h3 ht2 ht65
  apply Complex.ofReal_injective
  have h12 : (U : E₂ → ℂ) z = (target : E₂ → ℂ) z := by rw [hU_eq]
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.ofRealCLM_apply, h3, Pi.add_apply, ht2, ht65]
    at h12
  exact h12

end WeakResolventRepresentation
end PlanarKP
