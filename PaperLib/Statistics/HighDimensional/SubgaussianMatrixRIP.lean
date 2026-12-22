module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Normed.Group.Cover
public import TauCeti.Probability.Moments.SubExponential

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orlicz $\psi_1/\psi_2$ Calculus, Sub-Gaussian Matrix Rank-RIP, and Spectral Noise Concentration

Reusable non-asymptotic high-dimensional matrix concentration infrastructure built on `PaperLib`
exponential-power Orlicz norms (`expPowerYoung`, `orliczPsiNorm`), `TauCeti` sub-exponential
Bernstein concentration and volumetric covering bounds, and `PaperLib` compact real SVD:

1. **Orlicz $\psi_1/\psi_2$ calculus & Bernstein**: extended-to-real Luxemburg bridge, $\psi_p$
   exponential tail ($p \ge 1$), $\|U V\|_{\psi_1} \le \|U\|_{\psi_2} \|V\|_{\psi_2}$, constant
   $\psi_1$ bound, centered $\psi_1 \to$ `HasSubexponentialMGF X (3 * K) μ`, Bernstein inequality
   ($C_{\mathrm{B}} = 12$), and Euclidean sphere-net operator-norm discretization.
2. **Sub-Gaussian matrix rank-RIP**: pure-proof under standard Lean axioms via a three-factor
   compact-SVD $(1/12)$-net
   and three-step same-factor rank-$\le q$ polarization ($C_{\mathrm{D}} = 124416$).
3. **RIP-to-operator-norm polarization & noise concentration**: $\|M\|_F \le \sqrt{s}\, \|M\|_2$,
   symmetric-operator polarization, and spectral-norm tail concentration for
   $n^{-1} \sum_i \varepsilon_i A_i$ (constant $192 K_A K_\varepsilon$).
4. **Constructive nontrivial witnesses**: Rademacher witnesses on `Bool` and `Fin 2` operators.

## Main declarations

- Orlicz/Bernstein & nets: `eLuxemburgNorm_expPowerYoung_le_ofReal_iff`,
  `measureReal_abs_ge_le_of_eLuxemburgNorm_expPowerYoung`,
  `eLuxemburgNorm_expPowerYoung_one_mul_le`,
  `hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one`, `bernstein_orliczPsi1_tail`,
  `exists_finset_isCover_sphere_euclideanSpace`, `spectralNorm_le_of_isCover_sphere`.
- Matrix RIP & noise concentration: `subgaussian_matrix_rank_rip`,
  `frobenius_norm_le_sqrt_rank_mul_spectralNorm`, `spectralNorm_le_of_rank_rip`,
  `subgaussian_noise_matrix_spectralNorm_tail`.

## References

* Sara Fridovich-Keil, Fabrizio Valdivia, Gordon Wetzstein, Benjamin Recht, Mahdi
  Soltanolkotabi, *Gradient Descent Provably Solves Nonlinear Tomographic Reconstruction*,
  arXiv:2310.03956 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Orlicz $\psi_1/\psi_2$ Calculus, Bernstein Tail, and Sphere Nets -/

section OrliczCalculus

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- Equivalence between an extended $\psi_p$-Luxemburg norm bound `≤ ENNReal.ofReal K` (`0 ≤ K`)
and finiteness together with `orliczPsiNorm p X μ ≤ K`. -/
theorem eLuxemburgNorm_expPowerYoung_le_ofReal_iff [SeminormedAddCommGroup E]
    {p K : ℝ} (hK : 0 ≤ K) {X : Ω → E} {μ : Measure Ω} :
    MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≤ ENNReal.ofReal K ↔
      MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≠ ⊤ ∧ orliczPsiNorm p X μ ≤ K := by
  constructor
  · intro hle
    refine ⟨(hle.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
    rw [orliczPsiNorm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hK)
  · rintro ⟨hfin, hle⟩
    rw [orliczPsiNorm_def] at hle
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle

private lemma lintegral_exp_div_rpow_le_two {p K : ℝ} (hp : 1 ≤ p) (hK : 0 < K)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ p)) ∂μ ≤ 2 := by
  set c : ℝ≥0 := Real.toNNReal K
  have hc_coe : (c : ℝ) = K := Real.coe_toNNReal K hK.le
  have hint1 : ∫⁻ ω, expPowerYoung p (‖X ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung hp) hX
      (Real.toNNReal_pos.2 hK)).1 (by rwa [← ENNReal.ofReal_coe_nnreal, hc_coe])
  have hadd : (∫⁻ ω, expPowerYoung p (‖X ω‖₊ / c) ∂μ) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ p)) ∂μ := by
    rw [← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun ω ↦ ?_
    have hge1 : 1 ≤ Real.exp ((|X ω| / K) ^ p) :=
      Real.one_le_exp (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) p)
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.2 hge1) zero_le_one, sub_add_cancel]
  rw [← hadd, show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 by simp]
  exact (add_le_add_left hint1 1).trans_eq one_add_one_eq_two

/-- **Exponential tail decay from $\psi_p$-Orlicz norm**: for $p \ge 1$, $K > 0$, and $u \ge 0$,
$\mathbb{P}(|X| \ge u) \le 2 \exp(-(u / K)^p)$ whenever $\|X\|_{\psi_p}^{\mathrm{ext}} \le K$. -/
theorem measureReal_abs_ge_le_of_eLuxemburgNorm_expPowerYoung {p K u : ℝ} (hp : 1 ≤ p)
    (hK : 0 < K) (hu : 0 ≤ u) {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≤ ENNReal.ofReal K) :
    μ.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-((u / K) ^ p)) := by
  have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp ((|X ω| / K) ^ p))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
      (((continuous_abs.div_const K).comp_aestronglyMeasurable hX).aemeasurable.pow_const p))
  have hsub : {ω | u ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (Real.exp ((u / K) ^ p)) ≤
      ENNReal.ofReal (Real.exp ((|X ω| / K) ^ p))} := fun _ hω ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Real.rpow_le_rpow
      (div_nonneg hu hK.le) (div_le_div_of_nonneg_right hω hK.le) (zero_le_one.trans hp)))
  have hmk : ENNReal.ofReal (Real.exp ((u / K) ^ p)) * μ {ω | u ≤ |X ω|} ≤ 2 :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral₀ hmeas _).trans (lintegral_exp_div_rpow_le_two hp hK hX hnorm))
  have hreal : Real.exp ((u / K) ^ p) * μ.real {ω | u ≤ |X ω|} ≤ 2 := by
    have hto := ENNReal.toReal_mono ENNReal.ofNat_ne_top hmk
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofNat] at hto
  calc
    μ.real {ω | u ≤ |X ω|}
        = Real.exp (-((u / K) ^ p)) * (Real.exp ((u / K) ^ p) * μ.real {ω | u ≤ |X ω|}) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-((u / K) ^ p)) * 2 := mul_le_mul_of_nonneg_left hreal (Real.exp_nonneg _)
    _ = 2 * Real.exp (-((u / K) ^ p)) := mul_comm _ _

/-- **Sub-Gaussian product inequality (extended Luxemburg form)**: for any two a.e. strongly
measurable real functions $U, V$, $\|U V\|_{\psi_1}^{\mathrm{ext}} \le
\|U\|_{\psi_2}^{\mathrm{ext}} \|V\|_{\psi_2}^{\mathrm{ext}}$. -/
theorem eLuxemburgNorm_expPowerYoung_one_mul_le {U V : Ω → ℝ} {μ : Measure Ω}
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ U ω * V ω) μ ≤
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) U μ *
        MeasureTheory.eLuxemburgNorm (expPowerYoung 2) V μ := by
  have hY1 := isYoungFunction_expPowerYoung (p := 1) le_rfl
  have hY2 := isYoungFunction_expPowerYoung (p := 2) one_le_two
  have hzero : (fun ω ↦ U ω * V ω) =ᵐ[μ] 0 →
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ U ω * V ω) μ = 0 := fun hae ↦ by
    rw [MeasureTheory.eLuxemburgNorm_congr_ae hae,
      MeasureTheory.eLuxemburgNorm_zero_of_map_zero hY1.map_zero]
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) U μ) 0 with hU0 | hU0
  · rw [hzero (((MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero hY2 hU).1 hU0).mono
      fun _ h ↦ by simp [h])]; exact zero_le
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) V μ) 0 with hV0 | hV0
  · rw [hzero (((MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero hY2 hV).1 hV0).mono
      fun _ h ↦ by simp [h])]; exact zero_le
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) U μ) ⊤ with hUtop | hUfin
  · rw [hUtop, ENNReal.top_mul hV0]; exact le_top
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) V μ) ⊤ with hVtop | hVfin
  · rw [hVtop, ENNReal.mul_top hU0]; exact le_top
  lift MeasureTheory.eLuxemburgNorm (expPowerYoung 2) U μ to ℝ≥0 using hUfin with a ha
  lift MeasureTheory.eLuxemburgNorm (expPowerYoung 2) V μ to ℝ≥0 using hVfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hU0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hV0)
  have hintU := (MeasureTheory.eLuxemburgNorm_le_coe_iff hY2 hU ha0).1 ha.symm.le
  have hintV := (MeasureTheory.eLuxemburgNorm_le_coe_iff hY2 hV hb0).1 hb.symm.le
  rw [← ENNReal.coe_mul]
  refine (MeasureTheory.eLuxemburgNorm_le_coe_iff (f := U * V) hY1 (hU.mul hV)
    (mul_pos ha0 hb0)).2 ?_
  have hpt : ∀ ω, expPowerYoung 1 (‖(U * V) ω‖₊ / (a * b)) ≤
      ENNReal.ofReal (1 / 2) * expPowerYoung 2 (‖U ω‖₊ / a) +
        ENNReal.ofReal (1 / 2) * expPowerYoung 2 (‖V ω‖₊ / b) := fun ω ↦ by
    set x : ℝ := |U ω| / (a : ℝ); set y : ℝ := |V ω| / (b : ℝ)
    have hxy : |U ω * V ω| / ((a * b : ℝ≥0) : ℝ) ≤ (1 / 2) * x ^ 2 + (1 / 2) * y ^ 2 := by
      rw [show |U ω * V ω| / ((a * b : ℝ≥0) : ℝ) = x * y by
        simp only [x, y, abs_mul, NNReal.coe_mul]; ring]
      nlinarith [sq_nonneg (x - y)]
    have hexp_conv := convexOn_exp.2 (mem_univ (x ^ 2)) (mem_univ (y ^ 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hexp_conv
    have hle : Real.exp (|U ω * V ω| / ((a * b : ℝ≥0) : ℝ)) - 1 ≤
        (1 / 2) * (Real.exp (x ^ 2) - 1) + (1 / 2) * (Real.exp (y ^ 2) - 1) := by
      linarith [Real.exp_le_exp.2 hxy]
    have hx0 : 0 ≤ Real.exp (x ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (sq_nonneg x))
    have hy0 : 0 ≤ Real.exp (y ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (sq_nonneg y))
    simp only [Pi.mul_apply, expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      Real.rpow_one, Real.rpow_two]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)])
  have hmU : AEMeasurable (fun ω ↦ ENNReal.ofReal (1 / 2) * expPowerYoung 2 (‖U ω‖₊ / a)) μ :=
    (hY2.measurable.comp_aemeasurable (hU.nnNorm.aemeasurable.div_const a)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' hmU, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (add_le_add (mul_le_mul_of_nonneg_left hintU zero_le)
    (mul_le_mul_of_nonneg_left hintV zero_le)).trans_eq (by
      rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- **Sub-Gaussian product inequality (real Orlicz norm form)**: when both $U$ and $V$ have
finite $\psi_2$-Orlicz norm, $\|U V\|_{\psi_1} \le \|U\|_{\psi_2} \|V\|_{\psi_2}$. -/
theorem orliczPsiNorm_one_mul_le {U V : Ω → ℝ} {μ : Measure Ω}
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    (hUfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) U μ ≠ ⊤)
    (hVfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) V μ ≠ ⊤) :
    orliczPsiNorm 1 (fun ω ↦ U ω * V ω) μ ≤ orliczPsiNorm 2 U μ * orliczPsiNorm 2 V μ := by
  rw [orliczPsiNorm_def, orliczPsiNorm_def, orliczPsiNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hUfin hVfin)
    (eLuxemburgNorm_expPowerYoung_one_mul_le hU hV)

/-- Extended $\psi_1$-Orlicz norm bound for a constant function on a probability space:
$\|c\|_{\psi_1}^{\mathrm{ext}} \le |c| / \log 2$. -/
theorem eLuxemburgNorm_expPowerYoung_one_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun _ ↦ c) μ ≤
      ENNReal.ofReal (|c| / Real.log 2) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_div, ENNReal.ofReal_zero]
    exact (MeasureTheory.eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero zero_lt_one) μ).le
  · have hr_pos : 0 < |c| / Real.log 2 := div_pos (abs_pos.2 hc) (Real.log_pos one_lt_two)
    set r : ℝ≥0 := Real.toNNReal (|c| / Real.log 2)
    have hr_coe : (r : ℝ) = |c| / Real.log 2 := Real.coe_toNNReal _ hr_pos.le
    rw [← hr_coe, ENNReal.ofReal_coe_nnreal,
      MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
        aestronglyMeasurable_const (Real.toNNReal_pos.2 hr_pos)]
    have h1 : ∀ _ : Ω, expPowerYoung 1 (‖c‖₊ / r) ≤ 1 := fun _ ↦ le_of_eq (by
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hr_coe,
        div_div_cancel₀ (abs_pos.2 hc).ne', Real.rpow_one, Real.exp_log zero_lt_two]; norm_num)
    exact (lintegral_mono h1).trans (by simp)

private lemma nonneg_on_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t ≥ 0, 0 ≤ f' t) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ f y :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact hpos t (interior_Ici (a := (0 : ℝ)) ▸ ht).le)
    (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy)

private lemma exp_sub_one_sub_le_half_sq_mul_exp_abs (y : ℝ) :
    Real.exp y - 1 - y ≤ (1 / 2) * y ^ 2 * Real.exp |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    let g : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 * Real.exp t - (Real.exp t - 1 - t)
    let g' : ℝ → ℝ := fun t ↦ (t + (1 / 2) * t ^ 2 - 1) * Real.exp t + 1
    have hg'_nn : ∀ t ≥ 0, 0 ≤ g' t := fun t ht ↦
      nonneg_on_Ici_of_hasDerivAt (f' := fun z ↦ (2 * z + (1 / 2) * z ^ 2) * Real.exp z)
        (by simp [g'])
        (fun z ↦ by
          have h1 : HasDerivAt (fun w : ℝ ↦ w + (1 / 2) * w ^ 2 - 1) (1 + z) z :=
            (((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))).sub_const
              1).congr_deriv (by ring)
          exact ((h1.mul (Real.hasDerivAt_exp z)).add_const 1).congr_deriv (by ring))
        (fun z hz ↦ by positivity) ht
    have hg_nn : 0 ≤ g y := nonneg_on_Ici_of_hasDerivAt (f' := g') (by simp [g])
      (fun z ↦ by
        have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2) * w ^ 2 * Real.exp w)
            ((z + (1 / 2) * z ^ 2) * Real.exp z) z :=
          (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp z)).congr_deriv
            (by ring)
        exact (h1.sub (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z))).congr_deriv
          (by dsimp only [g']; ring))
      hg'_nn hy
    dsimp only [g] at hg_nn; linarith
  · set x : ℝ := -y; have hx : 0 ≤ x := by linarith
    rw [abs_of_neg hy, show y ^ 2 = x ^ 2 by dsimp only [x]; ring]
    have hh_nn : 0 ≤ (1 / 2) * x ^ 2 - (Real.exp (-x) - 1 + x) :=
      nonneg_on_Ici_of_hasDerivAt (f' := fun z ↦ z + Real.exp (-z) - 1) (by simp)
        (fun z ↦ (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).sub
          ((((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).sub_const 1).add
            (hasDerivAt_id z))).congr_deriv (by ring))
        (fun z _ ↦ by linarith [Real.add_one_le_exp (-z)]) hx
    have h1 : Real.exp y - 1 - y ≤ (1 / 2) * x ^ 2 := by
      dsimp only [x] at hh_nn; rw [show -(-y) = y by ring] at hh_nn; linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx))

private lemma integrable_exp_abs_div_of_eLuxemburgNorm_one {K : ℝ} (hK : 0 < K)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal K) :
    Integrable (fun ω ↦ Real.exp (|X ω| / K)) μ ∧ ∫ ω, Real.exp (|X ω| / K) ∂μ ≤ 2 := by
  have hint_l : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / K)) ∂μ ≤ 2 := by
    simpa only [Real.rpow_one] using lintegral_exp_div_rpow_le_two le_rfl hK hX hnorm
  have hint : Integrable (fun ω ↦ Real.exp (|X ω| / K)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((continuous_abs.div_const K).comp_aestronglyMeasurable hX))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).1 (hint_l.trans_lt ENNReal.ofNat_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_le hint_l)
  exact ⟨hint, by rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofNat] at hreal⟩

private lemma integrable_of_eLuxemburgNorm_expPowerYoung_one {K : ℝ} (hK : 0 < K)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal K) :
    Integrable X μ :=
  ((integrable_exp_abs_div_of_eLuxemburgNorm_one hK hX hnorm).1.const_mul K).mono' hX
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact ((div_le_iff₀ hK).1 (by linarith [Real.add_one_le_exp (|X ω| / K)])).trans_eq
        (mul_comm _ _))

/-- **Centered $\psi_1$-Orlicz to sub-exponential MGF bridge**: if $\mathbb{E}[X] = 0$ and
$\|X\|_{\psi_1}^{\mathrm{ext}} \le K$ ($K > 0$), then $X$ satisfies
`TauCeti.Probability.HasSubexponentialMGF X (3 * K) μ`. -/
theorem hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one {K : ℝ} (hK : 0 < K)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal K) :
    TauCeti.Probability.HasSubexponentialMGF X (3 * K) μ := by
  obtain ⟨hint_exp, hval_exp⟩ := integrable_exp_abs_div_of_eLuxemburgNorm_one hK hX hnorm
  have hX_int := integrable_of_eLuxemburgNorm_expPowerYoung_one hK hX hnorm
  have h3K : 0 < 3 * K := by positivity
  have hstep : ∀ t : ℝ, |t| ≤ (3 * K)⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧
        ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp ((3 * K) ^ 2 * t ^ 2) := fun t ht ↦ by
    set s : ℝ := |t| * K
    have hs13 : s ≤ 1 / 3 := by
      have := (mul_le_mul_of_nonneg_right ht h3K.le).trans_eq (inv_mul_cancel₀ h3K.ne')
      dsimp only [s]; linarith
    have hint_t : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
      hint_exp.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul, show |t| * |X ω| = s * (|X ω| / K) by dsimp only [s]; field_simp [hK.ne']]
          exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hK.le) (by linarith))
    refine ⟨hint_t, ?_⟩
    have hpt : ∀ ω, Real.exp (t * X ω) - 1 - t * X ω ≤
        (9 / 2) * s ^ 2 * Real.exp (|X ω| / K) := fun ω ↦ by
      set u : ℝ := |X ω| / K; have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hK.le
      have hbase := exp_sub_one_sub_le_half_sq_mul_exp_abs (t * X ω)
      rw [← sq_abs (t * X ω), show |t * X ω| = s * u by
        rw [abs_mul]; dsimp only [s, u]; field_simp [hK.ne'], mul_pow] at hbase
      have hu_exp : u ^ 2 * Real.exp ((1 / 3) * u) ≤ 9 * Real.exp u := by
        have hsq : ((1 / 3) * u) ^ 2 ≤ (Real.exp ((1 / 3) * u)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 / 3) * u)]) 2
        have hexp2 : (Real.exp ((1 / 3) * u)) ^ 2 = Real.exp ((2 / 3) * u) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hu2 : u ^ 2 ≤ 9 * Real.exp ((2 / 3) * u) := by rw [hexp2] at hsq; linarith
        exact (mul_le_mul_of_nonneg_right hu2 (Real.exp_nonneg _)).trans_eq (by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
      calc
        Real.exp (t * X ω) - 1 - t * X ω
            ≤ (1 / 2) * (s ^ 2 * u ^ 2) * Real.exp (s * u) := hbase
        _ ≤ (1 / 2) * s ^ 2 * (u ^ 2 * Real.exp ((1 / 3) * u)) := by
              rw [show (1 / 2) * s ^ 2 * (u ^ 2 * Real.exp ((1 / 3) * u)) =
                (1 / 2) * (s ^ 2 * u ^ 2) * Real.exp ((1 / 3) * u) by ring]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs13 hu0)) (by positivity)
        _ ≤ (9 / 2) * s ^ 2 * Real.exp u := by
              rw [show (9 / 2) * s ^ 2 * Real.exp u = (1 / 2) * s ^ 2 * (9 * Real.exp u) by ring]
              exact mul_le_mul_of_nonneg_left hu_exp (by positivity)
    have hs1 : Integrable (fun ω ↦ Real.exp (t * X ω) - 1) μ := hint_t.sub (integrable_const 1)
    have hint_lhs : Integrable (fun ω ↦ Real.exp (t * X ω) - 1 - t * X ω) μ :=
      hs1.sub (hX_int.const_mul t)
    have hmono := integral_mono hint_lhs (hint_exp.const_mul ((9 / 2) * s ^ 2)) hpt
    have hlhs : ∫ ω, (Real.exp (t * X ω) - 1 - t * X ω) ∂μ = (∫ ω, Real.exp (t * X ω) ∂μ) - 1 := by
      rw [integral_sub hs1 (hX_int.const_mul t), integral_sub hint_t (integrable_const 1),
        integral_const_mul]; simp [hmean]
    rw [hlhs, integral_const_mul] at hmono
    have hle_exp : ∫ ω, Real.exp (t * X ω) ∂μ ≤ 1 + (3 * K) ^ 2 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hval_exp (by positivity : 0 ≤ (9 / 2) * s ^ 2)
      have hs_sq : 9 * s ^ 2 = (3 * K) ^ 2 * t ^ 2 := by dsimp only [s]; rw [mul_pow, sq_abs]; ring
      linarith
    exact hle_exp.trans (by linarith [Real.add_one_le_exp ((3 * K) ^ 2 * t ^ 2)])
  exact ⟨h3K, hX_int, fun t ht ↦ by simpa [hmean] using (hstep t ht).1,
    fun t ht ↦ by simpa [mgf, hmean] using (hstep t ht).2⟩

/-- **Sub-exponential Bernstein inequality for $\psi_1$-Orlicz random variables (closed tail)**:
with explicit constant $C_{\mathrm{B}} = 12$, for independent centered $X_1, \dots, X_n$ with
$\|X_i\|_{\psi_1}^{\mathrm{ext}} \le K$ ($K > 0$, $n \ge 1$) and $x > 0$,
$\mathbb{P}(|n^{-1} \sum_i X_i| \ge 12 K (\sqrt{x/n} + x/n)) \le 2 e^{-x}$. -/
theorem bernstein_orliczPsi1_tail_le {n : ℕ} (hn : 1 ≤ n) {K x : ℝ} (hK : 0 < K) (hx : 0 < x)
    {X : Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hnorm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (X i) μ ≤ ENNReal.ofReal K) :
    μ.real {ω | 12 * K * (Real.sqrt (x / n) + x / n) ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω|} ≤
      2 * Real.exp (-x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set t : ℝ := 12 * K * (Real.sqrt ((n : ℝ) * x) + x)
  have hmul : 12 * K * (Real.sqrt (x / n) + x / n) * (n : ℝ) = t := by
    have hsq : Real.sqrt (x / n) * (n : ℝ) = Real.sqrt ((n : ℝ) * x) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).1 (by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hn_pos.ne'])
    rw [show 12 * K * (Real.sqrt (x / n) + x / n) * (n : ℝ) =
      12 * K * (Real.sqrt (x / n) * (n : ℝ) + x / (n : ℝ) * (n : ℝ)) by ring,
      hsq, div_mul_cancel₀ x hn_pos.ne']
  rw [show {ω | 12 * K * (Real.sqrt (x / n) + x / n) ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω|} =
      {ω | t ≤ |∑ i : Fin n, X i ω|} by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [abs_mul, abs_inv, abs_of_pos hn_pos, inv_mul_eq_div, le_div_iff₀ hn_pos, hmul]]
  refine (ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
    (s := Finset.univ) h_indep (by positivity : 0 < 3 * K)
    (fun i _ ↦ hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one hK (hX i) (hmean i)
      (hnorm i)) (fun i _ ↦ hmean i) (mul_pos (by positivity) (by positivity))).trans ?_
  gcongr
  have hden : 0 < 4 * ((Finset.univ : Finset (Fin n)).card * (3 * K) ^ 2 + (3 * K) * t) := by
    simp only [Finset.card_univ, Fintype.card_fin]; positivity
  rw [div_le_iff₀ hden]; simp only [Finset.card_univ, Fintype.card_fin]
  have ha_sq : Real.sqrt ((n : ℝ) * x) ^ 2 = (n : ℝ) * x := Real.sq_sqrt (by positivity)
  dsimp only [t]
  nlinarith [ha_sq, mul_nonneg (mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg ((n : ℝ) * x))) hx.le,
    mul_nonneg (mul_nonneg (sq_nonneg K) hn_pos.le) hx.le]

/-- **Sub-exponential Bernstein inequality for $\psi_1$-Orlicz random variables (strict tail)**:
with explicit constant $C_{\mathrm{B}} = 12$, for independent centered $X_1, \dots, X_n$ with
$\|X_i\|_{\psi_1}^{\mathrm{ext}} \le K$ ($K > 0$, $n \ge 1$) and $x > 0$,
$\mathbb{P}(|n^{-1} \sum_i X_i| > 12 K (\sqrt{x/n} + x/n)) \le 2 e^{-x}$. -/
theorem bernstein_orliczPsi1_tail {n : ℕ} (hn : 1 ≤ n) {K x : ℝ} (hK : 0 < K) (hx : 0 < x)
    {X : Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hnorm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (X i) μ ≤ ENNReal.ofReal K) :
    μ.real {ω | 12 * K * (Real.sqrt (x / n) + x / n) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω|} ≤
      2 * Real.exp (-x) :=
  (measureReal_mono (s₁ := {ω | 12 * K * (Real.sqrt (x / n) + x / n) <
      |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω|}) fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)).trans
    (bernstein_orliczPsi1_tail_le hn hK hx h_indep hX hmean hnorm)

/-- Volumetric covering bound on the Euclidean unit sphere in $\mathbb{R}^d$: for every $\eta > 0$,
the sphere admits an $\eta$-net of cardinality at most $(1 + 2 / \eta)^d$. -/
theorem exists_finset_isCover_sphere_euclideanSpace (d : ℕ) {η : ℝ≥0} (hη : η ≠ 0) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 1 ∧
      IsCover η (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N ∧
      (N.card : ℝ) ≤ (1 + 2 / (η : ℝ)) ^ d := by
  obtain ⟨N, hNsub, hNcov, hNcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη
  exact ⟨N, hNsub, hNcov, by simpa [finrank_euclideanSpace_fin] using hNcard⟩

/-- Bilinear sphere-net discretization for `Matrix.spectralNorm`: if $N_1, N_2$ are $\eta$-nets
($\eta < 1/2$) of the unit spheres in $\mathbb{R}^{d_1}, \mathbb{R}^{d_2}$ with $N_1 \subseteq
\overline{B}(0, 1)$, then `Matrix.spectralNorm B ≤ (1 - 2 * η)⁻¹ * M` whenever
`|u ⬝ᵥ (B *ᵥ v)| ≤ M` on $N_1 \times N_2$. -/
theorem spectralNorm_le_of_isCover_sphere {d₁ d₂ : ℕ} (B : Matrix (Fin d₁) (Fin d₂) ℝ)
    {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N₁ : Finset (EuclideanSpace ℝ (Fin d₁))} {N₂ : Finset (EuclideanSpace ℝ (Fin d₂))}
    {M : ℝ} (hM0 : 0 ≤ M)
    (hN₁ : (N₁ : Set (EuclideanSpace ℝ (Fin d₁))) ⊆ closedBall 0 1)
    (hcover₁ : IsCover η (sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1) N₁)
    (hcover₂ : IsCover η (sphere (0 : EuclideanSpace ℝ (Fin d₂)) 1) N₂)
    (hM : ∀ u ∈ N₁, ∀ v ∈ N₂, |dotProduct u.ofLp (B *ᵥ v.ofLp)| ≤ M) :
    Matrix.spectralNorm B ≤ (1 - 2 * (η : ℝ))⁻¹ * M := by
  rw [Matrix.spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_of_isCover_sphere
    (LinearMap.toContinuousLinearMap B.toEuclideanLin) hη hM0 hN₁
    (fun v hv u hu ↦ ?_) hcover₂ hcover₁
  rw [show ⟪u, (LinearMap.toContinuousLinearMap B.toEuclideanLin) v⟫_ℝ =
      dotProduct u.ofLp (B *ᵥ v.ofLp) by
    simp only [LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (B *ᵥ v.ofLp) i * u.ofLp i = u.ofLp i * (B *ᵥ v.ofLp) i; ring]
  exact hM u hu v hv

/-- Explicit finite-maximum form of bilinear sphere-net discretization for `Matrix.spectralNorm`. -/
theorem spectralNorm_le_sup'_of_isCover_sphere {d₁ d₂ : ℕ} (B : Matrix (Fin d₁) (Fin d₂) ℝ)
    {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N₁ : Finset (EuclideanSpace ℝ (Fin d₁))} {N₂ : Finset (EuclideanSpace ℝ (Fin d₂))}
    (hN₁_ne : N₁.Nonempty) (hN₂_ne : N₂.Nonempty)
    (hN₁ : (N₁ : Set (EuclideanSpace ℝ (Fin d₁))) ⊆ closedBall 0 1)
    (hcover₁ : IsCover η (sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1) N₁)
    (hcover₂ : IsCover η (sphere (0 : EuclideanSpace ℝ (Fin d₂)) 1) N₂) :
    Matrix.spectralNorm B ≤ (1 - 2 * (η : ℝ))⁻¹ *
      (N₁ ×ˢ N₂).sup' (Finset.Nonempty.product hN₁_ne hN₂_ne)
        (fun p ↦ |dotProduct p.1.ofLp (B *ᵥ p.2.ofLp)|) := by
  have hprod : (N₁ ×ˢ N₂).Nonempty := Finset.Nonempty.product hN₁_ne hN₂_ne
  obtain ⟨u₀, hu₀⟩ := hN₁_ne; obtain ⟨v₀, hv₀⟩ := hN₂_ne
  exact spectralNorm_le_of_isCover_sphere B hη
    ((abs_nonneg _).trans (Finset.le_sup' (f := fun p : EuclideanSpace ℝ (Fin d₁) ×
      EuclideanSpace ℝ (Fin d₂) ↦ |dotProduct p.1.ofLp (B *ᵥ p.2.ofLp)|)
      (Finset.mk_mem_product hu₀ hv₀)))
    hN₁ hcover₁ hcover₂ fun u hu v hv ↦ Finset.le_sup' (f := fun p : EuclideanSpace ℝ (Fin d₁) ×
      EuclideanSpace ℝ (Fin d₂) ↦ |dotProduct p.1.ofLp (B *ᵥ p.2.ofLp)|)
      (Finset.mk_mem_product hu hv)

end OrliczCalculus

/-! ### 2. Sub-Gaussian Matrix Rank-RIP via Three-Factor Compact-SVD Net -/

section SubgaussianMatrixRIP

open scoped Matrix.Norms.Frobenius

private lemma frobenius_inner_smul_left_real {d₁ d₂ : ℕ} (c : ℝ)
    (X Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobenius_inner_smul_right_real {d₁ d₂ : ℕ} (c : ℝ)
    (X Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]

private lemma measurable_frobenius_inner {d₁ d₂ : ℕ} (X₀ : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Measurable (fun M : Matrix (Fin d₁) (Fin d₂) ℝ ↦ ⟪M, X₀⟫_ℝ) := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul measurable_const

private lemma frobenius_norm_sq_eq_sum_sq {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin d₁, ∑ j : Fin d₂, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

private lemma frobenius_inner_vecMulVec {d₁ d₂ : ℕ} (B : Matrix (Fin d₁) (Fin d₂) ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    dotProduct u.ofLp (B *ᵥ v.ofLp) = ⟪B, Matrix.vecMulVec u.ofLp v.ofLp⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobenius_norm_vecMulVec {d₁ d₂ : ℕ} {u : EuclideanSpace ℝ (Fin d₁)}
    {v : EuclideanSpace ℝ (Fin d₂)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [frobenius_norm_sq_eq_sum_sq, one_pow]
  have heq : ∑ i : Fin d₁, ∑ j : Fin d₂, (Matrix.vecMulVec u.ofLp v.ofLp i j) ^ 2 =
      (∑ i : Fin d₁, u.ofLp i ^ 2) * (∑ j : Fin d₂, v.ofLp j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.vecMulVec_apply]; ring
  have hsq : ∀ {d : ℕ} (w : EuclideanSpace ℝ (Fin d)), ‖w‖ = 1 → ∑ i : Fin d, w.ofLp i ^ 2 = 1 :=
    fun w hw ↦ by simpa [Real.norm_eq_abs, sq_abs, hw] using (EuclideanSpace.norm_sq_eq w).symm
  rw [heq, hsq u hu, hsq v hv, mul_one]

private lemma rank_smul_le {d₁ d₂ : ℕ} (c : ℝ) (A : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (c • A).rank ≤ A.rank := by
  rw [show c • A = (c • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)) * A by simp [Matrix.smul_mul]]
  exact Matrix.rank_mul_le_right _ _

private def matCols {d q : ℕ} (U : Fin q → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin q) ℝ :=
  Matrix.of fun i k ↦ (U k).ofLp i

private def svdMat {d₁ d₂ q : ℕ} (U : Fin q → EuclideanSpace ℝ (Fin d₁))
    (s : EuclideanSpace ℝ (Fin q)) (V : Fin q → EuclideanSpace ℝ (Fin d₂)) :
    Matrix (Fin d₁) (Fin d₂) ℝ :=
  matCols U * Matrix.diagonal s.ofLp * (matCols V)ᵀ

private lemma svdMat_apply {d₁ d₂ q : ℕ} (U : Fin q → EuclideanSpace ℝ (Fin d₁))
    (s : EuclideanSpace ℝ (Fin q)) (V : Fin q → EuclideanSpace ℝ (Fin d₂))
    (i : Fin d₁) (j : Fin d₂) :
    svdMat U s V i j = ∑ k : Fin q, s.ofLp k * (U k).ofLp i * (V k).ofLp j := by
  simp only [svdMat, matCols, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma rank_linear_comb_same_left {d₁ d₂ q : ℕ} (U : Fin q → EuclideanSpace ℝ (Fin d₁))
    (s₁ s₂ : EuclideanSpace ℝ (Fin q)) (V₁ V₂ : Fin q → EuclideanSpace ℝ (Fin d₂)) (α β : ℝ) :
    (α • svdMat U s₁ V₁ + β • svdMat U s₂ V₂).rank ≤ q := by
  rw [show α • svdMat U s₁ V₁ + β • svdMat U s₂ V₂ =
    matCols U * (α • (Matrix.diagonal s₁.ofLp * (matCols V₁)ᵀ) +
      β • (Matrix.diagonal s₂.ofLp * (matCols V₂)ᵀ)) by
    simp only [svdMat, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul]]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

private lemma rank_linear_comb_same_right {d₁ d₂ q : ℕ}
    (U₁ U₂ : Fin q → EuclideanSpace ℝ (Fin d₁))
    (s₁ s₂ : EuclideanSpace ℝ (Fin q)) (V : Fin q → EuclideanSpace ℝ (Fin d₂)) (α β : ℝ) :
    (α • svdMat U₁ s₁ V + β • svdMat U₂ s₂ V).rank ≤ q := by
  rw [show α • svdMat U₁ s₁ V + β • svdMat U₂ s₂ V =
    (α • (matCols U₁ * Matrix.diagonal s₁.ofLp) +
      β • (matCols U₂ * Matrix.diagonal s₂.ofLp)) * (matCols V)ᵀ by
    simp only [svdMat, Matrix.add_mul, Matrix.smul_mul]]
  exact (Matrix.rank_mul_le_right _ _).trans
    (by simpa [Fintype.card_fin] using Matrix.rank_le_card_height (matCols V)ᵀ)

private lemma frobenius_norm_svdMat_sq_of_orthonormal_right {d₁ d₂ q : ℕ}
    (U : Fin q → EuclideanSpace ℝ (Fin d₁)) (s : EuclideanSpace ℝ (Fin q))
    {V : Fin q → EuclideanSpace ℝ (Fin d₂)} (hV : Orthonormal ℝ V) :
    ‖svdMat U s V‖ ^ 2 = ∑ k : Fin q, s.ofLp k ^ 2 * ‖U k‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  have hinnerV : ∀ k l : Fin q,
      ∑ j : Fin d₂, (V k).ofLp j * (V l).ofLp j = if k = l then 1 else 0 := fun k l ↦ by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
      (orthonormal_iff_ite.1 hV) k l
  calc
    ∑ i : Fin d₁, ∑ j : Fin d₂, (svdMat U s V i j) ^ 2
        = ∑ i : Fin d₁, ∑ j : Fin d₂, ∑ k : Fin q, ∑ l : Fin q,
            (s.ofLp k * (U k).ofLp i) * (s.ofLp l * (U l).ofLp i) *
              ((V k).ofLp j * (V l).ofLp j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [svdMat_apply, sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin d₁, ∑ k : Fin q, ∑ l : Fin q,
          (s.ofLp k * (U k).ofLp i) * (s.ofLp l * (U l).ofLp i) *
            ∑ j : Fin d₂, (V k).ofLp j * (V l).ofLp j :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ i : Fin d₁, ∑ k : Fin q, s.ofLp k ^ 2 * (U k).ofLp i ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp only [hinnerV, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]; ring
    _ = ∑ k : Fin q, s.ofLp k ^ 2 * ∑ i : Fin d₁, (U k).ofLp i ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ k : Fin q, s.ofLp k ^ 2 * ‖U k‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_svdMat_eq_of_orthonormal {d₁ d₂ q : ℕ}
    {U : Fin q → EuclideanSpace ℝ (Fin d₁)} (hU : Orthonormal ℝ U)
    (s : EuclideanSpace ℝ (Fin q))
    {V : Fin q → EuclideanSpace ℝ (Fin d₂)} (hV : Orthonormal ℝ V) :
    ‖svdMat U s V‖ = ‖s‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [frobenius_norm_svdMat_sq_of_orthonormal_right U s hV, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hU.1 k, one_pow, mul_one, Real.norm_eq_abs, sq_abs])

private lemma frobenius_norm_svdMat_le_of_orthonormal_right {d₁ d₂ q : ℕ}
    (U : Fin q → EuclideanSpace ℝ (Fin d₁)) (s : EuclideanSpace ℝ (Fin q))
    {V : Fin q → EuclideanSpace ℝ (Fin d₂)} (hV : Orthonormal ℝ V) :
    ‖svdMat U s V‖ ≤ ‖U‖ * ‖s‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 (by
    rw [frobenius_norm_svdMat_sq_of_orthonormal_right U s hV, mul_pow, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_comm (‖U‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm U k) 2) (sq_nonneg _))

private lemma frobenius_norm_svdMat_le_of_orthonormal_left {d₁ d₂ q : ℕ}
    {U : Fin q → EuclideanSpace ℝ (Fin d₁)} (hU : Orthonormal ℝ U)
    (s : EuclideanSpace ℝ (Fin q)) (V : Fin q → EuclideanSpace ℝ (Fin d₂)) :
    ‖svdMat U s V‖ ≤ ‖V‖ * ‖s‖ := by
  have htr : (svdMat U s V)ᵀ = svdMat V s U := by
    ext j i; simp only [Matrix.transpose_apply, svdMat_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_tr : ‖(svdMat U s V)ᵀ‖ = ‖svdMat U s V‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; rfl)
  rw [← hnorm_tr, htr]; exact frobenius_norm_svdMat_le_of_orthonormal_right V s hU

private lemma exists_svdMat_of_rank_le {d₁ d₂ q : ℕ} (hq : q ≤ min d₁ d₂)
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hr : X.rank ≤ q) :
    ∃ (U : Fin q → EuclideanSpace ℝ (Fin d₁)) (s : EuclideanSpace ℝ (Fin q))
      (V : Fin q → EuclideanSpace ℝ (Fin d₂)),
      Orthonormal ℝ U ∧ Orthonormal ℝ V ∧ svdMat U s V = X := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD X
  let U : Fin q → EuclideanSpace ℝ (Fin d₁) :=
    fun k ↦ WithLp.toLp 2 (fun i ↦ D.U i (Fin.castLE hq k))
  let V : Fin q → EuclideanSpace ℝ (Fin d₂) :=
    fun k ↦ WithLp.toLp 2 (fun j ↦ D.V j (Fin.castLE hq k))
  let s : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun k ↦ D.s (Fin.castLE hq k))
  refine ⟨U, s, V,
    orthonormal_iff_ite.2 fun k₁ k₂ ↦ by
      simpa only [U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
        (Fin.castLE_injective hq).eq_iff] using
          hD.1.dotProduct_col_U (Fin.castLE hq k₁) (Fin.castLE hq k₂),
    orthonormal_iff_ite.2 fun k₁ k₂ ↦ by
      simpa only [V, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
        (Fin.castLE_injective hq).eq_iff] using
          hD.1.dotProduct_col_V (Fin.castLE hq k₁) (Fin.castLE hq k₂), ?_⟩
  ext i j; rw [hD.1.2.2.2, Matrix.CompactSVD.eval_apply, svdMat_apply]
  have hzero : ∀ k : Fin (min d₁ d₂), q ≤ (k : ℕ) → D.s k = 0 := fun k hk ↦
    le_antisymm (le_of_not_gt fun hp ↦
      (not_lt.2 (hr.trans hk)) ((hD.singularValues_pos_iff_lt_rank k).1 hp)) (hD.1.2.2.1 k)
  symm; calc
    ∑ k : Fin (min d₁ d₂), D.U i k * D.s k * D.V j k
        = ∑ k ∈ Finset.univ.image (Fin.castLE hq), D.U i k * D.s k * D.V j k :=
          (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
            have hge : q ≤ (k : ℕ) := by
              by_contra hlt
              exact hk (Finset.mem_image.2 ⟨⟨k.val, not_le.1 hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hzero k hge]).symm
    _ = ∑ k : Fin q, s.ofLp k * (U k).ofLp i * (V k).ofLp j := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ Fin.castLE_injective hq hab)]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [U, V, s]; ring

private lemma abs_bilin_le_of_quad_le {d₁ d₂ : ℕ}
    (B : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ)
    (hB_symm : ∀ X Y, B X Y = B Y X)
    (hB_add_l : ∀ X₁ X₂ Y, B (X₁ + X₂) Y = B X₁ Y + B X₂ Y)
    (hB_smul_l : ∀ c X Y, B (c • X) Y = c * B X Y)
    {M : ℝ} {X Y : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hquad : ∀ c₁ c₂ : ℝ, |B (c₁ • X + c₂ • Y) (c₁ • X + c₂ • Y)| ≤
      M * ‖c₁ • X + c₂ • Y‖ ^ 2) :
    |B X Y| ≤ M * ‖X‖ * ‖Y‖ := by
  have hB_zero_l : ∀ Z, B 0 Z = 0 := fun Z ↦ by simpa using hB_smul_l 0 0 Z
  have hB_add_r : ∀ W Z₁ Z₂, B W (Z₁ + Z₂) = B W Z₁ + B W Z₂ := fun W Z₁ Z₂ ↦ by
    rw [hB_symm, hB_add_l, hB_symm Z₁, hB_symm Z₂]
  have hB_smul_r : ∀ c W Z, B W (c • Z) = c * B W Z := fun c W Z ↦ by
    rw [hB_symm, hB_smul_l, hB_symm]
  by_cases hX : X = 0; · subst hX; simp [hB_zero_l]
  by_cases hY : Y = 0; · subst hY; rw [hB_symm, hB_zero_l]; simp
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX; have hYn : 0 < ‖Y‖ := norm_pos_iff.2 hY
  set a : ℝ := Real.sqrt (‖Y‖ / ‖X‖); have ha_pos : 0 < a := Real.sqrt_pos.2 (div_pos hYn hXn)
  have hpol : 4 * B X Y =
      B (a • X + a⁻¹ • Y) (a • X + a⁻¹ • Y) - B (a • X + (-a⁻¹) • Y) (a • X + (-a⁻¹) • Y) := by
    simp only [hB_add_l, hB_add_r, hB_smul_l, hB_smul_r, hB_symm Y X]
    have ha_mul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
    have h1 : a * (a⁻¹ * B X Y) = B X Y := by rw [← mul_assoc, ha_mul, one_mul]
    have h2 : a⁻¹ * (a * B X Y) = B X Y := by rw [← mul_assoc, mul_comm a⁻¹, ha_mul, one_mul]
    linarith
  have hpar : ‖a • X + a⁻¹ • Y‖ ^ 2 + ‖a • X + (-a⁻¹) • Y‖ ^ 2 = 4 * ‖X‖ * ‖Y‖ := by
    rw [show a • X + (-a⁻¹) • Y = a • X - a⁻¹ • Y by rw [neg_smul, sub_eq_add_neg],
      parallelogram_law_with_norm ℝ (a • X) (a⁻¹ • Y), norm_smul, norm_smul,
      Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg (inv_nonneg.2 ha_pos.le),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hYn.le hXn.le)]
    field_simp [hXn.ne', hYn.ne']; ring
  have h4 : 4 * |B X Y| ≤ 4 * (M * ‖X‖ * ‖Y‖) := calc
    4 * |B X Y| = |4 * B X Y| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ |B (a • X + a⁻¹ • Y) (a • X + a⁻¹ • Y)| +
          |B (a • X + (-a⁻¹) • Y) (a • X + (-a⁻¹) • Y)| := by rw [hpol]; exact abs_sub _ _
    _ ≤ M * ‖a • X + a⁻¹ • Y‖ ^ 2 + M * ‖a • X + (-a⁻¹) • Y‖ ^ 2 :=
          add_le_add (hquad a a⁻¹) (hquad a (-a⁻¹))
    _ = 4 * (M * ‖X‖ * ‖Y‖) := by rw [← mul_add, hpar]; ring
  linarith

private lemma deterministic_svd_net_rip {d₁ d₂ n q : ℕ} (hq : q ≤ min d₁ d₂)
    (A : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ)
    {N_U : Finset (Fin q → EuclideanSpace ℝ (Fin d₁))}
    {N_s : Finset (EuclideanSpace ℝ (Fin q))}
    {N_V : Finset (Fin q → EuclideanSpace ℝ (Fin d₂))}
    (hNU_sub : ∀ U ∈ N_U, Orthonormal ℝ U)
    (hNs_sub : ∀ s ∈ N_s, ‖s‖ = 1)
    (hNV_sub : ∀ V ∈ N_V, Orthonormal ℝ V)
    (hNU_cov : IsCover (1 / 12 : ℝ≥0)
      {U : Fin q → EuclideanSpace ℝ (Fin d₁) | Orthonormal ℝ U} N_U)
    (hNs_cov : IsCover (1 / 12 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin q)) 1) N_s)
    (hNV_cov : IsCover (1 / 12 : ℝ≥0)
      {V : Fin q → EuclideanSpace ℝ (Fin d₂) | Orthonormal ℝ V} N_V)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hnet : ∀ U ∈ N_U, ∀ s ∈ N_s, ∀ V ∈ N_V,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i, svdMat U s V⟫_ℝ ^ 2 - 1| ≤ δ / 2) :
    ∀ X : Matrix (Fin d₁) (Fin d₂) ℝ, X.rank ≤ q → ‖X‖ = 1 →
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i, X⟫_ℝ ^ 2 - 1| ≤ δ := by
  let B : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
    fun Y Z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i, Y⟫_ℝ * ⟪A i, Z⟫_ℝ - ⟪Y, Z⟫_ℝ
  let Q : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun Y ↦ B Y Y
  have hQ_unit : ∀ Y : Matrix (Fin d₁) (Fin d₂) ℝ, ‖Y‖ = 1 →
      Q Y = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i, Y⟫_ℝ ^ 2 - 1 := fun Y hY ↦ by
    simp only [Q, B, sq, real_inner_self_eq_norm_sq, hY]; ring
  have hB_symm : ∀ Y Z, B Y Z = B Z Y := fun Y Z ↦ by
    simp only [B, real_inner_comm]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB_add_l : ∀ Y₁ Y₂ Z, B (Y₁ + Y₂) Z = B Y₁ Z + B Y₂ Z := fun Y₁ Y₂ Z ↦ by
    simp only [B, inner_add_right, inner_add_left, add_mul, Finset.sum_add_distrib, mul_add]; ring
  have hB_smul_l : ∀ c Y Z, B (c • Y) Z = c * B Y Z := fun c Y Z ↦ by
    simp only [B]
    have h1 : ∑ i : Fin n, ⟪A i, c • Y⟫_ℝ * ⟪A i, Z⟫_ℝ =
        c * ∑ i : Fin n, ⟪A i, Y⟫_ℝ * ⟪A i, Z⟫_ℝ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [frobenius_inner_smul_right_real]; ring
    rw [h1, frobenius_inner_smul_left_real]; ring
  have hQ_bdd : BddAbove ((fun X ↦ |Q X|) '' {X | X.rank ≤ q ∧ ‖X‖ = 1}) := by
    refine ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, ‖A i‖ ^ 2 + 1, ?_⟩
    rintro _ ⟨X, ⟨_, hX1⟩, rfl⟩
    dsimp only; rw [hQ_unit X hX1]
    have hsum : |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i, X⟫_ℝ ^ 2| ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖A i‖ ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      have hcs : |⟪A i, X⟫_ℝ| ≤ ‖A i‖ := by simpa [hX1] using abs_real_inner_le_norm (A i) X
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact (abs_sub _ _).trans (by simpa using add_le_add_right hsum 1)
  set S : Set ℝ := (fun X ↦ |Q X|) '' {X | X.rank ≤ q ∧ ‖X‖ = 1}; set M_q : ℝ := sSup S
  have hMq_nn : 0 ≤ M_q := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hQ_le_Mq : ∀ Y : Matrix (Fin d₁) (Fin d₂) ℝ, Y.rank ≤ q → |Q Y| ≤ M_q * ‖Y‖ ^ 2 :=
    fun Y hYr ↦ by
    by_cases hY0 : Y = 0
    · subst hY0; simp [Q, B]
    · have hYn : 0 < ‖Y‖ := norm_pos_iff.2 hY0
      let Z : Matrix (Fin d₁) (Fin d₂) ℝ := ‖Y‖⁻¹ • Y
      have hZn : ‖Z‖ = 1 := by simp [Z, norm_smul, inv_mul_cancel₀ hYn.ne']
      have hQY : Q Y = ‖Y‖ ^ 2 * Q Z := by
        conv_lhs => rw [show Y = ‖Y‖ • Z by simp [Z, smul_smul, mul_inv_cancel₀ hYn.ne']]
        change B (‖Y‖ • Z) (‖Y‖ • Z) = ‖Y‖ ^ 2 * B Z Z
        rw [hB_smul_l, hB_symm Z (‖Y‖ • Z), hB_smul_l, hB_symm Z Z, sq, mul_assoc]
      rw [hQY, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_csSup hQ_bdd ⟨Z, ⟨(rank_smul_le _ _).trans hYr, hZn⟩, rfl⟩) (sq_nonneg _)
  have hstep_diff : ∀ {X₁ X₂ : Matrix (Fin d₁) (Fin d₂) ℝ},
      (∀ α β : ℝ, (α • X₁ + β • X₂).rank ≤ q) →
      ‖X₁‖ = 1 → ‖X₂‖ = 1 → ‖X₁ - X₂‖ ≤ 1 / 12 → |Q X₁ - Q X₂| ≤ (1 / 6) * M_q :=
    fun {X₁ X₂} hcomb h1n h2n hdist ↦ by
      have hdiff : Q X₁ - Q X₂ = B (X₁ - X₂) (X₁ + X₂) := by
        change B X₁ X₁ - B X₂ X₂ = B (X₁ - X₂) (X₁ + X₂)
        rw [show X₁ - X₂ = X₁ + (-1 : ℝ) • X₂ by rw [neg_one_smul, sub_eq_add_neg],
          hB_add_l, hB_smul_l, hB_symm X₁ (X₁ + X₂), hB_symm X₂ (X₁ + X₂),
          hB_add_l, hB_add_l, hB_symm X₂ X₁]; ring
      have hbilin : |B (X₁ - X₂) (X₁ + X₂)| ≤ M_q * ‖X₁ - X₂‖ * ‖X₁ + X₂‖ :=
        abs_bilin_le_of_quad_le B hB_symm hB_add_l hB_smul_l fun c₁ c₂ ↦ by
          rw [show c₁ • (X₁ - X₂) + c₂ • (X₁ + X₂) = (c₁ + c₂) • X₁ + (c₂ - c₁) • X₂ by
            ext i j; simp; ring]
          exact hQ_le_Mq _ (hcomb (c₁ + c₂) (c₂ - c₁))
      have hsum2 : ‖X₁ + X₂‖ ≤ 2 := (norm_add_le _ _).trans (by rw [h1n, h2n]; norm_num)
      rw [hdiff]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hdist hMq_nn) hsum2 (norm_nonneg _)
        (by positivity)]
  have hMq_le : M_q ≤ δ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · rw [show M_q = sSup S from rfl, hSe, Real.sSup_empty]; exact hδ
    · have hhalf : M_q ≤ δ / 2 + (1 / 2) * M_q := csSup_le hSne <| by
        rintro _ ⟨X, ⟨hXr, hX1⟩, rfl⟩
        obtain ⟨U, s, V, hU, hV, hsvd⟩ := exists_svdMat_of_rank_le hq hXr
        have hs1 : ‖s‖ = 1 := by rw [← frobenius_norm_svdMat_eq_of_orthonormal hU s hV, hsvd, hX1]
        obtain ⟨U', hU'm, hUU'⟩ := hNU_cov.exists_norm_sub_le hU
        obtain ⟨s', hs'm, hss'⟩ := hNs_cov.exists_norm_sub_le (mem_sphere_zero_iff_norm.2 hs1)
        obtain ⟨V', hV'm, hVV'⟩ := hNV_cov.exists_norm_sub_le hV
        have hU' := hNU_sub U' hU'm; have hs'1 := hNs_sub s' hs'm; have hV' := hNV_sub V' hV'm
        set X₀ := svdMat U s V; set X₁ := svdMat U' s V
        set X₂ := svdMat U' s' V; set X₃ := svdMat U' s' V'
        have h0n : ‖X₀‖ = 1 := by rw [frobenius_norm_svdMat_eq_of_orthonormal hU s hV, hs1]
        have h1n : ‖X₁‖ = 1 := by rw [frobenius_norm_svdMat_eq_of_orthonormal hU' s hV, hs1]
        have h2n : ‖X₂‖ = 1 := by rw [frobenius_norm_svdMat_eq_of_orthonormal hU' s' hV, hs'1]
        have h3n : ‖X₃‖ = 1 := by rw [frobenius_norm_svdMat_eq_of_orthonormal hU' s' hV', hs'1]
        have hq01 : |Q X₀ - Q X₁| ≤ (1 / 6) * M_q := hstep_diff
          (fun α β ↦ rank_linear_comb_same_right U U' s s V α β) h0n h1n (by
            rw [show X₀ - X₁ = svdMat (U - U') s V by
              ext i j; simp only [X₀, X₁, Matrix.sub_apply, svdMat_apply, Pi.sub_apply,
                PiLp.sub_apply, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            exact (frobenius_norm_svdMat_le_of_orthonormal_right (U - U') s hV).trans
              (by simpa [hs1] using hUU'))
        have hq12 : |Q X₁ - Q X₂| ≤ (1 / 6) * M_q := hstep_diff
          (fun α β ↦ rank_linear_comb_same_left U' s s' V V α β) h1n h2n (by
            rw [show X₁ - X₂ = svdMat U' (s - s') V by
              ext i j; simp only [X₁, X₂, Matrix.sub_apply, svdMat_apply, PiLp.sub_apply,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring,
              frobenius_norm_svdMat_eq_of_orthonormal hU' (s - s') hV]
            simpa using hss')
        have hq23 : |Q X₂ - Q X₃| ≤ (1 / 6) * M_q := hstep_diff
          (fun α β ↦ rank_linear_comb_same_left U' s' s' V V' α β) h2n h3n (by
            rw [show X₂ - X₃ = svdMat U' s' (V - V') by
              ext i j; simp only [X₂, X₃, Matrix.sub_apply, svdMat_apply, Pi.sub_apply,
                PiLp.sub_apply, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            exact (frobenius_norm_svdMat_le_of_orthonormal_left hU' s' (V - V')).trans
              (by simpa [hs'1] using hVV'))
        have hq3 : |Q X₃| ≤ δ / 2 := by rw [hQ_unit X₃ h3n]; exact hnet U' hU'm s' hs'm V' hV'm
        rw [← hsvd]
        have h1 := abs_sub_le (Q X₀) (Q X₁) 0; have h2 := abs_sub_le (Q X₁) (Q X₂) 0
        have h3 := abs_sub_le (Q X₂) (Q X₃) 0; simp only [sub_zero] at h1 h2 h3; linarith
      linarith
  intro X hXr hX1
  rw [← hQ_unit X hX1]; exact (le_csSup hQ_bdd ⟨X, ⟨hXr, hX1⟩, rfl⟩).trans hMq_le

private lemma orthonormal_subset_closedBall {d q : ℕ} :
    {U : Fin q → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ U} ⊆
      closedBall (0 : Fin q → EuclideanSpace ℝ (Fin d)) 1 := fun _ hU ↦ by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro k; rw [hU.1 k]

private lemma finrank_fin_arrow_euclideanSpace (q d : ℕ) :
    Module.finrank ℝ (Fin q → EuclideanSpace ℝ (Fin d)) = q * d := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_euclideanSpace_fin]

private lemma log_25_lt_four : Real.log 25 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 25)]
  have h4 : (2.71 : ℝ) ^ 4 < Real.exp 4 :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num)).trans_eq (by rw [← exp_natCast_mul]; norm_num)
  linarith [show (25 : ℝ) < (2.71 : ℝ) ^ 4 by norm_num]

private lemma rip_net_event_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ n q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ min d₁ d₂)
    {δ ζ K_A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hKA : 1 ≤ K_A)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Fin n → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A μ)
    (hA_iso : ∀ i M, ∫ ω, ⟪A i ω, M⟫_ℝ ^ 2 ∂μ = ‖M‖ ^ 2)
    (hA_subg : ∀ i M,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪A i ω, M⟫_ℝ) μ ≤
        ENNReal.ofReal (K_A * ‖M‖))
    (hn : 124416 * K_A ^ 4 * δ⁻¹ ^ 2 *
      max ((q : ℝ) * (d₁ + d₂ + 1)) (Real.log ζ⁻¹) ≤ n) :
    ∃ G : Set Ω, MeasurableSet G ∧
      (G ⊆ {ω | ∀ X : Matrix (Fin d₁) (Fin d₂) ℝ, X.rank ≤ q → ‖X‖ = 1 →
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, X⟫_ℝ ^ 2 - 1| ≤ δ}) ∧
      μ.real Gᶜ ≤ ζ := by
  classical
  set η : ℝ≥0 := (1 / 12 : ℝ≥0); have hη : η ≠ 0 := by norm_num [η]
  obtain ⟨N_U, hNU_sub, hNU_cov, hNU_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (r := 1) hη (orthonormal_subset_closedBall (d := d₁) (q := q))
  obtain ⟨N_V, hNV_sub, hNV_cov, hNV_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (r := 1) hη (orthonormal_subset_closedBall (d := d₂) (q := q))
  obtain ⟨N_s, hNs_sub, hNs_cov, hNs_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin q)) hη
  simp only [NNReal.coe_one, finrank_fin_arrow_euclideanSpace] at hNU_card hNV_card
  have h25 : (1 + 2 * (1 : ℝ) / (η : ℝ)) = 25 := by dsimp only [η]; norm_num
  rw [h25] at hNU_card hNV_card
  rw [show (1 + 2 / (η : ℝ)) = 25 by dsimp only [η]; norm_num, finrank_euclideanSpace_fin]
    at hNs_card
  set N := N_U ×ˢ (N_s ×ˢ N_V)
  have hN_card : (N.card : ℝ) ≤ (25 : ℝ) ^ (q * (d₁ + d₂ + 1)) := by
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    exact (mul_le_mul hNU_card (mul_le_mul hNs_card hNV_card (Nat.cast_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by rw [← pow_add, ← pow_add]; congr 1; ring)
  set M_dim : ℝ := max ((q : ℝ) * (d₁ + d₂ + 1)) (Real.log ζ⁻¹)
  have hM_ge_one : 1 ≤ M_dim := (show (1 : ℝ) ≤ (q : ℝ) * (d₁ + d₂ + 1) by
    have : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq1; nlinarith).trans (le_max_left _ _)
  have hn_pos_real : (1 : ℝ) ≤ n := by
    have h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKA (n := 4))
      (one_le_pow₀ ((one_lt_inv₀ hδ0).2 hδ1).le (n := 2))
    nlinarith [one_le_mul_of_one_le_of_one_le h1 hM_ge_one]
  have hn1 : 1 ≤ n := Nat.one_le_cast.1 hn_pos_real
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_pos_real
  set x : ℝ := 6 * M_dim; have hx_pos : 0 < x := by positivity
  have hthresh : 12 * (3 * K_A ^ 2) * (Real.sqrt (x / n) + x / n) ≤ δ / 2 := by
    have hxn : x / (n : ℝ) ≤ (1 / 20736) * (δ / K_A ^ 2) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      have hcancel : (1 / 20736 : ℝ) * (δ / K_A ^ 2) ^ 2 *
          (124416 * K_A ^ 4 * δ⁻¹ ^ 2 * M_dim) = 6 * M_dim := by
        field_simp [hδ0.ne', (zero_lt_one.trans_le hKA).ne']; ring
      exact hcancel.ge.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have hsqrt : Real.sqrt (x / n) ≤ (1 / 144) * (δ / K_A ^ 2) :=
      (Real.sqrt_le_sqrt hxn).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity),
          show Real.sqrt (1 / 20736 : ℝ) = 1 / 144 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num])
    have hle1 : δ / K_A ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [one_le_pow₀ hKA (n := 2)]
    have hsum : Real.sqrt (x / n) + x / (n : ℝ) ≤ (1 / 72) * (δ / K_A ^ 2) := by
      nlinarith [show 0 ≤ δ / K_A ^ 2 by positivity]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      field_simp [(zero_lt_one.trans_le hKA).ne']; ring)
  let bad (t : (Fin q → EuclideanSpace ℝ (Fin d₁)) ×
      EuclideanSpace ℝ (Fin q) × (Fin q → EuclideanSpace ℝ (Fin d₂))) : Set Ω :=
    {ω | δ / 2 < |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, svdMat t.1 t.2.1 t.2.2⟫_ℝ ^ 2 - 1|}
  let G : Set Ω := ⋂ t ∈ N,
    {ω | |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, svdMat t.1 t.2.1 t.2.2⟫_ℝ ^ 2 - 1| ≤ δ / 2}
  have hG_meas : MeasurableSet G := Finset.measurableSet_biInter N fun _ _ ↦
    measurableSet_le (continuous_abs.measurable.comp ((measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_frobenius_inner _).comp (hA_meas i)).pow_const 2)).sub measurable_const))
      measurable_const
  have hG_sub : G ⊆ {ω | ∀ X : Matrix (Fin d₁) (Fin d₂) ℝ, X.rank ≤ q → ‖X‖ = 1 →
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, X⟫_ℝ ^ 2 - 1| ≤ δ} := fun ω hω ↦ by
    simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω
    exact deterministic_svd_net_rip hq (fun i ↦ A i ω)
      (fun _ hU ↦ hNU_sub hU) (fun _ hs ↦ mem_sphere_zero_iff_norm.1 (hNs_sub hs))
      (fun _ hV ↦ hNV_sub hV) hNU_cov hNs_cov hNV_cov hδ0.le
      (fun U hU s hs V hV ↦ hω (U, s, V)
        (Finset.mem_product.2 ⟨hU, Finset.mem_product.2 ⟨hs, hV⟩⟩))
  have hterm : ∀ t ∈ N, μ.real (bad t) ≤ 2 * Real.exp (-x) := fun t ht ↦ by
    rcases Finset.mem_product.1 ht with ⟨hUmem, hts⟩
    rcases Finset.mem_product.1 hts with ⟨hsmem, hVmem⟩
    set X₀ := svdMat t.1 t.2.1 t.2.2
    have hX₀_norm : ‖X₀‖ = 1 := by
      rw [frobenius_norm_svdMat_eq_of_orthonormal (hNU_sub hUmem) t.2.1 (hNV_sub hVmem),
        mem_sphere_zero_iff_norm.1 (hNs_sub hsmem)]
    let ξ : Fin n → Ω → ℝ := fun i ω ↦ ⟪A i ω, X₀⟫_ℝ ^ 2 - 1
    have hinner_m := measurable_frobenius_inner X₀
    have hinner_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ ⟪A i ω, X₀⟫_ℝ) μ := fun i ↦
      (hinner_m.comp (hA_meas i)).aestronglyMeasurable
    have hsq_norm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun ω ↦ ⟪A i ω, X₀⟫_ℝ ^ 2) μ ≤ ENNReal.ofReal (K_A ^ 2) := fun i ↦ by
      have h1 := hA_subg i X₀; rw [hX₀_norm, mul_one] at h1
      rw [show (fun ω ↦ ⟪A i ω, X₀⟫_ℝ ^ 2) = fun ω ↦ ⟪A i ω, X₀⟫_ℝ * ⟪A i ω, X₀⟫_ℝ from
        funext fun ω ↦ sq _]
      exact (eLuxemburgNorm_expPowerYoung_one_mul_le (hinner_meas i) (hinner_meas i)).trans
        ((mul_le_mul' h1 h1).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity), sq]))
    have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂μ = 0 := fun i ↦ by
      have hint_sq : Integrable (fun ω ↦ ⟪A i ω, X₀⟫_ℝ ^ 2) μ :=
        integrable_of_eLuxemburgNorm_expPowerYoung_one (by positivity)
          ((hinner_meas i).pow 2) (hsq_norm i)
      simp only [ξ]; rw [integral_sub hint_sq (integrable_const 1), hA_iso i X₀, hX₀_norm]; simp
    have hξ_norm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (ξ i) μ ≤
        ENNReal.ofReal (3 * K_A ^ 2) := fun i ↦ by
      have h1_const : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun _ : Ω ↦ (-1 : ℝ)) μ ≤
          ENNReal.ofReal (2 * K_A ^ 2) :=
        (eLuxemburgNorm_expPowerYoung_one_const (-1 : ℝ)).trans (ENNReal.ofReal_le_ofReal (by
          have hdiv : |-1| / Real.log 2 ≤ 2 := by
            rw [abs_neg, abs_one, div_le_iff₀ (Real.log_pos one_lt_two)]
            linarith [Real.log_two_gt_d9]
          nlinarith [one_le_pow₀ hKA (n := 2)]))
      rw [show ξ i = (fun ω ↦ ⟪A i ω, X₀⟫_ℝ ^ 2) + (fun _ ↦ (-1 : ℝ)) from
        funext fun ω ↦ sub_eq_add_neg _ _]
      exact (MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl)
        ((hinner_meas i).pow 2) aestronglyMeasurable_const).trans
        ((add_le_add (hsq_norm i) h1_const).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
    have havg : ∀ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, X₀⟫_ℝ ^ 2 - 1 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω := fun ω ↦ by
      simp only [ξ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_pos.ne']
    have hξ_indep : iIndepFun ξ μ := hA_indep.comp (fun _ M ↦ ⟪M, X₀⟫_ℝ ^ 2 - 1)
      (fun _ ↦ (hinner_m.pow_const 2).sub measurable_const)
    have hξ_meas : ∀ i, AEStronglyMeasurable (ξ i) μ := fun i ↦
      ((hinner_meas i).pow 2).sub aestronglyMeasurable_const
    exact (measureReal_mono (s₂ := {ω | 12 * (3 * K_A ^ 2) * (Real.sqrt (x / n) + x / n) <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω|}) fun ω hω ↦ by
      simp only [bad, Set.mem_ofPred_eq] at hω ⊢; rw [← havg ω]; exact hthresh.trans_lt hω).trans
      (bernstein_orliczPsi1_tail hn1 (by positivity) hx_pos hξ_indep hξ_meas hξ_mean hξ_norm)
  refine ⟨G, hG_meas, hG_sub, ?_⟩
  rw [show Gᶜ = ⋃ t ∈ N, bad t by ext ω; simp [G, bad]]
  calc
    μ.real (⋃ t ∈ N, bad t) ≤ ∑ t ∈ N, μ.real (bad t) := measureReal_biUnion_finset_le N bad
    _ ≤ ∑ _t ∈ N, (2 * Real.exp (-x)) := Finset.sum_le_sum hterm
    _ = (N.card : ℝ) * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (25 : ℝ) ^ (q * (d₁ + d₂ + 1)) * (2 * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_right hN_card (by positivity)
    _ ≤ ζ := by
          rw [show (25 : ℝ) ^ (q * (d₁ + d₂ + 1)) = Real.exp ((q * (d₁ + d₂ + 1) : ℕ) * Real.log 25)
                by rw [exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 25)],
              show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log zero_lt_two).symm,
              show ζ = Real.exp (-Real.log ζ⁻¹) by
                rw [Real.exp_neg, Real.exp_log (inv_pos.2 hζ0), inv_inv],
              ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          rw [show ((q * (d₁ + d₂ + 1) : ℕ) : ℝ) = (q : ℝ) * (d₁ + d₂ + 1) by push_cast; ring]
          have h25_4 : (q : ℝ) * (d₁ + d₂ + 1) * Real.log 25 ≤ 4 * M_dim := by
            have := mul_le_mul_of_nonneg_left log_25_lt_four.le
              (by positivity : 0 ≤ (q : ℝ) * (d₁ + d₂ + 1))
            linarith [le_max_left ((q : ℝ) * (d₁ + d₂ + 1)) (Real.log ζ⁻¹)]
          have hlog2 : Real.log 2 ≤ M_dim := ((Real.log_lt_iff_lt_exp zero_lt_two).2
            (by linarith [Real.exp_one_gt_d9])).le.trans hM_ge_one
          have hB_le : Real.log ζ⁻¹ ≤ M_dim := le_max_right _ _
          dsimp only [x]; linarith

/-- **Sub-Gaussian matrix rank-RIP (failure-probability form)**: with explicit absolute constant
`C_D = 124416`, for independent Frobenius-isotropic $K_A$-sub-Gaussian sensing matrices
$A_1, \dots, A_n \in \mathbb{R}^{d_1 \times d_2}$ ($K_A \ge 1$), if
$n \ge 124416 K_A^4 \delta^{-2} \max\{q(d_1 + d_2 + 1), \log(\zeta^{-1})\}$
($1 \le q \le \min(d_1, d_2)$, $0 < \delta < 1$, $0 < \zeta$), then the failure probability of the
rank-$q$ RIP event with tolerance $\delta$ is at most $\zeta$. -/
theorem subgaussian_matrix_rank_rip_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ n q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ min d₁ d₂)
    {δ ζ K_A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hKA : 1 ≤ K_A)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Fin n → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A μ)
    (hA_iso : ∀ i M, ∫ ω, ⟪A i ω, M⟫_ℝ ^ 2 ∂μ = ‖M‖ ^ 2)
    (hA_subg : ∀ i M,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪A i ω, M⟫_ℝ) μ ≤
        ENNReal.ofReal (K_A * ‖M‖))
    (hn : 124416 * K_A ^ 4 * δ⁻¹ ^ 2 *
      max ((q : ℝ) * (d₁ + d₂ + 1)) (Real.log ζ⁻¹) ≤ n) :
    μ.real {ω | ∀ X : Matrix (Fin d₁) (Fin d₂) ℝ, X.rank ≤ q → ‖X‖ = 1 →
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, X⟫_ℝ ^ 2 - 1| ≤ δ}ᶜ ≤ ζ := by
  obtain ⟨G, _, hG_sub, hGc⟩ :=
    rip_net_event_compl_le hq1 hq hδ0 hδ1 hζ0 hKA hA_meas hA_indep hA_iso hA_subg hn
  exact (measureReal_mono (Set.compl_subset_compl.2 hG_sub)).trans hGc

/-- **Sub-Gaussian matrix rank-RIP (high-probability event form)**: under the hypotheses of
`subgaussian_matrix_rank_rip_compl_le`, the rank-$q$ RIP event with tolerance $\delta$ holds with
probability at least $1 - \zeta$. -/
theorem subgaussian_matrix_rank_rip {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ n q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ min d₁ d₂)
    {δ ζ K_A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hKA : 1 ≤ K_A)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Fin n → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A μ)
    (hA_iso : ∀ i M, ∫ ω, ⟪A i ω, M⟫_ℝ ^ 2 ∂μ = ‖M‖ ^ 2)
    (hA_subg : ∀ i M,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪A i ω, M⟫_ℝ) μ ≤
        ENNReal.ofReal (K_A * ‖M‖))
    (hn : 124416 * K_A ^ 4 * δ⁻¹ ^ 2 *
      max ((q : ℝ) * (d₁ + d₂ + 1)) (Real.log ζ⁻¹) ≤ n) :
    1 - ζ ≤ μ.real {ω | ∀ X : Matrix (Fin d₁) (Fin d₂) ℝ, X.rank ≤ q → ‖X‖ = 1 →
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪A i ω, X⟫_ℝ ^ 2 - 1| ≤ δ} := by
  obtain ⟨G, hG_meas, hG_sub, hGc⟩ :=
    rip_net_event_compl_le hq1 hq hδ0 hδ1 hζ0 hKA hA_meas hA_indep hA_iso hA_subg hn
  have hG_prob : μ.real G = 1 - μ.real Gᶜ := by rw [probReal_compl_eq_one_sub hG_meas]; ring
  exact (by linarith [hGc, hG_prob] : 1 - ζ ≤ μ.real G).trans (measureReal_mono hG_sub)

end SubgaussianMatrixRIP

/-! ### 3. Deterministic RIP-to-Operator-Norm Polarization and Noise Concentration -/

section PolarizationAndNoise

open scoped Matrix.Norms.Frobenius

/-- For any real matrix $M$ of rank at most $s$, $\|M\|_F \le \sqrt{s}\, \|M\|_2$. -/
theorem frobenius_norm_le_sqrt_rank_mul_spectralNorm {d₁ d₂ s : ℕ}
    {M : Matrix (Fin d₁) (Fin d₂) ℝ} (hr : M.rank ≤ s) :
    ‖M‖ ≤ Real.sqrt s * Matrix.spectralNorm M := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD M
  refine (sq_le_sq₀ (norm_nonneg M)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg M))).1 ?_
  rw [frobenius_norm_sq_eq_sum_sq, ← hD.1.sum_sq_eq_sum_sq_entries, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg s)]
  have hfilt : ∑ k : Fin (min d₁ d₂), D.s k ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (min d₁ d₂) ↦ (k : ℕ) < M.rank), D.s k ^ 2 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      have hnot : ¬ (k : ℕ) < M.rank := by simpa using hk
      have h0 : D.s k = 0 := le_antisymm
        (le_of_not_gt fun hp ↦ hnot ((hD.singularValues_pos_iff_lt_rank k).1 hp)) (hD.1.2.2.1 k)
      simp [h0]).symm
  rw [hfilt]
  refine (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hD.1.2.2.1 k)
    (show D.s k ≤ Matrix.spectralNorm M by
      rw [hD.singularValues_eq k, ← Matrix.singularValue_def,
        ← Matrix.singularValue_zero_eq_spectralNorm]
      exact Matrix.singularValue_antitone M (Nat.zero_le _)) 2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
    min_eq_right (le_min
      (by simpa [Fintype.card_fin] using M.rank_le_card_height)
      (by simpa [Fintype.card_fin] using M.rank_le_card_width))]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (sq_nonneg _)

/-- **Deterministic RIP-to-operator-norm polarization**: if $T$ is Frobenius-symmetric and obeys
$|\langle T X, X \rangle_F| \le \delta \|X\|_F^2$ for all matrices of rank at most
$\min(s + 1, \min(d_1, d_2))$, then for every $M$ with $\mathrm{rank}(M) \le s$,
$\|T M\|_2 \le \sqrt{s}\, \delta \|M\|_2$. -/
theorem spectralNorm_le_of_rank_rip {d₁ d₂ s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (T : Matrix (Fin d₁) (Fin d₂) ℝ →ₗ[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ)
    (hT_symm : ∀ M N, ⟪T M, N⟫_ℝ = ⟪M, T N⟫_ℝ)
    (hT_rip : ∀ X : Matrix (Fin d₁) (Fin d₂) ℝ, X.rank ≤ min (s + 1) (min d₁ d₂) →
      |⟪T X, X⟫_ℝ| ≤ δ * ‖X‖ ^ 2)
    {M : Matrix (Fin d₁) (Fin d₂) ℝ} (hM_rank : M.rank ≤ s) :
    Matrix.spectralNorm (T M) ≤ Real.sqrt s * δ * Matrix.spectralNorm M := by
  have hTM_frob : Matrix.spectralNorm (T M) ≤ δ * ‖M‖ := by
    rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hδ (norm_nonneg M)) fun v hv ↦ ?_
    by_cases hTv : (LinearMap.toContinuousLinearMap (T M).toEuclideanLin) v = 0
    · rw [hTv, norm_zero]; exact mul_nonneg hδ (norm_nonneg M)
    · set w := (LinearMap.toContinuousLinearMap (T M).toEuclideanLin) v
      set u : EuclideanSpace ℝ (Fin d₁) := ‖w‖⁻¹ • w
      have hu1 : ‖u‖ = 1 := by simpa [u] using norm_smul_inv_norm (𝕜 := ℝ) hTv
      have hw_norm : ‖w‖ = ⟪u, w⟫_ℝ := by
        dsimp only [u]; rw [real_inner_smul_self_left]; field_simp [(norm_pos_iff.2 hTv).ne']
      set N : Matrix (Fin d₁) (Fin d₂) ℝ := Matrix.vecMulVec u.ofLp v.ofLp
      have hN_norm : ‖N‖ = 1 := frobenius_norm_vecMulVec hu1 hv
      have hinner_eq : ⟪u, w⟫_ℝ = ⟪T M, N⟫_ℝ := by
        rw [← frobenius_inner_vecMulVec (T M) u v]
        simp only [w, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (T M *ᵥ v.ofLp) i * u.ofLp i = u.ofLp i * (T M *ᵥ v.ofLp) i; ring
      have hpol := abs_bilin_le_of_quad_le (fun X Y ↦ ⟪T X, Y⟫_ℝ)
        (fun X Y ↦ by rw [hT_symm, real_inner_comm])
        (fun X₁ X₂ Y ↦ by rw [map_add, inner_add_left])
        (fun c X Y ↦ by rw [map_smul, frobenius_inner_smul_left_real])
        (X := M) (Y := N) fun c₁ c₂ ↦ hT_rip _ (le_min
          ((Matrix.rank_add_le _ _).trans (Nat.add_le_add ((rank_smul_le _ _).trans hM_rank)
            ((rank_smul_le _ _).trans (Matrix.rank_vecMulVec_le _ _))))
          (le_min
            (by simpa [Fintype.card_fin] using Matrix.rank_le_card_height (c₁ • M + c₂ • N))
            (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width (c₁ • M + c₂ • N))))
      rw [show ‖w‖ = |⟪T M, N⟫_ℝ| by rw [← hinner_eq, ← hw_norm, abs_of_nonneg (norm_nonneg w)]]
      simpa [hN_norm] using hpol
  exact hTM_frob.trans ((mul_le_mul_of_nonneg_left
    (frobenius_norm_le_sqrt_rank_mul_spectralNorm hM_rank) hδ).trans_eq (by ring))

private lemma log_nine_lt_three : Real.log 9 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9)]
  have h3 : (2.71 : ℝ) ^ 3 < Real.exp 3 :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num)).trans_eq (by rw [← exp_natCast_mul]; norm_num)
  linarith [show (9 : ℝ) < (2.71 : ℝ) ^ 3 by norm_num]

private lemma noise_net_event_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ n : ℕ} (hD : 1 ≤ d₁ + d₂) (hn : d₁ + d₂ ≤ n)
    {K_A K_ε σ : ℝ} (hKA : 0 < K_A) (hKε : 0 < K_ε) (hσ : 0 ≤ σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Fin n → Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {ε : Fin n → Ω → ℝ}
    (hA_meas : ∀ i, Measurable (A i)) (hε_meas : ∀ i, Measurable (ε i))
    (hpair_indep : iIndepFun (fun i ω ↦ (A i ω, ε i ω)) μ)
    (hAε_indep : ∀ i, IndepFun (A i) (ε i) μ)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    (hε_subg : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (ε i) μ ≤
      ENNReal.ofReal (K_ε * σ))
    (hA_subg : ∀ i M,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪A i ω, M⟫_ℝ) μ ≤
        ENNReal.ofReal (K_A * ‖M‖)) :
    ∃ G : Set Ω, MeasurableSet G ∧
      (G ⊆ {ω | Matrix.spectralNorm ((n : ℝ)⁻¹ • ∑ i : Fin n, ε i ω • A i ω) ≤
        192 * K_A * K_ε * σ * Real.sqrt ((d₁ + d₂ : ℝ) / n)}) ∧
      μ.real Gᶜ ≤ 2 * Real.exp (-2 * (d₁ + d₂ : ℝ)) := by
  classical
  have hD_pos : (0 : ℝ) < d₁ + d₂ := by exact_mod_cast hD
  have hn1 : 1 ≤ n := hD.trans hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · let G : Set Ω := ⋂ i : Fin n, {ω | ε i ω = 0}
    have hGc_zero : μ Gᶜ = 0 := by
      have hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 0 := fun i ↦
        (MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero
          (isYoungFunction_expPowerYoung one_le_two) (hε_meas i).aestronglyMeasurable).1
          (le_antisymm (by simpa using hε_subg i) zero_le)
      exact ae_iff.1 (by simpa only [G, Set.mem_iInter, Set.mem_ofPred_eq] using ae_all_iff.2 hae)
    refine ⟨G, MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (hε_meas i) measurable_const,
      fun ω hω ↦ by simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢; simp [hω], ?_⟩
    rw [Measure.real, hGc_zero, ENNReal.toReal_zero]; positivity
  · set η : ℝ≥0 := (1 / 4 : ℝ≥0)
    have hη_ne : η ≠ 0 := by norm_num [η]
    have hη_lt : η < (1 / 2 : ℝ≥0) := by norm_num [η]
    obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ := exists_finset_isCover_sphere_euclideanSpace d₁ hη_ne
    obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ := exists_finset_isCover_sphere_euclideanSpace d₂ hη_ne
    rw [show (1 + 2 / (η : ℝ)) = 9 by norm_num [η]] at hN₁_card hN₂_card
    set K_W : ℝ := K_A * K_ε; have hKW_pos : 0 < K_W := mul_pos hKA hKε
    set γ_W : ℝ := Real.log 9 + 2
    have hγ_pos : 0 < γ_W := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9)]
    set x : ℝ := γ_W * (d₁ + d₂ : ℝ); have hx_pos : 0 < x := mul_pos hγ_pos hD_pos
    set M : ℝ := 96 * K_W * σ * Real.sqrt ((d₁ + d₂ : ℝ) / n); have hM0 : 0 ≤ M := by positivity
    have hthresh : 12 * (K_W * σ) * (Real.sqrt (x / n) + x / n) ≤ M := by
      set r : ℝ := (d₁ + d₂ : ℝ) / n
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 1 := by dsimp only [r]; rw [div_le_one hn_pos]; exact_mod_cast hn
      have hr_le_sqrt : r ≤ Real.sqrt r := by
        simpa [Real.sqrt_sq hr0] using Real.sqrt_le_sqrt (show r ^ 2 ≤ r by nlinarith)
      have hγ_lt5 : γ_W < 5 := by dsimp only [γ_W]; linarith [log_nine_lt_three]
      have hsqrt_γ : Real.sqrt γ_W < 3 := by
        have h1 := Real.sqrt_lt_sqrt hγ_pos.le (by linarith : γ_W < 9)
        have h9s : Real.sqrt 9 = 3 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        linarith
      have hsum : Real.sqrt (x / n) + x / (n : ℝ) ≤ 8 * Real.sqrt r := by
        rw [show x / (n : ℝ) = γ_W * r by dsimp only [x, r]; ring, Real.sqrt_mul hγ_pos.le]
        have := mul_le_mul_of_nonneg_left hr_le_sqrt hγ_pos.le
        nlinarith [Real.sqrt_nonneg r]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [M, r]; ring)
    let W (ω : Ω) : Matrix (Fin d₁) (Fin d₂) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, ε i ω • A i ω
    let G : Set Ω := ⋂ p ∈ (N₁ ×ˢ N₂), {ω | |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)| ≤ M}
    have hG_meas : MeasurableSet G := Finset.measurableSet_biInter (N₁ ×ˢ N₂) fun _ _ ↦ by
      have hW_entry : ∀ a b, Measurable (fun ω ↦ W ω a b) := fun a b ↦ by
        simp only [W, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          (hε_meas i).mul ((hA_meas i).eval_matrix))
      exact measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
          (Finset.measurable_sum Finset.univ fun b _ ↦ (hW_entry a b).mul measurable_const)))
        measurable_const
    have hG_sub : G ⊆ {ω | Matrix.spectralNorm (W ω) ≤
        192 * K_A * K_ε * σ * Real.sqrt ((d₁ + d₂ : ℝ) / n)} := fun ω hω ↦ by
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      exact (spectralNorm_le_of_isCover_sphere (W ω) hη_lt hM0
        (hN₁_sub.trans sphere_subset_closedBall) hN₁_cov hN₂_cov
        (fun u hu v hv ↦ hω (u, v) (Finset.mem_product.2 ⟨hu, hv⟩))).trans_eq
        (by dsimp only [η, M, K_W]; norm_num; ring)
    have hterm : ∀ p ∈ (N₁ ×ˢ N₂),
        μ.real {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|} ≤ 2 * Real.exp (-x) :=
      fun p hp ↦ by
        rcases Finset.mem_product.1 hp with ⟨hu, hv⟩
        let Muv : Matrix (Fin d₁) (Fin d₂) ℝ := Matrix.vecMulVec p.1.ofLp p.2.ofLp
        have hMuv_norm : ‖Muv‖ = 1 := frobenius_norm_vecMulVec
          (mem_sphere_zero_iff_norm.1 (hN₁_sub hu)) (mem_sphere_zero_iff_norm.1 (hN₂_sub hv))
        let Y : Fin n → Ω → ℝ := fun i ω ↦ ε i ω * ⟪A i ω, Muv⟫_ℝ
        have hinner_m := measurable_frobenius_inner Muv
        have hinner_meas : ∀ i, Measurable (fun ω ↦ ⟪A i ω, Muv⟫_ℝ) := fun i ↦
          hinner_m.comp (hA_meas i)
        have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
          have hind : IndepFun (ε i) (fun ω ↦ ⟪A i ω, Muv⟫_ℝ) μ :=
            (hAε_indep i).symm.comp measurable_id hinner_m
          rw [show (∫ ω, Y i ω ∂μ) = ∫ ω, ε i ω * ⟪A i ω, Muv⟫_ℝ ∂μ from rfl,
            hind.integral_fun_mul_eq_mul_integral (hε_meas i).aestronglyMeasurable
              (hinner_meas i).aestronglyMeasurable, hε_mean i, zero_mul]
        have hY_norm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Y i) μ ≤
            ENNReal.ofReal (K_W * σ) := fun i ↦ by
          have hA' := hA_subg i Muv; rw [hMuv_norm, mul_one] at hA'
          refine (eLuxemburgNorm_expPowerYoung_one_mul_le (μ := μ) (hε_meas i).aestronglyMeasurable
            (hinner_meas i).aestronglyMeasurable).trans ((mul_le_mul' (hε_subg i) hA').trans_eq ?_)
          rw [← ENNReal.ofReal_mul (mul_nonneg hKε.le hσ_pos.le)]; congr 1; dsimp only [K_W]; ring
        have hdot_eq : ∀ ω, dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp) =
            (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := fun ω ↦ by
          rw [frobenius_inner_vecMulVec (W ω) p.1 p.2]
          dsimp only [W, Y]; rw [frobenius_inner_smul_left_real, sum_inner]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ frobenius_inner_smul_left_real _ _ _
        have hY_indep : iIndepFun Y μ := hpair_indep.comp (fun _ z ↦ z.2 * ⟪z.1, Muv⟫_ℝ)
          (fun _ ↦ measurable_snd.mul (hinner_m.comp measurable_fst))
        have hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ := fun i ↦
          (hε_meas i).aestronglyMeasurable.mul (hinner_meas i).aestronglyMeasurable
        exact (measureReal_mono (s₂ := {ω | 12 * (K_W * σ) * (Real.sqrt (x / n) + x / n) <
            |(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω|}) fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← hdot_eq ω]; exact hthresh.trans_lt hω).trans
          (bernstein_orliczPsi1_tail hn1 (mul_pos hKW_pos hσ_pos) hx_pos
            hY_indep hY_meas hY_mean hY_norm)
    refine ⟨G, hG_meas, hG_sub, ?_⟩
    rw [show Gᶜ = ⋃ p ∈ (N₁ ×ˢ N₂), {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|} by
      ext ω; simp [G]]
    calc
      μ.real (⋃ p ∈ (N₁ ×ˢ N₂), {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|})
          ≤ ∑ p ∈ (N₁ ×ˢ N₂), μ.real {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|} :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (N₁ ×ˢ N₂), (2 * Real.exp (-x)) := Finset.sum_le_sum hterm
      _ = ((N₁ ×ˢ N₂).card : ℝ) * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 : ℝ) ^ (d₁ + d₂) * (2 * Real.exp (-x)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.card_product, Nat.cast_mul, pow_add]
            exact mul_le_mul hN₁_card hN₂_card (Nat.cast_nonneg _) (by positivity)
      _ = 2 * Real.exp (-2 * (d₁ + d₂ : ℝ)) := by
            rw [show (9 : ℝ) ^ (d₁ + d₂) = Real.exp ((d₁ + d₂ : ℕ) * Real.log 9) by
              rw [exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9)],
              mul_left_comm, ← Real.exp_add]
            congr 2; dsimp only [x, γ_W]; push_cast; ring

/-- **Noise operator-norm concentration (tail form)**: for independent pairs $(A_i, \varepsilon_i)$
with $A_i \perp \varepsilon_i$, $\mathbb{E}[\varepsilon_i] = 0$, $\|\varepsilon_i\|_{\psi_2} \le
K_\varepsilon \sigma$, and uniformly $K_A$-sub-Gaussian $A_i$, whenever $1 \le d_1 + d_2 \le n$,
$\mathbb{P}(\|n^{-1} \sum_i \varepsilon_i A_i\|_2 > 192 K_A K_\varepsilon \sigma \sqrt{(d_1+d_2)/n})
\le 2 \exp(-2(d_1 + d_2))$. -/
theorem subgaussian_noise_matrix_spectralNorm_tail {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ n : ℕ} (hD : 1 ≤ d₁ + d₂) (hn : d₁ + d₂ ≤ n)
    {K_A K_ε σ : ℝ} (hKA : 0 < K_A) (hKε : 0 < K_ε) (hσ : 0 ≤ σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Fin n → Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {ε : Fin n → Ω → ℝ}
    (hA_meas : ∀ i, Measurable (A i)) (hε_meas : ∀ i, Measurable (ε i))
    (hpair_indep : iIndepFun (fun i ω ↦ (A i ω, ε i ω)) μ)
    (hAε_indep : ∀ i, IndepFun (A i) (ε i) μ) (hε_mean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    (hε_subg : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (ε i) μ ≤
      ENNReal.ofReal (K_ε * σ))
    (hA_subg : ∀ i M,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪A i ω, M⟫_ℝ) μ ≤
        ENNReal.ofReal (K_A * ‖M‖)) :
    μ.real {ω | 192 * K_A * K_ε * σ * Real.sqrt ((d₁ + d₂ : ℝ) / n) <
        Matrix.spectralNorm ((n : ℝ)⁻¹ • ∑ i : Fin n, ε i ω • A i ω)} ≤
      2 * Real.exp (-2 * (d₁ + d₂ : ℝ)) := by
  obtain ⟨G, _, hG_sub, hGc⟩ := noise_net_event_compl_le hD hn hKA hKε hσ
    hA_meas hε_meas hpair_indep hAε_indep hε_mean hε_subg hA_subg
  exact (measureReal_mono (s₁ := {ω | 192 * K_A * K_ε * σ * Real.sqrt ((d₁ + d₂ : ℝ) / n) <
      Matrix.spectralNorm ((n : ℝ)⁻¹ • ∑ i : Fin n, ε i ω • A i ω)}) (s₂ := Gᶜ) fun _ hω hG ↦
    not_le_of_gt (Set.mem_ofPred_eq.mp hω) (Set.mem_ofPred_eq.mp (hG_sub hG))).trans hGc

/-- **Noise operator-norm concentration (high-probability event form)**: under the hypotheses of
`subgaussian_noise_matrix_spectralNorm_tail`, the spectral norm of $n^{-1} \sum_i \varepsilon_i A_i$
is at most $192 K_A K_\varepsilon \sigma \sqrt{(d_1+d_2)/n}$ with probability at least
$1 - 2 \exp(-2(d_1 + d_2))$. -/
theorem subgaussian_noise_matrix_spectralNorm_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ n : ℕ} (hD : 1 ≤ d₁ + d₂) (hn : d₁ + d₂ ≤ n)
    {K_A K_ε σ : ℝ} (hKA : 0 < K_A) (hKε : 0 < K_ε) (hσ : 0 ≤ σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Fin n → Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {ε : Fin n → Ω → ℝ}
    (hA_meas : ∀ i, Measurable (A i)) (hε_meas : ∀ i, Measurable (ε i))
    (hpair_indep : iIndepFun (fun i ω ↦ (A i ω, ε i ω)) μ)
    (hAε_indep : ∀ i, IndepFun (A i) (ε i) μ) (hε_mean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    (hε_subg : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (ε i) μ ≤
      ENNReal.ofReal (K_ε * σ))
    (hA_subg : ∀ i M,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪A i ω, M⟫_ℝ) μ ≤
        ENNReal.ofReal (K_A * ‖M‖)) :
    1 - 2 * Real.exp (-2 * (d₁ + d₂ : ℝ)) ≤
      μ.real {ω | Matrix.spectralNorm ((n : ℝ)⁻¹ • ∑ i : Fin n, ε i ω • A i ω) ≤
        192 * K_A * K_ε * σ * Real.sqrt ((d₁ + d₂ : ℝ) / n)} := by
  obtain ⟨G, hG_meas, hG_sub, hGc⟩ := noise_net_event_compl_le hD hn hKA hKε hσ
    hA_meas hε_meas hpair_indep hAε_indep hε_mean hε_subg hA_subg
  have hG_prob : μ.real G = 1 - μ.real Gᶜ := by rw [probReal_compl_eq_one_sub hG_meas]; ring
  exact (by linarith [hGc, hG_prob] : 1 - 2 * Real.exp (-2 * (d₁ + d₂ : ℝ)) ≤ μ.real G).trans
    (measureReal_mono hG_sub)

end PolarizationAndNoise

/-! ### 4. Constructive Nontrivial Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- **Nontrivial Orlicz $\psi_2/\psi_1$ positive and negative witnesses on `Bool`**: under the
uniform probability measure on `Bool`, the symmetric Rademacher variable $X$ is centered,
satisfies $\|X\|_{\psi_2}^{\mathrm{ext}} \le 2$ (and $\|X\|_{\psi_1}^{\mathrm{ext}} \le 2$,
yielding `HasSubexponentialMGF X 6 μ`), and violates $\|X\|_{\psi_1}^{\mathrm{ext}} \le 1/2$. -/
theorem exists_nontrivial_eLuxemburgNorm_expPowerYoung_and_not :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → ℝ),
      X true ≠ X false ∧ (∫ b, X b ∂μ = 0) ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤ ENNReal.ofReal 2 ∧
      TauCeti.Probability.HasSubexponentialMGF X 6 μ ∧
      ¬ MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal (1 / 2) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hX_meas : AEStronglyMeasurable X μ := (Measurable.of_discrete (f := X)).aestronglyMeasurable
  have hX_mean : ∫ b, X b ∂μ = 0 := by
    rw [integral_fintype Integrable.of_finite]; simp [μ, X, Measure.real]
  have hX_abs : ∀ b : Bool, |X b| = 1 := fun b ↦ by cases b <;> simp [X]
  have hX_psi : ∀ {p : ℝ}, 1 ≤ p → Real.exp ((1 / 2 : ℝ) ^ p) ≤ 2 →
      MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≤ ENNReal.ofReal 2 := fun hp hexp ↦ by
    rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num,
      MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung hp) hX_meas
        (by norm_num)]
    refine (lintegral_mono fun b ↦ ?_).trans (by rw [lintegral_const, one_mul, measure_univ])
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hX_abs b,
      NNReal.coe_ofNat, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hX_psi2 := hX_psi (p := 2) one_le_two (by
    have h4 : (Real.exp ((1 / 2 : ℝ) ^ (2 : ℝ))) ^ 4 = Real.exp 1 := by
      rw [Real.rpow_ofNat, ← exp_natCast_mul]; norm_num
    by_contra! hgt; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hgt.le 4])
  have hX_psi1 := hX_psi (p := 1) le_rfl (by
    rw [Real.rpow_one]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)])
  have hX_not : ¬ MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal (1 / 2) := by
    intro hle
    rw [show ENNReal.ofReal (1 / 2) = (((1 / 2 : ℝ≥0)) : ℝ≥0∞) by
          rw [← ENNReal.ofReal_coe_nnreal]; norm_num,
      MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl) hX_meas
        (by norm_num)] at hle
    have hconst : ∀ b : Bool, expPowerYoung 1 (‖X b‖₊ / (1 / 2 : ℝ≥0)) =
        ENNReal.ofReal (Real.exp 2 - 1) := fun b ↦ by
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hX_abs b]; norm_num
    simp only [hconst, lintegral_const, measure_univ, mul_one] at hle
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
        (by norm_num) (show 2 ≠ 0 by norm_num)
      rw [← exp_natCast_mul] at h; norm_num at h; exact h
    exact (((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith) :
      ENNReal.ofReal 1 < ENNReal.ofReal (Real.exp 2 - 1)).trans_le (by simpa using hle)).false
  exact ⟨μ, hμ_prob, X, by norm_num [X], hX_mean, hX_psi2,
    by simpa [show (3 : ℝ) * 2 = 6 by norm_num] using
      hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one zero_lt_two hX_meas hX_mean hX_psi1,
    hX_not⟩

/-- **Nontrivial `Fin 2` linear-operator witnesses for rank-RIP polarization**: on
`Matrix (Fin 2) (Fin 2) ℝ`, the identity operator satisfies the rank-$2$ RIP quadratic bound with
$\delta = 1$, whereas $2 \cdot \mathrm{id}$ violates it. -/
theorem exists_nontrivial_rank_rip_operator_and_not :
    (∃ T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      (∀ M N, ⟪T M, N⟫_ℝ = ⟪M, T N⟫_ℝ) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.rank ≤ min (1 + 1) (min 2 2) →
        |⟪T X, X⟫_ℝ| ≤ 1 * ‖X‖ ^ 2)) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      (∀ M N, ⟪T M, N⟫_ℝ = ⟪M, T N⟫_ℝ) ∧
      ¬ (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.rank ≤ min (1 + 1) (min 2 2) →
        |⟪T X, X⟫_ℝ| ≤ 1 * ‖X‖ ^ 2)) := by
  refine ⟨⟨LinearMap.id, fun _ _ ↦ rfl, fun X _ ↦ ?_⟩,
    ⟨(2 : ℝ) • LinearMap.id, fun M N ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [LinearMap.id_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖X‖), one_mul]
  · change ⟪(2 : ℝ) • M, N⟫_ℝ = ⟪M, (2 : ℝ) • N⟫_ℝ
    rw [frobenius_inner_smul_left_real, frobenius_inner_smul_right_real]
  · have h1 := h (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp [Fintype.card_fin])
    have hn1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]; norm_num [Fin.sum_univ_two]
    change |⟪(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1⟫_ℝ| ≤
      1 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 at h1
    rw [frobenius_inner_smul_left_real, real_inner_self_eq_norm_sq, hn1] at h1; norm_num at h1

end Witnesses

end ProbabilityTheory
