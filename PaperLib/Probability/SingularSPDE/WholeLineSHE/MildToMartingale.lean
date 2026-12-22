module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# From Mild Itô–Walsh SHE Solutions to Bertini–Giacomin Martingale Solutions

Establishes equivalences under standard Lean axioms turning mild Itô–Walsh solutions of the 1D
multiplicative
stochastic heat equation into Bertini–Giacomin martingale-problem solutions:

* `IsWholeLineMildSheSolution.toMartingaleSolution`: every whole-line mild SHE solution with
  sub-exponential continuous initial datum $z_0$ satisfies `IsWholeLineSheMartingaleSolution`.
* Compact-support heat-propagator test-function estimates shared with `NarrowWedgeMartingale`.

The core identity evaluates spatial pairings against $\varphi, \varphi'' \in C_c^\infty(\mathbb{R})$
by Bochner–Walsh stochastic Fubini (`walsh_fubini_ae`), combines them via the Duhamel heat equation
(`lineHeatPropagator_sub_eq_integral`), and invokes the Walsh linear and quadratic martingale
theorems (`IsLineWalshIntegralFor.isAeMartingaleOn` and
`IsLineWalshIntegralFor.quad_isAeMartingaleOn`).
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

/-! ### 1. Congruence and Restriction for Almost-Sure Martingales -/

section MartingaleHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Almost-sure congruence for `IsAeMartingaleOn`. -/
lemma IsAeMartingaleOn.congr_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {a b : ℝ}
    {X Y : ℝ → Ω → ℝ} (hX : IsAeMartingaleOn μ ℱ a b X)
    (hXY : ∀ t ∈ Icc a b, X t =ᵐ[μ] Y t) : IsAeMartingaleOn μ ℱ a b Y := by
  refine ⟨fun t ht ↦ (hX.1 t ht).congr (hXY t ht), fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · obtain ⟨Z, hZm, hZeq⟩ := hX.2.1 t ht
    exact ⟨Z, hZm, (hXY t ht).symm.trans hZeq⟩
  · exact (condExp_congr_ae (hXY t ht).symm).trans ((hX.2.2 s hs t ht hst).trans (hXY s hs))

/-- Restricting an `IsAeMartingaleOn` to a smaller closed interval. -/
lemma IsAeMartingaleOn.mono {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {a b a' b' : ℝ}
    {X : ℝ → Ω → ℝ} (hX : IsAeMartingaleOn μ ℱ a b X) (ha : a ≤ a') (hb : b' ≤ b) :
    IsAeMartingaleOn μ ℱ a' b' X :=
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  ⟨fun t ht ↦ hX.1 t (hsub ht), fun t ht ↦ hX.2.1 t (hsub ht),
    fun s hs t ht hst ↦ hX.2.2 s (hsub hs) t (hsub ht) hst⟩

end MartingaleHelpers

/-! ### 2. Compact-Support Test Function Heat-Propagator Estimates -/

section TestFunctionHeatEstimates

/-- Exponential decay $y \mapsto e^{-c|y|}$ is integrable on $\mathbb{R}$ for $c > 0$. -/
private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-(c * |y|))) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(c * |y|))) (Iic 0) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy ↦ by
      rw [abs_of_nonpos hy, mul_neg, neg_neg]) measurableSet_Iic
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(c * |y|))) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun y hy ↦ by
      dsimp only; rw [abs_of_pos hy, neg_mul]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

/-- Any compactly supported function on $\mathbb{R}$ vanishes outside $[-R, R]$ for some
$R \ge 1$. -/
lemma exists_support_radius {ψ : ℝ → ℝ} (hsupp : HasCompactSupport ψ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R < |x| → ψ x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 1, le_max_right _ _, fun x hx ↦ ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hcb := hR₀ hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
  linarith [le_max_left R₀ 1]

/-- A compactly supported continuous function on $\mathbb{R}$ has sub-exponential growth. -/
lemma hasSubexpGrowth_of_compactSupport {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) : HasSubexpGrowth ψ := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hsupp
  refine ⟨max M 0, le_max_right _ _, 0, le_rfl, fun x ↦ ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact (by simpa [Real.norm_eq_abs] using hM x : |ψ x| ≤ M).trans (le_max_left _ _)

/-- Uniform $L^\infty$ contractivity of the heat propagator `lineHeatPropagator`. -/
lemma abs_lineHeatPropagator_le_const {α u : ℝ} (hα : 0 < α) (hu : 0 < u)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) (z : ℝ) :
    |lineHeatPropagator α u ψ z| ≤ M := by
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [lineHeatPropagator_def]
  have hint : Integrable (fun y : ℝ ↦ lineHeatKernel α u (z - y) * M) :=
    ((integrable_lineHeatKernel hα hu).comp_sub_left z).mul_const M
  calc |∫ y : ℝ, lineHeatKernel α u (z - y) * ψ y|
      ≤ ∫ y : ℝ, |lineHeatKernel α u (z - y) * ψ y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, lineHeatKernel α u (z - y) * M := by
        refine integral_mono ?_ hint fun y ↦ ?_
        · refine hint.mono' ?_ (.of_forall fun y ↦ ?_)
          · exact (continuous_abs.measurable.comp (((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
              hψ.measurable)).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_abs, abs_mul,
              abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
            exact mul_le_mul_of_nonneg_left (hM y) (lineHeatKernel_nonneg _ _ _)
        · rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_left (hM y) (lineHeatKernel_nonneg _ _ _)
    _ = M := by
        rw [MeasureTheory.integral_mul_const,
          integral_sub_left_eq_self (lineHeatKernel α u) volume z,
          integral_lineHeatKernel hα hu, one_mul]

/-- Exponential spatial decay of $P_u^\alpha \psi$ uniform in $u \in (0, T]$ for compactly
supported continuous $\psi$. -/
lemma abs_lineHeatPropagator_le_exp_tail {α T : ℝ} (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioc (0 : ℝ) T, ∀ z : ℝ,
      |lineHeatPropagator α u ψ z| ≤ C * Real.exp (-(b * |z|)) := by
  obtain ⟨R, hR, hzero⟩ := exists_support_radius hsupp
  obtain ⟨M₀, hM₀⟩ := hψ.bounded_above_of_compact_support hsupp
  let M : ℝ := max M₀ 0
  have hM : ∀ y, |ψ y| ≤ M := fun y ↦
    (by simpa [Real.norm_eq_abs] using hM₀ y : |ψ y| ≤ M₀).trans (le_max_left _ _)
  have hMnn : 0 ≤ M := le_max_right _ _
  refine ⟨2 * M * Real.exp (b * R + b ^ 2 * α * T / 2), by positivity, fun u hu z ↦ ?_⟩
  have hmul_le : |lineHeatPropagator α u ψ z| * Real.exp (b * |z|) ≤
      2 * M * Real.exp (b * R + b ^ 2 * α * T / 2) := by
    rw [lineHeatPropagator_def, ← abs_of_pos (Real.exp_pos (b * |z|)), ← abs_mul,
      ← MeasureTheory.integral_mul_const]
    have hdom_int : Integrable (fun y : ℝ ↦
        (M * Real.exp (b * R)) * (lineHeatKernel α u (z - y) * Real.exp (b * |z - y|))) := by
      have h1 : Integrable (fun w : ℝ ↦ lineHeatKernel α u w * Real.exp (b * |w|)) := by
        simpa only [zero_sub, lineHeatKernel_neg] using
          integrable_lineHeatKernel_mul_exp_abs hα hu.1 b 0
      exact (h1.comp_sub_left z).const_mul (M * Real.exp (b * R))
    have hpt : ∀ y : ℝ, |lineHeatKernel α u (z - y) * ψ y * Real.exp (b * |z|)| ≤
        (M * Real.exp (b * R)) * (lineHeatKernel α u (z - y) * Real.exp (b * |z - y|)) := fun y ↦ by
      by_cases hy : |y| ≤ R
      · rw [abs_mul, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _),
          abs_of_pos (Real.exp_pos _)]
        have htri : |z| ≤ |z - y| + R := by
          have : |z| ≤ |z - y| + |y| := by
            simpa only [sub_add_cancel] using abs_add_le (z - y) y
          linarith
        have hexp : Real.exp (b * |z|) ≤ Real.exp (b * R) * Real.exp (b * |z - y|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc lineHeatKernel α u (z - y) * |ψ y| * Real.exp (b * |z|)
            ≤ lineHeatKernel α u (z - y) * M * (Real.exp (b * R) * Real.exp (b * |z - y|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM y) (lineHeatKernel_nonneg _ _ _))
                hexp (Real.exp_pos _).le (mul_nonneg (lineHeatKernel_nonneg _ _ _) hMnn)
          _ = _ := by ring
      · rw [hzero y (lt_of_not_ge hy), mul_zero, zero_mul, abs_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    have hint_l : Integrable (fun y : ℝ ↦
        |lineHeatKernel α u (z - y) * ψ y * Real.exp (b * |z|)|) := by
      refine hdom_int.mono' ?_ (.of_forall fun y ↦ ?_)
      · exact (continuous_abs.measurable.comp ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
          hψ.measurable).mul measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs]; exact hpt y
    calc |∫ y : ℝ, lineHeatKernel α u (z - y) * ψ y * Real.exp (b * |z|)|
        ≤ ∫ y : ℝ, |lineHeatKernel α u (z - y) * ψ y * Real.exp (b * |z|)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, (M * Real.exp (b * R)) *
            (lineHeatKernel α u (z - y) * Real.exp (b * |z - y|)) :=
          integral_mono hint_l hdom_int hpt
      _ = (M * Real.exp (b * R)) *
            ∫ w : ℝ, lineHeatKernel α u (0 - w) * Real.exp (b * |w|) := by
          rw [MeasureTheory.integral_const_mul,
            integral_sub_left_eq_self (fun w : ℝ ↦ lineHeatKernel α u w * Real.exp (b * |w|))
              volume z]
          refine congrArg _ (integral_congr_ae (.of_forall fun w ↦ by
            dsimp only; rw [zero_sub, lineHeatKernel_neg]))
      _ ≤ (M * Real.exp (b * R)) * (2 * Real.exp (b ^ 2 * α * u / 2) * Real.exp (b * |0|)) :=
          mul_le_mul_of_nonneg_left (integral_lineHeatKernel_mul_exp_abs_le hα hu.1 hb 0)
            (by positivity)
      _ ≤ (M * Real.exp (b * R)) * (2 * Real.exp (b ^ 2 * α * T / 2) * 1) := by
          simp only [abs_zero, mul_zero, Real.exp_zero]
          gcongr; exact hu.2
      _ = 2 * M * Real.exp (b * R + b ^ 2 * α * T / 2) := by rw [Real.exp_add]; ring
  rw [Real.exp_neg]
  calc |lineHeatPropagator α u ψ z|
      = |lineHeatPropagator α u ψ z| * Real.exp (b * |z|) * (Real.exp (b * |z|))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ ≤ 2 * M * Real.exp (b * R + b ^ 2 * α * T / 2) * (Real.exp (b * |z|))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr (Real.exp_pos _).le)

/-- Self-adjointness of `lineHeatPropagator α r` with respect to `lineSpatialPairing`. -/
lemma lineSpatialPairing_lineHeatPropagator_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : Continuous f) (hfg : HasSubexpGrowth f)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    lineSpatialPairing (lineHeatPropagator α r f) ψ =
      ∫ y : ℝ, f y * lineHeatPropagator α r ψ y := by
  rcases hfg with ⟨C_f, hCf, a_f, haf, hf_bd⟩
  obtain ⟨R, hR, hzero⟩ := exists_support_radius hsupp
  obtain ⟨M₀, hM₀⟩ := hψ.bounded_above_of_compact_support hsupp
  let M : ℝ := max M₀ 0
  have hM : ∀ x, |ψ x| ≤ M := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x : |ψ x| ≤ M₀).trans (le_max_left _ _)
  have hMnn : 0 ≤ M := le_max_right _ _
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α r (p.1 - p.2) * f p.2 * ψ p.1) :=
    (((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_fst.sub measurable_snd))).mul
      (hf.measurable.comp measurable_snd)).mul (hψ.measurable.comp measurable_fst)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ lineHeatKernel α r (p.1 - p.2) * f p.2 * ψ p.1)
      (volume.prod volume) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_meas.aemeasurable.eNorm]
    have hslice : ∀ x : ℝ, ∫⁻ y : ℝ, ‖lineHeatKernel α r (x - y) * f y * ψ x‖ₑ ≤
        (Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal
          (M * C_f * (2 * Real.exp (a_f ^ 2 * α * r / 2) * Real.exp (a_f * R)))) x := fun x ↦ by
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        have hxR : |x| ≤ R := abs_le.mpr hx
        have hdom_y : Integrable (fun y : ℝ ↦
            (M * C_f) * (lineHeatKernel α r (x - y) * Real.exp (a_f * |y|))) :=
          (integrable_lineHeatKernel_mul_exp_abs hα hr a_f x).const_mul (M * C_f)
        have hpt_y : ∀ y : ℝ, |lineHeatKernel α r (x - y) * f y * ψ x| ≤
            (M * C_f) * (lineHeatKernel α r (x - y) * Real.exp (a_f * |y|)) := fun y ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
          calc lineHeatKernel α r (x - y) * |f y| * |ψ x|
              ≤ lineHeatKernel α r (x - y) * (C_f * Real.exp (a_f * |y|)) * M :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd y) (lineHeatKernel_nonneg _ _ _))
                  (hM x) (abs_nonneg _) (mul_nonneg (lineHeatKernel_nonneg _ _ _)
                    (mul_nonneg hCf (Real.exp_pos _).le))
            _ = _ := by ring
        have hint_y : Integrable (fun y : ℝ ↦ |lineHeatKernel α r (x - y) * f y * ψ x|) := by
          refine hdom_y.mono' ?_ (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact hpt_y y)
          exact (continuous_abs.measurable.comp
            ((((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
              hf.measurable).mul measurable_const)).aestronglyMeasurable
        simp_rw [Real.eNorm_eq_ofReal_abs]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ y : ℝ, |lineHeatKernel α r (x - y) * f y * ψ x|
            ≤ ∫ y : ℝ, (M * C_f) * (lineHeatKernel α r (x - y) * Real.exp (a_f * |y|)) :=
              integral_mono hint_y hdom_y hpt_y
          _ = (M * C_f) * ∫ y : ℝ, lineHeatKernel α r (x - y) * Real.exp (a_f * |y|) :=
              MeasureTheory.integral_const_mul _ _
          _ ≤ (M * C_f) * (2 * Real.exp (a_f ^ 2 * α * r / 2) * Real.exp (a_f * |x|)) :=
              mul_le_mul_of_nonneg_left (integral_lineHeatKernel_mul_exp_abs_le hα hr haf x)
                (by positivity)
          _ ≤ M * C_f * (2 * Real.exp (a_f ^ 2 * α * r / 2) * Real.exp (a_f * R)) := by gcongr
      · rw [indicator_of_notMem hx]
        have hgt : R < |x| := lt_of_not_ge fun h ↦ hx (abs_le.mp h)
        simp [hzero x hgt]
    calc ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖lineHeatKernel α r (x - y) * f y * ψ x‖ₑ
        ≤ ∫⁻ x : ℝ, (Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal
            (M * C_f * (2 * Real.exp (a_f ^ 2 * α * r / 2) * Real.exp (a_f * R)))) x :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (M * C_f * (2 * Real.exp (a_f ^ 2 * α * r / 2) * Real.exp (a_f * R))) *
            volume (Icc (-R) R) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  rw [lineSpatialPairing_def]
  have hL : (∫ x : ℝ, lineHeatPropagator α r f x * ψ x) =
      ∫ x : ℝ, ∫ y : ℝ, lineHeatKernel α r (x - y) * f y * ψ x := by
    congr 1 with x
    rw [lineHeatPropagator_def, ← MeasureTheory.integral_mul_const]
  rw [hL, integral_integral_swap hF_int]
  congr 1 with y
  rw [lineHeatPropagator_def, ← MeasureTheory.integral_const_mul]
  congr 1 with x
  rw [show lineHeatKernel α r (x - y) = lineHeatKernel α r (y - x) by
    rw [← lineHeatKernel_neg, neg_sub]]
  ring

/-- Spatial pairing of the heat kernel equals the heat propagator evaluated at $0$. -/
lemma lineSpatialPairing_lineHeatKernel_eq (α r : ℝ) (ψ : ℝ → ℝ) :
    lineSpatialPairing (lineHeatKernel α r) ψ = lineHeatPropagator α r ψ 0 := by
  rw [lineSpatialPairing_def, lineHeatPropagator_def]
  congr 1 with y
  rw [zero_sub, lineHeatKernel_neg]

/-- Rewritten Duhamel heat identity for $P_u^\alpha \varphi(z)$ minus its Laplacian integral. -/
lemma lineHeatPropagator_sub_integral_eq {α u : ℝ} (hα : 0 < α) (hu : 0 < u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (z : ℝ) :
    lineHeatPropagator α u φ z -
        (α / 2) * ∫ r in (0 : ℝ)..u, lineHeatPropagator α r (deriv (deriv φ)) z = φ z := by
  linarith [lineHeatPropagator_sub_eq_integral hα hu hφ hsupp z]

/-- Increment Duhamel cancellation on $[\varepsilon, t]$ for times $s < \varepsilon \le t$. -/
lemma lineHeatPropagator_sub_sub_integral_eq_zero {α s ε t : ℝ} (hα : 0 < α)
    (hsε : s < ε) (hεt : ε ≤ t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (z : ℝ) :
    lineHeatPropagator α (t - s) φ z - lineHeatPropagator α (ε - s) φ z -
        (α / 2) * ∫ r in ε..t, lineHeatPropagator α (r - s) (deriv (deriv φ)) z = 0 := by
  have h1 := lineHeatPropagator_sub_eq_integral hα (sub_pos.mpr (hsε.trans_le hεt)) hφ hsupp z
  have h2 := lineHeatPropagator_sub_eq_integral hα (sub_pos.mpr hsε) hφ hsupp z
  have hshift : (∫ r in ε..t, lineHeatPropagator α (r - s) (deriv (deriv φ)) z) =
      ∫ u in (ε - s)..(t - s), lineHeatPropagator α u (deriv (deriv φ)) z :=
    intervalIntegral.integral_comp_sub_right (fun u ↦ lineHeatPropagator α u (deriv (deriv φ)) z) s
  let ψ : C(ℝ, ℝ) := ⟨deriv (deriv φ), ((contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp hφ).2).2).continuous⟩
  have hψg : HasSubexpGrowth ψ :=
    hasSubexpGrowth_of_compactSupport ψ.continuous hsupp.deriv.deriv
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t - s →
      IntervalIntegrable (fun u ↦ lineHeatPropagator α u (deriv (deriv φ)) z) volume a b := by
    intro a b ha hab hb
    have hT' : 0 < t - s := sub_pos.mpr (hsε.trans_le hεt)
    let fcont : ℝ → ℝ := fun u ↦ lineHeatPropagatorPath α (t - s) ψ
      ⟨max 0 (min (t - s) u), le_max_left _ _, max_le hT'.le (min_le_left _ _)⟩ z
    have hfc : Continuous fcont :=
      ((continuous_eval_const z).comp (lineHeatPropagatorPath α (t - s) ψ).continuous).comp
        (by fun_prop)
    refine (hfc.intervalIntegrable a b).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (show ∀ᵐ u : ℝ, u ≠ 0 from
        compl_mem_ae_iff.mpr (measure_singleton 0))] with u hu hne
    rw [uIoc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_le_of_ne (ha.trans hu.1.le) hne.symm
    have hu_le : u ≤ t - s := hu.2.trans hb
    dsimp only [fcont]
    have hcl : (⟨max 0 (min (t - s) u), le_max_left _ _, max_le hT'.le (min_le_left _ _)⟩ :
        Icc (0 : ℝ) (t - s)) = ⟨u, ⟨hu_pos.le, hu_le⟩⟩ := by
      ext; dsimp only; rw [min_eq_right hu_le, max_eq_right hu_pos.le]
    rw [hcl, lineHeatPropagatorPath_of_pos hα hψg hu_pos z]; rfl
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (ε - s) le_rfl (sub_pos.mpr hsε).le (sub_le_sub_right hεt s))
    (hint (ε - s) (t - s) (sub_pos.mpr hsε).le (sub_le_sub_right hεt s) le_rfl)
  rw [hshift]; linear_combination h1 - h2 - (α / 2) * hadj

/-- Deterministic Duhamel cancellation for whole-line initial data $z_0$:
$\langle P_t^\alpha z_0, \varphi \rangle - \langle z_0, \varphi \rangle -
\frac{\alpha}{2} \int_0^t \langle P_r^\alpha z_0, \varphi'' \rangle\,dr = 0$. -/
lemma det_duhamel_wholeLine_eq_zero {α T t : ℝ} (hα : 0 < α) (hT : 0 < T)
    (ht : t ∈ Ioc (0 : ℝ) T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    lineSpatialPairing (lineHeatPropagator α t z₀) φ - lineSpatialPairing z₀ φ -
        (α / 2) * ∫ r in (0 : ℝ)..t,
          lineSpatialPairing (lineHeatPropagator α r z₀) (deriv (deriv φ)) = 0 := by
  have hddφ_c : Continuous (deriv (deriv φ)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2).continuous
  have hddφ_s : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  rcases hz₀ with ⟨C₀, hC₀, a₀, ha₀, hz₀_bd⟩
  obtain ⟨C_tail, hCt, htail⟩ := abs_lineHeatPropagator_le_exp_tail (T := T) hα hddφ_c hddφ_s
    (b := a₀ + 1) (by linarith)
  have hpair_r : ∀ r ∈ Ioo (0 : ℝ) t,
      lineSpatialPairing (lineHeatPropagator α r z₀) (deriv (deriv φ)) =
        ∫ y : ℝ, z₀ y * lineHeatPropagator α r (deriv (deriv φ)) y := fun r hr ↦
    lineSpatialPairing_lineHeatPropagator_eq hα hr.1 z₀.continuous ⟨C₀, hC₀, a₀, ha₀, hz₀_bd⟩
      hddφ_c hddφ_s
  let ψ : C(ℝ, ℝ) := ⟨deriv (deriv φ), hddφ_c⟩
  have hψg : HasSubexpGrowth ψ := hasSubexpGrowth_of_compactSupport hddφ_c hddφ_s
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ z₀ p.2 * lineHeatPropagator α p.1 (deriv (deriv φ)) p.2)
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
    let P_path := lineHeatPropagatorPath α T ψ
    let clampT : ℝ → Icc (0 : ℝ) T := fun r ↦
      ⟨max 0 (min T r), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hP_cont : Continuous (fun p : ℝ × ℝ ↦ z₀ p.2 * P_path (clampT p.1) p.2) :=
      (z₀.continuous.comp continuous_snd).mul
        ((continuous_eval (X := ℝ) (Y := ℝ)).comp
          (((P_path.continuous.comp (by fun_prop)).prodMk continuous_snd)))
    have hF_ae : (fun p : ℝ × ℝ ↦ z₀ p.2 * lineHeatPropagator α p.1 (deriv (deriv φ)) p.2) =ᵐ[
        (volume.restrict (Ioo (0 : ℝ) t)).prod volume]
        fun p : ℝ × ℝ ↦ z₀ p.2 * P_path (clampT p.1) p.2 := by
      have hae1 : ∀ᵐ r : ℝ ∂(volume.restrict (Ioo (0 : ℝ) t)), r ∈ Ioo (0 : ℝ) t :=
        ae_restrict_mem measurableSet_Ioo
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae1] with p hp
      have hpT : p.1 ≤ T := hp.2.le.trans ht.2
      have hcl : clampT p.1 = ⟨p.1, ⟨hp.1.le, hpT⟩⟩ := by
        ext; dsimp only [clampT]; rw [min_eq_right hpT, max_eq_right hp.1.le]
      rw [hcl, lineHeatPropagatorPath_of_pos hα hψg hp.1 p.2]; rfl
    have hdom_y : Integrable (fun y : ℝ ↦ (C₀ * C_tail) * Real.exp (-|y|)) := by
      have h1 : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) := by
        simpa only [one_mul] using integrable_exp_neg_mul_abs zero_lt_one
      exact h1.const_mul (C₀ * C_tail)
    have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ (C₀ * C_tail) * Real.exp (-|p.2|))
        ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      exact (integrable_const (1 : ℝ)).mul_prod hdom_y |>.congr (.of_forall fun p ↦ by simp)
    refine hdom_prod.mono' (hP_cont.aestronglyMeasurable.congr hF_ae.symm) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    calc |z₀ p.2| * |lineHeatPropagator α p.1 (deriv (deriv φ)) p.2|
        ≤ (C₀ * Real.exp (a₀ * |p.2|)) * (C_tail * Real.exp (-((a₀ + 1) * |p.2|))) :=
          mul_le_mul (hz₀_bd p.2) (htail p.1 ⟨hp.1, hp.2.le.trans ht.2⟩ p.2)
            (abs_nonneg _) (by positivity)
      _ = (C₀ * C_tail) * (Real.exp (a₀ * |p.2|) * Real.exp (-((a₀ + 1) * |p.2|))) := by ring
      _ = (C₀ * C_tail) * Real.exp (-|p.2|) := by rw [← Real.exp_add]; congr 2; ring
  have hswap : (∫ r in (0 : ℝ)..t,
      lineSpatialPairing (lineHeatPropagator α r z₀) (deriv (deriv φ))) =
      ∫ y : ℝ, z₀ y * ∫ r in (0 : ℝ)..t, lineHeatPropagator α r (deriv (deriv φ)) y := by
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hpair_r, integral_integral_swap hF_int]
    congr 1 with y
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_const_mul]
  rw [lineSpatialPairing_lineHeatPropagator_eq hα ht.1 z₀.continuous ⟨C₀, hC₀, a₀, ha₀, hz₀_bd⟩
    hφ.continuous hsupp, lineSpatialPairing_def, hswap]
  have hi1 : Integrable (fun y : ℝ ↦ z₀ y * lineHeatPropagator α t φ y) := by
    obtain ⟨C₁, hC₁, ht1⟩ := abs_lineHeatPropagator_le_exp_tail (T := T) hα hφ.continuous hsupp
      (b := a₀ + 1) (by linarith)
    have hdom : Integrable (fun y : ℝ ↦ (C₀ * C₁) * Real.exp (-|y|)) := by
      simpa only [one_mul] using
        (integrable_exp_neg_mul_abs zero_lt_one).const_mul (C₀ * C₁)
    refine hdom.mono' ?_ (.of_forall fun y ↦ ?_)
    · let Pφ := lineHeatPropagatorPath α T ⟨φ, hφ.continuous⟩
      have hφg : HasSubexpGrowth (⟨φ, hφ.continuous⟩ : C(ℝ, ℝ)) :=
        hasSubexpGrowth_of_compactSupport hφ.continuous hsupp
      refine (z₀.continuous.mul (Pφ ⟨t, ht.1.le, ht.2⟩).continuous).aestronglyMeasurable.congr
        (.of_forall fun y ↦ ?_)
      dsimp only [Pφ, Pi.mul_apply]
      rw [lineHeatPropagatorPath_of_pos hα hφg (t := ⟨t, ht.1.le, ht.2⟩) ht.1 y]; rfl
    · rw [Real.norm_eq_abs, abs_mul]
      calc |z₀ y| * |lineHeatPropagator α t φ y|
          ≤ (C₀ * Real.exp (a₀ * |y|)) * (C₁ * Real.exp (-((a₀ + 1) * |y|))) :=
            mul_le_mul (hz₀_bd y) (ht1 t ht y) (abs_nonneg _) (by positivity)
        _ = (C₀ * C₁) * (Real.exp (a₀ * |y|) * Real.exp (-((a₀ + 1) * |y|))) := by ring
        _ = (C₀ * C₁) * Real.exp (-|y|) := by rw [← Real.exp_add]; congr 2; ring
  have hi2 : Integrable (fun y : ℝ ↦ z₀ y * φ y) :=
    (z₀.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hi3 : Integrable (fun y : ℝ ↦ (α / 2) * (z₀ y *
      ∫ r in (0 : ℝ)..t, lineHeatPropagator α r (deriv (deriv φ)) y)) := by
    have h1 := hF_int.integral_prod_right
    have heq : (fun y : ℝ ↦ (α / 2) * (z₀ y * ∫ r in (0 : ℝ)..t,
          lineHeatPropagator α r (deriv (deriv φ)) y)) =
        fun y ↦ (α / 2) * ∫ r in Ioo (0 : ℝ) t,
          z₀ y * lineHeatPropagator α r (deriv (deriv φ)) y := by
      ext y; rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_const_mul]
    rw [heq]; exact h1.const_mul (α / 2)
  have hi12 : Integrable (fun y : ℝ ↦ z₀ y * lineHeatPropagator α t φ y - z₀ y * φ y) :=
    hi1.sub hi2
  rw [← MeasureTheory.integral_const_mul, ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  have hzero_y : ∀ y : ℝ, z₀ y * lineHeatPropagator α t φ y - z₀ y * φ y -
      (α / 2) * (z₀ y * ∫ r in (0 : ℝ)..t, lineHeatPropagator α r (deriv (deriv φ)) y) = 0 := by
    intro y
    linear_combination z₀ y * lineHeatPropagator_sub_eq_integral hα ht.1 hφ hsupp y
  simp_rw [hzero_y]; exact integral_zero _ _

/-- Deterministic Duhamel cancellation for narrow-wedge initial data $\delta_0$ on
$[\varepsilon, t]$. -/
lemma det_duhamel_narrowWedge_eq_zero {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε) (hεt : ε ≤ t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    lineSpatialPairing (lineHeatKernel α t) φ - lineSpatialPairing (lineHeatKernel α ε) φ -
        (α / 2) * ∫ r in ε..t,
          lineSpatialPairing (lineHeatKernel α r) (deriv (deriv φ)) = 0 := by
  simp_rw [lineSpatialPairing_lineHeatKernel_eq]
  simpa only [sub_zero] using lineHeatPropagator_sub_sub_integral_eq_zero hα hε hεt hφ hsupp 0

end TestFunctionHeatEstimates

/-! ### 3. Whole-Line Mild-to-Martingale Theorem -/

section WholeLineMildToMartingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def wholeLinePairedKernel {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (r : Icc (0 : ℝ) T) (ψ : ℝ → ℝ)
    (z : ℝ × ℝ) (om : Ω) : ℝ :=
  if hz : 0 < z.1 ∧ z.1 < r.val then
    lam * lineHeatPropagator α (r.val -
        z.1) ψ z.2 * Z om ⟨z.1, hz.1.le, hz.2.le.trans r.property.2⟩ z.2
  else 0

private noncomputable def wholeLineTestIntegrand (T lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) (z : ℝ × ℝ) (om : Ω) : ℝ :=
  if hz : z.1 ∈ Ioc (0 : ℝ) T then
    lam * φ z.2 * Z om ⟨z.1, hz.1.le, hz.2⟩ z.2
  else 0

/-- Spatial Walsh Fubini for a whole-line mild SHE solution paired against
$\psi \in C_c(\mathbb{R})$. -/
private lemma wholeLine_spatial_pairing_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {r : Icc (0 : ℝ) T} (hr : 0 < r.val) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    IsLinePredictableWalshIntegrand μ ℱ T (wholeLinePairedKernel α lam Z r ψ) ∧
      (fun om ↦ lineSpatialPairing (Z om r) ψ -
        lineSpatialPairing (lineHeatPropagator α r.val z₀) ψ) =ᵐ[μ]
        J (wholeLinePairedKernel α lam Z r ψ) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨R, hR, hzero⟩ := exists_support_radius hsupp
  let σ : Measure ℝ := volume.restrict (Icc (-R) R)
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨hpred_x, hcont_x⟩ :=
    continuous_lineSheMildIntegrand_toLp (lam := lam) hα hZ.measurable hZ.adapted hZ.growth r
  let H : ℝ → ℝ × ℝ → Ω → ℝ := fun x z om ↦ ψ x * lineSheMildIntegrand α lam Z r x z om
  let G : ℝ → Ω → ℝ := fun x om ↦ ψ x * (Z om r x - lineHeatPropagator α r.val z₀ x)
  have hH_pred : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H x) := fun x ↦
    (hpred_x x).smul (ψ x)
  have hH_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2)
      (σ.prod (posHalfLineSpaceTimeMeasure.prod μ)) := by
    let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨max 0 (min T s), le_max_left _ _, max_le (r.property.1.trans r.property.2) (min_le_left _ _)⟩
    have hset : MeasurableSet {p : ℝ × ((ℝ × ℝ) × Ω) | 0 < p.2.1.1 ∧ p.2.1.1 ≤ r.val} :=
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd)))
        |>.inter (measurableSet_le (measurable_fst.comp (measurable_fst.comp measurable_snd))
          measurable_const)
    have hbody : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        ψ p.1 * (lam * lineHeatKernel α (r.val - p.2.1.1) (p.1 - p.2.1.2) *
          Z p.2.2 (clampT p.2.1.1) p.2.1.2)) := by
      have hK : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
          lineHeatKernel α (r.val - p.2.1.1) (p.1 - p.2.1.2)) :=
        (measurable_lineHeatKernel α).comp
          ((measurable_const.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_fst.sub (measurable_snd.comp (measurable_fst.comp measurable_snd))))
      have hZm : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampT p.2.1.1) p.2.1.2) :=
        (measurable_eval_Icc_path hZ.measurable).comp
          ((((by fun_prop : Measurable clampT).comp
            (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))
      exact (hψ.measurable.comp measurable_fst).mul ((measurable_const.mul hK).mul hZm)
    have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2) = fun p ↦
        if 0 < p.2.1.1 ∧ p.2.1.1 ≤ r.val then
          ψ p.1 * (lam * lineHeatKernel α (r.val - p.2.1.1) (p.1 - p.2.1.2) *
            Z p.2.2 (clampT p.2.1.1) p.2.1.2) else 0 := by
      ext p; dsimp only [H]; rw [lineSheMildIntegrand_def]
      by_cases h : 0 < p.2.1.1 ∧ p.2.1.1 ≤ r.val
      · rw [dite_eq_left h, ite_eq_left h]
        have hcl : clampT p.2.1.1 = ⟨p.2.1.1, ⟨h.1.le, h.2.trans r.property.2⟩⟩ := by
          ext; dsimp only [clampT]; rw [min_eq_right (h.2.trans r.property.2), max_eq_right h.1.le]
        rw [hcl]
      · rw [dite_eq_right h, ite_eq_right h, mul_zero]
    rw [heq]; exact (hbody.ite hset measurable_const).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (σ.prod μ) := by
    have hZ_m : Measurable (fun p : ℝ × Ω ↦ Z p.2 r p.1) :=
      (measurable_eval_Icc_path hZ.measurable).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hP_c : Continuous (fun x : ℝ ↦ lineHeatPropagator α r.val z₀ x) :=
      (lineHeatPropagatorPath α T z₀ r).continuous.congr fun x ↦
        lineHeatPropagatorPath_of_pos hα hz₀ hr x
    exact ((hψ.measurable.comp measurable_fst).mul
      (hZ_m.sub (hP_c.measurable.comp measurable_fst))).aestronglyMeasurable
  have hG_eq : ∀ x : ℝ, G x =ᵐ[μ] J (H x) := fun x ↦ by
    obtain ⟨hpx, heqx⟩ := hZ.mild_eq r hr x
    filter_upwards [heqx, hJ.map_smul (ψ x) _ hpx] with om h1 h2
    dsimp only [G, H]; rw [h1, add_sub_cancel_left]; exact h2.symm
  have hφ_cont : Continuous (fun x : ℝ ↦
      (⟨(hH_pred x).memLp.toLp (Function.uncurry (H x)), (hH_pred x).choose_spec⟩ :
        lineWalshPredictableSubspace μ ℱ T)) := by
    have heq : (fun x : ℝ ↦
        (⟨(hH_pred x).memLp.toLp (Function.uncurry (H x)), (hH_pred x).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T)) =
        fun x ↦ ψ x • (⟨(hpred_x x).memLp.toLp
          (Function.uncurry (lineSheMildIntegrand α lam Z r x)), (hpred_x x).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T) := by
      ext1 x; apply Subtype.ext; apply Lp.ext
      filter_upwards [(hH_pred x).memLp.coeFn_toLp,
        Lp.coeFn_smul (ψ x) ((hpred_x x).memLp.toLp _),
        (hpred_x x).memLp.coeFn_toLp] with p h1 h2 h3
      rw [h1, Submodule.coe_smul, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
    rw [heq]; exact hψ.smul hcont_x
  have hφ_int : Integrable (fun x : ℝ ↦
      (⟨(hH_pred x).memLp.toLp (Function.uncurry (H x)), (hH_pred x).choose_spec⟩ :
        lineWalshPredictableSubspace μ ℱ T)) σ :=
    hφ_cont.integrableOn_Icc
  obtain ⟨hint_pred, hint_ae⟩ := walsh_fubini_ae hJ hH_pred hH_meas hG_meas hG_eq hφ_int
  have hkern_ae : Function.uncurry (fun z om ↦ ∫ x, H x z om ∂σ) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (wholeLinePairedKernel α lam Z r ψ) := by
    have hne : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ r.val := by
      rw [posHalfLineSpaceTimeMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae
        (compl_mem_ae_iff.mpr (measure_singleton r.val)))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with p hp
    dsimp only [Function.uncurry, H, wholeLinePairedKernel]
    by_cases h1 : 0 < p.1.1 ∧ p.1.1 < r.val
    · rw [dite_eq_left h1]
      have hcongr : (fun x : ℝ ↦ ψ x * lineSheMildIntegrand α lam Z r x p.1 p.2) = fun x ↦
          (lam * Z p.2 ⟨p.1.1, h1.1.le, h1.2.le.trans r.property.2⟩ p.1.2) *
            (lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) * ψ x) := by
        ext x; rw [lineSheMildIntegrand_def, dite_eq_left ⟨h1.1, h1.2.le⟩,
          show lineHeatKernel α (r.val - p.1.1) (x - p.1.2) =
            lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) by rw [← lineHeatKernel_neg, neg_sub]]
        ring
      rw [hcongr, MeasureTheory.integral_const_mul]
      have hind : ∫ x in Icc (-R) R, lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) * ψ x =
          ∫ x : ℝ, lineHeatKernel α (r.val - p.1.1) (p.1.2 - x) * ψ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)), mul_zero]
      rw [hind, ← lineHeatPropagator_def]; ring
    · rw [dite_eq_right h1]
      have hnot : ¬ (0 < p.1.1 ∧ p.1.1 ≤ r.val) := fun h ↦ h1 ⟨h.1, lt_of_le_of_ne h.2 hp⟩
      simp_rw [lineSheMildIntegrand_def, dite_eq_right hnot, mul_zero]
      exact integral_zero _ _
  have hpred_out : IsLinePredictableWalshIntegrand μ ℱ T (wholeLinePairedKernel α lam Z r ψ) :=
    hint_pred.congr_ae hkern_ae
  refine ⟨hpred_out, ?_⟩
  have hJ_congr := hJ.ae_eq_of_ae_eq hint_pred hpred_out hkern_ae
  filter_upwards [hint_ae, hJ_congr] with om h1 h2
  have hG_eq_om : (∫ x, G x om ∂σ) =
      lineSpatialPairing (Z om r) ψ - lineSpatialPairing (lineHeatPropagator α r.val z₀) ψ := by
    dsimp only [G, σ]
    have hfull : (∫ x in Icc (-R) R, ψ x * (Z om r x - lineHeatPropagator α r.val z₀ x)) =
        ∫ x : ℝ, (Z om r x * ψ x - lineHeatPropagator α r.val z₀ x * ψ x) := by
      have heq : (fun x : ℝ ↦ ψ x * (Z om r x - lineHeatPropagator α r.val z₀ x)) =
          fun x ↦ Z om r x * ψ x - lineHeatPropagator α r.val z₀ x * ψ x := funext fun x ↦ by ring
      rw [heq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)), mul_zero, mul_zero, sub_self]
    have hiZ : Integrable (fun x : ℝ ↦ Z om r x * ψ x) :=
      ((Z om r).continuous.mul hψ).integrable_of_hasCompactSupport hsupp.mul_left
    have hP_int : Integrable (fun x : ℝ ↦ lineHeatPropagator α r.val z₀ x * ψ x) := by
      refine (((lineHeatPropagatorPath α T z₀ r).continuous.mul hψ).integrable_of_hasCompactSupport
        hsupp.mul_left).congr (.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply]; rw [lineHeatPropagatorPath_of_pos hα hz₀ hr x]
    rw [hfull, integral_sub hiZ hP_int, ← lineSpatialPairing_def, ← lineSpatialPairing_def]
  exact hG_eq_om.symm.trans (h1.trans h2)

/-- Time-integrated Walsh Fubini for a whole-line mild SHE solution over $(0, t)$. -/
private lemma wholeLine_time_pairing_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {t : Icc (0 : ℝ) T} (ht : 0 < t.val) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    let H_int : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if hz : 0 < z.1 ∧ z.1 < t.val then
        lam * (∫ r in z.1..t.val, lineHeatPropagator α (r - z.1) ψ z.2) *
          Z om ⟨z.1, hz.1.le, hz.2.le.trans t.property.2⟩ z.2
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T H_int ∧
      (fun om ↦ (∫ r in (0 : ℝ)..t.val,
          lineSpatialPairing (if hr : r ∈ Icc (0 : ℝ) T then Z om ⟨r, hr⟩ else 0) ψ) -
        ∫ r in (0 : ℝ)..t.val, lineSpatialPairing (lineHeatPropagator α r z₀) ψ) =ᵐ[μ] J H_int := by
  intro H_int
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let σ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) t.val)
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let H : ℝ → ℝ × ℝ → Ω → ℝ := fun r z om ↦
    if hr : r ∈ Ioo (0 : ℝ) t.val then
      wholeLinePairedKernel α lam Z ⟨r, hr.1.le, hr.2.le.trans t.property.2⟩ ψ z om
    else 0
  let G : ℝ → Ω → ℝ := fun r om ↦
    if hr : r ∈ Ioo (0 : ℝ) t.val then
      lineSpatialPairing (Z om ⟨r, hr.1.le, hr.2.le.trans t.property.2⟩) ψ -
        lineSpatialPairing (lineHeatPropagator α r z₀) ψ
    else 0
  have hH_pred : ∀ r : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H r) := fun r ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) t.val
    · have heq : H r =
        wholeLinePairedKernel α lam Z ⟨r, hr.1.le, hr.2.le.trans t.property.2⟩ ψ := by
        ext z om; dsimp only [H]; exact dite_eq_left hr
      rw [heq]
      exact (wholeLine_spatial_pairing_ae hα hJ hz₀ hZ hr.1 hψ hsupp).1
    · have heq : H r = 0 := by ext z om; dsimp only [H]; exact dite_eq_right hr
      rw [heq]; exact isLinePredictableWalshIntegrand_zero μ ℱ T
  have hG_eq : ∀ r : ℝ, G r =ᵐ[μ] J (H r) := fun r ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) t.val
    · have heqH : H r =
        wholeLinePairedKernel α lam Z ⟨r, hr.1.le, hr.2.le.trans t.property.2⟩ ψ := by
        ext z om; dsimp only [H]; exact dite_eq_left hr
      have heqG : G r = fun om ↦
          lineSpatialPairing (Z om ⟨r, hr.1.le, hr.2.le.trans t.property.2⟩) ψ -
            lineSpatialPairing (lineHeatPropagator α r z₀) ψ := by
        ext om; dsimp only [G]; exact dite_eq_left hr
      rw [heqH, heqG]
      exact (wholeLine_spatial_pairing_ae hα hJ hz₀ hZ hr.1 hψ hsupp).2
    · have heqH : H r = 0 := by ext z om; dsimp only [H]; exact dite_eq_right hr
      have heqG : G r = 0 := by ext om; dsimp only [G]; exact dite_eq_right hr
      rw [heqH, heqG]; exact hJ.map_zero_ae_eq.symm
  let ψC : C(ℝ, ℝ) := ⟨ψ, hψ⟩
  have hψg : HasSubexpGrowth ψC := hasSubexpGrowth_of_compactSupport hψ hsupp
  let Pψ := lineHeatPropagatorPath α T ψC
  let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_c : Continuous clampT := by fun_prop
  have hH_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2)
      (σ.prod (ν.prod μ)) := by
    have hset : MeasurableSet
        {p : ℝ × ((ℝ × ℝ) × Ω) | p.1 ∈ Ioo (0 : ℝ) t.val ∧ 0 < p.2.1.1 ∧ p.2.1.1 < p.1} :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_lt measurable_const
          (measurable_fst.comp (measurable_fst.comp measurable_snd))).inter
          (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_snd))
            measurable_fst))
    have hP_m : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        Pψ (clampT (p.1 - p.2.1.1)) p.2.1.2) :=
      (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((Pψ.continuous.measurable.comp (hclamp_c.measurable.comp
          (measurable_fst.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have hZ_m : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampT p.2.1.1) p.2.1.2) :=
      (measurable_eval_Icc_path hZ.measurable).comp
        (((hclamp_c.measurable.comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2) = fun p ↦
        if p.1 ∈ Ioo (0 : ℝ) t.val ∧ 0 < p.2.1.1 ∧ p.2.1.1 < p.1 then
          lam * Pψ (clampT (p.1 - p.2.1.1)) p.2.1.2 * Z p.2.2 (clampT p.2.1.1) p.2.1.2
        else 0 := by
      ext p; dsimp only [H, wholeLinePairedKernel]
      by_cases h1 : p.1 ∈ Ioo (0 : ℝ) t.val ∧ 0 < p.2.1.1 ∧ p.2.1.1 < p.1
      · rw [ite_eq_left h1, dite_eq_left h1.1, dite_eq_left h1.2]
        have hcl1 : clampT (p.1 - p.2.1.1) = ⟨p.1 - p.2.1.1,
            ⟨(sub_pos.mpr h1.2.2).le, by linarith [h1.1.2, h1.2.1, t.property.2]⟩⟩ := by
          ext; dsimp only [clampT]
          rw [min_eq_right (by linarith [h1.1.2, h1.2.1, t.property.2]),
            max_eq_right (sub_pos.mpr h1.2.2).le]
        have hcl2 : clampT p.2.1.1 = ⟨p.2.1.1, ⟨h1.2.1.le, h1.2.2.le.trans
            (h1.1.2.le.trans t.property.2)⟩⟩ := by
          ext; dsimp only [clampT]
          rw [min_eq_right (h1.2.2.le.trans (h1.1.2.le.trans t.property.2)), max_eq_right h1.2.1.le]
        rw [hcl1, hcl2, lineHeatPropagatorPath_of_pos hα hψg (sub_pos.mpr h1.2.2) p.2.1.2]; rfl
      · rw [ite_eq_right h1]
        by_cases hr : p.1 ∈ Ioo (0 : ℝ) t.val
        · rw [dite_eq_left hr, dite_eq_right (fun h2 ↦ h1 ⟨hr, h2⟩)]
        · exact dite_eq_right hr
    rw [heq]
    exact (((measurable_const.mul hP_m).mul hZ_m).ite hset measurable_const).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (σ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × Ω | p.1 ∈ Ioo (0 : ℝ) t.val} :=
      measurableSet_Ioo.preimage measurable_fst
    have hZ_pair : Measurable (fun p : ℝ × Ω ↦ ∫ x : ℝ, Z p.2 (clampT p.1) x * ψ x) := by
      have hm : Measurable (Function.uncurry fun (p : ℝ × Ω) (x : ℝ) ↦
          Z p.2 (clampT p.1) x * ψ x) :=
        ((measurable_eval_Icc_path hZ.measurable).comp
          (((hclamp_c.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd).prodMk (measurable_snd.comp measurable_fst))).mul
          (hψ.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have hP_pair : Measurable (fun r : ℝ ↦
        ∫ x : ℝ, lineHeatPropagatorPath α T z₀ (clampT r) x * ψ x) := by
      have hm : Measurable (Function.uncurry fun r x : ℝ ↦
          lineHeatPropagatorPath α T z₀ (clampT r) x * ψ x) :=
        ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
          (((lineHeatPropagatorPath α T z₀).continuous.measurable.comp
            (hclamp_c.measurable.comp measurable_fst)).prodMk measurable_snd)).mul
          (hψ.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    have heq : Function.uncurry G = fun p : ℝ × Ω ↦
        if p.1 ∈ Ioo (0 : ℝ) t.val then
          (∫ x : ℝ, Z p.2 (clampT p.1) x * ψ x) -
            ∫ x : ℝ, lineHeatPropagatorPath α T z₀ (clampT p.1) x * ψ x
        else 0 := by
      ext p; dsimp only [Function.uncurry, G]
      by_cases hr : p.1 ∈ Ioo (0 : ℝ) t.val
      · rw [dite_eq_left hr, ite_eq_left hr, lineSpatialPairing_def, lineSpatialPairing_def]
        have hcl : clampT p.1 = ⟨p.1, hr.1.le, hr.2.le.trans t.property.2⟩ := by
          ext; dsimp only [clampT]; rw [min_eq_right
              (hr.2.le.trans t.property.2), max_eq_right hr.1.le]
        rw [hcl]; congr 2; ext x; rw [lineHeatPropagatorPath_of_pos hα hz₀ hr.1 x]
      · rw [dite_eq_right hr, ite_eq_right hr]
    rw [heq]
    exact ((hZ_pair.sub (hP_pair.comp measurable_fst)).ite
      hset measurable_const).aestronglyMeasurable
  -- Uniform time-independent L²(ν ⊗ μ) dominating function for H r
  rcases hZ.growth with ⟨C_Z, hCZ, a_Z, haZ, hZ_bd⟩
  obtain ⟨C_tail, hCt, htail⟩ := abs_lineHeatPropagator_le_exp_tail (T := T) hα hψ hsupp
    (b := a_Z / 2 + 1) (by positivity)
  let Dom : (ℝ × ℝ) × Ω → ℝ := fun p ↦
    if hz : p.1.1 ∈ Ioc (0 : ℝ) T then
      (lam * C_tail * Real.exp (-((a_Z / 2 + 1) * |p.1.2|)) *
        Z p.2 ⟨p.1.1, hz.1.le, hz.2⟩ p.1.2) ^ 2
    else 0
  have hDom_meas : Measurable Dom := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (0 : ℝ) T} :=
      measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
    have hbody : Measurable (fun p : (ℝ × ℝ) × Ω ↦
        (lam * C_tail * Real.exp (-((a_Z / 2 + 1) * |p.1.2|)) *
          Z p.2 (clampT p.1.1) p.1.2) ^ 2) := by
      have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampT p.1.1) p.1.2) :=
        (measurable_eval_Icc_path hZ.measurable).comp
          (((hclamp_c.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      exact (((measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (continuous_abs.measurable.comp
          (measurable_snd.comp measurable_fst))).neg))).mul hZm).pow_const 2)
    have heq : Dom = fun p ↦ if p.1.1 ∈ Ioc (0 : ℝ) T then
        (lam * C_tail * Real.exp (-((a_Z / 2 + 1) * |p.1.2|)) *
          Z p.2 (clampT p.1.1) p.1.2) ^ 2 else 0 := by
      ext p; dsimp only [Dom]
      by_cases hz : p.1.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hz, ite_eq_left hz]
        have hcl : clampT p.1.1 = ⟨p.1.1, hz.1.le, hz.2⟩ := by
          ext; dsimp only [clampT]; rw [min_eq_right hz.2, max_eq_right hz.1.le]
        rw [hcl]
      · rw [dite_eq_right hz, ite_eq_right hz]
    rw [heq]; exact hbody.ite hset measurable_const
  have hDom_int : Integrable Dom (ν.prod μ) := by
    refine ⟨hDom_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnn : ∀ p, ‖Dom p‖ₑ = ENNReal.ofReal (Dom p) := fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp only [Dom]; split_ifs <;> positivity)]
    simp_rw [hnn]
    rw [lintegral_prod _ hDom_meas.ennreal_ofReal.aemeasurable]
    have hslice : ∀ z : ℝ × ℝ, ∫⁻ om, ENNReal.ofReal (Dom (z, om)) ∂μ ≤
        (Ioc (0 : ℝ) T).indicator (fun s ↦
          ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)))) z.1 := fun z ↦ by
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
      · rw [indicator_of_mem hz]
        have hdom_om : Integrable (fun om ↦ Dom (z, om)) μ := by
          have heq : (fun om ↦ Dom (z, om)) = fun om ↦
              (lam * C_tail * Real.exp (-((a_Z / 2 + 1) * |z.2|))) ^ 2 *
                (Z om ⟨z.1, hz.1.le, hz.2⟩ z.2) ^ 2 := by
            ext om; dsimp only [Dom]; rw [dite_eq_left hz]; ring
          rw [heq]; exact (hZ_bd ⟨z.1, hz.1.le, hz.2⟩ z.2).1.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hdom_om (.of_forall fun _ ↦ by
          dsimp only [Dom]; rw [dite_eq_left hz]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have heq : (fun om ↦ Dom (z, om)) = fun om ↦
            (lam ^ 2 * C_tail ^ 2 * Real.exp (-((a_Z + 2) * |z.2|))) *
              (Z om ⟨z.1, hz.1.le, hz.2⟩ z.2) ^ 2 := by
          ext om; dsimp only [Dom]; rw [dite_eq_left hz]
          have hex : Real.exp (-((a_Z / 2 + 1) * |z.2|)) ^ 2 =
              Real.exp (-((a_Z + 2) * |z.2|)) := by
            rw [← exp_natCast_mul]; congr 1; push_cast; ring
          calc (lam * C_tail * Real.exp (-((a_Z / 2 + 1) * |z.2|)) *
                Z om ⟨z.1, hz.1.le, hz.2⟩ z.2) ^ 2
              = lam ^ 2 * C_tail ^ 2 * Real.exp (-((a_Z / 2 + 1) * |z.2|)) ^ 2 *
                (Z om ⟨z.1, hz.1.le, hz.2⟩ z.2) ^ 2 := by ring
            _ = _ := by rw [hex]
        rw [heq, integral_const_mul]
        calc lam ^ 2 * C_tail ^ 2 * Real.exp (-((a_Z + 2) * |z.2|)) *
              ∫ om, (Z om ⟨z.1, hz.1.le, hz.2⟩ z.2) ^ 2 ∂μ
            ≤ lam ^ 2 * C_tail ^ 2 * Real.exp (-((a_Z + 2) * |z.2|)) *
                (C_Z * Real.exp (a_Z * |z.2|)) :=
              mul_le_mul_of_nonneg_left (hZ_bd ⟨z.1, hz.1.le, hz.2⟩ z.2).2 (by positivity)
          _ = lam ^ 2 * C_tail ^ 2 * C_Z *
                (Real.exp (-((a_Z + 2) * |z.2|)) * Real.exp (a_Z * |z.2|)) := by ring
          _ = lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)) := by
              rw [← Real.exp_add]; congr 2; ring
      · rw [indicator_of_notMem hz]
        have h0 : ∀ om, Dom (z, om) = 0 := fun om ↦ by dsimp only [Dom]; exact dite_eq_right hz
        simp [h0]
    have hdom_z_int : Integrable (fun y : ℝ ↦
        lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |y|))) := by
      have h1 : Integrable (fun y : ℝ ↦ Real.exp (-(2 * |y|))) :=
        integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)
      exact h1.const_mul _
    calc ∫⁻ z, ∫⁻ om, ENNReal.ofReal (Dom (z, om)) ∂μ ∂ν
        ≤ ∫⁻ z, (Ioc (0 : ℝ) T).indicator (fun _ ↦
            ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)))) z.1 ∂ν :=
          lintegral_mono hslice
      _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc (0 : ℝ) T).indicator (fun _ ↦
            ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |y|)))) s := by
          dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod]
          have hm_exp : Measurable (fun z : ℝ × ℝ ↦
              ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)))) :=
            (measurable_const.mul (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp
                measurable_snd)).neg)).ennreal_ofReal
          have hme : Measurable (fun z : ℝ × ℝ ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦
              ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)))) z.1) := by
            have heq : (fun z : ℝ × ℝ ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦
                ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)))) z.1) =
                (Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)).indicator (fun z : ℝ × ℝ ↦
                  ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |z.2|)))) := by
              ext z; by_cases hs : z.1 ∈ Ioc (0 : ℝ) T <;> simp [hs]
            rw [heq]; exact hm_exp.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
          exact hme.aemeasurable
      _ = (∫⁻ _ in Ioc (0 : ℝ) T, (1 : ℝ≥0∞)) *
            ∫⁻ y : ℝ, ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |y|))) := by
          have hinner : ∀ s : ℝ, (∫⁻ y : ℝ, (Ioc (0 : ℝ) T).indicator (fun _ ↦
                ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |y|)))) s) =
              (Ioc (0 : ℝ) T).indicator (fun _ ↦ (1 : ℝ≥0∞)) s *
                ∫⁻ y : ℝ, ENNReal.ofReal (lam ^ 2 * C_tail ^ 2 * C_Z * Real.exp (-(2 * |y|))) := by
            intro s; by_cases hs : s ∈ Ioc (0 : ℝ) T <;> simp [hs]
          simp_rw [hinner]
          rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioc),
            lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ ?_
          · rw [setLIntegral_one]; exact measure_Ioc_lt_top
          · rw [← ofReal_integral_eq_lintegral_ofReal hdom_z_int (.of_forall fun _ ↦ by positivity)]
            exact ENNReal.ofReal_lt_top
  have hH_le_Dom : ∀ (r : ℝ) (p : (ℝ × ℝ) × Ω), H r p.1 p.2 ^ 2 ≤ Dom p := fun r p ↦ by
    dsimp only [H, wholeLinePairedKernel, Dom]
    by_cases hr : r ∈ Ioo (0 : ℝ) t.val
    · rw [dite_eq_left hr]
      by_cases hz : 0 < p.1.1 ∧ p.1.1 < r
      · have hzT : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨hz.1, hz.2.le.trans (hr.2.le.trans t.property.2)⟩
        rw [dite_eq_left hz, dite_eq_left hzT, ← sq_abs,
          ← sq_abs (lam * C_tail * Real.exp (-((a_Z / 2 + 1) * |p.1.2|)) *
            Z p.2 ⟨p.1.1, hzT.1.le, hzT.2⟩ p.1.2)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hCt, abs_of_pos (Real.exp_pos _)]
        have hbd := htail (r -
            p.1.1) ⟨sub_pos.mpr hz.2, by linarith [hr.2, hz.1, t.property.2]⟩ p.1.2
        calc |lam| * |lineHeatPropagator α (r - p.1.1) ψ p.1.2| *
              |Z p.2 ⟨p.1.1, hz.1.le, hz.2.le.trans (hr.2.le.trans t.property.2)⟩ p.1.2|
            ≤ |lam| * (C_tail * Real.exp (-((a_Z / 2 + 1) * |p.1.2|))) *
                |Z p.2 ⟨p.1.1, hzT.1.le, hzT.2⟩ p.1.2| := by gcongr
          _ = _ := by ring
      · rw [dite_eq_right hz, sq, mul_zero]; split_ifs <;> positivity
    · rw [dite_eq_right hr, sq, mul_zero]; split_ifs <;> positivity
  let φ_map : ℝ → lineWalshPredictableSubspace μ ℱ T := fun r ↦
    ⟨(hH_pred r).memLp.toLp (Function.uncurry (H r)), (hH_pred r).choose_spec⟩
  have hφ_contOn : ContinuousOn φ_map (Ioo (0 : ℝ) t.val) := by
    intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    have hsq_lim : Tendsto (fun r : ℝ ↦ ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ))
        (𝓝[Ioo (0 : ℝ) t.val] r₀) (𝓝 0) := by
      suffices hlim : Tendsto (fun r : ℝ ↦ ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ))
          (𝓝[Ioo (0 : ℝ) t.val] r₀) (𝓝 (∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂(ν.prod μ))) by
        simpa only [integral_zero] using hlim
      refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ 4 * Dom p)
        (Eventually.of_forall fun r ↦
          (((hH_pred r).memLp.sub (hH_pred r₀).memLp).integrable_sq).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ .of_forall fun p ↦ ?_) (hDom_int.const_mul 4) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hH_le_Dom r p
        have h2 := hH_le_Dom r₀ p
        nlinarith [sq_nonneg (H r p.1 p.2 + H r₀ p.1 p.2)]
      · have hne : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(ν.prod μ), p.1.1 ≠ r₀ := by
          have hne_z : ∀ᵐ z : ℝ × ℝ ∂ν, z.1 ≠ r₀ := by
            dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
            exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae
              (compl_mem_ae_iff.mpr (measure_singleton r₀)))
          exact Measure.quasiMeasurePreserving_fst.ae hne_z
        filter_upwards [hne] with p hp
        have hpt_lim : Tendsto (fun r : ℝ ↦ H r p.1 p.2) (𝓝[Ioo (0 : ℝ) t.val] r₀)
            (𝓝 (H r₀ p.1 p.2)) := by
          by_cases h1 : 0 < p.1.1 ∧ p.1.1 < r₀
          · have hev : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) t.val] r₀,
                H r p.1 p.2 = lam * Pψ (clampT (r - p.1.1)) p.1.2 *
                  Z p.2 ⟨p.1.1, h1.1.le, h1.2.le.trans (hr₀.2.le.trans t.property.2)⟩ p.1.2 := by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Ioi_mem_nhds h1.2)] with r hr (hpr : p.1.1 < r)
              dsimp only [H, wholeLinePairedKernel]
              rw [dite_eq_left hr, dite_eq_left ⟨h1.1, hpr⟩]
              have hcl : clampT (r - p.1.1) = ⟨r - p.1.1,
                  ⟨(sub_pos.mpr hpr).le, by linarith [hr.2, h1.1, t.property.2]⟩⟩ := by
                ext; dsimp only [clampT]
                rw [min_eq_right (by linarith [hr.2, h1.1, t.property.2]),
                  max_eq_right (sub_pos.mpr hpr).le]
              rw [hcl, lineHeatPropagatorPath_of_pos hα hψg (sub_pos.mpr hpr) p.1.2]; rfl
            have hval : H r₀ p.1 p.2 = lam * Pψ (clampT (r₀ - p.1.1)) p.1.2 *
                Z p.2 ⟨p.1.1, h1.1.le, h1.2.le.trans (hr₀.2.le.trans t.property.2)⟩ p.1.2 := by
              dsimp only [H, wholeLinePairedKernel]
              rw [dite_eq_left hr₀, dite_eq_left h1]
              have hcl : clampT (r₀ - p.1.1) = ⟨r₀ - p.1.1,
                  ⟨(sub_pos.mpr h1.2).le, by linarith [hr₀.2, h1.1, t.property.2]⟩⟩ := by
                ext; dsimp only [clampT]
                rw [min_eq_right (by linarith [hr₀.2, h1.1, t.property.2]),
                  max_eq_right (sub_pos.mpr h1.2).le]
              rw [hcl, lineHeatPropagatorPath_of_pos hα hψg (sub_pos.mpr h1.2) p.1.2]; rfl
            rw [hval]
            have hc : Continuous (fun r : ℝ ↦ lam * Pψ (clampT (r - p.1.1)) p.1.2 *
                Z p.2 ⟨p.1.1, h1.1.le, h1.2.le.trans (hr₀.2.le.trans t.property.2)⟩ p.1.2) :=
              (continuous_const.mul (((continuous_eval_const p.1.2).comp Pψ.continuous).comp
                (hclamp_c.comp (continuous_id.sub continuous_const)))).mul continuous_const
            exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (hev.mono fun _ h ↦ h.symm)
          · have hzero_ev : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) t.val] r₀, H r p.1 p.2 = 0 := by
              by_cases hpos : 0 < p.1.1
              · have hgt : r₀ < p.1.1 :=
                  lt_of_le_of_ne (le_of_not_gt fun hlt ↦ h1 ⟨hpos, hlt⟩) hp.symm
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with r (hrlt : r < p.1.1)
                dsimp only [H, wholeLinePairedKernel]
                split_ifs with hr hz
                · exact absurd hz.2 (not_lt.mpr hrlt.le)
                · rfl
                · rfl
              · filter_upwards with r
                dsimp only [H, wholeLinePairedKernel]
                split_ifs with hr hz
                · exact absurd hz.1 hpos
                · rfl
                · rfl
            have hval0 : H r₀ p.1 p.2 = 0 := by
              dsimp only [H, wholeLinePairedKernel]; rw [dite_eq_left hr₀, dite_eq_right h1]
            rw [hval0]
            exact tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm)
        have hsub := (hpt_lim.sub (tendsto_const_nhds (x := H r₀ p.1 p.2))).pow 2
        simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using hsub
    intro ε hε
    obtain ⟨U, hUo, hrU, hU_bd⟩ := mem_nhdsWithin.mp ((tendsto_nhds.mp hsq_lim) (Iio (ε ^ 2))
      isOpen_Iio (mem_Iio.mpr (pow_pos hε 2)))
    rcases Metric.isOpen_iff.mp hUo r₀ hrU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hlt : ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ) < ε ^ 2 :=
      hU_bd ⟨hball hdist, hr⟩
    have hdist_sq : dist (φ_map r) (φ_map r₀) ^ 2 =
        ∫ p, (H r p.1 p.2 - H r₀ p.1 p.2) ^ 2 ∂(ν.prod μ) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(hH_pred r).memLp.toLp (Function.uncurry (H r)) -
          (hH_pred r₀).memLp.toLp (Function.uncurry (H r₀))‖ ^ 2 = _
      rw [← MemLp.toLp_sub, lp_norm_sq_eq_integral_sq]
      exact integral_congr_ae (((hH_pred r).memLp.sub (hH_pred r₀).memLp).coeFn_toLp.mono
        fun p hp ↦ by dsimp only; rw [hp]; rfl)
    nlinarith [dist_nonneg (x := φ_map r) (y := φ_map r₀), hdist_sq, hlt]
  have hφ_int : Integrable φ_map σ := by
    refine (integrable_const (√(∫ p, Dom p ∂(ν.prod μ)))).mono'
      (hφ_contOn.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    have hnsq : ‖φ_map r‖ ^ 2 ≤ ∫ p, Dom p ∂(ν.prod μ) := by
      change ‖(hH_pred r).memLp.toLp (Function.uncurry (H r))‖ ^ 2 ≤ _
      have heq : (fun p ↦ ((hH_pred r).memLp.toLp (Function.uncurry (H r)) p) ^ 2) =ᵐ[ν.prod μ]
          fun p ↦ H r p.1 p.2 ^ 2 :=
        (hH_pred r).memLp.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]; rfl
      rw [lp_norm_sq_eq_integral_sq, integral_congr_ae heq]
      exact integral_mono (hH_pred r).memLp.integrable_sq hDom_int (fun p ↦ hH_le_Dom r p)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnsq
  obtain ⟨hint_pred, hint_ae⟩ := walsh_fubini_ae hJ hH_pred hH_meas hG_meas hG_eq hφ_int
  have hkern_ae : Function.uncurry (fun z om ↦ ∫ r, H r z om ∂σ) =ᵐ[ν.prod μ]
      Function.uncurry H_int := by
    filter_upwards with p
    dsimp only [Function.uncurry, H, wholeLinePairedKernel, H_int, σ]
    by_cases hz : 0 < p.1.1 ∧ p.1.1 < t.val
    · rw [dite_eq_left hz, intervalIntegral.integral_of_le hz.2.le, integral_Ioc_eq_integral_Ioo]
      have hcongr : (∫ r in Ioo (0 : ℝ) t.val, if hr : r ∈ Ioo (0 : ℝ) t.val then
          if hz' : 0 < p.1.1 ∧ p.1.1 < r then
            lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
              Z p.2 ⟨p.1.1, hz'.1.le, hz'.2.le.trans (hr.2.le.trans t.property.2)⟩ p.1.2
          else 0 else 0) =
          ∫ r in Ioo p.1.1 t.val, lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
            Z p.2 ⟨p.1.1, hz.1.le, hz.2.le.trans t.property.2⟩ p.1.2 := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        congr 1 with r
        by_cases hr : r ∈ Ioo p.1.1 t.val
        · have hr0 : r ∈ Ioo (0 : ℝ) t.val := ⟨hz.1.trans hr.1, hr.2⟩
          rw [indicator_of_mem hr0, indicator_of_mem hr, dite_eq_left hr0,
            dite_eq_left ⟨hz.1, hr.1⟩]
        · rw [indicator_of_notMem hr]
          by_cases hr0 : r ∈ Ioo (0 : ℝ) t.val
          · rw [indicator_of_mem hr0, dite_eq_left hr0,
              dite_eq_right (fun h ↦ hr ⟨h.2, hr0.2⟩)]
          · rw [indicator_of_notMem hr0]
      rw [hcongr]
      have hfact : (fun r : ℝ ↦ lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
          Z p.2 ⟨p.1.1, hz.1.le, hz.2.le.trans t.property.2⟩ p.1.2) = fun r ↦
          (lam * Z p.2 ⟨p.1.1, hz.1.le, hz.2.le.trans t.property.2⟩ p.1.2) *
            lineHeatPropagator α (r - p.1.1) ψ p.1.2 := funext fun r ↦ by ring
      rw [hfact, MeasureTheory.integral_const_mul]; ring
    · rw [dite_eq_right hz]
      have h0 : ∀ r ∈ Ioo (0 : ℝ) t.val, (if hr : r ∈ Ioo (0 : ℝ) t.val then
          if hz' : 0 < p.1.1 ∧ p.1.1 < r then
            lam * lineHeatPropagator α (r - p.1.1) ψ p.1.2 *
              Z p.2 ⟨p.1.1, hz'.1.le, hz'.2.le.trans (hr.2.le.trans t.property.2)⟩ p.1.2
          else 0 else 0) = 0 := fun r hr ↦ by
        rw [dite_eq_left hr, dite_eq_right (fun h ↦ hz ⟨h.1, h.2.trans hr.2⟩)]
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
  have hpred_out : IsLinePredictableWalshIntegrand μ ℱ T H_int := hint_pred.congr_ae hkern_ae
  refine ⟨hpred_out, ?_⟩
  have hJ_congr := hJ.ae_eq_of_ae_eq hint_pred hpred_out hkern_ae
  filter_upwards [hint_ae, hJ_congr] with om h1 h2
  have hG_om : (∫ r, G r om ∂σ) =
      (∫ r in (0 : ℝ)..t.val,
        lineSpatialPairing (if hr : r ∈ Icc (0 : ℝ) T then Z om ⟨r, hr⟩ else 0) ψ) -
      ∫ r in (0 : ℝ)..t.val, lineSpatialPairing (lineHeatPropagator α r z₀) ψ := by
    dsimp only [G, σ]
    obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
    have hcontZ : Continuous (fun r : Icc (0 : ℝ) T ↦ lineSpatialPairing (Z om r) ψ) := by
      have hbound : ∃ B_om : ℝ, ∀ (r : Icc (0 : ℝ) T) (x : ℝ), |Z om r x * ψ x| ≤
          (Icc (-R) R).indicator (fun _ ↦ B_om) x := by
        have hcomp : IsCompact ((univ : Set (Icc (0 : ℝ) T)) ×ˢ Icc (-R) R) :=
          isCompact_univ.prod isCompact_Icc
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
          ((Z om).uncurry.continuous.mul (hψ.comp continuous_snd)).continuousOn
        refine ⟨max B 0, fun r x ↦ ?_⟩
        by_cases hx : x ∈ Icc (-R) R
        · rw [indicator_of_mem hx]
          exact (by simpa [Real.norm_eq_abs] using hB (r, x) ⟨mem_univ _, hx⟩ :
            |Z om r x * ψ x| ≤ B).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)),
            mul_zero, abs_zero]
      obtain ⟨B_om, hBom⟩ := hbound
      refine continuous_of_dominated
        (fun r ↦ (((Z om r).continuous.mul hψ).integrable_of_hasCompactSupport
          hsupp.mul_left).aestronglyMeasurable)
        (fun r ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hBom r x)
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (.of_forall fun x ↦ ((continuous_eval_const x).comp (Z om).continuous).mul continuous_const)
    have hcontP : Continuous (fun r : Icc (0 : ℝ) T ↦
        lineSpatialPairing (lineHeatPropagatorPath α T z₀ r) ψ) := by
      have hbound : ∃ B_p : ℝ, ∀ (r : Icc (0 : ℝ) T) (x : ℝ),
          |lineHeatPropagatorPath α T z₀ r x * ψ x| ≤ (Icc (-R) R).indicator (fun _ ↦ B_p) x := by
        have hcomp : IsCompact ((univ : Set (Icc (0 : ℝ) T)) ×ˢ Icc (-R) R) :=
          isCompact_univ.prod isCompact_Icc
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
          (((lineHeatPropagatorPath α T z₀).uncurry.continuous).mul
            (hψ.comp continuous_snd)).continuousOn
        refine ⟨max B 0, fun r x ↦ ?_⟩
        by_cases hx : x ∈ Icc (-R) R
        · rw [indicator_of_mem hx]
          exact (by simpa [Real.norm_eq_abs] using hB (r, x) ⟨mem_univ _, hx⟩ :
            |lineHeatPropagatorPath α T z₀ r x * ψ x| ≤ B).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)),
            mul_zero, abs_zero]
      obtain ⟨B_p, hBp⟩ := hbound
      refine continuous_of_dominated
        (fun r ↦ (((lineHeatPropagatorPath α T z₀ r).continuous.mul
          hψ).integrable_of_hasCompactSupport hsupp.mul_left).aestronglyMeasurable)
        (fun r ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hBp r x)
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (.of_forall fun x ↦ ((continuous_eval_const x).comp
          (lineHeatPropagatorPath α T z₀).continuous).mul continuous_const)
    have hiZ : IntegrableOn (fun r : ℝ ↦
        lineSpatialPairing (if hr : r ∈ Icc (0 : ℝ) T then Z om ⟨r, hr⟩ else 0) ψ)
        (Ioo (0 : ℝ) t.val) := by
      refine ((hcontZ.comp hclamp_c).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioo
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans t.property.2⟩
      rw [dite_eq_left hrT]
      have hcl : clampT r = ⟨r, hrT⟩ := by
        ext; dsimp only [clampT]; rw [min_eq_right hrT.2, max_eq_right hrT.1]
      dsimp only [Function.comp_apply]; rw [hcl]
    have hiP : IntegrableOn (fun r : ℝ ↦ lineSpatialPairing (lineHeatPropagator α r z₀) ψ)
        (Ioo (0 : ℝ) t.val) := by
      refine ((hcontP.comp hclamp_c).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioo
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans t.property.2⟩
      have hcl : clampT r = ⟨r, hrT⟩ := by
        ext; dsimp only [clampT]; rw [min_eq_right hrT.2, max_eq_right hrT.1]
      dsimp only [Function.comp_apply]; rw [hcl]
      congr 1; ext x; exact lineHeatPropagatorPath_of_pos hα hz₀ hr.1 x
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hiZ hiP]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans t.property.2⟩
    rw [dite_eq_left hr, dite_eq_left hrT]
  exact hG_om.symm.trans (h1.trans h2)

/-- Predictability of the spatial test-function Walsh integrand `wholeLineTestIntegrand`. -/
private lemma wholeLine_testIntegrand_pred {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T lam : ℝ} (hT : 0 < T) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_m : Measurable Z)
    (hZ_ad : ∀ (s : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y)
    (hZ_growth : HasExpGrowthBound μ T Z) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    IsLinePredictableWalshIntegrand μ ℱ T (wholeLineTestIntegrand T lam Z φ) := by
  rcases hZ_growth with ⟨C, hC, a, ha, hbd⟩
  obtain ⟨R, hR, hzero⟩ := exists_support_radius hsupp
  obtain ⟨M₀, hM₀⟩ := hφ.bounded_above_of_compact_support hsupp
  let M : ℝ := max M₀ 0
  have hM : ∀ x, |φ x| ≤ M := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left _ _)
  have hMnn : 0 ≤ M := le_max_right _ _
  let f : ℝ × ℝ → ℝ := fun z ↦ lam * φ z.2
  have hf_m : Measurable f := measurable_const.mul (hφ.measurable.comp measurable_snd)
  have hH_lp : MemLp (Function.uncurry (wholeLineTestIntegrand T lam Z φ)) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := by
    let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hm : Measurable (Function.uncurry (wholeLineTestIntegrand T lam Z φ)) := by
      have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (0 : ℝ) T} :=
        measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
      have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampT p.1.1) p.1.2) :=
        (measurable_eval_Icc_path hZ_m).comp
          ((((by fun_prop : Measurable clampT).comp
            (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have heq : Function.uncurry (wholeLineTestIntegrand T lam Z φ) = fun p ↦
          if p.1.1 ∈ Ioc (0 : ℝ) T then lam * φ p.1.2 * Z p.2 (clampT p.1.1) p.1.2 else 0 := by
        ext p; dsimp only [Function.uncurry, wholeLineTestIntegrand]
        by_cases hz : p.1.1 ∈ Ioc (0 : ℝ) T
        · rw [dite_eq_left hz, ite_eq_left hz]
          have hcl : clampT p.1.1 = ⟨p.1.1, hz.1.le, hz.2⟩ := by
            ext; dsimp only [clampT]; rw [min_eq_right hz.2, max_eq_right hz.1.le]
          rw [hcl]
        · rw [dite_eq_right hz, ite_eq_right hz]
      rw [heq]
      exact (((measurable_const.mul (hφ.measurable.comp (measurable_snd.comp measurable_fst))).mul
        hZm).ite hset measurable_const)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnn : ∀ p, ‖Function.uncurry (wholeLineTestIntegrand T lam Z φ) p ^ 2‖ₑ =
        ENNReal.ofReal (wholeLineTestIntegrand T lam Z φ p.1 p.2 ^ 2) := fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]; rfl
    simp_rw [hnn]
    change ∫⁻ p : (ℝ × ℝ) × Ω,
      ENNReal.ofReal (Function.uncurry (wholeLineTestIntegrand T lam Z φ) p ^ 2)
        ∂(posHalfLineSpaceTimeMeasure.prod μ) < ⊤
    rw [lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
    have hslice : ∀ z : ℝ × ℝ,
        ∫⁻ om, ENNReal.ofReal (wholeLineTestIntegrand T lam Z φ z om ^ 2) ∂μ ≤
        ((Ioc (0 : ℝ) T) ×ˢ Icc (-R) R).indicator
          (fun _ ↦ ENNReal.ofReal (lam ^ 2 * M ^ 2 * C * Real.exp (a * R))) z := fun z ↦ by
      by_cases hz : z ∈ Ioc (0 : ℝ) T ×ˢ Icc (-R) R
      · rw [indicator_of_mem hz]
        have hsq_eq : (fun om ↦ wholeLineTestIntegrand T lam Z φ z om ^ 2) = fun om ↦
            (lam ^ 2 * φ z.2 ^ 2) * (Z om ⟨z.1, hz.1.1.le, hz.1.2⟩ z.2) ^ 2 := by
          ext om; dsimp only [wholeLineTestIntegrand]; rw [dite_eq_left hz.1]; ring
        have hint : Integrable (fun om ↦ wholeLineTestIntegrand T lam Z φ z om ^ 2) μ := by
          rw [hsq_eq]; exact (hbd ⟨z.1, hz.1.1.le, hz.1.2⟩ z.2).1.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hsq_eq, integral_const_mul]
        have hφ2 : φ z.2 ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (φ z.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM z.2) 2
        have hxR : |z.2| ≤ R := abs_le.mpr hz.2
        calc lam ^ 2 * φ z.2 ^ 2 * ∫ om, (Z om ⟨z.1, hz.1.1.le, hz.1.2⟩ z.2) ^ 2 ∂μ
            ≤ lam ^ 2 * M ^ 2 * (C * Real.exp (a * |z.2|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _))
                (hbd ⟨z.1, hz.1.1.le, hz.1.2⟩ z.2).2 (integral_nonneg fun _ ↦ sq_nonneg _)
                (by positivity)
          _ ≤ lam ^ 2 * M ^ 2 * C * Real.exp (a * R) := by rw [← mul_assoc]; gcongr
      · rw [indicator_of_notMem hz]
        have h0 : ∀ om, wholeLineTestIntegrand T lam Z φ z om = 0 := fun om ↦ by
          dsimp only [wholeLineTestIntegrand]
          by_cases h1 : z.1 ∈ Ioc (0 : ℝ) T
          · have h2 : z.2 ∉ Icc (-R) R := fun h ↦ hz ⟨h1, h⟩
            rw [dite_eq_left h1, hzero z.2 (lt_of_not_ge fun h ↦ h2 (abs_le.mp h)),
              mul_zero, zero_mul]
          · exact dite_eq_right h1
        simp [h0]
    calc ∫⁻ z, ∫⁻ om, ENNReal.ofReal (wholeLineTestIntegrand T lam Z φ z om ^ 2) ∂μ
          ∂posHalfLineSpaceTimeMeasure
        ≤ ∫⁻ z, ((Ioc (0 : ℝ) T) ×ˢ Icc (-R) R).indicator
            (fun _ ↦ ENNReal.ofReal (lam ^ 2 * M ^ 2 * C * Real.exp (a * R))) z
            ∂posHalfLineSpaceTimeMeasure := lintegral_mono hslice
      _ = ENNReal.ofReal (lam ^ 2 * M ^ 2 * C * Real.exp (a * R)) *
            posHalfLineSpaceTimeMeasure (Ioc (0 : ℝ) T ×ˢ Icc (-R) R) := by
          rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Icc), setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
            Measure.restrict_apply measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
  exact isLinePredictableWalshIntegrand_of_continuous_Icc_adapted hZ_ad hf_m hH_lp

omit mΩ in
/-- Quadratic bracket identity for `wholeLineTestIntegrand`. -/
private lemma wholeLine_quad_bracket_eq {T lam : ℝ} (hT : 0 < T)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (om : Ω) :
    (∫ z, (if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) ^ 2
        ∂posHalfLineSpaceTimeMeasure) =
      lam ^ 2 * ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2) := by
  obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
  let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hcomp : IsCompact ((univ : Set (Icc (0 : ℝ) T)) ×ˢ Icc (-R) R) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (((continuous_const (y := lam)).mul (hφ.comp continuous_snd)).mul
      (Z om).uncurry.continuous).continuousOn
  have hF_meas : Measurable (fun z : ℝ × ℝ ↦
      (if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) ^ 2) := by
    have hset : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioc (0 : ℝ) t} :=
      measurableSet_Ioc.preimage measurable_fst
    have hbody : Measurable (fun z : ℝ × ℝ ↦ (lam * φ z.2 * Z om (clampT z.1) z.2) ^ 2) :=
      (((measurable_const.mul (hφ.measurable.comp measurable_snd)).mul
        ((Z om).uncurry.continuous.measurable.comp
          (((by fun_prop : Measurable clampT).comp measurable_fst).prodMk
            measurable_snd))).pow_const 2)
    have heq : (fun z : ℝ × ℝ ↦
        (if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) ^ 2) = fun z ↦
        if z.1 ∈ Ioc (0 : ℝ) t then (lam * φ z.2 * Z om (clampT z.1) z.2) ^ 2 else 0 := by
      ext z; dsimp only [wholeLineTestIntegrand]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) t
      · have hzT : z.1 ∈ Ioc (0 : ℝ) T := ⟨hz.1, hz.2.trans ht.2⟩
        rw [ite_eq_left hz.2, dite_eq_left hzT, ite_eq_left hz]
        have hcl : clampT z.1 = ⟨z.1, hzT.1.le, hzT.2⟩ := by
          ext; dsimp only [clampT]; rw [min_eq_right hzT.2, max_eq_right hzT.1.le]
        rw [hcl]
      · rw [ite_eq_right hz]
        by_cases hle : z.1 ≤ t
        · rw [ite_eq_left hle, dite_eq_right (fun h ↦ hz ⟨h.1, hle⟩), sq, mul_zero]
        · rw [ite_eq_right hle, sq, mul_zero]
    rw [heq]; exact hbody.ite hset measurable_const
  have hF_int : Integrable (fun z : ℝ × ℝ ↦
      (if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) ^ 2)
      posHalfLineSpaceTimeMeasure := by
    have hbox_int : Integrable
        ((Ioc (0 : ℝ) t ×ˢ Icc (-R) R).indicator (fun _ : ℝ × ℝ ↦ max B 0 ^ 2))
        posHalfLineSpaceTimeMeasure := by
      refine (integrableOn_const (hs := ?_)).integrable_indicator
        (measurableSet_Ioc.prod measurableSet_Icc)
      rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top).ne
    refine hbox_int.mono' hF_meas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ Ioc (0 : ℝ) t ×ˢ Icc (-R) R
    · rw [indicator_of_mem hz]
      have hzT : z.1 ∈ Ioc (0 : ℝ) T := ⟨hz.1.1, hz.1.2.trans ht.2⟩
      dsimp only [wholeLineTestIntegrand]
      rw [ite_eq_left hz.1.2, dite_eq_left hzT, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hpt : |lam * φ z.2 * Z om ⟨z.1, hzT.1.le, hzT.2⟩ z.2| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (⟨z.1, hzT.1.le, hzT.2⟩, z.2) ⟨mem_univ _, hz.2⟩
      exact hpt.trans (le_max_left _ _)
    · rw [indicator_of_notMem hz]
      have h0 : (if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) = 0 := by
        dsimp only [wholeLineTestIntegrand]
        by_cases h1 : z.1 ∈ Ioc (0 : ℝ) t
        · have hzT : z.1 ∈ Ioc (0 : ℝ) T := ⟨h1.1, h1.2.trans ht.2⟩
          have h2 : z.2 ∉ Icc (-R) R := fun h ↦ hz ⟨h1, h⟩
          rw [ite_eq_left h1.2, dite_eq_left hzT,
            hzero z.2 (lt_of_not_ge fun h ↦ h2 (abs_le.mp h)), mul_zero, zero_mul]
        · by_cases hle : z.1 ≤ t
          · rw [ite_eq_left hle, dite_eq_right (fun h ↦ h1 ⟨h.1, hle⟩)]
          · exact ite_eq_right hle
      rw [h0, sq, mul_zero]
  rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hF_int,
    intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_const_mul]
  have houter : ∀ s ∈ Ioi (0 : ℝ),
      (∫ x : ℝ, (if s ≤ t then wholeLineTestIntegrand T lam Z φ (s, x) om else 0) ^ 2) =
      (Ioc (0 : ℝ) t).indicator (fun s ↦ lam ^ 2 *
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2)) s := fun s hs ↦ by
    by_cases hst : s ≤ t
    · have hsIoc : s ∈ Ioc (0 : ℝ) t := ⟨hs, hst⟩
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.le, hst.trans ht.2⟩
      rw [indicator_of_mem hsIoc, dite_eq_left hsIcc, lineSpatialPairing_def,
        ← MeasureTheory.integral_const_mul]
      congr 1 with x
      dsimp only [wholeLineTestIntegrand]
      rw [ite_eq_left hst, dite_eq_left ⟨hs, hst.trans ht.2⟩]; ring
    · have hnot : s ∉ Ioc (0 : ℝ) t := fun h ↦ hst h.2
      rw [indicator_of_notMem hnot]
      simp [hst]
  rw [setIntegral_congr_fun measurableSet_Ioi houter, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- **Mild-to-Martingale Equivalence (Whole-Line SHE)**: every whole-line mild Itô–Walsh SHE
solution with sub-exponential continuous initial datum $z_0$ satisfies the Bertini–Giacomin
martingale problem on $[0, T]$. -/
theorem IsWholeLineMildSheSolution.toMartingaleSolution {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨this, hZ.measurable, hZ.adapted, hZ.growth,
    fun h0 ↦ .of_forall fun om ↦ by ext x; exact hZ.init h0 om x, fun φ hφ hsupp ↦ ?_⟩
  have hddφ_c : Continuous (deriv (deriv φ)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2).continuous
  have hddφ_s : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hH_pred : IsLinePredictableWalshIntegrand μ ℱ T (wholeLineTestIntegrand T lam Z φ) :=
    wholeLine_testIntegrand_pred hT hZ.measurable hZ.adapted hZ.growth hφ.continuous hsupp
  -- Key identity: sheLinearMartingale α Z φ t =ᵐ[μ] J (1_{≤ t} H_φ) for every t ∈ [0, T]
  have hM_ae : ∀ t ∈ Icc (0 : ℝ) T, sheLinearMartingale α Z φ t =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hzero_M : sheLinearMartingale α Z φ 0 = 0 := by
        ext om; rw [sheLinearMartingale_of_mem _ _ _ ht]; simp
      have hzero_H : (fun z om ↦ if z.1 ≤ (0 : ℝ) then
          wholeLineTestIntegrand T lam Z φ z om else 0) = 0 := by
        ext z om; dsimp only [wholeLineTestIntegrand]
        split_ifs with h1 h2
        · linarith [h2.1]
        · rfl
        · rfl
      rw [hzero_M, hzero_H]; exact hJ.map_zero_ae_eq.symm
    · obtain ⟨hp1, heq1⟩ := wholeLine_spatial_pairing_ae hα hJ hz₀ hZ (r := ⟨t, ht⟩) ht_pos
        hφ.continuous hsupp
      obtain ⟨hp2, heq2⟩ := wholeLine_time_pairing_ae hα hT hJ hz₀ hZ (t := ⟨t, ht⟩) ht_pos
        hddφ_c hddφ_s
      let K_sub : ℝ × ℝ → Ω → ℝ := fun z om ↦
        wholeLinePairedKernel α lam Z ⟨t, ht⟩ φ z om -
          (α / 2) * (if hz : 0 < z.1 ∧ z.1 < t then
            lam * (∫ r in z.1..t, lineHeatPropagator α (r - z.1) (deriv (deriv φ)) z.2) *
              Z om ⟨z.1, hz.1.le, hz.2.le.trans ht.2⟩ z.2
          else 0)
      have hp_sub : IsLinePredictableWalshIntegrand μ ℱ T K_sub := hp1.sub (hp2.smul (α / 2))
      have hp_rhs : IsLinePredictableWalshIntegrand μ ℱ T
          (fun z om ↦ if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om else 0) :=
        isLinePredictableWalshIntegrand_restrict_Iic t hH_pred
      have hK_ae : Function.uncurry K_sub =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
          Function.uncurry (fun z om ↦ if z.1 ≤ t then wholeLineTestIntegrand T lam Z φ z om
            else 0) := by
        have hne : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ t := by
          rw [posHalfLineSpaceTimeMeasure_def]
          exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae
            (compl_mem_ae_iff.mpr (measure_singleton t)))
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with p hp
        dsimp only [Function.uncurry, K_sub, wholeLinePairedKernel, wholeLineTestIntegrand]
        by_cases hlt : 0 < p.1.1 ∧ p.1.1 < t
        · have hzT : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨hlt.1, hlt.2.le.trans ht.2⟩
          rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_left hlt.2.le, dite_eq_left hzT]
          have hsh : (∫ r in p.1.1..t, lineHeatPropagator α (r - p.1.1) (deriv (deriv φ)) p.1.2) =
              ∫ u in (0 : ℝ)..(t - p.1.1), lineHeatPropagator α u (deriv (deriv φ)) p.1.2 := by
            simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
              (a := p.1.1) (b := t)
              (fun u ↦ lineHeatPropagator α u (deriv (deriv φ)) p.1.2) p.1.1
          rw [hsh]
          have hduh := lineHeatPropagator_sub_integral_eq hα (sub_pos.mpr hlt.2) hφ hsupp p.1.2
          linear_combination lam * Z p.2 ⟨p.1.1, hzT.1.le, hzT.2⟩ p.1.2 * hduh
        · rw [dite_eq_right hlt, dite_eq_right hlt, mul_zero, sub_zero]
          by_cases hle : p.1.1 ≤ t
          · rw [ite_eq_left hle, dite_eq_right (fun h ↦ hlt ⟨h.1, lt_of_le_of_ne hle hp⟩)]
          · rw [ite_eq_right hle]
      have hdet := det_duhamel_wholeLine_eq_zero hα hT ⟨ht_pos, ht.2⟩ hz₀ hφ hsupp
      filter_upwards [heq1, heq2, hJ.map_smul (α / 2) _ hp2, hJ.map_sub hp1 (hp2.smul (α / 2)),
        hJ.ae_eq_of_ae_eq hp_sub hp_rhs hK_ae] with om h1 h2 hsm hsub hcg
      rw [sheLinearMartingale_of_mem _ _ _ ht]
      have hZ0 : lineSpatialPairing (Z om ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩) φ =
          lineSpatialPairing z₀ φ := by
        congr 1; ext x; exact hZ.init ⟨le_rfl, ht.1.trans ht.2⟩ om x
      rw [hZ0]
      have hstep1 : lineSpatialPairing (Z om ⟨t, ht⟩) φ - lineSpatialPairing z₀ φ -
            (α / 2) * ∫ s in (0 : ℝ)..t,
              lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
                (deriv (deriv φ)) =
          (lineSpatialPairing (Z om ⟨t, ht⟩) φ - lineSpatialPairing (lineHeatPropagator α t z₀) φ) -
            (α / 2) * ((∫ s in (0 : ℝ)..t,
              lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
                (deriv (deriv φ))) -
              ∫ s in (0 : ℝ)..t,
                lineSpatialPairing (lineHeatPropagator α s z₀) (deriv (deriv φ))) := by
        linarith
      rw [hstep1, h1, h2]
      have h3 : J (wholeLinePairedKernel α lam Z ⟨t, ht⟩ φ) om -
            (α / 2) * J (fun z om ↦ if hz : 0 < z.1 ∧ z.1 < t then
              lam * (∫ r in z.1..t, lineHeatPropagator α (r - z.1) (deriv (deriv φ)) z.2) *
                Z om ⟨z.1, hz.1.le, hz.2.le.trans ht.2⟩ z.2 else 0) om = J K_sub om := by
        change _ = J (wholeLinePairedKernel α lam Z ⟨t, ht⟩ φ -
          (α / 2) • fun z om ↦ if hz : 0 < z.1 ∧ z.1 < t then
            lam * (∫ r in z.1..t, lineHeatPropagator α (r - z.1) (deriv (deriv φ)) z.2) *
              Z om ⟨z.1, hz.1.le, hz.2.le.trans ht.2⟩ z.2 else 0) om
        rw [hsub]; dsimp only [Pi.sub_apply]; rw [hsm]; dsimp only [Pi.smul_apply, smul_eq_mul]
      exact h3.trans hcg
  refine ⟨fun t ht ↦
      ((hJ.isometry _ (isLinePredictableWalshIntegrand_restrict_Iic t hH_pred)).1).ae_eq
      (hM_ae t ht).symm,
    (hJ.isAeMartingaleOn hH_pred).congr_ae (fun t ht ↦ (hM_ae t ht).symm),
    (hJ.quad_isAeMartingaleOn hH_pred).congr_ae (fun t ht ↦ ?_)⟩
  filter_upwards [hM_ae t ht] with om hom
  rw [sheQuadMartingale_of_mem _ _ _ _ ht, hom,
    wholeLine_quad_bracket_eq hT Z hφ.continuous hsupp ht om]

end WholeLineMildToMartingale


end ProbabilityTheory
