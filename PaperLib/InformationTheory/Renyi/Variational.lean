module

public import PaperLib.InformationTheory.Renyi.Divergence

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Variational Characterizations and Conditional Rényi Divergence

This module establishes the Donsker–Varadhan-type variational lower-bound characterization of
Rényi divergence $D_\alpha(P \Vert Q)$ across subcritical ($\alpha \in (0, 1)$) and supercritical
($\alpha > 1$) regimes, and defines conditional Rényi divergence
$D_\alpha(\kappa \Vert \eta \mid \mu)$ for probability kernels together with measurability of
kernel Hellinger integrals and Rényi divergences, real-valued integral representations, and the
composition-product Kullback–Leibler chain-rule bridge at $\alpha = 1$.

## Main declarations

* `InformationTheory.hellingerIntegral_le_lintegral_exp_mul`,
  `InformationTheory.lintegral_exp_le_hellingerIntegral_mul`,
  `InformationTheory.sub_log_integral_exp_le_toReal_renyiDiv`,
  `InformationTheory.renyiDiv_ge_sub_log_integral_exp`: Hölder exponential bounds and the
  variational lower bound for $D_\alpha(P \Vert Q)$ across $\alpha \in (0, 1) \cup (1, \infty)$.
* `InformationTheory.condRenyiDiv`, `InformationTheory.condRenyiDiv_def`,
  `InformationTheory.condRenyiDiv_self`, `InformationTheory.condRenyiDiv_one`,
  `InformationTheory.condRenyiDiv_one_eq_klDiv_compProd`,
  `InformationTheory.measurable_hellingerIntegral`, `InformationTheory.measurable_renyiDiv`,
  `InformationTheory.toReal_condRenyiDiv`: conditional Rényi divergence for kernels, measurability
  of kernel Hellinger integrals and Rényi divergences, and composition-product bridge at
  $\alpha = 1$.

## References

* Ananya Omanwar, Fady Alajaji, Tamás Linder, *Bounds on the Excess Minimum Risk via Generalized
  Information Divergence Measures*, arXiv:2505.24117 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Variational formula for Rényi divergence -/

section VariationalFormula

/-- **Subcritical Hölder exponential upper bound ($0 < \alpha < 1$)**: for probability measures
$P, Q$ and measurable $g : \Omega \to \mathbb{R}$,
$H_\alpha(P \Vert Q) \le \bigl(\int e^{(\alpha - 1)g}\,dP\bigr)^\alpha
  \bigl(\int e^{\alpha g}\,dQ\bigr)^{1 - \alpha}$. -/
theorem hellingerIntegral_le_lintegral_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {g : Ω → ℝ} (hg : Measurable g) :
    hellingerIntegral α P Q ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g x)) ∂P) ^ α *
        (∫⁻ x, ENNReal.ofReal (Real.exp (α * g x)) ∂Q) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hP_ac : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  let u : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((α - 1) * g x))
  let v : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (α * g x))
  have hu_meas : Measurable u := (hg.const_mul (α - 1)).exp.ennreal_ofReal
  have hv_meas : Measurable v := (hg.const_mul α).exp.ennreal_ofReal
  have hpt : ∀ x : Ω, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) =
      (u x * P.rnDeriv (P + Q) x) ^ α * (v x * Q.rnDeriv (P + Q) x) ^ (1 - α) := fun x ↦ by
    have huv1 : u x ^ α * v x ^ (1 - α) = 1 := by
      dsimp [u, v]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).le,
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      have hexp0 : (α - 1) * g x * α + α * g x * (1 - α) = 0 := by ring
      rw [hexp0, Real.exp_zero, ENNReal.ofReal_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.mul_rpow_of_nonneg _ _ h1α.le,
      show (u x ^ α * P.rnDeriv (P + Q) x ^ α) *
          (v x ^ (1 - α) * Q.rnDeriv (P + Q) x ^ (1 - α)) =
        (u x ^ α * v x ^ (1 - α)) *
          (P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α)) by ring,
      huv1, one_mul]
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hQ_ac hα₀ hα₁, lintegral_congr hpt]
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := P + Q)
    (hu_meas.mul (Measure.measurable_rnDeriv P (P + Q))).aemeasurable
    (hv_meas.mul (Measure.measurable_rnDeriv Q (P + Q))).aemeasurable
    hα₀.le h1α.le (add_sub_cancel α 1)
  simp_rw [Pi.mul_apply] at hholder
  have hI_P : ∫⁻ x, u x * P.rnDeriv (P + Q) x ∂(P + Q) = ∫⁻ x, u x ∂P := by
    simp_rw [mul_comm (u _)]; exact lintegral_rnDeriv_mul hP_ac hu_meas.aemeasurable
  have hI_Q : ∫⁻ x, v x * Q.rnDeriv (P + Q) x ∂(P + Q) = ∫⁻ x, v x ∂Q := by
    simp_rw [mul_comm (v _)]; exact lintegral_rnDeriv_mul hQ_ac hv_meas.aemeasurable
  rwa [hI_P, hI_Q] at hholder

/-- **Supercritical Hölder exponential lower bound ($\alpha > 1$)**: for probability measures
$P, Q$ and measurable $g : \Omega \to \mathbb{R}$,
$\int e^{(\alpha - 1)g}\,dP \le H_\alpha(P \Vert Q)^{1/\alpha}
  \bigl(\int e^{\alpha g}\,dQ\bigr)^{1 - 1/\alpha}$. -/
theorem lintegral_exp_le_hellingerIntegral_mul {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 1 < α) {g : Ω → ℝ} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g x)) ∂P ≤
      hellingerIntegral α P Q ^ α⁻¹ *
        (∫⁻ x, ENNReal.ofReal (Real.exp (α * g x)) ∂Q) ^ (1 - α⁻¹) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hinv_pos : 0 < α⁻¹ := inv_pos.2 hα₀
  have h1inv_pos : 0 < 1 - α⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hα)
  let u : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((α - 1) * g x))
  let v : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (α * g x))
  have hv_meas : Measurable v := (hg.const_mul α).exp.ennreal_ofReal
  by_cases hPQ : P ≪ Q
  · rw [hellingerIntegral_of_one_lt_of_ac hα hPQ]
    have hI_P : ∫⁻ x, u x ∂P = ∫⁻ x, (P.rnDeriv Q x ^ α) ^ α⁻¹ * v x ^ (1 - α⁻¹) ∂Q := by
      rw [← lintegral_rnDeriv_mul hPQ (hg.const_mul (α - 1)).exp.ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have h1 : (P.rnDeriv Q x ^ α) ^ α⁻¹ = P.rnDeriv Q x := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]
      have h2 : v x ^ (1 - α⁻¹) = u x := by
        dsimp [u, v]
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; field_simp [hα₀.ne']
      rw [h1, h2]
    rw [hI_P]
    exact ENNReal.lintegral_mul_norm_pow_le
      ((Measure.measurable_rnDeriv P Q).pow_const α).aemeasurable hv_meas.aemeasurable
      hinv_pos.le h1inv_pos.le (add_sub_cancel α⁻¹ 1)
  · rw [hellingerIntegral_of_one_lt_of_not_ac hα hPQ, ENNReal.top_rpow_of_pos hinv_pos]
    have hQ_ne : (∫⁻ x, v x ∂Q) ^ (1 - α⁻¹) ≠ 0 := by
      intro h0
      rcases (ENNReal.rpow_eq_zero_iff).1 h0 with ⟨hIQ0, _⟩ | ⟨_, hneg⟩
      · rw [lintegral_eq_zero_iff hv_meas] at hIQ0
        obtain ⟨x, hx⟩ := hIQ0.exists
        exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx
      · exact not_lt.2 h1inv_pos.le hneg
    rw [ENNReal.top_mul hQ_ne]
    exact le_top

/-- **Variational lower bound for Rényi divergence (`.toReal` form)**: for probability measures
$P, Q$ with $D_\alpha(P \Vert Q) < \infty$, $\alpha \in (0, 1) \cup (1, \infty)$, and measurable
$g : \Omega \to \mathbb{R}$ with $e^{(\alpha - 1)g} \in L^1(P)$ and $e^{\alpha g} \in L^1(Q)$,
$\frac{\alpha}{\alpha - 1}\log \int e^{(\alpha - 1)g}\,dP - \log \int e^{\alpha g}\,dQ \le
  D_\alpha(P \Vert Q)$. -/
theorem sub_log_integral_exp_le_toReal_renyiDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) {g : Ω → ℝ} (hg : Measurable g)
    (hP : Integrable (fun x ↦ Real.exp ((α - 1) * g x)) P)
    (hQ : Integrable (fun x ↦ Real.exp (α * g x)) Q)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤) :
    α / (α - 1) * Real.log (∫ x, Real.exp ((α - 1) * g x) ∂P) -
        Real.log (∫ x, Real.exp (α * g x) ∂Q) ≤
      (renyiDiv (ENNReal.ofReal α) P Q).toReal := by
  set IP : ℝ := ∫ x, Real.exp ((α - 1) * g x) ∂P
  set IQ : ℝ := ∫ x, Real.exp (α * g x) ∂Q
  have hIP_pos : 0 < IP := integral_exp_pos hP
  have hIQ_pos : 0 < IQ := integral_exp_pos hQ
  have hlP : ∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * g x)) ∂P = ENNReal.ofReal IP :=
    (ofReal_integral_eq_lintegral_ofReal hP (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have hlQ : ∫⁻ x, ENNReal.ofReal (Real.exp (α * g x)) ∂Q = ENNReal.ofReal IQ :=
    (ofReal_integral_eq_lintegral_ofReal hQ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  let αe : ℝ≥0∞ := ENNReal.ofReal α
  have hαe0 : αe ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have hαe1 : αe ≠ 1 := fun h ↦ hα₁ (by simpa [αe, hα₀.le] using congrArg ENNReal.toReal h)
  set D : ℝ := (renyiDiv αe P Q).toReal
  have hD_coe : ((D : ℝ) : EReal) = (renyiDiv αe P Q : EReal) := by
    have hD_ofReal : ENNReal.ofReal D = renyiDiv αe P Q := ENNReal.ofReal_toReal hfin
    rw [← hD_ofReal, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hhell : hellingerIntegral α P Q = ENNReal.ofReal (Real.exp ((α - 1) * D)) := by
    have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hαe0 hαe1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα₀.le, ← hD_coe, ← EReal.coe_mul, EReal.exp_coe] at hexp
    exact hexp.symm
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · have hle := hellingerIntegral_le_lintegral_exp_mul P Q hα₀ hlt hg
    rw [hhell, hlP, hlQ, ENNReal.ofReal_rpow_of_pos hIP_pos, ENNReal.ofReal_rpow_of_pos hIQ_pos,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hIP_pos _).le,
      ENNReal.ofReal_le_ofReal_iff
        (mul_pos (Real.rpow_pos_of_pos hIP_pos _) (Real.rpow_pos_of_pos hIQ_pos _)).le] at hle
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp, Real.log_mul (Real.rpow_pos_of_pos hIP_pos _).ne'
      (Real.rpow_pos_of_pos hIQ_pos _).ne', Real.log_rpow hIP_pos, Real.log_rpow hIQ_pos] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (inv_lt_zero.2 (sub_lt_zero.2 hlt)).le
    have hsub0 : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
    have hsimp : (α - 1)⁻¹ * (α * Real.log IP + (1 - α) * Real.log IQ) =
        α / (α - 1) * Real.log IP - Real.log IQ := by field_simp [hsub0]; ring
    rwa [← mul_assoc, inv_mul_cancel₀ hsub0, one_mul, hsimp] at hmul
  · have hle := lintegral_exp_le_hellingerIntegral_mul P Q hgt hg
    rw [hhell, hlP, hlQ, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos hIQ_pos,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).le,
      ENNReal.ofReal_le_ofReal_iff
        (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)
          (Real.rpow_pos_of_pos hIQ_pos _)).le] at hle
    have hlog := Real.log_le_log hIP_pos hle
    rw [Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
      (Real.rpow_pos_of_pos hIQ_pos _).ne', Real.log_rpow (Real.exp_pos _), Real.log_exp,
      Real.log_rpow hIQ_pos] at hlog
    have hsub_pos : 0 < α - 1 := sub_pos.2 hgt
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hα₀.le hsub_pos.le)
    have hsimp : α / (α - 1) * (α⁻¹ * ((α - 1) * D) + (1 - α⁻¹) * Real.log IQ) =
        D + Real.log IQ := by field_simp [hα₀.ne', hsub_pos.ne']
    rw [hsimp] at hmul
    linarith

/-- **Variational lower bound for Rényi divergence**: for probability measures $P, Q$,
$\alpha \in (0, 1) \cup (1, \infty)$, and measurable $g : \Omega \to \mathbb{R}$ with
$e^{(\alpha - 1)g} \in L^1(P)$ and $e^{\alpha g} \in L^1(Q)$,
$\mathrm{ofReal}\bigl(\frac{\alpha}{\alpha - 1}\log \int e^{(\alpha - 1)g}\,dP -
  \log \int e^{\alpha g}\,dQ\bigr) \le D_\alpha(P \Vert Q)$. -/
theorem renyiDiv_ge_sub_log_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) {g : Ω → ℝ} (hg : Measurable g)
    (hP : Integrable (fun x ↦ Real.exp ((α - 1) * g x)) P)
    (hQ : Integrable (fun x ↦ Real.exp (α * g x)) Q) :
    ENNReal.ofReal (α / (α - 1) * Real.log (∫ x, Real.exp ((α - 1) * g x) ∂P) -
        Real.log (∫ x, Real.exp (α * g x) ∂Q)) ≤
      renyiDiv (ENNReal.ofReal α) P Q := by
  by_cases hfin : renyiDiv (ENNReal.ofReal α) P Q = ⊤
  · rw [hfin]; exact le_top
  · exact (ENNReal.ofReal_le_iff_le_toReal hfin).2
      (sub_log_integral_exp_le_toReal_renyiDiv P Q hα₀ hα₁ hg hP hQ hfin)

end VariationalFormula

/-! ### Conditional Rényi divergence and measurability -/

section ConditionalRenyi

/-- **Conditional Rényi divergence** $D_\alpha(\kappa \Vert \eta \mid \mu) =
\int D_\alpha(\kappa(x) \Vert \eta(x)) \, d\mu(x)$ for probability kernels $\kappa, \eta$ and
base measure $\mu$. -/
noncomputable def condRenyiDiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ≥0∞) (κ η : ProbabilityTheory.Kernel X Y) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, renyiDiv α (κ x) (η x) ∂μ

/-- Definitional unfolding of `condRenyiDiv`. -/
theorem condRenyiDiv_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ≥0∞) (κ η : ProbabilityTheory.Kernel X Y) (μ : Measure X) :
    condRenyiDiv α κ η μ = ∫⁻ x, renyiDiv α (κ x) (η x) ∂μ := (rfl)

/-- For any measure $\mu$ and Markov kernel $\kappa$, the self conditional Rényi divergence
$D_\alpha(\kappa \Vert \kappa \mid \mu)$ vanishes. -/
@[simp, grind =]
theorem condRenyiDiv_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X Y) (μ : Measure X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    condRenyiDiv α κ κ μ = 0 := by
  simp [condRenyiDiv_def]

/-- At order $\alpha = 1$, conditional Rényi divergence reduces to the $\mu$-average of
`klDiv (κ x) (η x)`. -/
@[simp, grind =]
theorem condRenyiDiv_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ η : ProbabilityTheory.Kernel X Y) (μ : Measure X) :
    condRenyiDiv 1 κ η μ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  simp [condRenyiDiv_def]

/-- At order $\alpha = 1$, for finite kernels into a countably generated space (or from a
countable source) and a finite base measure $\mu$,
$D_1(\kappa \Vert \eta \mid \mu) = D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \otimes \eta)$.
-/
theorem condRenyiDiv_one_eq_klDiv_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (κ η : ProbabilityTheory.Kernel X Y) (μ : Measure X) [IsFiniteMeasure μ]
    [ProbabilityTheory.IsFiniteKernel κ] [ProbabilityTheory.IsFiniteKernel η] :
    condRenyiDiv 1 κ η μ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  rw [condRenyiDiv_one, TauCeti.klDiv_compProd_right]

private lemma measurable_kernel_measure_lt {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsSFiniteKernel η]
    {f : X → Y → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) (c : ℝ≥0∞) :
    Measurable fun x ↦ η x {y | c < f x y} := by
  let S : Set (X × Y) := {p : X × Y | c < f p.1 p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have heq : (fun x ↦ η x {y | c < f x y}) =
      fun x ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂(η x) := by
    ext x
    rw [show {y | c < f x y} = Prod.mk x ⁻¹' S from rfl,
      ← lintegral_indicator_one (measurable_prodMk_left hS)]
    rfl
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right (measurable_const.indicator hS)

private lemma measurable_kernel_essSup {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsSFiniteKernel η]
    {f : X → Y → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun x ↦ essSup (f x) (η x) := by
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet {x | essSup (f x) (η x) ≤ c}
  have hset : {x | essSup (f x) (η x) ≤ c} = {x | η x {y | c < f x y} = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hle ↦ ?_, fun h0 ↦ essSup_le_of_ae_le c ?_⟩
    · have h0 := ae_iff.1 ((ENNReal.ae_le_essSup (f x)).mono fun y hy ↦ hy.trans hle)
      simpa only [not_le] using h0
    · change ∀ᵐ y ∂(η x), f x y ≤ c
      rw [ae_iff]; simpa only [not_le] using h0
  rw [hset]
  exact measurableSet_eq_fun (measurable_kernel_measure_lt η hf c) measurable_const

/-- **Measurability of kernel Hellinger integrals**: for finite kernels $\kappa, \eta$ with
countable source or countably generated target and any real order $\alpha \in \mathbb{R}$,
$x \mapsto H_\alpha(\kappa(x) \Vert \eta(x))$ is measurable. -/
@[fun_prop]
theorem measurable_hellingerIntegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (κ η : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsFiniteKernel κ] [ProbabilityTheory.IsFiniteKernel η] (α : ℝ) :
    Measurable (fun x ↦ hellingerIntegral α (κ x) (η x)) := by
  classical
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · simp_rw [hellingerIntegral_of_neg hα]; exact measurable_const
  · have heq : (fun x ↦ hellingerIntegral 0 (κ x) (η x)) =
        fun x ↦ η x {y | (0 : ℝ≥0∞) < κ.rnDeriv η x y} := by
      ext x; rw [hellingerIntegral_zero]
      exact measure_congr ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)).mono
        fun y hy ↦ by simp [hy])
    rw [heq]; exact measurable_kernel_measure_lt η (Kernel.measurable_rnDeriv κ η) 0
  · have hint_meas : Measurable fun x ↦ ∫⁻ y, κ.rnDeriv η x y ^ α ∂(η x) :=
      Measurable.lintegral_kernel_prod_right ((Kernel.measurable_rnDeriv κ η).pow_const α)
    have hint_eq : ∀ x : X, ∫⁻ y, (κ x).rnDeriv (η x) y ^ α ∂(η x) =
        ∫⁻ y, κ.rnDeriv η x y ^ α ∂(η x) := fun x ↦
      lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)).symm.mono
        fun y hy ↦ by dsimp; rw [hy])
    rcases le_or_gt α 1 with hα₁ | hα₁
    · simp_rw [hellingerIntegral_of_pos_of_le_one hα hα₁, hint_eq]; exact hint_meas
    · have heq : (fun x ↦ hellingerIntegral α (κ x) (η x)) =
          fun x ↦ if κ x ≪ η x then ∫⁻ y, κ.rnDeriv η x y ^ α ∂(η x) else ∞ := by
        ext x; split_ifs with hx
        · rw [hellingerIntegral_of_one_lt_of_ac hα₁ hx, hint_eq]
        · exact hellingerIntegral_of_one_lt_of_not_ac hα₁ hx
      rw [heq]
      exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η)
        hint_meas measurable_const

/-- **Measurability of kernel Rényi divergences**: for finite kernels $\kappa, \eta$ with
countable source or countably generated target and any extended order $\alpha \in [0, \infty]$,
$x \mapsto D_\alpha(\kappa(x) \Vert \eta(x))$ is measurable. -/
@[fun_prop]
theorem measurable_renyiDiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (κ η : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsFiniteKernel κ] [ProbabilityTheory.IsFiniteKernel η] (α : ℝ≥0∞) :
    Measurable (fun x ↦ renyiDiv α (κ x) (η x)) := by
  classical
  by_cases h0 : α = 0
  · subst h0; simp_rw [renyiDiv_zero]
    exact (measurable_hellingerIntegral κ η 0).ennreal_log.neg.ereal_toENNReal
  by_cases h1 : α = 1
  · subst h1; simp_rw [renyiDiv_one]; exact Kernel.measurable_klDiv κ η
  by_cases htop : α = ∞
  · subst htop; simp_rw [renyiDiv_top]
    have hess : (fun x ↦ maxDiv (κ x) (η x)) = fun x ↦
        if κ x ≪ η x then (ENNReal.log (essSup (κ.rnDeriv η x) (η x))).toENNReal else ∞ := by
      ext x; split_ifs with hx
      · rw [maxDiv_of_ac hx, essSup_congr_ae
          (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x))]
      · exact maxDiv_of_not_ac hx
    rw [hess]
    exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η)
      (measurable_kernel_essSup η (Kernel.measurable_rnDeriv κ η)).ennreal_log.ereal_toENNReal
      measurable_const
  · simp_rw [renyiDiv_of_ne h0 h1 htop]
    exact ((measurable_hellingerIntegral κ η α.toReal).ennreal_log.const_mul
      ((α.toReal - 1)⁻¹ : ℝ)).ereal_toENNReal

/-- Real-valued integral representation of finite conditional Rényi divergence
$D_\alpha(\kappa \Vert \eta \mid \mu) = \int D_\alpha(\kappa(x) \Vert \eta(x)) \, d\mu(x)$. -/
theorem toReal_condRenyiDiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (α : ℝ≥0∞) (κ η : ProbabilityTheory.Kernel X Y) (μ : Measure X)
    [ProbabilityTheory.IsFiniteKernel κ] [ProbabilityTheory.IsFiniteKernel η]
    (hfin : condRenyiDiv α κ η μ ≠ ⊤) :
    (condRenyiDiv α κ η μ).toReal = ∫ x, (renyiDiv α (κ x) (η x)).toReal ∂μ := by
  have hm : Measurable (fun x ↦ renyiDiv α (κ x) (η x)) := measurable_renyiDiv κ η α
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm hfin)).symm

end ConditionalRenyi

end InformationTheory
