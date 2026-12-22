module

public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.InformationTheory.Renyi.Monotonicity

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Rényi Differential Privacy: Relational Calculus, Adaptive Composition, and Conversion

This module develops the measure-theoretic calculus of Rényi differential privacy (Mironov 2017,
*Rényi Differential Privacy*, IEEE CSF 2017) on arbitrary measurable spaces:

1. **Relational Rényi DP**: `InformationTheory.IsRelationRenyiDP` (factored onto
   `PaperLib.InformationTheory.IsRelRenyiDP`), budget/order monotonicity, measurable and
   Markov-kernel post-processing, relation contravariance, constant mechanisms, and equivalence
   with `PaperLib.InformationTheory.IsRenyiDP` under `AdjacentDatasets`.
2. **Adaptive composition (Mironov 2017, Proposition 2)**: `hellingerIntegral_compProd_le`
   (delegated to `InformationTheory.hellingerIntegral_compProd_le_mul`), `maxDiv_compProd_le`,
   and adaptive composition for $\alpha \in [1, \infty]$ (`renyiDiv_compProd_le_add_ennreal` for
   $1 < \alpha < \infty$), yielding two-step, $T$-step (`adaptiveTranscriptMeasure`), and
   finite-product (`pi`) composition.
3. **RDP-to-$(\varepsilon, \delta)$-DP conversion (Mironov 2017, Proposition 3)**:
   `measureReal_le_exp_add_of_renyiDiv_le` (delegated to
   `InformationTheory.measureReal_le_exp_add_div_of_renyiDiv_le`),
   `IsRenyiDP.isDifferentiallyPrivate`, and `IsRelationRenyiDP.isRelationDP`.
4. **Gaussian mechanisms and witnesses**: scalar/multivariate Gaussian RDP mechanisms and
   strict sharpness (`not_isRenyiDP_gaussianScalar_of_lt`).

## References

* Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, et al.,
  *Comparing privacy notions for protection against reconstruction attacks in machine learning*,
  arXiv:2502.04045 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Relational Rényi differential privacy and basic calculus -/

section RelationalRenyiDP

variable {D Y : Type*} [MeasurableSpace Y]

/-- Relational $(\alpha, \varepsilon)$-Rényi differential privacy with respect to relation $R$:
$D_\alpha(M(d) \Vert M(d')) \le \varepsilon$ whenever $R(d, d')$. -/
@[expose] def IsRelationRenyiDP (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ) (M : D → Measure Y) :
    Prop :=
  PaperLib.InformationTheory.IsRelRenyiDP R α (ENNReal.ofReal ε) M

/-- Characterization of `InformationTheory.IsRelationRenyiDP`. -/
@[simp, grind =] lemma isRelationRenyiDP_iff (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ)
    (M : D → Measure Y) :
    IsRelationRenyiDP R α ε M ↔
      ∀ d d' : D, R d d' → renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε := Iff.rfl

/-- Definitional unfolding formula for `InformationTheory.IsRelationRenyiDP`. -/
lemma isRelationRenyiDP_def (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ) (M : D → Measure Y) :
    IsRelationRenyiDP R α ε M =
      (∀ d d' : D, R d d' → renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε) :=
  propext (isRelationRenyiDP_iff R α ε M)

/-- Pairwise Rényi divergence bound from `InformationTheory.IsRelationRenyiDP`. -/
lemma IsRelationRenyiDP.apply {R : D → D → Prop} {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R α ε M) {d d' : D} (hd : R d d') :
    renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε :=
  IsRelRenyiDP.renyiDiv_le h hd

/-- Pairwise Rényi divergence bound from `InformationTheory.IsRelationRenyiDP`. -/
lemma IsRelationRenyiDP.renyiDiv_le {R : D → D → Prop} {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R α ε M) {d d' : D} (hd : R d d') :
    renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε := h.apply hd

/-- Monotonicity of `InformationTheory.IsRelationRenyiDP` in the budget $\varepsilon$. -/
lemma IsRelationRenyiDP.mono {R : D → D → Prop} {α : ℝ≥0∞} {ε₁ ε₂ : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R α ε₁ M) (hε : ε₁ ≤ ε₂) : IsRelationRenyiDP R α ε₂ M :=
  IsRelRenyiDP.mono h (ENNReal.ofReal_le_ofReal hε)

/-- Order monotonicity for `InformationTheory.IsRelationRenyiDP` on probability mechanisms:
$(\alpha_2, \varepsilon)$-RDP implies $(\alpha_1, \varepsilon)$-RDP for $\alpha_1 \le \alpha_2$. -/
lemma IsRelationRenyiDP.mono_order {R : D → D → Prop} {α₁ α₂ : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    [∀ d, IsProbabilityMeasure (M d)] (h : IsRelationRenyiDP R α₂ ε M) (hα : α₁ ≤ α₂) :
    IsRelationRenyiDP R α₁ ε M :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦
    (renyiDiv_le_renyiDiv (μ := M d) (ν := M d') hα).trans (h.apply hd)

/-- Measurable post-processing invariance for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.map {Y' : Type*} [MeasurableSpace Y'] {R : D → D → Prop} {α : ℝ≥0∞}
    {ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (h : IsRelationRenyiDP R α ε M) {f : Y → Y'} (hf : Measurable f) :
    IsRelationRenyiDP R α ε (fun d ↦ (M d).map f) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ (renyiDiv_map_le α hf).trans (h.apply hd)

/-- Markov-kernel post-processing invariance for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.comp_right {Y' : Type*} [MeasurableSpace Y'] {R : D → D → Prop}
    {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (h : IsRelationRenyiDP R α ε M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsRelationRenyiDP R α ε (fun d ↦ κ ∘ₘ M d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ (renyiDiv_comp_right_le α κ).trans (h.apply hd)

/-- Contravariance of `InformationTheory.IsRelationRenyiDP` in the relation $R$. -/
lemma IsRelationRenyiDP.anti_rel {R₁ R₂ : D → D → Prop} {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R₂ α ε M) (hR : ∀ d d' : D, R₁ d d' → R₂ d d') :
    IsRelationRenyiDP R₁ α ε M :=
  IsRelRenyiDP.anti_rel h fun _ _ hd ↦ hR _ _ hd

/-- Any constant probability-measure mechanism is relationally $(\alpha, \varepsilon)$-RDP. -/
lemma isRelationRenyiDP_const (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ) (μ : Measure Y)
    [IsProbabilityMeasure μ] : IsRelationRenyiDP R α ε (fun _ ↦ μ) :=
  isRelRenyiDP_const R α (ENNReal.ofReal ε) μ

/-- Equivalence between `InformationTheory.IsRenyiDP` on `Fin n → Z` and
`InformationTheory.IsRelationRenyiDP` under `InformationTheory.AdjacentDatasets`. -/
lemma isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets {Z : Type*} {n : ℕ}
    (α : ℝ≥0∞) (ε : ℝ) (M : (Fin n → Z) → Measure Y) :
    IsRenyiDP α ε M ↔ IsRelationRenyiDP AdjacentDatasets α ε M :=
  isRenyiDP_iff_isRelRenyiDP α ε M

/-- Order monotonicity for `InformationTheory.IsRenyiDP`. -/
lemma IsRenyiDP.mono_order {Z : Type*} {n : ℕ} {α₁ α₂ : ℝ≥0∞} {ε : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsRenyiDP α₂ ε M) (hα : α₁ ≤ α₂) : IsRenyiDP α₁ ε M :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α₁ ε M).mpr
    (((isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α₂ ε M).mp h).mono_order hα)

/-- Measurable post-processing invariance for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.map {Z Y' : Type*} {n : ℕ} [MeasurableSpace Y'] {α : ℝ≥0∞} {ε : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsRenyiDP α ε M) {f : Y → Y'} (hf : Measurable f) :
    IsRenyiDP α ε (fun S ↦ (M S).map f) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε _).mpr
    (((isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε M).mp h).map hf)

/-- Markov-kernel post-processing invariance for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.comp_right {Z Y' : Type*} {n : ℕ} [MeasurableSpace Y'] {α : ℝ≥0∞} {ε : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsRenyiDP α ε M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsRenyiDP α ε (fun S ↦ κ ∘ₘ M S) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε _).mpr
    (((isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε M).mp h).comp_right κ)

end RelationalRenyiDP

/-! ### Adaptive sequential composition (Mironov 2017, Proposition 2) -/

section AdaptiveComposition

/-- **Supercritical Hellinger composition-product inequality**: for probability measures $P, Q$,
Markov kernels $\kappa_1, \kappa_2$, and $\alpha > 1$, if
$H_\alpha(\kappa_1(x) \Vert \kappa_2(x)) \le C$ for all $x \in X$, then
$H_\alpha(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le C \, H_\alpha(P \Vert Q)$. -/
theorem hellingerIntegral_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α : ℝ} (hα : 1 < α) {C : ℝ≥0∞}
    (hκ : ∀ x : X, hellingerIntegral α (κ₁ x) (κ₂ x) ≤ C) :
    hellingerIntegral α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ C * hellingerIntegral α P Q :=
  hellingerIntegral_compProd_le_mul hα hκ

private lemma klDiv_compProd_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (κ₁ κ₂ : Kernel X Y)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {C : ℝ≥0∞}
    (hκ : ∀ x : X, klDiv (κ₁ x) (κ₂ x) ≤ C) :
    klDiv (P ⊗ₘ κ₁) (P ⊗ₘ κ₂) ≤ C := by
  by_cases hC_top : C = ∞
  · rw [hC_top]; exact le_top
  set c : ℝ := C.toReal
  have hC_eq : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hC_top).symm
  rw [hC_eq, TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨B, hB⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_int : Integrable f (P ⊗ₘ κ₁) := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hexp_int : Integrable (fun p : X × Y ↦ Real.exp (f p) - 1) (P ⊗ₘ κ₂) :=
    .of_bound (hf.exp.sub measurable_const).aestronglyMeasurable (Real.exp B + 1)
      (ae_of_all _ fun p ↦ by
        simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add
          ((abs_of_pos (Real.exp_pos _)).le.trans (Real.exp_le_exp.mpr (le_of_abs_le (hB p))))
          (by norm_num)))
  have hpt : ∀ x : X, ∫ y, f (x, y) ∂(κ₁ x) - ∫ y, (Real.exp (f (x, y)) - 1) ∂(κ₂ x) ≤ c :=
    fun x ↦ by
      have hfx_m : Measurable (fun y ↦ f (x, y)) := hf.comp measurable_prodMk_left
      have hvar := (TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
        (.of_bound hfx_m.aestronglyMeasurable B (ae_of_all _ fun y ↦ hB (x, y)))
        (.of_bound hfx_m.exp.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (le_of_abs_le (hB (x, y)))))).trans
        ((hκ x).trans_eq hC_eq)
      by_contra hgt; push Not at hgt
      exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hgt)).mpr hgt).not_ge
        hvar
  have h1_int : Integrable (fun x ↦ ∫ y, f (x, y) ∂(κ₁ x)) P := by
    simpa [Measure.compProd] using hf_int.integral_compProd
  have h2_int : Integrable (fun x ↦ ∫ y, (Real.exp (f (x, y)) - 1) ∂(κ₂ x)) P := by
    simpa [Measure.compProd] using hexp_int.integral_compProd
  rw [Measure.integral_compProd hf_int, Measure.integral_compProd hexp_int,
    ← integral_sub h1_int h2_int]
  exact (integral_mono (h1_int.sub h2_int) (integrable_const c) hpt).trans_eq (by simp)

/-- **Max-divergence composition-product inequality**: for finite measures $P, Q$, finite kernels
$\kappa_1, \kappa_2$, and $C \in [0, \infty]$, if $D_\infty(\kappa_1(x) \Vert \kappa_2(x)) \le C$
for all $x \in X$, then
$D_\infty(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le D_\infty(P \Vert Q) + C$. -/
theorem maxDiv_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] {C : ℝ≥0∞}
    (hκ : ∀ x : X, maxDiv (κ₁ x) (κ₂ x) ≤ C) :
    maxDiv (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ maxDiv P Q + C := by
  by_cases hPQ_top : maxDiv P Q = ∞
  · rw [hPQ_top, top_add]; exact le_top
  by_cases hC_top : C = ∞
  · rw [hC_top, add_top]; exact le_top
  set r : ℝ := (maxDiv P Q).toReal; set c : ℝ := C.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg; have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hPQ_dom := (maxDiv_le_ofReal_iff hr).mp (ENNReal.ofReal_toReal hPQ_top).symm.le
  have hκ_dom : ∀ x : X, κ₁ x ≤ ENNReal.ofReal (Real.exp c) • κ₂ x := fun x ↦
    (maxDiv_le_ofReal_iff hc).mp ((hκ x).trans_eq (ENNReal.ofReal_toReal hC_top).symm)
  have hprod_dom : P ⊗ₘ κ₁ ≤ ENNReal.ofReal (Real.exp (r + c)) • (Q ⊗ₘ κ₂) := by
    rw [Measure.le_iff]
    intro E hE
    rw [Measure.compProd_apply hE, _root_.smul_apply, smul_eq_mul, Measure.compProd_apply hE]
    have hstep1 : ∫⁻ x, κ₁ x (Prod.mk x ⁻¹' E) ∂P ≤
        ENNReal.ofReal (Real.exp c) * ∫⁻ x, κ₂ x (Prod.mk x ⁻¹' E) ∂P := by
      rw [← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hE)]
      exact lintegral_mono fun x ↦ by simpa [_root_.smul_apply, smul_eq_mul] using hκ_dom x _
    have hstep2 : ∫⁻ x, κ₂ x (Prod.mk x ⁻¹' E) ∂P ≤
        ENNReal.ofReal (Real.exp r) * ∫⁻ x, κ₂ x (Prod.mk x ⁻¹' E) ∂Q :=
      (lintegral_mono' hPQ_dom le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])
    refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 zero_le)).trans_eq ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp c)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg r), ← Real.exp_add]
  exact ((maxDiv_le_ofReal_iff (add_nonneg hr hc)).mpr hprod_dom).trans_eq (by
    rw [ENNReal.ofReal_add hr hc, ENNReal.ofReal_toReal hPQ_top, ENNReal.ofReal_toReal hC_top])

/-- **Adaptive composition of Rényi divergence (Mironov 2017, Proposition 2)**: for probability
measures $P, Q$, Markov kernels $\kappa_1, \kappa_2$, and $\alpha \in [1, \infty]$, if
$D_\alpha(\kappa_1(x) \Vert \kappa_2(x)) \le C$ for all $x \in X$, then
$D_\alpha(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le D_\alpha(P \Vert Q) + C$. -/
private theorem renyiDiv_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α C : ℝ≥0∞} (hα : 1 ≤ α) (hκ : ∀ x : X, renyiDiv α (κ₁ x) (κ₂ x) ≤ C) :
    renyiDiv α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ renyiDiv α P Q + C := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [renyiDiv_one, renyiDiv_one, klDiv_compProd_eq_add]
    exact add_le_add_right (klDiv_compProd_right_le P κ₁ κ₂ fun x ↦ by
      simpa [renyiDiv_one] using hκ x) _
  by_cases hα_top : α = ∞
  · subst hα_top; simpa [renyiDiv_top] using maxDiv_compProd_le P Q κ₁ κ₂ fun x ↦ by
      simpa [renyiDiv_top] using hκ x
  exact renyiDiv_compProd_le_add_ennreal hα_gt hα_top hκ

/-- Real-budget adaptive composition of Rényi divergence for $\alpha \ge 1$ and
$\varepsilon_1, \varepsilon_2 \ge 0$. -/
private theorem renyiDiv_compProd_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hPQ : renyiDiv α P Q ≤ ENNReal.ofReal ε₁)
    (hκ : ∀ x : X, renyiDiv α (κ₁ x) (κ₂ x) ≤ ENNReal.ofReal ε₂) :
    renyiDiv α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ ENNReal.ofReal (ε₁ + ε₂) :=
  (renyiDiv_compProd_le P Q κ₁ κ₂ hα hκ).trans
    ((add_le_add hPQ le_rfl).trans_eq (ENNReal.ofReal_add hε₁ hε₂).symm)

/-- Two-step adaptive composition of `InformationTheory.IsRenyiDP` (kernel form). -/
theorem IsRenyiDP.compProd_kernel {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {n : ℕ} {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : (Fin n → Z) → Kernel Y₁ Y₂} [∀ S, IsMarkovKernel (M₂ S)]
    (h₁ : IsRenyiDP α ε₁ M₁) (h₂ : ∀ y₁ : Y₁, IsRenyiDP α ε₂ (fun S ↦ M₂ S y₁)) :
    IsRenyiDP α (ε₁ + ε₂) (fun S ↦ M₁ S ⊗ₘ M₂ S) :=
  isRenyiDP_iff.mpr fun _ _ hAdj ↦ renyiDiv_compProd_le_add _ _ _ _ hα hε₁ hε₂
    (h₁.renyiDiv_le hAdj) fun y₁ ↦ (h₂ y₁).renyiDiv_le hAdj

/-- Two-step adaptive composition of `InformationTheory.IsRenyiDP` (measurable family form). -/
theorem IsRenyiDP.compProd {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : Y₁ → (Fin n → Z) → Measure Y₂} (hM₂ : ∀ S, Measurable (fun y₁ ↦ M₂ y₁ S))
    (hProb₂ : ∀ y₁ S, IsProbabilityMeasure (M₂ y₁ S))
    (h₁ : IsRenyiDP α ε₁ M₁) (h₂ : ∀ y₁ : Y₁, IsRenyiDP α ε₂ (M₂ y₁)) :
    IsRenyiDP α (ε₁ + ε₂) (fun S ↦ M₁ S ⊗ₘ ⟨fun y₁ ↦ M₂ y₁ S, hM₂ S⟩) := by
  have _ : ∀ S, IsMarkovKernel ⟨fun y₁ ↦ M₂ y₁ S, hM₂ S⟩ := fun S ↦ ⟨fun y₁ ↦ hProb₂ y₁ S⟩
  exact InformationTheory.IsRenyiDP.compProd_kernel hα hε₁ hε₂ h₁ h₂

/-- Two-step adaptive composition of `InformationTheory.IsRelationRenyiDP` (kernel form). -/
theorem IsRelationRenyiDP.compProd_kernel {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {R : D → D → Prop} {α : ℝ≥0∞} (hα : 1 ≤ α)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : D → Measure Y₁} [∀ d, IsProbabilityMeasure (M₁ d)]
    {M₂ : D → Kernel Y₁ Y₂} [∀ d, IsMarkovKernel (M₂ d)]
    (h₁ : IsRelationRenyiDP R α ε₁ M₁)
    (h₂ : ∀ y₁ : Y₁, IsRelationRenyiDP R α ε₂ (fun d ↦ M₂ d y₁)) :
    IsRelationRenyiDP R α (ε₁ + ε₂) (fun d ↦ M₁ d ⊗ₘ M₂ d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ renyiDiv_compProd_le_add _ _ _ _ hα hε₁ hε₂
    (h₁.apply hd) fun y₁ ↦ (h₂ y₁).apply hd

/-- Two-step adaptive composition of `InformationTheory.IsRelationRenyiDP` (measurable family). -/
theorem IsRelationRenyiDP.compProd {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {R : D → D → Prop} {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : D → Measure Y₁} [∀ d, IsProbabilityMeasure (M₁ d)]
    {M₂ : Y₁ → D → Measure Y₂} (hM₂ : ∀ d, Measurable (fun y₁ ↦ M₂ y₁ d))
    (hProb₂ : ∀ y₁ d, IsProbabilityMeasure (M₂ y₁ d))
    (h₁ : IsRelationRenyiDP R α ε₁ M₁) (h₂ : ∀ y₁ : Y₁, IsRelationRenyiDP R α ε₂ (M₂ y₁)) :
    IsRelationRenyiDP R α (ε₁ + ε₂) (fun d ↦ M₁ d ⊗ₘ ⟨fun y₁ ↦ M₂ y₁ d, hM₂ d⟩) := by
  have _ : ∀ d, IsMarkovKernel ⟨fun y₁ ↦ M₂ y₁ d, hM₂ d⟩ := fun d ↦ ⟨fun y₁ ↦ hProb₂ y₁ d⟩
  exact h₁.compProd_kernel hα hε₁ hε₂ h₂

/-- $T$-step adaptive sequential composition for Rényi divergence on `adaptiveTranscriptMeasure`
for $\alpha \ge 1$. -/
theorem renyiDiv_adaptiveTranscriptMeasure {D Y : Type*} [MeasurableSpace Y] (T : ℕ)
    {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {α : ℝ≥0∞} (hα : 1 ≤ α)
    {C : ℕ → ℝ≥0∞} {d d' : D}
    (hMd : ∀ t < T, IsMarkovKernel (step t d)) (hMd' : ∀ t < T, IsMarkovKernel (step t d'))
    (hstep : ∀ t < T, ∀ hist : Fin t → Y, renyiDiv α (step t d hist) (step t d' hist) ≤ C t) :
    renyiDiv α (adaptiveTranscriptMeasure T step d) (adaptiveTranscriptMeasure T step d') ≤
      ∑ t ∈ Finset.range T, C t := by
  induction T with
  | zero => simp [adaptiveTranscriptMeasure_zero]
  | succ T ih =>
    have _ := hMd T (Nat.lt_succ_self T)
    have _ := hMd' T (Nat.lt_succ_self T)
    have _ := isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt fun t ht ↦
      hMd t (Nat.lt_succ_of_lt ht)
    have _ := isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt fun t ht ↦
      hMd' t (Nat.lt_succ_of_lt ht)
    have hprev := ih (fun t ht ↦ hMd t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hMd' t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
    rw [Finset.sum_range_succ, adaptiveTranscriptMeasure_succ, adaptiveTranscriptMeasure_succ]
    exact (renyiDiv_map_le α (measurable_snoc_uncurry T)).trans
      ((renyiDiv_compProd_le _ _ _ _ hα (hstep T (Nat.lt_succ_self T))).trans
        (add_le_add hprev le_rfl))

/-- $T$-step adaptive sequential composition for `InformationTheory.IsRelationRenyiDP`. -/
theorem isRelationRenyiDP_adaptiveTranscriptMeasure {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} (T : ℕ) {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y}
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε : ℕ → ℝ} (hε : ∀ t < T, 0 ≤ ε t)
    (hMarkov : ∀ t < T, ∀ d : D, IsMarkovKernel (step t d))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y, IsRelationRenyiDP R α (ε t) (fun d ↦ step t d hist)) :
    IsRelationRenyiDP R α (∑ t ∈ Finset.range T, ε t) (adaptiveTranscriptMeasure T step) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦
    (renyiDiv_adaptiveTranscriptMeasure T hα (fun t ht ↦ hMarkov t ht _)
      (fun t ht ↦ hMarkov t ht _) fun t ht hist ↦ (hDP t ht hist).apply hd).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun t ht ↦ hε t (Finset.mem_range.mp ht)).symm

/-- $T$-step adaptive sequential composition for `InformationTheory.IsRenyiDP`. -/
theorem isRenyiDP_adaptiveTranscriptMeasure {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (T : ℕ) {step : ∀ t : ℕ, (Fin n → Z) → Kernel (Fin t → Y) Y}
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε : ℕ → ℝ} (hε : ∀ t < T, 0 ≤ ε t)
    (hMarkov : ∀ t < T, ∀ S : Fin n → Z, IsMarkovKernel (step t S))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y, IsRenyiDP α (ε t) (fun S ↦ step t S hist)) :
    IsRenyiDP α (∑ t ∈ Finset.range T, ε t) (adaptiveTranscriptMeasure T step) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mpr
    (isRelationRenyiDP_adaptiveTranscriptMeasure T hα hε hMarkov fun t ht hist ↦
      (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mp (hDP t ht hist))

/-- Non-adaptive finite-product composition for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.pi {D ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {R : D → D → Prop} {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ι → ℝ} (hε : ∀ i : ι, 0 ≤ ε i) {M : ∀ i : ι, D → Measure (X i)}
    [∀ i d, IsProbabilityMeasure (M i d)]
    (hM : ∀ i : ι, IsRelationRenyiDP R α (ε i) (M i)) :
    IsRelationRenyiDP R α (∑ i : ι, ε i) (fun d ↦ Measure.pi fun i ↦ M i d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ by
    rw [renyiDiv_pi _ _ hα, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hε i]
    exact Finset.sum_le_sum fun i _ ↦ (hM i).apply hd

/-- Uniform-budget finite-product composition for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.pi_const {D ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {R : D → D → Prop} {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ℝ} {M : ∀ i : ι, D → Measure (X i)} [∀ i d, IsProbabilityMeasure (M i d)]
    (hM : ∀ i : ι, IsRelationRenyiDP R α ε (M i)) :
    IsRelationRenyiDP R α ((Fintype.card ι : ℝ) * ε) (fun d ↦ Measure.pi fun i ↦ M i d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ by
    rw [renyiDiv_pi _ _ hα]
    calc ∑ i : ι, renyiDiv α (M i _) (M i _)
        ≤ ∑ _ : ι, ENNReal.ofReal ε := Finset.sum_le_sum fun i _ ↦ (hM i).apply hd
      _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * ε) := by
          rcases le_total ε 0 with hle | hge
          · simp [ENNReal.ofReal_eq_zero.mpr hle]
          · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Non-adaptive finite-product composition for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.pi {Z ι : Type*} {n : ℕ} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ι → ℝ} (hε : ∀ i : ι, 0 ≤ ε i) {M : ∀ i : ι, (Fin n → Z) → Measure (X i)}
    [∀ i S, IsProbabilityMeasure (M i S)] (hM : ∀ i : ι, IsRenyiDP α (ε i) (M i)) :
    IsRenyiDP α (∑ i : ι, ε i) (fun S ↦ Measure.pi fun i ↦ M i S) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mpr
    (IsRelationRenyiDP.pi hα hε fun i ↦
      (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mp (hM i))

/-- Uniform-budget finite-product composition for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.pi_const {Z ι : Type*} {n : ℕ} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ℝ} {M : ∀ i : ι, (Fin n → Z) → Measure (X i)}
    [∀ i S, IsProbabilityMeasure (M i S)] (hM : ∀ i : ι, IsRenyiDP α ε (M i)) :
    IsRenyiDP α ((Fintype.card ι : ℝ) * ε) (fun S ↦ Measure.pi fun i ↦ M i S) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mpr
    (IsRelationRenyiDP.pi_const hα fun i ↦
      (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mp (hM i))

end AdaptiveComposition

/-! ### Conversion from $(\alpha, \varepsilon)$-RDP to $(\varepsilon', \delta)$-DP -/

section RDPToApproxDP

/-- **Eventwise RDP-to-$(\varepsilon, \delta)$ bound (Mironov 2017, Proposition 3)**: if
$D_\alpha(P \Vert Q) \le \varepsilon$ ($\alpha > 1$, $\varepsilon \ge 0$), then for every
$\delta > 0$ and measurable event $E$,
$P(E) \le \exp(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}) Q(E) + \delta$. -/
theorem measureReal_le_exp_add_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hDiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε)
    {E : Set Y} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (ε + Real.log (1 / δ) / (α - 1)) * Q.real E + δ := by
  have _ := hE
  exact measureReal_le_exp_add_div_of_renyiDiv_le hα hε hδ hDiv E

/-- Symmetric conversion from Rényi divergence ($\alpha > 1$, $\varepsilon \ge 0$) to
$(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}, \delta)$-approximate indistinguishability. -/
private theorem isApproxIndistinguishable_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hPQ : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε)
    (hQP : renyiDiv (ENNReal.ofReal α) Q P ≤ ENNReal.ofReal ε) :
    IsApproxIndistinguishable (ε + Real.log (1 / δ) / (α - 1)) δ P Q :=
  (isApproxIndistinguishable_iff_forall _ _ _ _).mpr fun _ hE ↦
    ⟨measureReal_le_exp_add_of_renyiDiv_le hα hε hδ hPQ hE,
      measureReal_le_exp_add_of_renyiDiv_le hα hε hδ hQP hE⟩

/-- **Mironov (2017), Proposition 3**: every $(\alpha, \varepsilon)$-RDP mechanism ($\alpha > 1$,
$\varepsilon \ge 0$) satisfies $(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}, \delta)$-DP for
every $\delta > 0$. -/
theorem IsRenyiDP.isDifferentiallyPrivate {Z Y : Type*} {n : ℕ} [MeasurableSpace Y]
    {α ε : ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (hM : IsRenyiDP (ENNReal.ofReal α) ε M) (hα : 1 < α) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    IsDifferentiallyPrivate M (ε + Real.log (1 / δ) / (α - 1)) δ :=
  (isDifferentiallyPrivate_iff _ _ _).mpr fun _ _ hAdj ↦
    isApproxIndistinguishable_of_renyiDiv_le hα hε hδ
      (hM.renyiDiv_le hAdj) (hM.renyiDiv_le hAdj.symm)

/-- Pairwise approximate indistinguishability conversion from `InformationTheory.IsRelationRenyiDP`
for a mutually-related pair $(d, d')$. -/
lemma IsRelationRenyiDP.isApproxIndistinguishable {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} {α ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsRelationRenyiDP R (ENNReal.ofReal α) ε M) (hα : 1 < α) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) {d d' : D} (hdd' : R d d') (hd'd : R d' d) :
    IsApproxIndistinguishable (ε + Real.log (1 / δ) / (α - 1)) δ (M d) (M d') :=
  isApproxIndistinguishable_of_renyiDiv_le hα hε hδ (hM.apply hdd') (hM.apply hd'd)

/-- Relational RDP-to-$(\varepsilon, \delta)$-DP conversion for a symmetric relation $R$. -/
theorem IsRelationRenyiDP.isRelationDP {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} {α ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsRelationRenyiDP R (ENNReal.ofReal α) ε M)
    (hR : ∀ d d' : D, R d d' → R d' d) (hα : 1 < α) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    IsRelationDP R M (ε + Real.log (1 / δ) / (α - 1)) δ :=
  (isRelationDP_iff _ _ _ _).mpr fun d d' hd ↦
    hM.isApproxIndistinguishable hα hε hδ hd (hR d d' hd)

end RDPToApproxDP

/-! ### Gaussian Rényi differential privacy and concrete witnesses -/

section GaussianAndWitnesses

/-- **Relational scalar Gaussian mechanism in RDP**: adding $\mathcal{N}(0, \sigma^2)$ noise
($\sigma > 0$) to a query with $R$-sensitivity $\le \Delta$ achieves relational
$(\alpha, \frac{\alpha \Delta^2}{2\sigma^2})$-RDP for $\alpha > 0$. -/
theorem isRelationRenyiDP_gaussianScalar {D : Type*} {R : D → D → Prop} (q : D → ℝ)
    {Δ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hq : ∀ d d' : D, R d d' → |q d - q d'| ≤ Δ) :
    IsRelationRenyiDP R (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun d ↦ gaussianReal (q d) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  refine (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦ ?_
  rw [renyiDiv_gaussianReal_same_var (q d) (q d') hv hα]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  have hsq : (q d - q d') ^ 2 ≤ Δ ^ 2 := by
    calc (q d - q d') ^ 2 = |q d - q d'| ^ 2 := (sq_abs _).symm
      _ ≤ Δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hq d d' hd) 2
  exact mul_le_mul_of_nonneg_left hsq hα.le

/-- **Scalar Gaussian mechanism in RDP** on `Fin n → Z`. -/
theorem isRenyiDP_gaussianScalar {Z : Type*} {n : ℕ} (q : (Fin n → Z) → ℝ)
    {Δ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hq : ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' → |q S - q S'| ≤ Δ) :
    IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets _ _ _).mpr
    (isRelationRenyiDP_gaussianScalar q hσ hα fun _ _ hd ↦ hq hd)

/-- **Relational isotropic multivariate Gaussian mechanism in RDP**: adding
$\mathcal{N}(0, \sigma^2 I)$ ($\sigma \neq 0$) achieves relational
$(\alpha, \frac{\alpha \Delta^2}{2\sigma^2})$-RDP for $\alpha > 0$. -/
theorem isRelationRenyiDP_multivariateGaussian {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : D → D → Prop} (q : D → EuclideanSpace ℝ ι) {Δ σ α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α)
    (hq : ∀ d d' : D, R d d' → ‖q d - q d'‖ ≤ Δ) :
    IsRelationRenyiDP R (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun d ↦ multivariateGaussian (q d) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  refine (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦ ?_
  rw [renyiDiv_multivariateGaussian_smul_one (q d) (q d') hσ hα]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hq d d' hd) 2) hα.le)
    (by positivity))

/-- **Isotropic multivariate Gaussian mechanism in RDP** on `Fin n → Z`. -/
theorem isRenyiDP_multivariateGaussian {Z ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (q : (Fin n → Z) → EuclideanSpace ℝ ι) {Δ σ α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α)
    (hq : ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ) :
    IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets _ _ _).mpr
    (isRelationRenyiDP_multivariateGaussian q hσ hα fun _ _ hd ↦ hq hd)

/-- Positive witness for `InformationTheory.IsRelationRenyiDP`. -/
lemma exists_isRelationRenyiDP (α : ℝ≥0∞) (ε : ℝ) :
    ∃ (D : Type) (R : D → D → Prop) (Y : Type) (_ : MeasurableSpace Y) (M : D → Measure Y),
      (∀ d, IsProbabilityMeasure (M d)) ∧ IsRelationRenyiDP R α ε M :=
  ⟨Bool, Eq, Bool, inferInstance, fun _ ↦ Measure.dirac true, fun _ ↦ inferInstance,
    isRelationRenyiDP_const Eq α ε (Measure.dirac true)⟩

/-- Negative witness for `InformationTheory.IsRelationRenyiDP`. -/
lemma exists_not_isRelationRenyiDP (α : ℝ≥0∞) (ε : ℝ) :
    ∃ (R : Bool → Bool → Prop) (M : Bool → Measure Bool),
      (∀ d, IsProbabilityMeasure (M d)) ∧ ¬ IsRelationRenyiDP R α ε M := by
  refine ⟨fun d d' ↦ d ≠ d', fun d ↦ Measure.dirac d, fun _ ↦ inferInstance, fun hRDP ↦ ?_⟩
  have hle := hRDP.apply (by decide : (true : Bool) ≠ false)
  have hnot_ac : ¬ Measure.dirac true ≪ Measure.dirac false := fun hac ↦ by
    have h0 : Measure.dirac true ({true} : Set Bool) = 0 := hac (by simp); simp at h0
  have htop : renyiDiv α (Measure.dirac true) (Measure.dirac false) = ∞ := by
    rcases lt_or_ge α 1 with hlt | hge
    · exact (renyiDiv_eq_top_iff_mutuallySingular hlt).mpr
        ⟨{false}, MeasurableSet.singleton false, by simp, by simp⟩
    · exact top_unique ((klDiv_of_not_ac hnot_ac).symm.trans_le
        ((renyiDiv_one _ _).symm.trans_le (renyiDiv_le_renyiDiv hge)))
  exact not_le_of_gt ENNReal.ofReal_lt_top (htop ▸ hle)

/-- Sharpness witness for the scalar Gaussian mechanism: for $\sigma > 0$, $\alpha > 0$, and
$\varepsilon' < \frac{\alpha}{2\sigma^2}$, the Boolean indicator mechanism fails
$(\alpha, \varepsilon')$-RDP. -/
theorem not_isRenyiDP_gaussianScalar_of_lt {σ α ε' : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hε' : ε' < α / (2 * σ ^ 2)) :
    let q : (Fin 2 → Bool) → ℝ := fun S ↦ if S 0 then 1 else 0
    ¬ IsRenyiDP (ENNReal.ofReal α) ε' (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  intro q hRDP
  let S : Fin 2 → Bool := fun _ ↦ true; let S' : Fin 2 → Bool := Function.update S 0 false
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hle : renyiDiv (ENNReal.ofReal α) (gaussianReal (q S) v) (gaussianReal (q S') v) ≤
      ENNReal.ofReal ε' := hRDP.renyiDiv_le (adjacentDatasets_update S 0 false)
  rw [renyiDiv_gaussianReal_same_var (q S) (q S') hv hα,
    show α * (q S - q S') ^ 2 / (2 * (v : ℝ)) = α / (2 * σ ^ 2) by
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [hv_coe]; simp [q, S, S']] at hle
  exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos hα (by positivity))).mpr hε').not_ge hle

end GaussianAndWitnesses

end InformationTheory
