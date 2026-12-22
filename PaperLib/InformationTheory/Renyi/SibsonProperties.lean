module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.MaximalLeakage
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import PaperLib.Probability.Kernel.Mixture
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Divergence
import PaperLib.InformationTheory.Renyi.Monotonicity
import PaperLib.InformationTheory.Renyi.SibsonLeakage
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Projection

/-!
# Properties of Sibson Mutual Information and Conditional Sibson Mutual Information

Foundational properties of Sibson's $\alpha$-mutual information $I_\alpha(\mu, \kappa)$ and
conditional Sibson mutual information $I_\alpha^{Y \mid Z}(X, Y \mid Z)$.

## Main declarations

* Data processing: `InformationTheory.sibsonMutualInfo_comp_right_le`,
  `InformationTheory.sibsonMutualInfo_map_right_le`,
  `InformationTheory.sibsonMutualInfo_comp_left_le`.
* Finite-alphabet convexity & bounds: `InformationTheory.sibsonPartition_binaryMixtureKernel_le`,
  `InformationTheory.le_sibsonPartition_binaryMixtureKernel`,
  `InformationTheory.exp_sibsonMutualInfo_convex_in_kernel`,
  `InformationTheory.sibsonMutualInfo_le_log_card_right`,
  `InformationTheory.sibsonMutualInfo_le_log_card_left`,
  `InformationTheory.sibsonMutualInfo_le_min_log_card`.
* Sibson–Hölder bounds: `InformationTheory.measure_compProd_le_essSup_mul_exp_sibsonMutualInfo`,
  `InformationTheory.measureReal_compProd_le_essSup_mul_exp_sibsonMutualInfo`.
* Conditional Sibson mutual information & maximal leakage bridges:
  `InformationTheory.condSibsonMutualInfo`,
  `InformationTheory.condSibsonMutualInfo_def`,
  `InformationTheory.condSibsonMutualInfo_le_of_isMarkovKernel`,
  `InformationTheory.condSibsonMutualInfo_mono`,
  `InformationTheory.condSibsonMutualInfo_le_sibsonMutualInfo`,
  `InformationTheory.condSibsonMutualInfo_eq_zero_of_eq_comap`,
  `InformationTheory.condSibsonMutualInfo_comp_right_le`,
  `InformationTheory.condSibsonMutualInfo_map_right_le`,
  `InformationTheory.klDiv_compProd_comap_eq_add`,
  `InformationTheory.condSibsonMutualInfo_one_eq`,
  `InformationTheory.sibsonMutualInfo_top_eq_maximalLeakage`,
  `InformationTheory.maximalLeakage_eq_log_sum_sup`,
  `InformationTheory.mutualInfo_le_sibsonMutualInfo_top`,
  `InformationTheory.mutualInfo_le_maximalLeakage`,
  `InformationTheory.condSibsonMutualInfo_top_eq_condMaximalLeakage`,
  `InformationTheory.condMaximalLeakage_eq_log_iSup_sum_sup`,
  `InformationTheory.exists_bool_condSibsonMutualInfo_pos_lt_top`.

## References

* Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar, *Lower Bounds on the Bayesian
  Risk via Information Measures*, arXiv:2303.12497 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Data-processing inequalities for Sibson mutual information -/

section DataProcessing

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

private lemma parallelComp_id_comp_compProd (μ : Measure X) [SFinite μ]
    (κ₁ : Kernel X Y) [IsSFiniteKernel κ₁] (κ₂ : Kernel Y Z) [IsSFiniteKernel κ₂] :
    (Kernel.id ∥ₖ κ₂) ∘ₘ (μ ⊗ₘ κ₁) = μ ⊗ₘ (κ₂ ∘ₖ κ₁) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.lintegral_compProd (Kernel.measurable_coe _ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comp_apply' κ₂ κ₁ x (measurable_prodMk_left hs)]
  refine lintegral_congr fun y ↦ ?_
  rw [Kernel.parallelComp_apply' hs, Kernel.id_apply,
    lintegral_dirac' x (measurable_measure_prodMk_left hs)]

/-- **Post-processing data-processing inequality for Sibson mutual information**: for any input
probability measure $\mu$ on $X$, Markov kernels $\kappa_1 : X \to Y$ and $\kappa_2 : Y \to Z$,
and extended order $\alpha \in [0, \infty]$,
$I_\alpha(\mu, \kappa_2 \circ \kappa_1) \le I_\alpha(\mu, \kappa_1)$. -/
theorem sibsonMutualInfo_comp_right_le (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] (κ₂ : Kernel Y Z) [IsMarkovKernel κ₂] :
    sibsonMutualInfo α μ (κ₂ ∘ₖ κ₁) ≤ sibsonMutualInfo α μ κ₁ := by
  rw [sibsonMutualInfo_def α μ κ₁]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  have h1 : (Kernel.id ∥ₖ κ₂) ∘ₘ (μ ⊗ₘ κ₁) = μ ⊗ₘ (κ₂ ∘ₖ κ₁) :=
    parallelComp_id_comp_compProd μ κ₁ κ₂
  have h2 : (Kernel.id ∥ₖ κ₂) ∘ₘ (μ.prod Q) = μ.prod (κ₂ ∘ₘ Q) := by
    rw [← Measure.compProd_const, parallelComp_id_comp_compProd, Kernel.comp_const,
      Measure.compProd_const]
  calc
    sibsonMutualInfo α μ (κ₂ ∘ₖ κ₁) ≤ renyiDiv α (μ ⊗ₘ (κ₂ ∘ₖ κ₁)) (μ.prod (κ₂ ∘ₘ Q)) :=
      sibsonMutualInfo_le_of_isProbabilityMeasure α μ (κ₂ ∘ₖ κ₁) (κ₂ ∘ₘ Q)
    _ = renyiDiv α ((Kernel.id ∥ₖ κ₂) ∘ₘ (μ ⊗ₘ κ₁)) ((Kernel.id ∥ₖ κ₂) ∘ₘ (μ.prod Q)) := by
      rw [h1, h2]
    _ ≤ renyiDiv α (μ ⊗ₘ κ₁) (μ.prod Q) :=
      renyiDiv_comp_right_le α (Kernel.id ∥ₖ κ₂)

/-- **Deterministic post-processing data-processing inequality for Sibson mutual information**:
for a measurable map $g : Y \to Z$, $I_\alpha(\mu, g_* \kappa) \le I_\alpha(\mu, \kappa)$. -/
theorem sibsonMutualInfo_map_right_le (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] {g : Y → Z} (hg : Measurable g) :
    sibsonMutualInfo α μ (κ.map g) ≤ sibsonMutualInfo α μ κ := by
  rw [← Kernel.deterministic_comp_eq_map hg κ]
  exact sibsonMutualInfo_comp_right_le α μ κ (Kernel.deterministic g hg)

private lemma parallelComp_disintegrate_comp (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] (η : Kernel Y X) [IsMarkovKernel η]
    (hη : (κ₁ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ₁).map Prod.swap)
    (κ' : Kernel Y Z) [IsMarkovKernel κ'] :
    (η ∥ₖ Kernel.id) ∘ₘ ((κ₁ ∘ₘ μ) ⊗ₘ κ') = μ ⊗ₘ (κ' ∘ₖ κ₁) := by
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _),
    Measure.lintegral_compProd (Kernel.measurable_coe _ (hA.prod hB)),
    Measure.compProd_apply_prod hA hB]
  have hinner : ∀ y : Y,
      ∫⁻ z, (η ∥ₖ Kernel.id) (y, z) (A ×ˢ B) ∂(κ' y) = η y A * κ' y B := fun y ↦ by
    have h1 : ∀ z : Z, (η ∥ₖ Kernel.id) (y, z) (A ×ˢ B) = η y A * B.indicator 1 z := fun z ↦ by
      rw [Kernel.parallelComp_apply, Measure.prod_prod, Kernel.id_apply,
        Measure.dirac_apply' _ hB]
    have hm : Measurable (B.indicator (1 : Z → ℝ≥0∞)) := measurable_const.indicator hB
    rw [lintegral_congr h1, lintegral_const_mul _ hm, lintegral_indicator_one hB]
  rw [lintegral_congr hinner]
  let φ : Y × X → ℝ≥0∞ := (Set.univ ×ˢ A).indicator (fun p ↦ κ' p.1 B)
  have hf1 : Measurable (fun p : Y × X ↦ κ' p.1 B) :=
    (Kernel.measurable_coe κ' hB).comp measurable_fst
  have hf2 : Measurable (fun p : X × Y ↦ κ' p.2 B) :=
    (Kernel.measurable_coe κ' hB).comp measurable_snd
  have hlhs : ∫⁻ y, η y A * κ' y B ∂(κ₁ ∘ₘ μ) = ∫⁻ p, φ p ∂((κ₁ ∘ₘ μ) ⊗ₘ η) := by
    rw [lintegral_indicator (MeasurableSet.univ.prod hA),
      Measure.setLIntegral_compProd hf1 MeasurableSet.univ hA, Measure.restrict_univ]
    refine lintegral_congr fun y ↦ ?_
    dsimp only; rw [setLIntegral_const, mul_comm]
  have hrhs : ∫⁻ p, φ p ∂((μ ⊗ₘ κ₁).map Prod.swap) = ∫⁻ x in A, (κ' ∘ₖ κ₁) x B ∂μ := by
    rw [MeasureTheory.lintegral_map (hf1.indicator (MeasurableSet.univ.prod hA)) measurable_swap]
    have hswap : (fun p : X × Y ↦ φ (Prod.swap p)) =
        (A ×ˢ Set.univ).indicator (fun p : X × Y ↦ κ' p.2 B) := by
      ext ⟨x, y⟩; by_cases hx : x ∈ A <;> simp [φ, hx]
    rw [hswap, lintegral_indicator (hA.prod MeasurableSet.univ),
      Measure.setLIntegral_compProd hf2 hA MeasurableSet.univ]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    rw [Measure.restrict_univ, Kernel.comp_apply' κ' κ₁ x hB]
  rw [hlhs, hη, hrhs]

/-- **Pre-processing data-processing inequality for Sibson mutual information**: when $X$ is a
standard Borel space, for any input probability measure $\mu$ on $X$, Markov kernels
$\kappa_1 : X \to Y$ and $\kappa_2 : Y \to Z$, and $\alpha \in [0, \infty]$,
$I_\alpha(\mu, \kappa_2 \circ \kappa_1) \le I_\alpha(\kappa_1 \circ \mu, \kappa_2)$. -/
theorem sibsonMutualInfo_comp_left_le [StandardBorelSpace X] (α : ℝ≥0∞)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] (κ₂ : Kernel Y Z) [IsMarkovKernel κ₂] :
    sibsonMutualInfo α μ (κ₂ ∘ₖ κ₁) ≤ sibsonMutualInfo α (κ₁ ∘ₘ μ) κ₂ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let ρ : Measure (Y × X) := (μ ⊗ₘ κ₁).map Prod.swap
  let η : Kernel Y X := ρ.condKernel
  have hη : (κ₁ ∘ₘ μ) ⊗ₘ η = ρ := by
    simpa [ρ, Measure.fst_map_swap, Measure.snd_compProd] using ρ.disintegrate η
  rw [sibsonMutualInfo_def α (κ₁ ∘ₘ μ) κ₂]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  have h1 : (η ∥ₖ Kernel.id) ∘ₘ ((κ₁ ∘ₘ μ) ⊗ₘ κ₂) = μ ⊗ₘ (κ₂ ∘ₖ κ₁) :=
    parallelComp_disintegrate_comp μ κ₁ η hη κ₂
  have h2 : (η ∥ₖ Kernel.id) ∘ₘ ((κ₁ ∘ₘ μ).prod Q) = μ.prod Q := by
    rw [← Measure.compProd_const, parallelComp_disintegrate_comp μ κ₁ η hη (Kernel.const Y Q),
      Kernel.const_comp', Measure.compProd_const]
  calc
    sibsonMutualInfo α μ (κ₂ ∘ₖ κ₁) ≤ renyiDiv α (μ ⊗ₘ (κ₂ ∘ₖ κ₁)) (μ.prod Q) :=
      sibsonMutualInfo_le_of_isProbabilityMeasure α μ (κ₂ ∘ₖ κ₁) Q
    _ = renyiDiv α ((η ∥ₖ Kernel.id) ∘ₘ ((κ₁ ∘ₘ μ) ⊗ₘ κ₂))
          ((η ∥ₖ Kernel.id) ∘ₘ ((κ₁ ∘ₘ μ).prod Q)) := by
      rw [h1, h2]
    _ ≤ renyiDiv α ((κ₁ ∘ₘ μ) ⊗ₘ κ₂) ((κ₁ ∘ₘ μ).prod Q) :=
      renyiDiv_comp_right_le α (η ∥ₖ Kernel.id)

end DataProcessing

/-! ### Convexity in the kernel and cardinality bounds -/

section FiniteAlphabetProperties

private lemma rpow_inv_mul_rpow {w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) {α : ℝ} (hα : 0 < α) :
    (w ^ α⁻¹ * u) ^ α = w * u ^ α := by
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) hu, ← Real.rpow_mul hw, inv_mul_cancel₀ hα.ne',
    Real.rpow_one]

private lemma sum_rpow_smul_eq {X : Type*} [Fintype X] {w f : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα : 0 < α) :
    (∑ x : X, w x * (c * f x) ^ α) ^ α⁻¹ = c * (∑ x : X, w x * f x ^ α) ^ α⁻¹ := by
  have hmul : ∑ x : X, w x * (c * f x) ^ α = c ^ α * ∑ x : X, w x * f x ^ α := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.mul_rpow hc (hf x)]; ring
  rw [hmul, Real.mul_rpow (Real.rpow_nonneg hc α)
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (Real.rpow_nonneg (hf x) α)),
    ← Real.rpow_mul hc, mul_inv_cancel₀ hα.ne', Real.rpow_one]

private lemma sum_rpow_eq_zero_add {X : Type*} [Fintype X] {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) {α : ℝ} (hSf : ∑ x : X, f x ^ α = 0) :
    ∑ x : X, (f x + g x) ^ α = ∑ x : X, g x ^ α := by
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) α).1 hSf
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h0 : f x = 0 := by_contra fun hne ↦ absurd (ht x (Finset.mem_univ x))
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf x) (Ne.symm hne)) α).ne'
  simp [h0]

private lemma sum_rpow_rev_minkowski {X : Type*} [Fintype X] {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (∑ x : X, f x ^ α) ^ α⁻¹ + (∑ x : X, g x ^ α) ^ α⁻¹ ≤
      (∑ x : X, (f x + g x) ^ α) ^ α⁻¹ := by
  set Sf := ∑ x : X, f x ^ α; set Sg := ∑ x : X, g x ^ α
  have hSf_nn : 0 ≤ Sf := Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) α
  have hSg_nn : 0 ≤ Sg := Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hg x) α
  rcases hSf_nn.eq_or_lt with hSf0 | hSf_pos
  · rw [sum_rpow_eq_zero_add hf hSf0.symm, ← hSf0, Real.zero_rpow (inv_ne_zero hα₀.ne'), zero_add]
  rcases hSg_nn.eq_or_lt with hSg0 | hSg_pos
  · have h0 := sum_rpow_eq_zero_add hg hSg0.symm (g := f)
    simp_rw [add_comm (g _) (f _)] at h0
    rw [h0, ← hSg0, Real.zero_rpow (inv_ne_zero hα₀.ne'), add_zero]
  set A := Sf ^ α⁻¹; set B := Sg ^ α⁻¹
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hSf_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hSg_pos _
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hpow_eq (S : ℝ) (hS : 0 < S) : (S ^ α⁻¹) ^ α = S := by
    rw [← Real.rpow_mul hS.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
  have hdiv (u : X → ℝ) (C : ℝ) (hu : ∀ x, 0 ≤ u x) (hC : 0 < C) :
      (∑ x : X, u x ^ α) / C ^ α = ∑ x : X, (u x / C) ^ α := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ (Real.div_rpow (hu x) hC.le α).symm
  have hsum_ge : 1 ≤ (∑ x : X, (f x + g x) ^ α) / (A + B) ^ α := calc
    (1 : ℝ) = (A / (A + B)) * (Sf / A ^ α) + (1 - A / (A + B)) * (Sg / B ^ α) := by
          rw [hpow_eq Sf hSf_pos, hpow_eq Sg hSg_pos, div_self hSf_pos.ne',
            div_self hSg_pos.ne', mul_one, mul_one, add_sub_cancel]
    _ = ∑ x : X, (A / (A + B) * (f x / A) ^ α + (1 - A / (A + B)) * (g x / B) ^ α) := by
          rw [hdiv f A hf hA_pos, hdiv g B hg hB_pos, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
    _ ≤ ∑ x : X, ((f x + g x) / (A + B)) ^ α := Finset.sum_le_sum fun x _ ↦ by
          have hcomb : (f x + g x) / (A + B) =
              A / (A + B) * (f x / A) + (1 - A / (A + B)) * (g x / B) := by
            rw [show 1 - A / (A + B) = B / (A + B) by field_simp [hAB_pos.ne']; ring]
            field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
          simpa only [smul_eq_mul, ← hcomb] using (Real.concaveOn_rpow hα₀.le hα₁).2
            (mem_Ici.2 (div_nonneg (hf x) hA_pos.le)) (mem_Ici.2 (div_nonneg (hg x) hB_pos.le))
            (div_nonneg hA_pos.le hAB_pos.le)
            (sub_nonneg.2 (div_le_one_of_le₀ (le_add_of_nonneg_right hB_pos.le) hAB_pos.le))
            (add_sub_cancel (A / (A + B)) 1)
    _ = (∑ x : X, (f x + g x) ^ α) / (A + B) ^ α :=
          (hdiv _ (A + B) (fun x ↦ add_nonneg (hf x) (hg x)) hAB_pos).symm
  exact (by rw [← Real.rpow_mul hAB_pos.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one] :
    A + B = ((A + B) ^ α) ^ α⁻¹).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hAB_pos.le α)
      ((one_le_div (Real.rpow_pos_of_pos hAB_pos α)).1 hsum_ge) (inv_nonneg.2 hα₀.le))

private lemma sibsonPartition_binaryMixtureKernel_term_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (x : X) (y : Y) :
    (binaryMixtureKernel a κ₁ κ₂ x {y}).toReal =
      a * (κ₁ x {y}).toReal + (1 - a) * (κ₂ x {y}).toReal := by
  rw [binaryMixtureKernel_apply, binaryMixtureMeasure_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha₀,
    ENNReal.toReal_ofReal (sub_nonneg.2 ha₁)]

private lemma sibsonPartition_mixture_inner_identities {X : Type*} [Fintype X]
    (w p₁ p₂ : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x)
    {a α : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hα₀ : 0 < α) :
    let f : X → ℝ := fun x ↦ w x ^ α⁻¹ * (a * p₁ x)
    let g : X → ℝ := fun x ↦ w x ^ α⁻¹ * ((1 - a) * p₂ x)
    (∑ x : X, (f x + g x) ^ α) ^ α⁻¹ =
        (∑ x : X, w x * (a * p₁ x + (1 - a) * p₂ x) ^ α) ^ α⁻¹ ∧
      (∑ x : X, f x ^ α) ^ α⁻¹ = a * (∑ x : X, w x * p₁ x ^ α) ^ α⁻¹ ∧
      (∑ x : X, g x ^ α) ^ α⁻¹ = (1 - a) * (∑ x : X, w x * p₂ x ^ α) ^ α⁻¹ := by
  intro f g
  have hfg : ∑ x : X, (f x + g x) ^ α = ∑ x : X, w x * (a * p₁ x + (1 - a) * p₂ x) ^ α := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show f x + g x = w x ^ α⁻¹ * (a * p₁ x + (1 - a) * p₂ x) by dsimp [f, g]; ring]
    exact rpow_inv_mul_rpow (hw x)
      (add_nonneg (mul_nonneg ha₀ (hp₁ x)) (mul_nonneg (sub_nonneg.2 ha₁) (hp₂ x))) hα₀
  have hf : ∑ x : X, f x ^ α = ∑ x : X, w x * (a * p₁ x) ^ α :=
    Finset.sum_congr rfl fun x _ ↦ rpow_inv_mul_rpow (hw x) (mul_nonneg ha₀ (hp₁ x)) hα₀
  have hg : ∑ x : X, g x ^ α = ∑ x : X, w x * ((1 - a) * p₂ x) ^ α :=
    Finset.sum_congr rfl fun x _ ↦
      rpow_inv_mul_rpow (hw x) (mul_nonneg (sub_nonneg.2 ha₁) (hp₂ x)) hα₀
  exact ⟨congrArg (· ^ α⁻¹) hfg,
    by rw [hf, sum_rpow_smul_eq hw hp₁ ha₀ hα₀],
    by rw [hg, sum_rpow_smul_eq hw hp₂ (sub_nonneg.2 ha₁) hα₀]⟩

private lemma sibsonPartition_mixture_inner_le {X : Type*} [Fintype X]
    (w p₁ p₂ : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x)
    {a α : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hα : 1 ≤ α) :
    (∑ x : X, w x * (a * p₁ x + (1 - a) * p₂ x) ^ α) ^ α⁻¹ ≤
      a * (∑ x : X, w x * p₁ x ^ α) ^ α⁻¹ + (1 - a) * (∑ x : X, w x * p₂ x ^ α) ^ α⁻¹ := by
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  obtain ⟨hfg, hf, hg⟩ := sibsonPartition_mixture_inner_identities w p₁ p₂ hw hp₁ hp₂ ha₀ ha₁ hα₀
  have hlp := Real.Lp_add_le_of_nonneg Finset.univ
    (f := fun x ↦ w x ^ α⁻¹ * (a * p₁ x)) (g := fun x ↦ w x ^ α⁻¹ * ((1 - a) * p₂ x)) hα
    (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (hw x) _) (mul_nonneg ha₀ (hp₁ x)))
    (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (hw x) _) (mul_nonneg (sub_nonneg.2 ha₁) (hp₂ x)))
  rwa [one_div, hfg, hf, hg] at hlp

private lemma le_sibsonPartition_mixture_inner {X : Type*} [Fintype X]
    (w p₁ p₂ : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x)
    {a α : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    a * (∑ x : X, w x * p₁ x ^ α) ^ α⁻¹ + (1 - a) * (∑ x : X, w x * p₂ x ^ α) ^ α⁻¹ ≤
      (∑ x : X, w x * (a * p₁ x + (1 - a) * p₂ x) ^ α) ^ α⁻¹ := by
  obtain ⟨hfg, hf, hg⟩ := sibsonPartition_mixture_inner_identities w p₁ p₂ hw hp₁ hp₂ ha₀ ha₁ hα₀
  have hrev := sum_rpow_rev_minkowski
    (f := fun x ↦ w x ^ α⁻¹ * (a * p₁ x)) (g := fun x ↦ w x ^ α⁻¹ * ((1 - a) * p₂ x))
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (hw x) _) (mul_nonneg ha₀ (hp₁ x)))
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (hw x) _) (mul_nonneg (sub_nonneg.2 ha₁) (hp₂ x)))
    hα₀ hα₁
  rwa [hfg, hf, hg] at hrev

/-- **Convexity of the Sibson partition function ($1 \le \alpha$)**: on finite spaces, for
$1 \le \alpha$ and $a \in [0, 1]$,
$Z_\alpha(\mu, a \kappa_1 + (1 - a) \kappa_2) \le
  a Z_\alpha(\mu, \kappa_1) + (1 - a) Z_\alpha(\mu, \kappa_2)$. -/
theorem sibsonPartition_binaryMixtureKernel_le {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (μ : Measure X)
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {a α : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hα : 1 ≤ α) :
    sibsonPartition α μ (binaryMixtureKernel a κ₁ κ₂) ≤
      a * sibsonPartition α μ κ₁ + (1 - a) * sibsonPartition α μ κ₂ := by
  simp_rw [sibsonPartition_def, sibsonPartition_binaryMixtureKernel_term_eq a ha₀ ha₁ κ₁ κ₂]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ ↦ sibsonPartition_mixture_inner_le
    (fun x ↦ (μ {x}).toReal) (fun x ↦ (κ₁ x {y}).toReal) (fun x ↦ (κ₂ x {y}).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) ha₀ ha₁ hα

/-- **Concavity of the Sibson partition function ($0 < \alpha \le 1$)**: on finite spaces, for
$0 < \alpha \le 1$ and $a \in [0, 1]$,
$a Z_\alpha(\mu, \kappa_1) + (1 - a) Z_\alpha(\mu, \kappa_2) \le
  Z_\alpha(\mu, a \kappa_1 + (1 - a) \kappa_2)$. -/
theorem le_sibsonPartition_binaryMixtureKernel {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (μ : Measure X)
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {a α : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    a * sibsonPartition α μ κ₁ + (1 - a) * sibsonPartition α μ κ₂ ≤
      sibsonPartition α μ (binaryMixtureKernel a κ₁ κ₂) := by
  simp_rw [sibsonPartition_def, sibsonPartition_binaryMixtureKernel_term_eq a ha₀ ha₁ κ₁ κ₂]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ ↦ le_sibsonPartition_mixture_inner
    (fun x ↦ (μ {x}).toReal) (fun x ↦ (κ₁ x {y}).toReal) (fun x ↦ (κ₂ x {y}).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) ha₀ ha₁ hα₀ hα₁

private lemma exp_sibsonMutualInfo_eq_partition {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    Real.exp ((α - 1) / α * (sibsonMutualInfo (ENNReal.ofReal α) μ κ).toReal) =
      sibsonPartition α μ κ := by
  have hZ_pos : 0 < sibsonPartition α μ κ := sibsonPartition_pos α μ κ
  have hw1 : ∑ x : X, (μ {x}).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have hsum_joint : ∑ y : Y, ∑ x : X, (μ {x}).toReal * (κ x {y}).toReal = 1 := by
    have hκ1 : ∀ x : X, ∑ y : Y, (κ x {y}).toReal = 1 := fun x ↦ by
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, sum_measure_singleton,
        Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hκ1, mul_one, hw1]
  have hnn : 0 ≤ α / (α - 1) * Real.log (sibsonPartition α μ κ) := by
    have hsum_nn (y : Y) : 0 ≤ ∑ x : X, (μ {x}).toReal * (κ x {y}).toReal :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hle1 : sibsonPartition α μ κ ≤ 1 := by
        rw [sibsonPartition_def, ← hsum_joint]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hc := (Real.concaveOn_rpow hα₀.le hlt.le).le_map_sum
          (p := fun x ↦ (κ x {y}).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) hw1
          (fun _ _ ↦ Set.mem_Ici.2 ENNReal.toReal_nonneg)
        have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
          (by simpa only [smul_eq_mul] using hc) (inv_nonneg.2 hα₀.le)
        rwa [← Real.rpow_mul (hsum_nn y), mul_inv_cancel₀ hα₀.ne', Real.rpow_one] at hr
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hlt.le))
        (Real.log_nonpos hZ_pos.le hle1)
    · have hge1 : 1 ≤ sibsonPartition α μ κ := by
        rw [sibsonPartition_def, ← hsum_joint]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hc := (convexOn_rpow hgt.le).map_sum_le
          (p := fun x ↦ (κ x {y}).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) hw1
          (fun _ _ ↦ Set.mem_Ici.2 ENNReal.toReal_nonneg)
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hsum_nn y) α)
          (by simpa only [smul_eq_mul] using hc) (inv_nonneg.2 hα₀.le)
        rwa [← Real.rpow_mul (hsum_nn y), mul_inv_cancel₀ hα₀.ne', Real.rpow_one] at hr
      exact mul_nonneg (div_nonneg hα₀.le (sub_nonneg.2 hgt.le)) (Real.log_nonneg hge1)
  rw [sibsonMutualInfo_ofReal_eq μ κ hα₀ hα₁, ENNReal.toReal_ofReal hnn,
    show (α - 1) / α * (α / (α - 1) * Real.log (sibsonPartition α μ κ)) =
      Real.log (sibsonPartition α μ κ) by field_simp [hα₀.ne', sub_ne_zero.2 hα₁],
    Real.exp_log hZ_pos]

/-- **Convexity of exponentiated Sibson mutual information in the channel kernel**: on finite
measurable singleton spaces, for fixed $\mu$ and $\alpha \in (0, 1) \cup (1, \infty)$,
$\kappa \mapsto (\alpha - 1)^{-1} \exp(\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa))$
is convex under binary mixtures of Markov kernels. -/
theorem exp_sibsonMutualInfo_convex_in_kernel {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ₁ κ₂ : Kernel X Y)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {a α : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    (α - 1)⁻¹ * Real.exp ((α - 1) / α *
        (sibsonMutualInfo (ENNReal.ofReal α) μ (binaryMixtureKernel a κ₁ κ₂)).toReal) ≤
      a * ((α - 1)⁻¹ * Real.exp ((α - 1) / α *
        (sibsonMutualInfo (ENNReal.ofReal α) μ κ₁).toReal)) +
      (1 - a) * ((α - 1)⁻¹ * Real.exp ((α - 1) / α *
        (sibsonMutualInfo (ENNReal.ofReal α) μ κ₂).toReal)) := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  have hm := isMarkovKernel_binaryMixtureKernel ha₀ ha₁ κ₁ κ₂
  rw [exp_sibsonMutualInfo_eq_partition μ (binaryMixtureKernel a κ₁ κ₂) hα₀ hα₁,
    exp_sibsonMutualInfo_eq_partition μ κ₁ hα₀ hα₁,
    exp_sibsonMutualInfo_eq_partition μ κ₂ hα₀ hα₁]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · exact (mul_le_mul_of_nonpos_left
      (le_sibsonPartition_binaryMixtureKernel μ κ₁ κ₂ ha₀ ha₁ hα₀ hlt.le)
      (inv_lt_zero.2 (sub_lt_zero.2 hlt)).le).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left
      (sibsonPartition_binaryMixtureKernel_le μ κ₁ κ₂ ha₀ ha₁ hgt.le)
      (inv_pos.2 (sub_pos.2 hgt)).le).trans_eq (by ring)

private lemma isProbabilityMeasure_inv_card_smul_sum_dirac {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [Nonempty Ω] :
    IsProbabilityMeasure
      ((Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.sum (Measure.dirac : Ω → Measure Ω)) :=
  ⟨by
    simp only [_root_.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, tsum_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

private lemma sibsonMutualInfo_le_log_card_of_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] (Q : Measure Y) [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 0 < n)
    (hle : ∀ ⦃s : Set Y⦄, MeasurableSet s → ∀ x : X, κ x s ≤ (n : ℝ≥0∞) * Q s) :
    sibsonMutualInfo α μ κ ≤ ENNReal.ofReal (Real.log n) := by
  have hmax : maxDiv (μ ⊗ₘ κ) (μ.prod Q) ≤ ENNReal.ofReal (Real.log n) := by
    rw [maxDiv_le_ofReal_iff (Real.log_nonneg (Nat.one_le_cast.2 hn)),
      Real.exp_log (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast, Measure.le_iff]
    intro E hE
    rw [Measure.compProd_apply hE, _root_.smul_apply, smul_eq_mul, Measure.prod_apply hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    exact lintegral_mono fun x ↦ hle (measurable_prodMk_left hE) x
  exact (sibsonMutualInfo_mono μ κ le_top).trans
    ((sibsonMutualInfo_le_of_isProbabilityMeasure ∞ μ κ Q).trans (by simpa [renyiDiv_top]))

/-- **Output alphabet-cardinality upper bound**: for any probability measure $\mu$ on $X$, Markov
kernel $\kappa : X \to Y$ into a finite nonempty measurable space $Y$, and extended order
$\alpha \in [0, \infty]$, $I_\alpha(\mu, \kappa) \le \log |Y|$. -/
theorem sibsonMutualInfo_le_log_card_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype Y] [Nonempty Y] (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    sibsonMutualInfo α μ κ ≤ ENNReal.ofReal (Real.log (Fintype.card Y)) := by
  let U : Measure Y := (Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.sum Measure.dirac
  have hU : IsProbabilityMeasure U := isProbabilityMeasure_inv_card_smul_sum_dirac
  refine sibsonMutualInfo_le_log_card_of_le α μ κ U Fintype.card_pos fun s hs x ↦ ?_
  by_cases hne : s.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hsum : 1 ≤ (Measure.sum (Measure.dirac : Y → Measure Y)) s := by
      rw [Measure.sum_apply _ hs]
      exact (by rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hy₀, Pi.one_apply] :
        (1 : ℝ≥0∞) = _).trans_le (le_tsum _ y₀)
    have hUeq : (Fintype.card Y : ℝ≥0∞) * U s =
        (Measure.sum (Measure.dirac : Y → Measure Y)) s := by
      simp only [U, _root_.smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    exact ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans (hUeq ▸ hsum)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le

/-- **Input alphabet-cardinality upper bound**: for any probability measure $\mu$ on a finite
nonempty measurable space $X$, Markov kernel $\kappa : X \to Y$, and extended order
$\alpha \in [0, \infty]$, $I_\alpha(\mu, \kappa) \le \log |X|$. -/
theorem sibsonMutualInfo_le_log_card_left {X Y : Type*} [MeasurableSpace X] [Fintype X]
    [Nonempty X] [MeasurableSpace Y] (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    sibsonMutualInfo α μ κ ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
  let U : Measure X := (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.sum Measure.dirac
  have hU : IsProbabilityMeasure U := isProbabilityMeasure_inv_card_smul_sum_dirac
  refine sibsonMutualInfo_le_log_card_of_le α μ κ (κ ∘ₘ U) Fintype.card_pos fun s hs x ↦ ?_
  rw [Measure.bind_apply hs κ.aemeasurable]
  simp only [U, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul, lintegral_sum_measure]
  simp_rw [lintegral_dirac' _ (κ.measurable_coe hs)]
  exact le_tsum (fun a ↦ κ a s) x

/-- **Symmetric alphabet-cardinality upper bound**: on finite nonempty measurable spaces $X$ and
$Y$, $I_\alpha(\mu, \kappa) \le \min(\log |X|, \log |Y|)$ for all $\alpha \in [0, \infty]$. -/
theorem sibsonMutualInfo_le_min_log_card {X Y : Type*} [MeasurableSpace X] [Fintype X]
    [Nonempty X] [MeasurableSpace Y] [Fintype Y] [Nonempty Y] (α : ℝ≥0∞)
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    sibsonMutualInfo α μ κ ≤
      min (ENNReal.ofReal (Real.log (Fintype.card X)))
        (ENNReal.ofReal (Real.log (Fintype.card Y))) :=
  le_min (sibsonMutualInfo_le_log_card_left α μ κ) (sibsonMutualInfo_le_log_card_right α μ κ)

end FiniteAlphabetProperties

/-! ### Sibson–Hölder event-probability bound ($\alpha > 1$) -/

section SibsonEventBound

/-- **Sibson–Hölder joint-event probability bound ($\alpha > 1$)**: if $\alpha > 1$ and
$I_\alpha(\mu, \kappa) < \infty$, then for every measurable event $E \subseteq X \times Y$,
$(\mu \otimes \kappa)(E) \le
  (\mathrm{ess\,sup}_{\kappa \circ \mu}\, y \mapsto
    \mu(\{x \mid (x, y) \in E\}))^{(\alpha - 1)/\alpha}
  \exp\left(\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa)\right)$. -/
theorem measure_compProd_le_essSup_mul_exp_sibsonMutualInfo {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {α : ℝ} (hα : 1 < α) (hfin : sibsonMutualInfo (ENNReal.ofReal α) μ κ ≠ ∞)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ ⊗ₘ κ) E ≤
      (essSup (fun y ↦ μ {x | (x, y) ∈ E}) (κ ∘ₘ μ)) ^ ((α - 1) / α) *
        ENNReal.ofReal (Real.exp ((α - 1) / α *
          (sibsonMutualInfo (ENNReal.ofReal α) μ κ).toReal)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : (α - 1) / α > 0 := div_pos (sub_pos.2 hα) hα₀
  let M : ℝ≥0∞ := essSup (fun y ↦ μ {x | (x, y) ∈ E}) (κ ∘ₘ μ)
  let B : Set Y := {y | μ {x | (x, y) ∈ E} ≤ M}
  have hB : MeasurableSet B := (measurable_measure_prodMk_right hE) measurableSet_Iic
  have hBc_null : (κ ∘ₘ μ) Bᶜ = 0 := ae_iff.1 (ENNReal.ae_le_essSup _)
  let E' : Set (X × Y) := E ∩ Prod.snd ⁻¹' B
  have hE' : MeasurableSet E' := hE.inter (measurable_snd hB)
  have hE_eq : (μ ⊗ₘ κ) E = (μ ⊗ₘ κ) E' := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : E ⊆ E' ∪ Prod.snd ⁻¹' Bᶜ := fun p hp ↦
      if hpB : p.2 ∈ B then Or.inl ⟨hp, hpB⟩ else Or.inr hpB
    have hnull : (μ ⊗ₘ κ) (Prod.snd ⁻¹' Bᶜ) = 0 := by
      rw [← Measure.snd_apply hB.compl, Measure.snd_compProd, hBc_null]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  have hQ_bound : ∀ (Q : Measure Y), IsProbabilityMeasure Q →
      renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q) < ∞ →
      (μ ⊗ₘ κ) E ≤ M ^ ((α - 1) / α) * ENNReal.ofReal (Real.exp ((α - 1) / α *
          (renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q)).toReal)) := by
    intro Q hQ hd_lt
    have : IsProbabilityMeasure Q := hQ
    let d : ℝ≥0∞ := renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q)
    have hα_ne1 : ENNReal.ofReal α ≠ 1 := fun h ↦
      hα.ne' (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
    have hhell_eq : hellingerIntegral α (μ ⊗ₘ κ) (μ.prod Q) =
        ENNReal.ofReal (Real.exp ((α - 1) * d.toReal)) := by
      have hexp := exp_mul_renyiDiv (μ := μ ⊗ₘ κ) (ν := μ.prod Q)
        (ENNReal.ofReal_pos.2 hα₀).ne' hα_ne1 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα₀.le] at hexp
      have hcoe : (d : EReal) = (d.toReal : EReal) := (EReal.coe_ennreal_toReal hd_lt.ne).symm
      rw [← hexp, show d = renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q) from rfl, hcoe,
        ← EReal.coe_mul, EReal.exp_coe]
    have hac : (μ ⊗ₘ κ) ≪ μ.prod Q := by
      by_contra hnac
      have htop := hellingerIntegral_of_one_lt_of_not_ac hα hnac
      rw [hhell_eq] at htop; exact ENNReal.ofReal_ne_top htop
    have hprod_le : (μ.prod Q) E' ≤ M := by
      rw [Measure.prod_apply_symm hE']
      refine (lintegral_mono fun y ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      by_cases hy : y ∈ B
      · exact (measure_mono (Set.preimage_mono Set.inter_subset_left)).trans hy
      · have hempty : (fun x ↦ (x, y)) ⁻¹' E' = ∅ := by ext x; simp [E', hy]
        rw [hempty, measure_empty]; exact zero_le
    have hpow_le : ((μ ⊗ₘ κ) E) ^ α ≤
        M ^ (α - 1) * ENNReal.ofReal (Real.exp ((α - 1) * d.toReal)) := by
      rw [hE_eq, ← hhell_eq]
      exact (measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hac hE').trans
        (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hprod_le (sub_nonneg.2 hα.le)) zero_le)
    have hrpow := ENNReal.rpow_le_rpow hpow_le (inv_nonneg.2 hα₀.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le), ← ENNReal.rpow_mul,
      ← div_eq_mul_inv, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (inv_nonneg.2 hα₀.le),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      show (α - 1) * d.toReal * α⁻¹ = (α - 1) / α * d.toReal by ring] at hrpow
  let I := sibsonMutualInfo (ENNReal.ofReal α) μ κ
  have hM_top : M ≠ ∞ :=
    ((essSup_le_of_ae_le 1 (ae_of_all _ fun _ ↦ prob_le_one)).trans_lt ENNReal.one_lt_top).ne
  have hreal : ∀ ε : ℝ, 0 < ε →
      ((μ ⊗ₘ κ) E).toReal ≤ M.toReal ^ ((α - 1) / α) *
        Real.exp ((α - 1) / α * (I.toReal + ε)) := by
    intro ε hε
    have hlt : sibsonMutualInfo (ENNReal.ofReal α) μ κ < ENNReal.ofReal (I.toReal + ε) := by
      conv_lhs => rw [show sibsonMutualInfo (ENNReal.ofReal α) μ κ = ENNReal.ofReal I.toReal from
        (ENNReal.ofReal_toReal hfin).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := I)])).2
        (lt_add_of_pos_right _ hε)
    rw [sibsonMutualInfo_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_lt⟩ := hlt
    have hbd_real := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα₁.le hM_top) ENNReal.ofReal_ne_top)
      (hQ_bound Q hQ (hQ_lt.trans ENNReal.ofReal_lt_top))
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hbd_real
    have hd_le : (renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q)).toReal ≤ I.toReal + ε := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_lt.le
      rwa [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := I)])] at h
    exact hbd_real.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd_le hα₁.le))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hreal0 : ((μ ⊗ₘ κ) E).toReal ≤
      M.toReal ^ ((α - 1) / α) * Real.exp ((α - 1) / α * I.toReal) := by
    have hcont : Continuous (fun ε : ℝ ↦
        M.toReal ^ ((α - 1) / α) * Real.exp ((α - 1) / α * (I.toReal + ε))) := by fun_prop
    have htend : Filter.Tendsto
        (fun ε : ℝ ↦ M.toReal ^ ((α - 1) / α) * Real.exp ((α - 1) / α * (I.toReal + ε)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (M.toReal ^ ((α - 1) / α) * Real.exp ((α - 1) / α * I.toReal))) := by
      simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hreal)
  change (μ ⊗ₘ κ) E ≤ M ^ ((α - 1) / α) * ENNReal.ofReal (Real.exp ((α - 1) / α * I.toReal))
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal hM_top,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₁.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal0

/-- **Real-valued Sibson–Hölder joint-event probability bound ($\alpha > 1$)**: under the
hypotheses of `measure_compProd_le_essSup_mul_exp_sibsonMutualInfo`,
$(\mu \otimes \kappa).\mathrm{real}(E) \le
  (\mathrm{ess\,sup}_{\kappa \circ \mu}\, y \mapsto
    \mu(\{x \mid (x, y) \in E\}))^{(\alpha - 1)/\alpha}
  \exp\left(\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa)\right)$. -/
theorem measureReal_compProd_le_essSup_mul_exp_sibsonMutualInfo {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {α : ℝ} (hα : 1 < α) (hfin : sibsonMutualInfo (ENNReal.ofReal α) μ κ ≠ ∞)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ ⊗ₘ κ).real E ≤
      (essSup (fun y ↦ μ {x | (x, y) ∈ E}) (κ ∘ₘ μ)).toReal ^ ((α - 1) / α) *
        Real.exp ((α - 1) / α * (sibsonMutualInfo (ENNReal.ofReal α) μ κ).toReal) := by
  have hM_top : essSup (fun y ↦ μ {x | (x, y) ∈ E}) (κ ∘ₘ μ) ≠ ∞ :=
    ((essSup_le_of_ae_le 1 (ae_of_all _ fun _ ↦ prob_le_one)).trans_lt ENNReal.one_lt_top).ne
  have hα₁ : 0 ≤ (α - 1) / α := div_nonneg (sub_nonneg.2 hα.le) (zero_lt_one.trans hα).le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα₁ hM_top) ENNReal.ofReal_ne_top)
    (measure_compProd_le_essSup_mul_exp_sibsonMutualInfo μ κ hα hfin hE)
  simpa [measureReal_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

end SibsonEventBound

/-! ### Conditional Sibson mutual information $I_\alpha^{Y \mid Z}(X, Y \mid Z)$ -/

section ConditionalSibson

variable {Z X Y Y' : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Y']

/-- **Conditional Sibson mutual information** $I_\alpha^{Y \mid Z}(X, Y \mid Z)$ of extended order
$\alpha \in [0, \infty]$, defined as
$\inf_{Q_{Y \mid Z}} D_\alpha((\mu_Z \otimes \kappa_X) \otimes \kappa_{XY} \Vert
  (\mu_Z \otimes \kappa_X) \otimes (Q_{Y \mid Z} \circ \mathrm{fst}))$
over Markov kernels $Q_{Y \mid Z} : Z \to Y$. -/
noncomputable def condSibsonMutualInfo (α : ℝ≥0∞) (μZ : Measure Z) (κX : Kernel Z X)
    (κXY : Kernel (Z × X) Y) : ℝ≥0∞ :=
  sInf ((fun Q : Kernel Z Y ↦
    renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ κXY)
      ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst))) ''
    {Q : Kernel Z Y | IsMarkovKernel Q})

/-- Definitional unfolding of `condSibsonMutualInfo`. -/
theorem condSibsonMutualInfo_def (α : ℝ≥0∞) (μZ : Measure Z) (κX : Kernel Z X)
    (κXY : Kernel (Z × X) Y) :
    condSibsonMutualInfo α μZ κX κXY =
      sInf ((fun Q : Kernel Z Y ↦
        renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ κXY)
          ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst))) ''
        {Q : Kernel Z Y | IsMarkovKernel Q}) :=
  (rfl)

/-- Every candidate Markov kernel $Q : Z \to Y$ upper-bounds `condSibsonMutualInfo`. -/
theorem condSibsonMutualInfo_le_of_isMarkovKernel (α : ℝ≥0∞) (μZ : Measure Z) (κX : Kernel Z X)
    (κXY : Kernel (Z × X) Y) (Q : Kernel Z Y) [IsMarkovKernel Q] :
    condSibsonMutualInfo α μZ κX κXY ≤
      renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ κXY)
        ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) :=
  sInf_le ⟨Q, ‹IsMarkovKernel Q›, rfl⟩

/-- **Order monotonicity of conditional Sibson mutual information**: $\alpha \mapsto
I_\alpha^{Y \mid Z}(X, Y \mid Z)$ is monotone on $[0, \infty]$. -/
theorem condSibsonMutualInfo_mono (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY] :
    Monotone (fun α : ℝ≥0∞ ↦ condSibsonMutualInfo α μZ κX κXY) := by
  intro α β hαβ
  dsimp only
  rw [condSibsonMutualInfo_def β]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsMarkovKernel Q := hQ
  dsimp only
  exact (condSibsonMutualInfo_le_of_isMarkovKernel α μZ κX κXY Q).trans
    (renyiDiv_le_renyiDiv hαβ)

/-- Conditioning reduces Sibson mutual information:
$I_\alpha^{Y \mid Z}(X, Y \mid Z) \le I_\alpha(\mu_Z \otimes \kappa_X, \kappa_{XY})$. -/
theorem condSibsonMutualInfo_le_sibsonMutualInfo (α : ℝ≥0∞) (μZ : Measure Z) (κX : Kernel Z X)
    (κXY : Kernel (Z × X) Y) :
    condSibsonMutualInfo α μZ κX κXY ≤ sibsonMutualInfo α (μZ ⊗ₘ κX) κXY := by
  rw [sibsonMutualInfo_def]
  refine le_sInf ?_
  rintro _ ⟨Q₀, hQ₀, rfl⟩
  have : IsProbabilityMeasure Q₀ := hQ₀
  have hcomap : (Kernel.const Z Q₀).comap Prod.fst measurable_fst = Kernel.const (Z × X) Q₀ := rfl
  calc
    condSibsonMutualInfo α μZ κX κXY
        ≤ renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ κXY)
            ((μZ ⊗ₘ κX) ⊗ₘ ((Kernel.const Z Q₀).comap Prod.fst measurable_fst)) :=
      condSibsonMutualInfo_le_of_isMarkovKernel α μZ κX κXY (Kernel.const Z Q₀)
    _ = renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ κXY) ((μZ ⊗ₘ κX).prod Q₀) := by
      rw [hcomap, Measure.compProd_const]

/-- Conditional independence $Y \perp X \mid Z$ implies vanishing conditional Sibson mutual
information across all $\alpha \in [0, \infty]$. -/
theorem condSibsonMutualInfo_eq_zero_of_eq_comap (α : ℝ≥0∞) (μZ : Measure Z)
    [IsProbabilityMeasure μZ] (κX : Kernel Z X) [IsMarkovKernel κX]
    (κ₀ : Kernel Z Y) [IsMarkovKernel κ₀] :
    condSibsonMutualInfo α μZ κX (κ₀.comap Prod.fst measurable_fst) = 0 :=
  le_antisymm
    ((condSibsonMutualInfo_le_of_isMarkovKernel α μZ κX
      (κ₀.comap Prod.fst measurable_fst) κ₀).trans_eq (by rw [renyiDiv_self]))
    zero_le

/-- **Post-processing data-processing inequality for conditional Sibson mutual information**: for
any Markov kernel $\kappa' : Y \to Y'$,
$I_\alpha^{Y' \mid Z}(X, Y' \mid Z) \le I_\alpha^{Y \mid Z}(X, Y \mid Z)$. -/
theorem condSibsonMutualInfo_comp_right_le (α : ℝ≥0∞) (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY]
    (κ' : Kernel Y Y') [IsMarkovKernel κ'] :
    condSibsonMutualInfo α μZ κX (κ' ∘ₖ κXY) ≤ condSibsonMutualInfo α μZ κX κXY := by
  rw [condSibsonMutualInfo_def α μZ κX κXY]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsMarkovKernel Q := hQ
  dsimp only
  have h1 : (Kernel.id ∥ₖ κ') ∘ₘ ((μZ ⊗ₘ κX) ⊗ₘ κXY) = (μZ ⊗ₘ κX) ⊗ₘ (κ' ∘ₖ κXY) :=
    parallelComp_id_comp_compProd (μZ ⊗ₘ κX) κXY κ'
  have hcomap : (κ' ∘ₖ Q).comap Prod.fst (measurable_fst : Measurable (Prod.fst : Z × X → Z)) =
      κ' ∘ₖ (Q.comap Prod.fst (measurable_fst : Measurable (Prod.fst : Z × X → Z))) := by
    ext p s _; rfl
  have h2 : (Kernel.id ∥ₖ κ') ∘ₘ ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) =
      (μZ ⊗ₘ κX) ⊗ₘ ((κ' ∘ₖ Q).comap Prod.fst measurable_fst) := by
    rw [parallelComp_id_comp_compProd, hcomap]
  calc
    condSibsonMutualInfo α μZ κX (κ' ∘ₖ κXY)
        ≤ renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ (κ' ∘ₖ κXY))
            ((μZ ⊗ₘ κX) ⊗ₘ ((κ' ∘ₖ Q).comap Prod.fst measurable_fst)) :=
      condSibsonMutualInfo_le_of_isMarkovKernel α μZ κX (κ' ∘ₖ κXY) (κ' ∘ₖ Q)
    _ = renyiDiv α ((Kernel.id ∥ₖ κ') ∘ₘ ((μZ ⊗ₘ κX) ⊗ₘ κXY))
          ((Kernel.id ∥ₖ κ') ∘ₘ ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst))) := by
      rw [h1, h2]
    _ ≤ renyiDiv α ((μZ ⊗ₘ κX) ⊗ₘ κXY)
          ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) :=
      renyiDiv_comp_right_le α (Kernel.id ∥ₖ κ')

/-- **Deterministic post-processing for conditional Sibson mutual information**: for a measurable
map $g : Y \to Y'$,
$I_\alpha^{Y' \mid Z}(X, Y' \mid Z) \le I_\alpha^{Y \mid Z}(X, Y \mid Z)$. -/
theorem condSibsonMutualInfo_map_right_le (α : ℝ≥0∞) (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY]
    {g : Y → Y'} (hg : Measurable g) :
    condSibsonMutualInfo α μZ κX (κXY.map g) ≤ condSibsonMutualInfo α μZ κX κXY := by
  rw [← Kernel.deterministic_comp_eq_map hg κXY]
  exact condSibsonMutualInfo_comp_right_le α μZ κX κXY (Kernel.deterministic g hg)

private lemma map_compProd_comap_fst (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (Q : Kernel Z Y) [IsMarkovKernel Q] :
    ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)).map
        (fun p : (Z × X) × Y ↦ (p.1.1, p.2)) = μZ ⊗ₘ Q := by
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  have hpre : (fun p : (Z × X) × Y ↦ (p.1.1, p.2)) ⁻¹' (s ×ˢ t) = (s ×ˢ Set.univ) ×ˢ t := by
    ext ⟨⟨z, x⟩, y⟩; simp
  rw [Measure.map_apply (measurable_fst.fst.prodMk measurable_snd) (hs.prod ht), hpre,
    Measure.compProd_apply_prod (hs.prod .univ) ht, Measure.compProd_apply_prod hs ht,
    Measure.setLIntegral_compProd (Kernel.measurable_coe _ ht) hs .univ]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  change ∫⁻ _ in Set.univ, Q z t ∂κX z = Q z t
  simp [Measure.restrict_univ, measure_univ]

private lemma map_compProd_compProd_snd (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY] :
    ((μZ ⊗ₘ κX) ⊗ₘ κXY).map (fun p : (Z × X) × Y ↦ (p.1.1, p.2)) =
      μZ ⊗ₘ Kernel.snd (κX ⊗ₖ κXY) := by
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  have hpre : (fun p : (Z × X) × Y ↦ (p.1.1, p.2)) ⁻¹' (s ×ˢ t) = (s ×ˢ Set.univ) ×ˢ t := by
    ext ⟨⟨z, x⟩, y⟩; simp
  rw [Measure.map_apply (measurable_fst.fst.prodMk measurable_snd) (hs.prod ht), hpre,
    Measure.compProd_apply_prod (hs.prod .univ) ht, Measure.compProd_apply_prod hs ht,
    Measure.setLIntegral_compProd (Kernel.measurable_coe κXY ht) hs .univ]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [Kernel.snd_apply' _ _ ht, Kernel.compProd_apply (measurable_snd ht), Measure.restrict_univ]
  rfl

private lemma fitLaw_compProd_comap_fst (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (Q Qstar : Kernel Z Y)
    [IsMarkovKernel Q] [IsMarkovKernel Qstar] (hac : μZ ⊗ₘ Qstar ≪ μZ ⊗ₘ Q) :
    ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)).fitLaw
        (fun p : (Z × X) × Y ↦ (p.1.1, p.2)) (μZ ⊗ₘ Qstar) =
      (μZ ⊗ₘ κX) ⊗ₘ (Qstar.comap Prod.fst measurable_fst) := by
  let f : (Z × X) × Y → Z × Y := fun p ↦ (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  have : IsFiniteMeasure (((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)).fitLaw f
      (μZ ⊗ₘ Qstar)) := Measure.isFiniteMeasure_fitLaw hf
  symm
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [Measure.fitLaw_def, map_compProd_comap_fst μZ κX Q,
    withDensity_apply _ (hA.prod hB), Measure.compProd_apply_prod hA hB]
  change ∫⁻ a : Z × X in A, Qstar a.1 B ∂(μZ ⊗ₘ κX) =
    ∫⁻ a : (Z × X) × Y in A ×ˢ B, ((μZ ⊗ₘ Qstar).rnDeriv (μZ ⊗ₘ Q) ∘ f) a ∂
      ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst))
  rw [Measure.setLIntegral_compProd ((Measure.measurable_rnDeriv _ _).comp hf) hA hB]
  let g : Z × Y → ℝ≥0∞ := (μZ ⊗ₘ Qstar).rnDeriv (μZ ⊗ₘ Q)
  let h₁ : Z → ℝ≥0∞ := fun z ↦ Qstar z B
  let h₂ : Z → ℝ≥0∞ := fun z ↦ ∫⁻ y in B, g (z, y) ∂(Q z)
  have hh₁ : Measurable h₁ := Kernel.measurable_coe Qstar hB
  have hh₂ : Measurable h₂ := by
    have heq : (Function.uncurry fun (z : Z) (y : Y) ↦ B.indicator (fun y' ↦ g (z, y')) y) =
        (Set.univ ×ˢ B).indicator g := by
      ext ⟨z, y⟩; by_cases hy : y ∈ B <;> simp [hy]
    have hmeas_ind : Measurable (Function.uncurry fun (z : Z) (y : Y) ↦
        B.indicator (fun y' ↦ g (z, y')) y) := by
      rw [heq]; exact (Measure.measurable_rnDeriv _ _).indicator (MeasurableSet.univ.prod hB)
    simpa only [h₂, ← lintegral_indicator hB] using hmeas_ind.lintegral_kernel_prod_right
  have hae : h₁ =ᵐ[μZ] h₂ := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hh₁ hh₂ fun s hs _ ↦
    calc
      ∫⁻ z in s, h₁ z ∂μZ = (μZ ⊗ₘ Qstar) (s ×ˢ B) := (Measure.compProd_apply_prod hs hB).symm
      _ = ∫⁻ p in s ×ˢ B, g p ∂(μZ ⊗ₘ Q) := (Measure.setLIntegral_rnDeriv' hac (hs.prod hB)).symm
      _ = ∫⁻ z in s, h₂ z ∂μZ :=
        Measure.setLIntegral_compProd (Measure.measurable_rnDeriv _ _) hs hB
  exact lintegral_congr_ae (ae_restrict_of_ae (Measure.ae_eq_compProd_of_ae_eq_fst κX hh₁ hh₂ hae))

/-- **Order-one conditional Kullback–Leibler Pythagorean identity**: on arbitrary measurable
spaces, for any prior $\mu_Z$, Markov kernels $\kappa_X : Z \to X$,
$\kappa_{XY} : Z \times X \to Y$, and $Q : Z \to Y$, writing
$Q^* = (\kappa_X \otimes \kappa_{XY})_{\mathrm{snd}}$,
$D_{\mathrm{KL}}((\mu_Z \otimes \kappa_X) \otimes \kappa_{XY} \Vert
  (\mu_Z \otimes \kappa_X) \otimes (Q \circ \mathrm{fst})) =
  D_{\mathrm{KL}}(\mu_Z \otimes Q^* \Vert \mu_Z \otimes Q) +
  D_{\mathrm{KL}}((\mu_Z \otimes \kappa_X) \otimes \kappa_{XY} \Vert
    (\mu_Z \otimes \kappa_X) \otimes (Q^* \circ \mathrm{fst}))$. -/
theorem klDiv_compProd_comap_eq_add (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY]
    (Q : Kernel Z Y) [IsMarkovKernel Q] :
    klDiv ((μZ ⊗ₘ κX) ⊗ₘ κXY) ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) =
      klDiv (μZ ⊗ₘ Kernel.snd (κX ⊗ₖ κXY)) (μZ ⊗ₘ Q) +
        klDiv ((μZ ⊗ₘ κX) ⊗ₘ κXY)
          ((μZ ⊗ₘ κX) ⊗ₘ ((Kernel.snd (κX ⊗ₖ κXY)).comap Prod.fst measurable_fst)) := by
  let f : (Z × X) × Y → Z × Y := fun p ↦ (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  let Qstar : Kernel Z Y := Kernel.snd (κX ⊗ₖ κXY)
  rw [TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw hf (map_compProd_compProd_snd μZ κX κXY),
    map_compProd_comap_fst μZ κX Q]
  by_cases hac : μZ ⊗ₘ Qstar ≪ μZ ⊗ₘ Q
  · rw [fitLaw_compProd_comap_fst μZ κX Q Qstar hac]
  · dsimp only [Qstar] at hac ⊢; rw [klDiv_of_not_ac hac, top_add, top_add]

/-- **Conditional Sibson mutual information at $\alpha = 1$ equals conditional Shannon mutual
information**: on arbitrary measurable spaces,
$I_1^{Y \mid Z}(X, Y \mid Z) =
  D_{\mathrm{KL}}((\mu_Z \otimes \kappa_X) \otimes \kappa_{XY} \Vert
    (\mu_Z \otimes \kappa_X) \otimes
      ((\kappa_X \otimes \kappa_{XY})_{\mathrm{snd}} \circ \mathrm{fst}))$. -/
theorem condSibsonMutualInfo_one_eq (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (κX : Kernel Z X) [IsMarkovKernel κX] (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY] :
    condSibsonMutualInfo 1 μZ κX κXY =
      klDiv ((μZ ⊗ₘ κX) ⊗ₘ κXY)
        ((μZ ⊗ₘ κX) ⊗ₘ ((Kernel.snd (κX ⊗ₖ κXY)).comap Prod.fst measurable_fst)) := by
  refine le_antisymm ?_ ?_
  · simpa [renyiDiv_one] using
      condSibsonMutualInfo_le_of_isMarkovKernel 1 μZ κX κXY (Kernel.snd (κX ⊗ₖ κXY))
  · rw [condSibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsMarkovKernel Q := hQ
    dsimp only
    rw [renyiDiv_one, klDiv_compProd_comap_eq_add μZ κX κXY Q]
    exact le_add_self

end ConditionalSibson

/-! ### Bridges between Sibson mutual information, Shannon mutual information,
  and maximal leakage -/

section MaximalLeakageBridges

/-- Order-$\infty$ Sibson mutual information agrees definitionally with `maximalLeakage`. -/
theorem sibsonMutualInfo_top_eq_maximalLeakage {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (κ : Kernel X Y) :
    sibsonMutualInfo ⊤ μ κ = maximalLeakage μ κ :=
  (maximalLeakage_def μ κ).symm

private lemma log_sum_iSup_ennreal_eq_ofReal {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    (ENNReal.log (∑ y : Y, ⨆ (x : X) (_ : 0 < μ {x}), κ x {y})).toENNReal =
      ENNReal.ofReal (Real.log (∑ y : Y, ⨆ x : X,
        if μ {x} = 0 then 0 else (κ x {y}).toReal)) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hprob_sum : ∑ x : X, μ {x} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  obtain ⟨x₁, hx₁⟩ : ∃ x : X, 0 < μ {x} := by
    by_contra! h
    exact one_ne_zero (hprob_sum.symm.trans
      (Finset.sum_eq_zero fun x _ ↦ nonpos_iff_eq_zero.1 (h x)))
  have : Nonempty X := ⟨x₁⟩
  have hterm_y : ∀ y : Y, (⨆ (x : X) (_ : 0 < μ {x}), κ x {y}) =
      ENNReal.ofReal (⨆ x : X, if μ {x} = 0 then 0 else (κ x {y}).toReal) := fun y ↦ by
    have hbdd : BddAbove (Set.range fun x : X ↦
        if μ {x} = 0 then (0 : ℝ) else (κ x {y}).toReal) :=
      Set.Finite.bddAbove (Set.finite_range _)
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun x hx ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (le_ciSup_of_le hbdd x (by simp [hx.ne']))
    · refine (ENNReal.ofReal_le_iff_le_toReal
        ((iSup₂_le fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top).ne).2
        (ciSup_le fun x ↦ ?_)
      by_cases hx : μ {x} = 0
      · simp [hx, ENNReal.toReal_nonneg]
      · simp only [hx, ↓reduceIte]
        exact ENNReal.toReal_mono
          ((iSup₂_le fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top).ne
          (le_iSup₂ (f := fun x' (_ : 0 < μ {x'}) ↦ κ x' {y}) x (pos_iff_ne_zero.2 hx))
  have hsum_eq : (∑ y : Y, ⨆ (x : X) (_ : 0 < μ {x}), κ x {y}) =
      ENNReal.ofReal (∑ y : Y, ⨆ x : X, if μ {x} = 0 then 0 else (κ x {y}).toReal) := by
    simp_rw [hterm_y]
    exact (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) x₁
        (by simp [hx₁.ne', ENNReal.toReal_nonneg])).symm
  have hge1 : (1 : ℝ≥0∞) ≤ ∑ y : Y, ⨆ (x : X) (_ : 0 < μ {x}), κ x {y} := by
    calc (1 : ℝ≥0∞) = κ x₁ Set.univ := measure_univ.symm
      _ = ∑ y : Y, κ x₁ {y} := by rw [sum_measure_singleton, Finset.coe_univ]
      _ ≤ ∑ y : Y, ⨆ (x : X) (_ : 0 < μ {x}), κ x {y} :=
          Finset.sum_le_sum fun y _ ↦ le_iSup₂ (f := fun x (_ : 0 < μ {x}) ↦ κ x {y}) x₁ hx₁
  have hpos_r : 0 < ∑ y : Y, ⨆ x : X, if μ {x} = 0 then 0 else (κ x {y}).toReal := by
    by_contra! hle
    have h0 : (∑ y : Y, ⨆ (x : X) (_ : 0 < μ {x}), κ x {y}) = 0 := by
      rw [hsum_eq, ENNReal.ofReal_eq_zero.2 hle]
    exact absurd (h0 ▸ hge1) (by norm_num)
  rw [hsum_eq, ENNReal.log_ofReal_of_pos hpos_r, EReal.real_coe_toENNReal]

/-- **Finite-alphabet formula for `maximalLeakage`** (`ℝ≥0∞` supremum form): on finite
measurable singleton spaces $X$ and $Y$,
$\mathcal{L}(X \to Y) = \log \sum_{y \in Y} \max_{x : \mu(\{x\}) > 0} \kappa(x, \{y\})$. -/
theorem maximalLeakage_eq_log_sum_sup {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    maximalLeakage μ κ =
      (ENNReal.log (∑ y : Y, ⨆ (x : X) (_ : 0 < μ {x}), κ x {y})).toENNReal := by
  rw [maximalLeakage_def, sibsonMutualInfo_top_eq_log_sum_sup μ κ,
    log_sum_iSup_ennreal_eq_ofReal μ κ]

/-- **Finite-alphabet formula for `maximalLeakage`** (real-valued logarithm form): on finite
measurable singleton spaces $X$ and $Y$,
$\mathcal{L}(X \to Y) = \log \sum_{y \in Y} \max_{x : \mu(\{x\}) > 0} \kappa(x, \{y\})$. -/
theorem maximalLeakage_eq_ofReal_log_sum_sup {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    maximalLeakage μ κ =
      ENNReal.ofReal (Real.log (∑ y : Y, ⨆ x : X,
        if μ {x} = 0 then 0 else (κ x {y}).toReal)) := by
  rw [maximalLeakage_def]
  exact sibsonMutualInfo_top_eq_log_sum_sup μ κ

/-- On arbitrary measurable spaces, Shannon mutual information never exceeds order-$\infty$ Sibson
mutual information: $I(X; Y) \le I_\infty(\mu, \kappa)$. -/
theorem mutualInfo_le_sibsonMutualInfo_top {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y)
    [IsMarkovKernel κ] :
    InformationTheory.mutualInfo (μ ⊗ₘ κ) ≤ sibsonMutualInfo ⊤ μ κ := by
  rw [InformationTheory.mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
    ← sibsonMutualInfo_one_eq_klDiv]
  exact sibsonMutualInfo_mono μ κ le_top

/-- On arbitrary measurable spaces, Shannon mutual information never exceeds maximal leakage:
$I(X; Y) \le \mathcal{L}(X \to Y)$. -/
theorem mutualInfo_le_maximalLeakage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    InformationTheory.mutualInfo (μ ⊗ₘ κ) ≤ maximalLeakage μ κ := by
  rw [InformationTheory.mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]
  exact klDiv_le_maximalLeakage μ κ

private lemma weightedDirac_prob_of_pos {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (E : Y → ℝ≥0∞)
    (hpos : 0 < ∑ y : Y, E y) (htop : ∑ y : Y, E y ≠ ∞) :
    IsProbabilityMeasure
      ((∑ y : Y, E y)⁻¹ • Measure.sum fun y : Y ↦ E y • Measure.dirac y) := by
  classical
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  have hsing : ∀ y : Y,
      ((∑ y' : Y, E y')⁻¹ • Measure.sum fun y' : Y ↦ E y' • Measure.dirac y') {y} =
        (∑ y' : Y, E y')⁻¹ * E y := fun y ↦ by
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton y),
      tsum_eq_single y fun y' hy' ↦ by simp [Measure.dirac_apply', hy'.symm]]
    simp [Measure.dirac_apply']
  simp_rw [hsing, ← Finset.mul_sum]
  exact ENNReal.inv_mul_cancel hpos.ne' htop

private lemma compProd_compProd_singleton_aux {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μZ : Measure Z) [SFinite μZ]
    (κX : Kernel Z X) [IsSFiniteKernel κX] (κY : Kernel (Z × X) Y) [IsSFiniteKernel κY]
    (z : Z) (x : X) (y : Y) :
    ((μZ ⊗ₘ κX) ⊗ₘ κY) {((z, x), y)} = μZ {z} * κX z {x} * κY (z, x) {y} := by
  have h1 : (μZ ⊗ₘ κX) {(z, x)} = μZ {z} * κX z {x} := by
    rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton z)
      (measurableSet_singleton x), lintegral_singleton, mul_comm]
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton (z, x))
    (measurableSet_singleton y), lintegral_singleton, h1, mul_comm]

private lemma condMaximalLeakage_eq_aux {Z X Y : Type*} [Finite Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] (κX : Kernel Z X) [IsMarkovKernel κX]
    (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY] :
    condSibsonMutualInfo ⊤ μZ κX κXY =
      ENNReal.ofReal (Real.log (⨆ (z : Z) (_ : 0 < μZ {z}),
        ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal)) ∧
    condMaximalLeakage μZ (fun z ↦ κX z) κXY =
      ENNReal.ofReal (Real.log (⨆ (z : Z) (_ : 0 < μZ {z}),
        ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal)) := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  have : Fintype X := Fintype.ofFinite X
  let E : Z → Y → ℝ≥0∞ := fun z y ↦ ⨆ (x : X) (_ : 0 < κX z {x}), κXY (z, x) {y}
  let Sz : Z → ℝ≥0∞ := fun z ↦ ∑ y : Y, E z y
  let M : ℝ≥0∞ := ⨆ (z : Z) (_ : 0 < μZ {z}), Sz z
  have hSz_ge1 : ∀ z : Z, 1 ≤ Sz z := fun z ↦ by
    obtain ⟨x₀, hx₀⟩ : ∃ x : X, 0 < κX z {x} := by
      by_contra! h
      have h0 : ∑ x : X, κX z {x} = 0 := Finset.sum_eq_zero fun x _ ↦ nonpos_iff_eq_zero.1 (h x)
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ] at h0
      exact one_ne_zero h0
    have hsumY : ∑ y : Y, κXY (z, x₀) {y} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    exact hsumY.symm.trans_le (Finset.sum_le_sum fun y _ ↦
      le_iSup₂ (f := fun x (_ : 0 < κX z {x}) ↦ κXY (z, x) {y}) x₀ hx₀)
  have hSz_top : ∀ z : Z, Sz z ≠ ∞ := fun z ↦
    (ENNReal.sum_lt_top.2 fun _ _ ↦ (iSup₂_le fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨z₀, hz₀⟩ : ∃ z : Z, 0 < μZ {z} := by
    by_contra! h
    have h0 : ∑ z : Z, μZ {z} = 0 := Finset.sum_eq_zero fun z _ ↦ nonpos_iff_eq_zero.1 (h z)
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ] at h0
    exact one_ne_zero h0
  have : Nonempty Z := ⟨z₀⟩
  have hM_ge1 : 1 ≤ M :=
    (hSz_ge1 z₀).trans (le_iSup₂ (f := fun z (_ : 0 < μZ {z}) ↦ Sz z) z₀ hz₀)
  have hM_top : M ≠ ∞ := ((iSup₂_le fun _ _ ↦
    (Finset.sum_le_sum fun _ _ ↦ iSup₂_le fun _ _ ↦ prob_le_one).trans_eq (by simp)).trans_lt
      (ENNReal.lt_add_right (ENNReal.natCast_ne_top (Fintype.card Y)) one_ne_zero)).ne_top
  have hterm_z : ∀ z : Z, Sz z = ENNReal.ofReal
      (∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal) := fun z ↦ by
    obtain ⟨x₁, hx₁⟩ : ∃ x : X, 0 < κX z {x} := by
      by_contra! h
      have h0 : ∑ x : X, κX z {x} = 0 := Finset.sum_eq_zero fun x _ ↦ nonpos_iff_eq_zero.1 (h x)
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ] at h0
      exact one_ne_zero h0
    have : Nonempty X := ⟨x₁⟩
    have hterm_y : ∀ y : Y, E z y = ENNReal.ofReal
        (⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal) := fun y ↦ by
      dsimp [E]
      have hbdd : BddAbove (Set.range fun x : X ↦
          ⨆ (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal) :=
        Set.Finite.bddAbove (Set.finite_range _)
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun x hx ↦ ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (le_ciSup_of_le hbdd x (by simp [hx]))
      · refine (ENNReal.ofReal_le_iff_le_toReal
          ((iSup₂_le fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top).ne).2
          (ciSup_le fun x ↦ ?_)
        by_cases hx : 0 < κX z {x}
        · simp only [hx, ciSup_pos]
          exact ENNReal.toReal_mono
            ((iSup₂_le fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top).ne
            (le_iSup₂ (f := fun x' (_ : 0 < κX z {x'}) ↦ κXY (z, x') {y}) x hx)
        · simp [hx]
    simp_rw [Sz, hterm_y]
    exact (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) x₁
        (by simp [hx₁, ENNReal.toReal_nonneg])).symm
  have hSz_rnonneg : ∀ z : Z,
      0 ≤ ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal := fun z ↦ by
    obtain ⟨x₁, hx₁⟩ : ∃ x : X, 0 < κX z {x} := by
      by_contra! h
      have h0 : ∑ x : X, κX z {x} = 0 := Finset.sum_eq_zero fun x _ ↦ nonpos_iff_eq_zero.1 (h x)
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ] at h0
      exact one_ne_zero h0
    have : Nonempty X := ⟨x₁⟩
    exact Finset.sum_nonneg fun y _ ↦
      le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) x₁
        (by simp [hx₁, ENNReal.toReal_nonneg])
  have hM_log : (ENNReal.log M).toENNReal =
      ENNReal.ofReal (Real.log (⨆ (z : Z) (_ : 0 < μZ {z}),
        ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal)) := by
    have hM_eq : M = ENNReal.ofReal (⨆ (z : Z) (_ : 0 < μZ {z}),
        ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal) := by
      dsimp [M]
      simp_rw [hterm_z]
      have hbddZ : BddAbove (Set.range fun z : Z ↦
          ⨆ (_ : 0 < μZ {z}), ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal) :=
        Set.Finite.bddAbove (Set.finite_range _)
      have hub : (⨆ (z : Z) (_ : 0 < μZ {z}), ENNReal.ofReal
          (∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal)) ≤
          Fintype.card Y := by
        refine iSup₂_le fun z _ ↦ ?_
        rw [← hterm_z z]
        exact (Finset.sum_le_sum fun _ _ ↦ iSup₂_le fun _ _ ↦ prob_le_one).trans_eq (by simp)
      have hub_ne_top : (⨆ (z : Z) (_ : 0 < μZ {z}), ENNReal.ofReal
          (∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal)) ≠ ∞ :=
        (hub.trans_lt (ENNReal.natCast_lt_top (Fintype.card Y))).ne
      refine le_antisymm ?_ ?_
      · exact iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal (le_ciSup_of_le hbddZ z (by simp [hz]))
      · refine (ENNReal.ofReal_le_iff_le_toReal hub_ne_top).2 (ciSup_le fun z ↦ ?_)
        by_cases hz : 0 < μZ {z}
        · simp only [hz, ciSup_pos]
          rw [← ENNReal.toReal_ofReal (hSz_rnonneg z)]
          exact ENNReal.toReal_mono hub_ne_top
            (le_iSup₂ (f := fun z' (_ : 0 < μZ {z'}) ↦ ENNReal.ofReal
              (∑ y : Y, ⨆ (x : X) (_ : 0 < κX z' {x}), (κXY (z', x) {y}).toReal)) z hz)
        · simp [hz, ENNReal.toReal_nonneg]
    have hM_rpos : 0 < ⨆ (z : Z) (_ : 0 < μZ {z}),
        ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal := by
      by_contra! hle
      have hM0 : M = 0 := by rw [hM_eq, ENNReal.ofReal_eq_zero.2 hle]
      exact absurd (hM0 ▸ hM_ge1) (by norm_num)
    rw [hM_eq, ENNReal.log_ofReal_of_pos hM_rpos, EReal.real_coe_toENNReal]
  have hSib_le : condSibsonMutualInfo ⊤ μZ κX κXY ≤ (ENNReal.log M).toENNReal := by
    let Q : Kernel Z Y := ⟨fun z ↦
      (∑ y : Y, E z y)⁻¹ • Measure.sum fun y : Y ↦ E z y • Measure.dirac y,
      measurable_of_finite _⟩
    have hQ_prob : IsMarkovKernel Q :=
      ⟨fun z ↦ weightedDirac_prob_of_pos (E z) (zero_lt_one.trans_le (hSz_ge1 z)) (hSz_top z)⟩
    have hdom : (μZ ⊗ₘ κX) ⊗ₘ κXY ≤ M • ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) := by
      rw [Measure.le_iff]; intro A _
      rw [← (Set.toFinite A).coe_toFinset, ← sum_measure_singleton, smul_apply, smul_eq_mul,
        ← sum_measure_singleton, Finset.mul_sum]
      refine Finset.sum_le_sum fun ⟨⟨z, x⟩, y⟩ _ ↦ ?_
      rw [compProd_compProd_singleton_aux, compProd_compProd_singleton_aux, Kernel.comap_apply]
      have hQ_sing : Q z {y} = (∑ y' : Y, E z y')⁻¹ * E z y := by
        change ((∑ y' : Y, E z y')⁻¹ • Measure.sum fun y' : Y ↦ E z y' • Measure.dirac y') {y} = _
        rw [smul_apply, smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton y),
          tsum_eq_single y fun y' hy' ↦ by simp [Measure.dirac_apply', hy'.symm]]
        simp [Measure.dirac_apply']
      rw [hQ_sing]
      by_cases hz : μZ {z} = 0; · simp [hz]
      by_cases hx : κX z {x} = 0; · simp [hx]
      have h1_le : 1 ≤ M * (∑ y' : Y, E z y')⁻¹ :=
        (ENNReal.mul_inv_cancel (zero_lt_one.trans_le (hSz_ge1 z)).ne' (hSz_top z)).symm.trans_le
          (mul_le_mul_left (le_iSup₂ (f := fun z' (_ : 0 < μZ {z'}) ↦ Sz z')
            z (pos_iff_ne_zero.2 hz)) _)
      exact ((mul_le_mul_right (mul_le_mul' h1_le (le_iSup₂ (f := fun x' (_ : 0 < κX z {x'}) ↦
        κXY (z, x') {y}) x (pos_iff_ne_zero.2 hx))) (μZ {z} * κX z {x})).trans_eq'
          (by ring)).trans_eq (by ring)
    have hlog_top : (ENNReal.log M).toENNReal ≠ ∞ :=
      EReal.toENNReal_ne_top_iff.2 (by simpa [ENNReal.log_eq_top_iff] using hM_top)
    refine (condSibsonMutualInfo_le_of_isMarkovKernel ⊤ μZ κX κXY Q).trans ?_
    rw [renyiDiv_top, maxDiv_le_iff hlog_top,
      EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 hM_ge1), ENNReal.exp_log]
    exact hdom
  have hSib_ge : (ENNReal.log M).toENNReal ≤ condSibsonMutualInfo ⊤ μZ κX κXY := by
    rw [condSibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsMarkovKernel Q := hQ
    dsimp only
    rw [renyiDiv_top]
    rcases eq_or_ne (maxDiv ((μZ ⊗ₘ κX) ⊗ₘ κXY)
        ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst))) ⊤ with htop | hfin
    · rw [htop]; exact le_top
    set K : ℝ≥0∞ := EReal.exp ((maxDiv ((μZ ⊗ₘ κX) ⊗ₘ κXY)
      ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) : ℝ≥0∞) : EReal)
    have hdom : (μZ ⊗ₘ κX) ⊗ₘ κXY ≤
        K • ((μZ ⊗ₘ κX) ⊗ₘ (Q.comap Prod.fst measurable_fst)) :=
      (maxDiv_le_iff hfin).1 le_rfl
    have hM_le_K : M ≤ K := by
      refine iSup₂_le fun z hz ↦ ?_
      have hE_le : ∀ y : Y, E z y ≤ K * Q z {y} := fun y ↦ iSup₂_le fun x hx ↦ by
        have hsing := hdom {((z, x), y)}
        rw [smul_apply, smul_eq_mul, compProd_compProd_singleton_aux,
          compProd_compProd_singleton_aux, Kernel.comap_apply] at hsing
        have hzx_ne : μZ {z} * κX z {x} ≠ 0 := mul_ne_zero hz.ne' hx.ne'
        have hzx_top : μZ {z} * κX z {x} ≠ ∞ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        rw [show K * (μZ {z} * κX z {x} * Q z {y}) = (K * Q z {y}) * (μZ {z} * κX z {x}) by ring,
          mul_comm (μZ {z} * κX z {x}) (κXY (z, x) {y})] at hsing
        exact (ENNReal.mul_le_mul_iff_left hzx_ne hzx_top).1 hsing
      have hQ_sum : ∑ y : Y, Q z {y} = 1 := by
        rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
      exact (Finset.sum_le_sum fun y _ ↦ hE_le y).trans_eq
        (by rw [← Finset.mul_sum, hQ_sum, mul_one])
    refine (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hM_le_K)).trans_eq ?_
    rw [EReal.log_exp, EReal.toENNReal_coe]
  have hCond_eq : condMaximalLeakage μZ (fun z ↦ κX z) κXY = (ENNReal.log M).toENNReal := by
    rw [condMaximalLeakage_def]
    have hslice : ∀ z : Z,
        condMaximalLeakageAt (fun z' ↦ κX z') κXY z = (ENNReal.log (Sz z)).toENNReal := fun z ↦ by
      rw [condMaximalLeakageAt_def, ← sibsonMutualInfo_top_eq_maximalLeakage]
      have : IsProbabilityMeasure (κX z) := IsMarkovKernel.isProbabilityMeasure z
      exact (sibsonMutualInfo_top_eq_log_sum_sup (κX z) _).trans
        (log_sum_iSup_ennreal_eq_ofReal (κX z) _).symm
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ (ae_iff.2 ?_)
      let S : Set Z :=
        {z | ¬ condMaximalLeakageAt (fun z' ↦ κX z') κXY z ≤ (ENNReal.log M).toENNReal}
      change μZ S = 0
      rw [← (Set.toFinite S).coe_toFinset, ← sum_measure_singleton, Finset.sum_eq_zero_iff]
      intro z hzS
      have hnot : ¬ condMaximalLeakageAt (fun z' ↦ κX z') κXY z ≤ (ENNReal.log M).toENNReal :=
        (Set.toFinite S).mem_toFinset.1 hzS
      by_contra hne
      exact hnot ((hslice z).trans_le (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone
        (le_iSup₂ (f := fun z' (_ : 0 < μZ {z'}) ↦ Sz z') z (pos_iff_ne_zero.2 hne)))))
    · let F : Finset Z := Finset.univ.filter (fun z : Z ↦ 0 < μZ {z})
      obtain ⟨zmax, hzmax_mem, hzmax_ge⟩ :=
        Finset.exists_max_image F Sz ⟨z₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₀⟩⟩
      have hzmax : 0 < μZ {zmax} := (Finset.mem_filter.1 hzmax_mem).2
      have hM_eq_max : M = Sz zmax :=
        le_antisymm (iSup₂_le fun z hz ↦ hzmax_ge z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩))
          (le_iSup₂ (f := fun z (_ : 0 < μZ {z}) ↦ Sz z) zmax hzmax)
      rw [hM_eq_max, ← hslice zmax]
      by_contra! hlt
      have h0 : μZ {w | ¬ condMaximalLeakageAt (fun z' ↦ κX z') κXY w ≤
          essSup (condMaximalLeakageAt (fun z' ↦ κX z') κXY) μZ} = 0 :=
        ae_iff.1 (ENNReal.ae_le_essSup _)
      exact hzmax.ne' (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt)) h0)
  exact ⟨(le_antisymm hSib_le hSib_ge).trans hM_log, hCond_eq.trans hM_log⟩

/-- On finite measurable singleton spaces, order-$\infty$ conditional Sibson mutual information
equals conditional maximal leakage:
$I_\infty^{Y \mid Z}(X, Y \mid Z) = \mathcal{L}(X \to Y \mid Z)$. -/
theorem condSibsonMutualInfo_top_eq_condMaximalLeakage {Z X Y : Type*} [Finite Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] (κX : Kernel Z X) [IsMarkovKernel κX]
    (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY] :
    condSibsonMutualInfo ⊤ μZ κX κXY = condMaximalLeakage μZ (fun z ↦ κX z) κXY := by
  have : Fintype Z := Fintype.ofFinite Z
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  exact (condMaximalLeakage_eq_aux μZ κX κXY).1.trans (condMaximalLeakage_eq_aux μZ κX κXY).2.symm

/-- **Finite-alphabet formula for `condMaximalLeakage`**: on finite measurable singleton spaces,
$\mathcal{L}(X \to Y \mid Z) =
  \log \max_{z : \mu_Z(\{z\}) > 0} \sum_{y \in Y} \max_{x : \kappa_X(z, \{x\}) > 0}
    \kappa_{XY}((z, x), \{y\})$. -/
theorem condMaximalLeakage_eq_log_iSup_sum_sup {Z X Y : Type*} [Finite Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] (κX : Kernel Z X) [IsMarkovKernel κX]
    (κXY : Kernel (Z × X) Y) [IsMarkovKernel κXY] :
    condMaximalLeakage μZ (fun z ↦ κX z) κXY =
      ENNReal.ofReal (Real.log (⨆ (z : Z) (_ : 0 < μZ {z}),
        ∑ y : Y, ⨆ (x : X) (_ : 0 < κX z {x}), (κXY (z, x) {y}).toReal)) := by
  have : Fintype Z := Fintype.ofFinite Z
  have : Fintype X := Fintype.ofFinite X
  exact (condMaximalLeakage_eq_aux μZ κX κXY).2

end MaximalLeakageBridges

/-! ### Non-vacuity witness for conditional Sibson mutual information on `Bool` -/

section BoolWitness

/-- Non-trivial `Bool` witness for conditional Sibson mutual information: taking uniform
independent $Z, X \sim \mathrm{Bern}(1/2)$ and deterministic XOR channel $Y = Z \oplus X$,
$I_\alpha^{Y \mid Z}(X, Y \mid Z) = \log 2 \in (0, \infty)$ for every $\alpha \in [1, \infty]$. -/
theorem exists_bool_condSibsonMutualInfo_pos_lt_top :
    ∃ (μZ : Measure Bool) (κX : Kernel Bool Bool) (κXY : Kernel (Bool × Bool) Bool),
      IsProbabilityMeasure μZ ∧ IsMarkovKernel κX ∧ IsMarkovKernel κXY ∧
      ∀ α : ℝ≥0∞, 1 ≤ α →
        condSibsonMutualInfo α μZ κX κXY = ENNReal.ofReal (Real.log 2) ∧
        0 < condSibsonMutualInfo α μZ κX κXY ∧
        condSibsonMutualInfo α μZ κX κXY < ∞ := by
  let unif : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hunif : IsProbabilityMeasure unif := ⟨by
    simp only [unif, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hunif_sing : ∀ b : Bool, unif {b} = 2⁻¹ := fun b ↦ by cases b <;> simp [unif]
  have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]; norm_num
  have h8 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ * 2⁻¹ = 8⁻¹ := by
    rw [h4, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]; norm_num
  let κX : Kernel Bool Bool := Kernel.const Bool unif
  let κXY : Kernel (Bool × Bool) Bool :=
    Kernel.deterministic (fun p : Bool × Bool ↦ xor p.1 p.2) (measurable_of_finite _)
  let Qunif : Kernel Bool Bool := Kernel.const Bool unif
  have hsnd : Kernel.snd (κX ⊗ₖ κXY) = Qunif := by
    ext z s hs
    rw [Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (measurable_snd hs),
      lintegral_congr fun x ↦ by
        change (Kernel.deterministic (fun p : Bool × Bool ↦ xor p.1 p.2) _) (z, x) s = _
        rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hs]]
    simp only [κX, Kernel.const_apply, lintegral_fintype, Fintype.sum_bool,
      hunif_sing true, hunif_sing false]
    cases z <;> simp [Qunif, unif, Measure.dirac_apply' _ hs, mul_comm, add_comm]
  let ρ : Measure ((Bool × Bool) × Bool) := (unif ⊗ₘ κX) ⊗ₘ κXY
  let π : Measure ((Bool × Bool) × Bool) := (unif ⊗ₘ κX) ⊗ₘ (Qunif.comap Prod.fst measurable_fst)
  have hρ_sing : ∀ p : (Bool × Bool) × Bool,
      ρ {p} = if p.2 = xor p.1.1 p.1.2 then (4⁻¹ : ℝ≥0∞) else 0 := by
    rintro ⟨⟨z, x⟩, y⟩
    have hzx : (unif ⊗ₘ κX) {(z, x)} = 4⁻¹ := by
      rw [Measure.compProd_const, ← Set.singleton_prod_singleton, Measure.prod_prod,
        hunif_sing z, hunif_sing x, h4]
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton (z, x)) (measurableSet_singleton y),
      ← lintegral_indicator (measurableSet_singleton (z, x)), lintegral_fintype,
      Finset.sum_eq_single (z, x) (fun q _ hqz ↦ by simp [hqz])
        (fun hq ↦ absurd (Finset.mem_univ (z, x)) hq)]
    simp only [Set.indicator_of_mem (Set.mem_singleton _), hzx, κXY, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    split_ifs with h <;> simp [h]
  have hπ_sing : ∀ p : (Bool × Bool) × Bool, π {p} = (8⁻¹ : ℝ≥0∞) := by
    rintro ⟨⟨z, x⟩, y⟩
    have hcomap : Qunif.comap Prod.fst measurable_fst = Kernel.const (Bool × Bool) unif := rfl
    rw [show π = (unif.prod unif).prod unif by simp [π, hcomap, Measure.compProd_const, κX],
      ← Set.singleton_prod_singleton, Measure.prod_prod, ← Set.singleton_prod_singleton,
      Measure.prod_prod, hunif_sing z, hunif_sing x, hunif_sing y, h8]
  have hI1 : condSibsonMutualInfo 1 unif κX κXY = ENNReal.ofReal (Real.log 2) := by
    rw [condSibsonMutualInfo_one_eq unif κX κXY, hsnd]
    change klDiv ρ π = ENNReal.ofReal (Real.log 2)
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton fun p ↦ by
      rw [hπ_sing p]; exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top,
      show ρ.real Set.univ = 1 by simp [Measure.real],
      show π.real Set.univ = 1 by simp [Measure.real], add_sub_cancel_right]
    congr 1
    have hterm (z x y : Bool) :
        ρ.real {((z, x), y)} * Real.log (ρ.real {((z, x), y)} / π.real {((z, x), y)}) =
          if y = xor z x then (4⁻¹ : ℝ) * Real.log 2 else 0 := by
      rw [Measure.real, Measure.real, hρ_sing ((z, x), y), hπ_sing ((z, x), y)]
      split_ifs <;> [norm_num [show (4⁻¹ : ℝ≥0∞).toReal / (8⁻¹ : ℝ≥0∞).toReal = 2 by norm_num];
        simp]
    simp only [Fintype.sum_prod_type, hterm, Fintype.sum_bool]; norm_num; ring
  have hItop : condSibsonMutualInfo ∞ unif κX κXY ≤ ENNReal.ofReal (Real.log 2) := by
    refine (condSibsonMutualInfo_le_of_isMarkovKernel ∞ unif κX κXY Qunif).trans ?_
    rw [renyiDiv_top, maxDiv_le_ofReal_iff (Real.log_nonneg one_le_two), Real.exp_log zero_lt_two,
      ENNReal.ofReal_ofNat, Measure.le_iff]
    intro E _; classical
    rw [← (Set.toFinite E).coe_toFinset, ← sum_measure_singleton, _root_.smul_apply, smul_eq_mul,
      ← sum_measure_singleton, Finset.mul_sum]
    have h28 : (4⁻¹ : ℝ≥0∞) ≤ 2 * 8⁻¹ := by
      rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [hρ_sing p, hπ_sing p]; split_ifs <;> [exact h28; exact zero_le]
  refine ⟨unif, κX, κXY, hunif, inferInstance, inferInstance, fun α hα ↦ ?_⟩
  have hI_eq : condSibsonMutualInfo α unif κX κXY = ENNReal.ofReal (Real.log 2) :=
    le_antisymm ((condSibsonMutualInfo_mono unif κX κXY le_top).trans hItop)
      (hI1 ▸ condSibsonMutualInfo_mono unif κX κXY hα)
  exact ⟨hI_eq, hI_eq ▸ ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
    hI_eq ▸ ENNReal.ofReal_lt_top⟩

end BoolWitness

end InformationTheory
