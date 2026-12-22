/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.QuadraticForm
public import PaperLib.Probability.RandomMatrix.SpectralConcentration
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.AnisotropicResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Concentration.EfronStein

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Efron–Stein concentration for anisotropic sample-covariance resolvents

This module proves:
* the complex Efron–Stein variance inequality with arbitrary leave-one-out proxies;
* mutual independence of matrix columns and 4th-moment linear-form bounds;
* sharp `O(n⁻² η⁻¹⁰)` trace and companion Stieltjes transform variance bounds;
* sharp `O(n⁻¹ η⁻⁶)` bilinear-form variance bounds for anisotropic sample covariance resolvents.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### Complex Efron–Stein variance inequality with leave-one-out proxies -/

section ComplexEfronStein

/-- Updating coordinate `j` of a product-measure draw `x ~ Measure.pi μ` with an independent draw
`y ~ μ j` preserves `Measure.pi μ`. -/
private lemma measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    MeasurePreserving (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2)
      ((Measure.pi μ).prod (μ j)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    by_cases h : k = j
    · subst h; simpa using measurable_snd
    · convert (measurable_pi_apply k).comp (measurable_fst (α := ∀ i, α i) (β := α j)) using 1
      ext x; simp [Function.update_of_ne h]
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s j Set.univ)) ×ˢ s j := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, by simpa using h j⟩
      by_cases hk : k = j
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k
    · rintro ⟨hx, hy⟩ k
      by_cases hk : k = j
      · subst hk; simpa using hy
      · simpa [Function.update_of_ne hk] using hx k
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- For any measurable `Y : α → ℝ` and constant `c : ℝ` on a probability space `ν`,
`evariance Y ν ≤ ∫⁻ y, ENNReal.ofReal ((Y y - c) ^ 2) ∂ν`. -/
private lemma evariance_le_lintegral_sub_sq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {Y : α → ℝ} (hY : Measurable Y) (c : ℝ) :
    evariance Y ν ≤ ∫⁻ y, ENNReal.ofReal ((Y y - c) ^ 2) ∂ν := by
  by_cases htop : ∫⁻ y, ENNReal.ofReal ((Y y - c) ^ 2) ∂ν = ⊤
  · rw [htop]; exact le_top
  have hYc_int : Integrable (fun y ↦ (Y y - c) ^ 2) ν := by
    refine ⟨((hY.sub measurable_const).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr htop
  have hYc_L2 : MemLp (fun y ↦ Y y - c) 2 ν :=
    (memLp_two_iff_integrable_sq (hY.sub measurable_const).aestronglyMeasurable).2 hYc_int
  have hY_L2 : MemLp Y 2 ν :=
    (hYc_L2.add (memLp_const c)).ae_eq (.of_forall fun y ↦ sub_add_cancel (Y y) c)
  have hvar_sub : Var[Y; ν] = Var[fun y ↦ Y y - c; ν] :=
    (variance_sub_const hY.aestronglyMeasurable c).symm
  rw [← ofReal_variance hY_L2, hvar_sub]
  calc ENNReal.ofReal Var[fun y ↦ Y y - c; ν]
      ≤ ENNReal.ofReal (∫ y, (Y y - c) ^ 2 ∂ν) :=
        ENNReal.ofReal_le_ofReal
          (variance_le_expectation_sq hYc_L2.aestronglyMeasurable)
    _ = ∫⁻ y, ENNReal.ofReal ((Y y - c) ^ 2) ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hYc_int (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- Real Efron–Stein variance inequality with arbitrary leave-one-out proxies `g j`. -/
theorem variance_le_sum_integral_sub_sq_efronStein {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hLf : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ j, Measurable (g j))
    (hg_indep : ∀ j x y, g j (Function.update x j y) = g j x)
    (hLg : ∀ j, MemLp (fun ω ↦ g j (fun i ↦ X i ω)) 2 P) :
    Var[fun ω ↦ f (fun i ↦ X i ω); P] ≤
      ∑ j : ι, ∫ ω, (f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) ^ 2 ∂P := by
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi μ := hindep.map_fun_eq_pi_map hX
  have hX_pi : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.2 hX
  have hLf_pi : MemLp f 2 (Measure.pi μ) := by
    rw [← hpi]
    exact (memLp_map_measure_iff hf.aestronglyMeasurable hX_pi).2 hLf
  have hvar_eq : Var[fun ω ↦ f (fun i ↦ X i ω); P] = Var[f; Measure.pi μ] := by
    rw [← hpi]; exact (variance_map hf.aemeasurable hX_pi).symm
  have hterm : ∀ j : ι,
      ∫⁻ x, evariance (fun y ↦ f (Function.update x j y)) (μ j) ∂Measure.pi μ ≤
        ENNReal.ofReal (∫ ω, (f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) ^ 2 ∂P) := fun j ↦ by
    have hdiff_L2 : MemLp (fun ω ↦ f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) 2 P :=
      hLf.sub (hLg j)
    have hdiff_int : Integrable (fun ω ↦ (f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) ^ 2) P :=
      (memLp_two_iff_integrable_sq hdiff_L2.aestronglyMeasurable).1 hdiff_L2
    have hφ_meas : Measurable (fun x : ∀ i, α i ↦ ENNReal.ofReal ((f x - g j x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hf.sub (hg j)).pow_const 2)
    have hupd_meas : Measurable (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) :=
      (measurePreserving_update_pi μ j).measurable
    have hmap_eq : ((Measure.pi μ).prod (μ j)).map
        (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) = Measure.pi μ :=
      (measurePreserving_update_pi μ j).map_eq
    calc ∫⁻ x, evariance (fun y ↦ f (Function.update x j y)) (μ j) ∂Measure.pi μ
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (Function.update x j y) - g j x) ^ 2) ∂(μ j)
            ∂Measure.pi μ :=
          lintegral_mono fun x ↦
            evariance_le_lintegral_sub_sq (μ j) (hf.comp (measurable_update x)) (g j x)
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            ((f (Function.update x j y) - g j (Function.update x j y)) ^ 2) ∂(μ j)
            ∂Measure.pi μ := by
          simp_rw [hg_indep j]
      _ = ∫⁻ p, ENNReal.ofReal ((f (Function.update p.1 j p.2) -
            g j (Function.update p.1 j p.2)) ^ 2) ∂((Measure.pi μ).prod (μ j)) :=
          (lintegral_prod _ (hφ_meas.comp hupd_meas).aemeasurable).symm
      _ = ∫⁻ x, ENNReal.ofReal ((f x - g j x) ^ 2) ∂Measure.pi μ := by
          conv_rhs => rw [← hmap_eq]
          exact (lintegral_map hφ_meas hupd_meas).symm
      _ = ∫⁻ ω, ENNReal.ofReal ((f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) ^ 2) ∂P := by
          rw [← hpi, lintegral_map' hφ_meas.aemeasurable hX_pi]
      _ = ENNReal.ofReal (∫ ω, (f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hev : evariance f (Measure.pi μ) ≤
      ENNReal.ofReal (∑ j : ι, ∫ ω, (f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)) ^ 2 ∂P) :=
    (TauCeti.Probability.efronStein μ hf hLf_pi).trans
      ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).symm)
  rw [hvar_eq]
  exact ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hev

/-- Complex Efron–Stein variance inequality with arbitrary leave-one-out proxies `g j`:
`∫ ‖f(X) - 𝔼[f(X)]‖² dP ≤ ∑_j ∫ ‖f(X) - g_j(X)‖² dP`. -/
theorem integral_norm_sub_integral_sq_le_efronStein {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P) {f : (∀ i, α i) → ℂ} (hf : Measurable f)
    (hLf : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P)
    {g : ι → (∀ i, α i) → ℂ} (hg : ∀ j, Measurable (g j))
    (hg_indep : ∀ j x y, g j (Function.update x j y) = g j x)
    (hLg : ∀ j, MemLp (fun ω ↦ g j (fun i ↦ X i ω)) 2 P) :
    ∫ ω, ‖f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P‖ ^ 2 ∂P ≤
      ∑ j : ι, ∫ ω, ‖f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)‖ ^ 2 ∂P := by
  have hf_int : Integrable (fun ω ↦ f (fun i ↦ X i ω)) P := hLf.integrable one_le_two
  have hre_L2 : MemLp (fun ω ↦ (f (fun i ↦ X i ω)).re) 2 P :=
    Complex.reCLM.comp_memLp' hLf
  have him_L2 : MemLp (fun ω ↦ (f (fun i ↦ X i ω)).im) 2 P :=
    Complex.imCLM.comp_memLp' hLf
  have hgre_L2 : ∀ j, MemLp (fun ω ↦ (g j (fun i ↦ X i ω)).re) 2 P := fun j ↦
    Complex.reCLM.comp_memLp' (hLg j)
  have hgim_L2 : ∀ j, MemLp (fun ω ↦ (g j (fun i ↦ X i ω)).im) 2 P := fun j ↦
    Complex.imCLM.comp_memLp' (hLg j)
  have hre_var := variance_le_sum_integral_sub_sq_efronStein hX hindep
    (Complex.continuous_re.measurable.comp hf) hre_L2
    (fun j ↦ Complex.continuous_re.measurable.comp (hg j))
    (fun j x y ↦ congrArg Complex.re (hg_indep j x y)) hgre_L2
  have him_var := variance_le_sum_integral_sub_sq_efronStein hX hindep
    (Complex.continuous_im.measurable.comp hf) him_L2
    (fun j ↦ Complex.continuous_im.measurable.comp (hg j))
    (fun j x y ↦ congrArg Complex.im (hg_indep j x y)) hgim_L2
  dsimp only [Function.comp_def] at hre_var him_var
  rw [variance_eq_integral hre_L2.aestronglyMeasurable.aemeasurable] at hre_var
  rw [variance_eq_integral him_L2.aestronglyMeasurable.aemeasurable] at him_var
  have hre_mean : (∫ ω', f (fun i ↦ X i ω') ∂P).re = ∫ ω', (f (fun i ↦ X i ω')).re ∂P :=
    (Complex.reCLM.integral_comp_comm hf_int).symm
  have him_mean : (∫ ω', f (fun i ↦ X i ω') ∂P).im = ∫ ω', (f (fun i ↦ X i ω')).im ∂P :=
    (Complex.imCLM.integral_comp_comm hf_int).symm
  have hlhs : ∫ ω, ‖f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P‖ ^ 2 ∂P =
      (∫ ω, ((f (fun i ↦ X i ω)).re - ∫ ω', (f (fun i ↦ X i ω')).re ∂P) ^ 2 ∂P) +
      (∫ ω, ((f (fun i ↦ X i ω)).im - ∫ ω', (f (fun i ↦ X i ω')).im ∂P) ^ 2 ∂P) := by
    have h1 : Integrable (fun ω ↦
        ((f (fun i ↦ X i ω)).re - ∫ ω', (f (fun i ↦ X i ω')).re ∂P) ^ 2) P := by
      simpa only [Pi.sub_apply] using (memLp_two_iff_integrable_sq
        (hre_L2.sub (memLp_const _)).aestronglyMeasurable).1 (hre_L2.sub (memLp_const _))
    have h2 : Integrable (fun ω ↦
        ((f (fun i ↦ X i ω)).im - ∫ ω', (f (fun i ↦ X i ω')).im ∂P) ^ 2) P := by
      simpa only [Pi.sub_apply] using (memLp_two_iff_integrable_sq
        (him_L2.sub (memLp_const _)).aestronglyMeasurable).1 (him_L2.sub (memLp_const _))
    rw [← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hre_mean, him_mean, sq, sq]
  have hrhs : ∑ j : ι, ∫ ω, ‖f (fun i ↦ X i ω) - g j (fun i ↦ X i ω)‖ ^ 2 ∂P =
      (∑ j : ι, ∫ ω, ((f (fun i ↦ X i ω)).re - (g j (fun i ↦ X i ω)).re) ^ 2 ∂P) +
      (∑ j : ι, ∫ ω, ((f (fun i ↦ X i ω)).im - (g j (fun i ↦ X i ω)).im) ^ 2 ∂P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : Integrable (fun ω ↦
        ((f (fun i ↦ X i ω)).re - (g j (fun i ↦ X i ω)).re) ^ 2) P := by
      simpa only [Pi.sub_apply] using (memLp_two_iff_integrable_sq
        (hre_L2.sub (hgre_L2 j)).aestronglyMeasurable).1 (hre_L2.sub (hgre_L2 j))
    have h2 : Integrable (fun ω ↦
        ((f (fun i ↦ X i ω)).im - (g j (fun i ↦ X i ω)).im) ^ 2) P := by
      simpa only [Pi.sub_apply] using (memLp_two_iff_integrable_sq
        (him_L2.sub (hgim_L2 j)).aestronglyMeasurable).1 (him_L2.sub (hgim_L2 j))
    rw [← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]
  rw [hlhs, hrhs]
  exact add_le_add hre_var him_var

end ComplexEfronStein

/-! ### Column independence and 4th-moment linear-form bounds -/

section ColumnIndependence

/-- Mutual independence of the entries within a single column `j` (complexified). -/
lemma iIndepFun_col_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsStandardizedFourthMomentMatrix W P M₄) (j : Fin n) :
    iIndepFun (fun (i : Fin p) ω ↦ (W ω i j : ℂ)) P := by
  have hind := hW.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1)
  exact hind.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Mutual independence of the columns of a standardized fourth-moment matrix. -/
lemma iIndepFun_cols {p n : ℕ} {M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsStandardizedFourthMomentMatrix W P M₄) :
    iIndepFun (fun (j : Fin n) ω (i : Fin p) ↦ W ω i j) P := by
  let S : Fin n → Finset (Fin p × Fin n) := fun j ↦ Finset.univ.image (fun i : Fin p ↦ (i, j))
  have hdisj : Pairwise (Disjoint on S) := fun j₁ j₂ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).2.symm
  have hind := hW.iIndepFun.finsets_comp (fun ij ↦ hW.aemeasurable_entry ij.1 ij.2) S hdisj
  let g : ∀ j : Fin n, ((k : S j) → ℝ) → (Fin p → ℝ) := fun j u i ↦
    u ⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hg : ∀ j : Fin n, Measurable (g j) := fun j ↦
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  exact hind.comp g hg

/-- Independence of `zeroColP (W ω) j` and column `j` of `W ω`. -/
lemma indepFun_zeroCol_col {p n : ℕ} {M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsStandardizedFourthMomentMatrix W P M₄) (j : Fin n) :
    IndepFun (fun ω ↦ zeroColP (W ω) j) (fun ω (i : Fin p) ↦ W ω i j) P := by
  have hcols := iIndepFun_cols hW
  have hcol_meas : ∀ k : Fin n, AEMeasurable (fun ω (i : Fin p) ↦ W ω i k) P := fun k ↦
    aemeasurable_pi_iff.2 fun i ↦ hW.aemeasurable_entry i k
  have hS_disj : Disjoint (Finset.univ.erase j) ({j} : Finset (Fin n)) := by simp
  have hind : IndepFun (fun ω (k : Finset.univ.erase j) ↦ fun i : Fin p ↦ W ω i k.val)
      (fun ω (k : ({j} : Finset (Fin n))) ↦ fun i : Fin p ↦ W ω i k.val) P := by
    let cols : Fin n → Ω → Fin p → ℝ := fun k ω i ↦ W ω i k
    let W' : Fin n → Ω → Fin p → ℝ := fun k ↦ (hcol_meas k).mk (cols k)
    have hW'_eq : ∀ k, cols k =ᵐ[P] W' k := fun k ↦ (hcol_meas k).ae_eq_mk
    have hW'_ind : iIndepFun W' P := hcols.congr hW'_eq
    have h2 := hW'_ind.indepFun_finset (Finset.univ.erase j) {j} hS_disj
      (fun k ↦ (hcol_meas k).measurable_mk)
    refine h2.congr ?_ ?_
    · exact (Filter.eventually_all.2 fun k : Finset.univ.erase j ↦ (hW'_eq k.val).symm).mono
        fun _ hω ↦ funext hω
    · exact (Filter.eventually_all.2 fun k : ({j} : Finset (Fin n)) ↦ (hW'_eq k.val).symm).mono
        fun _ hω ↦ funext hω
  let φ₁ : ((k : Finset.univ.erase j) → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
    fun u i k ↦ if h : k = j then 0 else u ⟨k, Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩⟩ i
  let φ₂ : ((k : ({j} : Finset (Fin n))) → Fin p → ℝ) → (Fin p → ℝ) :=
    fun u i ↦ u ⟨j, Finset.mem_singleton_self j⟩ i
  have hφ₁ : Measurable φ₁ := by
    refine Measurable.of_eval_matrix _ fun i k ↦ ?_
    by_cases h : k = j
    · simp only [φ₁, h, ↓reduceDIte]; exact measurable_const
    · simp only [φ₁, h, ↓reduceDIte]; exact (measurable_pi_apply i).comp (measurable_pi_apply _)
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.2 fun i ↦
    (measurable_pi_apply i).comp (measurable_pi_apply _)
  have hcomp := hind.comp hφ₁ hφ₂
  have heq₁ : (φ₁ ∘ fun ω (k : Finset.univ.erase j) i ↦ W ω i k.val) =
      fun ω ↦ zeroColP (W ω) j := by
    ext ω i k; change (if _ : k = j then 0 else W ω i k) = if k = j then 0 else W ω i k
    split_ifs <;> rfl
  have heq₂ : (φ₂ ∘ fun ω (k : ({j} : Finset (Fin n))) i ↦ W ω i k.val) =
      fun ω i ↦ W ω i j := by
    ext ω i; rfl
  rwa [heq₁, heq₂] at hcomp

omit [IsProbabilityMeasure P] in
/-- Elementary `L²` Cauchy–Schwarz inequality for nonnegative `L²` real functions. -/
lemma integral_mul_le_sqrt_mul_sqrt {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω) :
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  set A := ∫ ω, f ω ^ 2 ∂P
  set B := ∫ ω, g ω ^ 2 ∂P
  set C := ∫ ω, f ω * g ω ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun ω ↦ mul_nonneg (hf_nn ω) (hg_nn ω)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have h0 : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_int : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) P :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have hexp : ∫ ω, (t * f ω - g ω) ^ 2 ∂P = t ^ 2 * A - 2 * t * C + B := by
      have h1 : (fun ω ↦ (t * f ω - g ω) ^ 2) =
          fun ω ↦ (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2 := by ext ω; ring
      rw [h1, integral_add hsub_int hg2,
        integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have h1 := hquad C
      rw [hA0, mul_zero, zero_sub] at h1
      by_cases hC0 : C = 0
      · rw [hC0, hA0]; norm_num
      · have h2 := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at h2
        have h3 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC0]
        linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hquad (C / A)
      have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc] at h
      have hle : C ^ 2 / A ≤ B := by linarith
      exact (div_le_iff₀ hApos).mp hle |>.trans_eq (mul_comm B A)
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hC2

/-- Fourth-moment bound for a linear form `∑ i, X i ω * u i` of independent bounded standardized
entries: `∫ ‖∑ i, X i * u i‖^4 ≤ (M₄ + 3) * (∑ i, ‖u i‖^2)^2`. -/
lemma integral_norm_dotProduct_pow_four_le {p : ℕ} {K M₄ : ℝ} {X : Fin p → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (hX_m4 : ∀ i, ∫ ω, (X i ω) ^ 4 ∂P ≤ M₄)
    (u : Fin p → ℂ) :
    ∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u‖ ^ 4 ∂P ≤ (M₄ + 3) * (∑ i : Fin p, ‖u i‖ ^ 2) ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  have hM4_nn : 0 ≤ M₄ := (integral_nonneg fun ω ↦ by positivity).trans (hX_m4 h0)
  have hprod_int : ∀ a b c d : Fin p,
      Integrable (fun ω ↦ X a ω * X b ω * X c ω * X d ω) P := fun a b c d ↦ by
    refine Integrable.of_bound
      ((((hX_meas a).aestronglyMeasurable.mul (hX_meas b).aestronglyMeasurable).mul
        (hX_meas c).aestronglyMeasurable).mul (hX_meas d).aestronglyMeasurable)
      (K ^ 4) (.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    calc |X a ω| * |X b ω| * |X c ω| * |X d ω|
        ≤ K * K * K * K := by gcongr <;> exact hX_bdd ω _
      _ = K ^ 4 := by ring
  have hexp : ∀ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u‖ ^ 4 =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        (u a * conj (u b) * u c * conj (u d)).re * (X a ω * X b ω * X c ω * X d ω) := fun ω ↦ by
    set S : ℂ := ∑ i : Fin p, (X i ω : ℂ) * u i
    have hnorm4 : (‖S‖ ^ 4 : ℝ) = ((S * conj S) * (S * conj S)).re := by
      have h1 : S * conj S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    change ‖S‖ ^ 4 = _
    rw [hnorm4]
    have hSconj : conj S = ∑ i : Fin p, (X i ω : ℂ) * conj (u i) := by
      simp [S, map_sum, map_mul]
    have hprod_eq : (S * conj S) * (S * conj S) =
        ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ((u a * conj (u b) * u c * conj (u d)) *
            ((X a ω * X b ω * X c ω * X d ω : ℝ) : ℂ)) := by
      have h1 : S * conj S =
          ∑ a : Fin p, ∑ b : Fin p, ((X a ω : ℂ) * u a) * ((X b ω : ℂ) * conj (u b)) := by
        rw [show S = ∑ i : Fin p, (X i ω : ℂ) * u i from rfl, hSconj, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum ..
      rw [h1]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      push_cast; ring
    rw [hprod_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by
            simp [Complex.mul_re]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦
        integrable_finsetSum _ fun d _ ↦ (hprod_int a b c d).const_mul _]
  simp_rw [integral_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ (hprod_int _ _ _ _).const_mul _,
    integral_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ (hprod_int _ _ _ _).const_mul _,
    integral_finsetSum _ fun _ _ ↦ (hprod_int _ _ _ _).const_mul _,
    integral_const_mul]
  have h4int : ∀ a b c d : Fin p,
      ∫ ω, X a ω * X b ω * X c ω * X d ω ∂P =
        if a = b ∧ c = d then (if a = c then ∫ ω, X a ω ^ 4 ∂P else 1)
        else if a = c ∧ b = d then 1
        else if a = d ∧ b = c then 1
        else 0 := fun a b c d ↦ by
    let cnt (i : Fin p) : ℕ :=
      (if a = i then 1 else 0) + (if b = i then 1 else 0) +
      (if c = i then 1 else 0) + (if d = i then 1 else 0)
    have hprod_pow : ∀ ω, X a ω * X b ω * X c ω * X d ω = ∏ i : Fin p, X i ω ^ cnt i := fun ω ↦ by
      have h1 (r : Fin p) : X r ω = ∏ i : Fin p, X i ω ^ (if r = i then 1 else 0) := by
        rw [Finset.prod_eq_single r]
        · simp
        · intro i _ hir; simp [hir.symm]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      conv_lhs => rw [h1 a, h1 b, h1 c, h1 d]
      simp_rw [← Finset.prod_mul_distrib, ← pow_add, cnt]
    simp_rw [hprod_pow]
    rw [hX_indep.integral_fun_prod_comp hX_meas fun i ↦
      (continuous_pow (cnt i)).measurable.aestronglyMeasurable]
    have hcnt0 : ∀ i : Fin p, cnt i = 0 → ∫ ω, X i ω ^ cnt i ∂P = 1 := fun i hi ↦ by
      rw [hi]; simp
    have hcnt1 : ∀ i : Fin p, cnt i = 1 → ∫ ω, X i ω ^ cnt i ∂P = 0 := fun i hi ↦ by
      rw [hi]; simpa using hX_mean i
    have hcnt2 : ∀ i : Fin p, cnt i = 2 → ∫ ω, X i ω ^ cnt i ∂P = 1 := fun i hi ↦ by
      rw [hi]; exact hX_var i
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd
        simp only [true_and, ↓reduceIte]
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte]
          rw [Finset.prod_eq_single a]
          · simp [cnt]
          · intro i _ hia; exact hcnt0 i (by simp [cnt, hia.symm])
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        · simp only [hac, ↓reduceIte]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          by_cases hia : a = i
          · subst hia; exact hcnt2 a (by simp only [cnt, ↓reduceIte, Ne.symm hac])
          · by_cases hic : c = i
            · subst hic; exact hcnt2 c (by simp only [cnt, ↓reduceIte, hac])
            · exact hcnt0 i (by simp [cnt, hia, hic])
      · simp only [hcd, and_false, ↓reduceIte]
        have h1 : ¬ (a = c ∧ a = d) := fun ⟨h1, h2⟩ ↦ hcd (h1.symm.trans h2)
        have h2 : ¬ (a = d ∧ a = c) := fun ⟨h1, h2⟩ ↦ hcd (h2.symm.trans h1)
        simp only [h1, h2, ↓reduceIte]
        by_cases hac : a = c
        · subst hac
          exact Finset.prod_eq_zero (Finset.mem_univ d)
            (hcnt1 d (by simp only [cnt, ↓reduceIte, hcd]))
        · exact Finset.prod_eq_zero (Finset.mem_univ c)
            (hcnt1 c (by simp only [cnt, ↓reduceIte, hac, Ne.symm hcd]))
    · simp only [hab, false_and, ↓reduceIte]
      by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          simp only [true_and, ↓reduceIte]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          by_cases hia : a = i
          · subst hia; exact hcnt2 a (by simp only [cnt, ↓reduceIte, Ne.symm hab])
          · by_cases hib : b = i
            · subst hib; exact hcnt2 b (by simp only [cnt, ↓reduceIte, hab])
            · exact hcnt0 i (by simp [cnt, hia, hib])
        · simp only [hbd, and_false, ↓reduceIte]
          have h1 : ¬ (a = d ∧ b = a) := fun ⟨_, h⟩ ↦ hab h.symm
          simp only [h1, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ b)
            (hcnt1 b (by simp only [cnt, ↓reduceIte, hab, Ne.symm hbd]))
      · simp only [hac, false_and, ↓reduceIte]
        by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc
            simp only [true_and, ↓reduceIte]
            refine Finset.prod_eq_one fun i _ ↦ ?_
            by_cases hia : a = i
            · subst hia; exact hcnt2 a (by simp only [cnt, ↓reduceIte, Ne.symm hab])
            · by_cases hib : b = i
              · subst hib; exact hcnt2 b (by simp only [cnt, ↓reduceIte, hab])
              · exact hcnt0 i (by simp [cnt, hia, hib])
          · simp only [hbc, and_false, ↓reduceIte]
            exact Finset.prod_eq_zero (Finset.mem_univ b)
              (hcnt1 b (by simp only [cnt, ↓reduceIte, hab, Ne.symm hbc]))
        · simp only [had, false_and, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ a)
            (hcnt1 a (by simp only [cnt, ↓reduceIte, Ne.symm hab, Ne.symm hac, Ne.symm had]))
  simp_rw [h4int]
  have hcoeff : ∀ a b c d : Fin p,
      |(u a * conj (u b) * u c * conj (u d)).re| ≤ ‖u a‖ * ‖u b‖ * ‖u c‖ * ‖u d‖ := fun a b c d ↦
    (Complex.abs_re_le_norm _).trans_eq (by simp)
  have hterm_le : ∀ a b c d : Fin p,
      (u a * conj (u b) * u c * conj (u d)).re *
        (if a = b ∧ c = d then (if a = c then ∫ ω, X a ω ^ 4 ∂P else 1)
         else if a = c ∧ b = d then 1
         else if a = d ∧ b = c then 1
         else 0) ≤
      (if a = b ∧ c = d then (if a = c then M₄ * ‖u a‖ ^ 4 else ‖u a‖ ^ 2 * ‖u c‖ ^ 2)
       else if a = c ∧ b = d then ‖u a‖ ^ 2 * ‖u b‖ ^ 2
       else if a = d ∧ b = c then ‖u a‖ ^ 2 * ‖u b‖ ^ 2
       else 0) := fun a b c d ↦ by
    by_cases h1 : a = b ∧ c = d
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte]
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte]
        have hre : (u a * conj (u a) * u a * conj (u a)).re = ‖u a‖ ^ 4 := by
          have : u a * conj (u a) * u a * conj (u a) = ((‖u a‖ ^ 4 : ℝ) : ℂ) := by
            calc u a * conj (u a) * u a * conj (u a)
                = (u a * conj (u a)) * (u a * conj (u a)) := by ring
              _ = ((‖u a‖ ^ 2 : ℝ) : ℂ) * ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.mul_conj', Complex.ofReal_pow]
              _ = ((‖u a‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        rw [hre]
        nlinarith [hX_m4 a, pow_nonneg (norm_nonneg (u a)) 4]
      · simp only [hac, ↓reduceIte, mul_one]
        exact (le_abs_self _).trans ((hcoeff a a c c).trans_eq (by ring))
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a = c ∧ b = d
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [true_and, ↓reduceIte, mul_one]
        exact (le_abs_self _).trans ((hcoeff a b a b).trans_eq (by ring))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : a = d ∧ b = c
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [true_and, ↓reduceIte, mul_one]
          exact (le_abs_self _).trans ((hcoeff a b b a).trans_eq (by ring))
        · simp [h3]
  calc ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        (u a * conj (u b) * u c * conj (u d)).re *
          (if a = b ∧ c = d then (if a = c then ∫ ω, X a ω ^ 4 ∂P else 1)
           else if a = c ∧ b = d then 1
           else if a = d ∧ b = c then 1
           else 0)
      ≤ ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          (if a = b ∧ c = d then (if a = c then M₄ * ‖u a‖ ^ 4 else ‖u a‖ ^ 2 * ‖u c‖ ^ 2)
           else if a = c ∧ b = d then ‖u a‖ ^ 2 * ‖u b‖ ^ 2
           else if a = d ∧ b = c then ‖u a‖ ^ 2 * ‖u b‖ ^ 2
           else 0) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hterm_le a b c d
    _ ≤ ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ((if a = b ∧ c = d ∧ a = c then M₄ * ‖u a‖ ^ 4 else 0) +
           (if a = b ∧ c = d then ‖u a‖ ^ 2 * ‖u c‖ ^ 2 else 0) +
           (if a = c ∧ b = d then ‖u a‖ ^ 2 * ‖u b‖ ^ 2 else 0) +
           (if a = d ∧ b = c then ‖u a‖ ^ 2 * ‖u b‖ ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
        have h1 : 0 ≤ M₄ * ‖u a‖ ^ 4 := by positivity
        have h2 : 0 ≤ ‖u a‖ ^ 2 * ‖u c‖ ^ 2 := by positivity
        have h3 : 0 ≤ ‖u a‖ ^ 2 * ‖u b‖ ^ 2 := by positivity
        split_ifs <;> first | tauto | linarith
    _ = M₄ * (∑ a : Fin p, ‖u a‖ ^ 4) + 3 * (∑ a : Fin p, ‖u a‖ ^ 2) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        have hS1 : ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (if a = b ∧ c = d ∧ a = c then M₄ * ‖u a‖ ^ 4 else 0) =
            M₄ * ∑ a : Fin p, ‖u a‖ ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [ite_and]
        have hS2 : ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (if a = b ∧ c = d then ‖u a‖ ^ 2 * ‖u c‖ ^ 2 else 0) =
            (∑ a : Fin p, ‖u a‖ ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Finset.mul_sum, ite_and]
        have hS3 : ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (if a = c ∧ b = d then ‖u a‖ ^ 2 * ‖u b‖ ^ 2 else 0) =
            (∑ a : Fin p, ‖u a‖ ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; simp [ite_and]
        have hS4 : ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (if a = d ∧ b = c then ‖u a‖ ^ 2 * ‖u b‖ ^ 2 else 0) =
            (∑ a : Fin p, ‖u a‖ ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; simp [ite_and]
        rw [hS1, hS2, hS3, hS4]; ring
    _ ≤ (M₄ + 3) * (∑ a : Fin p, ‖u a‖ ^ 2) ^ 2 := by
        have h4le2 : ∑ a : Fin p, ‖u a‖ ^ 4 ≤ (∑ a : Fin p, ‖u a‖ ^ 2) ^ 2 := by
          have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun a : Fin p ↦ ‖u a‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          have hpow : ∀ a : Fin p, (‖u a‖ ^ 2) ^ 2 = ‖u a‖ ^ 4 := fun _ ↦ by ring
          simpa [hpow] using this
        nlinarith

private lemma norm_dotProduct_real_sq_le {p : ℕ} {K : ℝ} (x : Fin p → ℝ) (hx : ∀ i, |x i| ≤ K)
    (v : Fin p → ℂ) :
    ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ v‖ ^ 2 ≤ (p : ℝ) * K ^ 2 * ∑ i : Fin p, ‖v i‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
    (fun i ↦ ‖(x i : ℂ)‖) (fun i ↦ ‖v i‖)
  have htri : ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ v‖ ≤ ∑ i : Fin p, ‖(x i : ℂ)‖ * ‖v i‖ := by
    simpa only [dotProduct, norm_mul] using norm_sum_le (Finset.univ : Finset (Fin p))
      (fun i ↦ (x i : ℂ) * v i)
  calc ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ v‖ ^ 2
      ≤ (∑ i : Fin p, ‖(x i : ℂ)‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ i : Fin p, ‖(x i : ℂ)‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) := hcs
    _ ≤ ((p : ℝ) * K ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) := by
        gcongr
        calc ∑ i : Fin p, ‖(x i : ℂ)‖ ^ 2
            ≤ ∑ _i : Fin p, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simpa only [Complex.norm_real, Real.norm_eq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
          _ = (p : ℝ) * K ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Product of two squared linear forms `∫ ‖(w ⬝ᵥ ξ) * (w ⬝ᵥ ζ)‖^2 dP ≤ (M₄ + 3) * C₁ * C₂` when
`(ξ, ζ)` is independent of the bounded standardized column `w` and has `∑ ‖ξ_i‖² ≤ C₁`,
`∑ ‖ζ_i‖² ≤ C₂`. -/
lemma integral_norm_dotProduct_mul_dotProduct_sq_le_of_indepFun {p : ℕ} {K M₄ C₁ C₂ : ℝ}
    {X : Fin p → Ω → ℝ} {ξ ζ : Ω → Fin p → ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (hX_m4 : ∀ i, ∫ ω, (X i ω) ^ 4 ∂P ≤ M₄)
    (hM4 : 0 ≤ M₄) (hξ_meas : AEMeasurable ξ P) (hζ_meas : AEMeasurable ζ P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, ζ ω)) (fun ω i ↦ X i ω) P)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hξ_bdd : ∀ ω, ∑ i : Fin p, ‖ξ ω i‖ ^ 2 ≤ C₁)
    (hζ_bdd : ∀ ω, ∑ i : Fin p, ‖ζ ω i‖ ^ 2 ≤ C₂) :
    ∫ ω, ‖((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ζ ω)‖ ^ 2 ∂P ≤
      (M₄ + 3) * C₁ * C₂ := by
  by_cases hp : p = 0
  · subst hp
    simp [mul_nonneg (mul_nonneg (by linarith : 0 ≤ M₄ + 3) hC₁) hC₂]
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  have hM4_nn : 0 ≤ M₄ + 3 := by linarith
  let Xvec : Ω → Fin p → ℝ := fun ω i ↦ X i ω
  have hXvec_meas : AEMeasurable Xvec P := aemeasurable_pi_iff.2 hX_meas
  let φ : ((Fin p → ℂ) × (Fin p → ℂ)) × (Fin p → ℝ) → ℝ := fun q ↦
    ‖((fun i ↦ (q.2 i : ℂ)) ⬝ᵥ q.1.1) * ((fun i ↦ (q.2 i : ℂ)) ⬝ᵥ q.1.2)‖ ^ 2
  have hφ_meas : Measurable φ := by
    have hdot₁ : Measurable (fun q : ((Fin p → ℂ) × (Fin p → ℂ)) × (Fin p → ℝ) ↦
        (fun i ↦ (q.2 i : ℂ)) ⬝ᵥ q.1.1) :=
      Finset.measurable_fun_sum _ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_snd)).mul
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    have hdot₂ : Measurable (fun q : ((Fin p → ℂ) × (Fin p → ℂ)) × (Fin p → ℝ) ↦
        (fun i ↦ (q.2 i : ℂ)) ⬝ᵥ q.1.2) :=
      Finset.measurable_fun_sum _ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_snd)).mul
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    exact ((hdot₁.mul hdot₂).norm).pow_const 2
  have hpair_meas : AEMeasurable (fun ω ↦ (ξ ω, ζ ω)) P := hξ_meas.prodMk hζ_meas
  have hmap_prod : P.map (fun ω ↦ ((ξ ω, ζ ω), Xvec ω)) =
      (P.map (fun ω ↦ (ξ ω, ζ ω))).prod (P.map Xvec) :=
    hindep.map_prod_eq_prod_map_map hpair_meas hXvec_meas
  have hae_pair : ∀ᵐ u ∂P.map (fun ω ↦ (ξ ω, ζ ω)),
      ∑ i : Fin p, ‖u.1 i‖ ^ 2 ≤ C₁ ∧ ∑ i : Fin p, ‖u.2 i‖ ^ 2 ≤ C₂ := by
    have hms : MeasurableSet {u : (Fin p → ℂ) × (Fin p → ℂ) |
        ∑ i : Fin p, ‖u.1 i‖ ^ 2 ≤ C₁ ∧ ∑ i : Fin p, ‖u.2 i‖ ^ 2 ≤ C₂} :=
      (measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦
          (((measurable_pi_apply i).comp measurable_fst).norm).pow_const 2) measurable_const).inter
        (measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦
          (((measurable_pi_apply i).comp measurable_snd).norm).pow_const 2) measurable_const)
    exact (ae_map_iff hpair_meas hms).2 (.of_forall fun ω ↦ ⟨hξ_bdd ω, hζ_bdd ω⟩)
  have hae_X : ∀ᵐ x ∂P.map Xvec, ∀ i : Fin p, |x i| ≤ K := by
    have hms : MeasurableSet {x : Fin p → ℝ | ∀ i : Fin p, |x i| ≤ K} := by
      have : {x : Fin p → ℝ | ∀ i : Fin p, |x i| ≤ K} =
          ⋂ i : Fin p, {x : Fin p → ℝ | |x i| ≤ K} := by ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
    exact (ae_map_iff hXvec_meas hms).2 (.of_forall fun ω i ↦ hX_bdd ω i)
  have hφ_int : Integrable φ ((P.map (fun ω ↦ (ξ ω, ζ ω))).prod (P.map Xvec)) := by
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable
      ((p : ℝ) ^ 2 * K ^ 4 * C₁ * C₂) ?_
    have hae_both := (Measure.quasiMeasurePreserving_fst.ae hae_pair).and
      (Measure.quasiMeasurePreserving_snd.ae hae_X)
    filter_upwards [hae_both] with q ⟨⟨h1, h2⟩, hx⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc φ q = ‖(fun i ↦ (q.2 i : ℂ)) ⬝ᵥ q.1.1‖ ^ 2 * ‖(fun i ↦ (q.2 i : ℂ)) ⬝ᵥ q.1.2‖ ^ 2 := by
          simp [φ, mul_pow]
      _ ≤ ((p : ℝ) * K ^ 2 * C₁) * ((p : ℝ) * K ^ 2 * C₂) := by
          gcongr
          · exact (norm_dotProduct_real_sq_le q.2 hx q.1.1).trans
              (mul_le_mul_of_nonneg_left h1 (by positivity))
          · exact (norm_dotProduct_real_sq_le q.2 hx q.1.2).trans
              (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (p : ℝ) ^ 2 * K ^ 4 * C₁ * C₂ := by ring
  change ∫ ω, φ ((ξ ω, ζ ω), Xvec ω) ∂P ≤ _
  rw [← integral_map (hpair_meas.prodMk hXvec_meas) hφ_meas.aestronglyMeasurable,
    hmap_prod, integral_prod φ hφ_int]
  refine (integral_mono_ae hφ_int.integral_prod_left (integrable_const ((M₄ + 3) * C₁ * C₂))
    (hae_pair.mono fun u ⟨hu1, hu2⟩ ↦ ?_)).trans_eq (by simp)
  dsimp only
  have hmeas_u : Measurable (fun x : Fin p → ℝ ↦ φ (u, x)) :=
    hφ_meas.comp (measurable_const.prodMk measurable_id)
  rw [integral_map hXvec_meas hmeas_u.aestronglyMeasurable]
  have h4_1 := integral_norm_dotProduct_pow_four_le hX_indep hX_meas hX_bdd hX_mean hX_var hX_m4 u.1
  have h4_2 := integral_norm_dotProduct_pow_four_le hX_indep hX_meas hX_bdd hX_mean hX_var hX_m4 u.2
  have hint_sq (v : Fin p → ℂ) : MemLp (fun ω ↦ ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ v‖ ^ 2) 2 P := by
    have hm : AEMeasurable (fun ω ↦ ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ v‖ ^ 2) P :=
      (((Finset.aemeasurable_fun_sum _ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas i)).mul
          aemeasurable_const).norm).pow_const 2)
    refine MemLp.of_bound hm.aestronglyMeasurable ((∑ i : Fin p, K * ‖v i‖) ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hX_bdd ω i) (norm_nonneg _)
  have hcs := integral_mul_le_sqrt_mul_sqrt (hint_sq u.1) (hint_sq u.2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hsq_eq : ∀ ω, φ (u, Xvec ω) =
      ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.1‖ ^ 2 * ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.2‖ ^ 2 := fun ω ↦ by
    simp [φ, Xvec, mul_pow]
  simp_rw [hsq_eq]
  have h4eq (v : Fin p → ℂ) :
      √(∫ ω, (‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ v‖ ^ 2) ^ 2 ∂P) =
      √(∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ v‖ ^ 4 ∂P) := by
    congr 1; refine integral_congr_ae (.of_forall fun ω ↦ by ring)
  calc ∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.1‖ ^ 2 * ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.2‖ ^ 2 ∂P
      ≤ √(∫ ω, (‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.1‖ ^ 2) ^ 2 ∂P) *
          √(∫ ω, (‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.2‖ ^ 2) ^ 2 ∂P) := hcs
    _ = √(∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.1‖ ^ 4 ∂P) *
          √(∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ u.2‖ ^ 4 ∂P) := by rw [h4eq, h4eq]
    _ ≤ √((M₄ + 3) * C₁ ^ 2) * √((M₄ + 3) * C₂ ^ 2) := by
        gcongr
        · exact h4_1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu1 2) hM4_nn)
        · exact h4_2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu2 2) hM4_nn)
    _ = (M₄ + 3) * C₁ * C₂ := by
        rw [Real.sqrt_mul hM4_nn, Real.sqrt_mul hM4_nn, Real.sqrt_sq hC₁, Real.sqrt_sq hC₂]
        have hsq : √(M₄ + 3) * √(M₄ + 3) = M₄ + 3 := Real.mul_self_sqrt hM4_nn
        linear_combination (C₁ * C₂) * hsq

end ColumnIndependence

/-! ### Sharp Efron–Stein variance bounds for anisotropic resolvents -/

section QuadFormFrobWrapper

open scoped Matrix.Norms.Frobenius

/-- Helper transferring an entrywise squared-sum bound into `QuadraticForm`'s Frobenius bound. -/
private lemma quadform_sub_trace_sq_le_of_sum_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {M₄ C : ℝ}
    {X : Fin p → Ω → ℂ} {M : Ω → Matrix (Fin p) (Fin p) ℂ}
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = 1) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M₄)
    (hM4 : 0 ≤ M₄) (hC : 0 ≤ C) (hsum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖M ω i k‖ ^ 2 ≤ C) :
    Integrable (fun ω ↦
        ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (1 : ℝ) * (M ω).trace‖ ^ 2) P ∧
      ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (1 : ℝ) * (M ω).trace‖ ^ 2 ∂P ≤
        2 * M₄ * C := by
  have hfrob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C := .of_forall fun ω ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp_rw [Complex.normSq_eq_norm_sq]
    exact hsum ω
  exact ⟨integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun
      hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hfrob,
    integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun
      hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hfrob⟩

end QuadFormFrobWrapper

section ResolventVariance

open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Sharp `O(n⁻² η⁻¹⁰)` trace variance bound** for anisotropic sample covariance resolvents:
for any PSD `A`, bounded standardized array `W`, deterministic `C`, and `0 < z.im`,
`Var(n⁻¹ tr(C R(z))) = O(n⁻² η⁻¹⁰)`. -/
theorem integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le
    {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (C : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace -
        ∫ ω', ((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2 ∂P ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ ⟨0, hn⟩)
  have hopA_nn : 0 ≤ ‖A‖ := norm_nonneg A
  have hopC_nn : 0 ≤ ‖C‖ := norm_nonneg C
  let cols : Fin n → Ω → Fin p → ℝ := fun j ω i ↦ W ω i j
  have hcols_meas : ∀ j, AEMeasurable (cols j) P := fun j ↦
    aemeasurable_pi_iff.2 fun i ↦ hW.1.aemeasurable_entry i j
  have hcols_indep : iIndepFun cols P := iIndepFun_cols hW.1
  have hofCols_W : ∀ ω, ofCols (fun j ↦ cols j ω) = W ω := fun ω ↦ by ext i j; rfl
  let fMat : Matrix (Fin p) (Fin n) ℝ → ℂ := fun M ↦
    ((n : ℂ)⁻¹) * (C * anisotropicResolvent A M z).trace
  let f : (Fin n → Fin p → ℝ) → ℂ := fun X ↦ fMat (ofCols X)
  let gMat : Fin n → Matrix (Fin p) (Fin n) ℝ → ℂ := fun j M ↦
    let Rj := anisotropicLeaveOneOutResolvent A M j z
    let bj0 := (1 + ((n : ℂ)⁻¹) * (ofRealMat A * Rj).trace)⁻¹
    let qj0 := ((n : ℂ)⁻¹) * (ofRealMat A * Rj * C * Rj).trace
    ((n : ℂ)⁻¹) * (C * Rj).trace - ((n : ℂ)⁻¹) * bj0 * qj0
  let g : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j X ↦ gMat j (ofCols X)
  have htr_meas : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
    Finset.measurable_fun_sum _ fun i _ ↦ Matrix.measurable_apply
  have hmul_meas : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦
      q.1 * q.2) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)
  have hfMat_meas : Measurable fMat := measurable_const.mul <|
    htr_meas.comp <| hmul_meas.comp (measurable_const.prodMk (measurable_anisotropicResolvent A z))
  have hf_meas : Measurable f := hfMat_meas.comp measurable_ofCols
  have hgMat_meas : ∀ j, Measurable (gMat j) := fun j ↦ by
    have hRj := measurable_anisotropicLeaveOneOutResolvent (n := n) A j z
    have hARj : Measurable (fun M ↦ ofRealMat A * anisotropicLeaveOneOutResolvent A M j z) :=
      hmul_meas.comp (measurable_const.prodMk hRj)
    have hCRj : Measurable (fun M ↦ C * anisotropicLeaveOneOutResolvent A M j z) :=
      hmul_meas.comp (measurable_const.prodMk hRj)
    have hARjC : Measurable (fun M ↦ ofRealMat A * anisotropicLeaveOneOutResolvent A M j z * C) :=
      hmul_meas.comp (hARj.prodMk measurable_const)
    have hARjCRj : Measurable (fun M ↦ ofRealMat A * anisotropicLeaveOneOutResolvent A M j z * C *
        anisotropicLeaveOneOutResolvent A M j z) :=
      hmul_meas.comp (hARjC.prodMk hRj)
    have hbj0 : Measurable (fun M ↦ (1 + ((n : ℂ)⁻¹) * (ofRealMat A *
        anisotropicLeaveOneOutResolvent A M j z).trace)⁻¹) :=
      measurable_inv.comp (measurable_const.add (measurable_const.mul (htr_meas.comp hARj)))
    have hqj0 : Measurable (fun M ↦ ((n : ℂ)⁻¹) *
        (ofRealMat A * anisotropicLeaveOneOutResolvent A M j z * C *
          anisotropicLeaveOneOutResolvent A M j z).trace) :=
      measurable_const.mul (htr_meas.comp hARjCRj)
    exact (measurable_const.mul (htr_meas.comp hCRj)).sub
      ((measurable_const.mul hbj0).mul hqj0)
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ (hgMat_meas j).comp measurable_ofCols
  have hg_indep : ∀ j X y, g j (Function.update X j y) = g j X := fun j X y ↦ by
    simp only [g, gMat, anisotropicLeaveOneOutResolvent_def, zeroCol_ofCols_update]
  have hbj0_bound : ∀ (M : Matrix (Fin p) (Fin n) ℝ) (j : Fin n),
      let Rj := anisotropicLeaveOneOutResolvent A M j z
      1 + ((n : ℂ)⁻¹) * (ofRealMat A * Rj).trace ≠ 0 ∧
      ‖(1 + ((n : ℂ)⁻¹) * (ofRealMat A * Rj).trace)⁻¹‖ ≤ ‖z‖ / z.im := fun M j ↦ by
    dsimp only
    set Rj := anisotropicLeaveOneOutResolvent A M j z
    set trAR := (ofRealMat A * Rj).trace
    have hH : (ofRealMat (anisotropicSampleCovariance A (zeroColP M j))).PosSemidef :=
      posSemidef_ofRealMat (posSemidef_anisotropicSampleCovariance A (zeroColP M j))
    obtain ⟨ht1, ht2⟩ := im_trace_posSemidef_mul_inv_sub_smul_one_nonneg
      (posSemidef_ofRealMat hA) hH hz
    have ht : 0 ≤ (((n : ℂ)⁻¹) * trAR).im := by
      rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ht1
    have hzt : 0 ≤ (z * (((n : ℂ)⁻¹) * trAR)).im := by
      rw [show z * (((n : ℂ)⁻¹) * trAR) = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (z * trAR) by
          simp only [Complex.ofReal_inv, Complex.ofReal_natCast]; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ht2
    obtain ⟨hne, hnorm, _, _⟩ := inv_one_add_spec hz ht hzt
    exact ⟨hne, hnorm⟩
  have hqj0_bound : ∀ (M : Matrix (Fin p) (Fin n) ℝ) (j : Fin n),
      ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicLeaveOneOutResolvent A M j z * C *
          anisotropicLeaveOneOutResolvent A M j z).trace‖ ≤
        ((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2 := fun M j ↦ by
    set Rj := anisotropicLeaveOneOutResolvent A M j z
    have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP M j) hz
    have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
    have hop_prod : ‖ofRealMat A * Rj * C * Rj‖ ≤ ‖A‖ * ‖C‖ / z.im ^ 2 := by
      calc ‖ofRealMat A * Rj * C * Rj‖
          ≤ ‖ofRealMat A * Rj * C‖ * ‖Rj‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖ofRealMat A * Rj‖ * ‖C‖) * ‖Rj‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ ((‖ofRealMat A‖ * ‖Rj‖) * ‖C‖) * ‖Rj‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ ((‖A‖ * z.im⁻¹) * ‖C‖) * z.im⁻¹ := by gcongr
        _ = ‖A‖ * ‖C‖ / z.im ^ 2 := by rw [div_eq_mul_inv, sq]; ring
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖(ofRealMat A * Rj * C * Rj).trace‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * ‖ofRealMat A * Rj * C * Rj‖) := by
          gcongr
          simpa [Fintype.card_fin] using
            Matrix.norm_trace_le_card_mul_l2_opNorm (ofRealMat A * Rj * C * Rj)
      _ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ * ‖C‖ / z.im ^ 2)) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2 := by ring
  have hLf : MemLp (fun ω ↦ f (fun j ↦ cols j ω)) 2 P := by
    refine MemLp.of_bound
      (hf_meas.aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 hcols_meas))
      ((n : ℝ)⁻¹ * ((p : ℝ) * (‖C‖ * z.im⁻¹))) (.of_forall fun ω ↦ ?_)
    simp only [f, hofCols_W, fMat, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (C * anisotropicResolvent A (W ω) z)
    simp only [Fintype.card_fin] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
        (l2_opNorm_anisotropicResolvent_le A (W ω) hz) hopC_nn)) (Nat.cast_nonneg p))
  have hLg : ∀ j, MemLp (fun ω ↦ g j (fun k ↦ cols k ω)) 2 P := fun j ↦ by
    refine MemLp.of_bound
      ((hg_meas j).aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 hcols_meas))
      ((n : ℝ)⁻¹ * ((p : ℝ) * (‖C‖ * z.im⁻¹)) +
        (n : ℝ)⁻¹ * (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2))
      (.of_forall fun ω ↦ ?_)
    simp only [g, hofCols_W, gMat]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
        (C * anisotropicLeaveOneOutResolvent A (W ω) j z)
      simp only [Fintype.card_fin] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
          (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz) hopC_nn))
        (Nat.cast_nonneg p))
    · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      · exact (hbj0_bound (W ω) j).2
      · exact hqj0_bound (W ω) j
  have hes := integral_norm_sub_integral_sq_le_efronStein hcols_meas hcols_indep hf_meas hLf
    hg_meas hg_indep hLg
  simp only [f, g, hofCols_W, fMat] at hes
  refine hes.trans ?_
  have hsummand : ∀ j : Fin n,
      ∫ ω, ‖((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω)‖ ^ 2 ∂P ≤
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 3 * z.im ^ 4) := fun j ↦ by
    let S := ofRealMat (CFC.sqrt A)
    let Mj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      S * anisotropicLeaveOneOutResolvent A (W ω) j z * C *
        anisotropicLeaveOneOutResolvent A (W ω) j z * S
    let Nj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      S * anisotropicLeaveOneOutResolvent A (W ω) j z * S
    let Xj : Fin p → Ω → ℂ := fun i ω ↦ (W ω i j : ℂ)
    have hS_sq : S * S = ofRealMat A := by
      rw [← ofRealMat_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    have hS_herm : Sᴴ = S := by
      rw [← ofRealMat_conjTranspose]
      exact congrArg ofRealMat (by
        simpa [Matrix.IsHermitian] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
    have hMj_tr : ∀ ω, (Mj ω).trace =
        (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z * C *
          anisotropicLeaveOneOutResolvent A (W ω) j z).trace := fun ω ↦ by
      simp only [Mj]
      rw [Matrix.trace_mul_cycle]
      have hassoc : S * (S * anisotropicLeaveOneOutResolvent A (W ω) j z * C) *
          anisotropicLeaveOneOutResolvent A (W ω) j z =
          ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z * C *
            anisotropicLeaveOneOutResolvent A (W ω) j z := by
        simp only [← Matrix.mul_assoc, hS_sq]
      rw [Matrix.mul_assoc S, ← Matrix.mul_assoc S _ _, hassoc]
    have hNj_tr : ∀ ω, (Nj ω).trace =
        (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := fun ω ↦ by
      simp only [Nj]
      rw [Matrix.trace_mul_cycle, hS_sq]
    have hMj_quad : ∀ ω,
        star (fun i ↦ Xj i ω) ⬝ᵥ (Mj ω *ᵥ fun i ↦ Xj i ω) =
          star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C *
              anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ
              anisotropicColVec A (W ω) j) := fun ω ↦ by
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ Xj i ω :=
        anisotropicColVec_eq_mulVec A (W ω) j
      rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      simp only [Mj, Matrix.mul_assoc]
    have hNj_quad : ∀ ω,
        star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) =
          star (anisotropicColVec A (W ω) j) ⬝ᵥ
            (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ
              anisotropicColVec A (W ω) j) := fun ω ↦ by
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ Xj i ω :=
        anisotropicColVec_eq_mulVec A (W ω) j
      rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have hdiff_pt : ∀ ω,
        ‖((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω)‖ ^ 2 ≤
          2 * (n : ℝ) ^ (-4 : ℤ) * (‖z‖ / z.im) ^ 2 *
            (‖star (fun i ↦ Xj i ω) ⬝ᵥ (Mj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Mj ω).trace‖ ^ 2 +
             (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 * (‖z‖ / z.im) ^ 2 *
               ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) -
                 (1 : ℝ) * (Nj ω).trace‖ ^ 2) :=
      fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      set βj := anisotropicBeta A (W ω) j z
      set d1 : ℂ := 1 + anisotropicQuadForm A (W ω) j z
      set d2 : ℂ := 1 + ((n : ℂ)⁻¹) * (ofRealMat A * Rj).trace
      set bj0 : ℂ := d2⁻¹
      set qj0 := ((n : ℂ)⁻¹) * (ofRealMat A * Rj * C * Rj).trace
      set Δq := star (fun i ↦ Xj i ω) ⬝ᵥ (Mj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Mj ω).trace
      set Δε := star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace
      have h1 : d1 ≠ 0 := one_add_anisotropicQuadForm_ne_zero A (W ω) j hz.ne'
      have h2 : d2 ≠ 0 := (hbj0_bound (W ω) j).1
      have hsub : d1 - d2 = ((n : ℂ)⁻¹) * Δε := by
        simp only [d1, d2, Rj, anisotropicQuadForm_def, ← hNj_quad ω, ← hNj_tr ω, Δε,
          Complex.ofReal_one, one_mul]
        ring
      have hβ_sub : βj - bj0 = -βj * bj0 * (((n : ℂ)⁻¹) * Δε) := by
        have hβ_eq : βj = d1⁻¹ := rfl
        rw [hβ_eq, show bj0 = d2⁻¹ from rfl, ← hsub]
        field_simp [h1, h2]
        ring
      have hident : ((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω) =
          -((n : ℂ)⁻¹) * (βj * (((n : ℂ)⁻¹) * Δq) - βj * bj0 * qj0 * (((n : ℂ)⁻¹) * Δε)) := by
        have htr_upd := trace_mul_anisotropicResolvent_sub_leaveOneOut A (W ω) C j hz.ne'
        have hq_eq : ((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((Rj * C * Rj) *ᵥ anisotropicColVec A (W ω) j)) - qj0 = ((n : ℂ)⁻¹) * Δq := by
          rw [← hMj_quad ω, show qj0 = ((n : ℂ)⁻¹) * (Mj ω).trace by rw [hMj_tr ω]]
          simp only [Δq, Complex.ofReal_one, one_mul]; ring
        have hfg : ((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω) =
            ((n : ℂ)⁻¹) * ((C * anisotropicResolvent A (W ω) z).trace - (C * Rj).trace) +
              ((n : ℂ)⁻¹) * bj0 * qj0 := by
          simp only [gMat, Rj, bj0, d2, qj0]; ring
        rw [hfg, htr_upd]
        linear_combination -((n : ℂ)⁻¹ * βj) * hq_eq - ((n : ℂ)⁻¹ * qj0) * hβ_sub
      rw [hident, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
      have htri : ‖βj * (((n : ℂ)⁻¹) * Δq) - βj * bj0 * qj0 * (((n : ℂ)⁻¹) * Δε)‖ ≤
          (‖z‖ / z.im) * (n : ℝ)⁻¹ * ‖Δq‖ +
            (‖z‖ / z.im) * (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) *
              (n : ℝ)⁻¹ * ‖Δε‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc]
          gcongr
          exact (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
        · simp only [norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc]
          have hβ := (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
          have hb0 := (hbj0_bound (W ω) j).2
          have hq0 := hqj0_bound (W ω) j
          gcongr
      have hsq_le : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      calc ((n : ℝ)⁻¹ *
            ‖βj * (((n : ℂ)⁻¹) * Δq) - βj * bj0 * qj0 * (((n : ℂ)⁻¹) * Δε)‖) ^ 2
          ≤ ((n : ℝ)⁻¹ * ((‖z‖ / z.im) * (n : ℝ)⁻¹ * ‖Δq‖ +
              (‖z‖ / z.im) * (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) *
                (n : ℝ)⁻¹ * ‖Δε‖)) ^ 2 := by gcongr
        _ ≤ (n : ℝ)⁻¹ ^ 2 * (2 * (((‖z‖ / z.im) * (n : ℝ)⁻¹ * ‖Δq‖) ^ 2 +
              ((‖z‖ / z.im) * (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) *
                (n : ℝ)⁻¹ * ‖Δε‖) ^ 2)) := by
            rw [mul_pow]; gcongr; exact hsq_le _ _
        _ = 2 * (n : ℝ) ^ (-4 : ℤ) * (‖z‖ / z.im) ^ 2 *
              (‖Δq‖ ^ 2 + (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 *
                (‖z‖ / z.im) ^ 2 * ‖Δε‖ ^ 2) := by
            have hinv4 : (n : ℝ) ^ (-4 : ℤ) = ((n : ℝ)⁻¹) ^ 4 := by
              rw [_root_.zpow_neg, zpow_ofNat, inv_pow]
            rw [hinv4]; ring
    have hXj_indep : iIndepFun Xj P := iIndepFun_col_complex hW.1 j
    have hXj_mem : ∀ i : Fin p, MemLp (Xj i) 4 P := fun i ↦ by
      have hm : AEMeasurable (Xj i) P :=
        Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry i j)
      refine MemLp.of_bound hm.aestronglyMeasurable K (.of_forall fun ω ↦ ?_)
      simpa [Xj, Complex.norm_real, Real.norm_eq_abs] using hW.2 ω i j
    have hXj_mean : ∀ i : Fin p, ∫ ω, Xj i ω ∂P = 0 := fun i ↦ by
      have hint_e : Integrable (fun ω ↦ W ω i j) P :=
        Integrable.of_bound (hW.1.aemeasurable_entry i j).aestronglyMeasurable K
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hW.2 ω i j)
      simpa [Xj, hW.1.integral_entry i j] using Complex.ofRealCLM.integral_comp_comm hint_e
    have hXj_var : ∀ i : Fin p, ∫ ω, ‖Xj i ω‖ ^ 2 ∂P = 1 := fun i ↦ by
      simpa [Xj, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hW.1.integral_sq_entry i j
    have hXj_m4 : ∀ i : Fin p, ∫ ω, ‖Xj i ω‖ ^ 4 ∂P ≤ M₄ := fun i ↦ by
      have hpow : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      simpa [Xj, Complex.norm_real, Real.norm_eq_abs, hpow] using
        hW.1.integral_pow_four_entry_le i j
    have hzero_col_indep := indepFun_zeroCol_col hW.1 j
    have hMj_fn_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        S * anisotropicResolvent A M z * C * anisotropicResolvent A M z * S) := by
      have hR := measurable_anisotropicResolvent (n := n) A z
      exact hmul_meas.comp ((hmul_meas.comp ((hmul_meas.comp
        ((hmul_meas.comp (measurable_const.prodMk hR)).prodMk measurable_const)).prodMk hR)).prodMk
          measurable_const)
    have hNj_fn_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        S * anisotropicResolvent A M z * S) := by
      have hR := measurable_anisotropicResolvent (n := n) A z
      exact hmul_meas.comp ((hmul_meas.comp (measurable_const.prodMk hR)).prodMk measurable_const)
    have hofRealVec_meas : Measurable (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ (v i : ℂ)) :=
      measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
    have hMj_meas : AEMeasurable Mj P :=
      hMj_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hNj_meas : AEMeasurable Nj P :=
      hNj_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hMj_indep : IndepFun Mj (fun ω i ↦ Xj i ω) P :=
      hzero_col_indep.comp hMj_fn_meas hofRealVec_meas
    have hNj_indep : IndepFun Nj (fun ω i ↦ Xj i ω) P :=
      hzero_col_indep.comp hNj_fn_meas hofRealVec_meas
    have hMj_sum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖Mj ω i k‖ ^ 2 ≤
        (p : ℝ) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4 := fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
      have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
      have hMj_op : ‖Mj ω‖ ≤ ‖A‖ * ‖C‖ / z.im ^ 2 := by
        have h1 : ‖Mj ω‖ ≤ ‖S‖ * ‖Rj‖ * ‖C‖ * ‖Rj‖ * ‖S‖ :=
          (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
              ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
                (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
        calc ‖Mj ω‖ ≤ ‖S‖ * z.im⁻¹ * ‖C‖ * z.im⁻¹ * ‖S‖ := h1.trans (by gcongr)
          _ = ‖S‖ ^ 2 * ‖C‖ / z.im ^ 2 := by rw [div_eq_mul_inv, sq, sq]; ring
          _ ≤ ‖A‖ * ‖C‖ / z.im ^ 2 := by gcongr
      refine (sum_norm_sq_le_card_mul_l2_opNorm_sq (Mj ω)).trans ?_
      have hsq : ‖Mj ω‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4 := by
        simpa [div_pow, mul_pow, ← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) hMj_op 2
      simpa [Fintype.card_fin, mul_assoc, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg p)
    have hNj_sum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖Nj ω i k‖ ^ 2 ≤
        (p : ℝ) * ‖A‖ ^ 2 / z.im ^ 2 := fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
      have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
      have hNj_op : ‖Nj ω‖ ≤ ‖A‖ / z.im := by
        have h1 : ‖Nj ω‖ ≤ ‖S‖ * ‖Rj‖ * ‖S‖ :=
          (Matrix.l2_opNorm_mul _ _).trans <|
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        calc ‖Nj ω‖ ≤ ‖S‖ * z.im⁻¹ * ‖S‖ := h1.trans (by gcongr)
          _ = ‖S‖ ^ 2 / z.im := by rw [div_eq_mul_inv, sq]; ring
          _ ≤ ‖A‖ / z.im := by gcongr
      refine (sum_norm_sq_le_card_mul_l2_opNorm_sq (Nj ω)).trans ?_
      simpa [Fintype.card_fin, div_pow, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNj_op 2) (Nat.cast_nonneg p)
    obtain ⟨hq_int, hq_bd⟩ := quadform_sub_trace_sq_le_of_sum_norm_sq
      hMj_meas hMj_indep hXj_indep hXj_mem hXj_mean hXj_var hXj_m4 hM4_nn (by positivity) hMj_sum
    obtain ⟨hε_int, hε_bd⟩ := quadform_sub_trace_sq_le_of_sum_norm_sq
      hNj_meas hNj_indep hXj_indep hXj_mem hXj_mean hXj_var hXj_m4 hM4_nn (by positivity) hNj_sum
    have hlhs_int : Integrable (fun ω ↦
        ‖((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω)‖ ^ 2) P := by
      have hL2 := hLf.sub (hLg j)
      simpa only [f, g, hofCols_W, fMat, Pi.sub_apply] using
        (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
    have hrhs_int := (hq_int.add (hε_int.const_mul
      ((((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 * (‖z‖ / z.im) ^ 2))).const_mul
      (2 * (n : ℝ) ^ (-4 : ℤ) * (‖z‖ / z.im) ^ 2)
    calc ∫ ω, ‖((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω)‖ ^ 2 ∂P
        ≤ ∫ ω, 2 * (n : ℝ) ^ (-4 : ℤ) * (‖z‖ / z.im) ^ 2 *
            (‖star (fun i ↦ Xj i ω) ⬝ᵥ (Mj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Mj ω).trace‖ ^ 2 +
             (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 * (‖z‖ / z.im) ^ 2 *
               ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) -
                 (1 : ℝ) * (Nj ω).trace‖ ^ 2) ∂P :=
          integral_mono hlhs_int hrhs_int hdiff_pt
      _ = 2 * (n : ℝ) ^ (-4 : ℤ) * (‖z‖ / z.im) ^ 2 *
            ((∫ ω, ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Mj ω *ᵥ fun i ↦ Xj i ω) -
                (1 : ℝ) * (Mj ω).trace‖ ^ 2 ∂P) +
             (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 * (‖z‖ / z.im) ^ 2 *
               ∫ ω, ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) -
                 (1 : ℝ) * (Nj ω).trace‖ ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add hq_int (hε_int.const_mul _), integral_const_mul]
      _ ≤ 2 * (n : ℝ) ^ (-4 : ℤ) * (‖z‖ / z.im) ^ 2 *
            (2 * M₄ * ((p : ℝ) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4) +
             (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 * (‖z‖ / z.im) ^ 2 *
               (2 * M₄ * ((p : ℝ) * ‖A‖ ^ 2 / z.im ^ 2))) := by
          gcongr
      _ = 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n : ℝ) ^ 3 * z.im ^ 4) := by
          rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hn_pos.ne', hz.ne']; ring
  calc ∑ j : Fin n,
        ∫ ω, ‖((n : ℂ)⁻¹) * (C * anisotropicResolvent A (W ω) z).trace - gMat j (W ω)‖ ^ 2 ∂P
      ≤ ∑ _j : Fin n,
          4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n : ℝ) ^ 3 * z.im ^ 4) := Finset.sum_le_sum fun j _ ↦ hsummand j
    _ = 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne', hz.ne']

/-- **Sharp `O(n⁻² η⁻¹⁰)` companion Stieltjes transform variance bound** (corollary with `C = 1`).
-/
theorem integral_norm_companionStieltjes_sub_integral_sq_le
    {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖companionStieltjes A (W ω) z - ∫ ω', companionStieltjes A (W ω') z ∂P‖ ^ 2 ∂P ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4) := by
  by_cases hp : p = 0
  · subst hp; simp [companionStieltjes_def]
  have h1 := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le
    hn hA hW (1 : Matrix (Fin p) (Fin p) ℂ) hz
  have hC1 : ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hdiff : ∀ ω, companionStieltjes A (W ω) z - ∫ ω', companionStieltjes A (W ω') z ∂P =
      ((n : ℂ)⁻¹) * ((1 : Matrix (Fin p) (Fin p) ℂ) * anisotropicResolvent A (W ω) z).trace -
      ∫ ω', ((n : ℂ)⁻¹) * ((1 : Matrix (Fin p) (Fin p) ℂ) *
        anisotropicResolvent A (W ω') z).trace ∂P := fun ω ↦ by
    have hint : Integrable (fun ω' ↦ ((n : ℂ)⁻¹) * (anisotropicResolvent A (W ω') z).trace) P := by
      have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
          (anisotropicResolvent A M z).trace) :=
        Finset.measurable_fun_sum Finset.univ fun i _ ↦
          (Matrix.measurable_apply (i := i) (j := i)).comp (measurable_anisotropicResolvent A z)
      refine Integrable.of_bound
        ((measurable_const.mul hm).aestronglyMeasurable.comp_aemeasurable hW.1.aemeasurable)
        ((n : ℝ)⁻¹ * ((p : ℝ) * z.im⁻¹)) (.of_forall fun ω' ↦ ?_)
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      simpa [Fintype.card_fin] using
        (Matrix.norm_trace_le_card_mul_l2_opNorm (anisotropicResolvent A (W ω') z)).trans
          (mul_le_mul_of_nonneg_left (l2_opNorm_anisotropicResolvent_le A (W ω') hz)
            (Nat.cast_nonneg (Fintype.card (Fin p))))
    simp only [companionStieltjes_def, one_mul, integral_add hint (integrable_const _),
      integral_const, probReal_univ, one_smul]
    ring
  simp_rw [hdiff]
  refine h1.trans ?_
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ ⟨0, hn⟩)
  have hsq1 : ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ^ 2 ≤ 1 := by
    nlinarith [hC1, norm_nonneg (1 : Matrix (Fin p) (Fin p) ℂ)]
  have hle : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ^ 2 ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 := by
    have hnn : 0 ≤ 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 := by positivity
    simpa using mul_le_mul_of_nonneg_left hsq1 hnn
  gcongr

/-- **Sharp `O(n⁻¹ η⁻⁶)` bilinear-form variance bound** for anisotropic sample covariance
resolvents: for any PSD `A`, bounded standardized array `W`, deterministic `u v : Fin p → ℂ`, and
`0 < z.im`,
`Var(uᴴ R(z) v) ≤ (M₄ + 3) ‖A‖² (∑ ‖u_i‖²) (∑ ‖v_i‖²) (‖z‖ / z.im)² / (n * z.im⁴)`. -/
theorem integral_norm_bilinear_anisotropicResolvent_sub_integral_sq_le
    {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (u v : Fin p → ℂ) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) -
        ∫ ω', star u ⬝ᵥ (anisotropicResolvent A (W ω') z *ᵥ v) ∂P‖ ^ 2 ∂P ≤
      (M₄ + 3) * ‖A‖ ^ 2 * (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) *
        (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct]
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_nn : 0 ≤ K :=
    (abs_nonneg (W (Classical.arbitrary Ω) h0 ⟨0, hn⟩)).trans (hW.2 _ h0 ⟨0, hn⟩)
  let cols : Fin n → Ω → Fin p → ℝ := fun j ω i ↦ W ω i j
  have hcols_meas : ∀ j, AEMeasurable (cols j) P := fun j ↦
    aemeasurable_pi_iff.2 fun i ↦ hW.1.aemeasurable_entry i j
  have hcols_indep : iIndepFun cols P := iIndepFun_cols hW.1
  have hofCols_W : ∀ ω, ofCols (fun j ↦ cols j ω) = W ω := fun ω ↦ by ext i j; rfl
  let fMat : Matrix (Fin p) (Fin n) ℝ → ℂ := fun M ↦
    star u ⬝ᵥ (anisotropicResolvent A M z *ᵥ v)
  let f : (Fin n → Fin p → ℝ) → ℂ := fun X ↦ fMat (ofCols X)
  let gMat : Fin n → Matrix (Fin p) (Fin n) ℝ → ℂ := fun j M ↦
    star u ⬝ᵥ (anisotropicLeaveOneOutResolvent A M j z *ᵥ v)
  let g : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j X ↦ gMat j (ofCols X)
  have hbilin_meas : Measurable (fun B : Matrix (Fin p) (Fin p) ℂ ↦ star u ⬝ᵥ (B *ᵥ v)) :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_const.mul <|
      Finset.measurable_fun_sum Finset.univ fun k _ ↦
        (Matrix.measurable_apply (i := i) (j := k)).mul measurable_const
  have hf_meas : Measurable f :=
    (hbilin_meas.comp (measurable_anisotropicResolvent A z)).comp measurable_ofCols
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    (hbilin_meas.comp (measurable_anisotropicLeaveOneOutResolvent A j z)).comp measurable_ofCols
  have hg_indep : ∀ j X y, g j (Function.update X j y) = g j X := fun j X y ↦ by
    simp only [g, gMat, anisotropicLeaveOneOutResolvent_def, zeroCol_ofCols_update]
  have hbilin_bd : ∀ B : Matrix (Fin p) (Fin p) ℂ, ‖B‖ ≤ z.im⁻¹ →
      ‖star u ⬝ᵥ (B *ᵥ v)‖ ≤ z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) :=
    fun B hB ↦ by
      let uE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 u
      let vE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 v
      have hinner : ⟪uE, B.toEuclideanLin vE⟫_ℂ = star u ⬝ᵥ (B *ᵥ v) := by
        simp [uE, vE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
      have huE : ‖uE‖ = √(∑ i : Fin p, ‖u i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg uE), EuclideanSpace.norm_sq_eq]
      have hvE : ‖vE‖ = √(∑ i : Fin p, ‖v i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg vE), EuclideanSpace.norm_sq_eq]
      calc ‖star u ⬝ᵥ (B *ᵥ v)‖ = ‖⟪uE, B.toEuclideanLin vE⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖uE‖ * ‖B.toEuclideanLin vE‖ := norm_inner_le_norm _ _
        _ ≤ ‖uE‖ * (‖B‖ * ‖vE‖) := by gcongr; exact B.l2_opNorm_mulVec vE
        _ ≤ ‖uE‖ * (z.im⁻¹ * ‖vE‖) := by gcongr
        _ = z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
            rw [huE, hvE]; ring
  have hLf : MemLp (fun ω ↦ f (fun j ↦ cols j ω)) 2 P :=
    MemLp.of_bound
      (hf_meas.aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 hcols_meas))
      (z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2))
      (.of_forall fun ω ↦ by
        simp only [f, hofCols_W, fMat]
        exact hbilin_bd _ (l2_opNorm_anisotropicResolvent_le A (W ω) hz))
  have hLg : ∀ j, MemLp (fun ω ↦ g j (fun k ↦ cols k ω)) 2 P := fun j ↦
    MemLp.of_bound
      ((hg_meas j).aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 hcols_meas))
      (z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2))
      (.of_forall fun ω ↦ by
        simp only [g, hofCols_W, gMat]
        exact hbilin_bd _ (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz))
  have hes := integral_norm_sub_integral_sq_le_efronStein hcols_meas hcols_indep hf_meas hLf
    hg_meas hg_indep hLg
  simp only [f, g, hofCols_W, fMat] at hes
  refine hes.trans ?_
  let S := ofRealMat (CFC.sqrt A)
  have hS_sym : Sᵀ = S := by
    rw [← ofRealMat_transpose]
    exact congrArg ofRealMat (by
      simpa [Matrix.IsHermitian] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have hsummand : ∀ j : Fin n,
      ∫ ω, ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - gMat j (W ω)‖ ^ 2 ∂P ≤
        (M₄ + 3) * ‖A‖ ^ 2 * (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) *
          (‖z‖ / z.im) ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 4) := fun j ↦ by
    let ξFn : Matrix (Fin p) (Fin n) ℝ → Fin p → ℂ := fun M ↦
      S *ᵥ ((anisotropicResolvent A M z)ᵀ *ᵥ star u)
    let ζFn : Matrix (Fin p) (Fin n) ℝ → Fin p → ℂ := fun M ↦
      S *ᵥ (anisotropicResolvent A M z *ᵥ v)
    let ξ : Ω → Fin p → ℂ := fun ω ↦ ξFn (zeroColP (W ω) j)
    let ζ : Ω → Fin p → ℂ := fun ω ↦ ζFn (zeroColP (W ω) j)
    have hξ_fn_meas : Measurable ξFn := by
      refine measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum Finset.univ fun k _ ↦
        measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun l _ ↦
          ((Matrix.measurable_apply (i := l) (j := k)).comp
            (measurable_anisotropicResolvent (n := n) A z)).mul measurable_const)
    have hζ_fn_meas : Measurable ζFn := by
      refine measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum Finset.univ fun k _ ↦
        measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun l _ ↦
          ((Matrix.measurable_apply (i := k) (j := l)).comp
            (measurable_anisotropicResolvent (n := n) A z)).mul measurable_const)
    have hξ_meas : AEMeasurable ξ P :=
      hξ_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hζ_meas : AEMeasurable ζ P :=
      hζ_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hindep_pair : IndepFun (fun ω ↦ (ξ ω, ζ ω)) (fun ω i ↦ W ω i j) P :=
      (indepFun_zeroCol_col hW.1 j).comp (hξ_fn_meas.prodMk hζ_fn_meas) measurable_id
    have hRj_sym : ∀ M : Matrix (Fin p) (Fin n) ℝ,
        (anisotropicResolvent A M z)ᵀ = anisotropicResolvent A M z := fun M ↦ by
      have hsym : (ofRealMat (anisotropicSampleCovariance A M) - z • 1)ᵀ =
          ofRealMat (anisotropicSampleCovariance A M) - z • 1 := by
        rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          ← ofRealMat_transpose,
          (by simpa [Matrix.IsHermitian] using (isHermitian_anisotropicSampleCovariance A M).eq :
            (anisotropicSampleCovariance A M)ᵀ = anisotropicSampleCovariance A M)]
      rw [anisotropicResolvent_def, Matrix.transpose_nonsing_inv, hsym]
    have hSRv_bdd : ∀ (v' : Fin p → ℂ) (ω : Ω),
        ∑ i : Fin p, ‖(S *ᵥ (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ v')) i‖ ^ 2 ≤
          ‖A‖ * (∑ i : Fin p, ‖v' i‖ ^ 2) / z.im ^ 2 := fun v' ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hRj_le : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
      calc ∑ i : Fin p, ‖(S *ᵥ (Rj *ᵥ v')) i‖ ^ 2
          ≤ ‖S‖ ^ 2 * ∑ k : Fin p, ‖(Rj *ᵥ v') k‖ ^ 2 := sum_norm_mulVec_sq_le S (Rj *ᵥ v')
        _ ≤ ‖A‖ * (z.im⁻¹ ^ 2 * ∑ i : Fin p, ‖v' i‖ ^ 2) := by
            gcongr
            exact (sum_norm_mulVec_sq_le Rj v').trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hRj_le 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = ‖A‖ * (∑ i : Fin p, ‖v' i‖ ^ 2) / z.im ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
    have hξ_bdd : ∀ ω, ∑ i : Fin p, ‖ξ ω i‖ ^ 2 ≤ ‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2 :=
      fun ω ↦ by
      have hstar_u : ∑ i : Fin p, ‖star u i‖ ^ 2 = ∑ i : Fin p, ‖u i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      simpa only [ξ, ξFn, anisotropicLeaveOneOutResolvent_def, hRj_sym, hstar_u] using
        hSRv_bdd (star u) ω
    have hζ_bdd : ∀ ω, ∑ i : Fin p, ‖ζ ω i‖ ^ 2 ≤ ‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2 :=
      fun ω ↦ hSRv_bdd v ω
    have hpt : ∀ ω,
        ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - gMat j (W ω)‖ ^ 2 ≤
          ((n : ℝ)⁻¹ * (‖z‖ / z.im)) ^ 2 *
            ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ^ 2 := fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      set vj := anisotropicColVec A (W ω) j
      have hupd := anisotropicResolvent_eq_leaveOneOut_sub A (W ω) j hz.ne'
      have hdiff_eq : star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - gMat j (W ω) =
          -((n : ℂ)⁻¹ * anisotropicBeta A (W ω) j z) *
            (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) := by
        simp only [gMat]
        rw [hupd, sub_mulVec, dotProduct_sub, sub_sub_cancel_left, smul_mulVec, dotProduct_smul,
          vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hvj : vj = S *ᵥ fun i ↦ (W ω i j : ℂ) := anisotropicColVec_eq_mulVec A (W ω) j
        have h1 : star u ⬝ᵥ (Rj *ᵥ vj) = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω := by
          rw [hvj]
          calc star u ⬝ᵥ (Rj *ᵥ (S *ᵥ fun i ↦ (W ω i j : ℂ)))
              = (star u ᵥ* (Rj * S)) ⬝ᵥ (fun i ↦ (W ω i j : ℂ)) := by
                rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ((Rj * S)ᵀ *ᵥ star u) := by
                rw [dotProduct_comm, Matrix.mulVec_transpose]
            _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω := by
                rw [Matrix.transpose_mul, hS_sym, ← Matrix.mulVec_mulVec]; rfl
        have h2 : (star vj ᵥ* Rj) ⬝ᵥ v = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω := by
          have hsv : star vj = S *ᵥ fun i ↦ (W ω i j : ℂ) := by
            rw [show star vj = vj from star_anisotropicColVec A (W ω) j, hvj]
          rw [hsv]
          calc (S *ᵥ fun i ↦ (W ω i j : ℂ)) ᵥ* Rj ⬝ᵥ v
              = (S *ᵥ fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = (Rj *ᵥ v) ⬝ᵥ (S *ᵥ fun i ↦ (W ω i j : ℂ)) := dotProduct_comm _ _
            _ = ((Rj *ᵥ v) ᵥ* S) ⬝ᵥ (fun i ↦ (W ω i j : ℂ)) := Matrix.dotProduct_mulVec _ _ _
            _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Sᵀ *ᵥ (Rj *ᵥ v)) := by
                rw [dotProduct_comm, Matrix.mulVec_transpose]
            _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω := by rw [hS_sym]; rfl
        change -(((n : ℂ)⁻¹ * anisotropicBeta A (W ω) j z) *
            ((star vj ᵥ* Rj ⬝ᵥ v) * (star u ⬝ᵥ Rj *ᵥ vj))) = _
        rw [h1, h2]
        ring
      rw [hdiff_eq, norm_mul, norm_neg, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      gcongr
      exact (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
    have hM4_nn : 0 ≤ M₄ :=
      (integral_nonneg fun ω ↦ by positivity).trans (hW.1.integral_pow_four_entry_le h0 j)
    have hX_col_indep : iIndepFun (fun (i : Fin p) ω ↦ W ω i j) P :=
      hW.1.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)
    have h4bd := integral_norm_dotProduct_mul_dotProduct_sq_le_of_indepFun
      hX_col_indep (fun i ↦ hW.1.aemeasurable_entry i j)
      (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
      (fun i ↦ hW.1.integral_sq_entry i j) (fun i ↦ hW.1.integral_pow_four_entry_le i j)
      hM4_nn hξ_meas hζ_meas hindep_pair (by positivity) (by positivity) hξ_bdd hζ_bdd
    have hlhs_int : Integrable (fun ω ↦
        ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - gMat j (W ω)‖ ^ 2) P := by
      have hL2 := hLf.sub (hLg j)
      simpa only [f, g, hofCols_W, fMat, Pi.sub_apply] using
        (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
    have hrhs_int : Integrable (fun ω ↦
        ((n : ℝ)⁻¹ * (‖z‖ / z.im)) ^ 2 *
          ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ^ 2) P := by
      have hdot₁ : AEMeasurable (fun ω ↦ (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω) P :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            (hW.1.aemeasurable_entry i j)).mul
            ((measurable_pi_apply i).comp_aemeasurable hξ_meas)
      have hdot₂ : AEMeasurable (fun ω ↦ (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω) P :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            (hW.1.aemeasurable_entry i j)).mul
            ((measurable_pi_apply i).comp_aemeasurable hζ_meas)
      refine Integrable.of_bound
        ((((hdot₁.mul hdot₂).norm).pow_const 2).aestronglyMeasurable.const_mul _)
        (((n : ℝ)⁻¹ * (‖z‖ / z.im)) ^ 2 *
          (((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2)) *
          ((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2))))
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [norm_mul, mul_pow]
      refine mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)
      · exact (norm_dotProduct_real_sq_le (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) (ξ ω)).trans
          (mul_le_mul_of_nonneg_left (hξ_bdd ω) (by positivity))
      · exact (norm_dotProduct_real_sq_le (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) (ζ ω)).trans
          (mul_le_mul_of_nonneg_left (hζ_bdd ω) (by positivity))
    calc ∫ ω, ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - gMat j (W ω)‖ ^ 2 ∂P
        ≤ ∫ ω, ((n : ℝ)⁻¹ * (‖z‖ / z.im)) ^ 2 *
            ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ^ 2 ∂P :=
          integral_mono hlhs_int hrhs_int hpt
      _ = ((n : ℝ)⁻¹ * (‖z‖ / z.im)) ^ 2 *
            ∫ ω, ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ ((n : ℝ)⁻¹ * (‖z‖ / z.im)) ^ 2 *
            ((M₄ + 3) * (‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2) *
              (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2)) := by
          gcongr
      _ = (M₄ + 3) * ‖A‖ ^ 2 * (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) *
            (‖z‖ / z.im) ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 4) := by
          field_simp [hn_pos.ne', hz.ne']
  calc ∑ j : Fin n,
        ∫ ω, ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - gMat j (W ω)‖ ^ 2 ∂P
      ≤ ∑ _j : Fin n,
          (M₄ + 3) * ‖A‖ ^ 2 * (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) *
            (‖z‖ / z.im) ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 4) :=
        Finset.sum_le_sum fun j _ ↦ hsummand j
    _ = (M₄ + 3) * ‖A‖ ^ 2 * (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) *
          (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne', hz.ne']

end ResolventVariance

end ProbabilityTheory
