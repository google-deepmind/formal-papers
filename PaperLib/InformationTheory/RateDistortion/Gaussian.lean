module

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Remote

import PaperLib.InformationTheory.RateDistortion.GaussianExt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Reverse Water-Filling Invariance, Remote MMSE Reduction, and 1D Real Gaussian Rate-Distortion

This module establishes three structural bridges connecting the reverse water-filling calculus,
remote indirect rate-distortion coding under additive independent error, and Shannon's closed-form
rate-distortion theorem for a real univariate Gaussian source:

1. **Reverse water-filling invariance and zero-eigenvalue reduction**: equivalence reindexing
   invariance (`reverseWaterfillRate_equiv`, `reverseWaterfillDist_equiv`,
   `reverseWaterfillLevel_equiv`, `gaussianRateDistortion_equiv`, `gaussianDistortionRate_equiv`),
   reduction of nonnegative eigenvalue profiles to strictly positive coordinates
   (`reverseWaterfillRate_subtype_pos`, `reverseWaterfillDist_subtype_pos`,
   `reverseWaterfillLevel_subtype_pos`, `gaussianRateDistortion_subtype_pos`,
   `gaussianDistortionRate_subtype_pos`), and empty-index evaluations
   (`gaussianRateDistortion_of_isEmpty`, `gaussianDistortionRate_of_isEmpty`).
2. **Remote-to-direct orthogonal reduction for squared Euclidean distortion**: for any observation
   law $P_Y$, square-integrable measurable estimator $g(Y)$, and independent zero-mean
   finite-variance error $E$ with $X = g(Y) + E$ and $D_{\mathrm{mmse}} = \mathbb{E}[\|E\|^2]$,
   exact reductions of `remoteInfoRateDistortion` and `remoteInfoDistortionRate` to `P_Y.map g`.
3. **1D real Gaussian rate-distortion theorem**: exact evaluation `infoRateDistortion_gaussianReal`
   for centered univariate Gaussian sources $\mathcal{N}(0, v)$ under squared error distortion,
   factored onto `InformationTheory.RateDistortion.rateDistortion_gaussianReal`.

## Main declarations

- `InformationTheory.reverseWaterfillRate_equiv`, `InformationTheory.reverseWaterfillDist_equiv`,
  `InformationTheory.reverseWaterfillLevel_equiv`, `InformationTheory.gaussianRateDistortion_equiv`,
  `InformationTheory.gaussianDistortionRate_equiv`.
- `InformationTheory.reverseWaterfillRate_subtype_pos`,
  `InformationTheory.reverseWaterfillDist_subtype_pos`,
  `InformationTheory.reverseWaterfillLevel_subtype_pos`,
  `InformationTheory.gaussianRateDistortion_subtype_pos`,
  `InformationTheory.gaussianDistortionRate_subtype_pos`.
- `InformationTheory.gaussianRateDistortion_of_isEmpty`,
  `InformationTheory.gaussianDistortionRate_of_isEmpty`.
- `InformationTheory.sqEuclideanDist`, `InformationTheory.sqEuclideanDist_def`,
  `InformationTheory.sqEuclideanDist_apply`, `InformationTheory.measurable_sqEuclideanDist`.
- `InformationTheory.remoteInfoRateDistortion_eq_infoRateDistortion_add_indep`,
  `InformationTheory.remoteInfoDistortionRate_eq_infoDistortionRate_add_indep`.
- `InformationTheory.infoRateDistortion_gaussianReal`.

## References

* Mahdi Barzegar Khalilsarai, Yi Song, Tianyu Yang, Giuseppe Caire, *FDD Massive MIMO Channel
  Training Optimal Rate Distortion Bounds and the Efficiency of one-shot Schemes*,
  arXiv:2207.10591 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

/-! ### Reverse water-filling reindexing, zero-eigenvalue reduction, and empty index sets -/

section WaterfillInvariance

/-- Reindexing a finite variance profile by an equivalence preserves `reverseWaterfillRate`. -/
theorem reverseWaterfillRate_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (γ : ℝ) :
    reverseWaterfillRate (lam ∘ e) γ = reverseWaterfillRate lam γ := by
  rw [reverseWaterfillRate_def, reverseWaterfillRate_def]
  exact e.sum_comp fun i ↦ max 0 (Real.logb 2 (lam i / γ))

/-- Reindexing a finite variance profile by an equivalence preserves `reverseWaterfillDist`. -/
theorem reverseWaterfillDist_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (γ : ℝ) :
    reverseWaterfillDist (lam ∘ e) γ = reverseWaterfillDist lam γ := by
  rw [reverseWaterfillDist_def, reverseWaterfillDist_def]
  exact e.sum_comp fun i ↦ min γ (lam i)

/-- Reindexing a finite variance profile by an equivalence preserves `reverseWaterfillLevel`. -/
theorem reverseWaterfillLevel_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (Dq : ℝ) :
    reverseWaterfillLevel (lam ∘ e) Dq = reverseWaterfillLevel lam Dq := by
  have hsup : (Finset.univ.sup fun j : κ ↦ Real.toNNReal ((lam ∘ e) j)) =
      Finset.univ.sup fun i : ι ↦ Real.toNNReal (lam i) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun j _ ↦ Finset.le_sup (f := fun i ↦ Real.toNNReal (lam i))
        (Finset.mem_univ (e j))
    · exact Finset.sup_le fun i _ ↦ by
        simpa [Function.comp_apply] using
          Finset.le_sup (f := fun j : κ ↦ Real.toNNReal ((lam ∘ e) j)) (Finset.mem_univ (e.symm i))
  simp_rw [reverseWaterfillLevel_def, hsup, reverseWaterfillDist_equiv]

/-- Reindexing a finite variance profile by an equivalence preserves `gaussianRateDistortion`. -/
theorem gaussianRateDistortion_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (Dq : ℝ) :
    gaussianRateDistortion (lam ∘ e) Dq = gaussianRateDistortion lam Dq := by
  rw [gaussianRateDistortion_def, gaussianRateDistortion_def,
    reverseWaterfillLevel_equiv, reverseWaterfillRate_equiv]

/-- Reindexing a finite variance profile by an equivalence preserves `gaussianDistortionRate`. -/
theorem gaussianDistortionRate_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (R : ℝ) :
    gaussianDistortionRate (lam ∘ e) R = gaussianDistortionRate lam R := by
  rw [gaussianDistortionRate_def, gaussianDistortionRate_def]
  dsimp only [Function.comp_apply]
  rw [e.sum_comp fun i ↦ max 0 (lam i)]
  simp_rw [reverseWaterfillRate_equiv, reverseWaterfillDist_equiv]

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`reverseWaterfillRate` for all water levels `γ : ℝ`. -/
theorem reverseWaterfillRate_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (γ : ℝ) :
    reverseWaterfillRate (fun i : { i : ι // 0 < lam i } ↦ lam i.val) γ =
      reverseWaterfillRate lam γ := by
  classical
  rw [reverseWaterfillRate_def, reverseWaterfillRate_def]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : ι ↦ 0 < lam i) (fun i : ι ↦ max 0 (Real.logb 2 (lam i / γ)))
  have hzero : ∑ i : { i : ι // ¬ 0 < lam i }, max 0 (Real.logb 2 (lam i.val / γ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : lam i.val = 0 := le_antisymm (not_lt.mp i.property) (hlam i.val)
      simp [hi]
  rw [hzero, add_zero] at hsplit
  convert hsplit

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`reverseWaterfillDist` for all nonnegative water levels `0 ≤ γ`. -/
theorem reverseWaterfillDist_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) {γ : ℝ} (hγ : 0 ≤ γ) :
    reverseWaterfillDist (fun i : { i : ι // 0 < lam i } ↦ lam i.val) γ =
      reverseWaterfillDist lam γ := by
  classical
  rw [reverseWaterfillDist_def, reverseWaterfillDist_def]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : ι ↦ 0 < lam i) (fun i : ι ↦ min γ (lam i))
  have hzero : ∑ i : { i : ι // ¬ 0 < lam i }, min γ (lam i.val) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : lam i.val = 0 := le_antisymm (not_lt.mp i.property) (hlam i.val)
      rw [hi, min_eq_right hγ]
  rw [hzero, add_zero] at hsplit
  convert hsplit

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`reverseWaterfillLevel` for every distortion threshold `Dq : ℝ`. -/
theorem reverseWaterfillLevel_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (Dq : ℝ) :
    reverseWaterfillLevel (fun i : { i : ι // 0 < lam i } ↦ lam i.val) Dq =
      reverseWaterfillLevel lam Dq := by
  have hsup : (Finset.univ.sup fun i : { i : ι // 0 < lam i } ↦ Real.toNNReal (lam i.val)) =
      Finset.univ.sup fun i : ι ↦ Real.toNNReal (lam i) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun j ↦ Real.toNNReal (lam j))
        (Finset.mem_univ i.val)
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : 0 < lam i
      · exact Finset.le_sup
          (f := fun j : { j : ι // 0 < lam j } ↦ Real.toNNReal (lam j.val))
          (Finset.mem_univ ⟨i, hi⟩)
      · have hi0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
        simp [hi0]
  rw [reverseWaterfillLevel_def, reverseWaterfillLevel_def, hsup]
  congr 1
  ext γ
  exact and_congr_right fun hγ ↦ and_congr_right fun _ ↦ by
    rw [reverseWaterfillDist_subtype_pos hlam hγ]

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`gaussianRateDistortion` for every distortion threshold `Dq : ℝ`. -/
theorem gaussianRateDistortion_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (Dq : ℝ) :
    gaussianRateDistortion (fun i : { i : ι // 0 < lam i } ↦ lam i.val) Dq =
      gaussianRateDistortion lam Dq := by
  rw [gaussianRateDistortion_def, gaussianRateDistortion_def,
    reverseWaterfillLevel_subtype_pos hlam Dq, reverseWaterfillRate_subtype_pos hlam]

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`gaussianDistortionRate` for every rate threshold `R : ℝ`. -/
theorem gaussianDistortionRate_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (R : ℝ) :
    gaussianDistortionRate (fun i : { i : ι // 0 < lam i } ↦ lam i.val) R =
      gaussianDistortionRate lam R := by
  classical
  rw [gaussianDistortionRate_def, gaussianDistortionRate_def]
  split_ifs with hR
  · have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun i : ι ↦ 0 < lam i) (fun i : ι ↦ max 0 (lam i))
    have hzero : ∑ i : { i : ι // ¬ 0 < lam i }, max 0 (lam i.val) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi : lam i.val = 0 := le_antisymm (not_lt.mp i.property) (hlam i.val)
        simp [hi]
    rw [hzero, add_zero] at hsplit
    convert hsplit
  · have hset :
        { γ : ℝ | 0 < γ ∧
            reverseWaterfillRate (fun i : { i : ι // 0 < lam i } ↦ lam i.val) γ ≤ R } =
          { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } := by
      ext γ
      simp only [Set.mem_ofPred_eq, reverseWaterfillRate_subtype_pos hlam]
    rw [hset]
    have hsInf_nonneg : 0 ≤ sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } :=
      Real.sInf_nonneg fun _ hγ ↦ hγ.1.le
    exact reverseWaterfillDist_subtype_pos hlam hsInf_nonneg

/-- On an empty index type, `gaussianRateDistortion` vanishes for every distortion threshold. -/
@[simp]
theorem gaussianRateDistortion_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (lam : ι → ℝ) (Dq : ℝ) :
    gaussianRateDistortion lam Dq = 0 := by
  rw [gaussianRateDistortion_def, reverseWaterfillRate_def]
  simp

/-- On an empty index type, `gaussianDistortionRate` vanishes for every rate threshold. -/
@[simp]
theorem gaussianDistortionRate_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (lam : ι → ℝ) (R : ℝ) :
    gaussianDistortionRate lam R = 0 := by
  rw [gaussianDistortionRate_def, reverseWaterfillDist_def]
  split_ifs <;> simp

end WaterfillInvariance

/-! ### Remote-to-direct orthogonal reduction for squared Euclidean distortion -/

section RemoteMMSE

/-- Squared Euclidean distance on `Fin n → ℂ`:
`sqEuclideanDist n x y = ∑ i : Fin n, ‖x i - y i‖ ^ 2`. -/
@[expose] def sqEuclideanDist (n : ℕ) (x y : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖x i - y i‖ ^ 2

/-- Definitional unfolding of `InformationTheory.sqEuclideanDist`. -/
lemma sqEuclideanDist_def (n : ℕ) (x y : Fin n → ℂ) :
    sqEuclideanDist n x y = ∑ i : Fin n, ‖x i - y i‖ ^ 2 := rfl

/-- Evaluation of `InformationTheory.sqEuclideanDist`. -/
@[simp]
theorem sqEuclideanDist_apply (n : ℕ) (x y : Fin n → ℂ) :
    sqEuclideanDist n x y = ∑ i : Fin n, ‖x i - y i‖ ^ 2 := rfl

/-- `Function.uncurry (sqEuclideanDist n)` is Borel measurable on `(Fin n → ℂ) × (Fin n → ℂ)`. -/
@[fun_prop]
theorem measurable_sqEuclideanDist (n : ℕ) :
    Measurable (Function.uncurry (sqEuclideanDist n)) := by
  unfold Function.uncurry sqEuclideanDist
  fun_prop

private lemma norm_add_sq_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u.re * v.re + u.im * v.im) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

private lemma norm_add_sq_le_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_complex, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]

private lemma snd_map_add_indep_eq {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [SFinite P_Y] (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    {g : γ → Fin n → ℂ} (hg : Measurable g) :
    ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))).snd = P_Y := by
  have hφ : Measurable (fun q : (Fin n → ℂ) × γ ↦ (g q.2 + q.1, q.2)) :=
    ((hg.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.snd_apply hs, Measure.map_apply hφ (measurable_snd hs),
    show (fun q : (Fin n → ℂ) × γ ↦ (g q.2 + q.1, q.2)) ⁻¹' (Prod.snd ⁻¹' s) =
      Set.univ ×ˢ s from by ext ⟨e, y⟩; simp,
    Measure.prod_prod, measure_univ, one_mul]

private lemma remoteJointMeasure_add_indep_eq {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] {g : γ → Fin n → ℂ} (hg : Measurable g)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (κ : ProbabilityTheory.Kernel γ (Fin n → ℂ)) [IsMarkovKernel κ] :
    remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ =
      (μ_err.prod (P_Y ⊗ₘ κ)).map (fun w ↦ ((g w.2.1 + w.1, w.2.1), w.2.2)) := by
  let φ : (Fin n → ℂ) × γ → (Fin n → ℂ) × γ := fun q ↦ (g q.2 + q.1, q.2)
  let ψ : (Fin n → ℂ) × (γ × (Fin n → ℂ)) → ((Fin n → ℂ) × γ) × (Fin n → ℂ) :=
    fun w ↦ ((g w.2.1 + w.1, w.2.1), w.2.2)
  have hφ : Measurable φ := ((hg.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  have hψ : Measurable ψ :=
    (((hg.comp (measurable_fst.comp measurable_snd)).add measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [remoteJointMeasure_def, Measure.lintegral_compProd hf]
  simp_rw [ProbabilityTheory.Kernel.comap_apply]
  have hmeas_inner : Measurable fun p : (Fin n → ℂ) × γ ↦ ∫⁻ z, f (p, z) ∂(κ p.2) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := κ.comap Prod.snd measurable_snd) hf
  rw [lintegral_map hmeas_inner hφ]
  have hmeas_prod :
      Measurable fun q : (Fin n → ℂ) × γ ↦ ∫⁻ z, f (φ q, z) ∂(κ q.2) :=
    hmeas_inner.comp hφ
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hmeas_psi : Measurable (f ∘ ψ) := hf.comp hψ
  conv_rhs =>
    rw [lintegral_map hf hψ, show (fun z ↦ f (ψ z)) = f ∘ ψ from rfl,
      lintegral_prod _ hmeas_psi.aemeasurable]
  refine lintegral_congr fun e ↦ ?_
  have hmeas_e : Measurable fun yz : γ × (Fin n → ℂ) ↦ f (ψ (e, yz)) :=
    hmeas_psi.comp (measurable_const.prodMk measurable_id)
  rw [show (fun yz : γ × (Fin n → ℂ) ↦ (f ∘ ψ) (e, yz)) = fun yz ↦ f (ψ (e, yz)) from rfl,
    Measure.lintegral_compProd hmeas_e]

private lemma integrable_sqEuclideanDist_remoteJointMeasure_iff
    {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] {g : γ → Fin n → ℂ} (hg : Measurable g)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (herr_lp : ∀ i, MemLp (fun e ↦ e i) 2 μ_err) (herr_mean : ∀ i, ∫ e, e i ∂μ_err = 0)
    (κ : ProbabilityTheory.Kernel γ (Fin n → ℂ)) [IsMarkovKernel κ] :
    (Integrable (fun w ↦ sqEuclideanDist n w.1.1 w.2)
        (remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ) ↔
      Integrable (fun w ↦ sqEuclideanDist n w.1 w.2)
        ((P_Y ⊗ₘ κ).map (Prod.map g id))) ∧
    (Integrable (fun w ↦ sqEuclideanDist n w.1 w.2) ((P_Y ⊗ₘ κ).map (Prod.map g id)) →
      ∫ w, sqEuclideanDist n w.1.1 w.2
          ∂(remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ) =
        (∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err) +
          ∫ w, sqEuclideanDist n w.1 w.2 ∂((P_Y ⊗ₘ κ).map (Prod.map g id))) := by
  let Q : Measure (γ × (Fin n → ℂ)) := P_Y ⊗ₘ κ
  let ρ : Measure ((Fin n → ℂ) × (Fin n → ℂ)) := Q.map (Prod.map g id)
  let ψ : (Fin n → ℂ) × (γ × (Fin n → ℂ)) → ((Fin n → ℂ) × γ) × (Fin n → ℂ) :=
    fun w ↦ ((g w.2.1 + w.1, w.2.1), w.2.2)
  have hψ : Measurable ψ :=
    (((hg.comp (measurable_fst.comp measurable_snd)).add measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hrem_eq :
      remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ =
        (μ_err.prod Q).map ψ :=
    remoteJointMeasure_add_indep_eq P_Y hg μ_err κ
  have herr_sq_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ ‖e i‖ ^ 2) μ_err :=
    fun i ↦ (herr_lp i).norm.integrable_sq
  have herr_re_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ (e i).re) μ_err :=
    fun i ↦ ((herr_lp i).integrable one_le_two).re
  have herr_im_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ (e i).im) μ_err :=
    fun i ↦ ((herr_lp i).integrable one_le_two).im
  have herr_re_zero : ∀ i : Fin n, ∫ e : Fin n → ℂ, (e i).re ∂μ_err = 0 := fun i ↦ by
    rw [← RCLike.re_eq_complex_re, integral_re ((herr_lp i).integrable one_le_two),
      herr_mean i, RCLike.zero_re]
  have herr_im_zero : ∀ i : Fin n, ∫ e : Fin n → ℂ, (e i).im ∂μ_err = 0 := fun i ↦ by
    rw [← RCLike.im_eq_complex_im, integral_im ((herr_lp i).integrable one_le_two),
      herr_mean i, RCLike.zero_im]
  have hmeas_g : ∀ i : Fin n, Measurable fun yz : γ × (Fin n → ℂ) ↦ g yz.1 i :=
    fun i ↦ (measurable_pi_apply i).comp (hg.comp measurable_fst)
  have hmeas_z : ∀ i : Fin n, Measurable fun yz : γ × (Fin n → ℂ) ↦ yz.2 i :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hmeas_diff : ∀ i : Fin n,
      Measurable fun yz : γ × (Fin n → ℂ) ↦ g yz.1 i - yz.2 i :=
    fun i ↦ (hmeas_g i).sub (hmeas_z i)
  have hmeas_err : ∀ i : Fin n, Measurable fun e : Fin n → ℂ ↦ e i :=
    fun i ↦ measurable_pi_apply i
  have hint_ρ_iff :
      Integrable (fun w ↦ sqEuclideanDist n w.1 w.2) ρ ↔
        Integrable (fun yz : γ × (Fin n → ℂ) ↦ ∑ i : Fin n, ‖g yz.1 i - yz.2 i‖ ^ 2) Q := by
    dsimp only [ρ]
    rw [integrable_map_measure (g := fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
      ((measurable_sqEuclideanDist n).comp
        (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
      (hg.prodMap measurable_id).aemeasurable]
    rfl
  have hint_rem_iff :
      Integrable (fun w ↦ sqEuclideanDist n w.1.1 w.2) (remoteJointMeasure
          ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ) ↔
        Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ∑ i : Fin n, ‖(g w.2.1 i - w.2.2 i) + w.1 i‖ ^ 2) (μ_err.prod Q) := by
    rw [hrem_eq]
    have hmem_iff := integrable_map_measure (μ := μ_err.prod Q)
      (g := fun w : ((Fin n → ℂ) × γ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1.1 w.2)
      ((measurable_sqEuclideanDist n).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      hψ.aemeasurable
    refine hmem_iff.trans (integrable_congr (ae_of_all _ fun w ↦ ?_))
    simp only [Function.comp_apply, ψ, sqEuclideanDist_apply, Pi.add_apply, add_sub_right_comm]
  have hsnd_prod : (μ_err.prod Q).map Prod.snd = Q := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hiff :
      Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ∑ i : Fin n, ‖(g w.2.1 i - w.2.2 i) + w.1 i‖ ^ 2) (μ_err.prod Q) ↔
        Integrable (fun yz : γ × (Fin n → ℂ) ↦ ∑ i : Fin n, ‖g yz.1 i - yz.2 i‖ ^ 2) Q := by
    constructor
    · intro hsum
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hterm : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ‖(g w.2.1 i - w.2.2 i) + w.1 i‖ ^ 2) (μ_err.prod Q) := by
        refine hsum.mono' (((((hmeas_diff i).comp measurable_snd).add
          ((hmeas_err i).comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable)
          (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(g w.2.1 j - w.2.2 j) + w.1 j‖)
          (Finset.mem_univ i)
      have herr_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
          (μ_err.prod Q) := by
        simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
      have hdiff_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
        refine ((hterm.const_mul 2).add (herr_w.const_mul 2)).mono'
          ((((hmeas_diff i).comp measurable_snd).norm.pow_const 2).aestronglyMeasurable)
          (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := norm_add_sq_le_complex ((g w.2.1 i - w.2.2 i) + w.1 i) (-w.1 i)
        simpa [add_assoc, norm_neg] using hle
      rw [← hsnd_prod, integrable_map_measure
        ((hmeas_diff i).norm.pow_const 2).aestronglyMeasurable measurable_snd.aemeasurable]
      exact hdiff_w
    · intro hsum
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hterm : Integrable (fun yz : γ × (Fin n → ℂ) ↦ ‖g yz.1 i - yz.2 i‖ ^ 2) Q := by
        refine hsum.mono' ((hmeas_diff i).norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun yz ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖g yz.1 j - yz.2 j‖) (Finset.mem_univ i)
      have hdiff_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
        simpa using (integrable_const (1 : ℝ) : Integrable _ μ_err).mul_prod hterm
      have herr_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
          (μ_err.prod Q) := by
        simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
      refine ((hdiff_w.const_mul 2).add (herr_w.const_mul 2)).mono'
        (((((hmeas_diff i).comp measurable_snd).add
          ((hmeas_err i).comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_add_sq_le_complex (g w.2.1 i - w.2.2 i) (w.1 i)
  refine ⟨hint_rem_iff.trans (hiff.trans hint_ρ_iff.symm), fun hρ_int ↦ ?_⟩
  have hQ_int : Integrable (fun yz : γ × (Fin n → ℂ) ↦ ∑ i : Fin n, ‖g yz.1 i - yz.2 i‖ ^ 2) Q :=
    hint_ρ_iff.mp hρ_int
  have hQ_term : ∀ i : Fin n,
      Integrable (fun yz : γ × (Fin n → ℂ) ↦ ‖g yz.1 i - yz.2 i‖ ^ 2) Q := fun i ↦ by
    refine hQ_int.mono' ((hmeas_diff i).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun yz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖g yz.1 j - yz.2 j‖) (Finset.mem_univ i)
  have hQ_lp : ∀ i : Fin n, MemLp (fun yz : γ × (Fin n → ℂ) ↦ g yz.1 i - yz.2 i) 2 Q :=
    fun i ↦ (memLp_two_iff_integrable_sq_norm (hmeas_diff i).aestronglyMeasurable).mpr (hQ_term i)
  have hQ_re : ∀ i : Fin n, Integrable (fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).re) Q :=
    fun i ↦ ((hQ_lp i).integrable one_le_two).re
  have hQ_im : ∀ i : Fin n, Integrable (fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).im) Q :=
    fun i ↦ ((hQ_lp i).integrable one_le_two).im
  rw [hrem_eq, integral_map
    (f := fun w : ((Fin n → ℂ) × γ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1.1 w.2)
    hψ.aemeasurable
    ((measurable_sqEuclideanDist n).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable]
  have hψ_eq :
      (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ sqEuclideanDist n (ψ w).1.1 (ψ w).2) =
        fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ∑ i : Fin n, (‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2 +
            2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
              (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) := by
    ext w
    simp only [ψ, sqEuclideanDist_apply, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_right_comm, norm_add_sq_complex]
  rw [hψ_eq]
  have hterm_int : ∀ i : Fin n, Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
      ‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2 +
        2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
          (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) (μ_err.prod Q) := fun i ↦ by
    have h1 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
      simpa using (integrable_const (1 : ℝ) : Integrable _ μ_err).mul_prod (hQ_term i)
    have h2 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
        (μ_err.prod Q) := by
      simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
    have h3 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).re * (w.1 i).re) (μ_err.prod Q) := by
      simpa only [mul_comm] using (herr_re_int i).mul_prod (hQ_re i)
    have h4 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).im * (w.1 i).im) (μ_err.prod Q) := by
      simpa only [mul_comm] using (herr_im_int i).mul_prod (hQ_im i)
    exact (h1.add h2).add ((h3.add h4).const_mul 2)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hterm_eval : ∀ i : Fin n,
      (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        (‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2 +
          2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
            (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) ∂(μ_err.prod Q)) =
        (∫ e : Fin n → ℂ, ‖e i‖ ^ 2 ∂μ_err) +
          ∫ yz : γ × (Fin n → ℂ), ‖g yz.1 i - yz.2 i‖ ^ 2 ∂Q := fun i ↦ by
    have h1 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
      simpa using (integrable_const (1 : ℝ) : Integrable _ μ_err).mul_prod (hQ_term i)
    have h2 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
        (μ_err.prod Q) := by
      simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
    have h3 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (w.1 i).re * (g w.2.1 i - w.2.2 i).re) (μ_err.prod Q) :=
      (herr_re_int i).mul_prod (hQ_re i)
    have h4 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (w.1 i).im * (g w.2.1 i - w.2.2 i).im) (μ_err.prod Q) :=
      (herr_im_int i).mul_prod (hQ_im i)
    have h3' : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).re * (w.1 i).re) (μ_err.prod Q) := by
      simpa only [mul_comm] using h3
    have h4' : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).im * (w.1 i).im) (μ_err.prod Q) := by
      simpa only [mul_comm] using h4
    have h12 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        ‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2) (μ_err.prod Q) := h1.add h2
    have h34 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
          (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) (μ_err.prod Q) :=
      (h3'.add h4').const_mul 2
    have h3_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        (g w.2.1 i - w.2.2 i).re * (w.1 i).re ∂(μ_err.prod Q)) = 0 := by
      have hcomm :
          (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
            (g w.2.1 i - w.2.2 i).re * (w.1 i).re) =
            fun w ↦ (w.1 i).re * (g w.2.1 i - w.2.2 i).re := by ext w; ring
      rw [hcomm, integral_prod_mul (f := fun e : Fin n → ℂ ↦ (e i).re)
        (g := fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).re), herr_re_zero i, zero_mul]
    have h4_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        (g w.2.1 i - w.2.2 i).im * (w.1 i).im ∂(μ_err.prod Q)) = 0 := by
      have hcomm :
          (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
            (g w.2.1 i - w.2.2 i).im * (w.1 i).im) =
            fun w ↦ (w.1 i).im * (g w.2.1 i - w.2.2 i).im := by ext w; ring
      rw [hcomm, integral_prod_mul (f := fun e : Fin n → ℂ ↦ (e i).im)
        (g := fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).im), herr_im_zero i, zero_mul]
    have h1_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        ‖g w.2.1 i - w.2.2 i‖ ^ 2 ∂(μ_err.prod Q)) =
        ∫ yz : γ × (Fin n → ℂ), ‖g yz.1 i - yz.2 i‖ ^ 2 ∂Q := by
      simpa using integral_prod_mul (f := fun _ : Fin n → ℂ ↦ (1 : ℝ))
        (g := fun yz : γ × (Fin n → ℂ) ↦ ‖g yz.1 i - yz.2 i‖ ^ 2) (μ := μ_err) (ν := Q)
    have h2_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)), ‖w.1 i‖ ^ 2 ∂(μ_err.prod Q)) =
        ∫ e : Fin n → ℂ, ‖e i‖ ^ 2 ∂μ_err := by
      simpa using integral_prod_mul (f := fun e : Fin n → ℂ ↦ ‖e i‖ ^ 2)
        (g := fun _ : γ × (Fin n → ℂ) ↦ (1 : ℝ)) (μ := μ_err) (ν := Q)
    rw [integral_add h12 h34, integral_add h1 h2, integral_const_mul, integral_add h3' h4',
      h1_eq, h2_eq, h3_eq, h4_eq]
    ring
  simp_rw [hterm_eval, Finset.sum_add_distrib,
    ← integral_finsetSum Finset.univ fun i _ ↦ herr_sq_int i]
  congr 1
  rw [integral_map (f := fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
    (hg.prodMap measurable_id).aemeasurable
    ((measurable_sqEuclideanDist n).comp
      (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable,
    ← integral_finsetSum Finset.univ fun i _ ↦ hQ_term i]
  rfl

private lemma exists_kernel_comap_eq {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] {g : γ → Fin n → ℂ} (hg : Measurable g)
    (ρ : Measure ((Fin n → ℂ) × (Fin n → ℂ))) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = P_Y.map g) :
    ∃ κ : ProbabilityTheory.Kernel γ (Fin n → ℂ), IsMarkovKernel κ ∧
      (P_Y ⊗ₘ κ).map (Prod.map g id) = ρ ∧
      mutualInfo (P_Y ⊗ₘ κ) = mutualInfo ρ := by
  let κ : ProbabilityTheory.Kernel γ (Fin n → ℂ) := ρ.condKernel.comap g hg
  have hκ : IsMarkovKernel κ := inferInstance
  have hmap : (P_Y ⊗ₘ κ).map (Prod.map g id) = ρ := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf (hg.prodMap measurable_id),
      show (fun x ↦ f (Prod.map g id x)) = f ∘ Prod.map g id from rfl,
      Measure.lintegral_compProd (hf.comp (hg.prodMap measurable_id))]
    simp_rw [κ, ProbabilityTheory.Kernel.comap_apply, Function.comp_apply, Prod.map_apply, id_eq]
    have hmeas : Measurable fun x : Fin n → ℂ ↦ ∫⁻ z, f (x, z) ∂(ρ.condKernel x) :=
      Measurable.lintegral_kernel_prod_right' hf
    rw [← lintegral_map hmeas hg, ← hfst, ← Measure.lintegral_compProd hf,
      ρ.disintegrate ρ.condKernel]
  refine ⟨κ, hκ, hmap, ?_⟩
  let ν₂ : Measure (Fin n → ℂ) := (P_Y ⊗ₘ κ).snd
  have hν₂ : ρ.snd = ν₂ := by
    dsimp only [ν₂]
    rw [← hmap, Measure.snd, Measure.map_map measurable_snd (hg.prodMap measurable_id)]
    rfl
  have hmi_left : mutualInfo (P_Y ⊗ₘ κ) = ∫⁻ x, klDiv (ρ.condKernel x) ν₂ ∂(P_Y.map g) := by
    rw [mutualInfo_def, Measure.fst_compProd, ← Measure.compProd_const]
    have hconst : ProbabilityTheory.Kernel.const γ ν₂ =
        (ProbabilityTheory.Kernel.const (Fin n → ℂ) ν₂).comap g hg := rfl
    rw [hconst, TauCeti.klDiv_compProd_right]
    simp_rw [κ, ProbabilityTheory.Kernel.comap_apply]
    exact (lintegral_map
      (ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel
        (ProbabilityTheory.Kernel.const (Fin n → ℂ) ν₂)) hg).symm
  have hmi_right : mutualInfo ρ = ∫⁻ x, klDiv (ρ.condKernel x) ν₂ ∂(P_Y.map g) := by
    have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
    rw [mutualInfo_def, ← hν₂]
    conv_lhs => rw [← hdis]
    rw [← Measure.compProd_const, Measure.fst_compProd, TauCeti.klDiv_compProd_right, hdis, hfst]
    rfl
  exact hmi_left.trans hmi_right.symm

private lemma integrable_sqEuclideanDist_prod_dirac {n : ℕ}
    (μ : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, MemLp (fun x ↦ x i) 2 μ) :
    Integrable (fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
      (μ.prod (Measure.dirac 0)) := by
  rw [Measure.prod_dirac 0]
  have hmeas : Measurable fun x : Fin n → ℂ ↦ (x, (0 : Fin n → ℂ)) :=
    measurable_id.prodMk measurable_const
  refine (integrable_map_measure
    (g := fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
    ((measurable_sqEuclideanDist n).comp
      (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
    hmeas.aemeasurable).mpr ?_
  have hfn : ((fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2) ∘
      fun x : Fin n → ℂ ↦ (x, (0 : Fin n → ℂ))) = fun x : Fin n → ℂ ↦ ∑ i : Fin n, ‖x i‖ ^ 2 := by
    ext x
    simp [sqEuclideanDist_apply]
  rw [hfn]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hμ i).norm.integrable_sq

/-- **Remote-to-direct orthogonal reduction for information rate-distortion**: when the source
decomposes as $X = g(Y) + E$ with $E \perp Y$, $\mathbb{E}[E] = 0$, and
$D_{\mathrm{mmse}} = \mathbb{E}[\|E\|^2]$, the remote information rate-distortion function of
$(X, Y)$ at threshold $D$ equals the direct information rate-distortion function of $g(Y)$ at
threshold $D - D_{\mathrm{mmse}}$. -/
theorem remoteInfoRateDistortion_eq_infoRateDistortion_add_indep
    {γ : Type*} [MeasurableSpace γ] {n : ℕ} (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    {g : γ → Fin n → ℂ} (hg : Measurable g)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (herr_lp : ∀ i, MemLp (fun e ↦ e i) 2 μ_err) (herr_mean : ∀ i, ∫ e, e i ∂μ_err = 0)
    (D : ℝ) :
    remoteInfoRateDistortion ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2)))
        (sqEuclideanDist n) D =
      infoRateDistortion (P_Y.map g) (sqEuclideanDist n)
        (D - ∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err) := by
  let P : Measure ((Fin n → ℂ) × γ) := (μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))
  let D_mmse : ℝ := ∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err
  have hPsnd : P.snd = P_Y := snd_map_add_indep_eq P_Y μ_err hg
  rw [remoteInfoRateDistortion_def, infoRateDistortion_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun r ⟨ρ, hρ, hfst, hint, hle, h_eq⟩ ↦ ?_
    obtain ⟨κ, hκ, hmap, hmi⟩ := exists_kernel_comap_eq P_Y hg ρ hfst
    have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
      P_Y hg μ_err herr_lp herr_mean κ
    rw [hmap] at hbridge
    refine sInf_le ⟨κ, hκ, hbridge.1.mpr hint, ?_, h_eq.trans (by rw [hPsnd, hmi])⟩
    rw [hbridge.2 hint]
    linarith
  · refine le_sInf fun r ⟨κ, hκ, hint, hle, h_eq⟩ ↦ ?_
    have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
      P_Y hg μ_err herr_lp herr_mean κ
    have hint_ρ : Integrable (fun w ↦ sqEuclideanDist n w.1 w.2)
        ((P_Y ⊗ₘ κ).map (Prod.map g id)) := hbridge.1.mp hint
    have hfst_ρ : ((P_Y ⊗ₘ κ).map (Prod.map g id)).fst = P_Y.map g := by
      rw [Measure.fst, Measure.map_map measurable_fst (hg.prodMap measurable_id),
        show Prod.fst ∘ Prod.map g id = g ∘ Prod.fst from rfl,
        ← Measure.map_map hg measurable_fst, ← Measure.fst, Measure.fst_compProd]
    refine sInf_le_of_le ⟨(P_Y ⊗ₘ κ).map (Prod.map g id), inferInstance, hfst_ρ, hint_ρ, ?_, rfl⟩ ?_
    · have heq := hbridge.2 hint_ρ
      linarith
    · rw [h_eq, hPsnd]
      exact mutualInfo_map_prodMap_le (P_Y ⊗ₘ κ) hg measurable_id

/-- **Remote-to-direct orthogonal reduction for information distortion-rate**: when
$X = g(Y) + E$ with $E \perp Y$, $\mathbb{E}[E] = 0$, and $D_{\mathrm{mmse}} = \mathbb{E}[\|E\|^2]$,
the remote information distortion-rate function at rate $R$ equals $D_{\mathrm{mmse}}$ plus the
direct information distortion-rate function of $g(Y)$ at rate $R$. -/
theorem remoteInfoDistortionRate_eq_infoDistortionRate_add_indep
    {γ : Type*} [MeasurableSpace γ] {n : ℕ} (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    {g : γ → Fin n → ℂ} (hg : Measurable g) (hg_lp : ∀ i, MemLp (fun y ↦ g y i) 2 P_Y)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (herr_lp : ∀ i, MemLp (fun e ↦ e i) 2 μ_err) (herr_mean : ∀ i, ∫ e, e i ∂μ_err = 0)
    (R : ℝ) :
    remoteInfoDistortionRate ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2)))
        (sqEuclideanDist n) R =
      (∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err) +
        infoDistortionRate (P_Y.map g) (sqEuclideanDist n) R := by
  let P : Measure ((Fin n → ℂ) × γ) := (μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))
  let D_mmse : ℝ := ∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err
  have hPsnd : P.snd = P_Y := snd_map_add_indep_eq P_Y μ_err hg
  have hg_map_lp : ∀ i, MemLp (fun x : Fin n → ℂ ↦ x i) 2 (P_Y.map g) := fun i ↦
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hg.aemeasurable).mpr
      (hg_lp i)
  let κ₀ : ProbabilityTheory.Kernel γ (Fin n → ℂ) :=
    ProbabilityTheory.Kernel.const γ (Measure.dirac 0)
  have hκ₀_map : (P_Y ⊗ₘ κ₀).map (Prod.map g id) = (P_Y.map g).prod (Measure.dirac 0) := by
    rw [Measure.compProd_const, ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id]
  have hκ₀_int : Integrable (fun w ↦ sqEuclideanDist n w.1.1 w.2) (remoteJointMeasure P κ₀) :=
    (integrable_sqEuclideanDist_remoteJointMeasure_iff P_Y hg μ_err herr_lp herr_mean κ₀).1.mpr
      (hκ₀_map ▸ integrable_sqEuclideanDist_prod_dirac (P_Y.map g) hg_map_lp)
  have hκ₀_mi : mutualInfo (P.snd ⊗ₘ κ₀) ≤ ENNReal.ofReal R := by
    rw [hPsnd, Measure.compProd_const, mutualInfo_prod]
    exact bot_le
  let S_rem : Set ℝ := { D : ℝ | ∃ κ : ProbabilityTheory.Kernel γ (Fin n → ℂ),
    IsMarkovKernel κ ∧ Integrable (fun z : ((Fin n → ℂ) × γ) × (Fin n → ℂ) ↦
      sqEuclideanDist n z.1.1 z.2) (remoteJointMeasure P κ) ∧
    mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R ∧
    D = ∫ z : ((Fin n → ℂ) × γ) × (Fin n → ℂ),
      sqEuclideanDist n z.1.1 z.2 ∂(remoteJointMeasure P κ) }
  let S_dir : Set ℝ := { D : ℝ | ∃ ρ : Measure ((Fin n → ℂ) × (Fin n → ℂ)),
    IsProbabilityMeasure ρ ∧ ρ.fst = P_Y.map g ∧
    Integrable (fun z ↦ sqEuclideanDist n z.1 z.2) ρ ∧
    mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, sqEuclideanDist n z.1 z.2 ∂ρ }
  have hS_rem_ne : S_rem.Nonempty := ⟨_, κ₀, inferInstance, hκ₀_int, hκ₀_mi, rfl⟩
  have hS_rem_bdd : BddBelow S_rem := ⟨0, fun _ ⟨_, _, _, _, h_eq⟩ ↦
    h_eq ▸ integral_nonneg fun w ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hS_dir_bdd : BddBelow S_dir := ⟨0, fun _ ⟨ρ, _, _, _, _, h_eq⟩ ↦
    h_eq ▸ integral_nonneg fun w ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  rw [remoteInfoDistortionRate_def, infoDistortionRate_def]
  change sInf S_rem = D_mmse + sInf S_dir
  refine le_antisymm ?_ ?_
  · have hle_dir : sInf S_rem - D_mmse ≤ sInf S_dir := by
      refine le_csInf ⟨_, (P_Y.map g).prod (Measure.dirac 0), inferInstance, by simp,
        integrable_sqEuclideanDist_prod_dirac (P_Y.map g) hg_map_lp, by simp, rfl⟩ ?_
      rintro D' ⟨ρ, hρ, hfst, hint, hmi, rfl⟩
      obtain ⟨κ, hκ, hmap, hmi_eq⟩ := exists_kernel_comap_eq P_Y hg ρ hfst
      have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
        P_Y hg μ_err herr_lp herr_mean κ
      rw [hmap] at hbridge
      have hmem : D_mmse + ∫ z, sqEuclideanDist n z.1 z.2 ∂ρ ∈ S_rem :=
        ⟨κ, hκ, hbridge.1.mpr hint, by rwa [hPsnd, hmi_eq], (hbridge.2 hint).symm⟩
      linarith [csInf_le hS_rem_bdd hmem]
    linarith
  · have hle_rem : D_mmse + sInf S_dir ≤ sInf S_rem := by
      refine le_csInf hS_rem_ne ?_
      rintro D ⟨κ, hκ, hint, hmi, rfl⟩
      have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
        P_Y hg μ_err herr_lp herr_mean κ
      have hint_ρ : Integrable (fun w ↦ sqEuclideanDist n w.1 w.2)
          ((P_Y ⊗ₘ κ).map (Prod.map g id)) := hbridge.1.mp hint
      have hfst_ρ : ((P_Y ⊗ₘ κ).map (Prod.map g id)).fst = P_Y.map g := by
        rw [Measure.fst, Measure.map_map measurable_fst (hg.prodMap measurable_id),
          show Prod.fst ∘ Prod.map g id = g ∘ Prod.fst from rfl,
          ← Measure.map_map hg measurable_fst, ← Measure.fst, Measure.fst_compProd]
      have hmi_ρ : mutualInfo ((P_Y ⊗ₘ κ).map (Prod.map g id)) ≤ ENNReal.ofReal R := by
        rw [hPsnd] at hmi
        exact (mutualInfo_map_prodMap_le (P_Y ⊗ₘ κ) hg measurable_id).trans hmi
      have hmem : ∫ z, sqEuclideanDist n z.1 z.2 ∂((P_Y ⊗ₘ κ).map (Prod.map g id)) ∈ S_dir :=
        ⟨(P_Y ⊗ₘ κ).map (Prod.map g id), inferInstance, hfst_ρ, hint_ρ, hmi_ρ, rfl⟩
      have hinf_le := csInf_le hS_dir_bdd hmem
      linarith [hbridge.2 hint_ρ]
    exact hle_rem

end RemoteMMSE

/-! ### Real 1D Gaussian rate-distortion and coordinate-splitting tensorization -/

section RealGaussianAndTensorization

private lemma infoRateDistortion_eq_rateDistortion {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α) (d : α → β → ℝ)
    (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    {D : ℝ} (hD : 0 ≤ D) :
    infoRateDistortion P d D = RateDistortion.rateDistortion P d D := by
  refine le_antisymm ?_ ?_
  · refine RateDistortion.le_rateDistortion_iff.mpr fun ρ hprob hfst hdist ↦ ?_
    have hlt := (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist).lt_top
    rw [RateDistortion.expectedDistortion_def] at hlt
    have hint : Integrable (fun z : α × β ↦ d z.1 z.2) ρ := by
      refine ⟨hd_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine (lintegral_mono fun z ↦ ?_).trans_lt hlt
      rw [Real.eNorm_eq_ofReal (hd_nonneg z.1 z.2)]
    have hle : ∫ z, d z.1 z.2 ∂ρ ≤ D := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
      rwa [RateDistortion.toReal_expectedDistortion_of_integrable hd_nonneg hint,
        ENNReal.toReal_ofReal hD] at hto
    rw [infoRateDistortion_def]
    exact sInf_le ⟨ρ, hprob, hfst, hint, hle, rfl⟩
  · rw [infoRateDistortion_def]
    refine le_sInf fun r ⟨ρ, hprob, hfst, hint, hdist, hr⟩ ↦ ?_
    rw [hr]
    refine RateDistortion.rateDistortion_le_of_coupling ρ hfst ?_
    rw [RateDistortion.expectedDistortion_def,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hd_nonneg z.1 z.2)]
    exact ENNReal.ofReal_le_ofReal hdist

/-- **1D Real Gaussian Information Rate-Distortion Theorem**: for a centered univariate Gaussian
source $\mathcal{N}(0, v)$ with $v \neq 0$ and squared-error threshold $D_q > 0$,
$$R(D_q) = \max\Bigl(0,\, \frac{1}{2} \log \frac{v}{D_q}\Bigr)$$
in nats. -/
theorem infoRateDistortion_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {Dq : ℝ} (hDq : 0 < Dq) :
    infoRateDistortion (gaussianReal 0 v) (fun x y : ℝ ↦ (x - y) ^ 2) Dq =
      ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / Dq))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [infoRateDistortion_eq_rateDistortion _ _
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).measurable
      (fun _ _ ↦ sq_nonneg _) hDq.le,
    RateDistortion.rateDistortion_gaussianReal 0 v hDq, Real.posLog_apply]
  congr 1
  rcases le_or_gt (v : ℝ) Dq with hv_le | hDq_lt
  · have hlog_le : Real.log ((v : ℝ) / Dq) ≤ 0 :=
      Real.log_nonpos (div_pos hv_pos hDq).le ((div_le_one hDq).mpr hv_le)
    rw [max_eq_left hlog_le, mul_zero, max_eq_left (by linarith)]
  · have hlog_pos : 0 < Real.log ((v : ℝ) / Dq) := Real.log_pos ((one_lt_div hDq).mpr hDq_lt)
    rw [max_eq_right hlog_pos.le, max_eq_right (by positivity)]

end RealGaussianAndTensorization

end InformationTheory

end
