module

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Sigma2IBP

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Sets.Opens

/-!
# $\sigma_2$ Cauchy–Schwarz Absorption Bounds and Weak-$L^2$ Continuity

Quantitative Cauchy–Schwarz and Young absorption inequalities and weak-$L^2$ continuity for
$\int_U \sigma_2(DF) \psi\,dx$ on $W^{1,2}_{\mathrm{loc}}(U)$ vector fields.

## Main declarations

* `NormalizedPLaplace.abs_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_le`
* `NormalizedPLaplace.abs_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_sq_le`
* `NormalizedPLaplace.abs_setIntegral_sigma2Matrix_powerGradient_mul_sq_le`
* `NormalizedPLaplace.tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_of_bdd`
* `NormalizedPLaplace.tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul`

## References

* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open PaperLib.Curvilinear Filter InnerProductSpace MeasureTheory Metric PaperLib Set
open TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace NormalizedPLaplace

private lemma sum_sq_euclideanSpace_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma matrixEntryCLM_apply {n : ℕ} (i j : Fin n) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ, ∀ M : Matrix (Fin n) (Fin n) ℝ, L M = M i j := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨L₀.mkContinuous 1 fun M ↦ ?_, fun _ ↦ rfl⟩
  rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs, ← frobeniusNorm_def]
  have hsq : M i j ^ 2 ≤ frobeniusNorm M ^ 2 := by
    rw [frobeniusNorm_sq]
    exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (M i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (M i' j'))
        (Finset.mem_univ i))
  calc Real.sqrt (M i j ^ 2)
      ≤ Real.sqrt (frobeniusNorm M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobeniusNorm M := Real.sqrt_sq (frobeniusNorm_nonneg M)

private lemma memLp_entry_of_memLpLocOn {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : MemLpLocOn volume q U M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K)
    (i j : Fin n) :
    MemLp (fun x ↦ M x i j) q (volume.restrict K) := by
  obtain ⟨L, hL⟩ := matrixEntryCLM_apply (n := n) i j
  exact ((memLpLocOn_iff.mp (hM.clm_comp L)) K hKU hK).ae_eq (ae_of_all _ fun x ↦ hL (M x))

private lemma memLp_coord_sub_of_memW1pLoc {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K)
    (c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    MemLp (fun x ↦ F x i - c i) q (volume.restrict K) := by
  let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hpi : ∀ v : EuclideanSpace ℝ (Fin n), pi v = v i := fun v ↦ by
    simp [pi, EuclideanSpace.inner_single_left]
  have hFi : MemLp (fun x ↦ F x i) q (volume.restrict K) :=
    ((memLpLocOn_iff.mp (hF.memLpLocOn.clm_comp pi)) K hKU hK).ae_eq
      (ae_of_all _ fun x ↦ hpi (F x))
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact hFi.sub (memLp_const (c i))

private lemma memLp_sub_of_memW1pLoc {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K)
    (c : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x ↦ F x - c) q (volume.restrict K) := by
  have hFc : MemLp F q (volume.restrict K) := (memLpLocOn_iff.mp hF.memLpLocOn) K hKU hK
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact hFc.sub (memLp_const c)

private lemma memLp_frobeniusNorm_weakJacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K) :
    MemLp (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x)) 2 (volume.restrict K) := by
  have hmat := memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF
  have haesm_sq : AEStronglyMeasurable
      (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2) (volume.restrict K) := by
    simp only [frobeniusNorm_sq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (memLp_entry_of_memLpLocOn hmat hKU hK i j).aestronglyMeasurable.pow 2
  have haesm : AEStronglyMeasurable
      (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x)) (volume.restrict K) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable haesm_sq).congr
      (ae_of_all _ fun _ ↦ Real.sqrt_sq (frobeniusNorm_nonneg _))
  rw [memLp_two_iff_integrable_sq_norm haesm]
  refine (integrableOn_frobeniusNorm_sq_weakJacobianMatrix hU hF hKU hK).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private lemma gradient_apply_eq_fderiv_single {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ∇ ψ x k = fderiv ℝ ψ x (EuclideanSpace.single k (1 : ℝ)) := by
  rw [← inner_gradient_left, PiLp.inner_apply]
  simp [EuclideanSpace.single]

private lemma continuous_gradient_coord {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (k : Fin n) : Continuous fun x ↦ ∇ ψ x k := by
  have hc_grad : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hψ.continuous_fderiv one_ne_zero)
  exact ((innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.comp hc_grad).congr fun x ↦ by
    simp [EuclideanSpace.inner_single_left]

private lemma hasCompactSupport_gradient_coord {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψc : HasCompactSupport ψ) (k : Fin n) : HasCompactSupport fun x ↦ ∇ ψ x k :=
  hψc.mono' fun x hx ↦ by_contra fun hnot ↦ hx (by
    change ∇ ψ x k = 0
    rw [gradient_apply_eq_fderiv_single, fderiv_of_notMem_tsupport ℝ hnot, zero_apply])

private lemma continuous_norm_gradient {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : Continuous fun x ↦ ‖∇ ψ x‖ :=
  continuous_norm.comp
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hψ.continuous_fderiv one_ne_zero))

private lemma hasCompactSupport_norm_gradient {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψc : HasCompactSupport ψ) : HasCompactSupport fun x ↦ ‖∇ ψ x‖ :=
  hψc.mono' fun x hx ↦ by_contra fun hnot ↦ hx (by
    simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])

private lemma setIntegral_mul_grad_eq_integral_of_tsupport_subset {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {f ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψs : tsupport ψ ⊆ s) (k : Fin n) :
    ∫ x in s, f x * ∇ ψ x k = ∫ x, f x * ∇ ψ x k :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [gradient_apply_eq_fderiv_single,
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hψs h), zero_apply, mul_zero]

private lemma integrableOn_of_integrable_restrict {E : Type*} [MeasurableSpace E]
    {f : E → ℝ} {K U : Set E} {μ : Measure E} (hK : MeasurableSet K) (hU : MeasurableSet U)
    (hKU : K ⊆ U) (hf : Integrable f (μ.restrict K)) (h0 : ∀ x, x ∉ K → f x = 0) :
    IntegrableOn f U μ := by
  have hind : Integrable (K.indicator f) μ := (integrable_indicator_iff hK).mpr hf
  refine (integrable_indicator_iff hU).mp (hind.congr (ae_of_all _ fun x ↦ ?_))
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem (hKU hx)]
  · rw [indicator_of_notMem hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, h0 x hx]
    · rw [indicator_of_notMem hxU]

private lemma exists_bound_of_continuous_hasCompactSupport {E : Type*} [TopologicalSpace E]
    {θ : E → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, |θ x| ≤ M := by
  obtain ⟨C, hC⟩ := hθc.isCompact.exists_bound_of_continuousOn hθ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport θ
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma memLp_mul_bounded_continuous {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {f θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    MemLp (fun x ↦ f x * θ x) 2 (volume.restrict s) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_hasCompactSupport hθ hθc
  have haesm : AEStronglyMeasurable (fun x ↦ f x * θ x) (volume.restrict s) :=
    hf.aestronglyMeasurable.mul hθ.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  refine Integrable.mono' (hf.integrable_sq.const_mul (M ^ 2)) (haesm.norm.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) (sq_nonneg _)

private lemma integrableOn_sub_weakJacobianMatrix_grad_mul {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) (i j r s : Fin n) :
    IntegrableOn (fun x ↦ (F x i - c i) * weakJacobianMatrix U F x j r * ∇ ψ x s) U volume := by
  have hmat := memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF
  have hFi := memLp_coord_sub_of_memW1pLoc hU hF hψU hψc c i
  have hK : Integrable
      (fun x ↦ (F x i - c i) * weakJacobianMatrix U F x j r * ∇ ψ x s)
      (volume.restrict (tsupport ψ)) :=
    (hFi.integrable_mul (memLp_mul_bounded_continuous
      (memLp_entry_of_memLpLocOn hmat hψU hψc j r)
      (continuous_gradient_coord hψ s) (hasCompactSupport_gradient_coord hψc s))).congr
      (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
  exact integrableOn_of_integrable_restrict (isClosed_tsupport ψ).measurableSet
    hU.measurableSet hψU hK fun x hx ↦ by
      rw [gradient_apply_eq_fderiv_single, fderiv_of_notMem_tsupport ℝ hx, zero_apply, mul_zero]


/-! ### Section 3: Cauchy–Schwarz and Young Absorption Inequalities -/

section AbsorptionBounds

private lemma pointwise_sigma2_ibp_integrand_bound {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    |(∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j j * g i else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j i * g j else 0)| ≤
      ((n : ℝ) + 1) * (frobeniusNorm M * ‖w‖ * ‖g‖) := by
  have hfrob_nn : 0 ≤ frobeniusNorm M := frobeniusNorm_nonneg M
  have hw_cs : ∑ i : Fin n, |w i| * |g i| ≤ ‖w‖ * ‖g‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ |w i|) (fun i ↦ |g i|)
    simp only [sq_abs, sum_sq_euclideanSpace_apply] at hcs
    rw [← mul_pow, sq, sq] at hcs
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcs
  have hdiag_bound : ∀ i : Fin n,
      |∑ j : Fin n, if i < j then M j j else 0| ≤ (n : ℝ) * frobeniusNorm M := fun i ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ if i < j then M j j else 0)
    have h1 : ∑ _j : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
    have hle_frob : (∑ j : Fin n, (if i < j then M j j else 0) ^ 2) ≤ frobeniusNorm M ^ 2 := by
      rw [frobeniusNorm_sq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsingle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (M j k)) (Finset.mem_univ j)
      split_ifs
      · exact hsingle
      · simp [Finset.sum_nonneg fun k _ ↦ sq_nonneg (M j k)]
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : n ≤ n * n := Nat.le_mul_self n
      have hcast : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hnat
      simpa [sq] using hcast
    have hsq : (∑ j : Fin n, if i < j then M j j else 0) ^ 2 ≤
        ((n : ℝ) * frobeniusNorm M) ^ 2 := by
      calc (∑ j : Fin n, if i < j then M j j else 0) ^ 2
          = (∑ j : Fin n, 1 * (if i < j then M j j else 0)) ^ 2 := by simp
        _ ≤ (n : ℝ) * ∑ j : Fin n, (if i < j then M j j else 0) ^ 2 := by rwa [h1] at hcs
        _ ≤ (n : ℝ) * frobeniusNorm M ^ 2 := mul_le_mul_of_nonneg_left hle_frob (Nat.cast_nonneg n)
        _ ≤ (n : ℝ) ^ 2 * frobeniusNorm M ^ 2 :=
            mul_le_mul_of_nonneg_right hn_sq (sq_nonneg _)
        _ = ((n : ℝ) * frobeniusNorm M) ^ 2 := by rw [mul_pow]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Nat.cast_nonneg n) hfrob_nn))
  have hS1 : |∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j j * g i else 0| ≤
      (n : ℝ) * (frobeniusNorm M * ‖w‖ * ‖g‖) := by
    have hfactor : (∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j j * g i else 0) =
        ∑ i : Fin n, (w i * g i) * ∑ j : Fin n, if i < j then M j j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor]
    calc |∑ i : Fin n, (w i * g i) * ∑ j : Fin n, if i < j then M j j else 0|
        ≤ ∑ i : Fin n, |(w i * g i) * ∑ j : Fin n, if i < j then M j j else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, (|w i| * |g i|) * |∑ j : Fin n, if i < j then M j j else 0| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_mul]
      _ ≤ ∑ i : Fin n, (|w i| * |g i|) * ((n : ℝ) * frobeniusNorm M) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hdiag_bound i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ((n : ℝ) * frobeniusNorm M) * ∑ i : Fin n, |w i| * |g i| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((n : ℝ) * frobeniusNorm M) * (‖w‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left hw_cs (mul_nonneg (Nat.cast_nonneg n) hfrob_nn)
      _ = (n : ℝ) * (frobeniusNorm M * ‖w‖ * ‖g‖) := by ring
  have hS2 : |∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j i * g j else 0| ≤
      frobeniusNorm M * ‖w‖ * ‖g‖ := by
    have hle1 : |∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j i * g j else 0| ≤
        ∑ i : Fin n, ∑ j : Fin n, |M j i| * (|w i| * |g j|) := by
      calc |∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j i * g j else 0|
          ≤ ∑ i : Fin n, |∑ j : Fin n, if i < j then w i * M j i * g j else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |if i < j then w i * M j i * g j else 0| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M j i| * (|w i| * |g j|) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · rw [abs_mul, abs_mul]; ring_nf; exact le_rfl
            · simp [mul_nonneg, abs_nonneg]
    have hcs_prod : (∑ i : Fin n, ∑ j : Fin n, |M j i| * (|w i| * |g j|)) ^ 2 ≤
        (frobeniusNorm M * ‖w‖ * ‖g‖) ^ 2 := by
      have hflat : ∑ i : Fin n, ∑ j : Fin n, |M j i| * (|w i| * |g j|) =
          ∑ p : Fin n × Fin n, |M p.2 p.1| * (|w p.1| * |g p.2|) :=
        (Fintype.sum_prod_type fun p : Fin n × Fin n ↦ |M p.2 p.1| * (|w p.1| * |g p.2|)).symm
      rw [hflat]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun p ↦ |M p.2 p.1|) (fun p ↦ |w p.1| * |g p.2|)
      have hM_sum : ∑ p : Fin n × Fin n, |M p.2 p.1| ^ 2 = frobeniusNorm M ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, frobeniusNorm_sq]
        simp [sq_abs]
      have hwg_sum : ∑ p : Fin n × Fin n, (|w p.1| * |g p.2|) ^ 2 = ‖w‖ ^ 2 * ‖g‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [mul_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul, sum_sq_euclideanSpace_apply]
      rw [hM_sum, hwg_sum] at hcs
      exact hcs.trans_eq (by ring)
    rw [sq, sq] at hcs_prod
    exact hle1.trans (nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (mul_nonneg hfrob_nn (norm_nonneg _)) (norm_nonneg _)) hcs_prod)
  calc |(∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j j * g i else 0) -
        (∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j i * g j else 0)|
      ≤ |∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j j * g i else 0| +
          |∑ i : Fin n, ∑ j : Fin n, if i < j then w i * M j i * g j else 0| := abs_sub _ _
    _ ≤ (n : ℝ) * (frobeniusNorm M * ‖w‖ * ‖g‖) + frobeniusNorm M * ‖w‖ * ‖g‖ :=
        add_le_add hS1 hS2
    _ = ((n : ℝ) + 1) * (frobeniusNorm M * ‖w‖ * ‖g‖) := by ring

private lemma integrableOn_frobeniusNorm_mul_norm_sub_mul_norm_grad {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * ‖∇ ψ x‖) U volume := by
  have hfrob := memLp_frobeniusNorm_weakJacobianMatrix hU hF hψU hψc
  have hw := (memLp_sub_of_memW1pLoc hU hF hψU hψc c).norm
  have hK : Integrable
      (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * ‖∇ ψ x‖)
      (volume.restrict (tsupport ψ)) :=
    (hfrob.integrable_mul (memLp_mul_bounded_continuous hw
      (continuous_norm_gradient hψ) (hasCompactSupport_norm_gradient hψc))).congr
      (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
  exact integrableOn_of_integrable_restrict (isClosed_tsupport ψ).measurableSet
    hU.measurableSet hψU hK fun x hx ↦ by simp [gradient, fderiv_of_notMem_tsupport ℝ hx]

/-- Cauchy–Schwarz integral bound for $\int_U \sigma_2(DF) \psi\,dx$: for any
$F \in W^{1,2}_{\mathrm{loc}}(U)$ on an open set $U \subseteq \mathbb{R}^n$, any compactly
supported $C^1$ multiplier $\psi$ with $\mathrm{tsupport}\,\psi \subseteq U$, and any shift
$c \in \mathbb{R}^n$,
$$\left|\int_U \sigma_2(DF(x)) \psi(x)\,dx\right| \le
  (n + 1) \int_U |DF(x)|_F \|F(x) - c\| \|\nabla\psi(x)\|\,dx.$$ -/
theorem abs_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    |∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x| ≤
      ((n : ℝ) + 1) *
        ∫ x in U, frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * ‖∇ ψ x‖ := by
  rw [setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq hU hF hψ hψc hψU c]
  have hint1 : IntegrableOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) U volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ by
        split_ifs
        · exact integrableOn_sub_weakJacobianMatrix_grad_mul hU hF hψ hψc hψU c i j j i
        · exact integrableOn_zero
  have hint2 : IntegrableOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0) U volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ by
        split_ifs
        · exact integrableOn_sub_weakJacobianMatrix_grad_mul hU hF hψ hψc hψU c i j i j
        · exact integrableOn_zero
  have hint_rhs := integrableOn_frobeniusNorm_mul_norm_sub_mul_norm_grad hU hF hψ hψc hψU c
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  calc |∫ x in U,
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) -
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0)|
      ≤ ∫ x in U,
        |(∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) -
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in U, ((n : ℝ) + 1) *
        (frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * ‖∇ ψ x‖) := by
        refine integral_mono (hint1.sub hint2).abs (hint_rhs.const_mul _) fun x ↦ ?_
        simpa [PiLp.sub_apply] using
          pointwise_sigma2_ibp_integrand_bound (weakJacobianMatrix U F x) (F x - c) (∇ ψ x)

private lemma gradient_sq_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    ∇ (fun y ↦ φ y ^ 2) x = (2 * φ x) • ∇ φ x := by
  have hd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hsq : HasGradientAt (fun y ↦ φ y ^ 2) ((2 * φ x) • ∇ φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hd.hasFDerivAt.pow 2).congr_fderiv ?_
    ext v
    simp only [smul_apply, toDual_apply_apply, real_inner_smul_left, ← inner_gradient_left]
    ring
  exact hsq.gradient

/-- Young absorption inequality for $\int_U \sigma_2(DF) \varphi^2\,dx$: for any
$F \in W^{1,2}_{\mathrm{loc}}(U)$ on an open set $U \subseteq \mathbb{R}^n$, any compactly
supported $C^1$ cutoff $\varphi$ with $\mathrm{tsupport}\,\varphi \subseteq U$, any shift
$c \in \mathbb{R}^n$, and any $\eta > 0$,
$$\left|\int_U \sigma_2(DF(x)) \varphi(x)^2\,dx\right| \le
  \eta \int_U |DF(x)|_F^2 \varphi(x)^2\,dx +
  \frac{(n + 1)^2}{\eta} \int_U \|F(x) - c\|^2 \|\nabla\varphi(x)\|^2\,dx.$$ -/
theorem abs_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_sq_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η) :
    |∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * φ x ^ 2| ≤
      η * (∫ x in U, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2) +
        ((n + 1 : ℝ) ^ 2 / η) * ∫ x in U, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x ^ 2
  have hψ : ContDiff ℝ 1 ψ := hφ.pow 2
  have hsupp_sub : Function.support ψ ⊆ Function.support φ := fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [ψ, h0])
  have hψc : HasCompactSupport ψ := hφc.mono hsupp_sub
  have hψU : tsupport ψ ⊆ U := (closure_mono hsupp_sub).trans hφU
  have hcs := abs_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_le hU hF hψ hψc hψU c
  have hint_lhs := (integrableOn_frobeniusNorm_mul_norm_sub_mul_norm_grad hU hF hψ hψc hψU c)
    |>.const_mul ((n : ℝ) + 1)
  have hint_frob_sq : IntegrableOn
      (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2) U volume := by
    have hfrob := memLp_frobeniusNorm_weakJacobianMatrix hU hF hφU hφc
    have hfrob_φ := memLp_mul_bounded_continuous hfrob hφ.continuous hφc
    have hK : Integrable
        (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2)
        (volume.restrict (tsupport φ)) :=
      hfrob_φ.integrable_sq.congr (ae_of_all _ fun x ↦ by
        dsimp only
        rw [mul_pow])
    exact integrableOn_of_integrable_restrict (isClosed_tsupport φ).measurableSet
      hU.measurableSet hφU hK fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_sub_sq : IntegrableOn
      (fun x ↦ ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) U volume := by
    have hw := (memLp_sub_of_memW1pLoc hU hF hφU hφc c).norm
    have hw_g := memLp_mul_bounded_continuous hw
      (continuous_norm_gradient hφ) (hasCompactSupport_norm_gradient hφc)
    have hK : Integrable (fun x ↦ ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2)
        (volume.restrict (tsupport φ)) :=
      hw_g.integrable_sq.congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
    exact integrableOn_of_integrable_restrict (isClosed_tsupport φ).measurableSet
      hU.measurableSet hφU hK fun x hx ↦ by simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
  calc |∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * φ x ^ 2|
      ≤ ((n : ℝ) + 1) *
          ∫ x in U, frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * ‖∇ ψ x‖ := hcs
    _ = ∫ x in U, ((n : ℝ) + 1) *
          (frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * ‖∇ ψ x‖) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x in U, (η * (frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2) +
          ((n + 1 : ℝ) ^ 2 / η) * (‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2)) := by
        refine integral_mono hint_lhs
          ((hint_frob_sq.const_mul η).add (hint_sub_sq.const_mul _)) fun x ↦ ?_
        have hgrad_ψ : ‖∇ ψ x‖ = 2 * |φ x| * ‖∇ φ x‖ := by
          rw [show ψ = fun y ↦ φ y ^ 2 from rfl, gradient_sq_apply hφ x, norm_smul,
            Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        rw [hgrad_ψ]
        let X : ℝ := frobeniusNorm (weakJacobianMatrix U F x) * |φ x|
        let Y : ℝ := ‖F x - c‖ * ‖∇ φ x‖
        have hX_sq : X ^ 2 = frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2 := by
          dsimp [X]
          rw [mul_pow, sq_abs]
        have hY_sq : Y ^ 2 = ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 := by dsimp [Y]; ring
        have hXY : ((n : ℝ) + 1) *
            (frobeniusNorm (weakJacobianMatrix U F x) * ‖F x - c‖ * (2 * |φ x| * ‖∇ φ x‖)) =
            2 * ((n : ℝ) + 1) * X * Y := by dsimp [X, Y]; ring
        rw [hXY, ← hX_sq, ← hY_sq]
        have hyoung : 0 ≤ (η * X - ((n : ℝ) + 1) * Y) ^ 2 / η :=
          div_nonneg (sq_nonneg _) hη.le
        have hid : η * X ^ 2 + ((n + 1 : ℝ) ^ 2 / η) * Y ^ 2 - 2 * ((n : ℝ) + 1) * X * Y =
            (η * X - ((n : ℝ) + 1) * Y) ^ 2 / η := by
          field_simp [hη.ne']
          ring
        linarith
    _ = η * (∫ x in U, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2) +
          ((n + 1 : ℝ) ^ 2 / η) * ∫ x in U, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 := by
        rw [integral_add (hint_frob_sq.const_mul η) (hint_sub_sq.const_mul _),
          integral_const_mul, integral_const_mul]

/-- Classical $C^2$ `powerGradient` specialization of the Young absorption inequality for
$\int_U \sigma_2(D[(\|\nabla v\|^2 + \varepsilon)^{\beta/2} \nabla v]) \varphi^2\,dx$ when
$\varepsilon > 0$ and $\eta > 0$. -/
theorem abs_setIntegral_sigma2Matrix_powerGradient_mul_sq_le {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 2 v U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η) :
    |∫ x in U,
        sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) * φ x ^ 2| ≤
      η * (∫ x in U,
          frobeniusNorm (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) ^ 2 * φ x ^ 2) +
        ((n + 1 : ℝ) ^ 2 / η) *
          ∫ x in U, ‖powerGradient β ε (∇ v x) - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ powerGradient β ε (∇ v y)
  have hFc : ContDiffOn ℝ 1 F U := contDiffOn_powerGradient_gradient β hε hU hv
  have hF_w12 : MemW1pLoc volume ⟨U, hU⟩ 2 F := memW1pLoc_powerGradient_gradient β hε hU hv
  have hae := weakJacobianMatrix_ae_eq_jacobianMatrix hU hFc
  have hae_frob := frobeniusNorm_sq_weakJacobianMatrix_ae_eq_jacobianMatrix hU hFc
  have h1 : ∫ x in U, sigma2Matrix (jacobianMatrix F x) * φ x ^ 2 =
      ∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * φ x ^ 2 :=
    integral_congr_ae (hae.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x in U, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 =
      ∫ x in U, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 * φ x ^ 2 :=
    integral_congr_ae (hae_frob.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [h1, h2]
  exact abs_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_sq_le hU hF_w12 hφ hφc hφU c hη

end AbsorptionBounds

/-! ### Section 4: Weak Continuity of $\int_U \sigma_2(DF_k)\,\psi\,dx$ -/

section WeakContinuity

private lemma tendsto_setIntegral_strong_weak_mul_of_bdd {ι : Type*} {l : Filter ι} {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {a_k b_k : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_k : ∀ k, MemLp (a_k k) 2 (volume.restrict V))
    (ha : MemLp a 2 (volume.restrict V))
    (hb_k : ∀ k, MemLp (b_k k) 2 (volume.restrict V))
    (ha_conv : Tendsto (fun k ↦ ∫ x in V, (a_k k x - a x) ^ 2) l (𝓝 0))
    (hb_weak : Tendsto (fun k ↦ ∫ x in V, b_k k x * a x) l (𝓝 (∫ x in V, b x * a x)))
    (hb_bdd : ∃ C : ℝ, ∀ᶠ k in l, ∫ x in V, b_k k x ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∫ x in V, a_k k x * b_k k x) l (𝓝 (∫ x in V, a x * b x)) := by
  let μ := volume.restrict V
  obtain ⟨C, hC⟩ := hb_bdd
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  let u_diff : ι → Lp ℝ 2 μ := fun k ↦ ((ha_k k).sub ha).toLp (a_k k - a)
  let v_lp : ι → Lp ℝ 2 μ := fun k ↦ (hb_k k).toLp (b_k k)
  have hu_norm_sq : ∀ k, ‖u_diff k‖ ^ 2 = ∫ x in V, (a_k k x - a x) ^ 2 := fun k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [((ha_k k).sub ha).coeFn_toLp] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx, Pi.sub_apply]
  have hv_norm_sq : ∀ k, ‖v_lp k‖ ^ 2 = ∫ x in V, b_k k x ^ 2 := fun k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hb_k k).coeFn_toLp] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx]
  have hu_tendsto : Tendsto (fun k ↦ ‖u_diff k‖) l (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ha_conv
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    rw [Function.comp_apply, ← hu_norm_sq k, Real.sqrt_sq (norm_nonneg _)]
  have hfirst : Tendsto (fun k ↦ ∫ x in V, (a_k k x - a x) * b_k k x) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ k in l, ‖u_diff k‖ * √C' < ε := by
      have ht : Tendsto (fun k ↦ ‖u_diff k‖ * √C') l (𝓝 0) := by
        simpa [zero_mul] using hu_tendsto.mul_const √C'
      exact (tendsto_order.mp ht).2 ε hε
    filter_upwards [h1, hC] with k hk1 hkC
    rw [Real.dist_eq, sub_zero]
    have hinner : ∫ x in V, (a_k k x - a x) * b_k k x = ⟪u_diff k, v_lp k⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((ha_k k).sub ha).coeFn_toLp, (hb_k k).coeFn_toLp] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial, u_diff, v_lp, hx1, hx2, Pi.sub_apply, mul_comm]
    have hv_le : ‖v_lp k‖ ≤ √C' := by
      have hsq : ‖v_lp k‖ ^ 2 ≤ (√C') ^ 2 := by
        rw [hv_norm_sq k, Real.sq_sqrt hC'_nn]
        exact hkC.trans (le_max_left _ _)
      rw [sq, sq] at hsq
      exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) hsq
    calc |∫ x in V, (a_k k x - a x) * b_k k x|
        = |⟪u_diff k, v_lp k⟫_ℝ| := by rw [hinner]
      _ ≤ ‖u_diff k‖ * ‖v_lp k‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u_diff k‖ * √C' := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
      _ < ε := hk1
  have hsecond : Tendsto (fun k ↦ ∫ x in V, a x * b_k k x) l (𝓝 (∫ x in V, a x * b x)) := by
    simpa only [mul_comm] using hb_weak
  have hsum := hfirst.add hsecond
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  have hint_diff : Integrable (fun x ↦ (a_k k x - a x) * b_k k x) (volume.restrict V) :=
    (((ha_k k).sub ha).integrable_mul (hb_k k)).congr (ae_of_all _ fun _ ↦ rfl)
  have hint_ab : Integrable (fun x ↦ a x * b_k k x) (volume.restrict V) :=
    (ha.integrable_mul (hb_k k)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [← integral_add hint_diff hint_ab]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Filter weak continuity of $\int_U \sigma_2(DF_k) \psi\,dx$: along any filter $l$, if
$F_k \in W^{1,2}_{\mathrm{loc}}(U)$ converges strongly to $F \in W^{1,2}_{\mathrm{loc}}(U)$ in
$L^2(V)$ on a set $V$ with compact closure in $U$ containing $\mathrm{tsupport}\,\psi$, while
$DF_k$ is eventually bounded in $L^2(V)$ and converges weakly to $DF$ in $L^2(V)$, then
$\int_U \sigma_2(DF_k) \psi\,dx \to \int_U \sigma_2(DF) \psi\,dx$. -/
theorem tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_of_bdd
    {ι : Type*} {l : Filter ι} {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F_k : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hFk : ∀ k, MemW1pLoc volume ⟨U, hU⟩ 2 (F_k k)) (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V)
    (hF_conv : Tendsto (fun k ↦ ∫ x in V, ‖F_k k x - F x‖ ^ 2) l (𝓝 0))
    (hDF_weak : ∀ (i j : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      MemLp g 2 (volume.restrict V) →
      Tendsto (fun k ↦ ∫ x in V, weakJacobianMatrix U (F_k k) x i j * g x) l
        (𝓝 (∫ x in V, weakJacobianMatrix U F x i j * g x)))
    (hDF_bdd : ∃ C : ℝ, ∀ᶠ k in l,
      ∫ x in V, frobeniusNorm (weakJacobianMatrix U (F_k k) x) ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∫ x in U, sigma2Matrix (weakJacobianMatrix U (F_k k) x) * ψ x) l
      (𝓝 (∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x)) := by
  have hψU : tsupport ψ ⊆ U := hψV.trans (subset_closure.trans hVU)
  have hmono : volume.restrict V ≤ volume.restrict (closure V) :=
    Measure.restrict_mono subset_closure le_rfl
  have hterm : ∀ i j r s : Fin n,
      Tendsto (fun k ↦ ∫ x in U, F_k k x i * weakJacobianMatrix U (F_k k) x j r * ∇ ψ x s) l
        (𝓝 (∫ x in U, F x i * weakJacobianMatrix U F x j r * ∇ ψ x s)) := fun i j r s ↦ by
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_hasCompactSupport
      (continuous_gradient_coord hψ s) (hasCompactSupport_gradient_coord hψc s)
    have hFk_mem : ∀ k, MemLp (fun x ↦ F_k k x i * ∇ ψ x s) 2 (volume.restrict V) := fun k ↦
      memLp_mul_bounded_continuous
        (((memLp_coord_sub_of_memW1pLoc hU (hFk k) hVU hVc 0 i).mono_measure hmono).ae_eq
          (ae_of_all _ fun x ↦ by simp))
        (continuous_gradient_coord hψ s) (hasCompactSupport_gradient_coord hψc s)
    have hF_mem : MemLp (fun x ↦ F x i * ∇ ψ x s) 2 (volume.restrict V) :=
      memLp_mul_bounded_continuous
        (((memLp_coord_sub_of_memW1pLoc hU hF hVU hVc 0 i).mono_measure hmono).ae_eq
          (ae_of_all _ fun x ↦ by simp))
        (continuous_gradient_coord hψ s) (hasCompactSupport_gradient_coord hψc s)
    have hDFk_mem : ∀ k,
        MemLp (fun x ↦ weakJacobianMatrix U (F_k k) x j r) 2 (volume.restrict V) := fun k ↦
      (memLp_entry_of_memLpLocOn (memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU (hFk k))
        hVU hVc j r).mono_measure hmono
    have ha_conv : Tendsto
        (fun k ↦ ∫ x in V, (F_k k x i * ∇ ψ x s - F x i * ∇ ψ x s) ^ 2) l (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa [mul_zero] using hF_conv.const_mul (M ^ 2))
      have hint_norm : Integrable (fun x ↦ ‖F_k k x - F x‖ ^ 2) (volume.restrict V) := by
        have hsub := ((memLp_sub_of_memW1pLoc hU (hFk k) hVU hVc 0).mono_measure hmono).sub
          ((memLp_sub_of_memW1pLoc hU hF hVU hVc 0).mono_measure hmono)
        exact hsub.norm.integrable_sq.congr (ae_of_all _ fun x ↦ by simp)
      rw [← integral_const_mul]
      refine integral_mono (((hFk_mem k).sub hF_mem).integrable_sq) (hint_norm.const_mul _)
        fun x ↦ ?_
      have hcoord_sq : (F_k k x i - F x i) ^ 2 ≤ ‖F_k k x - F x‖ ^ 2 := by
        rw [← sum_sq_euclideanSpace_apply (F_k k x - F x)]
        simpa [PiLp.sub_apply] using
          Finset.single_le_sum (fun t _ ↦ sq_nonneg (F_k k x t - F x t)) (Finset.mem_univ i)
      have hdψ_sq : (∇ ψ x s) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
      calc (F_k k x i * ∇ ψ x s - F x i * ∇ ψ x s) ^ 2
          = (∇ ψ x s) ^ 2 * (F_k k x i - F x i) ^ 2 := by ring
        _ ≤ M ^ 2 * ‖F_k k x - F x‖ ^ 2 :=
            mul_le_mul hdψ_sq hcoord_sq (sq_nonneg _) (sq_nonneg _)
    obtain ⟨C, hC⟩ := hDF_bdd
    have hb_bdd : ∃ C : ℝ, ∀ᶠ k in l, ∫ x in V, weakJacobianMatrix U (F_k k) x j r ^ 2 ≤ C := by
      refine ⟨C, hC.mono fun k hk ↦ le_trans ?_ hk⟩
      refine integral_mono (hDFk_mem k).integrable_sq
        ((integrableOn_frobeniusNorm_sq_weakJacobianMatrix hU (hFk k) hVU hVc).mono_set
          subset_closure) fun x ↦ ?_
      rw [frobeniusNorm_sq]
      exact (Finset.single_le_sum (fun r' _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans
        (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j))
    have hV_lim := tendsto_setIntegral_strong_weak_mul_of_bdd
      hFk_mem hF_mem hDFk_mem ha_conv (hDF_weak j r _ hF_mem) hb_bdd
    have hUV : ∀ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ∫ x in U, G x i * weakJacobianMatrix U G x j r * ∇ ψ x s =
          ∫ x in V, (G x i * ∇ ψ x s) * weakJacobianMatrix U G x j r := fun G ↦ by
      rw [setIntegral_mul_grad_eq_integral_of_tsupport_subset hψU s,
        ← setIntegral_mul_grad_eq_integral_of_tsupport_subset hψV s]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    simpa only [hUV] using hV_lim
  have hibp_decomp : ∀ (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      MemW1pLoc volume ⟨U, hU⟩ 2 G →
      ∫ x in U, sigma2Matrix (weakJacobianMatrix U G x) * ψ x =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then
            ∫ x in U, G x i * weakJacobianMatrix U G x j j * ∇ ψ x i else 0) -
        (∑ i : Fin n, ∑ j : Fin n, if i < j then
            ∫ x in U, G x i * weakJacobianMatrix U G x j i * ∇ ψ x j else 0) := fun G hG ↦ by
    have h := setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq hU hG hψ hψc hψU 0
    simp only [PiLp.zero_apply, sub_zero] at h
    have hi1 : ∀ i j : Fin n, IntegrableOn (fun x ↦
        if i < j then G x i * weakJacobianMatrix U G x j j * ∇ ψ x i else 0) U volume :=
      fun i j ↦ by
        split_ifs
        · simpa using integrableOn_sub_weakJacobianMatrix_grad_mul hU hG hψ hψc hψU 0 i j j i
        · exact integrableOn_zero
    have hi2 : ∀ i j : Fin n, IntegrableOn (fun x ↦
        if i < j then G x i * weakJacobianMatrix U G x j i * ∇ ψ x j else 0) U volume :=
      fun i j ↦ by
        split_ifs
        · simpa using integrableOn_sub_weakJacobianMatrix_grad_mul hU hG hψ hψc hψU 0 i j i j
        · exact integrableOn_zero
    rw [h,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hi1 i j,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [integral_finsetSum Finset.univ fun j _ ↦ hi1 i j]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    · rw [integral_finsetSum Finset.univ fun j _ ↦ hi2 i j]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  simp_rw [fun k ↦ hibp_decomp (F_k k) (hFk k), hibp_decomp F hF]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_finsetSum Finset.univ fun j _ ↦ ?_).sub
    (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
  · split_ifs
    · exact hterm i j j i
    · exact tendsto_const_nhds
  · split_ifs
    · exact hterm i j i j
    · exact tendsto_const_nhds

/-- Sequential weak continuity of $\int_U \sigma_2(DF_k) \psi\,dx$: if a sequence
$F_k \in W^{1,2}_{\mathrm{loc}}(U)$ ($k \in \mathbb{N}$) converges strongly to
$F \in W^{1,2}_{\mathrm{loc}}(U)$ in $L^2(V)$ on a set $V$ with compact closure in $U$ containing
$\mathrm{tsupport}\,\psi$, and the entries of $DF_k$ converge weakly to those of $DF$ in $L^2(V)$,
then $\int_U \sigma_2(DF_k) \psi\,dx \to \int_U \sigma_2(DF) \psi\,dx$ as $k \to \infty$ (with
uniform $L^2(V)$ boundedness of $DF_k$ deduced automatically via Banach–Steinhaus). -/
theorem tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F_k : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hFk : ∀ k, MemW1pLoc volume ⟨U, hU⟩ 2 (F_k k)) (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V)
    (hF_conv : Tendsto (fun k ↦ ∫ x in V, ‖F_k k x - F x‖ ^ 2) atTop (𝓝 0))
    (hDF_weak : ∀ (i j : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      MemLp g 2 (volume.restrict V) →
      Tendsto (fun k ↦ ∫ x in V, weakJacobianMatrix U (F_k k) x i j * g x) atTop
        (𝓝 (∫ x in V, weakJacobianMatrix U F x i j * g x))) :
    Tendsto (fun k ↦ ∫ x in U, sigma2Matrix (weakJacobianMatrix U (F_k k) x) * ψ x) atTop
      (𝓝 (∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x)) := by
  let μ := volume.restrict V
  have hmono : μ ≤ volume.restrict (closure V) := Measure.restrict_mono subset_closure le_rfl
  have hDFk_mem : ∀ (k : ℕ) (i j : Fin n),
      MemLp (fun x ↦ weakJacobianMatrix U (F_k k) x i j) 2 μ := fun k i j ↦
    (memLp_entry_of_memLpLocOn (memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU (hFk k))
      hVU hVc i j).mono_measure hmono
  have hentry_bdd : ∀ i j : Fin n, ∃ C : ℝ, ∀ k : ℕ,
      ∫ x in V, weakJacobianMatrix U (F_k k) x i j ^ 2 ≤ C := fun i j ↦ by
    let b_lp : ℕ → Lp ℝ 2 μ := fun k ↦
      (hDFk_mem k i j).toLp (fun x ↦ weakJacobianMatrix U (F_k k) x i j)
    let Λ : ℕ → Lp ℝ 2 μ →L[ℝ] ℝ := fun k ↦ innerSL ℝ (b_lp k)
    have hpt_bdd : ∀ G : Lp ℝ 2 μ, ∃ M : ℝ, ∀ k : ℕ, ‖Λ k G‖ ≤ M := fun G ↦ by
      let Lval : ℝ := ∫ x in V, weakJacobianMatrix U F x i j * G x
      have ht := hDF_weak i j G (Lp.memLp G)
      have ht' : Tendsto (fun k ↦ Λ k G) atTop (𝓝 Lval) := by
        refine ht.congr fun k ↦ ?_
        have hinner : ⟪b_lp k, G⟫_ℝ = ∫ x in V, weakJacobianMatrix U (F_k k) x i j * G x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hDFk_mem k i j).coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]
          dsimp [b_lp]
          rw [hx, mul_comm]
        exact hinner.symm
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp ht'.norm).2 (‖Lval‖ + 1) (by linarith))
      let S : Finset ℝ := insert (‖Lval‖ + 1) ((Finset.range N).image fun k ↦ ‖Λ k G‖)
      refine ⟨S.max' (Finset.insert_nonempty _ _), fun k ↦ ?_⟩
      by_cases hk : k < N
      · exact Finset.le_max' S _
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
      · exact (hN k (Nat.le_of_not_lt hk)).le.trans
          (Finset.le_max' S _ (Finset.mem_insert_self _ _))
    obtain ⟨C, hC⟩ := banach_steinhaus hpt_bdd
    refine ⟨C ^ 2, fun k ↦ ?_⟩
    have hnorm_eq : ‖Λ k‖ = ‖b_lp k‖ := innerSL_apply_norm (𝕜 := ℝ) (b_lp k)
    have hsq : ‖b_lp k‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm_eq ▸ hC k) 2
    have hint_eq : ‖b_lp k‖ ^ 2 = ∫ x in V, weakJacobianMatrix U (F_k k) x i j ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(hDFk_mem k i j).coeFn_toLp] with x hx
      rw [Real.norm_eq_abs, sq_abs, hx]
    linarith
  choose C_ij hC_ij using hentry_bdd
  have hDF_bdd : ∃ C : ℝ, ∀ᶠ k in atTop,
      ∫ x in V, frobeniusNorm (weakJacobianMatrix U (F_k k) x) ^ 2 ≤ C := by
    refine ⟨∑ i : Fin n, ∑ j : Fin n, C_ij i j, .of_forall fun k ↦ ?_⟩
    simp only [frobeniusNorm_sq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hDFk_mem k i j).integrable_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hDFk_mem k i j).integrable_sq]
    exact Finset.sum_le_sum fun j _ ↦ hC_ij i j k
  exact tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul_of_bdd
    hU hFk hF hVc hVU hψ hψc hψV hF_conv hDF_weak hDF_bdd

end WeakContinuity

end NormalizedPLaplace
