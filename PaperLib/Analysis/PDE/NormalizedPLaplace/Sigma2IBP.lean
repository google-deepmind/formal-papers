module

public import PaperLib.Analysis.PDE.NormalizedPLaplace.WeakJacobian

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Sets.Opens

/-!
# Divergence-Structure $\sigma_2$ Integration by Parts in $W^{1,2}_{\mathrm{loc}}$

Divergence-type integration by parts for the signed second elementary symmetric invariant
$\sigma_2(DF)$ of $W^{1,2}_{\mathrm{loc}}$ vector fields $F : \mathbb{R}^n \to \mathbb{R}^n$ and
regularized power-weighted gradient fields
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$:

* Divergence-structure integration by parts for $\int_U \sigma_2(DF) \psi\,dx$ against compactly
  supported $C^1$ multipliers
  (`NormalizedPLaplace.setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq`) proved via local
  test-function approximation in $W^{1,2}$.
* $C^1$ local Sobolev bridge (`NormalizedPLaplace.contDiffOn_powerGradient_gradient`,
  `NormalizedPLaplace.memW1pLoc_powerGradient_gradient`) and classical $C^2$ `powerGradient`
  specialization (`NormalizedPLaplace.setIntegral_sigma2Matrix_powerGradient_mul_eq`).

## Main declarations

* `NormalizedPLaplace.setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq`
* `NormalizedPLaplace.contDiffOn_powerGradient_gradient`
* `NormalizedPLaplace.memW1pLoc_powerGradient_gradient`
* `NormalizedPLaplace.setIntegral_sigma2Matrix_powerGradient_mul_eq`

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
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix
  Matrix.Norms.Frobenius Topology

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


/-! ### Section 2: General $W^{1,2}_{\mathrm{loc}}$ $\sigma_2$ Integration by Parts -/

section Sigma2IBPIdentity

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

private lemma setIntegral_mul_eq_integral_of_tsupport_subset {E : Type*} [TopologicalSpace E]
    [MeasureSpace E] {s : Set E} {f ψ : E → ℝ} (hψs : tsupport ψ ⊆ s) :
    ∫ x in s, f x * ψ x = ∫ x, f x * ψ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h), mul_zero]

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

private lemma integral_minor_smooth_mul_eq {n : ℕ}
    {g₁ g₂ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (i j : Fin n) :
    -(∫ x, (fderiv ℝ g₁ x (EuclideanSpace.single i 1) *
          fderiv ℝ g₂ x (EuclideanSpace.single j 1) -
        fderiv ℝ g₁ x (EuclideanSpace.single j 1) *
          fderiv ℝ g₂ x (EuclideanSpace.single i 1)) * ψ x) =
      (∫ x, g₁ x * fderiv ℝ g₂ x (EuclideanSpace.single j 1) * ∇ ψ x i) -
        (∫ x, g₁ x * fderiv ℝ g₂ x (EuclideanSpace.single i 1) * ∇ ψ x j) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let dg₂j : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ g₂ x (e j)
  let dg₂i : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ g₂ x (e i)
  have hg₁1 : ContDiff ℝ 1 g₁ := hg₁.of_le one_le_two
  have hg₂' : ContDiff ℝ 1 (fderiv ℝ g₂) := hg₂.fderiv_right (m := 1) (by norm_num)
  have hdg₂j : ContDiff ℝ 1 dg₂j :=
    ((ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.of_le le_top).comp hg₂'
  have hdg₂i : ContDiff ℝ 1 dg₂i :=
    ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.of_le le_top).comp hg₂'
  let H₁ : EuclideanSpace ℝ (Fin n) → ℝ := (g₁ * dg₂j) * ψ
  let H₂ : EuclideanSpace ℝ (Fin n) → ℝ := (g₁ * dg₂i) * ψ
  have hH₁ : ContDiff ℝ 1 H₁ := (hg₁1.mul hdg₂j).mul hψ
  have hH₂ : ContDiff ℝ 1 H₂ := (hg₁1.mul hdg₂i).mul hψ
  have hH₁c : HasCompactSupport H₁ := hψc.mul_left
  have hH₂c : HasCompactSupport H₂ := hψc.mul_left
  have hzero₁ := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) hH₁ hH₁c (e i)
  have hzero₂ := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) hH₂ hH₂c (e j)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ H₁ x (e i) - fderiv ℝ H₂ x (e j) =
        (fderiv ℝ g₁ x (e i) * dg₂j x - fderiv ℝ g₁ x (e j) * dg₂i x) * ψ x +
          g₁ x * dg₂j x * ∇ ψ x i - g₁ x * dg₂i x * ∇ ψ x j := fun x ↦ by
    have hd_g₁ : HasFDerivAt g₁ (fderiv ℝ g₁ x) x :=
      (hg₁1.differentiable one_ne_zero x).hasFDerivAt
    have hd_ψ : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      (hψ.differentiable one_ne_zero x).hasFDerivAt
    have hd_fg₂ : DifferentiableAt ℝ (fderiv ℝ g₂) x :=
      hg₂'.differentiable one_ne_zero x
    have hd_dg₂j : HasFDerivAt dg₂j
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ g₂) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hd_fg₂.hasFDerivAt
    have hd_dg₂i : HasFDerivAt dg₂i
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ g₂) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hd_fg₂.hasFDerivAt
    have h1 : fderiv ℝ H₁ x =
        (g₁ * dg₂j) x • fderiv ℝ ψ x +
          ψ x • (g₁ x • (ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ g₂) x) +
            dg₂j x • fderiv ℝ g₁ x) := ((hd_g₁.mul hd_dg₂j).mul hd_ψ).fderiv
    have h2 : fderiv ℝ H₂ x =
        (g₁ * dg₂i) x • fderiv ℝ ψ x +
          ψ x • (g₁ x • (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ g₂) x) +
            dg₂i x • fderiv ℝ g₁ x) := ((hd_g₁.mul hd_dg₂i).mul hd_ψ).fderiv
    have hsymm : fderiv ℝ (fderiv ℝ g₂) x (e i) (e j) = fderiv ℝ (fderiv ℝ g₂) x (e j) (e i) :=
      (hg₂.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (e i) (e j)
    rw [h1, h2, gradient_apply_eq_fderiv_single ψ x i, gradient_apply_eq_fderiv_single ψ x j]
    simp only [Pi.mul_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, e] at hsymm ⊢
    rw [hsymm]
    ring
  have hc_dg₁i : Continuous fun x ↦ fderiv ℝ g₁ x (e i) :=
    (hg₁1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc_dg₁j : Continuous fun x ↦ fderiv ℝ g₁ x (e j) :=
    (hg₁1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let fA : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (fderiv ℝ g₁ x (e i) * dg₂j x - fderiv ℝ g₁ x (e j) * dg₂i x) * ψ x
  let fB : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g₁ x * dg₂j x * ∇ ψ x i
  let fC : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g₁ x * dg₂i x * ∇ ψ x j
  have hint_A : Integrable fA volume :=
    (((hc_dg₁i.mul hdg₂j.continuous).sub (hc_dg₁j.mul hdg₂i.continuous)).mul
      hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hint_B : Integrable fB volume :=
    ((hg₁1.continuous.mul hdg₂j.continuous).mul
      (continuous_gradient_coord hψ i)).integrable_of_hasCompactSupport
      (hasCompactSupport_gradient_coord hψc i).mul_left
  have hint_C : Integrable fC volume :=
    ((hg₁1.continuous.mul hdg₂i.continuous).mul
      (continuous_gradient_coord hψ j)).integrable_of_hasCompactSupport
      (hasCompactSupport_gradient_coord hψc j).mul_left
  have hdiff_int : ∫ x, ((fA + fB) x - fC x) = 0 := by
    have heq : (fun x ↦ (fA + fB) x - fC x) = fun x ↦ fderiv ℝ H₁ x (e i) - fderiv ℝ H₂ x (e j) :=
      funext fun x ↦ (hpt x).symm
    rw [heq, integral_sub
      (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hH₁ hH₁c (e i))
      (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hH₂ hH₂c (e j)),
      hzero₁, hzero₂, sub_zero]
  rw [integral_sub (hint_A.add hint_B) hint_C, Pi.add_def, integral_add hint_A hint_B] at hdiff_int
  dsimp [fA, fB, fC, dg₂j, dg₂i, e] at hdiff_int
  linarith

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

private lemma exists_testFunction_l2_approx_of_memW1pLoc {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {V V' : Opens (EuclideanSpace ℝ (Fin n))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVV' : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ V')
    (hV'c : IsCompact (closure (V' : Set (EuclideanSpace ℝ (Fin n)))))
    (hV'U : closure (V' : Set (EuclideanSpace ℝ (Fin n))) ⊆ U)
    (c : ℝ) (k : Fin n) :
    ∃ φ_seq : ℕ → 𝓓(V', ℝ),
      Tendsto (fun m ↦ ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ((φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) x - (F x k - c)) ^ 2) atTop (𝓝 0) ∧
      ∀ r : Fin n, Tendsto (fun m ↦ ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        (fderiv ℝ (φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single r 1) -
          weakJacobianMatrix U F x k r) ^ 2) atTop (𝓝 0) := by
  have hVV'_le : V ≤ V' := SetLike.coe_subset_coe.mp (subset_closure.trans hVV')
  have hV'_fin : IsFiniteMeasure (volume.restrict (V' : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hV'c.measure_lt_top⟩
  obtain ⟨u_vec, hu_vec⟩ := (memW1pLoc_iff_forall_w1pVec.mp hF) V' hV'c hV'U
  let u : W1p volume V' 2 := u_vec k
  have hu : W1p.value u =ᵐ[volume.restrict (V' : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ F x k := by
    filter_upwards [W1pVec.value_apply_ae u_vec, hu_vec] with x hx1 hx2
    exact (hx1 k).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hx2)
  let w' : W1p volume V' 2 := u - W1p.const c
  let w : W1p volume V 2 := W1p.restrictL hVV'_le w'
  have hcl := TauCeti.W1p.restrictL_mem_closure_range_ofTestFunctionₗ (U := V) (Omega := V')
    (mu := volume) (p := 2) (by norm_num) hVc hVV' w'
  obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose φ_seq hφ_seq using hz_mem
  let w_seq : ℕ → W1p volume V 2 := fun m ↦
    W1p.restrictL hVV'_le (W1p.ofTestFunctionₗ volume V' 2 (φ_seq m))
  have hw_tendsto : Tendsto w_seq atTop (𝓝 w) := hz_lim.congr fun m ↦ (hφ_seq m).symm
  obtain ⟨hv_lim, hg_lim⟩ := W1p.tendsto_iff_value_gradient.mp hw_tendsto
  have hval_w_ae : W1p.value w =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ F x k - c := by
    have hsub := W1p.value_sub_ae u (W1p.const c)
    have hc_ae := Lp.coeFn_const 2 (volume.restrict (V' : Set (EuclideanSpace ℝ (Fin n)))) c
    have hw'_ae : W1p.value w' =ᵐ[volume.restrict (V' : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ F x k - c := by
      filter_upwards [hsub, hu, W1p.value_const (mu := volume) (Omega := V') (p := 2) c ▸ hc_ae]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Function.const_apply]
    exact (W1p.value_restrictL_ae hVV'_le w').trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVV'_le) hw'_ae)
  refine ⟨φ_seq, ?_, fun r ↦ ?_⟩
  · have hnorm0 : Tendsto (fun m ↦ ‖W1p.value (w_seq m - w)‖ ^ 2) atTop (𝓝 0) := by
      have ht := tendsto_iff_norm_sub_tendsto_zero.mp hv_lim
      simpa using ht.pow 2
    refine hnorm0.congr fun m ↦ ?_
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_sub_ae (w_seq m) w,
      W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) hVV'_le (φ_seq m), hval_w_ae] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  · let Vset : Set (EuclideanSpace ℝ (Fin n)) := V
    have hgnorm0 : Tendsto (fun m ↦ ‖W1p.gradient (w_seq m - w)‖ ^ 2) atTop (𝓝 0) := by
      have ht := tendsto_iff_norm_sub_tendsto_zero.mp hg_lim
      simpa using ht.pow 2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hgnorm0
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hg_test_ae : W1p.gradient (W1p.ofTestFunctionₗ volume V' 2 (φ_seq m))
        =ᵐ[volume.restrict (V' : Set (EuclideanSpace ℝ (Fin n)))]
          ∇ (φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := volume) 2 (φ_seq m)
    have hg_seq_ae : W1p.gradient (w_seq m) =ᵐ[volume.restrict Vset]
        ∇ (φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (W1p.gradient_restrictL_ae hVV'_le (W1p.ofTestFunctionₗ volume V' 2 (φ_seq m))).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVV'_le) hg_test_ae)
    have hae_jac := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVV'_le)
      (weakJacobianMatrix_apply_ae_eq_gradient hU hF (subset_closure.trans hV'U) hu r)
    have hgrad_w' : W1p.gradient w' = W1p.gradient u := by simp [w']
    have hint_coord : Integrable
        (fun x ↦ (fderiv ℝ (φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single r 1) -
          weakJacobianMatrix U F x k r) ^ 2)
        (volume.restrict Vset) := by
      have h1 : MemLp
          (fun x ↦ fderiv ℝ (φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single r 1))
          2 (volume.restrict Vset) :=
        ((((φ_seq m).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero |>.clm_apply
          continuous_const).memLp_of_hasCompactSupport
          ((φ_seq m).hasCompactSupport.fderiv_apply (𝕜 := ℝ) _)).mono_measure
          Measure.restrict_le_self
      have h2 : MemLp (fun x ↦ weakJacobianMatrix U F x k r) 2 (volume.restrict Vset) :=
        (memLp_entry_of_memLpLocOn (memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF)
          (hVV'.trans (subset_closure.trans hV'U)) hVc k r).mono_measure
          (Measure.restrict_mono subset_closure le_rfl)
      exact (h1.sub h2).integrable_sq
    refine integral_mono_ae hint_coord
      (Lp.memLp (W1p.gradient (w_seq m - w))).norm.integrable_sq ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient (w_seq m)) (W1p.gradient w),
      hg_seq_ae, W1p.gradient_restrictL_ae hVV'_le w', hae_jac] with x hsub hx_seq hx_w hx_jac
    have hcoord : (W1p.gradient (w_seq m - w) x) r =
        fderiv ℝ (φ_seq m : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single r 1) -
          weakJacobianMatrix U F x k r := by
      rw [map_sub, hsub, Pi.sub_apply, PiLp.sub_apply, hx_seq, hx_w, hgrad_w', ← hx_jac,
        gradient_apply_eq_fderiv_single]
    rw [← hcoord, ← sum_sq_euclideanSpace_apply]
    exact Finset.single_le_sum (fun t _ ↦ sq_nonneg _) (Finset.mem_univ r)

private lemma tendsto_setIntegral_mul_mul_of_l2 {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {a_seq b_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a₀ b₀ θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_seq : ∀ m, MemLp (a_seq m) 2 (volume.restrict V))
    (ha₀ : MemLp a₀ 2 (volume.restrict V))
    (hb_seq : ∀ m, MemLp (b_seq m) 2 (volume.restrict V))
    (hb₀ : MemLp b₀ 2 (volume.restrict V))
    (ha_lim : Tendsto (fun m ↦ ∫ x in V, (a_seq m x - a₀ x) ^ 2) atTop (𝓝 0))
    (hb_lim : Tendsto (fun m ↦ ∫ x in V, (b_seq m x - b₀ x) ^ 2) atTop (𝓝 0))
    (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    Tendsto (fun m ↦ ∫ x in V, a_seq m x * b_seq m x * θ x) atTop
      (𝓝 (∫ x in V, a₀ x * b₀ x * θ x)) := by
  let μ := volume.restrict V
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_hasCompactSupport hθ hθc
  let u_lp : ℕ → Lp ℝ 2 μ := fun m ↦ (ha_seq m).toLp (a_seq m)
  let u₀_lp : Lp ℝ 2 μ := ha₀.toLp a₀
  let vθ_lp : ℕ → Lp ℝ 2 μ := fun m ↦
    (memLp_mul_bounded_continuous (hb_seq m) hθ hθc).toLp (fun x ↦ b_seq m x * θ x)
  let vθ₀_lp : Lp ℝ 2 μ :=
    (memLp_mul_bounded_continuous hb₀ hθ hθc).toLp (fun x ↦ b₀ x * θ x)
  have hu_tendsto : Tendsto u_lp atTop (𝓝 u₀_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ha_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun m ↦ ?_
    have hsq : ‖u_lp m - u₀_lp‖ ^ 2 = ∫ x in V, (a_seq m x - a₀ x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u_lp m) u₀_lp, (ha_seq m).coeFn_toLp, ha₀.coeFn_toLp]
        with x hsub h1 h2
      rw [Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, h1, h2]
    rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hvθ_tendsto : Tendsto vθ_lp atTop (𝓝 vθ₀_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (by simpa [mul_zero] using hb_lim.const_mul (M ^ 2))
    rw [Real.sqrt_zero] at hsqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsqrt
    have hsq : ‖vθ_lp m - vθ₀_lp‖ ^ 2 ≤ M ^ 2 * ∫ x in V, (b_seq m x - b₀ x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
        (((hb_seq m).sub hb₀).integrable_sq.const_mul _) ?_
      filter_upwards [Lp.coeFn_sub (vθ_lp m) vθ₀_lp,
        (memLp_mul_bounded_continuous (hb_seq m) hθ hθc).coeFn_toLp,
        (memLp_mul_bounded_continuous hb₀ hθ hθc).coeFn_toLp] with x hsub h1 h2
      rw [Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, h1, h2, ← sub_mul, mul_pow, mul_comm,
        ← sq_abs (θ x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) (sq_nonneg _)
    rw [Function.comp_apply, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hinner := Filter.Tendsto.inner (𝕜 := ℝ) hu_tendsto hvθ_tendsto
  have h_eq : ∀ (a b : EuclideanSpace ℝ (Fin n) → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      ⟪ha.toLp a, (memLp_mul_bounded_continuous hb hθ hθc).toLp (fun x ↦ b x * θ x)⟫_ℝ =
        ∫ x in V, a x * b x * θ x := fun a b ha hb ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, (memLp_mul_bounded_continuous hb hθ hθc).coeFn_toLp]
      with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]
    ring
  rw [← h_eq a₀ b₀ ha₀ hb₀]
  exact hinner.congr fun m ↦ h_eq (a_seq m) (b_seq m) (ha_seq m) (hb_seq m)

private lemma setIntegral_minor_weakJacobianMatrix_mul_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    -(∫ x in U, (weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
        weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x) =
      (∫ x in U, (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i) -
        (∫ x in U, (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j) := by
  obtain ⟨V', hψV', hV'U, hV'c⟩ :=
    Opens.exists_between_and_isCompact_closure (U := ⟨U, hU⟩) hψc hψU
  obtain ⟨V, hψV, hVV', hVc⟩ :=
    Opens.exists_between_and_isCompact_closure (U := V') hψc hψV'
  let Vset : Set (EuclideanSpace ℝ (Fin n)) := V
  have hmono : volume.restrict Vset ≤ volume.restrict (closure Vset) :=
    Measure.restrict_mono subset_closure le_rfl
  have hVU_cl : closure Vset ⊆ U := hVV'.trans (subset_closure.trans hV'U)
  obtain ⟨φ_i, hφi_val, hφi_deriv⟩ := exists_testFunction_l2_approx_of_memW1pLoc
    hU hF hVc hVV' hV'c hV'U (c i) i
  obtain ⟨φ_j, _, hφj_deriv⟩ := exists_testFunction_l2_approx_of_memW1pLoc
    hU hF hVc hVV' hV'c hV'U (c j) j
  let dtest (φ : 𝓓(V', ℝ)) (r : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single r 1)
  have hmem_test : ∀ φ : 𝓓(V', ℝ),
      MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Vset) := fun φ ↦
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  have hmem_dtest : ∀ (φ : 𝓓(V', ℝ)) (r : Fin n),
      MemLp (dtest φ r) 2 (volume.restrict Vset) := fun φ r ↦
    ((((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _)).mono_measure Measure.restrict_le_self
  have hmem_Fi : MemLp (fun x ↦ F x i - c i) 2 (volume.restrict Vset) :=
    (memLp_coord_sub_of_memW1pLoc hU hF hVU_cl hVc c i).mono_measure hmono
  have hmem_DF : ∀ k r : Fin n,
      MemLp (fun x ↦ weakJacobianMatrix U F x k r) 2 (volume.restrict Vset) := fun k r ↦
    (memLp_entry_of_memLpLocOn (memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF)
      hVU_cl hVc k r).mono_measure hmono
  have ht1 := tendsto_setIntegral_mul_mul_of_l2 (fun m ↦ hmem_dtest (φ_i m) i) (hmem_DF i i)
    (fun m ↦ hmem_dtest (φ_j m) j) (hmem_DF j j) (hφi_deriv i) (hφj_deriv j) hψ.continuous hψc
  have ht2 := tendsto_setIntegral_mul_mul_of_l2 (fun m ↦ hmem_dtest (φ_i m) j) (hmem_DF i j)
    (fun m ↦ hmem_dtest (φ_j m) i) (hmem_DF j i) (hφi_deriv j) (hφj_deriv i) hψ.continuous hψc
  have ht3 := tendsto_setIntegral_mul_mul_of_l2 (fun m ↦ hmem_test (φ_i m)) hmem_Fi
    (fun m ↦ hmem_dtest (φ_j m) j) (hmem_DF j j) hφi_val (hφj_deriv j)
    (continuous_gradient_coord hψ i) (hasCompactSupport_gradient_coord hψc i)
  have ht4 := tendsto_setIntegral_mul_mul_of_l2 (fun m ↦ hmem_test (φ_i m)) hmem_Fi
    (fun m ↦ hmem_dtest (φ_j m) i) (hmem_DF j i) hφi_val (hφj_deriv i)
    (continuous_gradient_coord hψ j) (hasCompactSupport_gradient_coord hψc j)
  have hstep : ∀ m : ℕ,
      -((∫ x in Vset, dtest (φ_i m) i x * dtest (φ_j m) j x * ψ x) -
        (∫ x in Vset, dtest (φ_i m) j x * dtest (φ_j m) i x * ψ x)) =
      (∫ x in Vset, (φ_i m : EuclideanSpace ℝ (Fin n) → ℝ) x * dtest (φ_j m) j x * ∇ ψ x i) -
        (∫ x in Vset, (φ_i m : EuclideanSpace ℝ (Fin n) → ℝ) x * dtest (φ_j m) i x * ∇ ψ x j) :=
    fun m ↦ by
      have hsm := integral_minor_smooth_mul_eq
        ((φ_i m).contDiff.of_le (by simp)) ((φ_j m).contDiff.of_le (by simp)) hψ hψc i j
      have hint1 : Integrable (fun x ↦ dtest (φ_i m) i x * dtest (φ_j m) j x * ψ x)
          (volume.restrict Vset) :=
        ((hmem_dtest (φ_i m) i).integrable_mul
          (memLp_mul_bounded_continuous (hmem_dtest (φ_j m) j) hψ.continuous hψc)).congr
          (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
      have hint2 : Integrable (fun x ↦ dtest (φ_i m) j x * dtest (φ_j m) i x * ψ x)
          (volume.restrict Vset) :=
        ((hmem_dtest (φ_i m) j).integrable_mul
          (memLp_mul_bounded_continuous (hmem_dtest (φ_j m) i) hψ.continuous hψc)).congr
          (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
      have hsub : (∫ x in Vset, dtest (φ_i m) i x * dtest (φ_j m) j x * ψ x) -
          (∫ x in Vset, dtest (φ_i m) j x * dtest (φ_j m) i x * ψ x) =
          ∫ x in Vset,
            (dtest (φ_i m) i x * dtest (φ_j m) j x -
              dtest (φ_i m) j x * dtest (φ_j m) i x) * ψ x := by
        rw [← integral_sub hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
      rw [hsub, setIntegral_mul_eq_integral_of_tsupport_subset hψV,
        setIntegral_mul_grad_eq_integral_of_tsupport_subset hψV i,
        setIntegral_mul_grad_eq_integral_of_tsupport_subset hψV j]
      exact hsm
  have heqV := tendsto_nhds_unique (ht1.sub ht2).neg ((ht3.sub ht4).congr fun m ↦ (hstep m).symm)
  have hint_df1 : Integrable
      (fun x ↦ weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j * ψ x)
      (volume.restrict Vset) :=
    ((hmem_DF i i).integrable_mul
      (memLp_mul_bounded_continuous (hmem_DF j j) hψ.continuous hψc)).congr
      (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
  have hint_df2 : Integrable
      (fun x ↦ weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i * ψ x)
      (volume.restrict Vset) :=
    ((hmem_DF i j).integrable_mul
      (memLp_mul_bounded_continuous (hmem_DF j i) hψ.continuous hψc)).congr
      (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
  have hsub_df :
      (∫ x in Vset, weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j * ψ x) -
        (∫ x in Vset, weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i * ψ x) =
      ∫ x in U, (weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
        weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x := by
    rw [← integral_sub hint_df1 hint_df2,
      show (∫ x in Vset,
          (fun y ↦ weakJacobianMatrix U F y i i * weakJacobianMatrix U F y j j * ψ y) x -
            (fun y ↦ weakJacobianMatrix U F y i j * weakJacobianMatrix U F y j i * ψ y) x) =
        ∫ x in Vset, (weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
          weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x from
        integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
      setIntegral_mul_eq_integral_of_tsupport_subset hψV,
      setIntegral_mul_eq_integral_of_tsupport_subset hψU]
  rw [hsub_df, setIntegral_mul_grad_eq_integral_of_tsupport_subset hψV i,
    ← setIntegral_mul_grad_eq_integral_of_tsupport_subset hψU i,
    setIntegral_mul_grad_eq_integral_of_tsupport_subset hψV j,
    ← setIntegral_mul_grad_eq_integral_of_tsupport_subset hψU j] at heqV
  exact heqV

private lemma integrableOn_minor_weakJacobianMatrix_mul {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (i j : Fin n) :
    IntegrableOn (fun x ↦ (weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
      weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x) U volume := by
  have hmat := memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF
  have h1 := (memLp_entry_of_memLpLocOn hmat hψU hψc i i).integrable_mul
    (memLp_mul_bounded_continuous (memLp_entry_of_memLpLocOn hmat hψU hψc j j) hψ.continuous hψc)
  have h2 := (memLp_entry_of_memLpLocOn hmat hψU hψc i j).integrable_mul
    (memLp_mul_bounded_continuous (memLp_entry_of_memLpLocOn hmat hψU hψc j i) hψ.continuous hψc)
  have hK : Integrable (fun x ↦ (weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
      weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x)
      (volume.restrict (tsupport ψ)) :=
    (h1.sub h2).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
  exact integrableOn_of_integrable_restrict (isClosed_tsupport ψ).measurableSet
    hU.measurableSet hψU hK fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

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

/-- General $W^{1,2}_{\mathrm{loc}}$ integration-by-parts identity for $\sigma_2(DF)$: for any
vector field $F \in W^{1,2}_{\mathrm{loc}}(U)$ on an open set $U \subseteq \mathbb{R}^n$, any
compactly supported $C^1$ multiplier $\psi$ with $\mathrm{tsupport}\,\psi \subseteq U$, and any
shift vector $c \in \mathbb{R}^n$,
$$\int_U \sigma_2(DF(x)) \psi(x)\,dx =
  \int_U \sum_{i < j} (F_i(x) - c_i) (DF(x))_{jj} (\nabla\psi(x))_i\,dx
  - \int_U \sum_{i < j} (F_i(x) - c_i) (DF(x))_{ji} (\nabla\psi(x))_j\,dx.$$ -/
theorem setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    ∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x =
      (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) -
      (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0) := by
  have hrewrite : ∀ x : EuclideanSpace ℝ (Fin n),
      sigma2Matrix (weakJacobianMatrix U F x) * ψ x =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            -((weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
              weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x)
          else 0 := fun x ↦ by
    rw [sigma2Matrix_def, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hrewrite]
  have hint_lhs : ∀ i j : Fin n, IntegrableOn (fun x ↦
      if i < j then
        -((weakJacobianMatrix U F x i i * weakJacobianMatrix U F x j j -
          weakJacobianMatrix U F x i j * weakJacobianMatrix U F x j i) * ψ x)
      else 0) U volume := fun i j ↦ by
    split_ifs
    · exact (integrableOn_minor_weakJacobianMatrix_mul hU hF hψ hψc hψU i j).neg
    · exact integrableOn_zero
  have hint_rhs1 : ∀ i j : Fin n, IntegrableOn (fun x ↦
      if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) U volume :=
    fun i j ↦ by
      split_ifs
      · exact integrableOn_sub_weakJacobianMatrix_grad_mul hU hF hψ hψc hψU c i j j i
      · exact integrableOn_zero
  have hint_rhs2 : ∀ i j : Fin n, IntegrableOn (fun x ↦
      if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0) U volume :=
    fun i j ↦ by
      split_ifs
      · exact integrableOn_sub_weakJacobianMatrix_grad_mul hU hF hψ hψc hψU c i j i j
      · exact integrableOn_zero
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_lhs i j,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_rhs1 i j,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_rhs2 i j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_lhs i j,
    integral_finsetSum Finset.univ fun j _ ↦ hint_rhs1 i j,
    integral_finsetSum Finset.univ fun j _ ↦ hint_rhs2 i j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ite_true, integral_neg]
    exact setIntegral_minor_weakJacobianMatrix_mul_eq hU hF hψ hψc hψU c i j
  · simp [hij]

/-- If $v$ is $C^2$ on an open set $U \subseteq \mathbb{R}^n$ and $\varepsilon > 0$, then the
regularized power-weighted gradient field
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$ is $C^1$ on $U$. -/
theorem contDiffOn_powerGradient_gradient {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (fun y ↦ powerGradient β ε (∇ v y)) U := by
  have hgrad : ContDiffOn ℝ 1 (∇ v) U :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.of_le le_top)
      |>.comp_contDiffOn (hv.fderiv_of_isOpen hU (by norm_num))
  exact ((contDiff_powerGradient β hε).of_le le_top).comp_contDiffOn hgrad

/-- If $v$ is $C^2$ on an open set $U \subseteq \mathbb{R}^n$ and $\varepsilon > 0$, then
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$ belongs to
$W^{1,2}_{\mathrm{loc}}(U)$. -/
theorem memW1pLoc_powerGradient_gradient {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 2 v U) :
    MemW1pLoc volume ⟨U, hU⟩ 2 (fun y ↦ powerGradient β ε (∇ v y)) :=
  memW1pLoc_of_contDiffOn (contDiffOn_powerGradient_gradient β hε hU hv)

/-- Classical $C^2$ specialization of the $\sigma_2$ integration-by-parts identity to the
regularized power-weighted gradient field
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$ when $\varepsilon > 0$. -/
theorem setIntegral_sigma2Matrix_powerGradient_mul_eq {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 2 v U)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    ∫ x in U, sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) * ψ x =
      (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          (powerGradient β ε (∇ v x) i - c i) *
            jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x j j * ∇ ψ x i
        else 0) -
      (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          (powerGradient β ε (∇ v x) i - c i) *
            jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x j i * ∇ ψ x j
        else 0) := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ powerGradient β ε (∇ v y)
  have hFc : ContDiffOn ℝ 1 F U := contDiffOn_powerGradient_gradient β hε hU hv
  have hF_w12 : MemW1pLoc volume ⟨U, hU⟩ 2 F := memW1pLoc_powerGradient_gradient β hε hU hv
  have hae := weakJacobianMatrix_ae_eq_jacobianMatrix hU hFc
  have hibp := setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq hU hF_w12 hψ hψc hψU c
  have h1 : ∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x =
      ∫ x in U, sigma2Matrix (jacobianMatrix F x) * ψ x :=
    integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h2 : (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) =
      ∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (F x i - c i) * jacobianMatrix F x j j * ∇ ψ x i else 0 :=
    integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h3 : (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0) =
      ∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (F x i - c i) * jacobianMatrix F x j i * ∇ ψ x j else 0 :=
    integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  rwa [h1, h2, h3] at hibp

end Sigma2IBPIdentity

end NormalizedPLaplace
