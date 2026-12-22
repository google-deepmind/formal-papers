module

public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Analysis.Calculus.EvenSmoothFactorization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Test Functions, Radial Distributions, and Spherical Radialization

This module develops radial (orthogonally invariant) test functions and distributions on a real
inner product space `E`, the radial mean operator `φ ↦ φ^o` on `ℝ`, and the continuous linear
radialization projection `φ ↦ φ̃ = (x ↦ φ^o ‖x‖)` on `𝓓(E, ℝ)`, together with its idempotence,
orthogonal invariance, integral preservation, and dilation commutation laws.

## Main declarations

* `TestFunction.IsRadial`, `TestFunction.isRadial_iff`,
  `TestFunction.isRadial_iff_function_isRadial`, `TestFunction.isRadial_iff_eq_of_norm_eq`,
  `TestFunction.isRadial_iff_exists_even_testFunction`:
  orthogonal invariance of test functions on `E`, norm-only characterization via Householder
  reflections, and smooth even factorization on `ℝ`.
* `Distribution.IsRadial`, `Distribution.isRadial_iff`, `Distribution.isRadial_iff_apply`:
  orthogonal invariance of distributions under `compCLMOfContinuousLinearEquiv` and its test-pairing
  formulation.
* `TestFunction.radialMeanFun`, `TestFunction.radialMeanFun_neg`,
  `TestFunction.radialMeanFun_transport_linearIsometryEquiv`,
  `TestFunction.hasCompactSupport_radialMeanFun`, `TestFunction.contDiff_radialMeanFun`,
  `TestFunction.radialMean`, `TestFunction.radialMean_neg`,
  `TestFunction.radialMean_transport_linearIsometryEquiv`: spherical averaging `φ^o(r)` of a test
  function as a continuous linear map `𝓓(E, ℝ) →L[ℝ] 𝓓(ℝ, ℝ)`.
* `TestFunction.radializeCLM`, `TestFunction.isRadial_radializeCLM`,
  `TestFunction.IsRadial.radializeCLM_eq`, `TestFunction.radializeCLM_radializeCLM`,
  `TestFunction.radializeCLM_comp_radializeCLM`, `TestFunction.transportTestFunction_radializeCLM`,
  `TestFunction.radializeCLM_transport_linearIsometryEquiv`, `TestFunction.integral_radializeCLM`,
  `TestFunction.dilateCLM_radializeCLM`: continuous linear radialization `φ̃(x) = φ^o(‖x‖)`,
  idempotence, orthogonal invariance, integral preservation, and dilation commutation.

## References

* Ricardo Estrada, Kevin Kellinsky-Gonzalez, *Distributional point values and delta sequences*,
  arXiv:2102.13641 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Interval LineDeriv Matrix Topology

/-! ### Private inner-product, sphere-averaging, and calculus helpers -/

private lemma exists_unit_vector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  refine ⟨‖w‖⁻¹ • w, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

private lemma abs_det_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det (U.toContinuousLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
  let b := stdOrthonormalBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (U.toContinuousLinearEquiv : E →ₗ[ℝ] E)
  have hMM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, M, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
    have hcoe : ∀ k, (U.toContinuousLinearEquiv : E →ₗ[ℝ] E) (b.toBasis k) = U (b k) :=
      fun _ ↦ rfl
    simp_rw [hcoe, b.repr_apply_apply]
    have hsum : ∑ k, ⟪b k, U (b i)⟫_ℝ * ⟪b k, U (b j)⟫_ℝ = ⟪U (b i), U (b j)⟫_ℝ := by
      have hb : ∑ k, ⟪b k, U (b i)⟫_ℝ • b k = U (b i) := b.sum_repr' (U (b i))
      calc ∑ k, ⟪b k, U (b i)⟫_ℝ * ⟪b k, U (b j)⟫_ℝ
          = ∑ k, ⟪⟪b k, U (b i)⟫_ℝ • b k, U (b j)⟫_ℝ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_smul_left]
        _ = ⟪∑ k, ⟪b k, U (b i)⟫_ℝ • b k, U (b j)⟫_ℝ := (sum_inner _ _ _).symm
        _ = ⟪U (b i), U (b j)⟫_ℝ := by rw [hb]
    rw [hsum, U.inner_map_map, b.inner_eq_ite i j]
  have hsq : (LinearMap.det (U.toContinuousLinearEquiv : E →ₗ[ℝ] E) : ℝ) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← LinearMap.det_toMatrix b.toBasis (U.toContinuousLinearEquiv : E →ₗ[ℝ] E), one_pow]
    change M.det ^ 2 = 1
    calc M.det ^ 2 = M.det * M.det := sq M.det
      _ = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [hMM, Matrix.det_one]
  simpa using (sq_eq_sq_iff_abs_eq_abs _ 1).mp hsq

private lemma integral_toSphere_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : E ≃ₗᵢ[ℝ] E) {h : E → ℝ} (hh : Continuous h) :
    ∫ w : sphere (0 : E) 1, h (U (w : E)) ∂volume.toSphere =
      ∫ w : sphere (0 : E) 1, h (w : E) ∂volume.toSphere := by
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map U fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := U.continuous.measurable.subtype_map _
  have hmap : volume.toSphere.map g = volume.toSphere := by
    rw [U.map_toSphere volume, U.measurePreserving.map_eq]
  have hint : ∫ v : sphere (0 : E) 1, h (v : E) ∂(volume.toSphere.map g) =
      ∫ w : sphere (0 : E) 1, h (g w : E) ∂volume.toSphere :=
    integral_map hg_meas.aemeasurable
      (hh.comp continuous_subtypeVal).aestronglyMeasurable
  rw [hmap] at hint
  exact hint.symm

private lemma toSphere_real_univ_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    0 < (volume : Measure E).toSphere.real univ := by
  rw [Measure.toSphere_real_apply_univ]
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)

private lemma contDiff_iteratedDeriv_infty {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k η) := by
  induction k with
  | zero => simpa using hη
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma hasCompactSupport_iteratedDeriv {η : ℝ → ℝ} (hηc : HasCompactSupport η) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k η) := by
  induction k with
  | zero => simpa using hηc
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma iteratedDeriv_add_iteratedDeriv_eq {η : ℝ → ℝ} (m k : ℕ) :
    iteratedDeriv m (iteratedDeriv k η) = iteratedDeriv (m + k) η := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma prod_le_one_of_nonneg {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i : ι, f i ≤ 1 := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i _ ↦ h0 i
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul (h1 a) ih hs zero_le_one
      _ = 1 := one_mul 1

/-! ### Even division-by-`r` derivative operator on `ℝ` -/

private def evenDivDeriv (η : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv 2 η (t * r)

private lemma evenDivDeriv_neg {η : ℝ → ℝ} (hη : ∀ r, η (-r) = η r) (r : ℝ) :
    evenDivDeriv η (-r) = evenDivDeriv η r := by
  simp only [evenDivDeriv]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h2 : (fun x : ℝ ↦ η (-x)) = η := funext hη
  have hev := congrFun (congrArg (iteratedDeriv 2) h2) (t * r)
  rw [iteratedDeriv_comp_neg] at hev
  simpa [mul_neg] using hev

private lemma mul_evenDivDeriv_eq_deriv {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηe : ∀ r, η (-r) = η r) (r : ℝ) :
    r * evenDivDeriv η r = deriv η r := by
  have hd0 : deriv η 0 = 0 := by
    have h2 : (fun x : ℝ ↦ η (-x)) = η := funext hηe
    have h0 := congrFun (congrArg deriv h2) 0
    rw [deriv_comp_neg, neg_zero] at h0
    linarith
  have hftc : ∫ t in (0 : ℝ)..1, r * iteratedDeriv 2 η (t * r) =
      deriv η (1 * r) - deriv η (0 * r) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ deriv η (t * r))
      (fun t _ ↦ ?_) ?_
    · have hd1 : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hηs).2
      have hderiv : HasDerivAt (deriv η) (iteratedDeriv 2 η (t * r)) (t * r) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hd1.differentiable (by simp) (t * r)).hasDerivAt
      have hmul : HasDerivAt (fun x : ℝ ↦ x * r) r t := by
        simpa using (hasDerivAt_id t).mul_const r
      have hc := hderiv.comp t hmul
      simpa [Function.comp_def, mul_comm] using hc
    · exact (((contDiff_iteratedDeriv_infty hηs 2).continuous).comp
        (continuous_id.mul continuous_const)).const_mul r |>.intervalIntegrable 0 1
  simp only [one_mul, zero_mul, hd0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc

private lemma evenDivDeriv_eq_zero_of_notMem_closedBall {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηe : ∀ r, η (-r) = η r) {R : ℝ} (hsupp : tsupport η ⊆ closedBall (0 : ℝ) R)
    {r : ℝ} (hr : r ∉ closedBall (0 : ℝ) R) :
    evenDivDeriv η r = 0 := by
  by_cases h0 : r = 0
  · subst h0
    have hη0 : η = 0 := funext fun x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have hx' := mem_closedBall_zero_iff.mp (hsupp hx)
      simp only [mem_closedBall, dist_self, not_le] at hr
      linarith [norm_nonneg x]
    have hd2 : iteratedDeriv 2 η = 0 := by
      ext x; rw [hη0]; simp [iteratedDeriv_eq_iteratedFDeriv]
    simp [evenDivDeriv, hd2]
  · have hne : r ∉ tsupport η := fun hmem ↦ hr (hsupp hmem)
    have hev : η =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp hne
    have hdrv : deriv η r = 0 := by rw [hev.deriv_eq]; simp
    have hmul := mul_evenDivDeriv_eq_deriv hηs hηe r
    rw [hdrv] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left h0

private lemma hasCompactSupport_evenDivDeriv {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηe : ∀ r, η (-r) = η r) (hηc : HasCompactSupport η) :
    HasCompactSupport (evenDivDeriv η) := by
  obtain ⟨R, hR⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  exact HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun r hr ↦
    evenDivDeriv_eq_zero_of_notMem_closedBall hηs hηe hR hr

private lemma contDiff_and_iteratedDeriv_evenDivDeriv {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (N : ℕ) :
    ContDiff ℝ N (evenDivDeriv η) ∧
      ∀ r : ℝ, iteratedDeriv N (evenDivDeriv η) r =
        ∫ t in (0 : ℝ)..1, t ^ N * iteratedDeriv (N + 2) η (t * r) := by
  let u : ℝ → ℝ → ℝ := fun s r ↦ iteratedDeriv 2 η (s * r)
  have hd2 : ContDiff ℝ ∞ (iteratedDeriv 2 η) := contDiff_iteratedDeriv_infty hηs 2
  have hu : ∀ᵐ s ∂volume.restrict (Ι (0 : ℝ) 1), ContDiff ℝ N (u s) :=
    ae_of_all _ fun s ↦ (hd2.comp (contDiff_const.mul contDiff_id)).of_le (by simp)
  have hfd_eq : ∀ (k : ℕ) (s x : ℝ),
      iteratedFDeriv ℝ k (u s) x =
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k ↦ ℝ) (fun _ : Fin k ↦ ℝ) ℝ
          (fun _ ↦ s • ContinuousLinearMap.id ℝ ℝ)
          (iteratedFDeriv ℝ k (iteratedDeriv 2 η) (s * x)) := by
    intro k s x
    have hfun : u s = (iteratedDeriv 2 η) ∘ (s • ContinuousLinearMap.id ℝ ℝ) := by
      ext r; simp [u]
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hd2 x (by simp)]
    rfl
  have hmeas_cont : ∀ (k : ℕ) (x : ℝ),
      Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ k (u s) x) := by
    intro k x
    simp_rw [hfd_eq]
    have h1 : Continuous (fun s : ℝ ↦
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k ↦ ℝ) (fun _ : Fin k ↦ ℝ) ℝ
          (fun _ ↦ s • ContinuousLinearMap.id ℝ ℝ)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin k ↦ ℝ) (fun _ : Fin k ↦ ℝ) ℝ).continuous_of_bound 1 (fun f ↦ by
          rw [one_mul]
          exact ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
            (E := fun _ : Fin k ↦ ℝ) (E₁ := fun _ : Fin k ↦ ℝ) (G := ℝ) f) |>.comp
        (continuous_pi fun _ ↦ continuous_id.smul continuous_const)
    have h2 : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ k (iteratedDeriv 2 η) (s * x)) :=
      (hd2.continuous_iteratedFDeriv (by simp)).comp (continuous_id.mul continuous_const)
    exact h1.clm_apply h2
  have hmeas : ∀ k ≤ N, ∀ x : ℝ,
      AEStronglyMeasurable (fun s : ℝ ↦ iteratedFDeriv ℝ k (u s) x)
        (volume.restrict (Ι (0 : ℝ) 1)) := fun k _ x ↦ (hmeas_cont k x).aestronglyMeasurable
  choose M hM using fun k : ℕ ↦
    (hasCompactSupport_iteratedDeriv hηc (k + 2)).isCompact.exists_bound_of_continuousOn
      ((contDiff_iteratedDeriv_infty hηs (k + 2)).continuous.norm.continuousOn)
  have hub : ∀ k ≤ N, ∀ᵐ s ∂volume.restrict (Ι (0 : ℝ) 1), ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (u s) x‖ ≤ max (M k) 0 := by
    intro k _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun s hs x ↦ ?_
    have hfun : u s = (iteratedDeriv 2 η) ∘ (s • ContinuousLinearMap.id ℝ ℝ) := by
      ext r; simp [u]
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hd2 x (by simp)]
    have hs_mem : s ∈ Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hs
    have hnorm_s : ‖s • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hs_mem.1], hs_mem.2⟩
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ k (iteratedDeriv 2 η) (s * x)‖ *
          ∏ _ : Fin k, ‖s • ContinuousLinearMap.id ℝ ℝ‖
        ≤ ‖iteratedFDeriv ℝ k (iteratedDeriv 2 η) (s * x)‖ * 1 := by
          gcongr
          exact prod_le_one_of_nonneg _ (fun _ ↦ norm_nonneg _) (fun _ ↦ hnorm_s)
      _ = |iteratedDeriv (k + 2) η (s * x)| := by
          rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            iteratedDeriv_add_iteratedDeriv_eq, Real.norm_eq_abs]
      _ ≤ max (M k) 0 := by
          by_cases hmem : s * x ∈ tsupport (iteratedDeriv (k + 2) η)
          · have hMk : |iteratedDeriv (k + 2) η (s * x)| ≤ M k := by
              simpa [Real.norm_eq_abs] using hM k (s * x) hmem
            exact hMk.trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero]
            exact le_max_right _ _
  refine ⟨TauCeti.contDiff_intervalIntegral hu hmeas (fun _ _ ↦ intervalIntegrable_const) hub,
    fun r ↦ ?_⟩
  have hfd := TauCeti.iteratedFDeriv_intervalIntegral hu hmeas (fun _ _ ↦ intervalIntegrable_const)
    hub (k := N) le_rfl
  have hfun_ev : evenDivDeriv η = fun x ↦ ∫ s in (0 : ℝ)..1, u s x := rfl
  rw [hfun_ev, iteratedDeriv_eq_iteratedFDeriv, hfd]
  have hint_pos : IntegrableOn (fun s : ℝ ↦ iteratedFDeriv ℝ N (u s) r) (Ioc 0 1) volume :=
    ((hmeas_cont N r).intervalIntegrable 0 1).1
  have hpt : (∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ N (u s) r) (fun _ ↦ 1) =
      ∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ N (u s) r (fun _ ↦ 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact ContinuousMultilinearMap.integral_apply hint_pos (fun _ : Fin N ↦ (1 : ℝ))
  change (∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ N (u s) r) (fun _ ↦ 1) = _
  rw [hpt]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv]
  have hcomp := iteratedDeriv_comp_const_mul (n := N) (f := iteratedDeriv 2 η)
    (hd2.of_le (by simp)) s
  have hsr : (fun y : ℝ ↦ iteratedDeriv 2 η (s * y)) = u s := rfl
  rw [← hsr, congrFun hcomp r, iteratedDeriv_add_iteratedDeriv_eq]

private lemma contDiff_evenDivDeriv {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) : ContDiff ℝ ∞ (evenDivDeriv η) :=
  contDiff_infty.mpr fun N ↦ (contDiff_and_iteratedDeriv_evenDivDeriv hηs hηc N).1

private lemma abs_iteratedDeriv_evenDivDeriv_le {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {m : ℕ} {B : ℝ}
    (hB : ∀ y : ℝ, |iteratedDeriv (m + 2) η y| ≤ B) (r : ℝ) :
    |iteratedDeriv m (evenDivDeriv η) r| ≤ B := by
  rw [(contDiff_and_iteratedDeriv_evenDivDeriv hηs hηc m).2 r]
  calc ‖∫ t in (0 : ℝ)..1, t ^ m * iteratedDeriv (m + 2) η (t * r)‖
      ≤ B * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1.le]
          calc t ^ m * |iteratedDeriv (m + 2) η (t * r)|
              ≤ 1 * B :=
                mul_le_mul (pow_le_one₀ ht.1.le ht.2) (hB (t * r)) (abs_nonneg _) zero_le_one
            _ = B := one_mul B
    _ = B := by norm_num

private lemma iteratedDeriv_comp_sq_eq_evenDivDeriv_iter {η g : ℝ → ℝ}
    (hηs : ContDiff ℝ ∞ η) (hηe : ∀ r, η (-r) = η r) (hηc : HasCompactSupport η)
    (hgs : ContDiff ℝ ∞ g) (hg : ∀ r : ℝ, η r = g (r ^ 2)) (k : ℕ) (r : ℝ) :
    iteratedDeriv k g (r ^ 2) = (2⁻¹ : ℝ) ^ k * (evenDivDeriv^[k] η) r := by
  have hprop : ∀ k : ℕ, ContDiff ℝ ∞ (evenDivDeriv^[k] η) ∧
      (∀ x, (evenDivDeriv^[k] η) (-x) = (evenDivDeriv^[k] η) x) ∧
      HasCompactSupport (evenDivDeriv^[k] η) ∧
      (∀ x, iteratedDeriv k g (x ^ 2) = (2⁻¹ : ℝ) ^ k * (evenDivDeriv^[k] η) x) := by
    intro k
    induction k with
    | zero => exact ⟨hηs, hηe, hηc, fun x ↦ by simp [hg x]⟩
    | succ k ih =>
      rcases ih with ⟨hks, hke, hkc, hkeq⟩
      rw [Function.iterate_succ_apply']
      refine ⟨contDiff_evenDivDeriv hks hkc, evenDivDeriv_neg hke,
        hasCompactSupport_evenDivDeriv hks hke hkc, fun x ↦ ?_⟩
      have hstep : ∀ y : ℝ, y ≠ 0 → iteratedDeriv (k + 1) g (y ^ 2) =
          (2⁻¹ : ℝ) ^ (k + 1) * evenDivDeriv (evenDivDeriv^[k] η) y := fun y hy ↦ by
        have hLHS : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k g (t ^ 2))
            (iteratedDeriv (k + 1) g (y ^ 2) * (2 * y)) y := by
          have hd_k : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (y ^ 2)) (y ^ 2) := by
            rw [iteratedDeriv_succ]
            exact ((contDiff_iteratedDeriv_infty hgs k).differentiable (by simp)
              (y ^ 2)).hasDerivAt
          have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
            have h := hasDerivAt_pow 2 y
            convert h using 1; ring
          exact HasDerivAt.comp (h₂ := iteratedDeriv k g) (h := fun t : ℝ ↦ t ^ 2) y hd_k hsq
        have hRHS : HasDerivAt (fun t : ℝ ↦ (2⁻¹ : ℝ) ^ k * (evenDivDeriv^[k] η) t)
            ((2⁻¹ : ℝ) ^ k * deriv (evenDivDeriv^[k] η) y) y :=
          ((hks.differentiable (by simp) y).hasDerivAt).const_mul _
        have hLHS' : HasDerivAt (fun t : ℝ ↦ (2⁻¹ : ℝ) ^ k * (evenDivDeriv^[k] η) t)
            (iteratedDeriv (k + 1) g (y ^ 2) * (2 * y)) y :=
          hLHS.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hkeq t).symm)
        have hderiv_eq := hLHS'.unique hRHS
        rw [← mul_evenDivDeriv_eq_deriv hks hke y] at hderiv_eq
        have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
        have hmul := congrArg (· * (2 * y)⁻¹) hderiv_eq
        have h1 : iteratedDeriv (k + 1) g (y ^ 2) * (2 * y) * (2 * y)⁻¹ =
            iteratedDeriv (k + 1) g (y ^ 2) := by field_simp [h2y]
        have h2 : (2⁻¹ : ℝ) ^ k * (y * evenDivDeriv (evenDivDeriv^[k] η) y) * (2 * y)⁻¹ =
            (2⁻¹ : ℝ) ^ (k + 1) * evenDivDeriv (evenDivDeriv^[k] η) y := by
          rw [pow_succ']
          field_simp [hy]
        exact h1.symm.trans (hmul.trans h2)
      have hLHS_cont : Continuous (fun y : ℝ ↦ iteratedDeriv (k + 1) g (y ^ 2)) :=
        (contDiff_iteratedDeriv_infty hgs (k + 1)).continuous.comp (continuous_pow 2)
      have hRHS_cont : Continuous (fun y : ℝ ↦
          (2⁻¹ : ℝ) ^ (k + 1) * evenDivDeriv (evenDivDeriv^[k] η) y) :=
        continuous_const.mul (contDiff_evenDivDeriv hks hkc).continuous
      have heq_all : (fun y : ℝ ↦ iteratedDeriv (k + 1) g (y ^ 2)) =
          fun y : ℝ ↦ (2⁻¹ : ℝ) ^ (k + 1) * evenDivDeriv (evenDivDeriv^[k] η) y :=
        Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hLHS_cont hRHS_cont hstep
      exact congrFun heq_all x
  exact (hprop k).2.2.2 r

private lemma abs_iteratedDeriv_evenDivDeriv_iter_le {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η)
    (hηe : ∀ r, η (-r) = η r) (hηc : HasCompactSupport η) :
    ∀ (k m : ℕ) {B : ℝ}, 0 ≤ B → (∀ y : ℝ, |iteratedDeriv (m + 2 * k) η y| ≤ B) →
      ∀ r : ℝ, |iteratedDeriv m (evenDivDeriv^[k] η) r| ≤ B := by
  intro k
  induction k with
  | zero => intro m B _ hB r; simpa using hB r
  | succ k ih =>
    intro m B hB0 hB r
    have hprop : ∀ j : ℕ, ContDiff ℝ ∞ (evenDivDeriv^[j] η) ∧
        (∀ x, (evenDivDeriv^[j] η) (-x) = (evenDivDeriv^[j] η) x) ∧
        HasCompactSupport (evenDivDeriv^[j] η) := fun j ↦ by
      induction j with
      | zero => exact ⟨hηs, hηe, hηc⟩
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        exact ⟨contDiff_evenDivDeriv ihj.1 ihj.2.2, evenDivDeriv_neg ihj.2.1,
          hasCompactSupport_evenDivDeriv ihj.1 ihj.2.1 ihj.2.2⟩
    rcases hprop k with ⟨hks, _, hkc⟩
    rw [Function.iterate_succ_apply']
    refine abs_iteratedDeriv_evenDivDeriv_le hks hkc (fun y ↦ ?_) r
    exact ih (m + 2) hB0 (fun z ↦ by
      rw [show m + 2 + 2 * k = m + 2 * (k + 1) by ring]
      exact hB z) y

/-! ### Part 1: Radial test functions and radial distributions -/

namespace TestFunction

section IsRadial

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A test function `φ : 𝓓((⊤ : Opens E), F)` is radial (orthogonally invariant) if
`φ (U x) = φ x` for every linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E` and every `x : E`. -/
def IsRadial (φ : 𝓓((⊤ : Opens E), F)) : Prop :=
  ∀ (U : E ≃ₗᵢ[ℝ] E) (x : E), φ (U x) = φ x

/-- Definitional characterization of `TestFunction.IsRadial`. -/
theorem isRadial_iff (φ : 𝓓((⊤ : Opens E), F)) :
    IsRadial φ ↔ ∀ (U : E ≃ₗᵢ[ℝ] E) (x : E), φ (U x) = φ x := Iff.rfl

/-- Bridge between `TestFunction.IsRadial` and `Function.IsRadial`. -/
theorem isRadial_iff_function_isRadial (φ : 𝓓((⊤ : Opens E), F)) :
    IsRadial φ ↔ Function.IsRadial (φ : E → F) := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv, isRadial_iff]
  exact ⟨fun h U ↦ funext (h U), fun h U x ↦ congrFun (h U) x⟩

/-- A test function `φ` on an inner product space is radial if and only if `φ x` depends only on
`‖x‖`. -/
theorem isRadial_iff_eq_of_norm_eq (φ : 𝓓((⊤ : Opens E), F)) :
    IsRadial φ ↔ ∀ x y : E, ‖x‖ = ‖y‖ → φ x = φ y := by
  rw [isRadial_iff_function_isRadial, Function.isRadial_def]

/-- **Smooth even factorization of radial test functions.** On a nontrivial finite-dimensional
inner product space `E`, a real-valued test function `φ` is radial if and only if `φ x = ψ ‖x‖`
for an even test function `ψ : 𝓓((⊤ : Opens ℝ), ℝ)`. -/
theorem isRadial_iff_exists_even_testFunction [FiniteDimensional ℝ E] [Nontrivial E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    IsRadial φ ↔
      ∃ ψ : 𝓓((⊤ : Opens ℝ), ℝ), (∀ r : ℝ, ψ (-r) = ψ r) ∧ ∀ x : E, φ x = ψ ‖x‖ := by
  constructor
  · intro hφ
    have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    let b := stdOrthonormalBasis ℝ E
    let F_euc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun y ↦ φ (b.repr.symm y)
    have hF_smooth : ContDiff ℝ ∞ F_euc := φ.contDiff.comp b.repr.symm.contDiff
    have hF_inv : ∀ (T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))), F_euc (T y) = F_euc y := by
      intro T y
      refine (isRadial_iff_eq_of_norm_eq φ).mp hφ (b.repr.symm (T y)) (b.repr.symm y) ?_
      rw [b.repr.symm.norm_map, b.repr.symm.norm_map, T.norm_map]
    obtain ⟨g, hg_smooth, hg_eq⟩ :=
      ContDiff.exists_contDiff_comp_norm_sq_of_orthogonal_invariant hd hF_smooth hF_inv
    obtain ⟨e₀, he₀⟩ := exists_unit_vector E
    have hψ_eq : ∀ r : ℝ, g (r ^ 2) = φ (r • e₀) := fun r ↦ by
      have hnorm : ‖r • e₀‖ ^ 2 = r ^ 2 := by
        rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
      have hFe : F_euc (b.repr (r • e₀)) = φ (r • e₀) := by simp [F_euc]
      rw [← hnorm, ← b.repr.norm_map (r • e₀), ← hFe]
      exact (hg_eq (b.repr (r • e₀))).symm
    have hψ_supp : HasCompactSupport (fun r : ℝ ↦ g (r ^ 2)) := by
      obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun r hr ↦ ?_
      rw [hψ_eq r]
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hr ?_
      have hmem' := mem_closedBall_zero_iff.mp (hR hmem)
      rw [norm_smul, he₀, mul_one] at hmem'
      exact mem_closedBall_zero_iff.mpr hmem'
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨fun r : ℝ ↦ g (r ^ 2), hg_smooth.comp (contDiff_id.pow 2), hψ_supp,
        fun _ _ ↦ trivial⟩
    refine ⟨ψ, fun r ↦ by change g ((-r) ^ 2) = g (r ^ 2); rw [neg_sq], fun x ↦ ?_⟩
    change φ x = g (‖x‖ ^ 2)
    have hFe : F_euc (b.repr x) = φ x := by simp [F_euc]
    simpa [hFe, b.repr.norm_map] using hg_eq (b.repr x)
  · rintro ⟨ψ, _, hψ⟩ U x
    rw [hψ (U x), hψ x, U.norm_map]

end IsRadial

end TestFunction

namespace Distribution

section IsRadial

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- A distribution `T : 𝓓'((⊤ : Opens E), F)` is radial (orthogonally invariant) if
`compCLMOfContinuousLinearEquiv U.toContinuousLinearEquiv (mapsTo_univ _ _) T = T` for every
linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E`. -/
def IsRadial (T : 𝓓'((⊤ : Opens E), F)) : Prop :=
  ∀ U : E ≃ₗᵢ[ℝ] E,
    compCLMOfContinuousLinearEquiv U.toContinuousLinearEquiv (mapsTo_univ _ _) T = T

/-- Definitional characterization of `Distribution.IsRadial`. -/
theorem isRadial_iff (T : 𝓓'((⊤ : Opens E), F)) :
    IsRadial T ↔ ∀ U : E ≃ₗᵢ[ℝ] E,
      compCLMOfContinuousLinearEquiv U.toContinuousLinearEquiv (mapsTo_univ _ _) T = T :=
  Iff.rfl

/-- Pointwise test-function pairing characterization of radial distributions on a finite-dimensional
inner product space: `T.IsRadial` if and only if
`T (U.toContinuousLinearEquiv.transportTestFunction _ φ) = T φ` for all `U` and `φ`. -/
theorem isRadial_iff_apply [FiniteDimensional ℝ E] (T : 𝓓'((⊤ : Opens E), F)) :
    IsRadial T ↔ ∀ (U : E ≃ₗᵢ[ℝ] E) (φ : 𝓓((⊤ : Opens E), ℝ)),
      T (U.toContinuousLinearEquiv.transportTestFunction ℝ (mapsTo_univ _ _) φ) = T φ := by
  refine ⟨fun hT U φ ↦ ?_, fun hT U ↦ ?_⟩
  · have h := congrArg (fun S : 𝓓'((⊤ : Opens E), F) ↦ S φ) (hT U)
    rw [compCLMOfContinuousLinearEquiv_apply, abs_det_linearIsometryEquiv U, inv_one, one_smul] at h
    exact h
  · ext φ
    rw [compCLMOfContinuousLinearEquiv_apply, abs_det_linearIsometryEquiv U, inv_one, one_smul]
    exact hT U φ

end IsRadial

end Distribution

/-! ### Part 2: Radial mean and radialization of test functions -/

namespace TestFunction

section RadialMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Spherical average `φ^o(r) = (volume.toSphere.real univ)⁻¹ * ∫ w ∈ S^{d-1}, φ(r • w)` of a
real-valued test function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
def radialMeanFun (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) : ℝ :=
  ((volume : Measure E).toSphere.real univ)⁻¹ *
    ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere

/-- Definitional unfolding of `TestFunction.radialMeanFun`. -/
theorem radialMeanFun_def (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) :
    radialMeanFun φ r = ((volume : Measure E).toSphere.real univ)⁻¹ *
      ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere := by
  unfold radialMeanFun; rfl

/-- `TestFunction.radialMeanFun φ` is an even function on `ℝ`. -/
theorem radialMeanFun_neg (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) :
    radialMeanFun φ (-r) = radialMeanFun φ r := by
  simp only [radialMeanFun_def]
  congr 1
  have hneg : ∀ w : E, φ ((-r) • w) = φ (r • (LinearIsometryEquiv.neg ℝ w)) := fun w ↦ by
    simp [neg_smul, smul_neg]
  simp_rw [hneg]
  exact integral_toSphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
    (φ.contDiff.continuous.comp (continuous_const.smul continuous_id))

/-- `TestFunction.radialMeanFun` is invariant under orthogonal transport of the test function. -/
theorem radialMeanFun_transport_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) :
    radialMeanFun (U.toContinuousLinearEquiv.transportTestFunction ℝ (mapsTo_univ _ _) φ) r =
      radialMeanFun φ r := by
  let φU : 𝓓((⊤ : Opens E), ℝ) :=
    U.toContinuousLinearEquiv.transportTestFunction ℝ (mapsTo_univ _ _) φ
  change radialMeanFun φU r = radialMeanFun φ r
  simp only [radialMeanFun_def]
  congr 1
  have htr : ∀ w : E, φU (r • w) = φ (r • U.symm w) := fun w ↦ by
    rw [ContinuousLinearEquiv.transportTestFunction_apply]
    simp
  simp_rw [htr]
  exact integral_toSphere_comp_linearIsometryEquiv U.symm
    (φ.contDiff.continuous.comp (continuous_const.smul continuous_id))

private lemma radialMeanFun_eq_zero_of_notMem_closedBall {φ : 𝓓((⊤ : Opens E), ℝ)} {R : ℝ}
    (hsupp : tsupport (φ : E → ℝ) ⊆ closedBall 0 R) {r : ℝ}
    (hr : r ∉ closedBall (0 : ℝ) R) :
    radialMeanFun φ r = 0 := by
  have hint0 : ∀ w : sphere (0 : E) 1, φ (r • (w : E)) = 0 := fun w ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hr ?_
    have hmem' := mem_closedBall_zero_iff.mp (hsupp hmem)
    rw [norm_smul, norm_eq_of_mem_sphere w, mul_one, Real.norm_eq_abs] at hmem'
    simpa [mem_closedBall_zero_iff] using hmem'
  simp [radialMeanFun_def, hint0]

/-- `TestFunction.radialMeanFun φ` has compact support on `ℝ`. -/
theorem hasCompactSupport_radialMeanFun (φ : 𝓓((⊤ : Opens E), ℝ)) :
    HasCompactSupport (radialMeanFun φ) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  exact HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun r hr ↦
    radialMeanFun_eq_zero_of_notMem_closedBall hR hr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integrable_sphere_comp_smul (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ)
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun w : sphere (0 : E) 1 ↦ φ (r • (w : E))) volume.toSphere :=
  (φ.contDiff.continuous.comp
    (continuous_const.smul continuous_subtypeVal)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [Nontrivial E]

private lemma radialMeanFun_contDiff_and_bound (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ContDiff ℝ ∞ (radialMeanFun φ) ∧
      ∀ (k : ℕ) {B : ℝ}, 0 ≤ B → (∀ x : E, ‖iteratedFDeriv ℝ k (φ : E → ℝ) x‖ ≤ B) →
        ∀ r : ℝ, ‖iteratedFDeriv ℝ k (radialMeanFun φ) r‖ ≤ B := by
  let f : sphere (0 : E) 1 → ℝ → ℝ := fun w r ↦ φ (r • (w : E))
  have hf : ∀ w, ContDiffOn ℝ ∞ (f w) univ := fun w ↦
    (φ.contDiff.comp (contDiff_id.smul contDiff_const)).contDiffOn
  let L : E → (ℝ →L[ℝ] E) := fun w ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) w
  have hL_cont : Continuous L :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)).continuous
  have hfd_eq : ∀ (j : ℕ) (w : sphere (0 : E) 1) (s : ℝ),
      iteratedFDeriv ℝ j (f w) s =
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin j ↦ ℝ) (fun _ : Fin j ↦ E) ℝ (fun _ ↦ L (w : E))
          (iteratedFDeriv ℝ j (φ : E → ℝ) (s • (w : E))) := by
    intro j w s
    have hfun : f w = (φ : E → ℝ) ∘ L (w : E) := by ext x; simp [f, L]
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ φ.contDiff s (by simp)]
    rfl
  have hjets : ∀ j : ℕ, ContinuousOn (fun p : sphere (0 : E) 1 × ℝ ↦
      iteratedFDeriv ℝ j (f p.1) p.2) (univ ×ˢ univ) := by
    intro j
    have hcont : Continuous (fun p : sphere (0 : E) 1 × ℝ ↦ iteratedFDeriv ℝ j (f p.1) p.2) := by
      simp_rw [hfd_eq]
      have h1 : Continuous (fun p : sphere (0 : E) 1 × ℝ ↦
          ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
            (fun _ : Fin j ↦ ℝ) (fun _ : Fin j ↦ E) ℝ (fun _ ↦ L (p.1 : E))) :=
        (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin j ↦ ℝ) (fun _ : Fin j ↦ E) ℝ).continuous_of_bound 1 (fun g ↦ by
            rw [one_mul]
            exact ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
              (E := fun _ : Fin j ↦ ℝ) (E₁ := fun _ : Fin j ↦ E) (G := ℝ) g) |>.comp
          (continuous_pi fun _ ↦ hL_cont.comp (continuous_subtypeVal.comp continuous_fst))
      have h2 : Continuous (fun p : sphere (0 : E) 1 × ℝ ↦
          iteratedFDeriv ℝ j (φ : E → ℝ) (p.2 • (p.1 : E))) :=
        (φ.contDiff.continuous_iteratedFDeriv (by simp)).comp
          (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst))
      exact h1.clm_apply h2
    exact hcont.continuousOn
  have hcon := TauCeti.contDiffOn_integral_of_continuous_jets (μ := volume.toSphere)
    isOpen_univ hf hjets
  have hsmooth : ContDiff ℝ ∞ (radialMeanFun φ) := by
    rw [← contDiffOn_univ]
    exact hcon.const_smul (((volume : Measure E).toSphere.real univ)⁻¹)
  refine ⟨hsmooth, fun k B hB0 hB r ↦ ?_⟩
  have hderiv := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := volume.toSphere)
    isOpen_univ hf hjets k (mem_univ r)
  have hfun_eq : radialMeanFun φ =
      ((volume : Measure E).toSphere.real univ)⁻¹ •
        fun s : ℝ ↦ ∫ w : sphere (0 : E) 1, f w s ∂volume.toSphere := rfl
  rw [hfun_eq, iteratedFDeriv_const_smul_apply ((hcon.contDiffAt univ_mem).of_le (by simp)),
    hderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have hL_norm : ∀ w : sphere (0 : E) 1, ‖L (w : E)‖ ≤ 1 := fun w ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
    simp [L, norm_smul, norm_eq_of_mem_sphere w]
  have hintegrand : ∀ w : sphere (0 : E) 1, ‖iteratedFDeriv ℝ k (f w) r‖ ≤ B := fun w ↦ by
    have hfun : f w = (φ : E → ℝ) ∘ L (w : E) := by ext x; simp [f, L]
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ φ.contDiff r (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ k (φ : E → ℝ) (r • (w : E))‖ * ∏ _ : Fin k, ‖L (w : E)‖
        ≤ B * 1 := mul_le_mul (hB _)
          (prod_le_one_of_nonneg _ (fun _ ↦ norm_nonneg _) (fun _ ↦ hL_norm w))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB0
      _ = B := mul_one B
  have hnorm_int : ‖∫ w : sphere (0 : E) 1, iteratedFDeriv ℝ k (f w) r ∂volume.toSphere‖ ≤
      ((volume : Measure E).toSphere.real univ) * B :=
    (norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ hintegrand)).trans_eq
      (by simp [Measure.real, smul_eq_mul])
  calc ((volume : Measure E).toSphere.real univ)⁻¹ *
        ‖∫ w : sphere (0 : E) 1, iteratedFDeriv ℝ k (f w) r ∂volume.toSphere‖
      ≤ ((volume : Measure E).toSphere.real univ)⁻¹ *
          (((volume : Measure E).toSphere.real univ) * B) := by gcongr
    _ = B := inv_mul_cancel_left₀ toSphere_real_univ_pos.ne' B

/-- `TestFunction.radialMeanFun φ` is globally `C^∞` on `ℝ`. -/
theorem contDiff_radialMeanFun (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ContDiff ℝ ∞ (radialMeanFun φ) :=
  (radialMeanFun_contDiff_and_bound φ).1

private def radialMeanSupportedIn (K : Compacts E) {R : ℝ}
    (hKR : (K : Set E) ⊆ closedBall 0 R) :
    𝓓_{K}(E, ℝ) →L[ℝ] 𝓓_{⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R⟩}(ℝ, ℝ) :=
  let K' : Compacts ℝ := ⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R⟩
  let toTest (f : 𝓓_{K}(E, ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
    ofSupportedIn (K := K) (subset_univ _) f
  let L : 𝓓_{K}(E, ℝ) →ₗ[ℝ] 𝓓_{K'}(ℝ, ℝ) :=
    { toFun := fun f ↦
        ⟨fun r ↦ radialMeanFun (toTest f) r, contDiff_radialMeanFun (toTest f),
          fun r hr ↦ radialMeanFun_eq_zero_of_notMem_closedBall
            (closure_minimal (subset_trans f.support_subset hKR) isClosed_closedBall) hr⟩
      map_add' := fun f g ↦ by
        ext r
        change radialMeanFun (toTest (f + g)) r =
          radialMeanFun (toTest f) r + radialMeanFun (toTest g) r
        simp only [radialMeanFun_def]
        have hadd_pt : (fun w : sphere (0 : E) 1 ↦ (toTest (f + g)) (r • (w : E))) =
            fun w : sphere (0 : E) 1 ↦ (toTest f) (r • (w : E)) + (toTest g) (r • (w : E)) :=
          funext fun _ ↦ rfl
        rw [hadd_pt, integral_add (integrable_sphere_comp_smul (toTest f) r)
          (integrable_sphere_comp_smul (toTest g) r), mul_add]
      map_smul' := fun c f ↦ by
        ext r
        change radialMeanFun (toTest (c • f)) r = c * radialMeanFun (toTest f) r
        simp only [radialMeanFun_def]
        have hsmul_pt : (fun w : sphere (0 : E) 1 ↦ (toTest (c • f)) (r • (w : E))) =
            fun w : sphere (0 : E) 1 ↦ c * (toTest f) (r • (w : E)) := funext fun _ ↦ rfl
        rw [hsmul_pt, integral_const_mul, mul_left_comm] }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) L (.of_real fun i ↦ ⟨{i}, 1, fun f ↦ ?_⟩)
      rw [Finset.sup_singleton, one_mul]
      refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (apply_nonneg _ _) i (L f)).2
        fun r _ ↦ ?_
      exact (radialMeanFun_contDiff_and_bound (toTest f)).2 i (apply_nonneg _ _)
        (fun _ ↦ ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ) r }

/-- Spherical averaging `φ ↦ φ^o` as a continuous linear map `𝓓((⊤ : Opens E), ℝ) →L[ℝ]
𝓓((⊤ : Opens ℝ), ℝ)`. -/
def radialMean : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
  TestFunction.mkCLM ℝ
    (fun φ ↦ ⟨radialMeanFun φ, contDiff_radialMeanFun φ, hasCompactSupport_radialMeanFun φ,
      fun _ _ ↦ trivial⟩)
    (fun φ ψ ↦ by
      ext r
      change radialMeanFun (φ + ψ) r = radialMeanFun φ r + radialMeanFun ψ r
      simp only [radialMeanFun_def]
      rw [show (fun w : sphere (0 : E) 1 ↦ (φ + ψ) (r • (w : E))) =
        fun w : sphere (0 : E) 1 ↦ φ (r • (w : E)) + ψ (r • (w : E)) from rfl,
        integral_add (integrable_sphere_comp_smul φ r) (integrable_sphere_comp_smul ψ r), mul_add])
    (fun c φ ↦ by
      ext r
      change radialMeanFun (c • φ) r = c * radialMeanFun φ r
      simp only [radialMeanFun_def]
      rw [show (fun w : sphere (0 : E) 1 ↦ (c • φ) (r • (w : E))) =
        fun w : sphere (0 : E) 1 ↦ c * φ (r • (w : E)) from rfl,
        integral_const_mul, mul_left_comm])
    (fun K _ ↦ by
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
      let K' : Compacts ℝ := ⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R⟩
      have hcomp : Continuous (ofSupportedIn (K := K') (Ω := (⊤ : Opens ℝ)) (subset_univ _) ∘
          radialMeanSupportedIn K hR) :=
        (continuous_ofSupportedIn _).comp (radialMeanSupportedIn K hR).continuous
      exact hcomp.congr fun f ↦ by ext r; rfl)

/-- Definitional unfolding of `TestFunction.radialMean` at `φ` and `r`. -/
theorem radialMean_def (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) :
    radialMean φ r = ((volume : Measure E).toSphere.real univ)⁻¹ *
      ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere := by
  unfold radialMean; rfl

/-- Pointwise evaluation of `TestFunction.radialMean`. -/
@[simp, grind =]
theorem radialMean_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) :
    radialMean φ r = radialMeanFun φ r := by
  unfold radialMean; rfl

/-- `TestFunction.radialMean φ` is an even test function on `ℝ`. -/
theorem radialMean_neg (φ : 𝓓((⊤ : Opens E), ℝ)) (r : ℝ) :
    radialMean φ (-r) = radialMean φ r :=
  radialMeanFun_neg φ r

/-- `TestFunction.radialMean` is invariant under orthogonal transport of `φ`. -/
theorem radialMean_transport_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    radialMean (U.toContinuousLinearEquiv.transportTestFunction ℝ (mapsTo_univ _ _) φ) =
      radialMean φ := by
  ext r
  exact radialMeanFun_transport_linearIsometryEquiv U φ r

end RadialMean

section Radialize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma radialize_smooth_and_bound (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ContDiff ℝ ∞ (fun x : E ↦ radialMean φ ‖x‖) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ r : ℝ, radialMean φ r = g (r ^ 2)) ∧
        ∀ x : E, radialMean φ ‖x‖ = g (‖x‖ ^ 2) := by
  obtain ⟨g, hg_smooth, hg_eq⟩ :=
    ContDiff.exists_contDiff_comp_sq_of_even (radialMean φ).contDiff (radialMean_neg φ)
  refine ⟨?_, g, hg_smooth, hg_eq, fun x ↦ hg_eq ‖x‖⟩
  have heq : (fun x : E ↦ radialMean φ ‖x‖) = fun x : E ↦ g (‖x‖ ^ 2) :=
    funext fun x ↦ hg_eq ‖x‖
  rw [heq]
  exact hg_smooth.comp (contDiff_norm_sq ℝ)

private lemma radialize_tsupport_subset_closedBall {φ : 𝓓((⊤ : Opens E), ℝ)} {R : ℝ}
    (hsupp : tsupport (φ : E → ℝ) ⊆ closedBall 0 R) :
    tsupport (fun x : E ↦ radialMean φ ‖x‖) ⊆ closedBall 0 R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnx
  refine hx ?_
  change radialMeanFun φ ‖x‖ = 0
  refine radialMeanFun_eq_zero_of_notMem_closedBall hsupp ?_
  simpa [mem_closedBall_zero_iff] using hnx

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma norm_iteratedFDeriv_norm_sq_bound (R : ℝ) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ l, 1 ≤ l → l ≤ m → ∀ x ∈ closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ l (fun y : E ↦ ‖y‖ ^ 2) x‖ ≤ D ^ l := by
  choose M hM using fun l : ℕ ↦
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      (((contDiff_norm_sq (E := E) ℝ (n := ∞)).continuous_iteratedFDeriv (m := l)
        (by simp)).norm.continuousOn)
  refine ⟨1 + ∑ l ∈ Finset.range (m + 1), max (M l) 0,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _), fun l hl1 hlm x hx ↦ ?_⟩
  have hD1 : 1 ≤ 1 + ∑ j ∈ Finset.range (m + 1), max (M j) 0 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hle : ‖iteratedFDeriv ℝ l (fun y : E ↦ ‖y‖ ^ 2) x‖ ≤
      1 + ∑ j ∈ Finset.range (m + 1), max (M j) 0 := by
    calc ‖iteratedFDeriv ℝ l (fun y : E ↦ ‖y‖ ^ 2) x‖
        ≤ max (M l) 0 := le_trans (by simpa using hM l x hx) (le_max_left _ _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), max (M j) 0 :=
          Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hlm))
      _ ≤ 1 + ∑ j ∈ Finset.range (m + 1), max (M j) 0 := le_add_of_nonneg_left zero_le_one
  exact hle.trans (le_self_pow₀ hD1 (by omega))

private def radializeSupportedIn (K : Compacts E) {R : ℝ}
    (hKR : (K : Set E) ⊆ closedBall 0 R) :
    𝓓_{K}(E, ℝ) →L[ℝ] 𝓓_{⟨closedBall (0 : E) R, isCompact_closedBall 0 R⟩}(E, ℝ) :=
  let K' : Compacts E := ⟨closedBall (0 : E) R, isCompact_closedBall 0 R⟩
  let toTest (f : 𝓓_{K}(E, ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
    ofSupportedIn (K := K) (subset_univ _) f
  let L : 𝓓_{K}(E, ℝ) →ₗ[ℝ] 𝓓_{K'}(E, ℝ) :=
    { toFun := fun f ↦
        ⟨fun x ↦ radialMean (toTest f) ‖x‖, (radialize_smooth_and_bound (toTest f)).1,
          fun x hx ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx
            (radialize_tsupport_subset_closedBall
              (closure_minimal (subset_trans f.support_subset hKR) isClosed_closedBall)
              hmem)).eq_of_nhds⟩
      map_add' := fun f g ↦ by
        ext x
        change radialMean (toTest (f + g)) ‖x‖ =
          radialMean (toTest f) ‖x‖ + radialMean (toTest g) ‖x‖
        have heq : toTest (f + g) = toTest f + toTest g := rfl
        rw [heq, map_add]
        rfl
      map_smul' := fun c f ↦ by
        ext x
        change radialMean (toTest (c • f)) ‖x‖ = c * radialMean (toTest f) ‖x‖
        have heq : toTest (c • f) = c • toTest f := rfl
        rw [heq, map_smul]
        rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) L (.of_real fun m ↦ ?_)
      obtain ⟨D, _, hD⟩ := norm_iteratedFDeriv_norm_sq_bound (E := E) R m
      refine ⟨Finset.range (2 * m + 1), (m.factorial : ℝ) * D ^ m, fun f ↦ ?_⟩
      refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
        (mul_nonneg (by positivity) (apply_nonneg _ _)) m (L f)).2 fun x hx ↦ ?_
      obtain ⟨_, g, hg_smooth, hg_eq, hg_norm⟩ := radialize_smooth_and_bound (toTest f)
      have heq_fun : (L f : E → ℝ) = fun y : E ↦ g (‖y‖ ^ 2) := funext hg_norm
      rw [heq_fun]
      set B : ℝ := (Finset.range (2 * m + 1)).sup (fun j ↦ N[ℝ]_{K, j}) f
      have hB0 : 0 ≤ B := apply_nonneg _ _
      have hC : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (‖x‖ ^ 2)‖ ≤ B := fun i hi ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
          iteratedDeriv_comp_sq_eq_evenDivDeriv_iter (radialMean (toTest f)).contDiff
            (radialMean_neg (toTest f)) (radialMean (toTest f)).hasCompactSupport hg_smooth
            hg_eq i ‖x‖,
          abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
        have hpow : (2⁻¹ : ℝ) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have hdiv_le : |(evenDivDeriv^[i] (radialMean (toTest f))) ‖x‖| ≤ B := by
          have h0 := abs_iteratedDeriv_evenDivDeriv_iter_le (radialMean (toTest f)).contDiff
            (radialMean_neg (toTest f)) (radialMean (toTest f)).hasCompactSupport i 0 hB0
            (fun y ↦ by
              rw [zero_add, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              refine (radialMeanFun_contDiff_and_bound (toTest f)).2 (2 * i) hB0
                (fun _ ↦ ?_) y
              exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
                (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (by omega)))) ‖x‖
          simpa using h0
        calc (2⁻¹ : ℝ) ^ i * |(evenDivDeriv^[i] (radialMean (toTest f))) ‖x‖|
            ≤ 1 * B := mul_le_mul hpow hdiv_le (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      refine (norm_iteratedFDeriv_comp_le hg_smooth (contDiff_norm_sq ℝ) (by simp) x hC
        (fun i hi1 him ↦ hD i hi1 him x hx)).trans_eq ?_
      ring }

/-- Radialization `φ ↦ φ̃ = (x ↦ radialMean φ ‖x‖)` as a continuous linear map
`𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ)`. -/
def radializeCLM : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
  TestFunction.mkCLM ℝ
    (fun φ ↦ ⟨fun x ↦ radialMean φ ‖x‖, (radialize_smooth_and_bound φ).1,
      by
        obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
        exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
          ((subset_tsupport _).trans (radialize_tsupport_subset_closedBall hR)),
      fun _ _ ↦ trivial⟩)
    (fun φ ψ ↦ by ext x; simp [map_add])
    (fun c φ ↦ by ext x; simp [map_smul])
    (fun K _ ↦ by
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
      let K' : Compacts E := ⟨closedBall (0 : E) R, isCompact_closedBall 0 R⟩
      have hcomp : Continuous (ofSupportedIn (K := K') (Ω := (⊤ : Opens E)) (subset_univ _) ∘
          radializeSupportedIn K hR) :=
        (continuous_ofSupportedIn _).comp (radializeSupportedIn K hR).continuous
      exact hcomp.congr fun f ↦ by ext x; rfl)

/-- Definitional unfolding of `TestFunction.radializeCLM`. -/
theorem radializeCLM_def (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    radializeCLM φ x = radialMean φ ‖x‖ := by
  unfold radializeCLM; rfl

/-- Pointwise evaluation of `TestFunction.radializeCLM`. -/
@[simp, grind =]
theorem radializeCLM_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    radializeCLM φ x = radialMean φ ‖x‖ := by
  unfold radializeCLM; rfl

/-- The radialization `TestFunction.radializeCLM φ` is always a radial test function. -/
theorem isRadial_radializeCLM (φ : 𝓓((⊤ : Opens E), ℝ)) :
    IsRadial (radializeCLM φ) := fun U x ↦ by
  simp [radializeCLM_apply, U.norm_map]

/-- Radialization fixes every radial test function: if `φ.IsRadial`, then `radializeCLM φ = φ`. -/
theorem IsRadial.radializeCLM_eq {φ : 𝓓((⊤ : Opens E), ℝ)} (hφ : IsRadial φ) :
    radializeCLM φ = φ := by
  ext x
  rw [radializeCLM_apply, radialMean_apply, radialMeanFun_def]
  have hpt : ∀ w : sphere (0 : E) 1, φ (‖x‖ • (w : E)) = φ x := fun w ↦ by
    refine (isRadial_iff_eq_of_norm_eq φ).mp hφ (‖x‖ • (w : E)) x ?_
    rw [norm_smul, norm_eq_of_mem_sphere w, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
  simp_rw [hpt, integral_const, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ toSphere_real_univ_pos.ne', one_mul]

/-- Radialization is idempotent on test functions:
`radializeCLM (radializeCLM φ) = radializeCLM φ`. -/
@[simp]
theorem radializeCLM_radializeCLM (φ : 𝓓((⊤ : Opens E), ℝ)) :
    radializeCLM (radializeCLM φ) = radializeCLM φ :=
  (isRadial_radializeCLM φ).radializeCLM_eq

/-- Operator-composition idempotence of `TestFunction.radializeCLM`. -/
theorem radializeCLM_comp_radializeCLM :
    (radializeCLM : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ)) ∘L radializeCLM =
      radializeCLM := by
  ext φ x
  simp

/-- Transporting a radialized test function by a linear isometry equivalence leaves it unchanged. -/
@[simp]
theorem transportTestFunction_radializeCLM (U : E ≃ₗᵢ[ℝ] E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    U.toContinuousLinearEquiv.transportTestFunction ℝ (mapsTo_univ _ _) (radializeCLM φ) =
      radializeCLM φ := by
  ext x
  rw [ContinuousLinearEquiv.transportTestFunction_apply]
  exact isRadial_radializeCLM φ U.symm x

/-- Radialization is invariant under orthogonal transport of the input test function:
`radializeCLM (U.transportTestFunction _ φ) = radializeCLM φ`. -/
@[simp]
theorem radializeCLM_transport_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    radializeCLM (U.toContinuousLinearEquiv.transportTestFunction ℝ
        (mapsTo_univ (U.toContinuousLinearEquiv : E → E) ((⊤ : Opens E) : Set E)) φ) =
      radializeCLM φ := by
  ext x
  rw [radializeCLM_apply, radializeCLM_apply]
  exact congrFun (congrArg DFunLike.coe (radialMean_transport_linearIsometryEquiv U φ)) ‖x‖

/-- Radialization preserves the Lebesgue integral of a test function: `∫ x, φ̃ x = ∫ x, φ x`. -/
theorem integral_radializeCLM (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x : E, radializeCLM φ x = ∫ x : E, φ x := by
  have hint1 : Integrable (radializeCLM φ : E → ℝ) volume :=
    (radializeCLM φ).contDiff.continuous.integrable_of_hasCompactSupport
      (radializeCLM φ).hasCompactSupport
  have hint2 : Integrable (φ : E → ℝ) volume :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hint1,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hsphere : ∀ u : sphere (0 : E) 1, radializeCLM φ (r • (u : E)) = radialMeanFun φ r :=
    fun u ↦ by
      rw [radializeCLM_apply, radialMean_apply, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr_pos.le]
  simp_rw [hsphere, integral_const, smul_eq_mul, radialMeanFun_def]
  rw [show r ^ (Module.finrank ℝ E - 1) * (volume.toSphere.real univ *
      ((volume.toSphere.real univ)⁻¹ * ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere)) =
      r ^ (Module.finrank ℝ E - 1) *
        (volume.toSphere.real univ * (volume.toSphere.real univ)⁻¹) *
        ∫ w : sphere (0 : E) 1, φ (r • (w : E)) ∂volume.toSphere by ring,
    mul_inv_cancel₀ toSphere_real_univ_pos.ne', mul_one]

/-- Radialization commutes with dilation on test functions for every nonzero scalar `r`. -/
theorem dilateCLM_radializeCLM {r : ℝ} (hr : r ≠ 0) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    dilateCLM hr (mapsTo_univ _ _) (radializeCLM φ) =
      radializeCLM (dilateCLM hr (mapsTo_univ _ _) φ) := by
  ext x
  rw [dilateCLM_apply, radializeCLM_apply, radializeCLM_apply, radialMean_apply, radialMean_apply]
  have hrhs : radialMeanFun (dilateCLM hr (mapsTo_univ _ _) φ) ‖x‖ =
      radialMeanFun φ (r⁻¹ * ‖x‖) := by
    simp only [radialMeanFun_def, dilateCLM_apply, smul_smul]
  rw [hrhs, norm_smul, Real.norm_eq_abs]
  rcases le_or_gt 0 r⁻¹ with hpos | hneg
  · rw [abs_of_nonneg hpos]
  · rw [abs_of_neg hneg, neg_mul, radialMeanFun_neg]

end Radialize

end TestFunction

end
