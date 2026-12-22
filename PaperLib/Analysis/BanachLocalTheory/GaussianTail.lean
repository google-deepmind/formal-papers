module

public import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Tail Moments and Operator Contraction

Sub-Gaussian MGF and `L^q` maximum bounds for Lipschitz observables on `(E, stdGaussian E)`,
Gaussian projection contraction, operator-norm moment bounds, and `L^q` Minkowski inequalities.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

private lemma integral_log_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hZ : ∀ ω, exp (q - 1) ≤ Z ω) (hZi : Integrable Z μ)
    (hli : Integrable (fun ω ↦ (log (Z ω)) ^ q) μ) :
    ∫ ω, (log (Z ω)) ^ q ∂μ ≤ (log (∫ ω, Z ω ∂μ)) ^ q := by
  have hp : ∀ u ∈ Ici (exp (q - 1)), 0 < u := fun _ hu ↦ (exp_pos _).trans_le hu
  have hl : ∀ u ∈ interior (Ici (exp (q - 1))), q - 1 < log u := fun u hu ↦ by
    rw [interior_Ici] at hu; simpa using log_lt_log (exp_pos _) hu
  have hc : ContinuousOn (fun u ↦ (log u) ^ q) (Ici (exp (q - 1))) :=
    (continuousOn_log.mono fun u hu ↦ (hp u hu).ne').rpow_const fun _ _ ↦ Or.inr (by linarith)
  refine (concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _) hc
    (f' := fun u ↦ u⁻¹ * q * (log u) ^ (q - 1))
    (fun u hu ↦ ((hasDerivAt_log (hp u (interior_subset hu)).ne').rpow_const
      (Or.inl (by linarith [hl u hu]))).hasDerivWithinAt)
    (fun u hu ↦ (((hasDerivAt_inv (hp u (interior_subset hu)).ne').mul_const q).mul
      ((hasDerivAt_log (hp u (interior_subset hu)).ne').rpow_const
        (Or.inl (by linarith [hl u hu])))).hasDerivWithinAt)
    fun u hu ↦ ?_).le_map_integral hc isClosed_Ici (Eventually.of_forall hZ) hZi hli
  have hlu : 0 < log u := by linarith [hl u hu]
  rw [show (log u) ^ (q - 1) = (log u) ^ (q - 1 - 1) * log u by
    rw [← rpow_add_one hlu.ne', sub_add_cancel]]
  refine (le_of_eq (b := q * (log u) ^ (q - 1 - 1) * (u ^ 2)⁻¹ * (q - 1 - log u))
    (by rw [← inv_pow]; ring)).trans <|
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hl u hu])

/-- Every `K`-Lipschitz observable on `(E, stdGaussian E)` is `(π²/4 * K²)`-sub-Gaussian. -/
theorem hasSubgaussianMGF_sub_integral_stdGaussian_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂stdGaussian E)
      (NNReal.pi ^ 2 / 4 * K ^ 2) (stdGaussian E) :=
  hf.hasSubgaussianMGF_stdGaussian_sub_integral

/-- `L^q` maximum bound (`q ≥ 1`) for a finite nonempty family of sub-Gaussian random variables. -/
theorem integral_max_pos_rpow_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {c : ℝ≥0} {q : ℝ} (hq : 1 ≤ q)
    (hmeas : ∀ j ∈ s, AEMeasurable (X j) μ) (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c μ) :
    Integrable (fun ω ↦ (max 0 (s.sup' hs (fun j ↦ X j ω))) ^ q) μ ∧
      (∫ ω, (max 0 (s.sup' hs (fun j ↦ X j ω))) ^ q ∂μ) ^ (1 / q) ≤
        (q + 1) * √2 * √(c : ℝ) * √(log ((s.card : ℝ) + 1)) := by
  have hq0 : 0 < q := by linarith
  set Y : Ω → ℝ := fun ω ↦ max 0 (s.sup' hs (fun j ↦ X j ω))
  change Integrable (fun ω ↦ Y ω ^ q) μ ∧ (∫ ω, Y ω ^ q ∂μ) ^ (1 / q) ≤ _
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun _ ↦ le_max_left _ _
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω ↦ Y ω ^ q) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(ae_ball_iff s.countable_toSet).2 fun j hj ↦
        (hsub j hj).ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      dsimp only [Y]
      rw [max_eq_left (Finset.sup'_le hs _ fun j hj ↦ show X j ω ≤ 0 from (hω j hj).le),
        Real.zero_rpow hq0.ne']
    refine ⟨(integrable_const (0 : ℝ)).congr h0.symm, ?_⟩
    rw [integral_congr_ae h0, integral_zero, Real.zero_rpow (one_div_ne_zero hq0.ne')]; simp
  have hsup : ∀ (t : Finset ι) (ht : t.Nonempty), (∀ j ∈ t, AEMeasurable (X j) μ) →
      AEMeasurable (fun ω ↦ t.sup' ht (fun j ↦ X j ω)) μ := fun t ht ↦ by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton a => intro hm; simpa using hm a (mem_singleton_self a)
    | cons a t ha ht ih =>
      intro hm
      simpa only [Finset.sup'_cons ht] using (hm a (mem_cons_self a t)).max
        (ih fun j hj ↦ hm j (mem_cons_of_mem hj))
  set N : ℝ := (s.card : ℝ) + 1
  set L := log N
  have hN : 2 ≤ N := by have : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 hs.card_pos; linarith
  have hlog : (1 / 2 : ℝ) ≤ L := ((le_log_iff_exp_le two_pos).2 <|
    (inv_le_inv₀ two_pos (exp_pos _)).1 <| by
      rw [← exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]).trans (log_le_log two_pos hN)
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  set t : ℝ := √(2 * L / (c : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : (c : ℝ) * t ^ 2 / 2 = L := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hc_pos.ne']
  set Z : Ω → ℝ := fun ω ↦ exp q + ∑ j ∈ s, exp (t * X j ω)
  have hZ_ge : ∀ ω, exp q ≤ Z ω := fun _ ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le)
  have hZ1 : ∀ ω, 1 ≤ Z ω := fun ω ↦ (one_le_exp hq0.le).trans (hZ_ge ω)
  have hsub_i := fun j hj ↦ (hsub j hj).integrable_exp_mul t
  have hZ_int : Integrable Z μ := (integrable_const _).add (integrable_finsetSum s hsub_i)
  have hlogZ_int : Integrable (fun ω ↦ (log (Z ω)) ^ q) μ :=
    (hZ_int.const_mul (q ^ q)).mono' (hZ_int.aemeasurable.log.pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (rpow_nonneg (log_nonneg (hZ1 ω)) _)]
        calc (log (Z ω)) ^ q ≤ (Z ω ^ (1 / q) / (1 / q)) ^ q :=
              rpow_le_rpow (log_nonneg (hZ1 ω))
                (log_le_rpow_div (by linarith [hZ1 ω]) (by positivity)) hq0.le
          _ = q ^ q * Z ω := by
              rw [one_div, div_inv_eq_mul, mul_comm, mul_rpow hq0.le (by positivity),
                ← rpow_mul (by linarith [hZ1 ω]), inv_mul_cancel₀ hq0.ne', rpow_one])
  have hYq_le : ∀ ω, t ^ q * Y ω ^ q ≤ (log (Z ω)) ^ q := fun ω ↦ by
    rw [← mul_rpow ht_pos.le (hY_nn ω)]
    exact rpow_le_rpow (mul_nonneg ht_pos.le (hY_nn ω))
      ((le_log_iff_exp_le ((exp_pos q).trans_le (hZ_ge ω))).2 <| by
        rcases max_cases 0 (s.sup' hs fun j ↦ X j ω) with ⟨h, _⟩ | ⟨h, _⟩
        · simp [Y, h, hZ1 ω]
        · obtain ⟨j₀, hj₀, hm⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ X j ω)
          rw [show Y ω = X j₀ ω by simp only [Y, h, hm]]
          exact (Finset.single_le_sum (f := fun j ↦ exp (t * X j ω))
            (fun _ _ ↦ (exp_pos _).le) hj₀).trans (le_add_of_nonneg_left (exp_pos _).le)) hq0.le
  have htYq_int : Integrable (fun ω ↦ t ^ q * Y ω ^ q) μ :=
    hlogZ_int.mono'
      (((aemeasurable_const.max (hsup s hs hmeas)).pow_const q).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hYq_le ω)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity : t ^ q ≠ 0)) _).1
    htYq_int, ?_⟩
  have hZ_ge_m : exp q ≤ ∫ ω, Z ω ∂μ := by
    simpa using integral_mono (integrable_const _) hZ_int hZ_ge
  have hZ_le_m : ∫ ω, Z ω ∂μ ≤ exp q * N ^ 2 := by
    have hsum : ∑ j ∈ s, ∫ ω, exp (t * X j ω) ∂μ ≤ (s.card : ℝ) * N :=
      (Finset.sum_le_sum fun j hj ↦ (hsub j hj).mgf_le t).trans <| by
        rw [ht_sq, Finset.sum_const, nsmul_eq_mul, exp_log (by linarith)]
    rw [integral_add (integrable_const _) (integrable_finsetSum s hsub_i), integral_const,
      probReal_univ, one_smul, integral_finsetSum s hsub_i]
    have := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1).trans (exp_le_exp.2 hq)
    have : (2 : ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith [show (s.card : ℝ) ≤ N by linarith]
  have hIq : t ^ q * ∫ ω, Y ω ^ q ∂μ ≤ ((2 * q + 2) * L) ^ q := by
    rw [← integral_const_mul]
    refine (integral_mono htYq_int hlogZ_int hYq_le).trans <|
      (integral_log_rpow_le hq (fun ω ↦ (exp_le_exp.2 (by linarith)).trans (hZ_ge ω))
        hZ_int hlogZ_int).trans <|
      rpow_le_rpow (log_nonneg ((one_le_exp hq0.le).trans hZ_ge_m)) ?_ hq0.le
    have h1 := log_le_log ((exp_pos q).trans_le hZ_ge_m) hZ_le_m
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow] at h1
    push_cast at h1; nlinarith
  have hInn : 0 ≤ ∫ ω, Y ω ^ q ∂μ := integral_nonneg fun _ ↦ by positivity
  have hb := rpow_le_rpow (mul_nonneg (by positivity) hInn) hIq (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [mul_rpow (by positivity) hInn, ← rpow_mul ht_pos.le, ← rpow_mul (by positivity),
    mul_one_div_cancel hq0.ne', rpow_one, rpow_one] at hb
  refine le_of_mul_le_mul_left (hb.trans_eq ?_) ht_pos
  rw [show t = √2 * √L / √(c : ℝ) by
    simp only [t]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul two_pos.le]]
  field_simp [(Real.sqrt_pos.2 hc_pos).ne']
  rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt (by linarith : 0 ≤ L)]

/-- `L^q` maximum bound (`q ≥ 1`) for a finite family of `K`-Lipschitz observables. -/
theorem integral_max_pos_rpow_le_of_lipschitz
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} {K : ℝ≥0} (hf : ∀ j ∈ s, LipschitzWith K (f j))
    {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun x ↦ (max 0 (s.sup' hs (fun j ↦ f j x - ∫ y, f j y ∂stdGaussian E))) ^ q)
      (stdGaussian E) ∧
    (∫ x, (max 0 (s.sup' hs (fun j ↦ f j x - ∫ y, f j y ∂stdGaussian E))) ^ q
      ∂stdGaussian E) ^ (1 / q) ≤
        (q + 1) * π * (K : ℝ) * √(log ((s.card : ℝ) + 1)) := by
  have h := integral_max_pos_rpow_le_of_hasSubgaussianMGF (μ := stdGaussian E) hs hq
    (fun j hj ↦ ((hf j hj).continuous.sub continuous_const).aemeasurable)
    (fun j hj ↦ (hf j hj).hasSubgaussianMGF_stdGaussian_sub_integral)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show √(((NNReal.pi ^ 2 / 4 * K ^ 2 : ℝ≥0) : ℝ)) = π * (K : ℝ) / 2 by
    push_cast [NNReal.coe_real_pi]
    rw [show π ^ 2 / 4 * (K : ℝ) ^ 2 = (π * (K : ℝ) / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
  have : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  nlinarith [show 0 ≤ (q + 1) * π * (K : ℝ) * √(log ((s.card : ℝ) + 1)) by positivity]

/-- Two-point symmetry convexity for norms raised to `q ≥ 1`. -/
theorem norm_rpow_le_half_add_sub {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℝ} (hq : 1 ≤ q) (a b : X) :
    ‖a‖ ^ q ≤ (1 / 2 : ℝ) * ‖a + b‖ ^ q + (1 / 2 : ℝ) * ‖a - b‖ ^ q := by
  have hle : ‖a‖ ≤ (1 / 2 : ℝ) * ‖a + b‖ + (1 / 2 : ℝ) * ‖a - b‖ := by
    have : 2 * ‖a‖ ≤ ‖a + b‖ + ‖a - b‖ := by
      simpa [add_add_sub_cancel, ← two_smul ℝ, norm_smul] using norm_add_le (a + b) (a - b)
    linarith
  exact (rpow_le_rpow (norm_nonneg a) hle (by linarith)).trans <|
    (convexOn_rpow hq).2 (norm_nonneg _) (norm_nonneg _) (by norm_num) (by norm_num) (by norm_num)

/-- Pushforward of `stdGaussian` along a coisometry is again `stdGaussian`. -/
theorem map_coisometry_stdGaussian {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  refine Measure.ext_of_charFun <| funext fun z ↦ ?_
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap,
    show (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) by
      ext w; simp [ContinuousLinearMap.adjoint_inner_left],
    charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

/-- Every `q`-th power (`q ≥ 1`) of a continuous linear image of `stdGaussian E` is integrable. -/
theorem integrable_norm_comp_rpow_stdGaussian {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (u : E →L[ℝ] X) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun x ↦ ‖u x‖ ^ q) (stdGaussian E) := by
  have hlip : LipschitzWith ‖u‖₊ (fun x ↦ ‖u x‖) := by
    simpa [Function.comp_def] using lipschitzWith_one_norm.comp u.lipschitzWith
  have hm := (hlip.hasSubgaussianMGF_stdGaussian_sub_integral.memLp
    q.toNNReal).add (memLp_const (∫ y, ‖u y‖ ∂stdGaussian E))
  simpa [Pi.add_apply, Real.coe_toNNReal q (by linarith)] using
    hm.integrable_norm_rpow (by simp; linarith) (by simp)

/-- Gaussian orthogonal-projection contraction in `L^q` (`q ≥ 1`). -/
theorem integral_norm_comp_starProjection_rpow_le {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (u : E →L[ℝ] X) (W : Submodule ℝ E) {q : ℝ} (hq : 1 ≤ q) :
    ∫ x, ‖u (W.starProjection x)‖ ^ q ∂stdGaussian E ≤ ∫ x, ‖u x‖ ^ q ∂stdGaussian E := by
  have hu := integrable_norm_comp_rpow_stdGaussian u hq
  have hmap := stdGaussian_map W.reflection
  have hr : ∫ x, ‖u (W.reflection x)‖ ^ q ∂stdGaussian E = ∫ x, ‖u x‖ ^ q ∂stdGaussian E := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hur : Integrable (fun x ↦ ‖u (W.reflection x)‖ ^ q) (stdGaussian E) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).1 (hmap.symm ▸ hu)
  calc ∫ x, ‖u (W.starProjection x)‖ ^ q ∂stdGaussian E
      ≤ ∫ x, ((1 / 2) * ‖u x‖ ^ q + (1 / 2) * ‖u (W.reflection x)‖ ^ q) ∂stdGaussian E :=
        integral_mono (integrable_norm_comp_rpow_stdGaussian (u.comp W.starProjection) hq)
          ((hu.const_mul _).add (hur.const_mul _)) fun x ↦ by
            have h := norm_rpow_le_half_add_sub hq (u (W.starProjection x))
              (u (x - W.starProjection x))
            rwa [← map_add, add_sub_cancel, ← map_sub,
              show W.starProjection x - (x - W.starProjection x) = W.reflection x by
                rw [W.reflection_apply, two_smul]; abel] at h
    _ = ∫ x, ‖u x‖ ^ q ∂stdGaussian E := by
        rw [integral_add (hu.const_mul _) (hur.const_mul _),
          integral_const_mul, integral_const_mul, hr]; ring

/-- Operator-norm bound by Gaussian `L^q` moment (`q ≥ 1`). -/
theorem opNorm_le_sqrt_pi_div_two_mul_gaussianMoment {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (u : E →L[ℝ] X) {q : ℝ} (hq : 1 ≤ q) :
    ‖u‖ ≤ √(π / 2) * (∫ x, ‖u x‖ ^ q ∂stdGaussian E) ^ (1 / q) := by
  refine (ContinuousLinearMap.opNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _)
    (rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))).2 fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  have habs : ∫ x, |⟪e, x⟫| ∂stdGaussian E = √(2 / π) := by
    have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ e)
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, he] at h
    have h1 := TauCeti.Probability.integral_abs_gaussianReal 1
    simp only [NNReal.coe_one, mul_one] at h1
    rwa [show gaussianReal 0 1 = (stdGaussian E).map (innerSL ℝ e) by simpa using h.symm,
      integral_map (by fun_prop) (by fun_prop)] at h1
  have hL1 := integral_norm_comp_starProjection_rpow_le u (ℝ ∙ e) le_rfl
  simp only [rpow_one, Submodule.starProjection_unit_singleton ℝ he, map_smul, norm_smul,
    Real.norm_eq_abs, integral_mul_const, habs] at hL1
  have hj := rpow_le_rpow (rpow_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) _)
    ((convexOn_rpow hq).map_integral_le
      (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa using integrable_norm_comp_rpow_stdGaussian u le_rfl)
      (integrable_norm_comp_rpow_stdGaussian u hq)) (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← rpow_mul (integral_nonneg fun _ ↦ norm_nonneg _),
    mul_one_div_cancel (by linarith), rpow_one] at hj
  have h1 := mul_le_mul_of_nonneg_left (hL1.trans hj) (Real.sqrt_nonneg (π / 2))
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp,
    Real.sqrt_one, one_mul] at h1
  have : u v = ‖v‖ • u e := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- Minkowski's triangle inequality for `L^q` integrals (`q ≥ 1`) of nonnegative functions. -/
theorem lp_integral_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun ω ↦ f ω ^ q) μ) (hg_int : Integrable (fun ω ↦ g ω ^ q) μ) :
    Integrable (fun ω ↦ (f ω + g ω) ^ q) μ ∧
      (∫ ω, (f ω + g ω) ^ q ∂μ) ^ (1 / q) ≤
        (∫ ω, f ω ^ q ∂μ) ^ (1 / q) + (∫ ω, g ω ^ q ∂μ) ^ (1 / q) := by
  have hnn : ∀ {h : Ω → ℝ}, (∀ ω, 0 ≤ h ω) → 0 ≤ (∫ ω, h ω ^ q ∂μ) ^ (1 / q) := fun hh ↦
    rpow_nonneg (integral_nonneg fun ω ↦ rpow_nonneg (hh ω) _) _
  have hnorm : ∀ {h : Ω → ℝ}, (∀ ω, 0 ≤ h ω) → Integrable (fun ω ↦ h ω ^ q) μ →
      eLpNorm' h q μ = ENNReal.ofReal ((∫ ω, h ω ^ q ∂μ) ^ (1 / q)) := fun hh hhi ↦ by
    rw [eLpNorm'_eq_lintegral_eNorm, ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun ω ↦ rpow_nonneg (hh ω) _) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall fun ω ↦ rpow_nonneg (hh ω) _)]
    congr 1
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hh ω), ENNReal.ofReal_rpow_of_nonneg (hh ω) (by linarith)]
  have htri := eLpNorm'_add_le hf_meas hg_meas hq
  rw [hnorm hf_nn hf_int, hnorm hg_nn hg_int, ← ENNReal.ofReal_add (hnn hf_nn) (hnn hg_nn)] at htri
  have hm : MemLp (f + g) (ENNReal.ofReal q) μ := by
    rw [MemLp, inhmgELpNorm_eq_eLpNorm (ENNReal.one_le_ofReal.mpr hq),
      eLpNorm_eq_eLpNorm' (by simp; linarith) (by simp) (hf_meas.add hg_meas),
      ENNReal.toReal_ofReal (by linarith)]
    exact htri.trans_lt ENNReal.ofReal_lt_top
  have hfg_int : Integrable (fun ω ↦ (f ω + g ω) ^ q) μ :=
    (hm.integrable_norm_rpow (by simp; linarith) (by simp)).congr <| Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (by linarith), Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (hf_nn ω) (hg_nn ω))]
  rw [hnorm (h := f + g) (fun ω ↦ add_nonneg (hf_nn ω) (hg_nn ω)) hfg_int] at htri
  exact ⟨hfg_int, (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn hf_nn) (hnn hg_nn))).1 htri⟩

/-- Finite-sum Minkowski inequality for `L^q` integrals (`q ≥ 1`) of nonnegative functions. -/
theorem lp_integral_finsetSum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf_nn : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω)
    (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hf_int : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ q) μ) :
    Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ q) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ^ q ∂μ) ^ (1 / q) ≤
        ∑ i ∈ s, (∫ ω, f i ω ^ q ∂μ) ^ (1 / q) := by
  have hq0 : q ≠ 0 := by linarith
  induction s using Finset.cons_induction with
  | empty =>
    simp [Real.zero_rpow hq0, Real.zero_rpow (inv_ne_zero hq0)]
  | cons a t ha ih =>
    have hih := ih (fun i hi ↦ hf_nn i (mem_cons_of_mem hi))
      (fun i hi ↦ hf_meas i (mem_cons_of_mem hi)) (fun i hi ↦ hf_int i (mem_cons_of_mem hi))
    have hstep := lp_integral_add_le hq (hf_nn a (mem_cons_self a t))
      (fun ω ↦ Finset.sum_nonneg fun i hi ↦ hf_nn i (mem_cons_of_mem hi) ω)
      (hf_meas a (mem_cons_self a t))
      (Finset.aestronglyMeasurable_fun_sum t fun i hi ↦ hf_meas i (mem_cons_of_mem hi))
      (hf_int a (mem_cons_self a t)) hih.1
    simp_rw [Finset.sum_cons]
    exact ⟨hstep.1, hstep.2.trans (add_le_add le_rfl hih.2)⟩

end TauCeti

end
