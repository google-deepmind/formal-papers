module

public import PaperLib.Analysis.Approximation.Jackson.Basic

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Jackson Kernel Moments and Jackson's Direct Approximation Theorem

Exact $L^2$-normalization of the Fejér kernel (`integral_circleFejerKernel_sq`), unit Haar mass
and sup-norm contractivity of the Jackson kernel and singular integral operator
(`integral_circleJacksonKernel`, `circleJacksonMean_mem_trigPolySubspace`,
`norm_circleJacksonMean_le`), sharp periodic second- and first-moment bounds, real-scale modulus
dilation (`supModulus_mul_le`), and Jackson's direct theorem for continuous and Lipschitz periodic
functions on `AddCircle T` (`norm_sub_circleJacksonMean_le`, `bestTrigError_le_supModulus`,
`bestTrigError_le_of_lipschitzWith`).

## Main declarations

* `AddCircle.integral_circleFejerKernel_sq`, `AddCircle.integral_re_circleFejerKernel_sq`,
  `AddCircle.integral_circleJacksonKernel`, `AddCircle.integral_re_circleJacksonKernel`: exact
  Fejér $L^2$-normalization and unit Haar mass of the Jackson kernel.
* `AddCircle.circleConv_mem_trigPolySubspace`, `AddCircle.circleJacksonMean_mem_trigPolySubspace`,
  `AddCircle.norm_circleJacksonMean_le`: degree bound and sup-norm contractivity.
* `AddCircle.integral_dist_sq_mul_circleJacksonKernel_le`,
  `AddCircle.integral_dist_sq_mul_circleJacksonKernel_le_mul_sq`,
  `AddCircle.integral_dist_mul_circleJacksonKernel_le`,
  `AddCircle.integral_dist_mul_circleJacksonKernel_le_sqrt_two`: periodic moment estimates.
* `AddCircle.supModulus_mul_le`, `AddCircle.norm_sub_circleJacksonMean_le`,
  `AddCircle.norm_sub_circleJacksonMean_le_div`, `AddCircle.bestTrigError_le_supModulus`,
  `AddCircle.bestTrigError_le_of_lipschitzWith`: Jackson's direct theorem and Lipschitz rate.

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Finset NNReal Real

namespace AddCircle

private lemma re_circleFejerKernel_le {T : ℝ} (m : ℕ) (u : AddCircle T) :
    (circleFejerKernel m u).re ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hsum : ‖circleFejerKernel m u‖ ≤
      ∑ k ∈ Finset.Ioo (-(m : ℤ)) m, ‖((1 - |(k : ℝ)| / m : ℝ) : ℂ) * fourier k u‖ := by
    rw [circleFejerKernel_def]; exact norm_sum_le _ _
  have h0 := congrArg Complex.re (circleFejerKernel_zero_right (T := T) m)
  rw [circleFejerKernel_def] at h0
  simp only [fourier_eval_zero, mul_one, ← Complex.ofReal_sum, Complex.ofReal_re,
    Complex.natCast_re] at h0
  refine (Complex.re_le_norm _).trans
    (hsum.trans_eq ((Finset.sum_congr rfl fun k hk ↦ ?_).trans h0))
  rw [Finset.mem_Ioo] at hk
  have hle : |(k : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr hle)), fourier_apply,
    Circle.norm_coe, mul_one]

private lemma sum_Icc_abs_and_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) n, |(k : ℝ)| = (n : ℝ) * ((n : ℝ) + 1)) ∧
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n, (k : ℝ) ^ 2 =
        (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 3) := by
  induction n with
  | zero => simp
  | succ r ih =>
    have hset : Finset.Icc (-((r + 1 : ℕ) : ℤ)) (r + 1 : ℕ) = insert ((r + 1 : ℕ) : ℤ)
        (insert (-((r + 1 : ℕ) : ℤ)) (Finset.Icc (-(r : ℤ)) r)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : ((r + 1 : ℕ) : ℤ) ∉ insert (-((r + 1 : ℕ) : ℤ)) (Finset.Icc (-(r : ℤ)) r) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2 : -((r + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(r : ℤ)) r := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn1,
      Finset.sum_insert hn2, ih.1, ih.2]
    have hpos : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hpos, neg_sq]
    exact ⟨by push_cast; ring, by push_cast; ring⟩

section MomentsAndDirect

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Exact $L^2$-norm of the Fejér kernel** (complex form) for `1 ≤ m`. -/
theorem integral_circleFejerKernel_sq {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, (circleFejerKernel m u) ^ 2 ∂haarAddCircle =
      ((jacksonNormConst m : ℝ) : ℂ) := by
  have hm_pos : 0 < m := hm; have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hF_int : Integrable (circleFejerKernel (T := T) m) haarAddCircle :=
    (continuous_circleFejerKernel m).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show ∫ u : AddCircle T, (circleFejerKernel m u) ^ 2 ∂haarAddCircle =
      circleConv (circleFejerKernel (T := T) m) (circleFejerKernel (T := T) m) 0 by
    rw [circleConv_apply]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [zero_sub, circleFejerKernel_neg, smul_eq_mul, sq],
    ← circleCesaroMean_eq_circleConv m hF_int 0, circleCesaroMean_eq_sum]
  have hterm : ∀ k ∈ Finset.Ioo (-(m : ℤ)) m,
      ((1 - |(k : ℝ)| / m : ℝ) : ℂ) • (fourier (T := T) k (0 : AddCircle T) •
        fourierCoeff (circleFejerKernel (T := T) m) k) =
      (((1 - (2 / (m : ℝ)) * |(k : ℝ)| + (1 / (m : ℝ) ^ 2) * (k : ℝ) ^ 2) : ℝ) : ℂ) := fun k hk ↦ by
    rw [fourierCoeff_circleFejerKernel hm_pos k, fourier_eval_zero]; rw [Finset.mem_Ioo] at hk
    have hle : |(k : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hm_pos)).mpr hle))]
    simp only [smul_eq_mul, one_mul, ← Complex.ofReal_mul]; congr 1
    calc (1 - |(k : ℝ)| / m) * (1 - |(k : ℝ)| / m)
        = 1 - (2 / (m : ℝ)) * |(k : ℝ)| + (1 / (m : ℝ) ^ 2) * |(k : ℝ)| ^ 2 := by ring
      _ = 1 - (2 / (m : ℝ)) * |(k : ℝ)| + (1 / (m : ℝ) ^ 2) * (k : ℝ) ^ 2 := by rw [sq_abs]
  set n : ℕ := m - 1; have hm_eq : m = n + 1 := (Nat.sub_add_cancel hm).symm
  have hIoo : Finset.Ioo (-(m : ℤ)) m = Finset.Icc (-(n : ℤ)) n := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hIoo, jacksonNormConst_def]; congr 1
  obtain ⟨habs, hsq⟩ := sum_Icc_abs_and_sq n
  have hcard : (((Finset.Icc (-(n : ℤ)) n).card : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
    rw [Int.card_Icc]; exact_mod_cast (show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard, ← Finset.mul_sum, ← Finset.mul_sum, habs, hsq, hm_eq]; push_cast
  field_simp [hm_ne]; ring

/-- **Exact $L^2$-norm of the Fejér kernel** (real part form) for `1 ≤ m`. -/
theorem integral_re_circleFejerKernel_sq {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, (circleFejerKernel m u).re ^ 2 ∂haarAddCircle =
      (2 * (m : ℝ) ^ 2 + 1) / (3 * (m : ℝ)) := by
  have hint : Integrable (fun u : AddCircle T ↦ (circleFejerKernel m u) ^ 2) haarAddCircle :=
    ((continuous_circleFejerKernel m).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : ∫ u : AddCircle T, (circleFejerKernel m u ^ 2).re ∂haarAddCircle =
      (∫ u : AddCircle T, (circleFejerKernel m u) ^ 2 ∂haarAddCircle).re := by
    simpa using Complex.reCLM.integral_comp_comm hint
  rw [show (fun u : AddCircle T ↦ (circleFejerKernel m u).re ^ 2) =
      fun u ↦ (circleFejerKernel m u ^ 2).re by
    ext u; conv_rhs => rw [← ofReal_re_circleFejerKernel m u]
    rw [← Complex.ofReal_pow, Complex.ofReal_re], hre,
    congrArg Complex.re (integral_circleFejerKernel_sq (T := T) hm), Complex.ofReal_re,
    jacksonNormConst_def]

/-- **Unit Haar mass of the Jackson kernel** for `1 ≤ m`. -/
theorem integral_circleJacksonKernel {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, circleJacksonKernel m u ∂haarAddCircle = 1 := by
  rw [funext (circleJacksonKernel_of_one_le (T := T) hm), integral_const_mul,
    integral_circleFejerKernel_sq hm, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (jacksonNormConst_pos hm).ne', Complex.ofReal_one]

/-- Unit Haar mass of `(circleJacksonKernel m u).re` for `1 ≤ m`. -/
theorem integral_re_circleJacksonKernel {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, (circleJacksonKernel m u).re ∂haarAddCircle = 1 := by
  have hint : Integrable (circleJacksonKernel (T := T) m) haarAddCircle :=
    (continuous_circleJacksonKernel m).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : ∫ u : AddCircle T, (circleJacksonKernel m u).re ∂haarAddCircle =
      (∫ u : AddCircle T, circleJacksonKernel m u ∂haarAddCircle).re := by
    simpa using Complex.reCLM.integral_comp_comm hint
  rw [hre, integral_circleJacksonKernel hm, Complex.one_re]

/-- Periodic convolution with any `K ∈ trigPolySubspace T N` maps into `trigPolySubspace T N`. -/
theorem circleConv_mem_trigPolySubspace {N : ℕ} {K : C(AddCircle T, ℂ)}
    (hK : K ∈ trigPolySubspace T N) (f : C(AddCircle T, ℂ)) :
    (⟨circleConv K f, continuous_circleConv_left K.continuous
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩ : C(AddCircle T, ℂ)) ∈
      trigPolySubspace T N := by
  have hf_int : Integrable f haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [trigPolySubspace_def] at hK
  induction hK using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    rw [show (⟨circleConv (fourier (T := T) k) f,
        continuous_circleConv_left (fourier k).continuous hf_int⟩ : C(AddCircle T, ℂ)) =
        fourierCoeff f k • fourier (T := T) k by
      ext x; change circleConv (fourier k) f x = _; rw [circleConv_fourier_left]
      simp [smul_eq_mul, mul_comm]]
    exact Submodule.smul_mem _ _ (fourier_mem_trigPolySubspace (abs_le.mpr hk))
  | zero =>
    convert (trigPolySubspace T N).zero_mem; ext x
    change circleConv (0 : C(AddCircle T, ℂ)) f x = 0
    rw [FunLike.coe_zero, circleConv_zero_left]; rfl
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    convert Submodule.add_mem _ ih₁ ih₂; ext x
    change circleConv (⇑(g₁ + g₂)) f x = circleConv g₁ f x + circleConv g₂ f x
    simp only [circleConv_apply, FunLike.coe_add, Pi.add_apply, add_smul]
    exact integral_add (integrable_circleConv_slice_of_continuous_left g₁.continuous hf_int x)
      (integrable_circleConv_slice_of_continuous_left g₂.continuous hf_int x)
  | smul c g _ ih =>
    convert Submodule.smul_mem _ c ih; ext x
    change circleConv (⇑(c • g)) f x = c * circleConv g f x
    simp only [circleConv_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul]

/-- **Degree bound of the Jackson operator**: `circleJacksonMean m f` has degree `≤ 2 * m - 2`. -/
theorem circleJacksonMean_mem_trigPolySubspace {m : ℕ} (hm : 1 ≤ m) (f : C(AddCircle T, ℂ)) :
    circleJacksonMean m f ∈ trigPolySubspace T (2 * m - 2) := by
  rw [circleJacksonMean_def]
  exact circleConv_mem_trigPolySubspace (circleJacksonKernel_mem_trigPolySubspace hm) f

/-- **Sup-norm contractivity of `AddCircle.circleJacksonMean`** for all `m : ℕ`. -/
theorem norm_circleJacksonMean_le (m : ℕ) (f : C(AddCircle T, ℂ)) :
    ‖circleJacksonMean m f‖ ≤ ‖f‖ := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro x
  rw [circleJacksonMean_def, ContinuousMap.coe_mk]
  have hk_int : Integrable (circleJacksonKernel (T := T) m) haarAddCircle :=
    (continuous_circleJacksonKernel m).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass : ∫ y : AddCircle T, ‖circleJacksonKernel m y‖ ∂haarAddCircle = 1 := by
    simp_rw [norm_circleJacksonKernel]
    exact integral_re_circleJacksonKernel (Nat.one_le_iff_ne_zero.mpr hm)
  exact (norm_circleConv_le_of_norm_le hk_int f.norm_coe_le_norm x).trans_eq
    (by rw [hmass, one_mul])

private lemma integral_dist_sq_mul_fejer_sq_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, dist u 0 ^ 2 * (circleFejerKernel m u).re ^ 2 ∂haarAddCircle ≤
      T ^ 2 / (3 * (m : ℝ)) := by
  have hT_pos := hT.out; have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  set g : AddCircle T → ℝ := fun u ↦ dist u 0 ^ 2 * (circleFejerKernel m u).re ^ 2
  have hcont_r : Continuous (fun x : ℝ ↦ g (x : AddCircle T)) :=
    (by dsimp only [g]; fun_prop : Continuous g).comp (AddCircle.continuous_mk' T)
  set δ : ℝ := T / (2 * (m : ℝ)); have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ T / 2 := div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
  have hlift : ∫ u : AddCircle T, g u ∂haarAddCircle =
      2 * T⁻¹ * ((∫ x in (0 : ℝ)..δ, g (x : AddCircle T)) +
        ∫ x in δ..(T / 2), g (x : AddCircle T)) := by
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage T (-(T / 2)) g, show -(T / 2) + T = T / 2 by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable (-(T / 2)) 0) (hcont_r.intervalIntegrable 0 (T / 2))]
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T / 2)
      (fun x : ℝ ↦ g (x : AddCircle T)); simp only [neg_zero] at hneg
    have hsym : ∫ x in (-(T / 2))..(0 : ℝ), g (x : AddCircle T) =
        ∫ x in (0 : ℝ)..(T / 2), g (x : AddCircle T) := by
      rw [← hneg]; refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [g]
      rw [AddCircle.coe_neg, dist_zero_right, dist_zero_right, norm_neg, circleFejerKernel_neg]
    rw [hsym, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_r.intervalIntegrable 0 δ) (hcont_r.intervalIntegrable δ (T / 2))]; ring
  have hnorm_eq {x : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ T / 2) : dist (x : AddCircle T) 0 = x := by
    rw [dist_zero_right, (norm_coe_eq_abs_iff (p := T) hT_pos.ne').mpr
      (by rw [abs_of_nonneg hx0, abs_of_pos hT_pos]; exact hxT), abs_of_nonneg hx0]
  have hpart1 : ∫ x in (0 : ℝ)..δ, g (x : AddCircle T) ≤ (m : ℝ) ^ 2 * (δ ^ 3 / 3) := by
    refine (intervalIntegral.integral_mono_on hδ_pos.le (hcont_r.intervalIntegrable 0 δ)
      (Continuous.intervalIntegrable (by fun_prop) 0 δ :
        IntervalIntegrable (fun x : ℝ ↦ (m : ℝ) ^ 2 * x ^ 2) volume 0 δ) fun x hx ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num)
    dsimp only [g]; rw [hnorm_eq hx.1 (hx.2.trans hδ_le), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (circleFejerKernel_re_nonneg m _) (re_circleFejerKernel_le m _) 2)
      (sq_nonneg x)
  have hpart2 : ∫ x in δ..(T / 2), g (x : AddCircle T) ≤
      (T ^ 4 / (16 * (m : ℝ) ^ 2)) * (1 / δ - 2 / T) := by
    have hinv : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.uIcc δ (T / 2)) := by
      rw [Set.uIcc_of_le hδ_le]
      exact (continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (lt_of_lt_of_le hδ_pos hx.1).ne'
    have hle_on : ∀ x ∈ Set.Icc δ (T / 2),
        g (x : AddCircle T) ≤ (T ^ 4 / (16 * (m : ℝ) ^ 2)) * (x ^ 2)⁻¹ := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hδ_pos hx.1; dsimp only [g]
      rw [hnorm_eq hx_pos.le hx.2]
      have hjordan := Real.mul_le_sin (by positivity) ((div_le_iff₀ hT_pos).mpr
        ((mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le).trans_eq (by ring)))
      rw [show 2 / Real.pi * (Real.pi * x / T) = 2 * x / T by
        field_simp [Real.pi_ne_zero]] at hjordan
      have hsin_pos : 0 < Real.sin (Real.pi * x / T) := lt_of_lt_of_le (by positivity) hjordan
      have hfej : (circleFejerKernel m (x : AddCircle T)).re ≤ T ^ 2 / (4 * (m : ℝ) * x ^ 2) := by
        rw [circleFejerKernel_coe_of_sin_ne_zero hm hsin_pos.ne', Complex.ofReal_re, div_pow]
        refine (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (Real.sin_sq_le_one _)
          (by positivity) (pow_le_pow_left₀ (by positivity) hjordan 2)) (by positivity)).trans_eq ?_
        field_simp [hT_pos.ne', hm_pos.ne', hx_pos.ne']; ring
      refine (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (circleFejerKernel_re_nonneg m _) hfej 2) (sq_nonneg x)).trans_eq ?_
      field_simp [hm_pos.ne', hx_pos.ne']; ring
    have hint_inv : ∫ x in δ..(T / 2), (x ^ 2)⁻¹ = 1 / δ - 2 / T := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -(t⁻¹)) (fun x hx ↦ by
          rw [Set.uIcc_of_le hδ_le] at hx
          convert (hasDerivAt_inv (lt_of_lt_of_le hδ_pos hx.1).ne').neg using 1; rw [neg_neg])
        (hinv.intervalIntegrable (μ := volume))]; field_simp [hδ_pos.ne', hT_pos.ne']; ring
    exact (intervalIntegral.integral_mono_on hδ_le (hcont_r.intervalIntegrable δ (T / 2))
      ((hinv.const_mul _).intervalIntegrable (μ := volume)) hle_on).trans_eq
      (by rw [intervalIntegral.integral_const_mul, hint_inv])
  rw [hlift]; refine (mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)).trans ?_
  rw [show 2 * T⁻¹ * ((m : ℝ) ^ 2 * (δ ^ 3 / 3) + (T ^ 4 / (16 * (m : ℝ) ^ 2)) * (1 / δ - 2 / T)) =
    T ^ 2 * (4 * (m : ℝ) - 3) / (12 * (m : ℝ) ^ 2) by
      dsimp only [δ]; field_simp [hT_pos.ne', hm_pos.ne']; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg T]

/-- **Sharp periodic second-moment bound** for `AddCircle.circleJacksonKernel` (`1 ≤ m`). -/
theorem integral_dist_sq_mul_circleJacksonKernel_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, dist u 0 ^ 2 * (circleJacksonKernel m u).re ∂haarAddCircle ≤
      T ^ 2 / (2 * (m : ℝ) ^ 2 + 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show (fun u : AddCircle T ↦ dist u 0 ^ 2 * (circleJacksonKernel m u).re) =
      fun u ↦ (jacksonNormConst m)⁻¹ * (dist u 0 ^ 2 * (circleFejerKernel m u).re ^ 2) by
    ext u; rw [circleJacksonKernel_of_one_le hm]
    conv_lhs => rw [← ofReal_re_circleFejerKernel m u]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]; ring,
    integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_dist_sq_mul_fejer_sq_le hm)
    (inv_nonneg.mpr (jacksonNormConst_pos hm).le)).trans_eq ?_
  rw [jacksonNormConst_def]; field_simp [hm_pos.ne']

/-- Simplified periodic second-moment bound `≤ T ^ 2 / (2 * m ^ 2)` (`1 ≤ m`). -/
theorem integral_dist_sq_mul_circleJacksonKernel_le_mul_sq {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, dist u 0 ^ 2 * (circleJacksonKernel m u).re ∂haarAddCircle ≤
      T ^ 2 / (2 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  exact (integral_dist_sq_mul_circleJacksonKernel_le hm).trans
    (div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) (by linarith))

/-- **Periodic first-moment bound** for `AddCircle.circleJacksonKernel` (`1 ≤ m`). -/
theorem integral_dist_mul_circleJacksonKernel_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, dist u 0 * (circleJacksonKernel m u).re ∂haarAddCircle ≤
      T / Real.sqrt (2 * (m : ℝ) ^ 2 + 1) := by
  have hT_pos := hT.out
  set M₁ : ℝ := ∫ u : AddCircle T, dist u 0 * (circleJacksonKernel m u).re ∂haarAddCircle
  set M₂ : ℝ := ∫ u : AddCircle T, dist u 0 ^ 2 * (circleJacksonKernel m u).re ∂haarAddCircle
  have h1_int : Integrable (fun u : AddCircle T ↦ dist u 0 * (circleJacksonKernel m u).re)
      haarAddCircle := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h2_int : Integrable (fun u : AddCircle T ↦ dist u 0 ^ 2 * (circleJacksonKernel m u).re)
      haarAddCircle := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hJ_int : Integrable (fun u : AddCircle T ↦ (circleJacksonKernel m u).re)
      haarAddCircle := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hnonneg : 0 ≤ ∫ u : AddCircle T,
      (dist u 0 - M₁) ^ 2 * (circleJacksonKernel m u).re ∂haarAddCircle :=
    integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (circleJacksonKernel_re_nonneg m u)
  have heval : ∫ u : AddCircle T,
      (dist u 0 - M₁) ^ 2 * (circleJacksonKernel m u).re ∂haarAddCircle = M₂ - M₁ ^ 2 := by
    refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans
      ((integral_add (h2_int.sub (h1_int.const_mul (2 * M₁))) (hJ_int.const_mul (M₁ ^ 2))).trans ?_)
    · change (dist u 0 - M₁) ^ 2 * (circleJacksonKernel m u).re =
        (dist u 0 ^ 2 * (circleJacksonKernel m u).re -
          2 * M₁ * (dist u 0 * (circleJacksonKernel m u).re)) +
          M₁ ^ 2 * (circleJacksonKernel m u).re; ring
    · simp only [Pi.sub_apply]
      rw [integral_sub h2_int (h1_int.const_mul (2 * M₁)), integral_const_mul, integral_const_mul,
        integral_re_circleJacksonKernel hm, mul_one]; ring
  refine le_of_sq_le_sq ?_ (by positivity); rw [div_pow, Real.sq_sqrt (by positivity)]
  exact (by linarith [hnonneg, heval] : M₁ ^ 2 ≤ M₂).trans
    (integral_dist_sq_mul_circleJacksonKernel_le hm)

/-- Simplified periodic first-moment bound `≤ T / (√2 * m)` (`1 ≤ m`). -/
theorem integral_dist_mul_circleJacksonKernel_le_sqrt_two {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle T, dist u 0 * (circleJacksonKernel m u).re ∂haarAddCircle ≤
      T / (Real.sqrt 2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine (integral_dist_mul_circleJacksonKernel_le hm).trans
    (div_le_div_of_nonneg_left hT.out.le (by positivity) ?_)
  rw [show Real.sqrt 2 * (m : ℝ) = Real.sqrt (2 * (m : ℝ) ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm_pos.le]]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma supModulus_nat_mul_le {E : Type*} [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Bornology.IsBounded (Set.range f)) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    supModulus f ((n : ℝ) * δ) ≤ (n : ℝ) * supModulus f δ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (supModulus_add_le hf (mul_nonneg (Nat.cast_nonneg k) hδ) hδ).trans (add_le_add ih le_rfl)

/-- **Real-scale dilation bound** for `AddCircle.supModulus`. -/
theorem supModulus_mul_le {E : Type*} [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Bornology.IsBounded (Set.range f)) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) :
    supModulus f (lam * δ) ≤ (1 + lam) * supModulus f δ := by
  set q : ℕ := ⌊lam⌋₊; have hq : (q : ℝ) ≤ lam := Nat.floor_le hlam
  have hlt : lam ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one lam).le
  exact (supModulus_mono hf (mul_le_mul_of_nonneg_right hlt hδ)).trans
    ((supModulus_nat_mul_le hf (q + 1) hδ).trans
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (supModulus_nonneg f δ)))

private lemma norm_sub_le_one_add_div_supModulus (f : C(AddCircle T, ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (x y : AddCircle T) : ‖f x - f y‖ ≤ (1 + dist x y / δ) * supModulus f δ := by
  have hbdd : Bornology.IsBounded (Set.range (⇑f)) := (isCompact_range f.continuous).isBounded
  exact (norm_sub_le_supModulus hbdd dist_nonneg le_rfl).trans ((by rw [div_mul_cancel₀ _ hδ.ne'] :
      supModulus f (dist x y) = supModulus f ((dist x y / δ) * δ)).trans_le
    (supModulus_mul_le hbdd (div_nonneg dist_nonneg hδ.le) hδ.le))

/-- **Modulus-of-continuity bound for the Jackson operator** (`1 ≤ m`, `0 < δ`). -/
theorem norm_sub_circleJacksonMean_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (f : C(AddCircle T, ℂ)) :
    ‖f - circleJacksonMean m f‖ ≤ (1 + T / (Real.sqrt 2 * (m : ℝ) * δ)) * supModulus f δ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [ContinuousMap.norm_le _ (mul_nonneg (by have := hT.out; positivity) (supModulus_nonneg f δ))]
  intro x
  have hconst : circleConv (circleJacksonKernel (T := T) m) (fun _ ↦ f x) x = f x := by
    rw [circleConv_const, integral_circleJacksonKernel hm, one_smul]
  have hsub := congr_fun (circleConv_sub_right_of_continuous_left
    (continuous_circleJacksonKernel m) (integrable_const (f x))
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))) x
  rw [Pi.sub_apply, hconst, circleConv_apply] at hsub
  rw [show (f - circleJacksonMean m f) x =
    ∫ u : AddCircle T, circleJacksonKernel m u • (f x - f (x - u)) ∂haarAddCircle by
      simpa only [sub_apply, coe_circleJacksonMean, Pi.sub_apply] using hsub.symm]
  have hJ_int : Integrable (fun u : AddCircle T ↦ (circleJacksonKernel m u).re)
      haarAddCircle := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h1_int : Integrable (fun u : AddCircle T ↦ dist u 0 * (circleJacksonKernel m u).re)
      haarAddCircle := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hdom : Integrable (fun u : AddCircle T ↦
      ((circleJacksonKernel m u).re + δ⁻¹ * (dist u 0 * (circleJacksonKernel m u).re)) *
        supModulus f δ) haarAddCircle :=
    (hJ_int.add (h1_int.const_mul δ⁻¹)).mul_const (supModulus f δ)
  refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun u ↦ ?_)).trans ?_
  · rw [norm_smul, norm_circleJacksonKernel]
    have hmod := norm_sub_le_one_add_div_supModulus f hδ x (x - u)
    rw [show dist x (x - u) = dist u 0 by simp [dist_eq_norm]] at hmod
    exact (mul_le_mul_of_nonneg_left hmod (circleJacksonKernel_re_nonneg m u)).trans_eq
      (by rw [div_eq_inv_mul]; ring)
  · rw [integral_mul_const, integral_add hJ_int (h1_int.const_mul δ⁻¹),
      integral_re_circleJacksonKernel hm, integral_const_mul]
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_dist_mul_circleJacksonKernel_le_sqrt_two hm) (inv_nonneg.mpr hδ.le)))
      (supModulus_nonneg f δ)).trans_eq ?_; congr 1; field_simp [hδ.ne', hm_pos.ne']

/-- Specialization of `norm_sub_circleJacksonMean_le` at `δ = T / m`. -/
theorem norm_sub_circleJacksonMean_le_div {m : ℕ} (hm : 1 ≤ m) (f : C(AddCircle T, ℂ)) :
    ‖f - circleJacksonMean m f‖ ≤ (1 + 1 / Real.sqrt 2) * supModulus f (T / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hT_pos := hT.out
  refine (norm_sub_circleJacksonMean_le hm (div_pos hT_pos hm_pos) f).trans_eq ?_
  congr 1; field_simp [hT_pos.ne', hm_pos.ne']

/-- **Jackson's Direct Theorem** for uniform trigonometric approximation on `AddCircle T`. -/
theorem bestTrigError_le_supModulus (N : ℕ) (f : C(AddCircle T, ℂ)) :
    bestTrigError N f ≤ (1 + 1 / Real.sqrt 2) * supModulus f (2 * T / ((N : ℝ) + 1)) := by
  set m : ℕ := N / 2 + 1; have hm : 1 ≤ m := Nat.le_add_left 1 (N / 2)
  have hmem : circleJacksonMean m f ∈ trigPolySubspace T N :=
    trigPolySubspace_mono (by omega : 2 * m - 2 ≤ N) (circleJacksonMean_mem_trigPolySubspace hm f)
  have h2m : (N : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (show N + 1 ≤ 2 * m by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hscale : T / (m : ℝ) ≤ 2 * T / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ hm_pos (by positivity)]; nlinarith [hT.out]
  exact (bestTrigError_le_norm_sub f hmem).trans ((norm_sub_circleJacksonMean_le_div hm f).trans
    (mul_le_mul_of_nonneg_left
      (supModulus_mono (isCompact_range f.continuous).isBounded hscale) (by positivity)))

/-- **Lipschitz Jackson bound** on `AddCircle T` for all `N : ℕ`. -/
theorem bestTrigError_le_of_lipschitzWith (N : ℕ) {K : ℝ≥0}
    {f : C(AddCircle T, ℂ)} (hf : LipschitzWith K f) :
    bestTrigError N f ≤ (2 + Real.sqrt 2) * T * (K : ℝ) / ((N : ℝ) + 1) := by
  have hT_pos := hT.out
  have hmod : supModulus f (2 * T / ((N : ℝ) + 1)) ≤ (K : ℝ) * (2 * T / ((N : ℝ) + 1)) := by
    simpa only [Real.rpow_one] using
      supModulus_le_of_norm_sub_le_mul_dist_rpow zero_le_one K.coe_nonneg
        (fun x y ↦ by simpa only [dist_eq_norm, Real.rpow_one] using hf.dist_le_mul x y)
        (by positivity)
  refine (bestTrigError_le_supModulus N f).trans
    ((mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrt : (1 + 1 / Real.sqrt 2) * 2 = 2 + Real.sqrt 2 := mul_left_cancel₀ hs2 (by
    calc Real.sqrt 2 * ((1 + 1 / Real.sqrt 2) * 2) = 2 * Real.sqrt 2 + 2 := by field_simp [hs2]
      _ = Real.sqrt 2 * (2 + Real.sqrt 2) := by linear_combination -(Real.sq_sqrt two_pos.le))
  rw [show (1 + 1 / Real.sqrt 2) * ((K : ℝ) * (2 * T / ((N : ℝ) + 1))) =
    ((1 + 1 / Real.sqrt 2) * 2) * T * (K : ℝ) / ((N : ℝ) + 1) by ring, hsqrt]

end MomentsAndDirect

end AddCircle
