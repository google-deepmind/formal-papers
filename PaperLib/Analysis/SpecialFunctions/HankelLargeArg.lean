module

public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics

/-!
# Large-Argument Hankel Asymptotics of Bessel Functions

Exact Watson integral representation and full large-argument Hankel asymptotic expansion of
`Real.besselJ ν x` for all orders `-1 / 2 < ν` and positive arguments `0 < x`, with smooth
all-order `x`-derivative remainder bounds:

1. **Complex Hankel amplitude (Watson integral)**: `Complex.hankelAmplitude ν x`, integrability
   on `(0, ∞)` for `-1 / 2 < ν` and `0 < x`, and exact half-integer evaluations at `ν = 1 / 2`
   and `ν = 3 / 2`.
2. **Exact Watson representation of `Real.besselJ ν x`**: proved from Poisson's integral
   `Real.besselJ_eq_poisson_integral` by Cauchy contour deformation on `[-a, a] × [0, R]` as
   `a → 1⁻` and `R → ∞` (using `Re (1 - z ^ 2) > 0` on `(-1, 1) × (0, ∞)` to avoid branch cuts).
3. **Full asymptotic expansion and all-order `x`-derivative bounds**: binomial Taylor expansion
   of `(1 + I * y)^α` on `y ≥ 0`, term-by-term Gamma identification with `Real.hankelCoeff ν k`,
   `ContDiffOn ℝ ∞ (Complex.hankelAmplitude ν) (Ioi 0)`, `O(x^{-(M + β)})` remainder bounds for
   every `M, β : ℕ` on `x ≥ 1`, and `|J_ν(x) - hankelCosApprox ν N x| ≤ C * x^{-(2 N + 1 / 2)}`.

## Main declarations

* `Complex.hankelAmplitude`, `Complex.HankelAmplitudeIntegrable`,
  `Complex.hankelAmplitudeIntegrable_of_pos`, `Complex.not_hankelAmplitudeIntegrable_neg_one_half`,
  `Complex.hankelAmplitude_one_half`, `Complex.hankelAmplitude_three_halves`.
* `Real.besselJ_eq_sqrt_mul_re_hankelAmplitude`,
  `Real.ofReal_besselJ_eq_hankelAmplitude_add_conj`.
* `Complex.contDiffOn_hankelAmplitude`, `Complex.exists_hankelAmplitude_sub_sum_le`,
  `Complex.exists_iteratedDeriv_hankelAmplitude_sub_sum_le`,
  `Complex.exists_iteratedDeriv_conj_hankelAmplitude_sub_sum_le`.
* `Real.exists_abs_besselJ_sub_hankelCosApprox_le`,
  `Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ComplexConjugate Interval ContDiff

namespace Complex

/-! ### Complex Hankel amplitude, integrability, and exact half-integer witnesses -/

/-- Watson's complex Hankel amplitude
`A_ν(x) = Γ(ν + 1 / 2)⁻¹ ∫_0^∞ e^{-u} u^{ν - 1 / 2} (1 + i u / (2 x))^{ν - 1 / 2} du`. -/
def hankelAmplitude (ν x : ℝ) : ℂ :=
  (Gamma ((ν : ℂ) + 1 / 2))⁻¹ *
    ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)

/-- Unfolding formula for `Complex.hankelAmplitude`. -/
theorem hankelAmplitude_def (ν x : ℝ) :
    hankelAmplitude ν x =
      (Gamma ((ν : ℂ) + 1 / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) := by rfl

/-- Integrability predicate for Watson's integral defining `Complex.hankelAmplitude ν x`. -/
def HankelAmplitudeIntegrable (ν x : ℝ) : Prop :=
  IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
    (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) (Ioi 0)

/-- Unfolding formula for `Complex.HankelAmplitudeIntegrable`. -/
theorem hankelAmplitudeIntegrable_def (ν x : ℝ) :
    HankelAmplitudeIntegrable ν x ↔
      IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) (Ioi 0) := by rfl

private lemma one_add_I_mul_mem_slitPlane (y : ℝ) : 1 + I * (y : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma one_add_I_mul_ne_zero (y : ℝ) : 1 + I * (y : ℂ) ≠ 0 :=
  slitPlane_ne_zero (one_add_I_mul_mem_slitPlane y)

private lemma norm_cpow_ofReal_eq {w : ℂ} (hw : w ≠ 0) (α : ℝ) :
    ‖w ^ (α : ℂ)‖ = ‖w‖ ^ α := by rw [norm_cpow_of_ne_zero hw]; simp

private lemma norm_one_add_I_mul_cpow_le (α y : ℝ) :
    ‖(1 + I * (y : ℂ)) ^ (α : ℂ)‖ ≤ (1 + |y|) ^ (Nat.ceil (max 0 α)) := by
  have h1 : 1 ≤ ‖1 + I * (y : ℂ)‖ := by
    simpa using abs_re_le_norm (1 + I * (y : ℂ))
  have h2 : ‖1 + I * (y : ℂ)‖ ≤ 1 + |y| := by
    simpa [norm_one, norm_mul, norm_I, norm_real, Real.norm_eq_abs] using
      norm_add_le (1 : ℂ) (I * (y : ℂ))
  rw [norm_cpow_ofReal_eq (one_add_I_mul_ne_zero y) α]
  calc ‖1 + I * (y : ℂ)‖ ^ α
      ≤ ‖1 + I * (y : ℂ)‖ ^ (max 0 α) := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right 0 α)
    _ ≤ (1 + |y|) ^ (max 0 α) := Real.rpow_le_rpow (by linarith) h2 (le_max_left 0 α)
    _ ≤ (1 + |y|) ^ ((Nat.ceil (max 0 α) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil _)
    _ = (1 + |y|) ^ (Nat.ceil (max 0 α)) := Real.rpow_natCast _ _

private lemma integrableOn_exp_neg_mul_rpow {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [add_sub_cancel_right]

private lemma integrableOn_exp_neg_mul_rpow_mul_one_add_pow {s : ℝ} (hs : -1 < s) (c : ℝ) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s * (1 + c * u) ^ n) (Ioi 0) := by
  have hsum : IntegrableOn (fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * c ^ j * (Real.exp (-u) * u ^ (s + (j : ℝ)))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦
      (integrableOn_exp_neg_mul_rpow (by linarith [j.cast_nonneg (α := ℝ)])).const_mul _
  refine hsum.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [add_comm 1 (c * u), add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, mul_pow, Real.rpow_add hu, Real.rpow_natCast]; ring

private lemma continuousOn_ofReal_cpow_Ioi (α : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ α) (Ioi 0) :=
  fun u (hu : 0 < u) ↦
    ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
      continuous_ofReal.continuousAt).continuousWithinAt

private lemma continuousOn_one_add_I_mul_div_cpow (x γ : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ)) (Ioi 0) := by
  refine fun u _ ↦ (ContinuousAt.cpow ?_ continuousAt_const ?_).continuousWithinAt
  · exact (by fun_prop : Continuous fun t : ℝ ↦ 1 + I * (t : ℂ) / (2 * (x : ℂ))).continuousAt
  · rw [show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by
      push_cast; ring]
    exact one_add_I_mul_mem_slitPlane _

/-- For `-1 / 2 < ν` and `0 < x`, Watson's Hankel amplitude integrand is integrable on `(0, ∞)`. -/
theorem hankelAmplitudeIntegrable_of_pos {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    HankelAmplitudeIntegrable ν x := by
  rw [hankelAmplitudeIntegrable_def]
  have hcont : ContinuousOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) (Ioi 0) :=
    ((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
      (continuousOn_ofReal_cpow_Ioi _)).mul
      (by simpa [show ((ν - 1 / 2 : ℝ) : ℂ) = (ν : ℂ) - 1 / 2 by push_cast; ring] using
        continuousOn_one_add_I_mul_div_cpow x (ν - 1 / 2))
  refine (integrableOn_exp_neg_mul_rpow_mul_one_add_pow (s := ν - 1 / 2) (by linarith)
    (1 / (2 * x)) (Nat.ceil (max 0 (ν - 1 / 2)))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
    show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by push_cast; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle := norm_one_add_I_mul_cpow_le (ν - 1 / 2) (u / (2 * x))
  rw [abs_of_pos (by positivity : 0 < u / (2 * x))] at hle
  exact hle.trans_eq (by rw [show u / (2 * x) = 1 / (2 * x) * u by ring])

/-- Non-vacuity witness: `HankelAmplitudeIntegrable (1 / 2) 1` holds. -/
theorem exists_hankelAmplitudeIntegrable : ∃ ν x : ℝ, HankelAmplitudeIntegrable ν x :=
  ⟨1 / 2, 1, hankelAmplitudeIntegrable_of_pos (by norm_num) one_pos⟩

/-- Non-tautology witness: `HankelAmplitudeIntegrable (-1 / 2) 1` fails (`u⁻¹` singularity). -/
theorem not_hankelAmplitudeIntegrable_neg_one_half : ¬ HankelAmplitudeIntegrable (-1 / 2) 1 := by
  intro hint
  rw [hankelAmplitudeIntegrable_def] at hint
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-1) * (1 + 1 / 2 : ℝ)⁻¹ * u ^ (-1 : ℝ))
      (Ioo 0 1) := by
    refine (hint.mono_set Ioo_subset_Ioi_self).norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _)),
      norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show (((-1 / 2 : ℝ) : ℂ) - 1 / 2) = ((-1 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hu.1.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
      show 1 + I * (u : ℂ) / (2 * ((1 : ℝ) : ℂ)) = 1 + I * ((u / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_ofReal_eq (one_add_I_mul_ne_zero _) (-1), Real.rpow_neg_one, Real.rpow_neg_one]
    have hnorm : ‖1 + I * ((u / 2 : ℝ) : ℂ)‖ ≤ 1 + 1 / 2 := by
      calc ‖1 + I * ((u / 2 : ℝ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖I * ((u / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 1 + u / 2 := by
            rw [norm_one, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith [hu.1])]
        _ ≤ 1 + 1 / 2 := by linarith [hu.2]
    have hpos : 0 < ‖1 + I * ((u / 2 : ℝ) : ℂ)‖ := norm_pos_iff.mpr (one_add_I_mul_ne_zero _)
    have hinv : (1 + 1 / 2 : ℝ)⁻¹ ≤ ‖1 + I * ((u / 2 : ℝ) : ℂ)‖⁻¹ := inv_anti₀ hpos hnorm
    have hexp : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have hmul : Real.exp (-1) * (1 + 1 / 2 : ℝ)⁻¹ ≤
        Real.exp (-u) * ‖1 + I * ((u / 2 : ℝ) : ℂ)‖⁻¹ :=
      mul_le_mul hexp hinv (by positivity) (Real.exp_pos _).le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hu.1.le)
    linarith
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo 0 1) := by
    have hc : Real.exp (-1) * (1 + 1 / 2 : ℝ)⁻¹ ≠ 0 := by positivity
    refine IntegrableOn.congr_fun (h1.const_mul (Real.exp (-1) * (1 + 1 / 2 : ℝ)⁻¹)⁻¹)
      (fun u _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]) measurableSet_Ioo
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h2)

/-- Existential non-tautology witness for `HankelAmplitudeIntegrable`. -/
theorem exists_not_hankelAmplitudeIntegrable : ∃ ν x : ℝ, ¬ HankelAmplitudeIntegrable ν x :=
  ⟨-1 / 2, 1, not_hankelAmplitudeIntegrable_neg_one_half⟩

/-- Exact evaluation at `ν = 1 / 2`: `Complex.hankelAmplitude (1 / 2) x = 1` for all `x : ℝ`. -/
theorem hankelAmplitude_one_half (x : ℝ) : hankelAmplitude (1 / 2) x = 1 := by
  rw [hankelAmplitude_def, show ((1 / 2 : ℝ) : ℂ) + 1 / 2 = 1 by push_cast; ring,
    show ((1 / 2 : ℝ) : ℂ) - 1 / 2 = 0 by push_cast; ring, Gamma_one, inv_one, one_mul]
  simp only [cpow_zero, mul_one]
  rw [show (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) = fun u ↦ ((Real.exp (-u) : ℝ) : ℂ) from rfl,
    integral_complex_ofReal,
    show ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 by
      simpa using (Real.Gamma_eq_integral (s := 1) zero_lt_one).symm.trans Real.Gamma_one,
    ofReal_one]

/-- Exact evaluation at `ν = 3 / 2`: `Complex.hankelAmplitude (3 / 2) x = 1 + I / x`
for `x ≠ 0`. -/
theorem hankelAmplitude_three_halves {x : ℝ} (hx : x ≠ 0) :
    hankelAmplitude (3 / 2) x = 1 + I / (x : ℂ) := by
  rw [hankelAmplitude_def, show ((3 / 2 : ℝ) : ℂ) + 1 / 2 = ((1 : ℕ) : ℂ) + 1 by push_cast; ring,
    show ((3 / 2 : ℝ) : ℂ) - 1 / 2 = 1 by push_cast; ring, Gamma_nat_eq_factorial]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, cpow_one]
  have hint1 : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ)) (Ioi 0) := by
    have hR : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u) (Ioi 0) := by
      simpa using integrableOn_exp_neg_mul_rpow (s := 1) (by norm_num)
    simpa [ofReal_mul] using hR.ofReal (𝕜 := ℂ)
  have hint2 : IntegrableOn (fun u : ℝ ↦ (I / (2 * (x : ℂ))) *
      ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ 2))) (Ioi 0) := by
    have hR : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ 2) (Ioi 0) := by
      simpa using integrableOn_exp_neg_mul_rpow (s := 2) (by norm_num)
    exact IntegrableOn.congr_fun ((hR.ofReal (𝕜 := ℂ)).const_mul (I / (2 * (x : ℂ))))
      (fun u _ ↦ by simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_mul, ofReal_pow])
      measurableSet_Ioi
  have hsplit : (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ)))) = fun u : ℝ ↦
      (Real.exp (-u) : ℂ) * (u : ℂ) + (I / (2 * (x : ℂ))) *
        ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ 2)) := by ext u; ring
  rw [hsplit, integral_add hint1 hint2, integral_const_mul]
  have hI1 : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) = 1 := by
    have hR : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u = 1 := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        (Real.Gamma_eq_integral (s := 2) (by norm_num)).symm.trans (by
          rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp)
    rw [show (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ)) = fun u ↦ ((Real.exp (-u) * u : ℝ) : ℂ)
      from by ext u; rw [ofReal_mul], integral_complex_ofReal, hR, ofReal_one]
  have hI2 : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ 2) = 2 := by
    have hR : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ 2 = 2 := by
      simpa [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num] using
        (Real.Gamma_eq_integral (s := 3) (by norm_num)).symm.trans (by
          rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num)
    rw [show (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ 2) =
      fun u ↦ ((Real.exp (-u) * u ^ 2 : ℝ) : ℂ) from by ext u; rw [ofReal_mul, ofReal_pow],
      integral_complex_ofReal, hR]; norm_num
  rw [hI1, hI2]; field_simp [ofReal_ne_zero.mpr hx]

/-! ### Exact Watson integral representation via Cauchy contour deformation -/

private lemma re_one_sub_sq (z : ℂ) : (1 - z ^ 2).re = 1 - z.re ^ 2 + z.im ^ 2 := by
  rw [sub_re, one_re, sq, mul_re]; ring

private lemma re_one_sub_sq_ofReal (t : ℝ) : (1 - (t : ℂ) ^ 2).re = 1 - t ^ 2 := by
  rw [re_one_sub_sq]; simp

private lemma re_one_sub_sq_add_mul_I (a b : ℝ) :
    (1 - ((a : ℂ) + (b : ℂ) * I) ^ 2).re = 1 - a ^ 2 + b ^ 2 := by
  rw [re_one_sub_sq]; simp

private lemma im_one_sub_sq (z : ℂ) : (1 - z ^ 2).im = -(2 * z.re * z.im) := by
  rw [sub_im, one_im, sq, mul_im]; ring

private lemma differentiableOn_watsonKernel (x α : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ exp (I * (x : ℂ) * z) * (1 - z ^ 2) ^ (α : ℂ))
      {z : ℂ | 0 < (1 - z ^ 2).re} := by
  intro z hz
  have hd1 : HasDerivAt (fun w : ℂ ↦ exp (I * (x : ℂ) * w))
      (exp (I * (x : ℂ) * z) * (I * (x : ℂ))) z := by
    simpa using ((hasDerivAt_id z).const_mul (I * (x : ℂ))).cexp
  have hd2 : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (α : ℂ))
      ((α : ℂ) * (1 - z ^ 2) ^ ((α : ℂ) - 1) * (-(2 * z))) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_pow 2 z)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    exact hsub.cpow_const (mem_slitPlane_iff.mpr (Or.inl hz))
  exact (hd1.mul hd2).differentiableAt.differentiableWithinAt

private lemma watson_rect_limit_a {x α R : ℝ} (hα : -1 < α) (hR : 0 < R) :
    let F : ℂ → ℂ := fun z ↦ exp (I * (x : ℂ) * z) * (1 - z ^ 2) ^ (α : ℂ)
    (∫ t in (-1 : ℝ)..1, F (t : ℂ)) =
      (∫ t in (-1 : ℝ)..1, F ((t : ℂ) + (R : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..R, F (1 + (y : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..R, F (-1 + (y : ℂ) * I)) := by
  intro F
  let a : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ha_bounds : ∀ n : ℕ, 1 / 2 ≤ a n ∧ a n < 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_tend : Tendsto a atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hrect : ∀ n : ℕ, (∫ t in (-a n)..(a n), F (t : ℂ)) =
      (∫ t in (-a n)..(a n), F ((t : ℂ) + (R : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..R, F ((a n : ℂ) + (y : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..R, F (-(a n : ℂ) + (y : ℂ) * I)) := fun n ↦ by
    have hsub : [[-a n, a n]] ×ℂ [[(0 : ℝ), R]] ⊆ {z : ℂ | 0 < (1 - z ^ 2).re} := by
      intro z hz
      have hre : z.re ∈ Icc (-a n) (a n) := by
        simpa [uIcc_of_le (show -a n ≤ a n by linarith [(ha_bounds n).1])] using hz.1
      rw [mem_ofPred_eq, re_one_sub_sq]
      have hsq : z.re ^ 2 ≤ (a n) ^ 2 := by
        nlinarith [hre.1, hre.2, (ha_bounds n).1]
      nlinarith [(ha_bounds n).1, (ha_bounds n).2, sq_nonneg z.im]
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-a n : ℝ) : ℂ) ((a n : ℂ) + (R : ℂ) * I)
      ((differentiableOn_watsonKernel x α).mono (by simpa using hsub))
    simp only [ofReal_re, ofReal_im, neg_re, neg_im, add_re, add_im, mul_re, mul_im, I_re, I_im,
      mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_add, neg_zero, ofReal_zero,
      smul_eq_mul, ofReal_neg] at hc
    linear_combination hc
  have hbase_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ α) (Ioc (-1) 1) := by
    have hP := Real.intervalIntegrable_poissonBesselJ (ν := α + 1 / 2) (by linarith) (x := 0)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hP
    simpa [add_sub_cancel_right] using hP
  have hbot : Tendsto (fun n : ℕ ↦ ∫ t in (-a n)..(a n), F (t : ℂ)) atTop
      (𝓝 (∫ t in (-1 : ℝ)..1, F (t : ℂ))) := by
    have hrewrite : ∀ n : ℕ, (∫ t in (-a n)..(a n), F (t : ℂ)) =
        ∫ t in Ioc (-1 : ℝ) 1, (Ioc (-a n) (a n)).indicator (fun s : ℝ ↦ F (s : ℂ)) t := fun n ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [(ha_bounds n).1]),
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc (by linarith [(ha_bounds n).2]) (ha_bounds n).2.le)]
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ (1 - t ^ 2) ^ α)
      (fun n ↦ ?_) hbase_int (fun n ↦ ?_) ?_
    · have hcont_sub : ContinuousOn (fun s : ℝ ↦ F (s : ℂ)) (Ioo (-a n) (a n)) :=
        (differentiableOn_watsonKernel x α).continuousOn.comp continuous_ofReal.continuousOn
          fun t ht ↦ by
            rw [mem_ofPred_eq, re_one_sub_sq_ofReal]
            nlinarith [ht.1, ht.2, (ha_bounds n).2]
      have hae : AEStronglyMeasurable (fun s : ℝ ↦ F (s : ℂ))
          (volume.restrict (Ioc (-a n) (a n))) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hcont_sub.aestronglyMeasurable measurableSet_Ioo
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc (by linarith [(ha_bounds n).2]) (ha_bounds n).2.le)]
      exact hae
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hmem : t ∈ Ioc (-a n) (a n)
      · rw [indicator_of_mem hmem]
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2, (ha_bounds n).2]
        dsimp only [F]
        rw [norm_mul, Complex.norm_exp, show (I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero,
          one_mul, show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_cpow hpos.le, norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      · rw [indicator_of_notMem hmem, norm_zero]
        exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) α
    · have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with t ht ht1
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hev : ∀ᶠ n in atTop, t ∈ Ioc (-a n) (a n) := by
        filter_upwards [ha_tend.eventually (Ioi_mem_nhds ht_lt),
          ha_tend.eventually (Ioi_mem_nhds (by linarith [ht.1] : -t < 1))] with n h1 h2
        exact ⟨by linarith, h1.le⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  have htop : Tendsto (fun n : ℕ ↦ ∫ t in (-a n)..(a n), F ((t : ℂ) + (R : ℂ) * I)) atTop
      (𝓝 (∫ t in (-1 : ℝ)..1, F ((t : ℂ) + (R : ℂ) * I))) := by
    let g : ℝ → ℂ := fun t ↦ F ((t : ℂ) + (R : ℂ) * I)
    have hcont : ContinuousOn g (Icc (-1) 1) :=
      (differentiableOn_watsonKernel x α).continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn fun t ht ↦ by
          rw [mem_ofPred_eq, re_one_sub_sq_add_mul_I]; nlinarith [ht.1, ht.2, sq_pos_of_pos hR]
    have hcont_int : ContinuousOn (fun u : ℝ ↦ ∫ t in (-u)..u, g t) (Icc 0 1) := by
      have h1 : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g t) (Icc 0 1) :=
        (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1)
          ((hcont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by norm_num) le_rfl)
            ).integrableOn_uIcc (μ := volume))).mono (by rw [uIcc_of_le zero_le_one])
      have h2 : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..(-u), g t) (Icc 0 1) := by
        have h2' := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := -1)
          ((hcont.mono (by
            rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)]
            exact Icc_subset_Icc le_rfl (by norm_num))).integrableOn_uIcc (μ := volume))
        exact h2'.comp continuous_neg.continuousOn fun u hu ↦ by
          rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      refine (h1.sub h2).congr fun u hu ↦ ?_
      have hi1 : IntervalIntegrable g volume (-u) 0 :=
        (hcont.mono (by
          rw [uIcc_of_le (by linarith [hu.1])]
          exact Icc_subset_Icc (by linarith [hu.2]) (by norm_num))).intervalIntegrable
      have hi2 : IntervalIntegrable g volume 0 u :=
        (hcont.mono (by
          rw [uIcc_of_le hu.1]; exact Icc_subset_Icc (by norm_num) hu.2)).intervalIntegrable
      dsimp only [Pi.sub_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_symm 0 (-u)]; ring
    have hcomp := (hcont_int.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Eventually.of_forall fun n ↦ ⟨by linarith [(ha_bounds n).1], (ha_bounds n).2.le⟩))
    exact hcomp.congr fun n ↦ rfl
  have hvert : ∀ s : ℝ, |s| = 1 → Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..R,
      F ((s * a n : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y in (0 : ℝ)..R, F ((s : ℂ) + (y : ℂ) * I))) := fun s hs ↦ by
    simp_rw [intervalIntegral.integral_of_le hR.le]
    let B : ℝ → ℝ := fun y ↦ Real.exp (|x| * R) * max ((2 + R ^ 2) ^ α) (y ^ α)
    have hB_int : IntegrableOn B (Ioc 0 R) := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ (2 + R ^ 2) ^ α) (Ioc 0 R) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h2 : IntegrableOn (fun y : ℝ ↦ y ^ α) (Ioc 0 R) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
          (intervalIntegral.intervalIntegrable_rpow' hα)
      exact (h1.sup h2).const_mul _
    refine tendsto_integral_of_dominated_convergence B (fun n ↦ ?_) hB_int (fun n ↦ ?_) ?_
    · have hcont_v : ContinuousOn (fun y : ℝ ↦ F ((s * a n : ℂ) + (y : ℂ) * I)) (Ioo 0 R) :=
        (differentiableOn_watsonKernel x α).continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy ↦ by
            have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
            rw [mem_ofPred_eq, ← ofReal_mul, re_one_sub_sq_add_mul_I]
            nlinarith [(ha_bounds n).1, (ha_bounds n).2, sq_pos_of_pos hy.1, hsq,
              show (s * a n) ^ 2 = s ^ 2 * a n ^ 2 by ring]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont_v.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      dsimp only [F, B]
      have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hw : 1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2 ≠ 0 := fun h0 ↦ by
        have hre := congrArg re h0
        rw [← ofReal_mul, re_one_sub_sq_add_mul_I, zero_re] at hre
        nlinarith [(ha_bounds n).1, (ha_bounds n).2, sq_pos_of_pos hy.1, hsq,
          show (s * a n) ^ 2 = s ^ 2 * a n ^ 2 by ring]
      have hre_exp : (I * (x : ℂ) * ((s * a n : ℂ) + (y : ℂ) * I)).re = -(x * y) := by simp
      rw [norm_mul, Complex.norm_exp, norm_cpow_ofReal_eq hw α, hre_exp]
      refine mul_le_mul (Real.exp_le_exp.mpr (by
        have := neg_abs_le (x * y); rw [abs_mul, abs_of_pos hy.1] at this
        nlinarith [hy.2, abs_nonneg x])) ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.exp_pos _).le
      have hlo : y ≤ ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ := by
        have him : |(1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2).im| = 2 * a n * y := by
          rw [im_one_sub_sq]; simp [abs_mul, hs,
            abs_of_pos (by linarith [(ha_bounds n).1] : 0 < a n), abs_of_pos hy.1]
        calc y = 2 * (1 / 2) * y := by ring
          _ ≤ 2 * a n * y := by nlinarith [(ha_bounds n).1, hy.1]
          _ = |(1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2).im| := him.symm
          _ ≤ ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ := abs_im_le_norm _
      have hhi : ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ ≤ 2 + R ^ 2 := by
        calc ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ := norm_sub_le _ _
          _ = 1 + (a n ^ 2 + y ^ 2) := by
              rw [norm_one, norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
              nlinarith [hsq]
          _ ≤ 2 + R ^ 2 := by nlinarith [(ha_bounds n).1, (ha_bounds n).2, hy.1, hy.2]
      rcases le_or_gt 0 α with hα0 | hα0
      · exact (Real.rpow_le_rpow (norm_nonneg _) hhi hα0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hy.1 hlo hα0.le).trans (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hcont_z : ContinuousAt F ((s : ℂ) + (y : ℂ) * I) :=
        ((differentiableOn_watsonKernel x α).continuousOn.continuousAt
          ((isOpen_lt continuous_const (continuous_re.comp
            (continuous_const.sub (continuous_pow 2)))).mem_nhds (by
              change 0 < (1 - ((s : ℂ) + (y : ℂ) * I) ^ 2).re
              rw [re_one_sub_sq]; simp; nlinarith [sq_pos_of_pos hy.1, hsq])))
      exact hcont_z.tendsto.comp (by
        simpa using ((continuous_const.mul continuous_ofReal).tendsto 1 |>.comp ha_tend).add
          (tendsto_const_nhds (x := (y : ℂ) * I)))
  have hv1 := hvert 1 (by simp)
  have hvm1 := hvert (-1) (by simp)
  simp only [one_mul, neg_mul, ofReal_one, ofReal_neg] at hv1 hvm1
  have hvm1' : Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..R, F (-(a n : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y in (0 : ℝ)..R, F (-1 + (y : ℂ) * I))) := hvm1
  have hrhs := (htop.sub (hv1.const_mul I)).add (hvm1'.const_mul I)
  exact tendsto_nhds_unique hbot (hrhs.congr fun n ↦ (hrect n).symm)

private lemma integrableOn_watson_vert {x α : ℝ} (hx : 0 < x) (hα : -1 < α) (s : ℝ) (hs : |s| = 1) :
    IntegrableOn (fun y : ℝ ↦ exp (I * (x : ℂ) * ((s : ℂ) + (y : ℂ) * I)) *
      (1 - ((s : ℂ) + (y : ℂ) * I) ^ 2) ^ (α : ℂ)) (Ioi 0) := by
  have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hcont : ContinuousOn (fun y : ℝ ↦ exp (I * (x : ℂ) * ((s : ℂ) + (y : ℂ) * I)) *
      (1 - ((s : ℂ) + (y : ℂ) * I) ^ 2) ^ (α : ℂ)) (Ioi 0) :=
    (differentiableOn_watsonKernel x α).continuousOn.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun y hy ↦ by
        rw [mem_ofPred_eq, re_one_sub_sq_add_mul_I]; nlinarith [sq_pos_of_pos hy.out, hsq]
  have hdom : IntegrableOn (fun y : ℝ ↦ (2 : ℝ) ^ α *
      (Real.exp (-(x * y)) * (x * y) ^ α * (1 + (1 / (2 * x)) * (x * y)) ^
        (Nat.ceil (max 0 α))) * x ^ (-α)) (Ioi 0) := by
    have hbase := integrableOn_exp_neg_mul_rpow_mul_one_add_pow hα (1 / (2 * x))
      (Nat.ceil (max 0 α))
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦
      Real.exp (-u) * u ^ α * (1 + 1 / (2 * x) * u) ^ (Nat.ceil (max 0 α))) 0 hx).mpr
        (by simpa using hbase)
    exact (hcomp.const_mul ((2 : ℝ) ^ α)).mul_const (x ^ (-α))
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hfac : 1 - ((s : ℂ) + (y : ℂ) * I) ^ 2 =
      ((2 * y : ℝ) : ℂ) * (-I * (s : ℂ)) * (1 + I * ((s * y / 2 : ℝ) : ℂ)) := by
    have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
    push_cast
    calc 1 - ((s : ℂ) + (y : ℂ) * I) ^ 2
        = (1 - (s : ℂ) ^ 2) - 2 * (s : ℂ) * (y : ℂ) * I - (y : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (0 : ℂ) - 2 * (s : ℂ) * (y : ℂ) * I + (y : ℂ) ^ 2 := by rw [hsC, I_sq]; ring
      _ = 2 * (y : ℂ) * (-I * (s : ℂ)) * (1 + I * ((s : ℂ) * (y : ℂ) / 2)) := by
          ring_nf; rw [I_sq, hsC]; ring
  have hne : 1 - ((s : ℂ) + (y : ℂ) * I) ^ 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; rw [re_one_sub_sq_add_mul_I, zero_re] at hre
    nlinarith [sq_pos_of_pos hy, hsq]
  have hre_exp : (I * (x : ℂ) * ((s : ℂ) + (y : ℂ) * I)).re = -(x * y) := by simp
  rw [norm_mul, Complex.norm_exp, norm_cpow_ofReal_eq hne α, hre_exp,
    hfac, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs, hs, mul_one,
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow two_pos.le hy.le]
  have hcp := norm_one_add_I_mul_cpow_le α (s * y / 2)
  rw [norm_cpow_ofReal_eq (one_add_I_mul_ne_zero _) α, abs_div, abs_mul, hs, one_mul,
    abs_of_pos hy, abs_of_pos two_pos] at hcp
  have hxy : (x * y) ^ α * x ^ (-α) = y ^ α := by
    rw [Real.mul_rpow hx.le hy.le, mul_right_comm, ← Real.rpow_add hx, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have h12 : 1 / (2 * x) * (x * y) = y / 2 := by field_simp [hx.ne']
  rw [h12]
  calc Real.exp (-(x * y)) * (2 ^ α * y ^ α * ‖1 + I * ((s * y / 2 : ℝ) : ℂ)‖ ^ α)
      ≤ Real.exp (-(x * y)) * (2 ^ α * y ^ α * (1 + y / 2) ^ (Nat.ceil (max 0 α))) := by
        gcongr
    _ = 2 ^ α * (Real.exp (-(x * y)) * (x * y) ^ α * (1 + y / 2) ^ (Nat.ceil (max 0 α))) *
          x ^ (-α) := by
        linear_combination 2 ^ α * Real.exp (-(x * y)) *
          (1 + y / 2) ^ (Nat.ceil (max 0 α)) * hxy.symm

private lemma watson_contour_identity {x α : ℝ} (hx : 0 < x) (hα : -1 < α) :
    let F : ℂ → ℂ := fun z ↦ exp (I * (x : ℂ) * z) * (1 - z ^ 2) ^ (α : ℂ)
    (∫ t in (-1 : ℝ)..1, F (t : ℂ)) =
      -I * (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I)) +
        I * (∫ y in Ioi (0 : ℝ), F (-1 + (y : ℂ) * I)) := by
  intro F
  have htop : Tendsto (fun R : ℝ ↦ ∫ t in (-1 : ℝ)..1, F ((t : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set N : ℕ := Nat.ceil (max 0 α)
    have hdecay : Tendsto (fun R : ℝ ↦ (2 * 5 ^ N / x ^ (2 * N)) *
        ((x * R) ^ (2 * N) * Real.exp (-(x * R)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u ^ (2 * N) * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * N)
      simpa using (h0.comp (tendsto_id.const_mul_atTop hx)).const_mul (2 * 5 ^ N / x ^ (2 * N))
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hbound : ∀ t ∈ uIoc (-1 : ℝ) 1, ‖F ((t : ℂ) + (R : ℂ) * I)‖ ≤
        Real.exp (-(x * R)) * (5 * R ^ 2) ^ N := fun t ht ↦ by
      rw [uIoc_of_le (by norm_num)] at ht
      have hre : R ^ 2 ≤ (1 - ((t : ℂ) + (R : ℂ) * I) ^ 2).re := by
        rw [re_one_sub_sq_add_mul_I]; nlinarith [ht.1, ht.2]
      have hlo : 1 ≤ ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ := by
        calc (1 : ℝ) ≤ R ^ 2 := by nlinarith
          _ ≤ (1 - ((t : ℂ) + (R : ℂ) * I) ^ 2).re := hre
          _ ≤ |(1 - ((t : ℂ) + (R : ℂ) * I) ^ 2).re| := le_abs_self _
          _ ≤ ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ := abs_re_le_norm _
      have hhi : ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ ≤ 5 * R ^ 2 := by
        calc ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖((t : ℂ) + (R : ℂ) * I) ^ 2‖ := norm_sub_le _ _
          _ = 1 + (t ^ 2 + R ^ 2) := by
              rw [norm_one, norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
          _ ≤ 5 * R ^ 2 := by nlinarith [ht.1, ht.2]
      have hne : 1 - ((t : ℂ) + (R : ℂ) * I) ^ 2 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlo; linarith
      have hre_exp : (I * (x : ℂ) * ((t : ℂ) + (R : ℂ) * I)).re = -(x * R) := by simp
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, norm_cpow_ofReal_eq hne α, hre_exp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ ^ α
          ≤ ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ ^ (max 0 α) :=
            Real.rpow_le_rpow_of_exponent_le hlo (le_max_right 0 α)
        _ ≤ (5 * R ^ 2) ^ (max 0 α) := Real.rpow_le_rpow (by linarith) hhi (le_max_left 0 α)
        _ ≤ (5 * R ^ 2) ^ ((N : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) (Nat.le_ceil _)
        _ = (5 * R ^ 2) ^ N := Real.rpow_natCast _ _
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [show |1 - (-1 : ℝ)| = 2 by norm_num] at hint_le
    refine hint_le.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul]; field_simp [hx.ne']
  have hv1 := intervalIntegral_tendsto_integral_Ioi 0
    (by simpa using integrableOn_watson_vert hx hα 1 (by simp)) tendsto_id
  have hvm1 := intervalIntegral_tendsto_integral_Ioi 0
    (by simpa using integrableOn_watson_vert hx hα (-1) (by simp)) tendsto_id
  have hrhs : Tendsto (fun R : ℝ ↦ (∫ t in (-1 : ℝ)..1, F ((t : ℂ) + (R : ℂ) * I)) -
      I * (∫ y in (0 : ℝ)..R, F (1 + (y : ℂ) * I)) +
      I * (∫ y in (0 : ℝ)..R, F (-1 + (y : ℂ) * I))) atTop
      (𝓝 (-I * (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I)) +
        I * (∫ y in Ioi (0 : ℝ), F (-1 + (y : ℂ) * I)))) := by
    simpa [neg_mul] using (htop.sub (hv1.const_mul I)).add (hvm1.const_mul I)
  exact tendsto_nhds_unique tendsto_const_nhds
    (hrhs.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ (watson_rect_limit_a hα hR).symm))

private lemma cpow_neg_I_mul_one_add_I_mul {y : ℝ} (hy : 0 < y) (α : ℝ) :
    (1 - (1 + (y : ℂ) * I) ^ 2) ^ (α : ℂ) =
      ((2 * y : ℝ) : ℂ) ^ (α : ℂ) * exp (-(I * ((Real.pi / 2 : ℝ) : ℂ) * (α : ℂ))) *
        (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ) := by
  have hw2 : 1 + I * ((y / 2 : ℝ) : ℂ) ≠ 0 := one_add_I_mul_ne_zero (y / 2)
  have hfac : 1 - (1 + (y : ℂ) * I) ^ 2 =
      ((2 * y : ℝ) : ℂ) * ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ))) := by
    push_cast; ring
  have harg1 : arg (-I) = -(Real.pi / 2) := arg_neg_I
  have harg2_nonneg : 0 ≤ arg (1 + I * ((y / 2 : ℝ) : ℂ)) :=
    arg_nonneg_iff.mpr (by simpa using (half_pos hy).le)
  have harg2_lt : arg (1 + I * ((y / 2 : ℝ) : ℂ)) < Real.pi / 2 :=
    arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  have hmul_cpow : ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ))) ^ (α : ℂ) =
      (-I) ^ (α : ℂ) * (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ) := by
    have h1 : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    have hlo : -Real.pi < arg (-I) + arg (1 + I * ((y / 2 : ℝ) : ℂ)) := by
      rw [harg1]; linarith [Real.pi_pos, harg2_nonneg]
    have hhi : arg (-I) + arg (1 + I * ((y / 2 : ℝ) : ℂ)) ≤ Real.pi := by
      rw [harg1]; linarith [Real.pi_pos, harg2_lt]
    have hlog := log_mul h1 hw2 ⟨hlo, hhi⟩
    rw [cpow_def_of_ne_zero (mul_ne_zero h1 hw2), hlog, add_mul, exp_add,
      cpow_def_of_ne_zero h1, cpow_def_of_ne_zero hw2]
  have hnegI : (-I) ^ (α : ℂ) = exp (-(I * ((Real.pi / 2 : ℝ) : ℂ) * (α : ℂ))) := by
    have h1 : (-I : ℂ) = exp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) := by
      rw [exp_neg, show I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℂ) * I) by push_cast; ring,
        exp_pi_div_two_mul_I, inv_I]
    have him : (-(I * ((Real.pi / 2 : ℝ) : ℂ))).im = -(Real.pi / 2) := by simp
    conv_lhs => rw [h1, cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
    congr 1; ring
  have hmul2 : ((2 * y : ℝ) : ℂ) ^ (α : ℂ) *
      ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ))) ^ (α : ℂ) =
      (((2 * y : ℝ) : ℂ) * ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ)))) ^ (α : ℂ) := by
    have hr : (0 : ℝ) < 2 * y := by positivity
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
      cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw2),
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne')
        (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw2)),
      ← exp_add, ← add_mul, ← ofReal_log hr.le,
      ← log_mul_ofReal (2 * y) hr _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw2),
      ofReal_mul, ofReal_ofNat]
    congr 1; rw [mul_comm (-I * (1 + I * ((y / 2 : ℝ) : ℂ)))]
  rw [hfac, ← hmul2, hmul_cpow, hnegI, ← mul_assoc]

/-- **Exact Watson integral representation of `Real.besselJ ν x`** for `-1 / 2 < ν` and `0 < x`:
`J_ν(x) = √(2 / (π x)) * Re (exp (i (x - ν π / 2 - π / 4)) * A_ν(x))`. -/
theorem _root_.Real.besselJ_eq_sqrt_mul_re_hankelAmplitude
    {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    Real.besselJ ν x = Real.sqrt (2 / (Real.pi * x)) *
      (exp (I * (Real.hankelPhase ν x : ℂ)) * hankelAmplitude ν x).re := by
  set α : ℝ := ν - 1 / 2
  have hα : -1 < α := by dsimp [α]; linarith
  let F : ℂ → ℂ := fun z ↦ exp (I * (x : ℂ) * z) * (1 - z ^ 2) ^ (α : ℂ)
  have hcont := watson_contour_identity hx hα
  have hconj : ∀ y : ℝ, 0 < y → F (-1 + (y : ℂ) * I) = conj (F (1 + (y : ℂ) * I)) := fun y hy ↦ by
    dsimp only [F]
    rw [map_mul, ← exp_conj,
      show conj (I * (x : ℂ) * (1 + (y : ℂ) * I)) = I * (x : ℂ) * (-1 + (y : ℂ) * I) by
        simp; ring]
    congr 1
    have hre : 0 < (1 - (1 + (y : ℂ) * I) ^ 2).re := by
      have h1 : (1 - (((1 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 - 1 ^ 2 + y ^ 2 :=
        re_one_sub_sq_add_mul_I 1 y
      rw [ofReal_one] at h1; rw [h1]; nlinarith [sq_pos_of_pos hy]
    have harg : arg (1 - (1 + (y : ℂ) * I) ^ 2) ≠ Real.pi :=
      (arg_lt_pi_div_two_iff.mpr (Or.inl hre)).trans (by linarith [Real.pi_pos]) |>.ne
    rw [show 1 - (-1 + (y : ℂ) * I) ^ 2 = conj (1 - (1 + (y : ℂ) * I) ^ 2) by
      simp [sq]; ring, conj_cpow _ _ harg, conj_ofReal]
  have hconj_int : ∫ y in Ioi (0 : ℝ), F (-1 + (y : ℂ) * I) =
      conj (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I)) := by
    rw [← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hconj y hy
  have hre_rhs : (-I * (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I)) +
      I * (∫ y in Ioi (0 : ℝ), F (-1 + (y : ℂ) * I))).re =
      2 * (-I * (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I))).re := by
    rw [hconj_int, show I * conj (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I)) =
      conj (-I * (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I))) by simp]
    simp; ring
  have hre_lhs : (∫ t in (-1 : ℝ)..1, F (t : ℂ)).re =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * Real.cos (x * t) := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ F (t : ℂ)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hP := Real.intervalIntegrable_poissonBesselJ (ν := ν) hν (x := 0)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hP
      have hae : AEStronglyMeasurable (fun t : ℝ ↦ F (t : ℂ)) (volume.restrict (Ioc (-1) 1)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ((differentiableOn_watsonKernel x α).continuousOn.comp continuous_ofReal.continuousOn
          fun t ht ↦ by rw [mem_ofPred_eq, re_one_sub_sq_ofReal]; nlinarith [ht.1, ht.2]
          ).aestronglyMeasurable measurableSet_Ioo
      refine (by simpa [α] using hP : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ α) (Ioc (-1) 1)).mono'
        hae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases h1 : t = 1
      · subst h1; simp [F]
      · have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_of_le_of_ne ht.2 h1]
        dsimp only [F]
        rw [norm_mul, Complex.norm_exp, show (I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero,
          one_mul, show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_cpow hpos.le, norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have hre_comm : (∫ t in (-1 : ℝ)..1, F (t : ℂ)).re =
        ∫ t in (-1 : ℝ)..1, (F (t : ℂ)).re := by
      simpa using (reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_comm]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 ht
    rw [uIoc_of_le (by norm_num)] at ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_of_le_of_ne ht.2 ht1]
    dsimp only [F]
    rw [show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hpos.le, show I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * I by push_cast; ring,
      mul_re, exp_ofReal_mul_I_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_comm]
  have hnegI_int : -I * (∫ y in Ioi (0 : ℝ), F (1 + (y : ℂ) * I)) =
      ((2 ^ α * x ^ (-(ν + 1 / 2)) : ℝ) : ℂ) * Gamma ((ν : ℂ) + 1 / 2) *
        (exp (I * (Real.hankelPhase ν x : ℂ)) * hankelAmplitude ν x) := by
    have hGne : Gamma ((ν : ℂ) + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [← integral_const_mul, hankelAmplitude_def]
    have hsimp : ∀ y : ℝ, 0 < y → -I * F (1 + (y : ℂ) * I) =
        exp (I * (Real.hankelPhase ν x : ℂ)) * ((2 : ℝ) : ℂ) ^ (α : ℂ) *
          ((Real.exp (-(x * y)) : ℂ) * ((y : ℂ) ^ (α : ℂ)) *
            (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ)) := fun y hy ↦ by
      dsimp only [F]
      rw [cpow_neg_I_mul_one_add_I_mul hy α, ofReal_mul, ofReal_mul_cpow two_pos.le]
      have hnegI : (-I : ℂ) = exp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) := by
        rw [exp_neg, show I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℂ) * I) by push_cast; ring,
          exp_pi_div_two_mul_I, inv_I]
      have hexp : -I * exp (I * (x : ℂ) * (1 + (y : ℂ) * I)) *
          exp (-(I * ((Real.pi / 2 : ℝ) : ℂ) * (α : ℂ))) =
          exp (I * (Real.hankelPhase ν x : ℂ)) * (Real.exp (-(x * y)) : ℂ) := by
        rw [hnegI, ← exp_add, ← exp_add, ofReal_exp, ← exp_add]; congr 1
        rw [Real.hankelPhase_def]; dsimp only [α]; push_cast
        linear_combination (x : ℂ) * (y : ℂ) * I_sq
      linear_combination (2 : ℂ) ^ (α : ℂ) * (y : ℂ) ^ (α : ℂ) *
        (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ) * hexp
    rw [setIntegral_congr_fun measurableSet_Ioi hsimp, integral_const_mul]
    have hchg : ∫ y in Ioi (0 : ℝ), (Real.exp (-(x * y)) : ℂ) * ((y : ℂ) ^ (α : ℂ)) *
        (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ) =
        ((x ^ (-(ν + 1 / 2)) : ℝ) : ℂ) *
          ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
            (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) := by
      have hscale := integral_comp_mul_left_Ioi (fun u : ℝ ↦
        (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) 0 hx
      rw [mul_zero, Complex.real_smul] at hscale
      have hsub : ∀ y : ℝ, 0 < y →
          (Real.exp (-(x * y)) : ℂ) * ((y : ℂ) ^ (α : ℂ)) * (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ) =
            ((x ^ (-α) : ℝ) : ℂ) * ((Real.exp (-(x * y)) : ℂ) *
              (((x * y : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
                (1 + I * ((x * y : ℝ) : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) := fun y _ ↦ by
        have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
        rw [show (ν : ℂ) - 1 / 2 = (α : ℂ) by dsimp [α]; push_cast; ring,
          ofReal_mul, ofReal_mul_cpow hx.le,
          show I * ((x : ℂ) * (y : ℂ)) / (2 * (x : ℂ)) = I * ((y / 2 : ℝ) : ℂ) by
            push_cast; field_simp [hxC],
          ← ofReal_cpow hx.le]
        have hxpow : (x ^ (-α) : ℝ) * x ^ α = 1 := by
          rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
        have hxpowC : ((x ^ (-α) : ℝ) : ℂ) * ((x ^ α : ℝ) : ℂ) = 1 := by exact_mod_cast hxpow
        linear_combination (Real.exp (-(x * y)) : ℂ) * (y : ℂ) ^ (α : ℂ) *
          (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (α : ℂ) * hxpowC.symm
      rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_const_mul, hscale, ← mul_assoc]
      congr 1
      rw [← ofReal_mul, show x ^ (-α) * x⁻¹ = x ^ (-(ν + 1 / 2)) by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; dsimp [α]; ring]
    rw [hchg, ← ofReal_cpow two_pos.le, ofReal_mul]
    linear_combination exp (I * (Real.hankelPhase ν x : ℂ)) * ((2 ^ α : ℝ) : ℂ) *
      ((x ^ (-(ν + 1 / 2)) : ℝ) : ℂ) *
      (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2)) * (mul_inv_cancel₀ hGne).symm
  rw [Real.besselJ_eq_poisson_integral hν hx, ← hre_lhs, hcont, hre_rhs, hnegI_int]
  have hG_real : Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  rw [hG_real, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hGne : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpref : (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      (2 * (2 ^ α * x ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 1 / 2))) =
      Real.sqrt (2 / (Real.pi * x)) := by
    have hx_comb : x ^ ν * x ^ (-(ν + 1 / 2)) = (x ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hx, show ν + -(ν + 1 / 2) = -(1 / 2) by ring, Real.rpow_neg hx.le]
    have h2_comb : (2 : ℝ) * (2 : ℝ) ^ α / (2 : ℝ) ^ ν = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ α = (2 : ℝ) ^ (1 + α) by
          rw [Real.rpow_add two_pos, Real.rpow_one],
        ← Real.rpow_sub two_pos]; congr 1; dsimp [α]; ring
    rw [Real.div_rpow hx.le two_pos.le, Real.sqrt_div two_pos.le,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow 2, Real.sqrt_eq_rpow x]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hx2 : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    calc x ^ ν / 2 ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
            (2 * (2 ^ α * x ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 1 / 2)))
        = (Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) *
            ((2 * 2 ^ α / 2 ^ ν) * (x ^ ν * x ^ (-(ν + 1 / 2))) / Real.sqrt Real.pi) := by ring
      _ = 1 * (2 ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ))⁻¹ / Real.sqrt Real.pi) := by
          rw [div_self hGne, h2_comb, hx_comb]
      _ = 2 ^ (1 / 2 : ℝ) / (Real.sqrt Real.pi * x ^ (1 / 2 : ℝ)) := by field_simp [hsqpi, hx2]
  linear_combination (exp (I * (Real.hankelPhase ν x : ℂ)) * hankelAmplitude ν x).re * hpref

/-- Conjugate-sum complex form of the exact Watson representation for `-1 / 2 < ν` and `0 < x`. -/
theorem _root_.Real.ofReal_besselJ_eq_hankelAmplitude_add_conj {ν x : ℝ}
    (hν : -1 / 2 < ν) (hx : 0 < x) :
    (Real.besselJ ν x : ℂ) = ((Real.sqrt (2 / (Real.pi * x)) / 2 : ℝ) : ℂ) *
      (exp (I * (Real.hankelPhase ν x : ℂ)) * hankelAmplitude ν x +
        exp (-I * (Real.hankelPhase ν x : ℂ)) * conj (hankelAmplitude ν x)) := by
  rw [Real.besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx, ofReal_mul, ofReal_div, ofReal_ofNat]
  have hconj : exp (-I * (Real.hankelPhase ν x : ℂ)) * conj (hankelAmplitude ν x) =
      conj (exp (I * (Real.hankelPhase ν x : ℂ)) * hankelAmplitude ν x) := by
    rw [map_mul, ← exp_conj]; simp
  rw [hconj, add_conj]; push_cast; ring

/-! ### Binomial Taylor expansion, smoothness, and all-order `x`-derivative bounds -/

private def binomCoeff (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => binomCoeff α k * (α - (k : ℝ)) / ((k : ℝ) + 1)

private lemma binomCoeff_succ_mul (α : ℝ) (j : ℕ) :
    binomCoeff α (j + 1) * ((j : ℝ) + 1) = α * binomCoeff (α - 1) j := by
  induction j with
  | zero => simp [binomCoeff]
  | succ j ih =>
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hstep : binomCoeff α (j + 1) = α * binomCoeff (α - 1) j / ((j : ℝ) + 1) := by
      rw [← ih, mul_div_cancel_right₀ _ hj1]
    rw [binomCoeff, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hj2, hstep, binomCoeff]; ring

private def binomPoly (α : ℝ) (M : ℕ) (y : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, (binomCoeff α k : ℂ) * (I * (y : ℂ)) ^ k

private lemma hasDerivAt_binomRem (α : ℝ) (M : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (α : ℂ) - binomPoly α M t)
      (I * (α : ℂ) * ((1 + I * (y : ℂ)) ^ (((α - 1 : ℝ) : ℂ)) - binomPoly (α - 1) (M - 1) y))
      y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (α : ℂ))
      (I * (α : ℂ) * (1 + I * (y : ℂ)) ^ (((α - 1 : ℝ) : ℂ))) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + I * (t : ℂ)) I y :=
      ((hasDerivAt_const y (1 : ℂ)).add ((ofRealCLM.hasDerivAt (x := y)).const_mul I)
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hcp := ((hasDerivAt_id (1 + I * (y : ℂ))).cpow_const (c := (α : ℂ))
      (one_add_I_mul_mem_slitPlane y)).comp y hlin
    exact hcp.congr_deriv (by rw [id_eq]; push_cast; ring)
  cases M with
  | zero =>
    simpa [binomPoly] using h1
  | succ m =>
    have h2 : HasDerivAt (fun t : ℝ ↦ binomPoly α (m + 1) t)
        (I * (α : ℂ) * binomPoly (α - 1) m y) y := by
      have hpoly : (fun t : ℝ ↦ binomPoly α (m + 1) t) = fun t : ℝ ↦
          1 + ∑ j ∈ Finset.range m, (binomCoeff α (j + 1) : ℂ) * (I * (t : ℂ)) ^ (j + 1) := by
        ext t; simp [binomPoly, Finset.sum_range_succ', binomCoeff, add_comm]
      rw [hpoly]
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
          (binomCoeff α (j + 1) : ℂ) * (I * (t : ℂ)) ^ (j + 1))
          (∑ j ∈ Finset.range m, (binomCoeff α (j + 1) : ℂ) *
            (((j : ℂ) + 1) * (I * (y : ℂ)) ^ j * I)) y := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hlin : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
          simpa using (ofRealCLM.hasDerivAt (x := y)).const_mul I
        exact ((hlin.pow (j + 1)).const_mul _).congr_deriv (by push_cast; ring)
      refine (((hasDerivAt_const y (1 : ℂ)).add hsum).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [zero_add, binomPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (binomCoeff α (j + 1) : ℂ) * ((j : ℂ) + 1) =
          (α : ℂ) * (binomCoeff (α - 1) j : ℂ) := by exact_mod_cast binomCoeff_succ_mul α j
      linear_combination I * (I * (y : ℂ)) ^ j * hc
    exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [mul_sub])

private lemma exists_norm_binomRem_le (α : ℝ) (M : ℕ) :
    ∃ C ≥ 0, ∀ y : ℝ, 0 ≤ y →
      ‖(1 + I * (y : ℂ)) ^ (α : ℂ) - binomPoly α M y‖ ≤
        C * y ^ M * (1 + y) ^ (Nat.ceil (max 0 (α - (M : ℝ)))) := by
  induction M generalizing α with
  | zero =>
    refine ⟨1, zero_le_one, fun y hy ↦ ?_⟩
    simpa [binomPoly, abs_of_nonneg hy] using norm_one_add_I_mul_cpow_le α y
  | succ m ih =>
    obtain ⟨C, hC, hbd⟩ := ih (α - 1)
    refine ⟨|α| * C, by positivity, fun y hy ↦ ?_⟩
    let f : ℝ → ℂ := fun t ↦ (1 + I * (t : ℂ)) ^ (α : ℂ) - binomPoly α (m + 1) t
    have hf0 : f 0 = 0 := by simp [f, binomPoly, Finset.sum_range_succ', binomCoeff]
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := y)
      (f := f) (f' := fun t ↦ I * (α : ℂ) *
        ((1 + I * (t : ℂ)) ^ (((α - 1 : ℝ) : ℂ)) - binomPoly (α - 1) m t))
      (C := |α| * C * y ^ m * (1 + y) ^ (Nat.ceil (max 0 (α - ((m + 1 : ℕ) : ℝ)))))
      (fun t _ ↦ (hasDerivAt_binomRem α (m + 1) t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
        have hstep := hbd t ht.1
        rw [show α - 1 - (m : ℝ) = α - ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hstep
        let E : ℕ := Nat.ceil (max 0 (α - ((m + 1 : ℕ) : ℝ)))
        have hprod : t ^ m * (1 + t) ^ E ≤ y ^ m * (1 + y) ^ E :=
          mul_le_mul (pow_le_pow_left₀ ht.1 ht.2.le m)
            (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2.le]) E)
            (pow_nonneg (by linarith [ht.1]) E) (pow_nonneg hy m)
        calc |α| * ‖(1 + I * (t : ℂ)) ^ (((α - 1 : ℝ) : ℂ)) - binomPoly (α - 1) m t‖
            ≤ |α| * (C * t ^ m * (1 + t) ^ E) := mul_le_mul_of_nonneg_left hstep (abs_nonneg α)
          _ ≤ |α| * (C * y ^ m * (1 + y) ^ E) := by
              rw [mul_assoc C, mul_assoc C]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hC) (abs_nonneg α)
          _ = |α| * C * y ^ m * (1 + y) ^ E := by ring)
      y ⟨hy, le_rfl⟩
    rw [hf0, sub_zero, sub_zero] at hmvt
    calc ‖f y‖ ≤ |α| * C * y ^ m * (1 + y) ^ (Nat.ceil (max 0 (α - ((m + 1 : ℕ) : ℝ)))) * y := hmvt
      _ = |α| * C * y ^ (m + 1) * (1 + y) ^ (Nat.ceil (max 0 (α - ((m + 1 : ℕ) : ℝ)))) := by
          rw [pow_succ]; ring

private lemma binomCoeff_mul_gamma_eq_hankelCoeff {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) :
    binomCoeff (ν - 1 / 2) k * (1 / 2 : ℝ) ^ k *
      Real.Gamma (ν + 1 / 2 + (k : ℝ)) / Real.Gamma (ν + 1 / 2) = Real.hankelCoeff ν k := by
  have hGne : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  induction k with
  | zero =>
    rw [binomCoeff, Nat.cast_zero, add_zero, pow_zero, mul_one, one_mul, div_self hGne,
      Real.hankelCoeff_zero]
  | succ k ih =>
    have hpos : 0 < ν + 1 / 2 + (k : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    rw [show ν + 1 / 2 + ((k + 1 : ℕ) : ℝ) = (ν + 1 / 2 + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne', binomCoeff, pow_succ, Real.hankelCoeff_succ, ← ih]
    field_simp [hGne, (show (k : ℝ) + 1 ≠ 0 by positivity)]
    ring

private def hankelRem (ν γ : ℝ) (M p q : ℕ) (x : ℝ) : ℂ :=
  (Gamma ((ν : ℂ) + 1 / 2))⁻¹ * (x : ℂ) ^ (-(p : ℤ)) *
    ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
        binomPoly γ M (u / (2 * x)))

private lemma integrableOn_hankelRemIntegrand {ν : ℝ} (hν : -1 / 2 < ν) (γ : ℝ)
    (M q : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
        binomPoly γ M (u / (2 * x)))) (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_binomRem_le γ M
  have hcont : ContinuousOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
        binomPoly γ M (u / (2 * x)))) (Ioi 0) := by
    have hpoly : Continuous (fun u : ℝ ↦ binomPoly γ M (u / (2 * x))) := by
      unfold binomPoly; fun_prop
    exact (((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
      (continuousOn_ofReal_cpow_Ioi _)).mul (by fun_prop)).mul
      ((continuousOn_one_add_I_mul_div_cpow x γ).sub hpoly.continuousOn)
  have hdom := (integrableOn_exp_neg_mul_rpow_mul_one_add_pow (s := ν - 1 / 2 + (q : ℝ) + (M : ℝ))
    (by linarith [q.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)]) (1 / (2 * x))
    (Nat.ceil (max 0 (γ - (M : ℝ))))).const_mul (C / (2 * x) ^ M)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
    norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hu,
    show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by push_cast; ring]
  have hstep := hbd (u / (2 * x)) (by positivity)
  calc Real.exp (-u) * u ^ (ν - 1 / 2) * u ^ q *
        ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (γ : ℂ) - binomPoly γ M (u / (2 * x))‖
      ≤ Real.exp (-u) * u ^ (ν - 1 / 2) * u ^ q *
          (C * (u / (2 * x)) ^ M * (1 + u / (2 * x)) ^ (Nat.ceil (max 0 (γ - (M : ℝ))))) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = C / (2 * x) ^ M * (Real.exp (-u) * u ^ (ν - 1 / 2 + (q : ℝ) + (M : ℝ)) *
          (1 + 1 / (2 * x) * u) ^ (Nat.ceil (max 0 (γ - (M : ℝ))))) := by
        rw [Real.rpow_add hu, Real.rpow_add hu, Real.rpow_natCast, Real.rpow_natCast, div_pow,
          show 1 / (2 * x) * u = u / (2 * x) by ring]; ring

private lemma hankelRem_zero_zero_eq {ν : ℝ} (hν : -1 / 2 < ν) (M : ℕ) {x : ℝ} (hx : 0 < x) :
    hankelRem ν (ν - 1 / 2) M 0 0 x =
      hankelAmplitude ν x -
        ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ)) := by
  rw [hankelRem, hankelAmplitude_def]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, pow_zero]
  have hA := hankelAmplitudeIntegrable_of_pos hν hx
  rw [hankelAmplitudeIntegrable_def] at hA
  have hpoly_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      binomPoly (ν - 1 / 2) M (u / (2 * x))) (Ioi 0) := by
    have hsum : IntegrableOn (fun u : ℝ ↦ ∑ k ∈ Finset.range M,
        (binomCoeff (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
          ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (u : ℂ) ^ k)) (Ioi 0) :=
      integrable_finsetSum _ fun k _ ↦ by
        have hR : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ))) (Ioi 0) :=
          integrableOn_exp_neg_mul_rpow (by linarith [k.cast_nonneg (α := ℝ)])
        refine IntegrableOn.congr_fun
          ((hR.ofReal (𝕜 := ℂ)).const_mul
            ((binomCoeff (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k))
          (fun u (hu : 0 < u) ↦ by
            simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_mul]
            rw [show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
              ← ofReal_cpow hu.le, Real.rpow_add hu, Real.rpow_natCast, ofReal_mul,
              ofReal_pow]; ring)
          measurableSet_Ioi
    refine hsum.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    rw [binomPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show I * ((u / (2 * x) : ℝ) : ℂ) = (I / (2 * (x : ℂ))) * (u : ℂ) by push_cast; ring,
      mul_pow]; ring
  have hsub : (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((ν - 1 / 2 : ℝ) : ℂ)) -
        binomPoly (ν - 1 / 2) M (u / (2 * x)))) =
      fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) -
      (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        binomPoly (ν - 1 / 2) M (u / (2 * x)) := by
    ext u; rw [show ((ν - 1 / 2 : ℝ) : ℂ) = (ν : ℂ) - 1 / 2 by push_cast; ring, mul_sub]
  rw [hsub, integral_sub hA hpoly_int, mul_sub]
  congr 1
  have hsum_eval : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      binomPoly (ν - 1 / 2) M (u / (2 * x)) =
      ∑ k ∈ Finset.range M, (binomCoeff (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
        (Real.Gamma (ν + 1 / 2 + (k : ℝ)) : ℂ) := by
    have hcongr : ∀ u ∈ Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        binomPoly (ν - 1 / 2) M (u / (2 * x)) =
        ∑ k ∈ Finset.range M, (binomCoeff (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
          ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) := fun u (hu : 0 < u) ↦ by
      rw [binomPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show I * ((u / (2 * x) : ℝ) : ℂ) = (I / (2 * (x : ℂ))) * (u : ℂ) by push_cast; ring,
        mul_pow, show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hu.le, Real.rpow_add hu, Real.rpow_natCast, ofReal_mul, ofReal_mul,
        ofReal_pow]; ring
    have hint_k : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦ (binomCoeff (ν - 1 / 2) k : ℂ) *
        (I / (2 * (x : ℂ))) ^ k *
          ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ)) (Ioi 0) := fun k ↦
      ((integrableOn_exp_neg_mul_rpow (by linarith [k.cast_nonneg (α := ℝ)])).ofReal
        (𝕜 := ℂ)).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      Real.Gamma_eq_integral (s := ν + 1 / 2 + (k : ℝ)) (by linarith [k.cast_nonneg (α := ℝ)])]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 2; ring
  rw [hsum_eval, Finset.mul_sum]
  have hG_real : Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : (Real.hankelCoeff ν k : ℂ) = (binomCoeff (ν - 1 / 2) k : ℂ) *
      (1 / 2 : ℂ) ^ k * (Real.Gamma (ν + 1 / 2 + (k : ℝ)) : ℂ) /
        (Real.Gamma (ν + 1 / 2) : ℂ) := by
    simpa [ofReal_div, ofReal_mul, ofReal_pow, ofReal_one, ofReal_ofNat] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) (binomCoeff_mul_gamma_eq_hankelCoeff hν k).symm
  have hGneC : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hxneC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [hG_real, hcoeff, zpow_neg, zpow_natCast, div_pow, mul_pow, div_pow, one_pow]
  field_simp [hGneC, pow_ne_zero k hxneC]

private lemma exists_norm_hankelRem_le {ν : ℝ} (hν : -1 / 2 < ν) (γ : ℝ) (M p q : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖hankelRem ν γ M p q x‖ ≤ C * x ^ (-((M + p : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_binomRem_le γ M
  set N : ℕ := Nat.ceil (max 0 (γ - (M : ℝ)))
  set I₀ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (ν - 1 / 2 + (q : ℝ) + (M : ℝ)) *
    (1 + u) ^ N
  have hI₀_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (ν - 1 / 2 + (q : ℝ) + (M : ℝ)) *
      (1 + u) ^ N) (Ioi 0) := by
    simpa [one_mul] using integrableOn_exp_neg_mul_rpow_mul_one_add_pow
      (s := ν - 1 / 2 + (q : ℝ) + (M : ℝ))
      (by linarith [q.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)]) 1 N
  have hI₀_nonneg : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity
  refine ⟨‖(Gamma ((ν : ℂ) + 1 / 2))⁻¹‖ * (C₀ / 2 ^ M * I₀), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rw [hankelRem, norm_mul, norm_mul, norm_zpow, norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hint_le : ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
        binomPoly γ M (u / (2 * x)))‖ ≤ C₀ / 2 ^ M * I₀ * x ^ (-(M : ℝ)) := by
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        ‖(Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (I * (u : ℂ)) ^ q *
          ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) - binomPoly γ M (u / (2 * x)))‖ ≤
        (C₀ / 2 ^ M * x ^ (-(M : ℝ))) *
          (Real.exp (-u) * u ^ (ν - 1 / 2 + (q : ℝ) + (M : ℝ)) * (1 + u) ^ N) := by
      intro u (hu : 0 < u)
      rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
        norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hu,
        show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by push_cast; ring]
      have h1 : 1 + u / (2 * x) ≤ 1 + u := by
        have : u / (2 * x) ≤ u := div_le_self hu.le (by linarith)
        linarith
      have hstep := (hbd (u / (2 * x)) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 N) (by positivity))
      calc Real.exp (-u) * u ^ (ν - 1 / 2) * u ^ q *
            ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (γ : ℂ) - binomPoly γ M (u / (2 * x))‖
          ≤ Real.exp (-u) * u ^ (ν - 1 / 2) * u ^ q *
              (C₀ * (u / (2 * x)) ^ M * (1 + u) ^ N) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (C₀ / 2 ^ M * x ^ (-(M : ℝ))) *
              (Real.exp (-u) * u ^ (ν - 1 / 2 + (q : ℝ) + (M : ℝ)) * (1 + u) ^ N) := by
            rw [Real.rpow_add hu, Real.rpow_add hu, Real.rpow_natCast, Real.rpow_natCast,
              Real.rpow_neg hx0.le, Real.rpow_natCast, div_pow, mul_pow]; field_simp [hx0.ne']
    calc ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
            (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
              binomPoly γ M (u / (2 * x)))‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
            (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
              binomPoly γ M (u / (2 * x)))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), (C₀ / 2 ^ M * x ^ (-(M : ℝ))) *
            (Real.exp (-u) * u ^ (ν - 1 / 2 + (q : ℝ) + (M : ℝ)) * (1 + u) ^ N) :=
          setIntegral_mono_on (integrableOn_hankelRemIntegrand hν γ M q hx0).norm
            (hI₀_int.const_mul _) measurableSet_Ioi hpt
      _ = C₀ / 2 ^ M * I₀ * x ^ (-(M : ℝ)) := by rw [integral_const_mul]; dsimp [I₀]; ring
  calc ‖(Gamma ((ν : ℂ) + 1 / 2))⁻¹‖ * x ^ (-(p : ℤ)) *
        ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          (I * (u : ℂ)) ^ q * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (γ : ℂ) -
            binomPoly γ M (u / (2 * x)))‖
      ≤ ‖(Gamma ((ν : ℂ) + 1 / 2))⁻¹‖ * x ^ (-(p : ℤ)) * (C₀ / 2 ^ M * I₀ * x ^ (-(M : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ‖(Gamma ((ν : ℂ) + 1 / 2))⁻¹‖ * (C₀ / 2 ^ M * I₀) * x ^ (-((M + p : ℕ) : ℝ)) := by
        rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast x p, ← Real.rpow_neg hx0.le]
        have hpow : x ^ (-(p : ℝ)) * x ^ (-(M : ℝ)) = x ^ (-((M + p : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hx0]; congr 1; push_cast; ring
        linear_combination ‖(Gamma ((ν : ℂ) + 1 / 2))⁻¹‖ * (C₀ / 2 ^ M * I₀) * hpow

private lemma hasDerivAt_hankelRem {ν : ℝ} (hν : -1 / 2 < ν) (γ : ℝ) (M p q : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelRem ν γ M p q)
      (-(p : ℂ) * hankelRem ν γ M (p + 1) q x -
        ((γ / 2 : ℝ) : ℂ) * hankelRem ν (γ - 1) (M - 1) (p + 2) (q + 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  let G : ℝ → ℝ → ℂ := fun w u ↦
    (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (I * (u : ℂ)) ^ q *
      ((1 + I * (u : ℂ) / (2 * (w : ℂ))) ^ (γ : ℂ) - binomPoly γ M (u / (2 * w)))
  let G' : ℝ → ℝ → ℂ := fun w u ↦
    -(((γ / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-(2 : ℤ))) *
      ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (I * (u : ℂ)) ^ (q + 1) *
        ((1 + I * (u : ℂ) / (2 * (w : ℂ))) ^ (((γ - 1 : ℝ) : ℂ)) -
          binomPoly (γ - 1) (M - 1) (u / (2 * w))))
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_binomRem_le (γ - 1) (M - 1)
  set N : ℕ := Nat.ceil (max 0 ((γ - 1) - ((M - 1 : ℕ) : ℝ)))
  let bound : ℝ → ℝ := fun u ↦
    (|γ / 2| * (2 / x) ^ 2 * C₀ / x ^ (M - 1)) *
      (Real.exp (-u) * u ^ (ν - 1 / 2 + ((q + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ)) *
        (1 + 1 / x * u) ^ N)
  have hd_int : HasDerivAt (fun w : ℝ ↦ ∫ u in Ioi (0 : ℝ), G w u)
      (∫ u in Ioi (0 : ℝ), G' x u) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (s := Ioi (x / 2)) (F := G) (F' := G') (bound := bound)
      (isOpen_Ioi.mem_nhds (half_lt_self hx)) ?_ (integrableOn_hankelRemIntegrand hν γ M q hx) ?_
      ?_ ?_ ?_).2
    · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self hx)] with w (hw : x / 2 < w)
      exact (integrableOn_hankelRemIntegrand hν γ M q (by linarith)).aestronglyMeasurable
    · exact ((integrableOn_hankelRemIntegrand hν (γ - 1) (M - 1) (q + 1) hx).const_mul _
        |>.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w (hw : x / 2 < w)
      have hw0 : 0 < w := by linarith
      dsimp only [G', bound]
      rw [norm_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, norm_zpow, norm_real,
        Real.norm_eq_abs, abs_of_pos hw0, norm_mul, norm_mul, norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
        norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hu,
        show 1 + I * (u : ℂ) / (2 * (w : ℂ)) = 1 + I * ((u / (2 * w) : ℝ) : ℂ) by push_cast; ring]
      have hdiv_le : u / (2 * w) ≤ u / x := by
        rw [div_le_div_iff₀ (by positivity) hx]; nlinarith
      have hwinv : w ^ (-(2 : ℤ)) ≤ (2 / x) ^ 2 := by
        rw [zpow_neg, zpow_ofNat, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity)
          (by rw [inv_eq_one_div, div_le_div_iff₀ hw0 hx]; linarith) 2
      have hstep : ‖(1 + I * ((u / (2 * w) : ℝ) : ℂ)) ^ (((γ - 1 : ℝ) : ℂ)) -
            binomPoly (γ - 1) (M - 1) (u / (2 * w))‖ ≤
          C₀ * (u / x) ^ (M - 1) * (1 + u / x) ^ N :=
        (hbd (u / (2 * w)) (by positivity)).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le _) hC₀)
          (pow_le_pow_left₀ (by positivity) (by linarith) N) (by positivity) (by positivity))
      calc |γ / 2| * w ^ (-(2 : ℤ)) * (Real.exp (-u) * u ^ (ν - 1 / 2) * u ^ (q + 1) *
              ‖(1 + I * ((u / (2 * w) : ℝ) : ℂ)) ^ (((γ - 1 : ℝ) : ℂ)) -
                binomPoly (γ - 1) (M - 1) (u / (2 * w))‖)
          ≤ |γ / 2| * (2 / x) ^ 2 * (Real.exp (-u) * u ^ (ν - 1 / 2) * u ^ (q + 1) *
              (C₀ * (u / x) ^ (M - 1) * (1 + u / x) ^ N)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hwinv (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity) (by positivity)
        _ = |γ / 2| * (2 / x) ^ 2 * C₀ / x ^ (M - 1) *
              (Real.exp (-u) * u ^ (ν - 1 / 2 + ((q + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ)) *
                (1 + 1 / x * u) ^ N) := by
            rw [Real.rpow_add hu, Real.rpow_add hu, Real.rpow_natCast, Real.rpow_natCast, div_pow,
              show 1 / x * u = u / x by ring]; ring
    · exact (integrableOn_exp_neg_mul_rpow_mul_one_add_pow
        (s := ν - 1 / 2 + ((q + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ))
        (by linarith [(q + 1).cast_nonneg (α := ℝ), (M - 1).cast_nonneg (α := ℝ)]) (1 / x) N
      ).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ w (hw : x / 2 < w)
      have hw0 : 0 < w := by linarith
      have hwC : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw0.ne'
      have harg : HasDerivAt (fun t : ℝ ↦ u / (2 * t)) (-u / (2 * w ^ 2)) w := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (u / 2) * t⁻¹) ((u / 2) * (-(w ^ 2)⁻¹)) w :=
          (hasDerivAt_inv hw0.ne').const_mul (u / 2)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
        field_simp [hw0.ne']
      have hcomp := (hasDerivAt_binomRem γ M (u / (2 * w))).scomp w harg
      have hfun_eq : (fun t : ℝ ↦ G t u) = fun t : ℝ ↦
          ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (I * (u : ℂ)) ^ q) *
            ((fun s : ℝ ↦ (1 + I * (s : ℂ)) ^ (γ : ℂ) - binomPoly γ M s) (u / (2 * t))) := by
        ext t; dsimp only [G]
        rw [show 1 + I * (u : ℂ) / (2 * (t : ℂ)) = 1 + I * ((u / (2 * t) : ℝ) : ℂ) by
          push_cast; ring]
      rw [hfun_eq]
      refine (hcomp.const_mul _).congr_deriv ?_
      dsimp only [G', Function.comp_apply]
      rw [show 1 + I * (u : ℂ) / (2 * (w : ℂ)) = 1 + I * ((u / (2 * w) : ℝ) : ℂ) by
            push_cast; ring,
        Complex.real_smul, zpow_neg, zpow_ofNat, pow_succ]
      push_cast; field_simp [hwC]; ring
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow : HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ (-(p : ℤ)))
      (-(p : ℂ) * (x : ℂ) ^ (-((p + 1 : ℕ) : ℤ))) x := by
    refine (hasDerivAt_zpow (-(p : ℤ)) (x : ℂ) (Or.inl hxC)).comp_ofReal.congr_deriv ?_
    rw [Int.cast_neg, Int.cast_natCast, show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by omega]
  refine (((hpow.mul hd_int).const_mul (Gamma ((ν : ℂ) + 1 / 2))⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp only [hankelRem, G, mul_assoc]; rfl)).congr_deriv ?_
  have hG'_int : ∫ u in Ioi (0 : ℝ), G' x u =
      -(((γ / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(2 : ℤ))) *
        ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          (I * (u : ℂ)) ^ (q + 1) * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((γ - 1 : ℝ) : ℂ)) -
            binomPoly (γ - 1) (M - 1) (u / (2 * x))) := by
    simpa [G'] using integral_const_mul (-(((γ / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(2 : ℤ)))) _
  rw [hG'_int, hankelRem, hankelRem]
  have hxp2 : (x : ℂ) ^ (-(p : ℤ)) * (x : ℂ) ^ (-(2 : ℤ)) = (x : ℂ) ^ (-((p + 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hxC]; congr 1; omega
  dsimp only [G]
  linear_combination -(Gamma ((ν : ℂ) + 1 / 2))⁻¹ * ((γ / 2 : ℝ) : ℂ) *
    (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      (I * (u : ℂ)) ^ (q + 1) * ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (((γ - 1 : ℝ) : ℂ)) -
        binomPoly (γ - 1) (M - 1) (u / (2 * x)))) * hxp2

private lemma contDiffOn_hankelRem {ν : ℝ} (hν : -1 / 2 < ν) (γ : ℝ) (M p q : ℕ) :
    ContDiffOn ℝ ∞ (hankelRem ν γ M p q) (Ioi 0) := by
  rw [contDiffOn_infty]; intro n
  induction n generalizing γ M p q with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx ↦ (hasDerivAt_hankelRem hν γ M p q hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hasDerivAt_hankelRem hν γ M p q hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    exact ((contDiffOn_const.mul (ih γ M (p + 1) q)).sub
      (contDiffOn_const.mul (ih (γ - 1) (M - 1) (p + 2) (q + 1)))).congr
        fun x hx ↦ (hasDerivAt_hankelRem hν γ M p q hx).deriv

/-- `Complex.hankelAmplitude ν` is `C^∞`-smooth on `(0, ∞)` for every `-1 / 2 < ν`. -/
@[fun_prop]
theorem contDiffOn_hankelAmplitude {ν : ℝ} (hν : -1 / 2 < ν) :
    ContDiffOn ℝ ∞ (hankelAmplitude ν) (Ioi 0) :=
  (contDiffOn_hankelRem hν (ν - 1 / 2) 0 0 0).congr fun x hx ↦ by
    simpa using (hankelRem_zero_zero_eq hν 0 hx).symm

private lemma iteratedDeriv_fun_sub {n : ℕ} {f g : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun y ↦ f y - g y) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  simpa only [iteratedDerivWithin_univ, Pi.sub_def] using
    iteratedDerivWithin_sub (x := x) (s := univ) (mem_univ x) uniqueDiffOn_univ
      (contDiffWithinAt_univ.mpr hf) (contDiffWithinAt_univ.mpr hg)

private lemma exists_norm_iteratedDeriv_hankelRem_le {ν : ℝ} (hν : -1 / 2 < ν)
    (β : ℕ) (γ : ℝ) (M p q : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖iteratedDeriv β (hankelRem ν γ M p q) x‖ ≤ C * x ^ (-((M + p + β : ℕ) : ℝ)) := by
  induction β generalizing γ M p q with
  | zero => simpa [iteratedDeriv_zero] using exists_norm_hankelRem_le hν γ M p q
  | succ β ih =>
    obtain ⟨C₁, hC₁, hbd₁⟩ := ih γ M (p + 1) q
    obtain ⟨C₂, hC₂, hbd₂⟩ := ih (γ - 1) (M - 1) (p + 2) (q + 1)
    refine ⟨‖-(p : ℂ)‖ * C₁ + ‖((γ / 2 : ℝ) : ℂ)‖ * C₂, by positivity, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have hev : deriv (hankelRem ν γ M p q) =ᶠ[𝓝 x]
        fun y ↦ -(p : ℂ) * hankelRem ν γ M (p + 1) q y -
          ((γ / 2 : ℝ) : ℂ) * hankelRem ν (γ - 1) (M - 1) (p + 2) (q + 1) y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx0] with y hy using
        (hasDerivAt_hankelRem hν γ M p q hy).deriv
    have hsm1' : ContDiffAt ℝ β (hankelRem ν γ M (p + 1) q) x :=
      ((contDiffOn_hankelRem hν γ M (p + 1) q).contDiffAt (isOpen_Ioi.mem_nhds hx0)).of_le (by simp)
    have hsm2' : ContDiffAt ℝ β (hankelRem ν (γ - 1) (M - 1) (p + 2) (q + 1)) x :=
      ((contDiffOn_hankelRem hν (γ - 1) (M - 1) (p + 2) (q + 1)).contDiffAt
        (isOpen_Ioi.mem_nhds hx0)).of_le (by simp)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
      iteratedDeriv_fun_sub (contDiffAt_const.mul hsm1') (contDiffAt_const.mul hsm2'),
      iteratedDeriv_const_mul _ hsm1', iteratedDeriv_const_mul _ hsm2']
    have h1 := hbd₁ x hx; rw [show M + (p + 1) + β = M + p + (β + 1) by omega] at h1
    have hpow_le : x ^ (-(((M - 1) + (p + 2) + β : ℕ) : ℝ)) ≤ x ^ (-((M + p + (β + 1) : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by
        have hcast : ((M + p + (β + 1) : ℕ) : ℝ) ≤ (((M - 1) + (p + 2) + β : ℕ) : ℝ) := by
          exact_mod_cast (show M + p + (β + 1) ≤ (M - 1) + (p + 2) + β by omega)
        linarith)
    calc ‖-(p : ℂ) * iteratedDeriv β (hankelRem ν γ M (p + 1) q) x -
            ((γ / 2 : ℝ) : ℂ) *
              iteratedDeriv β (hankelRem ν (γ - 1) (M - 1) (p + 2) (q + 1)) x‖
        ≤ ‖-(p : ℂ)‖ * ‖iteratedDeriv β (hankelRem ν γ M (p + 1) q) x‖ +
            ‖((γ / 2 : ℝ) : ℂ)‖ *
              ‖iteratedDeriv β (hankelRem ν (γ - 1) (M - 1) (p + 2) (q + 1)) x‖ := by
          simpa [norm_mul] using norm_sub_le
            (-(p : ℂ) * iteratedDeriv β (hankelRem ν γ M (p + 1) q) x)
            (((γ / 2 : ℝ) : ℂ) * iteratedDeriv β (hankelRem ν (γ - 1) (M - 1) (p + 2) (q + 1)) x)
      _ ≤ ‖-(p : ℂ)‖ * (C₁ * x ^ (-((M + p + (β + 1) : ℕ) : ℝ))) +
            ‖((γ / 2 : ℝ) : ℂ)‖ * (C₂ * x ^ (-((M + p + (β + 1) : ℕ) : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ((hbd₂ x hx).trans (mul_le_mul_of_nonneg_left hpow_le hC₂))
              (norm_nonneg _))
      _ = (‖-(p : ℂ)‖ * C₁ + ‖((γ / 2 : ℝ) : ℂ)‖ * C₂) * x ^ (-((M + p + (β + 1) : ℕ) : ℝ)) := by
          ring

/-- **All-order `x`-derivative remainder bound for `Complex.hankelAmplitude ν`**: for every
`-1 / 2 < ν` and `M, β : ℕ`, there exists `C ≥ 0` such that for all `x ≥ 1`,
`‖iteratedDeriv β (A_ν - ∑_{k < M} i^k a_k(ν) y^{-k}) x‖ ≤ C * x^{-(M + β)}`. -/
theorem exists_iteratedDeriv_hankelAmplitude_sub_sum_le {ν : ℝ} (hν : -1 / 2 < ν) (M β : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖iteratedDeriv β (fun y : ℝ ↦ hankelAmplitude ν y -
        ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (y : ℂ) ^ (-(k : ℤ))) x‖ ≤
        C * x ^ (-((M : ℝ) + (β : ℝ))) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedDeriv_hankelRem_le hν β (ν - 1 / 2) M 0 0
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hev : (fun y : ℝ ↦ hankelAmplitude ν y -
      ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (y : ℂ) ^ (-(k : ℤ))) =ᶠ[𝓝 x]
      hankelRem ν (ν - 1 / 2) M 0 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 0 < x)] with y hy using
      (hankelRem_zero_zero_eq hν M hy).symm
  rw [hev.iteratedDeriv_eq]
  simpa [Nat.cast_add] using hbd x hx

private lemma deriv_conj_comp (f : ℝ → ℂ) (y : ℝ) :
    deriv (fun t : ℝ ↦ conj (f t)) y = conj (deriv f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · exact ((Complex.conjCLE.hasFDerivAt.comp y hf.hasFDerivAt).hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ conj (f t)) y := fun hc ↦ hf <| by
      have h := (Complex.conjCLE.hasFDerivAt.comp y hc.hasFDerivAt).differentiableAt
      have hfun : (⇑Complex.conjCLE ∘ fun t : ℝ ↦ conj (f t)) = f := by ext t; simp
      rwa [hfun] at h
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf, map_zero]

private lemma iteratedDeriv_conj_comp {n : ℕ} (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ conj (f y)) x = conj (iteratedDeriv n f x) := by
  induction n generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hderiv : (deriv fun y : ℝ ↦ conj (f y)) = fun y : ℝ ↦ conj (deriv f y) :=
      funext (deriv_conj_comp f)
    rw [iteratedDeriv_succ', hderiv, ih (deriv f), iteratedDeriv_succ']

/-- **All-order `x`-derivative remainder bound for `conj ∘ Complex.hankelAmplitude ν`**: for every
`-1 / 2 < ν` and `M, β : ℕ`, there exists `C ≥ 0` such that for all `x ≥ 1`,
`‖iteratedDeriv β (conj ∘ A_ν - ∑_{k < M} (-i)^k a_k(ν) y^{-k}) x‖ ≤ C * x^{-(M + β)}`. -/
theorem exists_iteratedDeriv_conj_hankelAmplitude_sub_sum_le {ν : ℝ} (hν : -1 / 2 < ν)
    (M β : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖iteratedDeriv β (fun y : ℝ ↦ conj (hankelAmplitude ν y) -
        ∑ k ∈ Finset.range M, (-I) ^ k * (Real.hankelCoeff ν k : ℂ) * (y : ℂ) ^ (-(k : ℤ))) x‖ ≤
        C * x ^ (-((M : ℝ) + (β : ℝ))) := by
  obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_hankelAmplitude_sub_sum_le hν M β
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hfun : (fun y : ℝ ↦ conj (hankelAmplitude ν y) -
      ∑ k ∈ Finset.range M, (-I) ^ k * (Real.hankelCoeff ν k : ℂ) * (y : ℂ) ^ (-(k : ℤ))) =
      fun y : ℝ ↦ conj (hankelAmplitude ν y -
        ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (y : ℂ) ^ (-(k : ℤ))) := by
    ext y; rw [map_sub, map_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [map_mul, map_pow, conj_ofReal]
  rw [hfun, iteratedDeriv_conj_comp, Complex.norm_conj]
  exact hbd x hx

/-- **Complex Hankel amplitude asymptotic remainder bound**: for every `-1 / 2 < ν` and `M : ℕ`,
there exists `C ≥ 0` such that for all `x ≥ 1`,
`‖hankelAmplitude ν x - ∑_{k < M} i^k a_k(ν) x^{-k}‖ ≤ C * x^{-M}`. -/
theorem exists_hankelAmplitude_sub_sum_le {ν : ℝ} (hν : -1 / 2 < ν) (M : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖hankelAmplitude ν x -
        ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))‖ ≤
        C * x ^ (-(M : ℝ)) := by
  simpa [iteratedDeriv_zero] using exists_iteratedDeriv_hankelAmplitude_sub_sum_le hν M 0

end Complex

namespace Real

/-! ### Large-argument Hankel cosine approximation error bound for `Real.besselJ` -/

private lemma sum_hankelCoeff_two_mul_eq (ν : ℝ) (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (2 * N),
        Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ)) =
      (hankelEvenPoly ν N x : ℂ) + Complex.I * (hankelOddPoly ν N x : ℂ) := by
  induction N with
  | zero => simp [hankelEvenPoly_zero, hankelOddPoly_zero]
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, hankelEvenPoly_succ, hankelOddPoly_succ,
      show Complex.I ^ (2 * N) = (-1 : ℂ) ^ N by rw [pow_mul, Complex.I_sq],
      show Complex.I ^ (2 * N + 1) = Complex.I * (-1 : ℂ) ^ N by
        rw [pow_succ, pow_mul, Complex.I_sq, mul_comm],
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    push_cast; ring

/-- **Large-argument Hankel asymptotic error bound for `Real.besselJ ν x`**: for every
`-1 / 2 < ν` and `N : ℕ`, there exists `C ≥ 0` such that for all `x ≥ 1`,
`|besselJ ν x - hankelCosApprox ν N x| ≤ C * x^{-(2 N + 1 / 2)}`. -/
theorem exists_abs_besselJ_sub_hankelCosApprox_le {ν : ℝ} (hν : -1 / 2 < ν) (N : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ ν x - hankelCosApprox ν N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_hankelAmplitude_sub_sum_le hν (2 * N)
  refine ⟨sqrt (2 / π) * C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hcos : hankelCosApprox ν N x = sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        ∑ k ∈ Finset.range (2 * N),
          Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))).re := by
    rw [sum_hankelCoeff_two_mul_eq, hankelCosApprox_def]; congr 1
    rw [show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
  rw [besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx0, hcos, ← mul_sub, ← Complex.sub_re,
    ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hre_le : |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
      (Complex.hankelAmplitude ν x - ∑ k ∈ Finset.range (2 * N),
        Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ)))).re| ≤
      C * x ^ (-((2 * N : ℕ) : ℝ)) := by
    calc |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _).re|
        ≤ ‖Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.hankelAmplitude ν x - ∑ k ∈ Finset.range (2 * N),
            Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))‖ := by
          rw [norm_mul, Complex.norm_exp, show (Complex.I * (hankelPhase ν x : ℂ)).re = 0 by simp,
            Real.exp_zero, one_mul]
      _ ≤ C * x ^ (-((2 * N : ℕ) : ℝ)) := hbd x hx
  have hsqrt : sqrt (2 / (π * x)) = sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
      rpow_neg hx0.le, sqrt_eq_rpow x]
  calc sqrt (2 / (π * x)) * |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _).re|
      ≤ sqrt (2 / (π * x)) * (C * x ^ (-((2 * N : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hre_le (sqrt_nonneg _)
    _ = sqrt (2 / π) * C * (x ^ (-(1 / 2 : ℝ)) * x ^ (-((2 * N : ℕ) : ℝ))) := by rw [hsqrt]; ring
    _ = sqrt (2 / π) * C * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
        rw [← rpow_add hx0]; congr 2; push_cast; ring

/-- **Large-argument `O(x^{-1/2})` decay bound for `Real.besselJ ν x`**: for every `-1 / 2 < ν`,
there exists `C ≥ 0` such that `|besselJ ν x| ≤ C * x ^ (-(1 / 2 : ℝ))` for all `x ≥ 1`. -/
theorem exists_abs_besselJ_le_rpow_neg_half_of_hankel {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → |besselJ ν x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  simpa [hankelCosApprox_def] using exists_abs_besselJ_sub_hankelCosApprox_le hν 0

end Real

end
