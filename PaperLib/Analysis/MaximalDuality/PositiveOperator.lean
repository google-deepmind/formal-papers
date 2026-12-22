module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Positive Operators, Maximal Inequality, and Energy Bounds on Hilbert Spaces

This module develops Hilbert-space and `L²` positive-operator inequalities used in the duality
approach to maximal, variational, and jump estimates:

1. **Operator Cauchy–Schwarz and quadratic difference identities** on any inner product space over
   `𝕜` (`[RCLike 𝕜]`): semi-inner-product Cauchy–Schwarz for a positive operator, finite-sum
   operator Cauchy–Schwarz for positive operators summing to at most `1`, and the quadratic
   difference identity for symmetric and self-adjoint operators.
2. **Positivity-preserving and sub-Markov operators on `Lp ℂ 2 μ`**: the modulus lift
   `MeasureTheory.Lp.normLpPositiveOperator`, the predicates
   `MeasureTheory.Lp.IsPositivityPreserving` and `MeasureTheory.Lp.IsSubMarkov` with closure laws,
   `[Nontrivial]` witnesses on `Fin 2` with counting measure, pointwise domination
   `‖T h x‖ ≤ (T (normLpPositiveOperator h) x).re`, and the `L∞`
   contraction bound for positivity-preserving sub-Markov operators.
3. **Quadratic difference bound** for self-adjoint positivity-preserving operators on `Lp ℂ 2 μ`.
4. **Sharp maximal inequality with constant `2`** for antitone sequences `0 ≤ T (n + 1) ≤ T n ≤ 1`
   of positivity-preserving operators on `Lp ℂ 2 μ`, proved via self-contained `L²` finite-supremum
   dualization, summation by parts, and monotone convergence.
5. **Energy bounds for monotone increments** `D k = T (k - 1) - T k`, in both `L²` form and under
   a uniform `L∞` bound `K ≥ 0` (specializing to `K = 1` for sub-Markov operators).

## Main declarations

- `ContinuousLinearMap.IsPositive.norm_inner_sq_le`,
  `ContinuousLinearMap.IsPositive.norm_apply_le_of_le_one`,
  `ContinuousLinearMap.norm_sum_sq_le_sum_re_inner`,
  `ContinuousLinearMap.IsSymmetric.re_inner_sub_re_inner`,
  `ContinuousLinearMap.IsSelfAdjoint.re_inner_sub_re_inner`
- `MeasureTheory.Lp.normLpPositiveOperator`, `MeasureTheory.Lp.IsPositivityPreserving`,
  `MeasureTheory.Lp.IsPositivityPreserving.ae_norm_le_apply_normLp`,
  `MeasureTheory.Lp.IsPositivityPreserving.ae_norm_le_apply_of_ae_norm_le`,
  `MeasureTheory.Lp.IsSubMarkov`,
  `MeasureTheory.Lp.IsPositivityPreserving.eLpNorm_top_le_one_of_isSubMarkov`,
  `MeasureTheory.Lp.IsPositivityPreserving.eLpNorm_top_le_of_isSubMarkov`
- `MeasureTheory.Lp.abs_re_inner_sub_le_two_mul_integral`
- `MeasureTheory.Lp.exists_dual_family_eLpNorm_biSup`,
  `MeasureTheory.Lp.eLpNorm_iSup_Icc_le_two_mul`,
  `MeasureTheory.Lp.eLpNorm_iSup_int_le_two_mul`
- `MeasureTheory.Lp.norm_sum_diff_sq_le_energy`,
  `MeasureTheory.Lp.norm_sum_diff_sq_le_bounded_energy_of_Linfty`,
  `MeasureTheory.Lp.norm_sum_diff_sq_le_bounded_energy`

## References

* Bartosz Langowski, Mariusz Mirek, James Wright, Błażej Wróbel, *Duality in Harmonic Analysis
  and beyond*, arXiv:2610.29803 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace ContinuousLinearMap

section InnerProduct

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Cauchy–Schwarz inequality for the positive semidefinite sesquilinear form induced by a
positive bounded operator `D` on an inner product space. -/
theorem IsPositive.norm_inner_sq_le {D : H →L[𝕜] H} (hD : D.IsPositive) (u v : H) :
    ‖⟪D u, v⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪D u, u⟫_𝕜 * RCLike.re ⟪D v, v⟫_𝕜 := by
  set z : 𝕜 := ⟪D u, v⟫_𝕜
  set a : ℝ := RCLike.re ⟪D u, u⟫_𝕜
  set b : ℝ := RCLike.re ⟪D v, v⟫_𝕜
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (hD.re_inner_nonneg_left u) (hD.re_inner_nonneg_left v)
  · have hquad : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * ‖z‖ ^ 2) * t + ‖z‖ ^ 2 * b := fun t ↦ by
      have h0 := hD.re_inner_nonneg_left ((t : 𝕜) • u - (starRingEnd 𝕜 z) • v)
      have hsymm : ⟪D v, u⟫_𝕜 = starRingEnd 𝕜 z := by
        rw [hD.inner_left_eq_inner_right v u, ← inner_conj_symm]
      have hzz : starRingEnd 𝕜 z * z = (‖z‖ ^ 2 : ℝ) := by rw [RCLike.conj_mul, RCLike.ofReal_pow]
      have hmul :
          ⟪D ((t : 𝕜) • u - (starRingEnd 𝕜 z) • v), (t : 𝕜) • u - (starRingEnd 𝕜 z) • v⟫_𝕜 =
            ((t * t : ℝ) : 𝕜) * ⟪D u, u⟫_𝕜 - ((t * ‖z‖ ^ 2 : ℝ) : 𝕜) -
              (((t * ‖z‖ ^ 2 : ℝ) : 𝕜) - ((‖z‖ ^ 2 : ℝ) : 𝕜) * ⟪D v, v⟫_𝕜) := by
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_ofReal, starRingEnd_self_apply, hsymm, RCLike.ofReal_mul]
        rw [← hzz]
        change (t : 𝕜) * ((t : 𝕜) * ⟪D u, u⟫_𝕜 - z * starRingEnd 𝕜 z) -
            starRingEnd 𝕜 z * ((t : 𝕜) * z - z * ⟪D v, v⟫_𝕜) = _
        ring
      rw [hmul, map_sub, map_sub, map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
        RCLike.ofReal_re] at h0
      linarith
    have hdisc := discrim_le_zero hquad
    unfold discrim at hdisc
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    nlinarith

/-- A positive operator bounded above by `1` in the Loewner order is a contraction. -/
theorem IsPositive.norm_apply_le_of_le_one {D : H →L[𝕜] H} (hD : D.IsPositive) (hD1 : D ≤ 1)
    (u : H) : ‖D u‖ ≤ ‖u‖ := by
  have hle : ∀ x, RCLike.re ⟪D x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := fun x ↦ by
    have h := (le_def.mp hD1).re_inner_nonneg_left x
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq] at h
    linarith
  have hcs := hD.norm_inner_sq_le u (D u)
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _)] at hcs
  have hsq : (‖D u‖ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 * ‖D u‖ ^ 2 :=
    hcs.trans (mul_le_mul (hle u) (hle (D u)) (hD.re_inner_nonneg_left (D u)) (sq_nonneg _))
  have hnorm_sq : ‖D u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    by_cases hDu : ‖D u‖ = 0
    · simp [hDu]
    · have : 0 < ‖D u‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDu))
      nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hnorm_sq

/-- Operator Cauchy–Schwarz inequality: if `D k` (`k ∈ s`) are positive bounded operators on an
inner product space with `∑ k ∈ s, D k ≤ 1`, then
`‖∑ k ∈ s, D k (h k)‖ ^ 2 ≤ ∑ k ∈ s, RCLike.re ⟪D k (h k), h k⟫_𝕜`. -/
theorem norm_sum_sq_le_sum_re_inner {ι : Type*} (s : Finset ι) (D : ι → H →L[𝕜] H)
    (h : ι → H) (hpos : ∀ k ∈ s, (D k).IsPositive) (hsum : ∑ k ∈ s, D k ≤ 1) :
    ‖∑ k ∈ s, D k (h k)‖ ^ 2 ≤ ∑ k ∈ s, RCLike.re ⟪D k (h k), h k⟫_𝕜 := by
  set w : H := ∑ k ∈ s, D k (h k)
  have hsum_nn : 0 ≤ ∑ k ∈ s, RCLike.re ⟪D k (h k), h k⟫_𝕜 :=
    Finset.sum_nonneg fun k hk ↦ (hpos k hk).re_inner_nonneg_left (h k)
  by_cases hw : w = 0
  · simpa [hw] using hsum_nn
  · have hstep1 : ‖w‖ ^ 2 ≤
        ∑ k ∈ s, Real.sqrt (RCLike.re ⟪D k (h k), h k⟫_𝕜) *
          Real.sqrt (RCLike.re ⟪D k w, w⟫_𝕜) := by
      have hw_sq : ‖w‖ ^ 2 = ∑ k ∈ s, RCLike.re ⟪D k (h k), w⟫_𝕜 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) w]
        conv_lhs => rw [show w = ∑ k ∈ s, D k (h k) from rfl]
        rw [sum_inner, map_sum]
      rw [hw_sq]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      calc RCLike.re ⟪D k (h k), w⟫_𝕜
          ≤ ‖⟪D k (h k), w⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ Real.sqrt (RCLike.re ⟪D k (h k), h k⟫_𝕜 * RCLike.re ⟪D k w, w⟫_𝕜) := by
            rw [← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt ((hpos k hk).norm_inner_sq_le (h k) w)
        _ = Real.sqrt (RCLike.re ⟪D k (h k), h k⟫_𝕜) * Real.sqrt (RCLike.re ⟪D k w, w⟫_𝕜) :=
            Real.sqrt_mul ((hpos k hk).re_inner_nonneg_left (h k)) _
    have hstep3 : ∑ k ∈ s, RCLike.re ⟪D k w, w⟫_𝕜 ≤ ‖w‖ ^ 2 := by
      have h := (le_def.mp hsum).re_inner_nonneg_left w
      simp only [sub_apply, one_apply_eq_self, sum_apply, inner_sub_left, sum_inner, map_sub,
        map_sum, inner_self_eq_norm_sq] at h
      linarith
    have hstep4 : (‖w‖ ^ 2) ^ 2 ≤ (∑ k ∈ s, RCLike.re ⟪D k (h k), h k⟫_𝕜) * ‖w‖ ^ 2 := by
      calc (‖w‖ ^ 2) ^ 2
          ≤ (∑ k ∈ s, Real.sqrt (RCLike.re ⟪D k (h k), h k⟫_𝕜) *
              Real.sqrt (RCLike.re ⟪D k w, w⟫_𝕜)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
        _ ≤ (∑ k ∈ s, Real.sqrt (RCLike.re ⟪D k (h k), h k⟫_𝕜) ^ 2) *
              (∑ k ∈ s, Real.sqrt (RCLike.re ⟪D k w, w⟫_𝕜) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq s _ _
        _ = (∑ k ∈ s, RCLike.re ⟪D k (h k), h k⟫_𝕜) * (∑ k ∈ s, RCLike.re ⟪D k w, w⟫_𝕜) := by
            congr 1 <;> exact Finset.sum_congr rfl fun k hk ↦
              Real.sq_sqrt ((hpos k hk).re_inner_nonneg_left _)
        _ ≤ (∑ k ∈ s, RCLike.re ⟪D k (h k), h k⟫_𝕜) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hstep3 hsum_nn
    have : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    nlinarith

/-- Quadratic difference identity for a symmetric bounded operator `T` on an inner product space. -/
theorem IsSymmetric.re_inner_sub_re_inner {T : H →L[𝕜] H} (hT : T.IsSymmetric) (u v : H) :
    RCLike.re ⟪T u, u⟫_𝕜 - RCLike.re ⟪T v, v⟫_𝕜 = RCLike.re ⟪u - v, T (u + v)⟫_𝕜 := by
  have h1 : RCLike.re ⟪u, T u⟫_𝕜 = RCLike.re ⟪T u, u⟫_𝕜 := inner_re_symm (𝕜 := 𝕜) _ _
  have h2 : RCLike.re ⟪v, T v⟫_𝕜 = RCLike.re ⟪T v, v⟫_𝕜 := inner_re_symm (𝕜 := 𝕜) _ _
  have h3 : RCLike.re ⟪v, T u⟫_𝕜 = RCLike.re ⟪u, T v⟫_𝕜 := by
    have hsym : ⟪T v, u⟫_𝕜 = ⟪v, T u⟫_𝕜 := hT v u
    rw [← hsym, inner_re_symm (𝕜 := 𝕜)]
  simp only [map_add, inner_sub_left, inner_add_right, map_sub]
  linarith

/-- Quadratic difference identity for a self-adjoint bounded operator `T` on a Hilbert space. -/
theorem IsSelfAdjoint.re_inner_sub_re_inner [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) (u v : H) :
    RCLike.re ⟪T u, u⟫_𝕜 - RCLike.re ⟪T v, v⟫_𝕜 = RCLike.re ⟪u - v, T (u + v)⟫_𝕜 :=
  IsSymmetric.re_inner_sub_re_inner (isSelfAdjoint_iff_isSymmetric.mp hT) u v

end InnerProduct

end ContinuousLinearMap

namespace MeasureTheory.Lp

section PositivityPreserving

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- The pointwise modulus `(‖f x‖ : ℂ)` of an `L²` function belongs to `ℒ²`. -/
theorem memLp_ofReal_norm (f : Lp ℂ 2 μ) : MemLp (fun x ↦ (‖f x‖ : ℂ)) 2 μ :=
  (Lp.memLp f).of_le
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- The `L²` equivalence class of the pointwise modulus `x ↦ (‖f x‖ : ℂ)` of `f : Lp ℂ 2 μ`. -/
noncomputable def normLpPositiveOperator (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_ofReal_norm f).toLp (fun x ↦ (‖f x‖ : ℂ))

theorem normLp_def (f : Lp ℂ 2 μ) :
    normLpPositiveOperator f = (memLp_ofReal_norm f).toLp (fun x ↦ (‖f x‖ : ℂ)) := rfl

/-- Almost-everywhere evaluation of `normLpPositiveOperator f`. -/
theorem coeFn_normLp_positive_operator (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, normLpPositiveOperator f x = (‖f x‖ : ℂ) :=
  (memLp_ofReal_norm f).coeFn_toLp

@[simp]
theorem norm_normLp_positive_operator (f : Lp ℂ 2 μ) : ‖normLpPositiveOperator f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_normLp_positive_operator f] with x hx
  rw [hx, eNorm_eq_nnNorm, eNorm_eq_nnNorm]; simp

theorem ae_nonneg_normLp (f : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, 0 ≤ normLpPositiveOperator f x := by
  filter_upwards [coeFn_normLp_positive_operator f] with x hx
  rw [hx, Complex.nonneg_iff]; exact ⟨norm_nonneg _, rfl⟩

@[simp]
theorem normLp_zero_positive_operator : normLpPositiveOperator (0 : Lp ℂ 2 μ) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_normLp_positive_operator (0 : Lp ℂ 2 μ), Lp.coeFn_zero ℂ 2 μ] with x hx h0
  rw [hx, h0, Pi.zero_apply]; simp

@[simp]
theorem normLp_neg_positive_operator (f : Lp ℂ 2 μ) :
    normLpPositiveOperator (-f) = normLpPositiveOperator f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_normLp_positive_operator (-f), coeFn_normLp_positive_operator f,
    Lp.coeFn_neg f] with x h1 h2 hneg
  rw [h1, h2, hneg, Pi.neg_apply]; simp

theorem normLp_smul_positive_operator (c : ℂ) (f : Lp ℂ 2 μ) :
    normLpPositiveOperator (c • f) = (‖c‖ : ℂ) • normLpPositiveOperator f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_normLp_positive_operator (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul (‖c‖ : ℂ) (normLpPositiveOperator f),
    coeFn_normLp_positive_operator f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.ofReal_mul, h3, Pi.smul_apply,
    smul_eq_mul, h4]

private lemma memLp_re_coe (f : Lp ℂ 2 μ) : MemLp (fun x ↦ ((f x).re : ℂ)) 2 μ :=
  (Lp.memLp f).of_le
    ((Complex.continuous_ofReal.comp Complex.continuous_re).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Complex.norm_real] using Complex.abs_re_le_norm (f x))

private lemma memLp_posPart_re (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ ((max (f x).re (0 : ℝ) : ℝ) : ℂ)) 2 μ :=
  (Lp.memLp f).of_le
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).sup
        aestronglyMeasurable_const))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (Complex.re_le_norm (f x)) (norm_nonneg _))

private noncomputable def reLp (f : Lp ℂ 2 μ) : Lp ℂ 2 μ := (memLp_re_coe f).toLp _

private noncomputable def posPartLp (f : Lp ℂ 2 μ) : Lp ℂ 2 μ := (memLp_posPart_re f).toLp _

private lemma coeFn_reLp (f : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, reLp f x = ((f x).re : ℂ) :=
  (memLp_re_coe f).coeFn_toLp

private lemma coeFn_posPartLp (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, posPartLp f x = ((max (f x).re (0 : ℝ) : ℝ) : ℂ) :=
  (memLp_posPart_re f).coeFn_toLp

private lemma eq_reLp_add_I_smul_reLp (f : Lp ℂ 2 μ) :
    f = reLp f + Complex.I • reLp ((-Complex.I) • f) := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_add (reLp f) (Complex.I • reLp ((-Complex.I) • f)),
    Lp.coeFn_smul Complex.I (reLp ((-Complex.I) • f)), coeFn_reLp f,
    coeFn_reLp ((-Complex.I) • f), Lp.coeFn_smul (-Complex.I) f] with x ha hs hr hri hni
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hr, hri, hni, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, mul_comm Complex.I]
  exact (Complex.re_add_im (f x)).symm

private lemma reLp_eq_posPartLp_sub (f : Lp ℂ 2 μ) : reLp f = posPartLp f - posPartLp (-f) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_reLp f, Lp.coeFn_sub (posPartLp f) (posPartLp (-f)),
    coeFn_posPartLp f, coeFn_posPartLp (-f), Lp.coeFn_neg f] with x hre hsub hp1 hp2 hneg
  rw [hre, hsub, Pi.sub_apply, hp1, hp2, hneg, Pi.neg_apply, Complex.neg_re]
  norm_cast
  rcases le_total 0 (f x).re with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- A bounded linear operator `T` on `Lp ℂ 2 μ` is **positivity-preserving** if it maps
almost-everywhere nonnegative functions (in the complex order `0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im`)
to almost-everywhere nonnegative functions. -/
def IsPositivityPreserving (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x

theorem isPositivityPreserving_def (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsPositivityPreserving T ↔
      ∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x := Iff.rfl

@[simp, grind =]
theorem isPositivityPreserving_iff (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsPositivityPreserving T ↔
      ∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x := Iff.rfl

theorem isPositivityPreserving_zero :
    IsPositivityPreserving (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun _ _ ↦
  (Lp.coeFn_zero ℂ 2 μ).mono fun _ hx ↦ by rw [zero_apply, hx]; exact le_rfl

theorem isPositivityPreserving_one :
    IsPositivityPreserving (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun _ hf ↦ hf

theorem IsPositivityPreserving.add {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hS : IsPositivityPreserving S) (hT : IsPositivityPreserving T) :
    IsPositivityPreserving (S + T) := fun f hf ↦ by
  filter_upwards [Lp.coeFn_add (S f) (T f), hS f hf, hT f hf] with _ hadd hSf hTf
  rw [add_apply, hadd, Pi.add_apply]; exact add_nonneg hSf hTf

theorem IsPositivityPreserving.nnreal_smul {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : IsPositivityPreserving T) (c : ℝ≥0) :
    IsPositivityPreserving ((c : ℂ) • T) := fun f hf ↦ by
  filter_upwards [Lp.coeFn_smul (c : ℂ) (T f), hT f hf] with _ hsmul hTf
  rw [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨c.coe_nonneg, by simp⟩) hTf

theorem IsPositivityPreserving.comp {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hS : IsPositivityPreserving S) (hT : IsPositivityPreserving T) :
    IsPositivityPreserving (S.comp T) := fun f hf ↦ hS (T f) (hT f hf)

private lemma IsPositivityPreserving.ae_im_apply_reLp_eq_zero
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (T (reLp f) x).im = 0 := by
  have hp : ∀ g : Lp ℂ 2 μ, ∀ᵐ x ∂μ, 0 ≤ posPartLp g x := fun g ↦
    (coeFn_posPartLp g).mono fun _ hx ↦ by
      rw [hx, Complex.nonneg_iff]; exact ⟨le_max_right _ _, rfl⟩
  have hsub : T (reLp f) = T (posPartLp f) - T (posPartLp (-f)) := by
    rw [reLp_eq_posPartLp_sub, map_sub]
  filter_upwards [hT _ (hp f), hT _ (hp (-f)),
    Lp.coeFn_sub (T (posPartLp f)) (T (posPartLp (-f)))] with _ hx1 hx2 hs
  rw [hsub, hs, Pi.sub_apply, Complex.sub_im]
  rw [Complex.nonneg_iff] at hx1 hx2; linarith [hx1.2, hx2.2]

private lemma IsPositivityPreserving.ae_re_apply_eq_re_apply_reLp
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (T f x).re = (T (reLp f) x).re := by
  have hdecomp : T f = T (reLp f) + Complex.I • T (reLp ((-Complex.I) • f)) := by
    conv_lhs => rw [eq_reLp_add_I_smul_reLp f]
    rw [map_add, map_smul]
  filter_upwards [hT.ae_im_apply_reLp_eq_zero ((-Complex.I) • f),
    Lp.coeFn_add (T (reLp f)) (Complex.I • T (reLp ((-Complex.I) • f))),
    Lp.coeFn_smul Complex.I (T (reLp ((-Complex.I) • f)))] with _ h0 hadd hsmul
  rw [hdecomp, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, Complex.add_re,
    Complex.I_mul_re, h0, neg_zero, add_zero]

/-- Pointwise domination by a majorant for a positivity-preserving operator on `Lp ℂ 2 μ`:
if `0 ≤ H` a.e. and `‖h x‖ ≤ (H x).re` a.e., then `‖T h x‖ ≤ (T H x).re` a.e. -/
theorem IsPositivityPreserving.ae_norm_le_apply_of_ae_norm_le
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T)
    {h H : Lp ℂ 2 μ} (hH : ∀ᵐ x ∂μ, 0 ≤ H x) (hbound : ∀ᵐ x ∂μ, ‖h x‖ ≤ (H x).re) :
    ∀ᵐ x ∂μ, ‖T h x‖ ≤ (T H x).re := by
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂μ,
      (Complex.exp ((q : ℝ) * Complex.I) * T h x).re ≤ (T H x).re := fun q ↦ by
    set c : ℂ := Complex.exp ((q : ℝ) * Complex.I)
    have hdiff_nn : ∀ᵐ x ∂μ, 0 ≤ (H - reLp (c • h)) x := by
      filter_upwards [hH, hbound, Lp.coeFn_sub H (reLp (c • h)),
        coeFn_reLp (c • h), Lp.coeFn_smul c h] with x hHx hbx hsub hre hsmul
      rw [hsub, Pi.sub_apply, hre, hsmul, Pi.smul_apply, smul_eq_mul, Complex.nonneg_iff]
      rw [Complex.nonneg_iff] at hHx
      refine ⟨?_, by simp [← hHx.2]⟩
      simp only [Complex.sub_re, Complex.ofReal_re, sub_nonneg]
      calc (c * h x).re ≤ ‖c * h x‖ := Complex.re_le_norm _
        _ = ‖h x‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ (H x).re := hbx
    filter_upwards [hT _ hdiff_nn, hT.ae_re_apply_eq_re_apply_reLp (c • h),
      Lp.coeFn_sub (T H) (T (reLp (c • h))), Lp.coeFn_smul c (T h)] with _ h1 h2 h3 h4
    rw [map_sub, h3, Pi.sub_apply, Complex.nonneg_iff, Complex.sub_re] at h1
    rw [map_smul, h4, Pi.smul_apply, smul_eq_mul] at h2
    linarith [h1.1, h2]
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  have hclosed : IsClosed {θ : ℝ | (Complex.exp (θ * Complex.I) * T h x).re ≤ (T H x).re} :=
    isClosed_le (by fun_prop) continuous_const
  have hsub_range : Set.range ((↑) : ℚ → ℝ) ⊆
      {θ : ℝ | (Complex.exp (θ * Complex.I) * T h x).re ≤ (T H x).re} := by
    rintro _ ⟨q, rfl⟩; exact hx q
  have hall : ∀ θ : ℝ, (Complex.exp (θ * Complex.I) * T h x).re ≤ (T H x).re := fun θ ↦
    closure_minimal hsub_range hclosed (by rw [Rat.denseRange_cast.closure_eq]; trivial)
  have hspec := hall (-(T h x).arg)
  have hmul : Complex.exp ((-(T h x).arg : ℝ) * Complex.I) * T h x = (‖T h x‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (T h x)]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; simp
  rwa [hmul, Complex.ofReal_re] at hspec

/-- Pointwise modulus domination `‖T h x‖ ≤ (T (normLpPositiveOperator h) x).re` a.e. for a
positivity-preserving operator `T` on `Lp ℂ 2 μ`. -/
theorem IsPositivityPreserving.ae_norm_le_apply_normLp
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T) (h : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ‖T h x‖ ≤ (T (normLpPositiveOperator h) x).re :=
  hT.ae_norm_le_apply_of_ae_norm_le (ae_nonneg_normLp h)
    ((coeFn_normLp_positive_operator h).mono fun _ hx ↦ by simp [hx])

/-- A bounded linear operator `T` on `Lp ℂ 2 μ` is **sub-Markov** if whenever `h ∈ Lp ℂ 2 μ`
satisfies `0 ≤ h ≤ 1` a.e., then `0 ≤ T h ≤ 1` a.e. -/
def IsSubMarkov (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ h : Lp ℂ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ (h x).re ≤ 1) →
    ∀ᵐ x ∂μ, 0 ≤ T h x ∧ (T h x).re ≤ 1

theorem isSubMarkov_def (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsSubMarkov T ↔
      ∀ h : Lp ℂ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ (h x).re ≤ 1) →
        ∀ᵐ x ∂μ, 0 ≤ T h x ∧ (T h x).re ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isSubMarkov_iff (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsSubMarkov T ↔
      ∀ h : Lp ℂ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ (h x).re ≤ 1) →
        ∀ᵐ x ∂μ, 0 ≤ T h x ∧ (T h x).re ≤ 1 := Iff.rfl

theorem isSubMarkov_zero : IsSubMarkov (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun _ _ ↦
  (Lp.coeFn_zero ℂ 2 μ).mono fun _ hx ↦ by rw [zero_apply, hx]; exact ⟨le_rfl, by simp⟩

theorem isSubMarkov_one : IsSubMarkov (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun _ hh ↦ hh

theorem IsSubMarkov.comp {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hS : IsSubMarkov S) (hT : IsSubMarkov T) : IsSubMarkov (S.comp T) :=
  fun h hh ↦ hS (T h) (hT h hh)

/-- A positivity-preserving sub-Markov operator maps the `L∞` unit ball in `L²` into itself
almost everywhere. -/
theorem IsPositivityPreserving.ae_norm_le_one_of_isSubMarkov
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T) (hsub : IsSubMarkov T)
    {h : Lp ℂ 2 μ} (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1) : ∀ᵐ x ∂μ, ‖T h x‖ ≤ 1 := by
  have hnorm_le :
      ∀ᵐ x ∂μ, 0 ≤ normLpPositiveOperator h x ∧ (normLpPositiveOperator h x).re ≤ 1 := by
    filter_upwards [coeFn_normLp_positive_operator h, hh] with _ hx h1
    rw [hx, Complex.nonneg_iff]; exact ⟨⟨norm_nonneg _, rfl⟩, by simpa using h1⟩
  filter_upwards [hT.ae_norm_le_apply_normLp h,
    hsub (normLpPositiveOperator h) hnorm_le] with _ h1 h2
  exact h1.trans h2.2

/-- A positivity-preserving sub-Markov operator is an `L∞` contraction on the unit ball of
`Lp ℂ 2 μ`. -/
theorem IsPositivityPreserving.eLpNorm_top_le_one_of_isSubMarkov
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T) (hsub : IsSubMarkov T)
    {h : Lp ℂ 2 μ} (hh : eLpNorm h ⊤ μ ≤ 1) : eLpNorm (T h) ⊤ μ ≤ 1 := by
  have hae : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1 := by
    filter_upwards [ae_le_eLpNormEssSup (f := (h : α → ℂ)) (μ := μ)] with x hx
    have hle : (‖h x‖₊ : ℝ≥0∞) ≤ (1 : ℝ≥0) := by
      simpa [eNorm_eq_nnNorm] using hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hh)
    exact_mod_cast ENNReal.coe_le_coe.mp hle
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T h)), ← ENNReal.ofReal_one]
  exact eLpNormEssSup_le_of_ae_bound (hT.ae_norm_le_one_of_isSubMarkov hsub hae)

/-- A positivity-preserving sub-Markov operator satisfies `eLpNorm (T h) ⊤ μ ≤ eLpNorm h ⊤ μ`
for every `h ∈ Lp ℂ 2 μ`. -/
theorem IsPositivityPreserving.eLpNorm_top_le_of_isSubMarkov
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsPositivityPreserving T) (hsub : IsSubMarkov T)
    (h : Lp ℂ 2 μ) : eLpNorm (T h) ⊤ μ ≤ eLpNorm h ⊤ μ := by
  by_cases htop : eLpNorm h ⊤ μ = ⊤
  · simp [htop]
  · by_cases hzero : eLpNorm h ⊤ μ = 0
    · have hh0 : h = 0 := Lp.ext_iff.mpr <|
        ((eLpNorm_eq_zero_iff (by simp)).mp hzero).trans (Lp.coeFn_zero ℂ 2 μ).symm
      simp [hh0]
    · set c : ℝ := (eLpNorm h ⊤ μ).toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hzero htop
      have hnc_inv : ‖((c⁻¹ : ℝ) : ℂ)‖ₑ = (eLpNorm h ⊤ μ)⁻¹ := by
        rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (inv_nonneg.mpr hc_pos.le),
          ← ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hc_pos.le),
          ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal htop]
      have hscaled : eLpNorm (((c⁻¹ : ℝ) : ℂ) • h) ⊤ μ ≤ 1 := by
        rw [eLpNorm_congr_ae (Lp.coeFn_smul ((c⁻¹ : ℝ) : ℂ) h), eLpNorm_const_smul, hnc_inv,
          ENNReal.inv_mul_cancel hzero htop]
      have hTscaled := hT.eLpNorm_top_le_one_of_isSubMarkov hsub hscaled
      rw [map_smul, eLpNorm_congr_ae (Lp.coeFn_smul ((c⁻¹ : ℝ) : ℂ) (T h)), eLpNorm_const_smul,
        hnc_inv] at hTscaled
      calc eLpNorm (T h) ⊤ μ
          = eLpNorm h ⊤ μ * ((eLpNorm h ⊤ μ)⁻¹ * eLpNorm (T h) ⊤ μ) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hzero htop, one_mul]
        _ ≤ eLpNorm h ⊤ μ * 1 := mul_le_mul_of_nonneg_left hTscaled zero_le
        _ = eLpNorm h ⊤ μ := mul_one _

end PositivityPreserving

section Witnesses

private lemma eval_of_ae_count {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : β → Prop} (h : ∀ᵐ x ∂(Measure.count : Measure β), P x) (b : β) : P b := by
  by_contra hb
  have hle : (Measure.count : Measure β) {b} ≤ (Measure.count : Measure β) {x | ¬ P x} :=
    measure_mono (Set.singleton_subset_iff.mpr hb)
  rw [Measure.count_singleton, ae_iff.mp h] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

private noncomputable def finTwoE0 : Lp ℂ 2 (Measure.count : Measure (Fin 2)) :=
  indicatorConstLp 2 (MeasurableSet.singleton (0 : Fin 2)) (by simp) (1 : ℂ)

private lemma coeFn_finTwoE0 :
    ∀ᵐ x ∂(Measure.count : Measure (Fin 2)),
      finTwoE0 x = Set.indicator ({0} : Set (Fin 2)) (fun _ ↦ (1 : ℂ)) x :=
  indicatorConstLp_coeFn

private lemma ae_nonneg_le_one_finTwoE0 :
    ∀ᵐ x ∂(Measure.count : Measure (Fin 2)), 0 ≤ finTwoE0 x ∧ (finTwoE0 x).re ≤ 1 := by
  filter_upwards [coeFn_finTwoE0] with x hx
  rw [hx]; by_cases h0 : x = 0 <;> simp [h0]

/-- `Lp ℂ 2 (Measure.count : Measure (Fin 2))` is nontrivial. -/
theorem nontrivial_lp_count_finTwo :
    Nontrivial (Lp ℂ 2 (Measure.count : Measure (Fin 2))) := by
  refine ⟨⟨finTwoE0, 0, fun h ↦ ?_⟩⟩
  have h0 : finTwoE0 (0 : Fin 2) = 1 := by simpa using eval_of_ae_count coeFn_finTwoE0 (0 : Fin 2)
  have h1 : finTwoE0 (0 : Fin 2) = 0 := by
    rw [h]; exact eval_of_ae_count (Lp.coeFn_zero ℂ 2 (Measure.count : Measure (Fin 2))) (0 : Fin 2)
  exact one_ne_zero (h0.symm.trans h1)

/-- Positive witness for `IsPositivityPreserving` on `Lp ℂ 2 (Measure.count : Measure (Fin 2))`. -/
theorem exists_isPositivityPreserving_count_finTwo :
    ∃ T : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (Fin 2)), IsPositivityPreserving T :=
  ⟨1, isPositivityPreserving_one⟩

/-- Negative witness for `IsPositivityPreserving` on `Lp ℂ 2 (Measure.count : Measure (Fin 2))`. -/
theorem exists_not_isPositivityPreserving_count_finTwo :
    ∃ T : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (Fin 2)), ¬ IsPositivityPreserving T := by
  refine ⟨-1, fun hneg ↦ ?_⟩
  have h0 := hneg finTwoE0 (ae_nonneg_le_one_finTwoE0.mono fun _ hx ↦ hx.1)
  rcases eval_of_ae_count (h0.and (coeFn_finTwoE0.and (Lp.coeFn_neg finTwoE0))) (0 : Fin 2)
    with ⟨hpos, he0, hne⟩
  rw [neg_apply, one_apply_eq_self, hne, Pi.neg_apply, he0] at hpos
  simp at hpos
  norm_num at hpos

/-- Positive witness for `IsSubMarkov` on `Lp ℂ 2 (Measure.count : Measure (Fin 2))`. -/
theorem exists_isSubMarkov_count_finTwo :
    ∃ T : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (Fin 2)), IsSubMarkov T :=
  ⟨1, isSubMarkov_one⟩

/-- Witness on `Lp ℂ 2 (Measure.count : Measure (Fin 2))` showing `IsPositivityPreserving` does
not imply `IsSubMarkov`. -/
theorem exists_isPositivityPreserving_not_isSubMarkov_count_finTwo :
    ∃ T : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (Fin 2)),
      IsPositivityPreserving T ∧ ¬ IsSubMarkov T := by
  refine ⟨((2 : ℝ≥0) : ℂ) • (1 : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ] _),
    isPositivityPreserving_one.nnreal_smul 2, fun hsub ↦ ?_⟩
  have h0 := hsub finTwoE0 ae_nonneg_le_one_finTwoE0
  rcases eval_of_ae_count
    (h0.and (coeFn_finTwoE0.and (Lp.coeFn_smul ((2 : ℝ≥0) : ℂ) finTwoE0))) (0 : Fin 2)
    with ⟨⟨_, hle⟩, he0, hsm⟩
  rw [smul_apply, one_apply_eq_self, hsm, Pi.smul_apply, he0] at hle
  norm_num at hle

end Witnesses

section QuadraticBound

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- For a positivity-preserving operator `T` on `Lp ℂ 2 μ` and nonnegative `H ∈ Lp ℂ 2 μ`, the
product `‖u x - v x‖ * (T H x).re` is integrable for all `u v ∈ Lp ℂ 2 μ`. -/
theorem integrable_norm_sub_mul_re_apply {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : IsPositivityPreserving T) (u v : Lp ℂ 2 μ) {H : Lp ℂ 2 μ}
    (hH : ∀ᵐ x ∂μ, 0 ≤ H x) :
    Integrable (fun x ↦ ‖u x - v x‖ * (T H x).re) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (normLpPositiveOperator (u - v)) (T H)).re.congr ?_
  filter_upwards [coeFn_normLp_positive_operator (u - v), Lp.coeFn_sub u v,
    hT H hH] with _ hn hsub _
  rw [hn, hsub, Pi.sub_apply, RCLike.inner_apply]; simp [mul_comm]

private lemma abs_re_inner_sub_le_two_mul_integral_of_ae_bound {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hsa : IsSelfAdjoint T) {u v : Lp ℂ 2 μ} {b : α → ℝ}
    (hTu : ∀ᵐ x ∂μ, ‖T u x‖ ≤ b x) (hTv : ∀ᵐ x ∂μ, ‖T v x‖ ≤ b x)
    (hint : Integrable (fun x ↦ ‖u x - v x‖ * b x) μ) :
    |RCLike.re ⟪T u, u⟫_ℂ - RCLike.re ⟪T v, v⟫_ℂ| ≤ 2 * ∫ x, ‖u x - v x‖ * b x ∂μ := by
  rw [ContinuousLinearMap.IsSelfAdjoint.re_inner_sub_re_inner hsa u v]
  have hbound : ∀ᵐ x ∂μ, ‖⟪(u - v) x, T (u + v) x⟫_ℂ‖ ≤ 2 * (‖u x - v x‖ * b x) := by
    filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_add (T u) (T v), hTu, hTv] with x hsub hadd h1 h2
    rw [hsub, Pi.sub_apply, map_add, hadd, Pi.add_apply, RCLike.inner_apply, norm_mul,
      RCLike.norm_conj, mul_comm]
    calc ‖u x - v x‖ * ‖T u x + T v x‖
        ≤ ‖u x - v x‖ * (‖T u x‖ + ‖T v x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖u x - v x‖ * (b x + b x) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
      _ = 2 * (‖u x - v x‖ * b x) := by ring
  calc |RCLike.re ⟪u - v, T (u + v)⟫_ℂ|
      ≤ ‖⟪u - v, T (u + v)⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ = ‖∫ x, ⟪(u - v) x, T (u + v) x⟫_ℂ ∂μ‖ := by rw [L2.inner_def]
    _ ≤ ∫ x, ‖⟪(u - v) x, T (u + v) x⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, 2 * (‖u x - v x‖ * b x) ∂μ :=
        integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) (u - v) (T (u + v))).norm
          (hint.const_mul 2) hbound
    _ = 2 * ∫ x, ‖u x - v x‖ * b x ∂μ := integral_const_mul _ _

/-- Quadratic difference bound for a self-adjoint positivity-preserving operator `T` on
`Lp ℂ 2 μ`: if `0 ≤ H` a.e. and `‖u‖, ‖v‖ ≤ H.re` a.e., then
`|re ⟪T u, u⟫ - re ⟪T v, v⟫| ≤ 2 * ∫ x, ‖u x - v x‖ * (T H x).re ∂μ`. -/
theorem abs_re_inner_sub_le_two_mul_integral {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hsa : IsSelfAdjoint T) (hT : IsPositivityPreserving T)
    {u v H : Lp ℂ 2 μ} (hH : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ (H x).re) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ (H x).re) :
    |RCLike.re ⟪T u, u⟫_ℂ - RCLike.re ⟪T v, v⟫_ℂ| ≤
      2 * ∫ x, ‖u x - v x‖ * (T H x).re ∂μ :=
  abs_re_inner_sub_le_two_mul_integral_of_ae_bound hsa
    (hT.ae_norm_le_apply_of_ae_norm_le hH hu) (hT.ae_norm_le_apply_of_ae_norm_le hH hv)
    (integrable_norm_sub_mul_re_apply hT u v hH)

end QuadraticBound

section MaximalInequality

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma int_le_ind {P : ℤ → Prop} {a b : ℤ} (hab : a ≤ b)
    (hbase : P a) (hstep : ∀ k, a ≤ k → P k → P (k + 1)) : P b := by
  have hnat : ∀ n : ℕ, P (a + n) := fun n ↦ by
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      rw [show a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 by omega]
      exact hstep (a + n) (by omega) ih
  rw [show b = a + ((b - a).toNat : ℤ) by omega]; exact hnat _

private lemma Icc_succ_eq_insert {a k : ℤ} (hak : a ≤ k) :
    Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma Ico_succ_eq_insert {a k : ℤ} (hak : a ≤ k) :
    Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with _ hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma aemeasurable_biSup_enorm {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    AEMeasurable (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert a s _ ih =>
    have hfun : (fun x ↦ ⨆ i ∈ insert a s, ‖F i x‖ₑ) =
        fun x ↦ ‖F a x‖ₑ ⊔ ⨆ i ∈ s, ‖F i x‖ₑ := by
      ext x; simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hfun]; exact (Lp.aestronglyMeasurable (F a)).eNorm.sup ih

private lemma biSup_enorm_ne_top {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) (x : α) :
    (⨆ i ∈ s, ‖F i x‖ₑ) ≠ ⊤ := by
  have hle : (⨆ i ∈ s, ‖F i x‖ₑ) ≤ ∑ i ∈ s, ‖F i x‖ₑ :=
    iSup₂_le fun i hi ↦ Finset.single_le_sum (f := fun j ↦ ‖F j x‖ₑ) (fun _ _ ↦ zero_le) hi
  exact (hle.trans_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)).ne

private lemma memLp_biSup_toReal {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    MemLp (fun x ↦ ((⨆ i ∈ s, ‖F i x‖ₑ).toReal : ℂ)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x ↦ ((⨆ i ∈ s, ‖F i x‖ₑ).toReal : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aemeasurable_biSup_enorm s F).ennreal_toReal.aestronglyMeasurable
  refine (Lp.memLp (∑ i ∈ s, normLpPositiveOperator (F i))).of_le hm ?_
  have hall := (Filter.eventually_all_finset s).mpr fun i _ ↦ coeFn_normLp_positive_operator (F i)
  filter_upwards [coeFn_finset_sum s (fun i ↦ normLpPositiveOperator (F i)), hall] with x hsum hnorm
  have hre : (∑ i ∈ s, normLpPositiveOperator (F i) x) = ((∑ i ∈ s, ‖F i x‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i hi ↦ hnorm i hi
  rw [hsum, hre, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hle : (⨆ i ∈ s, ‖F i x‖ₑ) ≤ ∑ i ∈ s, ‖F i x‖ₑ :=
    iSup₂_le fun i hi ↦ Finset.single_le_sum (f := fun j ↦ ‖F j x‖ₑ) (fun _ _ ↦ zero_le) hi
  have := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne hle
  rwa [ENNReal.toReal_sum fun _ _ ↦ eNorm_lt_top.ne] at this

private noncomputable def biSupLp {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_biSup_toReal s F).toLp _

private lemma coeFn_biSupLp {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, biSupLp s F x = ((⨆ i ∈ s, ‖F i x‖ₑ).toReal : ℂ) :=
  (memLp_biSup_toReal s F).coeFn_toLp

private lemma eLpNorm_biSupLp {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    eLpNorm (biSupLp s F) 2 μ = eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ := by
  refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _)
    (aemeasurable_biSup_enorm s F).aestronglyMeasurable ?_
  filter_upwards [coeFn_biSupLp s F] with x hx
  rw [hx, eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (biSup_enorm_ne_top s F x)]
  rfl

private lemma eLpNorm_biSup_enorm_lt_top {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ < ⊤ :=
  eLpNorm_biSupLp s F ▸ Lp.eLpNorm_lt_top (biSupLp s F)

private lemma norm_biSupLp {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    ‖biSupLp s F‖ = (eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ).toReal := by
  rw [Lp.norm_def, eLpNorm_biSupLp]

private lemma sum_integral_norm_mul_re_le {ι : Type*} (s t : Finset ι) (hst : s ⊆ t)
    (d : ι → Lp ℂ 2 μ) (F : ι → Lp ℂ 2 μ)
    (hint : ∀ i ∈ s, Integrable (fun x ↦ ‖d i x‖ * (F i x).re) μ) :
    ∑ i ∈ s, ∫ x, ‖d i x‖ * (F i x).re ∂μ ≤
      ‖∑ i ∈ s, normLpPositiveOperator (d i)‖ *
        (eLpNorm (fun x ↦ ⨆ i ∈ t, ‖F i x‖ₑ) 2 μ).toReal := by
  set G : Lp ℂ 2 μ := ∑ i ∈ s, normLpPositiveOperator (d i)
  have hG_re : ∀ᵐ x ∂μ, (G x).re = ∑ i ∈ s, ‖d i x‖ := by
    filter_upwards [coeFn_finset_sum s (fun i ↦ normLpPositiveOperator (d i)),
      (Filter.eventually_all_finset s).mpr
        fun i _ ↦ coeFn_normLp_positive_operator (d i)] with _ hs h
    rw [hs, Complex.re_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj, Complex.ofReal_re]
  have hint_rhs : Integrable (fun x ↦ (G x).re * (⨆ i ∈ t, ‖F i x‖ₑ).toReal) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) G (biSupLp t F)).re.congr ?_
    filter_upwards [coeFn_biSupLp t F] with _ hx
    rw [hx, RCLike.inner_apply]; simp [mul_comm]
  have hpt : ∀ᵐ x ∂μ, ∑ i ∈ s, ‖d i x‖ * (F i x).re ≤
      (G x).re * (⨆ i ∈ t, ‖F i x‖ₑ).toReal := by
    filter_upwards [hG_re] with x hGr
    rw [hGr, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc (F i x).re ≤ ‖F i x‖ := Complex.re_le_norm _
      _ = (‖F i x‖ₑ).toReal := by rw [toReal_eNorm]
      _ ≤ (⨆ j ∈ t, ‖F j x‖ₑ).toReal :=
          ENNReal.toReal_mono (biSup_enorm_ne_top t F x)
            (le_iSup₂ (f := fun j (_ : j ∈ t) ↦ ‖F j x‖ₑ) i (hst hi))
  have hinner : ∫ x, (G x).re * (⨆ i ∈ t, ‖F i x‖ₑ).toReal ∂μ =
      RCLike.re ⟪G, biSupLp t F⟫_ℂ := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner G (biSupLp t F))]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_biSupLp t F] with _ hx
    rw [hx, RCLike.inner_apply]; simp [mul_comm]
  calc ∑ i ∈ s, ∫ x, ‖d i x‖ * (F i x).re ∂μ
      = ∫ x, ∑ i ∈ s, ‖d i x‖ * (F i x).re ∂μ := (integral_finsetSum s hint).symm
    _ ≤ ∫ x, (G x).re * (⨆ i ∈ t, ‖F i x‖ₑ).toReal ∂μ :=
        integral_mono_ae (integrable_finsetSum s hint) hint_rhs hpt
    _ = RCLike.re ⟪G, biSupLp t F⟫_ℂ := hinner
    _ ≤ ‖G‖ * ‖biSupLp t F‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ = ‖G‖ * (eLpNorm (fun x ↦ ⨆ i ∈ t, ‖F i x‖ₑ) 2 μ).toReal := by rw [norm_biSupLp]

/-- Self-contained `L²` finite-supremum dualization: for any finite family `F : ι → Lp ℂ 2 μ`
indexed by a linearly ordered type `ι`, there exists `g : ι → Lp ℂ 2 μ` whose pointwise `ℓ¹`-sum
`G = ∑ i ∈ s, normLpPositiveOperator (g i)` has `L²`-norm equal to
`(eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ).toReal` and satisfies
`RCLike.re (∑ i ∈ s, ⟪g i, F i⟫_ℂ) = (eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ).toReal ^ 2`. -/
theorem exists_dual_family_eLpNorm_biSup {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (F : ι → Lp ℂ 2 μ) :
    ∃ g : ι → Lp ℂ 2 μ,
      ‖∑ i ∈ s, normLpPositiveOperator (g i)‖ = (eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ).toReal ∧
      RCLike.re (∑ i ∈ s, ⟪g i, F i⟫_ℂ) =
        (eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ).toReal ^ 2 := by
  by_cases hs : s.Nonempty
  · let f : ι → α → ℂ := fun i ↦ (Lp.aestronglyMeasurable (F i)).mk (F i)
    have hf_meas : ∀ i, Measurable (f i) := fun i ↦
      (Lp.aestronglyMeasurable (F i)).stronglyMeasurable_mk.measurable
    have hf_ae : ∀ i, (F i : α → ℂ) =ᵐ[μ] f i := fun i ↦ (Lp.aestronglyMeasurable (F i)).ae_eq_mk
    let mReal : α → ℝ := fun x ↦ s.sup' hs (fun i ↦ ‖f i x‖)
    have hmReal_nn : ∀ x, 0 ≤ mReal x := fun x ↦ by
      obtain ⟨i0, hi0⟩ := hs; exact (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖f i x‖) hi0)
    have hmReal_meas : Measurable mReal := by
      classical
      have hsup : ∀ (t : Finset ι) (ht : t.Nonempty),
          Measurable (fun x ↦ t.sup' ht (fun i ↦ ‖f i x‖)) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => intro ht; exact (Finset.not_nonempty_empty ht).elim
        | insert a t _ ih =>
          intro _
          by_cases ht' : t.Nonempty
          · have : (fun x ↦ (insert a t).sup' (Finset.insert_nonempty a t) (fun i ↦ ‖f i x‖)) =
                fun x ↦ ‖f a x‖ ⊔ t.sup' ht' (fun i ↦ ‖f i x‖) := by
              ext x; exact Finset.sup'_insert ht' (fun i ↦ ‖f i x‖)
            rw [this]; exact (hf_meas a).norm.sup (ih ht')
          · rw [Finset.not_nonempty_iff_eq_empty] at ht'; subst ht'; simpa using (hf_meas a).norm
      exact hsup s hs
    let E : ι → Set α := fun i ↦
      if i ∈ s then {x | ‖f i x‖ = mReal x} ∩ {x | ∀ j ∈ s, j < i → ‖f j x‖ < mReal x} else ∅
    have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ by
      dsimp only [E]; split_ifs
      · refine (measurableSet_eq_fun (hf_meas i).norm hmReal_meas).inter ?_
        rw [show {x : α | ∀ j ∈ s, j < i → ‖f j x‖ < mReal x} =
            ⋂ j ∈ s, ⋂ (_ : j < i), {x : α | ‖f j x‖ < mReal x} by ext x; simp]
        exact MeasurableSet.biInter s.countable_toSet fun j _ ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_lt (hf_meas j).norm hmReal_meas
      · exact MeasurableSet.empty
    have hE_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j) := fun i hi j hj hij ↦ by
      rw [Set.disjoint_left]; intro x hxi hxj
      simp only [E, hi, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (lt_irrefl (mReal x)) (hxi.1 ▸ hxj.2 i hi hlt)
      · exact (lt_irrefl (mReal x)) (hxj.1 ▸ hxi.2 j hj hgt)
    have hE_cover : ∀ x, ∃ i ∈ s, x ∈ E i := fun x ↦ by
      obtain ⟨i1, hi1, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ ‖f i x‖)
      let t := s.filter (fun i ↦ ‖f i x‖ = mReal x)
      have ht : t.Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨hi1, hmax.symm⟩⟩
      let i0 := t.min' ht
      have hi0_mem := Finset.mem_filter.mp (Finset.min'_mem t ht)
      refine ⟨i0, hi0_mem.1, ?_⟩
      change x ∈ if i0 ∈ s then _ else _
      split_ifs with hmem
      · refine ⟨hi0_mem.2, fun j hj hlt ↦ lt_of_le_of_ne (Finset.le_sup' (fun i ↦ ‖f i x‖) hj) ?_⟩
        intro heq; exact (not_le_of_gt hlt) (Finset.min'_le t j (Finset.mem_filter.mpr ⟨hj, heq⟩))
      · exact (hmem hi0_mem.1).elim
    have hg_memLp : ∀ i, MemLp ((E i).indicator (f i)) 2 μ := fun i ↦
      ((Lp.memLp (F i)).ae_eq (hf_ae i)).of_le
        ((hf_meas i).indicator (hE_meas i)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ E i <;> simp [hx])
    let g : ι → Lp ℂ 2 μ := fun i ↦ (hg_memLp i).toLp ((E i).indicator (f i))
    have hg_ae : ∀ i, ∀ᵐ x ∂μ, g i x = (E i).indicator (f i) x := fun i ↦ (hg_memLp i).coeFn_toLp
    have hm_enorm_ae : ∀ᵐ x ∂μ, ENNReal.ofReal (mReal x) = ⨆ i ∈ s, ‖F i x‖ₑ := by
      filter_upwards [(Filter.eventually_all_finset s).mpr fun i _ ↦ hf_ae i] with x hx
      apply le_antisymm
      · obtain ⟨i1, hi1, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ ‖f i x‖)
        calc ENNReal.ofReal (mReal x) = ENNReal.ofReal ‖f i1 x‖ := by rw [← hmax]
          _ = ‖F i1 x‖ₑ := by rw [← hx i1 hi1, ofReal_norm]
          _ ≤ ⨆ i ∈ s, ‖F i x‖ₑ := le_iSup₂ (f := fun i (_ : i ∈ s) ↦ ‖F i x‖ₑ) i1 hi1
      · refine iSup₂_le fun i hi ↦ ?_
        rw [hx i hi, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun j ↦ ‖f j x‖) hi)
    have hsum_norm_ae : ∀ᵐ x ∂μ, (∑ i ∈ s, normLpPositiveOperator (g i)) x = (mReal x : ℂ) := by
      filter_upwards [coeFn_finset_sum s (fun i ↦ normLpPositiveOperator (g i)),
        (Filter.eventually_all_finset s).mpr fun i _ ↦ coeFn_normLp_positive_operator (g i),
        (Filter.eventually_all_finset s).mpr fun i _ ↦ hg_ae i] with x hs1 hs2 hs3
      rw [hs1]
      obtain ⟨i0, hi0, hxi0⟩ := hE_cover x
      have hterm : ∀ i ∈ s,
          normLpPositiveOperator (g i) x = if i = i0 then (mReal x : ℂ) else 0 := fun i hi ↦ by
        rw [hs2 i hi, hs3 i hi]
        by_cases heq : i = i0
        · subst heq; simp only [↓reduceIte, Set.indicator_of_mem hxi0]
          simp only [E, hi0, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hxi0
          rw [hxi0.1]
        · have hnot : x ∉ E i := fun hxi ↦
            Set.disjoint_left.mp (hE_disj i hi i0 hi0 heq) hxi hxi0
          simp [heq, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i0]; simp [hi0]
    have hG_norm : ‖∑ i ∈ s, normLpPositiveOperator (g i)‖ =
        (eLpNorm (fun x ↦ ⨆ i ∈ s, ‖F i x‖ₑ) 2 μ).toReal := by
      rw [Lp.norm_def]; congr 1
      refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _)
        (aemeasurable_biSup_enorm s F).aestronglyMeasurable ?_
      filter_upwards [hsum_norm_ae, hm_enorm_ae] with x h1 h2
      rw [h1, ← h2, eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (hmReal_nn x),
        ENNReal.ofReal_eq_coe_nnreal (hmReal_nn x)]; rfl
    have hinner_eq :
        RCLike.re (∑ i ∈ s, ⟪g i, F i⟫_ℂ) = ‖∑ i ∈ s, normLpPositiveOperator (g i)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i ∈ s, normLpPositiveOperator (g i)), L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      have hsum_int : RCLike.re (∑ i ∈ s, ⟪g i, F i⟫_ℂ) =
          ∫ x, ∑ i ∈ s, RCLike.re ⟪g i x, F i x⟫_ℂ ∂μ := by
        rw [map_sum, integral_finsetSum s (fun i _ ↦ (L2.integrable_inner (g i) (F i)).re)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [L2.inner_def, ← integral_re (L2.integrable_inner (g i) (F i))]
      rw [hsum_int]
      refine integral_congr_ae ?_
      filter_upwards [(Filter.eventually_all_finset s).mpr fun i _ ↦ hg_ae i,
        (Filter.eventually_all_finset s).mpr fun i _ ↦ hf_ae i, hsum_norm_ae] with x hg1 hf1 hG1
      rw [hG1]; obtain ⟨i0, hi0, hxi0⟩ := hE_cover x
      have hterm : ∀ i ∈ s, RCLike.re ⟪g i x, F i x⟫_ℂ = if i = i0 then mReal x ^ 2 else 0 :=
        fun i hi ↦ by
          rw [hg1 i hi, hf1 i hi]
          by_cases heq : i = i0
          · subst heq; simp only [↓reduceIte, Set.indicator_of_mem hxi0, inner_self_eq_norm_sq]
            simp only [E, hi0, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hxi0
            rw [hxi0.1]
          · have hnot : x ∉ E i := fun hxi ↦
              Set.disjoint_left.mp (hE_disj i hi i0 hi0 heq) hxi hxi0
            simp [heq, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i0, inner_self_eq_norm_sq,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp [hi0]
    exact ⟨g, hG_norm, hinner_eq.trans (by rw [hG_norm])⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨fun _ ↦ 0, by simp, by simp⟩

private lemma sum_by_parts_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℤ → (H →L[ℂ] H)) (g : ℤ → H) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, T i (g i) =
      ∑ i ∈ Finset.Ico a b, (T i - T (i + 1)) (∑ j ∈ Finset.Icc a i, g j) +
        T b (∑ j ∈ Finset.Icc a b, g j) := by
  refine int_le_ind (P := fun b ↦ ∑ i ∈ Finset.Icc a b, T i (g i) =
    ∑ i ∈ Finset.Ico a b, (T i - T (i + 1)) (∑ j ∈ Finset.Icc a i, g j) +
      T b (∑ j ∈ Finset.Icc a b, g j)) hab (by simp) fun k hak ih ↦ ?_
  have hk1 : k + 1 ∉ Finset.Icc a k := by simp
  have hk : k ∉ Finset.Ico a k := by simp
  rw [Icc_succ_eq_insert hak, Finset.sum_insert hk1, ih, Ico_succ_eq_insert hak,
    Finset.sum_insert hk, Finset.sum_insert hk1, map_add, sub_apply]
  abel

private lemma sum_diff_add_last_Ico {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℤ → (H →L[ℂ] H)) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (T i - T (i + 1)) + T b = T a := by
  refine int_le_ind (P := fun b ↦ ∑ i ∈ Finset.Ico a b, (T i - T (i + 1)) + T b = T a)
    hab (by simp) fun k hak ih ↦ ?_
  rw [Ico_succ_eq_insert hak, Finset.sum_insert (by simp)]
  calc (T k - T (k + 1)) + ∑ x ∈ Finset.Ico a k, (T x - T (x + 1)) + T (k + 1)
      = ∑ x ∈ Finset.Ico a k, (T x - T (x + 1)) + T k := by abel
    _ = T a := ih

private lemma telescope_quad_Icc (q : ℤ → ℤ → ℝ) {a b : ℤ} (hab : a ≤ b)
    (h0 : q a (a - 1) = 0) :
    ∑ i ∈ Finset.Ico a b, (q i i - q (i + 1) i) + q b b =
      ∑ i ∈ Finset.Icc a b, (q i i - q i (i - 1)) := by
  refine int_le_ind (P := fun b ↦ ∑ i ∈ Finset.Ico a b, (q i i - q (i + 1) i) + q b b =
    ∑ i ∈ Finset.Icc a b, (q i i - q i (i - 1))) hab (by simp [h0]) fun k hak ih ↦ ?_
  rw [Ico_succ_eq_insert hak, Finset.sum_insert (by simp), Icc_succ_eq_insert hak,
    Finset.sum_insert (by simp), ← ih]
  simp only [add_sub_cancel_right]; ring

private lemma eLpNorm_biSup_le_card_mul {ι : Type*} (s : Finset ι)
    (T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (h0 : ∀ i ∈ s, 0 ≤ T i) (h1 : ∀ i ∈ s, T i ≤ 1) (f : Lp ℂ 2 μ) :
    (eLpNorm (fun x ↦ ⨆ i ∈ s, ‖T i f x‖ₑ) 2 μ).toReal ≤ s.card * ‖f‖ := by
  rw [← norm_biSupLp s (fun i ↦ T i f)]
  have hle : ‖biSupLp s (fun i ↦ T i f)‖ ≤ ‖∑ i ∈ s, normLpPositiveOperator (T i f)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [coeFn_biSupLp s (fun i ↦ T i f),
      coeFn_finset_sum s (fun i ↦ normLpPositiveOperator (T i f)),
      (Filter.eventually_all_finset s).mpr
        fun i _ ↦ coeFn_normLp_positive_operator (T i f)] with x hM hsum hnorm
    have hre : (∑ i ∈ s, normLpPositiveOperator (T i f) x) = ((∑ i ∈ s, ‖T i f x‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i hi ↦ hnorm i hi
    rw [hM, hsum, hre, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    have hpt : (⨆ i ∈ s, ‖T i f x‖ₑ) ≤ ∑ i ∈ s, ‖T i f x‖ₑ :=
      iSup₂_le fun i hi ↦ Finset.single_le_sum (f := fun j ↦ ‖T j f x‖ₑ) (fun _ _ ↦ zero_le) hi
    have h1 := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne hpt
    rwa [ENNReal.toReal_sum fun _ _ ↦ eNorm_lt_top.ne] at h1
  calc ‖biSupLp s (fun i ↦ T i f)‖ ≤ ‖∑ i ∈ s, normLpPositiveOperator (T i f)‖ := hle
    _ ≤ ∑ i ∈ s, ‖normLpPositiveOperator (T i f)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖T i f‖ := Finset.sum_congr rfl fun i _ ↦ norm_normLp_positive_operator _
    _ ≤ ∑ _i ∈ s, ‖f‖ := Finset.sum_le_sum fun i hi ↦
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 i hi)).norm_apply_le_of_le_one
          (h1 i hi) f
    _ = s.card * ‖f‖ := by simp

private lemma dual_sum_sq_le_two_mul_biSup {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    {a b : ℤ} (hab : a ≤ b) (g : ℤ → Lp ℂ 2 μ) :
    let G := ∑ i ∈ Finset.Icc a b, normLpPositiveOperator (g i)
    ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ ^ 2 ≤
      2 * (‖G‖ * (eLpNorm (fun x ↦ ⨆ i ∈ Finset.Icc a b, ‖T i G x‖ₑ) 2 μ).toReal) := by
  intro G
  let S : ℤ → Lp ℂ 2 μ := fun i ↦ ∑ j ∈ Finset.Icc a i, g j
  let D : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun i ↦ if i < b then T i - T (i + 1) else T b
  have hD_pos : ∀ i ∈ Finset.Icc a b, (D i).IsPositive := fun i _ ↦ by
    dsimp only [D]; split_ifs
    · exact ContinuousLinearMap.le_def.mp (hmono i)
    · exact ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 b)
  have hIcc_split : Finset.Icc a b = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hb_not : b ∉ Finset.Ico a b := by simp
  have hDb : D b = T b := by simp [D]
  have hD_sum_le : ∑ i ∈ Finset.Icc a b, D i ≤ 1 := by
    have hD_eq : ∑ i ∈ Finset.Icc a b, D i = T a := by
      have hico : ∑ i ∈ Finset.Ico a b, D i = ∑ i ∈ Finset.Ico a b, (T i - T (i + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [D, (Finset.mem_Ico.mp hi).2]
      rw [hIcc_split, Finset.sum_insert hb_not, hDb, add_comm, hico]
      exact sum_diff_add_last_Ico T hab
    exact hD_eq.symm ▸ h1 a
  have hD_apply_eq : ∑ i ∈ Finset.Icc a b, D i (S i) = ∑ i ∈ Finset.Icc a b, T i (g i) := by
    rw [sum_by_parts_Icc T g hab]
    conv_lhs => rw [hIcc_split, Finset.sum_insert hb_not, hDb, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [D, S, (Finset.mem_Ico.mp hi).2]
  have hcs : ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ ^ 2 ≤
      ∑ i ∈ Finset.Icc a b, RCLike.re ⟪D i (S i), S i⟫_ℂ :=
    hD_apply_eq ▸ ContinuousLinearMap.norm_sum_sq_le_sum_re_inner
      (Finset.Icc a b) D S hD_pos hD_sum_le
  have htele : ∑ i ∈ Finset.Icc a b, RCLike.re ⟪D i (S i), S i⟫_ℂ =
      ∑ i ∈ Finset.Icc a b,
        (RCLike.re ⟪T i (S i), S i⟫_ℂ - RCLike.re ⟪T i (S (i - 1)), S (i - 1)⟫_ℂ) := by
    have hSa : S (a - 1) = 0 := by
      dsimp only [S]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hico : ∑ i ∈ Finset.Ico a b, RCLike.re ⟪D i (S i), S i⟫_ℂ =
        ∑ i ∈ Finset.Ico a b,
          (RCLike.re ⟪T i (S i), S i⟫_ℂ - RCLike.re ⟪T (i + 1) (S i), S i⟫_ℂ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [D, (Finset.mem_Ico.mp hi).2, ↓reduceIte, sub_apply, inner_sub_left, map_sub]
    calc ∑ i ∈ Finset.Icc a b, RCLike.re ⟪D i (S i), S i⟫_ℂ
        = ∑ i ∈ Finset.Ico a b, RCLike.re ⟪D i (S i), S i⟫_ℂ + RCLike.re ⟪T b (S b), S b⟫_ℂ := by
            rw [hIcc_split, Finset.sum_insert hb_not, hDb, add_comm]
      _ = ∑ i ∈ Finset.Ico a b,
            (RCLike.re ⟪T i (S i), S i⟫_ℂ - RCLike.re ⟪T (i + 1) (S i), S i⟫_ℂ) +
              RCLike.re ⟪T b (S b), S b⟫_ℂ := by rw [hico]
      _ = ∑ i ∈ Finset.Icc a b,
            (RCLike.re ⟪T i (S i), S i⟫_ℂ - RCLike.re ⟪T i (S (i - 1)), S (i - 1)⟫_ℂ) :=
          telescope_quad_Icc (fun i j ↦ RCLike.re ⟪T i (S j), S j⟫_ℂ) hab (by simp [hSa])
  have hG_nn : ∀ᵐ x ∂μ, 0 ≤ G x := by
    filter_upwards [coeFn_finset_sum (Finset.Icc a b) (fun i ↦ normLpPositiveOperator (g i)),
      (Filter.eventually_all_finset (Finset.Icc a b)).mpr fun i _ ↦ ae_nonneg_normLp (g i)]
      with _ hs h
    rw [hs]; exact Finset.sum_nonneg h
  have hG_re : ∀ᵐ x ∂μ, (G x).re = ∑ j ∈ Finset.Icc a b, ‖g j x‖ := by
    filter_upwards [coeFn_finset_sum (Finset.Icc a b) (fun i ↦ normLpPositiveOperator (g i)),
      (Filter.eventually_all_finset (Finset.Icc a b)).mpr
        fun i _ ↦ coeFn_normLp_positive_operator (g i)]
      with _ hs h
    rw [hs, Complex.re_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj, Complex.ofReal_re]
  have hS_bound : ∀ k : ℤ, k ≤ b → ∀ᵐ x ∂μ, ‖S k x‖ ≤ (G x).re := fun k hk ↦ by
    filter_upwards [coeFn_finset_sum (Finset.Icc a k) g, hG_re] with _ hSk hGr
    rw [hSk, hGr]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hk) fun _ _ _ ↦ norm_nonneg _)
  have hquad_step : ∀ i ∈ Finset.Icc a b,
      RCLike.re ⟪T i (S i), S i⟫_ℂ - RCLike.re ⟪T i (S (i - 1)), S (i - 1)⟫_ℂ ≤
        2 * ∫ x, ‖g i x‖ * (T i G x).re ∂μ := fun i hi ↦ by
    have hi_mem := Finset.mem_Icc.mp hi
    have hdiff : S i - S (i - 1) = g i := by
      dsimp only [S]
      have hset : Finset.Icc a i = insert i (Finset.Icc a (i - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), add_sub_cancel_right]
    have hbd := abs_re_inner_sub_le_two_mul_integral
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 i)).isSelfAdjoint (hpos i) hG_nn
      (hS_bound i hi_mem.2) (hS_bound (i - 1) (by omega))
    have hint_eq : ∫ x, ‖S i x - S (i - 1) x‖ * (T i G x).re ∂μ =
        ∫ x, ‖g i x‖ * (T i G x).re ∂μ :=
      integral_congr_ae <| (Lp.coeFn_sub (S i) (S (i - 1))).mono fun x hx ↦ by
        dsimp only; rw [← Pi.sub_apply, ← hx, hdiff]
    rw [hint_eq] at hbd; exact (le_abs_self _).trans hbd
  have hint_each : ∀ i ∈ Finset.Icc a b, Integrable (fun x ↦ ‖g i x‖ * (T i G x).re) μ :=
    fun i _ ↦ (integrable_norm_sub_mul_re_apply (hpos i) (g i) 0 hG_nn).congr <|
      (Lp.coeFn_zero ℂ 2 μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, sub_zero]
  calc ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ ^ 2
      ≤ ∑ i ∈ Finset.Icc a b, (2 * ∫ x, ‖g i x‖ * (T i G x).re ∂μ) :=
        (htele ▸ hcs).trans (Finset.sum_le_sum hquad_step)
    _ = 2 * ∑ i ∈ Finset.Icc a b, ∫ x, ‖g i x‖ * (T i G x).re ∂μ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (‖G‖ * (eLpNorm (fun x ↦ ⨆ i ∈ Finset.Icc a b, ‖T i G x‖ₑ) 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left
          (sum_integral_norm_mul_re_le _ _ Finset.Subset.rfl g (fun i ↦ T i G) hint_each)
          zero_le_two

/-- Sharp `L²` maximal inequality with constant `2` over a finite integer interval `Finset.Icc a b`
for an antitone sequence `0 ≤ T (n + 1) ≤ T n ≤ 1` of positivity-preserving operators on
`Lp ℂ 2 μ`. -/
theorem eLpNorm_iSup_Icc_le_two_mul {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (a b : ℤ) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ⨆ n ∈ Finset.Icc a b, ‖T n f x‖ₑ) 2 μ ≤ 2 * eLpNorm f 2 μ := by
  by_cases hab : a ≤ b
  · let M : Lp ℂ 2 μ → ℝ := fun u ↦
      (eLpNorm (fun x ↦ ⨆ n ∈ Finset.Icc a b, ‖T n u x‖ₑ) 2 μ).toReal
    have hM_bound : ∀ u, M u ≤ (Finset.Icc a b).card * ‖u‖ := fun u ↦
      eLpNorm_biSup_le_card_mul (Finset.Icc a b) T (fun i _ ↦ h0 i) (fun i _ ↦ h1 i) u
    have hM_smul : ∀ (c : ℝ) (hc : 0 ≤ c) (u : Lp ℂ 2 μ), M ((c : ℂ) • u) = c * M u := by
      intro c hc u
      dsimp only [M]
      rw [← norm_biSupLp, ← norm_biSupLp]
      have hbi : biSupLp (Finset.Icc a b) (fun i ↦ T i ((c : ℂ) • u)) =
          (c : ℂ) • biSupLp (Finset.Icc a b) (fun i ↦ T i u) := by
        rw [Lp.ext_iff]
        filter_upwards [coeFn_biSupLp (Finset.Icc a b) (fun i ↦ T i ((c : ℂ) • u)),
          Lp.coeFn_smul (c : ℂ) (biSupLp (Finset.Icc a b) (fun i ↦ T i u)),
          coeFn_biSupLp (Finset.Icc a b) (fun i ↦ T i u),
          (Filter.eventually_all_finset (Finset.Icc a b)).mpr fun i _ ↦
            Lp.coeFn_smul (c : ℂ) (T i u)] with x h1 h2 h3 h4
        have hc_en : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
          rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hc,
            ENNReal.ofReal_eq_coe_nnreal hc]
        have hsup : (⨆ i ∈ Finset.Icc a b, ‖T i ((c : ℂ) • u) x‖ₑ) =
            ENNReal.ofReal c * ⨆ i ∈ Finset.Icc a b, ‖T i u x‖ₑ := by
          rw [ENNReal.mul_iSup]
          refine iSup_congr fun i ↦ ?_
          rw [ENNReal.mul_iSup]
          exact iSup_congr fun hi ↦ by
            rw [map_smul, h4 i hi, Pi.smul_apply, smul_eq_mul, eNorm_mul, hc_en]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hsup, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc, Complex.ofReal_mul]
      rw [hbi, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
    let S_set : Set ℝ := {r : ℝ | ∃ u : Lp ℂ 2 μ, ‖u‖ ≤ 1 ∧ r = M u}
    have hS_ne : S_set.Nonempty := ⟨M 0, 0, by simp, rfl⟩
    have hS_bdd : BddAbove S_set := ⟨(Finset.Icc a b).card, by
      rintro _ ⟨u, hu, rfl⟩
      exact (hM_bound u).trans (by simpa using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))⟩
    let B : ℝ := sSup S_set
    have hB_nn : 0 ≤ B := le_trans ENNReal.toReal_nonneg (le_csSup hS_bdd ⟨0, by simp, rfl⟩)
    have hM_le_B : ∀ u : Lp ℂ 2 μ, M u ≤ B * ‖u‖ := fun u ↦ by
      by_cases hu : ‖u‖ = 0
      · have hu0 : u = 0 := norm_eq_zero.mp hu
        have hM0 : M 0 = 0 := le_antisymm (by simpa using hM_bound 0) ENNReal.toReal_nonneg
        simp [hu0, hM0]
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
        have hunit : ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne']
        have hle : M (((‖u‖⁻¹ : ℝ) : ℂ) • u) ≤ B := le_csSup hS_bdd ⟨_, hunit, rfl⟩
        rw [hM_smul ‖u‖⁻¹ (inv_nonneg.mpr hu_pos.le) u] at hle
        calc M u = ‖u‖ * (‖u‖⁻¹ * M u) := by rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
          _ ≤ ‖u‖ * B := mul_le_mul_of_nonneg_left hle hu_pos.le
          _ = B * ‖u‖ := mul_comm _ _
    have hB_le_sqrt : B ≤ Real.sqrt (2 * B) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨g, hG_norm, hinner⟩ :=
        exists_dual_family_eLpNorm_biSup (Finset.Icc a b) (fun i ↦ T i u)
      set G := ∑ i ∈ Finset.Icc a b, normLpPositiveOperator (g i)
      have hsym_sum : ∑ i ∈ Finset.Icc a b, ⟪g i, T i u⟫_ℂ =
          ⟪∑ i ∈ Finset.Icc a b, T i (g i), u⟫_ℂ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦
          ((ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 i)).inner_left_eq_inner_right
            (g i) u).symm
      have hdual : ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ ^ 2 ≤ 2 * B * ‖G‖ ^ 2 := by
        calc ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ ^ 2
            ≤ 2 * (‖G‖ * M G) := dual_sum_sq_le_two_mul_biSup h0 hmono h1 hpos hab g
          _ ≤ 2 * (‖G‖ * (B * ‖G‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hM_le_B G) (norm_nonneg _)) zero_le_two
          _ = 2 * B * ‖G‖ ^ 2 := by ring
      have hMu_sq : M u ^ 2 ≤ Real.sqrt (2 * B) * M u := by
        calc M u ^ 2 = RCLike.re (∑ i ∈ Finset.Icc a b, ⟪g i, T i u⟫_ℂ) := hinner.symm
          _ = RCLike.re ⟪∑ i ∈ Finset.Icc a b, T i (g i), u⟫_ℂ := by rw [hsym_sum]
          _ ≤ ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ * ‖u‖ :=
              (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖∑ i ∈ Finset.Icc a b, T i (g i)‖ * 1 :=
              mul_le_mul_of_nonneg_left hu (norm_nonneg _)
          _ = Real.sqrt (‖∑ i ∈ Finset.Icc a b, T i (g i)‖ ^ 2) := by
              rw [mul_one, Real.sqrt_sq (norm_nonneg _)]
          _ ≤ Real.sqrt (2 * B * ‖G‖ ^ 2) := Real.sqrt_le_sqrt hdual
          _ = Real.sqrt (2 * B) * M u := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), hG_norm]
      by_cases hMu : M u = 0
      · rw [hMu]; exact Real.sqrt_nonneg _
      · have : 0 < M u := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hMu); nlinarith
    have hB_le_two : B ≤ 2 := by
      have : B ^ 2 ≤ 2 * B :=
        (pow_le_pow_left₀ hB_nn hB_le_sqrt 2).trans_eq (Real.sq_sqrt (by positivity))
      nlinarith
    calc eLpNorm (fun x ↦ ⨆ n ∈ Finset.Icc a b, ‖T n f x‖ₑ) 2 μ
        = ENNReal.ofReal (M f) :=
          (ENNReal.ofReal_toReal
            (eLpNorm_biSup_enorm_lt_top (Finset.Icc a b) (fun i ↦ T i f)).ne).symm
      _ ≤ ENNReal.ofReal (2 * ‖f‖) := ENNReal.ofReal_le_ofReal
          ((hM_le_B f).trans (mul_le_mul_of_nonneg_right hB_le_two (norm_nonneg _)))
      _ = 2 * eLpNorm f 2 μ := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Lp.norm_def,
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  · simp [Finset.Icc_eq_empty hab]

/-- Sharp `L²` maximal inequality with constant `2` over all of `ℤ` for an antitone sequence
`0 ≤ T (n + 1) ≤ T n ≤ 1` of positivity-preserving operators on `Lp ℂ 2 μ`. -/
theorem eLpNorm_iSup_int_le_two_mul {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ⨆ n : ℤ, ‖T n f x‖ₑ) 2 μ ≤ 2 * eLpNorm f 2 μ := by
  have hmeas_int : AEStronglyMeasurable (fun x ↦ ⨆ n : ℤ, ‖T n f x‖ₑ) μ :=
    (AEMeasurable.iSup fun n ↦ (Lp.aestronglyMeasurable (T n f)).eNorm).aestronglyMeasurable
  have hmono_en : ∀ x, Monotone (fun N : ℕ ↦ ⨆ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n f x‖ₑ) :=
    fun x N₁ N₂ hN ↦ iSup₂_le fun n hn ↦ le_iSup₂
      (f := fun k (_ : k ∈ Finset.Icc (-(N₂ : ℤ)) N₂) ↦ ‖T k f x‖ₑ) n
      (by simp only [Finset.mem_Icc] at hn ⊢; omega)
  have hsq_eq : ∀ x, (⨆ n : ℤ, ‖T n f x‖ₑ) ^ (2 : ℝ) =
      ⨆ N : ℕ, (⨆ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n f x‖ₑ) ^ (2 : ℝ) := fun x ↦ by
    apply le_antisymm
    · have hpt : (⨆ n : ℤ, ‖T n f x‖ₑ) ≤
          (⨆ N : ℕ, (⨆ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n f x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        refine iSup_le fun n ↦ ?_
        calc ‖T n f x‖ₑ = (‖T n f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
                rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ (⨆ N : ℕ, (⨆ k ∈ Finset.Icc (-(N : ℤ)) N, ‖T k f x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow ((ENNReal.rpow_le_rpow
                (le_iSup₂ (f := fun k (_ : k ∈ Finset.Icc (-(n.natAbs : ℤ)) n.natAbs) ↦
                  ‖T k f x‖ₑ) n (by simp only [Finset.mem_Icc]; omega)) zero_le_two).trans
                (le_iSup (fun N : ℕ ↦ (⨆ k ∈ Finset.Icc (-(N : ℤ)) N, ‖T k f x‖ₑ) ^ (2 : ℝ))
                  n.natAbs)) (by norm_num)
      exact (ENNReal.rpow_le_rpow hpt zero_le_two).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)
    · exact iSup_le fun N ↦ ENNReal.rpow_le_rpow
        (iSup₂_le fun n _ ↦ le_iSup (fun k : ℤ ↦ ‖T k f x‖ₑ) n) zero_le_two
  have hlint : ∫⁻ x, (⨆ n : ℤ, ‖T n f x‖ₑ) ^ (2 : ℝ) ∂μ ≤ (2 * eLpNorm f 2 μ) ^ (2 : ℝ) := by
    simp_rw [hsq_eq]
    rw [lintegral_iSup' (fun N ↦ (aemeasurable_biSup_enorm _ (fun n ↦ T n f)).pow_const (2 : ℝ))
      (Filter.Eventually.of_forall fun x _ _ hN ↦ ENNReal.rpow_le_rpow (hmono_en x hN) zero_le_two)]
    refine iSup_le fun N ↦ ?_
    have hmeasN := (aemeasurable_biSup_enorm (Finset.Icc (-(N : ℤ)) N)
      (fun n ↦ T n f)).aestronglyMeasurable
    calc ∫⁻ x, (⨆ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n f x‖ₑ) ^ (2 : ℝ) ∂μ
        = eLpNorm (fun x ↦ ⨆ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n f x‖ₑ) 2 μ ^ (2 : ℝ) := by
          rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeasN, ENNReal.toReal_ofNat,
            ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two]; simp
      _ ≤ (2 * eLpNorm f 2 μ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eLpNorm_iSup_Icc_le_two_mul h0 hmono h1 hpos (-(N : ℤ)) N f)
            zero_le_two
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas_int, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm]
  calc (∫⁻ x, ‖⨆ n : ℤ, ‖T n f x‖ₑ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      = (∫⁻ x, (⨆ n : ℤ, ‖T n f x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by simp
    _ ≤ ((2 * eLpNorm f 2 μ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlint (by norm_num)
    _ = 2 * eLpNorm f 2 μ := by rw [← ENNReal.rpow_mul]; norm_num

end MaximalInequality

section EnergyBounds

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

private lemma sum_diff_Icc_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℤ → H →L[ℂ] H) {a b : ℤ} (hab : a + 1 ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) = T a - T b := by
  refine int_le_ind (P := fun b ↦ ∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) = T a - T b)
    hab (by simp) fun k hak ih ↦ ?_
  rw [Icc_succ_eq_insert hak, Finset.sum_insert (by simp), ih]
  simp only [add_sub_cancel_right]; abel

private lemma telescope_energy_Icc (q : ℤ → ℤ → ℝ) {a b : ℤ} (hab : a + 1 ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (q (k - 1) k - q k k) =
      q a (a + 1) - q b b + ∑ k ∈ Finset.Ico (a + 1) b, (q k (k + 1) - q k k) := by
  refine int_le_ind (P := fun b ↦ ∑ k ∈ Finset.Icc (a + 1) b, (q (k - 1) k - q k k) =
    q a (a + 1) - q b b + ∑ k ∈ Finset.Ico (a + 1) b, (q k (k + 1) - q k k))
    hab (by simp) fun k hak ih ↦ ?_
  rw [Icc_succ_eq_insert hak, Finset.sum_insert (by simp), ih, Ico_succ_eq_insert hak,
    Finset.sum_insert (by simp)]
  simp only [add_sub_cancel_right]; ring

private lemma energy_step_cs {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    {a b : ℤ} (hab : a + 1 ≤ b) (h : ℤ → Lp ℂ 2 μ) :
    ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤
      ‖h (a + 1)‖ ^ 2 +
        ∑ k ∈ Finset.Ico (a + 1) b,
          (RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ) := by
  have hD_pos : ∀ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k).IsPositive := fun k _ ↦ by
    have hk := hmono (k - 1); rw [sub_add_cancel] at hk; exact ContinuousLinearMap.le_def.mp hk
  have hD_sum : ∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) ≤ 1 := by
    rw [sum_diff_Icc_eq T hab]
    have hle : T a - T b ≤ T a := by
      rw [ContinuousLinearMap.le_def]
      simpa using ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 b)
    exact hle.trans (h1 a)
  have hcs := ContinuousLinearMap.norm_sum_sq_le_sum_re_inner (Finset.Icc (a + 1) b)
    (fun k ↦ T (k - 1) - T k) h hD_pos hD_sum
  have htele : ∑ k ∈ Finset.Icc (a + 1) b, RCLike.re ⟪(T (k - 1) - T k) (h k), h k⟫_ℂ =
      RCLike.re ⟪T a (h (a + 1)), h (a + 1)⟫_ℂ - RCLike.re ⟪T b (h b), h b⟫_ℂ +
        ∑ k ∈ Finset.Ico (a + 1) b,
          (RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ) := by
    have hrew : ∑ k ∈ Finset.Icc (a + 1) b, RCLike.re ⟪(T (k - 1) - T k) (h k), h k⟫_ℂ =
        ∑ k ∈ Finset.Icc (a + 1) b,
          (RCLike.re ⟪T (k - 1) (h k), h k⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [inner_sub_left, map_sub]
    rw [hrew]
    exact telescope_energy_Icc (fun i j ↦ RCLike.re ⟪T i (h j), h j⟫_ℂ) hab
  have hTa : RCLike.re ⟪T a (h (a + 1)), h (a + 1)⟫_ℂ ≤ ‖h (a + 1)‖ ^ 2 := by
    have hle := (ContinuousLinearMap.le_def.mp (h1 a)).re_inner_nonneg_left (h (a + 1))
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq] at hle
    linarith
  have hTb : 0 ≤ RCLike.re ⟪T b (h b), h b⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 b)).re_inner_nonneg_left (h b)
  linarith

/-- `L²` energy bound for monotone positive-operator increments `D k = T (k - 1) - T k`:
if `0 ≤ T (n + 1) ≤ T n ≤ 1` are positivity-preserving, `0 ≤ H` a.e., and `‖h k‖ ≤ H.re` a.e.
for `k ∈ Finset.Icc (a + 1) b`, then
`‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤ ‖H‖ ^ 2 + 4 * ‖H‖ * ‖W‖`,
where `W = ∑ k ∈ Finset.Ico (a + 1) b, normLpPositiveOperator (h (k + 1) - h k)`. -/
theorem norm_sum_diff_sq_le_energy {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n)
    (h1 : ∀ n : ℤ, T n ≤ 1) (hpos : ∀ n : ℤ, IsPositivityPreserving (T n))
    (a b : ℤ) (h : ℤ → Lp ℂ 2 μ) {H : Lp ℂ 2 μ} (hH : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hh : ∀ k ∈ Finset.Icc (a + 1) b, ∀ᵐ x ∂μ, ‖h k x‖ ≤ (H x).re) :
    ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤
      ‖H‖ ^ 2 +
        4 * ‖H‖ * ‖∑ k ∈ Finset.Ico (a + 1) b, normLpPositiveOperator (h (k + 1) - h k)‖ := by
  by_cases hab : a + 1 ≤ b
  · set W : Lp ℂ 2 μ := ∑ k ∈ Finset.Ico (a + 1) b, normLpPositiveOperator (h (k + 1) - h k)
    have hstep := energy_step_cs h0 hmono h1 hab h
    have hfirst : ‖h (a + 1)‖ ^ 2 ≤ ‖H‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top H)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [hh (a + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)] with _ hx
      exact hx.trans (Complex.re_le_norm _)
    have hquad_each : ∀ k ∈ Finset.Ico (a + 1) b,
        RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ ≤
          2 * ∫ x, ‖(h (k + 1) - h k) x‖ * (T k H x).re ∂μ := fun k hk ↦ by
      have hk_mem := Finset.mem_Ico.mp hk
      have hbd := abs_re_inner_sub_le_two_mul_integral
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 k)).isSelfAdjoint (hpos k) hH
        (hh (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hh k (Finset.mem_Icc.mpr ⟨hk_mem.1, by omega⟩))
      have heq : ∫ x, ‖h (k + 1) x - h k x‖ * (T k H x).re ∂μ =
          ∫ x, ‖(h (k + 1) - h k) x‖ * (T k H x).re ∂μ :=
        integral_congr_ae <| (Lp.coeFn_sub (h (k + 1)) (h k)).mono fun _ hx ↦ by
          dsimp only; rw [hx, Pi.sub_apply]
      rw [heq] at hbd; exact (le_abs_self _).trans hbd
    have hint_each : ∀ k ∈ Finset.Ico (a + 1) b,
        Integrable (fun x ↦ ‖(h (k + 1) - h k) x‖ * (T k H x).re) μ := fun k _ ↦
      (integrable_norm_sub_mul_re_apply (hpos k) (h (k + 1)) (h k) hH).congr <|
        (Lp.coeFn_sub (h (k + 1)) (h k)).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]
    have hsub : Finset.Ico (a + 1) b ⊆ Finset.Icc a b := fun k hk ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
    have hmax : (eLpNorm (fun x ↦ ⨆ k ∈ Finset.Icc a b, ‖T k H x‖ₑ) 2 μ).toReal ≤ 2 * ‖H‖ := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Lp.eLpNorm_ne_top H))
        (eLpNorm_iSup_Icc_le_two_mul h0 hmono h1 hpos a b H)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Lp.norm_def] at this
    have hsum_bound :
        ∑ k ∈ Finset.Ico (a + 1) b,
          (RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ) ≤
          4 * ‖H‖ * ‖W‖ := by
      calc ∑ k ∈ Finset.Ico (a + 1) b,
              (RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ)
          ≤ 2 * ∑ k ∈ Finset.Ico (a + 1) b,
              ∫ x, ‖(h (k + 1) - h k) x‖ * (T k H x).re ∂μ := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hquad_each
        _ ≤ 2 * (‖W‖ * (eLpNorm (fun x ↦ ⨆ k ∈ Finset.Icc a b, ‖T k H x‖ₑ) 2 μ).toReal) :=
            mul_le_mul_of_nonneg_left
              (sum_integral_norm_mul_re_le _ _ hsub (fun k ↦ h (k + 1) - h k) (fun k ↦ T k H)
                hint_each) zero_le_two
        _ ≤ 2 * (‖W‖ * (2 * ‖H‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (norm_nonneg _)) zero_le_two
        _ = 4 * ‖H‖ * ‖W‖ := by ring
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero, zero_pow two_ne_zero]; positivity

/-- Generalized `L∞`-bounded energy bound for monotone increments `D k = T (k - 1) - T k`:
under `0 ≤ T (n + 1) ≤ T n ≤ 1` and a uniform `L∞` operator bound `K ≥ 0`, if `‖h k‖ ≤ 1` a.e.
on `Finset.Icc (a + 1) b` and `W = ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) - h k‖` is integrable,
then
`‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤ ‖h (a + 1)‖ ^ 2 + 2 * K * ∫ W`. -/
theorem norm_sum_diff_sq_le_bounded_energy_of_Linfty {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ℝ} (hK0 : 0 ≤ K)
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal K * eLpNorm g ⊤ μ)
    (a b : ℤ) (h : ℤ → Lp ℂ 2 μ)
    (hh : ∀ k ∈ Finset.Icc (a + 1) b, ∀ᵐ x ∂μ, ‖h k x‖ ≤ 1)
    (hW : Integrable (fun x ↦ ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖) μ) :
    ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤
      ‖h (a + 1)‖ ^ 2 +
        2 * K * ∫ x, ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖ ∂μ := by
  by_cases hab : a + 1 ≤ b
  · have hstep := energy_step_cs h0 hmono h1 hab h
    have hT_le_K : ∀ n : ℤ, ∀ j ∈ Finset.Icc (a + 1) b, ∀ᵐ x ∂μ, ‖T n (h j) x‖ ≤ K := by
      intro n j hj
      have hj_top : eLpNorm (h j) ⊤ μ ≤ 1 := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (h j)), ← ENNReal.ofReal_one]
        exact eLpNormEssSup_le_of_ae_bound (hh j hj)
      have hTn : eLpNorm (T n (h j)) ⊤ μ ≤ ENNReal.ofReal K :=
        (hK n (h j) (hj_top.trans_lt ENNReal.one_lt_top)).trans
          (by simpa using mul_le_mul_of_nonneg_left hj_top zero_le)
      have hae : ∀ᵐ x ∂μ, ‖T n (h j) x‖ₑ ≤ ENNReal.ofReal K :=
        ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hTn)
      filter_upwards [hae] with _ hx
      rw [← ofReal_norm] at hx; exact (ENNReal.ofReal_le_ofReal_iff hK0).mp hx
    have hint_each : ∀ k ∈ Finset.Ico (a + 1) b,
        Integrable (fun x ↦ ‖h (k + 1) x - h k x‖) μ := fun k hk ↦
      hW.mono' ((Lp.aestronglyMeasurable (h (k + 1))).sub (Lp.aestronglyMeasurable (h k))).norm
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact Finset.single_le_sum (f := fun j ↦ ‖h (j + 1) x - h j x‖)
            (fun _ _ ↦ norm_nonneg _) hk)
    have hquad_each : ∀ k ∈ Finset.Ico (a + 1) b,
        RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ ≤
          2 * K * ∫ x, ‖h (k + 1) x - h k x‖ ∂μ := fun k hk ↦ by
      have hk_mem := Finset.mem_Ico.mp hk
      have hbd := abs_re_inner_sub_le_two_mul_integral_of_ae_bound (b := fun _ ↦ K)
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (h0 k)).isSelfAdjoint
        (hT_le_K k (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hT_le_K k k (Finset.mem_Icc.mpr ⟨hk_mem.1, by omega⟩))
        ((hint_each k hk).mul_const K)
      rw [integral_mul_const] at hbd
      exact (le_abs_self _).trans (hbd.trans_eq (by ring))
    have hsum_bound :
        ∑ k ∈ Finset.Ico (a + 1) b,
          (RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ) ≤
          2 * K * ∫ x, ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖ ∂μ := by
      calc ∑ k ∈ Finset.Ico (a + 1) b,
              (RCLike.re ⟪T k (h (k + 1)), h (k + 1)⟫_ℂ - RCLike.re ⟪T k (h k), h k⟫_ℂ)
          ≤ ∑ k ∈ Finset.Ico (a + 1) b, (2 * K * ∫ x, ‖h (k + 1) x - h k x‖ ∂μ) :=
            Finset.sum_le_sum hquad_each
        _ = 2 * K * ∫ x, ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖ ∂μ := by
            rw [← Finset.mul_sum, integral_finsetSum _ hint_each]
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.Ico_eq_empty (by omega)]; simp

/-- Sub-Markov `L∞`-bounded energy bound for monotone increments `D k = T (k - 1) - T k`:
under `0 ≤ T (n + 1) ≤ T n ≤ 1`, positivity preservation, and the sub-Markov property, if
`‖h k‖ ≤ 1` a.e. on `Finset.Icc (a + 1) b` and `W = ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) - h k‖`
is integrable, then
`‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤ ‖h (a + 1)‖ ^ 2 + 2 * ∫ W`. -/
theorem norm_sum_diff_sq_le_bounded_energy {T : ℤ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h0 : ∀ n : ℤ, 0 ≤ T n) (hmono : ∀ n : ℤ, T (n + 1) ≤ T n) (h1 : ∀ n : ℤ, T n ≤ 1)
    (hpos : ∀ n : ℤ, IsPositivityPreserving (T n)) (hsub : ∀ n : ℤ, IsSubMarkov (T n))
    (a b : ℤ) (h : ℤ → Lp ℂ 2 μ)
    (hh : ∀ k ∈ Finset.Icc (a + 1) b, ∀ᵐ x ∂μ, ‖h k x‖ ≤ 1)
    (hW : Integrable (fun x ↦ ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖) μ) :
    ‖∑ k ∈ Finset.Icc (a + 1) b, (T (k - 1) - T k) (h k)‖ ^ 2 ≤
      ‖h (a + 1)‖ ^ 2 +
        2 * ∫ x, ∑ k ∈ Finset.Ico (a + 1) b, ‖h (k + 1) x - h k x‖ ∂μ := by
  have hK : ∀ n : ℤ, ∀ g : Lp ℂ 2 μ,
      eLpNorm g ⊤ μ < ⊤ → eLpNorm (T n g) ⊤ μ ≤ ENNReal.ofReal 1 * eLpNorm g ⊤ μ := fun n g _ ↦ by
    rw [ENNReal.ofReal_one, one_mul]
    exact (hpos n).eLpNorm_top_le_of_isSubMarkov (hsub n) g
  simpa using norm_sum_diff_sq_le_bounded_energy_of_Linfty zero_le_one h0 hmono h1 hK a b h hh hW

end EnergyBounds

end MeasureTheory.Lp
