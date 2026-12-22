module

public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Signed-Square Wasserstein Reduction and One-Dimensional Dyadic CDF Telescoping

This module establishes two reusable analytic tools for one-dimensional Wasserstein optimal
transport on `ℝ` under standard Lean axioms:

1. **Signed-square $W_2$--$W_1$ reduction**: `MeasureTheory.signedSquareEquiv` (`y ↦ y * |y|`,
   inverse `z ↦ Real.sign z * Real.sqrt |z|`), the pointwise quadratic-to-linear distortion bound
   `(x - y) ^ 2 ≤ 2 * |signedSquareEquiv x - signedSquareEquiv y|`, and the transport comparison
   `W₂(μ, ν) ^ 2 ≤ 2 * W₁(μ.map signedSquareEquiv, ν.map signedSquareEquiv)`.
2. **One-dimensional CDF tail truncation and dyadic telescoping**: outer-tail `L¹` CDF truncation
   outside `(-M, M]` (`MeasureTheory.lintegral_enorm_cdf_sub_tail_le`) and multiscale dyadic CDF
   telescoping on `(m, m + 1]` (`MeasureTheory.setIntegral_abs_cdf_sub_Ioc_le_dyadic`).

## Main declarations

- `MeasureTheory.signedSquareEquiv`, `MeasureTheory.signedSquareEquiv_def`,
  `MeasureTheory.signedSquareEquiv_apply`, `MeasureTheory.signedSquareEquiv_symm_apply`,
  `MeasureTheory.sq_sub_le_two_mul_abs_signedSquare_sub`,
  `MeasureTheory.wassersteinEDist_two_sq_le_two_mul_wassersteinEDist_one_map`.
- `MeasureTheory.lintegral_enorm_cdf_sub_tail_le`,
  `MeasureTheory.setIntegral_abs_cdf_sub_Ioc_le_dyadic`.

## References

* Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang, *A Distributionally Robust
  Optimization Approach to Quick Response Models under Demand Uncertainty*, arXiv:2508.00541
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Signed-square measurable equivalence and $W_2$--$W_1$ reduction -/

section SignedSquare

private lemma measurable_real_sign : Measurable Real.sign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma signedSquare_left_inv (y : ℝ) :
    Real.sign (y * |y|) * Real.sqrt |(y * |y|)| = y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hneg : y * |y| < 0 := by rw [abs_of_neg hy]; nlinarith
    rw [Real.sign_of_neg hneg, abs_of_neg hneg, abs_of_neg hy,
      show -(y * -y) = (-y) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  · simp
  · have hpos : 0 < y * |y| := by rw [abs_of_pos hy]; nlinarith
    rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos, abs_of_pos hy, ← sq, Real.sqrt_sq hy.le]

private lemma signedSquare_right_inv (z : ℝ) :
    (Real.sign z * Real.sqrt |z|) * |(Real.sign z * Real.sqrt |z|)| = z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Real.sign_of_neg hz, abs_of_neg hz, show -1 * Real.sqrt (-z) = -Real.sqrt (-z) by ring,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-z)), neg_mul, ← sq, Real.sq_sqrt (by linarith)]
    ring
  · simp
  · rw [Real.sign_of_pos hz, one_mul, abs_of_pos hz, abs_of_nonneg (Real.sqrt_nonneg z), ← sq,
      Real.sq_sqrt hz.le]

/-- Signed-square Borel measurable equivalence `ℝ ≃ᵐ ℝ` mapping `y ↦ y * |y|` with inverse
`z ↦ Real.sign z * Real.sqrt |z|`. -/
def signedSquareEquiv : ℝ ≃ᵐ ℝ where
  toFun y := y * |y|
  invFun z := Real.sign z * Real.sqrt |z|
  left_inv := signedSquare_left_inv
  right_inv := signedSquare_right_inv
  measurable_toFun := (continuous_id.mul continuous_abs).measurable
  measurable_invFun :=
    measurable_real_sign.mul (Real.continuous_sqrt.measurable.comp continuous_abs.measurable)

/-- Definitional unfolding of `MeasureTheory.signedSquareEquiv` as a bare map `ℝ → ℝ`. -/
theorem signedSquareEquiv_def : (signedSquareEquiv : ℝ → ℝ) = fun y ↦ y * |y| := by rfl

/-- Evaluation of `MeasureTheory.signedSquareEquiv`. -/
@[simp, grind =]
theorem signedSquareEquiv_apply (y : ℝ) : signedSquareEquiv y = y * |y| := by rfl

/-- Evaluation of `MeasureTheory.signedSquareEquiv.symm`. -/
@[simp, grind =]
theorem signedSquareEquiv_symm_apply (z : ℝ) :
    signedSquareEquiv.symm z = Real.sign z * Real.sqrt |z| := by rfl

/-- Pointwise quadratic-to-linear distortion inequality for `MeasureTheory.signedSquareEquiv`:
`(x - y) ^ 2 ≤ 2 * |signedSquareEquiv x - signedSquareEquiv y|` for all `x, y : ℝ`. -/
theorem sq_sub_le_two_mul_abs_signedSquare_sub (x y : ℝ) :
    (x - y) ^ 2 ≤ 2 * |signedSquareEquiv x - signedSquareEquiv y| := by
  rw [signedSquareEquiv_apply, signedSquareEquiv_apply]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (y - x), mul_nonneg hx (sub_nonneg.2 hxy)]
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (x - y), mul_nonneg hy (sub_nonneg.2 hyx)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by nlinarith)]
    nlinarith [sq_nonneg (x + y)]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by nlinarith)]
    nlinarith [sq_nonneg (x + y)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (y - x), mul_nonneg (neg_nonneg.2 hy) (sub_nonneg.2 hxy)]
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (x - y), mul_nonneg (neg_nonneg.2 hx) (sub_nonneg.2 hyx)]

/-- **Signed-square $W_2$--$W_1$ comparison on `ℝ`.** For any Borel probability measures `μ, ν` on
`ℝ`, `W₂(μ, ν) ^ 2 ≤ 2 * W₁(μ.map signedSquareEquiv, ν.map signedSquareEquiv)`. -/
theorem wassersteinEDist_two_sq_le_two_mul_wassersteinEDist_one_map (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≤
      2 * TauCeti.wassersteinEDist 1 (μ.map signedSquareEquiv) (ν.map signedSquareEquiv) := by
  let e := signedSquareEquiv
  let μ' : Measure ℝ := μ.map e
  let ν' : Measure ℝ := ν.map e
  obtain ⟨π', hπ', hπ'_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top μ' ν' ⟨μ'.prod ν', TauCeti.isCoupling_prod μ' ν'⟩
  have hπ : TauCeti.IsCoupling (π'.map (Prod.map e.symm e.symm)) μ ν := by
    simpa only [μ', ν', e.map_symm_map] using hπ'.map e.symm.measurable e.symm.measurable
  refine (show TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≤
      ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π'.map (Prod.map e.symm e.symm) by
    simpa only [ENNReal.toReal_ofNat] using TauCeti.wassersteinEDist_rpow_le_lintegral
      measurable_edist two_ne_zero ENNReal.ofNat_ne_top hπ).trans ?_
  rw [lintegral_map (measurable_edist.pow_const (2 : ℝ))
    (e.symm.measurable.prodMap e.symm.measurable)]
  calc ∫⁻ w : ℝ × ℝ, edist (e.symm w.1) (e.symm w.2) ^ (2 : ℝ) ∂π'
      ≤ ∫⁻ w : ℝ × ℝ, (2 : ℝ≥0∞) * edist w.1 w.2 ∂π' := lintegral_mono fun w ↦ by
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (by simpa only [e, MeasurableEquiv.apply_symm_apply] using
          sq_sub_le_two_mul_abs_signedSquare_sub (e.symm w.1) (e.symm w.2))
    _ = 2 * TauCeti.wassersteinEDist 1 μ' ν' := by
        rw [lintegral_const_mul 2 measurable_edist, ← hπ'_opt,
          eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
        simp only [eNorm_eq_self]

end SignedSquare

/-! ### 2. Tail truncation and 1D dyadic CDF telescoping -/

section OneDimTools

/-- **CDF outer-tail truncation bound on `ℝ`.** For any Borel probability measures `μ, ν` on `ℝ`
and threshold `M ≥ 0`, the `L¹` CDF discrepancy outside `(-M, M]` is bounded by the sum of the
excess first moments `∫⁻ z, ofReal (max (|z| - M) 0)` under `μ` and `ν`. -/
theorem lintegral_enorm_cdf_sub_tail_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (hM : 0 ≤ M) :
    ∫⁻ s in Set.Iic (-M) ∪ Set.Ioi M, ‖cdf μ s - cdf ν s‖ₑ ∂volume ≤
      ∫⁻ z, ENNReal.ofReal (max (|z| - M) 0) ∂μ +
        ∫⁻ z, ENNReal.ofReal (max (|z| - M) 0) ∂ν := by
  have hofReal_max (t : ℝ) : ENNReal.ofReal t = ENNReal.ofReal (max t 0) := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht]
    · rw [max_eq_right ht, ENNReal.ofReal_of_nonpos ht, ENNReal.ofReal_zero]
  have hdisj : Disjoint (Set.Iic (-M)) (Set.Ioi M) :=
    Set.disjoint_left.2 fun _ (hs1 : _ ≤ -M) (hs2 : M < _) ↦ by linarith
  rw [lintegral_union measurableSet_Ioi hdisj]
  have hright (η : Measure ℝ) [IsProbabilityMeasure η] :
      ∫⁻ s in Set.Ioi M, η (Set.Ioi s) ∂volume = ∫⁻ z, ENNReal.ofReal (max (z - M) 0) ∂η := by
    have hswap : ∫⁻ s in Set.Ioi M, ∫⁻ z, (Set.Ioi s).indicator 1 z ∂η ∂volume =
        ∫⁻ z, ∫⁻ s in Set.Ioi M, (Set.Ioi s).indicator 1 z ∂volume ∂η :=
      lintegral_lintegral_swap (by
        rw [show (uncurry fun s z ↦ (Set.Ioi s).indicator (1 : ℝ → ℝ≥0∞) z) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator 1 by ext ⟨s, z⟩; simp [Set.indicator_apply]]
        exact (measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)
          ).aemeasurable)
    refine ((lintegral_congr fun s ↦ (lintegral_indicator_one measurableSet_Ioi).symm).trans
      hswap).trans (lintegral_congr fun z ↦ ?_)
    rw [← lintegral_indicator measurableSet_Ioi,
      show (Set.Ioi M).indicator (fun s ↦ (Set.Ioi s).indicator (1 : ℝ → ℝ≥0∞) z) =
        (Set.Ioo M z).indicator 1 by
        ext s; by_cases hsM : M < s <;> by_cases hsz : s < z <;> simp [hsM, hsz],
      lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, hofReal_max]
  have hleft (η : Measure ℝ) [IsProbabilityMeasure η] :
      ∫⁻ s in Set.Iic (-M), η (Set.Iic s) ∂volume = ∫⁻ z, ENNReal.ofReal (max (-M - z) 0) ∂η := by
    have hswap : ∫⁻ s in Set.Iic (-M), ∫⁻ z, (Set.Iic s).indicator 1 z ∂η ∂volume =
        ∫⁻ z, ∫⁻ s in Set.Iic (-M), (Set.Iic s).indicator 1 z ∂volume ∂η :=
      lintegral_lintegral_swap (by
        rw [show (uncurry fun s z ↦ (Set.Iic s).indicator (1 : ℝ → ℝ≥0∞) z) =
            {p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 by ext ⟨s, z⟩; simp [Set.indicator_apply]]
        exact (measurable_const.indicator (measurableSet_le measurable_snd measurable_fst)
          ).aemeasurable)
    refine ((lintegral_congr fun s ↦ (lintegral_indicator_one measurableSet_Iic).symm).trans
      hswap).trans (lintegral_congr fun z ↦ ?_)
    rw [← lintegral_indicator measurableSet_Iic,
      show (Set.Iic (-M)).indicator (fun s ↦ (Set.Iic s).indicator (1 : ℝ → ℝ≥0∞) z) =
        (Set.Icc z (-M)).indicator 1 by
        ext s; by_cases hsM : s ≤ -M <;> by_cases hzs : z ≤ s <;> simp [hsM, hzs],
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, hofReal_max]
  have hIic : ∫⁻ s in Set.Iic (-M), ‖cdf μ s - cdf ν s‖ₑ ∂volume ≤
      ∫⁻ z, ENNReal.ofReal (max (-M - z) 0) ∂μ + ∫⁻ z, ENNReal.ofReal (max (-M - z) 0) ∂ν := by
    refine (lintegral_mono (g := fun s ↦ μ (Set.Iic s) + ν (Set.Iic s)) fun s ↦ ?_).trans_eq ?_
    · dsimp; rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real_def, ← Measure.real_def,
        ← cdf_eq_real, ← cdf_eq_real, ← ENNReal.ofReal_add (cdf_nonneg μ s) (cdf_nonneg ν s)]
      exact ENNReal.ofReal_le_ofReal (abs_le.2
        ⟨by linarith [cdf_nonneg μ s, cdf_nonneg ν s],
          by linarith [cdf_nonneg μ s, cdf_nonneg ν s]⟩)
    · rw [lintegral_add_left (Monotone.measurable fun _ _ h ↦ measure_mono (Iic_subset_Iic.2 h)),
        hleft μ, hleft ν]
  have hIoi : ∫⁻ s in Set.Ioi M, ‖cdf μ s - cdf ν s‖ₑ ∂volume ≤
      ∫⁻ z, ENNReal.ofReal (max (z - M) 0) ∂μ + ∫⁻ z, ENNReal.ofReal (max (z - M) 0) ∂ν := by
    refine (lintegral_mono (g := fun s ↦ μ (Set.Ioi s) + ν (Set.Ioi s)) fun s ↦ ?_).trans_eq ?_
    · dsimp; rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real_def, ← Measure.real_def,
        Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf,
        ← ENNReal.ofReal_add (sub_nonneg.2 (cdf_le_one μ s)) (sub_nonneg.2 (cdf_le_one ν s))]
      exact ENNReal.ofReal_le_ofReal (abs_le.2
        ⟨by linarith [cdf_le_one μ s, cdf_le_one ν s],
          by linarith [cdf_le_one μ s, cdf_le_one ν s]⟩)
    · rw [lintegral_add_left (Antitone.measurable fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)),
        hright μ, hright ν]
  have hcomb (η : Measure ℝ) :
      ∫⁻ z, ENNReal.ofReal (max (-M - z) 0) ∂η + ∫⁻ z, ENNReal.ofReal (max (z - M) 0) ∂η =
        ∫⁻ z, ENNReal.ofReal (max (|z| - M) 0) ∂η := by
    rw [← lintegral_add_left (f := fun z ↦ ENNReal.ofReal (max (-M - z) 0)) (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]; congr 1
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz, max_eq_right (by linarith : z - M ≤ 0), add_zero]; ring_nf
    · rw [abs_of_nonneg hz, max_eq_right (by linarith : -M - z ≤ 0), zero_add]
  exact (add_le_add hIic hIoi).trans_eq (by rw [add_add_add_comm, hcomb μ, hcomb ν])

private lemma integrableOn_abs_cdf_sub_Ioc (μ ν : Measure ℝ) (a b : ℝ) :
    IntegrableOn (fun s ↦ |cdf μ s - cdf ν s|) (Set.Ioc a b) volume := by
  have hm : Measurable fun s ↦ |cdf μ s - cdf ν s| :=
    continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)
  have : Fact (volume (Set.Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_le.2 ⟨by linarith [cdf_nonneg μ s, cdf_le_one ν s],
    by linarith [cdf_le_one μ s, cdf_nonneg ν s]⟩

private lemma setIntegral_abs_cdf_sub_Ioc_le_add_measureReal (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Set.Ioc a b, |cdf μ s - cdf ν s| ≤
      (b - a) * (|cdf μ a - cdf ν a| + μ.real (Set.Ioc a b) + ν.real (Set.Ioc a b)) := by
  let C := |cdf μ a - cdf ν a| + μ.real (Set.Ioc a b) + ν.real (Set.Ioc a b)
  have hpt : ∀ s ∈ Set.Ioc a b, |cdf μ s - cdf ν s| ≤ C := fun s hs ↦ by
    have hμ0 : 0 ≤ cdf μ s - cdf μ a := sub_nonneg.2 (monotone_cdf μ hs.1.le)
    have hν0 : 0 ≤ cdf ν s - cdf ν a := sub_nonneg.2 (monotone_cdf ν hs.1.le)
    have hμ1 : cdf μ s - cdf μ a ≤ μ.real (Set.Ioc a b) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub μ hab]; exact sub_le_sub_right (monotone_cdf μ hs.2) _
    have hν1 : cdf ν s - cdf ν a ≤ ν.real (Set.Ioc a b) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub ν hab]; exact sub_le_sub_right (monotone_cdf ν hs.2) _
    rw [show cdf μ s - cdf ν s = (cdf μ a - cdf ν a) + ((cdf μ s - cdf μ a) - (cdf ν s - cdf ν a))
      by ring]
    have hdiff : |(cdf μ s - cdf μ a) - (cdf ν s - cdf ν a)| ≤
        μ.real (Set.Ioc a b) + ν.real (Set.Ioc a b) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact (abs_add_le _ _).trans (by dsimp [C]; linarith)
  exact (setIntegral_mono_on (integrableOn_abs_cdf_sub_Ioc μ ν a b)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hpt).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.2 hab)])

private lemma sum_range_two_mul (n : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * n), g j = ∑ j ∈ Finset.range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

/-- **Unit-interval dyadic CDF telescoping bound on `ℝ`.** For any Borel probability measures
`μ, ν` on `ℝ`, integer `m : ℤ`, and dyadic depth `K : ℕ`, the `L¹` distance between `cdf μ` and
`cdf ν` on `Set.Ioc (m : ℝ) (m + 1)` is bounded by the left-endpoint discrepancy at `m`, the
weighted dyadic cell differences across levels `1 ≤ k ≤ K`, and the scale-`2⁻ᴷ` mass remainder. -/
theorem setIntegral_abs_cdf_sub_Ioc_le_dyadic (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (m : ℤ) (K : ℕ) :
    ∫ s in Set.Ioc (m : ℝ) (m + 1), |cdf μ s - cdf ν s| ≤
      |cdf μ m - cdf ν m| +
        (∑ k ∈ Finset.Icc 1 K, (2 : ℝ)⁻¹ ^ k *
          ∑ j ∈ Finset.range (2 ^ k),
            |μ.real (Set.Ioc ((m : ℝ) + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                ((m : ℝ) + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k)) -
              ν.real (Set.Ioc ((m : ℝ) + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                ((m : ℝ) + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k))|) +
        (2 : ℝ)⁻¹ ^ K * (μ.real (Set.Ioc (m : ℝ) (m + 1)) + ν.real (Set.Ioc (m : ℝ) (m + 1))) := by
  let x : ℕ → ℕ → ℝ := fun k j ↦ (m : ℝ) + (j : ℝ) * (2 : ℝ)⁻¹ ^ k
  have hx_le (k j) : x k j ≤ x k (j + 1) := by
    dsimp [x]; rw [Nat.cast_add_one]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
  have hx_sub (k j) : x k (j + 1) - x k j = (2 : ℝ)⁻¹ ^ k := by
    dsimp [x]; rw [Nat.cast_add_one]; ring
  have hx_zero (k) : x k 0 = (m : ℝ) := by simp [x]
  have hx_top (k) : x k (2 ^ k) = (m : ℝ) + 1 := by
    dsimp [x]; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  let S (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (2 ^ k), |cdf μ (x k j) - cdf ν (x k j)|
  let D (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (2 ^ k),
    |μ.real (Set.Ioc (x k j) ((m : ℝ) + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k)) -
      ν.real (Set.Ioc (x k j) ((m : ℝ) + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k))|
  have hpart : ∫ s in Set.Ioc (m : ℝ) (m + 1), |cdf μ s - cdf ν s| ≤
      S K + (2 : ℝ)⁻¹ ^ K *
        (μ.real (Set.Ioc (m : ℝ) (m + 1)) + ν.real (Set.Ioc (m : ℝ) (m + 1))) := by
    have hint : ∀ j < 2 ^ K, IntervalIntegrable (fun s ↦ |cdf μ s - cdf ν s|) volume
        (x K j) (x K (j + 1)) := fun j _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_le K j)).2
        (integrableOn_abs_cdf_sub_Ioc μ ν _ _)
    have htel (η : Measure ℝ) [IsProbabilityMeasure η] :
        ∑ j ∈ Finset.range (2 ^ K), η.real (Set.Ioc (x K j) (x K (j + 1))) =
          η.real (Set.Ioc (m : ℝ) (m + 1)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ Measure.measureReal_Ioc_eq_cdf_sub η (hx_le K j),
        Finset.sum_range_sub (fun j ↦ cdf η (x K j)), hx_top K, hx_zero K,
        ← Measure.measureReal_Ioc_eq_cdf_sub η (by linarith)]
    conv_lhs =>
      rw [← intervalIntegral.integral_of_le (by linarith : (m : ℝ) ≤ m + 1), ← hx_top K,
        ← hx_zero K, ← intervalIntegral.sum_integral_adjacent_intervals hint,
        Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_of_le (hx_le K j)]
    refine (Finset.sum_le_sum (g := fun j ↦ (2 : ℝ)⁻¹ ^ K *
        (|cdf μ (x K j) - cdf ν (x K j)| + μ.real (Set.Ioc (x K j) (x K (j + 1))) +
          ν.real (Set.Ioc (x K j) (x K (j + 1))))) fun j _ ↦ ?_).trans_eq ?_
    · simpa only [hx_sub K j] using setIntegral_abs_cdf_sub_Ioc_le_add_measureReal μ ν (hx_le K j)
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, htel μ, htel ν]
      dsimp [S]; ring
  have hstep (k) : S (k + 1) ≤ S k + D (k + 1) := by
    have hx_even (j) : x (k + 1) (2 * j) = x k j := by dsimp [x]; push_cast; rw [pow_succ]; ring
    let g (j' : ℕ) : ℝ :=
      |μ.real (Set.Ioc (x (k + 1) j') ((m : ℝ) + ((j' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1))) -
        ν.real (Set.Ioc (x (k + 1) j') ((m : ℝ) + ((j' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)))|
    have hodd (j) : |cdf μ (x (k + 1) (2 * j + 1)) - cdf ν (x (k + 1) (2 * j + 1))| ≤
        |cdf μ (x k j) - cdf ν (x k j)| + g (2 * j) := by
      have hμ_sub := Measure.measureReal_Ioc_eq_cdf_sub μ (hx_le (k + 1) (2 * j))
      have hν_sub := Measure.measureReal_Ioc_eq_cdf_sub ν (hx_le (k + 1) (2 * j))
      rw [show cdf μ (x (k + 1) (2 * j + 1)) - cdf ν (x (k + 1) (2 * j + 1)) =
          (cdf μ (x (k + 1) (2 * j)) - cdf ν (x (k + 1) (2 * j))) +
            (μ.real (Set.Ioc (x (k + 1) (2 * j)) (x (k + 1) (2 * j + 1))) -
              ν.real (Set.Ioc (x (k + 1) (2 * j)) (x (k + 1) (2 * j + 1)))) by linarith]
      refine (abs_add_le _ _).trans ?_
      dsimp [g]; rw [hx_even j, show x (k + 1) (2 * j + 1) =
        (m : ℝ) + (((2 * j : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) by dsimp [x]; rw [Nat.cast_add_one]]
    have hsum_le : ∑ j' ∈ Finset.range (2 ^ (k + 1)),
          |cdf μ (x (k + 1) j') - cdf ν (x (k + 1) j')| ≤
        2 * (∑ j ∈ Finset.range (2 ^ k), |cdf μ (x k j) - cdf ν (x k j)|) +
          ∑ j' ∈ Finset.range (2 ^ (k + 1)), g j' := by
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, sum_range_two_mul, sum_range_two_mul]
      refine (Finset.sum_le_sum (g := fun j ↦
          2 * |cdf μ (x k j) - cdf ν (x k j)| + (g (2 * j) + g (2 * j + 1))) fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
      have hg_nn : 0 ≤ g (2 * j + 1) := abs_nonneg _
      rw [hx_even j]; linarith [hodd j, hg_nn]
    exact (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (by norm_num) _)).trans_eq
      (by dsimp [S, D, g]; rw [pow_succ]; ring)
  have hind_K (k) : S k ≤ |cdf μ m - cdf ν m| + ∑ l ∈ Finset.Icc 1 k, D l := by
    induction k with
    | zero => simp [S, x]
    | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]; linarith [hstep k]
  have hK := hind_K K; dsimp [D, x] at hK; linarith [hpart, hK]

end OneDimTools

end MeasureTheory
