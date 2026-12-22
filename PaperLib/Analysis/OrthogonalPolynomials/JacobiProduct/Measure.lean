module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct.Koornwinder

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis

/-!
# Jacobi Product Probability Measure Kernel

Constructs the `(0, β)` Jacobi product probability-measure kernel on `[-1, 1]` for
`-1 / 2 ≤ β ≤ 0`, building on the product formulas and Koornwinder weight in
`PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct.Basic` and
`PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct.Koornwinder`:
* `Polynomial.jacobiProductProbMeasure` for `-1 / 2 ≤ β ≤ 0`, its probability-measure structure,
  and support in `[-1, 1]`.
* Moment action `Polynomial.integral_jacobiPoly_jacobiProductProbMeasure` on `(0, β)` Jacobi
  polynomials and weighted invariance
  `Polynomial.integral_jacobiWeight_mul_integral_jacobiProductProbMeasure` with respect to
  `(1 + t)^β`.
* Boundary non-integrability sharpness of `Polynomial.jacobiProductWeight` at `β = -1 / 2` and
  `α = β`.

## Main declarations

* `Polynomial.jacobiProductProbMeasure`, `Polynomial.jacobiProductProbMeasure_def`,
  `Polynomial.isProbabilityMeasure_jacobiProductProbMeasure`,
  `Polynomial.jacobiProductProbMeasure_compl_Icc_eq_zero`,
  `Polynomial.integral_jacobiPoly_jacobiProductProbMeasure`,
  `Polynomial.integral_jacobiWeight_mul_integral_jacobiProductProbMeasure`.
* `Polynomial.not_integrableOn_jacobiProductWeight_neg_half`,
  `Polynomial.not_integrableOn_jacobiProductWeight_diag`.

## References

* K. Castillo, P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi-Radau Functions and
  Jacobi Lebesgue Constants*, arXiv:2609.13030 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

section ProbabilityMeasureKernel

private instance isProbabilityMeasure_unitPiProbMeasure :
    IsProbabilityMeasure (ENNReal.ofReal (Real.pi⁻¹) • volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]

private lemma isProbabilityMeasure_koornwinderBaseMeasure {β : ℝ} (hβ1 : -1 / 2 < β)
    (hβ2 : β < 0) :
    IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi)).withDensity
      fun p ↦ ENNReal.ofReal (jacobiProductNormConst 0 β * jacobiProductWeight 0 β p)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_restrict MeasurableSet.univ,
    Set.univ_inter]
  have hint := (integrableOn_jacobiProductWeight hβ1 hβ2).const_mul (jacobiProductNormConst 0 β)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi)]
      fun p ↦ jacobiProductNormConst 0 β * jacobiProductWeight 0 β p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact mul_nonneg (jacobiProductNormConst_pos hβ1 hβ2).le
      (jacobiProductWeight_nonneg 0 β (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_jacobiProductWeight hβ1 hβ2,
    mul_inv_cancel₀ (jacobiProductNormConst_pos hβ1 hβ2).ne', ENNReal.ofReal_one]

private lemma chebyshevProductArg_mem_Icc {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (ψ : ℝ) :
    2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
      Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1 ∈ Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc]
  set a := Real.sqrt ((1 + x) / 2); set b := Real.sqrt ((1 - x) / 2)
  set c := Real.sqrt ((1 + y) / 2); set d := Real.sqrt ((1 - y) / 2)
  have ha2 : a ^ 2 = (1 + x) / 2 := Real.sq_sqrt (by linarith [hx.1])
  have hb2 : b ^ 2 = (1 - x) / 2 := Real.sq_sqrt (by linarith [hx.2])
  have hc2 : c ^ 2 = (1 + y) / 2 := Real.sq_sqrt (by linarith [hy.1])
  have hd2 : d ^ 2 = (1 - y) / 2 := Real.sq_sqrt (by linarith [hy.2])
  have hcs : (a * c + b * d * Real.cos ψ) ^ 2 ≤
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2 * Real.cos ψ ^ 2) := by
    nlinarith [sq_nonneg (a * d * Real.cos ψ - b * c)]
  have hcos := Real.cos_sq_le_one ψ
  have hbd : c ^ 2 + d ^ 2 * Real.cos ψ ^ 2 ≤ 1 := by nlinarith [sq_nonneg d, hc2, hd2]
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  constructor <;> nlinarith [sq_nonneg (a * c + b * d * Real.cos ψ)]

private lemma measurable_jacobiProductArg (x y : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ jacobiProductArg x y p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ jacobiProductArg x y p.1 p.2) = fun p ↦
      (1 + x) * (1 + y) / 2 + p.1 ^ 2 * ((1 - x) * (1 - y) / 2) +
        p.1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos p.2 - 1 := by
    ext p; exact jacobiProductArg_def x y p.1 p.2
  rw [h]; fun_prop

private lemma measurable_jacobiProductArg_one (x y : ℝ) :
    Measurable (fun ψ : ℝ ↦ jacobiProductArg x y 1 ψ) :=
  (measurable_jacobiProductArg x y).comp (measurable_const.prodMk measurable_id)

private lemma measurable_chebyshevArg (x y : ℝ) :
    Measurable (fun ψ : ℝ ↦ 2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
      Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1) := by fun_prop

/-- Explicit `(0, β)` Jacobi product probability measure on `ℝ` for `-1 / 2 ≤ β ≤ 0`
(defaulting outside `[-1 / 2, 0]` to `Measure.dirac x`), sending `P_j^{(0, β)}` to
`P_j^{(0, β)}(x) * P_j^{(0, β)}(y)`. -/
def jacobiProductProbMeasure (β x y : ℝ) : Measure ℝ :=
  if β = 0 then (ENNReal.ofReal (Real.pi⁻¹) • volume.restrict (Ioo (0 : ℝ) Real.pi)).map
    (fun ψ ↦ jacobiProductArg x y 1 ψ)
  else if β = -(1 / 2) then
    (ENNReal.ofReal (Real.pi⁻¹) • volume.restrict (Ioo (0 : ℝ) Real.pi)).map
      (fun ψ ↦ 2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
        Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1)
  else if -(1 / 2 : ℝ) < β ∧ β < 0 then
    ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi)).withDensity
      fun p ↦ ENNReal.ofReal (jacobiProductNormConst 0 β * jacobiProductWeight 0 β p)).map
        (fun p : ℝ × ℝ ↦ jacobiProductArg x y p.1 p.2)
  else Measure.dirac x

/-- Definitional formula for `Polynomial.jacobiProductProbMeasure`. -/
theorem jacobiProductProbMeasure_def (β x y : ℝ) :
    jacobiProductProbMeasure β x y =
      if β = 0 then (ENNReal.ofReal (Real.pi⁻¹) • volume.restrict (Ioo (0 : ℝ) Real.pi)).map
        (fun ψ ↦ jacobiProductArg x y 1 ψ)
      else if β = -(1 / 2) then
        (ENNReal.ofReal (Real.pi⁻¹) • volume.restrict (Ioo (0 : ℝ) Real.pi)).map
          (fun ψ ↦ 2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
            Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1)
      else if -(1 / 2 : ℝ) < β ∧ β < 0 then
        ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi)).withDensity
          fun p ↦ ENNReal.ofReal (jacobiProductNormConst 0 β * jacobiProductWeight 0 β p)).map
            (fun p : ℝ × ℝ ↦ jacobiProductArg x y p.1 p.2)
      else Measure.dirac x := by rfl

/-- `jacobiProductProbMeasure β x y` is a probability measure for all `β, x, y : ℝ`. -/
instance isProbabilityMeasure_jacobiProductProbMeasure (β x y : ℝ) :
    IsProbabilityMeasure (jacobiProductProbMeasure β x y) := by
  rw [jacobiProductProbMeasure_def]; split_ifs with h0 hnh hioo
  · exact (Measure.isProbabilityMeasure_map_iff
      (measurable_jacobiProductArg_one x y).aemeasurable).mpr inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_chebyshevArg x y).aemeasurable).mpr
      inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_jacobiProductArg x y).aemeasurable).mpr
      (isProbabilityMeasure_koornwinderBaseMeasure (by linarith [hioo.1]) hioo.2)
  · infer_instance

/-- For `-1 / 2 ≤ β ≤ 0` and `x, y ∈ [-1, 1]`, `jacobiProductProbMeasure β x y` assigns zero mass
to the complement of `[-1, 1]`. -/
theorem jacobiProductProbMeasure_compl_Icc_eq_zero {β x y : ℝ} (hβ₁ : -(1 / 2 : ℝ) ≤ β)
    (hβ₂ : β ≤ 0) (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    jacobiProductProbMeasure β x y (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [jacobiProductProbMeasure_def]; split_ifs with h0 hnh hioo
  · rw [Measure.map_apply (measurable_jacobiProductArg_one x y) measurableSet_Icc.compl,
      smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_Icc.compl.preimage (measurable_jacobiProductArg_one x y)),
      show (fun ψ ↦ jacobiProductArg x y 1 ψ) ⁻¹' (Icc (-1 : ℝ) 1)ᶜ ∩ Ioo (0 : ℝ) Real.pi = ∅ by
        ext ψ; simp only [mem_inter_iff, Set.mem_preimage, mem_empty_iff_false, iff_false, not_and]
        exact fun hm _ ↦ hm (jacobiProductArg_mem_Icc hx hy ⟨zero_le_one, le_rfl⟩ ψ),
      measure_empty, mul_zero]
  · rw [Measure.map_apply (measurable_chebyshevArg x y) measurableSet_Icc.compl, smul_apply,
      smul_eq_mul, Measure.restrict_apply
      (measurableSet_Icc.compl.preimage (measurable_chebyshevArg x y)),
      show (fun ψ ↦ 2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
            Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1) ⁻¹'
          (Icc (-1 : ℝ) 1)ᶜ ∩ Ioo (0 : ℝ) Real.pi = ∅ by
        ext ψ; simp only [mem_inter_iff, Set.mem_preimage, mem_empty_iff_false, iff_false, not_and]
        exact fun hm _ ↦ hm (chebyshevProductArg_mem_Icc hx hy ψ),
      measure_empty, mul_zero]
  · rw [Measure.map_apply (measurable_jacobiProductArg x y) measurableSet_Icc.compl,
      withDensity_apply _ (measurableSet_Icc.compl.preimage (measurable_jacobiProductArg x y))]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply (measurableSet_Icc.compl.preimage (measurable_jacobiProductArg x y)),
      show (fun p : ℝ × ℝ ↦ jacobiProductArg x y p.1 p.2) ⁻¹' (Icc (-1 : ℝ) 1)ᶜ ∩
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) = ∅ by
        ext p; simp only [mem_inter_iff, Set.mem_preimage, mem_prod, mem_empty_iff_false, iff_false,
          not_and]
        exact fun hm hp1 _ ↦ hm (jacobiProductArg_mem_Icc hx hy (Ioo_subset_Icc_self hp1) p.2),
      measure_empty]
  · exfalso
    rcases lt_or_eq_of_le hβ₂ with hlt2 | rfl
    · rcases lt_or_eq_of_le hβ₁ with hlt1 | rfl <;> [exact hioo ⟨hlt1, hlt2⟩; exact hnh rfl]
    · exact h0 rfl

private lemma integrable_of_continuousOn_jacobiProductProbMeasure {β x y : ℝ}
    (hβ₁ : -(1 / 2 : ℝ) ≤ β) (hβ₂ : β ≤ 0) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Integrable f (jacobiProductProbMeasure β x y) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hae : ∀ᵐ u ∂(jacobiProductProbMeasure β x y), u ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact jacobiProductProbMeasure_compl_Icc_eq_zero hβ₁ hβ₂ hx hy
  refine Integrable.of_bound (((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hf.aestronglyMeasurable measurableSet_Icc)).congr
    (by filter_upwards [hae] with u hu; simp [hu])) C
    (by filter_upwards [hae] with u hu; exact hC u hu)

private lemma integral_jacobiProductProbMeasure_of_continuousOn {β x y : ℝ}
    (hβ₁ : -(1 / 2 : ℝ) ≤ β) (hβ₂ : β ≤ 0) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ∫ u, f u ∂(jacobiProductProbMeasure β x y) =
      if β = 0 then (1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi, f (jacobiProductArg x y 1 ψ)
      else if β = -(1 / 2) then (1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi,
        f (2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
          Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1)
      else jacobiProductNormConst 0 β * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
        f (jacobiProductArg x y p.1 p.2) * jacobiProductWeight 0 β p := by
  have hfa :=
    (integrable_of_continuousOn_jacobiProductProbMeasure hβ₁ hβ₂ hx hy hf).aestronglyMeasurable
  rw [jacobiProductProbMeasure_def] at hfa ⊢
  rcases eq_or_ne β 0 with rfl | h0
  · simp only [↓reduceIte] at hfa ⊢
    rw [integral_map (measurable_jacobiProductArg_one x y).aemeasurable hfa,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le, one_div]
  · simp only [h0, ↓reduceIte] at hfa ⊢
    rcases eq_or_ne β (-(1 / 2)) with rfl | hnh
    · simp only [↓reduceIte] at hfa ⊢
      rw [integral_map (measurable_chebyshevArg x y).aemeasurable hfa, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le, one_div]
    · have hioo : -(1 / 2 : ℝ) < β ∧ β < 0 :=
        ⟨lt_of_le_of_ne hβ₁ (Ne.symm hnh), lt_of_le_of_ne hβ₂ h0⟩
      simp only [hnh, hioo, true_and, ↓reduceIte] at hfa ⊢
      rw [integral_map (measurable_jacobiProductArg x y).aemeasurable hfa]
      have hm : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (jacobiProductNormConst 0 β * jacobiProductWeight 0 β p)) := by
        refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ _)
        have h : jacobiProductWeight 0 β = fun p ↦
            (1 - p.1 ^ 2) ^ (0 - β - 1) * p.1 ^ (2 * β + 1) * (Real.sin p.2) ^ (2 * β) := by
          ext p; exact jacobiProductWeight_def 0 β p
        rw [h]; fun_prop
      rw [integral_withDensity_eq_integral_toReal_smul hm
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg
        (jacobiProductNormConst_pos (by linarith [hioo.1]) hioo.2).le
        (jacobiProductWeight_nonneg 0 β (Ioo_subset_Icc_self hp.1)
          (Ioo_subset_Icc_self hp.2)))]; ring

/-- Moment action of `jacobiProductProbMeasure β x y` on the classical `(0, β)` Jacobi
polynomials for `-1 / 2 ≤ β ≤ 0` and `x, y ∈ [-1, 1]`:
`∫ u, P_j^{(0, β)}(u) dμ_{β,x,y}(u) = P_j^{(0, β)}(x) P_j^{(0, β)}(y)`. -/
theorem integral_jacobiPoly_jacobiProductProbMeasure {β x y : ℝ} (hβ₁ : -(1 / 2 : ℝ) ≤ β)
    (hβ₂ : β ≤ 0) (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (j : ℕ) :
    ∫ u, (jacobiPoly ℝ 0 β j).eval u ∂(jacobiProductProbMeasure β x y) =
      (jacobiPoly ℝ 0 β j).eval x * (jacobiPoly ℝ 0 β j).eval y := by
  rw [integral_jacobiProductProbMeasure_of_continuousOn hβ₁ hβ₂ hx hy
    (jacobiPoly ℝ 0 β j).continuous.continuousOn]
  split_ifs with h0 hnh
  · subst h0
    simpa only [jacobiProductArg_r_one] using (jacobiPoly_zero_zero_mul_eq_integral j hx hy).symm
  · subst hnh
    exact (jacobiPoly_zero_neg_half_mul_eq_integral j hx hy).symm
  · have hioo : -(1 / 2 : ℝ) < β ∧ β < 0 :=
      ⟨lt_of_le_of_ne hβ₁ (Ne.symm hnh), lt_of_le_of_ne hβ₂ h0⟩
    have hK := jacobiPoly_div_eval_one_mul_eq_integral (by linarith [hioo.1]) hioo.2 j hx hy
    have h1 : (jacobiPoly ℝ 0 β j).eval 1 = 1 := by
      rw [eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    simpa only [h1, div_one] using hK.symm

private lemma integral_jacobiProductProbMeasure_poly_eval {β x y : ℝ} (hβ₁ : -(1 / 2 : ℝ) ≤ β)
    (hβ₂ : β ≤ 0) (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (P : ℝ[X]) :
    ∫ u, P.eval u ∂(jacobiProductProbMeasure β x y) =
      ∑ k : Fin (P.natDegree + 1),
        ((jacobiNormSq 0 β k)⁻¹ *
          ∫ z in (-1 : ℝ)..1, jacobiWeight 0 β z * P.eval z * (jacobiPoly ℝ 0 β k).eval z) *
        (jacobiPoly ℝ 0 β k).eval x * (jacobiPoly ℝ 0 β k).eval y := by
  have hdeg : P.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) := by
    by_cases hP : P = 0
    · simp [hP]
    · rw [degree_eq_natDegree hP]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have hP := poly_eq_sum_jacobiPoly (α := 0) (β := β) (by norm_num) (by linarith) (P.natDegree + 1)
    hdeg
  have hfun : (fun u ↦ P.eval u) = fun u ↦ ∑ k : Fin (P.natDegree + 1), ((jacobiNormSq 0 β k)⁻¹ *
      ∫ z in (-1 : ℝ)..1, jacobiWeight 0 β z * P.eval z * (jacobiPoly ℝ 0 β k).eval z) *
      (jacobiPoly ℝ 0 β k).eval u := by
    ext u; nth_rw 1 [hP]; rw [eval_finsetSum]
    exact sum_congr rfl fun k _ ↦ by simp [eval_mul, eval_C]
  rw [hfun, MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin (P.natDegree + 1)))
      fun k _ ↦ (integrable_of_continuousOn_jacobiProductProbMeasure hβ₁ hβ₂ hx hy
        (jacobiPoly ℝ 0 β k).continuous.continuousOn).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_jacobiPoly_jacobiProductProbMeasure hβ₁ hβ₂ hx hy k]; ring

/-- **Weighted invariance of the `(0, β)` product probability kernel**:
for `-1 / 2 ≤ β ≤ 0`, `x ∈ [-1, 1]`, and any function `f` continuous on `[-1, 1]`,
`∫ t in (-1)..1, (1 + t)^β * (∫ u, f u dμ_{β, x, t}(u)) = ∫ u in (-1)..1, (1 + u)^β * f u`. -/
theorem integral_jacobiWeight_mul_integral_jacobiProductProbMeasure {β x : ℝ}
    (hβ₁ : -(1 / 2 : ℝ) ≤ β) (hβ₂ : β ≤ 0) (hx : x ∈ Icc (-1 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, (1 + t) ^ β * (∫ u, f u ∂(jacobiProductProbMeasure β x t)) =
      ∫ u in (-1 : ℝ)..1, (1 + u) ^ β * f u := by
  let T : (ℝ → ℝ) → ℝ → ℝ := fun g t ↦ ∫ u, g u ∂(jacobiProductProbMeasure β x t)
  have hβ_gt : -1 < β := by linarith
  have hw_int_fn : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc (-1 : ℝ) 1) →
      IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ β * g t) volume (-1) 1 := fun {g} hg ↦ by
    simpa using intervalIntegrable_jacobiWeight_mul (α := 0) (β := β) (by norm_num) hβ_gt hg
  have hT_poly_cont : ∀ P : ℝ[X], ContinuousOn (T (fun u ↦ P.eval u)) (Icc (-1 : ℝ) 1) := fun P ↦ by
    refine (∑ k : Fin (P.natDegree + 1), C (((jacobiNormSq 0 β k)⁻¹ *
        ∫ z in (-1 : ℝ)..1, jacobiWeight 0 β z * P.eval z * (jacobiPoly ℝ 0 β k).eval z) *
        (jacobiPoly ℝ 0 β k).eval x) * jacobiPoly ℝ 0 β k).continuous.continuousOn.congr
      fun t ht ↦ ?_
    dsimp only [T]; rw [integral_jacobiProductProbMeasure_poly_eval hβ₁ hβ₂ hx ht P, eval_finsetSum]
    exact sum_congr rfl fun k _ ↦ by simp [eval_mul, eval_C]
  have hpoly_eq : ∀ P : ℝ[X], ∫ t in (-1 : ℝ)..1, (1 + t) ^ β * T (fun u ↦ P.eval u) t =
      ∫ u in (-1 : ℝ)..1, (1 + u) ^ β * P.eval u := fun P ↦ by
    have hdeg : P.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) := by
      by_cases hP : P = 0
      · simp [hP]
      · rw [degree_eq_natDegree hP]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    have hP := poly_eq_sum_jacobiPoly (α := 0) (β := β) (by norm_num) hβ_gt (P.natDegree + 1) hdeg
    let c : Fin (P.natDegree + 1) → ℝ := fun k ↦ (jacobiNormSq 0 β k)⁻¹ *
      ∫ z in (-1 : ℝ)..1, jacobiWeight 0 β z * P.eval z * (jacobiPoly ℝ 0 β k).eval z
    have hL_c : ∫ t in (-1 : ℝ)..1, (1 + t) ^ β * T (fun u ↦ P.eval u) t =
        ∫ t in (-1 : ℝ)..1, ∑ k : Fin (P.natDegree + 1),
          (c k * (jacobiPoly ℝ 0 β k).eval x) * ((1 + t) ^ β * (jacobiPoly ℝ 0 β k).eval t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht; dsimp only [T, c]
        rw [integral_jacobiProductProbMeasure_poly_eval hβ₁ hβ₂ hx ht P, mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring
    have hR_c : ∀ u : ℝ, (1 + u) ^ β * P.eval u = ∑ k : Fin (P.natDegree + 1),
        c k * ((1 + u) ^ β * (jacobiPoly ℝ 0 β k).eval u) := fun u ↦ by
      nth_rw 1 [hP]; rw [eval_finsetSum, mul_sum]
      exact sum_congr rfl fun k _ ↦ by simp [c, eval_mul, eval_C]; ring
    rw [hL_c, intervalIntegral.integral_finsetSum (f := fun k t ↦
        (c k * (jacobiPoly ℝ 0 β k).eval x) * ((1 + t) ^ β * (jacobiPoly ℝ 0 β k).eval t))
        fun k _ ↦ (hw_int_fn (jacobiPoly ℝ 0 β k).continuous.continuousOn).const_mul _]
    simp_rw [hR_c]
    rw [intervalIntegral.integral_finsetSum (f := fun k u ↦
        c k * ((1 + u) ^ β * (jacobiPoly ℝ 0 β k).eval u))
        fun k _ ↦ (hw_int_fn (jacobiPoly ℝ 0 β k).continuous.continuousOn).const_mul _]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rcases eq_or_ne (k : ℕ) 0 with hk0 | hkne
    · rw [show (jacobiPoly ℝ 0 β k).eval x = 1 by simp [hk0, jacobiPoly_zero], mul_one]
    · have h0 : ∫ t in (-1 : ℝ)..1, (1 + t) ^ β * (jacobiPoly ℝ 0 β k).eval t = 0 := by
        simpa [jacobiPoly_zero] using integral_jacobiPoly_mul_eq_zero (α := 0) (β := β)
          (by norm_num) hβ_gt (m := 0) (n := k) hkne.symm
      rw [h0, mul_zero, mul_zero]
  have hT_diff_le : ∀ (P : ℝ[X]) (δ : ℝ), (∀ u ∈ Icc (-1 : ℝ) 1, |P.eval u - f u| ≤ δ) →
      ∀ t ∈ Icc (-1 : ℝ) 1, |T (fun u ↦ P.eval u) t - T f t| ≤ δ := fun P δ hδ t ht ↦ by
    have hP_int := integrable_of_continuousOn_jacobiProductProbMeasure hβ₁ hβ₂ hx ht
      P.continuous.continuousOn
    have hf_int := integrable_of_continuousOn_jacobiProductProbMeasure hβ₁ hβ₂ hx ht hf
    dsimp only [T]; rw [← integral_sub hP_int hf_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hae : ∀ᵐ u ∂(jacobiProductProbMeasure β x t), u ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact jacobiProductProbMeasure_compl_Icc_eq_zero hβ₁ hβ₂ hx ht
    exact (integral_mono_ae (hP_int.sub hf_int).abs (integrable_const δ)
      (by filter_upwards [hae] with u hu; exact hδ u hu)).trans (by simp)
  let Pseq : ℕ → ℝ[X] := fun m ↦
    (exists_polynomial_near_of_continuousOn (-1) 1 f hf (1 / ((m : ℝ) + 1)) (by positivity)).choose
  have hPseq : ∀ m : ℕ, ∀ u ∈ Icc (-1 : ℝ) 1, |(Pseq m).eval u - f u| < 1 / ((m : ℝ) + 1) :=
    fun m ↦ (exists_polynomial_near_of_continuousOn (-1) 1 f hf (1 / ((m : ℝ) + 1))
      (by positivity)).choose_spec
  have hTunif : TendstoUniformlyOn (fun m t ↦ T (fun u ↦ (Pseq m).eval u) t) (T f) atTop
      (Icc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨M, fun m hm t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hT_diff_le (Pseq m) (1 / ((m : ℝ) + 1)) (fun u hu ↦ (hPseq m u hu).le) t ht).trans_lt
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hM)
  have hTf_cont : ContinuousOn (T f) (Icc (-1 : ℝ) 1) :=
    hTunif.continuousOn (Frequently.of_forall fun m ↦ hT_poly_cont (Pseq m))
  have hw_int := hw_int_fn (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simp only [mul_one] at hw_int
  set M := ∫ t in (-1 : ℝ)..1, (1 + t) ^ β
  have hM : 0 < M := by
    have h0 := integral_jacobiPoly_zero_sq (α := 0) (β := β) (by norm_num) hβ_gt
    simp only [jacobiPoly_zero, eval_one, one_pow, mul_one, zero_add] at h0
    have hpos : 0 < 2 ^ (β + 1) * ProbabilityTheory.beta 1 (β + 1) := by
      rw [ProbabilityTheory.beta, Real.Gamma_one]
      exact mul_pos (Real.rpow_pos_of_pos two_pos _)
        (div_pos (mul_pos one_pos (Real.Gamma_pos_of_pos (by linarith)))
          (Real.Gamma_pos_of_pos (by linarith)))
    have hcongr : ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ β = M :=
      intervalIntegral.integral_congr fun t _ ↦ by simp
    linarith
  have hbd_fn : ∀ {g₁ g₂ : ℝ → ℝ}, ContinuousOn g₁ (Icc (-1 : ℝ) 1) →
      ContinuousOn g₂ (Icc (-1 : ℝ) 1) → ∀ δ : ℝ, (∀ t ∈ Icc (-1 : ℝ) 1, |g₁ t - g₂ t| ≤ δ) →
      |(∫ t in (-1 : ℝ)..1, (1 + t) ^ β * g₁ t) -
        (∫ t in (-1 : ℝ)..1, (1 + t) ^ β * g₂ t)| ≤ δ * M := by
    intro g₁ g₂ hg₁ hg₂ δ hδ
    rw [← intervalIntegral.integral_sub (hw_int_fn hg₁) (hw_int_fn hg₂)]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) ((hw_int_fn hg₁).sub (hw_int_fn hg₂)).abs
      (hw_int.const_mul δ) fun t ht ↦ ?_
    have hw0 : 0 ≤ (1 + t) ^ β := Real.rpow_nonneg (by linarith [ht.1]) _
    rw [show (1 + t) ^ β * g₁ t - (1 + t) ^ β * g₂ t = (1 + t) ^ β * (g₁ t - g₂ t) by ring,
      abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_left (hδ t ht) hw0).trans_eq (mul_comm _ _)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf (ε / (3 * M)) (by positivity)
  have hbd1 := hbd_fn (hT_poly_cont P) hTf_cont (ε / (3 * M))
    (hT_diff_le P (ε / (3 * M)) fun u hu ↦ (hP u hu).le)
  have hbd2 := hbd_fn P.continuous.continuousOn hf (ε / (3 * M)) fun u hu ↦ (hP u hu).le
  rw [hpoly_eq P] at hbd1; rw [Real.dist_eq]
  have hMeq : (ε / (3 * M)) * M = ε / 3 := by field_simp [hM.ne']
  exact (abs_sub_le _ _ _).trans
    (by rw [abs_sub_comm (∫ t in (-1 : ℝ)..1, (1 + t) ^ β * T f t)]; linarith)

end ProbabilityMeasureKernel

section BoundarySharpness

/-- Boundary non-integrability sharpness at `β = -1 / 2`: for `α = 0`, `jacobiProductWeight`
fails to be integrable on `(0, 1) × (0, π)` because `(sin ψ)^(-1)` is non-integrable near `0`. -/
theorem not_integrableOn_jacobiProductWeight_neg_half :
    ¬ IntegrableOn (jacobiProductWeight 0 (-(1 / 2)))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
  intro hint; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  have h_right : IntegrableOn (fun ψ : ℝ ↦
      ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) * (Real.sin ψ)⁻¹)
      (Ioo (0 : ℝ) Real.pi) volume :=
    hint.integral_prod_right.congr (ae_of_all _ fun ψ ↦ setIntegral_congr_fun measurableSet_Ioo
      fun r _ ↦ by rw [jacobiProductWeight_def, show (0 : ℝ) - -(1 / 2) - 1 = -(1 / 2) by norm_num,
        show 2 * -(1 / 2 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, mul_one,
        show 2 * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one])
  set c : ℝ := ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (-(1 / 2 : ℝ))
  have hc_int : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume := by
    simpa using JacobiProduct.integrableOn_rpow_one_sub_sq_mul_rpow (a := -(1 / 2 : ℝ)) (b := 0)
      (by norm_num) (by norm_num)
  have hc_pos : 0 < c := by
    have hone : (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, mul_one]
    refine lt_of_lt_of_le zero_lt_one (hone ▸ setIntegral_mono_on
      (integrableOn_const (hs := by simp)) hc_int measurableSet_Ioo fun r hr ↦ ?_)
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.rpow_neg hpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hpos _)]
    exact Real.rpow_le_one hpos.le (by nlinarith [hr.1]) (by norm_num)
  have hsin_int : IntegrableOn (fun ψ : ℝ ↦ (Real.sin ψ)⁻¹) (Ioo (0 : ℝ) Real.pi) volume := by
    have hcongr : (fun ψ : ℝ ↦
        ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) * (Real.sin ψ)⁻¹) =
        fun ψ : ℝ ↦ c * (Real.sin ψ)⁻¹ := by ext ψ; rw [integral_mul_const]
    rwa [hcongr, IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_pos.ne')]
      at h_right
  have h1pi : (1 : ℝ) ≤ Real.pi := by
    have hs := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    rw [Real.sin_pi_div_two] at hs; linarith
  have hpow_int : IntegrableOn (fun ψ : ℝ ↦ ψ ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
    refine (hsin_int.mono_set (Ioo_subset_Ioo_right h1pi)).mono'
      (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
    have hsp := Real.sin_pos_of_pos_of_lt_pi hψ.1 (lt_of_lt_of_le hψ.2 h1pi)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hψ.1.le _), Real.rpow_neg_one]
    exact inv_anti₀ hsp (Real.sin_le hψ.1.le)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hpow_int; linarith

/-- Boundary non-integrability sharpness at `α = β`: for `(α, β) = (0, 0)`, `jacobiProductWeight`
fails to be integrable on `(0, 1) × (0, π)` because `r / (1 - r^2)` is non-integrable near `1`. -/
theorem not_integrableOn_jacobiProductWeight_diag :
    ¬ IntegrableOn (jacobiProductWeight 0 0) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
  intro hint; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  have h_left : IntegrableOn (fun r : ℝ ↦
      ∫ _ in Ioo (0 : ℝ) Real.pi, (1 - r ^ 2) ^ (-1 : ℝ) * r) (Ioo (0 : ℝ) 1) volume :=
    hint.integral_prod_left.congr (ae_of_all _ fun r ↦ setIntegral_congr_fun measurableSet_Ioo
      fun ψ _ ↦ by rw [jacobiProductWeight_def]; simp)
  have h_r : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (-1 : ℝ) * r) (Ioo (0 : ℝ) 1) volume := by
    have hconst : (fun r : ℝ ↦ ∫ _ in Ioo (0 : ℝ) Real.pi, (1 - r ^ 2) ^ (-1 : ℝ) * r) =
        fun r : ℝ ↦ Real.pi * ((1 - r ^ 2) ^ (-1 : ℝ) * r) := by
      ext r; rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    rwa [hconst, IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr Real.pi_pos.ne')]
      at h_left
  have h_half : IntegrableOn (fun r : ℝ ↦ (1 - r)⁻¹) (Ioo (1 / 2 : ℝ) 1) volume := by
    refine ((h_r.mono_set (Ioo_subset_Ioo_left (by norm_num))).const_mul (4 : ℝ)).mono'
      (measurable_const.sub measurable_id).inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr1 : 0 < 1 - r := sub_pos.mpr hr.2; have hr2 : 0 < 1 + r := by linarith [hr.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr1.le), Real.rpow_neg_one,
      show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, mul_inv]
    have h4 : 1 ≤ r * 4 / (1 + r) := by rw [le_div_iff₀ hr2]; linarith [hr.1, hr.2]
    calc (1 - r)⁻¹ = (1 - r)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (1 - r)⁻¹ * (r * 4 / (1 + r)) := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hr1.le)
      _ = 4 * ((1 - r)⁻¹ * (1 + r)⁻¹ * r) := by ring
  have h_sub := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
    h_half).comp_sub_left 1
  simp only [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_sub_cancel] at h_sub
  have h_pow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h_sub.symm).congr_fun
      (fun u _ ↦ (Real.rpow_neg_one u).symm) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at h_pow; linarith

end BoundarySharpness

end Polynomial
