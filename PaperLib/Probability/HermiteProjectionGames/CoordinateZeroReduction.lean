module

public import PaperLib.Probability.HermiteProjectionGames.HermiteChaosProj

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate-Zero Decomposition and Strip Bounds on Standard Gaussian Space

This file establishes Fubini decompositions splitting off coordinate `0` of
`EuclideanSpace ℝ (Fin (m + 1))` under `stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))`, evaluates
degree-1 and degree-3 Hermite norms of functions depending only on coordinate `0`, and proves the
strip `L²` concentration inequality for degree-3 Hermite chaos projections.

## Main declarations

* `ProbabilityTheory.splitStdGaussianZero`,
  `ProbabilityTheory.measurePreserving_splitStdGaussianZero`,
  `ProbabilityTheory.measurePreserving_coord_zero`: measure-preserving decomposition of
  `stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))` along coordinate `0`.
* `ProbabilityTheory.hermiteOneCoeff_succ_eq_zero_of_eq_coord_zero`: vanishing of transverse
  degree-1 Hermite coefficients for functions depending only on coordinate `0`.
* `ProbabilityTheory.norm_hermiteProj_three_sq_of_eq_coord_zero`: exact degree-3 Hermite energy of
  functions depending only on coordinate `0`.
* `ProbabilityTheory.integral_indicator_abs_coord_zero_mul_hermiteProj_three_sq_le` and
  `ProbabilityTheory.norm_hermiteProj_three_sq_le_of_eq_zero_outside_strip`: strip concentration
  inequality for degree-3 Hermite chaos projections.

## References

* Chris Jones, Giulio Malavolta, *The Grothendieck Constant is Strictly Larger than Davie-Reeds'
  Bound*, arXiv:2603.30039 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set Polynomial TauCeti
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section CoordinateZeroSplit

/-- Measurable equivalence splitting `EuclideanSpace ℝ (Fin (m + 1))` into its `0`-th coordinate
`x 0 : ℝ` and remaining coordinates `(x 1, ..., x m) : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def splitStdGaussianZero (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  ((toLpMeasurableEquiv (m + 1)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (toLpMeasurableEquiv m))

@[simp]
theorem splitStdGaussianZero_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitStdGaussianZero m x).1 = x 0 :=
  rfl

@[simp]
theorem splitStdGaussianZero_snd_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin m) :
    (splitStdGaussianZero m x).2 i = x i.succ :=
  rfl

@[simp]
theorem splitStdGaussianZero_symm_zero (m : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ((splitStdGaussianZero m).symm (t, y)) 0 = t :=
  rfl

@[simp]
theorem splitStdGaussianZero_symm_succ (m : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    ((splitStdGaussianZero m).symm (t, y)) i.succ = y i :=
  rfl

/-- `splitStdGaussianZero m` preserves measure from `stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))`
to `(gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))`. -/
theorem measurePreserving_splitStdGaussianZero (m : ℕ) :
    MeasurePreserving (splitStdGaussianZero m)
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))
      ((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  have h1 : MeasurePreserving (toLpMeasurableEquiv (m + 1)).symm
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))
      (Measure.pi fun _ : Fin (m + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (measurePreserving_toLp (m + 1)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
      (Measure.pi fun _ : Fin (m + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
      ((gaussianReal 0 1 : Measure ℝ).prod
        (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (toLpMeasurableEquiv m))
      ((gaussianReal 0 1 : Measure ℝ).prod
        (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)))
      ((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
    (MeasurePreserving.id (gaussianReal 0 1)).prod (measurePreserving_toLp m)
  exact h3.comp (h2.comp h1)

/-- The `0`-th coordinate projection `x ↦ x 0` pushes `stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))`
forward to `gaussianReal 0 1`. -/
theorem measurePreserving_coord_zero (m : ℕ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0)
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) (gaussianReal 0 1) :=
  (measurePreserving_fst (μ := (gaussianReal 0 1 : Measure ℝ))
    (ν := stdGaussian (EuclideanSpace ℝ (Fin m)))).comp
    (measurePreserving_splitStdGaussianZero m)

/-- Expectation of `φ (x 0)` under `stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))` equals the
one-dimensional Gaussian expectation `∫ t, φ t ∂gaussianReal 0 1`. -/
theorem integral_comp_coord_zero (m : ℕ) (φ : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)), φ (x 0) ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      ∫ t : ℝ, φ t ∂gaussianReal 0 1 := by
  have h1 : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), φ (x 0)
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin m), φ z.1
        ∂((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
    (measurePreserving_splitStdGaussianZero m).integral_comp' (fun z : ℝ × _ ↦ φ z.1)
  have h2 : ∫ z : ℝ × EuclideanSpace ℝ (Fin m), φ z.1
      ∂((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      ∫ t : ℝ, φ t ∂gaussianReal 0 1 := by
    simpa using (integral_fun_fst (μ := (gaussianReal 0 1 : Measure ℝ))
      (ν := stdGaussian (EuclideanSpace ℝ (Fin m))) φ)
  exact h1.trans h2

/-- For `i : Fin m`, the coordinate integral `∫ y : EuclideanSpace ℝ (Fin m), y i ∂γ` vanishes. -/
theorem integral_coord_stdGaussian_eq_zero (m : ℕ) (i : Fin m) :
    ∫ y : EuclideanSpace ℝ (Fin m), y i ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 0 := by
  have h1 : (∫ y : EuclideanSpace ℝ (Fin m), y i ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ⟪stdGaussianHermiteBasis m (Pi.single i 1), stdGaussianHermiteBasis m 0⟫ := by
    rw [← constLp_one_eq_stdGaussianHermiteBasis_zero m,
      ← (stdGaussianHermiteBasis m).repr_apply_apply, repr_single_one_eq_hermiteOneCoeff,
      hermiteOneCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (stdGaussian (EuclideanSpace ℝ (Fin m))) (1 : ℝ)] with y hy
    rw [hy]
    simp
  have hne : (Pi.single i 1 : Fin m → ℕ) ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  rw [h1, (stdGaussianHermiteBasis m).orthonormal.inner_eq_zero hne]

/-- If `f ∈ L²(stdGaussian)` agrees a.e. with a function `φ (x 0)` of coordinate `0`, then all
transverse degree-1 Hermite coefficients `hermiteOneCoeff (m + 1) f i.succ` vanish. -/
theorem hermiteOneCoeff_succ_eq_zero_of_eq_coord_zero (m : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))))
    {φ : ℝ → ℝ} (hf : ⇑f =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φ (x 0))
    (i : Fin m) :
    hermiteOneCoeff (m + 1) f i.succ = 0 := by
  rw [hermiteOneCoeff_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i.succ * f x) =ᵐ[stdGaussian
      (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φ (x 0) * x i.succ := by
    filter_upwards [hf] with x hx
    rw [hx, mul_comm]
  rw [integral_congr_ae hae]
  have hmp := measurePreserving_splitStdGaussianZero m
  have hcomp : ∫ z : ℝ × EuclideanSpace ℝ (Fin m), φ z.1 * z.2 i
      ∂((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)), φ (x 0) * x i.succ
        ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) :=
    (hmp.integral_comp' (fun z : ℝ × EuclideanSpace ℝ (Fin m) ↦ φ z.1 * z.2 i)).symm
  have hprod : ∫ z : ℝ × EuclideanSpace ℝ (Fin m), φ z.1 * z.2 i
      ∂((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      (∫ t : ℝ, φ t ∂gaussianReal 0 1) *
        ∫ y : EuclideanSpace ℝ (Fin m), y i ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    integral_prod_mul φ (fun y : EuclideanSpace ℝ (Fin m) ↦ y i)
  rw [← hcomp, hprod, integral_coord_stdGaussian_eq_zero m i, mul_zero]

private theorem repr_eq_zero_of_eq_coord_zero_of_ne_single_three (m : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))))
    {φ : ℝ → ℝ} (hf : ⇑f =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φ (x 0))
    {α : Fin (m + 1) → ℕ} (hα : α ∈ degreeMultiIndexFinset (m + 1) 3)
    (hne : α ≠ Pi.single 0 3) :
    (stdGaussianHermiteBasis (m + 1)).repr f α = 0 := by
  rw [mem_degreeMultiIndexFinset_iff] at hα
  rw [stdGaussianHermiteBasis_repr_apply]
  have hae : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (∏ j, aeval (x j) (hermite (α j)) / Real.sqrt ((α j).factorial : ℝ)) * f x) =ᵐ[stdGaussian
      (EuclideanSpace ℝ (Fin (m + 1)))]
      fun x ↦ ((aeval (x 0) (hermite (α 0)) / Real.sqrt ((α 0).factorial : ℝ)) * φ (x 0)) *
        (∏ i : Fin m, aeval (x i.succ) (hermite (α i.succ)) /
          Real.sqrt ((α i.succ).factorial : ℝ)) := by
    filter_upwards [hf] with x hx
    rw [hx, Fin.prod_univ_succ]
    ring
  rw [integral_congr_ae hae]
  let h0 : ℝ → ℝ := fun t ↦ (aeval t (hermite (α 0)) / Real.sqrt ((α 0).factorial : ℝ)) * φ t
  let β : Fin m → ℕ := fun i ↦ α i.succ
  let h1 : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    ∏ i : Fin m, aeval (y i) (hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)
  have hmp := measurePreserving_splitStdGaussianZero m
  have hcomp : ∫ z : ℝ × EuclideanSpace ℝ (Fin m), h0 z.1 * h1 z.2
      ∂((gaussianReal 0 1 : Measure ℝ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)), h0 (x 0) * h1 (splitStdGaussianZero m x).2
        ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) :=
    (hmp.integral_comp' (fun z : ℝ × EuclideanSpace ℝ (Fin m) ↦ h0 z.1 * h1 z.2)).symm
  have hβ : β ≠ 0 := by
    intro h
    apply hne
    ext j
    induction j using Fin.cases with
    | zero =>
      have hsum : α 0 + ∑ i : Fin m, α i.succ = 3 := by
        simpa [Fin.sum_univ_succ] using hα
      have hzero : ∀ i : Fin m, α i.succ = 0 := fun i ↦ congrFun h i
      simp [hzero] at hsum
      simp [hsum]
    | succ i =>
      have hi : α i.succ = 0 := congrFun h i
      simp [hi]
  have hint1 :
      ∫ y : EuclideanSpace ℝ (Fin m), h1 y ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 0 := by
    have hinner : ∫ y : EuclideanSpace ℝ (Fin m), h1 y ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        ⟪stdGaussianHermiteBasis m β, stdGaussianHermiteBasis m 0⟫ := by
      rw [← constLp_one_eq_stdGaussianHermiteBasis_zero m, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_stdGaussianHermiteBasis m β,
        Lp.coeFn_const 2 (stdGaussian (EuclideanSpace ℝ (Fin m))) (1 : ℝ)] with y hy1 hy2
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hy1, hy2]
      simp [h1, β]
    rw [hinner, (stdGaussianHermiteBasis m).orthonormal.inner_eq_zero hβ]
  change ∫ x : EuclideanSpace ℝ (Fin (m + 1)), h0 (x 0) * h1 (splitStdGaussianZero m x).2
    ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 0
  rw [← hcomp, integral_prod_mul, hint1, mul_zero]

/-- If `f ∈ L²(stdGaussian)` agrees a.e. with a function `φ (x 0)` of coordinate `0`, then its
degree-3 Hermite projection squared norm is `(∫ t, (t^3 - 3*t) * φ t ∂γ₁)^2 / 6`. -/
theorem norm_hermiteProj_three_sq_of_eq_coord_zero (m : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))))
    {φ : ℝ → ℝ} (hf : ⇑f =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φ (x 0)) :
    ‖hermiteProj (m + 1) 3 f‖ ^ 2 =
      (∫ t : ℝ, (t ^ 3 - 3 * t) * φ t ∂gaussianReal 0 1) ^ 2 / 6 := by
  rw [norm_hermiteProj_sq_eq (m + 1) 3 f]
  have hmem : (Pi.single 0 3 : Fin (m + 1) → ℕ) ∈ degreeMultiIndexFinset (m + 1) 3 := by
    rw [mem_degreeMultiIndexFinset_iff]
    simp
  rw [Finset.sum_eq_single (Pi.single 0 3)]
  · rw [repr_single_three_eq_hermiteThreeUnivarCoeff (m + 1) f, hermiteThreeUnivarCoeff_def]
    have hae : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (x 0 ^ 3 - 3 * x 0) * f x) =ᵐ[stdGaussian
        (EuclideanSpace ℝ (Fin (m + 1)))]
        fun x ↦ (x 0 ^ 3 - 3 * x 0) * φ (x 0) := by
      filter_upwards [hf] with x hx
      rw [hx]
    rw [integral_congr_ae hae,
      integral_comp_coord_zero m (fun t : ℝ ↦ (t ^ 3 - 3 * t) * φ t), div_pow,
      Real.sq_sqrt (by norm_num)]
  · intro α hα hne
    rw [repr_eq_zero_of_eq_coord_zero_of_ne_single_three m f hf hα hne, sq, zero_mul]
  · intro hnmem
    exact absurd hmem hnmem

end CoordinateZeroSplit

section DegreeThreeStripBound

private theorem div_factorial_hermite_le_one {d : ℕ} (hd : d ≤ 3) {t : ℝ} (ht : |t| ≤ 1) :
    (aeval t (hermite d) / Real.sqrt (d.factorial : ℝ)) ^ 2 ≤ 1 := by
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_le : t ^ 2 ≤ 1 := by simpa [sq_abs] using (sq_le_one_iff₀ (abs_nonneg t)).2 ht
  rcases Nat.le_succ_iff.1 hd with hd2 | rfl
  · rcases Nat.le_succ_iff.1 hd2 with hd1 | rfl
    · rcases Nat.le_succ_iff.1 hd1 with hd0 | rfl
      · rcases Nat.le_zero.1 hd0 with rfl
        simp
      · simp [ht2_le]
    · have h2 : (aeval t (hermite 2) / Real.sqrt ((2 : ℕ).factorial : ℝ)) ^ 2 =
          (t ^ 2 - 1) ^ 2 / 2 := by
        have hsqrt : Real.sqrt ((2 : ℕ).factorial : ℝ) ^ 2 = 2 := by norm_num
        rw [div_pow, hsqrt]
        simp
        ring
      rw [h2]
      nlinarith
  · have h3 : (aeval t (hermite 3) / Real.sqrt ((3 : ℕ).factorial : ℝ)) ^ 2 =
        (t ^ 3 - 3 * t) ^ 2 / 6 := by
      have hsqrt : Real.sqrt ((3 : ℕ).factorial : ℝ) ^ 2 = 6 := by norm_num
      rw [div_pow, hsqrt]
      simp
      ring
    rw [h3]
    have hdiff : (4 : ℝ) - (t ^ 3 - 3 * t) ^ 2 = (1 - t ^ 2) ^ 2 * (4 - t ^ 2) := by ring
    have hpos : 0 ≤ (1 - t ^ 2) ^ 2 * (4 - t ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private def consDegreeThreeEquiv (m : ℕ) :
    ((d : Fin 4) × ↥(degreeMultiIndexFinset m (3 - d.val))) ≃
      ↥(degreeMultiIndexFinset (m + 1) 3) where
  toFun p := ⟨Fin.cons (p.1.val : ℕ) p.2.val, by
    rw [mem_degreeMultiIndexFinset_iff, Fin.sum_cons]
    have hp := mem_degreeMultiIndexFinset_iff.1 p.2.property
    have hd : p.1.val ≤ 3 := Nat.lt_succ_iff.1 p.1.isLt
    omega⟩
  invFun α :=
    have hα : α.val 0 ≤ 3 := by
      have h := mem_degreeMultiIndexFinset_iff.1 α.property
      rw [Fin.sum_univ_succ] at h
      omega
    ⟨⟨α.val 0, Nat.lt_succ_of_le hα⟩, ⟨Fin.tail α.val, by
      rw [mem_degreeMultiIndexFinset_iff]
      have h := mem_degreeMultiIndexFinset_iff.1 α.property
      rw [Fin.sum_univ_succ] at h
      exact Nat.eq_sub_of_add_eq' h⟩⟩
  left_inv p := by
    ext
    · simp
    · simp
  right_inv α := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ i => rfl

/-- For any `m : ℕ`, `C ∈ [0, 1]`, and `g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))`,
the strip integral of `‖Π_3 g‖²` satisfies
`∫ x, Set.indicator {x | |x 0| < C} (fun x ↦ (hermiteProj (m + 1) 3 g x)^2) x ∂γ ≤
  (gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖hermiteProj (m + 1) 3 g‖^2`. -/
theorem integral_indicator_abs_coord_zero_mul_hermiteProj_three_sq_le (m : ℕ)
    {C : ℝ} (hC1 : C ≤ 1)
    (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        Set.indicator {x | |x 0| < C}
          (fun x ↦ (hermiteProj (m + 1) 3 g x) ^ 2) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) ≤
      (gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖hermiteProj (m + 1) 3 g‖ ^ 2 := by
  classical
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  let γm := stdGaussian (EuclideanSpace ℝ (Fin m))
  let γ1 : Measure ℝ := gaussianReal 0 1
  let G := hermiteProj (m + 1) 3 g
  let c : (Fin (m + 1) → ℕ) → ℝ := fun α ↦ (stdGaussianHermiteBasis (m + 1)).repr g α
  have hG_eq : G = ∑ α ∈ degreeMultiIndexFinset (m + 1) 3,
      c α • stdGaussianHermiteBasis (m + 1) α :=
    hermiteProj_eq_sum (m + 1) 3 g
  let R : Fin 4 → EuclideanSpace ℝ (Fin m) → ℝ := fun d y ↦
    ∑ β ∈ degreeMultiIndexFinset m (3 - d.val),
      c (Fin.cons (d.val : ℕ) β) * (∏ i : Fin m, aeval (y i) (hermite (β i)) /
        Real.sqrt ((β i).factorial : ℝ))
  let R_Lp : Fin 4 → Lp ℝ 2 γm := fun d ↦
    ∑ β ∈ degreeMultiIndexFinset m (3 - d.val),
      c (Fin.cons (d.val : ℕ) β) • stdGaussianHermiteBasis m β
  have hR_ae : ∀ d : Fin 4, ⇑(R_Lp d) =ᵐ[γm] R d := fun d ↦ by
    have hsm : ∀ᵐ y ∂γm, ∀ β ∈ degreeMultiIndexFinset m (3 - d.val),
        ((c (Fin.cons (d.val : ℕ) β) • stdGaussianHermiteBasis m β : Lp ℝ 2 γm) y) =
          c (Fin.cons (d.val : ℕ) β) * (stdGaussianHermiteBasis m β y) :=
      (ae_ball_iff (degreeMultiIndexFinset m (3 - d.val)).countable_toSet).2 fun β _ ↦
        Lp.coeFn_smul _ _
    have hbas : ∀ᵐ y ∂γm, ∀ β ∈ degreeMultiIndexFinset m (3 - d.val),
        (stdGaussianHermiteBasis m β y) =
          ∏ i : Fin m, aeval (y i) (hermite (β i)) / Real.sqrt ((β i).factorial : ℝ) :=
      (ae_ball_iff (degreeMultiIndexFinset m (3 - d.val)).countable_toSet).2 fun β _ ↦
        coeFn_stdGaussianHermiteBasis m β
    filter_upwards [Lp.coeFn_fun_finsetSum (degreeMultiIndexFinset m (3 - d.val))
        (fun β ↦ c (Fin.cons (d.val : ℕ) β) • stdGaussianHermiteBasis m β), hsm, hbas]
      with y h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [h2 β hβ, h3 β hβ]
  let H1 : Fin 4 → ℝ → ℝ := fun d t ↦ aeval t (hermite d.val) / Real.sqrt (d.val.factorial : ℝ)
  have hG_ae : ⇑G =ᵐ[γ] fun x ↦
      ∑ d : Fin 4, H1 d ((splitStdGaussianZero m x).1) * R d ((splitStdGaussianZero m x).2) := by
    rw [hG_eq]
    have hsm : ∀ᵐ x ∂γ, ∀ α ∈ degreeMultiIndexFinset (m + 1) 3,
        ((c α • stdGaussianHermiteBasis (m + 1) α : Lp ℝ 2 γ) x) =
          c α * (stdGaussianHermiteBasis (m + 1) α x) :=
      (ae_ball_iff (degreeMultiIndexFinset (m + 1) 3).countable_toSet).2 fun α _ ↦
        Lp.coeFn_smul _ _
    have hbas : ∀ᵐ x ∂γ, ∀ α ∈ degreeMultiIndexFinset (m + 1) 3,
        (stdGaussianHermiteBasis (m + 1) α x) =
          ∏ j : Fin (m + 1), aeval (x j) (hermite (α j)) / Real.sqrt ((α j).factorial : ℝ) :=
      (ae_ball_iff (degreeMultiIndexFinset (m + 1) 3).countable_toSet).2 fun α _ ↦
        coeFn_stdGaussianHermiteBasis (m + 1) α
    filter_upwards [Lp.coeFn_fun_finsetSum (degreeMultiIndexFinset (m + 1) 3)
        (fun α ↦ c α • stdGaussianHermiteBasis (m + 1) α), hsm, hbas] with x h1 h2 h3
    rw [h1]
    have hsum1 : (∑ α ∈ degreeMultiIndexFinset (m + 1) 3,
        (c α • stdGaussianHermiteBasis (m + 1) α : Lp ℝ 2 γ) x) =
        ∑ p : (d : Fin 4) × ↥(degreeMultiIndexFinset m (3 - d.val)),
          c (Fin.cons (p.1.val : ℕ) p.2.val) *
            (∏ j : Fin (m + 1),
              aeval (x j) (hermite (((Fin.cons (p.1.val : ℕ) p.2.val : Fin (m + 1) → ℕ)) j)) /
              Real.sqrt
                (Nat.factorial ((Fin.cons (p.1.val : ℕ) p.2.val : Fin (m + 1) → ℕ) j))) := by
      rw [← Finset.sum_coe_sort (degreeMultiIndexFinset (m + 1) 3)]
      refine (Fintype.sum_equiv (consDegreeThreeEquiv m) _ _ fun p ↦ ?_).symm
      rw [h2 (consDegreeThreeEquiv m p).val (consDegreeThreeEquiv m p).property,
        h3 (consDegreeThreeEquiv m p).val (consDegreeThreeEquiv m p).property]
      rfl
    rw [hsum1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [H1, R]
    rw [← Finset.sum_coe_sort (degreeMultiIndexFinset m (3 - d.val)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, splitStdGaussianZero_fst,
      splitStdGaussianZero_snd_apply]
    ring
  let I : Set ℝ := {t : ℝ | |t| < C}
  have hI_meas : MeasurableSet I := measurableSet_lt continuous_abs.measurable measurable_const
  let F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦
    ∑ d1 : Fin 4, ∑ d2 : Fin 4,
      (I.indicator (fun t ↦ H1 d1 t * H1 d2 t) z.1) * (R d1 z.2 * R d2 z.2)
  have hae_F : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Set.indicator {x | |x 0| < C} (fun x ↦ (G x) ^ 2) x) =ᵐ[γ]
      fun x ↦ F (splitStdGaussianZero m x) := by
    filter_upwards [hG_ae] with x hx
    have hind : Set.indicator {x : EuclideanSpace ℝ (Fin (m + 1)) | |x 0| < C}
        (fun x ↦ (G x) ^ 2) x =
        I.indicator (fun _ ↦ (1 : ℝ)) (x 0) * (G x) ^ 2 := by
      by_cases h : |x 0| < C <;> simp [I, h]
    rw [hind, hx]
    simp only [F, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hmem : (splitStdGaussianZero m x).1 ∈ I
    · have hmem' : (x 0 : ℝ) ∈ I := hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      ring
    · have hnot : (x 0 : ℝ) ∉ I := hmem
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hmem, zero_mul, zero_mul]
  have hmp := measurePreserving_splitStdGaussianZero m
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      Set.indicator {x | |x 0| < C} (fun x ↦ (G x) ^ 2) x ∂γ =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin m), F z ∂(γ1.prod γm) := by
    rw [integral_congr_ae hae_F]
    exact hmp.integral_comp' F
  have hint_pair : ∀ d1 d2 : Fin 4,
      Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin m) ↦
        (I.indicator (fun t ↦ H1 d1 t * H1 d2 t) z.1) * (R d1 z.2 * R d2 z.2))
        (γ1.prod γm) := fun d1 d2 ↦ by
    have hH1_mem : ∀ d : Fin 4, MemLp (H1 d) 2 γ1 := fun d ↦ by
      have hpol : H1 d = fun t ↦ (hermiteℝ d.val).eval t * (Real.sqrt (d.val.factorial : ℝ))⁻¹ := by
        ext t
        simp [H1, div_eq_mul_inv, eval_hermiteℝ]
      rw [hpol]
      exact (memLp_eval_gaussianReal 0 1 _ ENNReal.ofNat_ne_top).mul_const _
    have hint1 : Integrable (fun t : ℝ ↦ I.indicator (fun t ↦ H1 d1 t * H1 d2 t) t) γ1 :=
      ((hH1_mem d1).integrable_mul (hH1_mem d2)).indicator hI_meas
    have hR_eq1 : R d1 =ᵐ[γm] ⇑(R_Lp d1) := (hR_ae d1).symm
    have hR_eq2 : R d2 =ᵐ[γm] ⇑(R_Lp d2) := (hR_ae d2).symm
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ R d1 y * R d2 y) γm := by
      have hLp : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ R_Lp d1 y * R_Lp d2 y) γm :=
        (Lp.memLp (R_Lp d1)).integrable_mul (Lp.memLp (R_Lp d2))
      exact hLp.congr (by filter_upwards [hR_eq1, hR_eq2] with y hy1 hy2; rw [hy1, hy2])
    exact hint1.mul_prod hint2
  have hR_inner : ∀ d1 d2 : Fin 4,
      ∫ y : EuclideanSpace ℝ (Fin m), R d1 y * R d2 y ∂γm = ⟪R_Lp d1, R_Lp d2⟫ := fun d1 d2 ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hR_ae d1, hR_ae d2] with y hy1 hy2
    simp [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hR_ortho : ∀ d1 d2 : Fin 4, d1 ≠ d2 → ⟪R_Lp d1, R_Lp d2⟫ = 0 := fun d1 d2 hne ↦ by
    have hmem1 : R_Lp d1 ∈ hermiteChaosSubspace m (3 - d1.val) := by
      refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨β, hβ, rfl⟩
    have hmem2 : R_Lp d2 ∈ hermiteChaosSubspace m (3 - d2.val) := by
      refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨β, hβ, rfl⟩
    have h1eq : hermiteProj m (3 - d1.val) (R_Lp d1) = R_Lp d1 :=
      (hermiteChaosSubspace m (3 - d1.val)).starProjection_eq_self_iff.2 hmem1
    have h2eq : hermiteProj m (3 - d2.val) (R_Lp d2) = R_Lp d2 :=
      (hermiteChaosSubspace m (3 - d2.val)).starProjection_eq_self_iff.2 hmem2
    have hdeg_ne : 3 - d1.val ≠ 3 - d2.val := by omega
    rw [← h1eq, ← h2eq]
    exact inner_hermiteProj_eq_zero_of_ne m hdeg_ne (R_Lp d1) (R_Lp d2)
  have hF_sum : ∫ z : ℝ × EuclideanSpace ℝ (Fin m), F z ∂(γ1.prod γm) =
      ∑ d : Fin 4,
        (∫ t : ℝ, I.indicator (fun t ↦ H1 d t ^ 2) t ∂γ1) * ‖R_Lp d‖ ^ 2 := by
    simp only [F]
    rw [integral_finsetSum _ fun d1 _ ↦ integrable_finsetSum _ fun d2 _ ↦ hint_pair d1 d2]
    refine Finset.sum_congr rfl fun d1 _ ↦ ?_
    rw [integral_finsetSum _ fun d2 _ ↦ hint_pair d1 d2]
    rw [Finset.sum_eq_single d1]
    · rw [integral_prod_mul (fun t ↦ I.indicator (fun t ↦ H1 d1 t * H1 d1 t) t)
        (fun y ↦ R d1 y * R d1 y), hR_inner d1 d1, real_inner_self_eq_norm_sq]
      simp_rw [sq]
    · intro d2 _ hne
      rw [integral_prod_mul (fun t ↦ I.indicator (fun t ↦ H1 d1 t * H1 d2 t) t)
        (fun y ↦ R d1 y * R d2 y), hR_inner d1 d2, hR_ortho d1 d2 hne.symm, mul_zero]
    · intro hnmem
      exact absurd (Finset.mem_univ d1) hnmem
  have hG_norm : ‖G‖ ^ 2 = ∑ d : Fin 4, ‖R_Lp d‖ ^ 2 := by
    have hG_mem : G ∈ hermiteChaosSubspace (m + 1) 3 := SetLike.coe_mem _
    rw [← (hermiteChaosSubspace (m + 1) 3).starProjection_eq_self_iff.2 hG_mem]
    change ‖hermiteProj (m + 1) 3 G‖ ^ 2 = ∑ d : Fin 4, ‖R_Lp d‖ ^ 2
    rw [norm_hermiteProj_sq_eq (m + 1) 3 G]
    have hrepr : ∀ α ∈ degreeMultiIndexFinset (m + 1) 3,
        (stdGaussianHermiteBasis (m + 1)).repr G α = c α := fun α hα ↦ by
      rw [HilbertBasis.repr_apply_apply]
      change ⟪stdGaussianHermiteBasis (m + 1) α, G⟫ = c α
      rw [hG_eq, inner_sum, Finset.sum_eq_single α]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          (stdGaussianHermiteBasis (m + 1)).orthonormal.norm_eq_one α, one_pow, mul_one]
      · intro β _ hβα
        rw [real_inner_smul_right,
          (stdGaussianHermiteBasis (m + 1)).orthonormal.inner_eq_zero hβα.symm, mul_zero]
      · intro hnmem
        exact absurd hα hnmem
    have hR_norm : ∀ d : Fin 4, ‖R_Lp d‖ ^ 2 =
        ∑ β ∈ degreeMultiIndexFinset m (3 - d.val), c (Fin.cons (d.val : ℕ) β) ^ 2 := fun d ↦ by
      rw [← real_inner_self_eq_norm_sq]
      simp only [R_Lp, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [Finset.sum_eq_single β]
      · rw [real_inner_self_eq_norm_sq, (stdGaussianHermiteBasis m).orthonormal.norm_eq_one β,
          one_pow, mul_one, sq]
      · intro β' _ hne
        rw [(stdGaussianHermiteBasis m).orthonormal.inner_eq_zero hne, mul_zero, mul_zero]
      · intro hnmem
        exact absurd hβ hnmem
    simp_rw [hR_norm]
    rw [← Finset.sum_coe_sort (degreeMultiIndexFinset (m + 1) 3)]
    refine (Fintype.sum_equiv (consDegreeThreeEquiv m)
      (fun p ↦ c (Fin.cons (p.1.val : ℕ) p.2.val) ^ 2) _ fun p ↦ ?_).symm.trans ?_
    · rw [hrepr (consDegreeThreeEquiv m p).val (consDegreeThreeEquiv m p).property]
      rfl
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_coe_sort (degreeMultiIndexFinset m (3 - d.val))]
  have hI_int : ∀ d : Fin 4,
      ∫ t : ℝ, I.indicator (fun t ↦ H1 d t ^ 2) t ∂γ1 ≤ γ1.real I := fun d ↦ by
    have hint1 : Integrable (fun t : ℝ ↦ I.indicator (fun t ↦ H1 d t ^ 2) t) γ1 := by
      have hpol : H1 d = fun t ↦ (hermiteℝ d.val).eval t * (Real.sqrt (d.val.factorial : ℝ))⁻¹ := by
        ext t
        simp [H1, div_eq_mul_inv, eval_hermiteℝ]
      have hmem : MemLp (H1 d) 2 γ1 :=
        hpol ▸ (memLp_eval_gaussianReal 0 1 _ ENNReal.ofNat_ne_top).mul_const _
      have hsq : Integrable (fun t : ℝ ↦ H1 d t ^ 2) γ1 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
      exact hsq.indicator hI_meas
    have hint2 : Integrable (fun t : ℝ ↦ I.indicator (fun _ ↦ (1 : ℝ)) t) γ1 :=
      (integrable_const (1 : ℝ)).indicator hI_meas
    have hpt : ∀ t : ℝ, I.indicator (fun t ↦ H1 d t ^ 2) t ≤
        I.indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
      by_cases ht : t ∈ I
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        exact div_factorial_hermite_le_one (Nat.lt_succ_iff.1 d.isLt)
          ((show |t| < C from ht).le.trans hC1)
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    refine (integral_mono hint1 hint2 hpt).trans_eq ?_
    rw [integral_indicator hI_meas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hint_eq, hF_sum, hG_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (hI_int d) (sq_nonneg _)

/-- If a bounded measurable function `h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ` vanishes outside the
strip `{x | |x 0| < C}` for some `C ≤ 1`, then its degree-3 Hermite projection satisfies
`‖Π_3 h‖^2 ≤ (gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖h‖^2`. -/
theorem norm_hermiteProj_three_sq_le_of_eq_zero_outside_strip (m : ℕ)
    {C : ℝ} (hC1 : C ≤ 1)
    (h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (hh : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) (hzero : ∀ x, C ≤ |x 0| → h x = 0) :
    ‖hermiteProj (m + 1) 3 (boundedMeasurableToLpTwo (m + 1) h hh hM)‖ ^ 2 ≤
      (gaussianReal 0 1).real {t : ℝ | |t| < C} *
        ‖boundedMeasurableToLpTwo (m + 1) h hh hM‖ ^ 2 := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  let hLp := boundedMeasurableToLpTwo (m + 1) h hh hM
  let G := hermiteProj (m + 1) 3 hLp
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | |x 0| < C}
  have hS_meas : MeasurableSet S := measurableSet_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurable measurable_const
  let u : Lp ℝ 2 γ := ((Lp.memLp G).indicator hS_meas.nullMeasurableSet).toLp (S.indicator G)
  have hu_ae : ⇑u =ᵐ[γ] S.indicator G := MemLp.coeFn_toLp _
  have hu_eq : ‖u‖ ^ 2 = ∫ x, Set.indicator S (fun x ↦ (G x) ^ 2) x ∂γ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with x hx
    change ⟪u x, u x⟫ = Set.indicator S (fun x ↦ (G x) ^ 2) x
    rw [hx]
    by_cases hmem : x ∈ S
    · simp [hmem, sq]
    · simp [hmem]
  have hinner_eq : ⟪G, hLp⟫ = ⟪u, hLp⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) h hh hM, hu_ae] with x hx1 hx2
    change ⟪G x, hLp x⟫ = ⟪u x, hLp x⟫
    rw [hx1, hx2]
    by_cases hmem : x ∈ S
    · rw [Set.indicator_of_mem hmem]
    · have hc : C ≤ |x 0| := not_lt.1 (by simpa [S] using hmem)
      rw [hzero x hc, inner_zero_right, inner_zero_right]
  have hG_sq : ‖G‖ ^ 2 ≤ ‖u‖ * ‖hLp‖ := by
    calc ‖G‖ ^ 2
        = ⟪G, G⟫ := (real_inner_self_eq_norm_sq G).symm
      _ = ⟪G, hLp⟫ := (inner_hermiteProj_eq_inner_self (m + 1) 3 hLp hLp).symm
      _ = ⟪u, hLp⟫ := hinner_eq
      _ ≤ |⟪u, hLp⟫| := le_abs_self _
      _ ≤ ‖u‖ * ‖hLp‖ := abs_real_inner_le_norm u hLp
  have hu_le : ‖u‖ ^ 2 ≤ (gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖G‖ ^ 2 := by
    rw [hu_eq]
    exact integral_indicator_abs_coord_zero_mul_hermiteProj_three_sq_le m hC1 hLp
  have hG4 : ‖G‖ ^ 4 ≤ ((gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖hLp‖ ^ 2) * ‖G‖ ^ 2 := by
    calc ‖G‖ ^ 4
        = (‖G‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖u‖ * ‖hLp‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hG_sq 2
      _ = ‖u‖ ^ 2 * ‖hLp‖ ^ 2 := by ring
      _ ≤ ((gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖G‖ ^ 2) * ‖hLp‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hu_le (sq_nonneg _)
      _ = ((gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖hLp‖ ^ 2) * ‖G‖ ^ 2 := by ring
  by_cases hG0 : ‖G‖ = 0
  · rw [hG0, sq, zero_mul]
    exact mul_nonneg measureReal_nonneg (sq_nonneg _)
  · have hpos : 0 < ‖G‖ ^ 2 := sq_pos_of_ne_zero hG0
    have h4 : ‖G‖ ^ 2 * ‖G‖ ^ 2 ≤
        ((gaussianReal 0 1).real {t : ℝ | |t| < C} * ‖hLp‖ ^ 2) * ‖G‖ ^ 2 := by
      linarith [show ‖G‖ ^ 4 = ‖G‖ ^ 2 * ‖G‖ ^ 2 by ring]
    exact le_of_mul_le_mul_right h4 hpos

end DegreeThreeStripBound

end ProbabilityTheory
