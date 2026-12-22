module

public import PaperLib.Optimization.Conic.PolarLift

/-!
# Hyperbolic Cutting Planes, Alternating Minimization, and Conic Epigraph Lifts

Majorize-minimize alternating subproblem theory, Konno–Kuno–Yajima linear hyperbolic cutting planes,
and rotated/Lorentz second-order cone reformulations for multiplicative and sum-of-ratios fractional
programming:

1. **Quadratic auxiliary subproblems and alternating minimization**:
   `PaperLib.Optimization.hyperbolicAuxTerm`, `PaperLib.Optimization.hyperbolicAuxObj`, closed-form
   minimizers `PaperLib.Optimization.optAuxZeta`, `PaperLib.Optimization.optAuxBeta`,
   `PaperLib.Optimization.optRatioZeta`, `PaperLib.Optimization.optRatioBeta`, majorize-minimize
   sandwich descent, and fixed-point stationarity.
2. **Konno–Kuno–Yajima linear hyperbolic cutting planes**: `PaperLib.Optimization.hyperbolicCut`,
   `PaperLib.Optimization.hyperbolicCutLinearMap`, valid outer approximation on `{1 ≤ ζ * β}`, ray
   contact, strict separation of `ζ₀ * β₀ < 1`, and `PaperLib.Optimization.IsHyperbolicCutFeasible`.
3. **Conic quadratic reformulations**: embeddings into `ProperCone.rotatedSecondOrderCone`,
   `ProperCone.secondOrderCone`, and finite `EuclideanSpace ℝ (Fin n)` cones.
4. **Concrete witnesses**: separation of `(1/2, 1/2)` and `(1/4, 1)`, single-cut gap `(3/2, 1/2)`,
   strict `Fin 2` alternating descent, and `Fin 2` cone boundary witnesses.

## Main declarations

- **Auxiliary subproblems and alternating descent**: `PaperLib.Optimization.hyperbolicAuxTerm`,
  `PaperLib.Optimization.hyperbolicAuxObj`, `PaperLib.Optimization.optAuxZeta`,
  `PaperLib.Optimization.optAuxBeta`, `PaperLib.Optimization.optRatioZeta`,
  `PaperLib.Optimization.optRatioBeta`, `PaperLib.Optimization.hyperbolicAuxTerm_eq_add_sq`,
  `PaperLib.Optimization.mul_le_hyperbolicAuxTerm`,
  `PaperLib.Optimization.hyperbolicAuxTerm_eq_mul_iff`,
  `PaperLib.Optimization.isMinOn_hyperbolicAuxTerm_optAux`,
  `PaperLib.Optimization.hyperbolicAuxTerm_optRatio_sub_div`,
  `PaperLib.Optimization.hyperbolicAuxTerm_optRatio_eq_div_iff`,
  `PaperLib.Optimization.alternating_hyperbolicAux_sandwich`,
  `PaperLib.Optimization.alternating_sum_div_le`,
  `PaperLib.Optimization.alternating_sum_div_antitone`,
  `PaperLib.Optimization.alternating_fixedPoint_mul_eq`,
  `PaperLib.Optimization.alternating_fixedPoint_optRatio_eq`.
- **Linear hyperbolic cutting planes**: `PaperLib.Optimization.hyperbolicCut`,
  `PaperLib.Optimization.hyperbolicCutLinearMap`, `PaperLib.Optimization.hyperbolicCut_eq_sub_sq`,
  `PaperLib.Optimization.hyperbolicCut_nonpos_of_one_le_mul`,
  `PaperLib.Optimization.hyperbolicCut_ray`, `PaperLib.Optimization.hyperbolicCut_self`,
  `PaperLib.Optimization.hyperbolicCut_self_nonpos_iff`,
  `PaperLib.Optimization.hyperbolicCut_ray_proj_eq_zero`,
  `PaperLib.Optimization.hyperbolicCut_eq_zero_of_one_le_mul_iff`,
  `PaperLib.Optimization.hyperbolicCut_self_pos_of_mul_lt_one`,
  `PaperLib.Optimization.IsHyperbolicCutFeasible`,
  `PaperLib.Optimization.hyperbolicCutFeasibleSet`,
  `PaperLib.Optimization.convex_isHyperbolicCutFeasible`,
  `PaperLib.Optimization.isHyperbolicCutFeasible_of_one_le_mul`,
  `PaperLib.Optimization.not_isHyperbolicCutFeasible_insert_self`,
  `PaperLib.Optimization.isHyperbolicCutFeasible_pos_iff`,
  `PaperLib.Optimization.hyperbolicCutFeasibleSet_pos_eq`,
  `PaperLib.Optimization.sInf_hyperbolicCutFeasible_mono`,
  `PaperLib.Optimization.sInf_hyperbolicCutFeasible_le_sInf_one_le_mul`,
  `PaperLib.Optimization.sInf_hyperbolicAuxTerm_cutFeasible_le_mul`.
- **Conic quadratic reformulations**:
  `PaperLib.Optimization.one_le_mul_iff_polarLiftVec_mem_rotatedSecondOrderCone`,
  `PaperLib.Optimization.one_le_mul_iff_rotatedSecondOrderEquiv_mem_secondOrderCone`,
  `PaperLib.Optimization.one_le_mul_iff_lorentz_norm`,
  `PaperLib.Optimization.sq_le_iff_polarLiftVec_mem_rotatedSecondOrderCone`,
  `PaperLib.Optimization.sq_le_iff_rotatedSecondOrderEquiv_mem_secondOrderCone`,
  `PaperLib.Optimization.euclidean_sqrt_sum_sq_le_iff`,
  `PaperLib.Optimization.mem_secondOrderCone_euclideanSpace_iff`,
  `PaperLib.Optimization.mem_rotatedSecondOrderCone_euclideanSpace_iff`,
  `PaperLib.Optimization.mem_secondOrderCone_rotatedSecondOrderEquiv_euclideanSpace_iff`.

## References

* Md Isfakul Anam, Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional
  Programming*, arXiv:2310.17913 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Quadratic auxiliary subproblems and alternating minimization -/

section AuxiliarySubproblem

/-- Scalar quadratic auxiliary majorant `(1 / 2) * (ζ * a ^ 2 + β * b ^ 2)` associated with a
product `a * b` and hyperbolic multipliers `(ζ, β)`. -/
@[expose] noncomputable def hyperbolicAuxTerm (a b ζ β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ζ * a ^ 2 + β * b ^ 2)

lemma hyperbolicAuxTerm_def :
    hyperbolicAuxTerm = fun a b ζ β : ℝ ↦ (1 / 2 : ℝ) * (ζ * a ^ 2 + β * b ^ 2) := rfl

@[simp, grind =] lemma hyperbolicAuxTerm_apply (a b ζ β : ℝ) :
    hyperbolicAuxTerm a b ζ β = (1 / 2 : ℝ) * (ζ * a ^ 2 + β * b ^ 2) := rfl

/-- `PaperLib.Optimization.hyperbolicAuxTerm` is nonnegative whenever `0 ≤ ζ` and `0 ≤ β`. -/
theorem hyperbolicAuxTerm_nonneg (a b : ℝ) {ζ β : ℝ} (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) :
    0 ≤ hyperbolicAuxTerm a b ζ β := by rw [hyperbolicAuxTerm_apply]; positivity

/-- Separable finite-sum quadratic auxiliary objective
`∑ i, hyperbolicAuxTerm (a i) (b i) (ζ i) (β i)` over a `Fintype` index set `ι`. -/
@[expose] noncomputable def hyperbolicAuxObj {ι : Type*} [Fintype ι] (a b ζ β : ι → ℝ) : ℝ :=
  ∑ i, hyperbolicAuxTerm (a i) (b i) (ζ i) (β i)

lemma hyperbolicAuxObj_def {ι : Type*} [Fintype ι] :
    hyperbolicAuxObj (ι := ι) = fun a b ζ β ↦ ∑ i, hyperbolicAuxTerm (a i) (b i) (ζ i) (β i) := rfl

@[simp, grind =] lemma hyperbolicAuxObj_apply {ι : Type*} [Fintype ι] (a b ζ β : ι → ℝ) :
    hyperbolicAuxObj a b ζ β = ∑ i, hyperbolicAuxTerm (a i) (b i) (ζ i) (β i) := rfl

/-- `PaperLib.Optimization.hyperbolicAuxObj` is nonnegative whenever `0 ≤ ζ i` and `0 ≤ β i` for
all `i`. -/
theorem hyperbolicAuxObj_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℝ) {ζ β : ι → ℝ}
    (hζ : ∀ i, 0 ≤ ζ i) (hβ : ∀ i, 0 ≤ β i) : 0 ≤ hyperbolicAuxObj a b ζ β := by
  rw [hyperbolicAuxObj_apply]
  exact Finset.sum_nonneg fun i _ ↦ hyperbolicAuxTerm_nonneg (a i) (b i) (hζ i) (hβ i)

/-- Closed-form optimal first multiplier `ζ = b / a` for `hyperbolicAuxTerm a b` on
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 ≤ p.1 * p.2}` when `0 < a` and `0 < b`. -/
@[expose] noncomputable def optAuxZeta (a b : ℝ) : ℝ := b / a

lemma optAuxZeta_def : optAuxZeta = fun a b : ℝ ↦ b / a := rfl

@[simp, grind =] lemma optAuxZeta_apply (a b : ℝ) : optAuxZeta a b = b / a := rfl

/-- Closed-form optimal second multiplier `β = a / b` for `hyperbolicAuxTerm a b` on
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 ≤ p.1 * p.2}` when `0 < a` and `0 < b`. -/
@[expose] noncomputable def optAuxBeta (a b : ℝ) : ℝ := a / b

lemma optAuxBeta_def : optAuxBeta = fun a b : ℝ ↦ a / b := rfl

@[simp, grind =] lemma optAuxBeta_apply (a b : ℝ) : optAuxBeta a b = a / b := rfl

/-- `PaperLib.Optimization.optAuxZeta` is strictly positive when `0 < a` and `0 < b`. -/
theorem optAuxZeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < optAuxZeta a b := div_pos hb ha

/-- `PaperLib.Optimization.optAuxBeta` is strictly positive when `0 < a` and `0 < b`. -/
theorem optAuxBeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < optAuxBeta a b := div_pos ha hb

/-- For nonzero `a` and `b`, `(optAuxZeta a b, optAuxBeta a b)` satisfies `ζ * β = 1`. -/
theorem optAuxZeta_mul_optAuxBeta {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    optAuxZeta a b * optAuxBeta a b = 1 := by
  rw [optAuxZeta_apply, optAuxBeta_apply]; field_simp

/-- At `(optAuxZeta a b, optAuxBeta a b)` for nonzero `a` and `b`, `hyperbolicAuxTerm` recovers the
exact product `a * b`. -/
theorem hyperbolicAuxTerm_optAux {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hyperbolicAuxTerm a b (optAuxZeta a b) (optAuxBeta a b) = a * b := by
  rw [hyperbolicAuxTerm_apply, optAuxZeta_apply, optAuxBeta_apply]; field_simp; ring

/-- Exact sum-of-squares decomposition of `PaperLib.Optimization.hyperbolicAuxTerm` for
`0 ≤ ζ`, `0 ≤ β`. -/
theorem hyperbolicAuxTerm_eq_add_sq {ζ β : ℝ} (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (a b : ℝ) :
    hyperbolicAuxTerm a b ζ β = √(ζ * β) * (a * b) + (1 / 2 : ℝ) * (√ζ * a - √β * b) ^ 2 := by
  rw [hyperbolicAuxTerm_apply, Real.sqrt_mul hζ β, sub_sq, mul_pow, mul_pow, Real.sq_sqrt hζ,
    Real.sq_sqrt hβ]; ring

/-- For `0 ≤ ζ`, `0 ≤ β`, and `1 ≤ ζ * β`, `hyperbolicAuxTerm a b ζ β` majorizes `|a * b|` for all
real `a` and `b`. -/
theorem abs_mul_le_hyperbolicAuxTerm (a b : ℝ) {ζ β : ℝ}
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) : |a * b| ≤ hyperbolicAuxTerm a b ζ β := by
  have habs : hyperbolicAuxTerm (|a|) (|b|) ζ β = hyperbolicAuxTerm a b ζ β := by
    simp only [hyperbolicAuxTerm_apply, sq_abs]
  rw [abs_mul, ← habs, hyperbolicAuxTerm_eq_add_sq hζ hβ (|a|) (|b|)]
  have hprod : |a| * |b| ≤ √(ζ * β) * (|a| * |b|) :=
    le_mul_of_one_le_left (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (Real.one_le_sqrt.mpr hζβ)
  have hsq : 0 ≤ (1 / 2 : ℝ) * (√ζ * |a| - √β * |b|) ^ 2 := by positivity
  linarith

/-- Arithmetic–geometric mean majorization: whenever `0 ≤ ζ`, `0 ≤ β`, and `1 ≤ ζ * β`,
`a * b ≤ hyperbolicAuxTerm a b ζ β` for all `a, b : ℝ`. -/
theorem mul_le_hyperbolicAuxTerm (a b : ℝ) {ζ β : ℝ}
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) : a * b ≤ hyperbolicAuxTerm a b ζ β :=
  (le_abs_self (a * b)).trans (abs_mul_le_hyperbolicAuxTerm a b hζ hβ hζβ)

/-- **Unique attainment of the scalar hyperbolic auxiliary majorant**: for `0 < a`, `0 < b`, and
any `0 ≤ ζ`, `0 ≤ β` with `1 ≤ ζ * β`, equality `hyperbolicAuxTerm a b ζ β = a * b` holds if and
only if `(ζ, β) = (optAuxZeta a b, optAuxBeta a b)`. -/
theorem hyperbolicAuxTerm_eq_mul_iff {a b ζ β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) :
    hyperbolicAuxTerm a b ζ β = a * b ↔ ζ = optAuxZeta a b ∧ β = optAuxBeta a b := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [h1, h2]; exact hyperbolicAuxTerm_optAux ha.ne' hb.ne'⟩
  have hdecomp := hyperbolicAuxTerm_eq_add_sq hζ hβ a b
  have hab : 0 < a * b := mul_pos ha hb
  have hgap1 : 0 ≤ (√(ζ * β) - 1) * (a * b) :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr hζβ)) hab.le
  have hgap2 : 0 ≤ (1 / 2 : ℝ) * (√ζ * a - √β * b) ^ 2 := by positivity
  have hsqrt_eq : √(ζ * β) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (√(ζ * β) - 1) * (a * b) = 0)).resolve_right
      hab.ne')
  have hprod_eq : ζ * β = 1 := by rw [← Real.sq_sqrt (mul_nonneg hζ hβ), hsqrt_eq, one_pow]
  have hbal_sq : ζ * a ^ 2 = β * b ^ 2 := by
    have hbal : √ζ * a = √β * b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [← Real.sq_sqrt hζ, ← Real.sq_sqrt hβ, ← mul_pow, ← mul_pow, hbal]
  have hζ_sq : (ζ * a) ^ 2 = b ^ 2 := by
    calc
      (ζ * a) ^ 2 = ζ * (ζ * a ^ 2) := by ring
      _ = (ζ * β) * b ^ 2 := by rw [hbal_sq]; ring
      _ = b ^ 2 := by rw [hprod_eq, one_mul]
  have hζa : ζ * a = b := (sq_eq_sq₀ (mul_nonneg hζ ha.le) hb.le).mp hζ_sq
  refine ⟨(eq_div_iff ha.ne').mpr hζa, (eq_div_iff hb.ne').mpr ?_⟩
  calc
    β * b = β * (ζ * a) := by rw [← hζa]
    _ = (ζ * β) * a := by ring
    _ = a := by rw [hprod_eq, one_mul]

/-- `(optAuxZeta a b, optAuxBeta a b)` globally minimizes `p ↦ hyperbolicAuxTerm a b p.1 p.2` over
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 ≤ p.1 * p.2}` when `0 < a` and `0 < b`. -/
theorem isMinOn_hyperbolicAuxTerm_optAux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMinOn (fun p : ℝ × ℝ ↦ hyperbolicAuxTerm a b p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 ≤ p.1 * p.2} (optAuxZeta a b, optAuxBeta a b) := by
  rintro p ⟨hp₁, hp₂, hp₁₂⟩
  change hyperbolicAuxTerm a b (optAuxZeta a b) (optAuxBeta a b) ≤ hyperbolicAuxTerm a b p.1 p.2
  rw [hyperbolicAuxTerm_optAux ha.ne' hb.ne']
  exact mul_le_hyperbolicAuxTerm a b hp₁.le hp₂.le hp₁₂

/-- Closed-form optimal first multiplier `ζ = 1 / (a * b)` for a ratio term `a / b`. -/
@[expose] noncomputable def optRatioZeta (a b : ℝ) : ℝ := 1 / (a * b)

lemma optRatioZeta_def : optRatioZeta = fun a b : ℝ ↦ 1 / (a * b) := rfl

@[simp, grind =] lemma optRatioZeta_apply (a b : ℝ) : optRatioZeta a b = 1 / (a * b) := rfl

/-- Closed-form optimal second multiplier `β = a * b` for a ratio term `a / b`. -/
@[expose] noncomputable def optRatioBeta (a b : ℝ) : ℝ := a * b

lemma optRatioBeta_def : optRatioBeta = fun a b : ℝ ↦ a * b := rfl

@[simp, grind =] lemma optRatioBeta_apply (a b : ℝ) : optRatioBeta a b = a * b := rfl

/-- `optRatioZeta a b` specializes `optAuxZeta a (1 / b)` for every `a, b : ℝ`. -/
theorem optRatioZeta_eq_optAuxZeta_one_div (a b : ℝ) : optRatioZeta a b = optAuxZeta a (1 / b) := by
  rw [optRatioZeta_apply, optAuxZeta_apply, div_div, mul_comm b a]

/-- `optRatioBeta a b` specializes `optAuxBeta a (1 / b)` for every `a, b : ℝ`. -/
theorem optRatioBeta_eq_optAuxBeta_one_div (a b : ℝ) : optRatioBeta a b = optAuxBeta a (1 / b) := by
  rw [optRatioBeta_apply, optAuxBeta_apply, one_div, div_inv_eq_mul]

/-- `Optimization.optRatioZeta` is strictly positive when `0 < a` and `0 < b`. -/
theorem optRatioZeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < optRatioZeta a b :=
  one_div_pos.mpr (mul_pos ha hb)

/-- `Optimization.optRatioBeta` is strictly positive when `0 < a` and `0 < b`. -/
theorem optRatioBeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < optRatioBeta a b :=
  mul_pos ha hb

/-- For nonzero `a` and `b`, `(optRatioZeta a b, optRatioBeta a b)` satisfies `ζ * β = 1`. -/
theorem optRatioZeta_mul_optRatioBeta {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    optRatioZeta a b * optRatioBeta a b = 1 := by
  rw [optRatioZeta_apply, optRatioBeta_apply, one_div_mul_cancel (mul_ne_zero ha hb)]

/-- At `(optRatioZeta a b, optRatioBeta a b)` for nonzero `a` and `b`,
`hyperbolicAuxTerm a (1 / b)` equals the exact ratio `a / b`. -/
theorem hyperbolicAuxTerm_optRatio_self {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hyperbolicAuxTerm a (1 / b) (optRatioZeta a b) (optRatioBeta a b) = a / b := by
  rw [optRatioZeta_eq_optAuxZeta_one_div, optRatioBeta_eq_optAuxBeta_one_div,
    hyperbolicAuxTerm_optAux ha (one_div_ne_zero hb), mul_one_div]

/-- Exact sum-of-squares majorization gap for the ratio surrogate at reference `(a, b)`. -/
theorem hyperbolicAuxTerm_optRatio_sub_div {a b a' b' : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    hyperbolicAuxTerm a' (1 / b') (optRatioZeta a b) (optRatioBeta a b) - a' / b' =
      (a' * b' - a * b) ^ 2 / (2 * a * b * b' ^ 2) := by
  rw [hyperbolicAuxTerm_apply, optRatioZeta_apply, optRatioBeta_apply]; field_simp; ring

/-- For any `0 ≤ ζ`, `0 ≤ β` with `1 ≤ ζ * β`, `a / b ≤ hyperbolicAuxTerm a (1 / b) ζ β`. -/
theorem div_le_hyperbolicAuxTerm_one_div (a b : ℝ) {ζ β : ℝ}
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) : a / b ≤ hyperbolicAuxTerm a (1 / b) ζ β := by
  rw [div_eq_mul_one_div]; exact mul_le_hyperbolicAuxTerm a (1 / b) hζ hβ hζβ

/-- Majorization of `a' / b'` (`0 < b'`) at multipliers `(optRatioZeta a b, optRatioBeta a b)`. -/
theorem div_le_hyperbolicAuxTerm_optRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (a' : ℝ)
    {b' : ℝ} (hb' : 0 < b') :
    a' / b' ≤ hyperbolicAuxTerm a' (1 / b') (optRatioZeta a b) (optRatioBeta a b) := by
  have hgap := hyperbolicAuxTerm_optRatio_sub_div ha.ne' hb.ne' hb'.ne' (a' := a')
  have hnonneg : 0 ≤ (a' * b' - a * b) ^ 2 / (2 * a * b * b' ^ 2) := by positivity
  linarith

/-- **Equality in the ratio surrogate majorization** (`0 < a`, `0 < b`, `0 < b'`) holds iff
`a' * b' = a * b`. -/
theorem hyperbolicAuxTerm_optRatio_eq_div_iff {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b') :
    hyperbolicAuxTerm a' (1 / b') (optRatioZeta a b) (optRatioBeta a b) = a' / b' ↔
      a' * b' = a * b := by
  rw [← sub_eq_zero, hyperbolicAuxTerm_optRatio_sub_div ha.ne' hb.ne' hb'.ne', div_eq_zero_iff]
  have hden : 2 * a * b * b' ^ 2 ≠ 0 := by positivity
  simp [hden, sub_eq_zero]

/-- Sum-of-ratios majorization at reference multipliers `(optRatioZeta, optRatioBeta)`. -/
theorem sum_div_le_hyperbolicAuxObj_optRatio {ι : Type*} [Fintype ι] {a₀ b₀ : ι → ℝ}
    (ha₀ : ∀ i, 0 < a₀ i) (hb₀ : ∀ i, 0 < b₀ i) (a₁ : ι → ℝ) {b₁ : ι → ℝ} (hb₁ : ∀ i, 0 < b₁ i) :
    ∑ i, a₁ i / b₁ i ≤
      hyperbolicAuxObj a₁ (fun i ↦ 1 / b₁ i)
        (fun i ↦ optRatioZeta (a₀ i) (b₀ i)) (fun i ↦ optRatioBeta (a₀ i) (b₀ i)) := by
  rw [hyperbolicAuxObj_apply]
  exact Finset.sum_le_sum fun i _ ↦
    div_le_hyperbolicAuxTerm_optRatio (ha₀ i) (hb₀ i) (a₁ i) (hb₁ i)

/-- Exactness of `Optimization.hyperbolicAuxObj` at its own optimal ratio multipliers. -/
theorem hyperbolicAuxObj_optRatio_self {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    hyperbolicAuxObj a (fun i ↦ 1 / b i)
      (fun i ↦ optRatioZeta (a i) (b i)) (fun i ↦ optRatioBeta (a i) (b i)) =
      ∑ i, a i / b i := by
  rw [hyperbolicAuxObj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hyperbolicAuxTerm_optRatio_self (ha i) (hb i)

/-- **Three-step majorize-minimize sandwich chain** for an alternating fractional-programming step
from `x₀` to `x₁` comparing `∑ i, A x₁ i / B x₁ i`, the auxiliary surrogates, and
`∑ i, A x₀ i / B x₀ i`. -/
theorem alternating_hyperbolicAux_sandwich {α ι : Type*} [Fintype ι] {A B : α → ι → ℝ}
    {x₀ x₁ : α} (hA₀ : ∀ i, 0 < A x₀ i) (hB₀ : ∀ i, 0 < B x₀ i) (hB₁ : ∀ i, 0 < B x₁ i)
    (hstep : hyperbolicAuxObj (A x₁) (fun i ↦ 1 / B x₁ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ≤
      hyperbolicAuxObj (A x₀) (fun i ↦ 1 / B x₀ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i))) :
    ∑ i, A x₁ i / B x₁ i ≤ hyperbolicAuxObj (A x₁) (fun i ↦ 1 / B x₁ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ∧
      hyperbolicAuxObj (A x₁) (fun i ↦ 1 / B x₁ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ≤
      hyperbolicAuxObj (A x₀) (fun i ↦ 1 / B x₀ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ∧
      hyperbolicAuxObj (A x₀) (fun i ↦ 1 / B x₀ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) =
        ∑ i, A x₀ i / B x₀ i :=
  ⟨sum_div_le_hyperbolicAuxObj_optRatio hA₀ hB₀ (A x₁) hB₁, hstep,
    hyperbolicAuxObj_optRatio_self (fun i ↦ (hA₀ i).ne') (fun i ↦ (hB₀ i).ne')⟩

/-- **Monotone sum-of-ratios objective descent** across one alternating subproblem step. -/
theorem alternating_sum_div_le {α ι : Type*} [Fintype ι] {A B : α → ι → ℝ} {x₀ x₁ : α}
    (hA₀ : ∀ i, 0 < A x₀ i) (hB₀ : ∀ i, 0 < B x₀ i) (hB₁ : ∀ i, 0 < B x₁ i)
    (hstep : hyperbolicAuxObj (A x₁) (fun i ↦ 1 / B x₁ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ≤
      hyperbolicAuxObj (A x₀) (fun i ↦ 1 / B x₀ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i))) :
    ∑ i, A x₁ i / B x₁ i ≤ ∑ i, A x₀ i / B x₀ i := by
  obtain ⟨h₁, h₂, h₃⟩ := alternating_hyperbolicAux_sandwich hA₀ hB₀ hB₁ hstep
  exact (h₁.trans h₂).trans_eq h₃

/-- **Trajectory monotonicity (`Antitone`)** of the sum-of-ratios objective along an alternating
sequence `x : ℕ → α` satisfying the subproblem decrease condition at every step. -/
theorem alternating_sum_div_antitone {α ι : Type*} [Fintype ι] {A B : α → ι → ℝ} {x : ℕ → α}
    (hA : ∀ k i, 0 < A (x k) i) (hB : ∀ k i, 0 < B (x k) i)
    (hstep : ∀ k, hyperbolicAuxObj (A (x (k + 1))) (fun i ↦ 1 / B (x (k + 1)) i)
        (fun i ↦ optRatioZeta (A (x k) i) (B (x k) i))
        (fun i ↦ optRatioBeta (A (x k) i) (B (x k) i)) ≤
      hyperbolicAuxObj (A (x k)) (fun i ↦ 1 / B (x k) i)
        (fun i ↦ optRatioZeta (A (x k) i) (B (x k) i))
        (fun i ↦ optRatioBeta (A (x k) i) (B (x k) i))) :
    Antitone (fun k ↦ ∑ i, A (x k) i / B (x k) i) :=
  antitone_nat_of_succ_le fun k ↦ alternating_sum_div_le (hA k) (hB k) (hB (k + 1)) (hstep k)

/-- **Fixed-point product stationarity**: if an alternating step achieves zero objective decrease
`∑ i, A x₁ i / B x₁ i = ∑ i, A x₀ i / B x₀ i`, then both sandwich inequalities are tight and
`A x₁ i * B x₁ i = A x₀ i * B x₀ i` for every index `i`. -/
theorem alternating_fixedPoint_mul_eq {α ι : Type*} [Fintype ι] {A B : α → ι → ℝ} {x₀ x₁ : α}
    (hA₀ : ∀ i, 0 < A x₀ i) (hB₀ : ∀ i, 0 < B x₀ i) (hB₁ : ∀ i, 0 < B x₁ i)
    (hstep : hyperbolicAuxObj (A x₁) (fun i ↦ 1 / B x₁ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ≤
      hyperbolicAuxObj (A x₀) (fun i ↦ 1 / B x₀ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)))
    (heq : ∑ i, A x₁ i / B x₁ i = ∑ i, A x₀ i / B x₀ i) (i : ι) :
    A x₁ i * B x₁ i = A x₀ i * B x₀ i := by
  obtain ⟨h₁, h₂, h₃⟩ := alternating_hyperbolicAux_sandwich hA₀ hB₀ hB₁ hstep
  have hsum_eq : ∑ j, A x₁ j / B x₁ j = ∑ j, hyperbolicAuxTerm (A x₁ j) (1 / B x₁ j)
      (optRatioZeta (A x₀ j) (B x₀ j)) (optRatioBeta (A x₀ j) (B x₀ j)) := by
    rw [← hyperbolicAuxObj_apply]; linarith [h₁, h₂, h₃]
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦
    div_le_hyperbolicAuxTerm_optRatio (hA₀ j) (hB₀ j) (A x₁ j) (hB₁ j)).mp hsum_eq i
    (Finset.mem_univ i)
  exact (hyperbolicAuxTerm_optRatio_eq_div_iff (hA₀ i) (hB₀ i) (hB₁ i)).mp hterm_eq.symm

/-- **Fixed-point multiplier stationarity**: if `∑ i, A x₁ i / B x₁ i = ∑ i, A x₀ i / B x₀ i` across
an alternating step, the updated multipliers `(optRatioZeta, optRatioBeta)` at `x₁` coincide
componentwise with those at `x₀`. -/
theorem alternating_fixedPoint_optRatio_eq {α ι : Type*} [Fintype ι] {A B : α → ι → ℝ}
    {x₀ x₁ : α} (hA₀ : ∀ i, 0 < A x₀ i) (hB₀ : ∀ i, 0 < B x₀ i) (hB₁ : ∀ i, 0 < B x₁ i)
    (hstep : hyperbolicAuxObj (A x₁) (fun i ↦ 1 / B x₁ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)) ≤
      hyperbolicAuxObj (A x₀) (fun i ↦ 1 / B x₀ i)
        (fun i ↦ optRatioZeta (A x₀ i) (B x₀ i)) (fun i ↦ optRatioBeta (A x₀ i) (B x₀ i)))
    (heq : ∑ i, A x₁ i / B x₁ i = ∑ i, A x₀ i / B x₀ i) (i : ι) :
    optRatioZeta (A x₁ i) (B x₁ i) = optRatioZeta (A x₀ i) (B x₀ i) ∧
      optRatioBeta (A x₁ i) (B x₁ i) = optRatioBeta (A x₀ i) (B x₀ i) := by
  have hmul := alternating_fixedPoint_mul_eq hA₀ hB₀ hB₁ hstep heq i
  simp only [optRatioZeta_apply, optRatioBeta_apply, hmul, and_self]

end AuxiliarySubproblem

/-! ### 2. Konno–Kuno–Yajima linear hyperbolic cutting planes -/

section HyperbolicCuttingPlanes

/-- Linear hyperbolic cutting-plane function `2 - β * √(ζ₀ / β₀) - ζ * √(β₀ / ζ₀)` generated at a
reference point `(ζ₀, β₀)` and evaluated at `(ζ, β)`. -/
@[expose] noncomputable def hyperbolicCut (ζ₀ β₀ ζ β : ℝ) : ℝ :=
  2 - β * √(ζ₀ / β₀) - ζ * √(β₀ / ζ₀)

lemma hyperbolicCut_def :
    hyperbolicCut = fun ζ₀ β₀ ζ β : ℝ ↦ 2 - β * √(ζ₀ / β₀) - ζ * √(β₀ / ζ₀) := rfl

@[simp, grind =] lemma hyperbolicCut_apply (ζ₀ β₀ ζ β : ℝ) :
    hyperbolicCut ζ₀ β₀ ζ β = 2 - β * √(ζ₀ / β₀) - ζ * √(β₀ / ζ₀) := rfl

/-- Homogeneous real linear form `p ↦ p.2 * √(ζ₀ / β₀) + p.1 * √(β₀ / ζ₀)` on `ℝ × ℝ` underlying
`PaperLib.Optimization.hyperbolicCut`. -/
@[expose] noncomputable def hyperbolicCutLinearMap (ζ₀ β₀ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := p.2 * √(ζ₀ / β₀) + p.1 * √(β₀ / ζ₀)
  map_add' p q := by simp only [Prod.snd_add, Prod.fst_add]; ring
  map_smul' c p := by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring

lemma hyperbolicCutLinearMap_def (ζ₀ β₀ : ℝ) :
    (hyperbolicCutLinearMap ζ₀ β₀ : ℝ × ℝ → ℝ) =
      fun p ↦ p.2 * √(ζ₀ / β₀) + p.1 * √(β₀ / ζ₀) := rfl

@[simp, grind =] lemma hyperbolicCutLinearMap_apply (ζ₀ β₀ : ℝ) (p : ℝ × ℝ) :
    hyperbolicCutLinearMap ζ₀ β₀ p = p.2 * √(ζ₀ / β₀) + p.1 * √(β₀ / ζ₀) := rfl

/-- Affine decomposition `hyperbolicCut ζ₀ β₀ p.1 p.2 = 2 - hyperbolicCutLinearMap ζ₀ β₀ p`. -/
theorem hyperbolicCut_eq_sub_linearMap (ζ₀ β₀ : ℝ) (p : ℝ × ℝ) :
    hyperbolicCut ζ₀ β₀ p.1 p.2 = 2 - hyperbolicCutLinearMap ζ₀ β₀ p := by
  simp only [hyperbolicCut_apply, hyperbolicCutLinearMap_apply]; ring

/-- **Exact sum-of-squares tangency identity** for `Optimization.hyperbolicCut`: when `0 < ζ₀`,
`0 < β₀`, `0 ≤ ζ`, and `0 ≤ β`,
`hyperbolicCut ζ₀ β₀ ζ β = 2 - 2 * √(ζ * β) - (√β * √ζ₀ - √ζ * √β₀) ^ 2 / √(ζ₀ * β₀)`. -/
theorem hyperbolicCut_eq_sub_sq {ζ₀ β₀ ζ β : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀)
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) :
    hyperbolicCut ζ₀ β₀ ζ β =
      2 - 2 * √(ζ * β) - (√β * √ζ₀ - √ζ * √β₀) ^ 2 / √(ζ₀ * β₀) := by
  have hsζ₀ : 0 < √ζ₀ := Real.sqrt_pos.mpr hζ₀
  have hsβ₀ : 0 < √β₀ := Real.sqrt_pos.mpr hβ₀
  rw [hyperbolicCut_apply, Real.sqrt_div hζ₀.le β₀, Real.sqrt_div hβ₀.le ζ₀,
    Real.sqrt_mul hζ₀.le β₀, Real.sqrt_mul hζ β, sub_sq, mul_pow, mul_pow,
    Real.sq_sqrt hβ, Real.sq_sqrt hζ₀.le, Real.sq_sqrt hζ, Real.sq_sqrt hβ₀.le]
  field_simp [hsζ₀.ne', hsβ₀.ne']
  linear_combination -β * Real.mul_self_sqrt hζ₀.le - ζ * Real.mul_self_sqrt hβ₀.le

/-- For any positive reference `(ζ₀, β₀)` and nonnegative `(ζ, β)`,
`hyperbolicCut ζ₀ β₀ ζ β ≤ 2 - 2 * √(ζ * β)`. -/
theorem hyperbolicCut_le_two_sub_two_sqrt {ζ₀ β₀ ζ β : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀)
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) : hyperbolicCut ζ₀ β₀ ζ β ≤ 2 - 2 * √(ζ * β) := by
  rw [hyperbolicCut_eq_sub_sq hζ₀ hβ₀ hζ hβ]
  have hsq : 0 ≤ (√β * √ζ₀ - √ζ * √β₀) ^ 2 / √(ζ₀ * β₀) := by positivity
  linarith

/-- **Outer-approximation soundness of `Optimization.hyperbolicCut`**: for any `0 < ζ₀`, `0 < β₀`,
and any hyperbolic-feasible point `(ζ, β)` (`0 ≤ ζ`, `0 ≤ β`, `1 ≤ ζ * β`),
`hyperbolicCut ζ₀ β₀ ζ β ≤ 0`. -/
theorem hyperbolicCut_nonpos_of_one_le_mul {ζ₀ β₀ ζ β : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀)
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) : hyperbolicCut ζ₀ β₀ ζ β ≤ 0 := by
  have hle := hyperbolicCut_le_two_sub_two_sqrt hζ₀ hβ₀ hζ hβ
  have hsqrt : 1 ≤ √(ζ * β) := Real.one_le_sqrt.mpr hζβ
  linarith

/-- **Ray evaluation identity**: along the ray `t ↦ (t * ζ₀, t * β₀)` through a positive reference
point `(ζ₀, β₀)`, `hyperbolicCut ζ₀ β₀ (t * ζ₀) (t * β₀) = 2 - 2 * t * √(ζ₀ * β₀)`. -/
theorem hyperbolicCut_ray {ζ₀ β₀ : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀) (t : ℝ) :
    hyperbolicCut ζ₀ β₀ (t * ζ₀) (t * β₀) = 2 - 2 * t * √(ζ₀ * β₀) := by
  have hsζ₀ : 0 < √ζ₀ := Real.sqrt_pos.mpr hζ₀
  have hsβ₀ : 0 < √β₀ := Real.sqrt_pos.mpr hβ₀
  rw [hyperbolicCut_apply, Real.sqrt_div hζ₀.le β₀, Real.sqrt_div hβ₀.le ζ₀,
    Real.sqrt_mul hζ₀.le β₀]
  field_simp [hsζ₀.ne', hsβ₀.ne']
  linear_combination
    t * (2 * √β₀ ^ 2 - β₀) * Real.mul_self_sqrt hζ₀.le + t * ζ₀ * Real.mul_self_sqrt hβ₀.le

/-- **Self-evaluation identity**: for `0 < ζ` and `0 < β`,
`hyperbolicCut ζ β ζ β = 2 - 2 * √(ζ * β)`. -/
theorem hyperbolicCut_self {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) :
    hyperbolicCut ζ β ζ β = 2 - 2 * √(ζ * β) := by simpa using hyperbolicCut_ray hζ hβ 1

/-- For `0 < ζ` and `0 < β`, `hyperbolicCut ζ β ζ β ≤ 0` holds if and only if `1 ≤ ζ * β`. -/
theorem hyperbolicCut_self_nonpos_iff {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) :
    hyperbolicCut ζ β ζ β ≤ 0 ↔ 1 ≤ ζ * β := by
  rw [hyperbolicCut_self hζ hβ]
  refine ⟨fun h ↦ Real.one_le_sqrt.mp (by linarith), fun h ↦ ?_⟩
  have hsqrt : 1 ≤ √(ζ * β) := Real.one_le_sqrt.mpr h
  linarith

/-- **Boundary ray-projection tightness**: for `0 < ζ₀` and `0 < β₀`, the radial boundary
projection `(ζ₀ / √(ζ₀ * β₀), β₀ / √(ζ₀ * β₀))` lies on `{q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 * q.2 = 1}`
and makes `hyperbolicCut ζ₀ β₀` vanish identically. -/
theorem hyperbolicCut_ray_proj_eq_zero {ζ₀ β₀ : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀) :
    0 < ζ₀ / √(ζ₀ * β₀) ∧ 0 < β₀ / √(ζ₀ * β₀) ∧
      (ζ₀ / √(ζ₀ * β₀)) * (β₀ / √(ζ₀ * β₀)) = 1 ∧
      hyperbolicCut ζ₀ β₀ (ζ₀ / √(ζ₀ * β₀)) (β₀ / √(ζ₀ * β₀)) = 0 := by
  have hprod : 0 < ζ₀ * β₀ := mul_pos hζ₀ hβ₀
  have hrt : 0 < √(ζ₀ * β₀) := Real.sqrt_pos.mpr hprod
  refine ⟨div_pos hζ₀ hrt, div_pos hβ₀ hrt, ?_, ?_⟩
  · rw [div_mul_div_comm, Real.mul_self_sqrt hprod.le, div_self hprod.ne']
  · have hray := hyperbolicCut_ray hζ₀ hβ₀ (1 / √(ζ₀ * β₀))
    simp only [one_div, inv_mul_eq_div] at hray
    rw [hray, mul_assoc, inv_mul_cancel₀ hrt.ne', mul_one, sub_self]

/-- **Unique supporting contact point**: for `0 < ζ₀`, `0 < β₀`, and any `0 ≤ ζ`, `0 ≤ β` with
`1 ≤ ζ * β`, the linear cut `hyperbolicCut ζ₀ β₀ ζ β ≤ 0` is active (`= 0`) if and only if `(ζ, β)`
is the radial projection `(ζ₀ / √(ζ₀ * β₀), β₀ / √(ζ₀ * β₀))`. -/
theorem hyperbolicCut_eq_zero_of_one_le_mul_iff {ζ₀ β₀ ζ β : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀)
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) :
    hyperbolicCut ζ₀ β₀ ζ β = 0 ↔ ζ = ζ₀ / √(ζ₀ * β₀) ∧ β = β₀ / √(ζ₀ * β₀) := by
  refine ⟨fun hzero ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [h1, h2]; exact (hyperbolicCut_ray_proj_eq_zero hζ₀ hβ₀).2.2.2⟩
  have hdecomp := hyperbolicCut_eq_sub_sq hζ₀ hβ₀ hζ hβ
  have hrt₀ : 0 < √(ζ₀ * β₀) := Real.sqrt_pos.mpr (mul_pos hζ₀ hβ₀)
  have hsqrt_ge : 1 ≤ √(ζ * β) := Real.one_le_sqrt.mpr hζβ
  have hterm2 : 0 ≤ (√β * √ζ₀ - √ζ * √β₀) ^ 2 / √(ζ₀ * β₀) := by positivity
  have hsqrt_eq : √(ζ * β) = 1 := by linarith
  have hprod_eq : ζ * β = 1 := by rw [← Real.sq_sqrt (mul_nonneg hζ hβ), hsqrt_eq, one_pow]
  have hbal_sq : β * ζ₀ = ζ * β₀ := by
    have hdiv0 : (√β * √ζ₀ - √ζ * √β₀) ^ 2 / √(ζ₀ * β₀) = 0 := by linarith
    have hbal : √β * √ζ₀ = √ζ * √β₀ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hrt₀.ne'))
    rw [← Real.sq_sqrt hβ, ← Real.sq_sqrt hζ₀.le, ← Real.sq_sqrt hζ, ← Real.sq_sqrt hβ₀.le,
      ← mul_pow, ← mul_pow, hbal]
  have hζ_mul : (ζ * √(ζ₀ * β₀)) ^ 2 = ζ₀ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hζ₀ hβ₀).le]
    calc
      ζ ^ 2 * (ζ₀ * β₀) = ζ * (ζ * β₀) * ζ₀ := by ring
      _ = ζ * (β * ζ₀) * ζ₀ := by rw [← hbal_sq]
      _ = (ζ * β) * ζ₀ ^ 2 := by ring
      _ = ζ₀ ^ 2 := by rw [hprod_eq, one_mul]
  have hζ_eq : ζ = ζ₀ / √(ζ₀ * β₀) :=
    (eq_div_iff hrt₀.ne').mpr ((sq_eq_sq₀ (mul_nonneg hζ hrt₀.le) hζ₀.le).mp hζ_mul)
  refine ⟨hζ_eq, (eq_div_iff hrt₀.ne').mpr ?_⟩
  calc
    β * √(ζ₀ * β₀) = (β * ζ₀) * (√(ζ₀ * β₀) / ζ₀) := by field_simp [hζ₀.ne']
    _ = (ζ * β₀) * (√(ζ₀ * β₀) / ζ₀) := by rw [hbal_sq]
    _ = β₀ := by rw [hζ_eq]; field_simp [hζ₀.ne', hrt₀.ne']

/-- **Strict separation of violated iterates**: for `0 < ζ₀`, `0 < β₀`, `ζ₀ * β₀ < 1`,
`0 < hyperbolicCut ζ₀ β₀ ζ₀ β₀`. -/
theorem hyperbolicCut_self_pos_of_mul_lt_one {ζ₀ β₀ : ℝ}
    (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀) (hlt : ζ₀ * β₀ < 1) : 0 < hyperbolicCut ζ₀ β₀ ζ₀ β₀ := by
  rw [hyperbolicCut_self hζ₀ hβ₀]
  linarith [(Real.sqrt_lt_sqrt (mul_pos hζ₀ hβ₀).le hlt).trans_eq Real.sqrt_one]

/-- Outer-approximation predicate requiring `0 ≤ ζ`, `0 ≤ β`, and `hyperbolicCut p.1 p.2 ζ β ≤ 0`
for all `p ∈ S`. -/
@[expose] def IsHyperbolicCutFeasible (S : Set (ℝ × ℝ)) (ζ β : ℝ) : Prop :=
  0 ≤ ζ ∧ 0 ≤ β ∧ ∀ p ∈ S, hyperbolicCut p.1 p.2 ζ β ≤ 0

lemma isHyperbolicCutFeasible_def (S : Set (ℝ × ℝ)) (ζ β : ℝ) :
    IsHyperbolicCutFeasible S ζ β = (0 ≤ ζ ∧ 0 ≤ β ∧ ∀ p ∈ S, hyperbolicCut p.1 p.2 ζ β ≤ 0) := rfl

theorem isHyperbolicCutFeasible_iff {S : Set (ℝ × ℝ)} {ζ β : ℝ} :
    IsHyperbolicCutFeasible S ζ β ↔ 0 ≤ ζ ∧ 0 ≤ β ∧ ∀ p ∈ S, hyperbolicCut p.1 p.2 ζ β ≤ 0 := .rfl

/-- Outer-approximating multiplier region `{q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2}`. -/
@[expose] def hyperbolicCutFeasibleSet (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | IsHyperbolicCutFeasible S q.1 q.2}

lemma hyperbolicCutFeasibleSet_def (S : Set (ℝ × ℝ)) :
    hyperbolicCutFeasibleSet S = {q | IsHyperbolicCutFeasible S q.1 q.2} := rfl

@[simp, grind =] lemma mem_hyperbolicCutFeasibleSet_iff {S : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ hyperbolicCutFeasibleSet S ↔ IsHyperbolicCutFeasible S q.1 q.2 := .rfl

/-- Convexity of `{q : ℝ × ℝ | hyperbolicCut ζ₀ β₀ q.1 q.2 ≤ 0}` via `hyperbolicCutLinearMap`. -/
theorem convex_hyperbolicCut_sublevel (ζ₀ β₀ : ℝ) :
    Convex ℝ {q : ℝ × ℝ | hyperbolicCut ζ₀ β₀ q.1 q.2 ≤ 0} := by
  have hpre : {q : ℝ × ℝ | hyperbolicCut ζ₀ β₀ q.1 q.2 ≤ 0} =
      hyperbolicCutLinearMap ζ₀ β₀ ⁻¹' Set.Ici 2 := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, hyperbolicCut_eq_sub_linearMap,
      sub_nonpos]
  rw [hpre]; exact (convex_Ici 2).linear_preimage (hyperbolicCutLinearMap ζ₀ β₀)

/-- Convexity of `{q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2}` for every cut set `S`. -/
theorem convex_isHyperbolicCutFeasible (S : Set (ℝ × ℝ)) :
    Convex ℝ {q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2} := by
  have hset : {q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2} =
      ({q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | 0 ≤ q.2}) ∩
        ⋂ p ∈ S, {q : ℝ × ℝ | hyperbolicCut p.1 p.2 q.1 q.2 ≤ 0} := by
    ext q; simp [isHyperbolicCutFeasible_iff, and_assoc]
  rw [hset]
  refine ((convex_Ici 0).linear_preimage (LinearMap.fst ℝ ℝ ℝ) |>.inter
    ((convex_Ici 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).inter ?_
  exact convex_iInter₂ fun p _ ↦ convex_hyperbolicCut_sublevel p.1 p.2

/-- Closedness of `{q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2}` for every cut set `S`. -/
theorem isClosed_isHyperbolicCutFeasible (S : Set (ℝ × ℝ)) :
    IsClosed {q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2} := by
  have hset : {q : ℝ × ℝ | IsHyperbolicCutFeasible S q.1 q.2} =
      ({q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | 0 ≤ q.2}) ∩
        ⋂ p ∈ S, {q : ℝ × ℝ | hyperbolicCut p.1 p.2 q.1 q.2 ≤ 0} := by
    ext q; simp [isHyperbolicCutFeasible_iff, and_assoc]
  rw [hset]
  refine ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)).inter (isClosed_biInter fun p _ ↦ ?_)
  simp only [hyperbolicCut_apply]; exact isClosed_le (by fun_prop) continuous_const

/-- **Outer-approximation inclusion**: if every reference point in `S` has strictly positive
coordinates, every hyperbolic-feasible pair `(ζ, β)` (`0 ≤ ζ`, `0 ≤ β`, `1 ≤ ζ * β`) satisfies
`IsHyperbolicCutFeasible S ζ β`. -/
theorem isHyperbolicCutFeasible_of_one_le_mul {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) {ζ β : ℝ}
    (hζ : 0 ≤ ζ) (hβ : 0 ≤ β) (hζβ : 1 ≤ ζ * β) : IsHyperbolicCutFeasible S ζ β :=
  ⟨hζ, hβ, fun _ hp ↦
    let ⟨hp₁, hp₂⟩ := hS hp
    hyperbolicCut_nonpos_of_one_le_mul hp₁ hp₂ hζ hβ hζβ⟩

/-- Set-level outer-approximation inclusion into `Optimization.hyperbolicCutFeasibleSet S` whenever
`S ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}`. -/
theorem subset_hyperbolicCutFeasibleSet {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) :
    {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2} ⊆ hyperbolicCutFeasibleSet S :=
  fun _ ⟨hζ, hβ, hζβ⟩ ↦ isHyperbolicCutFeasible_of_one_le_mul hS hζ hβ hζβ

/-- Appending a violated iterate `(ζ₀, β₀)` (`0 < ζ₀`, `0 < β₀`, `ζ₀ * β₀ < 1`) to `S` strictly
eliminates `(ζ₀, β₀)` from `IsHyperbolicCutFeasible (insert (ζ₀, β₀) S)`. -/
theorem not_isHyperbolicCutFeasible_insert_self (S : Set (ℝ × ℝ)) {ζ₀ β₀ : ℝ}
    (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀) (hlt : ζ₀ * β₀ < 1) :
    ¬ IsHyperbolicCutFeasible (insert (ζ₀, β₀) S) ζ₀ β₀ := fun hfeas ↦
  by linarith [hfeas.2.2 (ζ₀, β₀) (Set.mem_insert _ _),
    hyperbolicCut_self_pos_of_mul_lt_one hζ₀ hβ₀ hlt]

/-- **Exactness of the full positive-quadrant cut family**: `IsHyperbolicCutFeasible` over
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}` holds if and only if `0 < ζ ∧ 0 < β ∧ 1 ≤ ζ * β`. -/
theorem isHyperbolicCutFeasible_pos_iff {ζ β : ℝ} :
    IsHyperbolicCutFeasible {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ζ β ↔
      0 < ζ ∧ 0 < β ∧ 1 ≤ ζ * β := by
  refine ⟨fun ⟨hζ, hβ, hcuts⟩ ↦ ?_, fun ⟨hζ, hβ, hζβ⟩ ↦
    isHyperbolicCutFeasible_of_one_le_mul Set.Subset.rfl hζ.le hβ.le hζβ⟩
  have hζ_pos : 0 < ζ := by
    refine lt_of_le_of_ne' hζ fun h0 ↦ ?_; subst h0
    have hb1 : 0 < β + 1 := by linarith
    have hcut := hcuts (1, (β + 1) ^ 2) ⟨zero_lt_one, sq_pos_of_pos hb1⟩
    simp only [hyperbolicCut_apply, zero_mul, sub_zero] at hcut
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hb1.le] at hcut
    have hdiv_lt : β * (1 / (β + 1)) < 1 := by rw [mul_one_div, div_lt_one hb1]; linarith
    linarith
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne' hβ fun h0 ↦ ?_; subst h0
    have hz1 : 0 < ζ + 1 := by linarith
    have hcut := hcuts ((ζ + 1) ^ 2, 1) ⟨sq_pos_of_pos hz1, zero_lt_one⟩
    simp only [hyperbolicCut_apply, zero_mul, sub_zero] at hcut
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hz1.le] at hcut
    have hdiv_lt : ζ * (1 / (ζ + 1)) < 1 := by rw [mul_one_div, div_lt_one hz1]; linarith
    linarith
  exact ⟨hζ_pos, hβ_pos,
    (hyperbolicCut_self_nonpos_iff hζ_pos hβ_pos).mp (hcuts (ζ, β) ⟨hζ_pos, hβ_pos⟩)⟩

/-- Set-level exactness: `hyperbolicCutFeasibleSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}` coincides
with the exact hyperbolic region `{q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2}`. -/
theorem hyperbolicCutFeasibleSet_pos_eq :
    hyperbolicCutFeasibleSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2} := by
  ext ⟨ζ, β⟩
  rw [mem_hyperbolicCutFeasibleSet_iff, isHyperbolicCutFeasible_pos_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hζ, hβ, hζβ⟩ ↦ ⟨hζ.le, hβ.le, hζβ⟩, fun ⟨hζ, hβ, hζβ⟩ ↦ ?_⟩
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by linarith [show ζ * β = 0 by rw [h0, zero_mul]]
  have hβ_ne : β ≠ 0 := fun h0 ↦ by linarith [show ζ * β = 0 by rw [h0, mul_zero]]
  exact ⟨lt_of_le_of_ne' hζ hζ_ne, lt_of_le_of_ne' hβ hβ_ne, hζβ⟩

/-- Enlarging the cut set tightens `Optimization.IsHyperbolicCutFeasible`. -/
theorem IsHyperbolicCutFeasible.of_subset {S₁ S₂ : Set (ℝ × ℝ)} (hsub : S₁ ⊆ S₂) {ζ β : ℝ}
    (h : IsHyperbolicCutFeasible S₂ ζ β) : IsHyperbolicCutFeasible S₁ ζ β :=
  ⟨h.1, h.2.1, fun p hp ↦ h.2.2 p (hsub hp)⟩

/-- `Optimization.hyperbolicCutFeasibleSet` is antitone with respect to cut-set inclusion. -/
theorem hyperbolicCutFeasibleSet_anti : Antitone hyperbolicCutFeasibleSet :=
  fun _ _ hsub _ hq ↦ hq.of_subset hsub

/-- **Monotone tightening of infimal values** as cuts are added (`S₁ ⊆ S₂`). -/
theorem sInf_hyperbolicCutFeasible_mono {S₁ S₂ : Set (ℝ × ℝ)} (hsub : S₁ ⊆ S₂)
    {f : ℝ × ℝ → ℝ} (hne : (hyperbolicCutFeasibleSet S₂).Nonempty)
    (hbdd : BddBelow (f '' hyperbolicCutFeasibleSet S₁)) :
    sInf (f '' hyperbolicCutFeasibleSet S₁) ≤ sInf (f '' hyperbolicCutFeasibleSet S₂) :=
  csInf_le_csInf hbdd (hne.image f) (Set.image_mono (hyperbolicCutFeasibleSet_anti hsub))

/-- **Outer-approximation infimal lower bound**: for any positive-quadrant cut set `S` and objective
`f` bounded below on `hyperbolicCutFeasibleSet S`, the relaxed infimum never exceeds the infimum
over `{q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2}`. -/
theorem sInf_hyperbolicCutFeasible_le_sInf_one_le_mul {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) {f : ℝ × ℝ → ℝ}
    (hbdd : BddBelow (f '' hyperbolicCutFeasibleSet S)) :
    sInf (f '' hyperbolicCutFeasibleSet S) ≤
      sInf (f '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2}) := by
  have hne : ({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2}).Nonempty := ⟨(1, 1), by norm_num⟩
  exact csInf_le_csInf hbdd (hne.image f) (Set.image_mono (subset_hyperbolicCutFeasibleSet hS))

/-- Unconditional lower bound for `Optimization.hyperbolicAuxTerm`: for `0 < a`, `0 < b`, and any
positive-quadrant cut set `S`, the `sInf` over `hyperbolicCutFeasibleSet S` is at most `a * b`. -/
theorem sInf_hyperbolicAuxTerm_cutFeasible_le_mul {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sInf ((fun q : ℝ × ℝ ↦ hyperbolicAuxTerm a b q.1 q.2) '' hyperbolicCutFeasibleSet S) ≤
      a * b := by
  have hbdd :
      BddBelow ((fun q : ℝ × ℝ ↦ hyperbolicAuxTerm a b q.1 q.2) '' hyperbolicCutFeasibleSet S) :=
    ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hyperbolicAuxTerm_nonneg a b hq.1 hq.2.1⟩
  have hopt_mem : (optAuxZeta a b, optAuxBeta a b) ∈ hyperbolicCutFeasibleSet S :=
    isHyperbolicCutFeasible_of_one_le_mul hS (optAuxZeta_pos ha hb).le (optAuxBeta_pos ha hb).le
      (optAuxZeta_mul_optAuxBeta ha.ne' hb.ne').ge
  exact (csInf_le hbdd ⟨(optAuxZeta a b, optAuxBeta a b), hopt_mem, rfl⟩).trans_eq
    (hyperbolicAuxTerm_optAux ha.ne' hb.ne')

end HyperbolicCuttingPlanes

/-! ### 3. Conic quadratic reformulations -/

section ConicReformulations

/-- **Hyperbolic multiplier rotated-cone bridge**: `0 ≤ ζ ∧ 0 ≤ β ∧ 1 ≤ ζ * β` iff
`ProperCone.polarLiftVec 1 0 ζ β ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem one_le_mul_iff_polarLiftVec_mem_rotatedSecondOrderCone (ζ β : ℝ) :
    (0 ≤ ζ ∧ 0 ≤ β ∧ 1 ≤ ζ * β) ↔
      ProperCone.polarLiftVec 1 0 ζ β ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]; norm_num

/-- **Hyperbolic multiplier Lorentz-cone bridge** via `ProperCone.rotatedSecondOrderEquiv`. -/
theorem one_le_mul_iff_rotatedSecondOrderEquiv_mem_secondOrderCone (ζ β : ℝ) :
    (0 ≤ ζ ∧ 0 ≤ β ∧ 1 ≤ ζ * β) ↔
      ProperCone.rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) (ProperCone.polarLiftVec 1 0 ζ β) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))) := by
  rw [ProperCone.mem_secondOrderCone_rotatedSecondOrderEquiv_polarLiftVec_iff]; norm_num

/-- **Explicit Lorentz norm characterization of hyperbolic multipliers**. -/
theorem one_le_mul_iff_lorentz_norm (ζ β : ℝ) :
    (0 ≤ ζ ∧ 0 ≤ β ∧ 1 ≤ ζ * β) ↔
      ‖WithLp.toLp 2 (ζ - β, WithLp.toLp 2 ((2 : ℝ), (0 : ℝ)))‖ ≤ ζ + β := by
  simpa using ProperCone.sq_add_sq_le_mul_iff_lorentz 1 0 ζ β

/-- **Quadratic epigraph rotated-cone bridge**: `u ^ 2 ≤ t` iff
`ProperCone.polarLiftVec u 0 t 1 ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem sq_le_iff_polarLiftVec_mem_rotatedSecondOrderCone (t u : ℝ) :
    u ^ 2 ≤ t ↔
      ProperCone.polarLiftVec u 0 t 1 ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
  exact ⟨fun h ↦ ⟨(sq_nonneg u).trans h, zero_le_one, by linarith⟩,
    fun ⟨_, _, h⟩ ↦ by linarith [h]⟩

/-- **Quadratic epigraph Lorentz-cone bridge** via `ProperCone.rotatedSecondOrderEquiv`. -/
theorem sq_le_iff_rotatedSecondOrderEquiv_mem_secondOrderCone (t u : ℝ) :
    u ^ 2 ≤ t ↔
      ProperCone.rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) (ProperCone.polarLiftVec u 0 t 1) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))) := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    ← sq_le_iff_polarLiftVec_mem_rotatedSecondOrderCone]

private lemma euclideanSpace_toLp_norm_eq {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = √(∑ j, x j ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma euclideanSpace_toLp_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [euclideanSpace_toLp_norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))]

/-- Exact equivalence `√(∑ j, x j ^ 2) ≤ x₀ ↔ 0 ≤ x₀ ∧ ∑ j, x j ^ 2 ≤ x₀ ^ 2` for every `n : ℕ`,
`x₀ : ℝ`, and `x : Fin n → ℝ` (guarded against negative `x₀`). -/
theorem euclidean_sqrt_sum_sq_le_iff {n : ℕ} (x₀ : ℝ) (x : Fin n → ℝ) :
    √(∑ j, x j ^ 2) ≤ x₀ ↔ 0 ≤ x₀ ∧ ∑ j, x j ^ 2 ≤ x₀ ^ 2 := by
  have hsum : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)
  refine ⟨fun h ↦ ?_, fun ⟨hx₀, hsq⟩ ↦ Real.sqrt_le_iff.mpr ⟨hx₀, hsq⟩⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hsum] at hsq
  exact ⟨(Real.sqrt_nonneg _).trans h, hsq⟩

/-- **Finite-dimensional Lorentz cone characterization**: `(x₀, x)` belongs to
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))` if and only if `√(∑ j, x j ^ 2) ≤ x₀`. -/
theorem mem_secondOrderCone_euclideanSpace_iff {n : ℕ} (x₀ : ℝ) (x : Fin n → ℝ) :
    WithLp.toLp 2 (x₀, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) ↔ √(∑ j, x j ^ 2) ≤ x₀ := by
  rw [ProperCone.mem_secondOrderCone_iff]
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ≤ x₀ ↔ √(∑ j, x j ^ 2) ≤ x₀
  rw [euclideanSpace_toLp_norm_eq]

/-- **Finite-dimensional rotated quadratic cone characterization**: `((x₀, x₁), x)` belongs to
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))` if and only if
`0 ≤ x₀ ∧ 0 ≤ x₁ ∧ ∑ j, x j ^ 2 ≤ 2 * x₀ * x₁`. -/
theorem mem_rotatedSecondOrderCone_euclideanSpace_iff {n : ℕ} (x₀ x₁ : ℝ) (x : Fin n → ℝ) :
    WithLp.toLp 2 (WithLp.toLp 2 (x₀, x₁), (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n)) ↔
      0 ≤ x₀ ∧ 0 ≤ x₁ ∧ ∑ j, x j ^ 2 ≤ 2 * x₀ * x₁ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  change (0 ≤ x₀ ∧ 0 ≤ x₁ ∧
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ 2 * x₀ * x₁) ↔ _
  rw [euclideanSpace_toLp_norm_sq]

/-- Equivalence of `n`-dimensional rotated quadratic cone inequalities with Lorentz cone membership
under `ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin n))`. -/
theorem mem_secondOrderCone_rotatedSecondOrderEquiv_euclideanSpace_iff
    {n : ℕ} (x₀ x₁ : ℝ) (x : Fin n → ℝ) :
    ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2
            (WithLp.toLp 2 (x₀, x₁), (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) ↔
      0 ≤ x₀ ∧ 0 ≤ x₁ ∧ ∑ j, x j ^ 2 ≤ 2 * x₀ * x₁ := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    mem_rotatedSecondOrderCone_euclideanSpace_iff]

end ConicReformulations

/-! ### 4. Concrete witnesses and sharpness checks -/

section Witnesses

-- **Symmetric infeasible iterate separation witness**: `(1/2, 1/2)` is strictly cut off
-- (`hyperbolicCut (1/2) (1/2) (1/2) (1/2) = 1 > 0`), while `(1, 1)` (contact point, value `0`) and
-- `(2, 1/2)` (value `-1/2 ≤ 0`) satisfy the linear cut.
example :
    hyperbolicCut (1 / 2) (1 / 2) (1 / 2) (1 / 2) = 1 ∧
      hyperbolicCut (1 / 2) (1 / 2) 1 1 = 0 ∧
      hyperbolicCut (1 / 2) (1 / 2) 2 (1 / 2) = -(1 / 2 : ℝ) := by
  have hdiv : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
  simp only [hyperbolicCut_apply, hdiv, Real.sqrt_one]; norm_num

-- **Asymmetric reference cut witness**: at `(ζ₀, β₀) = (1/4, 1)` (`√(ζ₀ / β₀) = 1/2`,
-- `√(β₀ / ζ₀) = 2`), the violated point `(1/4, 1)` gives `1 > 0`, its radial boundary projection
-- `(1/2, 2)` gives `0` (tight contact), and feasible `(1, 1)` gives `-1/2 ≤ 0`.
example :
    hyperbolicCut (1 / 4) 1 (1 / 4) 1 = 1 ∧
      hyperbolicCut (1 / 4) 1 (1 / 2) 2 = 0 ∧
      hyperbolicCut (1 / 4) 1 1 1 = -(1 / 2 : ℝ) := by
  have h1 : √((1 / 4 : ℝ) / 1) = 1 / 2 := by
    rw [div_one, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : √((1 : ℝ) / (1 / 4)) = 2 := by
    rw [show (1 : ℝ) / (1 / 4) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [hyperbolicCut_apply, h1, h2]; norm_num

-- **Single-cut outer-approximation gap witness**: with `S = {(1, 1)}`, `(3/2, 1/2)` satisfies
-- `IsHyperbolicCutFeasible {(1, 1)} (3/2) (1/2)` yet violates `1 ≤ ζ * β`
-- (`(3/2) * (1/2) = 3/4 < 1`), and inserting `(3/2, 1/2)` into `S` strictly eliminates it.
example :
    IsHyperbolicCutFeasible {(1, 1)} (3 / 2) (1 / 2) ∧ (3 / 2 : ℝ) * (1 / 2) < 1 ∧
      ¬ IsHyperbolicCutFeasible (insert (3 / 2, 1 / 2) {(1, 1)}) (3 / 2) (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num,
    not_isHyperbolicCutFeasible_insert_self {(1, 1)} (by norm_num) (by norm_num) (by norm_num)⟩
  rintro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
  simp only [hyperbolicCut_apply, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one]; norm_num

-- **Two-ratio (`Fin 2`) strict alternating descent witness** (`5/2 → 7/4 → 3/2`).
example :
    let a₀ : Fin 2 → ℝ := ![2, 1]; let b₀ : Fin 2 → ℝ := ![1, 2]
    let a₁ : Fin 2 → ℝ := ![1, 1]; let b₁ : Fin 2 → ℝ := ![1, 2]
    (∑ i, a₁ i / b₁ i) = 3 / 2 ∧
      hyperbolicAuxObj a₁ (fun i ↦ 1 / b₁ i)
        (fun i ↦ optRatioZeta (a₀ i) (b₀ i)) (fun i ↦ optRatioBeta (a₀ i) (b₀ i)) = 7 / 4 ∧
      hyperbolicAuxObj a₀ (fun i ↦ 1 / b₀ i)
        (fun i ↦ optRatioZeta (a₀ i) (b₀ i)) (fun i ↦ optRatioBeta (a₀ i) (b₀ i)) = 5 / 2 ∧
      (∑ i, a₁ i / b₁ i) < ∑ i, a₀ i / b₀ i := by
  simp only [hyperbolicAuxObj_apply, hyperbolicAuxTerm_apply, optRatioZeta_apply,
    optRatioBeta_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

-- **Pythagorean `Fin 2` Euclidean and rotated cone boundary witnesses**: `(5, ![3, 4])` lies in
-- `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` and `((5, 5/2), ![3, 4])` lies in
-- `ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))`.
example :
    WithLp.toLp 2 ((5 : ℝ), (WithLp.toLp 2 (![3, 4] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
      WithLp.toLp 2 (WithLp.toLp 2 ((5 : ℝ), (5 / 2 : ℝ)),
          (WithLp.toLp 2 (![3, 4] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_secondOrderCone_euclideanSpace_iff, euclidean_sqrt_sum_sq_le_iff,
    mem_rotatedSecondOrderCone_euclideanSpace_iff]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Witnesses

end PaperLib.Optimization
