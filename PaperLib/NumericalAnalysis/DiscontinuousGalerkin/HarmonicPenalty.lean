module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Harmonic-Weighted DG Interface Operators, Affine Edge Norms, and Interior-Penalty Stability

Mathematical infrastructure for weighted interior-penalty discontinuous Galerkin (DG) and
discontinuous virtual element methods (DVEM) with heterogeneous diffusion coefficients.

## Main declarations

* **Harmonic-weighted interface weights and averages**: `harmonicMean`, `harmonicWeightLeft`,
  `harmonicWeightRight`, `weightedAvg`, with symmetry (`harmonicMean_comm`, `weightedAvg_comm`),
  normalization (`harmonicWeightLeft_add_right`), flux-average identity (`weightedAvg_flux`),
  consistency (`weightedAvg_const`), two-sided minimum bounds (`min_le_harmonicMean`,
  `harmonicMean_le_two_mul_min`), square-root trace-weight bounds
  (`harmonicMean_sq_le_two_mul_left`, `harmonicMean_le_sqrt_two_mul_left`), and monotonicity
  (`harmonicMean_mono`).
* **Exact 1D affine ($P_1$) edge $L^2$ identity and norm equivalence**: `edgeAffine`,
  `edgeP1NormSq`, exact unit and physical interval integral formulas
  (`intervalIntegral_unit_affine_sq`, `intervalIntegral_edgeAffine_sq`,
  `three_mul_intervalIntegral_edgeAffine_sq`), two-sided discrete norm equivalence
  (`edgeP1NormSq_lower`, `edgeP1NormSq_upper`, `intervalIntegral_edgeAffine_sq_bounds`), and
  sharpness witnesses (`edgeP1NormSq_lower_eq`, `edgeP1NormSq_upper_eq`).
* **Partition-of-unity $P_1$ edge jump stability**: `sum_sq_le_one_of_nonneg_sum_one`,
  `sum_edgeP1NormSq_pou_le`, and `sum_intervalIntegral_edgeAffine_pou_le`.
* **Abstract symmetric interior-penalty (SIPG) coercivity and continuity**: `sipgBilinear`,
  `sipgEnergySq`, `sipgBilinear_symm`, `sipgBilinear_coercive`, `sipgBilinear_continuous`,
  together with nontrivial finite-dimensional witnesses on `Fin 2 → ℝ` demonstrating coercivity,
  continuity, and necessity of a sufficiently large penalty parameter (`sipg_fin2_witness`,
  `sipg_fin2_penalty_necessary`).

## References

* Jimmy Kornelije Gunnarsson, Robert Klöfkorn, *A Discontinuous Galerkin Scheme for the
  Cahn-Hilliard Equations with Discrete Maximum Principle for Arbitrary Polynomial Order*,
  arXiv:2604.00988 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Harmonic-weighted DG interface weights and averages -/

section HarmonicWeights

/-- The harmonic mean `2 a b / (a + b)` of two real numbers `a` and `b`. -/
noncomputable def harmonicMean (a b : ℝ) : ℝ := 2 * a * b / (a + b)

theorem harmonicMean_def (a b : ℝ) : harmonicMean a b = 2 * a * b / (a + b) := rfl

/-- The left harmonic interface weight `b / (a + b)` associated with coefficients `a` and `b`. -/
noncomputable def harmonicWeightLeft (a b : ℝ) : ℝ := b / (a + b)

theorem harmonicWeightLeft_def (a b : ℝ) : harmonicWeightLeft a b = b / (a + b) := rfl

/-- The right harmonic interface weight `a / (a + b)` associated with coefficients `a` and `b`. -/
noncomputable def harmonicWeightRight (a b : ℝ) : ℝ := a / (a + b)

theorem harmonicWeightRight_def (a b : ℝ) : harmonicWeightRight a b = a / (a + b) := rfl

/-- The harmonic-weighted interface average `w^+ u + w^- v`. -/
noncomputable def weightedAvg (a b u v : ℝ) : ℝ :=
  harmonicWeightLeft a b * u + harmonicWeightRight a b * v

theorem weightedAvg_def (a b u v : ℝ) :
    weightedAvg a b u v = harmonicWeightLeft a b * u + harmonicWeightRight a b * v := rfl

/-- Symmetry of the harmonic mean. -/
theorem harmonicMean_comm (a b : ℝ) : harmonicMean a b = harmonicMean b a := by
  simp only [harmonicMean]; ring

/-- The harmonic mean of two equal nonzero real numbers equals the common value. -/
@[simp, grind =]
theorem harmonicMean_self {a : ℝ} (ha : a ≠ 0) : harmonicMean a a = a := by
  have h2a : a + a ≠ 0 := fun h ↦ ha (by linarith)
  simp only [harmonicMean]; field_simp [h2a]; ring

/-- Homogeneity of the harmonic mean under nonzero scaling. -/
theorem harmonicMean_mul_left {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    harmonicMean (c * a) (c * b) = c * harmonicMean a b := by
  simp only [harmonicMean]
  have hfac : c * a + c * b = c * (a + b) := by ring
  rw [hfac]
  by_cases hab : a + b = 0
  · simp [hab]
  · field_simp [hc, hab]

/-- Strict positivity of the harmonic mean for strictly positive arguments. -/
theorem harmonicMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < harmonicMean a b := by
  simp only [harmonicMean]; positivity

/-- Nonnegativity of the harmonic mean for nonnegative arguments. -/
theorem harmonicMean_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ harmonicMean a b := by
  simp only [harmonicMean]; positivity

/-- Swapping `a` and `b` exchanges `harmonicWeightLeft` and `harmonicWeightRight`. -/
theorem harmonicWeightLeft_swap (a b : ℝ) : harmonicWeightLeft a b = harmonicWeightRight b a := by
  simp only [harmonicWeightLeft, harmonicWeightRight, add_comm]

/-- Swapping `a` and `b` exchanges `harmonicWeightRight` and `harmonicWeightLeft`. -/
theorem harmonicWeightRight_swap (a b : ℝ) : harmonicWeightRight a b = harmonicWeightLeft b a := by
  simp only [harmonicWeightLeft, harmonicWeightRight, add_comm]

/-- Partition-of-unity normalization of the left and right harmonic weights. -/
@[simp, grind =]
theorem harmonicWeightLeft_add_right {a b : ℝ} (hab : a + b ≠ 0) :
    harmonicWeightLeft a b + harmonicWeightRight a b = 1 := by
  simp only [harmonicWeightLeft, harmonicWeightRight]
  rw [← add_div, add_comm b a, div_self hab]

/-- Nonnegativity of the left harmonic weight for nonnegative arguments. -/
theorem harmonicWeightLeft_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ harmonicWeightLeft a b := by simp only [harmonicWeightLeft]; positivity

/-- Nonnegativity of the right harmonic weight for nonnegative arguments. -/
theorem harmonicWeightRight_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ harmonicWeightRight a b := by simp only [harmonicWeightRight]; positivity

/-- Upper bound `w^+ ≤ 1` for nonnegative arguments. -/
theorem harmonicWeightLeft_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicWeightLeft a b ≤ 1 := by
  simp only [harmonicWeightLeft]
  by_cases hab : a + b = 0
  · simp [hab]
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm hab))]; linarith

/-- Upper bound `w^- ≤ 1` for nonnegative arguments. -/
theorem harmonicWeightRight_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicWeightRight a b ≤ 1 :=
  harmonicWeightRight_swap a b ▸ harmonicWeightLeft_le_one hb ha

/-- Identity `w^+ * a = harmonicMean a b / 2`. -/
theorem harmonicWeightLeft_mul_eq_half_harmonicMean (a b : ℝ) :
    harmonicWeightLeft a b * a = harmonicMean a b / 2 := by
  simp only [harmonicWeightLeft, harmonicMean]; ring

/-- Identity `w^- * b = harmonicMean a b / 2`. -/
theorem harmonicWeightRight_mul_eq_half_harmonicMean (a b : ℝ) :
    harmonicWeightRight a b * b = harmonicMean a b / 2 := by
  simp only [harmonicWeightRight, harmonicMean]; ring

/-- Lower bound `min a b ≤ harmonicMean a b` for nonnegative reals. -/
theorem min_le_harmonicMean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ harmonicMean a b := by
  simp only [harmonicMean]
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · rw [le_div_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm hab))]
    rcases le_total a b with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith

/-- Upper bound `harmonicMean a b ≤ 2 * a` for nonnegative reals. -/
theorem harmonicMean_le_two_mul_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ≤ 2 * a := by
  simp only [harmonicMean]
  by_cases hab : a + b = 0
  · simp [hab, ha]
  · rw [div_le_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm hab))]; nlinarith

/-- Upper bound `harmonicMean a b ≤ 2 * b` for nonnegative reals. -/
theorem harmonicMean_le_two_mul_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ≤ 2 * b :=
  harmonicMean_comm a b ▸ harmonicMean_le_two_mul_left hb ha

/-- Upper bound `harmonicMean a b ≤ 2 * min a b` for nonnegative reals. -/
theorem harmonicMean_le_two_mul_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ≤ 2 * min a b := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_min (harmonicMean_le_two_mul_left ha hb) (harmonicMean_le_two_mul_right ha hb)

/-- Upper bound `harmonicMean a b ≤ max a b` for nonnegative reals. -/
theorem harmonicMean_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ≤ max a b := by
  simp only [harmonicMean]
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · rw [div_le_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm hab))]
    rcases le_total a b with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- Squared trace-weight bound `(harmonicMean a b)^2 ≤ 2 * harmonicMean a b * a`. -/
theorem harmonicMean_sq_le_two_mul_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ^ 2 ≤ 2 * harmonicMean a b * a := by
  nlinarith [harmonicMean_nonneg ha hb, harmonicMean_le_two_mul_left ha hb]

/-- Squared trace-weight bound `(harmonicMean a b)^2 ≤ 2 * harmonicMean a b * b`. -/
theorem harmonicMean_sq_le_two_mul_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ^ 2 ≤ 2 * harmonicMean a b * b :=
  harmonicMean_comm a b ▸ harmonicMean_sq_le_two_mul_left hb ha

/-- Square-root trace-weight bound `harmonicMean a b ≤ √2 * √(harmonicMean a b) * √a`. -/
theorem harmonicMean_le_sqrt_two_mul_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ≤ Real.sqrt 2 * Real.sqrt (harmonicMean a b) * Real.sqrt a := by
  have hnonneg := harmonicMean_nonneg ha hb
  calc
    harmonicMean a b = Real.sqrt (harmonicMean a b ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (2 * harmonicMean a b * a) :=
      Real.sqrt_le_sqrt (harmonicMean_sq_le_two_mul_left ha hb)
    _ = Real.sqrt (2 * harmonicMean a b) * Real.sqrt a := Real.sqrt_mul (by positivity) a
    _ = Real.sqrt 2 * Real.sqrt (harmonicMean a b) * Real.sqrt a := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Square-root trace-weight bound `harmonicMean a b ≤ √2 * √(harmonicMean a b) * √b`. -/
theorem harmonicMean_le_sqrt_two_mul_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicMean a b ≤ Real.sqrt 2 * Real.sqrt (harmonicMean a b) * Real.sqrt b :=
  harmonicMean_comm a b ▸ harmonicMean_le_sqrt_two_mul_left hb ha

/-- Symmetry of the harmonic-weighted interface average under swapping both pairs. -/
theorem weightedAvg_comm (a b u v : ℝ) : weightedAvg a b u v = weightedAvg b a v u := by
  rw [weightedAvg, weightedAvg, harmonicWeightLeft_swap a b, harmonicWeightRight_swap a b, add_comm]

/-- Consistency of the weighted average on constant values when `a + b ≠ 0`. -/
@[simp, grind =]
theorem weightedAvg_const {a b : ℝ} (hab : a + b ≠ 0) (c : ℝ) :
    weightedAvg a b c c = c := by
  rw [weightedAvg, ← add_mul, harmonicWeightLeft_add_right hab, one_mul]

/-- Weighted flux average identity
`weightedAvg a b (a * g₁) (b * g₂) = (harmonicMean a b / 2) * (g₁ + g₂)`. -/
theorem weightedAvg_flux (a b g₁ g₂ : ℝ) :
    weightedAvg a b (a * g₁) (b * g₂) = harmonicMean a b / 2 * (g₁ + g₂) := by
  simp only [weightedAvg, harmonicWeightLeft, harmonicWeightRight, harmonicMean]; ring

/-- Additivity of the weighted interface average in the flux arguments. -/
theorem weightedAvg_add (a b u₁ u₂ v₁ v₂ : ℝ) :
    weightedAvg a b (u₁ + u₂) (v₁ + v₂) = weightedAvg a b u₁ v₁ + weightedAvg a b u₂ v₂ := by
  simp only [weightedAvg]; ring

/-- Homogeneity of the weighted interface average in the flux arguments. -/
theorem weightedAvg_smul (a b c u v : ℝ) :
    weightedAvg a b (c * u) (c * v) = c * weightedAvg a b u v := by
  simp only [weightedAvg]; ring

/-- Monotonicity of the harmonic mean in its first argument for positive reals. -/
theorem harmonicMean_mono_left {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (hb : 0 < b) (h : a₁ ≤ a₂) :
    harmonicMean a₁ b ≤ harmonicMean a₂ b := by
  simp only [harmonicMean]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hdiff : 2 * a₂ * b * (a₁ + b) - 2 * a₁ * b * (a₂ + b) = 2 * (a₂ - a₁) * b ^ 2 := by ring
  have hnn : 0 ≤ 2 * (a₂ - a₁) * b ^ 2 := by positivity
  linarith

/-- Monotonicity of the harmonic mean in its second argument for positive reals. -/
theorem harmonicMean_mono_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (h : b₁ ≤ b₂) :
    harmonicMean a b₁ ≤ harmonicMean a b₂ := by
  rw [harmonicMean_comm a b₁, harmonicMean_comm a b₂]
  exact harmonicMean_mono_left hb₁ ha h

/-- Joint monotonicity of the harmonic mean in both arguments for positive reals. -/
theorem harmonicMean_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    harmonicMean a₁ b₁ ≤ harmonicMean a₂ b₂ :=
  (harmonicMean_mono_left ha₁ hb₁ ha).trans (harmonicMean_mono_right (lt_of_lt_of_le ha₁ ha) hb₁ hb)

end HarmonicWeights

/-! ### Exact 1D affine ($P_1$) edge $L^2$ identity and norm equivalence -/

section AffineEdgeL2

/-- The unique affine function on `[a, b]` interpolating `r₁` at `a` and `r₂` at `b`. -/
noncomputable def edgeAffine (a b r₁ r₂ x : ℝ) : ℝ :=
  ((b - x) / (b - a)) * r₁ + ((x - a) / (b - a)) * r₂

theorem edgeAffine_def (a b r₁ r₂ : ℝ) :
    edgeAffine a b r₁ r₂ = fun x ↦ ((b - x) / (b - a)) * r₁ + ((x - a) / (b - a)) * r₂ := rfl

@[simp, grind =]
theorem edgeAffine_left {a b : ℝ} (hab : a ≠ b) (r₁ r₂ : ℝ) :
    edgeAffine a b r₁ r₂ a = r₁ := by
  simp [edgeAffine, div_self (sub_ne_zero.mpr hab.symm)]

@[simp, grind =]
theorem edgeAffine_right {a b : ℝ} (hab : a ≠ b) (r₁ r₂ : ℝ) :
    edgeAffine a b r₁ r₂ b = r₂ := by
  simp [edgeAffine, div_self (sub_ne_zero.mpr hab.symm)]

@[simp, grind =]
theorem edgeAffine_unit (r₁ r₂ t : ℝ) :
    edgeAffine 0 1 r₁ r₂ t = (1 - t) * r₁ + t * r₂ := by simp [edgeAffine]

/-- Exact squared $L^2$ norm `(L / 3) * (r₁^2 + r₁ * r₂ + r₂^2)` of an affine function with
endpoint values `r₁, r₂` on an edge of length `L`. -/
noncomputable def edgeP1NormSq (L r₁ r₂ : ℝ) : ℝ := (L / 3) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)

theorem edgeP1NormSq_def (L r₁ r₂ : ℝ) :
    edgeP1NormSq L r₁ r₂ = (L / 3) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := rfl

/-- Symmetry of `edgeP1NormSq` in the two endpoint values. -/
theorem edgeP1NormSq_comm (L r₁ r₂ : ℝ) : edgeP1NormSq L r₁ r₂ = edgeP1NormSq L r₂ r₁ := by
  simp only [edgeP1NormSq]; ring

/-- Nonnegativity of `edgeP1NormSq` for nonnegative edge length `L`. -/
theorem edgeP1NormSq_nonneg {L : ℝ} (hL : 0 ≤ L) (r₁ r₂ : ℝ) :
    0 ≤ edgeP1NormSq L r₁ r₂ := by
  simp only [edgeP1NormSq]
  have hquad : 0 ≤ r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by nlinarith [sq_nonneg (2 * r₁ + r₂), sq_nonneg r₂]
  positivity

/-- Positive definiteness of `edgeP1NormSq` for strictly positive edge length `L`. -/
theorem edgeP1NormSq_eq_zero_iff {L : ℝ} (hL : 0 < L) {r₁ r₂ : ℝ} :
    edgeP1NormSq L r₁ r₂ = 0 ↔ r₁ = 0 ∧ r₂ = 0 := by
  constructor
  · intro h
    simp only [edgeP1NormSq] at h
    have hq : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (by linarith)
    have hr2 : r₂ = 0 := by nlinarith [sq_nonneg (2 * r₁ + r₂)]
    exact ⟨by nlinarith, hr2⟩
  · rintro ⟨rfl, rfl⟩; simp [edgeP1NormSq]

/-- Exact squared $L^2$ integral of an affine function on `[a, b]` (`a ≠ b`). -/
theorem intervalIntegral_edgeAffine_sq {a b : ℝ} (hab : a ≠ b) (r₁ r₂ : ℝ) :
    ∫ x in a..b, (edgeAffine a b r₁ r₂ x) ^ 2 = edgeP1NormSq (b - a) r₁ r₂ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  set s : ℝ := (r₂ - r₁) / (b - a)
  let F : ℝ → ℝ := fun x ↦
    r₁ ^ 2 * (x - a) + r₁ * s * (x - a) ^ 2 + s ^ 2 / 3 * (x - a) ^ 3
  have hrew : ∀ x : ℝ, (edgeAffine a b r₁ r₂ x) ^ 2 =
      r₁ ^ 2 + 2 * r₁ * s * (x - a) + s ^ 2 * (x - a) ^ 2 := fun x ↦ by
    have hlin : edgeAffine a b r₁ r₂ x = r₁ + s * (x - a) := by
      simp only [edgeAffine, s]; field_simp [hba]; ring
    rw [hlin]; ring
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((edgeAffine a b r₁ r₂ x) ^ 2) x := by
    intro x _
    rw [hrew x]
    have h1 : HasDerivAt (fun x ↦ x - a) 1 x := (hasDerivAt_id x).sub_const a
    have hd1 := HasDerivAt.const_mul (r₁ ^ 2) h1
    have hd2 := HasDerivAt.const_mul (r₁ * s) (h1.pow 2)
    have hd3 := HasDerivAt.const_mul (s ^ 2 / 3) (h1.pow 3)
    convert (hd1.add hd2).add hd3 using 1
    ring
  have hint :
      IntervalIntegrable (fun x ↦ (edgeAffine a b r₁ r₂ x) ^ 2) MeasureTheory.volume a b := by
    have hcont : Continuous (fun x ↦ (edgeAffine a b r₁ r₂ x) ^ 2) := by
      unfold edgeAffine; fun_prop
    exact hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, edgeP1NormSq, s]; field_simp [hba]; ring

/-- Exact squared $L^2$ integral of an affine function on `[0, 1]`. -/
theorem intervalIntegral_unit_affine_sq (r₁ r₂ : ℝ) :
    ∫ t in (0 : ℝ)..1, ((1 - t) * r₁ + t * r₂) ^ 2 = (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) / 3 := by
  have h := intervalIntegral_edgeAffine_sq (a := (0 : ℝ)) (b := 1) (by norm_num) r₁ r₂
  simpa [edgeAffine_unit, edgeP1NormSq, div_eq_mul_inv, mul_comm] using h

/-- Scaled exact integral identity:
`3 * ∫_a^b (edgeAffine a b r₁ r₂ x)^2 = (b - a) * (r₁^2 + r₁ r₂ + r₂^2)`. -/
theorem three_mul_intervalIntegral_edgeAffine_sq {a b : ℝ} (hab : a ≠ b) (r₁ r₂ : ℝ) :
    3 * (∫ x in a..b, (edgeAffine a b r₁ r₂ x) ^ 2) =
      (b - a) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
  rw [intervalIntegral_edgeAffine_sq hab, edgeP1NormSq]; ring

/-- Lower discrete norm equivalence `(L / 6) * (r₁^2 + r₂^2) ≤ edgeP1NormSq L r₁ r₂`. -/
theorem edgeP1NormSq_lower {L : ℝ} (hL : 0 ≤ L) (r₁ r₂ : ℝ) :
    (L / 6) * (r₁ ^ 2 + r₂ ^ 2) ≤ edgeP1NormSq L r₁ r₂ := by
  simp only [edgeP1NormSq]; nlinarith [sq_nonneg (r₁ + r₂)]

/-- Upper discrete norm equivalence `edgeP1NormSq L r₁ r₂ ≤ (L / 2) * (r₁^2 + r₂^2)`. -/
theorem edgeP1NormSq_upper {L : ℝ} (hL : 0 ≤ L) (r₁ r₂ : ℝ) :
    edgeP1NormSq L r₁ r₂ ≤ (L / 2) * (r₁ ^ 2 + r₂ ^ 2) := by
  simp only [edgeP1NormSq]; nlinarith [sq_nonneg (r₁ - r₂)]

/-- Two-sided integral $L^2$ norm equivalence for affine functions on `[a, b]` (`a < b`). -/
theorem intervalIntegral_edgeAffine_sq_bounds {a b : ℝ} (hab : a < b) (r₁ r₂ : ℝ) :
    ((b - a) / 6) * (r₁ ^ 2 + r₂ ^ 2) ≤ ∫ x in a..b, (edgeAffine a b r₁ r₂ x) ^ 2 ∧
      ∫ x in a..b, (edgeAffine a b r₁ r₂ x) ^ 2 ≤ ((b - a) / 2) * (r₁ ^ 2 + r₂ ^ 2) := by
  rw [intervalIntegral_edgeAffine_sq hab.ne]
  exact ⟨edgeP1NormSq_lower (by linarith) r₁ r₂, edgeP1NormSq_upper (by linarith) r₁ r₂⟩

/-- Sharpness of `edgeP1NormSq_lower` at antisymmetric endpoint values `(r, -r)`. -/
theorem edgeP1NormSq_lower_eq (L r : ℝ) :
    edgeP1NormSq L r (-r) = (L / 6) * (r ^ 2 + (-r) ^ 2) := by
  simp only [edgeP1NormSq]; ring

/-- Sharpness of `edgeP1NormSq_upper` at equal endpoint values `(r, r)`. -/
theorem edgeP1NormSq_upper_eq (L r : ℝ) :
    edgeP1NormSq L r r = (L / 2) * (r ^ 2 + r ^ 2) := by
  simp only [edgeP1NormSq]; ring

end AffineEdgeL2

/-! ### Partition-of-unity $P_1$ edge jump stability -/

section PartitionOfUnityStability

/-- For nonnegative weights summing to `1`, the sum of their squares is at most `1`. -/
theorem sum_sq_le_one_of_nonneg_sum_one {ι : Type*} {s : Finset ι} {θ : ι → ℝ}
    (hθ_nonneg : ∀ i ∈ s, 0 ≤ θ i) (hθ_sum : ∑ i ∈ s, θ i = 1) :
    ∑ i ∈ s, θ i ^ 2 ≤ 1 := by
  calc
    ∑ i ∈ s, θ i ^ 2 ≤ ∑ i ∈ s, θ i := Finset.sum_le_sum fun i hi ↦ by
      have h1 : θ i ≤ 1 := (Finset.single_le_sum hθ_nonneg hi).trans_eq hθ_sum
      nlinarith [hθ_nonneg i hi]
    _ = 1 := hθ_sum

/-- Partition-of-unity stability of the affine edge $L^2$ norm under endpoint weight splittings:
`∑ i ∈ s, edgeP1NormSq L (θ i * q₁) (θ' i * q₂) ≤ 3 * edgeP1NormSq L q₁ q₂`. -/
theorem sum_edgeP1NormSq_pou_le {ι : Type*} {s : Finset ι} {θ θ' : ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hθ_nonneg : ∀ i ∈ s, 0 ≤ θ i) (hθ_sum : ∑ i ∈ s, θ i = 1)
    (hθ'_nonneg : ∀ i ∈ s, 0 ≤ θ' i) (hθ'_sum : ∑ i ∈ s, θ' i = 1)
    (q₁ q₂ : ℝ) :
    ∑ i ∈ s, edgeP1NormSq L (θ i * q₁) (θ' i * q₂) ≤ 3 * edgeP1NormSq L q₁ q₂ := by
  have h1 := sum_sq_le_one_of_nonneg_sum_one hθ_nonneg hθ_sum
  have h2 := sum_sq_le_one_of_nonneg_sum_one hθ'_nonneg hθ'_sum
  have hupper : ∑ i ∈ s, edgeP1NormSq L (θ i * q₁) (θ' i * q₂) ≤
      ∑ i ∈ s, (L / 2) * ((θ i * q₁) ^ 2 + (θ' i * q₂) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ edgeP1NormSq_upper hL (θ i * q₁) (θ' i * q₂)
  have hsum_eq : ∑ i ∈ s, (L / 2) * ((θ i * q₁) ^ 2 + (θ' i * q₂) ^ 2) =
      (L / 2) * ((∑ i ∈ s, θ i ^ 2) * q₁ ^ 2 + (∑ i ∈ s, θ' i ^ 2) * q₂ ^ 2) := by
    simp only [mul_pow, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hlower := edgeP1NormSq_lower hL q₁ q₂
  have hmid : (∑ i ∈ s, θ i ^ 2) * q₁ ^ 2 + (∑ i ∈ s, θ' i ^ 2) * q₂ ^ 2 ≤ q₁ ^ 2 + q₂ ^ 2 := by
    nlinarith [sq_nonneg q₁, sq_nonneg q₂]
  have hmidL := mul_le_mul_of_nonneg_left hmid (by linarith : 0 ≤ L / 2)
  linarith

/-- Integral form of partition-of-unity $P_1$ edge jump stability on `[a, b]` (`a < b`). -/
theorem sum_intervalIntegral_edgeAffine_pou_le {ι : Type*} {s : Finset ι} {θ θ' : ι → ℝ}
    {a b : ℝ} (hab : a < b)
    (hθ_nonneg : ∀ i ∈ s, 0 ≤ θ i) (hθ_sum : ∑ i ∈ s, θ i = 1)
    (hθ'_nonneg : ∀ i ∈ s, 0 ≤ θ' i) (hθ'_sum : ∑ i ∈ s, θ' i = 1)
    (q₁ q₂ : ℝ) :
    ∑ i ∈ s, (∫ x in a..b, (edgeAffine a b (θ i * q₁) (θ' i * q₂) x) ^ 2) ≤
      3 * (∫ x in a..b, (edgeAffine a b q₁ q₂ x) ^ 2) := by
  simp_rw [intervalIntegral_edgeAffine_sq hab.ne]
  exact sum_edgeP1NormSq_pou_le (by linarith) hθ_nonneg hθ_sum hθ'_nonneg hθ'_sum q₁ q₂

end PartitionOfUnityStability

/-! ### Abstract symmetric interior-penalty (SIPG / DVEM) coercivity and continuity -/

section SIPGCoercivityContinuity

/-- Abstract symmetric interior-penalty bilinear form
`B_γ(u, v) = a_hat(u, v) - flux(u, v) - flux(v, u) + γ * jump(u, v)`. -/
def sipgBilinear {V : Type*} (aHat flux jump : V → V → ℝ) (γ : ℝ) (u v : V) : ℝ :=
  aHat u v - flux u v - flux v u + γ * jump u v

theorem sipgBilinear_def {V : Type*} (aHat flux jump : V → V → ℝ) (γ : ℝ) (u v : V) :
    sipgBilinear aHat flux jump γ u v = aHat u v - flux u v - flux v u + γ * jump u v := rfl

/-- Squared DG energy norm `‖v‖_E^2 = gradSq v + jumpSq v`. -/
def sipgEnergySq {V : Type*} (gradSq jumpSq : V → ℝ) (v : V) : ℝ :=
  gradSq v + jumpSq v

theorem sipgEnergySq_def {V : Type*} (gradSq jumpSq : V → ℝ) (v : V) :
    sipgEnergySq gradSq jumpSq v = gradSq v + jumpSq v := rfl

/-- Nonnegativity of `sipgEnergySq` when `gradSq` and `jumpSq` are nonnegative. -/
theorem sipgEnergySq_nonneg {V : Type*} {gradSq jumpSq : V → ℝ}
    (hgrad : ∀ v, 0 ≤ gradSq v) (hjump : ∀ v, 0 ≤ jumpSq v) (v : V) :
    0 ≤ sipgEnergySq gradSq jumpSq v :=
  add_nonneg (hgrad v) (hjump v)

/-- Symmetry of `sipgBilinear` whenever `aHat` and `jump` are symmetric. -/
theorem sipgBilinear_symm {V : Type*} {aHat flux jump : V → V → ℝ}
    (haHat : ∀ u v, aHat u v = aHat v u) (hjump : ∀ u v, jump u v = jump v u)
    (γ : ℝ) (u v : V) :
    sipgBilinear aHat flux jump γ u v = sipgBilinear aHat flux jump γ v u := by
  simp only [sipgBilinear, haHat u v, hjump u v]; ring

/-- Abstract symmetric interior-penalty coercivity: for `γ ≥ 2 C_tr^2 / c₁ + c₁ / 2`,
`(c₁ / 2) * (gradSq v + jumpSq v) ≤ sipgBilinear aHat flux jump γ v v`. -/
theorem sipgBilinear_coercive {V : Type*} {aHat flux jump : V → V → ℝ}
    {gradSq jumpSq : V → ℝ} {c₁ C_tr γ : ℝ}
    (hc₁ : 0 < c₁)
    (hgrad_nonneg : ∀ v, 0 ≤ gradSq v)
    (hjump_nonneg : ∀ v, 0 ≤ jumpSq v)
    (haHat : ∀ v, c₁ * gradSq v ≤ aHat v v)
    (hjump : ∀ v, jump v v = jumpSq v)
    (hflux : ∀ u v, |flux u v| ≤ C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq v))
    (hγ : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ γ) (v : V) :
    (c₁ / 2) * sipgEnergySq gradSq jumpSq v ≤ sipgBilinear aHat flux jump γ v v := by
  simp only [sipgBilinear, sipgEnergySq, hjump v]
  have hfv : flux v v ≤ C_tr * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v) :=
    (le_abs_self _).trans (hflux v v)
  have hsqG := Real.sq_sqrt (hgrad_nonneg v)
  have hsqJ := Real.sq_sqrt (hjump_nonneg v)
  have hyoung : 2 * C_tr * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v) ≤
      (c₁ / 2) * gradSq v + (2 * C_tr ^ 2 / c₁) * jumpSq v := by
    have hsq := sq_nonneg (c₁ * Real.sqrt (gradSq v) - 2 * C_tr * Real.sqrt (jumpSq v))
    have hexp : (c₁ * Real.sqrt (gradSq v) - 2 * C_tr * Real.sqrt (jumpSq v)) ^ 2 =
        c₁ ^ 2 * gradSq v + 4 * C_tr ^ 2 * jumpSq v -
          4 * c₁ * C_tr * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v) := by
      rw [sub_sq, mul_pow, mul_pow, hsqG, hsqJ]; ring
    have h1 : 2 * c₁ * ((c₁ / 2) * gradSq v + (2 * C_tr ^ 2 / c₁) * jumpSq v) =
        c₁ ^ 2 * gradSq v + 4 * C_tr ^ 2 * jumpSq v := by
      field_simp [hc₁.ne']; ring
    exact le_of_mul_le_mul_left (a := 2 * c₁) (by linarith) (by linarith)
  have ha := haHat v
  have hγJ := mul_le_mul_of_nonneg_right hγ (hjump_nonneg v)
  linarith

/-- Abstract symmetric interior-penalty continuity:
`|sipgBilinear aHat flux jump γ u v| ≤ (c₂ + 2 C_tr + |γ|) * √(energySq u) * √(energySq v)`. -/
theorem sipgBilinear_continuous {V : Type*} {aHat flux jump : V → V → ℝ}
    {gradSq jumpSq : V → ℝ} {c₂ C_tr γ : ℝ}
    (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C_tr)
    (hgrad_nonneg : ∀ v, 0 ≤ gradSq v)
    (hjump_nonneg : ∀ v, 0 ≤ jumpSq v)
    (haHat : ∀ u v, |aHat u v| ≤ c₂ * Real.sqrt (gradSq u) * Real.sqrt (gradSq v))
    (hflux : ∀ u v, |flux u v| ≤ C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq v))
    (hjump : ∀ u v, |jump u v| ≤ Real.sqrt (jumpSq u) * Real.sqrt (jumpSq v))
    (u v : V) :
    |sipgBilinear aHat flux jump γ u v| ≤
      (c₂ + 2 * C_tr + |γ|) * Real.sqrt (sipgEnergySq gradSq jumpSq u) *
        Real.sqrt (sipgEnergySq gradSq jumpSq v) := by
  simp only [sipgBilinear, sipgEnergySq]
  set Eu : ℝ := Real.sqrt (gradSq u + jumpSq u)
  set Ev : ℝ := Real.sqrt (gradSq v + jumpSq v)
  have hGu : Real.sqrt (gradSq u) ≤ Eu :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjump_nonneg u))
  have hJu : Real.sqrt (jumpSq u) ≤ Eu :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgrad_nonneg u))
  have hGv : Real.sqrt (gradSq v) ≤ Ev :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjump_nonneg v))
  have hJv : Real.sqrt (jumpSq v) ≤ Ev :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgrad_nonneg v))
  have h1 : |aHat u v| ≤ c₂ * Eu * Ev := by
    have h := mul_le_mul hGu hGv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [haHat u v]
  have h2 : |flux u v| ≤ C_tr * Eu * Ev := by
    have h := mul_le_mul hGu hJv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hflux u v]
  have h3 : |flux v u| ≤ C_tr * Eu * Ev := by
    have h := mul_le_mul hGv hJu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hflux v u]
  have h4 : |γ * jump u v| ≤ |γ| * Eu * Ev := by
    rw [abs_mul]
    have h := (hjump u v).trans (mul_le_mul hJu hJv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith [abs_nonneg γ]
  linarith [abs_add_le (aHat u v - flux u v - flux v u) (γ * jump u v),
    abs_sub (aHat u v - flux u v) (flux v u), abs_sub (aHat u v) (flux u v)]

/-- Non-vacuity witness on `Fin 2 → ℝ`: concrete forms satisfying all hypotheses of
`sipgBilinear_coercive` and `sipgBilinear_continuous` with `c₁ = c₂ = C_tr = 1` and
`γ = 5 / 2`. -/
theorem sipg_fin2_witness :
    let gradSq : (Fin 2 → ℝ) → ℝ := fun v ↦ (v 0) ^ 2
    let jumpSq : (Fin 2 → ℝ) → ℝ := fun v ↦ (v 1) ^ 2
    let aHat : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 0 * v 0
    let flux : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 0 * v 1
    let jump : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 1 * v 1
    (∀ v, (1 / 2 : ℝ) * sipgEnergySq gradSq jumpSq v ≤
      sipgBilinear aHat flux jump (5 / 2) v v) ∧
    (∀ u v, |sipgBilinear aHat flux jump (5 / 2) u v| ≤
      (11 / 2 : ℝ) * Real.sqrt (sipgEnergySq gradSq jumpSq u) *
        Real.sqrt (sipgEnergySq gradSq jumpSq v)) := by
  intro gradSq jumpSq aHat flux jump
  have hgrad : ∀ v : Fin 2 → ℝ, 0 ≤ gradSq v := fun v ↦ sq_nonneg (v 0)
  have hjump0 : ∀ v : Fin 2 → ℝ, 0 ≤ jumpSq v := fun v ↦ sq_nonneg (v 1)
  have haHat_coerc : ∀ v : Fin 2 → ℝ, 1 * gradSq v ≤ aHat v v := fun v ↦ by
    simp [gradSq, aHat, sq]
  have hjump_diag : ∀ v : Fin 2 → ℝ, jump v v = jumpSq v := fun v ↦ by simp [jump, jumpSq, sq]
  have haHat_cont : ∀ u v : Fin 2 → ℝ,
      |aHat u v| ≤ 1 * Real.sqrt (gradSq u) * Real.sqrt (gradSq v) := fun u v ↦ by
    simp [aHat, gradSq, Real.sqrt_sq_eq_abs, abs_mul]
  have hflux_cont : ∀ u v : Fin 2 → ℝ,
      |flux u v| ≤ 1 * Real.sqrt (gradSq u) * Real.sqrt (jumpSq v) := fun u v ↦ by
    simp [flux, gradSq, jumpSq, Real.sqrt_sq_eq_abs, abs_mul]
  have hjump_cont : ∀ u v : Fin 2 → ℝ,
      |jump u v| ≤ Real.sqrt (jumpSq u) * Real.sqrt (jumpSq v) := fun u v ↦ by
    simp [jump, jumpSq, Real.sqrt_sq_eq_abs, abs_mul]
  refine ⟨fun v ↦ sipgBilinear_coercive (c₁ := 1) (C_tr := 1) (γ := 5 / 2)
      (by norm_num) hgrad hjump0 haHat_coerc hjump_diag hflux_cont (by norm_num) v,
    fun u v ↦ ?_⟩
  have hc := sipgBilinear_continuous (c₂ := 1) (C_tr := 1) (γ := 5 / 2)
    (by norm_num) (by norm_num) hgrad hjump0 haHat_cont hflux_cont hjump_cont u v
  have hconst : (1 : ℝ) + 2 * 1 + |(5 / 2 : ℝ)| = 11 / 2 := by norm_num
  rwa [hconst] at hc

/-- Sharpness witness on `Fin 2 → ℝ`: coercivity fails whenever `γ < 1`, even though all trace and
local stability hypotheses hold with `c₁ = c₂ = C_tr = 1`. -/
theorem sipg_fin2_penalty_necessary {γ : ℝ} (hγ : γ < 1) :
    let gradSq : (Fin 2 → ℝ) → ℝ := fun v ↦ (v 0) ^ 2
    let jumpSq : (Fin 2 → ℝ) → ℝ := fun v ↦ (v 1) ^ 2
    let aHat : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 0 * v 0
    let flux : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 0 * v 1
    let jump : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 1 * v 1
    ∃ v : Fin 2 → ℝ, 0 < sipgEnergySq gradSq jumpSq v ∧
      sipgBilinear aHat flux jump γ v v < 0 := by
  intro gradSq jumpSq aHat flux jump
  refine ⟨![1, 1], by simp [sipgEnergySq, gradSq, jumpSq], ?_⟩
  simp only [sipgBilinear, aHat, flux, jump, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linarith

end SIPGCoercivityContinuity

end NumericalAnalysis.DiscontinuousGalerkin
