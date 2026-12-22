module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Bochner and Interval Integrals in the Loewner Order, Congruence Integrals, and Sorted Eigenvalues

For square and rectangular matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or
$\mathbb{C}$) equipped with the Euclidean operator norm (`Matrix.Norms.L2Operator`), this module
establishes Bochner, set, and interval-integral preservation of Hermitian symmetry, positive
semidefiniteness, Loewner order, matrix congruence integrals, and sorted eigenvalue monotonicity:

1. Entrywise Bochner and interval integrability characterizations, entrywise evaluation of Bochner
   and interval integrals, unconditional commutation with `conjTranspose` and `transpose`, and
   preservation of `IsHermitian`.
2. Positive semidefiniteness of Bochner, set, and oriented interval integrals of positive
   semidefinite matrix families (bridging to `TauCeti.posSemidef_integral`), and Loewner order
   monotonicity of Bochner and interval integrals.
3. Positive semidefiniteness, Loewner congruence monotonicity, and scalar `[d₁ • 1, d₂ • 1]`
   sandwiches for time-integrated congruence families `∫ t in a..b, F t * M t * (F t)ᴴ` and their
   real transpose counterparts `∫ t in a..b, F t * M t * (F t)ᵀ`.
4. Loewner monotonicity of decreasingly sorted Hermitian eigenvalues `IsHermitian.eigenvalues₀`
   (via `TauCeti`'s `IsHermitian.le_eigenvalues₀_add`) and of interval-integrated Hermitian matrix
   families, with a `2 × 2` time-varying congruence witness on `[0, 1]` and a `1..0` sharpness
   counterexample.

## Main declarations

- `Matrix.integrable_iff_forall_integrable_apply`,
  `Matrix.intervalIntegrable_iff_forall_intervalIntegrable_apply`, `Matrix.integral_apply`,
  `Matrix.intervalIntegral_apply_of_intervalIntegrable`, `Matrix.conjTranspose_integral`,
  `Matrix.conjTranspose_intervalIntegral`, `Matrix.transpose_integral`,
  `Matrix.transpose_intervalIntegral`, `Matrix.isHermitian_integral`,
  `Matrix.isHermitian_intervalIntegral`, `Matrix.isHermitian_intervalIntegral_of_Icc`.
- `Matrix.PosSemidef.integral`, `Matrix.PosSemidef.setIntegral`,
  `Matrix.PosSemidef.intervalIntegral_of_Ioc`, `Matrix.PosSemidef.intervalIntegral`,
  `Matrix.integral_mono_loewner`, `Matrix.intervalIntegral_le_of_le`.
- `Matrix.posSemidef_intervalIntegral_mul_mul_conjTranspose`,
  `Matrix.posSemidef_intervalIntegral_mul_mul_transpose`,
  `Matrix.intervalIntegral_mul_mul_conjTranspose_mono_loewner`,
  `Matrix.intervalIntegral_mul_mul_transpose_mono_loewner`,
  `Matrix.smul_intervalIntegral_mul_conjTranspose_le_and_le_smul`,
  `Matrix.smul_intervalIntegral_mul_transpose_le_and_le_smul`.
- `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀`,
  `Matrix.eigenvalues₀_intervalIntegral_le_of_le`,
  `Matrix.congruence_intervalIntegral_fin_two`,
  `Matrix.not_posSemidef_intervalIntegral_rev_fin_two`.

## References

* Shingyu Leung, *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
  Exponent Computation in Stochastic Flows*, arXiv:2606.19681 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped MatrixOrder ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### Entrywise Integrals, Adjoint Commutation, and Hermitian Preservation -/

section EntrywiseAndAdjoint

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [Fintype ι] [DecidableEq ι]

private def entryCLM (i j : ι) : Matrix ι ι 𝕜 →L[ℝ] 𝕜 :=
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrix_elem i j }

private def singleEntryCLM (i j : ι) : 𝕜 →L[ℝ] Matrix ι ι 𝕜 where
  toFun c := Matrix.single i j c
  map_add' _ _ := by ext i' j'; by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  map_smul' _ _ := by ext i' j'; by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  cont := continuous_matrix fun i' j' ↦ by
    by_cases hi : i = i' <;> by_cases hj : j = j' <;>
      simp only [Matrix.single_apply, hi, hj, and_self, and_false, false_and, ↓reduceIte]
    exacts [continuous_id, continuous_const, continuous_const, continuous_const]

private def conjTransposeCLE : Matrix ι ι 𝕜 ≃L[ℝ] Matrix ι ι 𝕜 where
  toFun A := Aᴴ
  map_add' := conjTranspose_add
  map_smul' c A := by rw [conjTranspose_smul, star_trivial, RingHom.id_apply]
  invFun A := Aᴴ
  left_inv := conjTranspose_conjTranspose
  right_inv := conjTranspose_conjTranspose
  continuous_toFun :=
    continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i)
  continuous_invFun :=
    continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i)

private def transposeCLE : Matrix ι ι 𝕜 ≃L[ℝ] Matrix ι ι 𝕜 where
  toFun A := Aᵀ
  map_add' := transpose_add
  map_smul' c A := by rw [transpose_smul, RingHom.id_apply]
  invFun A := Aᵀ
  left_inv := transpose_transpose
  right_inv := transpose_transpose
  continuous_toFun := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i
  continuous_invFun := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i

/-- A square matrix-valued map is Bochner integrable if and only if each of its scalar entry
functions is Bochner integrable. -/
theorem integrable_iff_forall_integrable_apply {M : α → Matrix ι ι 𝕜} :
    Integrable M μ ↔ ∀ i j, Integrable (fun x ↦ M x i j) μ := by
  refine ⟨fun hM i j ↦ (entryCLM i j).integrable_comp hM, fun h ↦ ?_⟩
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (singleEntryCLM i j).integrable_comp (h i j)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  ext i' j'; simp [singleEntryCLM, Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- A square matrix-valued map on `ℝ` is `IntervalIntegrable` on `a..b` with respect to Lebesgue
measure if and only if each of its scalar entry functions is `IntervalIntegrable` on `a..b`. -/
theorem intervalIntegrable_iff_forall_intervalIntegrable_apply {M : ℝ → Matrix ι ι 𝕜} {a b : ℝ} :
    IntervalIntegrable M volume a b ↔
      ∀ i j, IntervalIntegrable (fun t ↦ M t i j) volume a b := by
  simp only [IntervalIntegrable, IntegrableOn, integrable_iff_forall_integrable_apply]
  exact ⟨fun h i j ↦ ⟨h.1 i j, h.2 i j⟩, fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩⟩

/-- Entrywise evaluation of the Bochner integral of an integrable matrix-valued map. -/
theorem integral_apply {M : α → Matrix ι ι 𝕜} (hM : Integrable M μ) (i j : ι) :
    (∫ x, M x ∂μ) i j = ∫ x, M x i j ∂μ :=
  ((entryCLM i j).integral_comp_comm hM).symm

/-- Entrywise evaluation of the interval integral of an interval-integrable matrix-valued map. -/
theorem intervalIntegral_apply_of_intervalIntegrable {M : ℝ → Matrix ι ι 𝕜} {a b : ℝ}
    (hM : IntervalIntegrable M volume a b) (i j : ι) :
    (∫ t in a..b, M t) i j = ∫ t in a..b, M t i j :=
  ((entryCLM i j).intervalIntegral_comp_comm hM).symm

/-- Conjugate transposition commutes unconditionally with the Bochner integral. -/
theorem conjTranspose_integral (M : α → Matrix ι ι 𝕜) :
    (∫ x, M x ∂μ)ᴴ = ∫ x, (M x)ᴴ ∂μ :=
  (conjTransposeCLE.integral_comp_comm M).symm

/-- Conjugate transposition commutes unconditionally with the interval integral. -/
theorem conjTranspose_intervalIntegral (M : ℝ → Matrix ι ι 𝕜) (a b : ℝ) :
    (∫ t in a..b, M t)ᴴ = ∫ t in a..b, (M t)ᴴ := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      conjTranspose_integral]
  · rw [intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm b a (f := fun t ↦ (M t)ᴴ), conjTranspose_neg,
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      conjTranspose_integral]

/-- Transposition commutes unconditionally with the Bochner integral. -/
theorem transpose_integral (M : α → Matrix ι ι 𝕜) :
    (∫ x, M x ∂μ)ᵀ = ∫ x, (M x)ᵀ ∂μ :=
  (transposeCLE.integral_comp_comm M).symm

/-- Transposition commutes unconditionally with the interval integral. -/
theorem transpose_intervalIntegral (M : ℝ → Matrix ι ι 𝕜) (a b : ℝ) :
    (∫ t in a..b, M t)ᵀ = ∫ t in a..b, (M t)ᵀ := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      transpose_integral]
  · rw [intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm b a (f := fun t ↦ (M t)ᵀ), transpose_neg,
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      transpose_integral]

/-- The Bochner integral of an almost-everywhere Hermitian matrix family is Hermitian. -/
theorem isHermitian_integral {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).IsHermitian) :
    (∫ x, M x ∂μ).IsHermitian := by
  rw [IsHermitian, conjTranspose_integral]; exact integral_congr_ae hM

/-- The interval integral on `a..b` of a matrix family that is Hermitian on `Set.uIoc a b` is
Hermitian. -/
theorem isHermitian_intervalIntegral {M : ℝ → Matrix ι ι 𝕜} {a b : ℝ}
    (hM : ∀ t ∈ uIoc a b, (M t).IsHermitian) :
    (∫ t in a..b, M t).IsHermitian := by
  rw [IsHermitian, conjTranspose_intervalIntegral]
  exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hM)

/-- For `a ≤ b`, the interval integral on `a..b` of a matrix family that is Hermitian on
`Set.Icc a b` is Hermitian. -/
theorem isHermitian_intervalIntegral_of_Icc {M : ℝ → Matrix ι ι 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, (M t).IsHermitian) :
    (∫ t in a..b, M t).IsHermitian :=
  isHermitian_intervalIntegral fun t ht ↦ hM t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))

/-! ### Positive Semidefiniteness and Loewner Monotonicity of Integrals -/

/-- The Bochner integral of an almost-everywhere positive semidefinite matrix family is positive
semidefinite (even without assuming integrability, since non-integrable Bochner integrals vanish).
-/
theorem PosSemidef.integral {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef) :
    (∫ x, M x ∂μ).PosSemidef := by
  by_cases hint : Integrable M μ
  · rw [show ∫ x, M x ∂μ = Matrix.of fun i j ↦ ∫ x, M x i j ∂μ by
      ext i j; exact integral_apply hint i j]
    exact TauCeti.posSemidef_integral hM (integrable_iff_forall_integrable_apply.mp hint)
  · rw [integral_undef hint]; exact PosSemidef.zero

/-- The Bochner set integral over a measurable set `s` of a matrix family that is positive
semidefinite on `s` is positive semidefinite. -/
theorem PosSemidef.setIntegral {M : α → Matrix ι ι 𝕜} {s : Set α} (hs : MeasurableSet s)
    (hM : ∀ x ∈ s, (M x).PosSemidef) :
    (∫ x in s, M x ∂μ).PosSemidef :=
  PosSemidef.integral ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall hM))

/-- For `a ≤ b`, the interval integral on `a..b` of a matrix family that is positive semidefinite
on `Set.Ioc a b` is positive semidefinite. -/
theorem PosSemidef.intervalIntegral_of_Ioc {M : ℝ → Matrix ι ι 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Ioc a b, (M t).PosSemidef) :
    (∫ t in a..b, M t).PosSemidef := by
  rw [intervalIntegral.integral_of_le hab]; exact PosSemidef.setIntegral measurableSet_Ioc hM

/-- For `a ≤ b`, the interval integral on `a..b` of a matrix family that is positive semidefinite
on `Set.Icc a b` is positive semidefinite. -/
theorem PosSemidef.intervalIntegral {M : ℝ → Matrix ι ι 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, (M t).PosSemidef) :
    (∫ t in a..b, M t).PosSemidef :=
  PosSemidef.intervalIntegral_of_Ioc hab fun t ht ↦ hM t (Ioc_subset_Icc_self ht)

/-- Loewner order monotonicity of the Bochner integral: if `A` and `B` are Bochner integrable and
`A x ≤ B x` almost everywhere, then `(∫ x, A x ∂μ) ≤ ∫ x, B x ∂μ`. -/
theorem integral_mono_loewner {A B : α → Matrix ι ι 𝕜} (hA : Integrable A μ)
    (hB : Integrable B μ) (hAB : ∀ᵐ x ∂μ, A x ≤ B x) :
    (∫ x, A x ∂μ) ≤ ∫ x, B x ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hB hA]
  exact PosSemidef.integral (hAB.mono fun _ h ↦ Matrix.le_iff.mp h)

/-- Loewner order monotonicity of the interval integral on `a..b` (`a ≤ b`) from pointwise bounds
on `Set.Icc a b`. -/
theorem intervalIntegral_le_of_le {A B : ℝ → Matrix ι ι 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hA : IntervalIntegrable A volume a b) (hB : IntervalIntegrable B volume a b)
    (hAB : ∀ t ∈ Icc a b, A t ≤ B t) :
    (∫ t in a..b, A t) ≤ ∫ t in a..b, B t := by
  rw [Matrix.le_iff, ← intervalIntegral.integral_sub hB hA]
  exact PosSemidef.intervalIntegral hab fun t ht ↦ Matrix.le_iff.mp (hAB t ht)

end EntrywiseAndAdjoint

/-! ### Congruence Integrals and Scalar Loewner Sandwiches -/

private lemma fun_mul_smul_one_mul_conjTranspose {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype κ]
    [DecidableEq κ] (F : ℝ → Matrix ι κ 𝕜) (c : ℝ) :
    (fun t ↦ F t * (c • (1 : Matrix κ κ 𝕜)) * (F t)ᴴ) = fun t ↦ c • (F t * (F t)ᴴ) := by
  ext t i j; simp [Matrix.mul_smul, Matrix.smul_mul]

section CongruenceIntegrals

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- If `a ≤ b` and `M t` is positive semidefinite for every `t ∈ Set.Icc a b`, then the integrated
congruence matrix `∫ t in a..b, F t * M t * (F t)ᴴ` is positive semidefinite. -/
theorem posSemidef_intervalIntegral_mul_mul_conjTranspose {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → Matrix ι κ 𝕜) {M : ℝ → Matrix κ κ 𝕜} (hM : ∀ t ∈ Icc a b, (M t).PosSemidef) :
    (∫ t in a..b, F t * M t * (F t)ᴴ).PosSemidef :=
  PosSemidef.intervalIntegral hab fun t ht ↦ (hM t ht).mul_mul_conjTranspose_same (F t)

/-- Real specialization: if `a ≤ b` and `M t` is positive semidefinite on `Set.Icc a b`, then
`∫ t in a..b, F t * M t * (F t)ᵀ` is positive semidefinite. -/
theorem posSemidef_intervalIntegral_mul_mul_transpose {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → Matrix ι κ ℝ) {M : ℝ → Matrix κ κ ℝ} (hM : ∀ t ∈ Icc a b, (M t).PosSemidef) :
    (∫ t in a..b, F t * M t * (F t)ᵀ).PosSemidef := by
  simp_rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_intervalIntegral_mul_mul_conjTranspose hab F hM

/-- Loewner congruence monotonicity for interval integrals: if `a ≤ b`, both
`t ↦ F t * M₁ t * (F t)ᴴ` and `t ↦ F t * M₂ t * (F t)ᴴ` are interval integrable on `a..b`, and
`M₁ t ≤ M₂ t` on `Set.Icc a b`, then
`(∫ t in a..b, F t * M₁ t * (F t)ᴴ) ≤ ∫ t in a..b, F t * M₂ t * (F t)ᴴ`. -/
theorem intervalIntegral_mul_mul_conjTranspose_mono_loewner {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → Matrix ι κ 𝕜) {M₁ M₂ : ℝ → Matrix κ κ 𝕜}
    (h₁ : IntervalIntegrable (fun t ↦ F t * M₁ t * (F t)ᴴ) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ F t * M₂ t * (F t)ᴴ) volume a b)
    (hM : ∀ t ∈ Icc a b, M₁ t ≤ M₂ t) :
    (∫ t in a..b, F t * M₁ t * (F t)ᴴ) ≤ ∫ t in a..b, F t * M₂ t * (F t)ᴴ := by
  refine intervalIntegral_le_of_le hab h₁ h₂ fun t ht ↦ Matrix.le_iff.mpr ?_
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp (hM t ht)).mul_mul_conjTranspose_same (F t)

/-- Real specialization of Loewner congruence monotonicity for interval integrals: if `a ≤ b`, both
`t ↦ F t * M₁ t * (F t)ᵀ` and `t ↦ F t * M₂ t * (F t)ᵀ` are interval integrable on `a..b`, and
`M₁ t ≤ M₂ t` on `Set.Icc a b`, then
`(∫ t in a..b, F t * M₁ t * (F t)ᵀ) ≤ ∫ t in a..b, F t * M₂ t * (F t)ᵀ`. -/
theorem intervalIntegral_mul_mul_transpose_mono_loewner {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → Matrix ι κ ℝ) {M₁ M₂ : ℝ → Matrix κ κ ℝ}
    (h₁ : IntervalIntegrable (fun t ↦ F t * M₁ t * (F t)ᵀ) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ F t * M₂ t * (F t)ᵀ) volume a b)
    (hM : ∀ t ∈ Icc a b, M₁ t ≤ M₂ t) :
    (∫ t in a..b, F t * M₁ t * (F t)ᵀ) ≤ ∫ t in a..b, F t * M₂ t * (F t)ᵀ := by
  simp_rw [← conjTranspose_eq_transpose_of_trivial] at h₁ h₂ ⊢
  exact intervalIntegral_mul_mul_conjTranspose_mono_loewner hab F h₁ h₂ hM

section ScalarSandwich

variable [DecidableEq κ]

/-- Scalar Loewner sandwich for Hermitian congruence integrals: if `a ≤ b` and
`d₁ • 1 ≤ M t ≤ d₂ • 1` on `Set.Icc a b`, then `∫ t in a..b, F t * M t * (F t)ᴴ` is sandwiched
between `d₁ • ∫ t in a..b, F t * (F t)ᴴ` and `d₂ • ∫ t in a..b, F t * (F t)ᴴ`. -/
theorem smul_intervalIntegral_mul_conjTranspose_le_and_le_smul {a b d₁ d₂ : ℝ} (hab : a ≤ b)
    {F : ℝ → Matrix ι κ 𝕜} {M : ℝ → Matrix κ κ 𝕜}
    (hF : IntervalIntegrable (fun t ↦ F t * (F t)ᴴ) volume a b)
    (hFM : IntervalIntegrable (fun t ↦ F t * M t * (F t)ᴴ) volume a b)
    (hM : ∀ t ∈ Icc a b, d₁ • (1 : Matrix κ κ 𝕜) ≤ M t ∧ M t ≤ d₂ • (1 : Matrix κ κ 𝕜)) :
    d₁ • (∫ t in a..b, F t * (F t)ᴴ) ≤ ∫ t in a..b, F t * M t * (F t)ᴴ ∧
      (∫ t in a..b, F t * M t * (F t)ᴴ) ≤ d₂ • ∫ t in a..b, F t * (F t)ᴴ := by
  have hid := fun_mul_smul_one_mul_conjTranspose F
  refine ⟨?_, ?_⟩ <;> rw [← intervalIntegral.integral_smul]
  · simpa only [hid d₁] using intervalIntegral_mul_mul_conjTranspose_mono_loewner hab F
      (M₁ := fun _ ↦ d₁ • 1) (M₂ := M) (by rw [hid d₁]; exact hF.smul d₁) hFM fun t ht ↦ (hM t ht).1
  · simpa only [hid d₂] using intervalIntegral_mul_mul_conjTranspose_mono_loewner hab F
      (M₁ := M) (M₂ := fun _ ↦ d₂ • 1) hFM (by rw [hid d₂]; exact hF.smul d₂) fun t ht ↦ (hM t ht).2

/-- Two-sided scalar Loewner sandwich for real congruence integrals: if `a ≤ b` and
`d₁ • 1 ≤ M t ≤ d₂ • 1` on `Set.Icc a b`, then `∫ t in a..b, F t * M t * (F t)ᵀ` lies between
`d₁ • ∫ t in a..b, F t * (F t)ᵀ` and `d₂ • ∫ t in a..b, F t * (F t)ᵀ` in the Loewner order. -/
theorem smul_intervalIntegral_mul_transpose_le_and_le_smul {a b d₁ d₂ : ℝ} (hab : a ≤ b)
    {F : ℝ → Matrix ι κ ℝ} {M : ℝ → Matrix κ κ ℝ}
    (hF : IntervalIntegrable (fun t ↦ F t * (F t)ᵀ) volume a b)
    (hFM : IntervalIntegrable (fun t ↦ F t * M t * (F t)ᵀ) volume a b)
    (hM : ∀ t ∈ Icc a b, d₁ • (1 : Matrix κ κ ℝ) ≤ M t ∧ M t ≤ d₂ • (1 : Matrix κ κ ℝ)) :
    d₁ • (∫ t in a..b, F t * (F t)ᵀ) ≤ ∫ t in a..b, F t * M t * (F t)ᵀ ∧
      (∫ t in a..b, F t * M t * (F t)ᵀ) ≤ d₂ • ∫ t in a..b, F t * (F t)ᵀ := by
  simp_rw [← conjTranspose_eq_transpose_of_trivial] at hF hFM ⊢
  exact smul_intervalIntegral_mul_conjTranspose_le_and_le_smul hab hF hFM hM

end ScalarSandwich

end CongruenceIntegrals

/-! ### Sorted Eigenvalue Monotonicity Under the Loewner Order -/

section SortedEigenvalues

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Monotonicity of decreasingly sorted Hermitian eigenvalues under the Loewner order: if `A` and
`B` are Hermitian matrices satisfying `A ≤ B`, then `hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` for
every index `k : Fin (Fintype.card ι)`. -/
theorem IsHermitian.eigenvalues₀_le_eigenvalues₀ {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A ≤ B) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  let lastIdx : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
  have hk : (k : ℕ) + Fintype.card ι ≤ (k : ℕ) + (lastIdx : ℕ) + 1 := by
    dsimp only [lastIdx]; have := Nat.zero_lt_of_lt k.isLt; omega
  have hweyl := hA.le_eigenvalues₀_add hBA.isHermitian hk
  have hnn : 0 ≤ hBA.isHermitian.eigenvalues₀ lastIdx := hBA.eigenvalues₀_nonneg lastIdx
  have heq : (hA.add hBA.isHermitian).eigenvalues₀ k = hB.eigenvalues₀ k := by
    congr 1; exact add_sub_cancel A B
  linarith

/-- Sorted eigenvalue monotonicity for interval integrals of Hermitian matrix paths: if `a ≤ b`,
`A` and `B` are interval integrable and Hermitian on `Set.Icc a b`, and `A t ≤ B t` on
`Set.Icc a b`, then every sorted eigenvalue of `∫ t in a..b, A t` is at most the corresponding
sorted eigenvalue of `∫ t in a..b, B t`. -/
theorem eigenvalues₀_intervalIntegral_le_of_le {A B : ℝ → Matrix ι ι 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hAi : IntervalIntegrable A volume a b) (hBi : IntervalIntegrable B volume a b)
    (hA : ∀ t ∈ Icc a b, (A t).IsHermitian) (hB : ∀ t ∈ Icc a b, (B t).IsHermitian)
    (hAB : ∀ t ∈ Icc a b, A t ≤ B t) (k : Fin (Fintype.card ι)) :
    (isHermitian_intervalIntegral_of_Icc hab hA).eigenvalues₀ k ≤
      (isHermitian_intervalIntegral_of_Icc hab hB).eigenvalues₀ k :=
  (isHermitian_intervalIntegral_of_Icc hab hA).eigenvalues₀_le_eigenvalues₀
    (isHermitian_intervalIntegral_of_Icc hab hB)
    (intervalIntegral_le_of_le hab hAi hBi hAB) k

end SortedEigenvalues

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma eigenvalues₀_zero_diagonal_fin_two {a b : ℝ} (hba : b ≤ a) :
    (isHermitian_diagonal ![a, b]).eigenvalues₀ 0 = a := by
  simpa using congrFun
    (Matrix.IsHermitian.eigenvalues₀_diagonal_two (𝕜 := ℝ) hba (isHermitian_diagonal ![a, b])) 0

/-- Explicit `2 × 2` time-varying congruence integral witness on `[0, 1]`: for `F(t) = diag(1, t)`
and `M(t) = diag(1 + t, 2)` on `[0, 1]`, one has `1 • 1 ≤ M(t) ≤ 2 • 1`, exact congruence integrals
`∫ t in 0..1, F(t) F(t)ᵀ = diag(1, 1/3)` and `∫ t in 0..1, F(t) M(t) F(t)ᵀ = diag(3/2, 2/3)`,
the Loewner sandwich `diag(1, 1/3) ≤ diag(3/2, 2/3) ≤ 2 • diag(1, 1/3)`, and largest eigenvalue
`3 / 2 ∈ [1, 2]`. -/
theorem congruence_intervalIntegral_fin_two :
    let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ diagonal ![1, t]
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ diagonal ![1 + t, 2]
    let G : Matrix (Fin 2) (Fin 2) ℝ := ∫ t in (0 : ℝ)..1, F t * (F t)ᵀ
    let C : Matrix (Fin 2) (Fin 2) ℝ := ∫ t in (0 : ℝ)..1, F t * M t * (F t)ᵀ
    (∀ t ∈ Icc (0 : ℝ) 1,
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M t ∧
        M t ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      G = diagonal ![1, 1 / 3] ∧ C = diagonal ![3 / 2, 2 / 3] ∧
      C.PosSemidef ∧ G ≤ C ∧ C ≤ (2 : ℝ) • G ∧
      ∀ hC : C.IsHermitian, hC.eigenvalues₀ 0 = 3 / 2 := by
  intro F M G C
  have hM_bounds : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M t ∧
        M t ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t ht ↦
    ⟨Matrix.le_iff.mpr (by
      rw [show M t - (1 : ℝ) • 1 = diagonal ![t, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M]; ring]
      exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [ht.1]),
     Matrix.le_iff.mpr (by
      rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M t = diagonal ![1 - t, 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M]; ring]
      exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [ht.2])⟩
  have hFF : ∀ t : ℝ, F t * (F t)ᵀ = diagonal ![1, t ^ 2] := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, sq]
  have hFMF : ∀ t : ℝ, F t * M t * (F t)ᵀ = diagonal ![1 + t, 2 * t ^ 2] := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, M]; ring
  have hF_int : IntervalIntegrable (fun t ↦ F t * (F t)ᵀ) volume 0 1 :=
    (continuous_matrix fun i j ↦ by
      simp_rw [hFF]; fin_cases i <;> fin_cases j <;> dsimp [diagonal] <;> fun_prop
    ).intervalIntegrable 0 1
  have hFM_int : IntervalIntegrable (fun t ↦ F t * M t * (F t)ᵀ) volume 0 1 :=
    (continuous_matrix fun i j ↦ by
      simp_rw [hFMF]; fin_cases i <;> fin_cases j <;> dsimp [diagonal] <;> fun_prop
    ).intervalIntegrable 0 1
  have hG_eq : G = diagonal ![1, 1 / 3] := by
    ext i j; dsimp only [G]
    rw [intervalIntegral_apply_of_intervalIntegrable hF_int i j]; simp_rw [hFF]
    fin_cases i <;> fin_cases j <;> simp [integral_pow]; norm_num
  have hC_eq : C = diagonal ![3 / 2, 2 / 3] := by
    ext i j; dsimp only [C]
    rw [intervalIntegral_apply_of_intervalIntegrable hFM_int i j]; simp_rw [hFMF]
    fin_cases i <;> fin_cases j
    · change ∫ t in (0 : ℝ)..1, (1 + t) = 3 / 2
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (continuous_id'.intervalIntegrable 0 1)]
      simp [integral_id]; norm_num
    · simp
    · simp
    · change ∫ t in (0 : ℝ)..1, 2 * t ^ 2 = 2 / 3
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hC_psd : C.PosSemidef := posSemidef_intervalIntegral_mul_mul_transpose zero_le_one F
    fun t ht ↦ nonneg_iff_posSemidef.mp ((show (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (1 : ℝ) • 1 by
      rw [one_smul, nonneg_iff_posSemidef]; exact PosDef.one.posSemidef).trans (hM_bounds t ht).1)
  have hsand := smul_intervalIntegral_mul_transpose_le_and_le_smul zero_le_one hF_int hFM_int
    hM_bounds
  rw [one_smul] at hsand
  refine ⟨hM_bounds, hG_eq, hC_eq, hC_psd, hsand.1, hsand.2, fun hC ↦ ?_⟩
  rw [show hC.eigenvalues₀ 0 = (isHermitian_diagonal ![(3 / 2 : ℝ), 2 / 3]).eigenvalues₀ 0 by
    congr 1]
  exact eigenvalues₀_zero_diagonal_fin_two (by norm_num)

/-- Sharpness of `a ≤ b` in `PosSemidef.intervalIntegral`: over the reversed interval `1..0`,
the constant positive definite integrand `1 : Matrix (Fin 2) (Fin 2) ℝ` integrates to `-1`, which
is not positive semidefinite. -/
theorem not_posSemidef_intervalIntegral_rev_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (∫ _ in (1 : ℝ)..0, (1 : Matrix (Fin 2) (Fin 2) ℝ)) = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ (∫ _ in (1 : ℝ)..0, (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  have hint : (∫ _ in (1 : ℝ)..0, (1 : Matrix (Fin 2) (Fin 2) ℝ)) = -1 := by
    rw [intervalIntegral.integral_const, zero_sub, neg_one_smul]
  refine ⟨PosDef.one.posSemidef, hint, ?_⟩
  rw [hint]; intro hpsd
  have h0 := hpsd.diag_nonneg (i := (0 : Fin 2)); norm_num at h0

end Witnesses

end Matrix
