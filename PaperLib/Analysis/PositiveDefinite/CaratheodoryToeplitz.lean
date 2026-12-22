module

public import PaperLib.Analysis.Bochner.CaratheodoryToeplitz

import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Hermitian Toeplitz Matrices, Circle Moment Uniqueness, and the Carathéodory–Toeplitz Theorem

On the discrete group `ℤ` with Pontryagin dual `Circle`, difference-positive-definiteness of a
sequence `φ : ℤ → ℂ` connects finite Hermitian Toeplitz matrices, trigonometric moment measures on
`Circle`, and holomorphic Carathéodory functions with nonnegative real part on the open unit disc
`Metric.ball (0 : ℂ) 1`. Building on circle-moment uniqueness
(`MeasureTheory.Measure.ext_of_forall_integral_circle_zpow_eq`), the sharp `∃!` Herglotz theorem
(`TauCeti.herglotz_existsUnique`), and the Schwarz–Herglotz series
(`MeasureTheory.Measure.hasSum_herglotzTransform`,
`MeasureTheory.Measure.eq_zero_and_eq_of_herglotzTransform_eq`) from
`PaperLib.Analysis.Bochner.CaratheodoryToeplitz`, this module develops Hermitian Toeplitz
characterizations, the five-way Carathéodory–Toeplitz theorem for `TauCeti.caratheodorySeq`,
Carathéodory's derivative inequality, and geometric and finite-truncation sharpness witnesses.

## Main declarations

- `TauCeti.toeplitzMatrix`, `TauCeti.caratheodorySeq`, `TauCeti.caratheodorySeries`: finite
  Toeplitz matrices `T_N(φ)`, Hermitian sequence extensions `ĉ : ℤ → ℂ`, and Carathéodory power
  series `F_c(w)`.
- `TauCeti.forall_isHermitian_toeplitzMatrix_iff`,
  `TauCeti.isPositiveDefiniteSub_int_iff_forall_posSemidef_toeplitzMatrix`: Hermitian and
  finite-section positive-semidefinite characterizations of Toeplitz matrices on `ℤ`.
- `TauCeti.forall_integral_circle_zpow_neg_nat_eq_iff`,
  `MeasureTheory.Measure.ext_of_forall_integral_circle_zpow_neg_nat_eq` (building on
  `MeasureTheory.Measure.ext_of_forall_integral_circle_zpow_eq` and `TauCeti.herglotz_existsUnique`
  from `PaperLib.Analysis.Bochner.CaratheodoryToeplitz`): nonpositive-moment uniqueness of finite
  positive Borel circle moment measures.
- `MeasureTheory.Measure.summable_norm_herglotz_taylor`,
  `MeasureTheory.Measure.hasSum_herglotzTransform_sub`,
  `MeasureTheory.Measure.herglotzTransform_eq_add_tsum`,
  `TauCeti.herglotzTransform_add_im_unique`: convergent Taylor series expansion and uniqueness of
  the Herglotz transform on the open unit disc.
- `TauCeti.caratheodorySeq_toeplitz_tfae`,
  `TauCeti.forall_posSemidef_toeplitzMatrix_caratheodorySeq_iff_holomorphic_re_nonneg`,
  `TauCeti.norm_iteratedDeriv_zero_le_of_re_nonneg`,
  `TauCeti.norm_deriv_zero_le_two_mul_re_zero`: the five-way Carathéodory–Toeplitz theorem and
  Carathéodory's derivative inequality `‖F^{(k)}(0)‖ ≤ 2 k! Re F(0)`.
- `TauCeti.caratheodorySeries_geom_eq`, `TauCeti.isPositiveDefiniteSub_caratheodorySeq_geom`,
  `TauCeti.posSemidef_toeplitzMatrix_caratheodorySeq_geom`, `TauCeti.caratheodoryTruncWitness`,
  `TauCeti.posSemidef_toeplitzMatrix_two_caratheodoryTruncWitness`,
  `TauCeti.not_posSemidef_toeplitzMatrix_three_caratheodoryTruncWitness`,
  `TauCeti.re_caratheodorySeries_caratheodoryTruncWitness_neg_three_fourths_lt_zero`: geometric
  Carathéodory witnesses and finite-truncation sharpness counterexamples.

## References

* Hongbin Chen, Changtao Sheng, Li-Lian Wang, *FEM on nonuniform meshes for nonlocal Laplacian:
  Semi-analytic Implementation in One Dimension*, arXiv:2407.08988 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Complex ComplexConjugate MeasureTheory Metric Set Filter Finset
open scoped ComplexOrder Topology ENNReal NNReal Matrix

namespace TauCeti

/-! ### Toeplitz matrices, Hermitian sequence extension, and Carathéodory series -/

section ToeplitzDefs

/-- The `N × N` Toeplitz matrix `T_N(φ)` attached to a sequence `φ : ℤ → R`, with `(i, j)`-entry
`φ ((i : ℤ) - (j : ℤ))` for `i, j : Fin N`. -/
def toeplitzMatrix {R : Type*} (N : ℕ) (φ : ℤ → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j : Fin N ↦ φ ((i : ℤ) - (j : ℤ))

/-- Explicit matrix representation of `TauCeti.toeplitzMatrix`. -/
theorem toeplitzMatrix_def {R : Type*} (N : ℕ) (φ : ℤ → R) :
    toeplitzMatrix N φ = Matrix.of fun i j : Fin N ↦ φ ((i : ℤ) - (j : ℤ)) := by rfl

/-- Entry formula for the Toeplitz matrix `TauCeti.toeplitzMatrix N φ`. -/
@[simp, grind =]
theorem toeplitzMatrix_apply {R : Type*} (N : ℕ) (φ : ℤ → R) (i j : Fin N) :
    toeplitzMatrix N φ i j = φ ((i : ℤ) - (j : ℤ)) := by rfl

/-- The Hermitian Carathéodory sequence `ĉ : ℤ → ℂ` extending `c : ℕ → ℂ` by `ĉ(0) = Re(c_0)`,
`ĉ(n + 1) = c_{n + 1}`, and `ĉ(-(n + 1)) = conj(c_{n + 1})`. -/
def caratheodorySeq (c : ℕ → ℂ) : ℤ → ℂ
  | 0 => ((c 0).re : ℂ)
  | Int.ofNat (n + 1) => c (n + 1)
  | Int.negSucc n => conj (c (n + 1))

/-- Explicit piecewise formula for `TauCeti.caratheodorySeq`. -/
theorem caratheodorySeq_def (c : ℕ → ℂ) (k : ℤ) :
    caratheodorySeq c k =
      match k with
      | 0 => ((c 0).re : ℂ)
      | Int.ofNat (n + 1) => c (n + 1)
      | Int.negSucc n => conj (c (n + 1)) := by
  cases k with
  | ofNat m => cases m <;> rfl
  | negSucc n => rfl

/-- Evaluation of `TauCeti.caratheodorySeq` at `0`. -/
@[simp, grind =]
theorem caratheodorySeq_zero (c : ℕ → ℂ) :
    caratheodorySeq c 0 = ((c 0).re : ℂ) := by rfl

/-- Evaluation of `TauCeti.caratheodorySeq` at a positive integer `(n : ℤ) + 1`. -/
@[simp, grind =]
theorem caratheodorySeq_natCast_succ (c : ℕ → ℂ) (n : ℕ) :
    caratheodorySeq c ((n : ℤ) + 1) = c (n + 1) := by rfl

/-- Evaluation of `TauCeti.caratheodorySeq` at a negative integer `Int.negSucc n`. -/
@[simp, grind =]
theorem caratheodorySeq_negSucc (c : ℕ → ℂ) (n : ℕ) :
    caratheodorySeq c (Int.negSucc n) = conj (c (n + 1)) := by rfl

/-- Evaluation of `TauCeti.caratheodorySeq` at `-(n + 1)`. -/
theorem caratheodorySeq_neg_natCast_succ (c : ℕ → ℂ) (n : ℕ) :
    caratheodorySeq c (-((n : ℤ) + 1)) = conj (c (n + 1)) := by rfl

/-- Conjugate symmetry of `TauCeti.caratheodorySeq`:
`caratheodorySeq c (-k) = conj (caratheodorySeq c k)`. -/
@[simp, grind =]
theorem caratheodorySeq_neg (c : ℕ → ℂ) (k : ℤ) :
    caratheodorySeq c (-k) = conj (caratheodorySeq c k) := by
  match k with
  | 0 => simp
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n =>
      rw [Int.neg_negSucc, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl,
        caratheodorySeq_natCast_succ, caratheodorySeq_negSucc, conj_conj]

/-- The Carathéodory power series `F_c(w) = Re(c_0) + 2 ∑'_{n=0}^∞ c_{n + 1} w^{n + 1}`. -/
noncomputable def caratheodorySeries (c : ℕ → ℂ) (w : ℂ) : ℂ :=
  ((c 0).re : ℂ) + 2 * ∑' n : ℕ, c (n + 1) * w ^ (n + 1)

/-- Explicit series definition of `TauCeti.caratheodorySeries`. -/
theorem caratheodorySeries_def (c : ℕ → ℂ) (w : ℂ) :
    caratheodorySeries c w = ((c 0).re : ℂ) + 2 * ∑' n : ℕ, c (n + 1) * w ^ (n + 1) := by rfl

/-- Evaluating `TauCeti.caratheodorySeries c` at `0` yields `(c 0).re`. -/
@[simp, grind =]
theorem caratheodorySeries_zero (c : ℕ → ℂ) :
    caratheodorySeries c 0 = ((c 0).re : ℂ) := by
  simp [caratheodorySeries]

end ToeplitzDefs

/-! ### Algebraic properties of Toeplitz matrices and finite-section positive definiteness -/

section ToeplitzAlgebra

/-- The Toeplitz matrix of the zero sequence is the zero matrix. -/
@[simp]
theorem toeplitzMatrix_zero {R : Type*} [Zero R] (N : ℕ) :
    toeplitzMatrix N (0 : ℤ → R) = 0 := by
  ext i j
  simp

/-- Pointwise addition of sequences corresponds to matrix addition of Toeplitz matrices. -/
theorem toeplitzMatrix_add {R : Type*} [Add R] (N : ℕ) (φ ψ : ℤ → R) :
    toeplitzMatrix N (φ + ψ) = toeplitzMatrix N φ + toeplitzMatrix N ψ := by
  ext i j
  simp

/-- Scalar multiplication of a sequence corresponds to scalar multiplication of its Toeplitz
matrix. -/
theorem toeplitzMatrix_smul {S R : Type*} [SMul S R] (N : ℕ) (α : S) (φ : ℤ → R) :
    toeplitzMatrix N (α • φ) = α • toeplitzMatrix N φ := by
  ext i j
  simp

/-- The trace of an `N × N` Toeplitz matrix `T_N(φ)` is `N • φ(0)`. -/
@[simp]
theorem trace_toeplitzMatrix {R : Type*} [AddCommMonoid R] (N : ℕ) (φ : ℤ → R) :
    (toeplitzMatrix N φ).trace = N • φ 0 := by
  simp [Matrix.trace]

/-- The conjugate transpose of `T_N(φ)` over a starred type is `T_N(k ↦ star (φ (-k)))`. -/
theorem conjTranspose_toeplitzMatrix_star {R : Type*} [Star R] (N : ℕ) (φ : ℤ → R) :
    (toeplitzMatrix N φ)ᴴ = toeplitzMatrix N (fun k ↦ star (φ (-k))) := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- The conjugate transpose of `T_N(φ)` over an `RCLike` scalar field is
`T_N(k ↦ conj (φ (-k)))`. -/
theorem conjTranspose_toeplitzMatrix {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (φ : ℤ → 𝕜) :
    (toeplitzMatrix N φ)ᴴ = toeplitzMatrix N (fun k ↦ conj (φ (-k))) :=
  conjTranspose_toeplitzMatrix_star N φ

/-- Every finite Toeplitz matrix `T_N(φ)` over a star-involutive type is Hermitian if and only if
`φ(-k) = star (φ k)` for all `k : ℤ`. -/
theorem forall_isHermitian_toeplitzMatrix_iff_star {R : Type*} [InvolutiveStar R] {φ : ℤ → R} :
    (∀ N : ℕ, (toeplitzMatrix N φ).IsHermitian) ↔ ∀ k : ℤ, φ (-k) = star (φ k) := by
  constructor
  · intro h k
    have hnat : ∀ n : ℕ, φ (-(n : ℤ)) = star (φ n) := fun n ↦ by
      have hN := (h (n + 1)).apply ⟨0, Nat.zero_lt_succ n⟩ ⟨n, lt_add_one n⟩
      simpa using hN.symm
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hnat n
    · rw [neg_neg, hnat n, star_star]
  · intro h N
    rw [Matrix.IsHermitian, conjTranspose_toeplitzMatrix_star]
    congr 1
    ext k
    rw [h k, star_star]

/-- Every finite Toeplitz matrix `T_N(φ)` over an `RCLike` scalar field is Hermitian if and only if
`φ(-k) = conj (φ k)` for all `k : ℤ`. -/
theorem forall_isHermitian_toeplitzMatrix_iff {𝕜 : Type*} [RCLike 𝕜] {φ : ℤ → 𝕜} :
    (∀ N : ℕ, (toeplitzMatrix N φ).IsHermitian) ↔ ∀ k : ℤ, φ (-k) = conj (φ k) :=
  forall_isHermitian_toeplitzMatrix_iff_star

/-- Every finite Toeplitz matrix of a Hermitian Carathéodory sequence `ĉ` is Hermitian. -/
theorem isHermitian_toeplitzMatrix_caratheodorySeq (c : ℕ → ℂ) (N : ℕ) :
    (toeplitzMatrix N (caratheodorySeq c)).IsHermitian :=
  (forall_isHermitian_toeplitzMatrix_iff.mpr (caratheodorySeq_neg c)) N

/-- A function `φ : ℤ → ℂ` is difference-positive-definite on `ℤ` if and only if all of its finite
Toeplitz matrices `T_N(φ)` (`N : ℕ`) are positive semidefinite. -/
theorem isPositiveDefiniteSub_int_iff_forall_posSemidef_toeplitzMatrix {φ : ℤ → ℂ} :
    IsPositiveDefiniteSub φ ↔ ∀ N : ℕ, (toeplitzMatrix N φ).PosSemidef := by
  rw [isPositiveDefiniteSub_iff_forall_sum_nonneg]
  constructor
  · intro hφ N
    have hφ' : IsPositiveDefiniteSub φ := isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr hφ
    convert hφ'.posSemidef.submatrix (fun i : Fin N ↦ (i : ℤ)) using 1
    ext i j
    rfl
  · intro hT n c v
    let M : ℕ := univ.sup fun k : Fin n ↦ (v k).natAbs
    let N : ℕ := 2 * M + 1
    have hu_lt : ∀ k : Fin n, (v k + M).toNat < N := fun k ↦ by
      have hk : (v k).natAbs ≤ M :=
        Finset.le_sup (f := fun j : Fin n ↦ (v j).natAbs) (mem_univ k)
      omega
    let u : Fin n → Fin N := fun k ↦ ⟨(v k + M).toNat, hu_lt k⟩
    have hu_sub : ∀ p q : Fin n, ((u p : ℤ) - (u q : ℤ)) = v p - v q := fun p q ↦ by
      have hp : (v p).natAbs ≤ M :=
        Finset.le_sup (f := fun j : Fin n ↦ (v j).natAbs) (mem_univ p)
      have hq : (v q).natAbs ≤ M :=
        Finset.le_sup (f := fun j : Fin n ↦ (v j).natAbs) (mem_univ q)
      simp only [u]
      omega
    have hpsd := ((hT N).submatrix u).dotProduct_mulVec_nonneg (fun k ↦ conj (c k))
    refine le_of_le_of_eq hpsd ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, toeplitzMatrix_apply, hu_sub,
      Pi.star_apply, RCLike.star_def, conj_conj, mul_sum]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    ring

end ToeplitzAlgebra

/-! ### Uniqueness of circle moment measures and Taylor expansion of the Herglotz transform -/

private lemma conj_integral_circle_zpow (μ : Measure Circle) (k : ℤ) :
    conj (∫ z : Circle, (z : ℂ) ^ k ∂μ) = ∫ z : Circle, (z : ℂ) ^ (-k) ∂μ := by
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [map_zpow₀, ← Complex.inv_eq_conj (Circle.norm_coe z), inv_zpow, zpow_neg]

/-- Two positive Borel measures on `Circle` agree on all nonpositive trigonometric moments
`z ↦ z^{-n}` (`n : ℕ`) if and only if they agree on all integer moments `z ↦ z^k` (`k : ℤ`). -/
theorem forall_integral_circle_zpow_neg_nat_eq_iff (μ ν : Measure Circle) :
    (∀ n : ℕ, ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ = ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂ν) ↔
      ∀ k : ℤ, ∫ z : Circle, (z : ℂ) ^ k ∂μ = ∫ z : Circle, (z : ℂ) ^ k ∂ν := by
  refine ⟨fun h k ↦ ?_, fun h n ↦ h (-(n : ℤ))⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · have hconj := congrArg conj (h n)
    simpa only [conj_integral_circle_zpow, neg_neg] using hconj
  · exact h n

/-- Two finite positive Borel measures on `Circle` with identical nonpositive trigonometric moments
`∫ z^{-n} dμ = ∫ z^{-n} dν` (`n : ℕ`) are equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_forall_integral_circle_zpow_neg_nat_eq
    {μ ν : Measure Circle} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ,
      ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ = ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂ν) :
    μ = ν :=
  Measure.ext_of_forall_integral_circle_zpow_eq
    ((forall_integral_circle_zpow_neg_nat_eq_iff μ ν).mp h)

/-- For a finite positive Borel measure `μ` on `Circle`, the Taylor series of `μ.herglotzTransform`
converges absolutely at every `w` in the open unit disc. -/
theorem _root_.MeasureTheory.Measure.summable_norm_herglotz_taylor
    (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖2 * (∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ) * w ^ (n + 1)‖ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hgeom : Summable fun n : ℕ ↦ 2 * μ.real Set.univ * ‖w‖ ^ (n + 1) := by
    simp_rw [pow_succ']
    exact ((summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left ‖w‖).mul_left
      (2 * μ.real Set.univ)
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
  have hint : ‖∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ‖ ≤ μ.real Set.univ := by
    calc ‖∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ‖
        ≤ ∫ z : Circle, ‖(z : ℂ) ^ (-(n + 1 : ℤ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Circle, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (1 : ℝ))
            (ae_of_all _ fun z ↦ by simp [Circle.norm_coe])
      _ = μ.real Set.univ := by simp
  gcongr

/-- Taylor series expansion of `μ.herglotzTransform w - μ(Circle)` on the open unit disc. -/
theorem _root_.MeasureTheory.Measure.hasSum_herglotzTransform_sub
    (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ 2 * (∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ) * w ^ (n + 1))
      (μ.herglotzTransform w - (μ.real Set.univ : ℂ)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (μ.hasSum_herglotzTransform hw)
  simpa [Finset.sum_range_one] using h

/-- Convergent power-series representation of `μ.herglotzTransform` on the open unit disc:
`μ.herglotzTransform w = μ(Circle) + 2 ∑'_{n=0}^∞ (∫ z^{-(n + 1)} dμ) w^{n + 1}`. -/
theorem _root_.MeasureTheory.Measure.herglotzTransform_eq_add_tsum
    (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    μ.herglotzTransform w =
      (μ.real Set.univ : ℂ) +
        2 * ∑' n : ℕ, (∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ) * w ^ (n + 1) := by
  have htsum := (μ.hasSum_herglotzTransform_sub hw).tsum_eq
  simp_rw [mul_assoc, tsum_mul_left] at htsum
  linear_combination -htsum

/-- **Uniqueness of the Herglotz representation.** If two finite positive Borel measures `μ₁, μ₂`
on `Circle` and real constants `b₁, b₂ : ℝ` satisfy
`μ₁.herglotzTransform w + i b₁ = μ₂.herglotzTransform w + i b₂` for all `w` in the open unit disc,
then `μ₁ = μ₂` and `b₁ = b₂`. -/
theorem herglotzTransform_add_im_unique {μ₁ μ₂ : Measure Circle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {b₁ b₂ : ℝ}
    (h : ∀ w ∈ ball (0 : ℂ) 1,
      μ₁.herglotzTransform w + (b₁ : ℂ) * I = μ₂.herglotzTransform w + (b₂ : ℂ) * I) :
    μ₁ = μ₂ ∧ b₁ = b₂ := by
  have ⟨hβ, hμ⟩ := Measure.eq_zero_and_eq_of_herglotzTransform_eq (μ := μ₁) (ν := μ₂)
    (β := b₂ - b₁) fun w hw ↦ by
      have hw' := h w hw
      push_cast
      linear_combination hw'
  exact ⟨hμ, by linarith⟩

/-! ### The Carathéodory–Toeplitz theorem and Carathéodory's inequality -/

private lemma caratheodorySeq_eq_integral_of_moments {c : ℕ → ℂ} {μ : Measure Circle}
    (hc0 : c 0 = (μ.real Set.univ : ℂ))
    (hcn : ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ) (k : ℤ) :
    caratheodorySeq c k = ∫ z : Circle, (z : ℂ) ^ (-k) ∂μ := by
  match k with
  | 0 =>
      simp [hc0]
  | Int.ofNat (n + 1) =>
      rw [show Int.ofNat (n + 1) = (n : ℤ) + 1 by rfl, caratheodorySeq_natCast_succ, hcn n]
  | Int.negSucc n =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [caratheodorySeq_negSucc, hcn n, conj_integral_circle_zpow, neg_neg, Int.neg_negSucc,
        hcast]

private lemma moments_of_caratheodorySeq_pd {c : ℕ → ℂ} (hc₀ : (c 0).im = 0)
    (hpd : IsPositiveDefiniteSub (caratheodorySeq c)) :
    ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ c 0 = (μ.real Set.univ : ℂ) ∧
      ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ := by
  obtain ⟨μ, ⟨hμ, hrep⟩, huniq⟩ :=
    (herglotz_existsUnique (fun k ↦ caratheodorySeq c (-k))).mp hpd.comp_neg
  have hc0_eq : c 0 = (μ.real Set.univ : ℂ) := by
    have h0 := hrep 0
    simp only [neg_zero, caratheodorySeq_zero, zpow_zero, integral_const, Complex.real_smul,
      mul_one] at h0
    apply Complex.ext
    · simpa using congrArg Complex.re h0
    · simp [hc₀]
  have hcn_eq : ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ := fun n ↦ by
    have hn := hrep (-((n : ℤ) + 1))
    rw [neg_neg, caratheodorySeq_natCast_succ] at hn
    exact hn
  refine ⟨μ, ⟨hμ, hc0_eq, hcn_eq⟩, fun ν ⟨hν, hν0, hνn⟩ ↦ huniq ν ⟨hν, fun k ↦ ?_⟩⟩
  simpa [neg_neg] using caratheodorySeq_eq_integral_of_moments hν0 hνn (-k)

/-- **The Carathéodory–Toeplitz theorem.** For a complex sequence `c : ℕ → ℂ` with `(c 0).im = 0`,
the following five conditions are equivalent:
1. every finite Toeplitz matrix `T_N(ĉ)` (`N : ℕ`) is positive semidefinite;
2. the Hermitian sequence `ĉ : ℤ → ℂ` is difference-positive-definite on `ℤ`;
3. `c` is the nonpositive moment sequence of a finite positive Borel measure `μ` on `Circle`;
4. `c` is the nonpositive moment sequence of a *unique* finite positive Borel measure `μ` on
   `Circle`;
5. `∑ c_{n + 1} w^{n + 1}` converges on the open unit disc and `caratheodorySeries c` is
   holomorphic on `ball 0 1` with nonnegative real part. -/
theorem caratheodorySeq_toeplitz_tfae {c : ℕ → ℂ} (hc₀ : (c 0).im = 0) :
    List.TFAE [
      ∀ N : ℕ, (toeplitzMatrix N (caratheodorySeq c)).PosSemidef,
      IsPositiveDefiniteSub (caratheodorySeq c),
      ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ c 0 = (μ.real Set.univ : ℂ) ∧
        ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ,
      ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ c 0 = (μ.real Set.univ : ℂ) ∧
        ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ,
      (∀ w ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ c (n + 1) * w ^ (n + 1)) ∧
        DifferentiableOn ℂ (caratheodorySeries c) (ball 0 1) ∧
        ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (caratheodorySeries c w).re] := by
  tfae_have 1 ↔ 2 := isPositiveDefiniteSub_int_iff_forall_posSemidef_toeplitzMatrix.symm
  tfae_have 2 → 4 := moments_of_caratheodorySeq_pd hc₀
  tfae_have 4 → 3 := fun ⟨μ, hμ, _⟩ ↦ ⟨μ, hμ⟩
  tfae_have 3 → 2 := by
    rintro ⟨μ, hμ, hc0, hcn⟩
    have hneg : IsPositiveDefiniteSub (fun k : ℤ ↦ caratheodorySeq c (-k)) :=
      (isPositiveDefiniteSub_iff_exists_isFiniteMeasure_integral_zpow_eq _).mpr
        ⟨μ, hμ, fun k ↦ by
          simpa [neg_neg] using caratheodorySeq_eq_integral_of_moments hc0 hcn (-k)⟩
    simpa only [neg_neg] using hneg.comp_neg
  tfae_have 3 → 5 := by
    rintro ⟨μ, hμ, hc0, hcn⟩
    have hsum : ∀ w ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ c (n + 1) * w ^ (n + 1) := by
      intro w hw
      have hs := (μ.summable_norm_herglotz_taylor hw).of_norm
      have hs' : Summable fun n : ℕ ↦ (2 : ℂ)⁻¹ *
          (2 * (∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ) * w ^ (n + 1)) := hs.mul_left _
      refine hs'.congr fun n ↦ ?_
      rw [← hcn n]
      ring
    have heq_on : EqOn (caratheodorySeries c) μ.herglotzTransform (ball 0 1) := by
      intro w hw
      rw [caratheodorySeries_def, μ.herglotzTransform_eq_add_tsum hw]
      have hc0_re : ((c 0).re : ℂ) = (μ.real Set.univ : ℂ) := by
        rw [hc0]
        simp
      rw [hc0_re]
      simp_rw [hcn]
    refine ⟨hsum, (Measure.differentiableOn_herglotzTransform μ).congr heq_on, fun w hw ↦ ?_⟩
    rw [heq_on hw]
    exact Measure.re_herglotzTransform_nonneg μ hw
  tfae_have 5 → 3 := by
    rintro ⟨hsum, -, hre⟩
    let d : ℕ → ℂ := fun n ↦ if n = 0 then ((c 0).re : ℂ) else 2 * c n
    have hd : ∀ w ∈ ball (0 : ℂ) 1,
        Summable (fun n : ℕ ↦ d n * w ^ n) ∧ 0 ≤ (∑' n : ℕ, d n * w ^ n).re := by
      intro w hw
      have hds : Summable fun n : ℕ ↦ d n * w ^ n := by
        rw [← summable_nat_add_iff 1]
        simpa [d, mul_assoc] using (hsum w hw).mul_left (2 : ℂ)
      refine ⟨hds, ?_⟩
      have heq : (∑' n : ℕ, d n * w ^ n) = caratheodorySeries c w := by
        rw [hds.tsum_eq_zero_add, caratheodorySeries_def]
        simp [d, mul_assoc, tsum_mul_left]
      rw [heq]
      exact hre w hw
    obtain ⟨μ, hμ, hmass, hmom⟩ := ((caratheodory_toeplitz_tfae d).out 4 3).mp hd
    refine ⟨μ, hμ, ?_, fun n ↦ ?_⟩
    · apply Complex.ext
      · simpa [d] using hmass.symm
      · simp [hc₀]
    · exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
        (by simpa [d] using hmom (n + 1) n.succ_ne_zero)
  tfae_finish

/-- Equivalence `(1) ↔ (2)` in the Carathéodory–Toeplitz theorem. -/
theorem forall_posSemidef_toeplitzMatrix_caratheodorySeq_iff_isPositiveDefiniteSub (c : ℕ → ℂ) :
    (∀ N : ℕ, (toeplitzMatrix N (caratheodorySeq c)).PosSemidef) ↔
      IsPositiveDefiniteSub (caratheodorySeq c) :=
  isPositiveDefiniteSub_int_iff_forall_posSemidef_toeplitzMatrix.symm

/-- Equivalence `(2) ↔ (4)` in the Carathéodory–Toeplitz theorem. -/
theorem isPositiveDefiniteSub_caratheodorySeq_iff_existsUnique_measure
    {c : ℕ → ℂ} (hc₀ : (c 0).im = 0) :
    IsPositiveDefiniteSub (caratheodorySeq c) ↔
      ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ c 0 = (μ.real Set.univ : ℂ) ∧
        ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ :=
  (caratheodorySeq_toeplitz_tfae hc₀).out 2 4

/-- Equivalence `(1) ↔ (3)` in the Carathéodory–Toeplitz theorem. -/
theorem forall_posSemidef_toeplitzMatrix_caratheodorySeq_iff_exists_measure
    {c : ℕ → ℂ} (hc₀ : (c 0).im = 0) :
    (∀ N : ℕ, (toeplitzMatrix N (caratheodorySeq c)).PosSemidef) ↔
      ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ c 0 = (μ.real Set.univ : ℂ) ∧
        ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ :=
  (caratheodorySeq_toeplitz_tfae hc₀).out 1 3

/-- Equivalence `(1) ↔ (4)` in the Carathéodory–Toeplitz theorem. -/
theorem forall_posSemidef_toeplitzMatrix_caratheodorySeq_iff_existsUnique_measure
    {c : ℕ → ℂ} (hc₀ : (c 0).im = 0) :
    (∀ N : ℕ, (toeplitzMatrix N (caratheodorySeq c)).PosSemidef) ↔
      ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ c 0 = (μ.real Set.univ : ℂ) ∧
        ∀ n : ℕ, c (n + 1) = ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ :=
  (caratheodorySeq_toeplitz_tfae hc₀).out 1 4

/-- Equivalence `(1) ↔ (5)` in the Carathéodory–Toeplitz theorem: all finite Toeplitz matrices of
`ĉ` are positive semidefinite if and only if the Carathéodory series converges to a holomorphic
function with nonnegative real part on the open unit disc. -/
theorem forall_posSemidef_toeplitzMatrix_caratheodorySeq_iff_holomorphic_re_nonneg
    {c : ℕ → ℂ} (hc₀ : (c 0).im = 0) :
    (∀ N : ℕ, (toeplitzMatrix N (caratheodorySeq c)).PosSemidef) ↔
      (∀ w ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ c (n + 1) * w ^ (n + 1)) ∧
        DifferentiableOn ℂ (caratheodorySeries c) (ball 0 1) ∧
        ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (caratheodorySeries c w).re :=
  (caratheodorySeq_toeplitz_tfae hc₀).out 1 5

/-- **Carathéodory's inequality.** For every holomorphic function `F` on the open unit disc with
`0 ≤ (F w).re` on `ball 0 1` and every `k ≥ 1`, its `k`-th derivative at the origin satisfies
`‖F^{(k)}(0)‖ ≤ 2 k! (F 0).re`. -/
theorem norm_iteratedDeriv_zero_le_of_re_nonneg {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (F w).re)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedDeriv k F 0‖ ≤ 2 * (k.factorial : ℝ) * (F 0).re := by
  obtain ⟨μ, hμ, hrep⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hF hre
  have h0_eq : (F 0).re = μ.real Set.univ := by
    have h0 := congrArg Complex.re (hrep 0 (mem_ball_self one_pos))
    simpa [Measure.herglotzTransform_zero] using h0
  have hint_le : ∀ n : ℕ, ‖∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ‖ ≤ μ.real Set.univ := fun n ↦
    calc ‖∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ‖
        ≤ ∫ z : Circle, ‖(z : ℂ) ^ (-(n + 1 : ℤ))‖ ∂μ := norm_integral_le_integral_norm _
      _ = μ.real Set.univ := by simp [Circle.norm_coe]
  let a : ℕ → ℂ := fun m ↦ match m with
    | 0 => F 0
    | n + 1 => 2 * ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) (max ‖F 0‖ (2 * μ.real Set.univ)) fun m ↦ ?_
    rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
    cases m with
    | zero => exact le_max_left _ _
    | succ n =>
        refine le_trans ?_ (le_max_right _ _)
        rw [norm_mul, Complex.norm_ofNat]
        gcongr
        exact hint_le n
  have ha_eval : ∀ w ∈ ball (0 : ℂ) 1, (∑' m : ℕ, a m * w ^ m) = F w := by
    intro w hw
    have ha_sum : Summable fun m : ℕ ↦ a m * w ^ m := by
      rw [← summable_nat_add_iff 1]
      exact (μ.summable_norm_herglotz_taylor hw).of_norm
    rw [ha_sum.tsum_eq_zero_add]
    simp only [a, pow_zero, mul_one]
    have htsum := (μ.hasSum_herglotzTransform_sub hw).tsum_eq
    have hFw := hrep w hw
    have hF0 := hrep 0 (mem_ball_self one_pos)
    rw [Measure.herglotzTransform_zero] at hF0
    linear_combination htsum - hFw + hF0
  have hp1 := ((hF.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).hasFPowerSeriesAt
  have hp2 : HasFPowerSeriesAt F p 0 := by
    have hp := ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr
      fun w hw ↦ by
        have hw' : w ∈ ball (0 : ℂ) 1 := by
          have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
          rw [h1, Metric.eball_coe] at hw
          simpa using hw
        change FormalMultilinearSeries.ofScalarsSum a w = F w
        simpa [FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) a w] using ha_eval w hw'
    exact hp.hasFPowerSeriesAt
  have hcoeff := (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ
    (fun m ↦ iteratedDeriv m F 0 / (m.factorial : ℂ)) a).mp
    (hp1.eq_formalMultilinearSeries hp2)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk_eq := congrFun hcoeff (n + 1)
  dsimp only [a] at hk_eq
  have hfact_ne : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hderiv : iteratedDeriv (n + 1) F 0 =
      2 * ((n + 1).factorial : ℂ) * ∫ z : Circle, (z : ℂ) ^ (-(n + 1 : ℤ)) ∂μ := by
    rw [div_eq_iff hfact_ne] at hk_eq
    linear_combination hk_eq
  rw [hderiv, h0_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  gcongr
  exact hint_le n

/-- First-derivative specialization (`k = 1`) of Carathéodory's inequality: for `F` holomorphic on
the open unit disc with `0 ≤ (F w).re`, one has `‖deriv F 0‖ ≤ 2 * (F 0).re`. -/
theorem norm_deriv_zero_le_two_mul_re_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (F w).re) :
    ‖deriv F 0‖ ≤ 2 * (F 0).re := by
  simpa using norm_iteratedDeriv_zero_le_of_re_nonneg hF hre le_rfl

/-! ### Geometric Carathéodory witness and finite-truncation sharpness -/

private lemma norm_ofReal_mul_lt_one_of_mem_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ‖(r : ℂ) * w‖ < 1 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr₀]
  nlinarith [norm_nonneg w]

/-- For `0 ≤ r < 1` and `w` in the open unit disc, `1 - r * w ≠ 0`. -/
theorem one_sub_ofReal_mul_ne_zero_of_mem_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1 - (r : ℂ) * w ≠ 0 := by
  have hrw := norm_ofReal_mul_lt_one_of_mem_ball hr₀ hr₁ hw
  rw [sub_ne_zero]
  intro h
  rw [← h] at hrw
  simp at hrw

/-- Closed-form evaluation of the geometric Carathéodory series `c_n = r^n` (`0 ≤ r < 1`) on the
open unit disc: `F_c(w) = (1 + r w) / (1 - r w)`. -/
theorem caratheodorySeries_geom_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    caratheodorySeries (fun n ↦ (r : ℂ) ^ n) w = (1 + (r : ℂ) * w) / (1 - (r : ℂ) * w) := by
  set u : ℂ := (r : ℂ) * w
  have hu : ‖u‖ < 1 := norm_ofReal_mul_lt_one_of_mem_ball hr₀ hr₁ hw
  have hne : 1 - u ≠ 0 := one_sub_ofReal_mul_ne_zero_of_mem_ball hr₀ hr₁ hw
  have hgs : (∑' n : ℕ, (r : ℂ) ^ (n + 1) * w ^ (n + 1)) = u * (1 - u)⁻¹ := by
    have h := ((hasSum_geometric_of_norm_lt_one hu).mul_left u).tsum_eq
    rw [← h]
    refine tsum_congr fun n ↦ ?_
    dsimp only [u]
    rw [← mul_pow, pow_succ']
  rw [caratheodorySeries_def, pow_zero, one_re, ofReal_one, hgs]
  field_simp [hne]
  ring

/-- For `0 ≤ r < 1`, the geometric Hermitian sequence `ĉ` (`c_n = r^n`) is
difference-positive-definite on `ℤ`. -/
theorem isPositiveDefiniteSub_caratheodorySeq_geom {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    IsPositiveDefiniteSub (caratheodorySeq fun n ↦ (r : ℂ) ^ n) := by
  refine ((caratheodorySeq_toeplitz_tfae (c := fun n ↦ (r : ℂ) ^ n) (by simp)).out 5 2).mp ?_
  have hsum : ∀ w ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (r : ℂ) ^ (n + 1) * w ^ (n + 1) := by
    intro w hw
    have hu := norm_ofReal_mul_lt_one_of_mem_ball hr₀ hr₁ hw
    refine ((summable_geometric_of_norm_lt_one hu).mul_left ((r : ℂ) * w)).congr fun n ↦ ?_
    rw [← mul_pow, pow_succ']
  have heq : EqOn (caratheodorySeries fun n ↦ (r : ℂ) ^ n)
      (fun w ↦ (1 + (r : ℂ) * w) / (1 - (r : ℂ) * w)) (ball 0 1) :=
    fun _ hw ↦ caratheodorySeries_geom_eq hr₀ hr₁ hw
  have hdiff : DifferentiableOn ℂ (caratheodorySeries fun n ↦ (r : ℂ) ^ n) (ball 0 1) := by
    refine (DifferentiableOn.div (by fun_prop) (by fun_prop)
      fun w hw ↦ one_sub_ofReal_mul_ne_zero_of_mem_ball hr₀ hr₁ hw).congr heq
  refine ⟨hsum, hdiff, fun w hw ↦ ?_⟩
  rw [heq hw]
  set u : ℂ := (r : ℂ) * w
  have hu : ‖u‖ < 1 := norm_ofReal_mul_lt_one_of_mem_ball hr₀ hr₁ hw
  have hre : ((1 + u) / (1 - u)).re = (1 - Complex.normSq u) / Complex.normSq (1 - u) := by
    rw [Complex.div_re, Complex.normSq_apply (1 - u)]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.normSq_apply]
    ring
  rw [hre, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  refine div_nonneg ?_ (sq_nonneg _)
  nlinarith [norm_nonneg u]

/-- Every finite Toeplitz matrix of the geometric Carathéodory sequence `c_n = r^n` (`0 ≤ r < 1`)
is positive semidefinite. -/
theorem posSemidef_toeplitzMatrix_caratheodorySeq_geom {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (N : ℕ) :
    (toeplitzMatrix N (caratheodorySeq fun n ↦ (r : ℂ) ^ n)).PosSemidef :=
  isPositiveDefiniteSub_int_iff_forall_posSemidef_toeplitzMatrix.mp
    (isPositiveDefiniteSub_caratheodorySeq_geom hr₀ hr₁) N

/-- The truncated witness sequence `d_0 = 1`, `d_1 = 1`, and `d_n = 0` for `n ≥ 2`, separating
`2 × 2` Toeplitz positive semidefiniteness from `3 × 3` and difference-positive-definiteness. -/
def caratheodoryTruncWitness : ℕ → ℂ :=
  fun n ↦ if n ≤ 1 then 1 else 0

/-- Explicit formula for `TauCeti.caratheodoryTruncWitness`. -/
theorem caratheodoryTruncWitness_def (n : ℕ) :
    caratheodoryTruncWitness n = if n ≤ 1 then 1 else 0 := by rfl

/-- The `0`-th term of `TauCeti.caratheodoryTruncWitness` is `1`. -/
@[simp, grind =]
theorem caratheodoryTruncWitness_zero : caratheodoryTruncWitness 0 = 1 := by rfl

/-- The `1`-st term of `TauCeti.caratheodoryTruncWitness` is `1`. -/
@[simp, grind =]
theorem caratheodoryTruncWitness_one : caratheodoryTruncWitness 1 = 1 := by rfl

/-- All terms of `TauCeti.caratheodoryTruncWitness` from index `2` onward vanish. -/
@[simp, grind =]
theorem caratheodoryTruncWitness_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    caratheodoryTruncWitness n = 0 := by
  rw [caratheodoryTruncWitness_def, ite_eq_right (by omega)]

private lemma caratheodorySeq_trunc_eval :
    caratheodorySeq caratheodoryTruncWitness 0 = 1 ∧
      caratheodorySeq caratheodoryTruncWitness 1 = 1 ∧
      caratheodorySeq caratheodoryTruncWitness (-1) = 1 ∧
      caratheodorySeq caratheodoryTruncWitness 2 = 0 ∧
      caratheodorySeq caratheodoryTruncWitness (-2) = 0 := by
  have h1 : (1 : ℤ) = (0 : ℕ) + 1 := rfl
  have h2 : (2 : ℤ) = (1 : ℕ) + 1 := rfl
  have hm1 : (-1 : ℤ) = -((0 : ℕ) + 1 : ℤ) := rfl
  have hm2 : (-2 : ℤ) = -((1 : ℕ) + 1 : ℤ) := rfl
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [h1, caratheodorySeq_natCast_succ]; simp
  · rw [hm1, caratheodorySeq_neg_natCast_succ]; simp
  · rw [h2, caratheodorySeq_natCast_succ]; simp
  · rw [hm2, caratheodorySeq_neg_natCast_succ]; simp

/-- For `caratheodoryTruncWitness`, the `2 × 2` Toeplitz matrix `T_2(d̂)` is positive
semidefinite. -/
theorem posSemidef_toeplitzMatrix_two_caratheodoryTruncWitness :
    (toeplitzMatrix 2 (caratheodorySeq caratheodoryTruncWitness)).PosSemidef := by
  obtain ⟨h0, h1, hm1, -, -⟩ := caratheodorySeq_trunc_eval
  have heq : toeplitzMatrix 2 (caratheodorySeq caratheodoryTruncWitness) =
      Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toeplitzMatrix_apply, h0, h1, hm1]
  rw [heq]
  exact posSemidef_const_one

/-- For `caratheodoryTruncWitness`, the `3 × 3` Toeplitz matrix `T_3(d̂)` is *not* positive
semidefinite (witnessed by `![1, -1, 1]`). -/
theorem not_posSemidef_toeplitzMatrix_three_caratheodoryTruncWitness :
    ¬ (toeplitzMatrix 3 (caratheodorySeq caratheodoryTruncWitness)).PosSemidef := by
  obtain ⟨h0, h1, hm1, h2, hm2⟩ := caratheodorySeq_trunc_eval
  intro h
  have hdot := h.re_dotProduct_nonneg ![1, -1, 1]
  have heval : RCLike.re (star (![1, -1, 1] : Fin 3 → ℂ) ⬝ᵥ
      toeplitzMatrix 3 (caratheodorySeq caratheodoryTruncWitness) *ᵥ ![1, -1, 1]) = -1 := by
    simp only [Fin.sum_univ_three, dotProduct, Matrix.mulVec, toeplitzMatrix_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num [h0, h1, hm1, h2, hm2]
  linarith

/-- At `w = -3 / 4 ∈ ball 0 1`, the Carathéodory series `F_d(w) = 1 + 2 w` of
`caratheodoryTruncWitness` has strictly negative real part `-1 / 2 < 0`. -/
theorem re_caratheodorySeries_caratheodoryTruncWitness_neg_three_fourths_lt_zero :
    (-3 / 4 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (caratheodorySeries caratheodoryTruncWitness (-3 / 4 : ℂ)).re < 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    norm_num
  · have htsum : (∑' n : ℕ, caratheodoryTruncWitness (n + 1) * (-3 / 4 : ℂ) ^ (n + 1)) =
        -3 / 4 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        rw [caratheodoryTruncWitness_of_two_le (by omega), zero_mul]
    rw [caratheodorySeries_def, htsum, caratheodoryTruncWitness_zero]
    norm_num

end TauCeti
