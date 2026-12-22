module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Singular Values and Normalized Randomized Matrix Sketching

For rectangular matrices over `RCLike` scalar fields (`ℝ` and `ℂ`) and randomized matrix sketching
laws over `ℝ`, this module develops:

1. **Finite-support `PMF` series and Bochner expectation bridges (`PMF`)**: unconditionally summable
   and Bochner-integrable expectations for any `D : PMF α` with `D.support.Finite`, equating
   `∑' a, (D a).toReal • f a` and `∫ a, f a ∂D.toMeasure` with the finite sum over `hfin.toFinset`.
2. **Rectangular minimum singular values** (`Matrix.minSingularValue`,
   `Matrix.minPosSingularValue`):
   domain-minimum singular value `σ_{|n|}(A) = σ_{|n|-1}(A)` with global Euclidean coercivity and
   injectivity characterization, and smallest positive singular value `σ_min⁺(A) = σ_{rank(A)-1}(A)`
   with `IsLeast` characterization, full-column-rank agreement, and coercivity on `(ker A)ᗮ`.
3. **Admissible randomized sketch laws, normalized sketch Gram operator, and Rayleigh sandwich
   (`Matrix.IsSketchLaw`, `Matrix.sketchGramMatrix`, `Matrix.sketchRayleighMin`)**: positive
   definiteness of `H = E[‖Aᵀ S‖_{2 → 2}⁻² S Sᵀ]`, exact quadratic expectation identity and kernel
   invariance for `H^{1/2} A`, smallest-eigenvalue identity for the normalized `ℓ × ℓ` inner Gram
   matrix, two-sided Rayleigh energy bounds `0 < Λ_min(A, D) ≤ 1`, unit specialization at `|ℓ| = 1`,
   and concrete positive and negative `[Nontrivial]` witnesses on `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

- `PMF.summable_smul_of_support_finite`, `PMF.tsum_smul_eq_sum_of_support_finite`,
  `PMF.integrable_toMeasure_of_support_finite`,
  `PMF.integral_toMeasure_eq_tsum_of_support_finite`,
  `PMF.integral_toMeasure_eq_sum_of_support_finite`.
- `Matrix.minSingularValue`, `Matrix.minSingularValue_pos_iff`,
  `Matrix.minSingularValue_mul_norm_le`, `Matrix.sq_minSingularValue_mul_norm_sq_le`.
- `Matrix.minPosSingularValue`, `Matrix.minPosSingularValue_pos_iff`,
  `Matrix.isLeast_minPosSingularValue`,
  `Matrix.minPosSingularValue_eq_minSingularValue_of_injective`,
  `Matrix.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker`,
  `Matrix.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker`.
- `Matrix.IsSketchLaw`, `Matrix.sketchGramMatrix`, `Matrix.IsSketchLaw.posDef_sketchGramMatrix`,
  `Matrix.IsSketchLaw.norm_sqrt_sketchGramMatrix_mul_sq`,
  `Matrix.IsSketchLaw.norm_sqrt_sketchGramMatrix_mul_sq_eq_integral`,
  `Matrix.IsSketchLaw.ker_sqrt_sketchGramMatrix_mul`,
  `Matrix.IsSketchLaw.injective_sqrt_sketchGramMatrix_mul_iff`,
  `Matrix.IsSketchLaw.sqrt_sketchGramMatrix_mul_ne_zero_iff`.
- `Matrix.sketchRayleighMin`, `Matrix.eigenvalues₀_normalizedInnerGram_last`,
  `Matrix.isLeast_spectrum_normalizedInnerGram`, `Matrix.IsSketchLaw.sketchRayleighMin_pos`,
  `Matrix.IsSketchLaw.sketchRayleighMin_le_one`,
  `Matrix.IsSketchLaw.sketchRayleighMin_mul_norm_sq_le`, `Matrix.div_opNorm_sq_le_norm_sq`,
  `Matrix.IsSketchLaw.sketchRayleighMin_eq_one_of_card_eq_one`,
  `Matrix.isSketchLaw_one_pure_one_fin_two`, `Matrix.not_isSketchLaw_zero_fin_two`.

## References

* Sergey P. Shary, Behnam Moradi, *Solving interval linear least squares problems by
  PPS-methods*, arXiv:2001.07146 (2020) (source licensed under CC0 1.0).
-/

public section

/-! ### Finite-support `PMF` series and Bochner expectation bridges -/

namespace PMF

open MeasureTheory

section TopologicalModule
variable {α M : Type*} [AddCommMonoid M] [Module ℝ M] [TopologicalSpace M]

/-- Any `ℝ`-module-valued map weighted by a finitely supported `PMF` is unconditionally summable. -/
theorem summable_smul_of_support_finite {D : PMF α} (hfin : D.support.Finite) (f : α → M) :
    Summable fun a ↦ (D a).toReal • f a := by
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun a ha ↦ ?_
  have ha0 : D a = 0 := (D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)
  simp [ha0]

/-- For a `PMF` with finite support `hfin`, `∑' a, (D a).toReal • f a` reduces to the finite sum
over `hfin.toFinset`. -/
theorem tsum_smul_eq_sum_of_support_finite {D : PMF α} (hfin : D.support.Finite) (f : α → M) :
    (∑' a, (D a).toReal • f a) = ∑ a ∈ hfin.toFinset, (D a).toReal • f a := by
  refine tsum_eq_sum fun a ha ↦ ?_
  have ha0 : D a = 0 := (D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)
  simp [ha0]

end TopologicalModule

section BochnerIntegral
variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E]

/-- Every vector-valued function on a measurable-singleton space is Bochner integrable under
`D.toMeasure` when `D.support` is finite. -/
theorem integrable_toMeasure_of_support_finite {D : PMF α} (hfin : D.support.Finite) (f : α → E) :
    Integrable f D.toMeasure := by
  rw [← D.restrict_toMeasure_support]
  exact IntegrableOn.of_finite hfin

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- For a finitely supported `PMF` into a Banach space, the Bochner expectation equals the `tsum`
weighted by `(D a).toReal`. -/
theorem integral_toMeasure_eq_tsum_of_support_finite {D : PMF α}
    (hfin : D.support.Finite) (f : α → E) :
    ∫ a, f a ∂D.toMeasure = ∑' a, (D a).toReal • f a :=
  D.integral_eq_tsum f (D.integrable_toMeasure_of_support_finite hfin f)

/-- For a finitely supported `PMF` into a Banach space, the Bochner expectation equals the finite
sum over `hfin.toFinset`. -/
theorem integral_toMeasure_eq_sum_of_support_finite {D : PMF α}
    (hfin : D.support.Finite) (f : α → E) :
    ∫ a, f a ∂D.toMeasure = ∑ a ∈ hfin.toFinset, (D a).toReal • f a := by
  rw [D.integral_toMeasure_eq_tsum_of_support_finite hfin f,
    D.tsum_smul_eq_sum_of_support_finite hfin f]

end BochnerIntegral

end PMF

namespace Matrix

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Domain-minimum and smallest positive rectangular singular values -/

section RectangularSingularValues
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The domain-minimum singular value $\sigma_{|n|}(A) = \sigma_{|n| - 1}(A)$ of a rectangular
matrix `A : Matrix m n 𝕜` (evaluating to `0` when `n` is empty). -/
noncomputable def minSingularValue (A : Matrix m n 𝕜) : ℝ :=
  A.toEuclideanLin.singularValues (Fintype.card n - 1)

/-- Definitional expansion of `Matrix.minSingularValue`. -/
theorem minSingularValue_def (A : Matrix m n 𝕜) :
    A.minSingularValue = A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rfl

/-- The domain-minimum singular value of the zero matrix is `0`. -/
@[simp, grind =]
theorem minSingularValue_zero : (0 : Matrix m n 𝕜).minSingularValue = 0 := by
  simp [minSingularValue_def]

/-- On an empty column index type `n`, `Matrix.minSingularValue` vanishes. -/
@[simp, grind =]
theorem minSingularValue_of_isEmpty [IsEmpty n] (A : Matrix m n 𝕜) : A.minSingularValue = 0 := by
  rw [minSingularValue_def]
  refine A.toEuclideanLin.singularValues_of_finrank_le ?_
  simp [finrank_euclideanSpace]

/-- `Matrix.minSingularValue` is unconditionally nonnegative. -/
theorem minSingularValue_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.minSingularValue :=
  A.toEuclideanLin.singularValues_nonneg _

/-- `Matrix.minSingularValue` bounds below every singular value at index `i < Fintype.card n`. -/
theorem minSingularValue_le_singularValues (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    A.minSingularValue ≤ A.toEuclideanLin.singularValues i :=
  A.toEuclideanLin.singularValues_antitone (Nat.le_sub_one_of_lt hi)

/-- `Matrix.minSingularValue` is at most the Euclidean spectral operator norm `‖A‖`. -/
theorem minSingularValue_le_opNorm (A : Matrix m n 𝕜) : A.minSingularValue ≤ ‖A‖ := by
  rw [l2_opNorm_eq_singularValues_zero]
  exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

/-- Strict positivity of `A.minSingularValue` characterizes nonemptiness of `n` together with
injectivity of `A.toEuclideanLin`. -/
theorem minSingularValue_pos_iff (A : Matrix m n 𝕜) :
    0 < A.minSingularValue ↔ Nonempty n ∧ Function.Injective A.toEuclideanLin := by
  rw [minSingularValue_def, LinearMap.injective_iff_forall_lt_finrank_singularValues_pos,
    finrank_euclideanSpace]
  constructor
  · intro hpos
    have hn : Nonempty n := by
      by_contra hne
      have : IsEmpty n := not_nonempty_iff.mp hne
      have h0 : A.toEuclideanLin.singularValues (Fintype.card n - 1) = 0 :=
        A.minSingularValue_of_isEmpty
      exact hpos.ne' h0
    exact ⟨hn, fun i hi ↦ hpos.trans_le (A.minSingularValue_le_singularValues hi)⟩
  · rintro ⟨hn, hall⟩
    exact hall (Fintype.card n - 1) (Nat.sub_lt Fintype.card_pos Nat.one_pos)

/-- **Global minimum-singular-value coercivity**: `σ_{|n|}(A) * ‖x‖ ≤ ‖A x‖` for every
`x : EuclideanSpace 𝕜 n`. -/
theorem minSingularValue_mul_norm_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.minSingularValue * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  exfalso
  apply hi
  have hlt : (i : ℕ) < Fintype.card n := by
    simpa [finrank_euclideanSpace] using i.isLt
  exact Nat.le_sub_one_of_lt hlt

/-- Squared form of global minimum-singular-value coercivity:
`σ_{|n|}(A)^2 * ‖x‖^2 ≤ ‖A x‖^2`. -/
theorem sq_minSingularValue_mul_norm_sq_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.minSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg A.minSingularValue_nonneg (norm_nonneg x))
    (A.minSingularValue_mul_norm_le x) 2

/-- The smallest positive singular value $\sigma_{\min}^+(A) = \sigma_{\mathrm{rank}(A) - 1}(A)$
of `A : Matrix m n 𝕜` (evaluating to `0` when `A = 0`). -/
noncomputable def minPosSingularValue (A : Matrix m n 𝕜) : ℝ :=
  A.toEuclideanLin.singularValues (A.rank - 1)

/-- Definitional expansion of `Matrix.minPosSingularValue`. -/
theorem minPosSingularValue_def (A : Matrix m n 𝕜) :
    A.minPosSingularValue = A.toEuclideanLin.singularValues (A.rank - 1) := by
  rfl

/-- The smallest positive singular value of the zero matrix is `0`. -/
@[simp, grind =]
theorem minPosSingularValue_zero : (0 : Matrix m n 𝕜).minPosSingularValue = 0 := by
  simp [minPosSingularValue_def]

/-- `Matrix.minPosSingularValue` is unconditionally nonnegative. -/
theorem minPosSingularValue_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.minPosSingularValue :=
  A.toEuclideanLin.singularValues_nonneg _

/-- `A.minPosSingularValue` is strictly positive if and only if `A ≠ 0`. -/
@[simp, grind =]
theorem minPosSingularValue_pos_iff {A : Matrix m n 𝕜} :
    0 < A.minPosSingularValue ↔ A ≠ 0 := by
  rw [minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin, ne_eq, ← Matrix.rank_eq_zero_iff]
  omega

/-- For any nonzero matrix `A`, `A.minPosSingularValue` is the least strictly positive singular
value of `A.toEuclideanLin`. -/
theorem isLeast_minPosSingularValue {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    IsLeast {s ∈ Set.range A.toEuclideanLin.singularValues | 0 < s} A.minPosSingularValue := by
  refine ⟨⟨⟨A.rank - 1, rfl⟩, minPosSingularValue_pos_iff.mpr hA⟩, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin] at hi
  exact A.toEuclideanLin.singularValues_antitone (Nat.le_sub_one_of_lt hi)

/-- When `A.toEuclideanLin` is injective, `A.minPosSingularValue` equals `A.minSingularValue`. -/
theorem minPosSingularValue_eq_minSingularValue_of_injective {A : Matrix m n 𝕜}
    (hinj : Function.Injective A.toEuclideanLin) :
    A.minPosSingularValue = A.minSingularValue := by
  rw [minPosSingularValue_def, minSingularValue_def, A.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]

/-- `A.minSingularValue` never exceeds `A.minPosSingularValue`. -/
theorem minSingularValue_le_minPosSingularValue (A : Matrix m n 𝕜) :
    A.minSingularValue ≤ A.minPosSingularValue := by
  refine A.toEuclideanLin.singularValues_antitone (Nat.sub_le_sub_right ?_ 1)
  rw [A.rank_eq_finrank_range_toEuclideanLin, ← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
  exact A.toEuclideanLin.finrank_range_le

/-- `A.minPosSingularValue` is at most the Euclidean spectral operator norm `‖A‖`. -/
theorem minPosSingularValue_le_opNorm (A : Matrix m n 𝕜) : A.minPosSingularValue ≤ ‖A‖ := by
  rw [l2_opNorm_eq_singularValues_zero]
  exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

/-- **Orthogonal-kernel coercivity**: for every `x ∈ (ker A.toEuclideanLin)ᗮ`,
`A.minPosSingularValue * ‖x‖ ≤ ‖A.toEuclideanLin x‖`. -/
theorem minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker (A : Matrix m n 𝕜)
    {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    A.minPosSingularValue * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hrank : 0 < A.rank := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hA)
    refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    have hge : A.rank ≤ (i : ℕ) := by
      change ¬ (i : ℕ) ≤ A.rank - 1 at hi
      omega
    have hσ0 : A.toEuclideanLin.singularValues i = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← A.rank_eq_finrank_range_toEuclideanLin]
      exact hge
    have hker : A.toEuclideanLin.rightSingularBasis i ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker, LinearMap.apply_rightSingularBasis_eq_zero_iff]
      exact hσ0
    rw [OrthonormalBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal _ _).mp hx _ hker

/-- Squared form of orthogonal-kernel coercivity: for `x ∈ (ker A.toEuclideanLin)ᗮ`,
`A.minPosSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2`. -/
theorem sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker (A : Matrix m n 𝕜)
    {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    A.minPosSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg A.minPosSingularValue_nonneg (norm_nonneg x))
    (A.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hx) 2

end RectangularSingularValues

/-! ### Admissible finite-support sketch laws, normalized Gram operator, and Rayleigh constant -/

section SketchLawCore
variable {m n ℓ : Type*} [Fintype m] [Fintype ℓ] [DecidableEq ℓ]

/-- An *admissible finite-support sketch law* `D : PMF (Matrix m ℓ ℝ)` for `A : Matrix m n ℝ`:
`D.support` is finite, `(Aᵀ * S).toEuclideanLin` is injective for every `S ∈ D.support`, and the
weighted second-moment matrix `∑ S ∈ support_finite.toFinset, (D S).toReal • (S * Sᵀ)` is positive
definite. -/
structure IsSketchLaw (A : Matrix m n ℝ) (D : PMF (Matrix m ℓ ℝ)) : Prop where
  /-- The support of the sketching distribution `D` is finite. -/
  support_finite : D.support.Finite
  /-- Every sketch `S` in the support produces a full-column-rank sketched transpose `Aᵀ * S`. -/
  transpose_mul_injective : ∀ S ∈ D.support, Function.Injective (Aᵀ * S).toEuclideanLin
  /-- The second-moment projector sum `E_{S ~ D}[S Sᵀ]` is positive definite. -/
  posDef_weighted_sum : (∑ S ∈ support_finite.toFinset, (D S).toReal • (S * Sᵀ)).PosDef

/-- Definitional expansion of `Matrix.IsSketchLaw`. -/
theorem isSketchLaw_def (A : Matrix m n ℝ) (D : PMF (Matrix m ℓ ℝ)) :
    A.IsSketchLaw D ↔
      ∃ hfin : D.support.Finite,
        (∀ S ∈ D.support, Function.Injective (Aᵀ * S).toEuclideanLin) ∧
        (∑ S ∈ hfin.toFinset, (D S).toReal • (S * Sᵀ)).PosDef :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Existential characterization of `Matrix.IsSketchLaw`. -/
@[simp]
theorem isSketchLaw_iff {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)} :
    A.IsSketchLaw D ↔
      ∃ hfin : D.support.Finite,
        (∀ S ∈ D.support, Function.Injective (Aᵀ * S).toEuclideanLin) ∧
        (∑ S ∈ hfin.toFinset, (D S).toReal • (S * Sᵀ)).PosDef :=
  A.isSketchLaw_def D

/-- If `m` is nonempty and `A.IsSketchLaw D`, then the sketch block width `ℓ` is nonempty. -/
theorem IsSketchLaw.nonempty_col [Nonempty m] {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) : Nonempty ℓ := by
  by_contra hℓ
  have : IsEmpty ℓ := not_nonempty_iff.mp hℓ
  have hzero : (∑ S ∈ hD.support_finite.toFinset, (D S).toReal • (S * Sᵀ)) = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hSS : S * Sᵀ = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    simp [hSS]
  have hpd := hD.posDef_weighted_sum
  rw [hzero] at hpd
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hdiag : (0 : ℝ) < (0 : Matrix m m ℝ) i₀ i₀ := hpd.diag_pos
  simp at hdiag

/-- Under `[Nonempty ℓ]`, every sketch `S ∈ D.support` of an admissible sketch law satisfies
`Aᵀ * S ≠ 0`. -/
theorem IsSketchLaw.transpose_mul_ne_zero [Nonempty ℓ] {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) {S : Matrix m ℓ ℝ} (hS : S ∈ D.support) : Aᵀ * S ≠ 0 := by
  intro h0
  obtain ⟨j⟩ := ‹Nonempty ℓ›
  let e : EuclideanSpace ℝ ℓ := EuclideanSpace.single j 1
  have he_ne : e ≠ 0 := by
    intro he0
    have h1 : (e.ofLp j : ℝ) = 0 := by simp [he0]
    simp [e] at h1
  have happ : (Aᵀ * S).toEuclideanLin e = (Aᵀ * S).toEuclideanLin 0 := by
    simp [h0]
  exact he_ne (hD.transpose_mul_injective S hS happ)

/-- Under `[Nonempty ℓ]`, admitting an admissible sketch law forces `A ≠ 0`. -/
theorem IsSketchLaw.matrix_ne_zero [Nonempty ℓ] {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) : A ≠ 0 := by
  obtain ⟨S, hS⟩ := D.support_nonempty
  intro hA0
  apply hD.transpose_mul_ne_zero hS
  simp [hA0]

end SketchLawCore

section SketchGramAndPosDef
variable {m n ℓ : Type*} [Fintype m] [Fintype n] [Fintype ℓ] [DecidableEq ℓ]

/-- Under `[Nonempty ℓ]`, every sketch `S ∈ D.support` of an admissible sketch law has strictly
positive Euclidean operator norm `0 < ‖Aᵀ * S‖`. -/
theorem IsSketchLaw.opNorm_transpose_mul_pos [Nonempty ℓ] {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hD : A.IsSketchLaw D) {S : Matrix m ℓ ℝ} (hS : S ∈ D.support) :
    0 < ‖Aᵀ * S‖ :=
  norm_pos_iff.mpr (hD.transpose_mul_ne_zero hS)

/-- The *normalized sketch Gram matrix*
$H(A, D) = \sum_S D(S)\,\|A^T S\|_{2 \to 2}^{-2}\, S S^T \in M_{m \times m}(\mathbb{R})$. -/
noncomputable def sketchGramMatrix (A : Matrix m n ℝ) (D : PMF (Matrix m ℓ ℝ)) : Matrix m m ℝ :=
  ∑' S, (D S).toReal • ((‖Aᵀ * S‖ ^ 2)⁻¹ • (S * Sᵀ))

/-- Definitional expansion of `Matrix.sketchGramMatrix`. -/
theorem sketchGramMatrix_def (A : Matrix m n ℝ) (D : PMF (Matrix m ℓ ℝ)) :
    A.sketchGramMatrix D = ∑' S, (D S).toReal • ((‖Aᵀ * S‖ ^ 2)⁻¹ • (S * Sᵀ)) := by
  rfl

/-- For finitely supported `D`, `A.sketchGramMatrix D` reduces to the finite sum over
`hfin.toFinset`. -/
theorem sketchGramMatrix_eq_sum (A : Matrix m n ℝ) {D : PMF (Matrix m ℓ ℝ)}
    (hfin : D.support.Finite) :
    A.sketchGramMatrix D =
      ∑ S ∈ hfin.toFinset, (D S).toReal • ((‖Aᵀ * S‖ ^ 2)⁻¹ • (S * Sᵀ)) :=
  D.tsum_smul_eq_sum_of_support_finite hfin _

/-- For finitely supported `D`, `A.sketchGramMatrix D` is positive semidefinite. -/
theorem posSemidef_sketchGramMatrix (A : Matrix m n ℝ) {D : PMF (Matrix m ℓ ℝ)}
    (hfin : D.support.Finite) : (A.sketchGramMatrix D).PosSemidef := by
  rw [A.sketchGramMatrix_eq_sum hfin]
  refine posSemidef_sum hfin.toFinset fun S _ ↦ ?_
  have hSS : (S * Sᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose S
  exact (hSS.smul (inv_nonneg.mpr (sq_nonneg ‖Aᵀ * S‖))).smul ENNReal.toReal_nonneg

/-- For finitely supported `D`, `A.sketchGramMatrix D` is symmetric. -/
theorem isSymm_sketchGramMatrix (A : Matrix m n ℝ) {D : PMF (Matrix m ℓ ℝ)}
    (hfin : D.support.Finite) : (A.sketchGramMatrix D).IsSymm :=
  isHermitian_iff_isSymm.mp (A.posSemidef_sketchGramMatrix hfin).isHermitian

/-- **Positive definiteness of `Matrix.sketchGramMatrix`**: for any admissible sketch law `hD`
(without any `A ≠ 0` or `Nonempty` assumption), `(A.sketchGramMatrix D).PosDef` holds. -/
theorem IsSketchLaw.posDef_sketchGramMatrix {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) : (A.sketchGramMatrix D).PosDef := by
  have hpsd : (A.sketchGramMatrix D).PosSemidef := A.posSemidef_sketchGramMatrix hD.support_finite
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx
  let _ : Nonempty m := ⟨i₀⟩
  let _ : Nonempty ℓ := hD.nonempty_col
  let F : Finset (Matrix m ℓ ℝ) := hD.support_finite.toFinset
  have hF : F.Nonempty := by simp [F]
  let c : ℝ := F.inf' hF fun S ↦ (‖Aᵀ * S‖ ^ 2)⁻¹
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro S hSF
    have hS : S ∈ D.support := hD.support_finite.mem_toFinset.mp hSF
    exact inv_pos.mpr (pow_pos (hD.opNorm_transpose_mul_pos hS) 2)
  have hquad_pos : 0 < star x ⬝ᵥ ((∑ S ∈ F, (D S).toReal • (S * Sᵀ)) *ᵥ x) :=
    hD.posDef_weighted_sum.dotProduct_mulVec_pos hx
  have hlower :
      c * (star x ⬝ᵥ ((∑ S ∈ F, (D S).toReal • (S * Sᵀ)) *ᵥ x)) ≤
        star x ⬝ᵥ ((A.sketchGramMatrix D) *ᵥ x) := by
    rw [A.sketchGramMatrix_eq_sum hD.support_finite]
    simp only [F, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hSF ↦ ?_
    have hSS_nonneg : 0 ≤ star x ⬝ᵥ ((S * Sᵀ) *ᵥ x) := by
      have hSS : (S * Sᵀ).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose S
      exact hSS.dotProduct_mulVec_nonneg x
    have hc_le : c ≤ (‖Aᵀ * S‖ ^ 2)⁻¹ := Finset.inf'_le _ hSF
    calc
      c * ((D S).toReal * (star x ⬝ᵥ ((S * Sᵀ) *ᵥ x)))
        = (D S).toReal * (c * (star x ⬝ᵥ ((S * Sᵀ) *ᵥ x))) := by ring
      _ ≤ (D S).toReal * ((‖Aᵀ * S‖ ^ 2)⁻¹ * (star x ⬝ᵥ ((S * Sᵀ) *ᵥ x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le hSS_nonneg)
          ENNReal.toReal_nonneg
  exact (mul_pos hc_pos hquad_pos).trans_le hlower

end SketchGramAndPosDef

section SqrtSketchGramMatrix
attribute [local instance 10] Classical.propDecidable
variable {m n ℓ : Type*} [Fintype m] [Fintype n] [Fintype ℓ] [DecidableEq ℓ]

section EuclideanSqrtSketchGram
variable [DecidableEq n]

/-- **Quadratic finite-sum identity for `CFC.sqrt (A.sketchGramMatrix D) * A`**:
`‖H^{1/2} A v‖^2 = ∑_{S ∈ supp(D)} D(S) * (‖Sᵀ A v‖^2 / ‖Aᵀ S‖^2)`. -/
theorem IsSketchLaw.norm_sqrt_sketchGramMatrix_mul_sq {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) (v : EuclideanSpace ℝ n) :
    ‖(CFC.sqrt (A.sketchGramMatrix D) * A).toEuclideanLin v‖ ^ 2 =
      ∑ S ∈ hD.support_finite.toFinset,
        (D S).toReal * (‖(Sᵀ * A).toEuclideanLin v‖ ^ 2 / ‖Aᵀ * S‖ ^ 2) := by
  set H := A.sketchGramMatrix D
  set R := CFC.sqrt H
  set y : EuclideanSpace ℝ m := A.toEuclideanLin v
  have hHpsd : H.PosSemidef := A.posSemidef_sketchGramMatrix hD.support_finite
  have hRR : Rᴴ * R = H := by
    have hRherm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
    rw [hRherm.eq]
    exact CFC.sqrt_mul_sqrt_self H hHpsd.nonneg
  have hRA : (R * A).toEuclideanLin v = R.toEuclideanLin y := by
    apply WithLp.ofLp_injective 2
    simp [y, Matrix.mulVec_mulVec]
  have hnormR : ‖R.toEuclideanLin y‖ ^ 2 = ⟪y, H.toEuclideanLin y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have hq := R.inner_toEuclideanLin_toEuclideanLin 1 y
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hRR] using hq
  rw [hRA, hnormR, show H = ∑ S ∈ hD.support_finite.toFinset,
      (D S).toReal • ((‖Aᵀ * S‖ ^ 2)⁻¹ • (S * Sᵀ)) from A.sketchGramMatrix_eq_sum hD.support_finite,
    map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    real_inner_smul_right, real_inner_smul_right]
  have hSS_inner : ⟪y, (S * Sᵀ).toEuclideanLin y⟫_ℝ = ‖(Sᵀ * A).toEuclideanLin v‖ ^ 2 := by
    have hSS_eq : (Sᵀ)ᴴ * (1 : Matrix ℓ ℓ ℝ) * Sᵀ = S * Sᵀ := by
      simp [conjTranspose_eq_transpose_of_trivial]
    have hq := (Sᵀ).inner_toEuclideanLin_toEuclideanLin 1 y
    rw [hSS_eq, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hq
    have hSA : (Sᵀ).toEuclideanLin y = (Sᵀ * A).toEuclideanLin v := by
      apply WithLp.ofLp_injective 2
      simp [y, Matrix.mulVec_mulVec]
    rw [← hq, hSA]
  rw [hSS_inner, div_eq_inv_mul]

/-- **Quadratic Bochner expectation identity for `CFC.sqrt (A.sketchGramMatrix D) * A`**:
`‖H^{1/2} A v‖^2 = ∫ S, ‖Sᵀ A v‖^2 / ‖Aᵀ S‖^2 ∂D.toMeasure`. -/
theorem IsSketchLaw.norm_sqrt_sketchGramMatrix_mul_sq_eq_integral {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hD : A.IsSketchLaw D) (v : EuclideanSpace ℝ n) :
    ‖(CFC.sqrt (A.sketchGramMatrix D) * A).toEuclideanLin v‖ ^ 2 =
      ∫ S, ‖(Sᵀ * A).toEuclideanLin v‖ ^ 2 / ‖Aᵀ * S‖ ^ 2 ∂D.toMeasure := by
  rw [hD.norm_sqrt_sketchGramMatrix_mul_sq v,
    D.integral_toMeasure_eq_sum_of_support_finite hD.support_finite]
  simp [smul_eq_mul]

/-- Left-multiplying `A` by `CFC.sqrt (A.sketchGramMatrix D)` preserves the Euclidean kernel. -/
theorem IsSketchLaw.ker_sqrt_sketchGramMatrix_mul {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) :
    LinearMap.ker (CFC.sqrt (A.sketchGramMatrix D) * A).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin := by
  set H := A.sketchGramMatrix D
  set R := CFC.sqrt H
  have hH : H.PosDef := hD.posDef_sketchGramMatrix
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    have hv0 : (R * A) *ᵥ v.ofLp = 0 := by
      simpa using congr_arg WithLp.ofLp hv
    apply WithLp.ofLp_injective 2
    have hrecover : (H⁻¹ * R) *ᵥ ((R * A) *ᵥ v.ofLp) = A *ᵥ v.ofLp := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc H⁻¹ R R, hRR,
        Matrix.nonsing_inv_mul H hdet, Matrix.one_mul]
    simpa [hv0] using hrecover.symm
  · intro hv
    have hv0 : A *ᵥ v.ofLp = 0 := by
      simpa using congr_arg WithLp.ofLp hv
    apply WithLp.ofLp_injective 2
    simp [hv0]

/-- `(CFC.sqrt (A.sketchGramMatrix D) * A).toEuclideanLin` is injective iff `A.toEuclideanLin` is
injective. -/
theorem IsSketchLaw.injective_sqrt_sketchGramMatrix_mul_iff {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hD : A.IsSketchLaw D) :
    Function.Injective (CFC.sqrt (A.sketchGramMatrix D) * A).toEuclideanLin ↔
      Function.Injective A.toEuclideanLin := by
  rw [← LinearMap.ker_eq_bot, hD.ker_sqrt_sketchGramMatrix_mul, LinearMap.ker_eq_bot]

end EuclideanSqrtSketchGram

/-- `CFC.sqrt (A.sketchGramMatrix D) * A` is nonzero if and only if `A` is nonzero. -/
theorem IsSketchLaw.sqrt_sketchGramMatrix_mul_ne_zero_iff {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hD : A.IsSketchLaw D) :
    CFC.sqrt (A.sketchGramMatrix D) * A ≠ 0 ↔ A ≠ 0 := by
  classical
  refine not_iff_not.mpr ?_
  rw [← Matrix.toEuclideanLin.map_eq_zero_iff, ← Matrix.toEuclideanLin.map_eq_zero_iff,
    ← LinearMap.ker_eq_top, ← LinearMap.ker_eq_top, hD.ker_sqrt_sketchGramMatrix_mul]

end SqrtSketchGramMatrix

section SketchRayleighMin
variable {m n ℓ : Type*} [Fintype m] [Fintype n] [Fintype ℓ] [DecidableEq ℓ]

/-- The *inner sketch Rayleigh constant*
$\Lambda_{\min}(A, D) = \inf\{\sigma_{|\ell|}(A^T S)^2 / \|A^T S\|_{2 \to 2}^2 :
S \in \mathrm{supp}(D),\, A^T S \ne 0\}$. -/
noncomputable def sketchRayleighMin (A : Matrix m n ℝ) (D : PMF (Matrix m ℓ ℝ)) : ℝ :=
  sInf ((fun S : Matrix m ℓ ℝ ↦ (Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2) ''
    {S ∈ D.support | Aᵀ * S ≠ 0})

/-- Definitional expansion of `Matrix.sketchRayleighMin`. -/
theorem sketchRayleighMin_def (A : Matrix m n ℝ) (D : PMF (Matrix m ℓ ℝ)) :
    A.sketchRayleighMin D =
      sInf ((fun S : Matrix m ℓ ℝ ↦ (Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2) ''
        {S ∈ D.support | Aᵀ * S ≠ 0}) := by
  rfl

/-- The normalized `ℓ × ℓ` inner Gram matrix `(‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)` is Hermitian. -/
theorem isHermitian_normalizedInnerGram (A : Matrix m n ℝ) (S : Matrix m ℓ ℝ) :
    ((‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)).IsHermitian := by
  have hgram : Sᵀ * A * Aᵀ * S = (Aᵀ * S)ᴴ * (Aᵀ * S) := by
    simp [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [hgram]
  exact ((posSemidef_conjTranspose_mul_self (Aᵀ * S)).smul (by positivity)).isHermitian

private lemma eigenvalues₀_normalizedInnerGram_apply (A : Matrix m n ℝ) (S : Matrix m ℓ ℝ)
    (hG : ((‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)).IsHermitian) (i : Fin (Fintype.card ℓ)) :
    hG.eigenvalues₀ i = (Aᵀ * S).toEuclideanLin.singularValues i ^ 2 / ‖Aᵀ * S‖ ^ 2 := by
  classical
  set M : Matrix n ℓ ℝ := Aᵀ * S
  set T : EuclideanSpace ℝ ℓ →ₗ[ℝ] EuclideanSpace ℝ n := M.toEuclideanLin
  have hℓ : Module.finrank ℝ (EuclideanSpace ℝ ℓ) = Fintype.card ℓ := finrank_euclideanSpace
  let w : OrthonormalBasis (Fin (Fintype.card ℓ)) ℝ (EuclideanSpace ℝ ℓ) :=
    T.rightSingularBasis.reindex (finCongr hℓ)
  let μ : Fin (Fintype.card ℓ) → ℝ := fun k ↦ (‖M‖ ^ 2)⁻¹ * T.singularValues k ^ 2
  have hμ : Antitone μ := fun j k hjk ↦
    mul_le_mul_of_nonneg_left (T.sq_singularValues_antitone hjk) (by positivity)
  have hgram : Sᵀ * A * Aᵀ * S = Mᴴ * M := by
    simp [M, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  have hcomp : (Mᴴ * M).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    ext x
    have hmul : (Mᴴ * M).toEuclideanLin x = (Mᴴ).toEuclideanLin (T x) := by
      apply WithLp.ofLp_injective 2
      simp [T, Matrix.mulVec_mulVec]
    rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hw (k : Fin (Fintype.card ℓ)) :
      (((‖M‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)).toEuclideanLin) (w k) = (μ k : ℝ) • w k := by
    rw [hgram, map_smul, LinearMap.smul_apply, hcomp]
    have hk_val : (((finCongr hℓ).symm k : Fin (Module.finrank ℝ (EuclideanSpace ℝ ℓ))) : ℕ) = k :=
      rfl
    have heig := T.adjoint_comp_self_rightSingularBasis ((finCongr hℓ).symm k)
    simp only [w, μ, OrthonormalBasis.reindex_apply]
    rw [heig, hk_val, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
  have hSymm : (((‖M‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)).toEuclideanLin).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hG
  have heq : hG.eigenvalues₀ = μ := hSymm.eigenvalues_eq_of_eigenbasis hℓ w.toBasis hμ hw
  rw [congr_fun heq i]
  simp [μ, M, T, div_eq_inv_mul]

/-- For `[Nonempty ℓ]`, `(Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2` equals the smallest sorted
eigenvalue `eigenvalues₀ ⟨Fintype.card ℓ - 1, _⟩` of `(‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)`. -/
theorem eigenvalues₀_normalizedInnerGram_last [Nonempty ℓ] (A : Matrix m n ℝ) (S : Matrix m ℓ ℝ)
    (hG : ((‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)).IsHermitian :=
      A.isHermitian_normalizedInnerGram S) :
    hG.eigenvalues₀ ⟨Fintype.card ℓ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2 := by
  rw [eigenvalues₀_normalizedInnerGram_apply, minSingularValue_def]

/-- For `[Nonempty ℓ]`, `(Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2` is the least element of the
real spectrum of the symmetric `ℓ × ℓ` matrix `(‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)`. -/
theorem isLeast_spectrum_normalizedInnerGram [Nonempty ℓ] (A : Matrix m n ℝ) (S : Matrix m ℓ ℝ) :
    IsLeast (spectrum ℝ ((‖Aᵀ * S‖ ^ 2)⁻¹ • (Sᵀ * A * Aᵀ * S)))
      ((Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2) := by
  let hG := A.isHermitian_normalizedInnerGram S
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ℓ))
  let k_last : Fin (Fintype.card ℓ) :=
    ⟨Fintype.card ℓ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← A.eigenvalues₀_normalizedInnerGram_last S hG, hG.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e k_last, ?_⟩, ?_⟩
  · simp [IsHermitian.eigenvalues, e, k_last]
  · rintro _ ⟨j, rfl⟩
    have hj_le : e.symm j ≤ k_last := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_sub_one_of_lt (e.symm j).isLt
    exact hG.eigenvalues₀_antitone hj_le

/-- Under `[Nonempty ℓ]`, any admissible sketch law has `0 < A.sketchRayleighMin D`. -/
theorem IsSketchLaw.sketchRayleighMin_pos [Nonempty ℓ] {A : Matrix m n ℝ} {D : PMF (Matrix m ℓ ℝ)}
    (hD : A.IsSketchLaw D) : 0 < A.sketchRayleighMin D := by
  let U : Set (Matrix m ℓ ℝ) := {S ∈ D.support | Aᵀ * S ≠ 0}
  let f : Matrix m ℓ ℝ → ℝ := fun S ↦ (Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2
  have hU_fin : (f '' U).Finite := (hD.support_finite.subset (Set.sep_subset _ _)).image f
  obtain ⟨S₀, hS₀⟩ := D.support_nonempty
  have hU_ne : (f '' U).Nonempty := ⟨f S₀, ⟨S₀, ⟨hS₀, hD.transpose_mul_ne_zero hS₀⟩, rfl⟩⟩
  rw [sketchRayleighMin_def, hU_fin.lt_csInf_iff hU_ne]
  rintro _ ⟨S, ⟨hS_supp, hS_ne⟩, rfl⟩
  have hσ_pos : 0 < (Aᵀ * S).minSingularValue :=
    ((Aᵀ * S).minSingularValue_pos_iff).mpr ⟨‹Nonempty ℓ›, hD.transpose_mul_injective S hS_supp⟩
  have hnorm_pos : 0 < ‖Aᵀ * S‖ := norm_pos_iff.mpr hS_ne
  exact div_pos (pow_pos hσ_pos 2) (pow_pos hnorm_pos 2)

/-- Under `[Nonempty ℓ]`, any admissible sketch law has `A.sketchRayleighMin D ≤ 1`. -/
theorem IsSketchLaw.sketchRayleighMin_le_one [Nonempty ℓ] {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hD : A.IsSketchLaw D) : A.sketchRayleighMin D ≤ 1 := by
  let U : Set (Matrix m ℓ ℝ) := {S ∈ D.support | Aᵀ * S ≠ 0}
  let f : Matrix m ℓ ℝ → ℝ := fun S ↦ (Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2
  have hbdd : BddBelow (f '' U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S, -, rfl⟩
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨S₀, hS₀⟩ := D.support_nonempty
  have hmem : f S₀ ∈ f '' U := ⟨S₀, ⟨hS₀, hD.transpose_mul_ne_zero hS₀⟩, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  have hle : (Aᵀ * S₀).minSingularValue ^ 2 ≤ ‖Aᵀ * S₀‖ ^ 2 :=
    pow_le_pow_left₀ (Aᵀ * S₀).minSingularValue_nonneg (Aᵀ * S₀).minSingularValue_le_opNorm 2
  exact div_le_one_of_le₀ hle (sq_nonneg _)

/-- **Lower Rayleigh energy bound**: for `S ∈ D.support` under `[Nonempty ℓ]`,
`A.sketchRayleighMin D * ‖u‖^2 ≤ ‖(Aᵀ * S) u‖^2 / ‖Aᵀ * S‖^2`. -/
theorem IsSketchLaw.sketchRayleighMin_mul_norm_sq_le [Nonempty ℓ] {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hD : A.IsSketchLaw D) {S : Matrix m ℓ ℝ} (hS : S ∈ D.support)
    (u : EuclideanSpace ℝ ℓ) :
    A.sketchRayleighMin D * ‖u‖ ^ 2 ≤ ‖(Aᵀ * S).toEuclideanLin u‖ ^ 2 / ‖Aᵀ * S‖ ^ 2 := by
  let U : Set (Matrix m ℓ ℝ) := {S' ∈ D.support | Aᵀ * S' ≠ 0}
  let f : Matrix m ℓ ℝ → ℝ := fun S' ↦ (Aᵀ * S').minSingularValue ^ 2 / ‖Aᵀ * S'‖ ^ 2
  have hbdd : BddBelow (f '' U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S', -, rfl⟩
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmem : f S ∈ f '' U := ⟨S, ⟨hS, hD.transpose_mul_ne_zero hS⟩, rfl⟩
  calc
    A.sketchRayleighMin D * ‖u‖ ^ 2
      ≤ f S * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (csInf_le hbdd hmem) (sq_nonneg ‖u‖)
    _ = ((Aᵀ * S).minSingularValue ^ 2 * ‖u‖ ^ 2) / ‖Aᵀ * S‖ ^ 2 := by
      simp [f, mul_div_right_comm]
    _ ≤ ‖(Aᵀ * S).toEuclideanLin u‖ ^ 2 / ‖Aᵀ * S‖ ^ 2 :=
      div_le_div_of_nonneg_right ((Aᵀ * S).sq_minSingularValue_mul_norm_sq_le u) (sq_nonneg _)

/-- **Unconditional upper Rayleigh energy bound**: for every `A`, `S`, and `u`,
`‖(Aᵀ * S).toEuclideanLin u‖ ^ 2 / ‖Aᵀ * S‖ ^ 2 ≤ ‖u‖ ^ 2`. -/
theorem div_opNorm_sq_le_norm_sq (A : Matrix m n ℝ) (S : Matrix m ℓ ℝ) (u : EuclideanSpace ℝ ℓ) :
    ‖(Aᵀ * S).toEuclideanLin u‖ ^ 2 / ‖Aᵀ * S‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rcases eq_or_ne ‖Aᵀ * S‖ 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < ‖Aᵀ * S‖ ^ 2 := sq_pos_of_ne_zero hne
    rw [div_le_iff₀ hpos, mul_comm (‖u‖ ^ 2), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Aᵀ * S).l2_opNorm_mulVec u) 2

/-- When `Fintype.card ℓ = 1`, every admissible sketch law satisfies
`A.sketchRayleighMin D = 1`. -/
theorem IsSketchLaw.sketchRayleighMin_eq_one_of_card_eq_one {A : Matrix m n ℝ}
    {D : PMF (Matrix m ℓ ℝ)} (hℓ : Fintype.card ℓ = 1) (hD : A.IsSketchLaw D) :
    A.sketchRayleighMin D = 1 := by
  let _ : Nonempty ℓ := Fintype.card_pos_iff.mp (by omega)
  let U : Set (Matrix m ℓ ℝ) := {S ∈ D.support | Aᵀ * S ≠ 0}
  obtain ⟨S₀, hS₀⟩ := D.support_nonempty
  have hU_ne : U.Nonempty := ⟨S₀, hS₀, hD.transpose_mul_ne_zero hS₀⟩
  have hconst :
      (fun S : Matrix m ℓ ℝ ↦ (Aᵀ * S).minSingularValue ^ 2 / ‖Aᵀ * S‖ ^ 2) '' U = {1} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, ⟨-, hS_ne⟩, rfl⟩
      have hmin : (Aᵀ * S).minSingularValue = ‖Aᵀ * S‖ := by
        rw [minSingularValue_def, hℓ, Nat.sub_self, l2_opNorm_eq_singularValues_zero]
      have hsq_ne : ‖Aᵀ * S‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hS_ne)
      rw [hmin, div_self hsq_ne]
    · rintro rfl
      obtain ⟨S, hSU⟩ := hU_ne
      refine ⟨S, hSU, ?_⟩
      have hmin : (Aᵀ * S).minSingularValue = ‖Aᵀ * S‖ := by
        rw [minSingularValue_def, hℓ, Nat.sub_self, l2_opNorm_eq_singularValues_zero]
      rw [hmin, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hSU.2))]
  rw [sketchRayleighMin_def, hconst, csInf_singleton]

end SketchRayleighMin

/-! ### Non-vacuity and separation witnesses on `Matrix (Fin 2) (Fin 2) ℝ` -/

section FinTwoWitnesses

/-- Concrete `[Nontrivial]` non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: for `A = 1` and
`D = PMF.pure 1`, `A.IsSketchLaw D` holds, `A.sketchGramMatrix D = 1` is positive definite, and
`A.sketchRayleighMin D = 1`. -/
theorem isSketchLaw_one_pure_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : PMF (Matrix (Fin 2) (Fin 2) ℝ) := PMF.pure 1
    A.IsSketchLaw D ∧
      (A.sketchGramMatrix D).PosDef ∧
      A.sketchGramMatrix D = 1 ∧
      A.sketchRayleighMin D = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : PMF (Matrix (Fin 2) (Fin 2) ℝ) := PMF.pure 1
  have hfin : D.support.Finite := by simp [D]
  have htoFin : hfin.toFinset = {1} := by
    ext S
    simp [D]
  have hD : A.IsSketchLaw D := by
    refine ⟨hfin, ?_, ?_⟩
    · intro S hS
      have hS1 : S = 1 := by simpa [D] using hS
      subst hS1
      simpa [A, toEuclideanLin] using Function.injective_id
    · rw [htoFin, Finset.sum_singleton]
      simpa [D] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  have hgram : A.sketchGramMatrix D = 1 := by
    rw [A.sketchGramMatrix_eq_sum hfin, htoFin, Finset.sum_singleton]
    simp [A, D]
  have hmin1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue = 1 := by
    have hinv := l2_opNorm_inv_eq_inv_singularValues_pred
      (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ))
    rw [inv_one, norm_one] at hinv
    have hinv' : ((1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue)⁻¹ = 1 := by
      simpa [minSingularValue_def] using hinv.symm
    exact inv_eq_one.mp hinv'
  have hray : A.sketchRayleighMin D = 1 := by
    have hset : {S ∈ D.support | Aᵀ * S ≠ 0} = {(1 : Matrix (Fin 2) (Fin 2) ℝ)} := by
      ext S
      simp +contextual [A, D]
    rw [sketchRayleighMin_def, hset, Set.image_singleton, csInf_singleton]
    simp [A, hmin1]
  exact ⟨hD, hD.posDef_sketchGramMatrix, hgram, hray⟩

/-- Concrete `[Nontrivial]` negative witnesses on `Matrix (Fin 2) (Fin 2) ℝ`: neither the zero
matrix with `PMF.pure 1` nor the identity matrix with `PMF.pure 0` satisfies `IsSketchLaw`. -/
theorem not_isSketchLaw_zero_fin_two :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSketchLaw (PMF.pure (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSketchLaw (PMF.pure (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨fun h ↦ h.matrix_ne_zero rfl, fun h ↦ ?_⟩
  have h0_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ (PMF.pure 0).support := by simp
  exact h.transpose_mul_ne_zero h0_mem (by simp)

end FinTwoWitnesses

end Matrix
