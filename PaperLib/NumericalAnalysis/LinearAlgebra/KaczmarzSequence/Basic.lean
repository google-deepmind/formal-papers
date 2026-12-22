module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Matrix.PosDef

/-!
# Kaczmarz Update Sequences, Convex Relaxation, and Spanning Randomized Kaczmarz

For consistent linear systems over `ℝ`, this module develops the Euclidean affine operator calculus
of single-row, relaxed, sequential, and spanning-subset randomized Kaczmarz updates:

1. **Single-row Euclidean projection and relaxed Kaczmarz steps** (`Matrix.kaczmarzProjLin`,
   `Matrix.kaczmarzAffineOffset`, `Matrix.relaxedKaczmarzStep`): linear orthogonal projection
   `I - (a ⬝ᵥ a)⁻¹ a aᵀ`, affine offset, symmetry and idempotence, exact norm-squared reduction,
   and the obtuse-triangle inequality `‖xNext - x_star‖ ^ 2 + ‖xNext - x‖ ^ 2 ≤ ‖x - x_star‖ ^ 2`
   for relaxation parameters `α ∈ [0, 1]`.
2. **Finite Kaczmarz sequences and convex relaxation** (`Matrix.kaczmarzSeqApply`,
   `Matrix.kaczmarzSeqLinear`, `Matrix.kaczmarzSeqOffset`, `Matrix.rowSpanSubmodule`,
   `Matrix.relaxedKaczmarzSeqApply`): affine decomposition `T_R v + v_R`, invariance of
   `rowSpanSubmodule M R`, orthogonal-complement fixity, global nonexpansiveness, and convex-hull
   reduction bounding any relaxed Kaczmarz sequence by a full-step subsequence.
3. **Spanning-subset randomized Kaczmarz contraction** (`Matrix.normalizedRowGram`,
   `Matrix.posDef_normalizedRowGram_of_span_eq_top`,
   `Matrix.exists_rk_contraction_const_of_span_eq_top`): positive definiteness of the probability-
   weighted normalized row Gram matrix on any spanning subset `S` and strict expected squared-error
   contraction.

## Main declarations

- `Matrix.kaczmarzProjLin`, `Matrix.kaczmarzAffineOffset`, `Matrix.kaczmarzStep_toLp`,
  `Matrix.norm_kaczmarzProjLin_le`, `Matrix.relaxedKaczmarzStep`,
  `Matrix.norm_sq_relaxedKaczmarzStep_sub_add_le`.
- `Matrix.kaczmarzSeqApply`, `Matrix.kaczmarzSeqLinear`, `Matrix.kaczmarzSeqOffset`,
  `Matrix.rowSpanSubmodule`, `Matrix.kaczmarzSeqApply_eq_add`,
  `Matrix.kaczmarzSeqOffset_mem_rowSpanSubmodule`, `Matrix.kaczmarzSeqLinear_mem_rowSpanSubmodule`,
  `Matrix.kaczmarzSeqLinear_eq_self_of_mem_orthogonal`, `Matrix.norm_kaczmarzSeqLinear_le`,
  `Matrix.relaxedKaczmarzSeqApply`, `Matrix.exists_sublist_norm_relaxedKaczmarzSeqApply_le`.
- `Matrix.normalizedRowGram`, `Matrix.posDef_normalizedRowGram_of_span_eq_top`,
  `Matrix.exists_rk_contraction_const_of_span_eq_top`.

## References

* Erin George, Yotam Yaniv, Deanna Needell, *Multi-Randomized Kaczmarz for Latent Class
  Regression*, arXiv:2212.03962 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Single-Row Euclidean Projection Operator & Relaxed Kaczmarz Steps -/

section SingleRowEuclidean

variable {n : Type*} [Fintype n]

private lemma inner_toLp_left (a : n → ℝ) (v : EuclideanSpace ℝ n) :
    ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_self_toLp (a : n → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_left]

/-- Orthogonal projection linear operator `v ↦ v - ((a ⬝ᵥ v) / (a ⬝ᵥ a)) • a` on
`EuclideanSpace ℝ n`. -/
noncomputable def kaczmarzProjLin (a : n → ℝ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun v := v - ((a ⬝ᵥ v.ofLp) / (a ⬝ᵥ a)) • WithLp.toLp 2 a
  map_add' u v := by
    simp only [WithLp.ofLp_add, dotProduct_add, add_div, add_smul]
    abel
  map_smul' c v := by
    simp only [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc, smul_sub,
      smul_smul, RingHom.id_apply]

/-- Definitional formula for `Matrix.kaczmarzProjLin`. -/
theorem kaczmarzProjLin_def (a : n → ℝ) (v : EuclideanSpace ℝ n) :
    kaczmarzProjLin a v = v - ((a ⬝ᵥ v.ofLp) / (a ⬝ᵥ a)) • WithLp.toLp 2 a :=
  rfl

/-- Application simplification for `Matrix.kaczmarzProjLin`. -/
@[simp, grind =]
theorem kaczmarzProjLin_apply (a : n → ℝ) (v : EuclideanSpace ℝ n) :
    (kaczmarzProjLin a v).ofLp = v.ofLp - ((a ⬝ᵥ v.ofLp) / (a ⬝ᵥ a)) • a :=
  rfl

/-- At `a = 0`, `Matrix.kaczmarzProjLin 0` is the identity operator. -/
@[simp, grind =]
theorem kaczmarzProjLin_zero : kaczmarzProjLin (0 : n → ℝ) = LinearMap.id := by
  ext v i; simp

/-- When `a ≠ 0`, `kaczmarzProjLin a` annihilates `WithLp.toLp 2 a`. -/
theorem kaczmarzProjLin_self {a : n → ℝ} (ha : a ≠ 0) :
    kaczmarzProjLin a (WithLp.toLp 2 a) = 0 := by
  have haa : a ⬝ᵥ a ≠ 0 := dotProduct_self_ne_zero_iff.mpr ha
  rw [kaczmarzProjLin_def, WithLp.ofLp_toLp, div_self haa, one_smul, sub_self]

/-- Vectors orthogonal to `a` are fixed by `kaczmarzProjLin a`. -/
theorem kaczmarzProjLin_of_dotProduct_eq_zero {a : n → ℝ} {v : EuclideanSpace ℝ n}
    (hv : a ⬝ᵥ v.ofLp = 0) : kaczmarzProjLin a v = v := by
  simp [kaczmarzProjLin_def, hv]

/-- When `a ≠ 0`, `a` is orthogonal to `kaczmarzProjLin a v`. -/
theorem dotProduct_kaczmarzProjLin {a : n → ℝ} (ha : a ≠ 0) (v : EuclideanSpace ℝ n) :
    a ⬝ᵥ (kaczmarzProjLin a v).ofLp = 0 := by
  have haa : a ⬝ᵥ a ≠ 0 := dotProduct_self_ne_zero_iff.mpr ha
  rw [kaczmarzProjLin_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ haa, sub_self]

/-- `kaczmarzProjLin a` is idempotent for every `a : n → ℝ`. -/
@[simp, grind =]
theorem kaczmarzProjLin_idem (a : n → ℝ) (v : EuclideanSpace ℝ n) :
    kaczmarzProjLin a (kaczmarzProjLin a v) = kaczmarzProjLin a v := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact kaczmarzProjLin_of_dotProduct_eq_zero (dotProduct_kaczmarzProjLin ha v)

/-- `kaczmarzProjLin a` is symmetric with respect to the Euclidean inner product. -/
theorem kaczmarzProjLin_isSymmetric (a : n → ℝ) :
    (kaczmarzProjLin a).IsSymmetric := fun u v ↦ by
  have h1 : ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ v.ofLp := inner_toLp_left a v
  have h2 : ⟪u, WithLp.toLp 2 a⟫_ℝ = a ⬝ᵥ u.ofLp := by
    rw [real_inner_comm, inner_toLp_left]
  simp only [kaczmarzProjLin_def, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, h1, h2]
  ring

/-- Pythagorean norm-squared identity for `kaczmarzProjLin a` when `a ≠ 0`:
`‖kaczmarzProjLin a v‖ ^ 2 = ‖v‖ ^ 2 - (a ⬝ᵥ v.ofLp) ^ 2 / (a ⬝ᵥ a)`. -/
theorem norm_kaczmarzProjLin_sq_eq {a : n → ℝ} (ha : a ≠ 0) (v : EuclideanSpace ℝ n) :
    ‖kaczmarzProjLin a v‖ ^ 2 = ‖v‖ ^ 2 - (a ⬝ᵥ v.ofLp) ^ 2 / (a ⬝ᵥ a) := by
  have haa : a ⬝ᵥ a ≠ 0 := dotProduct_self_ne_zero_iff.mpr ha
  set c : ℝ := (a ⬝ᵥ v.ofLp) / (a ⬝ᵥ a)
  have horth : ⟪kaczmarzProjLin a v, c • WithLp.toLp 2 a⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, inner_toLp_left,
      dotProduct_kaczmarzProjLin ha v, mul_zero]
  have hsplit : v = kaczmarzProjLin a v + c • WithLp.toLp 2 a := by
    rw [kaczmarzProjLin_def]; abel
  have hpyth : ‖v‖ ^ 2 = ‖kaczmarzProjLin a v‖ ^ 2 + ‖c • WithLp.toLp 2 a‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hstep : ‖c • WithLp.toLp 2 a‖ ^ 2 = (a ⬝ᵥ v.ofLp) ^ 2 / (a ⬝ᵥ a) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_self_toLp]
    simp only [c]; field_simp [haa]
  linarith

/-- `kaczmarzProjLin a` is unconditionally nonexpansive: `‖kaczmarzProjLin a v‖ ≤ ‖v‖`. -/
theorem norm_kaczmarzProjLin_le (a : n → ℝ) (v : EuclideanSpace ℝ n) :
    ‖kaczmarzProjLin a v‖ ≤ ‖v‖ := by
  by_cases ha : a = 0
  · subst ha; simp
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_kaczmarzProjLin_sq_eq ha v]
    have haa : 0 ≤ a ⬝ᵥ a := by simpa using dotProduct_star_self_nonneg a
    exact sub_le_self _ (div_nonneg (sq_nonneg _) haa)

/-- Affine Kaczmarz translation vector `(b / (a ⬝ᵥ a)) • WithLp.toLp 2 a`. -/
noncomputable def kaczmarzAffineOffset (a : n → ℝ) (b : ℝ) : EuclideanSpace ℝ n :=
  (b / (a ⬝ᵥ a)) • WithLp.toLp 2 a

/-- Definitional formula for `Matrix.kaczmarzAffineOffset`. -/
theorem kaczmarzAffineOffset_def (a : n → ℝ) (b : ℝ) :
    kaczmarzAffineOffset a b = (b / (a ⬝ᵥ a)) • WithLp.toLp 2 a :=
  rfl

/-- At `a = 0`, `Matrix.kaczmarzAffineOffset 0 b = 0`. -/
@[simp, grind =]
theorem kaczmarzAffineOffset_zero_left (b : ℝ) :
    kaczmarzAffineOffset (0 : n → ℝ) b = 0 := by
  simp [kaczmarzAffineOffset_def]

/-- At `b = 0`, `Matrix.kaczmarzAffineOffset a 0 = 0`. -/
@[simp, grind =]
theorem kaczmarzAffineOffset_zero_right (a : n → ℝ) :
    kaczmarzAffineOffset a 0 = 0 := by
  simp [kaczmarzAffineOffset_def]

/-- Affine decomposition of a single-row Kaczmarz step on `EuclideanSpace ℝ n`. -/
theorem kaczmarzStep_toLp (a : n → ℝ) (b : ℝ) (v : EuclideanSpace ℝ n) :
    WithLp.toLp 2 (kaczmarzStep a b v.ofLp) =
      kaczmarzProjLin a v + kaczmarzAffineOffset a b := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [kaczmarzStep_def, kaczmarzProjLin_apply, kaczmarzAffineOffset_def,
    sub_div, sub_smul]
  ring

/-- Euclidean norm of `kaczmarzAffineOffset a b` when `a ≠ 0`. -/
theorem norm_kaczmarzAffineOffset {a : n → ℝ} (ha : a ≠ 0) (b : ℝ) :
    ‖kaczmarzAffineOffset a b‖ = |b| / ‖WithLp.toLp 2 a‖ := by
  have ha_norm : ‖WithLp.toLp 2 a‖ ≠ 0 := by
    rw [ne_eq, norm_eq_zero]
    intro h0
    exact ha (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have ha_sq : |a ⬝ᵥ a| = ‖WithLp.toLp 2 a‖ ^ 2 := by
    rw [← inner_self_toLp, abs_of_nonneg (sq_nonneg ‖WithLp.toLp 2 a‖)]
  rw [kaczmarzAffineOffset_def, norm_smul, Real.norm_eq_abs, abs_div, ha_sq, sq,
    div_mul_eq_mul_div, mul_div_mul_right _ _ ha_norm]

/-- Relaxed Kaczmarz step `(1 - α) • v + α • kaczmarzStep a b v` on `EuclideanSpace ℝ n`. -/
noncomputable def relaxedKaczmarzStep (α : ℝ) (a : n → ℝ) (b : ℝ) (v : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  (1 - α) • v + α • WithLp.toLp 2 (kaczmarzStep a b v.ofLp)

/-- Definitional formula for `Matrix.relaxedKaczmarzStep`. -/
theorem relaxedKaczmarzStep_def (α : ℝ) (a : n → ℝ) (b : ℝ) (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzStep α a b v = (1 - α) • v + α • WithLp.toLp 2 (kaczmarzStep a b v.ofLp) :=
  rfl

/-- At `α = 0`, `Matrix.relaxedKaczmarzStep` is the identity. -/
@[simp, grind =]
theorem relaxedKaczmarzStep_zero (a : n → ℝ) (b : ℝ) (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzStep 0 a b v = v := by
  simp [relaxedKaczmarzStep_def]

/-- At `α = 1`, `Matrix.relaxedKaczmarzStep` reduces to the full Kaczmarz step. -/
@[simp, grind =]
theorem relaxedKaczmarzStep_one (a : n → ℝ) (b : ℝ) (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzStep 1 a b v = WithLp.toLp 2 (kaczmarzStep a b v.ofLp) := by
  simp [relaxedKaczmarzStep_def]

/-- Explicit displacement formula for `Matrix.relaxedKaczmarzStep`. -/
theorem relaxedKaczmarzStep_eq_sub_smul (α : ℝ) (a : n → ℝ) (b : ℝ)
    (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzStep α a b v =
      v - (α * ((a ⬝ᵥ v.ofLp - b) / (a ⬝ᵥ a))) • WithLp.toLp 2 a := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [relaxedKaczmarzStep_def, kaczmarzStep_def]
  ring

/-- **Obtuse-triangle / Pythagorean step-reduction inequality**: for any relaxation parameter
`α ∈ [0, 1]`, nonzero row `a`, and solution `x_star` with `a ⬝ᵥ x_star.ofLp = b`,
`‖vNext - x_star‖ ^ 2 + ‖vNext - v‖ ^ 2 ≤ ‖v - x_star‖ ^ 2`. -/
theorem norm_sq_relaxedKaczmarzStep_sub_add_le {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {a : n → ℝ} (ha : a ≠ 0) {b : ℝ} {v x_star : EuclideanSpace ℝ n}
    (hx_star : a ⬝ᵥ x_star.ofLp = b) :
    ‖relaxedKaczmarzStep α a b v - x_star‖ ^ 2 +
        ‖relaxedKaczmarzStep α a b v - v‖ ^ 2 ≤
      ‖v - x_star‖ ^ 2 := by
  set xFull : EuclideanSpace ℝ n := WithLp.toLp 2 (kaczmarzStep a b v.ofLp)
  set vNext : EuclideanSpace ℝ n := relaxedKaczmarzStep α a b v
  have horth_full : ⟪xFull - x_star, v - xFull⟫_ℝ = 0 := by
    have haa : a ⬝ᵥ a ≠ 0 := dotProduct_self_ne_zero_iff.mpr ha
    have ha_orth : a ⬝ᵥ (xFull - x_star).ofLp = 0 := by
      simpa [xFull] using dotProduct_kaczmarzStep_sub_eq_zero haa hx_star
    have hv_sub : v - xFull = ((a ⬝ᵥ v.ofLp - b) / (a ⬝ᵥ a)) • WithLp.toLp 2 a := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [xFull, kaczmarzStep_def]
    rw [hv_sub, real_inner_smul_right, real_inner_comm, inner_toLp_left, ha_orth, mul_zero]
  have hv_split : v - x_star = (xFull - x_star) + (v - xFull) := by abel
  have hpyth_full : ‖v - x_star‖ ^ 2 = ‖xFull - x_star‖ ^ 2 + ‖v - xFull‖ ^ 2 := by
    conv_lhs => rw [hv_split]
    rw [norm_add_sq_real, horth_full, mul_zero, add_zero]
  have hnext_split : vNext - x_star = (xFull - x_star) + (1 - α) • (v - xFull) := by
    simp only [vNext, relaxedKaczmarzStep_def, xFull]
    rw [sub_eq_add_neg, add_assoc]
    conv_lhs => rw [show (1 - α) • v + (α • xFull + -x_star) =
        (xFull - x_star) + (1 - α) • (v - xFull) by module]
  have horth_next : ⟪xFull - x_star, (1 - α) • (v - xFull)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, horth_full, mul_zero]
  have hpyth_next :
      ‖vNext - x_star‖ ^ 2 = ‖xFull - x_star‖ ^ 2 + (1 - α) ^ 2 * ‖v - xFull‖ ^ 2 := by
    rw [hnext_split, norm_add_sq_real, horth_next, mul_zero, add_zero,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hstep : vNext - v = (-α) • (v - xFull) := by
    simp only [vNext, relaxedKaczmarzStep_def, xFull]
    module
  have hnorm_step : ‖vNext - v‖ ^ 2 = α ^ 2 * ‖v - xFull‖ ^ 2 := by
    rw [hstep, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [hpyth_next, hnorm_step, hpyth_full]
  have hcoeff : (1 - α) ^ 2 + α ^ 2 ≤ 1 := by
    nlinarith [hα.1, hα.2]
  nlinarith [sq_nonneg ‖v - xFull‖]

/-- Monotone error bound for a relaxed Kaczmarz step with `α ∈ [0, 1]`. -/
theorem norm_relaxedKaczmarzStep_sub_le {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {a : n → ℝ} (ha : a ≠ 0) {b : ℝ} {v x_star : EuclideanSpace ℝ n}
    (hx_star : a ⬝ᵥ x_star.ofLp = b) :
    ‖relaxedKaczmarzStep α a b v - x_star‖ ≤ ‖v - x_star‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sq_relaxedKaczmarzStep_sub_add_le hα ha (v := v) hx_star
  linarith [sq_nonneg ‖relaxedKaczmarzStep α a b v - v‖]

end SingleRowEuclidean

/-! ### 2. Finite Kaczmarz Update Sequences & Convex Relaxation -/

section SequenceSubspace

variable {m n : Type*}

/-- Subspace spanned by the rows of `M` indexed by `R : List m`. -/
def rowSpanSubmodule (M : Matrix m n ℝ) (R : List m) : Submodule ℝ (EuclideanSpace ℝ n) :=
  Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) '' {ℓ | ℓ ∈ R})

/-- Definitional formula for `Matrix.rowSpanSubmodule`. -/
theorem rowSpanSubmodule_def (M : Matrix m n ℝ) (R : List m) :
    rowSpanSubmodule M R = Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) '' {ℓ | ℓ ∈ R}) :=
  rfl

@[simp, grind =]
theorem rowSpanSubmodule_nil (M : Matrix m n ℝ) : rowSpanSubmodule M [] = ⊥ := by
  simp [rowSpanSubmodule_def]

theorem rowVec_mem_rowSpanSubmodule {M : Matrix m n ℝ} {R : List m} {ℓ : m} (hℓ : ℓ ∈ R) :
    WithLp.toLp 2 (M ℓ) ∈ rowSpanSubmodule M R :=
  Submodule.subset_span ⟨ℓ, hℓ, rfl⟩

theorem rowSpanSubmodule_mono {M : Matrix m n ℝ} {R₁ R₂ : List m} (hsub : ∀ ℓ ∈ R₁, ℓ ∈ R₂) :
    rowSpanSubmodule M R₁ ≤ rowSpanSubmodule M R₂ :=
  Submodule.span_mono fun _ ⟨ℓ, hℓ, heq⟩ ↦ ⟨ℓ, hsub ℓ hℓ, heq⟩

theorem rowSpanSubmodule_append (M : Matrix m n ℝ) (R₁ R₂ : List m) :
    rowSpanSubmodule M (R₁ ++ R₂) = rowSpanSubmodule M R₁ ⊔ rowSpanSubmodule M R₂ := by
  rw [rowSpanSubmodule_def, rowSpanSubmodule_def, rowSpanSubmodule_def, ← Submodule.span_union]
  congr 1
  ext x
  simp [List.mem_append, or_and_right, exists_or]

end SequenceSubspace

section SequenceAlgebra

variable {m n : Type*} [Fintype n]

/-- Applying the sequence of full Kaczmarz steps along `R : List m` from left to right. -/
noncomputable def kaczmarzSeqApply (M : Matrix m n ℝ) (b : m → ℝ) (R : List m)
    (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  R.foldl (fun acc ℓ ↦ WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) acc.ofLp)) v

/-- Definitional formula for `Matrix.kaczmarzSeqApply`. -/
theorem kaczmarzSeqApply_def (M : Matrix m n ℝ) (b : m → ℝ) (R : List m)
    (v : EuclideanSpace ℝ n) :
    kaczmarzSeqApply M b R v =
      R.foldl (fun acc ℓ ↦ WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) acc.ofLp)) v :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqApply_nil (M : Matrix m n ℝ) (b : m → ℝ) (v : EuclideanSpace ℝ n) :
    kaczmarzSeqApply M b [] v = v :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqApply_cons (M : Matrix m n ℝ) (b : m → ℝ) (ℓ : m) (R : List m)
    (v : EuclideanSpace ℝ n) :
    kaczmarzSeqApply M b (ℓ :: R) v =
      kaczmarzSeqApply M b R (WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) v.ofLp)) :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqApply_concat (M : Matrix m n ℝ) (b : m → ℝ) (R : List m) (ℓ : m)
    (v : EuclideanSpace ℝ n) :
    kaczmarzSeqApply M b (R ++ [ℓ]) v =
      WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) (kaczmarzSeqApply M b R v).ofLp) := by
  simp [kaczmarzSeqApply_def, List.foldl_append]

theorem kaczmarzSeqApply_append (M : Matrix m n ℝ) (b : m → ℝ) (R₁ R₂ : List m)
    (v : EuclideanSpace ℝ n) :
    kaczmarzSeqApply M b (R₁ ++ R₂) v =
      kaczmarzSeqApply M b R₂ (kaczmarzSeqApply M b R₁ v) := by
  simp [kaczmarzSeqApply_def, List.foldl_append]

/-- Linear part `T_R` of the affine Kaczmarz sequence operator along `R : List m`. -/
noncomputable def kaczmarzSeqLinear (M : Matrix m n ℝ) (R : List m) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
  R.foldl (fun T ℓ ↦ kaczmarzProjLin (M ℓ) ∘ₗ T) LinearMap.id

/-- Definitional formula for `Matrix.kaczmarzSeqLinear`. -/
theorem kaczmarzSeqLinear_def (M : Matrix m n ℝ) (R : List m) :
    kaczmarzSeqLinear M R = R.foldl (fun T ℓ ↦ kaczmarzProjLin (M ℓ) ∘ₗ T) LinearMap.id :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqLinear_nil (M : Matrix m n ℝ) :
    kaczmarzSeqLinear M [] = LinearMap.id :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqLinear_concat (M : Matrix m n ℝ) (R : List m) (ℓ : m) :
    kaczmarzSeqLinear M (R ++ [ℓ]) = kaczmarzProjLin (M ℓ) ∘ₗ kaczmarzSeqLinear M R := by
  simp [kaczmarzSeqLinear_def, List.foldl_append]

private lemma foldl_linearMap_comp (M : Matrix m n ℝ) (R : List m)
    (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) :
    R.foldl (fun acc ℓ ↦ kaczmarzProjLin (M ℓ) ∘ₗ acc) T =
      (R.foldl (fun acc ℓ ↦ kaczmarzProjLin (M ℓ) ∘ₗ acc) LinearMap.id) ∘ₗ T := by
  induction R generalizing T with
  | nil => simp
  | cons ℓ R ih =>
    simp only [List.foldl_cons, LinearMap.comp_id]
    rw [ih (kaczmarzProjLin (M ℓ) ∘ₗ T), ih (kaczmarzProjLin (M ℓ)), LinearMap.comp_assoc]

theorem kaczmarzSeqLinear_append (M : Matrix m n ℝ) (R₁ R₂ : List m) :
    kaczmarzSeqLinear M (R₁ ++ R₂) = kaczmarzSeqLinear M R₂ ∘ₗ kaczmarzSeqLinear M R₁ := by
  simp only [kaczmarzSeqLinear_def, List.foldl_append]
  exact foldl_linearMap_comp M R₂ _

/-- Affine offset vector `v_R` of the Kaczmarz sequence operator along `R : List m`. -/
noncomputable def kaczmarzSeqOffset (M : Matrix m n ℝ) (b : m → ℝ) (R : List m) :
    EuclideanSpace ℝ n :=
  R.foldl (fun u ℓ ↦ kaczmarzProjLin (M ℓ) u + kaczmarzAffineOffset (M ℓ) (b ℓ)) 0

/-- Definitional formula for `Matrix.kaczmarzSeqOffset`. -/
theorem kaczmarzSeqOffset_def (M : Matrix m n ℝ) (b : m → ℝ) (R : List m) :
    kaczmarzSeqOffset M b R =
      R.foldl (fun u ℓ ↦ kaczmarzProjLin (M ℓ) u + kaczmarzAffineOffset (M ℓ) (b ℓ)) 0 :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqOffset_nil (M : Matrix m n ℝ) (b : m → ℝ) :
    kaczmarzSeqOffset M b [] = 0 :=
  rfl

@[simp, grind =]
theorem kaczmarzSeqOffset_concat (M : Matrix m n ℝ) (b : m → ℝ) (R : List m) (ℓ : m) :
    kaczmarzSeqOffset M b (R ++ [ℓ]) =
      kaczmarzProjLin (M ℓ) (kaczmarzSeqOffset M b R) + kaczmarzAffineOffset (M ℓ) (b ℓ) := by
  simp [kaczmarzSeqOffset_def, List.foldl_append]

/-- Affine representation of `kaczmarzSeqApply`:
`kaczmarzSeqApply M b R v = kaczmarzSeqLinear M R v + kaczmarzSeqOffset M b R`. -/
theorem kaczmarzSeqApply_eq_add (M : Matrix m n ℝ) (b : m → ℝ) (R : List m)
    (v : EuclideanSpace ℝ n) :
    kaczmarzSeqApply M b R v = kaczmarzSeqLinear M R v + kaczmarzSeqOffset M b R := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R ℓ ih =>
    rw [kaczmarzSeqApply_concat, kaczmarzStep_toLp, ih, map_add, kaczmarzSeqLinear_concat,
      kaczmarzSeqOffset_concat, LinearMap.comp_apply]
    abel

theorem kaczmarzSeqOffset_append (M : Matrix m n ℝ) (b : m → ℝ) (R₁ R₂ : List m) :
    kaczmarzSeqOffset M b (R₁ ++ R₂) =
      kaczmarzSeqLinear M R₂ (kaczmarzSeqOffset M b R₁) + kaczmarzSeqOffset M b R₂ := by
  have h := kaczmarzSeqApply_eq_add M b (R₁ ++ R₂) 0
  rw [kaczmarzSeqApply_append, kaczmarzSeqApply_eq_add, kaczmarzSeqApply_eq_add,
    map_zero, zero_add, map_zero, zero_add] at h
  exact h.symm

private lemma kaczmarzProjLin_mem_submodule {S : Submodule ℝ (EuclideanSpace ℝ n)}
    {ℓ : m} {M : Matrix m n ℝ} (hℓ : WithLp.toLp 2 (M ℓ) ∈ S) {v : EuclideanSpace ℝ n}
    (hv : v ∈ S) : kaczmarzProjLin (M ℓ) v ∈ S := by
  rw [kaczmarzProjLin_def]
  exact S.sub_mem hv (S.smul_mem _ hℓ)

theorem kaczmarzSeqLinear_mem_submodule {M : Matrix m n ℝ} {R : List m}
    {S : Submodule ℝ (EuclideanSpace ℝ n)} (hRS : rowSpanSubmodule M R ≤ S)
    {v : EuclideanSpace ℝ n} (hv : v ∈ S) : kaczmarzSeqLinear M R v ∈ S := by
  induction R using List.reverseRecOn generalizing v with
  | nil => simpa using hv
  | append_singleton R ℓ ih =>
    rw [kaczmarzSeqLinear_concat, LinearMap.comp_apply]
    have hR_le : rowSpanSubmodule M R ≤ S :=
      (rowSpanSubmodule_mono fun x hx ↦ by simp [hx]).trans hRS
    have hℓ_mem : WithLp.toLp 2 (M ℓ) ∈ S :=
      hRS (rowVec_mem_rowSpanSubmodule (by simp))
    exact kaczmarzProjLin_mem_submodule hℓ_mem (ih hR_le hv)

/-- `kaczmarzSeqOffset M b R` always lies in `rowSpanSubmodule M R`. -/
theorem kaczmarzSeqOffset_mem_rowSpanSubmodule (M : Matrix m n ℝ) (b : m → ℝ) (R : List m) :
    kaczmarzSeqOffset M b R ∈ rowSpanSubmodule M R := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R ℓ ih =>
    rw [kaczmarzSeqOffset_concat, rowSpanSubmodule_append]
    have hℓ_mem : WithLp.toLp 2 (M ℓ) ∈ rowSpanSubmodule M (R ++ [ℓ]) :=
      rowVec_mem_rowSpanSubmodule (by simp)
    rw [rowSpanSubmodule_append] at hℓ_mem
    have hproj := kaczmarzProjLin_mem_submodule hℓ_mem
      ((le_sup_left : rowSpanSubmodule M R ≤ rowSpanSubmodule M R ⊔ rowSpanSubmodule M [ℓ]) ih)
    exact Submodule.add_mem _ hproj (Submodule.smul_mem _ _ hℓ_mem)

/-- `kaczmarzSeqLinear M R` maps `rowSpanSubmodule M R` into itself. -/
theorem kaczmarzSeqLinear_mem_rowSpanSubmodule (M : Matrix m n ℝ) (R : List m)
    {v : EuclideanSpace ℝ n} (hv : v ∈ rowSpanSubmodule M R) :
    kaczmarzSeqLinear M R v ∈ rowSpanSubmodule M R :=
  kaczmarzSeqLinear_mem_submodule le_rfl hv

/-- `kaczmarzSeqLinear M R` fixes every vector in `(rowSpanSubmodule M R)ᗮ`. -/
theorem kaczmarzSeqLinear_eq_self_of_mem_orthogonal (M : Matrix m n ℝ) (R : List m)
    {w : EuclideanSpace ℝ n} (hw : w ∈ (rowSpanSubmodule M R)ᗮ) :
    kaczmarzSeqLinear M R w = w := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R ℓ ih =>
    have hwR : w ∈ (rowSpanSubmodule M R)ᗮ := fun u hu ↦
      hw u (rowSpanSubmodule_mono (fun x hx ↦ by simp [hx]) hu)
    have hℓ_orth : M ℓ ⬝ᵥ w.ofLp = 0 := by
      rw [← inner_toLp_left]
      exact hw (WithLp.toLp 2 (M ℓ)) (rowVec_mem_rowSpanSubmodule (by simp))
    rw [kaczmarzSeqLinear_concat, LinearMap.comp_apply, ih hwR]
    exact kaczmarzProjLin_of_dotProduct_eq_zero hℓ_orth

/-- Global nonexpansiveness of `kaczmarzSeqLinear M R` on `EuclideanSpace ℝ n`. -/
theorem norm_kaczmarzSeqLinear_le (M : Matrix m n ℝ) (R : List m) (v : EuclideanSpace ℝ n) :
    ‖kaczmarzSeqLinear M R v‖ ≤ ‖v‖ := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R ℓ ih =>
    rw [kaczmarzSeqLinear_concat, LinearMap.comp_apply]
    exact (norm_kaczmarzProjLin_le (M ℓ) _).trans ih

/-- Applying a finite sequence of relaxed Kaczmarz steps `(ℓ, α)`. -/
noncomputable def relaxedKaczmarzSeqApply (M : Matrix m n ℝ) (b : m → ℝ)
    (steps : List (m × ℝ)) (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  steps.foldl (fun acc p ↦ relaxedKaczmarzStep p.2 (M p.1) (b p.1) acc) v

/-- Definitional formula for `Matrix.relaxedKaczmarzSeqApply`. -/
theorem relaxedKaczmarzSeqApply_def (M : Matrix m n ℝ) (b : m → ℝ) (steps : List (m × ℝ))
    (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzSeqApply M b steps v =
      steps.foldl (fun acc p ↦ relaxedKaczmarzStep p.2 (M p.1) (b p.1) acc) v :=
  rfl

@[simp, grind =]
theorem relaxedKaczmarzSeqApply_nil (M : Matrix m n ℝ) (b : m → ℝ) (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzSeqApply M b [] v = v :=
  rfl

@[simp, grind =]
theorem relaxedKaczmarzSeqApply_concat (M : Matrix m n ℝ) (b : m → ℝ)
    (steps : List (m × ℝ)) (p : m × ℝ) (v : EuclideanSpace ℝ n) :
    relaxedKaczmarzSeqApply M b (steps ++ [p]) v =
      relaxedKaczmarzStep p.2 (M p.1) (b p.1) (relaxedKaczmarzSeqApply M b steps v) := by
  simp [relaxedKaczmarzSeqApply_def, List.foldl_append]

private lemma sum_map_smul_const {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : List α) (w : α → ℝ) (c : E) :
    (L.map fun q ↦ w q • c).sum = (L.map w).sum • c := by
  induction L with
  | nil => simp
  | cons q L ih => simp [ih, add_smul]

private lemma sum_map_add {α E : Type*} [AddCommMonoid E] (L : List α) (f g : α → E) :
    (L.map fun q ↦ f q + g q).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private lemma exists_convexComb_kaczmarzSeqApply (M : Matrix m n ℝ) (b : m → ℝ)
    (steps : List (m × ℝ)) (hsteps : ∀ p ∈ steps, p.2 ∈ Set.Icc 0 1)
    (v : EuclideanSpace ℝ n) :
    ∃ L : List (ℝ × List m),
      L ≠ [] ∧ (∀ q ∈ L, 0 ≤ q.1 ∧ q.2.Sublist (steps.map Prod.fst)) ∧
        (L.map Prod.fst).sum = 1 ∧
        relaxedKaczmarzSeqApply M b steps v =
          (L.map fun q ↦ q.1 • kaczmarzSeqApply M b q.2 v).sum := by
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨[(1, [])], by simp, by simp, by simp, by simp⟩
  | append_singleton steps p ih =>
    have hp : p.2 ∈ Set.Icc 0 1 := hsteps p (by simp)
    have hprev : ∀ q ∈ steps, q.2 ∈ Set.Icc 0 1 := fun q hq ↦ hsteps q (by simp [hq])
    obtain ⟨L, hLne, hLq, hLsum, hLeq⟩ := ih hprev
    let L₀ : List (ℝ × List m) := L.map fun q ↦ ((1 - p.2) * q.1, q.2)
    let L₁ : List (ℝ × List m) := L.map fun q ↦ (p.2 * q.1, q.2 ++ [p.1])
    refine ⟨L₀ ++ L₁, ?_, ?_, ?_, ?_⟩
    · simp [L₀, hLne]
    · intro q hq
      simp only [List.mem_append, List.mem_map, L₀, L₁] at hq
      rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · refine ⟨mul_nonneg (sub_nonneg.mpr hp.2) (hLq r hr).1, ?_⟩
        rw [List.map_append]
        exact (hLq r hr).2.trans (List.sublist_append_left _ _)
      · refine ⟨mul_nonneg hp.1 (hLq r hr).1, ?_⟩
        rw [List.map_append, List.map_singleton]
        exact (hLq r hr).2.append (List.Sublist.refl [p.1])
    · simp only [List.map_append, List.sum_append, L₀, L₁, List.map_map, Function.comp_def,
        List.sum_map_mul_left, hLsum, mul_one, sub_add_cancel]
    · rw [relaxedKaczmarzSeqApply_concat, hLeq, relaxedKaczmarzStep_def]
      have haff (u : EuclideanSpace ℝ n) :
          WithLp.toLp 2 (kaczmarzStep (M p.1) (b p.1) u.ofLp) =
            kaczmarzProjLin (M p.1) u + kaczmarzAffineOffset (M p.1) (b p.1) :=
        kaczmarzStep_toLp (M p.1) (b p.1) u
      have hlin : WithLp.toLp 2 (kaczmarzStep (M p.1) (b p.1)
          ((L.map fun q ↦ q.1 • kaczmarzSeqApply M b q.2 v).sum).ofLp) =
          (L.map fun q ↦ q.1 • kaczmarzSeqApply M b (q.2 ++ [p.1]) v).sum := by
        rw [haff, map_list_sum]
        have hsum_aff : kaczmarzAffineOffset (M p.1) (b p.1) =
            (L.map fun q ↦ q.1 • kaczmarzAffineOffset (M p.1) (b p.1)).sum := by
          rw [sum_map_smul_const, hLsum, one_smul]
        conv_lhs => rw [hsum_aff]
        simp only [List.map_map, Function.comp_def, map_smul, kaczmarzSeqApply_concat, haff,
          smul_add]
        exact (sum_map_add L (fun q ↦ q.1 • kaczmarzProjLin (M p.1) (kaczmarzSeqApply M b q.2 v))
          (fun q ↦ q.1 • kaczmarzAffineOffset (M p.1) (b p.1))).symm
      rw [hlin, List.map_append, List.sum_append]
      simp only [L₀, L₁, List.map_map, Function.comp_def]
      have hL₀ : (L.map fun q ↦ ((1 - p.2) * q.1) • kaczmarzSeqApply M b q.2 v).sum =
          (1 - p.2) • (L.map fun q ↦ q.1 • kaczmarzSeqApply M b q.2 v).sum := by
        simp_rw [mul_smul]
        rw [List.smul_sum, List.map_map]
        rfl
      have hL₁ : (L.map fun q ↦ (p.2 * q.1) • kaczmarzSeqApply M b (q.2 ++ [p.1]) v).sum =
          p.2 • (L.map fun q ↦ q.1 • kaczmarzSeqApply M b (q.2 ++ [p.1]) v).sum := by
        simp_rw [mul_smul]
        rw [List.smul_sum, List.map_map]
        rfl
      rw [hL₀, hL₁]

private lemma norm_sum_map_smul_le {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List (ℝ × α)) (hw : ∀ q ∈ L, 0 ≤ q.1) (f : α → E) {M : ℝ} (hM : ∀ q ∈ L, ‖f q.2‖ ≤ M) :
    ‖(L.map fun x ↦ x.1 • f x.2).sum‖ ≤ (L.map Prod.fst).sum * M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha0 : 0 ≤ a.1 := hw a (by simp)
    have hfa : ‖f a.2‖ ≤ M := hM a (by simp)
    have hL := ih (fun q hq ↦ hw q (by simp [hq])) (fun q hq ↦ hM q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ hL)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left hfa ha0

private lemma exists_max_norm_in_list {α E : Type*} [NormedAddCommGroup E]
    (L : List (ℝ × α)) (hLne : L ≠ []) (f : α → E) :
    ∃ q ∈ L, ∀ r ∈ L, ‖f r.2‖ ≤ ‖f q.2‖ := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons a L ih =>
    rcases eq_or_ne L [] with rfl | hL'
    · exact ⟨a, by simp, fun r hr ↦ by simp only [List.mem_singleton] at hr; rw [hr]⟩
    · obtain ⟨q, hqmem, hqmax⟩ := ih hL'
      rcases le_total ‖f a.2‖ ‖f q.2‖ with hle | hle
      · refine ⟨q, by simp [hqmem], fun r hr ↦ ?_⟩
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hrL
        · exact hle
        · exact hqmax r hrL
      · refine ⟨a, by simp, fun r hr ↦ ?_⟩
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hrL
        · exact le_rfl
        · exact (hqmax r hrL).trans hle

/-- **Convex relaxation norm bound**: for any sequence of relaxed Kaczmarz steps with
parameters `α ∈ [0, 1]`, there exists a full-step sublist `R` of `steps.map Prod.fst` whose
Kaczmarz sequence iterate has norm at least as large as the relaxed iterate. -/
theorem exists_sublist_norm_relaxedKaczmarzSeqApply_le (M : Matrix m n ℝ) (b : m → ℝ)
    (steps : List (m × ℝ)) (hsteps : ∀ p ∈ steps, p.2 ∈ Set.Icc 0 1)
    (v : EuclideanSpace ℝ n) :
    ∃ R : List m, R.Sublist (steps.map Prod.fst) ∧
      ‖relaxedKaczmarzSeqApply M b steps v‖ ≤ ‖kaczmarzSeqApply M b R v‖ := by
  obtain ⟨L, hLne, hLq, hLsum, hLeq⟩ :=
    exists_convexComb_kaczmarzSeqApply M b steps hsteps v
  obtain ⟨q, hqmem, hqmax⟩ :=
    exists_max_norm_in_list L hLne (fun R ↦ kaczmarzSeqApply M b R v)
  have hle := norm_sum_map_smul_le L (fun r hr ↦ (hLq r hr).1)
    (fun R ↦ kaczmarzSeqApply M b R v) hqmax
  rw [hLsum, one_mul, ← hLeq] at hle
  exact ⟨q.2, (hLq q hqmem).2, hle⟩

end SequenceAlgebra

/-! ### 3. Spanning-Subset Randomized Kaczmarz Contraction -/

section SpanningRK

variable {m n : Type*}

/-- Probability-weighted normalized row Gram matrix
`∑ ℓ ∈ S, ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) • (M ℓ)(M ℓ)ᵀ` over a subset `S : Finset m`. -/
noncomputable def normalizedRowGram [Fintype n] (M : Matrix m n ℝ) (D : PMF m) (S : Finset m) :
    Matrix n n ℝ :=
  ∑ ℓ ∈ S, ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) • Matrix.of fun i j ↦ M ℓ i * M ℓ j

/-- Definitional formula for `Matrix.normalizedRowGram`. -/
theorem normalizedRowGram_def [Fintype n] (M : Matrix m n ℝ) (D : PMF m) (S : Finset m) :
    normalizedRowGram M D S =
      ∑ ℓ ∈ S, ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) • Matrix.of fun i j ↦ M ℓ i * M ℓ j :=
  rfl

@[simp, grind =]
theorem normalizedRowGram_empty [Fintype n] (M : Matrix m n ℝ) (D : PMF m) :
    normalizedRowGram M D ∅ = 0 := by
  simp [normalizedRowGram_def]

private lemma quadForm_rankOne [Fintype n] (a x : n → ℝ) :
    x ⬝ᵥ ((Matrix.of fun i j ↦ a i * a j) *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have h1 : ∀ i : n, x i * ∑ j : n, a i * a j * x j = (x i * a i) * ∑ j : n, a j * x j := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [h1, ← Finset.sum_mul, sq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Positive definiteness of `normalizedRowGram` on any spanning row subset**: if every row in
`S` is nonzero and has positive probability under `D`, and the rows in `S` span
`EuclideanSpace ℝ n`, then `normalizedRowGram M D S` is positive definite. -/
theorem posDef_normalizedRowGram_of_span_eq_top [Fintype n] {M : Matrix m n ℝ} {D : PMF m}
    {S : Finset m} (hM : ∀ ℓ ∈ S, M ℓ ≠ 0) (hD : ∀ ℓ ∈ S, 0 < D ℓ)
    (hspan : Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) '' (S : Set m)) = ⊤) :
    (normalizedRowGram M D S).PosDef := by
  have hsymm : (normalizedRowGram M D S).IsHermitian := by
    ext i j
    simp only [normalizedRowGram_def, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [star_trivial]
  have hx_euc : WithLp.toLp 2 x ≠ (0 : EuclideanSpace ℝ n) := fun h0 ↦
    hx (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have hex : ∃ ℓ ∈ S, M ℓ ⬝ᵥ x ≠ 0 := by
    by_contra hall; push Not at hall
    have hmem : WithLp.toLp 2 x ∈
        Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) '' (S : Set m)) := by
      rw [hspan]; exact Submodule.mem_top
    have horth : ∀ z ∈ Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) '' (S : Set m)),
        ⟪z, WithLp.toLp 2 x⟫_ℝ = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [inner_add_left, ha, hb, add_zero]) (fun c _ _ ha ↦ by
        rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨ℓ, hℓ, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, dotProduct_comm]
      exact hall ℓ hℓ
    have h0 := horth _ hmem
    rw [inner_self_eq_zero] at h0
    exact hx_euc h0
  obtain ⟨ℓ₀, hℓ₀S, hℓ₀_dot⟩ := hex
  have hterm_nn (ℓ : m) (hℓ : ℓ ∈ S) :
      0 ≤ ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) * (M ℓ ⬝ᵥ x) ^ 2 := by
    have haa : 0 ≤ M ℓ ⬝ᵥ M ℓ := by simpa using dotProduct_star_self_nonneg (M ℓ)
    exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg haa) (sq_nonneg _)
  have hℓ₀_pos : 0 < ((D ℓ₀).toReal / (M ℓ₀ ⬝ᵥ M ℓ₀)) * (M ℓ₀ ⬝ᵥ x) ^ 2 := by
    have hp : 0 < (D ℓ₀).toReal := ENNReal.toReal_pos (hD ℓ₀ hℓ₀S).ne' (D.apply_ne_top ℓ₀)
    have haa : 0 < M ℓ₀ ⬝ᵥ M ℓ₀ := by
      simpa using dotProduct_star_self_pos_iff.mpr (hM ℓ₀ hℓ₀S)
    exact mul_pos (div_pos hp haa) (sq_pos_of_ne_zero hℓ₀_dot)
  have hquad : x ⬝ᵥ (normalizedRowGram M D S *ᵥ x) =
      ∑ ℓ ∈ S, ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) * (M ℓ ⬝ᵥ x) ^ 2 := by
    simp only [normalizedRowGram_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, quadForm_rankOne]
  rw [hquad]
  exact Finset.sum_pos' hterm_nn ⟨ℓ₀, hℓ₀S, hℓ₀_pos⟩

/-- **Randomized Kaczmarz contraction on a spanning row subset**: if `n` is nonempty, every row in
`S` is nonzero with positive probability under `D`, and the rows in `S` span `EuclideanSpace ℝ n`,
then there exists `lamMin > 0` (`lamMin ≤ ∑ ℓ ∈ S, (D ℓ).toReal`) such that for any consistent
target `x_star` on `S`,
`∑ ℓ ∈ S, (D ℓ).toReal * ‖kaczmarzStep (M ℓ) (b ℓ) x - x_star‖ ^ 2 ≤
  ((∑ ℓ ∈ S, (D ℓ).toReal) - lamMin) * ‖x - x_star‖ ^ 2`. -/
theorem exists_rk_contraction_const_of_span_eq_top [Fintype n] [Nonempty n]
    {M : Matrix m n ℝ} {D : PMF m} {S : Finset m} (hM : ∀ ℓ ∈ S, M ℓ ≠ 0)
    (hD : ∀ ℓ ∈ S, 0 < D ℓ)
    (hspan : Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) '' (S : Set m)) = ⊤) :
    ∃ lamMin : ℝ, 0 < lamMin ∧ lamMin ≤ ∑ ℓ ∈ S, (D ℓ).toReal ∧
      ∀ (b : m → ℝ) (x x_star : EuclideanSpace ℝ n),
        (∀ ℓ ∈ S, M ℓ ⬝ᵥ x_star.ofLp = b ℓ) →
        ∑ ℓ ∈ S, (D ℓ).toReal *
            ‖WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) x.ofLp) - x_star‖ ^ 2 ≤
          ((∑ ℓ ∈ S, (D ℓ).toReal) - lamMin) * ‖x - x_star‖ ^ 2 := by
  classical
  have hG : (normalizedRowGram M D S).PosDef :=
    posDef_normalizedRowGram_of_span_eq_top hM hD hspan
  let f : EuclideanSpace ℝ n → ℝ := fun u ↦ u.ofLp ⬝ᵥ (normalizedRowGram M D S *ᵥ u.ofLp)
  have hf_cont : Continuous f := by
    change Continuous fun u : EuclideanSpace ℝ n ↦
      ∑ i : n, u.ofLp i * ∑ j : n, normalizedRowGram M D S i j * u.ofLp j
    fun_prop
  have hsphere_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ n) 1) :=
    isCompact_sphere 0 1
  obtain ⟨u₀⟩ := ‹Nonempty n›
  let e₀ : EuclideanSpace ℝ n := EuclideanSpace.single u₀ 1
  have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by simp [e₀]
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty := ⟨e₀, he₀_mem⟩
  obtain ⟨u_min, hu_mem, hu_min⟩ :=
    hsphere_comp.exists_isMinOn hsphere_ne hf_cont.continuousOn
  let lamMin : ℝ := f u_min
  have hlam_pos : 0 < lamMin := by
    have hu_ne : u_min.ofLp ≠ 0 := by
      intro h0
      have hu0 : u_min = 0 := WithLp.ofLp_injective 2 h0
      simp [hu0] at hu_mem
    simpa [lamMin, f] using hG.dotProduct_mulVec_pos hu_ne
  have hcoercive (z : EuclideanSpace ℝ n) : lamMin * ‖z‖ ^ 2 ≤ f z := by
    by_cases hz0 : z = 0
    · subst hz0; simp [f]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hunit : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        simp [norm_smul, hz_pos.ne']
      have hle : f u_min ≤ f (‖z‖⁻¹ • z) := hu_min hunit
      have hscale : f (‖z‖⁻¹ • z) = (‖z‖ ^ 2)⁻¹ * f z := by
        simp only [f, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        ring
      rw [hscale] at hle
      have hsq_pos : 0 < ‖z‖ ^ 2 := pow_pos hz_pos 2
      exact (le_mul_inv_iff₀ hsq_pos).mp (by simpa [mul_comm] using hle)
  have hlam_le_sum : lamMin ≤ ∑ ℓ ∈ S, (D ℓ).toReal := by
    have hunit : ‖e₀‖ = 1 := by simp [e₀]
    have hquad_le : f e₀ ≤ ∑ ℓ ∈ S, (D ℓ).toReal := by
      have hq : f e₀ = ∑ ℓ ∈ S, ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) * (M ℓ ⬝ᵥ e₀.ofLp) ^ 2 := by
        simp only [f, normalizedRowGram_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, quadForm_rankOne]
      rw [hq]
      refine Finset.sum_le_sum fun ℓ hℓS ↦ ?_
      have haa_pos : 0 < M ℓ ⬝ᵥ M ℓ := by
        simpa using dotProduct_star_self_pos_iff.mpr (hM ℓ hℓS)
      have hcs : (M ℓ ⬝ᵥ e₀.ofLp) ^ 2 ≤ (M ℓ ⬝ᵥ M ℓ) * ‖e₀‖ ^ 2 := by
        rw [← inner_toLp_left, ← inner_self_toLp, sq]
        exact (real_inner_mul_inner_self_le (WithLp.toLp 2 (M ℓ)) e₀).trans_eq (by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq])
      rw [hunit, one_pow, mul_one] at hcs
      calc ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) * (M ℓ ⬝ᵥ e₀.ofLp) ^ 2
          ≤ ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) * (M ℓ ⬝ᵥ M ℓ) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg ENNReal.toReal_nonneg haa_pos.le)
        _ = (D ℓ).toReal := div_mul_cancel₀ _ haa_pos.ne'
    exact (hu_min he₀_mem).trans hquad_le
  refine ⟨lamMin, hlam_pos, hlam_le_sum, fun b x x_star hconsistent ↦ ?_⟩
  let z : EuclideanSpace ℝ n := x - x_star
  have hterm (ℓ : m) (hℓS : ℓ ∈ S) :
      ‖WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) x.ofLp) - x_star‖ ^ 2 =
        ‖z‖ ^ 2 - (M ℓ ⬝ᵥ z.ofLp) ^ 2 / (M ℓ ⬝ᵥ M ℓ) := by
    have hsplit := dotProduct_sub_self_eq_kaczmarzStep_add (hM ℓ hℓS) (hconsistent ℓ hℓS)
      (x := x.ofLp)
    dsimp only at hsplit
    have hn1 : ‖WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) x.ofLp) - x_star‖ ^ 2 =
        (kaczmarzStep (M ℓ) (b ℓ) x.ofLp - x_star.ofLp) ⬝ᵥ
          (kaczmarzStep (M ℓ) (b ℓ) x.ofLp - x_star.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    have hn2 : ‖z‖ ^ 2 = (x.ofLp - x_star.ofLp) ⬝ᵥ (x.ofLp - x_star.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    have hdot_eq : M ℓ ⬝ᵥ z.ofLp = M ℓ ⬝ᵥ x.ofLp - b ℓ := by
      simp [z, dotProduct_sub, hconsistent ℓ hℓS]
    rw [hn1, hn2, hdot_eq, hsplit]
    ring
  have hsum :
      ∑ ℓ ∈ S, (D ℓ).toReal *
          ‖WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) x.ofLp) - x_star‖ ^ 2 =
        (∑ ℓ ∈ S, (D ℓ).toReal) * ‖z‖ ^ 2 - f z := by
    calc ∑ ℓ ∈ S, (D ℓ).toReal *
            ‖WithLp.toLp 2 (kaczmarzStep (M ℓ) (b ℓ) x.ofLp) - x_star‖ ^ 2
        = ∑ ℓ ∈ S, ((D ℓ).toReal * ‖z‖ ^ 2 -
            ((D ℓ).toReal / (M ℓ ⬝ᵥ M ℓ)) * (M ℓ ⬝ᵥ z.ofLp) ^ 2) := by
          refine Finset.sum_congr rfl fun ℓ hℓS ↦ ?_
          rw [hterm ℓ hℓS]
          ring
      _ = (∑ ℓ ∈ S, (D ℓ).toReal) * ‖z‖ ^ 2 - f z := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          congr 1
          simp only [f, normalizedRowGram_def, Matrix.sum_mulVec, dotProduct_sum,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_rankOne]
  rw [hsum]
  linarith [hcoercive z]

end SpanningRK

end Matrix
