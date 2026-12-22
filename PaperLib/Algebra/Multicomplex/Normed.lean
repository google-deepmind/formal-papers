module

public import PaperLib.Algebra.Multicomplex.Idempotent
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Normed Banach Algebra Structure, Bochner Integration, and Functional Calculus on Multicomplex

This module equips the real multicomplex algebra `Multicomplex ℝ (n + 1)` (`n ≥ 0`) with its
canonical supremum norm induced by the canonical `ℂ`-algebra isomorphism
`canonComplexEquiv n : Multicomplex ℝ (n + 1) ≃ₐ[ℂ] (Fin (2 ^ n) → ℂ)`:
`‖η‖ = max_{0 ≤ k < 2 ^ n} ‖projℂ n k η‖`.

Under this norm, `Multicomplex ℝ (n + 1)` is a complete unital commutative normed algebra over
both `ℂ` and `ℝ`, canonically linearly isometric to `Fin (2 ^ n) → ℂ`, with continuous coordinate
projections `projℂCLM n k`, componentwise Bochner integration along the canonical idempotent
basis `canonIdem ℝ n`, and a canonical idempotent functional calculus `evalFunc n f` compatible
with convergent complex power series.

## Main declarations

- `Multicomplex.instNormedCommRing`, `Multicomplex.instNormOneClass`,
  `Multicomplex.instNormedAlgebraComplex`, `Multicomplex.instNormedAlgebraReal`,
  `Multicomplex.instCompleteSpace`: complete unital commutative Banach algebra instances on
  `Multicomplex ℝ (n + 1)` over `ℂ` and `ℝ`.
- `Multicomplex.canonComplexEquivIsometry`: canonical `ℂ`-linear isometry equivalence
  `Multicomplex ℝ (n + 1) ≃ₗᵢ[ℂ] (Fin (2 ^ n) → ℂ)`.
- `Multicomplex.norm_eq_sup_projℂ`: supremum characterization
  `‖η‖ = Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ ‖projℂ n k η‖)`.
- `Multicomplex.projℂCLM`, `Multicomplex.norm_projℂ_le_norm`: continuous `ℂ`-linear projections
  onto the canonical idempotent factors and their contraction bound.
- `Multicomplex.integrable_iff_forall_projℂ`, `Multicomplex.projℂ_integral`,
  `Multicomplex.integral_eq_sum_canonIdem`: Bochner integrability and integral decomposition
  over arbitrary measure spaces.
- `Multicomplex.evalFunc`, `Multicomplex.projℂ_evalFunc`, `Multicomplex.hasSum_evalFunc`:
  canonical idempotent functional calculus and power-series summation law.
- `Multicomplex.bicomplex_normed_witness`: concrete non-degenerate witness in `Multicomplex ℝ 2`.

## References

* Dharmendra Kumar Singh, Chinmay Sharma, *Bicomplex Mittag-Leffler Distribution*,
  arXiv:2411.13589 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Multicomplex

section NormedBanachStructure

/-- Canonical supremum-normed commutative ring structure on `Multicomplex ℝ (n + 1)` induced by
`canonComplexEquiv n : Multicomplex ℝ (n + 1) ≃ₐ[ℂ] (Fin (2 ^ n) → ℂ)`. -/
noncomputable instance instNormedCommRing (n : ℕ) :
    NormedCommRing (Multicomplex ℝ (n + 1)) :=
  NormedCommRing.induced (Multicomplex ℝ (n + 1)) (Fin (2 ^ n) → ℂ)
    (canonComplexEquiv n) (canonComplexEquiv n).injective

/-- Unit-norm property `‖(1 : Multicomplex ℝ (n + 1))‖ = 1` inherited from `Fin (2 ^ n) → ℂ`. -/
instance instNormOneClass (n : ℕ) :
    NormOneClass (Multicomplex ℝ (n + 1)) :=
  NormOneClass.induced (Multicomplex ℝ (n + 1)) (Fin (2 ^ n) → ℂ) (canonComplexEquiv n)

/-- Canonical `ℂ`-normed algebra structure on `Multicomplex ℝ (n + 1)` induced by
`canonComplexEquiv n`. -/
noncomputable instance instNormedAlgebraComplex (n : ℕ) :
    NormedAlgebra ℂ (Multicomplex ℝ (n + 1)) :=
  NormedAlgebra.induced ℂ (Multicomplex ℝ (n + 1)) (Fin (2 ^ n) → ℂ) (canonComplexEquiv n)

/-- Canonical `ℝ`-normed algebra structure on `Multicomplex ℝ (n + 1)` induced by
`(canonComplexEquiv n).restrictScalars ℝ`. -/
noncomputable instance instNormedAlgebraReal (n : ℕ) :
    NormedAlgebra ℝ (Multicomplex ℝ (n + 1)) :=
  NormedAlgebra.induced ℝ (Multicomplex ℝ (n + 1)) (Fin (2 ^ n) → ℂ)
    ((canonComplexEquiv n).restrictScalars ℝ)

/-- By definition of the induced norm, `‖canonComplexEquiv n η‖ = ‖η‖`. -/
theorem norm_canonComplexEquiv (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    ‖canonComplexEquiv n η‖ = ‖η‖ :=
  rfl

/-- Canonical `ℂ`-linear isometry equivalence
`Multicomplex ℝ (n + 1) ≃ₗᵢ[ℂ] (Fin (2 ^ n) → ℂ)`. -/
noncomputable def canonComplexEquivIsometry (n : ℕ) :
    Multicomplex ℝ (n + 1) ≃ₗᵢ[ℂ] (Fin (2 ^ n) → ℂ) where
  toLinearEquiv := (canonComplexEquiv n).toLinearEquiv
  norm_map' _ := rfl

@[simp]
theorem canonComplexEquivIsometry_apply (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    canonComplexEquivIsometry n η = canonComplexEquiv n η := by
  dsimp [canonComplexEquivIsometry]
  rfl

@[simp]
theorem canonComplexEquivIsometry_symm_apply (n : ℕ) (f : Fin (2 ^ n) → ℂ) :
    (canonComplexEquivIsometry n).symm f = (canonComplexEquiv n).symm f := by
  dsimp [canonComplexEquivIsometry]
  rfl

/-- Completeness of `Multicomplex ℝ (n + 1)` transferred along `canonComplexEquivIsometry n`. -/
noncomputable instance instCompleteSpace (n : ℕ) :
    CompleteSpace (Multicomplex ℝ (n + 1)) :=
  (canonComplexEquivIsometry n).isometry.isUniformInducing.completeSpace
    ((canonComplexEquivIsometry n).surjective.range_eq ▸ isComplete_univ)

/-- Every canonical complex projection is nonexpansive: `‖projℂ n k η‖ ≤ ‖η‖`. -/
theorem norm_projℂ_le_norm (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    ‖projℂ n k η‖ ≤ ‖η‖ := by
  rw [projℂ_apply, ← norm_canonComplexEquiv n η]
  exact norm_le_pi_norm (canonComplexEquiv n η) k

/-- The induced norm on `Multicomplex ℝ (n + 1)` equals the finite supremum of the moduli of
its canonical complex projections `projℂ n k η`. -/
theorem norm_eq_sup_projℂ (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    ‖η‖ = Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ ‖projℂ n k η‖) := by
  apply le_antisymm
  · let M : NNReal := ⟨Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ ‖projℂ n k η‖),
      Finset.le_sup'_of_le _ (Finset.mem_univ 0) (norm_nonneg _)⟩
    change ((Finset.univ.sup fun k ↦ ‖canonComplexEquiv n η k‖₊ : NNReal) : ℝ) ≤ (M : ℝ)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← projℂ_apply]
    exact Finset.le_sup' (fun j ↦ ‖projℂ n j η‖) (Finset.mem_univ k)
  · exact Finset.sup'_le _ _ fun k _ ↦ norm_projℂ_le_norm n k η

/-- Every canonical idempotent `canonIdem ℝ n k` has unit norm `1`. -/
@[simp]
theorem norm_canonIdem (n : ℕ) (k : Fin (2 ^ n)) :
    ‖canonIdem ℝ n k‖ = 1 := by
  rw [norm_eq_sup_projℂ]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [projℂ_canonIdem]
    split_ifs <;> simp
  · calc
      (1 : ℝ) = ‖projℂ n k (canonIdem ℝ n k)‖ := by simp
      _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ ‖projℂ n j (canonIdem ℝ n k)‖) :=
        Finset.le_sup' (fun j ↦ ‖projℂ n j (canonIdem ℝ n k)‖) (Finset.mem_univ k)

/-- Total conjugation is an isometry on `Multicomplex ℝ (n + 1)`. -/
@[simp]
theorem norm_totalConj (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    ‖totalConj ℝ (n + 1) η‖ = ‖η‖ := by
  simp [norm_eq_sup_projℂ]

/-- Norm of a canonical idempotent expansion `∑ k, c k • canonIdem ℝ n k`. -/
theorem norm_sum_canonIdem (n : ℕ) (c : Fin (2 ^ n) → ℂ) :
    ‖∑ k : Fin (2 ^ n), c k • canonIdem ℝ n k‖ =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ ‖c k‖) := by
  rw [norm_eq_sup_projℂ]
  congr 1
  ext k
  classical
  simp [projℂ_canonIdem, Finset.sum_ite_eq]

/-- Continuous `ℂ`-linear projection `P_k : Multicomplex ℝ (n + 1) →L[ℂ] ℂ` onto the `k`-th
canonical idempotent component. -/
noncomputable def projℂCLM (n : ℕ) (k : Fin (2 ^ n)) :
    Multicomplex ℝ (n + 1) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 ^ n) ↦ ℂ) k).comp
    (canonComplexEquivIsometry n).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem projℂCLM_apply (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projℂCLM n k η = projℂ n k η := by
  dsimp [projℂCLM, canonComplexEquivIsometry]
  rfl

/-- The operator norm of `projℂCLM n k` is at most `1`. -/
theorem norm_projℂCLM_le_one (n : ℕ) (k : Fin (2 ^ n)) :
    ‖projℂCLM n k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ ?_
  simpa using norm_projℂ_le_norm n k η

end NormedBanachStructure

section BochnerIntegration

variable {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}

/-- A map `f : α → Multicomplex ℝ (n + 1)` is Bochner integrable with respect to `μ` if and
only if each complex coordinate projection `fun x ↦ projℂ n k (f x)` is Bochner integrable. -/
theorem integrable_iff_forall_projℂ {n : ℕ} {f : α → Multicomplex ℝ (n + 1)} :
    MeasureTheory.Integrable f μ ↔
      ∀ k : Fin (2 ^ n), MeasureTheory.Integrable (fun x ↦ projℂ n k (f x)) μ := by
  rw [← (canonComplexEquivIsometry n).toContinuousLinearEquiv.integrable_comp_iff,
    MeasureTheory.integrable_pi_iff]
  rfl

/-- Canonical projections commute with the Bochner integral on `Multicomplex ℝ (n + 1)`. -/
theorem projℂ_integral {n : ℕ} {f : α → Multicomplex ℝ (n + 1)}
    (hf : MeasureTheory.Integrable f μ) (k : Fin (2 ^ n)) :
    projℂ n k (∫ x, f x ∂μ) = ∫ x, projℂ n k (f x) ∂μ :=
  ((projℂCLM n k).integral_comp_comm hf).symm

/-- Canonical idempotent decomposition of the Bochner integral in `Multicomplex ℝ (n + 1)`. -/
theorem integral_eq_sum_canonIdem {n : ℕ} {f : α → Multicomplex ℝ (n + 1)}
    (hf : MeasureTheory.Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ k : Fin (2 ^ n), (∫ x, projℂ n k (f x) ∂μ) • canonIdem ℝ n k := by
  conv_lhs => rw [canonIdem_repr n (∫ x, f x ∂μ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [projℂ_integral hf k]

/-- Bochner integral of a finite linear combination along the canonical idempotents. -/
theorem integral_sum_canonIdem {n : ℕ} (g : Fin (2 ^ n) → α → ℂ)
    (hg : ∀ k : Fin (2 ^ n), MeasureTheory.Integrable (g k) μ) :
    (∫ x, ∑ k : Fin (2 ^ n), g k x • canonIdem ℝ n k ∂μ) =
      ∑ k : Fin (2 ^ n), (∫ x, g k x ∂μ) • canonIdem ℝ n k := by
  have hproj : ∀ k : Fin (2 ^ n),
      (fun x ↦ projℂ n k (∑ j : Fin (2 ^ n), g j x • canonIdem ℝ n j)) = g k := by
    intro k
    funext x
    classical
    simp [projℂ_canonIdem, Finset.sum_ite_eq]
  have hf : MeasureTheory.Integrable
      (fun x ↦ ∑ j : Fin (2 ^ n), g j x • canonIdem ℝ n j) μ :=
    integrable_iff_forall_projℂ.mpr fun k ↦ by simpa [hproj k] using hg k
  rw [integral_eq_sum_canonIdem hf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hproj k]

end BochnerIntegration

section FunctionalCalculus

/-- Canonical idempotent functional calculus on `Multicomplex ℝ (n + 1)`: applies `f : ℂ → ℂ`
coordinatewise across the canonical idempotent decomposition
`evalFunc n f η = ∑ k, f (projℂ n k η) • canonIdem ℝ n k`. -/
noncomputable def evalFunc (n : ℕ) (f : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    Multicomplex ℝ (n + 1) :=
  ∑ k : Fin (2 ^ n), f (projℂ n k η) • canonIdem ℝ n k

/-- Unapplied definitional formula for `evalFunc`. -/
theorem evalFunc_def (n : ℕ) (f : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n f η = ∑ k : Fin (2 ^ n), f (projℂ n k η) • canonIdem ℝ n k := by
  dsimp [evalFunc]

@[simp]
theorem projℂ_evalFunc (n : ℕ) (f : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) (k : Fin (2 ^ n)) :
    projℂ n k (evalFunc n f η) = f (projℂ n k η) := by
  classical
  rw [evalFunc_def, map_sum]
  simp [projℂ_canonIdem, Finset.sum_ite_eq]

/-- Evaluating the identity function recovers `η`. -/
theorem evalFunc_id (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n id η = η :=
  (canonIdem_repr n η).symm

/-- Evaluating a constant function `fun _ ↦ c` yields `complexToMulticomplex n c`. -/
theorem evalFunc_const (n : ℕ) (c : ℂ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n (fun _ ↦ c) η = complexToMulticomplex n c := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, projℂ_evalFunc, projℂ_complexToMulticomplex]

/-- Additivity of the canonical idempotent functional calculus in `f`. -/
theorem evalFunc_add (n : ℕ) (f g : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n (fun z ↦ f z + g z) η = evalFunc n f η + evalFunc n g η := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, map_add, projℂ_evalFunc, projℂ_evalFunc, projℂ_evalFunc]

/-- Complex scalar homogeneity of the canonical idempotent functional calculus in `f`. -/
theorem evalFunc_smul (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n (fun z ↦ c * f z) η = c • evalFunc n f η := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, map_smul, smul_eq_mul, projℂ_evalFunc, projℂ_evalFunc]

/-- Multiplicativity of the canonical idempotent functional calculus in `f`. -/
theorem evalFunc_mul (n : ℕ) (f g : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n (fun z ↦ f z * g z) η = evalFunc n f η * evalFunc n g η := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, map_mul, projℂ_evalFunc, projℂ_evalFunc, projℂ_evalFunc]

/-- Evaluation of monomial functions `z ↦ z ^ m` agrees with multicomplex powers `η ^ m`. -/
theorem evalFunc_pow (n : ℕ) (m : ℕ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n (fun z ↦ z ^ m) η = η ^ m := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, map_pow, projℂ_evalFunc]

/-- Composition law `evalFunc n (g ∘ f) η = evalFunc n g (evalFunc n f η)`. -/
theorem evalFunc_comp (n : ℕ) (g f : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    evalFunc n (g ∘ f) η = evalFunc n g (evalFunc n f η) := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, projℂ_evalFunc, projℂ_evalFunc, projℂ_evalFunc,
    Function.comp_apply]

/-- Compatibility with the canonical complex embedding `complexToMulticomplex n`. -/
theorem evalFunc_complexToMulticomplex (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    evalFunc n f (complexToMulticomplex n z) = complexToMulticomplex n (f z) := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, projℂ_evalFunc, projℂ_complexToMulticomplex,
    projℂ_complexToMulticomplex]

/-- Norm formula for `evalFunc n f η`. -/
theorem norm_evalFunc (n : ℕ) (f : ℂ → ℂ) (η : Multicomplex ℝ (n + 1)) :
    ‖evalFunc n f η‖ =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ ‖f (projℂ n k η)‖) := by
  rw [norm_eq_sup_projℂ]
  simp

/-- Power-series summation theorem: if `∑' m, c m * (projℂ n k η) ^ m = f (projℂ n k η)` in the
sense of `HasSum` for every canonical projection `k`, then
`∑' m, c m • η ^ m = evalFunc n f η` in `Multicomplex ℝ (n + 1)`. -/
theorem hasSum_evalFunc (n : ℕ) (f : ℂ → ℂ) (c : ℕ → ℂ) (η : Multicomplex ℝ (n + 1))
    (h : ∀ k : Fin (2 ^ n), HasSum (fun m ↦ c m * (projℂ n k η) ^ m) (f (projℂ n k η))) :
    HasSum (fun m ↦ c m • η ^ m) (evalFunc n f η) := by
  have hsum := hasSum_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (2 ^ n)))) ↦
    (h k).smul_const (canonIdem ℝ n k)
  have hterm : (fun m ↦ ∑ k : Fin (2 ^ n), (c m * (projℂ n k η) ^ m) • canonIdem ℝ n k) =
      fun m ↦ c m • η ^ m := by
    funext m
    calc
      ∑ k : Fin (2 ^ n), (c m * (projℂ n k η) ^ m) • canonIdem ℝ n k
          = ∑ k : Fin (2 ^ n), c m • (projℂ n k (η ^ m) • canonIdem ℝ n k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_pow, mul_smul]
      _ = c m • ∑ k : Fin (2 ^ n), projℂ n k (η ^ m) • canonIdem ℝ n k := by
            rw [← Finset.smul_sum]
      _ = c m • η ^ m := by
            rw [← canonIdem_repr n (η ^ m)]
  rwa [hterm] at hsum

end FunctionalCalculus

section Witnesses

private theorem projℂ_bicomplex_unit0 (k : Fin (2 ^ 1)) :
    projℂ 1 k (unit ℝ 2 0) = Complex.I := by
  rw [← complexToMulticomplex_I 1, projℂ_complexToMulticomplex]

private theorem projℂ_bicomplex_unit1 (k : Fin (2 ^ 1)) :
    projℂ 1 k (unit ℝ 2 1) = if k = 0 then -Complex.I else Complex.I := by
  have hu1 : unit ℝ 2 1 = omegaSucc ℝ 1 := unit_last 1
  have hstd : stdEquivProd ℝ 0 (omegaSucc ℝ 1) = (-unit ℝ 1 0, unit ℝ 1 0) := by
    have h0 : omegaSucc ℝ 0 = unit ℝ 1 0 := (unit_last 0).symm
    simp [stdEquivProd_apply, h0]
  rw [projℂ_apply, hu1]
  fin_cases k
  · change equivComplex (canonAlgEquiv ℝ 0 (stdEquivProd ℝ 0 (omegaSucc ℝ 1)).1 0) = -Complex.I
    rw [hstd, canonAlgEquiv_zero_apply, map_neg, equivComplex_unit]
  · change equivComplex (canonAlgEquiv ℝ 0 (stdEquivProd ℝ 0 (omegaSucc ℝ 1)).2 0) = Complex.I
    rw [hstd, canonAlgEquiv_zero_apply, equivComplex_unit]

/-- Concrete non-degenerate witness in the real bicomplex algebra `Multicomplex ℝ 2`:
supremum norm computation `‖i_0 + 2 i_1‖ = 3`, unit norm of `canonIdem ℝ 1 0`, exponential
functional calculus evaluation `exp(i_0 i_1) = e • e_0 + e⁻¹ • e_1`, and Bochner integration
over `(0, ∞)`. -/
theorem bicomplex_normed_witness :
    ‖unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1‖ = 3 ∧
      ‖canonIdem ℝ 1 0‖ = 1 ∧
      evalFunc 1 Complex.exp (unit ℝ 2 0 * unit ℝ 2 1) =
        Real.exp 1 • canonIdem ℝ 1 0 + Real.exp (-1) • canonIdem ℝ 1 1 ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • (1 + unit ℝ 2 0 * unit ℝ 2 1)) =
        (2 : ℝ) • canonIdem ℝ 1 0 := by
  have hnorm_lin : ‖unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1‖ = 3 := by
    rw [norm_eq_sup_projℂ]
    have hsmul : (2 : ℝ) • unit ℝ 2 1 = ((2 : ℝ) : ℂ) • unit ℝ 2 1 :=
      (IsScalarTower.algebraMap_smul ℂ (2 : ℝ) (unit ℝ 2 1)).symm
    have h0 : ‖projℂ 1 0 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖ = 1 := by
      rw [hsmul, map_add, map_smul, projℂ_bicomplex_unit0, projℂ_bicomplex_unit1]
      simp only [↓reduceIte, smul_eq_mul]
      have hneg : Complex.I + ((2 : ℝ) : ℂ) * -Complex.I = -Complex.I := by push_cast; ring
      rw [hneg, norm_neg, Complex.norm_I]
    have h1 : ‖projℂ 1 1 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖ = 3 := by
      rw [hsmul, map_add, map_smul, projℂ_bicomplex_unit0, projℂ_bicomplex_unit1]
      simp only [one_ne_zero, ↓reduceIte, smul_eq_mul]
      have hthree : Complex.I + ((2 : ℝ) : ℂ) * Complex.I = (3 : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hthree, norm_mul, Complex.norm_I, mul_one]
      norm_num
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k
      · change ‖projℂ 1 0 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖ ≤ 3
        rw [h0]
        norm_num
      · change ‖projℂ 1 1 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖ ≤ 3
        rw [h1]
    · calc
        (3 : ℝ) = ‖projℂ 1 1 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖ := h1.symm
        _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty
              (fun k ↦ ‖projℂ 1 k (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖) :=
          Finset.le_sup' (fun k ↦ ‖projℂ 1 k (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)‖)
            (Finset.mem_univ (1 : Fin (2 ^ 1)))
  have hnorm_idem : ‖canonIdem ℝ 1 0‖ = 1 := norm_canonIdem 1 0
  have hexp : evalFunc 1 Complex.exp (unit ℝ 2 0 * unit ℝ 2 1) =
      Real.exp 1 • canonIdem ℝ 1 0 + Real.exp (-1) • canonIdem ℝ 1 1 := by
    rw [evalFunc_def]
    change ∑ k : Fin 2, Complex.exp (projℂ 1 k (unit ℝ 2 0 * unit ℝ 2 1)) • canonIdem ℝ 1 k = _
    rw [Fin.sum_univ_two]
    have hp0 : projℂ 1 0 (unit ℝ 2 0 * unit ℝ 2 1) = 1 := by
      rw [map_mul, projℂ_bicomplex_unit0, projℂ_bicomplex_unit1]
      simp
    have hp1 : projℂ 1 1 (unit ℝ 2 0 * unit ℝ 2 1) = -1 := by
      rw [map_mul, projℂ_bicomplex_unit0, projℂ_bicomplex_unit1]
      simp
    rw [hp0, hp1]
    have he1 : Complex.exp (1 : ℂ) • canonIdem ℝ 1 0 = Real.exp 1 • canonIdem ℝ 1 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
      exact algebraMap_smul ℂ (Real.exp 1) (canonIdem ℝ 1 0)
    have hem1 : Complex.exp (-1 : ℂ) • canonIdem ℝ 1 1 = Real.exp (-1) • canonIdem ℝ 1 1 := by
      have hc : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
      rw [hc, ← Complex.ofReal_exp]
      exact algebraMap_smul ℂ (Real.exp (-1)) (canonIdem ℝ 1 1)
    rw [he1, hem1]
  have hint : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • (1 + unit ℝ 2 0 * unit ℝ 2 1)) =
      (2 : ℝ) • canonIdem ℝ 1 0 := by
    have hidem0 : canonIdem ℝ 1 0 = stdGamma ℝ 0 := by
      have h := canonIdem_succ_inl (R := ℝ) 0 0
      rw [finTwoPowEquiv_inl_zero, canonIdem_zero, map_one, one_mul] at h
      exact h
    have hvec : (1 + unit ℝ 2 0 * unit ℝ 2 1 : Multicomplex ℝ 2) = (2 : ℝ) • canonIdem ℝ 1 0 := by
      rw [hidem0, stdGamma_def]
      have hinv : (⅟(2 : ℝ)) = (2 : ℝ)⁻¹ := invOf_eq_inv (2 : ℝ)
      rw [hinv, smul_smul]
      simp
    let g : Fin (2 ^ 1) → ℝ → ℂ := fun k x ↦ if k = 0 then (2 : ℂ) * Real.exp (-x) else 0
    have hfun : (fun x : ℝ ↦ Real.exp (-x) • (1 + unit ℝ 2 0 * unit ℝ 2 1)) =
        fun x : ℝ ↦ ∑ k : Fin (2 ^ 1), g k x • canonIdem ℝ 1 k := by
      funext x
      change Real.exp (-x) • (1 + unit ℝ 2 0 * unit ℝ 2 1) =
        ∑ k : Fin 2, (if k = 0 then (2 : ℂ) * Real.exp (-x) else 0) • canonIdem ℝ 1 k
      rw [Fin.sum_univ_two, hvec]
      simp only [↓reduceIte, one_ne_zero, zero_smul, add_zero]
      rw [← IsScalarTower.algebraMap_smul ℂ (Real.exp (-x)),
        ← IsScalarTower.algebraMap_smul ℂ (2 : ℝ), smul_smul]
      congr 1
      simp [mul_comm]
    have hg : ∀ k : Fin (2 ^ 1),
        MeasureTheory.Integrable (g k)
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) := by
      intro k
      fin_cases k
      · change MeasureTheory.IntegrableOn (fun x : ℝ ↦ (2 : ℂ) * Real.exp (-x)) (Set.Ioi 0)
        exact ((integrableOn_exp_neg_Ioi 0).ofReal).const_mul (2 : ℂ)
      · change MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (0 : ℂ)) (Set.Ioi 0)
        exact MeasureTheory.integrableOn_zero
    rw [hfun, integral_sum_canonIdem g hg]
    change ∑ k : Fin 2, (∫ x in Set.Ioi (0 : ℝ), g k x) • canonIdem ℝ 1 k = _
    rw [Fin.sum_univ_two]
    simp only [g, ↓reduceIte, one_ne_zero, MeasureTheory.integral_zero, zero_smul, add_zero]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_exp_neg_Ioi_zero,
      ← IsScalarTower.algebraMap_smul ℂ (2 : ℝ)]
    congr 1
    simp
  exact ⟨hnorm_lin, hnorm_idem, hexp, hint⟩

end Witnesses

end Multicomplex
