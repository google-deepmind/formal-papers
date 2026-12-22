module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Compatible Mixed Problems and Saddle-Point Least Squares Finite Elements

This module develops Hilbert-space theory for compatible mixed variational problems (`B u = F`)
and the Saddle-Point Least Squares (SPLS) discretization, building on
`PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi`:

1. **Riesz-represented constraint operator**: `ContinuousLinearMap.rieszBilinearOp` associating
   `B : V →L[ℝ] Q` with `b : V →L[ℝ] Q →L[ℝ] ℝ`, preserving kernels, operator norm, and
   surjectivity under `b.flip.SatisfiesInfSupWith m`.
2. **Compatible mixed well-posedness**: unique solvability, `compatibleSolution`, sharp `‖F‖ / m`
   stability, and equivalence with a saddle-point formulation on `b.ker`.
3. **Discrete Petrov–Galerkin and Saddle-Point Least Squares (SPLS)**: well-posedness of
   `splsSolution` (`splsResidual`, `splsPrimal`) on closed subspaces `V_h × M_h`, sharp two-sided
   error estimates `‖w_h‖ / M ≤ ‖u - u_h‖ ≤ (M / m_h) * Metric.infDist u M_h` via orthogonal
   projection onto `b.discreteConstraintKer V_h M_h` and the Kato–Szyld idempotent bound, and the
   corresponding estimates under an equivalent inner-product form `a` on `V_h`.
4. **Domain-authentic non-vacuity and separation witnesses**: explicit witnesses on
   `EuclideanSpace ℝ (Fin 2)` showing `w_h ≠ 0`, `m_h < M`, non-orthogonal oblique projection,
   and sharpness of the equivalent-form estimate.

## Main declarations

- `ContinuousLinearMap.rieszBilinearOp`, `ContinuousLinearMap.rieszBilinearOp_def`,
  `ContinuousLinearMap.inner_rieszBilinearOp`, `ContinuousLinearMap.ker_rieszBilinearOp`,
  `ContinuousLinearMap.norm_rieszBilinearOp_le`,
  `ContinuousLinearMap.surjective_rieszBilinearOp`.
- `ContinuousLinearMap.existsUnique_of_compatible_infSup`,
  `ContinuousLinearMap.compatibleSolution`, `ContinuousLinearMap.compatibleSolution_def`,
  `ContinuousLinearMap.apply_compatibleSolution`, `ContinuousLinearMap.eq_compatibleSolution`,
  `ContinuousLinearMap.norm_compatibleSolution_le`,
  `ContinuousLinearMap.compatible_eq_saddlePoint_iff`.
- `ContinuousLinearMap.discreteCompatible_of_ker_subset`,
  `ContinuousLinearMap.existsUnique_pg_of_discreteInfSup_of_ker_subset`,
  `ContinuousLinearMap.existsUnique_spls`, `ContinuousLinearMap.splsSolution`,
  `ContinuousLinearMap.splsResidual`, `ContinuousLinearMap.splsPrimal`,
  `ContinuousLinearMap.eq_splsSolution`, `ContinuousLinearMap.spls_error_bounds`,
  `ContinuousLinearMap.spls_error_bounds_compatible`.
- `ContinuousLinearMap.existsUnique_spls_with_form`,
  `ContinuousLinearMap.splsWithFormSolution`, `ContinuousLinearMap.splsWithFormResidual`,
  `ContinuousLinearMap.splsWithFormPrimal`, `ContinuousLinearMap.eq_splsWithFormSolution`,
  `ContinuousLinearMap.spls_error_bounds_with_form`.
- `ContinuousLinearMap.splsWitnessForm`, `ContinuousLinearMap.splsWitnessForm_apply`,
  `ContinuousLinearMap.spls_witness_nondegenerate`,
  `ContinuousLinearMap.spls_nonorthogonal_witness`.

## References

* Constantin Bacuta, Daniel Hayes, Tyler O'Grady, *Notes on Finite Element Discretization for a
  Model Convection-Diffusion Problem*, arXiv:2302.07809 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Riesz-Represented Constraint Operator -/

section RieszOp

variable {V Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Riesz-represented constraint operator `B : V →L[ℝ] Q` satisfying `⟪B v, q⟫_ℝ = b v q` for
all `v : V` and `q : Q`. -/
def rieszBilinearOp (b : V →L[ℝ] Q →L[ℝ] ℝ) : V →L[ℝ] Q :=
  (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b

/-- Definitional unfolding of `ContinuousLinearMap.rieszBilinearOp`. -/
lemma rieszBilinearOp_def (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    b.rieszBilinearOp =
      (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b :=
  by rfl

/-- Fundamental inner-product identity `⟪b.rieszBilinearOp v, q⟫_ℝ = b v q`. -/
@[simp, grind =]
theorem inner_rieszBilinearOp (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : V) (q : Q) :
    ⟪b.rieszBilinearOp v, q⟫_ℝ = b v q := by
  rw [rieszBilinearOp_def, comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- The kernel of `b.rieszBilinearOp` coincides with `b.ker`. -/
theorem ker_rieszBilinearOp (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    (b.rieszBilinearOp).ker = b.ker := by
  ext v
  simp only [LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext q
    have hv : b.rieszBilinearOp v = 0 := h
    have hq : ⟪b.rieszBilinearOp v, q⟫_ℝ = 0 := by rw [hv, inner_zero_left]
    rw [inner_rieszBilinearOp] at hq
    exact hq
  · apply (InnerProductSpace.toDual ℝ Q).injective
    ext q
    change ⟪b.rieszBilinearOp v, q⟫_ℝ = ⟪(0 : Q), q⟫_ℝ
    have hv : b v = 0 := h
    rw [inner_rieszBilinearOp, inner_zero_left, hv, zero_apply]

/-- Pointwise norm isometry `‖b.rieszBilinearOp v‖ = ‖b v‖`. -/
theorem norm_rieszBilinearOp_apply (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : V) :
    ‖b.rieszBilinearOp v‖ = ‖b v‖ := by
  rw [rieszBilinearOp_def, comp_apply]
  exact (InnerProductSpace.toDual ℝ Q).symm.norm_map (b v)

/-- Operator norm bound `‖b.rieszBilinearOp‖ ≤ ‖b‖`. -/
theorem norm_rieszBilinearOp_le (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    ‖b.rieszBilinearOp‖ ≤ ‖b‖ := by
  refine opNorm_le_bound _ (norm_nonneg b) fun v ↦ ?_
  rw [norm_rieszBilinearOp_apply]
  exact b.le_opNorm v

end RieszOp

section RieszSurjective

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Under the adjoint inf–sup condition `b.flip.SatisfiesInfSupWith m`, the Riesz-represented
constraint operator `b.rieszBilinearOp : V →L[ℝ] Q` is surjective. -/
theorem surjective_rieszBilinearOp {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) :
    Function.Surjective b.rieszBilinearOp := by
  intro q
  let a : V →L[ℝ] V →L[ℝ] ℝ := realInnerForm V
  have ha : ∀ v ∈ b.ker, 1 * ‖v‖ ^ 2 ≤ a v v := fun v _ ↦ by
    rw [one_mul, realInnerForm_apply, real_inner_self_eq_norm_sq]
  obtain ⟨⟨v, _⟩, ⟨_, hv⟩, -⟩ :=
    existsUnique_saddlePoint zero_lt_one ha hm 0 (InnerProductSpace.toDual ℝ Q q)
  refine ⟨v, ext_inner_right ℝ fun q' ↦ ?_⟩
  rw [inner_rieszBilinearOp]
  exact hv q'

end RieszSurjective

/-! ### 2. Compatible Mixed Problem Well-Posedness -/

section Compatible

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- **Compatible Mixed Problem Well-Posedness.** Under `b.flip.SatisfiesInfSupWith m`, for any
compatible functional `F : StrongDual ℝ V` vanishing on `b.ker`, there exists a unique `u : Q`
solving `b v u = F v` for all `v : V`. -/
theorem existsUnique_of_compatible_infSup {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    ∃! u : Q, ∀ v : V, b v u = F v := by
  let a : V →L[ℝ] V →L[ℝ] ℝ := realInnerForm V
  have ha : ∀ v ∈ b.ker, 1 * ‖v‖ ^ 2 ≤ a v v := fun v _ ↦ by
    rw [one_mul, realInnerForm_apply, real_inner_self_eq_norm_sq]
  obtain ⟨⟨w, u⟩, ⟨hw1, hw2⟩, -⟩ := existsUnique_saddlePoint zero_lt_one ha hm F 0
  have hw_ker : w ∈ b.ker := by
    rw [LinearMap.mem_ker]
    ext q
    exact hw2 q
  have hw_inner : ⟪w, w⟫_ℝ = 0 := by
    have h1 := hw1 w
    have hbw : b w u = 0 := hw2 u
    have hFw : F w = 0 := hcomp w hw_ker
    simp only [a, realInnerForm_apply] at h1
    linarith
  have hw0 : w = 0 := inner_self_eq_zero.mp hw_inner
  refine ⟨u, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · have h1 := hw1 v
    simp only [a, realInnerForm_apply, hw0, inner_zero_left, zero_add] at h1
    exact h1
  · have hdiff : b.flip (u' - u) = 0 := by
      ext v
      have h1 := hw1 v
      simp only [a, realInnerForm_apply, hw0, inner_zero_left, zero_add] at h1
      simp [hu' v, h1]
    exact sub_eq_zero.mp (hm.injective (hdiff.trans (map_zero b.flip).symm))

/-- Unique solution `u : Q` of the compatible mixed problem `∀ v : V, b v u = F v`. -/
def compatibleSolution (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) : Q :=
  (existsUnique_of_compatible_infSup hm hcomp).choose

/-- Definitional unfolding of `ContinuousLinearMap.compatibleSolution`. -/
lemma compatibleSolution_def (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    b.compatibleSolution hm hcomp = (existsUnique_of_compatible_infSup hm hcomp).choose := by
  rfl

/-- Variational equation satisfied by `ContinuousLinearMap.compatibleSolution`. -/
@[simp, grind =]
theorem apply_compatibleSolution (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) (v : V) :
    b v (b.compatibleSolution hm hcomp) = F v := by
  rw [compatibleSolution_def]
  exact (existsUnique_of_compatible_infSup hm hcomp).choose_spec.1 v

/-- Uniqueness characterization of `ContinuousLinearMap.compatibleSolution`. -/
theorem eq_compatibleSolution {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) {u : Q} (hu : ∀ v : V, b v u = F v) :
    u = b.compatibleSolution hm hcomp := by
  rw [compatibleSolution_def]
  exact (existsUnique_of_compatible_infSup hm hcomp).choose_spec.2 u hu

/-- Sharp a priori stability bound `‖b.compatibleSolution hm hcomp‖ ≤ ‖F‖ / m`. -/
theorem norm_compatibleSolution_le (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    ‖b.compatibleSolution hm hcomp‖ ≤ ‖F‖ / m := by
  have hflip : b.flip (b.compatibleSolution hm hcomp) = F := by
    ext v
    exact b.apply_compatibleSolution hm hcomp v
  have hmul : m * ‖b.compatibleSolution hm hcomp‖ ≤ ‖F‖ := by
    simpa [hflip] using hm.mul_norm_le (b.compatibleSolution hm hcomp)
  exact (le_div_iff₀' hm.pos).mpr hmul

end Compatible

section CompatibleSaddle

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Under kernel coercivity of `a` and compatibility of `F` on `b.ker`, the saddle-point system
is equivalent to `w = 0` together with `∀ v : V, b v p = F v`. -/
theorem compatible_eq_saddlePoint_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) (w : V) (p : Q) :
    ((∀ v : V, a w v + b v p = F v) ∧ (∀ q : Q, b w q = 0)) ↔
      w = 0 ∧ ∀ v : V, b v p = F v := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hw0, hp⟩ ↦ ?_⟩
  · have hw_ker : w ∈ b.ker := by
      rw [LinearMap.mem_ker]
      ext q
      exact h2 q
    have haww : a w w = 0 := by
      have h := h1 w
      have hbw : b w p = 0 := h2 p
      have hFw : F w = 0 := hcomp w hw_ker
      linarith
    have hsq : α * ‖w‖ ^ 2 ≤ 0 := haww ▸ ha w hw_ker
    have hw0 : w = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq hα)
        (sq_nonneg _)))
    refine ⟨hw0, fun v ↦ ?_⟩
    have hv := h1 v
    rw [hw0, map_zero, zero_apply, zero_add] at hv
    exact hv
  · refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · rw [hw0, map_zero, zero_apply, zero_add]
      exact hp v
    · rw [hw0, map_zero, zero_apply]

end CompatibleSaddle

/-! ### 3. Discrete Petrov–Galerkin and Saddle-Point Least Squares (SPLS) -/

section DiscretePG

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Compatibility transfers to `V_h × M_h` whenever `b.discreteConstraintKer V_h M_h ⊆ b.ker`. -/
theorem discreteCompatible_of_ker_subset {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) (M_h : Submodule ℝ Q)
    (hker : ∀ v_h ∈ b.discreteConstraintKer V_h M_h, (v_h : V) ∈ b.ker)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) :
    ∀ v_h ∈ (b.bilinearComp V_h.subtypeL M_h.subtypeL).ker, (F.comp V_h.subtypeL) v_h = 0 :=
  fun v_h hv_h ↦ hcomp v_h.val (hker v_h (by rwa [discreteConstraintKer_def]))

/-- Discrete Petrov–Galerkin well-posedness from discrete inf–sup stability and kernel
inclusion `Z_h ⊆ b.ker`. -/
theorem existsUnique_pg_of_discreteInfSup_of_ker_subset {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hker : ∀ v_h ∈ b.discreteConstraintKer V_h M_h, (v_h : V) ∈ b.ker)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) :
    ∃! u_h : M_h, ∀ v_h : V_h, b v_h.val u_h.val = F v_h.val :=
  existsUnique_of_compatible_infSup hm_h
    (discreteCompatible_of_ker_subset V_h M_h hker hcomp)

end DiscretePG

section SPLS

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- **Existence and Uniqueness of the Saddle-Point Least Squares (SPLS) System.** On closed
subspaces `V_h ≤ V` and `M_h ≤ Q` satisfying the discrete LBB condition `hm_h`, for every
`F : StrongDual ℝ V` there exists a unique `(w_h, u_h) : V_h × M_h` solving
`⟪w_h, v_h⟫_ℝ + b v_h u_h = F v_h` (`∀ v_h : V_h`) and `b w_h q_h = 0` (`∀ q_h : M_h`). -/
theorem existsUnique_spls {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    ∃! wu : V_h × M_h,
      (∀ v_h : V_h, ⟪wu.1.val, v_h.val⟫_ℝ + b v_h.val wu.2.val = F v_h.val) ∧
      (∀ q_h : M_h, b wu.1.val q_h.val = 0) := by
  let a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ := realInnerForm V_h
  let b_h : V_h →L[ℝ] M_h →L[ℝ] ℝ := b.bilinearComp V_h.subtypeL M_h.subtypeL
  have ha_h : ∀ v_h ∈ b_h.ker, 1 * ‖v_h‖ ^ 2 ≤ a_h v_h v_h := fun v_h _ ↦ by
    rw [one_mul, realInnerForm_apply, real_inner_self_eq_norm_sq]
  simpa [a_h, b_h, Submodule.coe_inner] using
    existsUnique_saddlePoint zero_lt_one ha_h hm_h (F.comp V_h.subtypeL) 0

/-- Unique solution pair `(w_h, u_h) : V_h × M_h` of the SPLS variational system. -/
def splsSolution (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) : V_h × M_h :=
  (existsUnique_spls V_h M_h hm_h F).choose

/-- Definitional unfolding of `ContinuousLinearMap.splsSolution`. -/
lemma splsSolution_def (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    b.splsSolution V_h M_h hm_h F = (existsUnique_spls V_h M_h hm_h F).choose := by rfl

/-- Residual Riesz component `w_h : V_h` of the SPLS solution. -/
def splsResidual (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) : V_h :=
  (b.splsSolution V_h M_h hm_h F).1

/-- Definitional unfolding of `ContinuousLinearMap.splsResidual`. -/
lemma splsResidual_def (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    b.splsResidual V_h M_h hm_h F = (b.splsSolution V_h M_h hm_h F).1 := by rfl

/-- Primal discrete approximation `u_h : M_h` of the SPLS solution. -/
def splsPrimal (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) : M_h :=
  (b.splsSolution V_h M_h hm_h F).2

/-- Definitional unfolding of `ContinuousLinearMap.splsPrimal`. -/
lemma splsPrimal_def (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    b.splsPrimal V_h M_h hm_h F = (b.splsSolution V_h M_h hm_h F).2 := by rfl

/-- First projection of `ContinuousLinearMap.splsSolution` is `splsResidual`. -/
@[simp, grind =]
lemma splsSolution_fst (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    (b.splsSolution V_h M_h hm_h F).1 = b.splsResidual V_h M_h hm_h F := by rfl

/-- Second projection of `ContinuousLinearMap.splsSolution` is `splsPrimal`. -/
@[simp, grind =]
lemma splsSolution_snd (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    (b.splsSolution V_h M_h hm_h F).2 = b.splsPrimal V_h M_h hm_h F := by rfl

/-- First SPLS variational equation: `⟪w_h, v_h⟫_ℝ + b v_h u_h = F v_h` for all `v_h : V_h`. -/
@[simp, grind =]
theorem splsResidual_eq (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) (v_h : V_h) :
    ⟪(b.splsResidual V_h M_h hm_h F).val, v_h.val⟫_ℝ +
      b v_h.val (b.splsPrimal V_h M_h hm_h F).val = F v_h.val := by
  rw [splsResidual_def, splsPrimal_def, splsSolution_def]
  exact (existsUnique_spls V_h M_h hm_h F).choose_spec.1.1 v_h

/-- Second SPLS variational equation: `b w_h q_h = 0` for all `q_h : M_h`. -/
@[simp, grind =]
theorem splsConstraint_eq (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) (q_h : M_h) :
    b (b.splsResidual V_h M_h hm_h F).val q_h.val = 0 := by
  rw [splsResidual_def, splsSolution_def]
  exact (existsUnique_spls V_h M_h hm_h F).choose_spec.1.2 q_h

/-- Uniqueness characterization of `ContinuousLinearMap.splsSolution`. -/
theorem eq_splsSolution {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    {F : StrongDual ℝ V} {wu : V_h × M_h}
    (h1 : ∀ v_h : V_h, ⟪wu.1.val, v_h.val⟫_ℝ + b v_h.val wu.2.val = F v_h.val)
    (h2 : ∀ q_h : M_h, b wu.1.val q_h.val = 0) :
    wu = b.splsSolution V_h M_h hm_h F := by
  rw [splsSolution_def]
  exact (existsUnique_spls V_h M_h hm_h F).choose_spec.2 wu ⟨h1, h2⟩

/-- **Sharp Two-Sided SPLS Error Estimate (Xu–Zikatanov / Bacuta–Qirko).**
Let `V_h ≤ V` and `M_h ≤ Q` be closed subspaces with `Nontrivial M_h`, satisfying discrete LBB
stability `hm_h` with constant `m_h > 0`, and continuity `|b v q| ≤ M * ‖v‖ * ‖q‖` with `M > 0`.
If `u : Q` satisfies `∀ v_h : V_h, b v_h u = F v_h`, then the SPLS solution `(w_h, u_h)` satisfies
`‖w_h‖ / M ≤ ‖u - u_h‖` and `‖u - u_h‖ ≤ (M / m_h) * Metric.infDist u M_h`. -/
theorem spls_error_bounds {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] [Nontrivial M_h]
    {m_h M : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hM_pos : 0 < M) (hM : ∀ v q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v_h : V_h, b v_h.val u = F v_h.val) :
    ‖(b.splsResidual V_h M_h hm_h F).val‖ / M ≤ ‖u - (b.splsPrimal V_h M_h hm_h F).val‖ ∧
      ‖u - (b.splsPrimal V_h M_h hm_h F).val‖ ≤ (M / m_h) * Metric.infDist u (M_h : Set Q) := by
  let w_h := b.splsResidual V_h M_h hm_h F
  let u_h := b.splsPrimal V_h M_h hm_h F
  have hlower : ‖w_h.val‖ / M ≤ ‖u - u_h.val‖ := by
    have hres := b.splsResidual_eq V_h M_h hm_h F w_h
    have hsq : ‖w_h.val‖ ^ 2 = b w_h.val (u - u_h.val) := by
      have hbw : b w_h.val (u - u_h.val) = b w_h.val u - b w_h.val u_h.val :=
          (b w_h.val).map_sub u u_h.val
      rw [← real_inner_self_eq_norm_sq, hbw, hu w_h]
      linarith
    have hle : ‖w_h.val‖ ^ 2 ≤ (M * ‖u - u_h.val‖) * ‖w_h.val‖ := by
      calc ‖w_h.val‖ ^ 2 = b w_h.val (u - u_h.val) := hsq
        _ ≤ |b w_h.val (u - u_h.val)| := le_abs_self _
        _ ≤ M * ‖w_h.val‖ * ‖u - u_h.val‖ := hM w_h.val (u - u_h.val)
        _ = (M * ‖u - u_h.val‖) * ‖w_h.val‖ := by ring
    by_cases hw0 : ‖w_h.val‖ = 0
    · rw [hw0, zero_div]
      exact norm_nonneg _
    · have hw_pos : 0 < ‖w_h.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hlin : ‖w_h.val‖ ≤ M * ‖u - u_h.val‖ := by
        refine le_of_mul_le_mul_right ?_ hw_pos
        simpa [sq] using hle
      exact (div_le_iff₀' hM_pos).mpr hlin
  let Z_h : Submodule ℝ V_h := b.discreteConstraintKer V_h M_h
  have hZ_closed : IsClosed (Z_h : Set V_h) := by
    rw [show Z_h = (b.bilinearComp V_h.subtypeL M_h.subtypeL).ker from
      b.discreteConstraintKer_def V_h M_h]
    exact (b.bilinearComp V_h.subtypeL M_h.subtypeL).isClosed_ker
  have : CompleteSpace Z_h := hZ_closed.completeSpace_coe
  let P_lin : Q →ₗ[ℝ] Q :=
    { toFun z := (b.splsPrimal V_h M_h hm_h (b.flip z)).val
      map_add' z₁ z₂ := by
        let w₁ := b.splsResidual V_h M_h hm_h (b.flip z₁)
        let u₁ := b.splsPrimal V_h M_h hm_h (b.flip z₁)
        let w₂ := b.splsResidual V_h M_h hm_h (b.flip z₂)
        let u₂ := b.splsPrimal V_h M_h hm_h (b.flip z₂)
        have heq := b.eq_splsSolution V_h M_h hm_h (F := b.flip (z₁ + z₂))
          (wu := (w₁ + w₂, u₁ + u₂))
          (fun v_h ↦ by
            have h1 := b.splsResidual_eq V_h M_h hm_h (b.flip z₁) v_h
            have h2 := b.splsResidual_eq V_h M_h hm_h (b.flip z₂) v_h
            change ⟪w₁.val + w₂.val, v_h.val⟫_ℝ + b v_h.val (u₁.val + u₂.val) = b v_h.val (z₁ + z₂)
            rw [inner_add_left, map_add, map_add]
            change ⟪w₁.val, v_h.val⟫_ℝ + ⟪w₂.val, v_h.val⟫_ℝ + (b v_h.val u₁.val +
                b v_h.val u₂.val) =
              (b.flip z₁) v_h.val + (b.flip z₂) v_h.val
            linarith)
          (fun q_h ↦ by
            have h1 := b.splsConstraint_eq V_h M_h hm_h (b.flip z₁) q_h
            have h2 := b.splsConstraint_eq V_h M_h hm_h (b.flip z₂) q_h
            change b (w₁.val + w₂.val) q_h.val = 0
            rw [map_add, add_apply]
            change b w₁.val q_h.val + b w₂.val q_h.val = 0
            rw [h1, h2, add_zero])
        have hsnd := congrArg (fun p : V_h × M_h ↦ p.2.val) heq
        simpa [u₁, u₂] using hsnd.symm
      map_smul' c z := by
        let w₁ := b.splsResidual V_h M_h hm_h (b.flip z)
        let u₁ := b.splsPrimal V_h M_h hm_h (b.flip z)
        have heq := b.eq_splsSolution V_h M_h hm_h (F := b.flip (c • z)) (wu := (c • w₁, c • u₁))
          (fun v_h ↦ by
            have h1 := b.splsResidual_eq V_h M_h hm_h (b.flip z) v_h
            change ⟪c • w₁.val, v_h.val⟫_ℝ + b v_h.val (c • u₁.val) = b v_h.val (c • z)
            rw [real_inner_smul_left, map_smul, map_smul]
            change c * ⟪w₁.val, v_h.val⟫_ℝ + c * b v_h.val u₁.val = c * (b.flip z) v_h.val
            rw [← mul_add, h1])
          (fun q_h ↦ by
            have h1 := b.splsConstraint_eq V_h M_h hm_h (b.flip z) q_h
            change b (c • w₁.val) q_h.val = 0
            rw [map_smul, smul_apply, smul_eq_mul]
            change c * b w₁.val q_h.val = 0
            rw [h1, mul_zero])
        have hsnd := congrArg (fun p : V_h × M_h ↦ p.2.val) heq
        simpa [u₁] using hsnd.symm }
  have hP_sharp (z : Q) : ‖P_lin z‖ ≤ (M / m_h) * ‖z‖ := by
    let w_z := b.splsResidual V_h M_h hm_h (b.flip z)
    let p_z := b.splsPrimal V_h M_h hm_h (b.flip z)
    have hw_z_mem : w_z ∈ Z_h :=
      mem_discreteConstraintKer_iff.mpr fun q_h hq_h ↦
        b.splsConstraint_eq V_h M_h hm_h (b.flip z) ⟨q_h, hq_h⟩
    have hflip_le : ‖(b.bilinearComp V_h.subtypeL M_h.subtypeL).flip p_z‖ ≤ M * ‖z‖ := by
      refine opNorm_le_bound _ (mul_nonneg hM_pos.le (norm_nonneg z)) fun v_h ↦ ?_
      let v_proj : V_h := Z_h.starProjection v_h
      let v_perp : V_h := v_h - v_proj
      have hv_proj_mem : v_proj ∈ Z_h := Z_h.starProjection_apply_mem v_h
      have hbv_proj : b v_proj.val p_z.val = 0 :=
        mem_discreteConstraintKer_iff.mp hv_proj_mem p_z.val p_z.property
      have hw_perp : ⟪w_z.val, v_perp.val⟫_ℝ = 0 := by
        rw [real_inner_comm, ← Submodule.coe_inner V_h v_perp w_z]
        exact Z_h.starProjection_inner_eq_zero v_h w_z hw_z_mem
      have hperp_eq : b v_perp.val p_z.val = b v_perp.val z := by
        have h1 := b.splsResidual_eq V_h M_h hm_h (b.flip z) v_perp
        rw [hw_perp, zero_add] at h1
        exact h1
      have hbv_eq : b v_h.val p_z.val = b v_perp.val z := by
        have hv_split : v_h.val = v_perp.val + v_proj.val := by
          change v_h.val = (v_h.val - v_proj.val) + v_proj.val
          abel
        rw [hv_split, map_add, add_apply, hbv_proj, add_zero, hperp_eq]
      have hv_perp_norm : ‖v_perp.val‖ ≤ ‖v_h‖ := by
        have hval : v_perp = Z_hᗮ.starProjection v_h :=
          (Submodule.starProjection_orthogonal_val (K := Z_h) v_h).symm
        change ‖v_perp‖ ≤ ‖v_h‖
        rw [hval]
        exact Z_hᗮ.norm_starProjection_apply_le v_h
      change ‖b v_h.val p_z.val‖ ≤ M * ‖z‖ * ‖v_h‖
      rw [Real.norm_eq_abs, hbv_eq]
      calc |b v_perp.val z| ≤ M * ‖v_perp.val‖ * ‖z‖ := hM v_perp.val z
        _ ≤ M * ‖v_h‖ * ‖z‖ := by gcongr
        _ = M * ‖z‖ * ‖v_h‖ := by ring
    have hmul : m_h * ‖p_z‖ ≤ M * ‖z‖ := (hm_h.mul_norm_le p_z).trans hflip_le
    change ‖p_z.val‖ ≤ (M / m_h) * ‖z‖
    have hnorm : ‖p_z.val‖ = ‖p_z‖ := rfl
    rw [hnorm, div_mul_eq_mul_div, le_div_iff₀' hm_h.pos]
    exact hmul
  have hMm_nn : 0 ≤ M / m_h := div_nonneg hM_pos.le hm_h.pos.le
  let P_h : Q →L[ℝ] Q := P_lin.mkContinuous (M / m_h) hP_sharp
  have hP_sub {q_h : Q} (hq_h : q_h ∈ M_h) : P_h q_h = q_h := by
    let q_sub : M_h := ⟨q_h, hq_h⟩
    have heq := b.eq_splsSolution V_h M_h hm_h (F := b.flip q_h) (wu := (0, q_sub))
      (fun v_h ↦ by
        change ⟪(0 : V), v_h.val⟫_ℝ + b v_h.val q_h = (b.flip q_h) v_h.val
        rw [inner_zero_left, zero_add]
        rfl)
      (fun r_h ↦ by
        change b 0 r_h.val = 0
        rw [map_zero, zero_apply])
    have hsnd := congrArg (fun p : V_h × M_h ↦ p.2.val) heq
    exact hsnd.symm
  have hP_idem (z : Q) : P_h (P_h z) = P_h z :=
    hP_sub (b.splsPrimal V_h M_h hm_h (b.flip z)).property
  have hP_u : P_h u = u_h.val := by
    have heq := b.eq_splsSolution V_h M_h hm_h (F := b.flip u) (wu := (w_h, u_h))
      (fun v_h ↦ by
        have h1 := b.splsResidual_eq V_h M_h hm_h F v_h
        change ⟪w_h.val, v_h.val⟫_ℝ + b v_h.val u_h.val = b v_h.val u
        rw [h1, hu v_h])
      (fun r_h ↦ b.splsConstraint_eq V_h M_h hm_h F r_h)
    have hsnd := congrArg (fun p : V_h × M_h ↦ p.2.val) heq
    exact hsnd.symm
  have hC1 : 1 ≤ M / m_h := by
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : M_h)
    have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
    have h1 : m_h * ‖q₀‖ ≤ M * ‖q₀‖ := by
      calc m_h * ‖q₀‖ ≤ ‖(b.bilinearComp V_h.subtypeL M_h.subtypeL).flip q₀‖ :=
            hm_h.mul_norm_le q₀
        _ ≤ M * ‖q₀‖ := by
            refine opNorm_le_bound _ (mul_nonneg hM_pos.le (norm_nonneg q₀)) fun v_h ↦ ?_
            change ‖b v_h.val q₀.val‖ ≤ M * ‖q₀‖ * ‖v_h‖
            rw [Real.norm_eq_abs]
            calc |b v_h.val q₀.val| ≤ M * ‖v_h.val‖ * ‖q₀.val‖ := hM v_h.val q₀.val
              _ = M * ‖q₀‖ * ‖v_h‖ := by
                  rw [Submodule.norm_coe, Submodule.norm_coe]
                  ring
    exact (one_le_div hm_h.pos).mpr (le_of_mul_le_mul_right h1 hq₀_pos)
  have hP_le (z : Q) : ‖P_h z‖ ≤ (M / m_h) * ‖z‖ := hP_sharp z
  have hpt (q_h : Q) (hq_h : q_h ∈ M_h) : ‖u - u_h.val‖ ≤ (M / m_h) * ‖u - q_h‖ := by
    have hsplit : u - u_h.val = (u - q_h) - P_h (u - q_h) := by
      rw [map_sub, hP_u, hP_sub hq_h]
      abel
    rw [hsplit]
    exact norm_sub_apply_le_of_idempotent hP_idem hC1 hP_le (u - q_h)
  have hC_pos : 0 < M / m_h := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨hlower, ?_⟩
  rw [← div_le_iff₀' hC_pos]
  refine (Metric.le_infDist ⟨0, M_h.zero_mem⟩).mpr fun q_h hq_h ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hC_pos]
  exact hpt q_h hq_h

/-- **Sharp Two-Sided SPLS Error Estimate for Compatible Continuous Solutions.**
Specializes `spls_error_bounds` to `u = b.compatibleSolution hm hcomp`. -/
theorem spls_error_bounds_compatible {b : V →L[ℝ] Q →L[ℝ] ℝ}
    [CompleteSpace V] [CompleteSpace Q]
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] [Nontrivial M_h]
    {m m_h M : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m)
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hM_pos : 0 < M) (hM : ∀ v q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) :
    let u := b.compatibleSolution hm hcomp
    ‖(b.splsResidual V_h M_h hm_h F).val‖ / M ≤ ‖u - (b.splsPrimal V_h M_h hm_h F).val‖ ∧
      ‖u - (b.splsPrimal V_h M_h hm_h F).val‖ ≤ (M / m_h) * Metric.infDist u (M_h : Set Q) :=
  b.spls_error_bounds V_h M_h hm_h hM_pos hM
    fun v_h ↦ b.apply_compatibleSolution hm hcomp v_h.val

end SPLS

/-! ### 4. Equivalent Inner-Product Form SPLS Theory -/

section SPLSWithForm

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Wrapper type carrying the equivalent `a`-inner product and norm on `V_h`. -/
private structure FormTrialSubspace (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) where
  toSub : V_h

private lemma FormTrialSubspace.ext {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    {x y : FormTrialSubspace a V_h} (h : x.toSub = y.toSub) : x = y := by
  cases x; cases y; congr

private lemma FormTrialSubspace.toSub_injective {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V} :
    Function.Injective (FormTrialSubspace.toSub : FormTrialSubspace a V_h → V_h) :=
  fun _ _ h ↦ FormTrialSubspace.ext h

private instance instZeroFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    Zero (FormTrialSubspace a V_h) := ⟨⟨0⟩⟩

private instance instAddFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    Add (FormTrialSubspace a V_h) := ⟨fun x y ↦ ⟨x.toSub + y.toSub⟩⟩

private instance instNegFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    Neg (FormTrialSubspace a V_h) := ⟨fun x ↦ ⟨-x.toSub⟩⟩

private instance instSubFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    Sub (FormTrialSubspace a V_h) := ⟨fun x y ↦ ⟨x.toSub - y.toSub⟩⟩

private instance instSMulRealFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    SMul ℝ (FormTrialSubspace a V_h) := ⟨fun c x ↦ ⟨c • x.toSub⟩⟩

private instance instSMulNatFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    SMul ℕ (FormTrialSubspace a V_h) := ⟨fun n x ↦ ⟨n • x.toSub⟩⟩

private instance instSMulIntFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    SMul ℤ (FormTrialSubspace a V_h) := ⟨fun n x ↦ ⟨n • x.toSub⟩⟩

private instance instAddCommGroupFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    AddCommGroup (FormTrialSubspace a V_h) :=
  FormTrialSubspace.toSub_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instModuleFormTrial (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    Module ℝ (FormTrialSubspace a V_h) :=
  FormTrialSubspace.toSub_injective.module ℝ
    { toFun := FormTrialSubspace.toSub, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[instance_reducible]
private noncomputable def formTrialCore {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    (ha_symm : ∀ x y : V, a x y = a y x) {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val) :
    InnerProductSpace.Core ℝ (FormTrialSubspace a V_h) where
  inner x y := a x.toSub.val y.toSub.val
  conj_inner_symm x y := by
    simp only [conj_trivial]
    exact ha_symm y.toSub.val x.toSub.val
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact (mul_nonneg hα_a.le (sq_nonneg ‖x.toSub.val‖)).trans (ha_coer x.toSub)
  definite x hx := by
    apply FormTrialSubspace.ext
    have hle : α_a * ‖x.toSub.val‖ ^ 2 ≤ 0 := hx ▸ ha_coer x.toSub
    have h0 : x.toSub.val = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα_a)
        (sq_nonneg _)))
    exact Subtype.ext h0
  add_left x y z := by
    change a (x.toSub.val + y.toSub.val) z.toSub.val =
        a x.toSub.val z.toSub.val + a y.toSub.val z.toSub.val
    rw [map_add, add_apply]
  smul_left x y r := by
    simp only [conj_trivial]
    change a (r • x.toSub.val) y.toSub.val = r * a x.toSub.val y.toSub.val
    rw [map_smul, smul_apply, smul_eq_mul]

/-- Linear equivalence `FormTrialSubspace a V_h ≃ₗ[ℝ] V_h`. -/
private def formTrialLinearEquiv (a : V →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V) :
    FormTrialSubspace a V_h ≃ₗ[ℝ] V_h where
  toFun x := x.toSub
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Boundedness of the underlying coercion `FormTrialSubspace a V_h → V_h` and its inverse,
packaging completeness transfer and continuous linear equivalence. -/
private def formTrialContinuousLinearEquiv {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    (ha_symm : ∀ x y : V, a x y = a y x) {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val) :
    let _ := (formTrialCore ha_symm hα_a ha_coer).toNormedAddCommGroup
    let _ := InnerProductSpace.ofCore (formTrialCore ha_symm hα_a ha_coer).toCore
    FormTrialSubspace a V_h ≃L[ℝ] V_h := by
  let _ : NormedAddCommGroup (FormTrialSubspace a V_h) :=
    (formTrialCore ha_symm hα_a ha_coer).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (FormTrialSubspace a V_h) :=
    InnerProductSpace.ofCore (formTrialCore ha_symm hα_a ha_coer).toCore
  let e := formTrialLinearEquiv a V_h
  refine ContinuousLinearEquiv.ofContinuousLinearMap
    (e.toLinearMap.mkContinuous (Real.sqrt α_a⁻¹) fun x ↦ ?_)
    (e.symm.toLinearMap.mkContinuous (Real.sqrt ‖a‖) fun v_h ↦ ?_)
    (ContinuousLinearMap.ext fun _ ↦ rfl) (ContinuousLinearMap.ext fun _ ↦ rfl)
  · have hx_norm_sq : ‖x‖ ^ 2 = a x.toSub.val x.toSub.val := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    have hle_sq : ‖e x‖ ^ 2 ≤ (Real.sqrt α_a⁻¹ * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα_a.le), hx_norm_sq]
      change ‖x.toSub‖ ^ 2 ≤ α_a⁻¹ * a x.toSub.val x.toSub.val
      rw [inv_mul_eq_div, le_div_iff₀' hα_a, ← Submodule.norm_coe]
      exact ha_coer x.toSub
    exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  · have hv_norm_sq : ‖e.symm v_h‖ ^ 2 = a v_h.val v_h.val := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    have hle_sq : ‖e.symm v_h‖ ^ 2 ≤ (Real.sqrt ‖a‖ * ‖v_h‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg a), hv_norm_sq]
      calc a v_h.val v_h.val ≤ |a v_h.val v_h.val| := le_abs_self _
        _ = ‖a v_h.val v_h.val‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖a‖ * ‖v_h.val‖ * ‖v_h.val‖ := a.le_opNorm₂ v_h.val v_h.val
        _ = ‖a‖ * ‖v_h‖ ^ 2 := by rw [Submodule.norm_coe, sq]; ring
    exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Equivalence of `‖v_h‖` and `a`-norm on `V_h` gives completeness of `FormTrialSubspace`. -/
private lemma completeSpace_formTrial {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    [CompleteSpace V_h]
    (ha_symm : ∀ x y : V, a x y = a y x) {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val) :
    let _ := (formTrialCore ha_symm hα_a ha_coer).toNormedAddCommGroup
    CompleteSpace (FormTrialSubspace a V_h) := by
  let _ : NormedAddCommGroup (FormTrialSubspace a V_h) :=
    (formTrialCore ha_symm hα_a ha_coer).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (FormTrialSubspace a V_h) :=
    InnerProductSpace.ofCore (formTrialCore ha_symm hα_a ha_coer).toCore
  let eCLE := formTrialContinuousLinearEquiv ha_symm hα_a ha_coer
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (eCLE.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨eCLE.symm v,
    ((eCLE.symm.continuous.tendsto v).comp hv).congr fun n ↦ eCLE.symm_apply_apply (u n)⟩

/-- **Existence and Uniqueness of the Equivalent-Form SPLS System.**
Given a continuous bilinear form `a` coercive on `V_h` with constant `α_a > 0`, and discrete
`a`-norm inf–sup stability `hm_a` on `M_h`, for every `F : StrongDual ℝ V` there exists a unique
`(w_h, u_h) : V_h × M_h` solving `a w_h v_h + b v_h u_h = F v_h` and `b w_h q_h = 0`. -/
theorem existsUnique_spls_with_form {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    ∃! wu : V_h × M_h,
      (∀ v_h : V_h, a wu.1.val v_h.val + b v_h.val wu.2.val = F v_h.val) ∧
      (∀ q_h : M_h, b wu.1.val q_h.val = 0) := by
  let a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ := a.bilinearComp V_h.subtypeL V_h.subtypeL
  let b_h : V_h →L[ℝ] M_h →L[ℝ] ℝ := b.bilinearComp V_h.subtypeL M_h.subtypeL
  have ha_h : ∀ v_h ∈ b_h.ker, α_a * ‖v_h‖ ^ 2 ≤ a_h v_h v_h := fun v_h _ ↦ by
    change α_a * ‖v_h‖ ^ 2 ≤ a v_h.val v_h.val
    rw [← Submodule.norm_coe]
    exact ha_coer v_h
  have hm_h : b_h.flip.SatisfiesInfSupWith (m_ha * Real.sqrt α_a) := by
    rw [satisfiesInfSupWith_iff]
    refine ⟨mul_pos hm_a.1 (Real.sqrt_pos.mpr hα_a), fun q_h ↦ ?_⟩
    have hdiv : ‖b_h.flip q_h‖ / Real.sqrt α_a ≥ 0 :=
      div_nonneg (norm_nonneg (b_h.flip q_h)) (Real.sqrt_nonneg _)
    have hm_le := hm_a.2 q_h (‖b_h.flip q_h‖ / Real.sqrt α_a) hdiv fun v_h ↦ by
      have hbv : |b v_h.val q_h.val| ≤ ‖b_h.flip q_h‖ * ‖v_h‖ := by
        simpa [b_h, Real.norm_eq_abs] using (b_h.flip q_h).le_opNorm v_h
      have hv_le : ‖v_h‖ ≤ Real.sqrt (a v_h.val v_h.val) / Real.sqrt α_a := by
        have h1 : (Real.sqrt α_a * ‖v_h‖) ^ 2 ≤ (Real.sqrt (a v_h.val v_h.val)) ^ 2 := by
          have ha_nn : 0 ≤ a v_h.val v_h.val :=
            (mul_nonneg hα_a.le (sq_nonneg ‖v_h.val‖)).trans (ha_coer v_h)
          rw [mul_pow, Real.sq_sqrt hα_a.le, Real.sq_sqrt ha_nn, ← Submodule.norm_coe]
          exact ha_coer v_h
        have h2 : Real.sqrt α_a * ‖v_h‖ ≤ Real.sqrt (a v_h.val v_h.val) :=
          le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
        exact (le_div_iff₀' (Real.sqrt_pos.mpr hα_a)).mpr h2
      calc |b v_h.val q_h.val| ≤ ‖b_h.flip q_h‖ * ‖v_h‖ := hbv
        _ ≤ ‖b_h.flip q_h‖ * (Real.sqrt (a v_h.val v_h.val) / Real.sqrt α_a) := by gcongr
        _ = (‖b_h.flip q_h‖ / Real.sqrt α_a) * Real.sqrt (a v_h.val v_h.val) := by ring
    have hfin := (le_div_iff₀ (Real.sqrt_pos.mpr hα_a)).mp hm_le
    rwa [mul_right_comm] at hfin
  exact existsUnique_saddlePoint hα_a ha_h hm_h (F.comp V_h.subtypeL) 0

/-- Unique solution pair `(w_h, u_h) : V_h × M_h` of the equivalent-form SPLS system. -/
def splsWithFormSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) : V_h × M_h :=
  (existsUnique_spls_with_form V_h M_h hα_a ha_coer hm_a F).choose

/-- Definitional unfolding of `ContinuousLinearMap.splsWithFormSolution`. -/
lemma splsWithFormSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F =
      (existsUnique_spls_with_form V_h M_h hα_a ha_coer hm_a F).choose := by rfl

/-- Residual Riesz component `w_h : V_h` of the equivalent-form SPLS solution. -/
def splsWithFormResidual (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) : V_h :=
  (splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F).1

/-- Definitional unfolding of `ContinuousLinearMap.splsWithFormResidual`. -/
lemma splsWithFormResidual_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F =
      (splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F).1 := by rfl

/-- Primal discrete approximation `u_h : M_h` of the equivalent-form SPLS solution. -/
def splsWithFormPrimal (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) : M_h :=
  (splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F).2

/-- Definitional unfolding of `ContinuousLinearMap.splsWithFormPrimal`. -/
lemma splsWithFormPrimal_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    splsWithFormPrimal a b V_h M_h hα_a ha_coer hm_a F =
      (splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F).2 := by rfl

/-- First projection of `ContinuousLinearMap.splsWithFormSolution` is `splsWithFormResidual`. -/
@[simp, grind =]
lemma splsWithFormSolution_fst (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    (splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F).1 =
      splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F := by rfl

/-- Second projection of `ContinuousLinearMap.splsWithFormSolution` is `splsWithFormPrimal`. -/
@[simp, grind =]
lemma splsWithFormSolution_snd (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    (splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F).2 =
      splsWithFormPrimal a b V_h M_h hα_a ha_coer hm_a F := by rfl

/-- First variational equation for `splsWithFormSolution`. -/
@[simp, grind =]
theorem splsWithFormResidual_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) (v_h : V_h) :
    a (splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F).val v_h.val +
      b v_h.val (splsWithFormPrimal a b V_h M_h hα_a ha_coer hm_a F).val = F v_h.val := by
  rw [splsWithFormResidual_def, splsWithFormPrimal_def, splsWithFormSolution_def]
  exact (existsUnique_spls_with_form V_h M_h hα_a ha_coer hm_a F).choose_spec.1.1 v_h

/-- Second variational equation for `splsWithFormSolution`. -/
@[simp, grind =]
theorem splsWithFormConstraint_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) (q_h : M_h) :
    b (splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F).val q_h.val = 0 := by
  rw [splsWithFormResidual_def, splsWithFormSolution_def]
  exact (existsUnique_spls_with_form V_h M_h hα_a ha_coer hm_a F).choose_spec.1.2 q_h

/-- Uniqueness characterization of `ContinuousLinearMap.splsWithFormSolution`. -/
theorem eq_splsWithFormSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    {F : StrongDual ℝ V} {wu : V_h × M_h}
    (h1 : ∀ v_h : V_h, a wu.1.val v_h.val + b v_h.val wu.2.val = F v_h.val)
    (h2 : ∀ q_h : M_h, b wu.1.val q_h.val = 0) :
    wu = splsWithFormSolution a b V_h M_h hα_a ha_coer hm_a F := by
  rw [splsWithFormSolution_def]
  exact (existsUnique_spls_with_form V_h M_h hα_a ha_coer hm_a F).choose_spec.2 wu ⟨h1, h2⟩

/-- **Sharp Two-Sided SPLS Error Estimate in the Equivalent `a`-Norm.**
Transfers the symmetric equivalent inner product `a x.1 y.1` onto `V_h` via `FormTrialSubspace`
and applies `spls_error_bounds` to obtain
`Real.sqrt (a w_h w_h) / M_a ≤ ‖u - u_h‖` and `‖u - u_h‖ ≤ (M_a / m_ha) * Metric.infDist u M_h`.
-/
theorem spls_error_bounds_with_form {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] [Nontrivial M_h]
    (ha_symm : ∀ x y : V, a x y = a y x) {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.val‖ ^ 2 ≤ a v_h.val v_h.val)
    {m_ha M_a : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.val q_h.val| ≤ c * Real.sqrt (a v_h.val v_h.val)) → m_ha * ‖q_h‖ ≤ c)
    (hM_a_pos : 0 < M_a)
    (hM_a : ∀ (v_h : V_h) (q : Q), |b v_h.val q| ≤ M_a * Real.sqrt (a v_h.val v_h.val) * ‖q‖)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v_h : V_h, b v_h.val u = F v_h.val) :
    let w_h := splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F
    let u_h := splsWithFormPrimal a b V_h M_h hα_a ha_coer hm_a F
    Real.sqrt (a w_h.val w_h.val) / M_a ≤ ‖u - u_h.val‖ ∧
      ‖u - u_h.val‖ ≤ (M_a / m_ha) * Metric.infDist u (M_h : Set Q) := by
  let _ : NormedAddCommGroup (FormTrialSubspace a V_h) :=
    (formTrialCore ha_symm hα_a ha_coer).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (FormTrialSubspace a V_h) :=
    InnerProductSpace.ofCore (formTrialCore ha_symm hα_a ha_coer).toCore
  have hcomplete_form : CompleteSpace (FormTrialSubspace a V_h) :=
    completeSpace_formTrial ha_symm hα_a ha_coer
  let eCLE := formTrialContinuousLinearEquiv ha_symm hα_a ha_coer
  let b_form : FormTrialSubspace a V_h →L[ℝ] Q →L[ℝ] ℝ :=
    b.comp (V_h.subtypeL.comp eCLE.toContinuousLinearMap)
  let F_form : StrongDual ℝ (FormTrialSubspace a V_h) :=
    (F.comp V_h.subtypeL).comp eCLE.toContinuousLinearMap
  have hnorm_form (x : FormTrialSubspace a V_h) : ‖x‖ = Real.sqrt (a x.toSub.val x.toSub.val) := by
    change Real.sqrt (RCLike.re (a x.toSub.val x.toSub.val)) = Real.sqrt (a x.toSub.val x.toSub.val)
    rw [RCLike.re_to_real]
  have hb_form_bound : ∀ (x : FormTrialSubspace a V_h) (q : Q),
      |b_form x q| ≤ M_a * ‖x‖ * ‖q‖ := fun x q ↦ by
    rw [hnorm_form]
    exact hM_a x.toSub q
  let topSub : Submodule ℝ (FormTrialSubspace a V_h) := ⊤
  have htop_complete : CompleteSpace topSub := isClosed_univ.completeSpace_coe
  have hm_form :
      (b_form.bilinearComp topSub.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_ha := by
    rw [satisfiesInfSupWith_iff]
    refine ⟨hm_a.1, fun q_h ↦ ?_⟩
    let b_sub := (b_form.bilinearComp topSub.subtypeL M_h.subtypeL).flip
    refine hm_a.2 q_h ‖b_sub q_h‖ (norm_nonneg (b_sub q_h)) fun v_h ↦ ?_
    let x_v : topSub := ⟨⟨v_h⟩, Submodule.mem_top⟩
    have hx_norm : ‖x_v‖ = Real.sqrt (a v_h.val v_h.val) := by
      change ‖(⟨v_h⟩ : FormTrialSubspace a V_h)‖ = Real.sqrt (a v_h.val v_h.val)
      exact hnorm_form ⟨v_h⟩
    have hbv : |b v_h.val q_h.val| = ‖b_sub q_h x_v‖ := by
      rw [Real.norm_eq_abs]
      rfl
    rw [hbv, ← hx_norm]
    exact (b_sub q_h).le_opNorm x_v
  have hu_form : ∀ x_t : topSub, b_form x_t.val u = F_form x_t.val := fun x_t ↦ hu x_t.val.toSub
  have hbounds := b_form.spls_error_bounds topSub M_h hm_form hM_a_pos hb_form_bound hu_form
  let w_f := b_form.splsResidual topSub M_h hm_form F_form
  let u_f := b_form.splsPrimal topSub M_h hm_form F_form
  let w_orig := splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F
  let u_orig := splsWithFormPrimal a b V_h M_h hα_a ha_coer hm_a F
  have hmatch : (w_f.val.toSub, u_f) = (w_orig, u_orig) := by
    have heq := eq_splsWithFormSolution V_h M_h hα_a ha_coer hm_a
      (F := F) (wu := (w_f.val.toSub, u_f))
      (fun v_h ↦ by
        let x_v : topSub := ⟨⟨v_h⟩, Submodule.mem_top⟩
        have h1 := b_form.splsResidual_eq topSub M_h hm_form F_form x_v
        change ⟪w_f.val, x_v.val⟫_ℝ + b v_h.val u_f.val = F v_h.val at h1
        change a w_f.val.toSub.val v_h.val + b v_h.val u_f.val = F v_h.val
        exact h1)
      (fun q_h ↦ by
        have h2 := b_form.splsConstraint_eq topSub M_h hm_form F_form q_h
        exact h2)
    exact heq.trans rfl
  have hw_eq : w_f.val.toSub = w_orig := congrArg Prod.fst hmatch
  have hu_eq : u_f = u_orig := congrArg Prod.snd hmatch
  have hw_norm : ‖w_f.val‖ = Real.sqrt (a w_orig.val w_orig.val) := by
    rw [hnorm_form, hw_eq]
  change Real.sqrt (a w_orig.val w_orig.val) / M_a ≤ ‖u - u_orig.val‖ ∧
    ‖u - u_orig.val‖ ≤ (M_a / m_ha) * Metric.infDist u (M_h : Set Q)
  rw [← hw_norm, ← hu_eq]
  exact hbounds

end SPLSWithForm

/-! ### 5. Domain-Authentic Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Skewed bilinear witness `(v, q) ↦ v 0 * q 0 + (1 / 2) * v 1 * q 0 + v 1 * q 1` on
`EuclideanSpace ℝ (Fin 2)`: continuous with constant `M` and strictly non-orthogonal on
`M_h = ℝ ∙ e₀` (`m_h < M`), yielding an oblique SPLS projection. -/
def splsWitnessForm :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Definitional unfolding of `ContinuousLinearMap.splsWitnessForm`. -/
lemma splsWitnessForm_def :
    splsWitnessForm =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by rfl

/-- Coordinate formula for `ContinuousLinearMap.splsWitnessForm`. -/
@[simp, grind =]
lemma splsWitnessForm_apply (v q : EuclideanSpace ℝ (Fin 2)) :
    splsWitnessForm v q = v 0 * q 0 + (1 / 2 : ℝ) * v 1 * q 0 + v 1 * q 1 := by
  simp only [splsWitnessForm_def, add_apply, smulRight_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.proj]
  change (v 0 * q 0 + (1 / 2 : ℝ) * v 1 * q 0) + v 1 * q 1 =
    v 0 * q 0 + (1 / 2 : ℝ) * v 1 * q 0 + v 1 * q 1
  ring

/-- Non-degenerate SPLS witness on `EuclideanSpace ℝ (Fin 2)` using `splsWitnessForm`: with
`V_h = ⊤`, `M_h = ℝ ∙ e₀`, and `u = e₀ + e₁`, the SPLS residual `w_h` is nonzero (`w_h ≠ 0`) and
the sharp two-sided error estimates hold with `M = √(9 / 4)` and `m_h = √(5 / 4)`. -/
theorem spls_witness_nondegenerate :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    let M_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
    let u : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    let F : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := splsWitnessForm.flip u
    ∃ (hm_h : (splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith
          (Real.sqrt (5 / 4))),
      let w_h := splsWitnessForm.splsResidual V_h M_h hm_h F
      let u_h := splsWitnessForm.splsPrimal V_h M_h hm_h F
      w_h.val ≠ 0 ∧
        ‖w_h.val‖ / Real.sqrt (9 / 4) ≤ ‖u - u_h.val‖ ∧
        ‖u - u_h.val‖ ≤ (Real.sqrt (9 / 4) / Real.sqrt (5 / 4)) *
          Metric.infDist u (M_h : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀ e₁ V_h M_h u F
  have hm_h : (splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith
      (Real.sqrt (5 / 4)) := by
    rw [satisfiesInfSupWith_iff]
    refine ⟨Real.sqrt_pos.mpr (by norm_num), fun q_h ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp q_h.property with ⟨c, hc⟩
    have hq0 : q_h.val 0 = c := by
      have := congrFun (congrArg WithLp.ofLp hc) 0
      simpa [e₀] using this.symm
    have hq1 : q_h.val 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) 1
      simpa [e₀] using this.symm
    have hq_norm : ‖q_h‖ = |c| := by
      have hsq : ‖q_h‖ ^ 2 = c ^ 2 := by
        change ‖q_h.val‖ ^ 2 = c ^ 2
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖q_h.val 0‖ ^ 2 + ‖q_h.val 1‖ ^ 2 = c ^ 2
        rw [hq0, hq1]
        simp only [norm_zero, Real.norm_eq_abs, sq_abs]
        ring
      have h1 : |c| ^ 2 = ‖q_h‖ ^ 2 := by rw [sq_abs, hsq]
      nlinarith [norm_nonneg q_h, abs_nonneg c, sq_nonneg (‖q_h‖ - |c|)]
    let v_t : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (1 / 2 : ℝ)
    let v_sub : V_h := ⟨v_t, Submodule.mem_top⟩
    have hv_norm : ‖v_sub‖ = Real.sqrt (5 / 4) := by
      have hsq : ‖v_sub‖ ^ 2 = 5 / 4 := by
        change ‖v_t‖ ^ 2 = 5 / 4
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖v_t 0‖ ^ 2 + ‖v_t 1‖ ^ 2 = 5 / 4
        simp [v_t]
        norm_num
      nlinarith [norm_nonneg v_sub, Real.sqrt_nonneg (5 / 4),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4),
        sq_nonneg (‖v_sub‖ - Real.sqrt (5 / 4))]
    have heval : ((splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h) v_sub =
        (5 / 4 : ℝ) * c := by
      change splsWitnessForm v_t q_h.val = (5 / 4 : ℝ) * c
      rw [splsWitnessForm_apply, hq0, hq1]
      simp [v_t]
      ring
    have hnorm_le : Real.sqrt (5 / 4) * |c| ≤
        ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ := by
      have h1 : (5 / 4 : ℝ) * |c| ≤
          ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ *
            Real.sqrt (5 / 4) := by
        calc (5 / 4 : ℝ) * |c| = |(5 / 4 : ℝ) * c| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
          _ = ‖((splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h) v_sub‖ := by
              rw [Real.norm_eq_abs, heval]
          _ ≤ ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ * ‖v_sub‖ :=
              ((splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h).le_opNorm v_sub
          _ = ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ *
              Real.sqrt (5 / 4) := by rw [hv_norm]
      have hsq5 : Real.sqrt (5 / 4) * Real.sqrt (5 / 4) = (5 / 4 : ℝ) :=
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)
      have h2 : Real.sqrt (5 / 4) * (Real.sqrt (5 / 4) * |c|) ≤
          Real.sqrt (5 / 4) *
            ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ := by
        calc Real.sqrt (5 / 4) * (Real.sqrt (5 / 4) * |c|) = (5 / 4 : ℝ) * |c| := by
              rw [← mul_assoc, hsq5]
          _ ≤ ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ *
              Real.sqrt (5 / 4) := h1
          _ = Real.sqrt (5 / 4) *
              ‖(splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip q_h‖ := mul_comm _ _
      exact le_of_mul_le_mul_left h2 (Real.sqrt_pos.mpr (by norm_num))
    simpa [hq_norm] using hnorm_le
  have _ : Nontrivial M_h := by
    refine ⟨⟨⟨e₀, Submodule.subset_span rfl⟩, 0, fun h ↦ ?_⟩⟩
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) 0
    simp [e₀] at h0
  have hM_pos : 0 < Real.sqrt (9 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hM_bound : ∀ v q, |splsWitnessForm v q| ≤ Real.sqrt (9 / 4) * ‖v‖ * ‖q‖ := by
    intro v q
    rw [splsWitnessForm_apply]
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = _
      simp [Real.norm_eq_abs]
    have hq_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 = _
      simp [Real.norm_eq_abs]
    have hquad_sq : (v 0 * q 0 + (1 / 2 : ℝ) * v 1 * q 0 + v 1 * q 1) ^ 2 ≤
        (9 / 4 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) := by
      have h1 : (v 0 * q 0 + ((1 / 2 : ℝ) * q 0 + q 1) * v 1) ^ 2 ≤
          (v 0 ^ 2 + v 1 ^ 2) * (q 0 ^ 2 + ((1 / 2 : ℝ) * q 0 + q 1) ^ 2) := by
        nlinarith [sq_nonneg (v 0 * ((1 / 2 : ℝ) * q 0 + q 1) - v 1 * q 0)]
      have h2 : q 0 ^ 2 + ((1 / 2 : ℝ) * q 0 + q 1) ^ 2 ≤
          (9 / 4 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * q 0 - q 1)]
      nlinarith [add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))]
    have hsq_le : (v 0 * q 0 + (1 / 2 : ℝ) * v 1 * q 0 + v 1 * q 1) ^ 2 ≤
        (Real.sqrt (9 / 4) * ‖v‖ * ‖q‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 4), hv_sq, hq_sq]
      exact hquad_sq
    exact abs_le_of_sq_le_sq (by simpa [sq] using hsq_le) (by positivity)
  have hu_eq : ∀ v_h : V_h, splsWitnessForm v_h.val u = F v_h.val := fun _ ↦ rfl
  have hbounds := splsWitnessForm.spls_error_bounds V_h M_h hm_h hM_pos hM_bound hu_eq
  refine ⟨hm_h, ?_, hbounds⟩
  intro hw0
  have h1 := splsWitnessForm.splsResidual_eq V_h M_h hm_h F ⟨e₁, Submodule.mem_top⟩
  rw [hw0, inner_zero_left, zero_add] at h1
  rcases Submodule.mem_span_singleton.mp
      (splsWitnessForm.splsPrimal V_h M_h hm_h F).property with ⟨c, hc⟩
  have hprimal_eval : splsWitnessForm e₁ (splsWitnessForm.splsPrimal V_h M_h hm_h F).val =
      (1 / 2 : ℝ) * c := by
    rw [← hc]
    simp [splsWitnessForm_apply, e₀, e₁]
    ring
  have hF_eval : F e₁ = 3 / 2 := by
    change splsWitnessForm e₁ (e₀ + e₁) = 3 / 2
    simp [splsWitnessForm_apply, e₀, e₁]
    norm_num
  have h2 := splsWitnessForm.splsResidual_eq V_h M_h hm_h F ⟨e₀, Submodule.mem_top⟩
  rw [hw0, inner_zero_left, zero_add] at h2
  have hprimal_eval0 : splsWitnessForm e₀ (splsWitnessForm.splsPrimal V_h M_h hm_h F).val = c := by
    rw [← hc]
    simp [splsWitnessForm_apply, e₀]
  have hF_eval0 : F e₀ = 1 := by
    change splsWitnessForm e₀ (e₀ + e₁) = 1
    simp [splsWitnessForm_apply, e₀, e₁]
  linarith

/-- Non-orthogonal oblique SPLS projection witness: on `EuclideanSpace ℝ (Fin 2)` with
`splsWitnessForm`, `V_h = ⊤`, `M_h = ℝ ∙ e₀`, and `u = e₀ + e₁`, we have `m_h < M`
(`√(5 / 4) < √(9 / 4)`), and the SPLS primal solution satisfies `u_h ≠ P_{M_h} u` (since
`u_h = (7 / 5) • e₀` whereas `M_h.starProjection u = e₀`). -/
theorem spls_nonorthogonal_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    let M_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
    let u : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    let F : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := splsWitnessForm.flip u
    Real.sqrt (5 / 4) < Real.sqrt (9 / 4) ∧
      ∃ hm_h : (splsWitnessForm.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith
          (Real.sqrt (5 / 4)),
        (splsWitnessForm.splsPrimal V_h M_h hm_h F).val = (7 / 5 : ℝ) • e₀ ∧
          (splsWitnessForm.splsPrimal V_h M_h hm_h F).val ≠ M_h.starProjection u := by
  intro e₀ e₁ V_h M_h u F
  obtain ⟨hm_h, -⟩ := spls_witness_nondegenerate
  refine ⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num), hm_h, ?_⟩
  let w_exact : V_h := ⟨(-2 / 5 : ℝ) • e₀ + (4 / 5 : ℝ) • e₁, Submodule.mem_top⟩
  let u_exact : M_h := ⟨(7 / 5 : ℝ) • e₀, Submodule.mem_span_singleton.mpr ⟨7 / 5, rfl⟩⟩
  have heq : (w_exact, u_exact) = splsWitnessForm.splsSolution V_h M_h hm_h F := by
    refine splsWitnessForm.eq_splsSolution V_h M_h hm_h (fun v_h ↦ ?_) (fun q_h ↦ ?_)
    · change ⟪w_exact.val, v_h.val⟫_ℝ + splsWitnessForm v_h.val u_exact.val =
        splsWitnessForm v_h.val u
      have hw_in : ⟪w_exact.val, v_h.val⟫_ℝ =
          (-2 / 5 : ℝ) * v_h.val 0 + (4 / 5 : ℝ) * v_h.val 1 := by
        simp [w_exact, e₀, e₁, inner_add_left, real_inner_smul_left,
          EuclideanSpace.inner_single_left]
      have hbu : splsWitnessForm v_h.val u_exact.val =
          (7 / 5 : ℝ) * v_h.val 0 + (7 / 10 : ℝ) * v_h.val 1 := by
        simp [u_exact, splsWitnessForm_apply, e₀]
        ring
      have hFu : splsWitnessForm v_h.val u = v_h.val 0 + (3 / 2 : ℝ) * v_h.val 1 := by
        simp [u, splsWitnessForm_apply, e₀, e₁]
        ring
      rw [hw_in, hbu, hFu]
      ring
    · rcases Submodule.mem_span_singleton.mp q_h.property with ⟨c, hc⟩
      change splsWitnessForm w_exact.val q_h.val = 0
      rw [← hc]
      simp [w_exact, splsWitnessForm_apply, e₀, e₁]
      norm_num
  have hu_eq : (splsWitnessForm.splsPrimal V_h M_h hm_h F).val = (7 / 5 : ℝ) • e₀ := by
    have h2 := congrArg (fun p : V_h × M_h ↦ p.2.val) heq
    simpa [u_exact] using h2.symm
  have hproj : M_h.starProjection u = e₀ := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := u)
      ((Submodule.subset_span (Set.mem_singleton e₀)) : e₀ ∈ M_h) fun w hw ↦ ?_
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    simp [u, e₀, e₁, real_inner_smul_right, EuclideanSpace.inner_single_right]
  refine ⟨hu_eq, fun hsame ↦ ?_⟩
  rw [hu_eq, hproj] at hsame
  have h0 := congrFun (congrArg WithLp.ofLp hsame) (0 : Fin 2)
  simp [e₀] at h0
  norm_num at h0

end Witnesses

end ContinuousLinearMap

end
