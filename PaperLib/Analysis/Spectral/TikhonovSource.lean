module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Least-Norm Solutions, Iterated Tikhonov Regularization, and Fractional Source Conditions

Minimum-norm solutions of bounded linear operator equations on complete real Hilbert spaces,
iterated Tikhonov regularization via the continuous functional calculus of `T† ∘L T`, and
fractional `β`-source condition bias bounds for unconstrained and constrained Tikhonov estimators.

## Main declarations

- **Least-norm solutions** (`ContinuousLinearMap`):
  `leastNormSolution`, `leastNormSolution_def`, `apply_leastNormSolution`,
  `leastNormSolution_inner_ker_eq_zero`, `leastNormSolution_mem_ker_orthogonal`,
  `norm_sq_eq_norm_sq_leastNormSolution_add`, `norm_leastNormSolution_le`,
  `leastNormSolution_unique`, `leastNormSolution_spec`,
  `leastNormSolution_eq_sub_starProjection`, `exists_leastNorm_solution`.
- **Iterated Tikhonov functional and spectral sequence** (`ContinuousLinearMap`):
  `tikhonovResidualObj`, `tikhonovResidualObj_def`, `tikhonovResidualObj_apply`,
  `iteratedTikhonovOp`, `iteratedTikhonovOp_def`, `iteratedTikhonovOp_apply`,
  `iteratedTikhonovSeq`, `iteratedTikhonovSeq_zero`, `iteratedTikhonovSeq_succ`,
  `tikhonovResidualObj_sub_iteratedTikhonovOp`, `isMinOn_tikhonovResidualObj_iteratedTikhonovOp`,
  `iteratedTikhonovOp_sub_eq`, `iteratedTikhonovSeq_sub_eq`.
- **Fractional `β`-source condition and spectral bias bounds** (`ContinuousLinearMap`):
  `SatisfiesSourceCond`, `satisfiesSourceCond_def`, `satisfiesSourceCond_iff`,
  `norm_iteratedTikhonovSeq_sub_sq_le`, `norm_apply_iteratedTikhonovSeq_sub_sq_le`,
  `norm_constrainedTikhonov_sub_sq_le_of_le_one`,
  `norm_constrainedTikhonov_sub_sq_le_of_convex`.
- **Concrete non-vacuity and sharpness witnesses** (`ContinuousLinearMap`):
  `diagRankOneOp`, `diagRankOneOp_def`, `diagRankOneOp_apply`, `diagRankOneOp_single_zero`,
  `diagRankOneOp_single_one`, `adjoint_diagRankOneOp`, `diagRankOneOp_comp_self`,
  `norm_diagRankOneOp`, `ker_diagRankOneOp_ne_bot`, `leastNormSolution_diagRankOneOp`,
  `satisfiesSourceCond_diagRankOneOp`, `iteratedTikhonovSeq_one_sub`,
  `norm_iteratedTikhonovSeq_one_sub_sq`, `norm_iteratedTikhonovSeq_one_euc2_sub_sq`,
  `norm_iteratedTikhonovSeq_one_real_sub_sq`,
  `norm_iteratedTikhonovSeq_smul_diagRankOneOp_sub_sq`.

## References

* Zihao Li, Hui Lan, Vasilis Syrgkanis, Mengdi Wang, Masatoshi Uehara, *Regularized DeepIV with
  Model Selection*, arXiv:2403.04236 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Least-Norm Solutions of Bounded Linear Equations -/

section LeastNorm

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The canonical minimum-norm solution of `T h = r₀`, obtained by projecting any witness
orthogonally onto `T.kerᗮ`. -/
noncomputable def leastNormSolution (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀) :
    H₁ :=
  hex.choose - T.ker.starProjection hex.choose

/-- Definitional formula for `leastNormSolution` via the orthogonal projection onto `T.ker`. -/
theorem leastNormSolution_def (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀) :
    leastNormSolution T r₀ hex = hex.choose - T.ker.starProjection hex.choose :=
  rfl

/-- Applying `T` to `leastNormSolution T r₀ hex` recovers `r₀`. -/
@[simp, grind =]
theorem apply_leastNormSolution (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀) :
    T (leastNormSolution T r₀ hex) = r₀ := by
  rw [leastNormSolution_def, map_sub]
  have hker : T (T.ker.starProjection hex.choose) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem T.ker hex.choose)
  rw [hker, sub_zero]
  exact hex.choose_spec

/-- `leastNormSolution T r₀ hex` is orthogonal to every vector in `T.ker`. -/
theorem leastNormSolution_inner_ker_eq_zero (T : H₁ →L[ℝ] H₂) (r₀ : H₂)
    (hex : ∃ h : H₁, T h = r₀) {v : H₁} (hv : v ∈ T.ker) :
    ⟪leastNormSolution T r₀ hex, v⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero hex.choose v hv

/-- `leastNormSolution T r₀ hex` belongs to the orthogonal complement `T.kerᗮ`. -/
theorem leastNormSolution_mem_ker_orthogonal (T : H₁ →L[ℝ] H₂) (r₀ : H₂)
    (hex : ∃ h : H₁, T h = r₀) :
    leastNormSolution T r₀ hex ∈ T.kerᗮ :=
  Submodule.sub_starProjection_mem_orthogonal hex.choose

/-- Pythagorean decomposition `‖h‖ ^ 2 = ‖h₀‖ ^ 2 + ‖h - h₀‖ ^ 2` for any solution `h` of
`T h = r₀` around `h₀ = leastNormSolution T r₀ hex`. -/
theorem norm_sq_eq_norm_sq_leastNormSolution_add (T : H₁ →L[ℝ] H₂) (r₀ : H₂)
    (hex : ∃ h : H₁, T h = r₀) {h : H₁} (hh : T h = r₀) :
    ‖h‖ ^ 2 = ‖leastNormSolution T r₀ hex‖ ^ 2 + ‖h - leastNormSolution T r₀ hex‖ ^ 2 := by
  set h₀ := leastNormSolution T r₀ hex
  have hdiff : h - h₀ ∈ T.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hh, apply_leastNormSolution, sub_self]
  have horth : ⟪h₀, h - h₀⟫_ℝ = 0 := leastNormSolution_inner_ker_eq_zero T r₀ hex hdiff
  calc
    ‖h‖ ^ 2 = ‖h₀ + (h - h₀)‖ ^ 2 := by rw [add_sub_cancel]
    _ = ‖h₀‖ ^ 2 + 2 * ⟪h₀, h - h₀⟫_ℝ + ‖h - h₀‖ ^ 2 := norm_add_sq_real h₀ (h - h₀)
    _ = ‖h₀‖ ^ 2 + ‖h - h₀‖ ^ 2 := by rw [horth]; ring

/-- `leastNormSolution T r₀ hex` has minimal norm among all solutions of `T h = r₀`. -/
theorem norm_leastNormSolution_le (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀)
    {h : H₁} (hh : T h = r₀) :
    ‖leastNormSolution T r₀ hex‖ ≤ ‖h‖ := by
  have hsq : ‖leastNormSolution T r₀ hex‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    linarith [norm_sq_eq_norm_sq_leastNormSolution_add T r₀ hex hh,
      sq_nonneg ‖h - leastNormSolution T r₀ hex‖]
  nlinarith [norm_nonneg (leastNormSolution T r₀ hex), norm_nonneg h]

/-- Uniqueness of the minimum-norm solution of `T h = r₀`. -/
theorem leastNormSolution_unique (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀)
    {h₁ : H₁} (hh₁ : T h₁ = r₀) (hmin : ∀ h : H₁, T h = r₀ → ‖h₁‖ ≤ ‖h‖) :
    h₁ = leastNormSolution T r₀ hex := by
  have hle : ‖h₁‖ ≤ ‖leastNormSolution T r₀ hex‖ :=
    hmin (leastNormSolution T r₀ hex) (apply_leastNormSolution T r₀ hex)
  have hsq : ‖h₁‖ ^ 2 ≤ ‖leastNormSolution T r₀ hex‖ ^ 2 := by
    nlinarith [norm_nonneg h₁, norm_nonneg (leastNormSolution T r₀ hex)]
  have hdiff_sq : ‖h₁ - leastNormSolution T r₀ hex‖ ^ 2 ≤ 0 := by
    linarith [norm_sq_eq_norm_sq_leastNormSolution_add T r₀ hex hh₁]
  have hdiff_zero : ‖h₁ - leastNormSolution T r₀ hex‖ = 0 := by
    nlinarith [norm_nonneg (h₁ - leastNormSolution T r₀ hex)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

/-- Bundled feasibility and minimality specification for `leastNormSolution T r₀ hex`. -/
theorem leastNormSolution_spec (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀) :
    T (leastNormSolution T r₀ hex) = r₀ ∧
      (∀ h : H₁, T h = r₀ → ‖leastNormSolution T r₀ hex‖ ≤ ‖h‖) :=
  ⟨apply_leastNormSolution T r₀ hex, fun _ hh ↦ norm_leastNormSolution_le T r₀ hex hh⟩

/-- `leastNormSolution T r₀ hex` equals `h - T.ker.starProjection h` for every
solution `h` of `T h = r₀`. -/
theorem leastNormSolution_eq_sub_starProjection (T : H₁ →L[ℝ] H₂) (r₀ : H₂)
    (hex : ∃ h : H₁, T h = r₀) {h : H₁} (hh : T h = r₀) :
    leastNormSolution T r₀ hex = h - T.ker.starProjection h := by
  symm
  have hker : T (T.ker.starProjection h) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem T.ker h)
  refine leastNormSolution_unique T r₀ hex ?_ ?_
  · rw [map_sub, hker, sub_zero, hh]
  · intro h' hh'
    have hdiff : h' - (h - T.ker.starProjection h) ∈ T.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, map_sub, hker, sub_zero, hh', hh, sub_self]
    have horth : ⟪h - T.ker.starProjection h, h' - (h - T.ker.starProjection h)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero h _ hdiff
    have hsq : ‖h'‖ ^ 2 = ‖h - T.ker.starProjection h‖ ^ 2 +
        ‖h' - (h - T.ker.starProjection h)‖ ^ 2 := by
      calc
        ‖h'‖ ^ 2 = ‖(h - T.ker.starProjection h) +
            (h' - (h - T.ker.starProjection h))‖ ^ 2 := by rw [add_sub_cancel]
        _ = ‖h - T.ker.starProjection h‖ ^ 2 +
            2 * ⟪h - T.ker.starProjection h, h' - (h - T.ker.starProjection h)⟫_ℝ +
            ‖h' - (h - T.ker.starProjection h)‖ ^ 2 := norm_add_sq_real _ _
        _ = ‖h - T.ker.starProjection h‖ ^ 2 +
            ‖h' - (h - T.ker.starProjection h)‖ ^ 2 := by rw [horth]; ring
    nlinarith [norm_nonneg (h - T.ker.starProjection h), norm_nonneg h',
      sq_nonneg ‖h' - (h - T.ker.starProjection h)‖]

/-- Existence and uniqueness of the minimum-norm solution of a consistent bounded linear
equation `T h = r₀` between complete real Hilbert spaces. -/
theorem exists_leastNorm_solution (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (hex : ∃ h : H₁, T h = r₀) :
    ∃ h₀ : H₁, T h₀ = r₀ ∧ (∀ h : H₁, T h = r₀ → ‖h₀‖ ≤ ‖h‖) ∧
      (∀ h₁ : H₁, T h₁ = r₀ → (∀ h : H₁, T h = r₀ → ‖h₁‖ ≤ ‖h‖) → h₁ = h₀) :=
  ⟨leastNormSolution T r₀ hex, apply_leastNormSolution T r₀ hex,
    fun _ hh ↦ norm_leastNormSolution_le T r₀ hex hh,
    fun _ hh₁ hmin ↦ leastNormSolution_unique T r₀ hex hh₁ hmin⟩

end LeastNorm

/-! ### 2. Iterated Tikhonov Functional and Spectral Sequence -/

section ResidualObj

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The quadratic Tikhonov residual objective `‖T h - r₀‖ ^ 2 + α * ‖h - hPrev‖ ^ 2`
centered at a prior iterate `hPrev`. -/
noncomputable def tikhonovResidualObj (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (α : ℝ) (hPrev h : H₁) : ℝ :=
  ‖T h - r₀‖ ^ 2 + α * ‖h - hPrev‖ ^ 2

/-- Definitional formula for `tikhonovResidualObj`. -/
theorem tikhonovResidualObj_def (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (α : ℝ) (hPrev h : H₁) :
    tikhonovResidualObj T r₀ α hPrev h = ‖T h - r₀‖ ^ 2 + α * ‖h - hPrev‖ ^ 2 :=
  rfl

/-- Evaluation rule for `tikhonovResidualObj`. -/
@[simp, grind =]
theorem tikhonovResidualObj_apply (T : H₁ →L[ℝ] H₂) (r₀ : H₂) (α : ℝ) (hPrev h : H₁) :
    tikhonovResidualObj T r₀ α hPrev h = ‖T h - r₀‖ ^ 2 + α * ‖h - hPrev‖ ^ 2 :=
  rfl

end ResidualObj

section IteratedTikhonov

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma adjoint_comp_self_nonneg (T : H₁ →L[ℝ] H₂) :
    0 ≤ T.adjoint ∘L T := by
  have h1 : T.adjoint ∘L (1 : H₂ →L[ℝ] H₂) ∘L T = T.adjoint ∘L T := by
    ext x
    simp
  exact nonneg_iff_isPositive.mpr (h1 ▸ IsPositive.adjoint_conj isPositive_one T)

private lemma adjoint_comp_self_isSelfAdjoint (T : H₁ →L[ℝ] H₂) :
    IsSelfAdjoint (T.adjoint ∘L T) :=
  IsSelfAdjoint.of_nonneg (adjoint_comp_self_nonneg T)

private lemma continuousOn_inv_add_spectrum (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ (T.adjoint ∘L T)) :=
  ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun _ ht ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg (adjoint_comp_self_nonneg T) ht)
      hα)

private lemma add_smul_one_eq_cfc (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁) = cfc (fun t : ℝ ↦ t + α) (T.adjoint ∘L T) := by
  set A := T.adjoint ∘L T
  have hAsa : IsSelfAdjoint A := adjoint_comp_self_isSelfAdjoint T
  rw [cfc_add (a := A) (fun t : ℝ ↦ t) (fun _ : ℝ ↦ α) continuousOn_id continuousOn_const,
    cfc_id' ℝ A hAsa, cfc_const α A hAsa, Algebra.algebraMap_eq_smul_one]

private lemma add_smul_one_mul_cfc_inv (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) *
      cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) = 1 := by
  set A := T.adjoint ∘L T
  have hA : 0 ≤ A := adjoint_comp_self_nonneg T
  have hAsa : IsSelfAdjoint A := adjoint_comp_self_isSelfAdjoint T
  have hcont : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ A) :=
    continuousOn_inv_add_spectrum T hα
  rw [add_smul_one_eq_cfc T α, ← cfc_mul (fun t : ℝ ↦ t + α) (fun t : ℝ ↦ (t + α)⁻¹) A
    (continuousOn_id.add continuousOn_const) hcont]
  have heq : (spectrum ℝ A).EqOn (fun t : ℝ ↦ (t + α) * (t + α)⁻¹) (fun _ : ℝ ↦ (1 : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    exact mul_inv_cancel₀ (by linarith)
  rw [cfc_congr heq, cfc_const_one ℝ A hAsa]

private lemma cfc_inv_mul_add_smul_one (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) *
      (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) = 1 := by
  set A := T.adjoint ∘L T
  rw [add_smul_one_eq_cfc T α,
    (cfc_commute_cfc (fun t : ℝ ↦ (t + α)⁻¹) (fun t : ℝ ↦ t + α) A).eq,
    ← add_smul_one_eq_cfc T α]
  exact add_smul_one_mul_cfc_inv T hα

/-- One step of iterated Tikhonov regularization
`hPrev ↦ (T† ∘L T + α • 1)⁻¹ (T† (T h₀) + α • hPrev)` defined via the real continuous
functional calculus of `T† ∘L T`. -/
noncomputable def iteratedTikhonovOp (T : H₁ →L[ℝ] H₂) (α : ℝ) (h₀ hPrev : H₁) : H₁ :=
  cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) (T.adjoint (T h₀) + α • hPrev)

/-- Definitional formula for `iteratedTikhonovOp`. -/
theorem iteratedTikhonovOp_def (T : H₁ →L[ℝ] H₂) (α : ℝ) (h₀ hPrev : H₁) :
    iteratedTikhonovOp T α h₀ hPrev =
      cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) (T.adjoint (T h₀) + α • hPrev) :=
  rfl

/-- Evaluation rule for `iteratedTikhonovOp`. -/
@[simp, grind =]
theorem iteratedTikhonovOp_apply (T : H₁ →L[ℝ] H₂) (α : ℝ) (h₀ hPrev : H₁) :
    iteratedTikhonovOp T α h₀ hPrev =
      cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) (T.adjoint (T h₀) + α • hPrev) :=
  rfl

/-- The unconstrained iterated Tikhonov sequence starting at `0` and iterating
`iteratedTikhonovOp T α h₀`. -/
noncomputable def iteratedTikhonovSeq (T : H₁ →L[ℝ] H₂) (α : ℝ) (h₀ : H₁) : ℕ → H₁
  | 0 => 0
  | m + 1 => iteratedTikhonovOp T α h₀ (iteratedTikhonovSeq T α h₀ m)

/-- Base case `m = 0` of `iteratedTikhonovSeq`. -/
@[simp, grind =]
theorem iteratedTikhonovSeq_zero (T : H₁ →L[ℝ] H₂) (α : ℝ) (h₀ : H₁) :
    iteratedTikhonovSeq T α h₀ 0 = 0 :=
  rfl

/-- Recursive step `m + 1` of `iteratedTikhonovSeq`. -/
@[simp, grind =]
theorem iteratedTikhonovSeq_succ (T : H₁ →L[ℝ] H₂) (α : ℝ) (h₀ : H₁) (m : ℕ) :
    iteratedTikhonovSeq T α h₀ (m + 1) =
      iteratedTikhonovOp T α h₀ (iteratedTikhonovSeq T α h₀ m) :=
  rfl

private lemma normal_eq_iteratedTikhonovOp (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (h₀ hPrev : H₁) :
    T.adjoint (T (iteratedTikhonovOp T α h₀ hPrev - h₀)) +
      α • (iteratedTikhonovOp T α h₀ hPrev - hPrev) = 0 := by
  set hStar := iteratedTikhonovOp T α h₀ hPrev
  have h1 : (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) hStar = T.adjoint (T h₀) + α • hPrev := by
    calc
      (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) hStar
        = ((T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) *
            cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T)) (T.adjoint (T h₀) + α • hPrev) := by
          dsimp only [hStar]
          rw [iteratedTikhonovOp_def]
          rfl
      _ = (1 : H₁ →L[ℝ] H₁) (T.adjoint (T h₀) + α • hPrev) := by
          rw [add_smul_one_mul_cfc_inv T hα]
      _ = T.adjoint (T h₀) + α • hPrev := rfl
  have h2 : T.adjoint (T hStar) + α • hStar = T.adjoint (T h₀) + α • hPrev := by
    have h1' : (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) hStar =
        T.adjoint (T hStar) + α • hStar := by
      rw [add_apply, comp_apply, smul_apply, one_apply_eq_self]
    exact h1'.symm.trans h1
  calc
    T.adjoint (T (hStar - h₀)) + α • (hStar - hPrev)
      = (T.adjoint (T hStar) + α • hStar) - (T.adjoint (T h₀) + α • hPrev) := by
        rw [map_sub, map_sub, smul_sub]
        abel
    _ = 0 := by rw [h2, sub_self]

/-- Exact global strong-convexity and optimality identity for `tikhonovResidualObj` around
`hStar = iteratedTikhonovOp T α h₀ hPrev` when `0 < α`. -/
theorem tikhonovResidualObj_sub_iteratedTikhonovOp (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (h₀ hPrev h : H₁) :
    tikhonovResidualObj T (T h₀) α hPrev h -
        tikhonovResidualObj T (T h₀) α hPrev (iteratedTikhonovOp T α h₀ hPrev) =
      ‖T (h - iteratedTikhonovOp T α h₀ hPrev)‖ ^ 2 +
        α * ‖h - iteratedTikhonovOp T α h₀ hPrev‖ ^ 2 := by
  set hStar := iteratedTikhonovOp T α h₀ hPrev
  set d := h - hStar
  have hsplit1 : T h - T h₀ = T d + T (hStar - h₀) := by
    rw [← map_add, sub_add_sub_cancel, map_sub]
  have hsplit2 : h - hPrev = d + (hStar - hPrev) := by
    simp [d]
  have hnorm1 : ‖T h - T h₀‖ ^ 2 =
      ‖T d‖ ^ 2 + 2 * ⟪T d, T (hStar - h₀)⟫_ℝ + ‖T (hStar - h₀)‖ ^ 2 := by
    rw [hsplit1, norm_add_sq_real]
  have hnorm2 : ‖h - hPrev‖ ^ 2 =
      ‖d‖ ^ 2 + 2 * ⟪d, hStar - hPrev⟫_ℝ + ‖hStar - hPrev‖ ^ 2 := by
    rw [hsplit2, norm_add_sq_real]
  have hcross : ⟪T d, T (hStar - h₀)⟫_ℝ + α * ⟪d, hStar - hPrev⟫_ℝ = 0 := by
    rw [← adjoint_inner_right, ← inner_smul_right, ← inner_add_right,
      normal_eq_iteratedTikhonovOp T hα h₀ hPrev, inner_zero_right]
  simp only [tikhonovResidualObj_apply]
  rw [hnorm1, hnorm2, map_sub T hStar h₀]
  rw [map_sub T hStar h₀] at hcross
  linear_combination 2 * hcross

/-- `iteratedTikhonovOp T α h₀ hPrev` is a global minimizer of
`tikhonovResidualObj T (T h₀) α hPrev` when `0 < α`. -/
theorem isMinOn_tikhonovResidualObj_iteratedTikhonovOp (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (h₀ hPrev : H₁) :
    IsMinOn (tikhonovResidualObj T (T h₀) α hPrev) Set.univ
      (iteratedTikhonovOp T α h₀ hPrev) := by
  intro h _
  change tikhonovResidualObj T (T h₀) α hPrev (iteratedTikhonovOp T α h₀ hPrev) ≤
    tikhonovResidualObj T (T h₀) α hPrev h
  have hid := tikhonovResidualObj_sub_iteratedTikhonovOp T hα h₀ hPrev h
  have hnonneg : 0 ≤ ‖T (h - iteratedTikhonovOp T α h₀ hPrev)‖ ^ 2 +
      α * ‖h - iteratedTikhonovOp T α h₀ hPrev‖ ^ 2 := by
    positivity
  linarith

/-- Exact single-step error recursion for `iteratedTikhonovOp` when `0 < α`:
`iteratedTikhonovOp T α h₀ hPrev - h₀ = α • cfc (fun t : ℝ ↦ (t + α)⁻¹) (T† ∘L T) (hPrev - h₀)`. -/
theorem iteratedTikhonovOp_sub_eq (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (h₀ hPrev : H₁) :
    iteratedTikhonovOp T α h₀ hPrev - h₀ =
      α • cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) (hPrev - h₀) := by
  set hStar := iteratedTikhonovOp T α h₀ hPrev
  have hnorm : T.adjoint (T (hStar - h₀)) + α • (hStar - hPrev) = 0 :=
    normal_eq_iteratedTikhonovOp T hα h₀ hPrev
  have hlin : (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) (hStar - h₀) = α • (hPrev - h₀) := by
    have hdiff : hStar - hPrev = (hStar - h₀) - (hPrev - h₀) := by abel
    have hact : (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) (hStar - h₀) =
        T.adjoint (T (hStar - h₀)) + α • (hStar - h₀) := by
      rw [add_apply, comp_apply, smul_apply, one_apply_eq_self]
    rw [hdiff, smul_sub, ← add_sub_assoc] at hnorm
    rw [hact]
    exact sub_eq_zero.mp hnorm
  calc
    hStar - h₀ = (1 : H₁ →L[ℝ] H₁) (hStar - h₀) := rfl
    _ = (cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) *
          (T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁))) (hStar - h₀) := by
        rw [cfc_inv_mul_add_smul_one T hα]
    _ = cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T)
          ((T.adjoint ∘L T + α • (1 : H₁ →L[ℝ] H₁)) (hStar - h₀)) := rfl
    _ = cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) (α • (hPrev - h₀)) := by
        rw [hlin]
    _ = α • cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T) (hPrev - h₀) := by
        rw [map_smul]

/-- Closed-form spectral error representation for `iteratedTikhonovSeq` when `0 < α`:
`iteratedTikhonovSeq T α h₀ m - h₀ = -(α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) (T† ∘L T) h₀)`. -/
theorem iteratedTikhonovSeq_sub_eq (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (h₀ : H₁) (m : ℕ) :
    iteratedTikhonovSeq T α h₀ m - h₀ =
      -(α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) (T.adjoint ∘L T) h₀) := by
  set A := T.adjoint ∘L T
  have hAsa : IsSelfAdjoint A := adjoint_comp_self_isSelfAdjoint T
  have hcont : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ A) :=
    continuousOn_inv_add_spectrum T hα
  induction m with
  | zero =>
    simp only [iteratedTikhonovSeq_zero, zero_sub, pow_zero, one_smul]
    rw [cfc_const_one ℝ A hAsa]
    rfl
  | succ m ih =>
    rw [iteratedTikhonovSeq_succ, iteratedTikhonovOp_sub_eq T hα h₀, ih, map_neg, map_smul,
      smul_neg, smul_smul, ← pow_succ']
    have hpow : cfc (fun t : ℝ ↦ (t + α)⁻¹) A * cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) A =
        cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ (m + 1)) A := by
      rw [← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹) (fun t : ℝ ↦ (t + α)⁻¹ ^ m) A hcont (hcont.pow m)]
      refine cfc_congr fun t _ ↦ ?_
      rw [pow_succ']
    calc
      -(α ^ (m + 1) • (cfc (fun t : ℝ ↦ (t + α)⁻¹) (T.adjoint ∘L T))
          ((cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) A) h₀))
        = -(α ^ (m + 1) • ((cfc (fun t : ℝ ↦ (t + α)⁻¹) A *
            cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) A) h₀)) := rfl
      _ = -(α ^ (m + 1) • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ (m + 1)) A h₀) := by rw [hpow]

end IteratedTikhonov

/-! ### 3. Fractional `β`-Source Condition and Spectral Bias Bounds -/

section SourceCondition

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The fractional `β`-source condition `h₀ = (T† ∘L T) ^ (β / 2) w₀`, defined via the unital
real continuous functional calculus `CFC.rpow`. -/
def SatisfiesSourceCond (T : H₁ →L[ℝ] H₂) (β : ℝ) (h₀ w₀ : H₁) : Prop :=
  h₀ = CFC.rpow (T.adjoint ∘L T) (β / 2) w₀

/-- Definitional equivalence for `SatisfiesSourceCond`. -/
theorem satisfiesSourceCond_def (T : H₁ →L[ℝ] H₂) (β : ℝ) (h₀ w₀ : H₁) :
    SatisfiesSourceCond T β h₀ w₀ ↔ h₀ = CFC.rpow (T.adjoint ∘L T) (β / 2) w₀ :=
  Iff.rfl

/-- Unfolding equivalence for `SatisfiesSourceCond`. -/
@[simp, grind =]
theorem satisfiesSourceCond_iff (T : H₁ →L[ℝ] H₂) (β : ℝ) (h₀ w₀ : H₁) :
    SatisfiesSourceCond T β h₀ w₀ ↔ h₀ = CFC.rpow (T.adjoint ∘L T) (β / 2) w₀ :=
  Iff.rfl

private lemma spectrum_adjoint_comp_self_subset_Icc {T : H₁ →L[ℝ] H₂} (hT : ‖T‖ ≤ 1) :
    spectrum ℝ (T.adjoint ∘L T) ⊆ Set.Icc 0 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg (adjoint_comp_self_nonneg T) ht, ?_⟩
  have hnormA : ‖T.adjoint ∘L T‖ ≤ 1 := by
    rw [norm_adjoint_comp_self]
    calc
      ‖T‖ * ‖T‖ ≤ 1 * 1 := mul_le_mul hT hT (norm_nonneg T) zero_le_one
      _ = 1 := one_mul 1
  exact (Real.le_norm_self t).trans
    ((IsometricContinuousFunctionalCalculus.norm_spectrum_le (T.adjoint ∘L T) ht
      (adjoint_comp_self_isSelfAdjoint T)).trans hnormA)

private lemma scalar_tikhonov_rpow_le {α p t : ℝ} {m : ℕ} (hα : 0 < α) (hp : 0 ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    α ^ m * ((t + α)⁻¹ ^ m * t ^ p) ≤ α ^ min p (m : ℝ) := by
  have hta : 0 < t + α := add_pos_of_nonneg_of_pos ht0 hα
  by_cases hpm : p ≤ (m : ℝ)
  · rw [min_eq_left hpm]
    have htp : t ^ p ≤ (t + α) ^ p := Real.rpow_le_rpow ht0 (by linarith) hp
    have hinv : (t + α)⁻¹ ^ m = (t + α) ^ (-(m : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hta.le]
    have hcomb : (t + α) ^ (-(m : ℝ)) * (t + α) ^ p = (t + α) ^ (p - (m : ℝ)) := by
      rw [← Real.rpow_add hta]
      ring_nf
    have hdrop : (t + α) ^ (p - (m : ℝ)) ≤ α ^ (p - (m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hα (by linarith) (sub_nonpos.mpr hpm)
    calc
      α ^ m * ((t + α)⁻¹ ^ m * t ^ p)
        ≤ α ^ m * ((t + α)⁻¹ ^ m * (t + α) ^ p) := by gcongr
      _ = α ^ (m : ℝ) * ((t + α) ^ (-(m : ℝ)) * (t + α) ^ p) := by
          rw [hinv, Real.rpow_natCast]
      _ = α ^ (m : ℝ) * (t + α) ^ (p - (m : ℝ)) := by rw [hcomb]
      _ ≤ α ^ (m : ℝ) * α ^ (p - (m : ℝ)) := by gcongr
      _ = α ^ p := by
          rw [← Real.rpow_add hα]
          ring_nf
  · push Not at hpm
    rw [min_eq_right hpm.le]
    have htp : t ^ p ≤ t ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (Nat.cast_nonneg m) hpm.le
    have htm : t ^ m ≤ (t + α) ^ m := pow_le_pow_left₀ ht0 (by linarith) m
    have hcancel : (t + α)⁻¹ ^ m * (t + α) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hta.ne', one_pow]
    calc
      α ^ m * ((t + α)⁻¹ ^ m * t ^ p)
        ≤ α ^ m * ((t + α)⁻¹ ^ m * t ^ (m : ℝ)) := by gcongr
      _ = α ^ m * ((t + α)⁻¹ ^ m * t ^ m) := by rw [Real.rpow_natCast]
      _ ≤ α ^ m * ((t + α)⁻¹ ^ m * (t + α) ^ m) := by gcongr
      _ = α ^ m := by rw [hcancel, mul_one]
      _ = α ^ (m : ℝ) := (Real.rpow_natCast α m).symm

private lemma norm_smul_cfc_rpow_sq_le (T : H₁ →L[ℝ] H₂) {α p : ℝ} (m : ℕ) (w₀ : H₁)
    (hα : 0 < α) (hp : 0 ≤ p) (hT : ‖T‖ ≤ 1) :
    ‖α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) (T.adjoint ∘L T) w₀‖ ^ 2 ≤
      ‖w₀‖ ^ 2 * α ^ min (2 * p) (2 * (m : ℝ)) := by
  set A := T.adjoint ∘L T
  have hspec := spectrum_adjoint_comp_self_subset_Icc hT
  have hop : ‖cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) A‖ ≤
      (α ^ m)⁻¹ * α ^ min p (m : ℝ) := by
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    obtain ⟨ht0, ht1⟩ := hspec ht
    have hval_nonneg : 0 ≤ (t + α)⁻¹ ^ m * t ^ p :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) m) (Real.rpow_nonneg ht0 p)
    rw [Real.norm_of_nonneg hval_nonneg]
    have hsc := scalar_tikhonov_rpow_le hα hp ht0 ht1 (m := m)
    exact (le_inv_mul_iff₀ (pow_pos hα m)).mpr hsc
  have hvec : ‖α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) A w₀‖ ≤
      ‖w₀‖ * α ^ min p (m : ℝ) := by
    calc
      ‖α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) A w₀‖
        = α ^ m * ‖cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) A w₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hα.le m)]
      _ ≤ α ^ m * (‖cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) A‖ * ‖w₀‖) := by
          gcongr
          exact le_opNorm _ w₀
      _ ≤ α ^ m * (((α ^ m)⁻¹ * α ^ min p (m : ℝ)) * ‖w₀‖) := by gcongr
      _ = ‖w₀‖ * α ^ min p (m : ℝ) := by
          have hne : α ^ m ≠ 0 := pow_ne_zero m hα.ne'
          field_simp [hne]
  have hmin : 2 * min p (m : ℝ) = min (2 * p) (2 * (m : ℝ)) := by
    rcases le_total p (m : ℝ) with hpm | hmp
    · rw [min_eq_left hpm, min_eq_left (by linarith)]
    · rw [min_eq_right hmp, min_eq_right (by linarith)]
  calc
    ‖α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ p) A w₀‖ ^ 2
      ≤ (‖w₀‖ * α ^ min p (m : ℝ)) ^ 2 := by
        gcongr
    _ = ‖w₀‖ ^ 2 * (α ^ min p (m : ℝ)) ^ 2 := by ring
    _ = ‖w₀‖ ^ 2 * α ^ (2 * min p (m : ℝ)) := by
        rw [← Real.rpow_natCast (α ^ min p (m : ℝ)) 2, ← Real.rpow_mul hα.le]
        congr 2
        ring
    _ = ‖w₀‖ ^ 2 * α ^ min (2 * p) (2 * (m : ℝ)) := by rw [hmin]

/-- Spectral estimation error bound for unconstrained iterated Tikhonov regularization under a
fractional `β`-source condition: for `0 < α`, `0 ≤ β`, `‖T‖ ≤ 1`, and `h₀ = (T† ∘L T) ^ (β / 2) w₀`,
`‖iteratedTikhonovSeq T α h₀ m - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min β (2 * m)`. -/
theorem norm_iteratedTikhonovSeq_sub_sq_le (T : H₁ →L[ℝ] H₂) {α β : ℝ} {h₀ w₀ : H₁}
    (m : ℕ) (hα : 0 < α) (hβ : 0 ≤ β) (hT : ‖T‖ ≤ 1)
    (hsrc : SatisfiesSourceCond T β h₀ w₀) :
    ‖iteratedTikhonovSeq T α h₀ m - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min β (2 * (m : ℝ)) := by
  set A := T.adjoint ∘L T
  have hA : 0 ≤ A := adjoint_comp_self_nonneg T
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹ ^ m) (spectrum ℝ A) :=
    (continuousOn_inv_add_spectrum T hα).pow m
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ (β / 2)) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hvec : iteratedTikhonovSeq T α h₀ m - h₀ =
      -(α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ (β / 2)) A w₀) := by
    rw [iteratedTikhonovSeq_sub_eq T hα h₀ m, (satisfiesSourceCond_iff T β h₀ w₀).mp hsrc,
      CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
    change -(α ^ m • (cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) A *
      cfc (fun t : ℝ ↦ t ^ (β / 2)) A) w₀) = _
    rw [← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹ ^ m) (fun t : ℝ ↦ t ^ (β / 2)) A hcont_inv hcont_pow]
  rw [hvec, norm_neg]
  have hbound := norm_smul_cfc_rpow_sq_le T m w₀ hα (by positivity : 0 ≤ β / 2) hT
  have h2p : 2 * (β / 2) = β := by ring
  rwa [h2p] at hbound

/-- Spectral prediction-error bound for unconstrained iterated Tikhonov regularization under a
fractional `β`-source condition: for `0 < α`, `0 ≤ β`, `‖T‖ ≤ 1`, and
`h₀ = (T† ∘L T) ^ (β / 2) w₀`,
`‖T (iteratedTikhonovSeq T α h₀ m - h₀)‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min (β + 1) (2 * m)`. -/
theorem norm_apply_iteratedTikhonovSeq_sub_sq_le (T : H₁ →L[ℝ] H₂) {α β : ℝ} {h₀ w₀ : H₁}
    (m : ℕ) (hα : 0 < α) (hβ : 0 ≤ β) (hT : ‖T‖ ≤ 1)
    (hsrc : SatisfiesSourceCond T β h₀ w₀) :
    ‖T (iteratedTikhonovSeq T α h₀ m - h₀)‖ ^ 2 ≤
      ‖w₀‖ ^ 2 * α ^ min (β + 1) (2 * (m : ℝ)) := by
  set A := T.adjoint ∘L T
  have hA : 0 ≤ A := adjoint_comp_self_nonneg T
  have hcont_half : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹ ^ m) (spectrum ℝ A) :=
    (continuousOn_inv_add_spectrum T hα).pow m
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ (β / 2)) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
  set u := iteratedTikhonovSeq T α h₀ m - h₀
  have hnorm_Tu : ‖T u‖ ^ 2 = ‖CFC.sqrt A u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← adjoint_inner_left,
      ← comp_apply, ← inner_sqrt_apply_sqrt_apply_eq_inner hA u u]
  have hu : u = -(α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ (β / 2)) A w₀) := by
    dsimp only [u]
    rw [iteratedTikhonovSeq_sub_eq T hα h₀ m, (satisfiesSourceCond_iff T β h₀ w₀).mp hsrc,
      CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
    change -(α ^ m • (cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m) A *
      cfc (fun t : ℝ ↦ t ^ (β / 2)) A) w₀) = _
    rw [← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹ ^ m) (fun t : ℝ ↦ t ^ (β / 2)) A hcont_inv hcont_pow]
  have hsqrt_u : CFC.sqrt A u =
      -(α ^ m • cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ ((β + 1) / 2)) A w₀) := by
    rw [hu, map_neg, map_smul, CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hA]
    change -(α ^ m • (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) A *
      cfc (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ (β / 2)) A) w₀) = _
    rw [← cfc_mul (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ (β / 2)) A
      hcont_half (hcont_inv.mul hcont_pow)]
    have heq : (spectrum ℝ A).EqOn
        (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * ((t + α)⁻¹ ^ m * t ^ (β / 2)))
        (fun t : ℝ ↦ (t + α)⁻¹ ^ m * t ^ ((β + 1) / 2)) := by
      intro t ht
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · have hpos2 : (β + 1) / 2 ≠ 0 := by linarith
        simp [Real.zero_rpow hpos2]
      · have hadd : t ^ (1 / 2 : ℝ) * t ^ (β / 2) = t ^ ((β + 1) / 2) := by
          rw [← Real.rpow_add htpos]
          ring_nf
        calc
          t ^ (1 / 2 : ℝ) * ((t + α)⁻¹ ^ m * t ^ (β / 2))
            = (t + α)⁻¹ ^ m * (t ^ (1 / 2 : ℝ) * t ^ (β / 2)) := by ring
          _ = (t + α)⁻¹ ^ m * t ^ ((β + 1) / 2) := by rw [hadd]
    rw [cfc_congr heq]
  rw [hnorm_Tu, hsqrt_u, norm_neg]
  have hbound := norm_smul_cfc_rpow_sq_le T m w₀ hα (by positivity : 0 ≤ (β + 1) / 2) hT
  have h2p : 2 * ((β + 1) / 2) = β + 1 := by ring
  rwa [h2p] at hbound

private lemma rpow_le_alpha_linear {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ht0 : 0 ≤ t) :
    t ^ β ≤ α ^ (β - 1) * t + α ^ β := by
  have hs0 : 0 ≤ t / α := div_nonneg ht0 hα.le
  have hs_le : (t / α) ^ β ≤ t / α + 1 := by
    rcases le_total (t / α) 1 with hs1 | hs1
    · rcases eq_or_lt_of_le hβ with rfl | hβpos
      · simpa using hs0
      · exact (Real.rpow_le_rpow hs0 hs1 hβ).trans (by simp [hs0])
    · exact (Real.rpow_le_rpow_of_exponent_le hs1 hβ₁).trans (by simp)
  have hmul : α ^ β * (t / α) ^ β ≤ α ^ β * (t / α + 1) :=
    mul_le_mul_of_nonneg_left hs_le (Real.rpow_nonneg hα.le β)
  have hleft : α ^ β * (t / α) ^ β = t ^ β := by
    rw [Real.div_rpow ht0 hα.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hα β).ne']
  have hright : α ^ β * (t / α + 1) = α ^ (β - 1) * t + α ^ β := by
    have hsub : α ^ (β - 1) = α ^ β * α⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hα, Real.rpow_neg_one]
    rw [hsub]
    ring
  linarith

private lemma source_rpow_norm_sq_le (T : H₁ →L[ℝ] H₂) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hT : ‖T‖ ≤ 1) (u : H₁) :
    α ^ (1 - β) * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ ^ 2 ≤ ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 := by
  set A := T.adjoint ∘L T
  have hA : 0 ≤ A := adjoint_comp_self_nonneg T
  have hAsa : IsSelfAdjoint A := adjoint_comp_self_isSelfAdjoint T
  have hspec := spectrum_adjoint_comp_self_subset_Icc hT
  have hcont_half : ContinuousOn (fun t : ℝ ↦ t ^ (β / 2)) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hcont_full : ContinuousOn (fun t : ℝ ↦ t ^ β) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ α ^ (β - 1) * t + α ^ β) (spectrum ℝ A) :=
    (continuousOn_const.mul continuousOn_id).add continuousOn_const
  have hsq_op : CFC.rpow A (β / 2) * CFC.rpow A (β / 2) = cfc (fun t : ℝ ↦ t ^ β) A := by
    simp only [CFC.rpow_eq_pow]
    rw [CFC.rpow_eq_cfc_real hA, ← cfc_mul (fun t : ℝ ↦ t ^ (β / 2)) (fun t : ℝ ↦ t ^ (β / 2)) A
      hcont_half hcont_half]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (hspec ht).1
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · rcases eq_or_lt_of_le hβ with rfl | hβpos
      · simp
      · have h1 : β / 2 ≠ 0 := by linarith
        simp [Real.zero_rpow h1, Real.zero_rpow hβpos.ne']
    · rw [← Real.rpow_add htpos]
      ring_nf
  have hrhs_op : cfc (fun t : ℝ ↦ α ^ (β - 1) * t + α ^ β) A =
      α ^ (β - 1) • A + α ^ β • (1 : H₁ →L[ℝ] H₁) := by
    rw [cfc_add (a := A) (fun t : ℝ ↦ α ^ (β - 1) * t) (fun _ : ℝ ↦ α ^ β)
      (continuousOn_const.mul continuousOn_id) continuousOn_const,
      cfc_const_mul (α ^ (β - 1)) (fun t : ℝ ↦ t) A continuousOn_id, cfc_id' ℝ A hAsa,
      cfc_const (α ^ β) A hAsa, Algebra.algebraMap_eq_smul_one]
  have hop_le : cfc (fun t : ℝ ↦ t ^ β) A ≤ α ^ (β - 1) • A + α ^ β • (1 : H₁ →L[ℝ] H₁) := by
    rw [← hrhs_op, cfc_le_iff (fun t : ℝ ↦ t ^ β) (fun t : ℝ ↦ α ^ (β - 1) * t + α ^ β) A
      hcont_full hcont_rhs hAsa]
    exact fun t ht ↦ rpow_le_alpha_linear hα hβ hβ₁ (hspec ht).1
  have hpos :
      ((α ^ (β - 1) • A + α ^ β • (1 : H₁ →L[ℝ] H₁)) - cfc (fun t : ℝ ↦ t ^ β) A).IsPositive :=
    nonneg_iff_isPositive.mp (sub_nonneg.mpr hop_le)
  have hinner_diff : 0 ≤ ⟪((α ^ (β - 1) • A + α ^ β • (1 : H₁ →L[ℝ] H₁)) -
      cfc (fun t : ℝ ↦ t ^ β) A) u, u⟫_ℝ :=
    hpos.re_inner_nonneg_left u
  have hsa_rpow : IsSelfAdjoint (CFC.rpow A (β / 2)) :=
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hleft_inner : ⟪cfc (fun t : ℝ ↦ t ^ β) A u, u⟫_ℝ = ‖CFC.rpow A (β / 2) u‖ ^ 2 := by
    rw [← hsq_op]
    change ⟪CFC.rpow A (β / 2) (CFC.rpow A (β / 2) u), u⟫_ℝ = ‖CFC.rpow A (β / 2) u‖ ^ 2
    rw [← adjoint_inner_right, hsa_rpow.adjoint_eq, real_inner_self_eq_norm_sq]
  have hright_inner : ⟪(α ^ (β - 1) • A + α ^ β • (1 : H₁ →L[ℝ] H₁)) u, u⟫_ℝ =
      α ^ (β - 1) * ‖T u‖ ^ 2 + α ^ β * ‖u‖ ^ 2 := by
    simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, A, comp_apply,
      adjoint_inner_left]
  have hinner_le : ‖CFC.rpow A (β / 2) u‖ ^ 2 ≤ α ^ (β - 1) * ‖T u‖ ^ 2 + α ^ β * ‖u‖ ^ 2 := by
    rw [← hleft_inner, ← hright_inner]
    rw [sub_apply, inner_sub_left] at hinner_diff
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner_le (Real.rpow_nonneg hα.le (1 - β))
  have hc1 : α ^ (1 - β) * α ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hα]
    ring_nf
    exact Real.rpow_zero α
  have hc2 : α ^ (1 - β) * α ^ β = α := by
    rw [← Real.rpow_add hα]
    ring_nf
    exact Real.rpow_one α
  calc
    α ^ (1 - β) * ‖CFC.rpow A (β / 2) u‖ ^ 2
      ≤ α ^ (1 - β) * (α ^ (β - 1) * ‖T u‖ ^ 2 + α ^ β * ‖u‖ ^ 2) := hmul
    _ = (α ^ (1 - β) * α ^ (β - 1)) * ‖T u‖ ^ 2 + (α ^ (1 - β) * α ^ β) * ‖u‖ ^ 2 := by ring
    _ = ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 := by rw [hc1, hc2, one_mul]

private lemma norm_sq_le_of_quad_source_bound (T : H₁ →L[ℝ] H₂) {α β c : ℝ} {w₀ u : H₁}
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hT : ‖T‖ ≤ 1)
    (hquad : ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤
      c * α * ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖) :
    ‖u‖ ^ 2 ≤ c ^ 2 * ‖w₀‖ ^ 2 * α ^ β := by
  set r := ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hinterp : α ^ (1 - β) * r ^ 2 ≤ ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 :=
    source_rpow_norm_sq_le T hα hβ hβ₁ hT u
  have hr_quad : α ^ (1 - β) * r ^ 2 ≤ c * α * ‖w₀‖ * r := hinterp.trans hquad
  have hr_le : r ≤ c * α ^ β * ‖w₀‖ := by
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · rw [← hr0]
      positivity
    · have h1 : α ^ (1 - β) * r ≤ c * α * ‖w₀‖ := by
        nlinarith [hrpos]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα.le (β - 1))
      have hc1 : α ^ (β - 1) * α ^ (1 - β) = 1 := by
        rw [← Real.rpow_add hα]
        ring_nf
        exact Real.rpow_zero α
      have hc2 : α ^ (β - 1) * α = α ^ β := by
        have hβ_eq : β = (β - 1) + 1 := by ring
        conv_rhs => rw [hβ_eq]
        rw [Real.rpow_add hα, Real.rpow_one]
      calc
        r = (α ^ (β - 1) * α ^ (1 - β)) * r := by rw [hc1, one_mul]
        _ = α ^ (β - 1) * (α ^ (1 - β) * r) := by ring
        _ ≤ α ^ (β - 1) * (c * α * ‖w₀‖) := hmul
        _ = c * (α ^ (β - 1) * α) * ‖w₀‖ := by ring
        _ = c * α ^ β * ‖w₀‖ := by rw [hc2]
  have h1β : α ^ (1 + β) = α * α ^ β := by
    rw [Real.rpow_add hα, Real.rpow_one]
  have hαu : α * ‖u‖ ^ 2 ≤ c ^ 2 * α ^ (1 + β) * ‖w₀‖ ^ 2 := by
    calc
      α * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ c * α * ‖w₀‖ * r := hquad
      _ ≤ c * α * ‖w₀‖ * (c * α ^ β * ‖w₀‖) := by gcongr
      _ = c ^ 2 * (α * α ^ β) * ‖w₀‖ ^ 2 := by ring
      _ = c ^ 2 * α ^ (1 + β) * ‖w₀‖ ^ 2 := by rw [h1β]
  rw [h1β] at hαu
  have hfinal : α * ‖u‖ ^ 2 ≤ α * (c ^ 2 * ‖w₀‖ ^ 2 * α ^ β) := by
    linarith [show c ^ 2 * (α * α ^ β) * ‖w₀‖ ^ 2 = α * (c ^ 2 * ‖w₀‖ ^ 2 * α ^ β) by ring]
  exact le_of_mul_le_mul_left hfinal hα

/-- Constrained variational Tikhonov bias bound over an arbitrary subset `S : Set H₁` containing
`h₀` under a fractional `β`-source condition with `0 ≤ β ≤ 1` (requiring no convexity on `S`):
`‖hStar - h₀‖ ^ 2 ≤ 4 * ‖w₀‖ ^ 2 * α ^ β`. -/
theorem norm_constrainedTikhonov_sub_sq_le_of_le_one (T : H₁ →L[ℝ] H₂) {α β : ℝ}
    {h₀ w₀ hStar : H₁} {S : Set H₁} (hα : 0 < α) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hT : ‖T‖ ≤ 1)
    (hsrc : SatisfiesSourceCond T β h₀ w₀) (hh₀ : h₀ ∈ S)
    (hmin : IsMinOn (tikhonovResidualObj T (T h₀) α 0) S hStar) :
    ‖hStar - h₀‖ ^ 2 ≤ 4 * ‖w₀‖ ^ 2 * α ^ β := by
  have hle : tikhonovResidualObj T (T h₀) α 0 hStar ≤ tikhonovResidualObj T (T h₀) α 0 h₀ :=
    hmin hh₀
  simp only [tikhonovResidualObj_apply, sub_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hle
  set u := hStar - h₀
  have hTu : T u = T hStar - T h₀ := map_sub T hStar h₀
  have hnorm_diff : ‖hStar‖ ^ 2 - ‖h₀‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪h₀, u⟫_ℝ := by
    have heq : hStar = u + h₀ := (sub_add_cancel hStar h₀).symm
    rw [heq, norm_add_sq_real, real_inner_comm u h₀]
    ring
  have hquad0 : ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤ 2 * α * ⟪h₀, -u⟫_ℝ := by
    have h1 : ‖T u‖ ^ 2 + α * (‖hStar‖ ^ 2 - ‖h₀‖ ^ 2) ≤ 0 := by
      rw [hTu]
      linarith
    rw [hnorm_diff] at h1
    rw [inner_neg_right]
    linarith
  have hsa_rpow : IsSelfAdjoint (CFC.rpow (T.adjoint ∘L T) (β / 2)) :=
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hquad : ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤
      2 * α * ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ := by
    have hinner : ⟪h₀, -u⟫_ℝ ≤ ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ := by
      rw [(satisfiesSourceCond_iff T β h₀ w₀).mp hsrc, ← hsa_rpow.adjoint_eq,
        adjoint_inner_left, hsa_rpow.adjoint_eq, map_neg]
      exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    calc
      ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤ 2 * α * ⟪h₀, -u⟫_ℝ := hquad0
      _ ≤ 2 * α * (‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖) := by gcongr
      _ = 2 * α * ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ := by ring
  have hres :=
    norm_sq_le_of_quad_source_bound T (by norm_num : (0 : ℝ) < 2) hα hβ hβ₁ hT hquad
  linarith [show (2 : ℝ) ^ 2 * ‖w₀‖ ^ 2 * α ^ β = 4 * ‖w₀‖ ^ 2 * α ^ β by ring]

/-- Sharp constrained variational Tikhonov bias bound over a convex subset `S : Set H₁` containing
`h₀` under a fractional `β`-source condition with `0 ≤ β ≤ 1`:
`‖hStar - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ β`. -/
theorem norm_constrainedTikhonov_sub_sq_le_of_convex (T : H₁ →L[ℝ] H₂) {α β : ℝ}
    {h₀ w₀ hStar : H₁} {S : Set H₁} (hS : Convex ℝ S) (hα : 0 < α) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hT : ‖T‖ ≤ 1) (hsrc : SatisfiesSourceCond T β h₀ w₀) (hh₀ : h₀ ∈ S) (hhStar : hStar ∈ S)
    (hmin : IsMinOn (tikhonovResidualObj T (T h₀) α 0) S hStar) :
    ‖hStar - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ β := by
  set v := h₀ - hStar
  have hvar : ∀ t : ℝ, 0 < t → t ≤ 1 →
      2 * ‖T v‖ ^ 2 - 2 * α * ⟪hStar, v⟫_ℝ ≤ t * (‖T v‖ ^ 2 + α * ‖v‖ ^ 2) := by
    intro t ht0 ht1
    have hmem : (1 - t) • hStar + t • h₀ ∈ S :=
      hS hhStar hh₀ (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hcomb : (1 - t) • hStar + t • h₀ = hStar + t • v := by
      simp only [v, sub_smul, one_smul, smul_sub]
      abel
    have hle : tikhonovResidualObj T (T h₀) α 0 hStar ≤
        tikhonovResidualObj T (T h₀) α 0 (hStar + t • v) := by
      rw [← hcomb]
      exact hmin hmem
    simp only [tikhonovResidualObj_apply, sub_zero] at hle
    have hT_lhs : T hStar - T h₀ = -T v := by
      simp [v, map_sub]
    have hT_rhs : T (hStar + t • v) - T h₀ = (t - 1) • T v := by
      rw [map_add, map_smul, sub_smul, one_smul]
      simp only [v, map_sub]
      abel
    have hnorm_T_lhs : ‖T hStar - T h₀‖ ^ 2 = ‖T v‖ ^ 2 := by
      rw [hT_lhs, norm_neg]
    have hnorm_T_rhs : ‖T (hStar + t • v) - T h₀‖ ^ 2 = (t - 1) ^ 2 * ‖T v‖ ^ 2 := by
      rw [hT_rhs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_rhs :
        ‖hStar + t • v‖ ^ 2 = ‖hStar‖ ^ 2 + 2 * t * ⟪hStar, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hnorm_T_lhs, hnorm_T_rhs, hnorm_rhs] at hle
    have hdiff_id :
        ((t - 1) ^ 2 * ‖T v‖ ^ 2 + α * (‖hStar‖ ^ 2 + 2 * t * ⟪hStar, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2)) -
          (‖T v‖ ^ 2 + α * ‖hStar‖ ^ 2) =
        t * (t * (‖T v‖ ^ 2 + α * ‖v‖ ^ 2) - (2 * ‖T v‖ ^ 2 - 2 * α * ⟪hStar, v⟫_ℝ)) := by
      ring
    have hprod :
        0 ≤ t * (t * (‖T v‖ ^ 2 + α * ‖v‖ ^ 2) - (2 * ‖T v‖ ^ 2 - 2 * α * ⟪hStar, v⟫_ℝ)) := by
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod ht0)
  set C := ‖T v‖ ^ 2 + α * ‖v‖ ^ 2
  set D := 2 * ‖T v‖ ^ 2 - 2 * α * ⟪hStar, v⟫_ℝ
  have hC_nonneg : 0 ≤ C := by positivity
  have hD_nonpos : D ≤ 0 := by
    rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
    · have h1 := hvar 1 zero_lt_one le_rfl
      linarith [hC0]
    · by_contra hDpos
      push Not at hDpos
      set t := min (1 : ℝ) (D / (2 * C))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hDpos (by positivity))
      have ht1 : t ≤ 1 := min_le_left _ _
      have htC : t * C ≤ D / 2 := by
        calc
          t * C ≤ (D / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_nonneg
          _ = D / 2 := by field_simp [hCpos.ne']
      have hvt := hvar t ht0 ht1
      linarith
  set u := hStar - h₀
  have hu_eq : v = -u := by simp [v, u]
  have hquad0 : ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤ α * ⟪h₀, -u⟫_ℝ := by
    have hTu : ‖T u‖ ^ 2 = ‖T v‖ ^ 2 := by
      rw [hu_eq, map_neg, norm_neg]
    have hinner_split : ⟪hStar, v⟫_ℝ = ⟪h₀, -u⟫_ℝ - ‖u‖ ^ 2 := by
      have hh : hStar = u + h₀ := (sub_add_cancel hStar h₀).symm
      rw [hh, hu_eq, inner_add_left, inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    have hD : 2 * ‖T u‖ ^ 2 - 2 * α * (⟪h₀, -u⟫_ℝ - ‖u‖ ^ 2) ≤ 0 := by
      simpa [D, hTu, hinner_split] using hD_nonpos
    linarith
  have hsa_rpow : IsSelfAdjoint (CFC.rpow (T.adjoint ∘L T) (β / 2)) :=
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hquad : ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤
      1 * α * ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ := by
    have hinner : ⟪h₀, -u⟫_ℝ ≤ ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ := by
      rw [(satisfiesSourceCond_iff T β h₀ w₀).mp hsrc, ← hsa_rpow.adjoint_eq,
        adjoint_inner_left, hsa_rpow.adjoint_eq, map_neg]
      exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    calc
      ‖T u‖ ^ 2 + α * ‖u‖ ^ 2 ≤ α * ⟪h₀, -u⟫_ℝ := hquad0
      _ ≤ α * (‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖) := by gcongr
      _ = 1 * α * ‖w₀‖ * ‖CFC.rpow (T.adjoint ∘L T) (β / 2) u‖ := by ring
  have hres := norm_sq_le_of_quad_source_bound T zero_lt_one hα hβ hβ₁ hT hquad
  simpa using hres

end SourceCondition

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Orthogonal rank-one projection `diag(1, 0)` onto the first coordinate axis of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diagRankOneOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Definitional formula for `diagRankOneOp`. -/
theorem diagRankOneOp_def :
    diagRankOneOp =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  rfl

/-- Applying `diagRankOneOp` scales the first standard basis vector by `x 0`. -/
@[simp, grind =]
theorem diagRankOneOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diagRankOneOp x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [diagRankOneOp_def, InnerProductSpace.rankOne_def, smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left]
  simp

/-- `diagRankOneOp` fixes the first standard basis vector `EuclideanSpace.single 0 1`. -/
theorem diagRankOneOp_single_zero :
    diagRankOneOp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp [diagRankOneOp_apply]

/-- `diagRankOneOp` annihilates the second standard basis vector `EuclideanSpace.single 1 1`. -/
theorem diagRankOneOp_single_one :
    diagRankOneOp (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
  simp [diagRankOneOp_apply]

/-- `diagRankOneOp` is self-adjoint. -/
@[simp]
theorem adjoint_diagRankOneOp : diagRankOneOp.adjoint = diagRankOneOp := by
  rw [diagRankOneOp_def, InnerProductSpace.adjoint_rankOne]

/-- `diagRankOneOp` is idempotent: `diagRankOneOp ∘L diagRankOneOp = diagRankOneOp`. -/
@[simp]
theorem diagRankOneOp_comp_self : diagRankOneOp ∘L diagRankOneOp = diagRankOneOp := by
  ext x
  simp [comp_apply, diagRankOneOp_apply]

/-- `diagRankOneOp` has operator norm `1`. -/
@[simp]
theorem norm_diagRankOneOp : ‖diagRankOneOp‖ = 1 := by
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  rw [diagRankOneOp_def, InnerProductSpace.norm_rankOne, hsingle, mul_one]

/-- `diagRankOneOp` has nontrivial kernel containing `EuclideanSpace.single 1 1`. -/
theorem ker_diagRankOneOp_ne_bot : diagRankOneOp.ker ≠ ⊥ := by
  intro hbot
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ diagRankOneOp.ker := by
    rw [LinearMap.mem_ker, coe_coe, diagRankOneOp_single_one]
  rw [hbot, Submodule.mem_bot] at hmem
  have hnorm : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 1
  rw [hmem, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The least-norm solution of `diagRankOneOp h = EuclideanSpace.single 0 1` (witnessed by
`EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1`) is `EuclideanSpace.single 0 1`. -/
theorem leastNormSolution_diagRankOneOp :
    leastNormSolution diagRankOneOp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ), by simp⟩ =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  symm
  refine leastNormSolution_unique diagRankOneOp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) _
    diagRankOneOp_single_zero fun h hh ↦ ?_
  have h0 : h 0 = 1 := by
    have hcongr := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hh
    simpa [diagRankOneOp_apply] using hcongr
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [hsingle, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, h0, sq_nonneg (h 1)]
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), norm_nonneg h]

private lemma cfc_smul_diagRankOneOp {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    cfc f (c • diagRankOneOp) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      f c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  set B := c • diagRankOneOp
  have hBsa : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff', ← star_eq_adjoint, star_smul, star_trivial, star_eq_adjoint,
      adjoint_diagRankOneOp]
  have hBsq : B ^ 2 - c • B = 0 := by
    ext x
    simp [B, pow_two, diagRankOneOp_apply, smul_smul]
  have hspec : ∀ t ∈ spectrum ℝ B, t = 0 ∨ t = c := by
    intro t ht
    have hmap : t ^ 2 - c * t ∈ spectrum ℝ (cfc (fun s : ℝ ↦ s ^ 2 - c * s) B) := by
      rw [cfc_map_spectrum (fun s : ℝ ↦ s ^ 2 - c * s) B hBsa
        ((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id))]
      exact ⟨t, ht, rfl⟩
    have hcfc_eq : cfc (fun s : ℝ ↦ s ^ 2 - c * s) B = 0 := by
      rw [cfc_sub (a := B) (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ c * s) (continuousOn_id.pow 2)
        (continuousOn_const.mul continuousOn_id), cfc_pow_id B 2 hBsa,
        cfc_const_mul c (fun t : ℝ ↦ t) B continuousOn_id, cfc_id' ℝ B hBsa, hBsq]
    rw [hcfc_eq, CFC.spectrum_zero_eq, Set.mem_singleton_iff] at hmap
    have hfac : t * (t - c) = 0 := by linarith [show t * (t - c) = t ^ 2 - c * t by ring]
    rcases mul_eq_zero.mp hfac with ht0 | htc
    · exact Or.inl ht0
    · exact Or.inr (sub_eq_zero.mp htc)
  let g : ℝ → ℝ := fun t ↦ f 0 + ((f c - f 0) / c) * t
  have heq : (spectrum ℝ B).EqOn f g := by
    intro t ht
    rcases hspec t ht with rfl | rfl
    · simp [g]
    · simp only [g]
      field_simp [hc.ne']
      ring
  have hcfc_g : cfc g B = f 0 • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
      ((f c - f 0) / c) • B := by
    simp only [g]
    rw [cfc_add (a := B) (fun _ : ℝ ↦ f 0) (fun t : ℝ ↦ ((f c - f 0) / c) * t) continuousOn_const
      (continuousOn_const.mul continuousOn_id), cfc_const (f 0) B hBsa,
      cfc_const_mul ((f c - f 0) / c) (fun t : ℝ ↦ t) B continuousOn_id, cfc_id' ℝ B hBsa,
      Algebra.algebraMap_eq_smul_one]
  rw [cfc_congr heq, hcfc_g]
  simp only [B, add_apply, smul_apply, one_apply_eq_self, diagRankOneOp_single_zero,
    smul_smul]
  have hdiv : (f c - f 0) / c * c = f c - f 0 := div_mul_cancel₀ _ hc.ne'
  rw [hdiv, ← add_smul, add_sub_cancel]

/-- `EuclideanSpace.single 0 1` satisfies `SatisfiesSourceCond diagRankOneOp β` for every
`β : ℝ` with source element `EuclideanSpace.single 0 1`. -/
theorem satisfiesSourceCond_diagRankOneOp (β : ℝ) :
    SatisfiesSourceCond diagRankOneOp β (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [satisfiesSourceCond_iff]
  have hcomp : diagRankOneOp.adjoint ∘L diagRankOneOp = (1 : ℝ) • diagRankOneOp := by
    rw [adjoint_diagRankOneOp, diagRankOneOp_comp_self, one_smul]
  have hnonneg : 0 ≤ (1 : ℝ) • diagRankOneOp := by
    rw [← hcomp]
    exact adjoint_comp_self_nonneg diagRankOneOp
  simp only [CFC.rpow_eq_pow]
  rw [hcomp, CFC.rpow_eq_cfc_real hnonneg, cfc_smul_diagRankOneOp zero_lt_one,
    Real.one_rpow, one_smul]

/-- Exact error formula for `T = 1` on any complete real Hilbert space `H₁`:
`iteratedTikhonovSeq 1 α w₀ m - w₀ = -((α / (1 + α)) ^ m • w₀)`. -/
theorem iteratedTikhonovSeq_one_sub {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {α : ℝ} (hα : 0 < α) (w₀ : H₁) (m : ℕ) :
    iteratedTikhonovSeq (1 : H₁ →L[ℝ] H₁) α w₀ m - w₀ = -((α / (1 + α)) ^ m • w₀) := by
  have hadj : (1 : H₁ →L[ℝ] H₁).adjoint ∘L (1 : H₁ →L[ℝ] H₁) = 1 := by
    rw [adjoint_one]
    ext x
    exact one_apply_eq_self x
  rw [iteratedTikhonovSeq_sub_eq (1 : H₁ →L[ℝ] H₁) hα w₀ m, hadj, cfc_apply_one,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, smul_smul,
    ← mul_pow, div_eq_mul_inv]

/-- Exact squared error formula for `T = 1` on any complete real Hilbert space `H₁`. -/
theorem norm_iteratedTikhonovSeq_one_sub_sq {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {α : ℝ} (hα : 0 < α) (w₀ : H₁) (m : ℕ) :
    ‖iteratedTikhonovSeq (1 : H₁ →L[ℝ] H₁) α w₀ m - w₀‖ ^ 2 =
      (α / (1 + α)) ^ (2 * m) * ‖w₀‖ ^ 2 := by
  have hpos : 0 ≤ α / (1 + α) := div_nonneg hα.le (by linarith)
  rw [iteratedTikhonovSeq_one_sub hα w₀ m, norm_neg, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hpos m), mul_pow, ← pow_mul, mul_comm m 2]

/-- Sharpness witness for the `2 * m` branch of `min β (2 * m)` on `EuclideanSpace ℝ (Fin 2)`
with `T = 1` and `w₀ = EuclideanSpace.single 0 1`. -/
theorem norm_iteratedTikhonovSeq_one_euc2_sub_sq {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ‖iteratedTikhonovSeq
        (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) α
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) m -
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 =
      (α / (1 + α)) ^ (2 * m) := by
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  rw [norm_iteratedTikhonovSeq_one_sub_sq hα, hsingle]
  norm_num

/-- Sharpness witness for the `2 * m` branch on `ℝ` with `T = 1` and `w₀ = 1`. -/
theorem norm_iteratedTikhonovSeq_one_real_sub_sq {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ‖iteratedTikhonovSeq (1 : ℝ →L[ℝ] ℝ) α 1 m - 1‖ ^ 2 = (α / (1 + α)) ^ (2 * m) := by
  rw [norm_iteratedTikhonovSeq_one_sub_sq hα]
  norm_num

/-- Sharpness witness for the `β` branch of `min β (2 * m)` on `EuclideanSpace ℝ (Fin 2)`:
for `0 < α ≤ 1`, `β : ℝ`, `T = √α • diagRankOneOp`, `w₀ = EuclideanSpace.single 0 1`, and
`h₀ = (√α ^ β) • EuclideanSpace.single 0 1`, we have `‖T‖ ≤ 1`, `SatisfiesSourceCond T β h₀ w₀`,
and `‖iteratedTikhonovSeq T α h₀ m - h₀‖ ^ 2 = (1 / 4 : ℝ) ^ m * α ^ β`. -/
theorem norm_iteratedTikhonovSeq_smul_diagRankOneOp_sub_sq {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (m : ℕ) :
    let T := Real.sqrt α • diagRankOneOp
    let w₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let h₀ := (Real.sqrt α ^ β) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ‖T‖ ≤ 1 ∧ SatisfiesSourceCond T β h₀ w₀ ∧
      ‖iteratedTikhonovSeq T α h₀ m - h₀‖ ^ 2 = (1 / 4 : ℝ) ^ m * α ^ β := by
  intro T w₀ h₀
  have hnormT : ‖T‖ ≤ 1 := by
    rw [norm_smul, norm_diagRankOneOp, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
    exact Real.sqrt_le_one.mpr hα1
  have hadjT : T.adjoint = Real.sqrt α • diagRankOneOp := by
    rw [← star_eq_adjoint]
    simp [T, star_smul, star_eq_adjoint]
  have hcomp : T.adjoint ∘L T = α • diagRankOneOp := by
    ext x
    simp [T, hadjT, diagRankOneOp_apply, smul_smul, Real.mul_self_sqrt hα.le]
  have hA : 0 ≤ α • diagRankOneOp := by
    rw [← hcomp]
    exact adjoint_comp_self_nonneg T
  have hpow_eq : Real.sqrt α ^ β = α ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le, one_div_mul_eq_div]
  have hsrc : SatisfiesSourceCond T β h₀ w₀ := by
    rw [satisfiesSourceCond_iff]
    simp only [CFC.rpow_eq_pow]
    rw [hcomp, CFC.rpow_eq_cfc_real hA, cfc_smul_diagRankOneOp hα]
    simp [h₀, hpow_eq]
  have herr : iteratedTikhonovSeq T α h₀ m - h₀ =
      -((1 / 2 : ℝ) ^ m * α ^ (β / 2)) • w₀ := by
    rw [iteratedTikhonovSeq_sub_eq T hα h₀ m, hcomp]
    simp only [h₀, map_smul, cfc_smul_diagRankOneOp hα, smul_smul, hpow_eq]
    have hcoef : α ^ m * (α ^ (β / 2) * (α + α)⁻¹ ^ m) = (1 / 2 : ℝ) ^ m * α ^ (β / 2) := by
      have h2α : α + α = 2 * α := by ring
      have hαm : α ^ m * (α ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m hα.ne')
      rw [h2α, mul_inv, mul_pow, inv_pow, inv_pow]
      calc
        α ^ m * (α ^ (β / 2) * ((2 ^ m)⁻¹ * (α ^ m)⁻¹))
          = (α ^ m * (α ^ m)⁻¹) * (2 ^ m)⁻¹ * α ^ (β / 2) := by ring
        _ = (1 / 2 : ℝ) ^ m * α ^ (β / 2) := by rw [hαm, one_mul, one_div, inv_pow]
    rw [hcoef, neg_smul]
  have hsq : ‖iteratedTikhonovSeq T α h₀ m - h₀‖ ^ 2 = (1 / 4 : ℝ) ^ m * α ^ β := by
    have hcoef_nonneg : 0 ≤ (1 / 2 : ℝ) ^ m * α ^ (β / 2) :=
      mul_nonneg (pow_nonneg (by norm_num) m) (Real.rpow_nonneg hα.le (β / 2))
    have hw₀ : ‖w₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
    rw [herr, norm_smul, norm_neg, hw₀, mul_one, Real.norm_of_nonneg hcoef_nonneg, mul_pow]
    have h14 : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have hαβ : (α ^ (β / 2)) ^ 2 = α ^ β := by
      rw [← Real.rpow_natCast (α ^ (β / 2)) 2, ← Real.rpow_mul hα.le]
      ring_nf
    rw [h14, hαβ]
  exact ⟨hnormT, hsrc, hsq⟩

end Witnesses

end ContinuousLinearMap
